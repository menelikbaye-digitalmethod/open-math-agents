import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5

namespace OAI

/-! The multispecies relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVMS

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => F y i) x i


structure Species (ι : Type) [Fintype ι] where
  kappa : ι → ℝ
  weight : ι → ℝ
  kappa_ne : ∀ a, kappa a ≠ 0
  weight_ne : ∀ a, weight a ≠ 0
  ratio_pos : ∀ a, 0 < weight a / kappa a

variable {ι : Type} [Fintype ι]

def rho (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : ℝ :=
  ∑ a, σ.weight a * ∫ v : Vec, g a (x, v)
def current (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : Vec :=
  ∑ a, σ.weight a • ∫ v : Vec, g a (x, v) • velocity v

structure Datum (ι : Type) where
  f₀ : ι → Phase → ℝ
  E₀ : Vec → Vec
  B₀ : Vec → Vec

def BoundedSmooth (F : Vec → Vec) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ x : Vec,
    ‖iteratedFDeriv ℝ n F x‖ ≤ C

def Admissible (σ : Species ι) (d : Datum ι) : Prop :=
  (∀ a, ContDiff ℝ ∞ (d.f₀ a)) ∧ (∀ a, HasCompactSupport (d.f₀ a)) ∧ (∀ a z, 0 ≤ d.f₀ a z) ∧
  BoundedSmooth d.E₀ ∧ BoundedSmooth d.B₀ ∧
  MemLp d.E₀ 2 volume ∧ MemLp d.B₀ 2 volume ∧
  (∀ x, divergence d.E₀ x = rho σ d.f₀ x) ∧
  (∀ x, divergence d.B₀ x = 0)

structure Solution (ι : Type) where
  f : ι → Particle
  E : Field
  B : Field


def TimeContinuousL2 (F : Field) : Prop :=
  ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec),
    ContinuousOn F₂ (Ici 0) ∧
    ∀ t, 0 ≤ t → (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => F (t, x))


def CompactOnFiniteHorizons (s : Solution ι) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ a, ∀ t ∈ Icc 0 T, tsupport (fun z => s.f a (t, z)) ⊆ K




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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma taylor_bound_lipschitz_derivative {f : E → E} {s : Set E} {L : ℝ≥0}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hL : LipschitzOnWith L (fderiv ℝ f) s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ L * ‖y-x‖^2 := by
  have hsub : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have hseg (z : E) (hz : z ∈ segment ℝ x y) : ‖z-x‖ ≤ ‖y-x‖ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using ((convex_closedBall x ‖y-x‖).segment_subset (by simp : x ∈ Metric.closedBall x ‖y-x‖)
      (by simp [dist_eq_norm] : y ∈ Metric.closedBall x ‖y-x‖)) hz
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hf z (hsub hz))
    (fun z hz => (hL.norm_sub_le (hsub hz) hx).trans
      (mul_le_mul_of_nonneg_left (hseg z hz) L.2))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [pow_two,mul_assoc] using h

lemma variational_remainder_bound
    {f : ℝ → E → E} {x y : ℝ → E} {A D : ℝ → E →L[ℝ] E}
    {a b K ε : ℝ} {v : E}
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hA : ContinuousOn A (Icc a b))
    (hxd : ∀ t ∈ Ico a b, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hyd : ∀ t ∈ Ico a b, HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hAd : ∀ t ∈ Ico a b, HasDerivWithinAt A ((D t).comp (A t)) (Ici t) t)
    (hinit : y a-x a = A a v)
    (hK : ∀ t ∈ Ico a b, ‖D t‖ ≤ K)
    (hε : ∀ t ∈ Ico a b, ‖f t (y t)-f t (x t)-D t (y t-x t)‖ ≤ ε) :
    ∀ t ∈ Icc a b, ‖y t-x t-A t v‖ ≤ gronwallBound 0 K ε (t-a) := by
  have hd : ∀ t ∈ Ico a b, HasDerivWithinAt
      (fun s => y s-x s-A s v)
      (f t (y t)-f t (x t)-D t (A t v)) (Ici t) t := by
    intro t ht
    convert! ((hyd t ht).sub (hxd t ht)).sub ((hAd t ht).clm_apply (hasDerivWithinAt_const t (Ici t) v)) using 1; simp
  apply norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    ((hy.sub hx).sub (hA.clm_apply continuousOn_const)) hd
  · change ‖y a-x a-A a v‖ ≤ 0
    rw [hinit,sub_self,norm_zero]
  · intro t ht
    have heq : f t (y t)-f t (x t)-D t (A t v) =
        D t (y t-x t-A t v) + (f t (y t)-f t (x t)-D t (y t-x t)) := by
      simp only [map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖D t (y t-x t-A t v)‖ + ‖f t (y t)-f t (x t)-D t (y t-x t)‖ := norm_add_le _ _
      _ ≤ K*‖y t-x t-A t v‖ + ε := add_le_add
        (((D t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)))
        (hε t ht)

lemma hasFDerivAt_of_quadratic_bound {g : E → E} {x : E} {A : E →L[ℝ] E}
    {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ᶠ y in 𝓝 x, ‖g y-g x-A (y-x)‖ ≤ C*‖y-x‖^2) : HasFDerivAt g A x := by
  rw [hasFDerivAt_iff_tendsto]
  apply squeeze_zero' (g := fun y => C*‖y-x‖) (Eventually.of_forall (fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))) ?_ ?_
  · filter_upwards [h] with y hy
    calc
      ‖y-x‖⁻¹*‖g y-g x-A (y-x)‖ ≤ ‖y-x‖⁻¹*(C*‖y-x‖^2) :=
        mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ C*‖y-x‖ := by
        by_cases heq : y = x
        · simp [heq]
        · have hh : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
          exact le_of_eq (by field_simp)
  · have ht : Tendsto (fun y : E => C*‖y-x‖) (𝓝 x) (𝓝 (C*‖x-x‖)) := by
      exact (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
    simpa using ht
end RVM

open Set MeasureTheory Metric ODE
open scoped Topology NNReal

namespace RVM

lemma picard_flow_with_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E → ℝ → E,
      (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
        (∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t) ∧
        ∀ t, α x t ∈ closedBall x₀ a) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (α · t) (closedBall x₀ r) := by
  classical
  have (x) (hx : x ∈ closedBall x₀ r) := FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α' := fun (x : E) ↦ if hx : x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  refine ⟨α', fun x hx ↦ ⟨?_, fun t ht ↦ ?_, fun t => ?_⟩, ?_⟩
  · rw [hα']
    beta_reduce
    rw [dif_pos hx, FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
  · rw [hα']
    beta_reduce
    rw [dif_pos hx, FunSpace.compProj_apply]
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]
  · simp only [hα',dif_pos hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  · obtain ⟨L', h⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    refine ⟨L', fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp_rw [hα']
    rw [dif_pos hx, dif_pos hy, FunSpace.compProj_apply, FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply, ← FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]


end RVM

open Set MeasureTheory

namespace RVM

def determinantMultilinear (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

lemma determinant_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s).det)
      (∑ i, ((A t).updateRow i (A' i)).det) t := by
  have h := ((determinantMultilinear ι).hasFDerivAt (A t)).comp_hasDerivAt t hA
  have hd : ((determinantMultilinear ι).linearDeriv (A t)) A' =
      ∑ i, ((A t).updateRow i (A' i)).det := by
    erw [ContinuousMultilinearMap.linearDeriv_apply]
    rfl
  rw [hd] at h
  exact h

lemma determinant_row_mul_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℝ) :
    (∑ i, (A.updateRow i ((C*A) i)).det) = C.trace * A.det := by
  have hrow (i : ι) : (C*A) i = ∑ j, C i j • A j := by
    ext k
    simp [Matrix.mul_apply,Finset.sum_apply]
  simp_rw [hrow,Matrix.det_updateRow_sum,smul_eq_mul]
  rw [← Finset.sum_mul]
  rfl

lemma determinant_variational_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ} {t : ℝ}
    (hA : HasDerivAt A (C*A t) t) :
    HasDerivAt (fun s => (A s).det) (C.trace*(A t).det) t := by
  simpa only [determinant_row_mul_derivative] using determinant_derivative hA

lemma determinant_eq_one_of_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hinit : A a = 1)
    (hder : ∀ t ∈ Ioo a b, HasDerivAt A (C t*A t) t)
    (htrace : ∀ t ∈ Ioo a b, (C t).trace = 0) :
    ∀ t ∈ Icc a b, (A t).det = 1 := by
  have hcont : ContinuousOn (fun t => (A t).det) (Icc a b) :=
    continuous_id.matrix_det.comp_continuousOn hA
  have hz : ∀ t ∈ Ioo a b, HasDerivAt (fun s => (A s).det) 0 t := by
    intro t ht
    simpa [htrace t ht] using determinant_variational_derivative (hder t ht)
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    intro t ht
    have : t = a := le_antisymm ht.2 ht.1
    simp [this,hinit]
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected
    (fun x hx => (hz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hz x hx).deriv)
  have heq : EqOn (fun t => (A t).det) (fun _ => c) (Icc a b) := by
    rw [← closure_Ioo hlt.ne] at hcont ⊢
    exact Set.EqOn.of_subset_closure hc hcont continuousOn_const subset_closure Subset.rfl
  have ha := heq (left_mem_Icc.mpr hab)
  have hc1 : c = 1 := by simpa [hinit] using ha.symm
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

def endomorphismMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) : (E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ :=
  ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

lemma endomorphismMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E) :
    endomorphismMatrix b A = LinearMap.toMatrix b b A.toLinearMap := rfl

lemma endomorphismMatrix_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (A C : E →L[ℝ] E) :
    endomorphismMatrix b (C.comp A) = endomorphismMatrix b C * endomorphismMatrix b A := by
  exact LinearMap.toMatrix_comp b b b _ _

lemma hasDerivAt_endomorphismMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) {A : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A D t) :
    HasDerivAt (fun s => endomorphismMatrix b (A s)) (endomorphismMatrix b D) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hd : HasDerivAt (fun s => A s (b j)) (D (b j)) t := by
    simpa using hA.clm_apply (hasDerivAt_const t (b j))
  have hh := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [Function.comp_def,endomorphismMatrix_apply,LinearMap.toMatrix_apply,
    LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply,ContinuousLinearMap.coe_coe] using hh


lemma determinant_clm_eq_one_of_trace_zero
    {A C : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hinit : A a = ContinuousLinearMap.id ℝ E)
    (hder : ∀ t ∈ Ioo a b, HasDerivAt A ((C t).comp (A t)) t)
    (htrace : ∀ t ∈ Ioo a b, LinearMap.trace ℝ E (C t).toLinearMap = 0) :
    ∀ t ∈ Icc a b, (A t).det = 1 := by
  let e := Module.finBasis ℝ E
  have h := determinant_eq_one_of_trace_zero hab
    ((endomorphismMatrix e).continuous.comp_continuousOn hA)
    (show endomorphismMatrix e (A a) = 1 by
      rw [hinit,endomorphismMatrix_apply]
      exact LinearMap.toMatrix_id _)
    (A := fun t => endomorphismMatrix e (A t))
    (C := fun t => endomorphismMatrix e (C t))
    (fun t ht => by
      have hh := hasDerivAt_endomorphismMatrix e (hder t ht)
      simpa only [endomorphismMatrix_comp] using hh)
    (fun t ht => by
      rw [endomorphismMatrix_apply,← LinearMap.trace_eq_matrix_trace ℝ e]
      exact htrace t ht)
  simpa only [endomorphismMatrix_apply,LinearMap.det_toMatrix] using h





end RVM

end

end OAI

end

section

namespace OAI

/-! The one-species relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def dot (a b : Vec) : ℝ := ∑ i : Fin 3, a i * b i
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => F y i) x i

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

def rho (g : Phase → ℝ) (x : Vec) : ℝ := ∫ v : Vec, g (x, v)
def current (g : Phase → ℝ) (x : Vec) : Vec :=
  ∫ v : Vec, g (x, v) • velocity v




structure Solution where
  f : Particle
  E : Field
  B : Field


def TimeContinuousL2 (F : Field) : Prop :=
  ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec),
    ContinuousOn F₂ (Ici 0) ∧
    ∀ t, 0 ≤ t → (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => F (t, x))






end RVM
end

end OAI

end

section

namespace OAI

/-! Elementary relativistic geometry needed by the retarded-force identity. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

lemma q_pos (v : Vec) : 0 < q v := by
  exact Real.sqrt_pos.2 (by positivity)

lemma q_sq (v : Vec) : q v ^ 2 = 1 + ‖v‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

lemma norm_lt_q (v : Vec) : ‖v‖ < q v := by
  have hp := q_pos v
  have hs := q_sq v
  nlinarith [sq_nonneg ‖v‖, norm_nonneg v]

lemma norm_velocity_lt_one (v : Vec) : ‖velocity v‖ < 1 := by
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (q_pos v))]
  rw [← div_eq_inv_mul]
  exact (div_lt_one (q_pos v)).2 (norm_lt_q v)




lemma dot_smul_left (r : ℝ) (a b : Vec) : dot (r • a) b = r * dot a b := by
  simp [dot, mul_assoc, Finset.mul_sum]




lemma dot_eq_inner (a b : Vec) : dot a b = inner ℝ a b := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma dot_self (a : Vec) : dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]




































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





lemma hasDerivAt_particle_energy {V : ℝ → Vec} {K : Vec} {s : ℝ}
    (hV : HasDerivAt V K s) :
    HasDerivAt (fun t => q (V t)) (dot (velocity (V s)) K) s := by
  have hp : 1+‖V s‖^2 ≠ 0 := ne_of_gt (by positivity)
  have h := ((hV.norm_sq).const_add 1).sqrt hp
  convert h using 1 <;> try rfl
  rw [velocity, dot_smul_left, dot_eq_inner]
  dsimp [q]
  have hq : Real.sqrt (1+‖V s‖^2) ≠ 0 := ne_of_gt (q_pos (V s))
  field_simp

lemma hasDerivAt_particle_velocity {V : ℝ → Vec} {K : Vec} {s : ℝ}
    (hV : HasDerivAt V K s) :
    HasDerivAt (fun t => velocity (V t))
      ((q (V s))⁻¹ • (K-dot (velocity (V s)) K • velocity (V s))) s := by
  have hq := hasDerivAt_particle_energy hV
  have h := (hq.inv (ne_of_gt (q_pos (V s)))).smul hV
  convert h using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply, velocity, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring



lemma contDiff_q {k : ℕ∞ω} : ContDiff ℝ k q := by
  exact ((contDiff_const : ContDiff ℝ k (fun _ : Vec => (1 : ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v => by positivity)

lemma contDiff_velocity {k : ℕ∞ω} : ContDiff ℝ k velocity := by
  exact (contDiff_q.inv (fun v => ne_of_gt (q_pos v))).smul contDiff_id

lemma contDiff_cross {k : ℕ∞ω} : ContDiff ℝ k (fun z : Vec × Vec => cross z.1 z.2) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ k (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1)
    fun_prop
  · change ContDiff ℝ k (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2)
    fun_prop
  · change ContDiff ℝ k (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0)
    fun_prop




lemma sum_basis (v : Vec) : ∑ i : Fin 3, v i • basis i = v := by
  ext j
  simp [basis, Pi.single_apply]

lemma clm_sum_basis (L : Vec →L[ℝ] ℝ) (v : Vec) :
    L v = ∑ i : Fin 3, v i * L (basis i) := by
  conv_lhs => rw [← sum_basis v]
  simp only [map_sum, map_smul, smul_eq_mul]








lemma cross_dot_square (a b : Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring

lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  have h := cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm_nonneg (cross a b), norm_nonneg a, norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b), sq_nonneg (dot a b)]

lemma poynting_norm_le_energy (E B : Vec) :
    ‖cross E B‖ ≤ (‖E‖^2+‖B‖^2)/2 := by
  have h := norm_cross_le E B
  nlinarith [sq_nonneg (‖E‖-‖B‖)]



lemma fderiv_velocity_apply (v h : Vec) :
    fderiv ℝ velocity v h = (q v)⁻¹ • (h-dot (velocity v) h • velocity v) := by
  have hc : HasDerivAt (fun r : ℝ => v+r • h) h 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) v).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h)
    change HasDerivAt (fun r : ℝ => v+r • h) (0+(1 : ℝ) • h) 0 at hh
    simpa only [zero_add, one_smul] using hh
  have hv : HasFDerivAt velocity (fderiv ℝ velocity v) (v+(0 : ℝ) • h) := by
    simpa only [zero_smul, add_zero] using
      (contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v).hasFDerivAt
  have h₁ := hv.comp_hasDerivAt 0 hc
  have h₂ := hasDerivAt_particle_velocity hc
  have he := h₁.unique h₂
  simpa using he

lemma spatialPartial_velocity (v : Vec) (i j : Fin 3) :
    spatialPartial (fun w => velocity w j) v i =
      (q v)⁻¹ * ((if i=j then 1 else 0)-velocity v i*velocity v j) := by
  have hv : DifferentiableAt ℝ velocity v := contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v
  have hj := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
  have hp := congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i)) hj.fderiv
  have h : spatialPartial (fun w => velocity w j) v i =
      (fderiv ℝ velocity v (basis i)) j := by
    convert hp using 1 <;> rfl
  rw [h, fderiv_velocity_apply]
  simp [basis, dot, eq_comm]

lemma spatialPartial_mul {f g : Vec → ℝ} {x : Vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    spatialPartial (fun y => f y*g y) x i =
      f x*spatialPartial g x i+g x*spatialPartial f x i := by
  change fderiv ℝ (f*g) x (basis i) = _
  rw [fderiv_mul hf hg]
  rfl

lemma spatialPartial_sub {f g : Vec → ℝ} {x : Vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    spatialPartial (fun y => f y-g y) x i =
      spatialPartial f x i-spatialPartial g x i := by
  change fderiv ℝ (f-g) x (basis i) = _
  rw [fderiv_sub hf hg]
  rfl

lemma divergence_magnetic_force (v B : Vec) :
    divergence (fun w => cross (velocity w) B) v = 0 := by
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun w : Vec => velocity w j) v :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).differentiableAt.comp v
      (contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v)
  simp only [divergence, Fin.sum_univ_succ]
  change spatialPartial (fun w => velocity w 1 * B 2 - velocity w 2 * B 1) v 0 +
    (spatialPartial (fun w => velocity w 2 * B 0 - velocity w 0 * B 2) v 1 +
    (spatialPartial (fun w => velocity w 0 * B 1 - velocity w 1 * B 0) v 2 + 0)) = 0
  simp only [spatialPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),
    spatialPartial_mul (hd _) (differentiableAt_const _), spatialPartial_velocity]
  simp [spatialPartial]
  ring

lemma divergence_cross {F G : Vec → Vec} {x : Vec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => cross (F y) (G y)) x =
      dot (G x) (curl F x) - dot (F x) (curl G x) := by
  have hf (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hg (i : Fin 3) : DifferentiableAt ℝ (fun y => G y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG
  simp only [divergence, Fin.sum_univ_succ]
  change spatialPartial (fun y => F y 1 * G y 2 - F y 2 * G y 1) x 0 +
    (spatialPartial (fun y => F y 2 * G y 0 - F y 0 * G y 2) x 1 +
    (spatialPartial (fun y => F y 0 * G y 1 - F y 1 * G y 0) x 2+0)) = _
  have hm (i j k : Fin 3) :
      spatialPartial ((fun y => F y i) * (fun y => G y j)) x k =
        F x i * spatialPartial (fun y => G y j) x k +
        G x j * spatialPartial (fun y => F y i) x k :=
    spatialPartial_mul (hf i) (hg j) k
  have hs (i j k l r : Fin 3) := spatialPartial_sub ((hf i).mul (hg j)) ((hf k).mul (hg l)) r
  simp only [Pi.mul_apply] at hs
  simp only [hs, hm]
  simp [dot, curl, Fin.sum_univ_succ]
  ring

lemma hasDerivAt_field_energy {E B : ℝ → Vec} {e b : Vec} {t : ℝ}
    (he : HasDerivAt E e t) (hb : HasDerivAt B b t) :
    HasDerivAt (fun s => (‖E s‖^2+‖B s‖^2)/2)
      (dot (E t) e + dot (B t) b) t := by
  have h := (he.norm_sq.add hb.norm_sq).div_const 2
  have h2 : (2 * inner ℝ (E t) e + 2 * inner ℝ (B t) b) / 2 = dot (E t) e + dot (B t) b := by
    rw [← dot_eq_inner, ← dot_eq_inner]; ring
  rw [h2] at h
  exact h

lemma maxwell_energy_balance {E B : Field} {j : Vec} {t : ℝ} {x : Vec}
    (hE : DifferentiableAt ℝ E (t,x)) (hB : DifferentiableAt ℝ B (t,x))
    (he : deriv (fun s => E (s,x)) t - curl (fun y => B (t,y)) x = -j)
    (hb : deriv (fun s => B (s,x)) t + curl (fun y => E (t,y)) x = 0) :
    deriv (fun s => (‖E (s,x)‖^2+‖B (s,x)‖^2)/2) t +
      divergence (fun y => cross (E (t,y)) (B (t,y))) x = -dot (E (t,x)) j := by
  have heT : DifferentiableAt ℝ (fun s => E (s,x)) t :=
    hE.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hbT : DifferentiableAt ℝ (fun s => B (s,x)) t :=
    hB.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have heX : DifferentiableAt ℝ (fun y => E (t,y)) x :=
    hE.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hbX : DifferentiableAt ℝ (fun y => B (t,y)) x :=
    hB.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  rw [(hasDerivAt_field_energy heT.hasDerivAt hbT.hasDerivAt).deriv,
    divergence_cross heX hbX]
  have he' : deriv (fun s => E (s,x)) t = curl (fun y => B (t,y)) x-j := by
    apply sub_eq_iff_eq_add.mp at he
    simpa only [sub_eq_add_neg, add_comm] using he
  have hb' : deriv (fun s => B (s,x)) t = -curl (fun y => E (t,y)) x :=
    eq_neg_of_add_eq_zero_left hb
  rw [he', hb']
  simp only [dot, PiLp.sub_apply, PiLp.neg_apply, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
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



lemma integral_mul_spatialPartial {F g : Vec → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (i : Fin 3) :
    (∫ v, F v * spatialPartial g v i) =
      -(∫ v, spatialPartial F v i * g v) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  · exact (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hF.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x



lemma contDiff_lorentz (E B : Vec) {k : ℕ∞ω} :
    ContDiff ℝ k (fun v => E+cross (velocity v) B) := by
  exact contDiff_const.add (contDiff_cross.comp (contDiff_velocity.prodMk contDiff_const))

lemma divergence_lorentz (v E B : Vec) :
    divergence (fun w => E+cross (velocity w) B) v = 0 := by
  have hh (i : Fin 3) : spatialPartial (fun w => (E+cross (velocity w) B) i) v i =
      spatialPartial (fun w => cross (velocity w) B i) v i := by
    simp only [PiLp.add_apply, spatialPartial]
    rw [fderiv_const_add]
  simpa only [divergence, hh] using divergence_magnetic_force v B



lemma hasFDerivAt_integral_uniform_support
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    HasFDerivAt (fun x => ∫ v : Vec, F (x,v))
      ((∫ v : Vec, fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ H Vec)) p := by
  have h := hasFDerivAt_convolution_right_with_param
    (μ := (volume : Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
    (g := fun x v => F (x,v)) hU hK (fun x v hx hv => hzero x hx v hv)
    (locallyIntegrable_const (1 : ℝ)) hF (p,0) hp
  have hi : HasFDerivAt (fun x : H => (x,(0 : Vec)))
      (ContinuousLinearMap.inl ℝ H Vec) p := by
    convert (hasFDerivAt_id p).prodMk (hasFDerivAt_const (0 : Vec) p) using 1 <;> rfl
  have hc := h.comp p hi
  have hls : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W) 1 =
      ContinuousLinearMap.id ℝ W := by ext w; simp
  change HasFDerivAt (fun x => convolution (fun _ => (1 : ℝ)) (fun v => F (x,v))
    (ContinuousLinearMap.lsmul ℝ ℝ) volume 0)
    ((convolution (fun _ => (1 : ℝ)) (fun v => fderiv ℝ F (p,v))
      (ContinuousLinearMap.precompR (H × Vec) (ContinuousLinearMap.lsmul ℝ ℝ)) volume 0).comp
      (ContinuousLinearMap.inl ℝ H Vec)) p at hc
  simp only [convolution_def, zero_sub, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply, hls,
    ContinuousLinearMap.id_comp] at hc
  have hn (x : H) : (∫ v : Vec, F (x,-v)) = ∫ v : Vec, F (x,v) :=
    integral_neg_eq_self (fun v : Vec => F (x,v)) volume
  have hn' : (∫ v : Vec, fderiv ℝ F (p,-v)) = ∫ v : Vec, fderiv ℝ F (p,v) :=
    integral_neg_eq_self (fun v : Vec => fderiv ℝ F (p,v)) volume
  simpa only [hn, hn'] using hc

lemma compactSupport_of_zero_off {W : Type*} [Zero W]
    {K : Set Vec} {g : Vec → W} (hK : IsCompact K)
    (hz : ∀ v ∉ K, g v = 0) : HasCompactSupport g := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro v hv
  by_contra hn
  exact hv (hz v hn)

lemma compactSupport_param_fderiv
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    HasCompactSupport (fun v : Vec => fderiv ℝ F (p,v)) := by
  apply compactSupport_of_zero_off hK
  intro v hv
  have hn : U ×ˢ Kᶜ ∈ 𝓝 (p,v) :=
    (hU.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hp,hv⟩
  have hz : F =ᶠ[𝓝 (p,v)] (fun _ => 0) := by
    filter_upwards [hn] with y hy
    exact hzero y.1 hy.1 y.2 hy.2
  simpa only [fderiv_const_apply] using hz.fderiv_eq (𝕜 := ℝ)

lemma integrable_param_fderiv
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    Integrable (fun v : Vec => fderiv ℝ F (p,v)) := by
  have hc : Continuous (fun v : Vec => fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hp, mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport (compactSupport_param_fderiv hU hK hp hzero)

lemma fderiv_integral_uniform_support_apply
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) (b : H) :
    fderiv ℝ (fun x => ∫ v : Vec, F (x,v)) p b =
      ∫ v : Vec, fderiv ℝ F (p,v) (b,0) := by
  rw [(hasFDerivAt_integral_uniform_support hU hK hp hF hzero).fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
    (ContinuousLinearMap.integral_apply (integrable_param_fderiv hU hK hp hF hzero) (b,0))

lemma fderiv_weighted_param {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H × Vec → ℝ} {w : Vec → ℝ} {p : H} {v : Vec}
    (hF : DifferentiableAt ℝ F (p,v)) (hw : DifferentiableAt ℝ w v) (b : H) :
    fderiv ℝ (fun z : H × Vec => w z.2 * F z) (p,v) (b,0) =
      w v * fderiv ℝ F (p,v) (b,0) := by
  have hdw := hw.hasFDerivAt.comp (p,v) (hasFDerivAt_snd (𝕜 := ℝ) (p := (p,v)))
  have he := congrArg (fun L : (H × Vec) →L[ℝ] ℝ => L (b,0)) (hdw.mul hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun z : H × Vec => w z.2 * F z) (p,v) (b,0) =
    w v * fderiv ℝ F (p,v) (b,0) + F (p,v) * fderiv ℝ w v 0 at he
  simpa only [map_zero, mul_zero, add_zero] using he

lemma fderiv_weighted_integral_uniform_support_apply
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} {K : Set Vec} {F : H × Vec → ℝ} {p : H} {w : Vec → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) (hw : ContDiff ℝ 1 w)
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) (b : H) :
    fderiv ℝ (fun x => ∫ v : Vec, w v * F (x,v)) p b =
      ∫ v : Vec, w v * fderiv ℝ F (p,v) (b,0) := by
  have hG : ContDiffOn ℝ 1 (fun z : H × Vec => w z.2 * F z) (U ×ˢ univ) :=
    (hw.comp contDiff_snd).contDiffOn.mul hF
  rw [fderiv_integral_uniform_support_apply hU hK hp hG
    (fun x hx v hv => by simp only [hzero x hx v hv, mul_zero])]
  apply integral_congr_ae
  filter_upwards [] with v
  exact fderiv_weighted_param
    (((hF (p,v) ⟨hp,mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by simp))
    (hw.differentiable (by simp) v) b

lemma clm_spacetime_velocity_split (L : ((ℝ × Vec) × Vec) →L[ℝ] ℝ)
    (u K : Vec) :
    L ((1,u),K) = L ((1,0),0) +
      ∑ i : Fin 3, u i * L ((0,basis i),0) +
      ∑ i : Fin 3, K i * L ((0,0),basis i) := by
  let A : Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
    ((0 : Vec →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec)).prod 0
  let B : Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
    (0 : Vec →L[ℝ] (ℝ × Vec)).prod (ContinuousLinearMap.id ℝ Vec)
  have hu := clm_sum_basis (L.comp A) u
  have hK := clm_sum_basis (L.comp B) K
  change L ((0,u),0) = ∑ i : Fin 3, u i * L ((0,basis i),0) at hu
  change L ((0,0),K) = ∑ i : Fin 3, K i * L ((0,0),basis i) at hK
  rw [← hu, ← hK, ← map_add, ← map_add]
  congr 1
  ext <;> simp

lemma fderiv_velocity_slice {F : (ℝ × Vec) × Vec → ℝ} {p : ℝ × Vec} {v : Vec}
    (hF : DifferentiableAt ℝ F (p,v)) (b : Vec) :
    fderiv ℝ (fun w => F (p,w)) v b = fderiv ℝ F (p,v) ((0,0),b) := by
  have he := hF.hasFDerivAt.comp v
    ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L b) he.fderiv

lemma integrable_param_fderiv_apply_weight
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} {K : Set Vec} {F : H × Vec → ℝ} {p : H} {w : Vec → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) (hw : Continuous w)
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) (b : H × Vec) :
    Integrable (fun v => w v * fderiv ℝ F (p,v) b) := by
  have hc : Continuous (fun v : Vec => fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hp, mem_univ _⟩)
  apply (hw.mul (hc.clm_apply continuous_const)).integrable_of_hasCompactSupport
  apply (compactSupport_param_fderiv hU hK hp hzero).comp_left
    (g := fun L : (H × Vec) →L[ℝ] ℝ => L b) (by simp) |>.mul_left



def particleBySpacetime (f : Particle) : (ℝ × Vec) × Vec → ℝ :=
  fun z => f (z.1.1,z.1.2,z.2)

lemma contDiff_reassociate {k : ℕ∞ω} :
    ContDiff ℝ k (fun z : (ℝ × Vec) × Vec => (z.1.1,z.1.2,z.2)) :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)


lemma fderiv_particleBySpacetime {f : Particle} {t : ℝ} {x v u K : Vec}
    (hf : DifferentiableAt ℝ f (t,x,v)) :
    fderiv ℝ (particleBySpacetime f) ((t,x),v) ((1,u),K) =
      fderiv ℝ f (t,x,v) (1,u,K) := by
  let A : ((ℝ × Vec) × Vec) →L[ℝ] (ℝ × Phase) :=
    ((ContinuousLinearMap.fst ℝ ℝ Vec).comp
      (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
      (((ContinuousLinearMap.snd ℝ ℝ Vec).comp
        (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × Vec) Vec))
  have hA : HasFDerivAt (fun z : (ℝ × Vec) × Vec => (z.1.1,z.1.2,z.2)) A
      ((t,x),v) :=
    hasFDerivAt_fst.fst.prodMk (hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd)
  have he := congrArg (fun L : ((ℝ × Vec) × Vec) →L[ℝ] ℝ => L ((1,u),K))
    (hf.hasFDerivAt.comp ((t,x),v) hA).fderiv
  exact he



lemma contDiffOn_integral_uniform_support
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {n : ℕ∞} {U : Set H} {K : Set Vec} {F : H × Vec → W}
    (hU : IsOpen U) (hK : IsCompact K)
    (hF : ContDiffOn ℝ n F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    ContDiffOn ℝ n (fun x => ∫ v : Vec, F (x,v)) U := by
  have h := contDiffOn_convolution_right_with_param_comp
    (μ := (volume : Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
    (v := fun _ : H => (0 : Vec)) contDiffOn_const (g := fun x v => F (x,v))
    hU hK (fun x v hx hv => hzero x hx v hv) (locallyIntegrable_const (1 : ℝ)) hF
  have hn (x : H) : convolution (fun _ : Vec => (1 : ℝ)) (fun v => F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v : Vec, F (x,v) := by
    simp only [convolution_def, zero_sub, ContinuousLinearMap.lsmul_apply, one_smul]
    exact integral_neg_eq_self (fun v : Vec => F (x,v)) volume
  simpa only [hn] using h

lemma integral_vec_apply {g : Vec → Vec} (hg : Integrable g) (i : Fin 3) :
    (∫ v : Vec, g v) i = ∫ v : Vec, g v i := by
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hg).symm


def particleEnergy (s : Solution) (p : ℝ × Vec) : ℝ :=
  ∫ v : Vec, q v * s.f (p.1,p.2,v)

def particleFlux (s : Solution) (p : ℝ × Vec) : Vec :=
  ∫ v : Vec, s.f (p.1,p.2,v) • v

def totalEnergy (s : Solution) (p : ℝ × Vec) : ℝ :=
  (‖s.E p‖^2 + ‖s.B p‖^2)/2 + particleEnergy s p

def totalFlux (s : Solution) (p : ℝ × Vec) : Vec :=
  cross (s.E p) (s.B p) + particleFlux s p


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

lemma trace_prod_diagonal {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : (E × F) →ₗ[ℝ] E × F) :
    LinearMap.trace ℝ (E × F) L =
      LinearMap.trace ℝ E ((LinearMap.fst ℝ E F).comp (L.comp (LinearMap.inl ℝ E F))) +
      LinearMap.trace ℝ F ((LinearMap.snd ℝ E F).comp (L.comp (LinearMap.inr ℝ E F))) := by
  have heq : L = (LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L) +
      (LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L) := by
    ext z <;> simp
  calc
    _ = LinearMap.trace ℝ (E × F) ((LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L)) +
        LinearMap.trace ℝ (E × F) ((LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L)) := by
      conv_lhs => rw [heq, map_add]
    _ = _ := congrArg₂ (· + ·)
      (LinearMap.trace_comp_comm' (LinearMap.inl ℝ E F) ((LinearMap.fst ℝ E F).comp L)).symm
      (LinearMap.trace_comp_comm' (LinearMap.inr ℝ E F) ((LinearMap.snd ℝ E F).comp L)).symm

lemma trace_fderiv_eq_divergence {F : Vec → Vec} {x : Vec} (hF : DifferentiableAt ℝ F x) :
    LinearMap.trace ℝ Vec (fderiv ℝ F x).toLinearMap = divergence F x := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  unfold Matrix.trace divergence spatialPartial
  apply Finset.sum_congr rfl
  intro i _
  have hd := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
  have hd' : fderiv ℝ (fun y => F y i) x = (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ F x) := hd.fderiv
  rw [hd']
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_coe,PiLp.proj_apply]
  rfl

def lorentzPhase (E B : Vec → Vec) (z : Phase) : Phase :=
  (velocity z.2, E z.1 + cross (velocity z.2) (B z.1))


lemma trace_lorentzPhase {E B : Vec → Vec} (hE : Differentiable ℝ E)
    (hB : Differentiable ℝ B) (z : Phase) :
    LinearMap.trace ℝ Phase (fderiv ℝ (lorentzPhase E B) z).toLinearMap = 0 := by
  have hF : DifferentiableAt ℝ (lorentzPhase E B) z := by
    exact (contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
      (((hE z.1).comp z differentiableAt_fst).add
        ((contDiff_cross.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) _).comp z
          ((contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
            ((hB z.1).comp z differentiableAt_fst))))
  let D := fderiv ℝ (lorentzPhase E B) z
  have hleft : (LinearMap.fst ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inl ℝ Vec Vec)) = 0 := by
    have hd := hF.hasFDerivAt.fst.comp (f := fun x : Vec => (x,z.2)) z.1
      ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
    have hc : HasFDerivAt (fun _ : Vec => velocity z.2) (0 : Vec →L[ℝ] Vec) z.1 := hasFDerivAt_const _ _
    have hh := hd.unique hc
    exact congrArg ContinuousLinearMap.toLinearMap hh
  have hright : (LinearMap.snd ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inr ℝ Vec Vec)) =
      (fderiv ℝ (fun v => E z.1 + cross (velocity v) (B z.1)) z.2).toLinearMap := by
    have hd := hF.hasFDerivAt.snd.comp (f := fun v : Vec => (z.1,v)) z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
    exact congrArg ContinuousLinearMap.toLinearMap hd.fderiv.symm
  rw [trace_prod_diagonal,hleft,hright,map_zero,zero_add,
    trace_fderiv_eq_divergence ((contDiff_lorentz (E z.1) (B z.1)).differentiable
      (by simp : (1 : ℕ∞ω) ≠ 0) z.2)]
  exact divergence_lorentz z.2 (E z.1) (B z.1)

end RVM

open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal

namespace RVM

lemma exists_bounded_ode_on_Icc {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {f : ℝ × H → H}
    {a b t₀ L : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hL : 0 ≤ L)
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ (univ : Set H)))
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖f (t,z)‖ ≤ L) (z₀ : H) :
    ∃ α : ℝ → H, α t₀ = z₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α (f (t,α t)) (Icc a b) t := by
  let R : ℝ≥0 := ⟨L*(b-a),mul_nonneg hL (sub_nonneg.mpr hab)⟩
  have hsub : Icc a b ×ˢ closedBall z₀ (R:ℝ) ⊆ Icc a b ×ˢ (univ : Set H) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩ := (hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall z₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall z₀ (R:ℝ)))
  have hpic : IsPicardLindelof (fun t z => f (t,z)) ⟨t₀,ht₀⟩ z₀ R 0 ⟨L,hL⟩ K := by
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
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])) hL
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

def cutLorentz (E B : Field) (χ : Vec → ℝ) (p : ℝ × Phase) : Phase :=
  (velocity p.2.2, χ p.2.1 • (E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))))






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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma det_time_triangular (L : (ℝ × E) →ₗ[ℝ] (ℝ × E))
    (hL : (LinearMap.fst ℝ ℝ E).comp L = LinearMap.fst ℝ ℝ E) :
    L.det = ((LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))).det := by
  classical
  let b := Module.Basis.singleton Unit ℝ
  let c := Module.finBasis ℝ E
  let C := (LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inl ℝ ℝ E))
  let D := (LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))
  have hf (z : ℝ × E) : (L z).1 = z.1 := LinearMap.congr_fun hL z
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b c C) (LinearMap.toMatrix c c D) := by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix, b, hf]
    · simp [LinearMap.toMatrix, b, hf]
    · simp [LinearMap.toMatrix, C]
    · simp [LinearMap.toMatrix, D]
  rw [← LinearMap.det_toMatrix (b.prod c), hm, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, LinearMap.det_toMatrix]



end TimeFlow

def lorentzField (E B : Field) (z : ℝ × Phase) : Phase :=
  lorentzPhase (fun x => E (z.1,x)) (fun x => B (z.1,x)) z.2

lemma contDiff_lorentzField {E B : Field} {k : ℕ∞ω}
    (hE : ContDiff ℝ k E) (hB : ContDiff ℝ k B) : ContDiff ℝ k (lorentzField E B) := by
  have hx : ContDiff ℝ k (fun z : ℝ × Phase => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hu : ContDiff ℝ k (fun z : ℝ × Phase => velocity z.2.2) :=
    contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
  exact hu.prodMk ((hE.comp hx).add (contDiff_cross.comp (hu.prodMk (hB.comp hx))))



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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma exists_bounded_picard_flow {f : ℝ × E → E} {T L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set E)))
    (hb : ∀ t ∈ Icc 0 T, ∀ z, ‖f (t,z)‖ ≤ L) (x₀ : E) :
    ∃ α : E → ℝ → E, ∃ K : ℝ≥0,
      (∀ x ∈ closedBall x₀ (1/2 : ℝ), α x 0 = x ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, LipschitzOnWith K (α · t) (closedBall x₀ (1/2 : ℝ)) := by
  let R : ℝ≥0 := ⟨L*T+1/2,by positivity⟩
  have hsub : Icc 0 T ×ˢ closedBall x₀ (R:ℝ) ⊆ Icc 0 T ×ˢ (univ : Set E) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩ := (hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall x₀ (R:ℝ)))
  have hpic : IsPicardLindelof (fun t z => f (t,z)) ⟨0,⟨le_rfl,hT⟩⟩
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
  obtain ⟨α,hα,K',hK'⟩ := picard_flow_with_range hpic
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spaceDerivative (f : ℝ × E → E) (z : ℝ × E) : E →L[ℝ] E :=
  fderiv ℝ (fun x => f (z.1,x)) z.2

lemma hasFDerivAt_time_slice {f : ℝ × E → E} {T : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set E))) {t : ℝ} (ht : t ∈ Icc 0 T) (x : E) :
    HasFDerivAt (fun y => f (t,y))
      ((fderivWithin ℝ f (Icc 0 T ×ˢ (univ : Set E)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have hh := (hf.differentiableOn (by norm_num) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
  exact hh.comp_hasFDerivAt x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    (Filter.Eventually.of_forall (fun _ => ⟨ht,mem_univ _⟩))

lemma contDiffOn_spaceDerivative {f : ℝ × E → E} {T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E))) :
    ContDiffOn ℝ 1 (spaceDerivative f) (Icc 0 T ×ˢ (univ : Set E)) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hh := (hf.fderivWithin hu (m := 1) (by norm_num)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  apply hh.congr
  intro z hz
  exact (hasFDerivAt_time_slice (hf.of_le (by norm_num)) hz.1 z.2).fderiv

def withinVariationalField (f : ℝ × E → E) (χ : (E →L[ℝ] E) → ℝ)
    (z : ℝ × (E × (E →L[ℝ] E))) : E × (E →L[ℝ] E) :=
  (f (z.1,z.2.1),χ z.2.2 • (spaceDerivative f (z.1,z.2.1)).comp z.2.2)

lemma contDiffOn_withinVariationalField {f : ℝ × E → E} {χ : (E →L[ℝ] E) → ℝ}
    {T : ℝ} (hT : 0 < T) (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E)))
    (hχ : ContDiff ℝ 1 χ) :
    ContDiffOn ℝ 1 (withinVariationalField f χ)
      (Icc 0 T ×ˢ (univ : Set (E × (E →L[ℝ] E)))) := by
  have hp : ContDiff ℝ 1 (fun z : ℝ × (E × (E →L[ℝ] E)) => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hm : MapsTo (fun z : ℝ × (E × (E →L[ℝ] E)) => (z.1,z.2.1))
      (Icc 0 T ×ˢ (univ : Set (E × (E →L[ℝ] E)))) (Icc 0 T ×ˢ (univ : Set E)) :=
    fun _ h => ⟨h.1,mem_univ _⟩
  exact ((hf.of_le (by norm_num)).comp hp.contDiffOn hm).prodMk
    (((hχ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).smul
      (((contDiffOn_spaceDerivative hT hf).comp hp.contDiffOn hm).clm_comp
        (contDiff_snd.comp contDiff_snd).contDiffOn))

omit [NormedSpace ℝ E] in

lemma continuousOn_time_label_of_lipschitz {F : Type*} [PseudoMetricSpace F]
    {α : E → ℝ → F} {J : Set ℝ} {S : Set E} {L : ℝ≥0}
    (hc : ∀ x ∈ S, ContinuousOn (α x) J)
    (hl : ∀ t ∈ J, LipschitzOnWith L (α · t) S) :
    ContinuousOn (fun z : ℝ × E => α z.2 z.1) (J ×ˢ S) := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,htime⟩ := Metric.continuousWithinAt_iff.mp (hc z.2 hz.2 z.1 hz.1) (ε/2) (by positivity)
  refine ⟨min δ (ε/(2*((L:ℝ)+1))),lt_min hδ (by positivity),?_⟩
  intro y hy hdist
  have hd₁ : dist y.1 z.1 < δ :=
    (le_max_left _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_left _ _))
  have hd₂ : dist y.2 z.2 < ε/(2*((L:ℝ)+1)) :=
    (le_max_right _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_right _ _))
  have hx : (L:ℝ)*dist y.2 z.2 < ε/2 := by
    have hh := (lt_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp hd₂
    nlinarith [dist_nonneg (x := y.2) (y := z.2)]
  exact (dist_triangle _ (α z.2 y.1) _).trans_lt
    (add_lt_add_of_le_of_lt ((hl y.1 hy.1).dist_le_mul y.2 hy.2 z.2 hz.2)
      (htime hy.1 hd₁) |>.trans_le (by linarith))

lemma hasStrictFDerivAt_time_flow {f : ℝ × E → E} {α : E → ℝ → E}
    {A : E → ℝ → (E →L[ℝ] E)} {T r : ℝ} {x₀ x : E} {t : ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ (univ : Set E)))
    (hαc : ContinuousOn (fun z : ℝ × E => α z.2 z.1) (Icc 0 T ×ˢ ball x₀ r))
    (hAc : ContinuousOn (fun z : ℝ × E => A z.2 z.1) (Icc 0 T ×ˢ ball x₀ r))
    (hαd : ∀ y ∈ ball x₀ r, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (α y) (f (s,α y s)) (Icc 0 T) s)
    (hAd : ∀ s ∈ Icc 0 T, ∀ y ∈ ball x₀ r, HasFDerivAt (α · s) (A y s) y)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ ball x₀ r) :
    HasStrictFDerivAt (fun z : ℝ × E => α z.2 z.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x) := by
  have hn : Icc 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (isOpen_ball.mem_nhds hx)
  have hni : Ioo 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hx⟩
  have hfc : ContinuousAt (fun z : ℝ × E => f (z.1,α z.2 z.1)) (t,x) := by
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

lemma withinVariationalField_bounded {f : ℝ × E → E} {T L K : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L)
    (hd : ∀ t ∈ Icc 0 T, ∀ x, ‖spaceDerivative f (t,x)‖ ≤ K)
    (χ : ContDiffBump (0 : E →L[ℝ] E)) {t : ℝ} (ht : t ∈ Icc 0 T) (z : E × (E →L[ℝ] E)) :
    ‖withinVariationalField f χ (t,z)‖ ≤ max L (K*χ.rOut) := by
  change max ‖f (t,z.1)‖ ‖χ z.2 • (spaceDerivative f (t,z.1)).comp z.2‖ ≤ _
  refine max_le ((hb t ht _).trans (le_max_left _ _)) ?_
  by_cases hz : χ z.2 = 0
  · simp only [hz,zero_smul,norm_zero]
    exact hL.trans (le_max_left _ _)
  have hnorm : ‖z.2‖ ≤ χ.rOut := by
    have hh : z.2 ∈ Metric.ball 0 χ.rOut := by rwa [← χ.support_eq]
    exact (show ‖z.2‖ < χ.rOut by simpa only [Metric.mem_ball,dist_zero_right] using hh).le
  calc
    _ = χ z.2 * ‖(spaceDerivative f (t,z.1)).comp z.2‖ := by rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖(spaceDerivative f (t,z.1)).comp z.2‖ := mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖spaceDerivative f (t,z.1)‖ * ‖z.2‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K*χ.rOut := mul_le_mul (hd t ht _) hnorm (norm_nonneg _) hK
    _ ≤ _ := le_max_right _ _
lemma exists_within_variational_flow {f : ℝ × E → E} {T L K : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E)))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L)
    (hd : ∀ t ∈ Icc 0 T, ∀ x, ‖spaceDerivative f (t,x)‖ ≤ K) (x₀ : E) :
    ∃ α : E → ℝ → E, ∃ A : E → ℝ → (E →L[ℝ] E), ∃ L' : ℝ≥0,
      (∀ x ∈ closedBall x₀ (1/2 : ℝ), α x 0 = x ∧ A x 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (A x)
          ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, α x t ∈ closedBall x₀ (L*T+1/2)) ∧
      ∀ t ∈ Icc 0 T, LipschitzOnWith L' (α · t) (closedBall x₀ (1/2 : ℝ)) ∧
        LipschitzOnWith L' (A · t) (closedBall x₀ (1/2 : ℝ)) := by
  let χ : ContDiffBump (0 : E →L[ℝ] E) :=
    ⟨Real.exp (K*T)+1,Real.exp (K*T)+2,by positivity,by linarith⟩
  let M := max L (K*χ.rOut)
  let z₀ : E × (E →L[ℝ] E) := (x₀,ContinuousLinearMap.id ℝ E)
  obtain ⟨β,L',hβ,hLip⟩ := exists_bounded_picard_flow hT.le
    (hL.trans (le_max_left L (K*χ.rOut)))
    (contDiffOn_withinVariationalField hT hf χ.contDiff)
    (fun _ ht z => withinVariationalField_bounded hL hK hb hd χ ht z) z₀
  let α : E → ℝ → E := fun x t => (β (x,ContinuousLinearMap.id ℝ E) t).1
  let A : E → ℝ → (E →L[ℝ] E) := fun x t => (β (x,ContinuousLinearMap.id ℝ E) t).2
  have hmem {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) :
      (x,ContinuousLinearMap.id ℝ E) ∈ closedBall z₀ (1/2 : ℝ) := by
    simpa only [z₀,Metric.mem_closedBall,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist x x₀)] using hx
  have hα₀ {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) : α x 0 = x :=
    congrArg Prod.fst (hβ _ (hmem hx)).1
  have hA₀ {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) : A x 0 = ContinuousLinearMap.id ℝ E :=
    congrArg Prod.snd (hβ _ (hmem hx)).1
  have hαd {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).fst
  have hAd {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (A x) (χ (A x t) • (spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).snd
  have hAbound {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ‖A x t‖ ≤ Real.exp (K*T) := by
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivWithinAt.continuousOn (fun t ht => hAd hx ht))
      (fun t ht => (hAd hx (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (δ := 1) (K := K) (ε := 0)
      (by rw [hA₀ hx]; exact ContinuousLinearMap.norm_id_le)
      (fun t ht => by
        rw [norm_smul,Real.norm_of_nonneg χ.nonneg,add_zero]
        calc
          _ ≤ ‖(spaceDerivative f (t,α x t)).comp (A x t)‖ := mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          _ ≤ ‖spaceDerivative f (t,α x t)‖ * ‖A x t‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K*‖A x t‖ := mul_le_mul_of_nonneg_right (hd t (Ico_subset_Icc_self ht) _) (norm_nonneg _)) t ht
    rw [gronwallBound_ε0,one_mul,sub_zero] at hh
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
  have hone {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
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
      have hl : LipschitzOnWith ⟨L,hL⟩ (α x) (Icc 0 T) :=
        (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
          (fun s hs => hαd hx hs) (fun s _ => by exact_mod_cast hb s (by assumption) (α x s))
      have hh := hl.dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      rw [hα₀ hx,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
      change dist (α x t) x₀ ≤ L*T+1/2
      exact (dist_triangle _ x _).trans (add_le_add
        (hh.trans (mul_le_mul_of_nonneg_left ht.2 hL)) hx)
  · intro t ht
    constructor
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_left _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_right _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))

lemma hasFDerivAt_within_variational_flow {f : ℝ × E → E}
    {x₀ : E} {r R T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E)))
    {α : E → ℝ → E} {A : E → ℝ → (E →L[ℝ] E)} {L : ℝ≥0}
    (hsol : ∀ x ∈ closedBall x₀ r, α x 0 = x ∧ A x 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (A x)
        ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, α x t ∈ closedBall x₀ R)
    (hLip : ∀ t ∈ Icc 0 T, LipschitzOnWith L (α · t) (closedBall x₀ r))
    {x : E} (hx : x ∈ ball x₀ r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (fun y => α y t) (A x t) x := by
  have hx' := ball_subset_closedBall hx
  have hdf := contDiffOn_spaceDerivative hT hf
  have hsub : Icc 0 T ×ˢ closedBall x₀ R ⊆ Icc 0 T ×ˢ (univ : Set E) :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨LD,hLD⟩ := (hdf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ R)) (isCompact_Icc.prod (isCompact_closedBall x₀ R))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ R)).bddAbove_image
    (hdf.continuousOn.mono hsub).norm
  have hLDslice (s : ℝ) (hs : s ∈ Icc 0 T) :
      LipschitzOnWith LD (spaceDerivative f ∘ (fun x => (s,x))) (closedBall x₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Function.comp_apply,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist x y)]
      using hLD.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
  let K := max 1 M
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := ((LD : ℝ)*(L : ℝ)^2)/K * (Real.exp (K*t)-1)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (div_nonneg (mul_nonneg LD.2 (sq_nonneg _)) hK.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hK.le ht.1)))
  apply hasFDerivAt_of_quadratic_bound hC
  filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
  have hxs := hsol x hx'
  have hys := hsol y hy
  have hdα (z : E) (hz : z ∈ closedBall x₀ r) (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (α z) (f (s,α z s)) (Ici s) s :=
    ((hsol z hz).2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hdA (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (A x) ((spaceDerivative f (s,α x s)).comp (A x s)) (Ici s) s :=
    (hxs.2.2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hb := variational_remainder_bound (f := fun t x => f (t,x))
    (D := fun s => spaceDerivative f (s,α x s))
    (HasDerivWithinAt.continuousOn hxs.2.2.1)
    (HasDerivWithinAt.continuousOn hys.2.2.1)
    (HasDerivWithinAt.continuousOn hxs.2.2.2.1)
    (hdα x hx') (hdα y hy) hdA
    (v := y-x) (K := K) (ε := (LD : ℝ)*(L : ℝ)^2*‖y-x‖^2)
    (by simp [hxs.1,hys.1,hxs.2.1])
    (fun s hs => (hM ⟨(s,α x s),⟨Ico_subset_Icc_self hs,hxs.2.2.2.2 s (Ico_subset_Icc_self hs)⟩,rfl⟩).trans (le_max_right _ _))
    (fun s hs => ?_)
  · have hb' := hb t ht
    apply hb'.trans_eq
    rw [gronwallBound_of_K_ne_0 hK.ne']
    dsimp [C]
    ring_nf
  · have hTaylor := taylor_bound_lipschitz_derivative
      (convex_closedBall x₀ R)
      (fun z _ => (hasFDerivAt_time_slice (hf.of_le (by norm_num)) (Ico_subset_Icc_self hs) z).differentiableAt)
      (hLDslice s (Ico_subset_Icc_self hs)) (hxs.2.2.2.2 s (Ico_subset_Icc_self hs)) (hys.2.2.2.2 s (Ico_subset_Icc_self hs))
    apply hTaylor.trans
    have hn := (hLip s (Ico_subset_Icc_self hs)).norm_sub_le hy hx'
    have hsq : ‖α y s-α x s‖^2 ≤ ((L : ℝ)*‖y-x‖)^2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _)) |>.mpr hn
    calc
      _ ≤ (LD : ℝ)*((L : ℝ)*‖y-x‖)^2 := mul_le_mul_of_nonneg_left hsq LD.2
      _ = _ := by ring

lemma flow_injOn_of_within_ode {f : ℝ × E → E}
    {x₀ : E} {r R T : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set E))) {α : E → ℝ → E}
    (hinit : ∀ x ∈ closedBall x₀ r, α x 0 = x)
    (hder : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t)
    (hrange : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc 0 T, α x t ∈ closedBall x₀ R)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Set.InjOn (fun x => α x t) (closedBall x₀ r) := by
  obtain ⟨K,hK⟩ := (hf.mono (prod_mono Subset.rfl (subset_univ (closedBall x₀ R)))).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall x₀ R))
    (isCompact_Icc.prod (isCompact_closedBall x₀ R))
  have hKslice (s : ℝ) (hs : s ∈ Icc 0 T) :
      LipschitzOnWith K (fun x => f (s,x)) (closedBall x₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist x y)]
      using hK.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hd (x : E) (hx : x ∈ closedBall x₀ r) (s : ℝ) (hs : s ∈ Ioc 0 t) :
      HasDerivWithinAt (α x) (f (s,α x s)) (Iic s) s :=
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

lemma exists_bounded_within_variational_flow {f : ℝ × E → E} {T L : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L)
    (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E)))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L) (x₀ : E) :
    ∃ α : E → ℝ → E, ∃ A : E → ℝ → (E →L[ℝ] E), ∃ L' : ℝ≥0,
      (∀ x ∈ closedBall x₀ (1/2 : ℝ), α x 0 = x ∧ A x 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (A x)
          ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, α x t ∈ closedBall x₀ (L*T+1/2)) ∧
      ∀ t ∈ Icc 0 T, LipschitzOnWith L' (α · t) (closedBall x₀ (1/2 : ℝ)) ∧
        LipschitzOnWith L' (A · t) (closedBall x₀ (1/2 : ℝ)) := by
  let χ : ContDiffBump x₀ := ⟨L*T+1,L*T+2,by positivity,by linarith⟩
  let g : ℝ × E → E := fun z => χ z.2 • f z
  have hg : ContDiffOn ℝ 2 g (Icc 0 T ×ˢ (univ : Set E)) :=
    (χ.contDiff.comp contDiff_snd).contDiffOn.smul hf
  have hgb (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) : ‖g (t,x)‖ ≤ L := by
    change ‖χ x • f (t,x)‖ ≤ L
    rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hb t ht x)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((contDiffOn_spaceDerivative hT hg).continuousOn.mono
      (prod_mono Subset.rfl (subset_univ _))).norm
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) : ‖spaceDerivative g (t,x)‖ ≤ max 0 K := by
    by_cases hx : x ∈ closedBall x₀ χ.rOut
    · exact (hK ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)
    have he : (fun y => g (t,y)) =ᶠ[𝓝 x] 0 := by
      have hn : x ∉ tsupport (χ : E → ℝ) := by rwa [χ.tsupport_eq]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change χ y • f (t,y) = 0
      simp only [hy,Pi.zero_apply,zero_smul]
    have hzero : spaceDerivative g (t,x) = 0 := by
      change fderiv ℝ (fun y => g (t,y)) x = 0
      rw [he.fderiv_eq]
      simp
    rw [hzero,norm_zero]
    exact le_max_left _ _
  obtain ⟨α,A,L',hsol,hLip⟩ := exists_within_variational_flow hT hL
    (le_max_left 0 K) hg hgb hd x₀
  have hlocal {x : E} (hx : x ∈ closedBall x₀ (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (fun y => g (t,y)) =ᶠ[𝓝 (α x t)] (fun y => f (t,y)) := by
    have hm : α x t ∈ ball x₀ χ.rIn := by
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
    have he : spaceDerivative g (t,α x t) = spaceDerivative f (t,α x t) :=
      (hlocal hx ht).fderiv_eq
    simpa only [he] using hh.2.2.2.1 t ht


lemma exists_bounded_within_volume_flow_joint {f : ℝ × E → E} {T L : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L)
    (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E)))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L)
    (hdiv : ∀ t ∈ Icc 0 T, ∀ x, LinearMap.trace ℝ E (spaceDerivative f (t,x)).toLinearMap = 0)
    (x₀ : E) :
    ∃ α : E → ℝ → E, ∃ A : E → ℝ → (E →L[ℝ] E),
      (∀ x ∈ ball x₀ (1/2 : ℝ), α x 0 = x ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasFDerivAt (fun y => α y t) (A x t) x) ∧
        (∀ t ∈ Icc 0 T, (A x t).det = 1) ∧
        ∀ t ∈ Ioo 0 T, HasStrictFDerivAt (fun z : ℝ × E => α z.2 z.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x)) ∧
      ∀ t ∈ Icc 0 T, Set.InjOn (fun x => α x t) (ball x₀ (1/2 : ℝ)) := by
  obtain ⟨α,A,L',hsol,hLip⟩ := exists_bounded_within_variational_flow hT hL hf hb x₀
  have hαc := continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.1) (fun t ht => (hLip t ht).1)
  have hAc := continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.2.1) (fun t ht => (hLip t ht).2)
  have hAd : ∀ t ∈ Icc 0 T, ∀ x ∈ ball x₀ (1/2 : ℝ), HasFDerivAt (α · t) (A x t) x :=
    fun _ ht _ hx => hasFDerivAt_within_variational_flow hT hf hsol (fun t ht => (hLip t ht).1) hx ht
  refine ⟨α,A,?_,?_⟩
  · intro x hx
    have hh := hsol x (ball_subset_closedBall hx)
    refine ⟨hh.1,hh.2.2.1,(fun t ht => hAd t ht x hx),?_,?_⟩
    · exact determinant_clm_eq_one_of_trace_zero hT.le
        (HasDerivWithinAt.continuousOn hh.2.2.2.1) hh.2.1
        (fun t ht => (hh.2.2.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (fun t ht => hdiv t (Ioo_subset_Icc_self ht) _)
    · intro t ht
      exact hasStrictFDerivAt_time_flow hf.continuousOn
        (hαc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (hAc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (fun y hy => (hsol y (ball_subset_closedBall hy)).2.2.1) hAd ht hx
  · intro t ht
    exact (flow_injOn_of_within_ode (hf.of_le (by norm_num))
      (fun x hx => (hsol x hx).1) (fun x hx => (hsol x hx).2.2.1)
      (fun x hx => (hsol x hx).2.2.2.2) ht).mono ball_subset_closedBall

end WithinFlow
lemma cutLorentz_regular_slab {E B : Field} {χ : Vec → ℝ} {T : ℝ}
    (hE : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ : Set Vec))) (hB : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hχ : ContDiff ℝ 2 χ) :
    ContDiffOn ℝ 2 (cutLorentz E B χ) (Icc 0 T ×ˢ (univ : Set Phase)) := by
  have hx : ContDiff ℝ 2 (fun p : ℝ × Phase => (p.1,p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hm : MapsTo (fun p : ℝ × Phase => (p.1,p.2.1))
      (Icc 0 T ×ˢ (univ : Set Phase)) (Icc 0 T ×ˢ (univ : Set Vec)) := fun _ hp => ⟨hp.1,mem_univ _⟩
  have hu : ContDiff ℝ 2 (fun p : ℝ × Phase => velocity p.2.2) :=
    contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
  exact hu.contDiffOn.prodMk
    ((hχ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.smul
      ((hE.comp hx.contDiffOn hm).add
        (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm))
          (mapsTo_univ _ _))))

lemma cutLorentz_bounded_slab {E B : Field} {T : ℝ} (_hT : 0 ≤ T) {x₀ : Vec}
    (hE : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Vec))) (hB : ContinuousOn B (Icc 0 T ×ˢ (univ : Set Vec)))
    (χ : ContDiffBump x₀) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ z, ‖cutLorentz E B χ (t,z)‖ ≤ L := by
  have hsub : Icc 0 T ×ˢ closedBall x₀ χ.rOut ⊆ (Icc 0 T ×ˢ (univ : Set Vec)) := fun _ hp => ⟨hp.1,mem_univ _⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((hE.norm.add hB.norm).mono hsub)
  refine ⟨max 1 M, (zero_le_one.trans (le_max_left _ _)),?_⟩
  intro t ht z
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_velocity_lt_one z.2).le.trans (le_max_left _ _)
  change ‖χ z.1 • (E (t,z.1)+cross (velocity z.2) (B (t,z.1)))‖ ≤ max 1 M
  by_cases hχ : χ z.1 = 0
  · simp only [hχ,zero_smul,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  have hz : z.1 ∈ closedBall x₀ χ.rOut := ball_subset_closedBall (by
    rw [← χ.support_eq]
    exact hχ)
  calc
    _ = χ z.1 * ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ := by
      rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ :=
      mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖E (t,z.1)‖+‖B (t,z.1)‖ := by
      have hc : ‖cross (velocity z.2) (B (t,z.1))‖ ≤ ‖B (t,z.1)‖ :=
        (norm_cross_le (velocity z.2) (B (t,z.1))).trans
          (mul_le_of_le_one_left (norm_nonneg (B (t,z.1))) (norm_velocity_lt_one z.2).le)
      exact (norm_add_le (E (t,z.1)) (cross (velocity z.2) (B (t,z.1)))).trans
        (add_le_add le_rfl hc)
    _ ≤ M := hM ⟨(t,z.1),⟨ht,hz⟩,rfl⟩
    _ ≤ _ := le_max_right _ _

lemma cross_smul_right (a b : Vec) (c : ℝ) : cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

lemma cutLorentz_eq_lorentzPhase (E B : Field) (χ : Vec → ℝ) (t : ℝ) :
    (fun z => cutLorentz E B χ (t,z)) =
      lorentzPhase (fun x => χ x • E (t,x)) (fun x => χ x • B (t,x)) := by
  ext z : 1
  simp only [cutLorentz,lorentzPhase,cross_smul_right,smul_add]

lemma trace_cutLorentz_slab {E B : Field} {χ : Vec → ℝ} {T : ℝ}
    (hE : ContDiffOn ℝ 1 E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 1 B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hχ : ContDiff ℝ 1 χ) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    LinearMap.trace ℝ Phase (spaceDerivative (cutLorentz E B χ) (t,z)).toLinearMap = 0 := by
  rw [spaceDerivative,cutLorentz_eq_lorentzPhase]
  exact trace_lorentzPhase
    ((hχ.differentiable (by norm_num)).smul (fun x => (hasFDerivAt_time_slice hE ht x).differentiableAt))
    ((hχ.differentiable (by norm_num)).smul (fun x => (hasFDerivAt_time_slice hB ht x).differentiableAt)) z

lemma exists_finite_lorentz_within_volume_flow {E B : Field} {T : ℝ} (hT : 0 < T)
    (hE : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ : Set Vec))) (z₀ : Phase) :
    ∃ α : Phase → ℝ → Phase, ∃ A : Phase → ℝ → (Phase →L[ℝ] Phase),
      (∀ z ∈ ball z₀ (1/2 : ℝ), α z 0 = z ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasFDerivAt (fun y => α y t) (A z t) z) ∧
        (∀ t ∈ Icc 0 T, (A z t).det = 1) ∧
        ∀ t ∈ Ioo 0 T, HasStrictFDerivAt (fun p : ℝ × Phase => α p.2 p.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧
      ∀ t ∈ Icc 0 T, Set.InjOn (fun z => α z t) (ball z₀ (1/2 : ℝ)) := by
  let χ : ContDiffBump z₀.1 := ⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩ := cutLorentz_bounded_slab hT.le hE.continuousOn hB.continuousOn χ
  obtain ⟨α,A,hsol,hinj⟩ := exists_bounded_within_volume_flow_joint hT hL
    (cutLorentz_regular_slab hE hB χ.contDiff) hbound
    (fun _ ht z => trace_cutLorentz_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num)) χ.contDiff ht z) z₀
  have hX {z : Phase} (hz : z ∈ ball z₀ (1/2 : ℝ)) :
      LipschitzOnWith 1 (fun t => (α z t).1) (Icc 0 T) := by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => ((hsol z hz).2.1 t ht).fst)
    intro t _
    exact_mod_cast (norm_velocity_lt_one (α z t).2).le
  have hone {z : Phase} (hz : z ∈ ball z₀ (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      χ (α z t).1 = 1 := by
    apply χ.one_of_mem_closedBall
    have hh := (hX hz).dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    simp only [(hsol z hz).1,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz' : dist z.1 z₀.1 < (1/2 : ℝ) := (le_max_left _ _).trans_lt hz
    change dist (α z t).1 z₀.1 ≤ T+1
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have heq {z : Phase} (hz : z ∈ ball z₀ (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      cutLorentz E B χ (t,α z t) = lorentzField E B (t,α z t) := by
    simp only [cutLorentz,lorentzField,lorentzPhase,hone hz ht,one_smul]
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma eqOn_of_within_ode {f : ℝ × E → E} {α β : ℝ → E} {T t₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ : Set E)))
    (hα : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (f (t,α t)) (Icc 0 T) t)
    (hβ : ∀ t ∈ Icc 0 T, HasDerivWithinAt β (f (t,β t)) (Icc 0 T) t)
    (ht₀ : t₀ ∈ Icc 0 T) (hinit : α t₀ = β t₀) : EqOn α β (Icc 0 T) := by
  have hαc := HasDerivWithinAt.continuousOn hα
  have hβc := HasDerivWithinAt.continuousOn hβ
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image (hαc.norm.add hβc.norm)
  have hαR (t : ℝ) (ht : t ∈ Icc 0 T) : α t ∈ closedBall (0 : E) R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_right (norm_nonneg (β t))).trans (hR ⟨t,ht,rfl⟩)
  have hβR (t : ℝ) (ht : t ∈ Icc 0 T) : β t ∈ closedBall (0 : E) R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_left (norm_nonneg (α t))).trans (hR ⟨t,ht,rfl⟩)
  obtain ⟨K,hK⟩ := (hf.mono (prod_mono Subset.rfl (subset_univ (closedBall (0 : E) R)))).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall (0 : E) R))
    (isCompact_Icc.prod (isCompact_closedBall (0 : E) R))
  have hKslice (t : ℝ) (ht : t ∈ Icc 0 T) :
      LipschitzOnWith K (fun x => f (t,x)) (closedBall (0 : E) R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist x y)]
      using hK.dist_le_mul (t,x) ⟨ht,hx⟩ (t,y) ⟨ht,hy⟩
  have hl : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₀.2
  have hr : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc ht₀.1 le_rfl
  have hleft : EqOn α β (Icc 0 t₀) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun t x => f (t,x)) (s := fun _ => closedBall (0 : E) R)
      (fun t ht => hKslice t (hl (Ioc_subset_Icc_self ht))) (hαc.mono hl)
      (fun t ht => ((hα t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht => hαR t (hl (Ioc_subset_Icc_self ht))) (hβc.mono hl)
      (fun t ht => ((hβ t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht => hβR t (hl (Ioc_subset_Icc_self ht))) hinit
  have hright : EqOn α β (Icc t₀ T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun t x => f (t,x)) (s := fun _ => closedBall (0 : E) R)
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

lemma contDiffOn_lorentzField_slab {E B : Field} {T : ℝ} {k : ℕ∞ω}
    (hE : ContDiffOn ℝ k E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ k B (Icc 0 T ×ˢ (univ : Set Vec))) :
    ContDiffOn ℝ k (lorentzField E B) (Icc 0 T ×ˢ (univ : Set Phase)) := by
  have hx : ContDiff ℝ k (fun z : ℝ × Phase => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hm : MapsTo (fun z : ℝ × Phase => (z.1,z.2.1))
      (Icc 0 T ×ˢ (univ : Set Phase)) (Icc 0 T ×ˢ (univ : Set Vec)) := fun _ h => ⟨h.1,mem_univ _⟩
  have hu : ContDiff ℝ k (fun z : ℝ × Phase => velocity z.2.2) :=
    contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
  exact hu.contDiffOn.prodMk ((hE.comp hx.contDiffOn hm).add
    (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm)) (mapsTo_univ _ _)))

lemma exists_lorentz_ode_on_slab {E B : Field} {T t₀ : ℝ} (hT : 0 ≤ T)
    (ht₀ : t₀ ∈ Icc 0 T) (hE : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ : Set Vec))) (z₀ : Phase) :
    ∃ α : ℝ → Phase, α t₀=z₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (lorentzField E B (t,α t)) (Icc 0 T) t := by
  let χ : ContDiffBump z₀.1 := ⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩ := cutLorentz_bounded_slab hT hE.continuousOn hB.continuousOn χ
  obtain ⟨α,hα₀,hα⟩ := exists_bounded_ode_on_Icc hT ht₀ hL
    ((cutLorentz_regular_slab hE hB χ.contDiff).of_le (by norm_num)) hbound z₀
  have hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => (α r).1)
      (velocity (α t).2) (Icc 0 T) t := fun t ht => (hα t ht).fst
  have hLip : LipschitzOnWith 1 (fun r => (α r).1) (Icc 0 T) :=
    (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hX
      (fun t _ => by exact_mod_cast (norm_velocity_lt_one (α t).2).le)
  have hone : ∀ t ∈ Icc 0 T, χ (α t).1=1 := by
    intro t ht
    apply χ.one_of_mem_closedBall
    have hdist := hLip.dist_le_mul t ht t₀ ht₀
    simp only [hα₀,NNReal.coe_one,one_mul] at hdist
    change dist (α t).1 z₀.1 ≤ T+1
    have hd : dist t t₀ ≤ T := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
    linarith
  refine ⟨α,hα₀,?_⟩
  intro t ht
  simpa only [cutLorentz,lorentzField,lorentzPhase,hone t ht,one_smul] using hα t ht

lemma exists_global_lorentz_flow_on_slab {E B : Field} {T : ℝ} (hT : 0 < T)
    (hE : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ : Set Vec))) :
    ∃ α : Phase → ℝ → Phase, ∃ A : Phase → ℝ → (Phase →L[ℝ] Phase),
      (∀ z, α z 0 = z ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasFDerivAt (α · t) (A z t) z) ∧
        (∀ t ∈ Icc 0 T, (A z t).det = 1) ∧
        ∀ t ∈ Ioo 0 T, HasStrictFDerivAt (fun p : ℝ × Phase => α p.2 p.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧
      ∀ t ∈ Icc 0 T, Function.Bijective (α · t) := by
  choose β D hβ _ using fun z₀ => exists_finite_lorentz_within_volume_flow hT hE hB z₀
  let α : Phase → ℝ → Phase := fun z => β z z
  let A : Phase → ℝ → (Phase →L[ℝ] Phase) := fun z => D z z
  have hmem (z : Phase) : z ∈ ball z (1/2 : ℝ) := mem_ball_self (by norm_num)
  have hinit (z : Phase) : α z 0 = z := (hβ z z (hmem z)).1
  have hder (z : Phase) : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t := (hβ z z (hmem z)).2.1
  have hf : ContDiffOn ℝ 1 (lorentzField E B) (Icc 0 T ×ˢ (univ : Set Phase)) :=
    contDiffOn_lorentzField_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num))
  have heq (x y : Phase) (hy : y ∈ ball x (1/2 : ℝ)) : EqOn (α y) (β x y) (Icc 0 T) :=
    eqOn_of_within_ode hf (hder y) (hβ x y hy).2.1 ⟨le_rfl,hT.le⟩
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
      change HasStrictFDerivAt (fun p : ℝ × Phase => α p.2 p.1) _ (t,z)
      apply hh.congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hmem z⟩] with p hp
      exact (heq z p.2 hp.2 (Ioo_subset_Icc_self hp.1)).symm
  · intro t ht
    constructor
    · intro x y he
      have hh := eqOn_of_within_ode hf (hder x) (hder y) ht he ⟨le_rfl,hT.le⟩
      simpa only [hinit] using hh
    · intro y
      obtain ⟨γ,hγ₀,hγ⟩ := exists_lorentz_ode_on_slab hT.le ht hE hB y
      refine ⟨γ 0,?_⟩
      exact (eqOn_of_within_ode hf (hder (γ 0)) hγ ⟨le_rfl,hT.le⟩ (hinit (γ 0)) ht).trans hγ₀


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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def timeFlowDerivative (v : E) (A : E →L[ℝ] E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod
    ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A)

lemma timeFlowDerivative_det (v : E) (A : E →L[ℝ] E) :
    (timeFlowDerivative v A).det = A.det := by
  have hh := det_time_triangular (timeFlowDerivative v A).toLinearMap (by apply LinearMap.ext; intro p; rfl)
  have he : (LinearMap.snd ℝ ℝ E).comp ((timeFlowDerivative v A).toLinearMap.comp (LinearMap.inr ℝ ℝ E)) = A.toLinearMap := by
    ext x
    simp [timeFlowDerivative]
  rwa [he] at hh

lemma inverse_timeFlowDerivative {v : E} {A : E →L[ℝ] E} (hA : A.det = 1) :
    ∃ e : (ℝ × E) ≃L[ℝ] (ℝ × E), ∃ D : E →L[ℝ] E,
      (e : (ℝ × E) →L[ℝ] (ℝ × E)) = timeFlowDerivative v A ∧ D.det = 1 ∧
      (ContinuousLinearMap.snd ℝ ℝ E).comp (e.symm : (ℝ × E) →L[ℝ] (ℝ × E)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D := by
  have hdet : (timeFlowDerivative v A).toLinearMap.det = 1 := (timeFlowDerivative_det v A).trans hA
  have hunit : IsUnit (timeFlowDerivative v A).toLinearMap.det := hdet.symm ▸ isUnit_one
  let e : (ℝ × E) ≃L[ℝ] (ℝ × E) := (LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have he : (e : (ℝ × E) →L[ℝ] (ℝ × E)) = timeFlowDerivative v A := by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.congr_fun (LinearMap.coe_equivOfIsUnitDet hunit) z
  have happ (z : ℝ × E) : e z = (z.1,z.1 • v+A z.2) := by
    rw [← ContinuousLinearEquiv.coe_coe,he]
    rfl
  have hfst (z : ℝ × E) : (e.symm z).1 = z.1 := by
    have hh := congrArg Prod.fst (e.apply_symm_apply z)
    simpa only [happ] using hh
  let D : E →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    ((e.symm : (ℝ × E) →L[ℝ] (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hD : D.det = 1 := by
    have hh := det_time_triangular (e.symm : (ℝ × E) →L[ℝ] (ℝ × E)).toLinearMap (by apply LinearMap.ext; intro z; exact hfst z)
    change (e.symm : (ℝ × E) →L[ℝ] (ℝ × E)).det = D.det at hh
    rw [ContinuousLinearEquiv.det_coe_symm,he,timeFlowDerivative_det,hA,inv_one] at hh
    exact hh.symm
  have hi : e.symm (1,v) = (1,0) := by
    apply e.injective
    simp only [e.apply_symm_apply,happ,one_smul,map_zero,add_zero]
  refine ⟨e,D,he,hD,?_⟩
  apply ContinuousLinearMap.ext
  intro p
  change (e.symm p).2 = p.1 • (-D v)+D p.2
  have hp : p = p.1 • (1,v)+(0,p.2-p.1 • v) := by
    ext <;> simp
  calc
    (e.symm p).2 = (e.symm (p.1 • (1,v)+(0,p.2-p.1 • v))).2 := congrArg (fun z => (e.symm z).2) hp
    _ = D (p.2-p.1 • v) := by
      rw [map_add,map_smul,hi]
      change p.1 • (0 : E)+(e.symm (0,p.2-p.1 • v)).2 = D (p.2-p.1 • v)
      rw [smul_zero,zero_add]
      rfl
    _ = p.1 • (-D v)+D p.2 := by simp only [map_sub,map_smul,smul_neg]; abel

omit [FiniteDimensional ℝ E] in

def inversePhase (α : E → ℝ → E) (z : ℝ × E) : E := Function.invFun (α · z.1) z.2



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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end HaarFlow

structure PhaseFlowOn (E B : Field) (T : ℝ) where
  flow : Phase → ℝ → Phase
  differential : Phase → ℝ → (Phase →L[ℝ] Phase)
  initial : ∀ z, flow z 0 = z
  ode : ∀ z t, t ∈ Icc 0 T →
    HasDerivWithinAt (flow z) (lorentzField E B (t,flow z t)) (Icc 0 T) t
  label : ∀ z t, t ∈ Icc 0 T → HasFDerivAt (flow · t) (differential z t) z
  det_one : ∀ z t, t ∈ Icc 0 T → (differential z t).det=1
  joint : ∀ z t, t ∈ Ioo 0 T → HasStrictFDerivAt (fun p : ℝ × Phase => flow p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,flow z t))).coprod
        (differential z t)) (t,z)
  bijective : ∀ t, t ∈ Icc 0 T → Function.Bijective (flow · t)

lemma exists_phaseFlowOn {E B : Field} {T : ℝ} (hT : 0 < T)
    (hE : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ : Set Vec))) :
    Nonempty (PhaseFlowOn E B T) := by
  obtain ⟨α,A,hα,hbij⟩ := exists_global_lorentz_flow_on_slab hT hE hB
  exact ⟨⟨α,A,fun z => (hα z).1,fun z => (hα z).2.1,fun z => (hα z).2.2.1,
    fun z => (hα z).2.2.2.1,fun z => (hα z).2.2.2.2,hbij⟩⟩




open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal





lemma PhaseFlowOn.inversePhase_flow {E B : Field} {T s : ℝ} (F : PhaseFlowOn E B T)
    (hs : s ∈ Icc 0 T) (z : Phase) : inversePhase F.flow (s,F.flow z s) = z :=
  Function.leftInverse_invFun (F.bijective s hs).1 z

lemma PhaseFlowOn.flow_inversePhase {E B : Field} {T s : ℝ} (F : PhaseFlowOn E B T)
    (hs : s ∈ Icc 0 T) (z : Phase) : F.flow (inversePhase F.flow (s,z)) s = z :=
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

lemma deriv_time_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ × Vec → W} {t : ℝ} {x : Vec} (hG : DifferentiableAt ℝ G (t,x)) :
    deriv (fun r => G (r,x)) t = fderiv ℝ G (t,x) (1,0) :=
  (hG.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

lemma spatialPartial_time_slice {G : ℝ × Vec → ℝ} {t : ℝ} {x : Vec}
    (hG : DifferentiableAt ℝ G (t,x)) (i : Fin 3) :
    spatialPartial (fun y => G (t,y)) x i = fderiv ℝ G (t,x) (0,basis i) := by
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i))
    (hG.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv











lemma continuousOn_integral_uniform_support
    {H W : Type*} [TopologicalSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W}
    (hK : IsCompact K) (hF : ContinuousOn F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    ContinuousOn (fun x => ∫ v : Vec, F (x,v)) U := by
  have h := continuousOn_convolution_right_with_param_comp
    (μ := (volume : Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
    (v := fun _ : H => (0 : Vec)) continuousOn_const (g := fun x v => F (x,v))
    hK (fun x v hx hv => hzero x hx v hv) (locallyIntegrable_const (1 : ℝ)) hF
  have hn (x : H) : convolution (fun _ : Vec => (1 : ℝ)) (fun v => F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v : Vec, F (x,v) := by
    simp only [convolution_def, zero_sub, ContinuousLinearMap.lsmul_apply, one_smul]
    exact integral_neg_eq_self (fun v : Vec => F (x,v)) volume
  simpa only [hn] using h











lemma integral_mul_divergence {F : Vec → Vec} {g : Vec → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x, g x * divergence F x) = -(∫ x, fderiv ℝ g x (F x)) := by
  have hFi (i : Fin 3) : ContDiff ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF
  have hI (i : Fin 3) : Integrable (fun x => g x * spatialPartial (fun y => F y i) x i) :=
    (hg.continuous.mul (((hFi i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hJ (i : Fin 3) : Integrable (fun x => F x i * spatialPartial g x i) :=
    ((hFi i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basis i)).mul_left
  simp only [divergence, Finset.mul_sum]
  conv_rhs => enter [1,2,x]; rw [clm_sum_basis]
  change (∫ x, ∑ i : Fin 3, g x * spatialPartial (fun y => F y i) x i) =
    -(∫ x, ∑ i : Fin 3, F x i * spatialPartial g x i)
  rw [integral_finsetSum _ (fun i _ => hI i), integral_finsetSum _ (fun i _ => hJ i)]
  simp_rw [mul_comm (g _) (spatialPartial _ _ _)]
  have he (i : Fin 3) : (∫ x, spatialPartial (fun y => F y i) x i * g x) =
      -(∫ x, F x i * spatialPartial g x i) := by
    have hh := integral_mul_spatialPartial (hFi i) hg hc i
    linarith
  simp only [he, Finset.sum_neg_distrib]














end RVM

end

open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace RVM



lemma continuous_divergence {F : Vec → Vec} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  unfold divergence spatialPartial
  apply continuous_finsetSum
  intro i _
  have hi : ContDiff ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF
  exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const







def particleMoment {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Particle) (w : Vec → W) (p : ℝ × Vec) : W :=
  ∫ v : Vec, f (p.1,p.2,v) • w v











lemma integral_lorentz_derivative_zero {g : Vec → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (E B : Vec) :
    (∫ v : Vec, fderiv ℝ g v (E + cross (velocity v) B)) = 0 := by
  have h := integral_mul_divergence (contDiff_lorentz E B) hg hc
  simp only [divergence_lorentz,mul_zero,integral_zero] at h
  linarith

lemma particle_number_balance_param
    {U : Set (ℝ × Vec)} {K : Set Vec} {F : (ℝ × Vec) × Vec → ℝ}
    {p : ℝ × Vec} (E B : Vec)
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    fderiv ℝ (fun y => ∫ v : Vec, F (y,v)) p (1,0) +
      ∑ i : Fin 3, fderiv ℝ (fun y => ∫ v : Vec, velocity v i * F (y,v)) p (0,basis i) =
      ∫ v : Vec, fderiv ℝ F (p,v) ((1,velocity v), E + cross (velocity v) B) := by
  have hdiff (v : Vec) : DifferentiableAt ℝ F (p,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)
  have hs : ContDiff ℝ 1 (fun v : Vec => F (p,v)) := by
    apply contDiffOn_univ.mp
    exact hF.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun v _ => ⟨hp,mem_univ v⟩)
  have hc : HasCompactSupport (fun v : Vec => F (p,v)) :=
    compactSupport_of_zero_off hK (hzero p hp)
  have hvel (i : Fin 3) : ContDiff ℝ 1 (fun v => velocity v i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_velocity
  have hint : Integrable (fun v : Vec => fderiv ℝ F (p,v) ((1,0),0)) := by
    simpa only [one_mul] using integrable_param_fderiv_apply_weight hU hK hp hF
      (continuous_const (y := (1:ℝ))) hzero (((1:ℝ),(0:Vec)),(0:Vec))
  have hint' (i : Fin 3) := integrable_param_fderiv_apply_weight hU hK hp hF
    (hvel i).continuous hzero (((0:ℝ),basis i),(0:Vec))
  have hintK : Integrable (fun v : Vec => fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B)) := by
    have hd : Continuous (fun v : Vec => fderiv ℝ F (p,v)) :=
      (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨hp,mem_univ _⟩)
    apply (hd.clm_apply (continuous_const.prodMk (contDiff_lorentz (k := 1) E B).continuous)).integrable_of_hasCompactSupport
    apply compactSupport_of_zero_off (compactSupport_param_fderiv hU hK hp hzero)
    intro v hv
    rw [image_eq_zero_of_notMem_tsupport hv,zero_apply]
  have hK0 : (∫ v : Vec, fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B)) = 0 := by
    simpa only [fderiv_velocity_slice (hdiff _)] using integral_lorentz_derivative_zero hs hc E B
  have he (v : Vec) : fderiv ℝ F (p,v) ((1,velocity v),E + cross (velocity v) B) =
      fderiv ℝ F (p,v) ((1,0),0) +
        (∑ i : Fin 3, velocity v i * fderiv ℝ F (p,v) ((0,basis i),0)) +
        fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B) := by
    rw [clm_spacetime_velocity_split]
    congr 1
    symm
    have h := clm_spacetime_velocity_split (fderiv ℝ F (p,v)) (0:Vec) (E + cross (velocity v) B)
    have h' : fderiv ℝ F (p,v) ((1,0),E + cross (velocity v) B) =
        fderiv ℝ F (p,v) ((1,0),0) + fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B) := by
      rw [← map_add]; congr 1; ext <;> simp
    simp only [PiLp.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at h
    linarith
  rw [fderiv_integral_uniform_support_apply hU hK hp hF hzero]
  simp_rw [fderiv_weighted_integral_uniform_support_apply hU hK hp hF (hvel _) hzero]
  rw [← integral_finsetSum _ (fun i _ => hint' i), ← integral_add hint
    (integrable_finsetSum Finset.univ (fun i _ => hint' i))]
  calc
    _ = (∫ v : Vec, fderiv ℝ F (p,v) ((1,0),0) +
      ∑ i : Fin 3, velocity v i * fderiv ℝ F (p,v) ((0,basis i),0)) +
       (∫ v : Vec, fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B)) := by rw [hK0,add_zero]
    _ = _ := by
      calc
        _ = ∫ v : Vec, (fderiv ℝ F (p,v) ((1,0),0) +
          ∑ i : Fin 3, velocity v i * fderiv ℝ F (p,v) ((0,basis i),0)) +
            fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B) :=
          (integral_add (hint.add (integrable_finsetSum Finset.univ (fun i _ => hint' i))) hintK).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with v
          exact (he v).symm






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
abbrev Sphere := sphere (0 : Vec) 1
abbrev sphereMeasure : Measure Sphere := (volume : Measure Vec).toSphere

lemma integral_radial_measure {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℝ → W) :
    (∫ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow 2) = ∫ r in Ioi (0 : ℝ), r^2 • f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^2) • f r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change (r^2).toNNReal • f r = r^2 • f r
    rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

lemma integrable_polar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Vec → W} (hf : Integrable f) :
    Integrable (fun p : Sphere × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
  have h := (volume : Measure Vec).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)
    (g := fun p => f (((homeomorphUnitSphereProd Vec).symm p).1))
  simp only [Function.comp_def,Homeomorph.symm_apply_apply] at h
  have hi : Integrable (fun z : ({0}ᶜ : Set Vec) => f z.1) (volume.comap Subtype.val) := by
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have := h.mp hi
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,finrank_euclideanSpace_fin,
    Nat.reduceSub] using this

lemma integral_polar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Vec → W} (hf : Integrable f) :
    (∫ y : Vec, f y) = ∫ n : Sphere, ∫ r in Ioi (0 : ℝ), r^2 • f (r • n.1) ∂volume ∂sphereMeasure := by
  calc
    _ = ∫ z : ({0}ᶜ : Set Vec), f z.1 ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ p : Sphere × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
        ∂sphereMeasure.prod (Measure.volumeIoiPow 2) := by
      have h := (volume : Measure Vec).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)
        (fun p => f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫ n : Sphere, ∫ r : Ioi (0 : ℝ), f (r.1 • n.1) ∂Measure.volumeIoiPow 2
        ∂sphereMeasure := integral_prod _ (integrable_polar hf)
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun n => integral_radial_measure (fun r => f (r • n.1)))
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

def coneArgument (T ε : ℝ) (x₀ : Vec) (p : ℝ × Vec) : ℝ :=
  ((T-p.1)^2 - ‖p.2-x₀‖^2)/ε

def coneCutoff (T ε : ℝ) (x₀ : Vec) (p : ℝ × Vec) : ℝ :=
  Real.smoothTransition (coneArgument T ε x₀ p)

lemma contDiff_coneArgument (T ε : ℝ) (x₀ : Vec) {k : ℕ∞} :
    ContDiff ℝ k (coneArgument T ε x₀) :=
  ((contDiff_const.sub contDiff_fst).pow 2 |>.sub
    ((contDiff_snd.sub contDiff_const).norm_sq ℝ)).div_const ε

lemma contDiff_coneCutoff (T ε : ℝ) (x₀ : Vec) {k : ℕ∞} :
    ContDiff ℝ k (coneCutoff T ε x₀) :=
  Real.smoothTransition.contDiff.comp (contDiff_coneArgument T ε x₀)

lemma deriv_transition_nonneg (u : ℝ) : 0 ≤ deriv Real.smoothTransition u :=
  Real.smoothTransition.monotone.deriv_nonneg

lemma deriv_transition_zero_neg {u : ℝ} (hu : u < 0) :
    deriv Real.smoothTransition u = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hu] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le
  rw [he.deriv_eq,deriv_const]

lemma coneArgument_fderiv (T ε : ℝ) (x₀ : Vec) (p v : ℝ × Vec) :
    fderiv ℝ (coneArgument T ε x₀) p v =
      (-2*(T-p.1)*v.1 - 2*⟪p.2-x₀,v.2⟫)/ε := by
  have hd := (((hasFDerivAt_const T p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).pow 2).sub
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub (hasFDerivAt_const x₀ p)).norm_sq)
  have hh := hd.const_smul ε⁻¹
  have he : (fun y => ε⁻¹ • (((T-y.1)^2)-‖y.2-x₀‖^2)) = coneArgument T ε x₀ := by
    ext y
    simp [coneArgument,div_eq_mul_inv,mul_comm]
  change HasFDerivAt (fun y => ε⁻¹ • ((T-y.1)^2-‖y.2-x₀‖^2)) _ p at hh
  rw [he] at hh
  rw [hh.fderiv]
  simp [smul_eq_mul, div_eq_mul_inv, inner_sub_left]
  ring

lemma coneCutoff_fderiv (T ε : ℝ) (x₀ : Vec) (p v : ℝ × Vec) :
    fderiv ℝ (coneCutoff T ε x₀) p v =
      deriv Real.smoothTransition (coneArgument T ε x₀ p) *
        ((-2*(T-p.1)*v.1-2*⟪p.2-x₀,v.2⟫)/ε) := by
  have hθ := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hg := (contDiff_coneArgument T ε x₀ (k := 1)).differentiable (by simp)
  have hh := (hθ (coneArgument T ε x₀ p)).hasDerivAt.comp_hasFDerivAt p (hg p).hasFDerivAt
  change HasFDerivAt (coneCutoff T ε x₀) _ p at hh
  rw [hh.fderiv]
  simpa [smul_eq_mul] using congrArg
    (fun c : ℝ => deriv Real.smoothTransition (coneArgument T ε x₀ p) * c)
    (coneArgument_fderiv T ε x₀ p v)

lemma coneArgument_neg_outside {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 T)
    {x x₀ : Vec} (hx : x ∉ closedBall x₀ T) : coneArgument T ε x₀ (t,x) < 0 := by
  have hr : T < ‖x-x₀‖ := by simpa [mem_closedBall,dist_eq_norm] using hx
  dsimp [coneArgument]
  apply div_neg_of_neg_of_pos _ hε
  have hR : 0 ≤ T-t := sub_nonneg.mpr ht.2
  have he : T-t < ‖x-x₀‖ := lt_of_le_of_lt (sub_le_self _ ht.1) hr
  nlinarith [sq_lt_sq₀ hR (norm_nonneg (x-x₀)) |>.mpr he]

lemma coneCutoff_zero_outside {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 T)
    {x x₀ : Vec} (hx : x ∉ closedBall x₀ T) : coneCutoff T ε x₀ (t,x) = 0 :=
  Real.smoothTransition.zero_of_nonpos (coneArgument_neg_outside hε ht hx).le

def coneShellFlux (s : Solution) (T ε : ℝ) (x₀ : Vec) (p : ℝ × Vec) : ℝ :=
  (2/ε)*deriv Real.smoothTransition (coneArgument T ε x₀ p) *
    ((T-p.1)*totalEnergy s p + ⟪p.2-x₀,totalFlux s p⟫)










lemma deriv_transition_zero_gt_one {u : ℝ} (hu : 1 < u) :
    deriv Real.smoothTransition u = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact Real.smoothTransition.one_of_one_le hv.le
  rw [he.deriv_eq,deriv_const]

def radialConeWeight (R ε r : ℝ) : ℝ :=
  (2*r/ε)*deriv Real.smoothTransition ((R^2-r^2)/ε)

lemma continuous_radialConeWeight (R ε : ℝ) : Continuous (radialConeWeight R ε) := by
  have hθ := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  exact ((continuous_const.mul continuous_id).div_const ε).mul
    (hθ.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε))

lemma radialConeWeight_nonneg {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (R : ℝ) :
    0 ≤ radialConeWeight R ε r :=
  mul_nonneg (by positivity) (deriv_transition_nonneg _)

lemma deriv_radial_cone (R ε r : ℝ) :
    HasDerivAt (fun z => Real.smoothTransition ((R^2-z^2)/ε))
      (-radialConeWeight R ε r) r := by
  have hθ := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hh := (hθ _).hasDerivAt.comp r
    (((hasDerivAt_const r (R^2)).sub ((hasDerivAt_id r).pow 2)).div_const ε)
  convert! hh using 1
  simp only [radialConeWeight,Pi.sub_apply,id_eq,Pi.pow_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub]
  ring

lemma radialConeWeight_mass {R : ℝ} (hR : 0 ≤ R) (ε : ℝ) :
    (∫ r in 0..R, radialConeWeight R ε r) = Real.smoothTransition (R^2/ε) := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε)).continuousOn
    (fun r _ => deriv_radial_cone R ε r)
    ((continuous_radialConeWeight R ε).neg.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_neg] at hf
  simp only [Function.comp_def,Pi.sub_apply,Pi.pow_apply,id_eq,sub_self,zero_div,Real.smoothTransition.zero,zero_sub,zero_pow (by norm_num : 2 ≠ 0),sub_zero] at hf
  linarith

lemma radialConeWeight_local {R ε δ r : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεδ : ε < R*δ) (hr : r ∈ Icc 0 R) (hfar : δ ≤ R-r) :
    radialConeWeight R ε r = 0 := by
  have ha : 1 < (R^2-r^2)/ε := by
    apply (lt_div_iff₀ hε).mpr
    have hh : ε < R*(R-r) := hεδ.trans_le (mul_le_mul_of_nonneg_left hfar hR.le)
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  simp [radialConeWeight,deriv_transition_zero_gt_one ha]

lemma radialConeWeight_tendsto {R : ℝ} (hR : 0 < R) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 R)) :
    Filter.Tendsto (fun ε => ∫ r in 0..R, radialConeWeight R ε r * F r)
      (𝓝[>] (0 : ℝ)) (𝓝 (F R)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ,hδ,hclose⟩ := (Metric.continuousWithinAt_iff.mp (hF R ⟨hR.le,le_rfl⟩))
    (η/2) (by positivity)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < min (R^2) (R*δ) := by
    apply Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < min (R^2) (R*δ)))
    intro ε hε
    exact hε
  filter_upwards [hev] with ε hε
  have hw : ContinuousOn (radialConeWeight R ε) (Icc 0 R) := (continuous_radialConeWeight R ε).continuousOn
  have hwI := (continuous_radialConeWeight R ε).intervalIntegrable (μ := volume) 0 R
  have hFI : IntervalIntegrable (fun r => radialConeWeight R ε r * F r) volume 0 R :=
    (hw.mul hF).intervalIntegrable_of_Icc (μ := volume) hR.le
  have hm : (∫ r in 0..R, radialConeWeight R ε r) = 1 := by
    rw [radialConeWeight_mass hR.le]
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using (lt_of_lt_of_le hε.2 (min_le_left _ _)).le)
  have heq : (∫ r in 0..R, radialConeWeight R ε r * F r) - F R =
      ∫ r in 0..R, radialConeWeight R ε r * (F r-F R) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hFI (hwI.mul_const _),intervalIntegral.integral_mul_const,hm,one_mul]
  have hb : ‖∫ r in 0..R, radialConeWeight R ε r * (F r-F R)‖ ≤ η/2 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hR.le
      (g := fun r => radialConeWeight R ε r * (η/2)) (μ := volume)
      (ae_of_all _ (fun r hr => show ‖radialConeWeight R ε r * (F r-F R)‖ ≤
          radialConeWeight R ε r * (η/2) from by
        have hr' : r ∈ Icc 0 R := ⟨hr.1.le,hr.2⟩
        have hp := radialConeWeight_nonneg hε.1 hr'.1 R
        by_cases hd : δ ≤ R-r
        · rw [radialConeWeight_local hR hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _)) hr' hd]
          simp
        · have hd' : dist r R < δ := by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2)]
            linarith
          have hc := hclose hr' hd'
          rw [Real.dist_eq] at hc
          simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left hc.le hp)) (hwI.mul_const _)
    simpa only [intervalIntegral.integral_mul_const,hm,one_mul] using hh
  rw [dist_eq_norm,heq]
  exact hb.trans_lt (by linarith)

lemma sphere_norm (n : Sphere) : ‖n.1‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using n.2





lemma radialConeWeight_zero_above {R ε r : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hr : R < r) :
    radialConeWeight R ε r = 0 := by
  have ha : (R^2-r^2)/ε < 0 := by
    apply div_neg_of_neg_of_pos _ hε
    nlinarith [sq_lt_sq₀ hR (hR.trans hr.le) |>.mpr hr]
  simp [radialConeWeight,deriv_transition_zero_neg ha]

lemma radialConeWeight_integral_Ioi {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (F : ℝ → ℝ) :
    (∫ r in Ioi 0, radialConeWeight R ε r * F r) =
      ∫ r in 0..R, radialConeWeight R ε r * F r := by
  rw [intervalIntegral.integral_of_le hR]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro r hr
  have hrr : R < r := by
    by_contra hn
    exact hr.2 ⟨hr.1,not_lt.mp hn⟩
  rw [radialConeWeight_zero_above hR hε hrr,zero_mul]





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

lemma continuous_dot : Continuous (fun p : Vec × Vec => dot p.1 p.2) := by
  simp only [dot_eq_inner]
  exact continuous_fst.inner continuous_snd

def ballCutoff (R ε : ℝ) (x : Vec) : ℝ :=
  Real.smoothTransition ((R^2-‖x‖^2)/ε)

lemma contDiff_ballCutoff (R ε : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (ballCutoff R ε) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const ε)

lemma ballCutoff_fderiv (R ε : ℝ) (x h : Vec) :
    fderiv ℝ (ballCutoff R ε) x h =
      -(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x h := by
  have hθ := (Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)
  have hi := ((hasFDerivAt_const (R^2) x).sub ((hasFDerivAt_id x).norm_sq)).const_smul ε⁻¹
  have harg : (fun y : Vec => ε⁻¹ • (R^2-‖y‖^2)) =
      (fun y : Vec => (R^2-‖y‖^2)/ε) := by
    ext y
    simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
  change HasFDerivAt (fun y : Vec => ε⁻¹ • (R^2-‖y‖^2)) _ x at hi
  rw [harg] at hi
  have hh := (hθ _).hasDerivAt.comp_hasFDerivAt x hi
  change HasFDerivAt (ballCutoff R ε) _ x at hh
  rw [hh.fderiv]
  simp [smul_eq_mul,div_eq_mul_inv,← dot_eq_inner]
  ring

lemma ballCutoff_zero {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) {x : Vec}
    (hx : x ∉ closedBall (0:Vec) R) : ballCutoff R ε x=0 := by
  have hh := coneCutoff_zero_outside hε (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,hR⟩) hx
  simpa only [coneCutoff,coneArgument,ballCutoff,sub_zero] using hh

lemma ballCutoff_compact {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    HasCompactSupport (ballCutoff R ε) :=
  compactSupport_of_zero_off (isCompact_closedBall (0:Vec) R) (fun _ hx => ballCutoff_zero hR hε hx)

lemma ballCutoff_tendsto {R : ℝ} {x : Vec} (hR : 0<R) :
    Tendsto (fun ε => ballCutoff R ε x) (𝓝[>] (0:ℝ))
      (𝓝 ((ball (0:Vec) R).indicator (fun _ => (1:ℝ)) x)) := by
  by_cases hxr : ‖x‖<R
  · rw [indicator_of_mem (by simpa only [mem_ball_zero_iff] using hxr)]
    have hsq : 0<R^2-‖x‖^2 := by nlinarith [norm_nonneg x]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hsq] with ε hε
    symm
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using hε.2.le)
  · have hrx : R≤‖x‖ := le_of_not_gt hxr
    rw [indicator_of_notMem (by simpa only [mem_ball_zero_iff] using hxr)]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    symm
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hε.le
    nlinarith [norm_nonneg x]

lemma ballCutoff_integral_tendsto {R : ℝ} (hR : 0<R) {F : Vec → ℝ}
    (hF : Continuous F) :
    Tendsto (fun ε => ∫ x, ballCutoff R ε x * F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R, F x)) := by
  have hh : Tendsto (fun ε => ∫ x, ballCutoff R ε x * F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, (ball (0:Vec) R).indicator F x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0:Vec) R).indicator (fun x => ‖F x‖))
    · exact Eventually.of_forall (fun ε => ((contDiff_ballCutoff R ε (k:=1)).continuous.mul hF).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [] with x
      by_cases hx : x ∈ closedBall (0:Vec) R
      · rw [indicator_of_mem hx,norm_mul,ballCutoff,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      · rw [indicator_of_notMem hx,ballCutoff_zero hR.le hε hx,zero_mul,norm_zero]
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (hF.norm.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R))
    · filter_upwards [] with x
      have ht := (ballCutoff_tendsto (x:=x) hR).mul_const (F x)
      convert ht using 1
      by_cases hx : x ∈ ball (0:Vec) R <;> simp [hx]
  simpa only [integral_indicator measurableSet_ball] using hh

lemma ballCutoff_divergence {R ε : ℝ} (hR : 0≤R) (hε : 0<ε)
    {F : Vec → Vec} (hF : ContDiff ℝ 1 F) :
    (∫ x, ballCutoff R ε x * divergence F x) =
      ∫ x, (2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x) := by
  rw [integral_mul_divergence hF (contDiff_ballCutoff R ε) (ballCutoff_compact hR hε),← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ballCutoff_fderiv]
  ring

lemma ballShell_polar {R ε : ℝ} (hR : 0≤R) (hε : 0<ε)
    {F : Vec → Vec} (hF : ContDiff ℝ 1 F) :
    (∫ x : Vec, (2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)) =
      ∫ r in 0..R, radialConeWeight R ε r *
        (∫ n : Sphere, r^2*dot n.1 (F (r • n.1)) ∂sphereMeasure) := by
  let G : Vec → ℝ := fun x => (2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)
  have hG : Continuous G := by
    exact (continuous_const.mul (((Real.smoothTransition.contDiff (n:=2)).continuous_deriv
      (by simp)).comp ((continuous_const.sub (continuous_id.norm.pow 2)).div_const ε))).mul
      (continuous_dot.comp (continuous_id.prodMk hF.continuous))
  have hK : HasCompactSupport G := by
    apply compactSupport_of_zero_off (isCompact_closedBall (0:Vec) R)
    intro x hx
    have hr : R<‖x‖ := by simpa only [mem_closedBall_zero_iff,not_le] using hx
    have harg : (R^2-‖x‖^2)/ε<0 := by
      apply div_neg_of_neg_of_pos _ hε
      nlinarith [norm_nonneg x]
    simp [G,deriv_transition_zero_neg harg]
  have he (r : ℝ) (n : Sphere) : r^2 • G (r • n.1) =
      radialConeWeight R ε r * (r^2*dot n.1 (F (r • n.1))) := by
    have hn : ‖r • n.1‖^2=r^2 := by simp [norm_smul,Real.norm_eq_abs,sq_abs]
    simp only [G,hn,radialConeWeight,dot_smul_left,smul_eq_mul]
    ring
  change (∫ x : Vec, G x) = _
  rw [integral_polar (hG.integrable_of_hasCompactSupport hK)]
  simp_rw [he,radialConeWeight_integral_Ioi hR hε]
  have hc : Continuous (fun p : ℝ × Sphere => radialConeWeight R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1 • p.2.1)))) :=
    ((continuous_radialConeWeight R ε).comp continuous_fst).mul
      ((continuous_fst.pow 2).mul (continuous_dot.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))))
  have hi : Integrable (fun p : ℝ × Sphere => radialConeWeight R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1 • p.2.1))))
      ((volume.restrict (uIoc 0 R)).prod sphereMeasure) := by
    let : IsFiniteMeasure sphereMeasure := inferInstance
    let : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod sphereMeasure) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod sphereMeasure)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi]
  apply intervalIntegral.integral_congr
  intro r _
  exact integral_const_mul _ _

lemma divergence_ball {R : ℝ} (hR : 0<R) {F : Vec → Vec} (hF : ContDiff ℝ 1 F) :
    (∫ x in ball (0:Vec) R, divergence F x) =
      ∫ n : Sphere, R^2*dot n.1 (F (R • n.1)) ∂sphereMeasure := by
  have hc : Continuous (fun p : ℝ × Sphere => p.1^2*dot p.2.1 (F (p.1 • p.2.1))) :=
    (continuous_fst.pow 2).mul (continuous_dot.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))))
  have hh : Continuous (fun r => ∫ n : Sphere, r^2*dot n.1 (F (r • n.1)) ∂sphereMeasure) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
    intro r n _ hn
    exact (hn (mem_univ n)).elim
  have hleft := ballCutoff_integral_tendsto hR (continuous_divergence hF)
  have hright := radialConeWeight_tendsto hR hh.continuousOn
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [ballCutoff_divergence hR.le hε hF,ballShell_polar hR.le hε hF]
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

lemma hasFDerivAt_integral_sphere
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × Vec → W} (hF : ContDiff ℝ 1 F) (p : H) :
    HasFDerivAt (fun x => ∫ n : Sphere, F (x,n.1) ∂sphereMeasure)
      (∫ n : Sphere, (fderiv ℝ F (p,n.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
        ∂sphereMeasure) p := by
  let D : H × Sphere → H →L[ℝ] W := fun z =>
    (fderiv ℝ F (z.1,z.2.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
  have hD : Continuous D := by
    exact ((hF.continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall p 1) (bound:=fun _ => C) (F':=fun x n => D (x,n))
    (closedBall_mem_nhds p (by norm_num))
  · exact Eventually.of_forall (fun x => (hF.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun n x hx => hC _ ⟨(x,n),⟨hx,mem_univ n⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun n x _ => (hF.differentiable (by simp) (x,n.1)).hasFDerivAt.comp x
      (by convert (hasFDerivAt_id x).prodMk (hasFDerivAt_const n.1 x) using 1 <;> rfl))

lemma continuous_integral_sphere
    {H W : Type*} [TopologicalSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : H × Vec → W} (hF : Continuous F) :
    Continuous (fun x => ∫ n : Sphere, F (x,n.1) ∂sphereMeasure) := by
  have hc : Continuous (fun p : H × Sphere => F (p.1,p.2.1)) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
  intro x n _ hn
  exact (hn (mem_univ n)).elim

lemma contDiff_integral_sphere_nat
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    (k : ℕ) : ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × Vec → W}, ContDiff ℝ k F →
      ContDiff ℝ k (fun x => ∫ n : Sphere, F (x,n.1) ∂sphereMeasure) := by
  induction k with
  | zero =>
    intro W _ _ _ F hF
    exact contDiff_zero.mpr (continuous_integral_sphere hF.continuous)
  | succ k ih =>
    intro W _ _ _ F hF
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos k)
    let D : H × Vec → H →L[ℝ] W := fun z =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H Vec)
    have hD : ContDiff ℝ k D :=
      ((contDiff_succ_iff_fderiv.mp hF).2.2).clm_comp contDiff_const
    have he : fderiv ℝ (fun x => ∫ n : Sphere, F (x,n.1) ∂sphereMeasure) =
        (fun x => ∫ n : Sphere, D (x,n.1) ∂sphereMeasure) := by
      funext x
      exact (hasFDerivAt_integral_sphere hF1 x).fderiv
    rw [show (↑(k+1) : ℕ∞ω) = ↑k+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_integral_sphere hF1 x).differentiableAt,?_,?_⟩
    · simp
    · rw [he]
      exact ih hD

lemma contDiff_integral_sphere
    {H : Type} {W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × Vec → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ n : Sphere, F (x,n.1) ∂sphereMeasure) := by
  rw [contDiff_infty]
  intro k
  exact contDiff_integral_sphere_nat k (contDiff_infty.mp hF k)

def sphereSum (g : Vec → ℝ) (p : ℝ × Vec) : ℝ :=
  ∫ n : Sphere, g (p.2+p.1 • n.1) ∂sphereMeasure

lemma contDiff_sphereSum {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (sphereSum g) := by
  apply contDiff_integral_sphere (F:=fun p : (ℝ × Vec) × Vec => g (p.1.2+p.1.1 • p.2))
  exact hg.comp ((contDiff_snd.comp contDiff_fst).add
    ((contDiff_fst.comp contDiff_fst).smul contDiff_snd))

lemma sphereSum_radial_deriv {g : Vec → ℝ} (hg : ContDiff ℝ 1 g) (x : Vec) (r : ℝ) :
    HasDerivAt (fun t => sphereSum g (t,x))
      (∫ n : Sphere, fderiv ℝ g (x+r • n.1) n.1 ∂sphereMeasure) r := by
  let F : ℝ × Vec → ℝ := fun p => g (x+p.1 • p.2)
  have hF : ContDiff ℝ 1 F := hg.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))
  have hd := (hasFDerivAt_integral_sphere hF r).hasDerivAt
  have hDa (n : Sphere) : ((fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) 1 = fderiv ℝ g (x+r • n.1) n.1 := by
    have hfst : HasFDerivAt (fun p : ℝ × Vec => p.1)
        (ContinuousLinearMap.fst ℝ ℝ Vec) (r,n.1) := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun p : ℝ × Vec => p.2)
        (ContinuousLinearMap.snd ℝ ℝ Vec) (r,n.1) := hasFDerivAt_snd
    have hi := (hasFDerivAt_const x (r,n.1)).add (hfst.smul hsnd)
    have he := ((hg.differentiable (by simp)) (x+r • n.1)).hasFDerivAt.comp (r,n.1) hi
    change HasFDerivAt F _ (r,n.1) at he
    rw [he.fderiv]
    simp
  have hc : Continuous (fun n : Sphere => (fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_subtype_val)).clm_comp continuous_const
  rw [ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) 1] at hd
  simp_rw [hDa] at hd
  exact hd

lemma integral_ball_polar {g : Vec → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0≤R) :
    (∫ x in ball (0:Vec) R, g x) =
      ∫ r in 0..R, r^2*sphereSum g (r,0) := by
  have hi : Integrable ((ball (0:Vec) R).indicator g) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((hg.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball,integral_polar hi]
  have he (n : Sphere) : (∫ r in Ioi (0:ℝ), r^2 • (ball (0:Vec) R).indicator g (r • n.1)) =
      ∫ r in 0..R, r^2*g (r • n.1) := by
    have hf : ∀ r ∈ Ioi (0:ℝ), r^2 • (ball (0:Vec) R).indicator g (r • n.1) =
        (Ioo (0:ℝ) R).indicator (fun r => r^2*g (r • n.1)) r := by
      intro r hr
      change 0 < r at hr
      have hn : ‖r • n.1‖=r := by simp [norm_smul,abs_of_pos hr]
      by_cases hh : r<R
      · rw [indicator_of_mem (show r • n.1 ∈ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r ∈ Ioo (0:ℝ) R from ⟨hr,hh⟩),smul_eq_mul]
      · rw [indicator_of_notMem (show r • n.1 ∉ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) R from fun h => hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hR]
  simp_rw [he]
  have hc : Continuous (fun p : ℝ × Sphere => p.1^2*g (p.1 • p.2.1)) :=
    (continuous_fst.pow 2).mul (hg.comp (continuous_fst.smul
      (continuous_subtype_val.comp continuous_snd)))
  have hi2 : Integrable (fun p : ℝ × Sphere => p.1^2*g (p.1 • p.2.1))
      ((volume.restrict (uIoc 0 R)).prod sphereMeasure) := by
    let : IsFiniteMeasure sphereMeasure := inferInstance
    let : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod sphereMeasure) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod sphereMeasure)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [sphereSum,zero_add]
  exact integral_const_mul _ _

def laplace (g : Vec → ℝ) : Vec → ℝ := divergence (gradient g)

lemma contDiff_gradient {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (gradient g) := by
  exact (InnerProductSpace.toDual ℝ Vec).symm.contDiff.comp
    (contDiff_infty_iff_fderiv.mp hg).2

lemma continuous_laplace {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (laplace g) :=
  continuous_divergence ((contDiff_gradient hg).of_le (by simp))

lemma sphereSum_flux {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) {R : ℝ} (hR : 0<R) :
    R^2 * deriv (fun r => sphereSum g (r,0)) R =
      ∫ r in 0..R, r^2*sphereSum (laplace g) (r,0) := by
  rw [(sphereSum_radial_deriv (hg.of_le (by simp)) 0 R).deriv]
  have hdiv := divergence_ball hR ((contDiff_gradient hg).of_le (by simp))
  change (∫ x in ball (0:Vec) R, laplace g x) = _ at hdiv
  rw [integral_ball_polar (continuous_laplace hg) hR.le] at hdiv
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

lemma continuous_sphereSum {g : Vec → ℝ} (hg : Continuous g) : Continuous (sphereSum g) := by
  apply continuous_integral_sphere (F:=fun p : (ℝ × Vec) × Vec => g (p.1.2+p.1.1 • p.2))
  exact hg.comp ((continuous_snd.comp continuous_fst).add
    ((continuous_fst.comp continuous_fst).smul continuous_snd))

lemma sphereSum_radial_darboux_zero {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    {R : ℝ} (hR : 0<R) :
    2*deriv (fun r => sphereSum g (r,0)) R +
      R*deriv (deriv (fun r => sphereSum g (r,0))) R =
      R*sphereSum (laplace g) (R,0) := by
  let F : ℝ → ℝ := fun r => sphereSum g (r,0)
  have hF : ContDiff ℝ ∞ F := (contDiff_sphereSum hg).comp (contDiff_id.prodMk contDiff_const)
  have hFd : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  let H : ℝ → ℝ := fun r => r^2*sphereSum (laplace g) (r,0)
  have hh : Continuous H := (continuous_id.pow 2).mul
    ((continuous_sphereSum (continuous_laplace hg)).comp (continuous_id.prodMk continuous_const))
  have he : (fun r => r^2*deriv F r) =ᶠ[𝓝 R] (fun r => ∫ s in 0..r, H s) := by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    exact sphereSum_flux hg hr
  have hl := ((hasDerivAt_id R).pow 2).mul
    (hFd.differentiable (by simp) R).hasDerivAt
  have hr := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 R)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  have h := hl.unique (hr.congr_of_eventuallyEq he)
  dsimp only [H] at h
  norm_num at h
  change 2*deriv F R+R*deriv (deriv F) R=R*sphereSum (laplace g) (R,0)
  nlinarith

lemma sphereSum_radial_wave_zero {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    {R : ℝ} (hR : 0<R) :
    deriv (deriv (fun r => r*sphereSum g (r,0))) R =
      R*sphereSum (laplace g) (R,0) := by
  let F : ℝ → ℝ := fun r => sphereSum g (r,0)
  have hF : ContDiff ℝ ∞ F := (contDiff_sphereSum hg).comp (contDiff_id.prodMk contDiff_const)
  have hFd : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hd : deriv (fun r => r*F r) = fun r => F r+r*deriv F r := by
    funext r
    change deriv (id * F) r = _
    convert ((hasDerivAt_id r).mul (hF.differentiable (by simp) r).hasDerivAt).deriv using 1; simp
  change deriv (deriv (fun r => r*F r)) R = _
  rw [hd]
  change deriv (F + id * deriv F) R = _
  rw [((hF.differentiable (by simp) R).hasDerivAt.add
    ((hasDerivAt_id R).mul (hFd.differentiable (by simp) R).hasDerivAt)).deriv]
  have h := sphereSum_radial_darboux_zero hg hR
  change 2*deriv F R+R*deriv (deriv F) R = _ at h
  dsimp only [id]
  nlinarith

lemma sphereSum_spatialPartial {g : Vec → ℝ} (hg : ContDiff ℝ 1 g)
    (r : ℝ) (x : Vec) (i : Fin 3) :
    spatialPartial (fun y => sphereSum g (r,y)) x i =
      sphereSum (fun y => spatialPartial g y i) (r,x) := by
  let F : Vec × Vec → ℝ := fun p => g (p.1+r • p.2)
  have hF : ContDiff ℝ 1 F := hg.comp (contDiff_fst.add (contDiff_snd.const_smul r))
  have hd := (hasFDerivAt_integral_sphere hF x).fderiv
  have hDa (n : Sphere) : ((fderiv ℝ F (x,n.1)).comp
      (ContinuousLinearMap.inl ℝ Vec Vec)) (basis i) =
      fderiv ℝ g (x+r • n.1) (basis i) := by
    have hi : HasFDerivAt (fun p : Vec × Vec => p.1+r • p.2)
        ((ContinuousLinearMap.fst ℝ Vec Vec)+r • ContinuousLinearMap.snd ℝ Vec Vec) (x,n.1) :=
      (hasFDerivAt_fst).add ((hasFDerivAt_snd).const_smul r)
    have he := ((hg.differentiable (by simp)) (x+r • n.1)).hasFDerivAt.comp (x,n.1) hi
    change HasFDerivAt F _ (x,n.1) at he
    rw [he.fderiv]
    simp
  have hc : Continuous (fun n : Sphere => (fderiv ℝ F (x,n.1)).comp
      (ContinuousLinearMap.inl ℝ Vec Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_subtype_val)).clm_comp continuous_const
  unfold spatialPartial sphereSum
  change (fderiv ℝ (fun y => ∫ n : Sphere, F (y,n.1) ∂sphereMeasure) x) (basis i) = _
  rw [hd,ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (basis i)]
  apply integral_congr_ae
  exact ae_of_all _ hDa

lemma contDiff_spatialPartial {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => spatialPartial g x i) :=
  ((contDiff_infty_iff_fderiv.mp hg).2).clm_apply contDiff_const

lemma gradient_apply (g : Vec → ℝ) (x : Vec) (i : Fin 3) :
    gradient g x i = spatialPartial g x i := by
  have h := inner_gradient_left (𝕜:=ℝ) (f:=g) (x:=x) (y:=basis i)
  rw [← dot_eq_inner] at h
  simpa [dot,basis,spatialPartial] using h

lemma laplace_eq_sum (g : Vec → ℝ) (x : Vec) :
    laplace g x = ∑ i : Fin 3, spatialPartial (fun y => spatialPartial g y i) x i := by
  simp only [laplace,divergence,gradient_apply]

lemma sphereSum_sum {ι : Type*} (s : Finset ι) {G : ι → Vec → ℝ}
    (hG : ∀ i ∈ s, Continuous (G i)) (p : ℝ × Vec) :
    sphereSum (fun x => ∑ i ∈ s, G i x) p = ∑ i ∈ s, sphereSum (G i) p := by
  unfold sphereSum
  apply integral_finsetSum
  intro i hi
  have h : Continuous (fun n : Sphere => G i (p.2+p.1 • n.1)) :=
    (hG i hi).comp (continuous_const.add (continuous_subtype_val.const_smul p.1))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphereSum_spatial_laplace {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (r : ℝ) (x : Vec) :
    laplace (fun y => sphereSum g (r,y)) x = sphereSum (laplace g) (r,x) := by
  rw [laplace_eq_sum]
  have he : ∀ i, (fun y => spatialPartial (fun z => sphereSum g (r,z)) y i) =
      (fun y => sphereSum (fun z => spatialPartial g z i) (r,y)) := by
    intro i
    funext y
    exact sphereSum_spatialPartial (hg.of_le (by simp)) r y i
  calc
    _ = ∑ i : Fin 3, spatialPartial (fun y => sphereSum (fun z => spatialPartial g z i) (r,y)) x i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he i]
    _ = ∑ i : Fin 3, sphereSum (fun y => spatialPartial (fun z => spatialPartial g z i) y i) (r,x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sphereSum_spatialPartial ((contDiff_spatialPartial hg i).of_le (by simp)) r x i
    _ = sphereSum (laplace g) (r,x) := by
      rw [← sphereSum_sum Finset.univ (fun i _ =>
        (contDiff_spatialPartial (contDiff_spatialPartial hg i) i).continuous)]
      congr 1
      funext y
      exact (laplace_eq_sum g y).symm

lemma spatialPartial_translate {g : Vec → ℝ} (hg : Differentiable ℝ g)
    (c x : Vec) (i : Fin 3) :
    spatialPartial (fun y => g (c+y)) x i = spatialPartial g (c+x) i := by
  have h := (hg (c+x)).hasFDerivAt.comp x
    ((hasFDerivAt_const c x).add (hasFDerivAt_id x))
  change HasFDerivAt (fun y => g (c+y)) _ x at h
  unfold spatialPartial
  rw [h.fderiv]
  simp

lemma laplace_translate {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (c x : Vec) :
    laplace (fun y => g (c+y)) x = laplace g (c+x) := by
  rw [laplace_eq_sum,laplace_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => spatialPartial (fun z => g (c+z)) y i) =
      fun y => spatialPartial g (c+y) i := by
    funext y
    exact spatialPartial_translate (hg.differentiable (by simp)) c y i
  rw [he]
  exact spatialPartial_translate ((contDiff_spatialPartial hg i).differentiable (by simp)) c x i

lemma sphereSum_radial_wave {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : Vec) {R : ℝ} (hR : 0<R) :
    deriv (deriv (fun r => r*sphereSum g (r,x))) R =
      R*sphereSum (laplace g) (R,x) := by
  have hs (r : ℝ) : sphereSum (fun y => g (x+y)) (r,0) = sphereSum g (r,x) := by
    simp only [sphereSum,zero_add]
  have hl (r : ℝ) : sphereSum (laplace (fun y => g (x+y))) (r,0) =
      sphereSum (laplace g) (r,x) := by
    simp only [sphereSum,laplace_translate hg,zero_add]
  have hx : ContDiff ℝ ∞ (fun y => g (x+y)) := hg.comp (contDiff_const.add contDiff_id)
  convert sphereSum_radial_wave_zero hx hR using 1
  · congr 2
    funext r
    rw [hs]
  · rw [hl]

lemma spatialPartial_const_mul {g : Vec → ℝ} (hg : Differentiable ℝ g)
    (c : ℝ) (x : Vec) (i : Fin 3) :
    spatialPartial (fun y => c*g y) x i = c*spatialPartial g x i := by
  unfold spatialPartial
  rw [((hg x).hasFDerivAt.const_mul c).fderiv]
  simp

lemma laplace_const_mul {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (x : Vec) :
    laplace (fun y => c*g y) x = c*laplace g x := by
  simp only [laplace_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => spatialPartial (fun z => c*g z) y i) =
      fun y => c*spatialPartial g y i := by
    funext y
    exact spatialPartial_const_mul (hg.differentiable (by simp)) c y i
  rw [he,spatialPartial_const_mul ((contDiff_spatialPartial hg i).differentiable (by simp))]


lemma sphere_area : sphereMeasure.real univ = 4*Real.pi := by
  rw [sphereMeasure,Measure.toSphere_real_apply_univ]
  simp only [Vec,finrank_euclideanSpace,Measure.real,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
  norm_num
  ring

def waveK (g : Vec → ℝ) (p : ℝ × Vec) : ℝ :=
  (4*Real.pi)⁻¹ * (p.1*sphereSum g p)

lemma contDiff_waveK {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (waveK g) :=
  contDiff_const.mul (contDiff_fst.mul (contDiff_sphereSum hg))

lemma waveK_zero (g : Vec → ℝ) (x : Vec) : waveK g (0,x)=0 := by simp [waveK]

lemma waveK_initial_velocity {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vec) :
    deriv (fun t => waveK g (t,x)) 0 = g x := by
  have hd := ((hasDerivAt_id (0:ℝ)).mul
    (sphereSum_radial_deriv (hg.of_le (by simp)) x 0)).const_mul ((4*Real.pi)⁻¹)
  change HasDerivAt (fun t => waveK g (t,x)) _ 0 at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,zero_mul,add_zero,sphereSum,zero_smul,add_zero,integral_const,
    smul_eq_mul,sphere_area]
  field_simp

lemma waveK_equation_pos {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vec)
    {t : ℝ} (ht : 0<t) :
    deriv (deriv (fun r => waveK g (r,x))) t = laplace (fun y => waveK g (t,y)) x := by
  have hF : ContDiff ℝ ∞ (fun r => r*sphereSum g (r,x)) :=
    contDiff_id.mul ((contDiff_sphereSum hg).comp (contDiff_id.prodMk contDiff_const))
  have he : deriv (fun r => waveK g (r,x)) =
      fun r => (4*Real.pi)⁻¹ * deriv (fun r => r*sphereSum g (r,x)) r := by
    funext r
    exact ((hF.differentiable (by simp) r).hasDerivAt.const_mul _).deriv
  rw [he]
  rw [(((contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp) t).hasDerivAt.const_mul _).deriv]
  rw [sphereSum_radial_wave hg x ht]
  have hS : ContDiff ℝ ∞ (fun y => sphereSum g (t,y)) :=
    (contDiff_sphereSum hg).comp (contDiff_const.prodMk contDiff_id)
  change _ = laplace (fun y => (4*Real.pi)⁻¹ * (t*sphereSum g (t,y))) x
  rw [laplace_const_mul (contDiff_const.mul hS),laplace_const_mul hS,sphereSum_spatial_laplace hg]

lemma waveK_equation {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vec)
    {t : ℝ} (ht : 0≤t) :
    deriv (deriv (fun r => waveK g (r,x))) t = laplace (fun y => waveK g (t,y)) x := by
  have hF : ContDiff ℝ ∞ (fun r => waveK g (r,x)) :=
    (contDiff_waveK hg).comp (contDiff_id.prodMk contDiff_const)
  have hc : Continuous (deriv (deriv (fun r => waveK g (r,x)))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hF).2).2.continuous
  have hr : Continuous (fun t => laplace (fun y => waveK g (t,y)) x) := by
    have he : (fun t => laplace (fun y => waveK g (t,y)) x) =
        fun t => (4*Real.pi)⁻¹ * (t*sphereSum (laplace g) (t,x)) := by
      funext t
      have hS : ContDiff ℝ ∞ (fun y => sphereSum g (t,y)) :=
        (contDiff_sphereSum hg).comp (contDiff_const.prodMk contDiff_id)
      change laplace (fun y => (4*Real.pi)⁻¹ * (t*sphereSum g (t,y))) x = _
      rw [laplace_const_mul (contDiff_const.mul hS),laplace_const_mul hS,sphereSum_spatial_laplace hg]
    rw [he]
    exact (continuous_id.mul ((continuous_sphereSum (continuous_laplace hg)).comp
      (continuous_id.prodMk continuous_const))).const_mul _
  have he : EqOn (deriv (deriv (fun r => waveK g (r,x))))
      (fun t => laplace (fun y => waveK g (t,y)) x) (Ioi 0) :=
    fun _ ht => waveK_equation_pos hg x ht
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


lemma hasFDerivAt_intervalIntegral
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × ℝ → W} (hF : ContDiff ℝ 1 F) (a b : ℝ) (p : H) :
    HasFDerivAt (fun x => ∫ s in a..b, F (x,s))
      (∫ s in a..b, (fderiv ℝ F (p,s)).comp (ContinuousLinearMap.inl ℝ H ℝ)) p := by
  let D : H × ℝ → H →L[ℝ] W := fun z =>
    (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hD : Continuous D := (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod isCompact_uIcc).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s:=closedBall p 1) (bound:=fun _ => C) (F':=fun x s => D (x,s))
    (closedBall_mem_nhds p (by norm_num))
  · exact Eventually.of_forall (fun x => (hF.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    intro x hx
    exact hC _ ⟨(x,s),⟨hx,uIoc_subset_uIcc hs⟩,rfl⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ (fun s x _ => (hF.differentiable (by simp) (x,s)).hasFDerivAt.comp x
      (by convert (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x) using 1 <;> rfl))

lemma contDiff_intervalIntegral_nat
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    (k : ℕ) : ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × ℝ → W}, ContDiff ℝ ∞ F → ∀ a b,
      ContDiff ℝ k (fun x => ∫ s in a..b, F (x,s)) := by
  induction k with
  | zero =>
    intro W _ _ _ F hF a b
    have hd : Differentiable ℝ (fun x => ∫ s in a..b, F (x,s)) :=
      fun x => (hasFDerivAt_intervalIntegral (hF.of_le (by simp)) a b x).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ k ih =>
    intro W _ _ _ F hF a b
    let D : H × ℝ → H →L[ℝ] W := fun z =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)
    have hD : ContDiff ℝ ∞ D :=
      (contDiff_infty_iff_fderiv.mp hF).2.clm_comp contDiff_const
    have he : fderiv ℝ (fun x => ∫ s in a..b, F (x,s)) =
        (fun x => ∫ s in a..b, D (x,s)) := by
      funext x
      exact (hasFDerivAt_intervalIntegral (hF.of_le (by simp)) a b x).fderiv
    rw [show (↑(k+1) : ℕ∞ω) = ↑k+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_intervalIntegral (hF.of_le (by simp)) a b x).differentiableAt,?_,?_⟩
    · simp
    · rw [he]
      exact ih hD a b

lemma contDiff_intervalIntegral
    {H : Type} {W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × ℝ → W} (hF : ContDiff ℝ ∞ F) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ s in a..b, F (x,s)) := by
  rw [contDiff_infty]
  intro k
  exact contDiff_intervalIntegral_nat k hF a b

def paramPrimitive {H W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : H × ℝ → W) (p : ℝ × H) : W := ∫ s in 0..p.1, F (p.2,s)

lemma paramPrimitive_scale {H W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : H × ℝ → W) (p : ℝ × H) :
    paramPrimitive F p = p.1 • ∫ u in (0:ℝ)..1, F (p.2,p.1*u) := by
  simpa [paramPrimitive] using (intervalIntegral.smul_integral_comp_mul_left (fun s => F (p.2,s)) p.1
    (a:=0) (b:=1)).symm

lemma contDiff_paramPrimitive
    {H : Type} {W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × ℝ → W} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (paramPrimitive F) := by
  have he : paramPrimitive F = fun p => p.1 • ∫ u in (0:ℝ)..1, F (p.2,p.1*u) :=
    funext (paramPrimitive_scale F)
  rw [he]
  apply contDiff_fst.smul
  apply contDiff_intervalIntegral (F:=fun z : (ℝ × H) × ℝ => F (z.1.2,z.1.1*z.2))
  exact hF.comp ((contDiff_snd.comp contDiff_fst).prodMk
    ((contDiff_fst.comp contDiff_fst).mul contDiff_snd))

lemma paramPrimitive_fderiv_apply
    {H : Type} {W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × ℝ → W} (hF : ContDiff ℝ ∞ F) (t : ℝ) (p : H) (dt : ℝ) (dp : H) :
    fderiv ℝ (paramPrimitive F) (t,p) (dt,dp) =
      dt • F (p,t) + (∫ s in 0..t, (fderiv ℝ F (p,s)).comp
        (ContinuousLinearMap.inl ℝ H ℝ)) dp := by
  have hJ : Differentiable ℝ (paramPrimitive F) := (contDiff_paramPrimitive hF).differentiable (by simp)
  have htime := (hJ (t,p)).hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const (𝕜:=ℝ) p t))
  have hc : Continuous (fun s => F (p,s)) := hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht : fderiv ℝ (paramPrimitive F) (t,p) (1,0) = F (p,t) := by
    exact htime.hasDerivAt.unique hFTC
  have hparam := (hJ (t,p)).hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜:=ℝ) t p).prodMk (hasFDerivAt_id (𝕜:=ℝ) p))
  have hp := hparam.unique (hasFDerivAt_intervalIntegral (hF.of_le (by simp)) 0 t p)
  have hp' := congrArg (fun L : H →L[ℝ] W => L dp) hp
  change fderiv ℝ (paramPrimitive F) (t,p) (0,dp) = _ at hp'
  rw [show (dt,dp) = dt • (1,0) + (0,dp) by simp,map_add,map_smul,ht,hp']

def dirD {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (F : H → W) (e x : H) : W :=
  fderiv ℝ F x e

lemma contDiff_dirD {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : H → W}
    (hF : ContDiff ℝ ∞ F) (e : H) : ContDiff ℝ ∞ (dirD F e) :=
  (contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const

lemma dirD_dirD {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : H → W}
    (hF : ContDiff ℝ ∞ F) (e v x : H) :
    dirD (dirD F e) v x = fderiv ℝ (fderiv ℝ F) x v e := by
  unfold dirD
  rw [fderiv_clm_apply ((contDiff_infty_iff_fderiv.mp hF).2.differentiable (by simp) x)
    (differentiableAt_const e)]
  simp

lemma dirD_comm {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : H → W}
    (hF : ContDiff ℝ ∞ F) (e v x : H) :
    dirD (dirD F e) v x = dirD (dirD F v) e x := by
  rw [dirD_dirD hF,dirD_dirD hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by first | exact ENat.LEInfty.out | (simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) | simp)).eq v e


lemma deriv_slice_eq_dirD {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × H → W}
    (hF : Differentiable ℝ F) (t : ℝ) (x : H) :
    deriv (fun r => F (r,x)) t = dirD F (1,0) (t,x) := by
  exact ((hF (t,x)).hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const (𝕜:=ℝ) x t))).hasDerivAt.deriv

lemma deriv_deriv_slice_eq_dirD {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × H → W}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : H) :
    deriv (deriv (fun r => F (r,x))) t = dirD (dirD F (1,0)) (1,0) (t,x) := by
  have he : deriv (fun r => F (r,x)) = fun r => dirD F (1,0) (r,x) := by
    funext r
    exact deriv_slice_eq_dirD (hF.differentiable (by simp)) r x
  rw [he]
  exact deriv_slice_eq_dirD ((contDiff_dirD hF (1,0)).differentiable (by simp)) t x

lemma dirD_prod_left {H G W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : H × G → W} (hF : Differentiable ℝ F) (e x : H) (y : G) :
    dirD (fun z => F (z,y)) e x = dirD F (e,0) (x,y) := by
  have h := (hF (x,y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (𝕜:=ℝ) y x))
  change HasFDerivAt (fun z => F (z,y)) _ x at h
  unfold dirD
  rw [h.fderiv]
  simp

def volterra {H : Type*} (F : (ℝ × H) × ℝ → ℝ) (p : ℝ × H) : ℝ :=
  ∫ s in 0..p.1, F (p,s)

lemma contDiff_volterra {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {F : (ℝ × H) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (volterra F) :=
  (contDiff_paramPrimitive hF).comp (contDiff_fst.prodMk contDiff_id)

lemma dirD_volterra {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {F : (ℝ × H) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (e p : ℝ × H) :
    dirD (volterra F) e p = e.1*F (p,p.1) + volterra (dirD F (e,0)) p := by
  have h := ((contDiff_paramPrimitive hF).differentiable (by simp) (p.1,p)).hasFDerivAt.comp (f:=fun z : ℝ × H => (z.1,z)) p
    (((hasFDerivAt_id (𝕜:=ℝ) p).fst).prodMk (hasFDerivAt_id (𝕜:=ℝ) p))
  change HasFDerivAt (volterra F) _ p at h
  unfold dirD
  rw [h.fderiv]
  change fderiv ℝ (paramPrimitive F) (p.1,p) (e.1,e) = _
  rw [paramPrimitive_fderiv_apply hF]
  congr 1
  have hc : Continuous (fun s => (fderiv ℝ F (p,s)).comp
      (ContinuousLinearMap.inl ℝ (ℝ × H) ℝ)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 p.1)]
  rfl


lemma laplace_slice_eq_dirD {F : ℝ × Vec → ℝ} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Vec) :
    laplace (fun y => F (t,y)) x =
      ∑ i : Fin 3, dirD (dirD F (0,basis i)) (0,basis i) (t,x) := by
  rw [laplace_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => spatialPartial (fun z => F (t,z)) y i) =
      fun y => dirD F (0,basis i) (t,y) := by
    funext y
    exact spatialPartial_time_slice (hF.differentiable (by simp) (t,y)) i
  rw [he]
  exact spatialPartial_time_slice ((contDiff_dirD hF (0,basis i)).differentiable (by simp) (t,x)) i

lemma laplace_volterra {F : (ℝ × Vec) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Vec) :
    laplace (fun y => volterra F (t,y)) x =
      ∫ s in 0..t, laplace (fun y => F ((t,y),s)) x := by
  rw [laplace_slice_eq_dirD (contDiff_volterra hF)]
  have he (i : Fin 3) : dirD (volterra F) (0,basis i) =
      volterra (dirD F ((0,basis i),0)) := by
    funext p
    simpa only [zero_mul,zero_add] using dirD_volterra hF (0,basis i) p
  simp_rw [he]
  have he' (i : Fin 3) : dirD (volterra (dirD F ((0,basis i),0))) (0,basis i) (t,x) =
      volterra (dirD (dirD F ((0,basis i),0)) ((0,basis i),0)) (t,x) := by
    simpa only [zero_mul,zero_add] using
      dirD_volterra (contDiff_dirD hF ((0,basis i),0)) (0,basis i) (t,x)
  simp_rw [he']
  have hc (i : Fin 3) : Continuous (fun s => dirD (dirD F ((0,basis i),0))
      ((0,basis i),0) ((t,x),s)) :=
    (contDiff_dirD (contDiff_dirD hF _) _).continuous.comp (continuous_const.prodMk continuous_id)
  rw [show (∑ i : Fin 3, volterra (dirD (dirD F ((0,basis i),0)) ((0,basis i),0)) (t,x)) =
      ∫ s in 0..t, ∑ i : Fin 3, dirD (dirD F ((0,basis i),0)) ((0,basis i),0) ((t,x),s) by
        exact (intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable 0 t)).symm]
  apply intervalIntegral.integral_congr
  intro s _
  have hFs : ContDiff ℝ ∞ (fun p => F (p,s)) := hF.comp (contDiff_id.prodMk contDiff_const)
  change _ = laplace (fun y => F ((t,y),s)) x
  rw [laplace_slice_eq_dirD hFs]
  apply Finset.sum_congr rfl
  intro i _
  have hf := hF.differentiable (by simp)
  have hdir : dirD (fun z => F (z,s)) (0,basis i) =
      fun p => dirD F ((0,basis i),0) (p,s) := by
    funext p
    exact dirD_prod_left hf _ p s
  rw [hdir,dirD_prod_left ((contDiff_dirD hF _).differentiable (by simp))]

def sourceWaveKernel (ρ : ℝ × Vec → ℝ) (z : (ℝ × Vec) × ℝ) : ℝ :=
  waveK (fun y => ρ (z.2,y)) (z.1.1-z.2,z.1.2)

def sourceWave (ρ : ℝ × Vec → ℝ) : ℝ × Vec → ℝ := volterra (sourceWaveKernel ρ)

lemma contDiff_sourceWaveKernel {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (sourceWaveKernel ρ) := by
  have hF : ContDiff ℝ ∞ (fun z : ((ℝ × Vec) × ℝ) × Vec =>
      ρ (z.1.2,z.1.1.2+(z.1.1.1-z.1.2) • z.2)) := by
    apply hρ.comp
    apply (contDiff_snd.comp contDiff_fst).prodMk
    apply (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).add
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).sub
      (contDiff_snd.comp contDiff_fst)).smul contDiff_snd
  exact contDiff_const.mul (((contDiff_fst.comp contDiff_fst).sub contDiff_snd).mul
    (contDiff_integral_sphere hF))

lemma contDiff_sourceWave {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (sourceWave ρ) := contDiff_volterra (contDiff_sourceWaveKernel hρ)

lemma sourceWaveKernel_boundary (ρ : ℝ × Vec → ℝ) (p : ℝ × Vec) :
    sourceWaveKernel ρ (p,p.1) = 0 := by
  simp [sourceWaveKernel,waveK]

lemma sourceWave_timeDerivative {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    dirD (sourceWave ρ) (1,0) = volterra (dirD (sourceWaveKernel ρ) ((1,0),0)) := by
  funext p
  simpa only [sourceWave,one_mul,sourceWaveKernel_boundary,zero_add] using
    dirD_volterra (contDiff_sourceWaveKernel hρ) (1,0) p

lemma sourceWaveKernel_timeDerivative {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (t s : ℝ) (x : Vec) :
    dirD (sourceWaveKernel ρ) ((1,0),0) ((t,x),s) =
      deriv (fun r => waveK (fun y => ρ (s,y)) (r,x)) (t-s) := by
  have hK := contDiff_sourceWaveKernel hρ
  rw [← dirD_prod_left (hK.differentiable (by simp)) (1,0) (t,x) s]
  have hs : ContDiff ℝ ∞ (fun p => sourceWaveKernel ρ (p,s)) :=
    hK.comp (contDiff_id.prodMk contDiff_const)
  rw [← deriv_slice_eq_dirD (hs.differentiable (by simp))]
  change deriv (fun r => waveK (fun y => ρ (s,y)) (r-s,x)) t = _
  exact deriv_comp_sub_const (fun r => waveK (fun y => ρ (s,y)) (r,x)) s t

lemma sourceWaveKernel_secondTime {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (t s : ℝ) (x : Vec) :
    dirD (dirD (sourceWaveKernel ρ) ((1,0),0)) ((1,0),0) ((t,x),s) =
      deriv (deriv (fun r => waveK (fun y => ρ (s,y)) (r,x))) (t-s) := by
  have hK := contDiff_dirD (contDiff_sourceWaveKernel hρ) ((1,0),0)
  rw [← dirD_prod_left (hK.differentiable (by simp)) (1,0) (t,x) s]
  have hs : ContDiff ℝ ∞ (fun p => dirD (sourceWaveKernel ρ) ((1,0),0) (p,s)) :=
    hK.comp (contDiff_id.prodMk contDiff_const)
  rw [← deriv_slice_eq_dirD (hs.differentiable (by simp))]
  have he : (fun r => dirD (sourceWaveKernel ρ) ((1,0),0) ((r,x),s)) =
      fun r => deriv (fun u => waveK (fun y => ρ (s,y)) (u,x)) (r-s) := by
    funext r
    exact sourceWaveKernel_timeDerivative hρ r s x
  rw [he,deriv_comp_sub_const]

lemma sourceWave_initial_value (ρ : ℝ × Vec → ℝ) (x : Vec) :
    sourceWave ρ (0,x) = 0 := by simp [sourceWave,volterra]

lemma sourceWave_initial_velocity {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Vec) :
    deriv (fun t => sourceWave ρ (t,x)) 0 = 0 := by
  rw [deriv_slice_eq_dirD ((contDiff_sourceWave hρ).differentiable (by simp)),sourceWave_timeDerivative hρ]
  simp [volterra]

lemma sourceWave_equation {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Vec)
    {t : ℝ} (ht : 0≤t) :
    deriv (deriv (fun r => sourceWave ρ (r,x))) t =
      laplace (fun y => sourceWave ρ (t,y)) x + ρ (t,x) := by
  rw [deriv_deriv_slice_eq_dirD (contDiff_sourceWave hρ),sourceWave_timeDerivative hρ,
    dirD_volterra (contDiff_dirD (contDiff_sourceWaveKernel hρ) ((1,0),0)),one_mul,
    sourceWaveKernel_timeDerivative hρ t t x,sub_self]
  have hρt : ContDiff ℝ ∞ (fun y => ρ (t,y)) := hρ.comp (contDiff_const.prodMk contDiff_id)
  rw [waveK_initial_velocity hρt]
  change _ = laplace (fun y => volterra (sourceWaveKernel ρ) (t,y)) x + _
  rw [laplace_volterra (contDiff_sourceWaveKernel hρ),add_comm]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hst : s≤t := (by simpa only [uIcc_of_le ht] using hs : s ∈ Icc 0 t).2
  dsimp only
  rw [sourceWaveKernel_secondTime hρ]
  have hρs : ContDiff ℝ ∞ (fun y => ρ (s,y)) := hρ.comp (contDiff_const.prodMk contDiff_id)
  exact waveK_equation hρs x (sub_nonneg.mpr hst)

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


lemma contDiff_component {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → Vec} (hF : ContDiff ℝ ∞ F) (i : Fin 3) : ContDiff ℝ ∞ (fun x => F x i) :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF

lemma contDiff_divergence {F : Vec → Vec} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (divergence F) := by
  exact ContDiff.sum (fun i _ => contDiff_spatialPartial (contDiff_component hF i) i)

lemma contDiff_curl {F : Vec → Vec} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (curl F) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> exact (contDiff_spatialPartial (contDiff_component hF _) _).sub
    (contDiff_spatialPartial (contDiff_component hF _) _)

lemma spatialPartial_sum {ι : Type*} (s : Finset ι) {f : ι → Vec → ℝ}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (x : Vec) (j : Fin 3) :
    spatialPartial (fun y => ∑ i ∈ s, f i y) x j = ∑ i ∈ s, spatialPartial (f i) x j := by
  unfold spatialPartial
  rw [fderiv_fun_sum (fun i hi => hf i hi x)]
  simp

lemma spatialPartial_comm {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vec) (i j : Fin 3) :
    spatialPartial (fun y => spatialPartial g y i) x j =
      spatialPartial (fun y => spatialPartial g y j) x i :=
  dirD_comm hg (basis i) (basis j) x

lemma divergence_curl {F : Vec → Vec} (hF : ContDiff ℝ ∞ F) (x : Vec) :
    divergence (curl F) x = 0 := by
  have hc (i j : Fin 3) : DifferentiableAt ℝ (fun y => spatialPartial (fun z => F z i) y j) x :=
    (contDiff_spatialPartial (contDiff_component hF i) j).differentiable (by simp) x
  simp only [divergence,Fin.sum_univ_succ]
  change spatialPartial (fun y => spatialPartial (fun z => F z 2) y 1-spatialPartial (fun z => F z 1) y 2) x 0 +
    (spatialPartial (fun y => spatialPartial (fun z => F z 0) y 2-spatialPartial (fun z => F z 2) y 0) x 1 +
    (spatialPartial (fun y => spatialPartial (fun z => F z 1) y 0-spatialPartial (fun z => F z 0) y 1) x 2+0)) = _
  simp only [spatialPartial_sub (hc _ _) (hc _ _)]
  rw [spatialPartial_comm (contDiff_component hF 2) x 1 0,
    spatialPartial_comm (contDiff_component hF 1) x 2 0,
    spatialPartial_comm (contDiff_component hF 0) x 2 1]
  ring


lemma curl_curl_component {F : Vec → Vec} (hF : ContDiff ℝ ∞ F) (x : Vec) (i : Fin 3) :
    curl (curl F) x i = spatialPartial (divergence F) x i-laplace (fun y => F y i) x := by
  have hc (i j : Fin 3) : DifferentiableAt ℝ (fun y => spatialPartial (fun z => F z i) y j) x :=
    (contDiff_spatialPartial (contDiff_component hF i) j).differentiable (by simp) x
  have hsum : spatialPartial (divergence F) x i =
      ∑ j : Fin 3, spatialPartial (fun y => spatialPartial (fun z => F z j) y j) x i := by
    apply spatialPartial_sum
    intro j _
    exact (contDiff_spatialPartial (contDiff_component hF j) j).differentiable (by simp)
  rw [hsum,laplace_eq_sum]
  fin_cases i <;> simp [curl, Fin.sum_univ_succ]
  all_goals simp only [spatialPartial_sub (hc _ _) (hc _ _)]
  · rw [spatialPartial_comm (contDiff_component hF 1) x 0 1,
      spatialPartial_comm (contDiff_component hF 2) x 0 2]
    ring
  · rw [spatialPartial_comm (contDiff_component hF 2) x 1 2,
      spatialPartial_comm (contDiff_component hF 0) x 1 0]
    ring
  · rw [spatialPartial_comm (contDiff_component hF 0) x 2 0,
      spatialPartial_comm (contDiff_component hF 1) x 2 1]
    ring
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace


lemma deriv_moving_local_energy {e : ℝ × Vec → ℝ} {S : ℝ × Vec → Vec}
    {U : Set ℝ} (hU : IsOpen U)
    (he : ContDiffOn ℝ 1 e (U ×ˢ (univ : Set Vec)))
    (hSg : ContDiffOn ℝ 1 S (U ×ˢ (univ : Set Vec)))
    (hcons : ∀ t ∈ U, ∀ x, deriv (fun r => e (r,x)) t + divergence (fun y => S (t,y)) x = 0)
    {g : ℝ × Vec → ℝ} {K : Set Vec} (hK : IsCompact K)
    (hg : ContDiffOn ℝ 1 g (U ×ˢ (univ : Set Vec)))
    (hz : ∀ r ∈ U, ∀ x ∉ K, g (r,x)=0)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun r => ∫ x : Vec, g (r,x) * e (r,x))
      (∫ x : Vec, fderiv ℝ g (t,x) (1,0) * e (t,x) +
        fderiv ℝ g (t,x) (0,S (t,x))) t := by
  have hE := he
  have hF : ContDiffOn ℝ 1 (fun p => g p * e p)
      (U ×ˢ (univ : Set Vec)) := hg.mul hE
  have hzF : ∀ r ∈ U, ∀ x ∉ K, g (r,x)*e (r,x)=0 := by
    intro r hr x hx
    rw [hz r hr x hx,zero_mul]
  have hd := hasFDerivAt_integral_uniform_support hU hK ht hF hzF
  have hi := fderiv_integral_uniform_support_apply hU hK ht hF hzF (1:ℝ)
  have hgg : ContDiff ℝ 1 (fun x => g (t,x)) := by
    apply ContDiffOn.comp_contDiff hg (contDiff_const.prodMk contDiff_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hS : ContDiff ℝ 1 (fun x => S (t,x)) := by
    apply ContDiffOn.comp_contDiff hSg
      (contDiff_const.prodMk contDiff_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hEc : Continuous (fun x => e (t,x)) := by
    apply hE.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hgD : Continuous (fun x => fderiv ℝ g (t,x)) := by
    apply (hg.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).comp_continuous
      (continuous_const.prodMk continuous_id)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hDc : HasCompactSupport (fun x => fderiv ℝ g (t,x)) :=
    compactSupport_param_fderiv hU hK ht hz
  have hgC : HasCompactSupport (fun x => g (t,x)) :=
    compactSupport_of_zero_off hK (hz t ht)
  have hgDapply (v : ℝ × Vec) : HasCompactSupport (fun x => fderiv ℝ g (t,x) v) := by
    apply compactSupport_of_zero_off hDc
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_apply]
  have hIt : Integrable (fun x => fderiv ℝ g (t,x) (1,0) * e (t,x)) :=
    ((hgD.clm_apply continuous_const).mul hEc).integrable_of_hasCompactSupport
      (hgDapply (1,0)).mul_right
  have hIa : Integrable (fun x => g (t,x) * divergence (fun y => S (t,y)) x) :=
    (hgg.continuous.mul (continuous_divergence hS)).integrable_of_hasCompactSupport hgC.mul_right
  have hIs : Integrable (fun x => fderiv ℝ (fun y => g (t,y)) x (S (t,x))) :=
    ((hgg.continuous_fderiv (by simp)).clm_apply hS.continuous).integrable_of_hasCompactSupport
      (compactSupport_of_zero_off (hgC.fderiv ℝ) (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx,zero_apply]))
  have heq : ∀ x : Vec,
      fderiv ℝ (fun p => g p * e p) (t,x) (1,0) =
        fderiv ℝ g (t,x) (1,0) * e (t,x) -
          g (t,x) * divergence (fun y => S (t,y)) x := by
    intro x
    have hn : U ×ˢ (univ : Set Vec) ∈ 𝓝 (t,x) :=
      (hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
    have hg' := (hg.contDiffAt hn).differentiableAt (by simp)
    have hE' := (hE.contDiffAt hn).differentiableAt (by simp)
    change fderiv ℝ (g * e) (t,x) (1,0) = _
    rw [fderiv_mul hg' hE',add_apply,
      smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,← deriv_time_slice hE']
    have hl := hcons t ht x
    rw [show deriv (fun r => e (r,x)) t =
      -divergence (fun y => S (t,y)) x by linarith]
    ring
  have hxder (x v : Vec) : fderiv ℝ (fun y => g (t,y)) x v = fderiv ℝ g (t,x) (0,v) := by
    have hn : U ×ˢ (univ : Set Vec) ∈ 𝓝 (t,x) :=
      (hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
    have hh := ((hg.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    change HasFDerivAt (fun y => g (t,y)) _ x at hh
    rw [hh.fderiv]
    simp
  have hh : deriv (fun r => ∫ x : Vec, g (r,x) * e (r,x)) t =
      ∫ x : Vec, fderiv ℝ g (t,x) (1,0) * e (t,x) +
        fderiv ℝ g (t,x) (0,S (t,x)) := by
    change fderiv ℝ (fun r => ∫ x : Vec, g (r,x) * e (r,x)) t 1 = _
    rw [hi]
    simp only [heq]
    rw [integral_sub hIt hIa,integral_mul_divergence hS hgg hgC,sub_neg_eq_add]
    simp_rw [← hxder]
    exact (integral_add hIt hIs).symm
  exact hh ▸ hd.differentiableAt.hasDerivAt
lemma cone_energy_integrand_nonpos {R ε t : ℝ} {e : ℝ} {S : Vec}
    (hε : 0 < ε) (ht : t ≤ R) (he : 0 ≤ e) (hS : ‖S‖ ≤ e) (x x₀ : Vec) :
    fderiv ℝ (coneCutoff R ε x₀) (t,x) (1,0) * e +
      fderiv ℝ (coneCutoff R ε x₀) (t,x) (0,S) ≤ 0 := by
  rw [coneCutoff_fderiv,coneCutoff_fderiv]
  simp only [inner_zero_right,mul_zero,mul_one,sub_zero,zero_sub]
  have heq : deriv Real.smoothTransition (coneArgument R ε x₀ (t,x)) *
      ((-2*(R-t))/ε) * e + deriv Real.smoothTransition (coneArgument R ε x₀ (t,x)) *
      (-(2*⟪x-x₀,S⟫)/ε) =
      -((2/ε)*deriv Real.smoothTransition (coneArgument R ε x₀ (t,x)) *
      ((R-t)*e+⟪x-x₀,S⟫)) := by ring
  rw [heq]
  apply neg_nonpos.mpr
  by_cases hr : ‖x-x₀‖ ≤ R-t
  · apply mul_nonneg (mul_nonneg (by positivity) (deriv_transition_nonneg _))
    have hc := real_inner_le_norm (-(x-x₀)) S
    simp only [inner_neg_left,norm_neg] at hc
    nlinarith [mul_le_mul_of_nonneg_left hS (norm_nonneg (x-x₀)),
      mul_le_mul_of_nonneg_right hr he]
  · have hn : coneArgument R ε x₀ (t,x) < 0 := by
      dsimp [coneArgument]
      apply div_neg_of_neg_of_pos _ hε
      have hR : 0 ≤ R-t := sub_nonneg.mpr ht
      push Not at hr
      nlinarith [sq_lt_sq₀ hR (norm_nonneg (x-x₀)) |>.mpr hr]
    simp [deriv_transition_zero_neg hn]

lemma causal_local_energy_vanishes {e : ℝ × Vec → ℝ} {S : ℝ × Vec → Vec} {T : ℝ}
    (hT : 0 ≤ T)
    (he : ContDiffOn ℝ 1 e (Ioi 0 ×ˢ (univ : Set Vec)))
    (hS : ContDiffOn ℝ 1 S (Ioi 0 ×ˢ (univ : Set Vec)))
    (hec : ContinuousOn e (Icc 0 T ×ˢ (univ : Set Vec)))
    (he0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e (t,x))
    (hflux : ∀ t ∈ Ioo 0 T, ∀ x, ‖S (t,x)‖ ≤ e (t,x))
    (hcons : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun r => e (r,x)) t + divergence (fun y => S (t,y)) x = 0)
    (hinit : ∀ x, e (0,x)=0) (x₀ : Vec) : e (T,x₀)=0 := by
  let R := T+1
  let g := coneCutoff R 1 x₀
  let G : ℝ → ℝ := fun t => ∫ x : Vec, g (t,x)*e (t,x)
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 R := by intro t ht; exact ⟨ht.1,by dsimp [R]; linarith [ht.2]⟩
  have hgc : ContDiff ℝ 1 g := contDiff_coneCutoff R 1 x₀
  have hgz : ∀ t ∈ Icc 0 T, ∀ x ∉ closedBall x₀ R, g (t,x)=0 := by
    intro t ht x hx
    exact coneCutoff_zero_outside (by norm_num) (hsub ht) hx
  have hGc : ContinuousOn G (Icc 0 T) := by
    apply continuousOn_integral_uniform_support (isCompact_closedBall x₀ R)
      (hgc.continuous.continuousOn.mul hec)
    intro t ht x hx
    change g (t,x)*e (t,x)=0
    rw [hgz t ht x hx,zero_mul]
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    deriv_moving_local_energy isOpen_Ioo
      (he.mono (by intro p hp; exact ⟨hp.1.1,hp.2⟩))
      (hS.mono (by intro p hp; exact ⟨hp.1.1,hp.2⟩)) hcons
      (isCompact_closedBall x₀ R) hgc.contDiffOn
      (fun r hr x hx => hgz r ⟨hr.1.le,hr.2.le⟩ x hx) ht
  have hanti : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hGc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ht).deriv]
      apply integral_nonpos
      intro x
      exact cone_energy_integrand_nonpos (by norm_num) (hsub ⟨ht.1.le,ht.2.le⟩).2
        (he0 t ⟨ht.1.le,ht.2.le⟩ x) (hflux t ht x) x x₀
  have hG0 : G 0 = 0 := by simp [G,hinit]
  have hGn : ∀ x, 0 ≤ g (T,x)*e (T,x) := fun x =>
    mul_nonneg (Real.smoothTransition.nonneg _) (he0 T ⟨hT,le_rfl⟩ x)
  have hGT : G T = 0 := le_antisymm
    (by simpa only [hG0] using hanti ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT)
    (integral_nonneg hGn)
  have hTc : Continuous (fun x => g (T,x)*e (T,x)) :=
    (hgc.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hec.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨⟨hT,le_rfl⟩,mem_univ x⟩))
  have hI : Integrable (fun x => g (T,x)*e (T,x)) :=
    hTc.integrable_of_hasCompactSupport ((compactSupport_of_zero_off (isCompact_closedBall x₀ R)
      (hgz T ⟨hT,le_rfl⟩)).mul_right)
  have hae := (integral_eq_zero_iff_of_nonneg hGn hI).mp hGT
  have hpoint := congrFun (Measure.eq_of_ae_eq (μ:=volume) hae hTc continuous_const) x₀
  have hval : g (T,x₀)=1 := by simp [g,coneCutoff,coneArgument,R]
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
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [CompactSpace α] [SecondCountableTopology α] (μ : Measure α) [IsFiniteMeasure μ]
  {ι : α → Vec} (hι : Continuous ι)
include hι





end CompactParameter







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

lemma dirD_component {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → Vec} (hF : Differentiable ℝ F) (p e : H) (i : Fin 3) :
    dirD (fun z => F z i) e p = dirD F e p i := by
  have h := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p (hF p).hasFDerivAt
  change HasFDerivAt (fun z => F z i) _ p at h
  unfold dirD
  rw [h.fderiv]
  rfl

lemma divergence_smul {g : Vec → ℝ} {F : Vec → Vec} {x : Vec}
    (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => g y • F y) x =
      dot (gradient g x) (F x) + g x * divergence F x := by
  have hc (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hm (i : Fin 3) : spatialPartial (fun y => g y * F y i) x i =
      g x * spatialPartial (fun y => F y i) x i + F x i * spatialPartial g x i :=
    spatialPartial_mul hg (hc i) i
  simp only [divergence,PiLp.smul_apply,smul_eq_mul,hm,dot,
    gradient_apply,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def waveGradient (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : Vec :=
  WithLp.toLp 2 (fun i => dirD u (0,basis i) p)

lemma waveGradient_apply (u : ℝ × Vec → ℝ) (p : ℝ × Vec) (i : Fin 3) :
    waveGradient u p i = dirD u (0,basis i) p := rfl

lemma contDiff_waveGradient {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (waveGradient u) := by
  apply contDiff_euclidean.mpr
  intro i
  exact contDiff_dirD hu (0,basis i)

lemma waveGradient_slice {u : ℝ × Vec → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (x : Vec) :
    waveGradient u (t,x) = gradient (fun y => u (t,y)) x := by
  ext i
  rw [waveGradient_apply,gradient_apply,spatialPartial_time_slice (hu (t,x))]
  rfl

lemma divergence_waveGradient {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    divergence (fun y => waveGradient u (t,y)) x = laplace (fun y => u (t,y)) x := by
  have he : (fun y => waveGradient u (t,y)) = gradient (fun y => u (t,y)) :=
    funext (waveGradient_slice (hu.differentiable (by simp)) t)
  rw [he]
  rfl

lemma waveGradient_time {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    deriv (fun r => waveGradient u (r,x)) t = waveGradient (dirD u (1,0)) (t,x) := by
  rw [deriv_slice_eq_dirD ((contDiff_waveGradient hu).differentiable (by simp))]
  ext i
  rw [← dirD_component ((contDiff_waveGradient hu).differentiable (by simp)),waveGradient_apply]
  exact dirD_comm hu (0,basis i) (1,0) (t,x)

def waveEnergy (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : ℝ :=
  ((dirD u (1,0) p)^2+‖waveGradient u p‖^2)/2

def waveFlux (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : Vec :=
  -(dirD u (1,0) p) • waveGradient u p

lemma contDiff_waveEnergy {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (waveEnergy u) :=
  (((contDiff_dirD hu (1,0)).pow 2).add ((contDiff_waveGradient hu).norm_sq ℝ)).div_const 2

lemma contDiff_waveFlux {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (waveFlux u) := (contDiff_dirD hu (1,0)).neg.smul (contDiff_waveGradient hu)

lemma waveEnergy_nonneg (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : 0 ≤ waveEnergy u p := by
  dsimp [waveEnergy]
  positivity

lemma waveFlux_bound (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : ‖waveFlux u p‖ ≤ waveEnergy u p := by
  rw [waveFlux,norm_smul,Real.norm_eq_abs,abs_neg]
  have h := sq_nonneg (|dirD u (1,0) p|-‖waveGradient u p‖)
  have hh := sq_abs (dirD u (1,0) p)
  dsimp [waveEnergy]
  nlinarith

lemma waveEnergy_deriv {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    deriv (fun r => waveEnergy u (r,x)) t =
      dirD u (1,0) (t,x)*dirD (dirD u (1,0)) (1,0) (t,x) +
      dot (waveGradient u (t,x)) (waveGradient (dirD u (1,0)) (t,x)) := by
  have ht : DifferentiableAt ℝ (fun r : ℝ => dirD u (1,0) (r,x)) t := by
    exact DifferentiableAt.comp (f:=fun r : ℝ => (r,x)) (g:=dirD u (1,0)) t
      ((contDiff_dirD hu (1,0)).differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hx : DifferentiableAt ℝ (fun r : ℝ => waveGradient u (r,x)) t := by
    exact DifferentiableAt.comp (f:=fun r : ℝ => (r,x)) (g:=waveGradient u) t
      ((contDiff_waveGradient hu).differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hd := ((ht.hasDerivAt.pow 2).add hx.hasDerivAt.norm_sq).div_const 2
  change HasDerivAt (fun r => waveEnergy u (r,x)) _ t at hd
  rw [hd.deriv,deriv_slice_eq_dirD ((contDiff_dirD hu (1,0)).differentiable (by simp)),
    waveGradient_time hu,← dot_eq_inner]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma waveFlux_divergence {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    divergence (fun y => waveFlux u (t,y)) x =
      -dirD u (1,0) (t,x)*laplace (fun y => u (t,y)) x -
      dot (waveGradient u (t,x)) (waveGradient (dirD u (1,0)) (t,x)) := by
  have ht : DifferentiableAt ℝ (fun y : Vec => dirD u (1,0) (t,y)) x :=
    ((contDiff_dirD hu (1,0)).differentiable (by simp) (t,x)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)
  have hx : DifferentiableAt ℝ (fun y : Vec => waveGradient u (t,y)) x :=
    ((contDiff_waveGradient hu).differentiable (by simp) (t,x)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)
  unfold waveFlux
  rw [divergence_smul (g:=fun y => -(dirD u (1,0) (t,y))) ht.neg hx,
    divergence_waveGradient hu]
  have hg : gradient (fun y => -dirD u (1,0) (t,y)) x = -waveGradient (dirD u (1,0)) (t,x) := by
    ext i
    rw [gradient_apply,PiLp.neg_apply,waveGradient_apply]
    unfold spatialPartial
    rw [fderiv_fun_neg,neg_apply]
    congr 1
    exact spatialPartial_time_slice ((contDiff_dirD hu (1,0)).differentiable (by simp) (t,x)) i
  rw [hg]
  simp only [dot,PiLp.neg_apply,neg_mul,Finset.sum_neg_distrib]
  have hc : (∑ i : Fin 3, waveGradient (dirD u (1,0)) (t,x) i * waveGradient u (t,x) i) =
      ∑ i : Fin 3, waveGradient u (t,x) i * waveGradient (dirD u (1,0)) (t,x) i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc]
  ring

lemma wave_local_energy {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec)
    (hw : deriv (deriv (fun r => u (r,x))) t = laplace (fun y => u (t,y)) x) :
    deriv (fun r => waveEnergy u (r,x)) t + divergence (fun y => waveFlux u (t,y)) x = 0 := by
  rw [waveEnergy_deriv hu,waveFlux_divergence hu,← deriv_deriv_slice_eq_dirD hu,hw]
  ring

lemma dirD_add {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : H → W}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (e : H) :
    dirD (fun p => F p+G p) e = fun p => dirD F e p+dirD G e p := by
  funext p
  simp only [dirD,fderiv_fun_add (hF p) (hG p),add_apply]

lemma dirD_sub {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : H → W}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (e : H) :
    dirD (fun p => F p-G p) e = fun p => dirD F e p-dirD G e p := by
  funext p
  simp only [dirD,fderiv_fun_sub (hF p) (hG p),sub_apply]

lemma dirD_sum {H W ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : Finset ι) {F : ι → H → W}
    (hF : ∀ i ∈ S, Differentiable ℝ (F i)) (e : H) :
    dirD (fun p => ∑ i ∈ S, F i p) e = fun p => ∑ i ∈ S, dirD (F i) e p := by
  funext p
  simp only [dirD,fderiv_fun_sum (fun i hi => hF i hi p),sum_apply]

lemma dirD_third_comm {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : H → W}
    (hF : ContDiff ℝ ∞ F) (e a p : H) :
    dirD (dirD (dirD F a) a) e p = dirD (dirD (dirD F e) a) a p := by
  rw [dirD_comm (contDiff_dirD hF a) a e]
  have hh : dirD (dirD F a) e = dirD (dirD F e) a :=
    funext (dirD_comm hF a e)
  rw [hh]

def waveBox (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : ℝ :=
  dirD (dirD u (1,0)) (1,0) p -
    ∑ i : Fin 3, dirD (dirD u (0,basis i)) (0,basis i) p

lemma waveBox_eq {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    waveBox u (t,x) = deriv (deriv (fun r => u (r,x))) t -laplace (fun y => u (t,y)) x := by
  rw [deriv_deriv_slice_eq_dirD hu,laplace_slice_eq_dirD hu]
  rfl

lemma contDiff_waveBox {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (waveBox u) :=
  (contDiff_dirD (contDiff_dirD hu (1,0)) (1,0)).sub
    (ContDiff.sum (fun i _ => contDiff_dirD (contDiff_dirD hu (0,basis i)) (0,basis i)))

lemma waveBox_sub {u v : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    waveBox (fun p => u p-v p) = fun p => waveBox u p-waveBox v p := by
  have hdd (e a p : ℝ × Vec) :
      dirD (dirD (fun p => u p-v p) e) a p =
      dirD (dirD u e) a p-dirD (dirD v e) a p := by
    rw [dirD_sub (hu.differentiable (by simp)) (hv.differentiable (by simp)),
      dirD_sub ((contDiff_dirD hu e).differentiable (by simp))
        ((contDiff_dirD hv e).differentiable (by simp))]
  funext p
  simp only [waveBox,hdd,Finset.sum_sub_distrib]
  ring

lemma waveBox_add {u v : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    waveBox (fun p => u p+v p) = fun p => waveBox u p+waveBox v p := by
  have hdd (e a p : ℝ × Vec) :
      dirD (dirD (fun p => u p+v p) e) a p =
      dirD (dirD u e) a p+dirD (dirD v e) a p := by
    rw [dirD_add (hu.differentiable (by simp)) (hv.differentiable (by simp)),
      dirD_add ((contDiff_dirD hu e).differentiable (by simp))
        ((contDiff_dirD hv e).differentiable (by simp))]
  funext p
  simp only [waveBox,hdd,Finset.sum_add_distrib]
  ring

lemma waveBox_dirD {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (e : ℝ × Vec) (p : ℝ × Vec) :
    waveBox (dirD u e) p = dirD (waveBox u) e p := by
  have hf := (contDiff_dirD (contDiff_dirD hu (1,0)) (1,0)).differentiable (by simp)
  have hi (i : Fin 3) :=
    (contDiff_dirD (contDiff_dirD hu (0,basis i)) (0,basis i)).differentiable (by simp)
  have hs : Differentiable ℝ (fun p => ∑ i : Fin 3, dirD (dirD u (0,basis i)) (0,basis i) p) :=
    Differentiable.fun_sum (fun i _ => hi i)
  unfold waveBox
  rw [dirD_sub hf hs]
  dsimp only
  rw [dirD_sum Finset.univ (fun i _ => hi i)]
  simp only [dirD_third_comm hu]

lemma waveBox_timeDerivative_zero {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    (hw : ∀ t, 0<t → ∀ x, waveBox u (t,x)=0) {t : ℝ} (ht : 0<t) (x : Vec) :
    waveBox (dirD u (1,0)) (t,x)=0 := by
  rw [waveBox_dirD hu,← deriv_slice_eq_dirD ((contDiff_waveBox hu).differentiable (by simp))]
  have he : (fun r => waveBox u (r,x)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [lt_mem_nhds ht] with r hr
    exact hw r hr x
  rw [he.deriv_eq,deriv_const]

lemma waveK_box {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : 0≤t) (x : Vec) :
    waveBox (waveK g) (t,x)=0 := by
  rw [waveBox_eq (contDiff_waveK hg),waveK_equation hg x ht,sub_self]

def freeWave (g h : Vec → ℝ) (p : ℝ × Vec) : ℝ :=
  dirD (waveK g) (1,0) p + waveK h p

lemma contDiff_freeWave {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (freeWave g h) :=
  (contDiff_dirD (contDiff_waveK hg) (1,0)).add (contDiff_waveK hh)

lemma freeWave_initial {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vec) :
    freeWave g h (0,x)=g x := by
  rw [freeWave,← deriv_slice_eq_dirD ((contDiff_waveK hg).differentiable (by simp)),
    waveK_initial_velocity hg,waveK_zero,add_zero]

lemma freeWave_initial_velocity {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (x : Vec) :
    deriv (fun t => freeWave g h (t,x)) 0 = h x := by
  rw [deriv_slice_eq_dirD ((contDiff_freeWave hg hh).differentiable (by simp))]
  change dirD (fun p => dirD (waveK g) (1,0) p+waveK h p) (1,0) (0,x)=_
  rw [dirD_add ((contDiff_dirD (contDiff_waveK hg) (1,0)).differentiable (by simp))
    ((contDiff_waveK hh).differentiable (by simp))]
  dsimp only
  rw [← deriv_deriv_slice_eq_dirD (contDiff_waveK hg),waveK_equation hg x (by norm_num),
    ← deriv_slice_eq_dirD ((contDiff_waveK hh).differentiable (by simp)),waveK_initial_velocity hh]
  simp only [waveK_zero]
  simp [laplace,divergence,gradient,spatialPartial]

lemma freeWave_box {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {t : ℝ} (ht : 0<t) (x : Vec) : waveBox (freeWave g h) (t,x)=0 := by
  unfold freeWave
  rw [waveBox_add (contDiff_dirD (contDiff_waveK hg) (1,0)) (contDiff_waveK hh)]
  dsimp only
  rw [waveBox_timeDerivative_zero (contDiff_waveK hg) (fun _ hr y => waveK_box hg hr.le y) ht x,
    waveK_box hh ht.le,zero_add]

lemma sourceWave_box {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) {t : ℝ} (ht : 0≤t) (x : Vec) :
    waveBox (sourceWave ρ) (t,x)=ρ (t,x) := by
  rw [waveBox_eq (contDiff_sourceWave hρ),sourceWave_equation hρ x ht]
  ring

lemma waveGradient_initial_zero {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    (h0 : ∀ x, u (0,x)=0) (x : Vec) : waveGradient u (0,x)=0 := by
  rw [waveGradient_slice (hu.differentiable (by simp))]
  have hh : (fun y => u (0,y)) = fun _ => (0:ℝ) := funext h0
  rw [hh]
  ext i
  simp

lemma waveEnergy_initial_zero {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    (h0 : ∀ x, u (0,x)=0) (h1 : ∀ x, deriv (fun t => u (t,x)) 0=0) (x : Vec) :
    waveEnergy u (0,x)=0 := by
  rw [waveEnergy,waveGradient_initial_zero hu h0,
    ← deriv_slice_eq_dirD (hu.differentiable (by simp)),h1]
  norm_num

lemma wave_zero_on {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    {T : ℝ} (hT : 0≤T)
    (hw : ∀ t ∈ Ioo 0 T, ∀ x, waveBox u (t,x)=0)
    (h0 : ∀ x, u (0,x)=0) (h1 : ∀ x, deriv (fun t => u (t,x)) 0=0)
    (x : Vec) : u (T,x)=0 := by
  have hezero (t : ℝ) (ht : t ∈ Icc 0 T) (y : Vec) : waveEnergy u (t,y)=0 := by
    apply causal_local_energy_vanishes ht.1
      ((contDiff_waveEnergy hu).of_le (by simp)).contDiffOn
      ((contDiff_waveFlux hu).of_le (by simp)).contDiffOn
      (contDiff_waveEnergy hu).continuous.continuousOn
      (fun _ _ z => waveEnergy_nonneg u (_,z))
      (fun _ _ z => waveFlux_bound u (_,z))
      _ (waveEnergy_initial_zero hu h0 h1)
    intro r hr z
    apply wave_local_energy hu
    have hh := hw r ⟨hr.1,hr.2.trans_le ht.2⟩ z
    rw [waveBox_eq hu] at hh
    linarith
  have htzero (t : ℝ) (ht : t ∈ Icc 0 T) : deriv (fun r => u (r,x)) t=0 := by
    rw [deriv_slice_eq_dirD (hu.differentiable (by simp))]
    have he := hezero t ht x
    unfold waveEnergy at he
    nlinarith [sq_nonneg (dirD u (1,0) (t,x)),sq_nonneg ‖waveGradient u (t,x)‖]
  have hdiff (t : ℝ) : DifferentiableAt ℝ (fun r => u (r,x)) t :=
    DifferentiableAt.comp (f:=fun r : ℝ => (r,x)) (g:=u) t
      (hu.differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hn := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun t (_ht : t ∈ Icc 0 T) => hdiff t)
    (C:=0) (fun t ht => by rw [htzero t ht]; simp) ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩
  simp only [zero_mul,h0,sub_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

lemma wave_zero {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    (hw : ∀ t, 0<t → ∀ x, waveBox u (t,x)=0)
    (h0 : ∀ x, u (0,x)=0) (h1 : ∀ x, deriv (fun t => u (t,x)) 0=0)
    {T : ℝ} (hT : 0≤T) (x : Vec) : u (T,x)=0 :=
  wave_zero_on hu hT (fun t ht y => hw t ht.1 y) h0 h1 x










def curlA : Fin 3 → Fin 3 := ![1,2,0]
def curlB : Fin 3 → Fin 3 := ![2,0,1]

def spaceCurl (F : Field) (p : ℝ × Vec) : Vec :=
  WithLp.toLp 2 (fun i => dirD F (0,basis (curlA i)) p (curlB i) -
    dirD F (0,basis (curlB i)) p (curlA i))

lemma spaceCurl_apply (F : Field) (p : ℝ × Vec) (i : Fin 3) :
    spaceCurl F p i = dirD F (0,basis (curlA i)) p (curlB i) -
      dirD F (0,basis (curlB i)) p (curlA i) := rfl

lemma contDiff_spaceCurl {F : Field} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (spaceCurl F) := by
  apply contDiff_euclidean.mpr
  intro i
  exact (contDiff_component (contDiff_dirD hF _) _).sub
    (contDiff_component (contDiff_dirD hF _) _)

lemma spaceCurl_slice {F : Field} (hF : Differentiable ℝ F) (t : ℝ) (x : Vec) :
    spaceCurl F (t,x) = curl (fun y => F (t,y)) x := by
  have hc (i : Fin 3) : Differentiable ℝ (fun p => F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiable.comp hF
  have hh (i j : Fin 3) : spatialPartial (fun y => F (t,y) i) x j =
      dirD F (0,basis j) (t,x) i := by
    rw [spatialPartial_time_slice (hc i (t,x))]
    exact dirD_component hF (t,x) (0,basis j) i
  ext i
  fin_cases i <;> simp [spaceCurl_apply,curl,curlA,curlB,hh]

lemma dirD_spaceCurl {F : Field} (hF : ContDiff ℝ ∞ F) (e p : ℝ × Vec) :
    dirD (spaceCurl F) e p = spaceCurl (dirD F e) p := by
  ext i
  rw [← dirD_component ((contDiff_spaceCurl hF).differentiable (by simp))]
  change dirD (fun q => dirD F (0,basis (curlA i)) q (curlB i) -
    dirD F (0,basis (curlB i)) q (curlA i)) e p = _
  rw [dirD_sub ((contDiff_component (contDiff_dirD hF _) _).differentiable (by simp))
    ((contDiff_component (contDiff_dirD hF _) _).differentiable (by simp))]
  dsimp only
  rw [dirD_component ((contDiff_dirD hF _).differentiable (by simp)),
    dirD_component ((contDiff_dirD hF _).differentiable (by simp)),
    dirD_comm hF (0,basis (curlA i)) e,dirD_comm hF (0,basis (curlB i)) e]
  rfl

lemma spaceCurl_sub {F G : Field} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) :
    spaceCurl (fun p => F p-G p) = fun p => spaceCurl F p-spaceCurl G p := by
  funext p
  ext i
  simp only [spaceCurl_apply,dirD_sub hF hG,PiLp.sub_apply]
  ring


lemma spaceCurl_neg (F : Field) : spaceCurl (fun p => -F p) = fun p => -spaceCurl F p := by
  funext p
  ext i
  simp [spaceCurl_apply,dirD,fderiv_fun_neg,PiLp.neg_apply]
  ring

lemma contDiff_field_slice {F : Field} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => F (t,x)) := hF.comp (contDiff_const.prodMk contDiff_id)

lemma spaceCurl_spaceCurl_component {F : Field} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (x : Vec) (i : Fin 3) :
    spaceCurl (spaceCurl F) (t,x) i =
      spatialPartial (divergence (fun y => F (t,y))) x i-laplace (fun y => F (t,y) i) x := by
  rw [spaceCurl_slice ((contDiff_spaceCurl hF).differentiable (by simp))]
  have he : (fun y => spaceCurl F (t,y)) = curl (fun y => F (t,y)) :=
    funext (spaceCurl_slice (hF.differentiable (by simp)) t)
  rw [he,curl_curl_component (contDiff_field_slice hF t)]

lemma dirD_eq_of_eventuallyEq {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : H → W} {p : H}
    (h : F =ᶠ[𝓝 p] G) (e : H) : dirD F e p = dirD G e p := by
  unfold dirD
  rw [h.fderiv_eq]

lemma positive_time_eventuallyEq {W : Type*} {F G : ℝ × Vec → W}
    (h : ∀ t, 0<t → ∀ x, F (t,x)=G (t,x)) {t : ℝ} (ht : 0<t) (x : Vec) :
    F =ᶠ[𝓝 (t,x)] G := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with p hp
  exact h p.1 hp p.2

lemma spaceCurl_eq_of_eventuallyEq {F G : Field} {p : ℝ × Vec}
    (h : F =ᶠ[𝓝 p] G) : spaceCurl F p=spaceCurl G p := by
  ext i
  simp only [spaceCurl_apply,dirD_eq_of_eventuallyEq h]


lemma dirD_dirD_component {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → Vec} (hF : ContDiff ℝ ∞ F) (e v p : H) (i : Fin 3) :
    dirD (dirD (fun q => F q i) e) v p = dirD (dirD F e) v p i := by
  have hh : dirD (fun q => F q i) e = fun q => dirD F e q i :=
    funext (fun q => dirD_component (hF.differentiable (by simp)) q e i)
  rw [hh,dirD_component ((contDiff_dirD hF e).differentiable (by simp))]

lemma waveBox_component_eq {F : Field} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Vec) (i : Fin 3) :
    waveBox (fun p => F p i) (t,x) = dirD (dirD F (1,0)) (1,0) (t,x) i -
      laplace (fun y => F (t,y) i) x := by
  rw [waveBox_eq (contDiff_component hF i),
    deriv_deriv_slice_eq_dirD (contDiff_component hF i),dirD_dirD_component hF]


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

lemma dirD_spatial_slice {F : ℝ × Vec → ℝ} (hF : Differentiable ℝ F)
    (t : ℝ) (x : Vec) (i : Fin 3) :
    dirD F (0,basis i) (t,x)=spatialPartial (fun y => F (t,y)) x i :=
  (spatialPartial_time_slice (hF (t,x)) i).symm



lemma sourceWave_time_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) : dirD (sourceWave ρ) (1,0) (0,x)=0 := by
  rw [← deriv_slice_eq_dirD ((contDiff_sourceWave hρ).differentiable (by simp)),
    sourceWave_initial_velocity hρ]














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

def spaceDiv (F : Field) (p : ℝ × Vec) : ℝ :=
  ∑ i : Fin 3, dirD F (0, basis i) p i

lemma contDiff_spaceDiv {F : Field} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (spaceDiv F) :=
  ContDiff.sum (fun i _ => contDiff_component (contDiff_dirD hF _) i)

lemma spaceDiv_slice {F : Field} (hF : Differentiable ℝ F) (t : ℝ) (x : Vec) :
    spaceDiv F (t,x) = divergence (fun y => F (t,y)) x := by
  unfold spaceDiv divergence
  apply Finset.sum_congr rfl
  intro i _
  have hc : Differentiable ℝ (fun p => F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiable.comp hF
  rw [spatialPartial_time_slice (hc (t,x))]
  exact (dirD_component hF (t,x) (0,basis i) i).symm

lemma dirD_spaceDiv {F : Field} (hF : ContDiff ℝ ∞ F) (e p : ℝ × Vec) :
    dirD (spaceDiv F) e p = spaceDiv (dirD F e) p := by
  unfold spaceDiv
  rw [dirD_sum Finset.univ (fun i _ =>
    (contDiff_component (contDiff_dirD hF _) i).differentiable (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  rw [dirD_component ((contDiff_dirD hF _).differentiable (by simp)),
    dirD_comm hF (0,basis i) e]

lemma spaceDiv_spaceCurl {F : Field} (hF : ContDiff ℝ ∞ F) (p : ℝ × Vec) :
    spaceDiv (spaceCurl F) p = 0 := by
  rw [spaceDiv_slice ((contDiff_spaceCurl hF).differentiable (by simp))]
  have he : (fun y => spaceCurl F (p.1,y)) = curl (fun y => F (p.1,y)) :=
    funext (spaceCurl_slice (hF.differentiable (by simp)) p.1)
  rw [he]
  exact divergence_curl (contDiff_field_slice hF p.1) p.2

lemma dirD_component_fun {F : Field} (hF : Differentiable ℝ F)
    (e : ℝ × Vec) (i : Fin 3) :
    (fun p => dirD F e p i) = dirD (fun p => F p i) e :=
  funext (fun p => (dirD_component hF p e i).symm)



def freeField (G H : Vec → Vec) (p : ℝ × Vec) : Vec :=
  WithLp.toLp 2 (fun i => freeWave (fun x => G x i) (fun x => H x i) p)


lemma contDiff_freeField {G H : Vec → Vec}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (freeField G H) := by
  apply contDiff_euclidean.mpr
  intro i
  exact contDiff_freeWave (contDiff_component hG i) (contDiff_component hH i)

lemma freeField_initial {G H : Vec → Vec} (hG : ContDiff ℝ ∞ G) (x : Vec) :
    freeField G H (0,x)=G x := by
  ext i
  exact freeWave_initial (contDiff_component hG i) x

lemma freeField_initial_deriv {G H : Vec → Vec}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (x : Vec) :
    dirD (freeField G H) (1,0) (0,x)=H x := by
  ext i
  rw [← dirD_component ((contDiff_freeField hG hH).differentiable (by simp)),
    ← deriv_slice_eq_dirD ((contDiff_component (contDiff_freeField hG hH) i).differentiable (by simp))]
  exact freeWave_initial_velocity (contDiff_component hG i) (contDiff_component hH i) x

lemma freeField_box {G H : Vec → Vec}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) (i : Fin 3) :
    waveBox (fun p => freeField G H p i) (t,x)=0 := by
  have hc : Continuous (fun t => waveBox (fun p => freeField G H p i) (t,x)) :=
    (contDiff_waveBox (contDiff_component (contDiff_freeField hG hH) i)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have he : EqOn (fun t => waveBox (fun p => freeField G H p i) (t,x))
      (fun _ => (0:ℝ)) (Ioi 0) := by
    intro t ht
    exact freeWave_box (contDiff_component hG i) (contDiff_component hH i) ht x
  exact he.closure hc continuous_const (by simpa only [closure_Ioi,mem_Ici] using ht)





lemma spaceCurl_of_slice_eq {F G : Field} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) {t : ℝ} (he : ∀ x, F (t,x)=G (t,x)) (x : Vec) :
    spaceCurl F (t,x)=spaceCurl G (t,x) := by
  rw [spaceCurl_slice hF,spaceCurl_slice hG,show (fun y => F (t,y)) =
    (fun y => G (t,y)) from funext he]

lemma dirD_neg_field (F : Field) (e p : ℝ × Vec) :
    dirD (fun q => -F q) e p = -dirD F e p := by
  simp [dirD,fderiv_fun_neg]





def fieldBox (F : Field) (p : ℝ × Vec) : Vec :=
  WithLp.toLp 2 (fun i => waveBox (fun q => F q i) p)

lemma fieldBox_apply (F : Field) (p : ℝ × Vec) (i : Fin 3) :
    fieldBox F p i = waveBox (fun q => F q i) p := rfl

lemma contDiff_fieldBox {F : Field} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fieldBox F) := by
  apply contDiff_euclidean.mpr
  intro i
  exact contDiff_waveBox (contDiff_component hF i)

lemma fieldBox_add {F G : Field} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    fieldBox (fun p => F p+G p) = fun p => fieldBox F p+fieldBox G p := by
  funext p; ext i
  simp only [fieldBox_apply,PiLp.add_apply,waveBox_add (contDiff_component hF i)
    (contDiff_component hG i)]

lemma fieldBox_sub {F G : Field} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    fieldBox (fun p => F p-G p) = fun p => fieldBox F p-fieldBox G p := by
  funext p; ext i
  simp only [fieldBox_apply,PiLp.sub_apply,waveBox_sub (contDiff_component hF i)
    (contDiff_component hG i)]


lemma fieldBox_dirD {F : Field} (hF : ContDiff ℝ ∞ F) (e p : ℝ × Vec) :
    fieldBox (dirD F e) p = dirD (fieldBox F) e p := by
  ext i
  rw [fieldBox_apply,dirD_component_fun (hF.differentiable (by simp)),
    waveBox_dirD (contDiff_component hF i),← dirD_component
      ((contDiff_fieldBox hF).differentiable (by simp))]
  rfl

lemma fieldBox_spaceCurl {F : Field} (hF : ContDiff ℝ ∞ F) (p : ℝ × Vec) :
    fieldBox (spaceCurl F) p = spaceCurl (fieldBox F) p := by
  ext i
  have he : (fun q => spaceCurl F q i) =
      fun q => dirD (fun z => F z (curlB i)) (0,basis (curlA i)) q -
        dirD (fun z => F z (curlA i)) (0,basis (curlB i)) q := by
    funext q
    simp only [spaceCurl_apply,dirD_component (hF.differentiable (by simp))]
  rw [fieldBox_apply,he,waveBox_sub (contDiff_dirD (contDiff_component hF _) _)
    (contDiff_dirD (contDiff_component hF _) _)]
  simp only [spaceCurl_apply,waveBox_dirD (contDiff_component hF _),
    ← dirD_component ((contDiff_fieldBox hF).differentiable (by simp))]
  rfl

lemma waveGradient_add {u v : ℝ × Vec → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) :
    waveGradient (fun p => u p+v p) = fun p => waveGradient u p+waveGradient v p := by
  funext p; ext i
  simp only [waveGradient_apply,dirD_add hu hv,PiLp.add_apply]



lemma dirD_waveGradient {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (e p : ℝ × Vec) :
    dirD (waveGradient u) e p = waveGradient (dirD u e) p := by
  ext i
  rw [← dirD_component ((contDiff_waveGradient hu).differentiable (by simp))]
  exact dirD_comm hu (0,basis i) e p

lemma spaceCurl_waveGradient {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (p : ℝ × Vec) :
    spaceCurl (waveGradient u) p=0 := by
  ext i
  rw [spaceCurl_apply,← dirD_component ((contDiff_waveGradient hu).differentiable (by simp)),
    ← dirD_component ((contDiff_waveGradient hu).differentiable (by simp))]
  change dirD (dirD u (0,basis (curlB i))) (0,basis (curlA i)) p -
    dirD (dirD u (0,basis (curlA i))) (0,basis (curlB i)) p = 0
  rw [dirD_comm hu (0,basis (curlB i)) (0,basis (curlA i)),sub_self]


lemma fieldBox_curl_curl {F : Field} (hF : ContDiff ℝ ∞ F) (p : ℝ × Vec) :
    dirD (dirD F (1,0)) (1,0) p + spaceCurl (spaceCurl F) p =
      fieldBox F p + waveGradient (spaceDiv F) p := by
  rcases p with ⟨t,x⟩
  ext i
  rw [PiLp.add_apply,PiLp.add_apply,fieldBox_apply,waveBox_component_eq hF,
    spaceCurl_spaceCurl_component hF,waveGradient_apply,
    dirD_spatial_slice ((contDiff_spaceDiv hF).differentiable (by simp))]
  have he : (fun y => spaceDiv F (t,y)) = divergence (fun y => F (t,y)) :=
    funext (spaceDiv_slice (hF.differentiable (by simp)) t)
  rw [he]
  ring

lemma waveGradient_eq_of_eventuallyEq {u v : ℝ × Vec → ℝ} {p : ℝ × Vec}
    (h : u =ᶠ[𝓝 p] v) : waveGradient u p=waveGradient v p := by
  ext i
  exact dirD_eq_of_eventuallyEq h (0,basis i)

lemma field_wave_zero {F : Field} (hF : ContDiff ℝ ∞ F)
    (hw : ∀ t, 0<t → ∀ x, fieldBox F (t,x)=0)
    (h0 : ∀ x, F (0,x)=0) (h1 : ∀ x, dirD F (1,0) (0,x)=0)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) : F (t,x)=0 := by
  ext i
  apply wave_zero (contDiff_component hF i) _ _ _ ht x
  · intro r hr y
    exact congrArg (fun v : Vec => v i) (hw r hr y)
  · intro y
    exact congrArg (fun v : Vec => v i) (h0 y)
  · intro y
    rw [deriv_slice_eq_dirD ((contDiff_component hF i).differentiable (by simp)),
      dirD_component (hF.differentiable (by simp)),h1]
    rfl

def electricResidual (E B j : Field) : Field :=
  fun p => dirD E (1,0) p-spaceCurl B p+j p

def magneticResidual (E B : Field) : Field :=
  fun p => dirD B (1,0) p+spaceCurl E p

lemma contDiff_electricResidual {E B j : Field} (hE : ContDiff ℝ ∞ E)
    (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j) :
    ContDiff ℝ ∞ (electricResidual E B j) :=
  ((contDiff_dirD hE _).sub (contDiff_spaceCurl hB)).add hj

lemma contDiff_magneticResidual {E B : Field} (hE : ContDiff ℝ ∞ E)
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (magneticResidual E B) :=
  (contDiff_dirD hB _).add (contDiff_spaceCurl hE)

lemma electricResidual_box {E B j : Field} {ρ : ℝ × Vec → ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hj : ContDiff ℝ ∞ j) (hρ : ContDiff ℝ ∞ ρ)
    (hEw : ∀ t, 0<t → ∀ x, fieldBox E (t,x)=
      -waveGradient ρ (t,x)-dirD j (1,0) (t,x))
    (hBw : ∀ t, 0<t → ∀ x, fieldBox B (t,x)=spaceCurl j (t,x))
    (hcont : ∀ t, 0<t → ∀ x, dirD ρ (1,0) (t,x)+spaceDiv j (t,x)=0)
    {t : ℝ} (ht : 0<t) (x : Vec) : fieldBox (electricResidual E B j) (t,x)=0 := by
  have hEd := dirD_eq_of_eventuallyEq (positive_time_eventuallyEq (F:=fieldBox E)
    (G:=fun p => -waveGradient ρ p-dirD j (1,0) p) hEw ht x) (1,0)
  rw [dirD_sub ((contDiff_waveGradient hρ).neg.differentiable (by simp))
    ((contDiff_dirD hj _).differentiable (by simp))] at hEd
  dsimp only at hEd
  rw [dirD_neg_field,dirD_waveGradient hρ] at hEd
  have hBc := spaceCurl_eq_of_eventuallyEq (positive_time_eventuallyEq hBw ht x)
  have hgc := waveGradient_eq_of_eventuallyEq (positive_time_eventuallyEq
    (F:=fun p => dirD ρ (1,0) p+spaceDiv j p) (G:=fun _ => 0) hcont ht x)
  rw [waveGradient_add ((contDiff_dirD hρ _).differentiable (by simp))
    ((contDiff_spaceDiv hj).differentiable (by simp))] at hgc
  have hg0 : waveGradient (fun _ : ℝ × Vec => (0:ℝ)) (t,x)=0 := by
    ext i; simp [waveGradient_apply,dirD]
  rw [hg0] at hgc
  have hwj := fieldBox_curl_curl hj (t,x)
  unfold electricResidual
  rw [fieldBox_add ((contDiff_dirD hE _).sub (contDiff_spaceCurl hB)) hj,
    fieldBox_sub (contDiff_dirD hE _) (contDiff_spaceCurl hB)]
  dsimp only
  rw [fieldBox_dirD hE,fieldBox_spaceCurl hB,hEd,hBc]
  linear_combination (norm := module) -hwj -hgc

lemma magneticResidual_box {E B j : Field} {ρ : ℝ × Vec → ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hj : ContDiff ℝ ∞ j) (hρ : ContDiff ℝ ∞ ρ)
    (hEw : ∀ t, 0<t → ∀ x, fieldBox E (t,x)=
      -waveGradient ρ (t,x)-dirD j (1,0) (t,x))
    (hBw : ∀ t, 0<t → ∀ x, fieldBox B (t,x)=spaceCurl j (t,x))
    {t : ℝ} (ht : 0<t) (x : Vec) : fieldBox (magneticResidual E B) (t,x)=0 := by
  have hBd := dirD_eq_of_eventuallyEq (positive_time_eventuallyEq hBw ht x) (1,0)
  rw [dirD_spaceCurl hj] at hBd
  have hEc := spaceCurl_eq_of_eventuallyEq (positive_time_eventuallyEq (F:=fieldBox E)
    (G:=fun p => -waveGradient ρ p-dirD j (1,0) p) hEw ht x)
  rw [spaceCurl_sub ((contDiff_waveGradient hρ).neg.differentiable (by simp))
    ((contDiff_dirD hj _).differentiable (by simp)),spaceCurl_neg] at hEc
  dsimp only at hEc
  rw [spaceCurl_waveGradient hρ,neg_zero,zero_sub] at hEc
  unfold magneticResidual
  rw [fieldBox_add (contDiff_dirD hB _) (contDiff_spaceCurl hE)]
  dsimp only
  rw [fieldBox_dirD hB,fieldBox_spaceCurl hE,hBd,hEc,add_neg_cancel]

lemma electricResidual_initial_deriv {E B j : Field} {ρ : ℝ × Vec → ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hj : ContDiff ℝ ∞ j) (hρ : ContDiff ℝ ∞ ρ)
    (hEw : ∀ x, fieldBox E (0,x)= -waveGradient ρ (0,x)-dirD j (1,0) (0,x))
    (hBt : ∀ x, dirD B (1,0) (0,x)= -spaceCurl E (0,x))
    (hdiv : ∀ x, spaceDiv E (0,x)=ρ (0,x)) (x : Vec) :
    dirD (electricResidual E B j) (1,0) (0,x)=0 := by
  have hBc := spaceCurl_of_slice_eq ((contDiff_dirD hB _).differentiable (by simp))
    ((contDiff_spaceCurl hE).neg.differentiable (by simp)) hBt x
  rw [spaceCurl_neg] at hBc
  have hgrad : waveGradient (spaceDiv E) (0,x)=waveGradient ρ (0,x) := by
    rw [waveGradient_slice ((contDiff_spaceDiv hE).differentiable (by simp)),
      waveGradient_slice (hρ.differentiable (by simp)),funext hdiv]
  have hw := fieldBox_curl_curl hE (0,x)
  rw [hEw,hgrad] at hw
  unfold electricResidual
  rw [dirD_add (((contDiff_dirD hE _).sub (contDiff_spaceCurl hB)).differentiable (by simp))
    (hj.differentiable (by simp)),dirD_sub ((contDiff_dirD hE _).differentiable (by simp))
      ((contDiff_spaceCurl hB).differentiable (by simp))]
  dsimp only
  rw [dirD_spaceCurl hB,hBc]
  linear_combination (norm := module) hw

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
lemma magneticResidual_initial_deriv {E B j : Field}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j)
    (hBw : ∀ x, fieldBox B (0,x)=spaceCurl j (0,x))
    (hEt : ∀ x, dirD E (1,0) (0,x)=spaceCurl B (0,x)-j (0,x))
    (hdiv : ∀ x, spaceDiv B (0,x)=0) (x : Vec) :
    dirD (magneticResidual E B) (1,0) (0,x)=0 := by
  have hEc := spaceCurl_of_slice_eq ((contDiff_dirD hE _).differentiable (by simp))
    (((contDiff_spaceCurl hB).sub hj).differentiable (by simp)) hEt x
  rw [spaceCurl_sub ((contDiff_spaceCurl hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hEc
  have hgrad : waveGradient (spaceDiv B) (0,x)=0 := by
    rw [waveGradient_slice ((contDiff_spaceDiv hB).differentiable (by simp)),funext hdiv]
    ext i; simp
  have hw := fieldBox_curl_curl hB (0,x)
  rw [hBw,hgrad,add_zero] at hw
  unfold magneticResidual
  rw [dirD_add ((contDiff_dirD hB _).differentiable (by simp))
    ((contDiff_spaceCurl hE).differentiable (by simp))]
  dsimp only
  rw [dirD_spaceCurl hE,hEc]
  linear_combination (norm := module) hw

lemma wave_system_implies_maxwell {E B j : Field} {ρ : ℝ × Vec → ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hj : ContDiff ℝ ∞ j) (hρ : ContDiff ℝ ∞ ρ)
    (hEw : ∀ t, 0 ≤ t → ∀ x, fieldBox E (t,x)= -waveGradient ρ (t,x)-dirD j (1,0) (t,x))
    (hBw : ∀ t, 0 ≤ t → ∀ x, fieldBox B (t,x)=spaceCurl j (t,x))
    (hcont : ∀ t, 0<t → ∀ x, dirD ρ (1,0) (t,x)+spaceDiv j (t,x)=0)
    (hEt : ∀ x, dirD E (1,0) (0,x)=spaceCurl B (0,x)-j (0,x))
    (hBt : ∀ x, dirD B (1,0) (0,x)= -spaceCurl E (0,x))
    (hDE : ∀ x, spaceDiv E (0,x)=ρ (0,x))
    (hDB : ∀ x, spaceDiv B (0,x)=0)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    dirD E (1,0) (t,x)=spaceCurl B (t,x)-j (t,x) ∧
    dirD B (1,0) (t,x)= -spaceCurl E (t,x) := by
  have hR : electricResidual E B j (t,x)=0 := by
    apply field_wave_zero (contDiff_electricResidual hE hB hj)
      (fun r hr => electricResidual_box hE hB hj hρ
        (fun r hr => hEw r hr.le) (fun r hr => hBw r hr.le) hcont hr) _
      (electricResidual_initial_deriv hE hB hj hρ (hEw 0 le_rfl) hBt hDE) ht x
    intro y
    simp only [electricResidual,hEt]
    module
  have hS : magneticResidual E B (t,x)=0 := by
    apply field_wave_zero (contDiff_magneticResidual hE hB)
      (fun r hr => magneticResidual_box hE hB hj hρ
        (fun r hr => hEw r hr.le) (fun r hr => hBw r hr.le) hr) _
      (magneticResidual_initial_deriv hE hB hj (hBw 0 le_rfl) hEt hDB) ht x
    intro y
    simp only [magneticResidual,hBt,neg_add_cancel]
  unfold electricResidual at hR
  unfold magneticResidual at hS
  constructor
  · linear_combination (norm := module) hR
  · linear_combination (norm := module) hS

def sourceField (J : Field) (p : ℝ × Vec) : Vec :=
  WithLp.toLp 2 (fun i => sourceWave (fun q => J q i) p)


lemma contDiff_sourceField {J : Field} (hJ : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (sourceField J) := by
  apply contDiff_euclidean.mpr
  intro i
  exact contDiff_sourceWave (contDiff_component hJ i)

lemma sourceField_initial (J : Field) (x : Vec) : sourceField J (0,x)=0 := by
  ext i
  exact sourceWave_initial_value (fun p => J p i) x

lemma sourceField_initial_deriv {J : Field} (hJ : ContDiff ℝ ∞ J) (x : Vec) :
    dirD (sourceField J) (1,0) (0,x)=0 := by
  ext i
  rw [← dirD_component ((contDiff_sourceField hJ).differentiable (by simp))]
  exact sourceWave_time_initial (contDiff_component hJ i) x

lemma sourceField_box {J : Field} (hJ : ContDiff ℝ ∞ J)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) : fieldBox (sourceField J) (t,x)=J (t,x) := by
  ext i
  exact sourceWave_box (contDiff_component hJ i) ht x

lemma freeField_fieldBox {G H : Vec → Vec} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) : fieldBox (freeField G H) (t,x)=0 := by
  ext i
  exact freeField_box hG hH ht x i

def maxwellElectric (E₀ B₀ : Vec → Vec) (ρ : ℝ × Vec → ℝ) (j : Field) : Field :=
  fun p => freeField E₀ (fun x => curl B₀ x-j (0,x)) p +
    sourceField (fun q => -waveGradient ρ q-dirD j (1,0) q) p

def maxwellMagnetic (E₀ B₀ : Vec → Vec) (j : Field) : Field :=
  fun p => freeField B₀ (fun x => -curl E₀ x) p+sourceField (spaceCurl j) p

lemma contDiff_maxwellElectric {E₀ B₀ : Vec → Vec} {ρ : ℝ × Vec → ℝ} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) :
    ContDiff ℝ ∞ (maxwellElectric E₀ B₀ ρ j) :=
  (contDiff_freeField hE ((contDiff_curl hB).sub (contDiff_field_slice hj 0))).add
    (contDiff_sourceField ((contDiff_waveGradient hρ).neg.sub (contDiff_dirD hj _)))

lemma contDiff_maxwellMagnetic {E₀ B₀ : Vec → Vec} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀) (hj : ContDiff ℝ ∞ j) :
    ContDiff ℝ ∞ (maxwellMagnetic E₀ B₀ j) :=
  (contDiff_freeField hB (contDiff_curl hE).neg).add
    (contDiff_sourceField (contDiff_spaceCurl hj))

lemma maxwellElectric_initial {E₀ B₀ : Vec → Vec} {ρ : ℝ × Vec → ℝ} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (x : Vec) : maxwellElectric E₀ B₀ ρ j (0,x)=E₀ x := by
  simp only [maxwellElectric,freeField_initial hE,sourceField_initial,add_zero]

lemma maxwellMagnetic_initial {E₀ B₀ : Vec → Vec} {j : Field}
    (hB : ContDiff ℝ ∞ B₀) (x : Vec) : maxwellMagnetic E₀ B₀ j (0,x)=B₀ x := by
  simp only [maxwellMagnetic,freeField_initial hB,sourceField_initial,add_zero]

lemma maxwellElectric_initial_deriv {E₀ B₀ : Vec → Vec} {ρ : ℝ × Vec → ℝ} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (x : Vec) :
    dirD (maxwellElectric E₀ B₀ ρ j) (1,0) (0,x)=curl B₀ x-j (0,x) := by
  unfold maxwellElectric
  rw [dirD_add ((contDiff_freeField hE ((contDiff_curl hB).sub
      (contDiff_field_slice hj 0))).differentiable (by simp))
    ((contDiff_sourceField ((contDiff_waveGradient hρ).neg.sub
      (contDiff_dirD hj _))).differentiable (by simp))]
  dsimp only
  rw [freeField_initial_deriv hE ((contDiff_curl hB).sub (contDiff_field_slice hj 0)),
    sourceField_initial_deriv ((contDiff_waveGradient hρ).neg.sub (contDiff_dirD hj _)),add_zero]

lemma maxwellMagnetic_initial_deriv {E₀ B₀ : Vec → Vec} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hj : ContDiff ℝ ∞ j) (x : Vec) :
    dirD (maxwellMagnetic E₀ B₀ j) (1,0) (0,x)= -curl E₀ x := by
  unfold maxwellMagnetic
  rw [dirD_add ((contDiff_freeField hB (contDiff_curl hE).neg).differentiable (by simp))
    ((contDiff_sourceField (contDiff_spaceCurl hj)).differentiable (by simp))]
  dsimp only
  rw [freeField_initial_deriv hB (contDiff_curl hE).neg,
    sourceField_initial_deriv (contDiff_spaceCurl hj),add_zero]

lemma maxwellElectric_box {E₀ B₀ : Vec → Vec} {ρ : ℝ × Vec → ℝ} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    fieldBox (maxwellElectric E₀ B₀ ρ j) (t,x)= -waveGradient ρ (t,x)-dirD j (1,0) (t,x) := by
  unfold maxwellElectric
  rw [fieldBox_add (contDiff_freeField hE ((contDiff_curl hB).sub (contDiff_field_slice hj 0)))
    (contDiff_sourceField ((contDiff_waveGradient hρ).neg.sub (contDiff_dirD hj _)))]
  dsimp only
  rw [freeField_fieldBox hE ((contDiff_curl hB).sub (contDiff_field_slice hj 0)) ht,
    sourceField_box ((contDiff_waveGradient hρ).neg.sub (contDiff_dirD hj _)) ht,zero_add]

lemma maxwellMagnetic_box {E₀ B₀ : Vec → Vec} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hj : ContDiff ℝ ∞ j) {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    fieldBox (maxwellMagnetic E₀ B₀ j) (t,x)=spaceCurl j (t,x) := by
  unfold maxwellMagnetic
  rw [fieldBox_add (contDiff_freeField hB (contDiff_curl hE).neg)
    (contDiff_sourceField (contDiff_spaceCurl hj))]
  dsimp only
  rw [freeField_fieldBox hB (contDiff_curl hE).neg ht,sourceField_box (contDiff_spaceCurl hj) ht,zero_add]

lemma spaceDiv_of_slice_eq {F G : Field} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) {t : ℝ} (he : ∀ x, F (t,x)=G (t,x)) (x : Vec) :
    spaceDiv F (t,x)=spaceDiv G (t,x) := by
  rw [spaceDiv_slice hF,spaceDiv_slice hG,show (fun y => F (t,y)) =
    (fun y => G (t,y)) from funext he]

lemma maxwell_first_order {E₀ B₀ : Vec → Vec} {ρ : ℝ × Vec → ℝ} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j)
    (hcont : ∀ t, 0<t → ∀ x, dirD ρ (1,0) (t,x)+spaceDiv j (t,x)=0)
    (hDE : ∀ x, divergence E₀ x=ρ (0,x)) (hDB : ∀ x, divergence B₀ x=0)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    dirD (maxwellElectric E₀ B₀ ρ j) (1,0) (t,x)=
      spaceCurl (maxwellMagnetic E₀ B₀ j) (t,x)-j (t,x) ∧
    dirD (maxwellMagnetic E₀ B₀ j) (1,0) (t,x)=
      -spaceCurl (maxwellElectric E₀ B₀ ρ j) (t,x) := by
  have hEc := contDiff_maxwellElectric hE hB hρ hj
  have hBc := contDiff_maxwellMagnetic hE hB hj
  apply wave_system_implies_maxwell hEc hBc hj hρ
    (fun r hr => maxwellElectric_box hE hB hρ hj hr)
    (fun r hr => maxwellMagnetic_box hE hB hj hr) hcont
    (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y => ?_) ht x
  · rw [maxwellElectric_initial_deriv hE hB hρ hj,
      spaceCurl_slice (hBc.differentiable (by simp))]
    simp only [maxwellMagnetic_initial hB]
  · rw [maxwellMagnetic_initial_deriv hE hB hj,
      spaceCurl_slice (hEc.differentiable (by simp))]
    simp only [maxwellElectric_initial hE]
  · rw [spaceDiv_slice (hEc.differentiable (by simp))]
    simpa only [maxwellElectric_initial hE] using hDE y
  · rw [spaceDiv_slice (hBc.differentiable (by simp))]
    simpa only [maxwellMagnetic_initial hB] using hDB y


lemma spaceDiv_sub {F G : Field} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (p : ℝ × Vec) :
    spaceDiv (fun q => F q-G q) p=spaceDiv F p-spaceDiv G p := by
  simp only [spaceDiv,dirD_sub hF hG,PiLp.sub_apply,Finset.sum_sub_distrib]

lemma spaceDiv_neg (F : Field) (p : ℝ × Vec) :
    spaceDiv (fun q => -F q) p= -spaceDiv F p := by
  simp only [spaceDiv,dirD_neg_field,PiLp.neg_apply,Finset.sum_neg_distrib]

lemma scalar_time_constant {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdu : ∀ t, 0<t → ∀ x, dirD u (1,0) (t,x)=0)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) : u (t,x)=u (0,x) := by
  have hc : Continuous (fun r : ℝ => dirD u (1,0) (r,x)) :=
    (contDiff_dirD hu _).continuous.comp (continuous_id.prodMk continuous_const)
  have he : EqOn (fun r : ℝ => dirD u (1,0) (r,x)) (fun _ => (0:ℝ)) (Ioi 0) :=
    fun r hr => hdu r hr x
  have hder (r : ℝ) (hr : 0 ≤ r) : deriv (fun s : ℝ => u (s,x)) r=0 := by
    rw [deriv_slice_eq_dirD (hu.differentiable (by simp))]
    exact he.closure hc continuous_const (by simpa only [closure_Ioi,mem_Ici] using hr)
  have hdiff : Differentiable ℝ (fun r : ℝ => u (r,x)) :=
    (hu.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const x))
  have hn := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun r _hr => hdiff r) (C:=0) (fun r hr => by rw [hder r hr.1]; simp)
    ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩
  have hz : u (t,x)-u (0,x)=0 := norm_eq_zero.mp (le_antisymm (by simpa using hn) (norm_nonneg _))
  exact sub_eq_zero.mp hz

lemma maxwell_gauss_propagation {E B j : Field} {ρ : ℝ × Vec → ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hj : ContDiff ℝ ∞ j) (hρ : ContDiff ℝ ∞ ρ)
    (hfirst : ∀ t, 0 ≤ t → ∀ x,
      dirD E (1,0) (t,x)=spaceCurl B (t,x)-j (t,x) ∧
      dirD B (1,0) (t,x)= -spaceCurl E (t,x))
    (hcont : ∀ t, 0<t → ∀ x, dirD ρ (1,0) (t,x)+spaceDiv j (t,x)=0)
    (hDE : ∀ x, spaceDiv E (0,x)=ρ (0,x)) (hDB : ∀ x, spaceDiv B (0,x)=0)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) : spaceDiv E (t,x)=ρ (t,x) ∧ spaceDiv B (t,x)=0 := by
  have hdu : ∀ r, 0<r → ∀ y, dirD (fun p => spaceDiv E p-ρ p) (1,0) (r,y)=0 := by
    intro r hr y
    rw [dirD_sub ((contDiff_spaceDiv hE).differentiable (by simp))
      (hρ.differentiable (by simp))]
    dsimp only
    rw [dirD_spaceDiv hE,spaceDiv_of_slice_eq
      ((contDiff_dirD hE _).differentiable (by simp))
      (((contDiff_spaceCurl hB).sub hj).differentiable (by simp))
      (fun z => (hfirst r hr.le z).1),
      spaceDiv_sub ((contDiff_spaceCurl hB).differentiable (by simp))
        (hj.differentiable (by simp)),spaceDiv_spaceCurl hB]
    linarith [hcont r hr y]
  have hdv : ∀ r, 0<r → ∀ y, dirD (spaceDiv B) (1,0) (r,y)=0 := by
    intro r hr y
    rw [dirD_spaceDiv hB,spaceDiv_of_slice_eq
      ((contDiff_dirD hB _).differentiable (by simp))
      ((contDiff_spaceCurl hE).neg.differentiable (by simp))
      (fun z => (hfirst r hr.le z).2),spaceDiv_neg,spaceDiv_spaceCurl hE,neg_zero]
  constructor
  · have he := scalar_time_constant ((contDiff_spaceDiv hE).sub hρ) hdu ht x
    rw [hDE,sub_self] at he
    exact sub_eq_zero.mp he
  · rw [scalar_time_constant (contDiff_spaceDiv hB) hdv ht,hDB]

theorem constructed_maxwell_equations {E₀ B₀ : Vec → Vec} {ρ : ℝ × Vec → ℝ} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j)
    (hcont : ∀ t, 0<t → ∀ x, dirD ρ (1,0) (t,x)+spaceDiv j (t,x)=0)
    (hDE : ∀ x, divergence E₀ x=ρ (0,x)) (hDB : ∀ x, divergence B₀ x=0)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    let E := maxwellElectric E₀ B₀ ρ j
    let B := maxwellMagnetic E₀ B₀ j
    dirD E (1,0) (t,x)=spaceCurl B (t,x)-j (t,x) ∧
    dirD B (1,0) (t,x)= -spaceCurl E (t,x) ∧
    spaceDiv E (t,x)=ρ (t,x) ∧ spaceDiv B (t,x)=0 := by
  have hEc := contDiff_maxwellElectric hE hB hρ hj
  have hBc := contDiff_maxwellMagnetic hE hB hj
  have hfirst (r : ℝ) (hr : 0 ≤ r) (y : Vec) :=
    maxwell_first_order hE hB hρ hj hcont hDE hDB hr y
  refine ⟨(hfirst t ht x).1,(hfirst t ht x).2,?_⟩
  apply maxwell_gauss_propagation hEc hBc hj hρ hfirst hcont
    (fun y => ?_) (fun y => ?_) ht x
  · rw [spaceDiv_slice (hEc.differentiable (by simp))]
    simpa only [maxwellElectric_initial hE] using hDE y
  · rw [spaceDiv_slice (hBc.differentiable (by simp))]
    simpa only [maxwellMagnetic_initial hB] using hDB y

lemma causal_local_energy_bound {e : ℝ × Vec → ℝ} {S : Field} {T R ε : ℝ}
    (he : ContDiff ℝ ∞ e) (hS : ContDiff ℝ ∞ S)
    (hT : 0 ≤ T) (hR : T ≤ R) (hε : 0<ε)
    (he0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e (t,x))
    (hflux : ∀ t ∈ Ioo 0 T, ∀ x, ‖S (t,x)‖ ≤ e (t,x))
    (hcons : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun r => e (r,x)) t+divergence (fun y => S (t,y)) x=0)
    (x₀ : Vec) :
    (∫ x : Vec, coneCutoff R ε x₀ (T,x)*e (T,x))  ≤
      ∫ x : Vec, coneCutoff R ε x₀ (0,x)*e (0,x) := by
  let g := coneCutoff R ε x₀
  let G : ℝ → ℝ := fun t => ∫ x : Vec, g (t,x)*e (t,x)
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 R := fun t ht => ⟨ht.1,ht.2.trans hR⟩
  have hgc : ContDiff ℝ 1 g := contDiff_coneCutoff R ε x₀
  have hgz : ∀ t ∈ Icc 0 T, ∀ x ∉ closedBall x₀ R, g (t,x)=0 := by
    intro t ht x hx
    exact coneCutoff_zero_outside hε (hsub ht) hx
  have hGc : ContinuousOn G (Icc 0 T) := by
    apply continuousOn_integral_uniform_support (isCompact_closedBall x₀ R)
      (hgc.continuous.continuousOn.mul he.continuous.continuousOn)
    intro t ht x hx
    change g (t,x)*e (t,x)=0
    rw [hgz t ht x hx,zero_mul]
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    deriv_moving_local_energy isOpen_Ioo (he.of_le (by simp)).contDiffOn
      (hS.of_le (by simp)).contDiffOn hcons (isCompact_closedBall x₀ R) hgc.contDiffOn
      (fun r hr x hx => hgz r ⟨hr.1.le,hr.2.le⟩ x hx) ht
  have hanti : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hGc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ht).deriv]
      apply integral_nonpos
      intro x
      exact cone_energy_integrand_nonpos hε (hsub ⟨ht.1.le,ht.2.le⟩).2
        (he0 t ⟨ht.1.le,ht.2.le⟩ x) (hflux t ht x) x x₀
  exact hanti ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT

lemma coneCutoff_one_on_ball {T r : ℝ} (hr : 0 ≤ r) {x : Vec}
    (hx : x ∈ closedBall (0:Vec) r) : coneCutoff (T+r+1) 1 0 (T,x)=1 := by
  apply Real.smoothTransition.one_of_one_le
  have hn : ‖x‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hx
  dsimp [coneArgument]
  simp only [sub_zero,div_one]
  nlinarith [sq_le_sq₀ (norm_nonneg x) hr |>.mpr hn]

lemma causal_energy_integrable {e : ℝ × Vec → ℝ} {S : Field} {T : ℝ}
    (he : ContDiff ℝ ∞ e) (hS : ContDiff ℝ ∞ S) (hT : 0 ≤ T)
    (he0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e (t,x))
    (hflux : ∀ t ∈ Ioo 0 T, ∀ x, ‖S (t,x)‖ ≤ e (t,x))
    (hcons : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun r => e (r,x)) t+divergence (fun y => S (t,y)) x=0)
    (hinit : Integrable (fun x => e (0,x))) :
    Integrable (fun x => e (T,x)) ∧ (∫ x : Vec, e (T,x)) ≤ ∫ x : Vec, e (0,x) := by
  have hball (n : ℕ) : (∫ x in closedBall (0:Vec) (n:ℝ), e (T,x))  ≤  ∫ x : Vec, e (0,x) := by
    let R : ℝ := T+(n:ℝ)+1
    let g := coneCutoff R 1 (0:Vec)
    have hR : T ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hgC (t : ℝ) (ht : t∈Icc 0 T) : HasCompactSupport (fun x => g (t,x)) :=
      compactSupport_of_zero_off (isCompact_closedBall (0:Vec) R)
        (fun x hx => coneCutoff_zero_outside (by norm_num) ⟨ht.1,ht.2.trans hR⟩ hx)
    have hgc (t : ℝ) : Continuous (fun x => g (t,x)) :=
      (contDiff_coneCutoff R 1 (0:Vec) (k:=1)).continuous.comp (continuous_const.prodMk continuous_id)
    have hI (t : ℝ) (ht : t∈Icc 0 T) : Integrable (fun x => g (t,x)*e (t,x)) :=
      ((hgc t).mul (he.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (hgC t ht).mul_right
    calc
      _ = ∫ x in closedBall (0:Vec) (n:ℝ), g (T,x)*e (T,x) := by
        apply setIntegral_congr_fun isClosed_closedBall.measurableSet
        intro x hx
        change e (T,x)=g (T,x)*e (T,x)
        rw [show g (T,x)=1 from coneCutoff_one_on_ball (Nat.cast_nonneg n) hx,one_mul]
      _  ≤  ∫ x : Vec, g (T,x)*e (T,x) :=
        setIntegral_le_integral (hI T ⟨hT,le_rfl⟩) (ae_of_all _ (fun x =>
          mul_nonneg (Real.smoothTransition.nonneg _) (he0 T ⟨hT,le_rfl⟩ x)))
      _  ≤  ∫ x : Vec, g (0,x)*e (0,x) :=
        causal_local_energy_bound he hS hT hR (by norm_num) he0 hflux hcons 0
      _  ≤  ∫ x : Vec, e (0,x) := by
        apply integral_mono (hI 0 ⟨le_rfl,hT⟩) hinit
        intro x
        exact mul_le_of_le_one_left (he0 0 ⟨le_rfl,hT⟩ x) (Real.smoothTransition.le_one _)
  have hcov : AECover (volume : Measure Vec) atTop (fun n : ℕ => closedBall (0:Vec) (n:ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have hIt : Integrable (fun x => e (T,x)) :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae (∫ x : Vec, e (0,x))
      (fun _ => (he.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)) (ae_of_all _ (he0 T ⟨hT,le_rfl⟩)) (Eventually.of_forall hball)
  exact ⟨hIt,le_of_tendsto (hcov.integral_tendsto_of_countably_generated hIt) (Eventually.of_forall hball)⟩

lemma divergence_neg (F : Vec → Vec) (x : Vec) :
    divergence (fun y => -F y) x= -divergence F x := by
  simp only [divergence,PiLp.neg_apply,spatialPartial,fderiv_fun_neg,neg_apply,
    Finset.sum_neg_distrib]

lemma causal_energy_conserved {e : ℝ × Vec → ℝ} {S : Field} {T : ℝ}
    (he : ContDiff ℝ ∞ e) (hS : ContDiff ℝ ∞ S) (hT : 0 ≤ T)
    (he0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e (t,x))
    (hflux : ∀ t ∈ Ioo 0 T, ∀ x, ‖S (t,x)‖ ≤ e (t,x))
    (hcons : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun r => e (r,x)) t+divergence (fun y => S (t,y)) x=0)
    (hinit : Integrable (fun x => e (0,x))) :
    Integrable (fun x => e (T,x)) ∧ (∫ x : Vec, e (T,x))=∫ x : Vec, e (0,x) := by
  obtain ⟨hIt,hle⟩ := causal_energy_integrable he hS hT he0 hflux hcons hinit
  let R : ℝ × Vec → ℝ × Vec := fun p => (T-p.1,p.2)
  have hR : ContDiff ℝ ∞ R := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hrev : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun r => e (T-r,x)) t+divergence (fun y => -S (T-t,y)) x=0 := by
    intro t ht x
    have hdt := ((he.differentiable (by simp)).comp
      (differentiable_id.prodMk (differentiable_const x)) (T-t)).hasDerivAt
    have hh := hdt.comp t ((hasDerivAt_id t).const_sub T)
    change HasDerivAt (fun r => e (T-r,x)) (deriv (fun r => e (r,x)) (T-t) * (-1)) t at hh
    rw [hh.deriv,divergence_neg]
    have hhcons := hcons (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ x
    dsimp only [Function.comp_def] at *
    linarith
  have hrevi : Integrable (fun x => e (T-(0:ℝ),x)) := by simpa using hIt
  have hy := causal_energy_integrable (he.comp hR) (hS.comp hR).neg hT
    (fun t ht x => he0 (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ x)
    (fun t ht x => by
      simpa only [Function.comp_def,R,norm_neg] using
        (hflux (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ x))
    hrev hrevi
  refine ⟨hIt,le_antisymm hle ?_⟩
  simpa only [Function.comp_def,R,sub_self,sub_zero] using hy.2

def maxwellEnergy (E B : Field) (p : ℝ × Vec) : ℝ := (‖E p‖^2+‖B p‖^2)/2

def maxwellFlux (E B : Field) (p : ℝ × Vec) : Vec := cross (E p) (B p)

lemma contDiff_maxwellEnergy {E B : Field} (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (maxwellEnergy E B) := ((hE.norm_sq ℝ).add (hB.norm_sq ℝ)).div_const 2

lemma contDiff_maxwellFlux {E B : Field} (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (maxwellFlux E B) := contDiff_cross.comp (hE.prodMk hB)

lemma maxwellEnergy_nonneg (E B : Field) (p : ℝ × Vec) : 0  ≤  maxwellEnergy E B p := by
  unfold maxwellEnergy; positivity

lemma maxwellFlux_le (E B : Field) (p : ℝ × Vec) : ‖maxwellFlux E B p‖  ≤  maxwellEnergy E B p :=
  poynting_norm_le_energy (E p) (B p)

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
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace RVM
























end RVM

end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace RVM
lemma vacuum_energy_conservation {E B : Field}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hfirst : ∀ t, 0 ≤ t → ∀ x, dirD E (1,0) (t,x)=spaceCurl B (t,x) ∧
      dirD B (1,0) (t,x)= -spaceCurl E (t,x))
    (hE0 : MemLp (fun x => E (0,x)) 2 volume) (hB0 : MemLp (fun x => B (0,x)) 2 volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => maxwellEnergy E B (t,x)) ∧
    (∫ x : Vec, maxwellEnergy E B (t,x))=∫ x : Vec, maxwellEnergy E B (0,x) := by
  apply causal_energy_conserved (contDiff_maxwellEnergy hE hB) (contDiff_maxwellFlux hE hB) ht
    (fun _ _ _ => maxwellEnergy_nonneg _ _ _)
    (fun _ _ _ => maxwellFlux_le _ _ _) (fun r hr x => ?_)
    (((memLp_two_iff_integrable_sq_norm hE0.aestronglyMeasurable).mp hE0).add
      ((memLp_two_iff_integrable_sq_norm hB0.aestronglyMeasurable).mp hB0) |>.div_const 2)
  have h1 := (hfirst r hr.1.le x).1
  have h2 := (hfirst r hr.1.le x).2
  have hh := maxwell_energy_balance (hE.differentiable (by simp) (r,x))
    (hB.differentiable (by simp) (r,x)) (j:=0) (by
      rw [deriv_slice_eq_dirD (hE.differentiable (by simp)),
        ← spaceCurl_slice (hB.differentiable (by simp)),h1,sub_self,neg_zero]) (by
      rw [deriv_slice_eq_dirD (hB.differentiable (by simp)),
        ← spaceCurl_slice (hE.differentiable (by simp)),h2,neg_add_cancel])
  simpa only [maxwellEnergy,maxwellFlux,dot,PiLp.zero_apply,mul_zero,Finset.sum_const_zero,neg_zero] using hh

lemma vacuum_memLp {E B : Field}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hfirst : ∀ t, 0 ≤ t → ∀ x, dirD E (1,0) (t,x)=spaceCurl B (t,x) ∧
      dirD B (1,0) (t,x)= -spaceCurl E (t,x))
    (hE0 : MemLp (fun x => E (0,x)) 2 volume) (hB0 : MemLp (fun x => B (0,x)) 2 volume)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (fun x => E (t,x)) 2 volume ∧ MemLp (fun x => B (t,x)) 2 volume := by
  have hI := ((vacuum_energy_conservation hE hB hfirst hE0 hB0 ht).1).const_mul 2
  have hEc : Continuous (fun x : Vec => E (t,x)) :=
    hE.continuous.comp (continuous_const.prodMk continuous_id)
  have hBc : Continuous (fun x : Vec => B (t,x)) :=
    hB.continuous.comp (continuous_const.prodMk continuous_id)
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hEc.aestronglyMeasurable).mpr
    apply hI.mono_nonneg (hEc.norm.pow 2).aestronglyMeasurable (ae_of_all _ (fun x => sq_nonneg _))
    filter_upwards with x
    simp only [Pi.pow_apply]
    dsimp only [maxwellEnergy]
    nlinarith [sq_nonneg ‖B (t,x)‖]
  · apply (memLp_two_iff_integrable_sq_norm hBc.aestronglyMeasurable).mpr
    apply hI.mono_nonneg (hBc.norm.pow 2).aestronglyMeasurable (ae_of_all _ (fun x => sq_nonneg _))
    filter_upwards with x
    simp only [Pi.pow_apply]
    dsimp only [maxwellEnergy]
    nlinarith [sq_nonneg ‖E (t,x)‖]

lemma norm_sub_sq_le_twice (x y : Vec) :
    ‖x-y‖^2  ≤  2*‖x‖^2+2*‖y‖^2 := by
  have h := norm_sub_le x y
  nlinarith [norm_nonneg (x-y),norm_nonneg x,norm_nonneg y,sq_nonneg (‖x‖-‖y‖)]

lemma pair_sq_difference_tendsto {E B : Field}
    (hE : Continuous E) (hB : Continuous B)
    (hLp : ∀ t, 0 ≤ t → MemLp (fun x => E (t,x)) 2 volume ∧
      MemLp (fun x => B (t,x)) 2 volume)
    (henergy : ContinuousOn (fun t => ∫ x : Vec, ‖E (t,x)‖^2+‖B (t,x)‖^2) (Ici 0))
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => ∫ x : Vec, ‖E (t,x)-E (s,x)‖^2+‖B (t,x)-B (s,x)‖^2)
      (𝓝[Ici 0] s) (𝓝 0) := by
  let e : ℝ → Vec → ℝ := fun t x => ‖E (t,x)‖^2+‖B (t,x)‖^2
  let D : ℝ → Vec → ℝ := fun t x => ‖E (t,x)-E (s,x)‖^2+‖B (t,x)-B (s,x)‖^2
  let g : ℝ → Vec → ℝ := fun t x => min (4*e s x) (2*e t x+2*e s x-D t x)
  have heI (t : ℝ) (ht : 0 ≤ t) : Integrable (e t) :=
    ((memLp_two_iff_integrable_sq_norm (hLp t ht).1.aestronglyMeasurable).mp (hLp t ht).1).add
      ((memLp_two_iff_integrable_sq_norm (hLp t ht).2.aestronglyMeasurable).mp (hLp t ht).2)
  have hDI (t : ℝ) (ht : 0 ≤ t) : Integrable (D t) := by
    have hEt := (hLp t ht).1.sub (hLp s hs).1
    have hBt := (hLp t ht).2.sub (hLp s hs).2
    exact ((memLp_two_iff_integrable_sq_norm hEt.aestronglyMeasurable).mp hEt).add
      ((memLp_two_iff_integrable_sq_norm hBt.aestronglyMeasurable).mp hBt)
  have hD0 (t : ℝ) (x : Vec) : 0 ≤ D t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he0 (t : ℝ) (x : Vec) : 0 ≤ e t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDle (t : ℝ) (x : Vec) : D t x ≤ 2*e t x+2*e s x := by
    have h1 := norm_sub_sq_le_twice (E (t,x)) (E (s,x))
    have h2 := norm_sub_sq_le_twice (B (t,x)) (B (s,x))
    dsimp only [D,e]
    linarith
  have hg0 (t : ℝ) (x : Vec) : 0 ≤ g t x :=
    le_min (mul_nonneg (by norm_num) (he0 s x)) (sub_nonneg.mpr (hDle t x))
  have hgI (t : ℝ) (ht : 0 ≤ t) : Integrable (g t) :=
    ((heI s hs).const_mul 4).inf (((heI t ht).const_mul 2).add ((heI s hs).const_mul 2) |>.sub (hDI t ht))
  have hgc (x : Vec) : Continuous (fun t => g t x) := by
    apply continuous_const.min
    exact ((((hE.comp (continuous_id.prodMk continuous_const)).norm.pow 2).add
      ((hB.comp (continuous_id.prodMk continuous_const)).norm.pow 2)).const_mul 2 |>.add continuous_const |>.sub
      ((((hE.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm.pow 2).add
        (((hB.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm.pow 2)))
  have hgs (x : Vec) : g s x=4*e s x := by
    dsimp only [g,D]
    simp only [sub_self,norm_zero,zero_pow (by norm_num : 2≠0),add_zero,sub_zero]
    rw [show 2*e s x+2*e s x=4*e s x by ring,min_self]
  have hglim : Tendsto (fun t => ∫ x : Vec, g t x) (𝓝[Ici 0] s) (𝓝 (4*∫ x : Vec, e s x)) := by
    rw [← integral_const_mul]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4*e s x)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hgI t ht).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => ae_of_all _ (fun x => by
        rw [Real.norm_of_nonneg (hg0 t x)]
        exact min_le_left _ _))
    · exact (heI s hs).const_mul 4
    · exact ae_of_all _ (fun x => by
        simpa only [hgs] using
          ((hgc x).continuousAt (x:=s)).continuousWithinAt (s:=Ici 0) |>.tendsto)
  have hlim : Tendsto (fun t => 2*(∫ x : Vec, e t x)+2*(∫ x : Vec, e s x)-∫ x : Vec, g t x)
      (𝓝[Ici 0] s) (𝓝 0) := by
    have hh := (((henergy s hs).tendsto.const_mul 2).add_const (2*∫ x : Vec, e s x)).sub hglim
    convert hh using 1
    dsimp only [e]
    congr 1
    ring
  apply squeeze_zero' (Eventually.of_forall (fun t => integral_nonneg (hD0 t))) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hm : (∫ x : Vec, g t x) ≤ ∫ x : Vec, 2*e t x+2*e s x-D t x :=
    integral_mono (hgI t ht) (((heI t ht).const_mul 2).add ((heI s hs).const_mul 2) |>.sub (hDI t ht))
      (fun x => min_le_right _ _)
  have hsum : Integrable (fun x => 2*e t x+2*e s x) :=
    ((heI t ht).const_mul 2).add ((heI s hs).const_mul 2)
  rw [integral_sub hsum (hDI t ht),
    integral_add ((heI t ht).const_mul 2) ((heI s hs).const_mul 2),integral_const_mul,integral_const_mul] at hm
  linarith

lemma L2_norm_sub_sq_eq_integral {u v : Lp Vec 2 (volume : Measure Vec)}
    {f g : Vec → Vec} (hu : (u : Vec → Vec) =ᵐ[volume] f)
    (hv : (v : Vec → Vec) =ᵐ[volume] g) :
    ‖u-v‖^2=∫ x : Vec, ‖f x-g x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v,hu,hv] with x hsub hf hg
  rw [hsub]
  simp only [Pi.sub_apply,hf,hg,real_inner_self_eq_norm_sq]

lemma timeContinuousL2_of_continuous_energy {E B : Field}
    (hE : Continuous E) (hB : Continuous B)
    (hLp : ∀ t, 0 ≤ t → MemLp (fun x => E (t,x)) 2 volume ∧
      MemLp (fun x => B (t,x)) 2 volume)
    (henergy : ContinuousOn (fun t => ∫ x : Vec, ‖E (t,x)‖^2+‖B (t,x)‖^2) (Ici 0)) :
    TimeContinuousL2 E ∧ TimeContinuousL2 B := by
  classical
  let E₂ : ℝ → Lp Vec 2 (volume : Measure Vec) := fun t =>
    if ht : 0 ≤ t then (hLp t ht).1.toLp (fun x => E (t,x)) else 0
  let B₂ : ℝ → Lp Vec 2 (volume : Measure Vec) := fun t =>
    if ht : 0 ≤ t then (hLp t ht).2.toLp (fun x => B (t,x)) else 0
  have hEe (t : ℝ) (ht : 0 ≤ t) : (E₂ t : Vec → Vec) =ᵐ[volume] (fun x => E (t,x)) := by
    dsimp only [E₂]; rw [dif_pos ht]; exact MemLp.coeFn_toLp _
  have hBe (t : ℝ) (ht : 0 ≤ t) : (B₂ t : Vec → Vec) =ᵐ[volume] (fun x => B (t,x)) := by
    dsimp only [B₂]; rw [dif_pos ht]; exact MemLp.coeFn_toLp _
  have hlim (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun t => ‖E₂ t-E₂ s‖^2+‖B₂ t-B₂ s‖^2) (𝓝[Ici 0] s) (𝓝 0) := by
    apply (pair_sq_difference_tendsto hE hB hLp henergy hs).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [L2_norm_sub_sq_eq_integral (hEe t ht) (hEe s hs),
      L2_norm_sub_sq_eq_integral (hBe t ht) (hBe s hs)]
    have hEt := (hLp t ht).1.sub (hLp s hs).1
    have hBt := (hLp t ht).2.sub (hLp s hs).2
    exact (integral_add
      ((memLp_two_iff_integrable_sq_norm hEt.aestronglyMeasurable).mp hEt)
      ((memLp_two_iff_integrable_sq_norm hBt.aestronglyMeasurable).mp hBt))
  have hEc : ContinuousOn E₂ (Ici 0) := by
    intro s hs
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hsq := squeeze_zero' (Eventually.of_forall (fun t : ℝ => sq_nonneg ‖E₂ t-E₂ s‖))
      (Eventually.of_forall (fun t : ℝ => le_add_of_nonneg_right (sq_nonneg ‖B₂ t-B₂ s‖))) (hlim s hs)
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hBc : ContinuousOn B₂ (Ici 0) := by
    intro s hs
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hsq := squeeze_zero' (Eventually.of_forall (fun t : ℝ => sq_nonneg ‖B₂ t-B₂ s‖))
      (Eventually.of_forall (fun t : ℝ => le_add_of_nonneg_left (sq_nonneg ‖E₂ t-E₂ s‖))) (hlim s hs)
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  exact ⟨⟨E₂,hEc,hEe⟩,⟨B₂,hBc,hBe⟩⟩

theorem vacuum_timeContinuousL2 {E B : Field}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hfirst : ∀ t, 0 ≤ t → ∀ x, dirD E (1,0) (t,x)=spaceCurl B (t,x) ∧
      dirD B (1,0) (t,x)= -spaceCurl E (t,x))
    (hE0 : MemLp (fun x => E (0,x)) 2 volume) (hB0 : MemLp (fun x => B (0,x)) 2 volume) :
    TimeContinuousL2 E ∧ TimeContinuousL2 B := by
  apply timeContinuousL2_of_continuous_energy hE.continuous hB.continuous
    (fun t ht => vacuum_memLp hE hB hfirst hE0 hB0 ht)
  have heq (t : ℝ) (ht : t∈Ici 0) :
      (∫ x : Vec, ‖E (t,x)‖^2+‖B (t,x)‖^2)=2*∫ x : Vec, maxwellEnergy E B (0,x) := by
    calc
      _ = 2*∫ x : Vec, maxwellEnergy E B (t,x) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by dsimp only [maxwellEnergy]; ring)
      _ = _ := congrArg (fun y : ℝ => 2*y) (vacuum_energy_conservation hE hB hfirst hE0 hB0 ht).2
  exact continuousOn_const.congr (fun t ht => heq t ht)

def freeMaxwellElectric (E₀ B₀ : Vec → Vec) : Field :=
  maxwellElectric E₀ B₀ (fun p => divergence E₀ p.2) 0

def freeMaxwellMagnetic (E₀ B₀ : Vec → Vec) : Field := maxwellMagnetic E₀ B₀ 0

lemma initialCharge_conserved {E₀ : Vec → Vec} (hE : ContDiff ℝ ∞ E₀)
    (p : ℝ × Vec) :
    dirD (fun z : ℝ × Vec => divergence E₀ z.2) (1,0) p+spaceDiv (0:Field) p=0 := by
  rcases p with ⟨t,x⟩
  have hρ : ContDiff ℝ ∞ (fun z : ℝ × Vec => divergence E₀ z.2) :=
    (contDiff_divergence hE).comp contDiff_snd
  rw [← deriv_slice_eq_dirD (hρ.differentiable (by simp))]
  simp [spaceDiv,dirD]

lemma freeMaxwell_equations {E₀ B₀ : Vec → Vec}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hDB : ∀ x, divergence B₀ x=0) {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    dirD (freeMaxwellElectric E₀ B₀) (1,0) (t,x)=spaceCurl (freeMaxwellMagnetic E₀ B₀) (t,x) ∧
    dirD (freeMaxwellMagnetic E₀ B₀) (1,0) (t,x)= -spaceCurl (freeMaxwellElectric E₀ B₀) (t,x) ∧
    spaceDiv (freeMaxwellElectric E₀ B₀) (t,x)=divergence E₀ x ∧
    spaceDiv (freeMaxwellMagnetic E₀ B₀) (t,x)=0 := by
  have hh := constructed_maxwell_equations (j:=0) hE hB
    ((contDiff_divergence hE).comp contDiff_snd) (contDiff_const : ContDiff ℝ ∞ (0:Field))
    (fun t _ x => initialCharge_conserved hE (t,x)) (fun _ => rfl) hDB ht x
  change dirD (freeMaxwellElectric E₀ B₀) (1,0) (t,x)=spaceCurl (freeMaxwellMagnetic E₀ B₀) (t,x)-(0:Vec) ∧
    dirD (freeMaxwellMagnetic E₀ B₀) (1,0) (t,x)= -spaceCurl (freeMaxwellElectric E₀ B₀) (t,x) ∧
    spaceDiv (freeMaxwellElectric E₀ B₀) (t,x)=divergence E₀ x ∧
    spaceDiv (freeMaxwellMagnetic E₀ B₀) (t,x)=0 at hh
  simpa only [sub_zero] using hh

theorem freeMaxwell_evolution {E₀ B₀ : Vec → Vec}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hE0 : MemLp E₀ 2 volume) (hB0 : MemLp B₀ 2 volume)
    (hDB : ∀ x, divergence B₀ x=0) :
    let E := freeMaxwellElectric E₀ B₀
    let B := freeMaxwellMagnetic E₀ B₀
    ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ B ∧
    (∀ x, E (0,x)=E₀ x ∧ B (0,x)=B₀ x) ∧
    TimeContinuousL2 E ∧ TimeContinuousL2 B ∧
    (∀ t, 0 ≤ t → ∀ x,
      dirD E (1,0) (t,x)=spaceCurl B (t,x) ∧
      dirD B (1,0) (t,x)= -spaceCurl E (t,x) ∧
      spaceDiv E (t,x)=divergence E₀ x ∧ spaceDiv B (t,x)=0) := by
  have hEc : ContDiff ℝ ∞ (freeMaxwellElectric E₀ B₀) :=
    contDiff_maxwellElectric hE hB ((contDiff_divergence hE).comp contDiff_snd) contDiff_const
  have hBc : ContDiff ℝ ∞ (freeMaxwellMagnetic E₀ B₀) :=
    contDiff_maxwellMagnetic hE hB contDiff_const
  have hEi (x : Vec) : freeMaxwellElectric E₀ B₀ (0,x)=E₀ x := maxwellElectric_initial hE x
  have hBi (x : Vec) : freeMaxwellMagnetic E₀ B₀ (0,x)=B₀ x := maxwellMagnetic_initial hB x
  have hfirst (t : ℝ) (ht : 0 ≤ t) (x : Vec) := freeMaxwell_equations hE hB hDB ht x
  have hEI : MemLp (fun x => freeMaxwellElectric E₀ B₀ (0,x)) 2 volume := by
    simpa only [hEi] using hE0
  have hBI : MemLp (fun x => freeMaxwellMagnetic E₀ B₀ (0,x)) 2 volume := by
    simpa only [hBi] using hB0
  obtain ⟨hEl2,hBl2⟩ := vacuum_timeContinuousL2 hEc hBc
    (fun t ht x => ⟨(hfirst t ht x).1,(hfirst t ht x).2.1⟩) hEI hBI
  exact ⟨hEc,hBc,(fun x => ⟨hEi x,hBi x⟩),hEl2,hBl2,hfirst⟩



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

lemma PhaseFlowOn.position_lipschitz {E B : Field} {T : ℝ}
    (F : PhaseFlowOn E B T) (z : Phase) :
    LipschitzOnWith 1 (fun t => (F.flow z t).1) (Icc 0 T) := by
  apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (F.ode z t ht).fst)
  intro t _
  exact_mod_cast (norm_velocity_lt_one (F.flow z t).2).le

lemma PhaseFlowOn.continuousOn_joint {E B : Field} {T : ℝ}
    (F : PhaseFlowOn E B T) (hT : 0≤T)
    (hE : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContinuousOn B (Icc 0 T ×ˢ (univ : Set Vec))) :
    ContinuousOn (fun p : ℝ × Phase => F.flow p.2 p.1)
      (Icc 0 T ×ˢ (univ : Set Phase)) := by
  intro p hp
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall p.2.1 (T+1))).bddAbove_image
    ((hE.norm.add hB.norm).mono (prod_mono Subset.rfl (subset_univ _)))
  let L : ℝ≥0 := ⟨max 1 M, zero_le_one.trans (le_max_left _ _)⟩
  have hpos (z : Phase) (hz : z ∈ ball p.2 (1/2:ℝ)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (F.flow z t).1 ∈ closedBall p.2.1 (T+1) := by
    have hh := (F.position_lipschitz z).dist_le_mul t ht 0 ⟨le_rfl,hT⟩
    simp only [F.initial,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz' : dist z.1 p.2.1 < (1/2:ℝ) := (le_max_left _ _).trans_lt hz
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have hLip (z : Phase) (hz : z ∈ ball p.2 (1/2:ℝ)) :
      LipschitzOnWith L (F.flow z) (Icc 0 T) := by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (F.ode z)
    intro t ht
    apply NNReal.coe_le_coe.mp
    change ‖lorentzField E B (t,F.flow z t)‖ ≤ max 1 M
    rw [lorentzField,lorentzPhase,Prod.norm_def]
    apply max_le
    · exact (norm_velocity_lt_one _).le.trans (le_max_left _ _)
    · calc
        _ ≤ ‖E (t,(F.flow z t).1)‖+‖B (t,(F.flow z t).1)‖ := by
          exact (norm_add_le _ _).trans (add_le_add le_rfl
            ((norm_cross_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one _).le)))
        _ ≤ M := hM ⟨(t,(F.flow z t).1),⟨ht,hpos z hz t ht⟩,rfl⟩
        _ ≤ _ := le_max_right _ _
  have hc : ContinuousAt (fun z => F.flow z p.1) p.2 := (F.label p.2 p.1 hp.1).continuousAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hlabel⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨min (1/2:ℝ) (min δ (ε/(2*((L:ℝ)+1)))),by positivity,?_⟩
  intro q hq hdist
  have hd₁ : dist q.1 p.1 < ε/(2*((L:ℝ)+1)) :=
    (le_max_left _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hd₂ : dist q.2 p.2 < δ :=
    (le_max_right _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hqball : q.2 ∈ ball p.2 (1/2:ℝ) :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hh : (L:ℝ)*dist q.1 p.1 < ε/2 := by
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

lemma contDiff_spaceDerivative {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spaceDerivative f) := by
  have h := (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_comp
    (contDiff_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  convert h using 1
  funext z
  exact ((hf.differentiable (by simp) z).hasFDerivAt.comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv

lemma smooth_ode_unique {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ × E → E} {T : ℝ}
    (hf : ContDiff ℝ 1 f) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (f (t,α t)) (Icc 0 T) t)
    (hβ : ∀ t ∈ Icc 0 T, HasDerivWithinAt β (f (t,β t)) (Icc 0 T) t)
    (h0 : α 0 = β 0) : EqOn α β (Icc 0 T) := by
  have hαc := HasDerivWithinAt.continuousOn hα
  have hβc := HasDerivWithinAt.continuousOn hβ
  obtain ⟨R,hR⟩ := ((isCompact_Icc.image_of_continuousOn hαc).union
    (isCompact_Icc.image_of_continuousOn hβc)).isBounded.subset_closedBall (0 : E)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall (0 : E) R))
    (isCompact_Icc.prod (isCompact_closedBall (0 : E) R))
  apply ODE_solution_unique_of_mem_Icc_right (v := fun t x => f (t,x))
    (s := fun _ => closedBall (0 : E) R) (K := K) _ hαc _ _ hβc _ _ h0
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist x y)]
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

def BoundedFlowRegularity (n : ℕ) : Prop :=
  ∀ (E Z : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : ℝ × E → E) (T L : ℝ) (U : Set Z) (g : Z → E) (α : Z → ℝ → E),
    0 < T → 0 ≤ L → ContDiff ℝ ∞ f →
    (∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L) →
    IsOpen U → ContDiffOn ℝ ∞ g U →
    (∀ x ∈ U, α x 0 = g x) →
    (∀ x ∈ U, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) →
    ContDiffOn ℝ n (fun z : ℝ × Z => α z.2 z.1) (Ioo 0 T ×ˢ U)

lemma bounded_cutoff_vector_field {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ × E → E} (hf : ContDiff ℝ ∞ f) (T R : ℝ) :
    ∃ g : ℝ × E → E, ∃ L : ℝ, 0 ≤ L ∧ ContDiff ℝ ∞ g ∧
      (∀ t ∈ Icc 0 T, ∀ x, ‖g (t,x)‖ ≤ L) ∧
      ∀ t x, x ∈ closedBall (0 : E) R → g (t,x) = f (t,x) := by
  let χ : ContDiffBump (0 : E) := ⟨max 0 R + 1,max 0 R + 2,by positivity,by linarith⟩
  let g : ℝ × E → E := fun z => χ z.2 • f z
  have hg : ContDiff ℝ ∞ g := (χ.contDiff.comp contDiff_snd).smul hf
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E) χ.rOut)).bddAbove_image
    hg.continuous.norm.continuousOn
  refine ⟨g,max 0 L,le_max_left _ _,hg,?_,?_⟩
  · intro t ht x
    by_cases hx : x ∈ closedBall (0 : E) χ.rOut
    · exact (hL ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)
    have hz : χ x = 0 := by
      apply Function.notMem_support.mp
      rw [χ.support_eq]
      exact fun hm => hx (ball_subset_closedBall hm)
    simp only [g,hz,zero_smul,norm_zero]
    exact le_max_left _ _
  · intro t x hx
    have hm : x ∈ closedBall (0 : E) χ.rIn := by
      exact closedBall_subset_closedBall (by dsimp [χ]; linarith [le_max_right (0 : ℝ) R]) hx
    change χ x • f (t,x) = f (t,x)
    rw [χ.one_of_mem_closedBall hm,one_smul]

lemma contDiffAt_flow_transfer {E Z : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ × E → E} {T : ℝ} {U : Set Z} {V : Set E} {g : Z → E}
    {α : Z → ℝ → E} {β : E → ℝ → E} {n : ℕ} {t : ℝ} {x : Z}
    (hf : ContDiff ℝ 1 f) (hU : IsOpen U) (hV : IsOpen V)
    (hg : ContDiffOn ℝ n g U)
    (hα0 : ∀ x ∈ U, α x 0 = g x)
    (hαd : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t)
    (hβ0 : ∀ y ∈ V, β y 0 = y)
    (hβd : ∀ y ∈ V, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (β y) (f (t,β y t)) (Icc 0 T) t)
    (hβ : ContDiffOn ℝ n (fun z : ℝ × E => β z.2 z.1) (Ioo 0 T ×ˢ V))
    (ht : t ∈ Ioo 0 T) (hx : x ∈ U) (hmem : g x ∈ V) :
    ContDiffAt ℝ n (fun z : ℝ × Z => α z.2 z.1) (t,x) := by
  have hgc := (hg.contDiffAt (hU.mem_nhds hx)).comp (t,x) contDiffAt_snd
  have hh := (hβ.contDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht,hmem⟩)).comp
    (t,x) (contDiffAt_fst.prodMk hgc)
  apply hh.congr_of_eventuallyEq
  have heU : ∀ᶠ z : ℝ × Z in 𝓝 (t,x), z.2 ∈ U :=
    continuousAt_snd.eventually (hU.mem_nhds hx)
  have heV : ∀ᶠ z : ℝ × Z in 𝓝 (t,x), g z.2 ∈ V :=
    hgc.continuousAt.eventually (hV.mem_nhds hmem)
  have heT : ∀ᶠ z : ℝ × Z in 𝓝 (t,x), z.1 ∈ Ioo 0 T :=
    continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [heU,heV,heT] with z hzU hzV hzT
  exact smooth_ode_unique hf (hαd z.2 hzU) (hβd (g z.2) hzV)
    ((hα0 z.2 hzU).trans (hβ0 (g z.2) hzV).symm) (Ioo_subset_Icc_self hzT)

lemma boundedFlowRegularity_zero : BoundedFlowRegularity.{u} 0 := by
  intro E Z _ _ _ _ _ f T L U g α hT hL hf hb hU hg hα0 hαd z hz
  obtain ⟨β,A,K,hsol,hLip⟩ := exists_bounded_within_variational_flow hT hL
    (contDiff_infty.mp hf 2).contDiffOn hb (g z.2)
  have hβc : ContinuousOn (fun w : ℝ × E => β w.2 w.1)
      (Icc 0 T ×ˢ closedBall (g z.2) (1/2 : ℝ)) :=
    continuousOn_time_label_of_lipschitz
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.1)
      (fun t ht => (hLip t ht).1)
  have hreg : ContDiffOn ℝ 0 (fun w : ℝ × E => β w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ)) :=
    contDiffOn_zero.mpr (hβc.mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall))
  exact (contDiffAt_flow_transfer (hf.of_le (by simp)) hU isOpen_ball (hg.of_le (by simp))
    hα0 hαd (fun y hy => (hsol y (ball_subset_closedBall hy)).1)
    (fun y hy => (hsol y (ball_subset_closedBall hy)).2.2.1)
    hreg hz.1 hz.2 (by simp)).contDiffWithinAt

lemma boundedFlowRegularity_succ {n : ℕ} (hn : BoundedFlowRegularity.{u} n) :
    BoundedFlowRegularity.{u} (n+1) := by
  intro E Z _ _ _ _ _ f T L U g α hT hL hf hb hU hg hα0 hαd z hz
  obtain ⟨β,A,K,hsol,hLip⟩ := exists_bounded_within_variational_flow hT hL
    (contDiff_infty.mp hf 2).contDiffOn hb (g z.2)
  have hβc : ContinuousOn (fun w : ℝ × E => β w.2 w.1)
      (Icc 0 T ×ˢ closedBall (g z.2) (1/2 : ℝ)) :=
    continuousOn_time_label_of_lipschitz
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.1)
      (fun t ht => (hLip t ht).1)
  have hAc : ContinuousOn (fun w : ℝ × E => A w.2 w.1)
      (Icc 0 T ×ˢ closedBall (g z.2) (1/2 : ℝ)) :=
    continuousOn_time_label_of_lipschitz
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.2.1)
      (fun t ht => (hLip t ht).2)
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod (isCompact_closedBall (g z.2) (1/2 : ℝ))).bddAbove_image
    (hβc.prodMk hAc).norm
  let F : ℝ × (E × (E →L[ℝ] E)) → E × (E →L[ℝ] E) :=
    fun w => (f (w.1,w.2.1),(spaceDerivative f (w.1,w.2.1)).comp w.2.2)
  have hp : ContDiff ℝ ∞ (fun w : ℝ × (E × (E →L[ℝ] E)) => (w.1,w.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hF : ContDiff ℝ ∞ F := (hf.comp hp).prodMk
    (((contDiff_spaceDerivative hf).comp hp).clm_comp (contDiff_snd.comp contDiff_snd))
  obtain ⟨Fc,Lc,hLc,hFc,hFcb,hFceq⟩ := bounded_cutoff_vector_field hF T R
  have heq (x : E) (hx : x ∈ closedBall (g z.2) (1/2 : ℝ)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Fc (t,(β x t,A x t)) = F (t,(β x t,A x t)) := by
    apply hFceq
    simpa only [mem_closedBall,dist_zero_right] using hR ⟨(t,x),⟨ht,hx⟩,rfl⟩
  have hlift : ContDiffOn ℝ n (fun w : ℝ × E => (β w.2 w.1,A w.2 w.1))
      (Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ)) := by
    apply hn (E × (E →L[ℝ] E)) E Fc T Lc (ball (g z.2) (1/2 : ℝ))
      (fun x => (x,ContinuousLinearMap.id ℝ E)) (fun x t => (β x t,A x t))
      hT hLc hFc hFcb isOpen_ball (contDiff_id.prodMk contDiff_const).contDiffOn
    · intro x hx
      exact Prod.ext (hsol x (ball_subset_closedBall hx)).1
        (hsol x (ball_subset_closedBall hx)).2.1
    · intro x hx t ht
      rw [heq x (ball_subset_closedBall hx) t ht]
      exact ((hsol x (ball_subset_closedBall hx)).2.2.1 t ht).prodMk
        ((hsol x (ball_subset_closedBall hx)).2.2.2.1 t ht)
  have hβn : ContDiffOn ℝ n (fun w : ℝ × E => β w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ)) := contDiff_fst.comp_contDiffOn hlift
  have hAn : ContDiffOn ℝ n (fun w : ℝ × E => A w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ)) := contDiff_snd.comp_contDiffOn hlift
  let D : ℝ × E → (ℝ × E →L[ℝ] E) := fun w =>
    (ContinuousLinearMap.toSpanSingleton ℝ (f (w.1,β w.2 w.1))).coprod (A w.2 w.1)
  have hDn : ContDiffOn ℝ n D (Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ)) := by
    have hfn := (contDiff_infty.mp hf n).comp_contDiffOn
      (contDiffOn_fst.prodMk hβn)
    have hcol := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.comp_contDiffOn hfn
    exact (hcol.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))).add
      (hAn.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
  have hβd (w : ℝ × E) (hw : w ∈ Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ)) :
      HasFDerivAt (fun v : ℝ × E => β v.2 v.1) (D w) w := by
    exact (hasStrictFDerivAt_time_flow hf.continuous.continuousOn
      (hβc.mono (prod_mono Subset.rfl ball_subset_closedBall))
      (hAc.mono (prod_mono Subset.rfl ball_subset_closedBall))
      (fun x hx => (hsol x (ball_subset_closedBall hx)).2.2.1)
      (fun t ht x hx => hasFDerivAt_within_variational_flow hT
        (contDiff_infty.mp hf 2).contDiffOn hsol (fun t ht => (hLip t ht).1) hx ht)
      hw.1 hw.2).hasFDerivAt
  have hreg : ContDiffOn ℝ (n+1) (fun w : ℝ × E => β w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ)) := by
    intro w hw
    have hnh := (isOpen_Ioo.prod isOpen_ball).mem_nhds hw
    exact (contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨D,⟨Ioo 0 T ×ˢ ball (g z.2) (1/2 : ℝ),hnh,hβd⟩,hDn.contDiffAt hnh⟩).contDiffWithinAt
  exact (contDiffAt_flow_transfer (contDiff_infty.mp hf 1) hU isOpen_ball (contDiffOn_infty.mp hg (n+1))
    hα0 hαd (fun y hy => (hsol y (ball_subset_closedBall hy)).1)
    (fun y hy => (hsol y (ball_subset_closedBall hy)).2.2.1)
    hreg hz.1 hz.2 (by simp)).contDiffWithinAt

lemma boundedFlowRegularity_all (n : ℕ) : BoundedFlowRegularity.{u} n := by
  induction n with
  | zero => exact boundedFlowRegularity_zero
  | succ n hn => exact boundedFlowRegularity_succ hn

lemma contDiffOn_bounded_flow {E Z : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ × E → E} {T L : ℝ} {U : Set Z} {g : Z → E} {α : Z → ℝ → E}
    (hT : 0 < T) (hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L)
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hα0 : ∀ x ∈ U, α x 0 = g x)
    (hαd : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Z => α z.2 z.1) (Ioo 0 T ×ˢ U) := by
  rw [contDiffOn_infty]
  intro n
  exact boundedFlowRegularity_all n E Z f T L U g α hT hL hf hb hU hg hα0 hαd

lemma PhaseFlowOn.contDiffOn_joint {E B : Field} {T : ℝ}
    (F : PhaseFlowOn E B T) (hT : 0 < T)
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Phase => F.flow w.2 w.1)
      (Ioo 0 T ×ˢ (univ : Set Phase)) := by
  have hc := F.continuousOn_joint hT.le hE.continuous.continuousOn hB.continuous.continuousOn
  have hf := contDiff_lorentzField hE hB
  intro z hz
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod (isCompact_closedBall z.2 (1 : ℝ))).bddAbove_image
    (hc.mono (prod_mono Subset.rfl (subset_univ _))).norm
  obtain ⟨f,L,hL,hf,hb,heq⟩ := bounded_cutoff_vector_field hf T R
  have hreg : ContDiffOn ℝ ∞ (fun w : ℝ × Phase => F.flow w.2 w.1)
      (Ioo 0 T ×ˢ ball z.2 1) := by
    apply contDiffOn_bounded_flow hT hL hf hb isOpen_ball contDiffOn_id
      (fun x _ => F.initial x)
    intro x hx t ht
    rw [heq t (F.flow x t) (by
      simpa only [mem_closedBall,dist_zero_right] using
        hR ⟨(t,x),⟨ht,ball_subset_closedBall hx⟩,rfl⟩)]
    exact F.ode x t ht
  exact (hreg.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
    ⟨hz.1,mem_ball_self zero_lt_one⟩)).contDiffWithinAt

lemma contDiffAt_inversePhase {Q : Type u}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {α : Q → ℝ → Q} {v x : Q} {A : Q →L[ℝ] Q} {T t : ℝ}
    (hbij : ∀ s ∈ Ioo 0 T, Function.Bijective (α · s)) (ht : t ∈ Ioo 0 T)
    (hA : A.det = 1)
    (hα : HasFDerivAt (fun z : ℝ × Q => α z.2 z.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A) (t,x))
    (hreg : ContDiffAt ℝ ∞ (fun z : ℝ × Q => α z.2 z.1) (t,x)) :
    ContDiffAt ℝ ∞ (inversePhase α) (t,α x t) := by
  obtain ⟨e,D,he,hD,hder⟩ := inverse_timeFlowDerivative hA
  let Φ : ℝ × Q → ℝ × Q := fun z => (z.1,α z.2 z.1)
  have hΦd : HasFDerivAt Φ (e : (ℝ × Q) →L[ℝ] (ℝ × Q)) (t,x) := by
    rw [he]
    exact hasFDerivAt_fst.prodMk hα
  have hΦc : ContDiffAt ℝ ∞ Φ (t,x) := contDiffAt_fst.prodMk hreg
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Z := hΦc.localInverse hΦd hn
  have hZ : ContDiffAt ℝ ∞ Z (t,α x t) := hΦc.to_localInverse hΦd hn
  have hr := (hΦc.hasStrictFDerivAt' hΦd hn).eventually_right_inverse
  have heq : inversePhase α =ᶠ[𝓝 (t,α x t)] (fun z => (Z z).2) := by
    have htime : ∀ᶠ z : ℝ × Q in 𝓝 (t,α x t), z.1 ∈ Ioo 0 T :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hr,htime] with z hz hzt
    have hx : (Z z).1 = z.1 := by
      have hh := congrArg Prod.fst hz
      exact hh
    have hy : α (Z z).2 z.1 = z.2 := by
      have hh := congrArg Prod.snd hz
      change α (Z z).2 (Z z).1 = z.2 at hh
      rwa [hx] at hh
    apply (hbij z.1 hzt).1
    exact (Function.invFun_eq ((hbij z.1 hzt).2 z.2)).trans hy.symm
  exact hZ.snd.congr_of_eventuallyEq heq

lemma PhaseFlowOn.contDiffOn_inverse {E B : Field} {T : ℝ}
    (F : PhaseFlowOn E B T) (hT : 0 < T)
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (inversePhase F.flow) (Ioo 0 T ×ˢ (univ : Set Phase)) := by
  intro z hz
  let y := inversePhase F.flow z
  have hy : F.flow y z.1 = z.2 := F.flow_inversePhase (Ioo_subset_Icc_self hz.1) z.2
  have hh := contDiffAt_inversePhase
    (fun s hs => F.bijective s (Ioo_subset_Icc_self hs)) hz.1
    (F.det_one y z.1 (Ioo_subset_Icc_self hz.1))
    (F.joint y z.1 hz.1).hasFDerivAt
    ((F.contDiffOn_joint hT hE hB).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hz.1,mem_univ y⟩))
  simpa only [hy] using hh.contDiffWithinAt

structure SymmetricLorentzFlow (E B : Field) (R : ℝ) where
  forward : Phase → ℝ → Phase
  backward : ℝ × Phase → Phase
  initial : ∀ z, forward z 0 = z
  ode : ∀ z t, t ∈ Ioo (-R) R →
    HasDerivAt (forward z) (lorentzField E B (t,forward z t)) t
  smooth_forward : ContDiffOn ℝ ∞ (fun w : ℝ × Phase => forward w.2 w.1)
    (Ioo (-R) R ×ˢ (univ : Set Phase))
  smooth_backward : ContDiffOn ℝ ∞ backward (Ioo (-R) R ×ˢ (univ : Set Phase))
  left_inverse : ∀ t ∈ Ioo (-R) R, ∀ z, backward (t,forward z t) = z
  right_inverse : ∀ t ∈ Ioo (-R) R, ∀ z, forward (backward (t,z)) t = z

lemma exists_symmetricLorentzFlow {E B : Field} {R : ℝ} (hR : 0 < R)
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) :
    Nonempty (SymmetricLorentzFlow E B R) := by
  let E' : Field := fun z => E (z.1-R,z.2)
  let B' : Field := fun z => B (z.1-R,z.2)
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Vec => (z.1-R,z.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hE' : ContDiff ℝ ∞ E' := hE.comp hs
  have hB' : ContDiff ℝ ∞ B' := hB.comp hs
  obtain ⟨F⟩ := exists_phaseFlowOn (show 0 < 2*R by positivity)
    (contDiff_infty.mp hE' 2).contDiffOn (contDiff_infty.mp hB' 2).contDiffOn
  have hmid : R ∈ Ioo 0 (2*R) := ⟨hR,by linarith⟩
  have htime {t : ℝ} (ht : t ∈ Ioo (-R) R) : t+R ∈ Ioo 0 (2*R) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hfc := F.contDiffOn_joint (by positivity) hE' hB'
  have hic := F.contDiffOn_inverse (by positivity) hE' hB'
  have hfmid : ContDiff ℝ ∞ (fun z => F.flow z R) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hfc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hmid,mem_univ z⟩)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have himid : ContDiff ℝ ∞ (fun z => inversePhase F.flow (R,z)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hic.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hmid,mem_univ z⟩)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  let fw : Phase → ℝ → Phase := fun z t => F.flow (inversePhase F.flow (R,z)) (t+R)
  let bw : ℝ × Phase → Phase := fun w => F.flow (inversePhase F.flow (w.1+R,w.2)) R
  refine ⟨⟨fw,bw,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z
    simpa only [fw,zero_add] using F.flow_inversePhase (Ioo_subset_Icc_self hmid) z
  · intro z t ht
    have hd := (F.ode (inversePhase F.flow (R,z)) (t+R) (Ioo_subset_Icc_self (htime ht))).hasDerivAt
      (Icc_mem_nhds (htime ht).1 (htime ht).2)
    simpa [fw,E',B',lorentzField,lorentzPhase,Function.comp_def] using
      hd.scomp t ((hasDerivAt_id t).add_const R)
  · exact hfc.comp ((contDiff_fst.add contDiff_const).prodMk
        (himid.comp contDiff_snd)).contDiffOn (fun _ hw => ⟨htime hw.1,mem_univ _⟩)
  · exact hfmid.comp_contDiffOn
      (hic.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
        (fun _ hw => ⟨htime hw.1,mem_univ _⟩))
  · intro t ht z
    change F.flow (inversePhase F.flow
      (t+R,F.flow (inversePhase F.flow (R,z)) (t+R))) R = z
    rw [F.inversePhase_flow (Ioo_subset_Icc_self (htime ht))]
    exact F.flow_inversePhase (Ioo_subset_Icc_self hmid) z
  · intro t ht z
    change F.flow (inversePhase F.flow
      (R,F.flow (inversePhase F.flow (t+R,z)) R)) (t+R) = z
    rw [F.inversePhase_flow (Ioo_subset_Icc_self hmid)]
    exact F.flow_inversePhase (Ioo_subset_Icc_self (htime ht)) z

lemma smooth_ode_unique_Icc {Q : Type u}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {f : ℝ × Q → Q} {a b t₀ : ℝ} (hf : ContDiff ℝ 1 f) {α β : ℝ → Q}
    (hα : ∀ t ∈ Icc a b, HasDerivAt α (f (t,α t)) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivAt β (f (t,β t)) t)
    (ht₀ : t₀ ∈ Ioo a b) (h0 : α t₀ = β t₀) : EqOn α β (Icc a b) := by
  have hαc : ContinuousOn α (Icc a b) := fun _ ht => (hα _ ht).continuousAt.continuousWithinAt
  have hβc : ContinuousOn β (Icc a b) := fun _ ht => (hβ _ ht).continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := ((isCompact_Icc.image_of_continuousOn hαc).union
    (isCompact_Icc.image_of_continuousOn hβc)).isBounded.subset_closedBall (0 : Q)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall (0 : Q) R))
    (isCompact_Icc.prod (isCompact_closedBall (0 : Q) R))
  apply ODE_solution_unique_of_mem_Icc (v := fun t x => f (t,x))
    (s := fun _ => closedBall (0 : Q) R) (K := K) _ ht₀ hαc _ _ hβc _ _ h0
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist x y)]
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

lemma SymmetricLorentzFlow.agree {E B : Field} {R S t : ℝ}
    (F : SymmetricLorentzFlow E B R) (G : SymmetricLorentzFlow E B S)
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (htR : |t| < R) (htS : |t| < S) (z : Phase) : F.forward z t = G.forward z t := by
  let r := (|t|+min R S)/2
  have hr : |t| < r := by dsimp [r]; have := lt_min htR htS; linarith
  have hrR : r < R := by dsimp [r]; linarith [min_le_left R S]
  have hrS : r < S := by dsimp [r]; linarith [min_le_right R S]
  have hr0 : 0 < r := (abs_nonneg t).trans_lt hr
  have hsubR : Icc (-r) r ⊆ Ioo (-R) R := by
    intro u hu; exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hsubS : Icc (-r) r ⊆ Ioo (-S) S := by
    intro u hu; exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact smooth_ode_unique_Icc (contDiff_infty.mp (contDiff_lorentzField hE hB) 1)
    (fun u hu => F.ode z u (hsubR hu)) (fun u hu => G.ode z u (hsubS hu))
    ⟨by linarith,hr0⟩ ((F.initial z).trans (G.initial z).symm)
    ⟨by linarith [(neg_le_abs t)],by linarith [le_abs_self t]⟩

lemma SymmetricLorentzFlow.backward_agree {E B : Field} {R S t : ℝ}
    (F : SymmetricLorentzFlow E B R) (G : SymmetricLorentzFlow E B S)
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (htR : |t| < R) (htS : |t| < S) (z : Phase) : F.backward (t,z) = G.backward (t,z) := by
  have hR : t ∈ Ioo (-R) R := abs_lt.mp htR
  have hS : t ∈ Ioo (-S) S := abs_lt.mp htS
  calc
    F.backward (t,z) = F.backward (t,G.forward (G.backward (t,z)) t) := by
      rw [G.right_inverse t hS z]
    _ = F.backward (t,F.forward (G.backward (t,z)) t) := by
      rw [F.agree G hE hB htR htS]
    _ = G.backward (t,z) := F.left_inverse t hR _

structure SmoothLorentzFlow (E B : Field) where
  forward : Phase → ℝ → Phase
  backward : ℝ × Phase → Phase
  initial : ∀ z, forward z 0 = z
  ode : ∀ z t, HasDerivAt (forward z) (lorentzField E B (t,forward z t)) t
  smooth_forward : ContDiff ℝ ∞ (fun w : ℝ × Phase => forward w.2 w.1)
  smooth_backward : ContDiff ℝ ∞ backward
  left_inverse : ∀ t z, backward (t,forward z t) = z
  right_inverse : ∀ t z, forward (backward (t,z)) t = z

lemma exists_smoothLorentzFlow {E B : Field}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) : Nonempty (SmoothLorentzFlow E B) := by
  let F : (R : ℝ) → 0 < R → SymmetricLorentzFlow E B R :=
    fun R hR => Classical.choice (exists_symmetricLorentzFlow hR hE hB)
  let rad : ℝ → ℝ := fun t => |t|+1
  have hrad0 : ∀ t, |t| < rad t := fun t => by dsimp [rad]; linarith
  have hrad : ∀ t, |t| < rad t := hrad0
  have hpos : ∀ t, 0 < rad t := fun t => (abs_nonneg t).trans_lt (hrad t)
  let fw : Phase → ℝ → Phase := fun z t => (F (rad t) (hpos t)).forward z t
  let bw : ℝ × Phase → Phase := fun w => (F (rad w.1) (hpos w.1)).backward w
  have hfw {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : |t| < R) (z : Phase) :
      fw z t = (F R hR).forward z t :=
    (F (rad t) (hpos t)).agree (F R hR) hE hB (hrad t) ht z
  have hbw {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : |t| < R) (z : Phase) :
      bw (t,z) = (F R hR).backward (t,z) :=
    (F (rad t) (hpos t)).backward_agree (F R hR) hE hB (hrad t) ht z
  have hlocal (t : ℝ) : ∀ᶠ u : ℝ in 𝓝 t, |u| < rad t :=
    continuous_abs.continuousAt.eventually_lt_const (hrad t)
  refine ⟨⟨fw,bw,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z
    exact (F (rad 0) (hpos 0)).initial z
  · intro z t
    have heq : fw z =ᶠ[𝓝 t] (F (rad t) (hpos t)).forward z := by
      filter_upwards [hlocal t] with u hu
      exact hfw (hpos t) hu z
    exact ((F (rad t) (hpos t)).ode z t (abs_lt.mp (hrad t))).congr_of_eventuallyEq heq
  · rw [contDiff_iff_contDiffAt]
    intro w
    have heq : (fun w : ℝ × Phase => fw w.2 w.1) =ᶠ[𝓝 w]
        (fun v : ℝ × Phase => (F (rad w.1) (hpos w.1)).forward v.2 v.1) := by
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hlocal w.1)] with v hv
      exact hfw (hpos w.1) hv v.2
    exact ((F (rad w.1) (hpos w.1)).smooth_forward.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨abs_lt.mp (hrad w.1),mem_univ w.2⟩)).congr_of_eventuallyEq heq
  · rw [contDiff_iff_contDiffAt]
    intro w
    have heq : bw =ᶠ[𝓝 w] (F (rad w.1) (hpos w.1)).backward := by
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hlocal w.1)] with v hv
      exact hbw (hpos w.1) hv v.2
    exact ((F (rad w.1) (hpos w.1)).smooth_backward.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨abs_lt.mp (hrad w.1),mem_univ w.2⟩)).congr_of_eventuallyEq heq
  · intro t z
    exact (F (rad t) (hpos t)).left_inverse t (abs_lt.mp (hrad t)) z
  · intro t z
    exact (F (rad t) (hpos t)).right_inverse t (abs_lt.mp (hrad t)) z

namespace SmoothLorentzFlow

variable {E B : Field} (F : SmoothLorentzFlow E B)

def particle (f₀ : Phase → ℝ) : Particle := fun w => f₀ (F.backward w)

lemma contDiff_particle {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀) :
    ContDiff ℝ ∞ (F.particle f₀) := hf.comp F.smooth_backward

lemma particle_along (f₀ : Phase → ℝ) (t : ℝ) (z : Phase) :
    F.particle f₀ (t,F.forward z t) = f₀ z := by
  simp only [particle,F.left_inverse]

lemma backward_initial (z : Phase) : F.backward (0,z) = z := by
  simpa only [F.initial] using F.left_inverse 0 z

lemma particle_initial (f₀ : Phase → ℝ) (z : Phase) : F.particle f₀ (0,z) = f₀ z := by
  simp only [particle,F.backward_initial]

lemma particle_nonneg {f₀ : Phase → ℝ} (hf : ∀ z, 0 ≤ f₀ z) (w : ℝ × Phase) :
    0 ≤ F.particle f₀ w := hf _

lemma particle_compact {f₀ : Phase → ℝ} (hf : HasCompactSupport f₀) (a b : ℝ) :
    ∃ K : Set Phase, IsCompact K ∧
      ∀ t ∈ Icc a b, tsupport (fun z => F.particle f₀ (t,z)) ⊆ K := by
  let K := (fun w : ℝ × Phase => F.forward w.2 w.1) '' (Icc a b ×ˢ tsupport f₀)
  have hK : IsCompact K := (isCompact_Icc.prod hf).image F.smooth_forward.continuous
  refine ⟨K,hK,?_⟩
  intro t ht
  apply closure_minimal _ hK.isClosed
  intro z hz
  exact ⟨(t,F.backward (t,z)),⟨ht,subset_tsupport _ hz⟩,F.right_inverse t z⟩

lemma particle_vlasov_direction {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀)
    (t : ℝ) (z : Phase) :
    fderiv ℝ (F.particle f₀) (t,z) (1,lorentzField E B (t,z)) = 0 := by
  let y := F.backward (t,z)
  have hy : F.forward y t = z := F.right_inverse t z
  have hd := ((F.contDiff_particle hf).differentiable (by simp) (t,F.forward y t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (F.ode y t))
  have heq : (fun r => F.particle f₀ (r,F.forward y r)) = fun _ => f₀ y := by
    funext r
    exact F.particle_along f₀ r y
  change HasDerivAt (fun r => F.particle f₀ (r,F.forward y r)) _ t at hd
  rw [heq] at hd
  have hh := hd.unique (hasDerivAt_const t (f₀ y))
  simpa only [hy] using hh



lemma particle_local_data {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport f₀) (t : ℝ) (x : Vec) :
    ∃ (U : Set (ℝ × Vec)) (K : Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      ContDiffOn ℝ ∞ (particleBySpacetime (F.particle f₀)) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v ∉ K, particleBySpacetime (F.particle f₀) (p,v) = 0 := by
  obtain ⟨K,hK,hzero⟩ := F.particle_compact hc (t-1) (t+1)
  let U : Set (ℝ × Vec) := {p | p.1 ∈ Ioo (t-1) (t+1)}
  refine ⟨U,Prod.snd '' K,isOpen_Ioo.preimage continuous_fst,hK.image continuous_snd,
    ⟨by linarith,by linarith⟩,((F.contDiff_particle hf).comp contDiff_reassociate).contDiffOn,?_⟩
  intro p hp v hv
  by_contra hn
  exact hv ⟨(p.2,v),hzero p.1 (Ioo_subset_Icc_self hp) (subset_tsupport _ hn),rfl⟩

lemma moment_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀)
    {w : Vec → W} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (particleMoment (F.particle f₀) w) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨U,K,hU,hK,hp,hf',hz⟩ := F.particle_local_data hf hc p.1 p.2
  have hs := contDiffOn_integral_uniform_support (n:=⊤) hU hK
    (hf'.smul (hw.comp contDiff_snd).contDiffOn)
    (fun p hp v hv => by
      change particleBySpacetime (F.particle f₀) (p,v) • w v = 0
      rw [hz p hp v hv,zero_smul])
  exact hs.contDiffAt (hU.mem_nhds hp)

lemma rho_smooth {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => rho (fun z => F.particle f₀ (p.1,z)) p.2) := by
  convert F.moment_smooth hf hc (contDiff_const (c:=(1:ℝ))) using 1
  ext p
  simp [particleMoment,rho]

lemma current_smooth {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => current (fun z => F.particle f₀ (p.1,z)) p.2) :=
  F.moment_smooth hf hc contDiff_velocity

lemma particle_moment_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀)
    {w : Vec → W} (hw : Continuous w) (p : ℝ × Vec) :
    Integrable (fun v => F.particle f₀ (p.1,p.2,v) • w v) := by
  obtain ⟨U,K,hU,hK,hp,hs,hz⟩ := F.particle_local_data hf hc p.1 p.2
  have hcont : Continuous (fun v : Vec => F.particle f₀ (p.1,p.2,v)) :=
    (F.contDiff_particle hf).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact (hcont.smul hw).integrable_of_hasCompactSupport
    (compactSupport_of_zero_off hK (hz p hp)).smul_right

lemma current_component {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport f₀) (p : ℝ × Vec) (i : Fin 3) :
    current (fun z => F.particle f₀ (p.1,z)) p.2 i =
      ∫ v : Vec, velocity v i * F.particle f₀ (p.1,p.2,v) := by
  rw [current,integral_vec_apply (F.particle_moment_integrable hf hc
    (contDiff_velocity (k:=1)).continuous p)]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_comm]

lemma source_conservation {f₀ : Phase → ℝ} (hf : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport f₀) (t : ℝ) (x : Vec) :
    dirD (fun p : ℝ × Vec => rho (fun z => F.particle f₀ (p.1,z)) p.2) (1,0) (t,x) +
      divergence (fun y => current (fun z => F.particle f₀ (t,z)) y) x = 0 := by
  obtain ⟨U,K,hU,hK,hp,hs,hz⟩ := F.particle_local_data hf hc t x
  have he := particle_number_balance_param (E (t,x)) (B (t,x)) hU hK hp
    (hs.of_le (by simp)) hz
  have hv (v : Vec) : fderiv ℝ (particleBySpacetime (F.particle f₀)) ((t,x),v)
      ((1,velocity v),E (t,x)+cross (velocity v) (B (t,x))) = 0 := by
    rw [fderiv_particleBySpacetime ((F.contDiff_particle hf).differentiable (by simp) _)]
    exact F.particle_vlasov_direction hf t (x,v)
  simp only [hv,integral_zero] at he
  apply Eq.trans _ he
  congr 1
  unfold divergence
  apply Finset.sum_congr rfl
  intro i _
  have hj : DifferentiableAt ℝ (fun p : ℝ × Vec =>
      current (fun z => F.particle f₀ (p.1,z)) p.2 i) (t,x) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (t,x)
      ((F.current_smooth hf hc).differentiable (by simp) _)
  rw [spatialPartial_time_slice hj]
  have heq : (fun p : ℝ × Vec => current (fun z => F.particle f₀ (p.1,z)) p.2 i) =
      (fun p => ∫ v : Vec, velocity v i * particleBySpacetime (F.particle f₀) (p,v)) :=
    funext (fun p => F.current_component hf hc p i)
  rw [heq]

end SmoothLorentzFlow

end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace RVM

lemma waveK_congr_sphere {g h : Vec → ℝ} (t : ℝ) (x : Vec)
    (he : ∀ n : Sphere, g (x+t • n.1)=h (x+t • n.1)) :
    waveK g (t,x)=waveK h (t,x) := by
  simp only [waveK,sphereSum]
  congr 2
  exact integral_congr_ae (ae_of_all _ he)

lemma waveK_zero_of_sphere {g : Vec → ℝ} (t : ℝ) (x : Vec)
    (hz : ∀ n : Sphere, g (x+t • n.1)=0) : waveK g (t,x)=0 := by
  rw [waveK_congr_sphere (h:=fun _ => 0) t x hz]
  simp [waveK,sphereSum]

lemma norm_sub_radius_le (x : Vec) (r : ℝ) (n : Sphere) :
    ‖x‖-|r| ≤ ‖x+r • n.1‖ := by
  have hh := norm_sub_le (x+r • n.1) (r • n.1)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,sphere_norm,mul_one] at hh
  linarith

lemma waveK_zero_outside {g : Vec → ℝ} {R t : ℝ} {x : Vec}
    (hz : ∀ y : Vec, R < ‖y‖ → g y=0) (hx : R+|t|<‖x‖) :
    waveK g (t,x)=0 :=
  waveK_zero_of_sphere t x (fun n => hz _ (by linarith [norm_sub_radius_le x t n]))

lemma sourceWave_zero_outside {ρ : ℝ × Vec → ℝ} {R T t : ℝ} {x : Vec}
    (ht : t∈Icc 0 T) (hz : ∀ s∈Icc 0 T, ∀ y : Vec, R<‖y‖ → ρ (s,y)=0)
    (hx : R+T<‖x‖) : sourceWave ρ (t,x)=0 := by
  unfold sourceWave volterra
  rw [intervalIntegral.integral_of_le ht.1]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s∈Icc 0 t := ⟨hs.1.le,hs.2⟩
  apply waveK_zero_outside (hz s ⟨hs'.1,hs'.2.trans ht.2⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hs'.2)]
  change R+(t-s)<‖x‖
  linarith [ht.2,hs'.1]

lemma sourceField_zero_outside {J : Field} {R T t : ℝ} {x : Vec}
    (ht : t∈Icc 0 T) (hz : ∀ s∈Icc 0 T, ∀ y : Vec, R<‖y‖ → J (s,y)=0)
    (hx : R+T<‖x‖) : sourceField J (t,x)=0 := by
  ext i
  apply sourceWave_zero_outside ht (fun s hs y hy => ?_) hx
  simp only [hz s hs y hy,PiLp.zero_apply]


lemma freeField_velocity_congr {G H H' : Vec → Vec} (t : ℝ) (x : Vec)
    (he : ∀ n : Sphere, H (x+t • n.1)=H' (x+t • n.1)) :
    freeField G H (t,x)=freeField G H' (t,x) := by
  ext i
  change freeWave (fun y => G y i) (fun y => H y i) (t,x)=
    freeWave (fun y => G y i) (fun y => H' y i) (t,x)
  unfold freeWave
  rw [waveK_congr_sphere (h:=fun y => H' y i) t x (fun n => congrArg (fun v : Vec => v i) (he n))]

lemma fderiv_zero_outside_spatial {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × Vec → W} {a b R t : ℝ} {x : Vec}
    (hz : ∀ s∈Icc a b, ∀ y : Vec, R<‖y‖ → F (s,y)=0)
    (ht : t∈Ioo a b) (hx : R<‖x‖) : fderiv ℝ F (t,x)=0 := by
  have he : F =ᶠ[𝓝 (t,x)] fun _ => (0:W) := by
    have hu : IsOpen {p : ℝ × Vec | p.1∈Ioo a b ∧ R<‖p.2‖} :=
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd.norm)
    filter_upwards [hu.mem_nhds ⟨ht,hx⟩] with p hp
    exact hz p.1 (Ioo_subset_Icc_self hp.1) p.2 hp.2
  rw [he.fderiv_eq]
  exact fderiv_const_apply (0:W)

lemma waveGradient_zero_outside {ρ : ℝ × Vec → ℝ} {a b R t : ℝ} {x : Vec}
    (hz : ∀ s∈Icc a b, ∀ y : Vec, R<‖y‖ → ρ (s,y)=0)
    (ht : t∈Ioo a b) (hx : R<‖x‖) : waveGradient ρ (t,x)=0 := by
  ext i
  change dirD ρ (0,basis i) (t,x)=0
  simp [dirD,fderiv_zero_outside_spatial hz ht hx]

lemma spaceCurl_zero_outside {J : Field} {a b R t : ℝ} {x : Vec}
    (hz : ∀ s∈Icc a b, ∀ y : Vec, R<‖y‖ → J (s,y)=0)
    (ht : t∈Ioo a b) (hx : R<‖x‖) : spaceCurl J (t,x)=0 := by
  ext i
  simp [spaceCurl,dirD,fderiv_zero_outside_spatial hz ht hx]

namespace SmoothLorentzFlow

lemma source_spatial_support {E B : Field} (F : SmoothLorentzFlow E B)
    {f₀ : Phase → ℝ} (hc : HasCompactSupport f₀) (a b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t∈Icc a b, ∀ x : Vec, R<‖x‖ →
      rho (fun z => F.particle f₀ (t,z)) x=0 ∧
      current (fun z => F.particle f₀ (t,z)) x=0 := by
  obtain ⟨K,hK,hz⟩ := F.particle_compact hc a b
  obtain ⟨R,hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  refine ⟨max R 0,le_max_right _ _,?_⟩
  intro t ht x hx
  have he (v : Vec) : F.particle f₀ (t,x,v)=0 := by
    by_contra hn
    have hh := hR x ⟨(x,v),hz t ht (subset_tsupport _ hn),rfl⟩
    exact (not_lt_of_ge (hh.trans (le_max_left _ _))) hx
  simp [rho,current,he]

end SmoothLorentzFlow

lemma maxwell_perturbation_zero_outside {E₀ B₀ : Vec → Vec}
    {ρ : ℝ × Vec → ℝ} {j : Field} {R T t : ℝ} {x : Vec}
    (hDE : ∀ y, divergence E₀ y=ρ (0,y))
    (hz : ∀ s∈Icc (-1) (T+1), ∀ y : Vec, R<‖y‖ → ρ (s,y)=0 ∧ j (s,y)=0)
    (ht : t∈Icc 0 T) (hx : R+T<‖x‖) :
    maxwellElectric E₀ B₀ ρ j (t,x)=freeMaxwellElectric E₀ B₀ (t,x) ∧
    maxwellMagnetic E₀ B₀ j (t,x)=freeMaxwellMagnetic E₀ B₀ (t,x) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0:ℝ)∈Icc (-1) (T+1) := ⟨by norm_num,by linarith⟩
  have hρz := fun s hs y hy => (hz s hs y hy).1
  have hjz := fun s hs y hy => (hz s hs y hy).2
  have hEz : sourceField (fun q => -waveGradient ρ q-dirD j (1,0) q) (t,x)=0 := by
    apply sourceField_zero_outside ht _ hx
    intro s hs y hy
    have hi : s∈Ioo (-1) (T+1) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simp only [waveGradient_zero_outside hρz hi hy,neg_zero,dirD,
      fderiv_zero_outside_spatial hjz hi hy,zero_apply,sub_self]
  have hEz' : sourceField (fun q =>
      -waveGradient (fun p : ℝ × Vec => divergence E₀ p.2) q-dirD (0:Field) (1,0) q) (t,x)=0 := by
    apply sourceField_zero_outside ht _ hx
    intro s hs y hy
    have hi : s∈Ioo (-1) (T+1) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hstat : ∀ r∈Icc (-1) (T+1), ∀ z : Vec, R<‖z‖ →
        (fun p : ℝ × Vec => divergence E₀ p.2) (r,z)=0 := by
      intro r hr z hz'
      exact (hDE z).trans (hρz 0 h0 z hz')
    rw [waveGradient_zero_outside hstat hi hy]
    simp [dirD]
  have hBz : sourceField (spaceCurl j) (t,x)=0 := by
    apply sourceField_zero_outside ht _ hx
    intro s hs y hy
    exact spaceCurl_zero_outside hjz ⟨by linarith [hs.1],by linarith [hs.2]⟩ hy
  have hBz' : sourceField (spaceCurl (0:Field)) (t,x)=0 := by
    apply sourceField_zero_outside ht _ hx
    intro s hs y hy
    exact spaceCurl_zero_outside (a:=(-1)) (b:=T+1) (R:=R)
      (fun _ _ _ _ => rfl) ⟨by linarith [hs.1],by linarith [hs.2]⟩ hy
  constructor
  · simp only [maxwellElectric,freeMaxwellElectric,hEz,hEz',add_zero]
    apply freeField_velocity_congr
    intro n
    have hn : R<‖x+t • n.1‖ := by
      have hh := norm_sub_radius_le x t n
      rw [abs_of_nonneg ht.1] at hh
      linarith [ht.2]
    simp only [hjz 0 h0 _ hn,Pi.zero_apply,sub_zero]
  · simp only [maxwellMagnetic,freeMaxwellMagnetic,hBz,hBz',add_zero]

lemma TimeContinuousL2.add {F G : Field} (hF : TimeContinuousL2 F) (hG : TimeContinuousL2 G) :
    TimeContinuousL2 (fun p => F p+G p) := by
  obtain ⟨F₂,hFc,hFe⟩ := hF
  obtain ⟨G₂,hGc,hGe⟩ := hG
  refine ⟨fun t => F₂ t+G₂ t,hFc.add hGc,?_⟩
  intro t ht
  filter_upwards [Lp.coeFn_add (F₂ t) (G₂ t),hFe t ht,hGe t ht] with x he hf hg
  simpa only [Pi.add_apply,hf,hg] using he

lemma timeContinuousL2_congr {F G : Field} (hF : TimeContinuousL2 F)
    (he : ∀ t, 0 ≤ t → ∀ x, F (t,x)=G (t,x)) : TimeContinuousL2 G := by
  obtain ⟨F₂,hFc,hFe⟩ := hF
  refine ⟨F₂,hFc,fun t ht => (hFe t ht).trans ?_⟩
  exact ae_of_all _ (he t ht)

lemma timeContinuousL2_compact {F : Field} (hF : Continuous F)
    (hK : ∀ T, 0 ≤ T → ∃ K : Set Vec, IsCompact K ∧
      ∀ t∈Icc 0 T, ∀ x∉K, F (t,x)=0) : TimeContinuousL2 F := by
  have hLp (t : ℝ) (ht : 0 ≤ t) : MemLp (fun x => F (t,x)) 2 volume := by
    obtain ⟨K,hK,hz⟩ := hK t ht
    exact (hF.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (compactSupport_of_zero_off hK (hz t ⟨ht,le_rfl⟩))
  have he : ContinuousOn (fun t => ∫ x : Vec, ‖F (t,x)‖^2) (Ici 0) := by
    intro s hs
    change 0 ≤ s at hs
    obtain ⟨K,hK,hz⟩ := hK (s+1) (by linarith : 0 ≤ s+1)
    have hc : ContinuousOn (fun t => ∫ x : Vec, ‖F (t,x)‖^2) (Icc 0 (s+1)) :=
      continuousOn_integral_uniform_support hK (hF.norm.pow 2).continuousOn
        (fun t ht x hx => by change ‖F (t,x)‖^2=0; rw [hz t ht x hx]; simp)
    apply (hc s ⟨hs,by linarith⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one s))] with t ht ht'
    exact ⟨ht,ht'.le⟩
  have hh := timeContinuousL2_of_continuous_energy (B:=0) hF continuous_const
    (fun t ht => ⟨hLp t ht,MemLp.zero⟩) (by simpa using he)
  exact hh.1

lemma maxwell_timeContinuousL2 {E₀ B₀ : Vec → Vec} {ρ : ℝ × Vec → ℝ} {j : Field}
    (hE : ContDiff ℝ ∞ E₀) (hB : ContDiff ℝ ∞ B₀)
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j)
    (hE0 : MemLp E₀ 2 volume) (hB0 : MemLp B₀ 2 volume)
    (hDE : ∀ x, divergence E₀ x=ρ (0,x)) (hDB : ∀ x, divergence B₀ x=0)
    (hK : ∀ T, 0 ≤ T → ∃ R : ℝ, ∀ s∈Icc (-1) (T+1), ∀ y : Vec,
      R<‖y‖ → ρ (s,y)=0 ∧ j (s,y)=0) :
    TimeContinuousL2 (maxwellElectric E₀ B₀ ρ j) ∧
    TimeContinuousL2 (maxwellMagnetic E₀ B₀ j) := by
  have hh := freeMaxwell_evolution hE hB hE0 hB0 hDB
  have hEc := contDiff_maxwellElectric hE hB hρ hj
  have hBc := contDiff_maxwellMagnetic hE hB hj
  have hδEc := hEc.continuous.sub hh.1.continuous
  have hδBc := hBc.continuous.sub hh.2.1.continuous
  have hδK (T : ℝ) (hT : 0 ≤ T) : ∃ K : Set Vec, IsCompact K ∧
      ∀ t∈Icc 0 T, ∀ x∉K,
      (maxwellElectric E₀ B₀ ρ j (t,x)-freeMaxwellElectric E₀ B₀ (t,x)=0) ∧
      (maxwellMagnetic E₀ B₀ j (t,x)-freeMaxwellMagnetic E₀ B₀ (t,x)=0) := by
    obtain ⟨R,hR⟩ := hK T hT
    refine ⟨closedBall (0:Vec) (R+T),isCompact_closedBall _ _,?_⟩
    intro t ht x hx
    have hn : R+T<‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hx
    obtain ⟨he,hb⟩ := maxwell_perturbation_zero_outside hDE hR ht hn
    exact ⟨sub_eq_zero.mpr he,sub_eq_zero.mpr hb⟩
  have hδE := timeContinuousL2_compact hδEc (fun T hT => by
    obtain ⟨K,hK,hz⟩ := hδK T hT
    exact ⟨K,hK,fun t ht x hx => (hz t ht x hx).1⟩)
  have hδB := timeContinuousL2_compact hδBc (fun T hT => by
    obtain ⟨K,hK,hz⟩ := hδK T hT
    exact ⟨K,hK,fun t ht x hx => (hz t ht x hx).2⟩)
  constructor
  · exact timeContinuousL2_congr (hh.2.2.2.1.add hδE) (fun _ _ _ => add_sub_cancel _ _)
  · exact timeContinuousL2_congr (hh.2.2.2.2.1.add hδB) (fun _ _ _ => add_sub_cancel _ _)





end RVM

end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
open scoped ContDiff
variable {ι : Type} [Fintype ι]

def MaxwellFor (σ : Species ι) (s : Solution ι) : Prop := ∀ t, 0 ≤ t → ∀ x,
  RVM.dirD s.E (1,0) (t,x)=RVM.spaceCurl s.B (t,x)-current σ (fun b z => s.f b (t,z)) x ∧
  RVM.dirD s.B (1,0) (t,x)= -RVM.spaceCurl s.E (t,x) ∧
  RVM.spaceDiv s.E (t,x)=rho σ (fun b z => s.f b (t,z)) x ∧ RVM.spaceDiv s.B (t,x)=0

def TransportFor (σ : Species ι) (s : Solution ι) (E B : Field) : Prop := ∀ b t (z : Phase),
  fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • (E (t,z.1)+cross (velocity z.2) (B (t,z.1))))=0

end
end OAI.RVMS

end



namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι}
variable {A R P D D₁ A₁ : ℝ}
theorem frozen_existence {σ : Species ι} {d : Datum ι} (hd : Admissible σ d)
    {E B : Field} (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) :
    ∃ s : Solution ι, (∀ b, ContDiff ℝ ∞ (s.f b)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧
    (∀ b p, 0 ≤ s.f b p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧
    (∀ b z, s.f b (0,z)=d.f₀ b z) ∧ (∀ x, s.E (0,x)=d.E₀ x) ∧ (∀ x, s.B (0,x)=d.B₀ x) ∧
    (∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2)) ∧
    (∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)) ∧ MaxwellFor σ s ∧ TransportFor σ s E B := by
  classical
  let F (b : ι) := (RVM.exists_smoothLorentzFlow ((contDiff_const (c:=σ.kappa b)).smul hE)
    ((contDiff_const (c:=σ.kappa b)).smul hB)).some
  let f (b : ι) := (F b).particle (d.f₀ b)
  let r (b : ι) (p : ℝ × Vec) := RVM.rho (fun z => f b (p.1,z)) p.2
  let j (b : ι) (p : ℝ × Vec) := RVM.current (fun z => f b (p.1,z)) p.2
  let ρ (p : ℝ × Vec) := ∑ b, σ.weight b • r b p
  let J (p : ℝ × Vec) := ∑ b, σ.weight b • j b p
  have hr b : ContDiff ℝ ∞ (r b) := (F b).rho_smooth (hd.1 b) (hd.2.1 b)
  have hj b : ContDiff ℝ ∞ (j b) := (F b).current_smooth (hd.1 b) (hd.2.1 b)
  have hρ : ContDiff ℝ ∞ ρ := ContDiff.sum fun b _ => (contDiff_const (c:=σ.weight b)).smul (hr b)
  have hJ : ContDiff ℝ ∞ J := ContDiff.sum fun b _ => (contDiff_const (c:=σ.weight b)).smul (hj b)
  obtain ⟨hf,hc,hn,hE0,hB0,hEL,hBL,hDE,hDB⟩ := (show Admissible σ d from hd)
  have hρ0 (x : Vec) : RVM.divergence d.E₀ x = ρ (0,x) := by
    change divergence d.E₀ x = _
    simpa [ρ,r,f,RVM.rho,rho,RVM.SmoothLorentzFlow.particle_initial] using hDE x
  have sumD {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (G : ι → ℝ × Vec → W)
      (hg : ∀ b, ContDiff ℝ ∞ (G b)) (e p : ℝ × Vec) :
      RVM.dirD (fun y => ∑ b, σ.weight b • G b y) e p = ∑ b, σ.weight b • RVM.dirD (G b) e p := by
    rw [RVM.dirD_sum (F:=fun b y => σ.weight b • G b y) Finset.univ (fun b _ => (hg b).differentiable (by simp) |>.const_smul (σ.weight b))]
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun L : (ℝ × Vec) →L[ℝ] W => L e) (((hg b).differentiable (by simp) p).hasFDerivAt.const_smul (σ.weight b)).fderiv
  have hsc (t : ℝ) (_ : 0<t) (x : Vec) : RVM.dirD ρ (1,0) (t,x)+RVM.spaceDiv J (t,x)=0 := by
    unfold ρ RVM.spaceDiv J
    rw [sumD r hr]
    have proj (g : ι → Vec) (i : Fin 3) : (∑ b, g b) i = ∑ b, g b i :=
      map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) g Finset.univ
    simp only [sumD j hj,proj,PiLp.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm (s:=Finset.univ (α:=Fin 3)), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro b _
    rw [← Finset.mul_sum, ← mul_add]
    have hb := (F b).source_conservation (hd.1 b) (hd.2.1 b) t x
    change RVM.dirD (r b) _ _ + RVM.divergence _ _ = 0 at hb
    rw [← RVM.spaceDiv_slice ((hj b).differentiable (by simp))] at hb
    exact mul_eq_zero_of_right _ hb
  obtain ⟨hLe,hLb⟩ := RVM.maxwell_timeContinuousL2 hE0.1 hB0.1 hρ hJ hEL hBL hρ0 hDB (by
    intro T _
    choose R hp hR using fun b => (F b).source_spatial_support (hd.2.1 b) (-1) (T+1)
    refine ⟨∑ b, R b,fun t ht x hx => ?_⟩
    have hz b := hR b t ht x (lt_of_le_of_lt (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ b)) hx)
    constructor
    · exact Finset.sum_eq_zero fun b _ => by simp [r,f,(hz b).1]
    · exact Finset.sum_eq_zero fun b _ => by simp [j,f,(hz b).2]
    )
  let s : Solution ι := ⟨f,RVM.maxwellElectric d.E₀ d.B₀ ρ J,RVM.maxwellMagnetic d.E₀ d.B₀ J⟩
  refine ⟨s,fun b => (F b).contDiff_particle (hd.1 b),RVM.contDiff_maxwellElectric hE0.1 hB0.1 hρ hJ,
    RVM.contDiff_maxwellMagnetic hE0.1 hB0.1 hJ,fun b => (F b).particle_nonneg (hd.2.2.1 b),?_,hLe,hLb,
    fun b => (F b).particle_initial _,RVM.maxwellElectric_initial hE0.1,RVM.maxwellMagnetic_initial hB0.1,
    hr,hj,fun t ht x => RVM.constructed_maxwell_equations hE0.1 hB0.1 hρ hJ hsc hρ0 hDB ht x,?_⟩
  · intro T _
    choose K hc hk using fun b => (F b).particle_compact (hd.2.1 b) 0 T
    exact ⟨⋃ b, K b,isCompact_iUnion hc,fun b t ht => (hk b t ht).trans (subset_iUnion K b)⟩
  · intro b t z
    have he : RVM.lorentzField (fun p => σ.kappa b • E p) (fun p => σ.kappa b • B p) (t,z) =
        (velocity z.2,σ.kappa b • (E (t,z.1)+cross (velocity z.2) (B (t,z.1)))) := by
      change (velocity z.2, σ.kappa b • E (t,z.1) + RVM.cross (velocity z.2) (σ.kappa b • B (t,z.1))) = _
      rw [smul_add,RVM.cross_smul_right]; rfl
    exact he ▸ (F b).particle_vlasov_direction (hd.1 b) t z

end
end OAI.RVMS

namespace SlabSource
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def moment (a : ι) := P.mass a * P.c
def kappa (a : ι) := P.charge a / (P.mass a * P.c^2)
def weight (a : ι) := P.charge a / P.ε₀
theorem ratio (a : ι) : weight P a / kappa P a = P.mass a * P.c^2 / P.ε₀ := by
  unfold weight kappa
  field_simp [P.charge_ne a,P.mass_pos a |>.ne',P.c_pos.ne',P.ε₀_pos.ne']
theorem ratio_pos (a : ι) : 0 < weight P a / kappa P a := by
  rw [ratio]; exact div_pos (mul_pos (P.mass_pos a) (sq_pos_of_pos P.c_pos)) P.ε₀_pos
def species : OAI.RVMS.Species ι := ⟨kappa P,weight P,fun a => div_ne_zero (P.charge_ne a) (mul_ne_zero (P.mass_pos a).ne' (pow_ne_zero _ P.c_pos.ne')),fun a => div_ne_zero (P.charge_ne a) P.ε₀_pos.ne', ratio_pos P⟩

def conv (d : Datum ι) : OAI.RVMS.Datum ι := ⟨d.f₀,d.E₀,d.B₀⟩
theorem adm' (d : Datum ι) (h : Admissible P d) : OAI.RVMS.Admissible (species P) (conv d) := by
  obtain ⟨f,e,b,el,bl,ed,bd⟩ := h
  refine ⟨fun i => (f i).1,fun i => (f i).2.1,fun i => (f i).2.2,e,b,el,bl,?_,bd⟩
  intro x; change divergence d.E₀ x = _; rw [ed,chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl
  intro i _; change _ = (P.charge i / P.ε₀) * (∫ p : Vec, d.f₀ i (x,p)); ring

theorem physicalFrozen : ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d → ∀ E B : Field, ContDiff ℝ ∞ E → ContDiff ℝ ∞ B →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∃ s : Solution ι, (∀ i, ContDiff ℝ ∞ (s.f i)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧ (∀ i p, 0 ≤ s.f i p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧
  (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w))) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w) • v w)) ∧
  (∀ t,0≤t → ∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,s.f i (t,x,w) • v w) ∧ fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x ∧ divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,s.f i (t,x,w)) ∧ divergence (fun y=>s.B (t,y)) x=0) ∧
  ∀ i t (z : Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0 := by
  intro ι _ P d hd E B he hb v
  obtain ⟨s,hf,hE,hB,hn,hK,hel,hbl,hfi,hei,hbi,hr,hj,hm,ht⟩ := OAI.RVMS.frozen_existence (adm' P d hd) he hb
  refine ⟨⟨s.f,s.E,s.B⟩,hf,hE,hB,hn,hK,hel,hbl,hfi,hei,hbi,hr,hj,?_,ht⟩
  intro t hp x
  have h := hm t hp x
  rw [OAI.RVM.spaceCurl_slice (hB.differentiable (by simp)),OAI.RVM.spaceCurl_slice (hE.differentiable (by simp)),OAI.RVM.spaceDiv_slice (hE.differentiable (by simp)),OAI.RVM.spaceDiv_slice (hB.differentiable (by simp))] at h
  exact h
end
end SlabSource
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := SlabSource.physicalFrozen
