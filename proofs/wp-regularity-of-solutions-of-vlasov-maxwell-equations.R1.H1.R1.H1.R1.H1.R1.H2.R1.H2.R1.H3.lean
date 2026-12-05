import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6. Credit: @my-other-github-account. Modified for the finite-species Maxwell field curvature estimate.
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

namespace OAI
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
def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]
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
def particleHalfSpace : Set (ℝ × Phase) := {z | 0 ≤ z.1}
def fieldHalfSpace : Set (ℝ × Vec) := {z | 0 ≤ z.1}
def particleSlab (T : ℝ) : Set (ℝ × Phase) := {z | z.1 ∈ Icc 0 T}
def fieldSlab (T : ℝ) : Set (ℝ × Vec) := {z | z.1 ∈ Icc 0 T}
def CompactOnFiniteHorizons (s : Solution ι) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ a, ∀ t ∈ Icc 0 T, tsupport (fun z => s.f a (t, z)) ⊆ K
def SmoothOnFiniteHorizons (s : Solution ι) : Prop := ∀ T : ℝ, 0 ≤ T →
  (∀ a, ContDiffOn ℝ ∞ (s.f a) (particleSlab T)) ∧
  ContDiffOn ℝ ∞ s.E (fieldSlab T) ∧ ContDiffOn ℝ ∞ s.B (fieldSlab T)
end RVMS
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
structure Datum where
  f₀ : Phase → ℝ
  E₀ : Vec → Vec
  B₀ : Vec → Vec
def BoundedSmooth (F : Vec → Vec) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ x : Vec,
    ‖iteratedFDeriv ℝ n F x‖ ≤ C
structure Solution where
  f : Particle
  E : Field
  B : Field
def particleHalfSpace : Set (ℝ × Phase) := {z | 0 ≤ z.1}
def fieldHalfSpace : Set (ℝ × Vec) := {z | 0 ≤ z.1}
def particleSlab (T : ℝ) : Set (ℝ × Phase) := {z | z.1 ∈ Icc 0 T}
def fieldSlab (T : ℝ) : Set (ℝ × Vec) := {z | z.1 ∈ Icc 0 T}
def CompactOnFiniteHorizons (s : Solution) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ t ∈ Icc 0 T, tsupport (fun z => s.f (t, z)) ⊆ K
def SmoothOnFiniteHorizons (s : Solution) : Prop := ∀ T : ℝ, 0 ≤ T →
  ContDiffOn ℝ ∞ s.f (particleSlab T) ∧
  ContDiffOn ℝ ∞ s.E (fieldSlab T) ∧ ContDiffOn ℝ ∞ s.B (fieldSlab T)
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
lemma dot_comm (a b : Vec) : dot a b = dot b a := by
  simp only [dot, mul_comm]
lemma dot_sub_left (a b c : Vec) : dot (a - b) c = dot a c - dot b c := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
lemma dot_smul_left (r : ℝ) (a b : Vec) : dot (r • a) b = r * dot a b := by
  simp [dot, mul_assoc, Finset.mul_sum]
lemma dot_smul_right (r : ℝ) (a b : Vec) : dot a (r • b) = r * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm b a]
lemma dot_eq_inner (a b : Vec) : dot a b = inner ℝ a b := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
lemma dot_self (a : Vec) : dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]
lemma dot_le_norm (a b : Vec) : dot a b ≤ ‖a‖ * ‖b‖ := by
  rw [dot_eq_inner]
  exact real_inner_le_norm a b
lemma cone_denom_pos (v n : Vec) (hn : ‖n‖ = 1) :
    0 < 1 - dot n (velocity v) := by
  have h := dot_le_norm n (velocity v)
  rw [hn, one_mul] at h
  linarith [norm_velocity_lt_one v]
lemma hasDerivAt_dot {f g : ℝ → Vec} {f' g' : Vec} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => dot (f t) (g t))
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
lemma full_directional_derivative {f : Particle} {t : ℝ} {x v u K : Vec}
    (hf : DifferentiableAt ℝ f (t,x,v)) :
    fderiv ℝ f (t,x,v) (1,u,K) =
      deriv (fun t' => f (t',x,v)) t +
      (∑ i : Fin 3, u i * spatialPartial (fun y => f (t,y,v)) x i) +
      (∑ i : Fin 3, K i * spatialPartial (fun v' => f (t,x,v')) v i) := by
  let L := fderiv ℝ f (t,x,v)
  have hT := hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x,v)))
  have hιX : HasFDerivAt (fun y : Vec => (t,y,v))
      ((0 : Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x := by
    exact (hasFDerivAt_const t x).prodMk
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have hιV : HasFDerivAt (fun y : Vec => (t,x,y))
      ((0 : Vec →L[ℝ] ℝ).prod ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v := by
    exact (hasFDerivAt_const t v).prodMk
      ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  have hX := hf.hasFDerivAt.comp x hιX
  have hV := hf.hasFDerivAt.comp v hιV
  have ht : deriv (fun t' => f (t',x,v)) t = L (1,0,0) := by
    have h := hT.deriv
    exact h
  have hx : fderiv ℝ (fun y => f (t,y,v)) x u = L (0,u,0) := by
    have h := congrArg (fun F : Vec →L[ℝ] ℝ => F u) hX.fderiv
    convert h using 1 <;> rfl
  have hv : fderiv ℝ (fun v' => f (t,x,v')) v K = L (0,0,K) := by
    have h := congrArg (fun F : Vec →L[ℝ] ℝ => F K) hV.fderiv
    convert h using 1 <;> rfl
  change L (1,u,K) = deriv (fun t' => f (t',x,v)) t +
    (∑ i : Fin 3, u i * fderiv ℝ (fun y => f (t,y,v)) x (basis i)) +
    (∑ i : Fin 3, K i * fderiv ℝ (fun v' => f (t,x,v')) v (basis i))
  rw [← clm_sum_basis, ← clm_sum_basis, ht, hx, hv]
  rw [← map_add, ← map_add]
  congr 1
  ext <;> simp
lemma particle_differentiableAt_positive {s : Solution}
    (hreg : ContDiffOn ℝ 1 s.f particleHalfSpace) {t : ℝ} (ht : 0 < t) (x v : Vec) :
    DifferentiableAt ℝ s.f (t,x,v) := by
  have hnhds : particleHalfSpace ∈ nhds (t,x,v) := by
    have hopen : IsOpen {z : ℝ × Phase | 0 < z.1} :=
      isOpen_lt continuous_const continuous_fst
    apply Filter.mem_of_superset (hopen.mem_nhds ht)
    intro z hz
    change 0 ≤ z.1
    exact le_of_lt hz
  exact ((hreg (t,x,v) ht.le).contDiffAt hnhds).differentiableAt (by norm_num)
lemma cross_dot_square (a b : Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring
lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  have h := cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm_nonneg (cross a b), norm_nonneg a, norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b), sq_nonneg (dot a b)]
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
lemma integral_directional_derivative_zero {g : Vec → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : Vec) :
    (∫ x, fderiv ℝ g x v) = 0 := by
  have hid : Integrable (fun x => fderiv ℝ g x v) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Vec)) (f := fun _ => (1 : ℝ)) (g := g) (v := v)
    (by simp)
    (by simpa using hid)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const 1)
    (fun x _ => hg.differentiable (by simp) x)
  simpa using h
lemma integral_divergence_zero {F : Vec → Vec}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∫ x, divergence F x) = 0 := by
  have hfi (i : Fin 3) : ContDiff ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF
  have hci (i : Fin 3) : HasCompactSupport (fun x => F x i) := by
    exact hc.comp_left (g := fun v : Vec => v i) (by simp)
  have hi (i : Fin 3) : Integrable (fun x => spatialPartial (fun y => F y i) x i) :=
    (((hfi i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hci i).fderiv_apply ℝ (basis i))
  rw [show (fun x => divergence F x) =
    (fun x => ∑ i : Fin 3, spatialPartial (fun y => F y i) x i) from rfl,
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [spatialPartial, integral_directional_derivative_zero (hfi _) (hci _),
    Finset.sum_const_zero]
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
lemma particle_spacetime_local_data {s : Solution} {t : ℝ} (x : Vec)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hc : CompactOnFiniteHorizons s) (ht : 0 < t) :
    ∃ (U : Set (ℝ × Vec)) (K : Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      ContDiffOn ℝ 1 (particleBySpacetime s.f) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v ∉ K, particleBySpacetime s.f (p,v) = 0 := by
  obtain ⟨K₀,hK₀,hzero⟩ := hc (t+1) (by linarith)
  let U : Set (ℝ × Vec) := {p | p.1 ∈ Ioo 0 (t+1)}
  refine ⟨U, Prod.snd '' K₀, isOpen_Ioo.preimage continuous_fst,
    hK₀.image continuous_snd, ⟨ht,by linarith⟩, ?_, ?_⟩
  · exact hf.comp contDiff_reassociate.contDiffOn (fun z hz => le_of_lt hz.1.1)
  · intro p hp v hv
    change s.f (p.1,p.2,v) = 0
    by_contra hn
    have hh : (p.2,v) ∈ tsupport (fun z => s.f (p.1,z)) := subset_tsupport _ hn
    have hm := hzero p.1 ⟨le_of_lt hp.1, le_of_lt hp.2⟩ hh
    exact hv ⟨(p.2,v),hm,rfl⟩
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
lemma field_differentiableAt_positive {F : Field}
    (hF : ContDiffOn ℝ 1 F fieldHalfSpace) {t : ℝ} (ht : 0 < t) (x : Vec) :
    DifferentiableAt ℝ F (t,x) := by
  apply (hF.contDiffAt _).differentiableAt (by simp)
  apply Filter.mem_of_superset
    ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)
  intro z hz
  change 0 ≤ z.1
  exact le_of_lt hz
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
def RegularParticle (f : Particle) : Prop :=
  ContDiffOn ℝ 1 f particleHalfSpace ∧
    CompactOnFiniteHorizons ⟨f,0,0⟩
lemma RegularParticle.local_data {f : Particle} (hf : RegularParticle f)
    {t : ℝ} (ht : 0 < t) (x : Vec) :
    ∃ (U : Set (ℝ × Vec)) (K : Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      ContDiffOn ℝ 1 (particleBySpacetime f) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v ∉ K, particleBySpacetime f (p,v) = 0 :=
  particle_spacetime_local_data (s := ⟨f,0,0⟩) x hf.1 hf.2 ht
lemma RegularParticle.slice {f : Particle} (hf : RegularParticle f)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    ContDiff ℝ 1 (fun v : Vec => f (t,x,v)) ∧ HasCompactSupport (fun v : Vec => f (t,x,v)) := by
  constructor
  · apply contDiffOn_univ.mp
    exact hf.1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun _ _ => ht)
  · obtain ⟨K,hK,hz⟩ := hf.2 t ht
    apply compactSupport_of_zero_off (hK.image continuous_snd)
    intro v hv
    by_contra hn
    exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hn),rfl⟩
def particleMoment {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Particle) (w : Vec → W) (p : ℝ × Vec) : W :=
  ∫ v : Vec, f (p.1,p.2,v) • w v
lemma RegularParticle.moment_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Particle} (hf : RegularParticle f) {w : Vec → W} (hw : Continuous w)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    Integrable (fun v : Vec => f (t,x,v) • w v) := by
  obtain ⟨hs,hc⟩ := hf.slice ht x
  exact (hs.continuous.smul hw).integrable_of_hasCompactSupport hc.smul_right
lemma RegularParticle.moment_continuous_slab {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : Particle} (hf : RegularParticle f) {w : Vec → W} (hw : Continuous w)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (particleMoment f w) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  obtain ⟨K,hK,hzero⟩ := hf.2 T hT
  change ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, f (p.1,p.2,v) • w v) _
  apply continuousOn_integral_uniform_support
    (F := fun z : (ℝ × Vec) × Vec => f (z.1.1,z.1.2,z.2) • w z.2) (hK.image continuous_snd)
  · apply ContinuousOn.smul ?_ (hw.comp continuous_snd).continuousOn
    exact hf.1.continuousOn.comp (contDiff_reassociate (k := 1)).continuous.continuousOn
      (fun z hz => hz.1.1.1)
  · intro p hp v hv
    have hz : f (p.1,p.2,v) = 0 := by
      by_contra hn
      exact hv ⟨(p.2,v),hzero p.1 hp.1 (subset_tsupport _ hn),rfl⟩
    simp only [hz,zero_smul]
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
lemma integrable_conePotential {ρ : ℝ × Vec → ℝ} (hρ : Continuous ρ)
    {t : ℝ} (_ht : 0≤t) (x : Vec) :
    IntegrableOn (fun z : Vec => ρ (t-‖z‖,x+z)/‖z‖) (ball 0 t) := by
  have hc : Continuous (fun z : Vec => ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp)
    (α:=1) (C:=C) (by simp)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh := hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_norm,Real.rpow_neg_one,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (norm_nonneg z))
  · exact (hc.measurable.div continuous_norm.measurable).aestronglyMeasurable
lemma sourceWave_ball {ρ : ℝ × Vec → ℝ} (hρ : Continuous ρ)
    {t : ℝ} (ht : 0≤t) (x : Vec) :
    sourceWave ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ z in ball (0:Vec) t, ρ (t-‖z‖,x+z)/‖z‖ := by
  have hi := (integrable_conePotential hρ ht x).integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball,integral_polar hi]
  have he (n : Sphere) :
      (∫ r in Ioi (0:ℝ), r^2 • (ball (0:Vec) t).indicator
        (fun z => ρ (t-‖z‖,x+z)/‖z‖) (r • n.1)) =
      ∫ r in 0..t, r*ρ (t-r,x+r • n.1) := by
    have hf : ∀ r ∈ Ioi (0:ℝ), r^2 • (ball (0:Vec) t).indicator
        (fun z => ρ (t-‖z‖,x+z)/‖z‖) (r • n.1) =
        (Ioo (0:ℝ) t).indicator (fun r => r*ρ (t-r,x+r • n.1)) r := by
      intro r hr
      change 0<r at hr
      have hn : ‖r • n.1‖=r := by simp [norm_smul,abs_of_pos hr]
      by_cases hh : r<t
      · rw [indicator_of_mem (show r • n.1 ∈ ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r ∈ Ioo (0:ℝ) t from ⟨hr,hh⟩),smul_eq_mul,hn]
        field_simp
      · rw [indicator_of_notMem (show r • n.1 ∉ ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) t from fun h => hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ht]
  simp_rw [he]
  have hc : Continuous (fun p : ℝ × Sphere => p.1*ρ (t-p.1,x+p.1 • p.2.1)) :=
    continuous_fst.mul (hρ.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))))
  have hi2 : Integrable (fun p : ℝ × Sphere => p.1*ρ (t-p.1,x+p.1 • p.2.1))
      ((volume.restrict (uIoc 0 t)).prod sphereMeasure) := by
    let : IsFiniteMeasure sphereMeasure := inferInstance
    let : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod sphereMeasure) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le ht,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod sphereMeasure)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  have hs : sourceWave ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ s in 0..t, (t-s)*(∫ n : Sphere, ρ (s,x+(t-s) • n.1) ∂sphereMeasure) := by
    simp only [sourceWave,volterra,sourceWaveKernel,waveK,sphereSum]
    exact intervalIntegral.integral_const_mul _ _
  rw [hs]
  congr 1
  calc
    _ = ∫ r in 0..t, r*(∫ n : Sphere, ρ (t-r,x+r • n.1) ∂sphereMeasure) := by
      have hh := intervalIntegral.integral_comp_sub_left
        (fun r => r*(∫ n : Sphere, ρ (t-r,x+r • n.1) ∂sphereMeasure)) (a:=0) (b:=t) t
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
lemma wave_unique_on {u v : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {T : ℝ} (hT : 0≤T)
    (hw : ∀ t ∈ Ioo 0 T, ∀ x, waveBox u (t,x)=waveBox v (t,x))
    (h0 : ∀ x, u (0,x)=v (0,x))
    (h1 : ∀ x, deriv (fun t => u (t,x)) 0=deriv (fun t => v (t,x)) 0)
    (x : Vec) : u (T,x)=v (T,x) := by
  apply sub_eq_zero.mp
  apply wave_zero_on (hu.sub hv) hT _ _ _ x
  · intro t ht y
    rw [waveBox_sub hu hv]
    exact sub_eq_zero.mpr (hw t ht y)
  · intro y
    exact sub_eq_zero.mpr (h0 y)
  · intro y
    rw [deriv_slice_eq_dirD ((hu.sub hv).differentiable (by simp)),
      dirD_sub (hu.differentiable (by simp)) (hv.differentiable (by simp))]
    dsimp only
    rw [← deriv_slice_eq_dirD (hu.differentiable (by simp)),
      ← deriv_slice_eq_dirD (hv.differentiable (by simp)),h1,sub_self]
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
lemma interval_time_eventuallyEq {W : Type*} {F G : ℝ × Vec → W} {a b t : ℝ}
    (h : ∀ r ∈ Ioo a b, ∀ x, F (r,x)=G (r,x)) (ht : t ∈ Ioo a b) (x : Vec) :
    F =ᶠ[𝓝 (t,x)] G := by
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds ht] with p hp
  exact h p.1 hp p.2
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
lemma maxwell_electric_wave {E B j : Field} {ρ : ℝ × Vec → ℝ} {a b t : ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j)
    (hEt : ∀ r ∈ Ioo a b, ∀ x, dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt : ∀ r ∈ Ioo a b, ∀ x, dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv : ∀ r ∈ Ioo a b, ∀ x, divergence (fun y => E (r,y)) x=ρ (r,x))
    (ht : t ∈ Ioo a b) (x : Vec) (i : Fin 3) :
    waveBox (fun p => E p i) (t,x) = -spatialPartial (fun y => ρ (t,y)) x i-
      dirD j (1,0) (t,x) i := by
  have hdd := dirD_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD E (1,0)) (G:=fun p => spaceCurl B p-j p) hEt ht x) (1,0)
  rw [dirD_sub ((contDiff_spaceCurl hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hdd
  dsimp only at hdd
  rw [dirD_spaceCurl hB] at hdd
  have hc := spaceCurl_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD B (1,0)) (G:=fun p => -spaceCurl E p) hBt ht x)
  rw [spaceCurl_neg] at hc
  rw [hc] at hdd
  rw [waveBox_component_eq hE,hdd,PiLp.sub_apply,PiLp.neg_apply,
    spaceCurl_spaceCurl_component hE]
  have hd : divergence (fun y => E (t,y)) = fun y => ρ (t,y) := funext (hDiv t ht)
  rw [hd]
  ring
lemma maxwell_magnetic_wave {E B j : Field} {a b t : ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j)
    (hEt : ∀ r ∈ Ioo a b, ∀ x, dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt : ∀ r ∈ Ioo a b, ∀ x, dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv : ∀ r ∈ Ioo a b, ∀ x, divergence (fun y => B (r,y)) x=0)
    (ht : t ∈ Ioo a b) (x : Vec) (i : Fin 3) :
    waveBox (fun p => B p i) (t,x) = spaceCurl j (t,x) i := by
  have hdd := dirD_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD B (1,0)) (G:=fun p => -spaceCurl E p) hBt ht x) (1,0)
  have hn : dirD (fun p => -spaceCurl E p) (1,0) (t,x) = -dirD (spaceCurl E) (1,0) (t,x) := by
    simp [dirD,fderiv_fun_neg]
  rw [hn,dirD_spaceCurl hE] at hdd
  have hc := spaceCurl_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD E (1,0)) (G:=fun p => spaceCurl B p-j p) hEt ht x)
  rw [spaceCurl_sub ((contDiff_spaceCurl hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hc
  dsimp only at hc
  rw [hc] at hdd
  rw [waveBox_component_eq hB,hdd,PiLp.neg_apply,PiLp.sub_apply,
    spaceCurl_spaceCurl_component hB]
  have hd : divergence (fun y => B (t,y)) = fun _ => (0:ℝ) := funext (hDiv t ht)
  rw [hd]
  simp [spatialPartial]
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
lemma waveBox_dirD_sourceWave {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {t : ℝ} (ht : 0<t) (x : Vec) (e : ℝ × Vec) :
    waveBox (dirD (sourceWave ρ) e) (t,x)=dirD ρ e (t,x) := by
  rw [waveBox_dirD (contDiff_sourceWave hρ)]
  apply dirD_eq_of_eventuallyEq
  exact positive_time_eventuallyEq (fun r hr y => sourceWave_box hρ hr.le y) ht x
lemma sourceWave_space_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) (i : Fin 3) : dirD (sourceWave ρ) (0,basis i) (0,x)=0 := by
  rw [dirD_spatial_slice ((contDiff_sourceWave hρ).differentiable (by simp))]
  have hh : (fun y => sourceWave ρ (0,y)) = fun _ => (0:ℝ) :=
    funext (sourceWave_initial_value ρ)
  rw [hh]
  simp [spatialPartial]
lemma sourceWave_time_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) : dirD (sourceWave ρ) (1,0) (0,x)=0 := by
  rw [← deriv_slice_eq_dirD ((contDiff_sourceWave hρ).differentiable (by simp)),
    sourceWave_initial_velocity hρ]
lemma sourceWave_time_time_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) : dirD (dirD (sourceWave ρ) (1,0)) (1,0) (0,x)=ρ (0,x) := by
  rw [← deriv_deriv_slice_eq_dirD (contDiff_sourceWave hρ),
    sourceWave_equation hρ x (le_refl 0)]
  have hh : (fun y => sourceWave ρ (0,y)) = fun _ => (0:ℝ) :=
    funext (sourceWave_initial_value ρ)
  rw [hh]
  simp [laplace,divergence,spatialPartial]
lemma sourceWave_space_time_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) (i : Fin 3) :
    dirD (dirD (sourceWave ρ) (0,basis i)) (1,0) (0,x)=0 := by
  rw [dirD_comm (contDiff_sourceWave hρ),
    dirD_spatial_slice ((contDiff_dirD (contDiff_sourceWave hρ) _).differentiable (by simp))]
  have hh : (fun y => dirD (sourceWave ρ) (1,0) (0,y)) = fun _ => (0:ℝ) :=
    funext (sourceWave_time_initial hρ)
  rw [hh]
  simp [spatialPartial]
def electricPotentialComponent (ρ : ℝ × Vec → ℝ) (j : Field) (i : Fin 3) : ℝ × Vec → ℝ :=
  fun p => -dirD (sourceWave ρ) (0,basis i) p - dirD (sourceWave (fun q => j q i)) (1,0) p
lemma contDiff_electricPotentialComponent {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (i : Fin 3) :
    ContDiff ℝ ∞ (electricPotentialComponent ρ j i) :=
  (contDiff_dirD (contDiff_sourceWave hρ) _).neg.sub
    (contDiff_dirD (contDiff_sourceWave (contDiff_component hj i)) _)
lemma electricPotentialComponent_initial {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (x : Vec) (i : Fin 3) :
    electricPotentialComponent ρ j i (0,x)=0 := by
  simp only [electricPotentialComponent,sourceWave_space_initial hρ,
    sourceWave_time_initial (contDiff_component hj i),neg_zero,sub_zero]
lemma electricPotentialComponent_initial_velocity {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (x : Vec) (i : Fin 3) :
    deriv (fun t => electricPotentialComponent ρ j i (t,x)) 0 = -j (0,x) i := by
  rw [deriv_slice_eq_dirD ((contDiff_electricPotentialComponent hρ hj i).differentiable (by simp))]
  unfold electricPotentialComponent
  rw [dirD_sub ((contDiff_dirD (contDiff_sourceWave hρ) _).neg.differentiable (by simp))
    ((contDiff_dirD (contDiff_sourceWave (contDiff_component hj i)) _).differentiable (by simp))]
  dsimp only
  simp only [dirD,fderiv_fun_neg,neg_apply]
  change -dirD (dirD (sourceWave ρ) (0,basis i)) (1,0) (0,x) -
    dirD (dirD (sourceWave (fun p => j p i)) (1,0)) (1,0) (0,x) = _
  rw [sourceWave_space_time_initial hρ,sourceWave_time_time_initial (contDiff_component hj i)]
  ring
lemma waveBox_neg (u : ℝ × Vec → ℝ) :
    waveBox (fun p => -u p)=fun p => -waveBox u p := by
  have hd (F : ℝ × Vec → ℝ) (e : ℝ × Vec) :
      dirD (fun p => -F p) e=fun p => -dirD F e p := by
    funext p
    simp [dirD,fderiv_fun_neg]
  funext p
  simp only [waveBox,hd,Finset.sum_neg_distrib]
  ring
lemma electricPotentialComponent_box {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) {t : ℝ} (ht : 0<t)
    (x : Vec) (i : Fin 3) :
    waveBox (electricPotentialComponent ρ j i) (t,x)=
      -spatialPartial (fun y => ρ (t,y)) x i - dirD j (1,0) (t,x) i := by
  unfold electricPotentialComponent
  rw [waveBox_sub (contDiff_dirD (contDiff_sourceWave hρ) _).neg
    (contDiff_dirD (contDiff_sourceWave (contDiff_component hj i)) _),
    waveBox_neg]
  dsimp only
  rw [waveBox_dirD_sourceWave hρ ht,waveBox_dirD_sourceWave (contDiff_component hj i) ht,
    dirD_spatial_slice (hρ.differentiable (by simp)),dirD_component (hj.differentiable (by simp))]
lemma maxwell_electric_potential_representation {E B j : Field} {ρ : ℝ × Vec → ℝ} {T : ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j)
    (hρ : ContDiff ℝ ∞ ρ) (hT : 0≤T)
    (hEt : ∀ r ∈ Icc 0 T, ∀ x, dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt : ∀ r ∈ Ioo 0 T, ∀ x, dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv : ∀ r ∈ Ioo 0 T, ∀ x, divergence (fun y => E (r,y)) x=ρ (r,x))
    (x : Vec) (i : Fin 3) :
    E (T,x) i = freeWave (fun y => E (0,y) i) (fun y => spaceCurl B (0,y) i) (T,x) +
      electricPotentialComponent ρ j i (T,x) := by
  have hg := contDiff_component (contDiff_field_slice hE 0) i
  have hh := contDiff_component (contDiff_field_slice (contDiff_spaceCurl hB) 0) i
  have hfree := contDiff_freeWave hg hh
  have hpot := contDiff_electricPotentialComponent hρ hj i
  apply wave_unique_on (contDiff_component hE i) (hfree.add hpot) hT
  · intro r hr y
    rw [waveBox_add hfree hpot]
    dsimp only
    rw [freeWave_box hg hh hr.1,electricPotentialComponent_box hρ hj hr.1,zero_add]
    exact maxwell_electric_wave hE hB hj
      (fun r hr => hEt r ⟨hr.1.le,hr.2.le⟩) hBt hDiv hr y i
  · intro y
    rw [freeWave_initial hg,electricPotentialComponent_initial hρ hj,add_zero]
  · intro y
    have hfdy : DifferentiableAt ℝ (fun t => freeWave (fun z => E (0,z) i)
        (fun z => spaceCurl B (0,z) i) (t,y)) 0 := by
      exact (((hfree.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    have hpdy : DifferentiableAt ℝ (fun t => electricPotentialComponent ρ j i (t,y)) 0 := by
      exact (((hpot.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    rw [deriv_fun_add hfdy hpdy,
      freeWave_initial_velocity hg hh,electricPotentialComponent_initial_velocity hρ hj,
      deriv_slice_eq_dirD ((contDiff_component hE i).differentiable (by simp)),
      dirD_component (hE.differentiable (by simp)),hEt 0 ⟨le_rfl,hT⟩]
    rfl
def magneticPotentialComponent (j : Field) (i : Fin 3) : ℝ × Vec → ℝ :=
  fun p => dirD (sourceWave (fun q => j q (curlB i))) (0,basis (curlA i)) p -
    dirD (sourceWave (fun q => j q (curlA i))) (0,basis (curlB i)) p
lemma contDiff_magneticPotentialComponent {j : Field} (hj : ContDiff ℝ ∞ j) (i : Fin 3) :
    ContDiff ℝ ∞ (magneticPotentialComponent j i) :=
  (contDiff_dirD (contDiff_sourceWave (contDiff_component hj _)) _).sub
    (contDiff_dirD (contDiff_sourceWave (contDiff_component hj _)) _)
lemma magneticPotentialComponent_initial {j : Field} (hj : ContDiff ℝ ∞ j) (x : Vec) (i : Fin 3) :
    magneticPotentialComponent j i (0,x)=0 := by
  simp only [magneticPotentialComponent,sourceWave_space_initial (contDiff_component hj _),sub_self]
lemma magneticPotentialComponent_initial_velocity {j : Field} (hj : ContDiff ℝ ∞ j)
    (x : Vec) (i : Fin 3) : deriv (fun t => magneticPotentialComponent j i (t,x)) 0 = 0 := by
  rw [deriv_slice_eq_dirD ((contDiff_magneticPotentialComponent hj i).differentiable (by simp))]
  unfold magneticPotentialComponent
  rw [dirD_sub ((contDiff_dirD (contDiff_sourceWave (contDiff_component hj _)) _).differentiable (by simp))
    ((contDiff_dirD (contDiff_sourceWave (contDiff_component hj _)) _).differentiable (by simp))]
  dsimp only
  rw [sourceWave_space_time_initial (contDiff_component hj _),
    sourceWave_space_time_initial (contDiff_component hj _),sub_self]
lemma magneticPotentialComponent_box {j : Field} (hj : ContDiff ℝ ∞ j)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    waveBox (magneticPotentialComponent j i) (t,x)=spaceCurl j (t,x) i := by
  unfold magneticPotentialComponent
  rw [waveBox_sub (contDiff_dirD (contDiff_sourceWave (contDiff_component hj _)) _)
    (contDiff_dirD (contDiff_sourceWave (contDiff_component hj _)) _)]
  dsimp only
  rw [waveBox_dirD_sourceWave (contDiff_component hj _) ht,
    waveBox_dirD_sourceWave (contDiff_component hj _) ht,
    dirD_component (hj.differentiable (by simp)),dirD_component (hj.differentiable (by simp))]
  rfl
lemma maxwell_magnetic_potential_representation {E B j : Field} {T : ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j) (hT : 0≤T)
    (hEt : ∀ r ∈ Ioo 0 T, ∀ x, dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt : ∀ r ∈ Icc 0 T, ∀ x, dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv : ∀ r ∈ Ioo 0 T, ∀ x, divergence (fun y => B (r,y)) x=0)
    (x : Vec) (i : Fin 3) :
    B (T,x) i = freeWave (fun y => B (0,y) i) (fun y => -spaceCurl E (0,y) i) (T,x) +
      magneticPotentialComponent j i (T,x) := by
  have hg := contDiff_component (contDiff_field_slice hB 0) i
  have hh := (contDiff_component (contDiff_field_slice (contDiff_spaceCurl hE) 0) i).neg
  have hfree := contDiff_freeWave hg hh
  have hpot := contDiff_magneticPotentialComponent hj i
  apply wave_unique_on (contDiff_component hB i) (hfree.add hpot) hT
  · intro r hr y
    rw [waveBox_add hfree hpot]
    dsimp only
    rw [freeWave_box hg hh hr.1,magneticPotentialComponent_box hj hr.1,zero_add]
    exact maxwell_magnetic_wave hE hB hj hEt
      (fun r hr => hBt r ⟨hr.1.le,hr.2.le⟩) hDiv hr y i
  · intro y
    rw [freeWave_initial hg,magneticPotentialComponent_initial hj,add_zero]
  · intro y
    have hfdy : DifferentiableAt ℝ (fun t => freeWave (fun z => B (0,z) i)
        (fun z => -spaceCurl E (0,z) i) (t,y)) 0 := by
      exact (((hfree.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    have hpdy : DifferentiableAt ℝ (fun t => magneticPotentialComponent j i (t,y)) 0 := by
      exact (((hpot.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    rw [deriv_fun_add hfdy hpdy,
      freeWave_initial_velocity hg hh,magneticPotentialComponent_initial_velocity hj,
      deriv_slice_eq_dirD ((contDiff_component hB i).differentiable (by simp)),
      dirD_component (hB.differentiable (by simp)),hBt 0 ⟨le_rfl,hT⟩]
    simp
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
section PositiveExtension
variable {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
def positiveTimeCut (a t : ℝ) : ℝ := Real.smoothTransition ((t-a/4)/(a/4))
def positiveTimeExtend (a : ℝ) (F : ℝ × H → W) (p : ℝ × H) : W :=
  positiveTimeCut a p.1 • F p
def positiveTimeShift (a : ℝ) (F : ℝ × H → W) (p : ℝ × H) : W :=
  positiveTimeExtend a F (a+p.1,p.2)
lemma contDiff_positiveTimeCut (a : ℝ) : ContDiff ℝ ∞ (positiveTimeCut a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (a/4))
lemma positiveTimeCut_zero {a t : ℝ} (ha : 0<a) (ht : t≤a/4) : positiveTimeCut a t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))
lemma positiveTimeCut_one {a t : ℝ} (ha : 0<a) (ht : a/2≤t) : positiveTimeCut a t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0<a/4)).mpr
  linarith
lemma contDiff_positiveTimeExtend {a : ℝ} (ha : 0<a) {F : ℝ × H → W}
    (hF : ∀ p, 0<p.1 → ContDiffAt ℝ ∞ F p) : ContDiff ℝ ∞ (positiveTimeExtend a F) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0<p.1
  · exact ((contDiff_positiveTimeCut a).comp contDiff_fst).contDiffAt.smul (hF p hp)
  · have he : positiveTimeExtend a F =ᶠ[𝓝 p] (fun _ => 0) := by
      have hnh : {q : ℝ × H | q.1<a/4} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (show p.1<a/4 by linarith)
      filter_upwards [hnh] with q hq
      simp only [positiveTimeExtend,positiveTimeCut_zero ha hq.le,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
omit [NormedSpace ℝ H] in
lemma positiveTimeExtend_eventually_eq {a : ℝ} (ha : 0<a) (F : ℝ × H → W)
    {p : ℝ × H} (hp : a/2<p.1) : positiveTimeExtend a F =ᶠ[𝓝 p] F := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
  simp only [positiveTimeExtend,positiveTimeCut_one ha hq.le,one_smul]
lemma contDiff_positiveTimeShift {a : ℝ} (ha : 0<a) {F : ℝ × H → W}
    (hF : ∀ p, 0<p.1 → ContDiffAt ℝ ∞ F p) : ContDiff ℝ ∞ (positiveTimeShift a F) :=
  (contDiff_positiveTimeExtend ha hF).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
lemma positiveTimeShift_eq {a t : ℝ} (ha : 0<a) (ht : 0≤t) (F : ℝ × H → W) (x : H) :
    positiveTimeShift a F (t,x)=F (a+t,x) := by
  change positiveTimeCut a (a+t) • F (a+t,x)=_
  rw [positiveTimeCut_one ha (by linarith),one_smul]
lemma fderiv_positiveTimeShift {a t : ℝ} (ha : 0<a) (ht : 0≤t) {F : ℝ × H → W} (x : H)
    (hF : DifferentiableAt ℝ F (a+t,x)) :
    fderiv ℝ (positiveTimeShift a F) (t,x)=fderiv ℝ F (a+t,x) := by
  have he := positiveTimeExtend_eventually_eq ha F (show a/2<(a+t,x).1 by dsimp; linarith)
  have hD : HasFDerivAt (fun p : ℝ × H => (a+p.1,p.2)) (ContinuousLinearMap.id ℝ (ℝ × H)) (t,x) := by
    simpa only [Prod.add_def,zero_add,id_eq] using
      (hasFDerivAt_id (𝕜:=ℝ) (t,x)).const_add (a,0)
  have hP : DifferentiableAt ℝ (positiveTimeExtend a F) (a+t,x) := hF.congr_of_eventuallyEq he
  have h := hP.hasFDerivAt.comp (t,x) hD
  change HasFDerivAt (positiveTimeShift a F) _ (t,x) at h
  rw [h.fderiv,he.fderiv_eq]
  simp
end PositiveExtension
lemma SmoothOnFiniteHorizons.field_positive {s : Solution} (hs : SmoothOnFiniteHorizons s)
    {p : ℝ × Vec} (hp : 0<p.1) : ContDiffAt ℝ ∞ s.E p ∧ ContDiffAt ℝ ∞ s.B p := by
  have hT : 0≤p.1+1 := by linarith
  have hn : fieldSlab (p.1+1) ∈ 𝓝 p := by
    have hnh : {q : ℝ × Vec | q.1 ∈ Ioo 0 (p.1+1)} ∈ 𝓝 p :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨hp,by linarith⟩
    exact mem_of_superset hnh (fun q hq => ⟨hq.1.le,hq.2.le⟩)
  exact ⟨(hs _ hT).2.1.contDiffAt hn,(hs _ hT).2.2.contDiffAt hn⟩
lemma SmoothOnFiniteHorizons.particle_positive {s : Solution} (hs : SmoothOnFiniteHorizons s)
    {p : ℝ × Phase} (hp : 0<p.1) : ContDiffAt ℝ ∞ s.f p := by
  have hT : 0≤p.1+1 := by linarith
  apply (hs _ hT).1.contDiffAt
  exact mem_of_superset ((isOpen_Ioo.preimage (continuous_fst : Continuous (Prod.fst : ℝ × Phase → ℝ))).mem_nhds
    (show p.1 ∈ Ioo 0 (p.1+1) from ⟨hp,by linarith⟩)) (fun q hq => ⟨hq.1.le,hq.2.le⟩)
lemma SmoothOnFiniteHorizons.moments_positive {s : Solution} (hs : SmoothOnFiniteHorizons s)
    (hc : CompactOnFiniteHorizons s) {p : ℝ × Vec} (hp : 0<p.1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Vec => rho (fun z => s.f (q.1,z)) q.2) p ∧
    ContDiffAt ℝ ∞ (fun q : ℝ × Vec => current (fun z => s.f (q.1,z)) q.2) p := by
  let U : Set (ℝ × Vec) := {q | q.1 ∈ Ioo 0 (p.1+1)}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_fst
  have hpU : p ∈ U := ⟨hp,by linarith⟩
  have hT : 0≤p.1+1 := by linarith
  obtain ⟨K,hK,hz⟩ := hc _ hT
  have hF : ContDiffOn ℝ ∞ (particleBySpacetime s.f) (U ×ˢ (univ : Set Vec)) := by
    intro z hz'
    apply (hs.particle_positive hz'.1.1).comp (f:=fun w : (ℝ × Vec) × Vec => (w.1.1,w.1.2,w.2)) z
      ((contDiff_reassociate).contDiffAt) |>.contDiffWithinAt
  have hzero : ∀ q ∈ U, ∀ v ∉ Prod.snd '' K, particleBySpacetime s.f (q,v)=0 := by
    intro q hq v hv
    by_contra hne
    exact hv ⟨(q.2,v),hz q.1 ⟨hq.1.le,hq.2.le⟩ (subset_tsupport _ hne),rfl⟩
  have hr := contDiffOn_integral_uniform_support hU (hK.image continuous_snd) hF hzero
  have hJ : ContDiffOn ℝ ∞ (fun z : (ℝ × Vec) × Vec => particleBySpacetime s.f z • velocity z.2)
      (U ×ˢ univ) := hF.smul ((contDiff_velocity.comp contDiff_snd).contDiffOn)
  have hzeroJ : ∀ q ∈ U, ∀ v ∉ Prod.snd '' K, particleBySpacetime s.f (q,v) • velocity v=0 := by
    intro q hq v hv
    rw [hzero q hq v hv,zero_smul]
  have hj := contDiffOn_integral_uniform_support hU (hK.image continuous_snd) hJ hzeroJ
  exact ⟨hr.contDiffAt (hU.mem_nhds hpU),hj.contDiffAt (hU.mem_nhds hpU)⟩
lemma spaceCurl_positiveTimeShift {a t : ℝ} (ha : 0<a) (ht : 0≤t) {F : Field}
    (hF : ∀ p, 0<p.1 → ContDiffAt ℝ ∞ F p) (x : Vec) :
    spaceCurl (positiveTimeShift a F) (t,x)=curl (fun y => F (a+t,y)) x := by
  rw [spaceCurl_slice ((contDiff_positiveTimeShift ha hF).differentiable (by simp))]
  congr 1
  funext y
  exact positiveTimeShift_eq ha ht F y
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
def physicalElectricKernel (r : ℝ) (n u b : Vec) : Vec :=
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
lemma integrableOn_norm_rpow_neg {α R : ℝ} (hα : α<3) :
    IntegrableOn (fun z : Vec => ‖z‖ ^ (-α)) (ball (0:Vec) R) := by
  apply integrableOn_ball_of_norm_le_rpow (by simp) (C:=1) (α:=α) (by simpa using hα)
  · exact ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]; simp)
  · exact (continuous_norm.measurable.pow measurable_const).aestronglyMeasurable
lemma dot_zero_right_rvm (a : Vec) : dot a 0=0 := by simp [dot]
lemma dot_zero_left_rvm (a : Vec) : dot 0 a=0 := by simp [dot]
lemma hasDerivAt_norm_nonzero {Y : ℝ → Vec} {u : Vec} {s : ℝ}
    (hY : HasDerivAt Y u s) (h0 : Y s≠0) :
    HasDerivAt (fun t => ‖Y t‖) (dot (Y s) u / ‖Y s‖) s := by
  have hn := (hY.differentiableAt.norm ℝ h0).hasDerivAt
  have he := (hn.pow 2).unique hY.norm_sq
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner] at he
  have hr : ‖Y s‖≠0 := norm_ne_zero_iff.mpr h0
  have he' : deriv (fun t => ‖Y t‖) s = dot (Y s) u / ‖Y s‖ := by
    apply (eq_div_iff hr).mpr
    linarith
  rwa [he'] at hn
def coneRadius (x y : Vec) : ℝ := ‖x-y‖
def coneDirection (x y : Vec) : Vec := (coneRadius x y)⁻¹ • (x-y)
lemma coneDirection_norm {x y : Vec} (h : x≠y) : ‖coneDirection x y‖=1 := by
  have hr : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  simp [coneDirection,coneRadius,norm_smul,hr.ne']
lemma hasDerivAt_coneRadius {Y : ℝ → Vec} {u x : Vec} {s : ℝ}
    (hY : HasDerivAt Y u s) (h : x≠Y s) :
    HasDerivAt (coneRadius x ∘ Y) (-dot (coneDirection x (Y s)) u) s := by
  have hh := hasDerivAt_norm_nonzero ((hasDerivAt_const s x).sub hY)
    (sub_ne_zero.mpr h)
  convert hh using 1
  · rfl
  · simp only [coneDirection,coneRadius,dot_smul_left,zero_sub,Pi.sub_apply]
    simp only [dot,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
    ring
lemma hasDerivAt_eulerian_direction {Y : ℝ → Vec} {u x : Vec} {s : ℝ}
    (hY : HasDerivAt Y u s) (h : x≠Y s) :
    HasDerivAt (coneDirection x ∘ Y)
      ((coneRadius x (Y s))⁻¹ •
        (dot (coneDirection x (Y s)) u • coneDirection x (Y s)-u)) s := by
  have hr := hasDerivAt_coneRadius hY h
  have hr0 : coneRadius x (Y s)≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hh := (hr.inv hr0).smul ((hasDerivAt_const s x).sub hY)
  convert hh using 1 <;> try rfl
  ext i
  simp only [coneDirection,coneRadius,Function.comp_apply,Pi.inv_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero_sub,dot_smul_left]
  ring
def eulerianG (r : ℝ) (n u : Vec) : Vec := (r*(1-dot n u))⁻¹ • (n-u)
lemma hasDerivAt_eulerianG_space {r : ℝ → ℝ} {n : ℝ → Vec} {u : Vec} {s : ℝ}
    (hr : HasDerivAt r (-dot (n s) u) s)
    (hn : HasDerivAt n ((r s)⁻¹ • (dot (n s) u • n s-u)) s)
    (hr0 : r s≠0) (hd : 1-dot (n s) u≠0) :
    HasDerivAt (fun t => eulerianG (r t) (n t) u)
      (((1-dot u u)/((r s)^2*(1-dot (n s) u)^2)) • (n s-u) -
        ((r s)^2)⁻¹ • n s) s := by
  have hd' := (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_dot hn (hasDerivAt_const s u))
  have hh := ((hr.mul hd').inv (mul_ne_zero hr0 hd)).smul
    (hn.sub (hasDerivAt_const s u))
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smul_eq_mul,dot_smul_left,dot_sub_left,
      dot_zero_right_rvm,zero_add,sub_zero,zero_sub]
  field_simp
  ring
lemma hasDerivAt_eulerianG_velocity {u : ℝ → Vec} {b n : Vec} {r s : ℝ}
    (hu : HasDerivAt u b s) (hr : r≠0) (hd : 1-dot n (u s)≠0) :
    HasDerivAt (fun t => eulerianG r n (u t))
      ((r*(1-dot n (u s))^2)⁻¹ •
        ((dot n b) • (n-u s)-(1-dot n (u s)) • b)) s := by
  have hd' := (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_dot (hasDerivAt_const s n) hu)
  have hh := (((hasDerivAt_const s r).mul hd').inv (mul_ne_zero hr hd)).smul
    ((hasDerivAt_const s n).sub hu)
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smul_eq_mul,dot_zero_left_rvm,zero_add,zero_mul,zero_sub]
  field_simp
  ring
lemma eulerian_kernel_decomposition (r : ℝ) (n u b : Vec)
    (hr : r≠0) (hd : 1-dot n u≠0) :
    (r^2)⁻¹ • n +
      (((1-dot u u)/(r^2*(1-dot n u)^2)) • (n-u)-(r^2)⁻¹ • n) +
      (r*(1-dot n u)^2)⁻¹ • ((dot n b) • (n-u)-(1-dot n u) • b) =
      (1-dot n u) • physicalElectricKernel r n u b := by
  ext i
  simp only [physicalElectricKernel,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring
lemma retarded_transport_chain {f : Particle} {x y v u K : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y) :
    fderiv ℝ (fun z : Phase => f (t-coneRadius x z.1,z)) (y,v) (u,K) =
      fderiv ℝ f (t-coneRadius x y,y,v) (dot (coneDirection x y) u,u,K) := by
  let Y : ℝ → Vec := fun s => y+s • u
  let V : ℝ → Vec := fun s => v+s • K
  have hY : HasDerivAt Y u 0 := by
    have hh := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
    change HasDerivAt Y (0+(1:ℝ) • u) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hV : HasDerivAt V K 0 := by
    have hh := (hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const K)
    change HasDerivAt V (0+(1:ℝ) • K) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hr := hasDerivAt_coneRadius hY (by simpa [Y] using hxy)
  have hc := ((hasDerivAt_const (0:ℝ) t).sub hr).prodMk (hY.prodMk hV)
  have hf' : HasFDerivAt f (fderiv ℝ f (t-coneRadius x y,y,v))
      (t-coneRadius x (Y 0),Y 0,V 0) := by simpa only [Y,V,zero_smul,add_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt (0:ℝ) hc
  have hinner : DifferentiableAt ℝ (fun z : Phase => (t-coneRadius x z.1,z)) (y,v) := by
    refine ((differentiableAt_const t).sub ?_).prodMk differentiableAt_id
    exact ((differentiableAt_const x).sub differentiableAt_fst).norm ℝ (sub_ne_zero.mpr hxy)
  have houter := hf.comp (f := fun z : Phase => (t-coneRadius x z.1,z)) (y,v) hinner
  have ho' : HasFDerivAt (fun z : Phase => f (t-coneRadius x z.1,z))
      (fderiv ℝ (fun z : Phase => f (t-coneRadius x z.1,z)) (y,v)) (Y 0,V 0) := by
    convert houter.hasFDerivAt using 1 <;> try rfl
    simp only [Y,V,zero_smul,add_zero]
  have hh' := ho'.comp_hasDerivAt (0:ℝ) (hY.prodMk hV)
  have he := hh'.unique hh
  simpa only [Y,V,zero_smul,add_zero,zero_sub,neg_neg] using he
lemma retarded_transport_identity {f : Particle} {x y v u K : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y)
    (heq : fderiv ℝ f (t-coneRadius x y,y,v) (1,u,K)=0) :
    fderiv ℝ (fun z : Phase => f (t-coneRadius x z.1,z)) (y,v) (u,K) =
      -(1-dot (coneDirection x y) u)*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) := by
  rw [retarded_transport_chain hf hxy]
  have hv : (dot (coneDirection x y) u,u,K) =
      (1,u,K)-(1-dot (coneDirection x y) u) • ((1:ℝ),(0:Vec),(0:Vec)) := by
    ext <;> simp
  rw [hv,map_sub,map_smul,heq]
  simp only [smul_eq_mul,zero_sub,neg_mul]
lemma dot_gradient_direction (g : Vec → ℝ) (y w : Vec) :
    dot (gradient g y) w=fderiv ℝ g y w := by
  rw [dot_comm,clm_sum_basis]
  simp only [dot,gradient_apply,spatialPartial]
lemma divergence_const_rvm (w y : Vec) : divergence (fun _ : Vec => w) y=0 := by
  simp [divergence,spatialPartial]
lemma fderiv_phase_split {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : Phase → H} {y v u K : Vec} (hg : DifferentiableAt ℝ g (y,v)) :
    fderiv ℝ (fun z => g (z,v)) y u+fderiv ℝ (fun w => g (y,w)) v K =
      fderiv ℝ g (y,v) (u,K) := by
  have hiy : HasFDerivAt (fun z : Vec => (z,v))
      ((ContinuousLinearMap.id ℝ Vec).prod (0 : Vec →L[ℝ] Vec)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hiv : HasFDerivAt (fun w : Vec => (y,w))
      ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) v :=
    (hasFDerivAt_const y v).prodMk (hasFDerivAt_id v)
  have hy := hg.hasFDerivAt.comp y hiy
  have hv := hg.hasFDerivAt.comp v hiv
  have hy' : fderiv ℝ (fun z => g (z,v)) y u=fderiv ℝ g (y,v) (u,0) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L u) hy.fderiv using 1 <;> rfl
  have hv' : fderiv ℝ (fun w => g (y,w)) v K=fderiv ℝ g (y,v) (0,K) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L K) hv.fderiv using 1 <;> rfl
  rw [hy',hv']
  rw [← map_add]
  congr 1
  ext <;> simp
lemma phase_divergence_transport {g : Phase → ℝ} {K : Vec → Vec} {y v u : Vec}
    (hg : DifferentiableAt ℝ g (y,v)) (hK : DifferentiableAt ℝ K v) :
    divergence (fun z => g (z,v) • u) y+divergence (fun w => g (y,w) • K w) v =
      fderiv ℝ g (y,v) (u,K v)+g (y,v)*divergence K v := by
  have hy : DifferentiableAt ℝ (fun z => g (z,v)) y :=
    hg.comp (f := fun z => (z,v)) y (differentiableAt_id.prodMk (differentiableAt_const v))
  have hv : DifferentiableAt ℝ (fun w => g (y,w)) v :=
    hg.comp (f := fun w => (y,w)) v ((differentiableAt_const y).prodMk differentiableAt_id)
  rw [divergence_smul hy (differentiableAt_const u),divergence_smul hv hK,
    divergence_const_rvm,mul_zero,add_zero,dot_gradient_direction,dot_gradient_direction,
    ← add_assoc,fderiv_phase_split hg]
lemma hasDerivAt_line_rvm (y u : Vec) :
    HasDerivAt (fun s : ℝ => y+s • u) u 0 := by
  have hh := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  change HasDerivAt (fun s : ℝ => y+s • u) (0+(1:ℝ) • u) 0 at hh
  simpa only [zero_add,one_smul] using hh
lemma fderiv_of_line_rvm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : Vec → H} {y u : Vec} {w : H} (hg : DifferentiableAt ℝ g y)
    (hc : HasDerivAt (fun s : ℝ => g (y+s • u)) w 0) : fderiv ℝ g y u=w := by
  have h : HasFDerivAt g (fderiv ℝ g y) (y+(0:ℝ) • u) := by
    simpa only [zero_smul,add_zero] using hg.hasFDerivAt
  exact (h.comp_hasDerivAt 0 (hasDerivAt_line_rvm y u)).unique hc
lemma differentiableAt_coneRadius {x y : Vec} (h : x≠y) :
    DifferentiableAt ℝ (coneRadius x) y :=
  ((differentiableAt_const x).sub differentiableAt_id).norm ℝ (sub_ne_zero.mpr h)
lemma differentiableAt_coneDirection {x y : Vec} (h : x≠y) :
    DifferentiableAt ℝ (coneDirection x) y :=
  ((differentiableAt_coneRadius h).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))).smul
    ((differentiableAt_const x).sub differentiableAt_id)
lemma differentiableAt_eulerianG {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : H → ℝ} {n u : H → Vec} {s : H}
    (hr : DifferentiableAt ℝ r s) (hn : DifferentiableAt ℝ n s)
    (hu : DifferentiableAt ℝ u s) (hr0 : r s≠0) (hd : 1-dot (n s) (u s)≠0) :
    DifferentiableAt ℝ (fun z => eulerianG (r z) (n z) (u z)) s := by
  have hdot : DifferentiableAt ℝ (fun z => dot (n z) (u z)) s := by
    simpa only [dot_eq_inner] using hn.inner ℝ hu
  exact ((hr.mul ((differentiableAt_const (1:ℝ)).sub hdot)).inv
    (mul_ne_zero hr0 hd)).smul (hn.sub hu)
lemma fderiv_eulerianG_space {x y u : Vec} (hxy : x≠y)
    (hd : 1-dot (coneDirection x y) u≠0) :
    fderiv ℝ (fun z => eulerianG (coneRadius x z) (coneDirection x z) u) y u =
      ((1-dot u u)/((coneRadius x y)^2*(1-dot (coneDirection x y) u)^2)) •
        (coneDirection x y-u) - ((coneRadius x y)^2)⁻¹ • coneDirection x y := by
  have hr0 : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hg := differentiableAt_eulerianG (differentiableAt_coneRadius hxy)
    (differentiableAt_coneDirection hxy) (differentiableAt_const u) hr0 hd
  apply fderiv_of_line_rvm hg
  have hc := hasDerivAt_line_rvm y u
  have hxy' : x≠y+(0:ℝ) • u := by simpa only [zero_smul,add_zero] using hxy
  have hh := hasDerivAt_eulerianG_space
    (r := fun s => coneRadius x (y+s • u)) (n := fun s => coneDirection x (y+s • u))
    (u := u) (s := 0) (hasDerivAt_coneRadius hc hxy')
    (hasDerivAt_eulerian_direction hc hxy')
    (by simpa only [zero_smul,add_zero] using hr0)
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [Function.comp_apply,zero_smul,add_zero] using hh
lemma fderiv_eulerianG_velocity {r : ℝ} {n v K : Vec} (hr : r≠0)
    (hd : 1-dot n (velocity v)≠0) :
    fderiv ℝ (fun w => eulerianG r n (velocity w)) v K =
      (r*(1-dot n (velocity v))^2)⁻¹ •
        ((dot n (fderiv ℝ velocity v K)) • (n-velocity v)-
          (1-dot n (velocity v)) • (fderiv ℝ velocity v K)) := by
  have hv := (contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω)≠0)) v
  apply fderiv_of_line_rvm (differentiableAt_eulerianG
    (differentiableAt_const r) (differentiableAt_const n) hv hr hd)
  have hvel := hasDerivAt_particle_velocity (hasDerivAt_line_rvm v K)
  have hh := hasDerivAt_eulerianG_velocity hvel hr
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [zero_smul,add_zero,fderiv_velocity_apply] using hh
def retardedG (x : Vec) (z : Phase) : Vec :=
  eulerianG (coneRadius x z.1) (coneDirection x z.1) (velocity z.2)
lemma differentiableAt_retardedG {x y v : Vec} (hxy : x≠y) :
    DifferentiableAt ℝ (retardedG x) (y,v) := by
  apply differentiableAt_eulerianG (r := fun z : Phase => coneRadius x z.1)
    (n := fun z : Phase => coneDirection x z.1) (u := fun z : Phase => velocity z.2)
  · exact (differentiableAt_coneRadius hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact (differentiableAt_coneDirection hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact ((contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω)≠0)) v).comp
      (f:=Prod.snd) (y,v) differentiableAt_snd
  · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  · exact (cone_denom_pos v (coneDirection x y) (coneDirection_norm hxy)).ne'
lemma fderiv_retardedG {x y v K : Vec} (hxy : x≠y) :
    fderiv ℝ (retardedG x) (y,v) (velocity v,K) =
      (1-dot (coneDirection x y) (velocity v)) •
        physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
          (fderiv ℝ velocity v K) - ((coneRadius x y)^2)⁻¹ • coneDirection x y := by
  have hd := (cone_denom_pos v (coneDirection x y) (coneDirection_norm hxy)).ne'
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [← fderiv_phase_split (differentiableAt_retardedG hxy)]
  change fderiv ℝ (fun z => eulerianG (coneRadius x z) (coneDirection x z) (velocity v)) y
    (velocity v)+fderiv ℝ (fun w => eulerianG (coneRadius x y) (coneDirection x y) (velocity w)) v K = _
  rw [fderiv_eulerianG_space hxy hd,fderiv_eulerianG_velocity hr hd]
  have he := eulerian_kernel_decomposition (coneRadius x y) (coneDirection x y)
    (velocity v) (fderiv ℝ velocity v K) hr hd
  exact eq_sub_of_add_eq (by simpa only [add_assoc,add_left_comm,add_comm] using he)
def retardedDensity (f : Particle) (t : ℝ) (x : Vec) (z : Phase) : ℝ :=
  f (t-coneRadius x z.1,z)
lemma differentiableAt_retardedDensity {f : Particle} {x y v : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y) :
    DifferentiableAt ℝ (retardedDensity f t x) (y,v) := by
  have hi : DifferentiableAt ℝ (fun z : Phase => (t-coneRadius x z.1,z)) (y,v) :=
    ((differentiableAt_const t).sub ((differentiableAt_coneRadius hxy).comp
      (f:=Prod.fst) (y,v) differentiableAt_fst)).prodMk differentiableAt_id
  exact hf.comp (f := fun z : Phase => (t-coneRadius x z.1,z)) (y,v) hi
lemma fderiv_vec_component_at {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : H → Vec} {z e : H} (hg : DifferentiableAt ℝ g z) (i : Fin 3) :
    fderiv ℝ (fun w => g w i) z e=(fderiv ℝ g z e) i := by
  have h := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp z hg.hasFDerivAt
  convert congrArg (fun L : H →L[ℝ] ℝ => L e) h.fderiv using 1 <;> rfl
lemma retardedG_deficit_component {x y v : Vec} (hxy : x≠y) (i : Fin 3) :
    (1-dot (coneDirection x y) (velocity v))*retardedG x (y,v) i =
      (coneDirection x y i-velocity v i)/coneRadius x y := by
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (cone_denom_pos v (coneDirection x y) (coneDirection_norm hxy)).ne'
  simp only [retardedG,eulerianG,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
lemma retarded_electric_density_identity {f : Particle} {x y v E B : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y)
    (heq : fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i : Fin 3) :
    ((coneRadius x y)^2)⁻¹*coneDirection x y i*f (t-coneRadius x y,y,v) +
      (coneDirection x y i-velocity v i)/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (coneDirection x y) (velocity v))*
        physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B)) i -
      divergence (fun z => (retardedDensity f t x (z,v)*retardedG x (z,v) i) • velocity v) y -
      divergence (fun w => (retardedDensity f t x (y,w)*retardedG x (y,w) i) •
        (E+cross (velocity w) B)) v := by
  have hR := differentiableAt_retardedDensity hf hxy
  have hG := differentiableAt_retardedG (v:=v) hxy
  have hGi : DifferentiableAt ℝ (fun z : Phase => retardedG x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (y,v) hG
  have hK := (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv := phase_divergence_transport (u:=velocity v) (hR.mul hGi) hK
  rw [divergence_lorentz,mul_zero,add_zero,fderiv_mul hR hGi] at hdiv
  simp only [add_apply,smul_apply,smul_eq_mul] at hdiv
  rw [fderiv_vec_component_at hG i,fderiv_retardedG hxy] at hdiv
  have htr : fderiv ℝ (retardedDensity f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (coneDirection x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    retarded_transport_identity hf hxy heq
  rw [htr] at hdiv
  simp only [retardedDensity,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hdiv
  have hgd := retardedG_deficit_component (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0))*hgd
lemma fderiv_cross_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F G : H → Vec} {z e : H} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    fderiv ℝ (fun w => cross (F w) (G w)) z e =
      cross (fderiv ℝ F z e) (G z)+cross (F z) (fderiv ℝ G z e) := by
  have hi (A : H → Vec) (hA : DifferentiableAt ℝ A z) (i : Fin 3) :
      DifferentiableAt ℝ (fun w => A w i) z :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp z hA
  have hcross : DifferentiableAt ℝ (fun w => cross (F w) (G w)) z :=
    (contDiff_cross (k:=1)).differentiable (by simp) _ |>.comp z (hF.prodMk hG)
  have hmul (i j : Fin 3) : DifferentiableAt ℝ (fun w => F w i*G w j) z :=
    (hi F hF i).mul (hi G hG j)
  have hp (i j : Fin 3) : fderiv ℝ (fun w => F w i*G w j-F w j*G w i) z e =
      (fderiv ℝ F z e) i*G z j-(fderiv ℝ F z e) j*G z i +
      (F z i*(fderiv ℝ G z e) j-F z j*(fderiv ℝ G z e) i) := by
    rw [fderiv_fun_sub (hmul i j) (hmul j i),
      fderiv_fun_mul (hi F hF i) (hi G hG j),fderiv_fun_mul (hi F hF j) (hi G hG i)]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,fderiv_vec_component_at hF,
      fderiv_vec_component_at hG]
    ring
  ext i
  rw [← fderiv_vec_component_at hcross i]
  fin_cases i
  · exact hp 1 2
  · exact hp 2 0
  · exact hp 0 1
lemma fderiv_coneDirection_apply {x y u : Vec} (hxy : x≠y) :
    fderiv ℝ (coneDirection x) y u = (coneRadius x y)⁻¹ •
      (dot (coneDirection x y) u • coneDirection x y-u) := by
  apply fderiv_of_line_rvm (differentiableAt_coneDirection hxy)
  have hh := hasDerivAt_eulerian_direction (hasDerivAt_line_rvm y u)
    (by simpa only [zero_smul,add_zero] using hxy)
  convert hh using 1 <;> first | rfl | simp only [zero_smul,add_zero]
lemma eulerian_cross_direction {r : ℝ} {n u : Vec} (hr : r≠0)
    (hd : 1-dot n u≠0) :
    cross (r⁻¹ • (dot n u • n-u)) (eulerianG r n u) = (r^2)⁻¹ • cross n u := by
  ext i
  fin_cases i <;> dsimp [cross,eulerianG] <;> field_simp <;> ring
def retardedH (x : Vec) (z : Phase) : Vec := cross (coneDirection x z.1) (retardedG x z)
lemma differentiableAt_retardedH {x y v : Vec} (hxy : x≠y) :
    DifferentiableAt ℝ (retardedH x) (y,v) := by
  exact (contDiff_cross (k:=1)).differentiable (by simp) _ |>.comp
    (f:=fun z : Phase => (coneDirection x z.1,retardedG x z)) (y,v)
    (((differentiableAt_coneDirection hxy).comp (f:=Prod.fst) (y,v)
      differentiableAt_fst).prodMk (differentiableAt_retardedG hxy))
lemma fderiv_retardedH {x y v K : Vec} (hxy : x≠y) :
    fderiv ℝ (retardedH x) (y,v) (velocity v,K) =
      (1-dot (coneDirection x y) (velocity v)) • cross (coneDirection x y)
        (physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
          (fderiv ℝ velocity v K)) +
      ((coneRadius x y)^2)⁻¹ • cross (coneDirection x y) (velocity v) := by
  have hn : DifferentiableAt ℝ (fun z : Phase => coneDirection x z.1) (y,v) :=
    (differentiableAt_coneDirection hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  have he : fderiv ℝ (fun z : Phase => coneDirection x z.1) (y,v) (velocity v,K) =
      (coneRadius x y)⁻¹ • (dot (coneDirection x y) (velocity v) • coneDirection x y-velocity v) := by
    have hfst : HasFDerivAt (Prod.fst : Phase → Vec) (ContinuousLinearMap.fst ℝ Vec Vec) (y,v) :=
      hasFDerivAt_fst
    have hd := (differentiableAt_coneDirection hxy).hasFDerivAt.comp (y,v) hfst
    have hh : fderiv ℝ (fun z : Phase => coneDirection x z.1) (y,v) (velocity v,K) =
        fderiv ℝ (coneDirection x) y (velocity v) := by
      convert congrArg (fun L : Phase →L[ℝ] Vec => L (velocity v,K)) hd.fderiv using 1 <;> rfl
    rw [hh,fderiv_coneDirection_apply hxy]
  change fderiv ℝ (fun z : Phase => cross (coneDirection x z.1) (retardedG x z)) (y,v) _ = _
  rw [fderiv_cross_apply hn (differentiableAt_retardedG hxy),he,
    fderiv_retardedG hxy]
  have hc := eulerian_cross_direction
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (coneDirection x y) (coneDirection_norm hxy)).ne'
  change cross _ (eulerianG _ _ _)+_=_
  change cross _ (eulerianG (coneRadius x y) (coneDirection x y) (velocity v))+_=_
  change cross ((coneRadius x y)⁻¹ • _) (eulerianG (coneRadius x y) _ _) = _ at hc
  rw [hc]
  ext i
  fin_cases i <;> dsimp [cross,coneRadius] <;> ring
lemma retardedH_deficit_component {x y v : Vec} (hxy : x≠y) (i : Fin 3) :
    (1-dot (coneDirection x y) (velocity v))*retardedH x (y,v) i =
      -(cross (coneDirection x y) (velocity v)) i/coneRadius x y := by
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (cone_denom_pos v (coneDirection x y) (coneDirection_norm hxy)).ne'
  fin_cases i <;> dsimp [retardedH,retardedG,eulerianG,cross] <;> field_simp <;> ring
lemma retarded_magnetic_density_identity {f : Particle} {x y v E B : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y)
    (heq : fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i : Fin 3) :
    -((coneRadius x y)^2)⁻¹*cross (coneDirection x y) (velocity v) i*f (t-coneRadius x y,y,v) -
      cross (coneDirection x y) (velocity v) i/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (coneDirection x y) (velocity v))*
        cross (coneDirection x y)
          (physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
            (fderiv ℝ velocity v (E+cross (velocity v) B))) i -
      divergence (fun z => (retardedDensity f t x (z,v)*retardedH x (z,v) i) • velocity v) y -
      divergence (fun w => (retardedDensity f t x (y,w)*retardedH x (y,w) i) •
        (E+cross (velocity w) B)) v := by
  have hR := differentiableAt_retardedDensity hf hxy
  have hH := differentiableAt_retardedH (v:=v) hxy
  have hHi : DifferentiableAt ℝ (fun z : Phase => retardedH x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (y,v) hH
  have hK := (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv := phase_divergence_transport (u:=velocity v) (hR.mul hHi) hK
  rw [divergence_lorentz,mul_zero,add_zero,fderiv_mul hR hHi] at hdiv
  simp only [add_apply,smul_apply,smul_eq_mul] at hdiv
  rw [fderiv_vec_component_at hH i,fderiv_retardedH hxy] at hdiv
  have htr : fderiv ℝ (retardedDensity f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (coneDirection x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    retarded_transport_identity hf hxy heq
  rw [htr] at hdiv
  simp only [retardedDensity,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hdiv
  have hhd := retardedH_deficit_component (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0))*hhd
def holeCutoff (ε : ℝ) (x : Vec) : ℝ := 1-ballCutoff (ε/2) (ε^2/8) x
lemma contDiff_holeCutoff (ε : ℝ) {k : ℕ∞} : ContDiff ℝ k (holeCutoff ε) :=
  contDiff_const.sub (contDiff_ballCutoff _ _)
lemma holeCutoff_zero {ε : ℝ} (hε : 0<ε) {x : Vec} (hx : ‖x‖<ε/4) :
    holeCutoff ε x=0 := by
  rw [holeCutoff,ballCutoff,Real.smoothTransition.one_of_one_le,sub_self]
  apply (le_div_iff₀ (by positivity : 0<ε^2/8)).mpr
  nlinarith [sq_nonneg (ε/4-‖x‖),norm_nonneg x]
lemma holeCutoff_one {ε : ℝ} (hε : 0<ε) {x : Vec} (hx : ε/2≤‖x‖) :
    holeCutoff ε x=1 := by
  rw [holeCutoff,ballCutoff,Real.smoothTransition.zero_of_nonpos,sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [sq_nonneg (‖x‖-ε/2)]
lemma holeCutoff_eventually_one {ε : ℝ} (hε : 0<ε) {x : Vec} (hx : ε/2<‖x‖) :
    holeCutoff ε =ᶠ[𝓝 x] (fun _ => 1) := by
  have hn : {y : Vec | ε/2<‖y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  filter_upwards [hn] with y hy
  exact holeCutoff_one hε hy.le
lemma contDiff_holeCutoff_smul {ε : ℝ} {F : Vec → Vec} (hε : 0<ε)
    (hF : ∀ x≠0, ContDiffAt ℝ 1 F x) :
    ContDiff ℝ 1 (fun x => holeCutoff ε x • F x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    have he : (fun x => holeCutoff ε x • F x) =ᶠ[𝓝 (0:Vec)] (fun _ => 0) := by
      filter_upwards [ball_mem_nhds (0:Vec) (by positivity : 0<ε/4)] with y hy
      rw [holeCutoff_zero hε (by simpa only [mem_ball_zero_iff] using hy),zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiff_holeCutoff ε).contDiffAt.smul (hF x hx)
lemma divergence_congr_eventually {F G : Vec → Vec} {x : Vec} (h : F =ᶠ[𝓝 x] G) :
    divergence F x=divergence G x := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i))
    ((h.fun_comp (fun w : Vec => w i)).fderiv_eq (𝕜:=ℝ))
lemma divergence_holeCutoff {ε : ℝ} {F : Vec → Vec} {x : Vec} (hε : 0<ε)
    (hx : ε/2<‖x‖) :
    divergence (fun z => holeCutoff ε z • F z) x = divergence F x := by
  apply divergence_congr_eventually
  filter_upwards [holeCutoff_eventually_one hε hx] with y hy
  rw [hy,one_smul]
lemma divergence_annulus {ε R : ℝ} (hε : 0<ε) (hεR : ε≤R) {F : Vec → Vec}
    (hF : ∀ x≠0, ContDiffAt ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε, divergence F x) =
      (∫ n : Sphere, R^2*dot n.1 (F (R • n.1)) ∂sphereMeasure) -
      (∫ n : Sphere, ε^2*dot n.1 (F (ε • n.1)) ∂sphereMeasure) := by
  let G : Vec → Vec := fun x => holeCutoff ε x • F x
  have hG := contDiff_holeCutoff_smul hε hF
  have hD : Continuous (divergence G) := continuous_divergence hG
  have hi : IntegrableOn (divergence G) (ball (0:Vec) R) :=
    (hD.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall
  have hd : (∫ x in ball (0:Vec) R \ ball (0:Vec) ε, divergence F x) =
      (∫ x in ball (0:Vec) R, divergence G x) - (∫ x in ball (0:Vec) ε, divergence G x) := by
    rw [← setIntegral_sdiff measurableSet_ball hi (ball_subset_ball hεR)]
    apply setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
    intro x hx
    apply (divergence_holeCutoff hε _).symm
    have hh : ε≤‖x‖ := by simpa only [mem_ball_zero_iff,not_lt] using hx.2
    linarith
  rw [hd,divergence_ball (hε.trans_le hεR) hG,divergence_ball hε hG]
  have hval (c : ℝ) (hc : ε≤c) (n : Sphere) : G (c • n.1)=F (c • n.1) := by
    dsimp [G]
    rw [holeCutoff_one hε,one_smul]
    have hn : ‖n.1‖=1 := sphere_norm n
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
lemma contDiff_dot_pair {k : ℕ∞ω} :
    ContDiff ℝ k (fun z : Vec × Vec => dot z.1 z.2) := by
  unfold dot
  fun_prop
lemma contDiff_eulerianG_velocity {k : ℕ∞ω} {r : ℝ} {n : Vec}
    (hr : r≠0) (hn : ‖n‖=1) :
    ContDiff ℝ k (fun v => eulerianG r n (velocity v)) := by
  have hd : ContDiff ℝ k (fun v => 1-dot n (velocity v)) :=
    contDiff_const.sub (contDiff_dot_pair.comp (contDiff_const.prodMk contDiff_velocity))
  exact ((contDiff_const.mul hd).inv (fun v => mul_ne_zero hr (cone_denom_pos v n hn).ne')).smul
    (contDiff_const.sub contDiff_velocity)
lemma contDiff_retardedG_velocity {k : ℕ∞ω} {x y : Vec} (hxy : x≠y) :
    ContDiff ℝ k (fun v => retardedG x (y,v)) := by
  change ContDiff ℝ k (fun v => eulerianG (coneRadius x y) (coneDirection x y) (velocity v))
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  exact contDiff_eulerianG_velocity hr (coneDirection_norm hxy)
lemma contDiff_particle_velocity_profile {s : Solution} {t : ℝ} (ht : 0≤t) (x : Vec)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) :
    ContDiff ℝ 1 (fun v => s.f (t,x,v)) := by
  apply contDiffOn_univ.mp
  exact hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    (fun _ _ => ht)
lemma compactSupport_particle_velocity_profile {s : Solution} {t : ℝ} (ht : 0≤t) (x : Vec)
    (hc : CompactOnFiniteHorizons s) :
    HasCompactSupport (fun v => s.f (t,x,v)) := by
  obtain ⟨K,hK,hz⟩ := hc t ht
  apply compactSupport_of_zero_off (hK.image continuous_snd)
  intro v hv
  by_contra hne
  exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hne),rfl⟩
lemma integrable_divergence_compact {F : Vec → Vec}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) : Integrable (divergence F) := by
  apply (continuous_divergence hF).integrable_of_hasCompactSupport
  change HasCompactSupport (∑ i : Fin 3, fun x => spatialPartial (fun y => F y i) x i)
  apply HasCompactSupport.finset_sum
  intro i _
  exact (hc.comp_left (g:=fun v : Vec => v i) (by simp)).fderiv_apply ℝ (basis i)
lemma divergence_integral_uniform_support
    {U : Set Vec} {K : Set Vec} {F : Phase → Vec} {y : Vec}
    (hU : IsOpen U) (hK : IsCompact K) (hy : y ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hz : ∀ x ∈ U, ∀ v ∉ K, F (x,v)=0) :
    divergence (fun z => ∫ v : Vec, F (z,v)) y =
      ∫ v : Vec, divergence (fun z => F (z,v)) y := by
  have hdiff (v : Vec) : DifferentiableAt ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  have hi := (hasFDerivAt_integral_uniform_support hU hK hy hF hz).differentiableAt
  have hc : Continuous (fun v : Vec => fderiv ℝ F (y,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hy,mem_univ _⟩)
  have hcs := compactSupport_param_fderiv hU hK hy hz
  have hint (i : Fin 3) : Integrable (fun v : Vec => fderiv ℝ F (y,v) (basis i,0)) :=
    (hc.clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcs.comp_left (g:=fun L : Phase →L[ℝ] Vec => L (basis i,0)) (by simp))
  have hinti (i : Fin 3) : Integrable (fun v : Vec => (fderiv ℝ F (y,v) (basis i,0)) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp (hint i)
  have hslice (v e : Vec) : fderiv ℝ (fun z => F (z,v)) y e = fderiv ℝ F (y,v) (e,0) := by
    have hm : HasFDerivAt (fun z : Vec => (z,v))
        ((ContinuousLinearMap.id ℝ Vec).prod 0) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
    have hh := (hdiff v).hasFDerivAt.comp (f:=fun z : Vec => (z,v)) y hm
    convert congrArg (fun L : Vec →L[ℝ] Vec => L e) hh.fderiv using 1 <;> rfl
  unfold divergence spatialPartial
  simp_rw [fderiv_vec_component_at hi]
  simp_rw [fderiv_integral_uniform_support_apply hU hK hy hF hz,
    integral_vec_apply (hint _)]
  rw [← integral_finsetSum _ (fun i _ => hinti i)]
  apply integral_congr_ae
  filter_upwards [] with v
  apply Finset.sum_congr rfl
  intro i _
  have hsliceD : DifferentiableAt ℝ (fun z => F (z,v)) y :=
    (hdiff v).comp y (differentiableAt_id.prodMk (differentiableAt_const v))
  rw [fderiv_vec_component_at hsliceD,hslice]
lemma contDiffAt_coneRadius {k : ℕ∞ω} {x y : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (coneRadius x) y :=
  (contDiffAt_const.sub contDiffAt_id).norm ℝ (sub_ne_zero.mpr hxy)
lemma contDiffAt_coneDirection {k : ℕ∞ω} {x y : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (coneDirection x) y :=
  ((contDiffAt_coneRadius hxy).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))).smul
    (contDiffAt_const.sub contDiffAt_id)
lemma contDiffAt_retardedG {k : ℕ∞ω} {x y v : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (retardedG x) (y,v) := by
  have hr : ContDiffAt ℝ k (fun z : Phase => coneRadius x z.1) (y,v) :=
    (contDiffAt_coneRadius (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn : ContDiffAt ℝ k (fun z : Phase => coneDirection x z.1) (y,v) :=
    (contDiffAt_coneDirection (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu : ContDiffAt ℝ k (fun z : Phase => velocity z.2) (y,v) :=
    contDiff_velocity.contDiffAt.comp (y,v) contDiffAt_snd
  have hd : ContDiffAt ℝ k (fun z : Phase => 1-dot (coneDirection x z.1) (velocity z.2)) (y,v) :=
    contDiffAt_const.sub (contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk hu))
  exact ((hr.mul hd).inv (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (coneDirection x y) (coneDirection_norm hxy)).ne')).smul (hn.sub hu)
lemma contDiffAt_retardedH {k : ℕ∞ω} {x y v : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (retardedH x) (y,v) :=
  contDiff_cross.contDiffAt.comp (y,v)
    (((contDiffAt_coneDirection (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst).prodMk
      (contDiffAt_retardedG hxy))
lemma contDiffAt_retardedDensity {k : ℕ∞ω} {f : Particle} {x y v : Vec} {t : ℝ}
    (hf : ContDiffAt ℝ k f (t-coneRadius x y,y,v)) (hxy : x≠y) :
    ContDiffAt ℝ k (retardedDensity f t x) (y,v) := by
  have hr : ContDiffAt ℝ k (fun z : Phase => coneRadius x z.1) (y,v) :=
    (contDiffAt_coneRadius (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hm : ContDiffAt ℝ k (fun z : Phase => (t-coneRadius x z.1,z)) (y,v) :=
    ((contDiffAt_const (c:=t)).sub hr).prodMk contDiffAt_id
  exact hf.comp (f:=fun z : Phase => (t-coneRadius x z.1,z)) (y,v) hm
lemma particle_contDiffAt_positive {k : ℕ∞ω} {f : Particle}
    (hf : ContDiffOn ℝ k f particleHalfSpace) {t : ℝ} (ht : 0<t) (x v : Vec) :
    ContDiffAt ℝ k f (t,x,v) := by
  have hn : particleHalfSpace ∈ 𝓝 (t,x,v) :=
    mem_of_superset ((isOpen_lt continuous_const
      (continuous_fst : Continuous (Prod.fst : ℝ × Phase → ℝ))).mem_nhds ht)
      (fun z hz => show 0≤z.1 from hz.le)
  exact (hf _ ht.le).contDiffAt hn
def retardedSpaceDomain (t : ℝ) (x : Vec) : Set Vec :=
  {y | x≠y ∧ 0<t-coneRadius x y}
lemma isOpen_retardedSpaceDomain (t : ℝ) (x : Vec) : IsOpen (retardedSpaceDomain t x) := by
  have h₁ : IsOpen {y : Vec | y≠x} := isOpen_ne
  have h₂ : IsOpen {y : Vec | 0<t-coneRadius x y} :=
    isOpen_lt continuous_const (continuous_const.sub ((continuous_const.sub continuous_id).norm))
  convert h₁.inter h₂ using 1
  ext y
  simp only [retardedSpaceDomain,mem_ofPred_eq,mem_inter_iff,ne_comm]
lemma retarded_local_data {s : Solution} (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t : ℝ} (ht : 0≤t) (x : Vec) :
    ∃ K : Set Vec, IsCompact K ∧
      ContDiffOn ℝ 1 (retardedDensity s.f t x) (retardedSpaceDomain t x ×ˢ univ) ∧
      ∀ y ∈ retardedSpaceDomain t x, ∀ v ∉ K, retardedDensity s.f t x (y,v)=0 := by
  obtain ⟨K,hK,hz⟩ := hc t ht
  refine ⟨Prod.snd '' K,hK.image continuous_snd,?_,?_⟩
  · intro z hz
    exact (contDiffAt_retardedDensity
      (particle_contDiffAt_positive hf hz.1.2 z.1 z.2) hz.1.1).contDiffWithinAt
  · intro y hy v hv
    by_contra hne
    have htime : t-coneRadius x y ∈ Icc 0 t :=
      ⟨hy.2.le,sub_le_self _ (norm_nonneg _)⟩
    exact hv ⟨(y,v),hz _ htime (subset_tsupport _ hne),rfl⟩
lemma integrable_spatial_divergence_uniform_support
    {U : Set Vec} {K : Set Vec} {F : Phase → Vec} {y : Vec}
    (hU : IsOpen U) (hK : IsCompact K) (hy : y ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hz : ∀ x ∈ U, ∀ v ∉ K, F (x,v)=0) :
    Integrable (fun v : Vec => divergence (fun z => F (z,v)) y) := by
  have hc : Continuous (fun v : Vec => fderiv ℝ F (y,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hy,mem_univ _⟩)
  have hcs := compactSupport_param_fderiv hU hK hy hz
  have hint (i : Fin 3) : Integrable (fun v : Vec => (fderiv ℝ F (y,v) (basis i,0)) i) := by
    apply (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp
    exact (hc.clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcs.comp_left (g:=fun L : Phase →L[ℝ] Vec => L (basis i,0)) (by simp))
  apply (integrable_finsetSum Finset.univ (fun i _ => hint i)).congr
  filter_upwards [] with v
  unfold divergence spatialPartial
  apply Finset.sum_congr rfl
  intro i _
  have hd : DifferentiableAt ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  have hm : HasFDerivAt (fun z : Vec => (z,v)) ((ContinuousLinearMap.id ℝ Vec).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hh := hd.hasFDerivAt.comp (f:=fun z : Vec => (z,v)) y hm
  have hslice : DifferentiableAt ℝ (fun z => F (z,v)) y := hh.differentiableAt
  rw [fderiv_vec_component_at hslice i]
  change (fderiv ℝ F (y,v) (basis i,0)) i = _
  rw [show fderiv ℝ (fun z => F (z,v)) y =
      (fderiv ℝ F (y,v)).comp ((ContinuousLinearMap.id ℝ Vec).prod 0) from hh.fderiv]
  rfl
lemma classical_retarded_flux_calculus {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0<t-coneRadius x y)
    {G : Phase → ℝ}
    (hG : ∀ z ∈ retardedSpaceDomain t x, ∀ v, ContDiffAt ℝ 1 G (z,v)) :
    Integrable (fun v : Vec => divergence
      (fun z => (retardedDensity s.f t x (z,v)*G (z,v)) • velocity v) y) ∧
    divergence (fun z => ∫ v : Vec, (retardedDensity s.f t x (z,v)*G (z,v)) • velocity v) y =
      ∫ v : Vec, divergence (fun z => (retardedDensity s.f t x (z,v)*G (z,v)) • velocity v) y := by
  have ht0 : 0≤t := by have hr := norm_nonneg (x-y); change 0<t-‖x-y‖ at ht; linarith
  obtain ⟨K,hK,hF,hz⟩ := retarded_local_data hf hc ht0 x
  have hG' : ContDiffOn ℝ 1 G (retardedSpaceDomain t x ×ˢ univ) :=
    fun z hz => (hG z.1 hz.1 z.2).contDiffWithinAt
  have hcF : ContDiffOn ℝ 1
      (fun z : Phase => (retardedDensity s.f t x z*G z) • velocity z.2)
      (retardedSpaceDomain t x ×ˢ univ) :=
    (hF.mul hG').smul ((contDiff_velocity.comp contDiff_snd).contDiffOn)
  have hzero : ∀ z ∈ retardedSpaceDomain t x, ∀ v ∉ K,
      (retardedDensity s.f t x (z,v)*G (z,v)) • velocity v=0 := by
    intro z hz' v hv
    rw [hz z hz' v hv,zero_mul,zero_smul]
  have hU := isOpen_retardedSpaceDomain t x
  have hy : y ∈ retardedSpaceDomain t x := ⟨hxy,ht⟩
  have hi := integrable_spatial_divergence_uniform_support
    (F := fun z : Phase => (retardedDensity s.f t x z*G z) • velocity z.2)
    hU hK hy hcF hzero
  have he := divergence_integral_uniform_support
    (F := fun z : Phase => (retardedDensity s.f t x z*G z) • velocity z.2)
    hU hK hy hcF hzero
  exact ⟨hi,he⟩
lemma continuous_physicalElectricKernel_velocity {r : ℝ} {n : Vec}
    (hr : r≠0) (hn : ‖n‖=1) (E B : Vec) :
    Continuous (fun v => physicalElectricKernel r n (velocity v)
      (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  have hu : Continuous velocity := (contDiff_velocity (k:=1)).continuous
  have hb : Continuous (fun v => fderiv ℝ velocity v (E+cross (velocity v) B)) :=
    ((contDiff_velocity (k:=1)).continuous_fderiv (by simp)).clm_apply
      (contDiff_lorentz (k:=1) E B).continuous
  have hd : Continuous (fun v => 1-dot n (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hd0 (v : Vec) : 1-dot n (velocity v)≠0 := (cone_denom_pos v n hn).ne'
  have hnum : Continuous (fun v => 1-dot (velocity v) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hu.prodMk hu))
  have hnb : Continuous (fun v => dot n (fderiv ℝ velocity v (E+cross (velocity v) B))) :=
    (contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hb)
  exact ((hnum.div (continuous_const.mul (hd.pow 3)) (fun v => mul_ne_zero (pow_ne_zero 2 hr)
      (pow_ne_zero 3 (hd0 v)))).smul (continuous_const.sub hu)).add
    (((continuous_const.mul (hd.pow 3)).inv₀ (fun v => mul_ne_zero hr (pow_ne_zero 3 (hd0 v)))).smul
      ((hnb.smul (continuous_const.sub hu)).sub (hd.smul hb)))
lemma classical_retarded_integral_identity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0<t-coneRadius x y)
    {G : Phase → ℝ} {C L : Vec → ℝ}
    (hG : ∀ z ∈ retardedSpaceDomain t x, ∀ v, ContDiffAt ℝ 1 G (z,v))
    (hC : Continuous C)
    (heq : ∀ v, L v = retardedDensity s.f t x (y,v)*C v -
      divergence (fun z => (retardedDensity s.f t x (z,v)*G (z,v)) • velocity v) y -
      divergence (fun w => (retardedDensity s.f t x (y,w)*G (y,w)) •
        (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) v) :
    (∫ v : Vec, L v) = (∫ v : Vec, retardedDensity s.f t x (y,v)*C v) -
      divergence (fun z => ∫ v : Vec, (retardedDensity s.f t x (z,v)*G (z,v)) • velocity v) y := by
  have hfp := contDiff_particle_velocity_profile ht.le y hf
  have hfcp := compactSupport_particle_velocity_profile ht.le y hc
  have hGp : ContDiff ℝ 1 (fun v => G (y,v)) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hG y ⟨hxy,ht⟩ v).comp (f:=fun w : Vec => (y,w)) v
      (contDiffAt_const.prodMk contDiffAt_id)
  have hcv : Integrable (fun v : Vec => retardedDensity s.f t x (y,v)*C v) :=
    (hfp.continuous.mul hC).integrable_of_hasCompactSupport hfcp.mul_right
  obtain ⟨hsi,hse⟩ := classical_retarded_flux_calculus hf hc hxy ht hG
  have hvg : ContDiff ℝ 1 (fun w => (retardedDensity s.f t x (y,w)*G (y,w)) •
      (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) :=
    (hfp.mul hGp).smul (contDiff_lorentz _ _)
  have hvcp : HasCompactSupport (fun w => (retardedDensity s.f t x (y,w)*G (y,w)) •
      (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) :=
    hfcp.mul_right.smul_right
  have hsub := integral_sub (hcv.sub hsi) (integrable_divergence_compact hvg hvcp)
  have hsub' := integral_sub hcv hsi
  simp only [Pi.sub_apply] at hsub hsub'
  simp_rw [heq]
  rw [hsub,hsub',integral_divergence_zero hvg hvcp,sub_zero,hse]
lemma dirD_integral_sphere {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : H × Vec → W} (hF : ContDiff ℝ 1 F) (e p : H) :
    dirD (fun x => ∫ n : Sphere, F (x,n.1) ∂sphereMeasure) e p =
      ∫ n : Sphere, dirD F (e,0) (p,n.1) ∂sphereMeasure := by
  have hc : Continuous (fun n : Sphere => (fderiv ℝ F (p,n.1)).comp
      (ContinuousLinearMap.inl ℝ H Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_subtype_val)).clm_comp continuous_const
  unfold dirD
  rw [(hasFDerivAt_integral_sphere hF p).fderiv,
    ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) e]
  rfl
def radiusWaveKernel (ρ : ℝ × Vec → ℝ) (z : (ℝ × Vec) × ℝ) : ℝ :=
  (4*Real.pi)⁻¹*z.2*(∫ n : Sphere, ρ (z.1.1-z.2,z.1.2+z.2 • n.1) ∂sphereMeasure)
lemma sourceWave_eq_radius (ρ : ℝ × Vec → ℝ) : sourceWave ρ=volterra (radiusWaveKernel ρ) := by
  funext p
  have hh := intervalIntegral.integral_comp_sub_left (fun r => radiusWaveKernel ρ (p,r))
    (a:=0) (b:=p.1) p.1
  simpa only [sourceWave,volterra,sourceWaveKernel,waveK,sphereSum,radiusWaveKernel,
    sub_self,sub_zero,sub_sub_cancel,mul_assoc] using hh
lemma contDiff_radiusWaveKernel {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (radiusWaveKernel ρ) := by
  have hi : ContDiff ℝ ∞ (fun z : ((ℝ × Vec) × ℝ) × Vec =>
      ρ (z.1.1.1-z.1.2,z.1.1.2+z.1.2 • z.2)) := by
    apply hρ.comp
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).sub
      (contDiff_snd.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).add
        ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
  exact (contDiff_const.mul contDiff_snd).mul (contDiff_integral_sphere hi)
lemma dirD_radius_average {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (e p : ℝ × Vec) (r : ℝ) :
    dirD (fun z : ℝ × Vec => ∫ n : Sphere, ρ (z.1-r,z.2+r • n.1) ∂sphereMeasure) e p =
      ∫ n : Sphere, dirD ρ e (p.1-r,p.2+r • n.1) ∂sphereMeasure := by
  let F : (ℝ × Vec) × Vec → ℝ := fun z => ρ (z.1.1-r,z.1.2+r • z.2)
  have hF : ContDiff ℝ 1 F := hρ.of_le (by simp) |>.comp
    (((contDiff_fst.comp contDiff_fst).sub contDiff_const).prodMk
      ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.const_smul r)))
  rw [show (fun z : ℝ × Vec => ∫ n : Sphere, ρ (z.1-r,z.2+r • n.1) ∂sphereMeasure)=
      (fun z => ∫ n : Sphere, F (z,n.1) ∂sphereMeasure) from rfl,dirD_integral_sphere hF]
  apply integral_congr_ae
  apply ae_of_all
  intro n
  have hi := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,n.1))).fst.sub_const r).prodMk
    (((hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,n.1))).snd).add
      ((hasFDerivAt_snd (𝕜:=ℝ) (p:=(p,n.1))).const_smul r))
  have hd := (hρ.differentiable (by simp) (p.1-r,p.2+r • n.1)).hasFDerivAt.comp (p,n.1) hi
  change HasFDerivAt F _ (p,n.1) at hd
  change (fderiv ℝ F (p,n.1)) (e,0) = (fderiv ℝ ρ (p.1-r,p.2+r • n.1)) e
  rw [hd.fderiv]
  simp
lemma dirD_radiusWaveKernel {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (e p : ℝ × Vec) (r : ℝ) :
    dirD (radiusWaveKernel ρ) (e,0) (p,r)=radiusWaveKernel (dirD ρ e) (p,r) := by
  rw [← dirD_prod_left ((contDiff_radiusWaveKernel hρ).differentiable (by simp))]
  have hA : ContDiff ℝ ∞ (fun z : ℝ × Vec => ∫ n : Sphere,
      ρ (z.1-r,z.2+r • n.1) ∂sphereMeasure) :=
    contDiff_integral_sphere (hρ.comp
      (((contDiff_fst.comp contDiff_fst).sub contDiff_const).prodMk
        ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.const_smul r))))
  change dirD (fun z : ℝ × Vec => ((4*Real.pi)⁻¹*r)*
    (∫ n : Sphere, ρ (z.1-r,z.2+r • n.1) ∂sphereMeasure)) e p = _
  unfold dirD
  rw [fderiv_const_mul (hA.differentiable (by simp) p)]
  change ((4*Real.pi)⁻¹*r)*dirD (fun z : ℝ × Vec =>
    ∫ n : Sphere, ρ (z.1-r,z.2+r • n.1) ∂sphereMeasure) e p = _
  rw [dirD_radius_average hρ]
  rfl
lemma dirD_sourceWave {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) (e p : ℝ × Vec) :
    dirD (sourceWave ρ) e p = e.1*waveK (fun y => ρ (0,y)) p + sourceWave (dirD ρ e) p := by
  rw [sourceWave_eq_radius ρ,dirD_volterra (contDiff_radiusWaveKernel hρ)]
  have he : dirD (radiusWaveKernel ρ) (e,0)=radiusWaveKernel (dirD ρ e) := by
    funext z
    exact dirD_radiusWaveKernel hρ e z.1 z.2
  rw [he,← sourceWave_eq_radius]
  simp only [radiusWaveKernel,waveK,sphereSum,sub_self,mul_assoc]
lemma electricPotentialComponent_source {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (i : Fin 3) (p : ℝ × Vec) :
    electricPotentialComponent ρ j i p =
      -sourceWave (dirD ρ (0,basis i)) p -
        (waveK (fun y => j (0,y) i) p + sourceWave (dirD (fun z => j z i) (1,0)) p) := by
  unfold electricPotentialComponent
  rw [dirD_sourceWave hρ,dirD_sourceWave (contDiff_component hj i)]
  simp
lemma magneticPotentialComponent_source {j : Field} (hj : ContDiff ℝ ∞ j)
    (i : Fin 3) (p : ℝ × Vec) :
    magneticPotentialComponent j i p =
      sourceWave (dirD (fun z => j z (curlB i)) (0,basis (curlA i))) p -
      sourceWave (dirD (fun z => j z (curlA i)) (0,basis (curlB i))) p := by
  unfold magneticPotentialComponent
  rw [dirD_sourceWave (contDiff_component hj _),dirD_sourceWave (contDiff_component hj _)]
  simp
lemma ballCutoff_one {R ε : ℝ} (hε : 0<ε) {x : Vec}
    (hx : ε≤R^2-‖x‖^2) : ballCutoff R ε x=1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ hε).mpr (by simpa using hx)
lemma ballCutoff_eventually_one {R ε : ℝ} (hε : 0<ε) {x : Vec}
    (hx : ε<R^2-‖x‖^2) : ballCutoff R ε =ᶠ[𝓝 x] (fun _ => 1) := by
  filter_upwards [(isOpen_lt continuous_const (continuous_const.sub (continuous_norm.pow 2))).mem_nhds hx]
    with y hy
  exact ballCutoff_one hε hy.le
lemma divergence_annulus_local {ε R T : ℝ} (hε : 0<ε) (hεR : ε≤R) (hRT : R<T)
    {F : Vec → Vec} (hF : ∀ x, 0<‖x‖ → ‖x‖<T → ContDiffAt ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε, divergence F x) =
      (∫ n : Sphere, R^2*dot n.1 (F (R • n.1)) ∂sphereMeasure) -
      (∫ n : Sphere, ε^2*dot n.1 (F (ε • n.1)) ∂sphereMeasure) := by
  let C := (R+T)/2
  let δ := C^2-R^2
  have hR : 0<R := hε.trans_le hεR
  have hRC : R<C := by dsimp [C]; linarith
  have hCT : C<T := by dsimp [C]; linarith
  have hC : 0<C := hR.trans hRC
  have hδ : 0<δ := by dsimp [δ]; nlinarith
  let G : Vec → Vec := fun x => ballCutoff C δ x • F x
  have hG : ∀ x≠0, ContDiffAt ℝ 1 G x := by
    intro x hx
    by_cases hxt : ‖x‖<T
    · exact (contDiff_ballCutoff C δ).contDiffAt.smul (hF x (norm_pos_iff.mpr hx) hxt)
    · have hcx : C<‖x‖ := hCT.trans_le (not_lt.mp hxt)
      have he : G =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hcx] with y hy
        dsimp [G]
        rw [ballCutoff_zero hC.le hδ (by simpa only [mem_closedBall_zero_iff,not_le] using hy),zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hD : ∀ x ∈ ball (0:Vec) R, divergence G x=divergence F x := by
    intro x hx
    have hxR : ‖x‖<R := by simpa only [mem_ball_zero_iff] using hx
    apply divergence_congr_eventually
    filter_upwards [ballCutoff_eventually_one hδ (show δ<C^2-‖x‖^2 by
      dsimp [δ]; nlinarith [norm_nonneg x])] with y hy
    dsimp [G]
    rw [hy,one_smul]
  have hV (c : ℝ) (hc : 0≤c) (hcR : c≤R) (n : Sphere) : G (c • n.1)=F (c • n.1) := by
    have hn : ‖c • n.1‖=c := by rw [norm_smul,Real.norm_of_nonneg hc,sphere_norm,mul_one]
    dsimp [G]
    rw [ballCutoff_one hδ (by rw [hn]; dsimp [δ]; nlinarith),one_smul]
  rw [setIntegral_congr_fun (g:=divergence G) (measurableSet_ball.diff measurableSet_ball)
    (fun x hx => (hD x hx.1).symm),divergence_annulus hε hεR hG]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with n
  · rw [hV R hR.le le_rfl]
  · rw [hV ε hε.le hεR]
lemma integral_annulus_tendsto {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Vec → W} {R : ℝ} (hF : IntegrableOn F (ball (0:Vec) R)) :
    Tendsto (fun ε : ℝ => ∫ x in ball (0:Vec) R \ ball (0:Vec) ε, F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in ball (0:Vec) R, F x)) := by
  have ht : Tendsto (fun ε : ℝ => ∫ x in ball (0:Vec) R,
      (ball (0:Vec) ε)ᶜ.indicator F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R, F x)) := by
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
lemma divergence_ball_singular {R T : ℝ} (hR : 0<R) (hRT : R<T)
    {F : Vec → Vec} (hF : ∀ x, 0<‖x‖ → ‖x‖<T → ContDiffAt ℝ 1 F x)
    (hi : IntegrableOn (divergence F) (ball (0:Vec) R))
    (hzero : Tendsto (fun ε : ℝ => ∫ n : Sphere,
      ε^2*dot n.1 (F (ε • n.1)) ∂sphereMeasure) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (∫ x in ball (0:Vec) R, divergence F x) =
      ∫ n : Sphere, R^2*dot n.1 (F (R • n.1)) ∂sphereMeasure := by
  have he : (fun ε : ℝ => ∫ x in ball (0:Vec) R \ ball (0:Vec) ε, divergence F x) =ᶠ[𝓝[>] 0]
      (fun ε => (∫ n : Sphere, R^2*dot n.1 (F (R • n.1)) ∂sphereMeasure) -
        (∫ n : Sphere, ε^2*dot n.1 (F (ε • n.1)) ∂sphereMeasure)) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact divergence_annulus_local hε.1 hε.2.le hRT hF
  apply tendsto_nhds_unique (integral_annulus_tendsto hi)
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
lemma spherical_flux_norm_le {F : Vec → Vec} {ε C : ℝ} (hε : 0<ε)
    (hF : ∀ z : Vec, ‖z‖=ε → ‖F z‖≤C/ε) :
    ‖∫ n : Sphere, ε^2*dot n.1 (F (ε • n.1)) ∂sphereMeasure‖ ≤ C*ε*(4*Real.pi) := by
  have hb (n : Sphere) : ‖ε^2*dot n.1 (F (ε • n.1))‖≤C*ε := by
    have hn : ‖ε • n.1‖=ε := by rw [norm_smul,Real.norm_of_nonneg hε.le,sphere_norm,mul_one]
    have hd : ‖dot n.1 (F (ε • n.1))‖≤C/ε := by
      calc
        _ ≤ ‖n.1‖*‖F (ε • n.1)‖ := by
          simpa only [dot_eq_inner,Real.norm_eq_abs] using abs_real_inner_le_norm (n.1 : Vec) (F (ε • n.1))
        _ ≤ C/ε := by rw [sphere_norm,one_mul]; exact hF _ hn
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg ε)]
    calc
      ε^2*‖dot n.1 (F (ε • n.1))‖≤ε^2*(C/ε) := mul_le_mul_of_nonneg_left hd (sq_nonneg ε)
      _ = C*ε := by field_simp [hε.ne']
  simpa only [sphere_area] using (norm_integral_le_of_norm_le_const (μ := sphereMeasure) (ae_of_all _ hb))
lemma spherical_flux_tendsto_zero {F : Vec → Vec} {R C : ℝ} (hR : 0<R)
    (hF : ∀ z : Vec, 0<‖z‖ → ‖z‖<R → ‖F z‖≤C/‖z‖) :
    Tendsto (fun ε : ℝ => ∫ n : Sphere, ε^2*dot n.1 (F (ε • n.1)) ∂sphereMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun ε => C*ε*(4*Real.pi))
  · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    apply spherical_flux_norm_le hε.1
    intro z hz
    simpa only [hz] using hF z (by rw [hz]; exact hε.1) (by rw [hz]; exact hε.2)
  · simpa using ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const (4*Real.pi) :
      Tendsto (fun ε : ℝ => C*ε*(4*Real.pi)) (𝓝[>] (0:ℝ)) (𝓝 (C*0*(4*Real.pi))))
lemma fderiv_norm_apply_rvm {z : Vec} (hz : z≠0) (w : Vec) :
    fderiv ℝ (fun y : Vec => ‖y‖) z w=dot z w/‖z‖ := by
  have hc : HasDerivAt (fun r : ℝ => z+r • w) w 0 := by
    have hh := (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const w)
    change HasDerivAt (fun r : ℝ => z+r • w) (0+(1:ℝ) • w) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hd : HasFDerivAt (fun y : Vec => ‖y‖) (fderiv ℝ (fun y : Vec => ‖y‖) z) (z+(0:ℝ) • w) := by
    simpa using (differentiableAt_id.norm ℝ hz).hasFDerivAt
  have hn := hd.comp_hasDerivAt (0:ℝ) hc
  have hm := hasDerivAt_norm_nonzero hc (by simpa using hz)
  simpa using hn.unique hm
lemma fderiv_conePotential_apply {ρ : ℝ × Vec → ℝ} {t : ℝ} {x z : Vec}
    (hρ : DifferentiableAt ℝ ρ (t-‖z‖,x+z)) (hz : z≠0) (w : Vec) :
    fderiv ℝ (fun y : Vec => ρ (t-‖y‖,x+y)/‖y‖) z w =
      fderiv ℝ ρ (t-‖z‖,x+z) (0,w)/‖z‖ -
      dot z w/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      dot z w/‖z‖^3 * ρ (t-‖z‖,x+z) := by
  have hn : DifferentiableAt ℝ (fun y : Vec => ‖y‖) z := differentiableAt_id.norm ℝ hz
  have hi := ((hasFDerivAt_const t z).sub hn.hasFDerivAt).prodMk
    ((hasFDerivAt_const x z).add (hasFDerivAt_id z))
  have hp := hρ.hasFDerivAt.comp z hi
  have hh := hp.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)
  change HasFDerivAt (fun y : Vec => ρ (t-‖y‖,x+y)*‖y‖⁻¹) _ z at hh
  simp_rw [div_eq_mul_inv] at ⊢
  rw [hh.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    add_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,zero_sub,zero_add,neg_apply,fderiv_norm_apply_rvm hz,ContinuousLinearMap.toSpanSingleton_apply]
  have he : (- (dot z w/‖z‖),w) = ((0:ℝ),w)-(dot z w/‖z‖) • ((1:ℝ),(0:Vec)) := by ext <;> simp
  rw [he,map_sub,map_smul]
  unfold dirD
  simp only [smul_eq_mul,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma divergence_conePotential {ρ : ℝ × Vec → ℝ} {t : ℝ} {x z : Vec}
    (hρ : DifferentiableAt ℝ ρ (t-‖z‖,x+z)) (hz : z≠0) (i : Fin 3) :
    divergence (fun y : Vec => (ρ (t-‖y‖,x+y)/‖y‖) • basis i) z =
      dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖ -
      z i/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      z i/‖z‖^3 * ρ (t-‖z‖,x+z) := by
  have hn : DifferentiableAt ℝ (fun y : Vec => ‖y‖) z := differentiableAt_id.norm ℝ hz
  have harg : DifferentiableAt ℝ (fun y : Vec => (t-‖y‖,x+y)) z :=
    ((differentiableAt_const t).sub hn).prodMk ((differentiableAt_const x).add differentiableAt_id)
  have hg : DifferentiableAt ℝ (fun y : Vec => ρ (t-‖y‖,x+y)/‖y‖) z :=
    by
      have hp : DifferentiableAt ℝ (fun y : Vec => ρ (t-‖y‖,x+y)) z := hρ.comp z harg
      exact (hp.hasFDerivAt.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)).differentiableAt
  rw [divergence_smul hg (differentiableAt_const _),divergence_const_rvm,mul_zero,add_zero,
    dot_gradient_direction,fderiv_conePotential_apply hρ hz]
  simp [dot,basis,dirD]
lemma integrableOn_ball_div_norm_pow {g : Vec → ℝ} (hg : Continuous g)
    (k : ℕ) (hk : k<3) (R : ℝ) :
    IntegrableOn (fun z : Vec => g z/‖z‖^k) (ball (0:Vec) R) := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Vec) R).image hg).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp) (α:=(k:ℝ)) (C:=C) (by simpa using hk)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh := hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_pow,norm_norm,Real.rpow_neg (norm_nonneg z),Real.rpow_natCast,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) k))
  · exact (hg.measurable.div (continuous_norm.pow k).measurable).aestronglyMeasurable
lemma norm_direction_coord_le (z : Vec) (i : Fin 3) : ‖z i/‖z‖‖≤1 := by
  by_cases hz : z=0
  · simp [hz]
  rw [norm_div,norm_norm,div_le_one (norm_pos_iff.mpr hz)]
  exact PiLp.norm_apply_le z i
lemma integrableOn_ball_direction_div_norm_pow {g : Vec → ℝ} (hg : Continuous g)
    (k : ℕ) (hk : k<3) (R : ℝ) (i : Fin 3) :
    IntegrableOn (fun z : Vec => z i/‖z‖^(k+1)*g z) (ball (0:Vec) R) := by
  have hm : Measurable (fun z : Vec => z i/‖z‖) := (PiLp.continuous_apply 2 _ i).measurable.div continuous_norm.measurable
  have hi := (integrableOn_ball_div_norm_pow hg k hk R).bdd_mul
    hm.aestronglyMeasurable (ae_of_all _ (fun z => norm_direction_coord_le z i))
  apply hi.congr
  filter_upwards [] with z
  simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring
lemma contDiffAt_conePotential {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (t : ℝ) (x : Vec) {z : Vec} (hz : z≠0) :
    ContDiffAt ℝ ∞ (fun y : Vec => ρ (t-‖y‖,x+y)/‖y‖) z := by
  have hn : ContDiffAt ℝ ∞ (fun y : Vec => ‖y‖) z := contDiffAt_id.norm ℝ hz
  have hp : ContDiffAt ℝ ∞ (fun y : Vec => ρ (t-‖y‖,x+y)) z :=
    hρ.contDiffAt.comp z ((contDiffAt_const.sub hn).prodMk (contDiffAt_const.add contDiffAt_id))
  exact hp.div hn (norm_ne_zero_iff.mpr hz)
lemma integrable_conePotential_divergence {ρ : ℝ × Vec → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (t : ℝ) (x : Vec) (i : Fin 3) :
    IntegrableOn (divergence (fun y : Vec => (ρ (t-‖y‖,x+y)/‖y‖) • basis i))
      (ball (0:Vec) t) := by
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have hi₁ := integrableOn_ball_div_norm_pow ((contDiff_dirD hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂ := integrableOn_ball_direction_div_norm_pow ((contDiff_dirD hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃ := integrableOn_ball_direction_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i
  apply ((hi₁.sub hi₂).sub hi₃).congr
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz
  simpa only [pow_one,Function.comp_apply,Pi.sub_apply] using
    (divergence_conePotential (hρ.differentiable (by simp) _) hz i).symm
lemma conePotential_tip_flux {ρ : ℝ × Vec → ℝ} (hρ : Continuous ρ)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    Tendsto (fun ε : ℝ => ∫ n : Sphere, ε^2*dot n.1
      ((ρ (t-‖ε • n.1‖,x+ε • n.1)/‖ε • n.1‖) • basis i) ∂sphereMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : Continuous (fun z : Vec => ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply spherical_flux_tendsto_zero (F:=fun z : Vec => (ρ (t-‖z‖,x+z)/‖z‖) • basis i)
    (C:=C*‖basis i‖) ht
  intro z hz hzt
  have hh := hC _ ⟨z,(by simpa only [mem_closedBall_zero_iff] using hzt.le),rfl⟩
  rw [norm_smul,norm_div,norm_norm]
  calc
    ‖ρ (t-‖z‖,x+z)‖/‖z‖*‖basis i‖ ≤ C/‖z‖*‖basis i‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh hz.le) (norm_nonneg _)
    _ = C*‖basis i‖/‖z‖ := by ring
lemma conePotential_spatial_ibp {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    (∫ z in ball (0:Vec) t, dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖) =
      (∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n : Sphere, t*n.1 i*ρ (0,x+t • n.1) ∂sphereMeasure := by
  have hg := divergence_ball_singular ht (show t<t+1 by linarith)
    (F:=fun z : Vec => (ρ (t-‖z‖,x+z)/‖z‖) • basis i)
    (fun z hz _ => ((contDiffAt_conePotential hρ t x (norm_ne_zero_iff.mp hz.ne')).of_le (by simp)).smul contDiffAt_const)
    (integrable_conePotential_divergence hρ t x i) (conePotential_tip_flux hρ.continuous ht x i)
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have hi₁ := integrableOn_ball_div_norm_pow ((contDiff_dirD hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂ := integrableOn_ball_direction_div_norm_pow ((contDiff_dirD hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃ := integrableOn_ball_direction_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i
  have he : (∫ z in ball (0:Vec) t, divergence (fun y : Vec => (ρ (t-‖y‖,x+y)/‖y‖) • basis i) z) =
      (∫ z in ball (0:Vec) t, dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖) -
      (∫ z in ball (0:Vec) t, z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z)) -
      (∫ z in ball (0:Vec) t, z i/‖z‖^3*ρ (t-‖z‖,x+z)) := by
    rw [← integral_sub (by simpa [IntegrableOn] using hi₁) (by simpa [IntegrableOn] using hi₂),
      ← integral_sub (by simpa [IntegrableOn] using Integrable.sub' hi₁ hi₂) (by simpa [IntegrableOn] using hi₃)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz
    exact divergence_conePotential (hρ.differentiable (by simp) _) hz i
  have hb : (∫ n : Sphere, t^2*dot n.1 ((ρ (t-‖t • n.1‖,x+t • n.1)/‖t • n.1‖) • basis i) ∂sphereMeasure) =
      ∫ n : Sphere, t*n.1 i*ρ (0,x+t • n.1) ∂sphereMeasure := by
    apply integral_congr_ae
    filter_upwards [] with n
    have hn : ‖t • n.1‖=t := by rw [norm_smul,Real.norm_of_nonneg ht.le,sphere_norm,mul_one]
    rw [hn,sub_self,dot_smul_right]
    have hd : dot n.1 (basis i)=n.1 i := by simp [dot,basis]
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
lemma sourceWave_spatial_ibp {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    sourceWave (dirD ρ (0,basis i)) (t,x) = (4*Real.pi)⁻¹ *
      ((∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n : Sphere, t*n.1 i*ρ (0,x+t • n.1) ∂sphereMeasure) := by
  rw [sourceWave_ball (contDiff_dirD hρ _).continuous ht.le x,conePotential_spatial_ibp hρ ht]
lemma electricPotentialComponent_ball {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    electricPotentialComponent ρ j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
          dirD (fun p => j p i) (1,0) (t-‖z‖,x+z)/‖z‖) -
      (4*Real.pi)⁻¹ * (∫ n : Sphere, t*n.1 i*ρ (0,x+t • n.1) ∂sphereMeasure) -
      waveK (fun y => j (0,y) i) (t,x) := by
  rw [electricPotentialComponent_source hρ hj,sourceWave_spatial_ibp hρ ht,
    sourceWave_ball (contDiff_dirD (contDiff_component hj i) _).continuous ht.le x]
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have h₁ : IntegrableOn (fun z : Vec => z i/‖z‖^3*ρ (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    integrableOn_ball_direction_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i
  have h₂ : IntegrableOn (fun z : Vec => z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    integrableOn_ball_direction_div_norm_pow ((contDiff_dirD hρ _).continuous.comp harg) 1 (by norm_num) t i
  have h₃ := integrable_conePotential (contDiff_dirD (contDiff_component hj i) (1,0)).continuous ht.le x
  have hneg : IntegrableOn (fun z : Vec => -(z i/‖z‖^3*ρ (t-‖z‖,x+z))) (ball (0:Vec) t) := h₁.neg
  rw [integral_add h₂ h₁,integral_sub (Integrable.sub' hneg h₂) h₃,
    integral_sub hneg h₂,integral_neg]
  ring
lemma magneticPotentialComponent_ball {j : Field} (hj : ContDiff ℝ ∞ j)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    magneticPotentialComponent j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        z (curlA i)/‖z‖^2*dirD (fun p => j p (curlB i)) (1,0) (t-‖z‖,x+z) +
        z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
        (z (curlB i)/‖z‖^2*dirD (fun p => j p (curlA i)) (1,0) (t-‖z‖,x+z) +
        z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))) +
      (4*Real.pi)⁻¹ * (∫ n : Sphere,
        t*n.1 (curlA i)*j (0,x+t • n.1) (curlB i) -
        t*n.1 (curlB i)*j (0,x+t • n.1) (curlA i) ∂sphereMeasure) := by
  rw [magneticPotentialComponent_source hj,
    sourceWave_spatial_ibp (contDiff_component hj _) ht,
    sourceWave_spatial_ibp (contDiff_component hj _) ht]
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have hi (a b : Fin 3) : IntegrableOn (fun z : Vec =>
      z a/‖z‖^2*dirD (fun p => j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (integrableOn_ball_direction_div_norm_pow
      ((contDiff_dirD (contDiff_component hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (integrableOn_ball_direction_div_norm_pow
        ((contDiff_component hj b).continuous.comp harg) 2 (by norm_num) t a)
  have hb (a b : Fin 3) : Integrable (fun n : Sphere => t*n.1 a*j (0,x+t • n.1) b) sphereMeasure := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ a).comp continuous_subtype_val)).mul
        ((contDiff_component hj b).continuous.comp
          ((continuous_const : Continuous (fun _ : Sphere => (0:ℝ))).prodMk
            (continuous_const.add ((continuous_const : Continuous (fun _ : Sphere => t)).smul
              (continuous_subtype_val : Continuous (fun n : Sphere => (n.1 : Vec)))))))
    · exact HasCompactSupport.of_compactSpace _
  rw [integral_sub (hi _ _) (hi _ _),integral_sub (hb _ _) (hb _ _)]
  ring
lemma uniform_integral_bound_compact {H W : Type*}
    [TopologicalSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {P : Set H} {K : Set Vec} {F : H × Vec → W}
    (hP : IsCompact P) (hK : IsCompact K)
    (hF : ContinuousOn F (P ×ˢ univ)) (hz : ∀ p ∈ P, ∀ v ∉ K, F (p,v)=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ p ∈ P, ‖∫ v : Vec, F (p,v)‖≤C := by
  obtain ⟨C,hC⟩ := ((hP.prod hK).image_of_continuousOn (hF.mono (by intro z hz; exact ⟨hz.1,mem_univ _⟩))).isBounded.exists_norm_le
  refine ⟨max C 0*volume.real K,mul_nonneg (le_max_right _ _) (measureReal_nonneg),?_⟩
  intro p hp
  have hc : Continuous (fun v : Vec => F (p,v)) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id) (fun v => ⟨hp,mem_univ _⟩)
  have hi : Integrable (fun v : Vec => F (p,v)) :=
    hc.integrable_of_hasCompactSupport (compactSupport_of_zero_off hK (hz p hp))
  have hfi : (∫ v : Vec, F (p,v))=∫ v in K, F (p,v) := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz p hp)
  rw [hfi]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    (∫ v in K, ‖F (p,v)‖) ≤ ∫ v in K, max C 0 := by
      apply integral_mono_ae hi.norm.integrableOn
        (integrableOn_const (hK.measure_lt_top.ne))
      filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
      exact le_trans (hC _ ⟨(p,v),⟨hp,hv⟩,rfl⟩) (le_max_left _ _)
    _ = max C 0*volume.real K := by simp [mul_comm]
lemma contDiffOn_retarded_flux {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun y => ∫ v : Vec,
      (retardedDensity s.f t x (y,v)*retardedG x (y,v) i) • velocity v)
      (retardedSpaceDomain t x) := by
  obtain ⟨K,hK,hF,hz⟩ := retarded_local_data hf hc ht x
  have hG : ContDiffOn ℝ 1 (fun z => retardedG x z i) (retardedSpaceDomain t x ×ˢ univ) := by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retardedG hz.1.1)).contDiffWithinAt
  apply contDiffOn_integral_uniform_support (isOpen_retardedSpaceDomain t x) hK
    ((hF.mul hG).smul (contDiff_velocity.comp contDiff_snd).contDiffOn)
  intro y hy v hv
  change (retardedDensity s.f t x (y,v)*retardedG x (y,v) i) • velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma divergence_add_right {F : Vec → Vec} (x z : Vec) :
    divergence (fun y => F (x+y)) z=divergence F (x+z) := by
  unfold divergence spatialPartial
  congr 1
  funext i
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i)) (fderiv_comp_add_left (f:=fun y => F y i) (x:=z) x)
lemma coneRadius_add (x z : Vec) : coneRadius x (x+z)=‖z‖ := by
  unfold coneRadius
  rw [show x-(x+z) = -z by abel,norm_neg]
lemma retarded_flux_norm_bound {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, 0<‖z‖ → ‖z‖≤R →
      ‖∫ v : Vec, (retardedDensity s.f t x (x+z,v)*retardedG x (x+z,v) i) • velocity v‖≤C/‖z‖ := by
  have ht : 0≤t := le_trans hR hRt.le
  obtain ⟨K,hK,hz⟩ := hc t ht
  let K' : Set Vec := Prod.snd '' K
  have hK' : IsCompact K' := hK.image continuous_snd
  let P : Set (Vec × Vec) := closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1
  have hP : IsCompact P := (isCompact_closedBall (0:Vec) R).prod (isCompact_sphere (0:Vec) 1)
  let F : (Vec × Vec) × Vec → Vec := fun p =>
    (s.f (t-‖p.1.1‖,x+p.1.1,p.2)*(1-dot p.1.2 (velocity p.2))⁻¹*
      (p.1.2 i-velocity p.2 i)) • velocity p.2
  have harg : Continuous (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1,p.2)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk
      ((continuous_const.add continuous_fst.fst).prodMk continuous_snd)
  have htime (z : Vec) (hz' : z ∈ closedBall (0:Vec) R) : t-‖z‖ ∈ Icc 0 t := by
    have hn : ‖z‖≤R := by simpa only [mem_closedBall_zero_iff] using hz'
    exact ⟨by linarith,sub_le_self _ (norm_nonneg _)⟩
  have hcf : ContinuousOn (fun p : (Vec × Vec) × Vec => s.f (t-‖p.1.1‖,x+p.1.1,p.2)) (P ×ˢ univ) :=
    hf.continuousOn.comp harg.continuousOn (fun p hp => (htime p.1.1 hp.1.1).1)
  have hu : Continuous (fun p : (Vec × Vec) × Vec => velocity p.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd
  have hd : Continuous (fun p : (Vec × Vec) × Vec => 1-dot p.1.2 (velocity p.2)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_fst.snd.prodMk hu))
  have hd0 (p : (Vec × Vec) × Vec) (hp : p ∈ P ×ˢ univ) : 1-dot p.1.2 (velocity p.2)≠0 := by
    apply (cone_denom_pos _ _ ?_).ne'
    simpa only [mem_sphere,dist_zero_right] using hp.1.2
  have hcn : Continuous (fun p : (Vec × Vec) × Vec => p.1.2 i-velocity p.2 i) :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_fst.snd).sub
      ((PiLp.continuous_apply 2 _ i).comp hu)
  have hF : ContinuousOn F (P ×ˢ univ) :=
    ((hcf.mul (hd.continuousOn.inv₀ hd0)).mul hcn.continuousOn).smul hu.continuousOn
  have hzero : ∀ p ∈ P, ∀ v ∉ K', F (p,v)=0 := by
    intro p hp v hv
    have hsf : s.f (t-‖p.1‖,x+p.1,v)=0 := by
      by_contra hne
      exact hv ⟨(x+p.1,v),hz _ (htime p.1 hp.1) (subset_tsupport _ hne),rfl⟩
    simp only [F,hsf,zero_mul,zero_smul]
  obtain ⟨C,hC,hbound⟩ := uniform_integral_bound_compact hP hK' hF hzero
  refine ⟨C,hC,?_⟩
  intro z hz0 hzR
  have hxy : x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz0)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  let n := coneDirection x (x+z)
  have hn : ‖n‖=1 := coneDirection_norm hxy
  have hp : (z,n) ∈ P := ⟨by simpa only [mem_closedBall_zero_iff] using hzR,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
  have he : (∫ v : Vec, (retardedDensity s.f t x (x+z,v)*retardedG x (x+z,v) i) • velocity v) =
      ‖z‖⁻¹ • ∫ v : Vec, F ((z,n),v) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [retardedDensity,retardedG,eulerianG,coneRadius_add,PiLp.smul_apply,smul_eq_mul,
      mul_inv_rev,PiLp.sub_apply,F,smul_smul]
    congr 1
    ring
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz0.le)]
  calc
    ‖z‖⁻¹*‖∫ v : Vec, F ((z,n),v)‖ ≤ ‖z‖⁻¹*C :=
      mul_le_mul_of_nonneg_left (hbound (z,n) hp) (inv_nonneg.mpr hz0.le)
    _ = C/‖z‖ := by ring
lemma retarded_flux_tip {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    Tendsto (fun ε : ℝ => ∫ n : Sphere, ε^2*dot n.1
      (∫ v : Vec, (retardedDensity s.f t x (x+ε • n.1,v)*
        retardedG x (x+ε • n.1,v) i) • velocity v) ∂sphereMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hbound⟩ := retarded_flux_norm_bound hf hc (show 0≤t/2 by linarith)
    (show t/2<t by linarith) x i
  apply spherical_flux_tendsto_zero (C:=C) (R:=t/2)
    (F:=fun z => ∫ v : Vec, (retardedDensity s.f t x (x+z,v)*retardedG x (x+z,v) i) • velocity v)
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
lemma retarded_weighted_integral_bound {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {s : Solution} (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec)
    {A : (Vec × Vec) × Vec → W}
    (hA : ContinuousOn A ((closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, ‖z‖≤R → ∀ n : Vec, ‖n‖=1 →
      ‖∫ v : Vec, s.f (t-‖z‖,x+z,v) • A ((z,n),v)‖≤C := by
  have ht : 0≤t := le_trans hR hRt.le
  obtain ⟨K,hK,hz⟩ := hc t ht
  let P : Set (Vec × Vec) := closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1
  have hP : IsCompact P := (isCompact_closedBall (0:Vec) R).prod (isCompact_sphere (0:Vec) 1)
  have harg : Continuous (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1,p.2)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk
      ((continuous_const.add continuous_fst.fst).prodMk continuous_snd)
  have htime (z : Vec) (hz' : z ∈ closedBall (0:Vec) R) : t-‖z‖ ∈ Icc 0 t := by
    have hn : ‖z‖≤R := by simpa only [mem_closedBall_zero_iff] using hz'
    exact ⟨by linarith,sub_le_self _ (norm_nonneg _)⟩
  have hcf : ContinuousOn (fun p : (Vec × Vec) × Vec => s.f (t-‖p.1.1‖,x+p.1.1,p.2)) (P ×ˢ univ) :=
    hf.continuousOn.comp harg.continuousOn (fun p hp => (htime p.1.1 hp.1.1).1)
  have hzero : ∀ p ∈ P, ∀ v ∉ Prod.snd '' K, s.f (t-‖p.1‖,x+p.1,v) • A (p,v)=0 := by
    intro p hp v hv
    have hsf : s.f (t-‖p.1‖,x+p.1,v)=0 := by
      by_contra hne
      exact hv ⟨(x+p.1,v),hz _ (htime p.1 hp.1) (subset_tsupport _ hne),rfl⟩
    rw [hsf,zero_smul]
  obtain ⟨C,hC,hb⟩ := uniform_integral_bound_compact hP (hK.image continuous_snd) (hcf.smul hA) hzero
  refine ⟨C,hC,?_⟩
  intro z hz n hn
  exact hb (z,n) ⟨by simpa only [mem_closedBall_zero_iff] using hz,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
def normalisedElectricKernel (r : ℝ) (n u b : Vec) : Vec :=
  ((1-dot u u)/(1-dot n u)^3) • (n-u) +
    (r/(1-dot n u)^3) • ((dot n b) • (n-u)-(1-dot n u) • b)
lemma normalisedElectricKernel_eq {r : ℝ} (hr : r≠0) (n u b : Vec) :
    normalisedElectricKernel r n u b=r^2 • physicalElectricKernel r n u b := by
  ext i
  simp only [normalisedElectricKernel,physicalElectricKernel,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
lemma continuousOn_normalisedElectricKernel {H : Type*} [TopologicalSpace H]
    {r : H → ℝ} {n u b : H → Vec} {S : Set H}
    (hr : ContinuousOn r S) (hn : ContinuousOn n S) (hu : ContinuousOn u S)
    (hb : ContinuousOn b S) (hd : ∀ z ∈ S, 1-dot (n z) (u z)≠0) :
    ContinuousOn (fun z => normalisedElectricKernel (r z) (n z) (u z) (b z)) S := by
  have hdot (f g : H → Vec) (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
      ContinuousOn (fun z => dot (f z) (g z)) S :=
    (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (hf.prodMk hg)
  have hD : ContinuousOn (fun z => 1-dot (n z) (u z)) S :=
    continuousOn_const.sub (hdot n u hn hu)
  have hp : ∀ z ∈ S, (1-dot (n z) (u z))^3≠0 := fun z hz => pow_ne_zero 3 (hd z hz)
  exact (((continuousOn_const.sub (hdot u u hu hu)).div (hD.pow 3) hp).smul (hn.sub hu)).add
    ((hr.div (hD.pow 3) hp).smul (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
lemma retarded_electric_kernel_norm_bound {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContinuousOn s.E fieldHalfSpace) (hB : ContinuousOn s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, 0<‖z‖ → ‖z‖≤R →
      ‖∫ v : Vec, (s.f (t-coneRadius x (x+z),x+z,v)*
        (1-dot (coneDirection x (x+z)) (velocity v))) •
        physicalElectricKernel (coneRadius x (x+z)) (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x (x+z),x+z)+
            cross (velocity v) (s.B (t-coneRadius x (x+z),x+z))))‖≤C/‖z‖^2 := by
  let S : Set ((Vec × Vec) × Vec) := (closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ
  let u : (Vec × Vec) × Vec → Vec := fun p => velocity p.2
  let n : (Vec × Vec) × Vec → Vec := fun p => p.1.2
  let b : (Vec × Vec) × Vec → Vec := fun p => fderiv ℝ velocity p.2
    (s.E (t-‖p.1.1‖,x+p.1.1)+cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1)))
  have hu : Continuous u := (contDiff_velocity (k:=1)).continuous.comp continuous_snd
  have hn : Continuous n := continuous_fst.snd
  have harg : Continuous (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk (continuous_const.add continuous_fst.fst)
  have hmap : MapsTo (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) S fieldHalfSpace := by
    intro p hp
    have hnz : ‖p.1.1‖≤R := by simpa only [mem_closedBall_zero_iff] using hp.1.1
    change 0≤t-‖p.1.1‖
    linarith
  have he := hE.comp harg.continuousOn hmap
  have hm := hB.comp harg.continuousOn hmap
  have hcross : ContinuousOn (fun p : (Vec × Vec) × Vec =>
      cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1))) S :=
    (contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hm)
  have hb : ContinuousOn b S :=
    (((contDiff_velocity (k:=1)).continuous_fderiv (by simp)).comp continuous_snd).continuousOn.clm_apply (he.add hcross)
  have hD : Continuous (fun p : (Vec × Vec) × Vec => 1-dot (n p) (u p)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hn.prodMk hu))
  have hD0 (p : (Vec × Vec) × Vec) (hp : p ∈ S) : 1-dot (n p) (u p)≠0 := by
    apply (cone_denom_pos _ _ ?_).ne'
    simpa only [n,mem_sphere,dist_zero_right] using hp.1.2
  have hN := continuousOn_normalisedElectricKernel (S:=S)
    continuous_fst.fst.norm.continuousOn hn.continuousOn hu.continuousOn hb hD0
  obtain ⟨C,hC,hbound⟩ := retarded_weighted_integral_bound hf hc hR hRt x (hD.continuousOn.smul hN)
  refine ⟨C,hC,?_⟩
  intro z hz0 hzR
  have hxy : x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz0)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have hh := hbound z hzR (coneDirection x (x+z)) (coneDirection_norm hxy)
  have heq : (∫ v : Vec, s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDirection x (x+z)) (velocity v)) •
        normalisedElectricKernel ‖z‖ (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))) =
      ‖z‖^2 • ∫ v : Vec, (s.f (t-‖z‖,x+z,v)*(1-dot (coneDirection x (x+z)) (velocity v))) •
        physicalElectricKernel ‖z‖ (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [normalisedElectricKernel_eq hz0.ne']
    simp only [smul_smul]
    congr 1
    ring
  change ‖∫ v : Vec, s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDirection x (x+z)) (velocity v)) •
        normalisedElectricKernel ‖z‖ (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))‖≤C at hh
  rw [heq,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  simp only [coneRadius_add]
  apply (le_div_iff₀ (sq_pos_of_pos hz0)).mpr
  simpa only [mul_comm] using hh
def retardedElectricDensity (s : Solution) (t : ℝ) (x y : Vec) : Vec :=
  ∫ v : Vec, (s.f (t-coneRadius x y,y,v)*(1-dot (coneDirection x y) (velocity v))) •
    physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
      (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))
def retardedElectricFlux (s : Solution) (t : ℝ) (x : Vec) (i : Fin 3) (y : Vec) : Vec :=
  ∫ v : Vec, (retardedDensity s.f t x (y,v)*retardedG x (y,v) i) • velocity v
lemma field_contDiffAt_positive {k : ℕ∞ω} {F : Field}
    (hF : ContDiffOn ℝ k F fieldHalfSpace) {t : ℝ} (ht : 0<t) (x : Vec) :
    ContDiffAt ℝ k F (t,x) := by
  have hn : fieldHalfSpace ∈ 𝓝 (t,x) :=
    mem_of_superset ((isOpen_lt continuous_const
      (continuous_fst : Continuous (Prod.fst : ℝ × Vec → ℝ))).mem_nhds ht)
      (fun p hp => show 0≤p.1 from hp.le)
  exact (hF _ ht.le).contDiffAt hn
lemma contDiffAt_physicalElectricKernel {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ∞ω} {r : H → ℝ} {n u b : H → Vec} {z : H}
    (hr : ContDiffAt ℝ k r z) (hn : ContDiffAt ℝ k n z) (hu : ContDiffAt ℝ k u z)
    (hb : ContDiffAt ℝ k b z) (hr0 : r z≠0) (hd0 : 1-dot (n z) (u z)≠0) :
    ContDiffAt ℝ k (fun p => physicalElectricKernel (r p) (n p) (u p) (b p)) z := by
  have hdot (f g : H → Vec) (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
      ContDiffAt ℝ k (fun p => dot (f p) (g p)) z :=
    contDiff_dot_pair.contDiffAt.comp z (hf.prodMk hg)
  have hD : ContDiffAt ℝ k (fun p => 1-dot (n p) (u p)) z :=
    contDiffAt_const.sub (hdot n u hn hu)
  exact (((contDiffAt_const.sub (hdot u u hu hu)).div ((hr.pow 2).mul (hD.pow 3))
      (mul_ne_zero (pow_ne_zero 2 hr0) (pow_ne_zero 3 hd0))).smul (hn.sub hu)).add
    (((hr.mul (hD.pow 3)).inv (mul_ne_zero hr0 (pow_ne_zero 3 hd0))).smul
      (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
lemma contDiffAt_retardedElectricIntegrand {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace) (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace)
    {t : ℝ} {x y v : Vec} (hxy : x≠y) (ht : 0<t-coneRadius x y) :
    ContDiffAt ℝ 1 (fun z : Phase =>
      (s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (coneDirection x z.1) (velocity z.2))) •
        physicalElectricKernel (coneRadius x z.1) (coneDirection x z.1) (velocity z.2)
          (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+
            cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))))) (y,v) := by
  have hr : ContDiffAt ℝ 1 (fun z : Phase => coneRadius x z.1) (y,v) :=
    (contDiffAt_coneRadius (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn : ContDiffAt ℝ 1 (fun z : Phase => coneDirection x z.1) (y,v) :=
    (contDiffAt_coneDirection (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu : ContDiffAt ℝ 1 (fun z : Phase => velocity z.2) (y,v) :=
    contDiff_velocity.contDiffAt.comp (y,v) contDiffAt_snd
  have harg : ContDiffAt ℝ 1 (fun z : Phase => (t-coneRadius x z.1,z.1)) (y,v) :=
    (contDiffAt_const.sub hr).prodMk contDiffAt_fst
  have he := (field_contDiffAt_positive hE ht y).comp (y,v) harg
  have hm := (field_contDiffAt_positive hB ht y).comp (y,v) harg
  have hcross : ContDiffAt ℝ 1 (fun z : Phase =>
      cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))) (y,v) :=
    contDiff_cross.contDiffAt.comp (y,v) (hu.prodMk hm)
  have hdf : ContDiff ℝ 1 (fderiv ℝ velocity) :=
    (contDiff_velocity (k:=2)).fderiv_right (by norm_num)
  have hb : ContDiffAt ℝ 1 (fun z : Phase => fderiv ℝ velocity z.2
      (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))) (y,v) :=
    (hdf.contDiffAt.comp (y,v) contDiffAt_snd).clm_apply (he.add hcross)
  have hd0 : 1-dot (coneDirection x y) (velocity v)≠0 :=
    (cone_denom_pos v _ (coneDirection_norm hxy)).ne'
  have hk := contDiffAt_physicalElectricKernel hr hn hu hb
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) hd0
  exact ((contDiffAt_retardedDensity (particle_contDiffAt_positive hf ht y v) hxy).mul
    (contDiffAt_const.sub (contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk hu)))).smul hk
lemma contDiffOn_retardedElectricDensity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace) (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t : ℝ} (ht : 0≤t) (x : Vec) :
    ContDiffOn ℝ 1 (retardedElectricDensity s t x) (retardedSpaceDomain t x) := by
  obtain ⟨K,hK,_,hz⟩ := retarded_local_data hf hc ht x
  unfold retardedElectricDensity
  apply contDiffOn_integral_uniform_support (n:=1)
    (F:=fun z : Phase => (s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (coneDirection x z.1) (velocity z.2))) •
      physicalElectricKernel (coneRadius x z.1) (coneDirection x z.1) (velocity z.2)
        (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))))
    (isOpen_retardedSpaceDomain t x) hK
  · intro z hz
    exact (contDiffAt_retardedElectricIntegrand hf hE hB hz.1.1 hz.1.2).contDiffWithinAt
  · intro y hy v hv
    change (retardedDensity s.f t x (y,v)*_) • _=0
    rw [hz y hy v hv,zero_mul,zero_smul]
lemma integrableOn_ball_of_punctured_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Vec → W} {R C α : ℝ} (hα : α<3)
    (hF : ContinuousOn F (ball (0:Vec) R \ {0}))
    (hb : ∀ z : Vec, 0<‖z‖ → ‖z‖<R → ‖F z‖≤C*‖z‖^(-α)) :
    IntegrableOn F (ball (0:Vec) R) := by
  have hae : (ball (0:Vec) R \ ({0} : Set Vec) : Set Vec) =ᵐ[volume] (ball (0:Vec) R : Set Vec) := by
    filter_upwards [volume.ae_ne (0:Vec)] with z hz
    change (z ∈ ball (0:Vec) R ∧ z ∉ ({0}:Set Vec)) = (z ∈ ball (0:Vec) R)
    simp [hz]
  have hmeas : AEStronglyMeasurable F (volume.restrict (ball (0:Vec) R)) := by
    rw [← Measure.restrict_congr_set hae]
    exact hF.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))
  apply ((integrableOn_norm_rpow_neg hα).const_mul C).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
  exact hb z (norm_pos_iff.mpr hz0) (by simpa only [mem_ball_zero_iff] using hz)
lemma integrableOn_retardedElectricDensity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace) (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec) :
    IntegrableOn (fun z => retardedElectricDensity s t x (x+z)) (ball (0:Vec) R) := by
  have ht : 0≤t := le_trans hR hRt.le
  have hcont := (contDiffOn_retardedElectricDensity hf hE hB hc ht x).continuousOn
  have hm : MapsTo (fun z : Vec => x+z) (ball (0:Vec) R \ {0}) (retardedSpaceDomain t x) := by
    intro z hz
    have hn : ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero : z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [coneRadius_add]
      linarith
  have hcont' := hcont.comp (continuous_const.add continuous_id).continuousOn hm
  obtain ⟨C,_,hbound⟩ := retarded_electric_kernel_norm_bound hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply integrableOn_ball_of_punctured_bound (C:=C) (α:=2) (by norm_num) hcont'
  intro z hz hzR
  have hh := hbound z hz hzR.le
  change ‖retardedElectricDensity s t x (x+z)‖≤C*‖z‖^(-(2:ℝ))
  rw [Real.rpow_neg (norm_nonneg z),Real.rpow_two]
  exact hh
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
lemma RegularParticle.time_moment_derivative {f : Particle} (hf : RegularParticle f)
    {w : Vec → ℝ} (hw : ContDiff ℝ 1 w) {t : ℝ} (ht : 0<t) (x : Vec) :
    dirD (fun p : ℝ × Vec => ∫ v : Vec, w v*f (p.1,p.2,v)) (1,0) (t,x) =
      ∫ v : Vec, w v*fderiv ℝ f (t,x,v) (1,0,0) := by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩ := hf.local_data ht x
  change fderiv ℝ (fun p => ∫ v : Vec, w v*particleBySpacetime f (p,v)) (t,x) (1,0)=_
  rw [fderiv_weighted_integral_uniform_support_apply hU hK hp hF hw hzero]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [fderiv_particleBySpacetime (particle_differentiableAt_positive (s:=⟨f,0,0⟩) hf.1 ht x v)]
lemma RegularParticle.time_moment_integrable {f : Particle} (hf : RegularParticle f)
    {w : Vec → ℝ} (hw : Continuous w) {t : ℝ} (ht : 0<t) (x : Vec) :
    Integrable (fun v : Vec => w v*fderiv ℝ f (t,x,v) (1,0,0)) := by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩ := hf.local_data ht x
  have hi := integrable_param_fderiv_apply_weight hU hK hp hF hw hzero (((1:ℝ),(0:Vec)),(0:Vec))
  simpa only [fderiv_particleBySpacetime (particle_differentiableAt_positive (s:=⟨f,0,0⟩) hf.1 ht x _)] using hi
lemma RegularParticle.scalar_moment_integrable {f : Particle} (hf : RegularParticle f)
    {w : Vec → ℝ} (hw : Continuous w) {t : ℝ} (ht : 0≤t) (x : Vec) :
    Integrable (fun v : Vec => w v*f (t,x,v)) := by
  simpa only [smul_eq_mul,mul_comm] using hf.moment_integrable hw ht x
lemma current_eq_integral_component {f : Particle} (hf : RegularParticle f)
    {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    current (fun z => f (t,z)) x i = ∫ v : Vec, velocity v i*f (t,x,v) := by
  have hi := hf.moment_integrable (contDiff_velocity (k:=1)).continuous ht x
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hi
  simpa only [current,PiLp.proj_apply,PiLp.smul_apply,smul_eq_mul,mul_comm] using he.symm
lemma dirD_rho {f : Particle} (hf : RegularParticle f) {t : ℝ} (ht : 0<t) (x : Vec) :
    dirD (fun p : ℝ × Vec => rho (fun z => f (p.1,z)) p.2) (1,0) (t,x) =
      ∫ v : Vec, fderiv ℝ f (t,x,v) (1,0,0) := by
  simpa only [one_mul,rho] using hf.time_moment_derivative (contDiff_const (c:=(1:ℝ))) ht x
lemma dirD_current_component {f : Particle} (hf : RegularParticle f)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    dirD (fun p : ℝ × Vec => current (fun z => f (p.1,z)) p.2 i) (1,0) (t,x) =
      ∫ v : Vec, velocity v i*fderiv ℝ f (t,x,v) (1,0,0) := by
  have he : (fun p : ℝ × Vec => current (fun z => f (p.1,z)) p.2 i) =ᶠ[𝓝 (t,x)]
      (fun p : ℝ × Vec => ∫ v : Vec, velocity v i*f (p.1,p.2,v)) := by
    filter_upwards [((isOpen_lt continuous_const (continuous_fst : Continuous (Prod.fst : ℝ × Vec → ℝ))).mem_nhds ht)] with p hp
    exact current_eq_integral_component hf hp.le p.2 i
  unfold dirD
  rw [he.fderiv_eq]
  exact hf.time_moment_derivative ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_velocity) ht x
def shiftedRho (s : Solution) (a : ℝ) : ℝ × Vec → ℝ :=
  positiveTimeShift a (fun p : ℝ × Vec => rho (fun z => s.f (p.1,z)) p.2)
def shiftedCurrent (s : Solution) (a : ℝ) : Field :=
  positiveTimeShift a (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2)
def electricMomentDensity (ρ : ℝ × Vec → ℝ) (j : Field)
    (t : ℝ) (x : Vec) (i : Fin 3) (z : Vec) : ℝ :=
  -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
    dirD (fun p => j p i) (1,0) (t-‖z‖,x+z)/‖z‖
lemma integrableOn_electricMomentDensity {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    IntegrableOn (electricMomentDensity ρ j t x i) (ball (0:Vec) t) := by
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  exact ((integrableOn_ball_direction_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i).neg.sub
    (integrableOn_ball_direction_div_norm_pow ((contDiff_dirD hρ _).continuous.comp harg) 1 (by norm_num) t i)).sub
    (integrable_conePotential (contDiff_dirD (contDiff_component hj i) (1,0)).continuous ht x)
lemma retardedElectricDensity_component {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    retardedElectricDensity s t x y i =
    ∫ v : Vec, s.f (t-coneRadius x y,y,v)*(1-dot (coneDirection x y) (velocity v))*
      physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y)))) i := by
  have hr : RegularParticle s.f := ⟨hf,hc⟩
  obtain ⟨hreg,hcomp⟩ := hr.slice ht y
  have hd : Continuous (fun v => 1-dot (coneDirection x y) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
      (continuous_const.prodMk (contDiff_velocity (k:=1)).continuous))
  have hk := continuous_physicalElectricKernel_velocity
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDirection_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hi : Integrable (fun v : Vec => (s.f (t-coneRadius x y,y,v)*(1-dot (coneDirection x y) (velocity v))) •
      physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) :=
    ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hi
  simpa only [retardedElectricDensity,PiLp.proj_apply,PiLp.smul_apply,smul_eq_mul] using he.symm
lemma coneDirection_add (x z : Vec) : coneDirection x (x+z)=-(‖z‖⁻¹ • z) := by
  unfold coneDirection
  rw [coneRadius_add,show x-(x+z) = -z by abel,smul_neg]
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
variable [FiniteDimensional ℝ E]
end WithinFlow
lemma cross_smul_right (a b : Vec) (c : ℝ) : cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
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
end SlabUniqueness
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
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
open Set MeasureTheory Filter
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
lemma cross_apply_cyclic (n v : Vec) (i : Fin 3) :
    cross n v i=n (curlA i)*v (curlB i)-n (curlB i)*v (curlA i) := by
  fin_cases i <;> simp [cross,curlA,curlB]
def crossCLM (n : Vec) : Vec →L[ℝ] Vec :=
  LinearMap.mkContinuous
    { toFun := cross n
      map_add' := by intro a b; ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul' := by intro a b; exact cross_smul_right n b a }
    ‖n‖ (fun v => norm_cross_le n v)
lemma crossCLM_apply (n v : Vec) : crossCLM n v=cross n v := rfl
lemma integral_cross_left {F : Vec → Vec} (hF : Integrable F) (n : Vec) :
    (∫ v : Vec, cross n (F v))=cross n (∫ v : Vec, F v) :=
  (crossCLM n).integral_comp_comm hF
def retardedMagneticDensity (s : Solution) (t : ℝ) (x y : Vec) : Vec :=
  cross (coneDirection x y) (retardedElectricDensity s t x y)
def retardedMagneticFlux (s : Solution) (t : ℝ) (x : Vec) (i : Fin 3) (y : Vec) : Vec :=
  ∫ v : Vec, (retardedDensity s.f t x (y,v)*retardedH x (y,v) i) • velocity v
lemma integrable_retardedElectricDensity_integrand {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) :
    Integrable (fun v : Vec =>
      (s.f (t-coneRadius x y,y,v)*(1-dot (coneDirection x y) (velocity v))) •
        physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) := by
  obtain ⟨hreg,hcomp⟩ := (show RegularParticle s.f from ⟨hf,hc⟩).slice ht y
  have hd : Continuous (fun v => 1-dot (coneDirection x y) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
      (continuous_const.prodMk (contDiff_velocity (k:=1)).continuous))
  have hk := continuous_physicalElectricKernel_velocity
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDirection_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  exact ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
lemma retardedMagneticDensity_component {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    retardedMagneticDensity s t x y i =
    ∫ v : Vec, s.f (t-coneRadius x y,y,v)*(1-dot (coneDirection x y) (velocity v))*
      cross (coneDirection x y) (physicalElectricKernel (coneRadius x y) (coneDirection x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) i := by
  have hi := integrable_retardedElectricDensity_integrand hf hc hxy ht
  have hcross := (crossCLM (coneDirection x y)).integrable_comp hi
  unfold retardedMagneticDensity retardedElectricDensity
  rw [← integral_cross_left hi]
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hcross
  simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smul_eq_mul] using he.symm
lemma integrable_retarded_flux_integrand {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    Integrable (fun v : Vec => (retardedDensity s.f t x (y,v)*retardedG x (y,v) i) • velocity v) := by
  obtain ⟨hreg,hcomp⟩ := (show RegularParticle s.f from ⟨hf,hc⟩).slice ht y
  have hG : Continuous (fun v : Vec => retardedG x (y,v) i) :=
    (PiLp.continuous_apply 2 _ i).comp (contDiff_retardedG_velocity (k:=1) hxy).continuous
  exact ((hreg.continuous.mul hG).smul (contDiff_velocity (k:=1)).continuous).integrable_of_hasCompactSupport
    (hcomp.mul_right.smul_right)
lemma retardedMagneticFlux_components {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    retardedMagneticFlux s t x i y =
      coneDirection x y (curlA i) • retardedElectricFlux s t x (curlB i) y -
      coneDirection x y (curlB i) • retardedElectricFlux s t x (curlA i) y := by
  have hA : Integrable (fun v : Vec => coneDirection x y (curlA i) •
      ((retardedDensity s.f t x (y,v)*retardedG x (y,v) (curlB i)) • velocity v)) :=
    (integrable_retarded_flux_integrand hf hc hxy ht (curlB i)).fun_smul (coneDirection x y (curlA i))
  have hB : Integrable (fun v : Vec => coneDirection x y (curlB i) •
      ((retardedDensity s.f t x (y,v)*retardedG x (y,v) (curlA i)) • velocity v)) :=
    (integrable_retarded_flux_integrand hf hc hxy ht (curlA i)).fun_smul (coneDirection x y (curlB i))
  unfold retardedMagneticFlux retardedElectricFlux
  rw [← integral_smul,← integral_smul,← integral_sub hA hB]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [retardedH,cross_apply_cyclic]
  simp only [smul_smul,← sub_smul]
  congr 1
  ring
lemma contDiffOn_retardedMagnetic_flux {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    ContDiffOn ℝ 1 (retardedMagneticFlux s t x i) (retardedSpaceDomain t x) := by
  obtain ⟨K,hK,hF,hz⟩ := retarded_local_data hf hc ht x
  have hG : ContDiffOn ℝ 1 (fun z => retardedH x z i) (retardedSpaceDomain t x ×ˢ univ) := by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retardedH hz.1.1)).contDiffWithinAt
  apply contDiffOn_integral_uniform_support (isOpen_retardedSpaceDomain t x) hK
    ((hF.mul hG).smul (contDiff_velocity.comp contDiff_snd).contDiffOn)
  intro y hy v hv
  change (retardedDensity s.f t x (y,v)*retardedH x (y,v) i) • velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma retarded_magnetic_flux_norm_bound {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, 0<‖z‖ → ‖z‖≤R →
      ‖retardedMagneticFlux s t x i (x+z)‖≤C/‖z‖ := by
  obtain ⟨CA,hCA,hA⟩ := retarded_flux_norm_bound hf hc hR hRt x (curlA i)
  obtain ⟨CB,hCB,hB⟩ := retarded_flux_norm_bound hf hc hR hRt x (curlB i)
  refine ⟨CA+CB,add_nonneg hCA hCB,?_⟩
  intro z hz hzR
  have hxy : x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht : 0≤t-coneRadius x (x+z) := by rw [coneRadius_add]; linarith
  have hn (j : Fin 3) : ‖coneDirection x (x+z) j‖≤1 :=
    (PiLp.norm_apply_le _ j).trans_eq (coneDirection_norm hxy)
  rw [retardedMagneticFlux_components hf hc hxy ht i]
  calc
    _ ≤ ‖coneDirection x (x+z) (curlA i) • retardedElectricFlux s t x (curlB i) (x+z)‖ +
        ‖coneDirection x (x+z) (curlB i) • retardedElectricFlux s t x (curlA i) (x+z)‖ := norm_sub_le _ _
    _ ≤ CB/‖z‖+CA/‖z‖ := by
      apply add_le_add
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans (hB z hz hzR)
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans (hA z hz hzR)
    _ = (CA+CB)/‖z‖ := by ring
lemma retarded_magnetic_flux_tip {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    Tendsto (fun ε : ℝ => ∫ n : Sphere, ε^2*dot n.1
      (retardedMagneticFlux s t x i (x+ε • n.1)) ∂sphereMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hbound⟩ := retarded_magnetic_flux_norm_bound hf hc (show 0≤t/2 by linarith)
    (show t/2<t by linarith) x i
  apply spherical_flux_tendsto_zero (C:=C) (R:=t/2)
    (F:=fun z => retardedMagneticFlux s t x i (x+z)) (show 0<t/2 by linarith)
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
lemma contDiffOn_retardedMagneticDensity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace) (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t : ℝ} (ht : 0≤t) (x : Vec) :
    ContDiffOn ℝ 1 (retardedMagneticDensity s t x) (retardedSpaceDomain t x) := by
  intro y hy
  have hn : ContDiffAt ℝ 1 (coneDirection x) y := contDiffAt_coneDirection hy.1
  exact (contDiff_cross.contDiffAt.comp y (hn.prodMk
    ((contDiffOn_retardedElectricDensity hf hE hB hc ht x).contDiffAt
      ((isOpen_retardedSpaceDomain t x).mem_nhds hy)))).contDiffWithinAt
lemma integrableOn_retardedMagneticDensity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace) (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec) :
    IntegrableOn (fun z => retardedMagneticDensity s t x (x+z)) (ball (0:Vec) R) := by
  have ht : 0≤t := le_trans hR hRt.le
  have hm : MapsTo (fun z : Vec => x+z) (ball (0:Vec) R \ {0}) (retardedSpaceDomain t x) := by
    intro z hz
    have hn : ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero : z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [coneRadius_add]
      linarith
  have hcont := (contDiffOn_retardedMagneticDensity hf hE hB hc ht x).continuousOn.comp
    (continuous_const.add continuous_id).continuousOn hm
  obtain ⟨C,_,hbound⟩ := retarded_electric_kernel_norm_bound hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply integrableOn_ball_of_punctured_bound (α:=2) (C:=C) (by norm_num) hcont
  intro z hz hzR
  have hxy : x≠x+z := (hm ⟨by simpa only [mem_ball_zero_iff] using hzR,by simpa only [mem_singleton_iff] using norm_pos_iff.mp hz⟩).1
  calc
    ‖retardedMagneticDensity s t x (x+z)‖ ≤ ‖coneDirection x (x+z)‖*‖retardedElectricDensity s t x (x+z)‖ := norm_cross_le _ _
    _ = ‖retardedElectricDensity s t x (x+z)‖ := by rw [coneDirection_norm hxy,one_mul]
    _ ≤ C/‖z‖^2 := hbound z hz hzR.le
    _ = C*‖z‖^(-(2:ℝ)) := by rw [Real.rpow_neg (norm_nonneg z),Real.rpow_two]; rfl
def magneticMomentDensity (j : Field) (t : ℝ) (x : Vec) (i : Fin 3) (z : Vec) : ℝ :=
  z (curlA i)/‖z‖^2*dirD (fun p => j p (curlB i)) (1,0) (t-‖z‖,x+z) +
    z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
    (z (curlB i)/‖z‖^2*dirD (fun p => j p (curlA i)) (1,0) (t-‖z‖,x+z) +
    z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))
lemma integrableOn_magneticMomentDensity {j : Field} (hj : ContDiff ℝ ∞ j)
    (t : ℝ) (x : Vec) (i : Fin 3) :
    IntegrableOn (magneticMomentDensity j t x i) (ball (0:Vec) t) := by
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have hi (a b : Fin 3) : IntegrableOn (fun z : Vec =>
      z a/‖z‖^2*dirD (fun p => j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (integrableOn_ball_direction_div_norm_pow
      ((contDiff_dirD (contDiff_component hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (integrableOn_ball_direction_div_norm_pow
        ((contDiff_component hj b).continuous.comp harg) 2 (by norm_num) t a)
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
lemma retarded_weighted_integral_bound_le {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {s : Solution} (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec)
    {A : (Vec × Vec) × Vec → W}
    (hA : ContinuousOn A ((closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, ‖z‖≤R → ∀ n : Vec, ‖n‖=1 →
      ‖∫ v : Vec, s.f (t-‖z‖,x+z,v) • A ((z,n),v)‖≤C := by
  have ht : 0≤t := le_trans hR hRt
  obtain ⟨K,hK,hz⟩ := hc t ht
  let P : Set (Vec × Vec) := closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1
  have hP : IsCompact P := (isCompact_closedBall (0:Vec) R).prod (isCompact_sphere (0:Vec) 1)
  have harg : Continuous (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1,p.2)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk
      ((continuous_const.add continuous_fst.fst).prodMk continuous_snd)
  have htime (z : Vec) (hz' : z ∈ closedBall (0:Vec) R) : t-‖z‖ ∈ Icc 0 t := by
    have hn : ‖z‖≤R := by simpa only [mem_closedBall_zero_iff] using hz'
    exact ⟨by linarith,sub_le_self _ (norm_nonneg _)⟩
  have hcf : ContinuousOn (fun p : (Vec × Vec) × Vec => s.f (t-‖p.1.1‖,x+p.1.1,p.2)) (P ×ˢ univ) :=
    hf.continuousOn.comp harg.continuousOn (fun p hp => (htime p.1.1 hp.1.1).1)
  have hzero : ∀ p ∈ P, ∀ v ∉ Prod.snd '' K, s.f (t-‖p.1‖,x+p.1,v) • A (p,v)=0 := by
    intro p hp v hv
    have hsf : s.f (t-‖p.1‖,x+p.1,v)=0 := by
      by_contra hne
      exact hv ⟨(x+p.1,v),hz _ (htime p.1 hp.1) (subset_tsupport _ hne),rfl⟩
    rw [hsf,zero_smul]
  obtain ⟨C,hC,hb⟩ := uniform_integral_bound_compact hP (hK.image continuous_snd) (hcf.smul hA) hzero
  refine ⟨C,hC,?_⟩
  intro z hz n hn
  exact hb (z,n) ⟨by simpa only [mem_closedBall_zero_iff] using hz,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
lemma retarded_electric_kernel_norm_bound_le {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContinuousOn s.E fieldHalfSpace) (hB : ContinuousOn s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, 0<‖z‖ → ‖z‖≤R →
      ‖∫ v : Vec, (s.f (t-coneRadius x (x+z),x+z,v)*
        (1-dot (coneDirection x (x+z)) (velocity v))) •
        physicalElectricKernel (coneRadius x (x+z)) (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x (x+z),x+z)+
            cross (velocity v) (s.B (t-coneRadius x (x+z),x+z))))‖≤C/‖z‖^2 := by
  let S : Set ((Vec × Vec) × Vec) := (closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ
  let u : (Vec × Vec) × Vec → Vec := fun p => velocity p.2
  let n : (Vec × Vec) × Vec → Vec := fun p => p.1.2
  let b : (Vec × Vec) × Vec → Vec := fun p => fderiv ℝ velocity p.2
    (s.E (t-‖p.1.1‖,x+p.1.1)+cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1)))
  have hu : Continuous u := (contDiff_velocity (k:=1)).continuous.comp continuous_snd
  have hn : Continuous n := continuous_fst.snd
  have harg : Continuous (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk (continuous_const.add continuous_fst.fst)
  have hmap : MapsTo (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) S fieldHalfSpace := by
    intro p hp
    have hnz : ‖p.1.1‖≤R := by simpa only [mem_closedBall_zero_iff] using hp.1.1
    change 0≤t-‖p.1.1‖
    linarith
  have he := hE.comp harg.continuousOn hmap
  have hm := hB.comp harg.continuousOn hmap
  have hcross : ContinuousOn (fun p : (Vec × Vec) × Vec =>
      cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1))) S :=
    (contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hm)
  have hb : ContinuousOn b S :=
    (((contDiff_velocity (k:=1)).continuous_fderiv (by simp)).comp continuous_snd).continuousOn.clm_apply (he.add hcross)
  have hD : Continuous (fun p : (Vec × Vec) × Vec => 1-dot (n p) (u p)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hn.prodMk hu))
  have hD0 (p : (Vec × Vec) × Vec) (hp : p ∈ S) : 1-dot (n p) (u p)≠0 := by
    apply (cone_denom_pos _ _ ?_).ne'
    simpa only [n,mem_sphere,dist_zero_right] using hp.1.2
  have hN := continuousOn_normalisedElectricKernel (S:=S)
    continuous_fst.fst.norm.continuousOn hn.continuousOn hu.continuousOn hb hD0
  obtain ⟨C,hC,hbound⟩ := retarded_weighted_integral_bound_le hf hc hR hRt x (hD.continuousOn.smul hN)
  refine ⟨C,hC,?_⟩
  intro z hz0 hzR
  have hxy : x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz0)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have hh := hbound z hzR (coneDirection x (x+z)) (coneDirection_norm hxy)
  have heq : (∫ v : Vec, s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDirection x (x+z)) (velocity v)) •
        normalisedElectricKernel ‖z‖ (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))) =
      ‖z‖^2 • ∫ v : Vec, (s.f (t-‖z‖,x+z,v)*(1-dot (coneDirection x (x+z)) (velocity v))) •
        physicalElectricKernel ‖z‖ (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [normalisedElectricKernel_eq hz0.ne']
    simp only [smul_smul]
    congr 1
    ring
  change ‖∫ v : Vec, s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDirection x (x+z)) (velocity v)) •
        normalisedElectricKernel ‖z‖ (coneDirection x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))‖≤C at hh
  rw [heq,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  simp only [coneRadius_add]
  apply (le_div_iff₀ (sq_pos_of_pos hz0)).mpr
  simpa only [mul_comm] using hh
lemma integrableOn_retardedElectricDensity_le {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace) (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec) :
    IntegrableOn (fun z => retardedElectricDensity s t x (x+z)) (ball (0:Vec) R) := by
  have ht : 0≤t := le_trans hR hRt
  have hcont := (contDiffOn_retardedElectricDensity hf hE hB hc ht x).continuousOn
  have hm : MapsTo (fun z : Vec => x+z) (ball (0:Vec) R \ {0}) (retardedSpaceDomain t x) := by
    intro z hz
    have hn : ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero : z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [coneRadius_add]
      linarith
  have hcont' := hcont.comp (continuous_const.add continuous_id).continuousOn hm
  obtain ⟨C,_,hbound⟩ := retarded_electric_kernel_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply integrableOn_ball_of_punctured_bound (C:=C) (α:=2) (by norm_num) hcont'
  intro z hz hzR
  have hh := hbound z hz hzR.le
  change ‖retardedElectricDensity s t x (x+z)‖≤C*‖z‖^(-(2:ℝ))
  rw [Real.rpow_neg (norm_nonneg z),Real.rpow_two]
  exact hh
lemma integrableOn_retardedMagneticDensity_le {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace) (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace)
    (hc : CompactOnFiniteHorizons s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec) :
    IntegrableOn (fun z => retardedMagneticDensity s t x (x+z)) (ball (0:Vec) R) := by
  have ht : 0≤t := le_trans hR hRt
  have hm : MapsTo (fun z : Vec => x+z) (ball (0:Vec) R \ {0}) (retardedSpaceDomain t x) := by
    intro z hz
    have hn : ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero : z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [coneRadius_add]
      linarith
  have hcont := (contDiffOn_retardedMagneticDensity hf hE hB hc ht x).continuousOn.comp
    (continuous_const.add continuous_id).continuousOn hm
  obtain ⟨C,_,hbound⟩ := retarded_electric_kernel_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply integrableOn_ball_of_punctured_bound (α:=2) (C:=C) (by norm_num) hcont
  intro z hz hzR
  have hxy : x≠x+z := (hm ⟨by simpa only [mem_ball_zero_iff] using hzR,by simpa only [mem_singleton_iff] using norm_pos_iff.mp hz⟩).1
  calc
    ‖retardedMagneticDensity s t x (x+z)‖ ≤ ‖coneDirection x (x+z)‖*‖retardedElectricDensity s t x (x+z)‖ := norm_cross_le _ _
    _ = ‖retardedElectricDensity s t x (x+z)‖ := by rw [coneDirection_norm hxy,one_mul]
    _ ≤ C/‖z‖^2 := hbound z hz hzR.le
    _ = C*‖z‖^(-(2:ℝ)) := by rw [Real.rpow_neg (norm_nonneg z),Real.rpow_two]; rfl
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
lemma continuousOn_integral_sphere {H W : Type*} [TopologicalSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set H} {F : H × Vec → W}
    (hF : ContinuousOn F (S ×ˢ sphere (0:Vec) 1)) :
    ContinuousOn (fun p => ∫ n : Sphere, F (p,n.1) ∂sphereMeasure) S := by
  have hc : ContinuousOn (fun p : H × Sphere => F (p.1,p.2.1)) (S ×ˢ univ) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,p.2.2⟩)
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc
  intro p n _ hn
  exact (hn (mem_univ n)).elim
lemma integral_ball_radius_tendsto {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Vec → W} {t : ℝ} (ht : 0<t) (hF : IntegrableOn F (ball (0:Vec) t)) :
    Tendsto (fun a : ℝ => ∫ z in ball (0:Vec) (t-a), F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t, F z)) := by
  have hh : Tendsto (fun a : ℝ => ∫ z in ball (0:Vec) t,
      (ball (0:Vec) (t-a)).indicator F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t, F z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
    · exact Eventually.of_forall (fun a => hF.aestronglyMeasurable.indicator measurableSet_ball)
    · exact Eventually.of_forall (fun a => ae_of_all _ (fun z => norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hn : ‖z‖<t := by simpa only [mem_ball_zero_iff] using hz
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (show 0<t-‖z‖ by linarith)] with a ha
      symm
      apply indicator_of_mem
      simpa only [mem_ball_zero_iff] using (show ‖z‖<t-a by linarith [ha.2])
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  rw [setIntegral_indicator measurableSet_ball,inter_eq_right.mpr (ball_subset_ball (by linarith [ha.1]))]
lemma freeWave_sphere {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (r : ℝ) (x : Vec) :
    freeWave g h (r,x) = (4*Real.pi)⁻¹ *
      ((∫ n : Sphere, g (x+r • n.1) ∂sphereMeasure) +
        r*(∫ n : Sphere, fderiv ℝ g (x+r • n.1) n.1 ∂sphereMeasure)) +
      (4*Real.pi)⁻¹ * (r*∫ n : Sphere, h (x+r • n.1) ∂sphereMeasure) := by
  rw [freeWave,← deriv_slice_eq_dirD ((contDiff_waveK hg).differentiable (by simp))]
  have hd := ((hasDerivAt_id r).mul (sphereSum_radial_deriv (hg.of_le (by simp)) x r)).const_mul ((4*Real.pi)⁻¹)
  change HasDerivAt (fun t => waveK g (t,x)) _ r at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,waveK,sphereSum]
lemma contDiff_slab_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × Vec → W} {k : ℕ∞ω} {T a : ℝ}
    (hF : ContDiffOn ℝ k F (Icc 0 T ×ˢ (univ : Set Vec))) (ha : a ∈ Icc 0 T) :
    ContDiff ℝ k (fun y => F (a,y)) := by
  apply contDiffOn_univ.mp
  exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨ha,mem_univ y⟩)
lemma spatialPartial_spaceDerivative {F : Field} {T a : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc 0 T ×ˢ (univ : Set Vec))) (ha : a ∈ Icc 0 T)
    (y : Vec) (i j : Fin 3) :
    spatialPartial (fun z => F (a,z) i) y j = spaceDerivative F (a,y) (basis j) i := by
  have h := hasFDerivAt_time_slice hF ha y
  have hi := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp y h
  change HasFDerivAt (fun z => F (a,z) i) _ y at hi
  rw [spatialPartial,hi.fderiv,spaceDerivative,h.fderiv]
  rfl
lemma continuousOn_slab_curl {F : Field} {T : ℝ} (hT : 0<T)
    (hF : ContDiffOn ℝ 2 F (Icc 0 T ×ˢ (univ : Set Vec))) :
    ContinuousOn (fun p : ℝ × Vec => curl (fun y => F (p.1,y)) p.2)
      (Icc 0 T ×ˢ (univ : Set Vec)) := by
  have hc := (contDiffOn_spaceDerivative hT hF).continuousOn
  have hh (i j : Fin 3) : ContinuousOn
      (fun p : ℝ × Vec => spatialPartial (fun y => F (p.1,y) i) p.2 j)
      (Icc 0 T ×ˢ (univ : Set Vec)) := by
    have ht := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp_continuousOn
      (hc.clm_apply (continuousOn_const (c:=basis j)))
    apply ht.congr
    intro p hp
    exact spatialPartial_spaceDerivative (hF.of_le (by decide)) hp.1 p.2 i j
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> exact (hh _ _).sub (hh _ _)
lemma continuousOn_freeWave_slab {F : Field} {H : ℝ × Vec → ℝ} {T : ℝ} (hT : 0<T)
    (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set Vec)))
    (hH : ContinuousOn H (Icc 0 T ×ˢ (univ : Set Vec))) (x : Vec) (i : Fin 3) :
    ContinuousOn (fun a : ℝ => freeWave (fun y => F (a,y) i) (fun y => H (a,y)) (T-a,x))
      (Icc 0 T) := by
  let S : Set (ℝ × Vec) := Icc 0 T ×ˢ sphere (0:Vec) 1
  let A : ℝ × Vec → ℝ × Vec := fun p => (p.1,x+(T-p.1) • p.2)
  have hA : Continuous A := continuous_fst.prodMk
    (continuous_const.add ((continuous_const.sub continuous_fst).smul continuous_snd))
  have hmap : MapsTo A S (Icc 0 T ×ˢ (univ : Set Vec)) := fun p hp => ⟨hp.1,mem_univ _⟩
  have hval : ContinuousOn (fun p : ℝ × Vec => F (p.1,x+(T-p.1) • p.2) i) S :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp_continuousOn
      (hF.continuousOn.comp hA.continuousOn hmap)
  have hder : ContinuousOn (fun p : ℝ × Vec => spaceDerivative F (p.1,x+(T-p.1) • p.2) p.2 i) S :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp_continuousOn
      (((contDiffOn_spaceDerivative hT (hF.of_le (by decide))).continuousOn.comp hA.continuousOn hmap).clm_apply
        continuous_snd.continuousOn)
  have hH' := hH.comp hA.continuousOn hmap
  have hv := continuousOn_integral_sphere hval
  have hd := continuousOn_integral_sphere hder
  have hh := continuousOn_integral_sphere hH'
  have he := (hv.add (((continuousOn_const (c:=T)).sub continuousOn_id).mul hd)).const_mul ((4*Real.pi)⁻¹)
  have he' := he.add ((((continuousOn_const (c:=T)).sub continuousOn_id).mul hh).const_mul ((4*Real.pi)⁻¹))
  apply he'.congr
  intro a ha
  have hf := contDiff_component (contDiff_slab_slice hF ha) i
  dsimp only [A,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq,Function.comp_apply]
  rw [freeWave_sphere hf]
  congr 2
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with n
  have h := hasFDerivAt_time_slice (hF.of_le (by decide)) ha (x+(T-a) • n.1)
  have hi := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp _ h
  change HasFDerivAt (fun y => F (a,y) i) _ (x+(T-a) • n.1) at hi
  rw [hi.fderiv,spaceDerivative,h.fderiv]
  rfl
lemma coneBoundary_radius {T a : ℝ} (hT : 0<T) (ha : a ∈ Icc 0 (T/2)) {n : Vec}
    (hn : n ∈ sphere (0:Vec) 1) (x : Vec) : coneRadius x (x+(T-a) • n)=T-a := by
  rw [coneRadius_add,norm_smul,Real.norm_of_nonneg (by linarith [ha.2]),
    show ‖n‖=1 by simpa only [mem_sphere,dist_zero_right] using hn,mul_one]
lemma coneBoundary_ne {T a : ℝ} (hT : 0<T) (ha : a ∈ Icc 0 (T/2)) {n : Vec}
    (hn : n ∈ sphere (0:Vec) 1) (x : Vec) : x≠x+(T-a) • n := by
  intro he
  have hh := coneBoundary_radius hT ha hn x
  rw [← he,coneRadius,sub_self,norm_zero] at hh
  linarith [ha.2]
lemma continuousOn_weighted_cone_boundary {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {s : Solution} (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {T : ℝ} (hT : 0<T) (x : Vec) {w : Phase → W}
    (hw : ∀ z : Phase, x≠z.1 → ContinuousAt w z) :
    ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, s.f (p.1,x+(T-p.1) • p.2,v) •
      w (x+(T-p.1) • p.2,v)) (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  obtain ⟨K,hK,hz⟩ := hc T hT.le
  let S : Set (ℝ × Vec) := Icc 0 (T/2) ×ˢ sphere (0:Vec) 1
  have harg : Continuous (fun p : (ℝ × Vec) × Vec => (p.1.1,x+(T-p.1.1) • p.1.2,p.2)) :=
    continuous_fst.fst.prodMk ((continuous_const.add
      ((continuous_const.sub continuous_fst.fst).smul continuous_fst.snd)).prodMk continuous_snd)
  have hcf := hf.continuousOn.comp harg.continuousOn (show MapsTo _ (S ×ˢ univ) particleHalfSpace from
    fun p hp => hp.1.1.1)
  have hwc : ContinuousOn (fun p : (ℝ × Vec) × Vec => w (x+(T-p.1.1) • p.1.2,p.2)) (S ×ˢ univ) := by
    intro p hp
    exact ((hw _ (coneBoundary_ne hT hp.1.1 hp.1.2 x)).comp
      (harg.snd.continuousAt)).continuousWithinAt
  apply continuousOn_integral_uniform_support (hK.image continuous_snd) (hcf.smul hwc)
  intro p hp v hv
  have ht : p.1 ∈ Icc 0 T := ⟨hp.1.1,by linarith [hp.1.2]⟩
  have hfz : s.f (p.1,x+(T-p.1) • p.2,v)=0 := by
    by_contra hne
    exact hv ⟨(x+(T-p.1) • p.2,v),hz _ ht (subset_tsupport _ hne),rfl⟩
  change s.f (p.1,x+(T-p.1) • p.2,v) • w (x+(T-p.1) • p.2,v)=0
  rw [hfz,zero_smul]
lemma continuousOn_electric_flux_boundary {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {T : ℝ} (hT : 0<T) (x : Vec) (i : Fin 3) :
    ContinuousOn (fun p : ℝ × Vec => retardedElectricFlux s T x i (x+(T-p.1) • p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  have hw (z : Phase) (hz : x≠z.1) : ContinuousAt (fun z : Phase => retardedG x z i • velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retardedG (k:=1) hz).continuousAt).smul
      ((contDiff_velocity (k:=1)).continuous.comp continuous_snd).continuousAt
  apply (continuousOn_weighted_cone_boundary hf hc hT x hw).congr
  intro p hp
  unfold retardedElectricFlux retardedDensity
  dsimp only
  rw [coneBoundary_radius hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]
lemma continuousOn_magnetic_flux_boundary {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hc : CompactOnFiniteHorizons s)
    {T : ℝ} (hT : 0<T) (x : Vec) (i : Fin 3) :
    ContinuousOn (fun p : ℝ × Vec => retardedMagneticFlux s T x i (x+(T-p.1) • p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  have hw (z : Phase) (hz : x≠z.1) : ContinuousAt (fun z : Phase => retardedH x z i • velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retardedH (k:=1) hz).continuousAt).smul
      ((contDiff_velocity (k:=1)).continuous.comp continuous_snd).continuousAt
  apply (continuousOn_weighted_cone_boundary hf hc hT x hw).congr
  intro p hp
  unfold retardedMagneticFlux retardedDensity
  dsimp only
  rw [coneBoundary_radius hT hp.1 hp.2 x,sub_sub_cancel]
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
lemma tendsto_right_of_continuousOn_Icc {W : Type*} [TopologicalSpace W]
    {F : ℝ → W} {R : ℝ} (hR : 0<R) (hF : ContinuousOn F (Icc 0 R)) :
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) := by
  apply (hF 0 ⟨le_rfl,hR.le⟩).mono_left
  apply le_inf nhdsWithin_le_nhds
  apply Filter.le_principal_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  exact ⟨ha.1.le,ha.2.le⟩
lemma RegularParticle.rho_continuous_slab {f : Particle} (hf : RegularParticle f)
    {T : ℝ} (hT : 0≤T) : ContinuousOn (fun p : ℝ × Vec => rho (fun z => f (p.1,z)) p.2)
      (Icc 0 T ×ˢ (univ : Set Vec)) := by
  have h := hf.moment_continuous_slab (w:=fun _ => (1:ℝ)) continuous_const hT
  change ContinuousOn (fun p : ℝ × Vec => ∫ v, f (p.1,p.2,v) • (1:ℝ)) _ at h
  simpa only [rho,smul_eq_mul,mul_one] using h
lemma RegularParticle.current_continuous_slab {f : Particle} (hf : RegularParticle f)
    {T : ℝ} (hT : 0≤T) : ContinuousOn (fun p : ℝ × Vec => current (fun z => f (p.1,z)) p.2)
      (Icc 0 T ×ˢ (univ : Set Vec)) :=
  hf.moment_continuous_slab (contDiff_velocity (k:=1)).continuous hT
lemma continuousOn_cone_boundary_comp {W : Type*} [TopologicalSpace W] {H : ℝ × Vec → W}
    {T : ℝ} (hT : 0<T) (hH : ContinuousOn H (Icc 0 T ×ˢ (univ : Set Vec))) (x : Vec) :
    ContinuousOn (fun p : ℝ × Vec => H (p.1,x+(T-p.1) • p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  apply hH.comp (continuous_fst.prodMk
    (continuous_const.add ((continuous_const.sub continuous_fst).smul continuous_snd))).continuousOn
  intro p hp
  exact ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,mem_univ _⟩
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
lemma cross_sub_right (a b c : Vec) : cross a (b-c) = cross a b-cross a c := by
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
lemma cross_add_right (a b c : Vec) : cross a (b+c)=cross a b+cross a c :=
  (crossCLM a).map_add b c
def datumBoundarySolution (d : Datum) : Solution :=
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
open scoped Topology ContDiff ENNReal
open scoped Topology ContDiff
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
def upperTimeCut (τ H t : ℝ) : ℝ := positiveTimeCut (2*(H-τ)) (H-t)
lemma contDiff_upperTimeCut (τ H : ℝ) : ContDiff ℝ ∞ (upperTimeCut τ H) :=
  (contDiff_positiveTimeCut _).comp (contDiff_const.sub contDiff_id)
lemma upperTimeCut_one {τ H t : ℝ} (hτ : τ < H) (ht : t ≤ τ) :
    upperTimeCut τ H t = 1 := by
  apply positiveTimeCut_one (by linarith)
  linarith
lemma upperTimeCut_zero {τ H t : ℝ} (hτ : τ < H) (ht : (τ+H)/2 ≤ t) :
    upperTimeCut τ H t = 0 := by
  apply positiveTimeCut_zero (by linarith)
  linarith
section Generic
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
def upperTimeExtend (τ H : ℝ) (F : ℝ × X → W) (p : ℝ × X) : W :=
  upperTimeCut τ H p.1 • F p
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma upperTimeExtend_eq {τ H t : ℝ} (hτ : τ < H) (ht : t ≤ τ)
    (F : ℝ × X → W) (x : X) : upperTimeExtend τ H F (t,x)=F (t,x) := by
  simp only [upperTimeExtend,upperTimeCut_one hτ ht,one_smul]
omit [NormedSpace ℝ X] in
lemma upperTimeExtend_eventually_zero {τ H : ℝ} (hτ : τ < H)
    (F : ℝ × X → W) {p : ℝ × X} (hp : (τ+H)/2 < p.1) :
    upperTimeExtend τ H F =ᶠ[𝓝 p] (fun _ => 0) := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
  simp only [upperTimeExtend,upperTimeCut_zero hτ hq.le,zero_smul]
lemma contDiffOn_upperTimeExtend {τ H : ℝ} (hτ : τ < H) {F : ℝ × X → W}
    (hF : ContDiffOn ℝ ∞ F {p | p.1 ∈ Icc 0 H}) :
    ContDiffOn ℝ ∞ (upperTimeExtend τ H F) {p | 0 ≤ p.1} := by
  intro p hp
  by_cases hpt : p.1 < H
  · have hlocal : {q : ℝ × X | q.1 ∈ Icc 0 H} ∈ 𝓝[{q | 0 ≤ q.1}] p := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hpt),
        self_mem_nhdsWithin] with q hq hq0
      exact ⟨hq0,hq.le⟩
    exact (((contDiff_upperTimeCut τ H).comp contDiff_fst).contDiffAt.contDiffWithinAt).smul
      ((hF p ⟨hp,hpt.le⟩).mono_of_mem_nhdsWithin hlocal)
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (upperTimeExtend_eventually_zero hτ F (show (τ+H)/2 < p.1 by linarith))).contDiffWithinAt
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma derivWithin_upperTimeExtend {τ H t : ℝ} (hτ : τ < H) (ht : t < τ)
    (F : ℝ × X → W) (x : X) (S : Set ℝ) :
    derivWithin (fun r => upperTimeExtend τ H F (r,x)) S t =
      derivWithin (fun r => F (r,x)) S t := by
  have he : (fun r => upperTimeExtend τ H F (r,x)) =ᶠ[𝓝 t] (fun r => F (r,x)) := by
    filter_upwards [Iio_mem_nhds ht] with r hr
    exact upperTimeExtend_eq hτ hr.le F x
  exact he.filter_mono nhdsWithin_le_nhds |>.derivWithin_eq (upperTimeExtend_eq hτ ht.le F x)
end Generic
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
lemma integral_ball_polar_flip {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Vec→W} {R : ℝ} (hg : IntegrableOn g (ball (0:Vec) R)) :
    (∫z in ball (0:Vec) R,g z)=
      ∫n : Sphere,∫r in Ioo (0:ℝ) R,r^2 • g (-(r • n.1)) ∂volume ∂sphereMeasure := by
  classical
  let H := (ball (0:Vec) R).indicator g
  have hi : Integrable H := (integrable_indicator_iff measurableSet_ball).mpr hg
  rw [←integral_indicator measurableSet_ball]
  change (∫z,H z)=_
  rw [←integral_neg_eq_self H volume,integral_polar hi.comp_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun n=>by
    dsimp only
    have he : ∀r∈Ioi (0:ℝ),r^2 • H (-(r • n.1))=
        (Iio R).indicator (fun r=>r^2 • g (-(r • n.1))) r := by
      intro r hr
      have hnorm : ‖-(r • n.1)‖=r := by
        rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_norm,mul_one]
      by_cases h : r<R
      · rw [show H (-(r • n.1))=g (-(r • n.1)) from indicator_of_mem
          (show -(r • n.1)∈ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          indicator_of_mem (show r∈Iio R from h)]
      · rw [show H (-(r • n.1))=0 from indicator_of_notMem
          (show -(r • n.1)∉ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          smul_zero,indicator_of_notMem (show r∉Iio R from h)]
    rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio]
    rfl)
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
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
variable {U V W Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma norm_iteratedFDeriv_precomp_contraction (f : V → W) (hf : ContDiff ℝ ∞ f)
    (L : U →L[ℝ] V) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : U) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  exact ((iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le _).trans (by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hL) (norm_nonneg _)).trans_eq (mul_one _))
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
variable {A E W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma contDiff_iteratedFDeriv_slice {F : A × E → W} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : A × E => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp hF
  | succ n ih =>
    let G : A × E → (E [×n]→L[ℝ] W) := fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2
    change ContDiff ℝ ∞ G at ih
    have he (p : A × E) : fderiv ℝ (fun x => G (p.1,x)) p.2 =
        (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ A E) := by
      have hin : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ A E) p.2 := by
        convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    change ContDiff ℝ ∞ (fun p : A × E =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) W).symm (fderiv ℝ (fun x => G (p.1,x)) p.2))
    simp_rw [he]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) W).symm.contDiff.comp
      ((ih.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const)
end SpatialDerivatives
section CompactFamily
variable {α : Type v} {E : Type u} [TopologicalSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
def SmoothCompactFamily (F : α → E → W) : Prop :=
  (∀ a, ContDiff ℝ ∞ (F a)) ∧ ∀ n : ℕ,
    Continuous (fun p : E × α => iteratedFDeriv ℝ n (F p.2) p.1)
lemma SmoothCompactFamily.ofJoint {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A × E → W} (hG : ContDiff ℝ ∞ G) {ι : α → A} (hι : Continuous ι) :
    SmoothCompactFamily (fun a x => G (ι a,x)) := by
  refine ⟨fun a => hG.comp (contDiff_const.prodMk contDiff_id),fun n => ?_⟩
  exact (contDiff_iteratedFDeriv_slice hG n).continuous.comp
    ((hι.comp continuous_snd).prodMk continuous_fst)
lemma SmoothCompactFamily.continuous {F : α → E → W} (hF : SmoothCompactFamily F) :
    Continuous (fun p : E × α => F p.2 p.1) := by
  have h := (continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h
lemma SmoothCompactFamily.derivFamily {F : α → E → W} (hF : SmoothCompactFamily F) :
    SmoothCompactFamily (fun a => fderiv ℝ (F a)) := by
  refine ⟨fun a => (hF.1 a).fderiv_right (m:=∞) (by simp),fun n => ?_⟩
  have he (p : E × α) : iteratedFDeriv ℝ n (fderiv ℝ (F p.2)) p.1 =
      continuousMultilinearCurryRightEquiv' ℝ n E W (iteratedFDeriv ℝ (n+1) (F p.2) p.1) := by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E W).continuous.comp (hF.2 (n+1))
variable [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
  [ProperSpace E] [CompleteSpace W]
omit [CompleteSpace W] in
lemma hasFDerivAt_integral_smoothFamily (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → E → W} (hF : SmoothCompactFamily F) (x : E) :
    HasFDerivAt (fun y => ∫ a, F a y ∂μ) (∫ a, fderiv ℝ (F a) x ∂μ) x := by
  have hD := hF.derivFamily.continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall x 1) (bound:=fun _ => C) (F':=fun y a => fderiv ℝ (F a) y)
    (closedBall_mem_nhds x (by norm_num))
  · exact Eventually.of_forall (fun y => (hF.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun a y hy => hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun a y _ => ((hF.1 a).differentiable (by simp) y).hasFDerivAt)
lemma contDiff_integral_smoothFamily_nat (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : α → E → W}, SmoothCompactFamily F → ContDiff ℝ n (fun x => ∫ a, F a x ∂μ) := by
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
    rw [show (↑(n+1) : ℕ∞ω) = ↑n+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_integral_smoothFamily μ hF x).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (fun x => ∫ a, F a x ∂μ) = (fun x => ∫ a, fderiv ℝ (F a) x ∂μ) := by
      funext x
      exact (hasFDerivAt_integral_smoothFamily μ hF x).fderiv
    rw [he]
    exact ih hF.derivFamily
lemma contDiff_integral_smoothFamily (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → E → W} (hF : SmoothCompactFamily F) : ContDiff ℝ ∞ (fun x => ∫ a, F a x ∂μ) := by
  rw [contDiff_infty]
  exact fun n => contDiff_integral_smoothFamily_nat μ n hF
lemma norm_iteratedFDeriv_integral_le (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : α → E → W}, SmoothCompactFamily F → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => ∫ a, F a y ∂μ) x‖ ≤
        ∫ a, ‖iteratedFDeriv ℝ n (F a) x‖ ∂μ := by
  induction n with
  | zero =>
    intro W _ _ _ F hF x
    simpa only [norm_iteratedFDeriv_zero] using norm_integral_le_integral_norm (fun a => F a x)
  | succ n ih =>
    intro W _ _ _ F hF x
    rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (fun y => ∫ a, F a y ∂μ) = (fun y => ∫ a, fderiv ℝ (F a) y ∂μ) := by
      funext y
      exact (hasFDerivAt_integral_smoothFamily μ hF y).fderiv
    rw [he]
    simpa only [norm_iteratedFDeriv_fderiv] using ih hF.derivFamily x
end CompactFamily
variable {E W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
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
lemma datum_velocity_support {f : Phase → ℝ} (hc : HasCompactSupport f) :
    ∃ K : Set Vec, IsCompact K ∧ ∀ y v, v∉K → f (y,v)=0 := by
  refine ⟨Prod.snd '' tsupport f,hc.image continuous_snd,?_⟩
  intro y v hv
  by_contra h
  exact hv ⟨(y,v),subset_tsupport _ h,rfl⟩
def datumElectricFluxKernel (i : Fin 3) (p : Vec × Vec) : Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*(p.1 i-velocity p.2 i)) • velocity p.2
def datumMagneticFluxKernel (i : Fin 3) (p : Vec × Vec) : Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*cross p.1 (p.1-velocity p.2) i) • velocity p.2
lemma continuousOn_datumElectricFluxKernel (i : Fin 3) :
    ContinuousOn (datumElectricFluxKernel i) (sphere (0:Vec) 1 ×ˢ univ) := by
  have hu : Continuous (fun p : Vec × Vec => velocity p.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd
  have hd : Continuous (fun p : Vec × Vec => 1-dot p.1 (velocity p.2)) := continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi : ContinuousOn (fun p : Vec × Vec => (1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ) := hd.continuousOn.inv₀ (by
    intro p hp
    exact (cone_denom_pos p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  exact (hdi.mul (((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp continuous_fst).sub
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp hu)).continuousOn).smul hu.continuousOn
lemma continuousOn_datumMagneticFluxKernel (i : Fin 3) :
    ContinuousOn (datumMagneticFluxKernel i) (sphere (0:Vec) 1 ×ˢ univ) := by
  have hu : Continuous (fun p : Vec × Vec => velocity p.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd
  have hd : Continuous (fun p : Vec × Vec => 1-dot p.1 (velocity p.2)) := continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi : ContinuousOn (fun p : Vec × Vec => (1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ) := hd.continuousOn.inv₀ (by
    intro p hp
    exact (cone_denom_pos p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  have hc := (contDiff_cross (k:=1)).continuous.comp
    (continuous_fst.prodMk (continuous_fst.sub hu))
  exact (hdi.mul ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp hc).continuousOn).smul hu.continuousOn
lemma datumElectricFlux_eq (d : Datum) (t : ℝ) (x y : Vec) (i : Fin 3) :
    retardedElectricFlux (datumBoundarySolution d) t x i y =
      (coneRadius x y)⁻¹ • ∫ v : Vec, d.f₀ (y,v) • datumElectricFluxKernel i (coneDirection x y,v) := by
  unfold retardedElectricFlux
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [retardedDensity,datumBoundarySolution,retardedG,eulerianG,
    PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,datumElectricFluxKernel,mul_inv_rev,smul_smul]
  congr 1
  ring
lemma datumMagneticFlux_eq (d : Datum) (t : ℝ) (x y : Vec) (i : Fin 3) :
    retardedMagneticFlux (datumBoundarySolution d) t x i y =
      (coneRadius x y)⁻¹ • ∫ v : Vec, d.f₀ (y,v) • datumMagneticFluxKernel i (coneDirection x y,v) := by
  unfold retardedMagneticFlux
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [retardedDensity,datumBoundarySolution,retardedH,retardedG,eulerianG,
    cross_smul_right,PiLp.smul_apply,smul_eq_mul,datumMagneticFluxKernel,mul_inv_rev,smul_smul]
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
lemma norm_coordinate_le (v : Vec) (i : Fin 3) : |v i|≤‖v‖ := by
  exact (PiLp.norm_apply_le v i)
lemma norm_le_three_of_coordinate_bound {v : Vec} {C : ℝ} (hC : 0≤C)
    (h : ∀ i : Fin 3, |v i|≤C) : ‖v‖≤3*C := by
  have hsq (i : Fin 3) : (v i)^2≤C^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using h i)
  have hnorm := dot_self v
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hnorm
  change v 0*v 0+(v 1*v 1+v 2*v 2)=‖v‖^2 at hnorm
  nlinarith [hsq 0,hsq 1,hsq 2,norm_nonneg v]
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
lemma compact_parameter_lipschitz
    {U W Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set U} {S : Set W} {g : U × W → Z}
    (hK : IsCompact K) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hg : ∀ q∈K ×ˢ S, ContDiffAt ℝ 1 g q) :
    ∃ C : ℝ, 0≤C ∧ ∀ p∈K, ∀ x∈S, ∀ y∈S, ‖g (p,y)-g (p,x)‖≤C*‖y-x‖ := by
  have hd : ContinuousOn (fderiv ℝ g) (K ×ˢ S) :=
    fun q hq => ((hg q hq).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨D,hD⟩ := ((hK.prod hS).image_of_continuousOn hd).isBounded.exists_norm_le
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro p hp x hx y hy
  apply hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hg (p,z) ⟨hp,hz⟩).differentiableAt (by norm_num)).comp z
      ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)).differentiableAt) _ hx hy
  intro z hz
  have hf := ((hg (p,z) ⟨hp,hz⟩).differentiableAt (by norm_num)).hasFDerivAt.comp z
    ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id z))
  rw [hf.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _)
  intro v
  change ‖fderiv ℝ g (p,z) (0,v)‖≤ max D 0*‖v‖
  have hh := (fderiv ℝ g (p,z)).le_opNorm (0,v)
  simp only [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg v)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((hD _ ⟨(p,z),⟨hp,hz⟩,rfl⟩).trans (le_max_left _ _)) (norm_nonneg v))
lemma contDiffAt_normalisedElectricKernel {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ∞ω}
    {r : H → ℝ} {n u b : H → Vec} {z : H}
    (hr : ContDiffAt ℝ k r z) (hn : ContDiffAt ℝ k n z) (hu : ContDiffAt ℝ k u z)
    (hb : ContDiffAt ℝ k b z) (hd : 1-dot (n z) (u z)≠0) :
    ContDiffAt ℝ k (fun p => normalisedElectricKernel (r p) (n p) (u p) (b p)) z := by
  have hdot (f g : H → Vec) (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
      ContDiffAt ℝ k (fun p => dot (f p) (g p)) z :=
    contDiff_dot_pair.contDiffAt.comp z (hf.prodMk hg)
  have hD : ContDiffAt ℝ k (fun p => 1-dot (n p) (u p)) z :=
    contDiffAt_const.sub (hdot n u hn hu)
  exact (((contDiffAt_const.sub (hdot u u hu hu)).div (hD.pow 3) (pow_ne_zero 3 hd)).smul
      (hn.sub hu)).add ((hr.div (hD.pow 3) (pow_ne_zero 3 hd)).smul
      (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
def normalisedPhysicalIntegrand (p : (ℝ × Vec × Vec) × (ℝ × Vec × Vec)) : Vec :=
  (p.2.1*(1-dot p.1.2.1 (velocity p.1.2.2))) •
    normalisedElectricKernel p.1.1 p.1.2.1 (velocity p.1.2.2)
      (fderiv ℝ velocity p.1.2.2 (p.2.2.1+cross (velocity p.1.2.2) p.2.2.2))
lemma normalisedPhysicalIntegrand_smoothAt {p : (ℝ × Vec × Vec) × (ℝ × Vec × Vec)}
    (hd : 1-dot p.1.2.1 (velocity p.1.2.2)≠0) :
    ContDiffAt ℝ ∞ normalisedPhysicalIntegrand p := by
  let v : ((ℝ × Vec × Vec) × (ℝ × Vec × Vec)) → Vec := fun p => p.1.2.2
  have hv : ContDiff ℝ ∞ v := contDiff_fst.snd.snd
  have hu : ContDiff ℝ ∞ (fun p => velocity (v p)) := contDiff_velocity.comp hv
  have hb : ContDiff ℝ ∞ (fun p => fderiv ℝ velocity (v p)
      (p.2.2.1+cross (velocity (v p)) p.2.2.2)) :=
    (((contDiff_velocity (k:=∞)).fderiv_right (by simp)).comp hv).clm_apply
      (contDiff_snd.snd.fst.add (contDiff_cross.comp (hu.prodMk contDiff_snd.snd.snd)))
  have hD : ContDiff ℝ ∞ (fun p => 1-dot p.1.2.1 (velocity (v p))) :=
    contDiff_const.sub (contDiff_dot_pair.comp (contDiff_fst.snd.fst.prodMk hu))
  exact (contDiffAt_snd.fst.mul hD.contDiffAt).smul
    (contDiffAt_normalisedElectricKernel contDiffAt_fst.fst contDiffAt_fst.snd.fst
      hu.contDiffAt hb.contDiffAt hd)
lemma normalisedPhysicalIntegrand_eq {r : ℝ} (hr : r≠0) (n v : Vec) (a : ℝ) (E B : Vec) :
    normalisedPhysicalIntegrand ((r,n,v),(a,E,B)) = r^2 •
      ((a*(1-dot n (velocity v))) • physicalElectricKernel r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  simp only [normalisedPhysicalIntegrand,normalisedElectricKernel_eq hr]
  exact smul_comm _ _ _
lemma integrable_physical_integrand {f : Vec → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) {r : ℝ} (hr : r≠0) {n : Vec} (hn : ‖n‖=1) (E B : Vec) :
    Integrable (fun v : Vec => (f v*(1-dot n (velocity v))) •
      physicalElectricKernel r n (velocity v) (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  have hd : Continuous (fun v => 1-dot n (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
      (continuous_const.prodMk (contDiff_velocity (k:=1)).continuous))
  exact ((hf.mul hd).smul (continuous_physicalElectricKernel_velocity hr hn E B)).integrable_of_hasCompactSupport
    (hc.mul_right.smul_right)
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
lemma coordinate_fderiv_apply {F : Vec → Vec} (hF : Differentiable ℝ F)
    (x v : Vec) (i : Fin 3) : fderiv ℝ (fun y => F y i) x v = (fderiv ℝ F x v) i := by
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L v)
    (((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv)
lemma datum_initial_electric_flux_normalised (d : Datum) (i : Fin 3)
    {t : ℝ} (ht : 0<t) (x : Vec) (n : Sphere) :
    t^2*dot n.1 (retardedElectricFlux (datumBoundarySolution d) t x i (x+t • n.1))=
      t*dot n.1 (∫ v, d.f₀ (x+t • n.1,v) • datumElectricFluxKernel i (-n.1,v)) := by
  have hn : ‖t • n.1‖=t := by simp only [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumElectricFlux_eq,coneRadius_add,coneDirection_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
  field_simp
lemma datum_initial_magnetic_flux_normalised (d : Datum) (i : Fin 3)
    {t : ℝ} (ht : 0<t) (x : Vec) (n : Sphere) :
    t^2*dot n.1 (retardedMagneticFlux (datumBoundarySolution d) t x i (x+t • n.1))=
      t*dot n.1 (∫ v, d.f₀ (x+t • n.1,v) • datumMagneticFluxKernel i (-n.1,v)) := by
  have hn : ‖t • n.1‖=t := by simp only [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumMagneticFlux_eq,coneRadius_add,coneDirection_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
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
def SpatialFieldLip (T N : ℝ) (E B : Field) : Prop :=
  ∀ t∈Icc 0 T, ∀ x y : Vec,
    ‖E (t,y)-E (t,x)‖≤N*‖y-x‖ ∧ ‖B (t,y)-B (t,x)‖≤N*‖y-x‖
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
def CurvatureBound {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : U → W) (C : ℝ) : Prop :=
  ∀ x h, ‖f (x+h)+f (x-h)-(2:ℝ) • f x‖≤C*‖h‖^2
lemma taylor_remainder_of_fderiv_lipschitz {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : Differentiable ℝ f) {H : ℝ} (hH : 0≤H)
    (hD : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖≤H*‖y-x‖) (x y : U) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖≤H*‖y-x‖^2 := by
  have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (f:=f) (φ:=fderiv ℝ f x) (C:=H*‖y-x‖) (fun z _ => hf z)
    (fun z hz => (hD x z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_eq_norm] using hz) hH))
    (show x∈closedBall x ‖y-x‖ by simp)
    (show y∈closedBall x ‖y-x‖ by simp only [mem_closedBall,dist_eq_norm,le_refl])
  exact h.trans_eq (by ring)
lemma curvature_of_fderiv_lipschitz {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : Differentiable ℝ f) {H : ℝ} (hH : 0≤H)
    (hD : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖≤H*‖y-x‖) : CurvatureBound f (2*H) := by
  intro x v
  have hp := taylor_remainder_of_fderiv_lipschitz hf hH hD x (x+v)
  have hm := taylor_remainder_of_fderiv_lipschitz hf hH hD x (x-v)
  simp only [add_sub_cancel_left,sub_sub_cancel_left,norm_neg,map_neg] at hp hm
  have he : f (x+v)+f (x-v)-(2:ℝ) • f x =
      (f (x+v)-f x-fderiv ℝ f x v)+(f (x-v)-f x+fderiv ℝ f x v) := by module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add hp (by simpa only [sub_neg_eq_add] using hm))).trans_eq (by ring)
lemma CurvatureBound.mono {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H K : ℝ} (hf : CurvatureBound f H) (h : H≤K) : CurvatureBound f K :=
  fun x v => (hf x v).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
lemma CurvatureBound.prodMk {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : U → V} {g : U → W} {H : ℝ}
    (hf : CurvatureBound f H) (hg : CurvatureBound g H) :
    CurvatureBound (fun x => (f x,g x)) H := by
  intro x v
  exact max_le (hf x v) (hg x v)
lemma CurvatureBound.translate {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hf : CurvatureBound f H) (a : U) :
    CurvatureBound (fun x => f (x+a)) H := by
  intro x v
  convert hf (x+a) v using 1
  congr 2
  abel_nf
lemma CurvatureBound.spatial_slice {f : Phase → ℝ} {H : ℝ}
    (hf : CurvatureBound f H) (v : Vec) : CurvatureBound (fun x => f (x,v)) H := by
  intro x h
  simpa only [Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero,Prod.norm_mk,norm_zero,
    max_eq_left (norm_nonneg _)] using hf (x,v) (h,0)
lemma CurvatureBound.integral {α U W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → U → W} {H : ℝ}
    (hint : ∀ x, Integrable (fun a => f a x) μ)
    (hf : ∀ᵐ a ∂μ, CurvatureBound (f a) H) :
    CurvatureBound (fun x => ∫ a, f a x ∂μ) (H*μ.real univ) := by
  intro x v
  have hadd : Integrable (fun a => f a (x+v)+f a (x-v)) μ := (hint (x+v)).add (hint (x-v))
  have hsmul : Integrable (fun a => (2:ℝ) • f a x) μ := (hint x).smul (2:ℝ)
  rw [← integral_add (hint (x+v)) (hint (x-v)),← integral_smul,← integral_sub hadd hsmul]
  exact (norm_integral_le_of_norm_le_const (hf.mono fun a ha => ha x v)).trans_eq (by ring)
lemma curvature_of_second_derivative_bound {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : ContDiff ℝ ∞ f) {H : ℝ} (hH : 0≤H)
    (hb : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖≤H) : CurvatureBound f (2*H) := by
  apply curvature_of_fderiv_lipschitz (hf.differentiable (by simp)) hH
  intro x y
  apply (convex_univ : Convex ℝ (univ : Set U)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hf.fderiv_right (by decide : (1:ℕ∞ω)+1≤∞)).differentiable (by norm_num) z) _ (mem_univ _) (mem_univ _)
  intro z _
  simpa only [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] using hb z
end
section
open Set Filter MeasureTheory
open scoped Topology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
lemma CurvatureBound.fderiv_lipschitz {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) :
    ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖≤6*H*‖y-x‖ := by
  have htaylor (basePoint increment : U) :
      ‖f (basePoint+increment)-f basePoint-fderiv ℝ f basePoint increment‖≤H*‖increment‖^2 := by
    let dyadicSequence : ℕ → W := fun index =>
      (2:ℝ)^index • (f (basePoint+(1/2:ℝ)^index • increment)-f basePoint)
    have hderivative : HasDerivAt (fun time : ℝ => f (basePoint+time • increment))
        (fderiv ℝ f basePoint increment) 0 := by
      have hcomposition := (hf (basePoint+(0:ℝ) • increment)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
        ((hasDerivAt_const (0:ℝ) basePoint).add ((hasDerivAt_id (0:ℝ)).smul_const increment))
      simpa only [zero_smul,add_zero,one_smul,zero_add,Function.comp_def,Pi.add_apply,id_eq] using hcomposition
    have hpowers : Tendsto (fun index : ℕ => (1/2:ℝ)^index) atTop (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall (fun index => by simp only [mem_Ioi]; positivity)⟩
    have hlimit : Tendsto dyadicSequence atTop (𝓝 (fderiv ℝ f basePoint increment)) := by
      simpa [Function.comp_def,dyadicSequence,← inv_pow] using hderivative.tendsto_slope_zero_right.comp hpowers
    have hstep (index : ℕ) : dist (dyadicSequence index) (dyadicSequence (index+1))≤
        (H*‖increment‖^2/2)*(1/2:ℝ)^index := by
      let scale : ℝ := (1/2:ℝ)^index
      have hscale : 0 ≤ scale := by dsimp [scale]; positivity
      have hpower : 0≤(2:ℝ)^index := by positivity
      have hinverse : (2:ℝ)^index*scale=1 := by dsimp [scale]; rw [← mul_pow]; norm_num
      have hcenter := hc (basePoint+(scale/2) • increment) ((scale/2) • increment)
      rw [show (basePoint+(scale/2) • increment)+(scale/2) • increment=basePoint+scale • increment by module,
        show (basePoint+(scale/2) • increment)-(scale/2) • increment=basePoint by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ scale/2)] at hcenter
      have hdifference : dyadicSequence index-dyadicSequence (index+1)=
          (2:ℝ)^index • (f (basePoint+scale • increment)+f basePoint-
            (2:ℝ) • f (basePoint+(scale/2) • increment)) := by
        dsimp only [dyadicSequence]
        rw [pow_succ,pow_succ]
        change (2:ℝ)^index • (f (basePoint+scale • increment)-f basePoint)-
          ((2:ℝ)^index*2) • (f (basePoint+(scale*(1/2)) • increment)-f basePoint)=_
        rw [show scale*(1/2)=scale/2 by ring]
        module
      rw [dist_eq_norm,hdifference,norm_smul,Real.norm_eq_abs,abs_of_nonneg hpower]
      apply (mul_le_mul_of_nonneg_left hcenter hpower).trans
      have hequality : (2:ℝ)^index*(H*(scale/2*‖increment‖)^2)=(H*‖increment‖^2/4)*scale := by
        calc
          _ = (H*‖increment‖^2/4)*((2:ℝ)^index*scale)*scale := by ring
          _ = _ := by rw [hinverse]; ring
      rw [hequality]
      change (H*‖increment‖^2/4)*scale≤(H*‖increment‖^2/2)*scale
      gcongr
      nlinarith [mul_nonneg hH (sq_nonneg ‖increment‖)]
    have hgeometric := dist_le_of_le_geometric_of_tendsto₀
      (r:=(1/2:ℝ)) (C:=H*‖increment‖^2/2) (by norm_num) hstep hlimit
    simpa only [dyadicSequence,pow_zero,one_smul,dist_eq_norm,
      show (H*‖increment‖^2/2)/(1-(1/2:ℝ))=H*‖increment‖^2 by ring] using hgeometric
  intro x y
  by_cases he : y=x
  · subst y; simp
  have hr : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let r := ‖y-x‖
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let w := r • v
  have hw : ‖w‖=r := by dsimp [w]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
  have h1 := htaylor x (y+w-x)
  have h2 := htaylor x (y-x)
  have h3 := htaylor y w
  rw [show x+(y+w-x)=y+w by abel] at h1
  rw [show x+(y-x)=y by abel] at h2
  let R1 := f (y+w)-f x-fderiv ℝ f x (y+w-x)
  let R2 := f y-f x-fderiv ℝ f x (y-x)
  let R3 := f (y+w)-f y-fderiv ℝ f y w
  have hid : (fderiv ℝ f y-fderiv ℝ f x) w=R1-R2-R3 := by
    dsimp [R1,R2,R3]
    simp only [sub_apply,map_sub,map_add]
    abel
  have hnorm : ‖y+w-x‖≤2*r := by
    rw [show y+w-x=(y-x)+w by abel]
    exact (norm_add_le _ _).trans (by rw [hw]; change r+r≤2*r; linarith)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*r)).mpr hnorm
  have hb : ‖(fderiv ℝ f y-fderiv ℝ f x) w‖≤6*H*r^2 := by
    rw [hid]
    have h := (norm_sub_le (R1-R2) R3).trans (add_le_add (norm_sub_le R1 R2) (le_refl ‖R3‖))
    rw [hw] at h3
    have hp := mul_le_mul_of_nonneg_left hsq hH
    nlinarith [h,h1,h2,h3,hp]
  rw [show (fderiv ℝ f y-fderiv ℝ f x) w=r • ((fderiv ℝ f y-fderiv ℝ f x) v) by
    exact map_smul _ _ _,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hb
  change ‖(fderiv ℝ f y-fderiv ℝ f x) v‖≤6*H*r
  nlinarith
lemma CurvatureBound.second_derivative_bound {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) (x : U) : ‖iteratedFDeriv ℝ 2 f x‖≤6*H := by
  have hL : LipschitzWith ⟨6*H,by positivity⟩ (fderiv ℝ f) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    change dist (fderiv ℝ f y) (fderiv ℝ f z)≤(6*H)*dist y z
    simpa only [dist_eq_norm] using hc.fderiv_lipschitz hH hf z y
  have hh := norm_fderiv_le_of_lipschitz ℝ hL (x₀:=x)
  change ‖fderiv ℝ (fderiv ℝ f) x‖≤6*H at hh
  simpa only [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] using hh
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
lemma smooth_compact_jets_bound {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : U → W}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hb (i : Fin (n+1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv (i:ℕ))
    exact ⟨max C 0,le_max_right _ _,fun x => (hC x).trans (le_max_left _ _)⟩
  choose C hC hbound using hb
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro i hi x
  exact (hbound ⟨i,by omega⟩ x).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _))
lemma norm_iteratedFDeriv_phase_slice {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x v : Vec) :
    ‖iteratedFDeriv ℝ n (fun y => f (y,v)) x‖ ≤ ‖iteratedFDeriv ℝ n f (x,v)‖ := by
  let g : Phase → ℝ := fun z => f (z+(0,v))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hh := norm_iteratedFDeriv_precomp_contraction g hg (ContinuousLinearMap.inl ℝ Vec Vec)
    (by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp only [ContinuousLinearMap.inl_apply,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg w),one_mul]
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
lemma compact_parameter_taylor
    {U W Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set U} {S : Set W} {g : U × W → Z}
    (hK : IsCompact K) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hg : ∀ q∈K ×ˢ S, ContDiffAt ℝ ∞ g q) :
    ∃ C : ℝ, 0≤C ∧ ∀ p∈K, ∀ x∈S,
      ‖fderiv ℝ (fun z => g (p,z)) x‖≤C ∧ ∀ y∈S,
      ‖g (p,y)-g (p,x)-fderiv ℝ (fun z => g (p,z)) x (y-x)‖≤C*‖y-x‖^2 := by
  obtain ⟨H,hH,hDl⟩ := compact_parameter_lipschitz hK hS hconv
    (g:=fderiv ℝ g) (fun q hq => (hg q hq).fderiv_right (by decide))
  have hd : ContinuousOn (fderiv ℝ g) (K ×ˢ S) :=
    fun q hq => ((hg q hq).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((hK.prod hS).image_of_continuousOn hd).isBounded.exists_norm_le
  let C := max H (max M 0)
  have hC : 0≤C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro p hp x hx
  have hder (z : W) (hz : z∈S) : HasFDerivAt (fun z => g (p,z))
      ((fderiv ℝ g (p,z)).comp (ContinuousLinearMap.inr ℝ U W)) z := by
    exact ((hg (p,z) ⟨hp,hz⟩).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id z))
  have hds (a b : W) (ha : a∈S) (hb : b∈S) :
      ‖fderiv ℝ (fun z => g (p,z)) b-fderiv ℝ (fun z => g (p,z)) a‖≤H*‖b-a‖ := by
    rw [(hder b hb).fderiv,(hder a ha).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hH (norm_nonneg _))
    intro v
    change ‖(fderiv ℝ g (p,b)-fderiv ℝ g (p,a)) (0,v)‖≤(H*‖b-a‖)*‖v‖
    have hh := (fderiv ℝ g (p,b)-fderiv ℝ g (p,a)).le_opNorm (0,v)
    simp only [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg v)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hDl p hp a ha b hb) (norm_nonneg v))
  constructor
  · rw [(hder x hx).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    change ‖fderiv ℝ g (p,x) (0,v)‖≤C*‖v‖
    have hh := (fderiv ℝ g (p,x)).le_opNorm (0,v)
    simp only [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg v)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((hM _ ⟨(p,x),⟨hp,hx⟩,rfl⟩).trans (le_trans (le_max_left _ _) (le_max_right _ _))) (norm_nonneg v))
  · intro y hy
    have ht := (hconv.inter (convex_closedBall x ‖y-x‖)).norm_image_sub_le_of_norm_fderiv_le'
      (f:=fun z => g (p,z)) (φ:=fderiv ℝ (fun z => g (p,z)) x) (C:=H*‖y-x‖)
      (fun z hz => (hder z hz.1).differentiableAt)
      (fun z hz => (hds x z hx hz.1).trans (mul_le_mul_of_nonneg_left
        (by simpa only [mem_closedBall,dist_eq_norm] using hz.2) hH))
      (show x∈S ∩ closedBall x ‖y-x‖ by simp [hx])
      (show y∈S ∩ closedBall x ‖y-x‖ by simpa only [mem_inter_iff,mem_closedBall,dist_eq_norm,le_refl,and_true] using hy)
    exact ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left H (max M 0)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
lemma compact_parameter_curvature
    {U W Z X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set U} {S : Set W} {g : U × W → Z}
    (hK : IsCompact K) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hg : ∀ q∈K ×ˢ S, ContDiffAt ℝ ∞ g q) :
    ∃ C : ℝ, 0≤C ∧ ∀ p∈K, ∀ f : X → W, (∀ x, f x∈S) →
      ∀ H M : ℝ, 0≤M → CurvatureBound f H →
      (∀ x y, ‖f y-f x‖≤M*‖y-x‖) →
      CurvatureBound (fun x => g (p,f x)) (C*(H+2*M^2)) := by
  obtain ⟨C,hC,hb⟩ := compact_parameter_taylor hK hS hconv hg
  refine ⟨C,hC,?_⟩
  intro p hp f hf H M hM hc hl x v
  let D := fderiv ℝ (fun z => g (p,z)) (f x)
  have h₁ := (hb p hp (f x) (hf x)).2 (f (x+v)) (hf _)
  have h₂ := (hb p hp (f x) (hf x)).2 (f (x-v)) (hf _)
  have hpdist : ‖f (x+v)-f x‖≤M*‖v‖ := by simpa only [add_sub_cancel_left] using hl x (x+v)
  have hmdist : ‖f (x-v)-f x‖≤M*‖v‖ := by simpa only [sub_sub_cancel_left,norm_neg] using hl x (x-v)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr hpdist) hC)
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr hmdist) hC)
  have hlin : ‖D (f (x+v)+f (x-v)-(2:ℝ) • f x)‖≤C*(H*‖v‖^2) :=
    (D.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hb p hp (f x) (hf x)).1 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hc x v) hC))
  have he : g (p,f (x+v))+g (p,f (x-v))-(2:ℝ) • g (p,f x) =
      (g (p,f (x+v))-g (p,f x)-D (f (x+v)-f x))+
      (g (p,f (x-v))-g (p,f x)-D (f (x-v)-f x))+
      D (f (x+v)+f (x-v)-(2:ℝ) • f x) := by
    simp only [map_add,map_sub,map_smul]; module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁' h₂')) hlin)).trans_eq (by ring)
local instance {α : Type*} [MeasureSpace α] {p : α → Prop} : MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
variable (t P : ℝ)
local instance : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
end
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma integral_Icc_sub (H : ℝ → ℝ) {t : ℝ} (ht : 0≤t) :
    (∫ r in Icc (0:ℝ) t, H (t-r))=∫ r in Icc (0:ℝ) t, H r := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,sub_zero]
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
lemma SmoothCompactFamily.const_smul {α : Type v} {E W : Type u} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : α → E → W} (hF : SmoothCompactFamily F) {c : α → ℝ} (hc : Continuous c) :
    SmoothCompactFamily (fun a x => c a • F a x) := by
  refine ⟨fun a => (hF.1 a).const_smul _,fun n => ?_⟩
  have he (p : E × α) : iteratedFDeriv ℝ n (fun x => c p.2 • F p.2 x) p.1 =
      c p.2 • iteratedFDeriv ℝ n (F p.2) p.1 :=
    iteratedFDeriv_const_smul_apply' ((hF.1 p.2).of_le (by exact_mod_cast le_top)).contDiffAt
  simp_rw [he]
  exact (hc.comp continuous_snd).smul (hF.2 n)
lemma norm_iteratedFDeriv_add_le {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : U → W}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : U) :
    ‖iteratedFDeriv ℝ n (fun y => f y+g y) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ := by
  change ‖iteratedFDeriv ℝ n (f+g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_add_le _ _
lemma norm_iteratedFDeriv_sub_le {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : U → W}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : U) :
    ‖iteratedFDeriv ℝ n (fun y => f y-g y) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ := by
  change ‖iteratedFDeriv ℝ n (f-g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_sub_le _ _
local instance : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
lemma sphere_average_derivative_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {F : Sphere → Vec → W} (hF : SmoothCompactFamily F) (n : ℕ) {C : ℝ}
    (hC : ∀ a x, ‖iteratedFDeriv ℝ n (F a) x‖≤C) (x : Vec) :
    ‖iteratedFDeriv ℝ n (fun y => (4*Real.pi)⁻¹ • ∫ a, F a y ∂sphereMeasure) x‖ ≤ C := by
  have hI := contDiff_integral_smoothFamily sphereMeasure hF
  rw [iteratedFDeriv_const_smul_apply' ((hI.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
    Real.norm_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹)]
  have hi := norm_iteratedFDeriv_integral_le sphereMeasure n hF x
  have hint : Integrable (fun a => ‖iteratedFDeriv ℝ n (F a) x‖) sphereMeasure :=
    ((hF.2 n).comp (continuous_const.prodMk continuous_id)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := integral_mono hint (integrable_const C) (fun a => hC a x)
  simp only [integral_const,smul_eq_mul,sphere_area] at hb
  exact (mul_le_mul_of_nonneg_left (hi.trans hb) (by positivity)).trans_eq (by field_simp)
end
section
local instance {α : Type*} [MeasureSpace α] {p : α → Prop} : MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
def datumWeightedSphere (f : Phase → ℝ) (H : Vec × Vec → ℝ) (p : ℝ × Vec) : ℝ :=
  (4*Real.pi)⁻¹*(∫ a : Sphere, p.1*(∫ v : Vec, f (p.2+p.1 • a.1,v)*H (a.1,v)) ∂sphereMeasure)
end
lemma norm_iteratedFDeriv_coordinate {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : U → Vec} (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : U) (i : Fin 3) :
    ‖iteratedFDeriv ℝ n (fun y => F y i) x‖≤‖iteratedFDeriv ℝ n F x‖ := by
  let L := PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [L,PiLp.proj_apply,one_mul,Real.norm_eq_abs] using norm_coordinate_le v i
  have hh := L.norm_iteratedFDeriv_comp_left (x:=x) hF.contDiffAt (by exact_mod_cast le_top : (n:ℕ∞ω)≤∞)
  exact hh.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))
lemma norm_iteratedFDeriv_curl_coordinate {F : Vec → Vec} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (x : Vec) (i : Fin 3) :
    ‖iteratedFDeriv ℝ n (fun y => curl F y i) x‖≤2*‖iteratedFDeriv ℝ (n+1) F x‖ := by
  have he : (fun y => curl F y i)=(fun y => (fderiv ℝ F y (basis (curlA i))) (curlB i)-
      (fderiv ℝ F y (basis (curlB i))) (curlA i)) := by
    funext y
    fin_cases i <;> simp [curl,curlA,curlB,spatialPartial,coordinate_fderiv_apply (hF.differentiable (by simp))]
  have hd := hF.fderiv_right (m:=∞) (by simp)
  have ha (a b : Fin 3) : ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ F y (basis a) b) x‖≤
      ‖iteratedFDeriv ℝ (n+1) F x‖ := by
    have hb := norm_iteratedFDeriv_clm_apply_const hd.contDiffAt
      (by exact_mod_cast le_top : (n:ℕ∞ω)≤∞) (x:=x) (c:=basis a)
    have hba : ‖basis a‖=1 := by
      change ‖(PiLp.single 2 a (1:ℝ) : Vec)‖=1
      simp
    rw [hba,one_mul,norm_iteratedFDeriv_fderiv] at hb
    exact (norm_iteratedFDeriv_coordinate (hd.clm_apply contDiff_const) n x b).trans hb
  rw [he]
  have haS := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) (curlB i)).contDiff.comp (hd.clm_apply (contDiff_const (c:=basis (curlA i))))
  have hbS := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) (curlA i)).contDiff.comp (hd.clm_apply (contDiff_const (c:=basis (curlB i))))
  exact (norm_iteratedFDeriv_sub_le haS hbS n x).trans ((add_le_add (ha _ _) (ha _ _)).trans_eq (by ring))
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
lemma datum_velocity_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {f : Phase → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {H : Vec × Vec → W} (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ))
    (x n : Vec) (hn : ‖n‖=1) : Integrable (fun v => f (x,v) • H (n,v)) := by
  obtain ⟨K,hK,hz⟩ := datum_velocity_support hc
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hf.comp (continuous_const.prodMk continuous_id)).smul
      (hH.comp_continuous (continuous_const.prodMk continuous_id)
        (fun v => ⟨mem_sphere_zero_iff_norm.mpr hn,mem_univ v⟩))
  · exact HasCompactSupport.intro hK (fun v hv => by rw [hz x v hv,zero_smul])
lemma datumWeightedSphere_flux {f : Phase → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {H : Vec × Vec → Vec} (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)) (t : ℝ) (x : Vec) :
    datumWeightedSphere f (fun p => dot p.1 (H (-p.1,p.2))) (t,x)=
      (4*Real.pi)⁻¹*(∫ a : Sphere, t*dot a.1 (∫ v, f (x+t • a.1,v) • H (-a.1,v)) ∂sphereMeasure) := by
  unfold datumWeightedSphere
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi := datum_velocity_integrable hf hc hH (x+t • a.1) (-a.1) (by rw [norm_neg,sphere_norm a])
  have he := (innerSL ℝ a.1).integral_comp_comm hi
  simp only [innerSL_apply_apply,←dot_eq_inner,dot_smul_right] at he
  rw [←he]
lemma continuousOn_fluxWeight {H : Vec × Vec → Vec}
    (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)) :
    ContinuousOn (fun p : Vec × Vec => dot p.1 (H (-p.1,p.2))) (sphere (0:Vec) 1 ×ˢ univ) := by
  exact (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (hH.comp
    (continuous_fst.neg.prodMk continuous_snd).continuousOn (by
      intro p hp
      exact ⟨by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using hp.1,mem_univ _⟩)))
lemma datumWeightedSphere_rho (d : Datum) (t : ℝ) (x : Vec) (i : Fin 3) :
    datumWeightedSphere d.f₀ (fun p => p.1 i) (t,x)=
      (4*Real.pi)⁻¹*(∫ a : Sphere, t*a.1 i*rho d.f₀ (x+t • a.1) ∂sphereMeasure) := by
  unfold datumWeightedSphere rho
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
lemma continuous_datumMagneticMoment (i : Fin 3) :
    Continuous (fun p : Vec × Vec => p.1 (curlA i)*velocity p.2 (curlB i)-
      p.1 (curlB i)*velocity p.2 (curlA i)) := by
  have hp (j : Fin 3) : Continuous (fun v : Vec => v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).continuous
  exact ((hp _).comp continuous_fst |>.mul ((hp _).comp ((contDiff_velocity (k:=1)).continuous.comp continuous_snd))).sub
    ((hp _).comp continuous_fst |>.mul ((hp _).comp ((contDiff_velocity (k:=1)).continuous.comp continuous_snd)))
lemma norm_iteratedFDeriv_vec_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : U → Vec} (hF : ContDiff ℝ ∞ F) (n : ℕ) {C : ℝ} (hC : 0≤C)
    (h : ∀ i : Fin 3, ∀ x, ‖iteratedFDeriv ℝ n (fun y => F y i) x‖≤C) (x : U) :
    ‖iteratedFDeriv ℝ n F x‖≤3*C := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hb (i : Fin 3) : |(iteratedFDeriv ℝ n F x v) i|≤C*(∏ j, ‖v j‖) := by
    have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).iteratedFDeriv_comp_left (x:=x)
      hF.contDiffAt (by exact_mod_cast le_top : (n:ℕ∞ω)≤∞)
    have ha := ((iteratedFDeriv ℝ n (fun y => F y i) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (h i x) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
    change ‖iteratedFDeriv ℝ n ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i) ∘ F) x v‖≤_ at ha
    rw [he] at ha
    exact ha
  exact (norm_le_three_of_coordinate_bound (mul_nonneg hC (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) hb).trans_eq (by ring)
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
lemma norm_iteratedFDeriv_const_smul {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : U → W}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (c : ℝ) (x : U) :
    ‖iteratedFDeriv ℝ n (fun y => c • f y) x‖=‖c‖*‖iteratedFDeriv ℝ n f x‖ := by
  rw [iteratedFDeriv_const_smul_apply' ((hf.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul]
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
lemma CurvatureBound.cross_const_left {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → Vec} {H : ℝ} (hc : CurvatureBound f H) (n : Vec) :
    CurvatureBound (fun x => cross n (f x)) (‖n‖*H) := by
  intro x v
  rw [← cross_add_right,← cross_smul_right,← cross_sub_right]
  exact (norm_cross_le _ _).trans ((mul_le_mul_of_nonneg_left (hc x v) (norm_nonneg _)).trans_eq (by ring))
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
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma derivWithin_Ici_eq_Icc_of_lt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℝ → W) {t T : ℝ} (ht : t<T) :
    derivWithin f (Ici 0) t=derivWithin f (Icc 0 T) t := by
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds ht] with r hr
  change (0≤r) = (0≤r ∧ r≤T)
  exact propext ⟨fun h => ⟨h,hr.le⟩,fun h => h.1⟩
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
section
def SpatiallySmoothSlab {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (F : ℝ × U → W) : Prop :=
  (∀ t∈Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
    ∀ k : ℕ, ContinuousOn (fun p : ℝ × U => iteratedFDeriv ℝ k (fun x => F (p.1,x)) p.2)
      {p | p.1∈Icc (0:ℝ) T}
universe u
variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}
end
section
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ∞} {J : Set ℝ}
end
universe u
variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}
end
open Set Filter Metric MeasureTheory
open scoped Topology
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section
universe u
section Differentiation
variable {H A W : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {S : Set H} {F : H → A → W} {D : H → A → H →L[ℝ] W}
end Differentiation
variable {H V A : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {S : Set H} (hSc : IsClosed S) (hSv : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)
end
universe u
variable {U V A : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {T : ℝ} (hT : 0<T) (n : ℕ)
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
universe u
variable {U W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {J : Set ℝ} {F G : ℝ × U → W}
end RVM
end
end OAI
end
section

namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι]
def sourceSlice (s : Solution ι) (b : ι) : RVM.Solution := ⟨s.f b,s.E,s.B⟩
omit [Fintype ι] in
lemma sourceSlice_compact {s : Solution ι} (hc : CompactOnFiniteHorizons s) (b : ι) :
    RVM.CompactOnFiniteHorizons (sourceSlice s b) := by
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
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι}
def kernelSlice (σ : Species ι) (s : Solution ι) (b : ι) : RVM.Solution :=
  ⟨s.f b, fun p => σ.kappa b • s.E p, fun p => σ.kappa b • s.B p⟩
end
end OAI.RVMS
end
section

namespace OAI.RVMS.MomentDivision
open OAI.RVM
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
open scoped Topology ContDiff ENNReal
open scoped Topology ContDiff
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
lemma classical_retarded_electric_integral_identity_before {s : RVM.Solution} {H : ℝ}
    (hf : ContDiffOn ℝ 1 s.f RVM.particleHalfSpace) (hc : RVM.CompactOnFiniteHorizons s)
    (heq : ∀ {r : ℝ}, 0 < r → r < H → ∀ x v : RVM.Vec, fderiv ℝ s.f (r,x,v) (1, RVM.velocity v, s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y : RVM.Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (hth : t < H) (i : Fin 3) :
    (∫ v : RVM.Vec, ((coneRadius x y)^2)⁻¹*coneDirection x y i*s.f (t-coneRadius x y,y,v) +
      (coneDirection x y i-RVM.velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v : RVM.Vec, s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDirection x y) (RVM.velocity v))*
        physicalElectricKernel (coneRadius x y) (coneDirection x y) (RVM.velocity v)
          (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
            RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) -
      RVM.divergence (fun z => ∫ v : RVM.Vec,
        (retardedDensity s.f t x (z,v)*retardedG x (z,v) i) • RVM.velocity v) y := by
  have hG : ∀ z ∈ retardedSpaceDomain t x, ∀ v,
      ContDiffAt ℝ 1 (fun z => retardedG x z i) (z,v) := by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retardedG hz.1)
  have hu : Continuous RVM.velocity := (contDiff_velocity (k:=1)).continuous
  have hd : Continuous (fun v => 1-RVM.dot (coneDirection x y) (RVM.velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk := continuous_physicalElectricKernel_velocity
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDirection_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hki : Continuous (fun v => physicalElectricKernel (coneRadius x y) (coneDirection x y)
      (RVM.velocity v) (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
        RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp hk
  have hid := classical_retarded_integral_identity
    (L := fun v => ((coneRadius x y)^2)⁻¹*coneDirection x y i*s.f (t-coneRadius x y,y,v) +
      (coneDirection x y i-RVM.velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [retardedDensity,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf' := particle_differentiableAt_positive hf ht y v
  have hv : fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,RVM.velocity v,s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))=0 := by
    exact heq ht
      ((sub_le_self t (norm_nonneg (x-y))).trans_lt hth) y v
  simpa only [retardedDensity,mul_assoc] using retarded_electric_density_identity hf' hxy hv i
lemma classical_retarded_magnetic_integral_identity_before {s : RVM.Solution} {H : ℝ}
    (hf : ContDiffOn ℝ 1 s.f RVM.particleHalfSpace) (hc : RVM.CompactOnFiniteHorizons s)
    (heq : ∀ {r : ℝ}, 0 < r → r < H → ∀ x v : RVM.Vec, fderiv ℝ s.f (r,x,v) (1, RVM.velocity v, s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y : RVM.Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (hth : t < H) (i : Fin 3) :
    (∫ v : RVM.Vec, -((coneRadius x y)^2)⁻¹*RVM.cross (coneDirection x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v) -
      RVM.cross (coneDirection x y) (RVM.velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v : RVM.Vec, s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDirection x y) (RVM.velocity v))*
        RVM.cross (coneDirection x y) (physicalElectricKernel (coneRadius x y) (coneDirection x y) (RVM.velocity v)
          (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
            RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y))))) i) -
      RVM.divergence (fun z => ∫ v : RVM.Vec,
        (retardedDensity s.f t x (z,v)*retardedH x (z,v) i) • RVM.velocity v) y := by
  have hG : ∀ z ∈ retardedSpaceDomain t x, ∀ v,
      ContDiffAt ℝ 1 (fun z => retardedH x z i) (z,v) := by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retardedH hz.1)
  have hu : Continuous RVM.velocity := (contDiff_velocity (k:=1)).continuous
  have hd : Continuous (fun v => 1-RVM.dot (coneDirection x y) (RVM.velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk := continuous_physicalElectricKernel_velocity
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDirection_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hkc : Continuous (fun v => RVM.cross (coneDirection x y)
      (physicalElectricKernel (coneRadius x y) (coneDirection x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
          RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))))) :=
    (contDiff_cross (k:=1)).continuous.comp (continuous_const.prodMk hk)
  have hki : Continuous (fun v => RVM.cross (coneDirection x y)
      (physicalElectricKernel (coneRadius x y) (coneDirection x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
          RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y))))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp hkc
  have hid := classical_retarded_integral_identity
    (L := fun v => -((coneRadius x y)^2)⁻¹*RVM.cross (coneDirection x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v) -
      RVM.cross (coneDirection x y) (RVM.velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [retardedDensity,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf' := particle_differentiableAt_positive hf ht y v
  have hv : fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,RVM.velocity v,s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))=0 := by
    exact heq ht
      ((sub_le_self t (norm_nonneg (x-y))).trans_lt hth) y v
  simpa only [retardedDensity,mul_assoc] using retarded_magnetic_density_identity hf' hxy hv i
lemma classical_retarded_electric_moment_identity_before {s : RVM.Solution} {H : ℝ}
    (hf : ContDiffOn ℝ 1 s.f RVM.particleHalfSpace) (hc : RVM.CompactOnFiniteHorizons s)
    (heq : ∀ {r : ℝ}, 0 < r → r < H → ∀ x v : RVM.Vec, fderiv ℝ s.f (r,x,v) (1, RVM.velocity v, s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y : RVM.Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (hth : t < H) (i : Fin 3) :
    ((coneRadius x y)^2)⁻¹*coneDirection x y i*RVM.rho (fun z => s.f (t-coneRadius x y,z)) y +
      (coneDirection x y i/coneRadius x y)*
        dirD (fun p : ℝ × RVM.Vec => RVM.rho (fun z => s.f (p.1,z)) p.2) (1,0) (t-coneRadius x y,y) -
      (coneRadius x y)⁻¹*
        dirD (fun p : ℝ × RVM.Vec => RVM.current (fun z => s.f (p.1,z)) p.2 i) (1,0) (t-coneRadius x y,y) =
    (∫ v : RVM.Vec, s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDirection x y) (RVM.velocity v))*
      physicalElectricKernel (coneRadius x y) (coneDirection x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) -
    RVM.divergence (fun z => ∫ v : RVM.Vec,
      (retardedDensity s.f t x (z,v)*retardedG x (z,v) i) • RVM.velocity v) y := by
  have hr : RegularParticle s.f := ⟨hf,hc⟩
  have hvel : ContDiff ℝ 1 (fun v => RVM.velocity v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_velocity
  have hfI : Integrable (fun v : RVM.Vec => s.f (t-coneRadius x y,y,v)) := by
    simpa only [one_mul] using hr.scalar_moment_integrable (continuous_const (y:=(1:ℝ))) ht.le y
  have htI : Integrable (fun v : RVM.Vec => fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) := by
    simpa only [one_mul] using hr.time_moment_integrable (continuous_const (y:=(1:ℝ))) ht y
  have hjI := hr.time_moment_integrable hvel.continuous ht y
  have hsum : Integrable (fun v : RVM.Vec =>
      ((coneRadius x y)^2)⁻¹*coneDirection x y i*s.f (t-coneRadius x y,y,v) +
      (coneDirection x y i/coneRadius x y)*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) :=
    (hfI.const_mul _).add (htI.const_mul _)
  rw [dirD_rho hr ht y,dirD_current_component hr ht y i,RVM.rho]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hfI.const_mul _) (htI.const_mul _),
    ← integral_sub hsum (hjI.const_mul _)]
  convert classical_retarded_electric_integral_identity_before hf hc heq hxy ht hth i using 1
  congr 1
  funext v
  dsimp only
  ring
lemma classical_retarded_magnetic_moment_identity_before {s : RVM.Solution} {H : ℝ}
    (hf : ContDiffOn ℝ 1 s.f RVM.particleHalfSpace) (hc : RVM.CompactOnFiniteHorizons s)
    (heq : ∀ {r : ℝ}, 0 < r → r < H → ∀ x v : RVM.Vec, fderiv ℝ s.f (r,x,v) (1, RVM.velocity v, s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y : RVM.Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (hth : t < H) (i : Fin 3) :
    -((coneRadius x y)^2)⁻¹*RVM.cross (coneDirection x y) (RVM.current (fun z => s.f (t-coneRadius x y,z)) y) i -
      (coneRadius x y)⁻¹*(coneDirection x y (curlA i)*
        dirD (fun p : ℝ × RVM.Vec => RVM.current (fun z => s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        coneDirection x y (curlB i)*
        dirD (fun p : ℝ × RVM.Vec => RVM.current (fun z => s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y)) =
      retardedMagneticDensity s t x y i - RVM.divergence (retardedMagneticFlux s t x i) y := by
  have hr : RegularParticle s.f := ⟨hf,hc⟩
  have hcv : ContDiff ℝ 1 (fun v : RVM.Vec => RVM.cross (coneDirection x y) (RVM.velocity v) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp
      (contDiff_cross.comp (contDiff_const.prodMk contDiff_velocity))
  have hi := hr.moment_integrable (contDiff_velocity (k:=1)).continuous ht.le y
  have hcross : RVM.cross (coneDirection x y) (RVM.current (fun z => s.f (t-coneRadius x y,z)) y) i =
      ∫ v : RVM.Vec, RVM.cross (coneDirection x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v) := by
    have hi' := (crossCLM (coneDirection x y)).integrable_comp hi
    have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hi'
    unfold RVM.current
    rw [← integral_cross_left hi]
    simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smul_eq_mul,mul_comm] using he.symm
  have hdt : coneDirection x y (curlA i)*
        dirD (fun p : ℝ × RVM.Vec => RVM.current (fun z => s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        coneDirection x y (curlB i)*
        dirD (fun p : ℝ × RVM.Vec => RVM.current (fun z => s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y) =
      ∫ v : RVM.Vec, RVM.cross (coneDirection x y) (RVM.velocity v) i*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0) := by
    have hInt (k : Fin 3) : Integrable (fun v : RVM.Vec => RVM.velocity v k*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) := hr.time_moment_integrable
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) k).continuous.comp (contDiff_velocity (k:=1)).continuous) ht y
    rw [dirD_current_component hr ht y,dirD_current_component hr ht y,
      ← integral_const_mul,← integral_const_mul,← integral_sub ((hInt _).const_mul _) ((hInt _).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [cross_apply_cyclic]
    ring
  rw [hcross,hdt,retardedMagneticDensity_component hf hc hxy ht.le i,
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hr.scalar_moment_integrable hcv.continuous ht.le y).const_mul _)
      ((hr.time_moment_integrable hcv.continuous ht y).const_mul _)]
  unfold retardedMagneticFlux
  convert classical_retarded_magnetic_integral_identity_before hf hc heq hxy ht hth i using 1
  congr 1
  funext v
  dsimp only
  ring
def VB (s : RVM.Solution) (H : ℝ) : Prop :=
  ContDiffOn ℝ 1 s.f RVM.particleHalfSpace ∧ ContDiffOn ℝ 1 s.E RVM.fieldHalfSpace ∧
  ContDiffOn ℝ 1 s.B RVM.fieldHalfSpace ∧ True ∧ True ∧ True ∧ RVM.CompactOnFiniteHorizons s ∧
  (∀ {r : ℝ}, 0 < r → r < H → ∀ x v : RVM.Vec,
    fderiv ℝ s.f (r,x,v) (1, RVM.velocity v, s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) ∧ True
lemma contDiff_shifted_moments_before {s : RVM.Solution} {H : ℝ} (hs : VB s H)
    (hm : RVM.SmoothOnFiniteHorizons s) {a : ℝ} (ha : 0<a) :
    ContDiff ℝ ∞ (shiftedRho s a) ∧ ContDiff ℝ ∞ (shiftedCurrent s a) :=
  ⟨contDiff_positiveTimeShift ha (fun _p hp => (hm.moments_positive hs.2.2.2.2.2.2.1 hp).1),
   contDiff_positiveTimeShift ha (fun _p hp => (hm.moments_positive hs.2.2.2.2.2.2.1 hp).2)⟩
lemma VB.regularParticle {s : RVM.Solution} {H : ℝ}
    (hs : VB s H) : RegularParticle s.f := ⟨hs.1,hs.2.2.2.2.2.2.1⟩
lemma electricMomentDensity_actual_before {s : RVM.Solution} {H : ℝ}
    (hs : VB s H) (hm : RVM.SmoothOnFiniteHorizons s) {a T : ℝ} (ha : 0<a) (hH : a+T < H)
    (x : RVM.Vec) (i : Fin 3) {z : RVM.Vec} (hz : z≠0) (hzt : ‖z‖<T) :
    electricMomentDensity (shiftedRho s a) (shiftedCurrent s a) T x i z =
      retardedElectricDensity s (a+T) x (x+z) i -
      RVM.divergence (retardedElectricFlux s (a+T) x i) (x+z) := by
  have hc := hs.2.2.2.2.2.2.1
  have hxy : x≠x+z := by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht : 0<a+T-coneRadius x (x+z) := by rw [coneRadius_add]; linarith
  have hp : 0<a+(T-‖z‖) := by linarith
  have hρ := (hm.moments_positive hc (p:=(a+(T-‖z‖),x+z)) hp).1
  have hj := (hm.moments_positive hc (p:=(a+(T-‖z‖),x+z)) hp).2
  have hji : DifferentiableAt ℝ (fun p : ℝ × RVM.Vec => RVM.current (fun q => s.f (p.1,q)) p.2 i)
      (a+(T-‖z‖),x+z) :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp _ hj).differentiableAt (by simp)
  have herr : (fun p => shiftedCurrent s a p i)=
      positiveTimeShift a (fun p : ℝ × RVM.Vec => RVM.current (fun q => s.f (p.1,q)) p.2 i) := by
    funext p
    simp only [shiftedCurrent,positiveTimeShift,positiveTimeExtend,PiLp.smul_apply,smul_eq_mul]
  unfold electricMomentDensity
  rw [herr]
  have hρeq : shiftedRho s a (T-‖z‖,x+z)=RVM.rho (fun q => s.f (a+(T-‖z‖),q)) (x+z) :=
    positiveTimeShift_eq ha (sub_nonneg.mpr hzt.le) _ _
  rw [hρeq]
  unfold dirD shiftedRho
  rw [fderiv_positiveTimeShift ha (sub_nonneg.mpr hzt.le) _ (hρ.differentiableAt (by simp)),
    fderiv_positiveTimeShift ha (sub_nonneg.mpr hzt.le) _ hji]
  have he := classical_retarded_electric_moment_identity_before hs.1 hc hs.2.2.2.2.2.2.2.1 hxy ht hH i
  rw [← retardedElectricDensity_component hs.1 hc hxy ht.le i] at he
  change _ = _ - RVM.divergence (retardedElectricFlux s (a+T) x i) (x+z) at he
  rw [← he]
  simp only [coneRadius_add,coneDirection_add,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,
    dirD,show a+T-‖z‖=a+(T-‖z‖) by ring]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma integrated_electricMomentDensity_actual_before {s : RVM.Solution} {H : ℝ}
    (hs : VB s H) (hm : RVM.SmoothOnFiniteHorizons s) {a T : ℝ}
    (ha : 0<a) (hT : 0<T) (hH : a+T < H) (x : RVM.Vec) (i : Fin 3) :
    (∫ z in ball (0:RVM.Vec) T, electricMomentDensity (shiftedRho s a) (shiftedCurrent s a) T x i z) =
      (∫ z in ball (0:RVM.Vec) T, retardedElectricDensity s (a+T) x (x+z) i) -
      ∫ n : Sphere, T^2*RVM.dot n.1 (retardedElectricFlux s (a+T) x i (x+T • n.1)) ∂sphereMeasure := by
  have hc := hs.2.2.2.2.2.2.1
  have hρj := contDiff_shifted_moments_before hs hm ha
  have hM := integrableOn_electricMomentDensity hρj.1 hρj.2 hT.le x i
  have hD := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp
    (integrableOn_retardedElectricDensity hs.1 hs.2.1 hs.2.2.1 hc hT.le
      (show T<a+T by linarith) x)
  change IntegrableOn (fun z : RVM.Vec => retardedElectricDensity s (a+T) x (x+z) i) (ball (0:RVM.Vec) T) at hD
  let F : RVM.Vec → RVM.Vec := fun z => retardedElectricFlux s (a+T) x i (x+z)
  have he : (fun z => RVM.divergence F z) =ᵐ[volume.restrict (ball (0:RVM.Vec) T)]
      (fun z => retardedElectricDensity s (a+T) x (x+z) i -
        electricMomentDensity (shiftedRho s a) (shiftedCurrent s a) T x i z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:RVM.Vec))] with z hz hz0
    have hh := electricMomentDensity_actual_before hs hm ha hH x i hz0 (by simpa only [mem_ball_zero_iff] using hz)
    dsimp only [F]
    rw [divergence_add_right]
    linarith
  have hF : ∀ z : RVM.Vec, 0<‖z‖ → ‖z‖<a+T → ContDiffAt ℝ 1 F z := by
    intro z hz hzT
    have hxy : x≠x+z := by
      intro h
      apply (norm_pos_iff.mp hz)
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    have hp : x+z ∈ retardedSpaceDomain (a+T) x := ⟨hxy,by rw [coneRadius_add]; linarith⟩
    exact ((contDiffOn_retarded_flux hs.1 hc (by linarith) x i).contDiffAt
      ((isOpen_retardedSpaceDomain (a+T) x).mem_nhds hp)).comp z
        (contDiffAt_const.add contDiffAt_id)
  have hi : IntegrableOn (RVM.divergence F) (ball (0:RVM.Vec) T) :=
    (hD.sub hM).congr he.symm
  have hg := divergence_ball_singular hT (show T<a+T by linarith) hF hi
    (retarded_flux_tip hs.1 hc (show 0<a+T by linarith) x i)
  have hh : (∫ z in ball (0:RVM.Vec) T, RVM.divergence F z) =
      (∫ z in ball (0:RVM.Vec) T, retardedElectricDensity s (a+T) x (x+z) i) -
      (∫ z in ball (0:RVM.Vec) T, electricMomentDensity (shiftedRho s a) (shiftedCurrent s a) T x i z) := by
    rw [integral_congr_ae he,integral_sub hD hM]
  change _ = ∫ n : Sphere, T^2*RVM.dot n.1 (retardedElectricFlux s (a+T) x i (x+T • n.1)) ∂sphereMeasure at hg
  linarith
lemma magneticMomentDensity_actual_before {s : RVM.Solution} {H : ℝ}
    (hs : VB s H) (hm : RVM.SmoothOnFiniteHorizons s) {a T : ℝ} (ha : 0<a) (hH : a+T < H)
    (x : RVM.Vec) (i : Fin 3) {z : RVM.Vec} (hz : z≠0) (hzt : ‖z‖<T) :
    magneticMomentDensity (shiftedCurrent s a) T x i z =
      retardedMagneticDensity s (a+T) x (x+z) i -
      RVM.divergence (retardedMagneticFlux s (a+T) x i) (x+z) := by
  have hc := hs.2.2.2.2.2.2.1
  have hxy : x≠x+z := by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht : 0<a+T-coneRadius x (x+z) := by rw [coneRadius_add]; linarith
  have hp : 0<a+(T-‖z‖) := by linarith
  have hj := (hm.moments_positive hc (p:=(a+(T-‖z‖),x+z)) hp).2
  have hji (k : Fin 3) : DifferentiableAt ℝ
      (fun p : ℝ × RVM.Vec => RVM.current (fun q => s.f (p.1,q)) p.2 k) (a+(T-‖z‖),x+z) :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) k).contDiff.contDiffAt.comp _ hj).differentiableAt (by simp)
  have herr (k : Fin 3) : (fun p => shiftedCurrent s a p k)=
      positiveTimeShift a (fun p : ℝ × RVM.Vec => RVM.current (fun q => s.f (p.1,q)) p.2 k) := by
    funext p
    simp only [shiftedCurrent,positiveTimeShift,positiveTimeExtend,PiLp.smul_apply,smul_eq_mul]
  have hjder (k : Fin 3) : dirD (fun p => shiftedCurrent s a p k) (1,0) (T-‖z‖,x+z) =
      dirD (fun p : ℝ × RVM.Vec => RVM.current (fun q => s.f (p.1,q)) p.2 k) (1,0) (a+(T-‖z‖),x+z) := by
    rw [herr]
    unfold dirD
    rw [fderiv_positiveTimeShift ha (sub_nonneg.mpr hzt.le) _ (hji k)]
  have hjval : shiftedCurrent s a (T-‖z‖,x+z)=RVM.current (fun q => s.f (a+(T-‖z‖),q)) (x+z) :=
    positiveTimeShift_eq ha (sub_nonneg.mpr hzt.le) _ _
  unfold magneticMomentDensity
  rw [hjder,hjder,hjval]
  have he := classical_retarded_magnetic_moment_identity_before hs.1 hc hs.2.2.2.2.2.2.2.1 hxy ht hH i
  rw [← he,cross_apply_cyclic]
  simp only [coneRadius_add,coneDirection_add,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,
    show a+T-‖z‖=a+(T-‖z‖) by ring]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma integrated_magneticMomentDensity_actual_before {s : RVM.Solution} {H : ℝ}
    (hs : VB s H) (hm : RVM.SmoothOnFiniteHorizons s) {a T : ℝ}
    (ha : 0<a) (hT : 0<T) (hH : a+T < H) (x : RVM.Vec) (i : Fin 3) :
    (∫ z in ball (0:RVM.Vec) T, magneticMomentDensity (shiftedCurrent s a) T x i z) =
      (∫ z in ball (0:RVM.Vec) T, retardedMagneticDensity s (a+T) x (x+z) i) -
      ∫ n : Sphere, T^2*RVM.dot n.1 (retardedMagneticFlux s (a+T) x i (x+T • n.1)) ∂sphereMeasure := by
  have hc := hs.2.2.2.2.2.2.1
  have hρj := contDiff_shifted_moments_before hs hm ha
  have hM := integrableOn_magneticMomentDensity hρj.2 T x i
  have hD : IntegrableOn (fun z : RVM.Vec => retardedMagneticDensity s (a+T) x (x+z) i) (ball (0:RVM.Vec) T) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp
      (integrableOn_retardedMagneticDensity hs.1 hs.2.1 hs.2.2.1 hc hT.le (show T<a+T by linarith) x)
  let F : RVM.Vec → RVM.Vec := fun z => retardedMagneticFlux s (a+T) x i (x+z)
  have he : (fun z => RVM.divergence F z) =ᵐ[volume.restrict (ball (0:RVM.Vec) T)]
      (fun z => retardedMagneticDensity s (a+T) x (x+z) i -
        magneticMomentDensity (shiftedCurrent s a) T x i z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:RVM.Vec))] with z hz hz0
    have hh := magneticMomentDensity_actual_before hs hm ha hH x i hz0 (by simpa only [mem_ball_zero_iff] using hz)
    dsimp only [F]
    rw [divergence_add_right]
    linarith
  have hF : ∀ z : RVM.Vec, 0<‖z‖ → ‖z‖<a+T → ContDiffAt ℝ 1 F z := by
    intro z hz hzT
    have hxy : x≠x+z := by
      intro h
      apply (norm_pos_iff.mp hz)
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    have hp : x+z ∈ retardedSpaceDomain (a+T) x := ⟨hxy,by rw [coneRadius_add]; linarith⟩
    exact ((contDiffOn_retardedMagnetic_flux hs.1 hc (by linarith) x i).contDiffAt
      ((isOpen_retardedSpaceDomain (a+T) x).mem_nhds hp)).comp z
        (contDiffAt_const.add contDiffAt_id)
  have hi : IntegrableOn (RVM.divergence F) (ball (0:RVM.Vec) T) := (hD.sub hM).congr he.symm
  have hg := divergence_ball_singular hT (show T<a+T by linarith) hF hi
    (retarded_magnetic_flux_tip hs.1 hc (show 0<a+T by linarith) x i)
  have hh : (∫ z in ball (0:RVM.Vec) T, RVM.divergence F z) =
      (∫ z in ball (0:RVM.Vec) T, retardedMagneticDensity s (a+T) x (x+z) i) -
      (∫ z in ball (0:RVM.Vec) T, magneticMomentDensity (shiftedCurrent s a) T x i z) := by
    rw [integral_congr_ae he,integral_sub hD hM]
  change _ = ∫ n : Sphere, T^2*RVM.dot n.1 (retardedMagneticFlux s (a+T) x i (x+T • n.1)) ∂sphereMeasure at hg
  linarith
end
end OAI.RVMS.MomentDivision
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι}
end
end OAI.RVMS
end
section

namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι}
lemma dirD_finsum {F : ι → ℝ × Vec → ℝ} (c : ι → ℝ) (hF : ∀ b, Differentiable ℝ (F b))
    (e p : ℝ × Vec) :
    RVM.dirD (fun q => ∑ b, c b * F b q) e p = ∑ b, c b * RVM.dirD (F b) e p := by
  have h : HasFDerivAt (fun q => ∑ b, c b * F b q) (∑ b, c b • fderiv ℝ (F b) p) p :=
    HasFDerivAt.fun_sum (fun b _ => ((hF b p).hasFDerivAt.const_mul (c b)))
  simp only [RVM.dirD, h.fderiv, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul]
lemma vec_finsum_apply (c : ι → ℝ) (j : ι → Vec) (k : Fin 3) :
    (∑ b, c b • j b) k = ∑ b, c b * j b k := by
  simp
def totalRho (σ : Species ι) (s : Solution ι) : ℝ × Vec → ℝ :=
  fun p => ∑ b, σ.weight b * RVM.rho (fun z => s.f b (p.1,z)) p.2
def totalCurrent (σ : Species ι) (s : Solution ι) : RVM.Field :=
  fun p => ∑ b, σ.weight b • RVM.current (fun z => s.f b (p.1,z)) p.2
lemma shift_totalRho (a : ℝ) : RVM.positiveTimeShift a (totalRho σ s) =
    fun p => ∑ b, σ.weight b * RVM.shiftedRho (kernelSlice σ s b) a p := by
  funext p
  simp only [RVM.positiveTimeShift, RVM.positiveTimeExtend, RVM.shiftedRho, totalRho, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [kernelSlice]
  ring
lemma shift_totalCurrent (a : ℝ) : RVM.positiveTimeShift a (totalCurrent σ s) =
    fun p => ∑ b, σ.weight b • RVM.shiftedCurrent (kernelSlice σ s b) a p := by
  funext p
  simp only [RVM.positiveTimeShift, RVM.positiveTimeExtend, RVM.shiftedCurrent, totalCurrent,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [kernelSlice]
  exact smul_comm _ _ _
def fieldOnly (s : Solution ι) : RVM.Solution := ⟨fun _ => 0, s.E, s.B⟩
omit [Fintype ι] in
lemma fieldOnly_smooth (hm : SmoothOnFiniteHorizons s) : RVM.SmoothOnFiniteHorizons (fieldOnly s) :=
  fun T hT => ⟨contDiffOn_const, (hm T hT).2.1, (hm T hT).2.2⟩
lemma kernelSlice_smooth (hm : SmoothOnFiniteHorizons s) (b : ι) :
    RVM.SmoothOnFiniteHorizons (kernelSlice σ s b) :=
  fun T hT => ⟨(hm T hT).1 b, (contDiffOn_const (c:=σ.kappa b)).smul (hm T hT).2.1,
    (contDiffOn_const (c:=σ.kappa b)).smul (hm T hT).2.2⟩
lemma electricMomentDensity_finsum {ρ : ι → ℝ × Vec → ℝ} {j : ι → RVM.Field} (c : ι → ℝ)
    (hρ : ∀ b, ContDiff ℝ ∞ (ρ b)) (hj : ∀ b, ContDiff ℝ ∞ (j b)) (T : ℝ) (x : Vec) (i : Fin 3) (z : Vec) :
    RVM.electricMomentDensity (fun p => ∑ b, c b * ρ b p) (fun p => ∑ b, c b • j b p) T x i z =
      ∑ b, c b * RVM.electricMomentDensity (ρ b) (j b) T x i z := by
  unfold RVM.electricMomentDensity
  have hji : (fun p => (∑ b, c b • j b p) i) = fun p => ∑ b, c b * j b p i := by
    funext p; exact vec_finsum_apply c (fun b => j b p) i
  rw [hji, dirD_finsum c (fun b => (hρ b).differentiable (by simp)),
    dirD_finsum c (fun b => (RVM.contDiff_component (hj b) i).differentiable (by simp))]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
lemma magneticMomentDensity_finsum {j : ι → RVM.Field} (c : ι → ℝ)
    (hj : ∀ b, ContDiff ℝ ∞ (j b)) (T : ℝ) (x : Vec) (i : Fin 3) (z : Vec) :
    RVM.magneticMomentDensity (fun p => ∑ b, c b • j b p) T x i z =
      ∑ b, c b * RVM.magneticMomentDensity (j b) T x i z := by
  unfold RVM.magneticMomentDensity
  have hji : ∀ k : Fin 3, (fun p => (∑ b, c b • j b p) k) = fun p => ∑ b, c b * j b p k := by
    intro k; funext p; exact vec_finsum_apply c (fun b => j b p) k
  rw [hji, hji, dirD_finsum c (fun b => (RVM.contDiff_component (hj b) _).differentiable (by simp)),
    dirD_finsum c (fun b => (RVM.contDiff_component (hj b) _).differentiable (by simp))]
  simp only [vec_finsum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
def msElectricBoundary (σ : Species ι) (s : Solution ι) (T : ℝ) (x : Vec) (i : Fin 3) (a : ℝ) : ℝ :=
  RVM.freeWave (fun y => s.E (a,y) i) (fun y => RVM.curl (fun z => s.B (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, (T-a)^2*RVM.dot n.1
      (RVM.retardedElectricFlux (kernelSlice σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.sphereMeasure)) -
    (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere, (T-a)*n.1 i*totalRho σ s (a,x+(T-a) • n.1) ∂(RVM.sphereMeasure)) -
    RVM.waveK (fun y => totalCurrent σ s (a,y) i) (T-a,x)
def msMagneticBoundary (σ : Species ι) (s : Solution ι) (T : ℝ) (x : Vec) (i : Fin 3) (a : ℝ) : ℝ :=
  RVM.freeWave (fun y => s.B (a,y) i) (fun y => -RVM.curl (fun z => s.E (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, (T-a)^2*RVM.dot n.1
      (RVM.retardedMagneticFlux (kernelSlice σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.sphereMeasure)) +
    (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere,
      (T-a)*n.1 (RVM.curlA i)*totalCurrent σ s (a,x+(T-a) • n.1) (RVM.curlB i) -
      (T-a)*n.1 (RVM.curlB i)*totalCurrent σ s (a,x+(T-a) • n.1) (RVM.curlA i) ∂(RVM.sphereMeasure))
def msElectricBoundaryField (σ : Species ι) (s : Solution ι) (t : ℝ) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i => msElectricBoundary σ s t x i 0)
def msMagneticBoundaryField (σ : Species ι) (s : Solution ι) (t : ℝ) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i => msMagneticBoundary σ s t x i 0)
lemma msElectricBoundary_initial_congr {s s' : Solution ι}
    (hf : ∀ b z, s.f b (0,z)=s'.f b (0,z)) (hE : ∀ x, s.E (0,x)=s'.E (0,x))
    (hB : ∀ x, s.B (0,x)=s'.B (0,x)) {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    msElectricBoundary σ s t x i 0 = msElectricBoundary σ s' t x i 0 := by
  have hflux (b : ι) (n : RVM.Sphere) : RVM.retardedElectricFlux (kernelSlice σ s b) t x i (x+t • n.1)=
      RVM.retardedElectricFlux (kernelSlice σ s' b) t x i (x+t • n.1) := by
    have hr : RVM.coneRadius x (x+t • n.1)=t := by
      simpa only [sub_zero] using RVM.coneBoundary_radius ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.retardedElectricFlux RVM.retardedDensity
    dsimp only
    rw [hr,sub_self]
    simp only [kernelSlice]
    simp_rw [hf b]
  unfold msElectricBoundary
  simp only [sub_zero]
  simp_rw [hE,hB,hflux]
  simp only [totalRho,totalCurrent,RVM.rho,RVM.current,hf]
lemma msMagneticBoundary_initial_congr {s s' : Solution ι}
    (hf : ∀ b z, s.f b (0,z)=s'.f b (0,z)) (hE : ∀ x, s.E (0,x)=s'.E (0,x))
    (hB : ∀ x, s.B (0,x)=s'.B (0,x)) {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    msMagneticBoundary σ s t x i 0 = msMagneticBoundary σ s' t x i 0 := by
  have hflux (b : ι) (n : RVM.Sphere) : RVM.retardedMagneticFlux (kernelSlice σ s b) t x i (x+t • n.1)=
      RVM.retardedMagneticFlux (kernelSlice σ s' b) t x i (x+t • n.1) := by
    have hr : RVM.coneRadius x (x+t • n.1)=t := by
      simpa only [sub_zero] using RVM.coneBoundary_radius ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.retardedMagneticFlux RVM.retardedDensity
    dsimp only
    rw [hr,sub_self]
    simp only [kernelSlice]
    simp_rw [hf b]
  unfold msMagneticBoundary
  simp only [sub_zero]
  simp_rw [hE,hB,hflux]
  simp only [totalCurrent,RVM.current,hf]
def msDatumBoundarySolution (d : Datum ι) : Solution ι :=
  ⟨fun b p => d.f₀ b p.2, fun p => d.E₀ p.2, fun p => d.B₀ p.2⟩
end
end OAI.RVMS
end
section

namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
def BoundedSpatiallySmoothSlab {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (F : ℝ × U → W) : Prop :=
  SpatiallySmoothSlab T F ∧ ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc (0:ℝ) T, ∀ x,
    ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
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
open MeasureTheory Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]
def EquationsBefore (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop := ∀ t, 0 ≤ t → t < H →
  (∀ a x v,
    derivWithin (fun t' => s.f a (t', x, v)) (Ici 0) t +
    (∑ i : Fin 3, velocity v i * spatialPartial (fun y => s.f a (t, y, v)) x i) +
    (∑ i : Fin 3, (σ.kappa a • (s.E (t, x) + cross (velocity v) (s.B (t, x)))) i *
      spatialPartial (fun v' => s.f a (t, x, v')) v i) = 0) ∧
  (∀ x, derivWithin (fun t' => s.E (t', x)) (Ici 0) t -
    curl (fun y => s.B (t, y)) x = -current σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, derivWithin (fun t' => s.B (t', x)) (Ici 0) t +
    curl (fun y => s.E (t, y)) x = 0) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x = rho σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)
def SlabEquations (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop := ∀ t ∈ Icc 0 H,
  (∀ a x v,
    derivWithin (fun t' => s.f a (t', x, v)) (Icc 0 H) t +
    (∑ i : Fin 3, velocity v i * spatialPartial (fun y => s.f a (t, y, v)) x i) +
    (∑ i : Fin 3, (σ.kappa a • (s.E (t, x) + cross (velocity v) (s.B (t, x)))) i *
      spatialPartial (fun v' => s.f a (t, x, v')) v i) = 0) ∧
  (∀ x, derivWithin (fun t' => s.E (t', x)) (Icc 0 H) t -
    curl (fun y => s.B (t, y)) x = -current σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, derivWithin (fun t' => s.B (t', x)) (Icc 0 H) t +
    curl (fun y => s.E (t, y)) x = 0) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x = rho σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)
structure SmoothClassicalPrefix (σ : Species ι) (d : Datum ι) (s : Solution ι) (H : ℝ) : Prop where
  f_smooth : ∀ b, ContDiffOn ℝ ∞ (s.f b) (particleSlab H)
  E_smooth : ContDiffOn ℝ ∞ s.E (fieldSlab H)
  B_smooth : ContDiffOn ℝ ∞ s.B (fieldSlab H)
  nonnegative : ∀ t ∈ Icc 0 H, ∀ b z, 0 ≤ s.f b (t,z)
  E_L2 : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 H) ∧
    ∀ t ∈ Icc 0 H, (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => s.E (t,x))
  B_L2 : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 H) ∧
    ∀ t ∈ Icc 0 H, (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => s.B (t,x))
  compact : ∃ K : Set Phase, IsCompact K ∧ ∀ b, ∀ t ∈ Icc 0 H, tsupport (fun z => s.f b (t,z)) ⊆ K
  equations : EquationsBefore σ s H
  initial_f : ∀ b z, s.f b (0,z)=d.f₀ b z
  initial_E : ∀ x, s.E (0,x)=d.E₀ x
  initial_B : ∀ x, s.B (0,x)=d.B₀ x
structure BoundedClassicalPrefix (σ : Species ι) (d : Datum ι) (s : Solution ι) (T : ℝ) : Prop where
  classical : SmoothClassicalPrefix σ d s T
  closed_equations : SlabEquations σ s T
  f_jets : ∀ b, RVM.BoundedSpatiallySmoothSlab T (s.f b)
  E_jets : RVM.BoundedSpatiallySmoothSlab T s.E
  B_jets : RVM.BoundedSpatiallySmoothSlab T s.B
end
end OAI.RVMS
end
section

namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι} {H : ℝ}
structure ClassicalUpTo (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop where
  f1 : ∀ b, ContDiffOn ℝ 1 (s.f b) particleHalfSpace
  E1 : ContDiffOn ℝ 1 s.E fieldHalfSpace
  B1 : ContDiffOn ℝ 1 s.B fieldHalfSpace
  compact : CompactOnFiniteHorizons s
  eq : EquationsBefore σ s H
lemma kernelSlice_VB_before (hs : ClassicalUpTo σ s H) (b : ι) :
    MomentDivision.VB (kernelSlice σ s b) H := by
  refine ⟨hs.f1 b, (contDiffOn_const (c:=σ.kappa b)).smul hs.E1,
    (contDiffOn_const (c:=σ.kappa b)).smul hs.B1, trivial, trivial,
    trivial, sourceSlice_compact hs.compact b, ?_, trivial⟩
  intro r hr hrH z v
  simp only [kernelSlice, RVM.cross_smul_right, ← smul_add]
  have hd : DifferentiableAt ℝ (s.f b) (r,z,v) :=
    RVM.particle_differentiableAt_positive (s:=sourceSlice s b) (hs.f1 b) hr z v
  rw [RVM.full_directional_derivative hd]
  have h := (hs.eq r hr.le hrH).1 b z v
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hr)] at h
lemma totalMoments_positive_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s)
    {p : ℝ × Vec} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (totalRho σ s) p ∧ ContDiffAt ℝ ∞ (totalCurrent σ s) p := by
  have h := fun b => RVM.SmoothOnFiniteHorizons.moments_positive (kernelSlice_smooth (σ:=σ) hm b)
    (sourceSlice_compact hs.compact b) hp
  constructor
  · exact ContDiffAt.sum (fun b _ => (contDiffAt_const (c:=σ.weight b)).mul (h b).1)
  · exact ContDiffAt.sum (fun b _ => (contDiffAt_const (c:=σ.weight b)).smul (h b).2)
lemma shift_maxwell_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s) {a t : ℝ}
    (ha : 0<a) (ht : 0≤t) (htH : a+t<H) (x : Vec) :
    RVM.dirD (RVM.positiveTimeShift a s.E) (1,0) (t,x) =
      RVM.spaceCurl (RVM.positiveTimeShift a s.B) (t,x) - RVM.positiveTimeShift a (totalCurrent σ s) (t,x) ∧
    RVM.dirD (RVM.positiveTimeShift a s.B) (1,0) (t,x) = -RVM.spaceCurl (RVM.positiveTimeShift a s.E) (t,x) ∧
    RVM.divergence (fun y => RVM.positiveTimeShift a s.E (t,y)) x =
      RVM.positiveTimeShift a (totalRho σ s) (t,x) ∧
    RVM.divergence (fun y => RVM.positiveTimeShift a s.B (t,y)) x = 0 := by
  have hat : 0<a+t := by linarith
  have hm' := fieldOnly_smooth hm
  have heq := hs.eq (a+t) hat.le htH
  have hE := RVM.field_differentiableAt_positive hs.E1 hat x
  have hB := RVM.field_differentiableAt_positive hs.B1 hat x
  have he := heq.2.1 x
  have hb := heq.2.2.1 x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat),RVM.deriv_time_slice hE] at he
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat),RVM.deriv_time_slice hB] at hb
  have hcE := RVM.spaceCurl_positiveTimeShift ha ht (F:=s.E) (fun p hp => (hm'.field_positive hp).1) x
  have hcB := RVM.spaceCurl_positiveTimeShift ha ht (F:=s.B) (fun p hp => (hm'.field_positive hp).2) x
  have hsE : (fun y => RVM.positiveTimeShift a s.E (t,y))=(fun y => s.E (a+t,y)) :=
    funext (RVM.positiveTimeShift_eq ha ht s.E)
  have hsB : (fun y => RVM.positiveTimeShift a s.B (t,y))=(fun y => s.B (a+t,y)) :=
    funext (RVM.positiveTimeShift_eq ha ht s.B)
  change fderiv ℝ s.E (a+t,x) (1,0) - curl (fun y => s.B (a+t,y)) x = -totalCurrent σ s (a+t,x) at he
  change fderiv ℝ s.B (a+t,x) (1,0) + curl (fun y => s.E (a+t,y)) x = 0 at hb
  refine ⟨?_,?_,?_,?_⟩
  · unfold RVM.dirD
    rw [RVM.fderiv_positiveTimeShift ha ht x hE,hcB,RVM.positiveTimeShift_eq ha ht]
    change _ = curl (fun y => s.B (a+t,y)) x - _
    exact (sub_eq_iff_eq_add.mp he).trans (by abel)
  · unfold RVM.dirD
    rw [RVM.fderiv_positiveTimeShift ha ht x hB,hcE]
    change _ = -curl (fun y => s.E (a+t,y)) x
    exact eq_neg_of_add_eq_zero_left hb
  · rw [hsE,RVM.positiveTimeShift_eq ha ht]
    exact heq.2.2.2.1 x
  · rw [hsB]
    exact heq.2.2.2.2 x
theorem species_shifted_electric_representation_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s)
    {a T : ℝ} (ha : 0<a) (hT : 0<T) (hH : a+T<H) (x : Vec) (i : Fin 3) :
    s.E (a+T,x) i =
      RVM.freeWave (fun y => s.E (a,y) i) (fun y => RVM.curl (fun z => s.B (a,z)) y i) (T,x) +
      (4*Real.pi)⁻¹ * ∑ b, σ.weight b *
        ((∫ z in ball (0:Vec) T, RVM.retardedElectricDensity (kernelSlice σ s b) (a+T) x (x+z) i) -
          ∫ n : RVM.Sphere, T^2*RVM.dot n.1
            (RVM.retardedElectricFlux (kernelSlice σ s b) (a+T) x i (x+T • n.1)) ∂(RVM.sphereMeasure)) -
      (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere, T*n.1 i*totalRho σ s (a,x+T • n.1) ∂(RVM.sphereMeasure)) -
      RVM.waveK (fun y => totalCurrent σ s (a,y) i) (T,x) := by
  have hm' := fieldOnly_smooth hm
  have hρ := RVM.contDiff_positiveTimeShift ha (fun p hp => (totalMoments_positive_before hs hm hp).1)
  have hj := RVM.contDiff_positiveTimeShift ha (fun p hp => (totalMoments_positive_before hs hm hp).2)
  have hE := RVM.contDiff_positiveTimeShift ha (fun p hp => (hm'.field_positive hp).1)
  have hB := RVM.contDiff_positiveTimeShift ha (fun p hp => (hm'.field_positive hp).2)
  have hh := RVM.maxwell_electric_potential_representation hE hB hj hρ hT.le
    (fun r hr y => (shift_maxwell_before hs hm ha hr.1 (by linarith [hr.2]) y).1)
    (fun r hr y => (shift_maxwell_before hs hm ha hr.1.le (by linarith [hr.2]) y).2.1)
    (fun r hr y => (shift_maxwell_before hs hm ha hr.1.le (by linarith [hr.2]) y).2.2.1) x i
  rw [RVM.positiveTimeShift_eq ha hT.le, RVM.electricPotentialComponent_ball hρ hj hT] at hh
  change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) T,
      RVM.electricMomentDensity (RVM.positiveTimeShift a (totalRho σ s))
        (RVM.positiveTimeShift a (totalCurrent σ s)) T x i z) - _ - _) at hh
  have hVB := fun b => kernelSlice_VB_before hs b
  have hsm := fun b => kernelSlice_smooth (σ:=σ) hm b
  have hmom := fun b => MomentDivision.contDiff_shifted_moments_before (hVB b) (hsm b) ha
  rw [shift_totalRho, shift_totalCurrent] at hh
  simp_rw [electricMomentDensity_finsum σ.weight (fun b => (hmom b).1) (fun b => (hmom b).2)] at hh
  rw [integral_finset_sum _ (fun b _ => (RVM.integrableOn_electricMomentDensity (hmom b).1 (hmom b).2
    hT.le x i).const_mul _)] at hh
  simp_rw [integral_const_mul,
    MomentDivision.integrated_electricMomentDensity_actual_before (hVB _) (hsm _) ha hT hH x i] at hh
  have h0 : ∀ (F : ℝ × Vec → ℝ) (y : Vec), RVM.positiveTimeShift a F (0,y) = F (a,y) := fun F y => by
    rw [RVM.positiveTimeShift_eq ha le_rfl, add_zero]
  have h0v : ∀ (F : RVM.Field) (y : Vec), RVM.positiveTimeShift a F (0,y) = F (a,y) := fun F y => by
    rw [RVM.positiveTimeShift_eq ha le_rfl, add_zero]
  have hc := fun y => RVM.spaceCurl_positiveTimeShift ha le_rfl (F:=s.B)
    (fun p hp => (hm'.field_positive hp).2) y
  simp only [add_zero] at hc
  simp only [fieldOnly, hc, h0v, RVM.shiftedRho, RVM.shiftedCurrent, h0] at hh
  rw [hh]
  simp only [totalRho, totalCurrent, kernelSlice]
  ring
theorem species_shifted_magnetic_representation_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s)
    {a T : ℝ} (ha : 0<a) (hT : 0<T) (hH : a+T<H) (x : Vec) (i : Fin 3) :
    s.B (a+T,x) i =
      RVM.freeWave (fun y => s.B (a,y) i) (fun y => -RVM.curl (fun z => s.E (a,z)) y i) (T,x) +
      (4*Real.pi)⁻¹ * ∑ b, σ.weight b *
        ((∫ z in ball (0:Vec) T, RVM.retardedMagneticDensity (kernelSlice σ s b) (a+T) x (x+z) i) -
          ∫ n : RVM.Sphere, T^2*RVM.dot n.1
            (RVM.retardedMagneticFlux (kernelSlice σ s b) (a+T) x i (x+T • n.1)) ∂(RVM.sphereMeasure)) +
      (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere,
        T*n.1 (RVM.curlA i)*totalCurrent σ s (a,x+T • n.1) (RVM.curlB i) -
        T*n.1 (RVM.curlB i)*totalCurrent σ s (a,x+T • n.1) (RVM.curlA i) ∂(RVM.sphereMeasure)) := by
  have hm' := fieldOnly_smooth hm
  have hj := RVM.contDiff_positiveTimeShift ha (fun p hp => (totalMoments_positive_before hs hm hp).2)
  have hE := RVM.contDiff_positiveTimeShift ha (fun p hp => (hm'.field_positive hp).1)
  have hB := RVM.contDiff_positiveTimeShift ha (fun p hp => (hm'.field_positive hp).2)
  have hh := RVM.maxwell_magnetic_potential_representation hE hB hj hT.le
    (fun r hr y => (shift_maxwell_before hs hm ha hr.1.le (by linarith [hr.2]) y).1)
    (fun r hr y => (shift_maxwell_before hs hm ha hr.1 (by linarith [hr.2]) y).2.1)
    (fun r hr y => (shift_maxwell_before hs hm ha hr.1.le (by linarith [hr.2]) y).2.2.2) x i
  rw [RVM.positiveTimeShift_eq ha hT.le, RVM.magneticPotentialComponent_ball hj hT] at hh
  change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) T,
      RVM.magneticMomentDensity (RVM.positiveTimeShift a (totalCurrent σ s)) T x i z) + _) at hh
  have hVB := fun b => kernelSlice_VB_before hs b
  have hsm := fun b => kernelSlice_smooth (σ:=σ) hm b
  have hmom := fun b => MomentDivision.contDiff_shifted_moments_before (hVB b) (hsm b) ha
  rw [shift_totalCurrent] at hh
  simp_rw [magneticMomentDensity_finsum σ.weight (fun b => (hmom b).2)] at hh
  rw [integral_finset_sum _ (fun b _ => (RVM.integrableOn_magneticMomentDensity (hmom b).2
    T x i).const_mul _)] at hh
  simp_rw [integral_const_mul,
    MomentDivision.integrated_magneticMomentDensity_actual_before (hVB _) (hsm _) ha hT hH x i] at hh
  have h0v : ∀ (F : RVM.Field) (y : Vec), RVM.positiveTimeShift a F (0,y) = F (a,y) := fun F y => by
    rw [RVM.positiveTimeShift_eq ha le_rfl, add_zero]
  have hc := fun y => RVM.spaceCurl_positiveTimeShift ha le_rfl (F:=s.E)
    (fun p hp => (hm'.field_positive hp).1) y
  simp only [add_zero] at hc
  simp only [fieldOnly, hc, h0v, RVM.shiftedCurrent] at hh
  rw [hh]
  simp only [totalCurrent, kernelSlice]
  ring
lemma totalRho_continuous_slab_before (hs : ClassicalUpTo σ s H) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (totalRho σ s) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  have h := fun b => (MomentDivision.VB.regularParticle (kernelSlice_VB_before hs b)).rho_continuous_slab hT
  exact continuousOn_finset_sum _ (fun b _ => (h b).const_smul (σ.weight b))
lemma totalCurrent_continuous_slab_before (hs : ClassicalUpTo σ s H) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (totalCurrent σ s) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  have h := fun b => (MomentDivision.VB.regularParticle (kernelSlice_VB_before hs b)).current_continuous_slab hT
  exact continuousOn_finset_sum _ (fun b _ => (h b).const_smul (σ.weight b))
lemma continuousOn_msElectricBoundary_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s)
    {T : ℝ} (hT : 0<T) (x : Vec) (i : Fin 3) :
    ContinuousOn (msElectricBoundary σ s T x i) (Icc 0 (T/2)) := by
  have hc := hs.compact
  have hE : ContDiffOn ℝ ∞ s.E (Icc 0 T ×ˢ (univ : Set Vec)) := (hm T hT.le).2.1.mono (fun p hp => hp.1)
  have hB : ContDiffOn ℝ ∞ s.B (Icc 0 T ×ˢ (univ : Set Vec)) := (hm T hT.le).2.2.mono (fun p hp => hp.1)
  have hcurl := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp_continuousOn
    (RVM.continuousOn_slab_curl hT (hB.of_le (by decide)))
  have hfree := (RVM.continuousOn_freeWave_slab hT hE hcurl x i).mono
    (show Icc 0 (T/2) ⊆ Icc 0 T from fun a ha => ⟨ha.1,by linarith [ha.2]⟩)
  have hflux : ∀ b, ContinuousOn (fun a : ℝ => ∫ n : RVM.Sphere, (T-a)^2*RVM.dot n.1
      (RVM.retardedElectricFlux (kernelSlice σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.sphereMeasure)) (Icc 0 (T/2)) := by
    intro b
    have hfl := RVM.continuousOn_electric_flux_boundary (s:=kernelSlice σ s b) (hs.f1 b)
      (sourceSlice_compact hc b) hT x i
    have hdot := (RVM.contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hfl)
    exact RVM.continuousOn_integral_sphere
      ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).pow 2).mul hdot)
  have hfl' := continuousOn_finset_sum Finset.univ (fun b _ => (hflux b).const_smul (σ.weight b))
  have hrho := RVM.continuousOn_cone_boundary_comp hT (totalRho_continuous_slab_before hs hT.le) x
  have hni : Continuous (fun p : ℝ × Vec => p.2 i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp continuous_snd
  have hrho' := RVM.continuousOn_integral_sphere
    ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).mul hni.continuousOn).mul hrho)
  have hj := RVM.continuousOn_cone_boundary_comp hT (totalCurrent_continuous_slab_before hs hT.le) x
  have hji := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp_continuousOn hj
  have hj' := RVM.continuousOn_integral_sphere hji
  have hall := ((hfree.sub (hfl'.const_smul ((4*Real.pi)⁻¹))).sub
    (hrho'.const_smul ((4*Real.pi)⁻¹))).sub
      ((((continuousOn_const (c:=T)).sub continuousOn_id).mul hj').const_smul ((4*Real.pi)⁻¹))
  refine hall.congr (fun a _ => ?_)
  simp only [msElectricBoundary, RVM.waveK, RVM.sphereSum, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Pi.mul_apply, id]
  rfl
theorem species_electric_physical_representation_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s)
    {T : ℝ} (hT : 0<T) (hTH : T<H) (x : Vec) (i : Fin 3) :
    s.E (T,x) i = msElectricBoundary σ s T x i 0 +
      (4*Real.pi)⁻¹ * ∑ b, σ.weight b *
        (∫ z in ball (0:Vec) T, RVM.retardedElectricDensity (kernelSlice σ s b) T x (x+z) i) := by
  have hc := hs.compact
  have hD : ∀ b, IntegrableOn (fun z => RVM.retardedElectricDensity (kernelSlice σ s b) T x (x+z) i)
      (ball (0:Vec) T) := fun b =>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp
      (RVM.integrableOn_retardedElectricDensity_le (s:=kernelSlice σ s b) (hs.f1 b) ((contDiffOn_const (c:=σ.kappa b)).smul hs.E1)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.B1) (sourceSlice_compact hc b) hT.le le_rfl x)
  have hsum := tendsto_finset_sum Finset.univ (fun b _ =>
    (RVM.integral_ball_radius_tendsto hT (hD b)).const_mul (σ.weight b))
  have hlim := (RVM.tendsto_right_of_continuousOn_Icc (show 0<T/2 by linarith)
    (continuousOn_msElectricBoundary_before hs hm hT x i)).add (hsum.const_mul ((4*Real.pi)⁻¹))
  have heq : (fun a : ℝ => msElectricBoundary σ s T x i a + (4*Real.pi)⁻¹ * ∑ b, σ.weight b *
      (∫ z in ball (0:Vec) (T-a), RVM.retardedElectricDensity (kernelSlice σ s b) T x (x+z) i)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun _ => s.E (T,x) i) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with a ha
    have he := species_shifted_electric_representation_before hs hm ha.1 (show 0<T-a by linarith [ha.2]) (by linarith) x i
    rw [show a+(T-a)=T by ring] at he
    rw [he]
    simp only [msElectricBoundary, mul_sub, Finset.sum_sub_distrib]
    ring
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds |>.symm
lemma continuousOn_msMagneticBoundary_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s)
    {T : ℝ} (hT : 0<T) (x : Vec) (i : Fin 3) :
    ContinuousOn (msMagneticBoundary σ s T x i) (Icc 0 (T/2)) := by
  have hc := hs.compact
  have hE : ContDiffOn ℝ ∞ s.E (Icc 0 T ×ˢ (univ : Set Vec)) := (hm T hT.le).2.1.mono (fun p hp => hp.1)
  have hB : ContDiffOn ℝ ∞ s.B (Icc 0 T ×ˢ (univ : Set Vec)) := (hm T hT.le).2.2.mono (fun p hp => hp.1)
  have hcurl := ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp_continuousOn
    (RVM.continuousOn_slab_curl hT (hE.of_le (by decide)))).neg
  have hfree := (RVM.continuousOn_freeWave_slab hT hB hcurl x i).mono
    (show Icc 0 (T/2) ⊆ Icc 0 T from fun a ha => ⟨ha.1,by linarith [ha.2]⟩)
  have hflux : ∀ b, ContinuousOn (fun a : ℝ => ∫ n : RVM.Sphere, (T-a)^2*RVM.dot n.1
      (RVM.retardedMagneticFlux (kernelSlice σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.sphereMeasure)) (Icc 0 (T/2)) := by
    intro b
    have hfl := RVM.continuousOn_magnetic_flux_boundary (s:=kernelSlice σ s b) (hs.f1 b)
      (sourceSlice_compact hc b) hT x i
    have hdot := (RVM.contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hfl)
    exact RVM.continuousOn_integral_sphere
      ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).pow 2).mul hdot)
  have hfl' := continuousOn_finset_sum Finset.univ (fun b _ => (hflux b).const_smul (σ.weight b))
  have hj := RVM.continuousOn_cone_boundary_comp hT (totalCurrent_continuous_slab_before hs hT.le) x
  have hterm (j k : Fin 3) := (((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).mul
    (((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).continuous.comp continuous_snd).continuousOn)).mul
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) k).continuous.comp_continuousOn hj)
  have hj' := RVM.continuousOn_integral_sphere ((hterm (RVM.curlA i) (RVM.curlB i)).sub (hterm (RVM.curlB i) (RVM.curlA i)))
  have hall := (hfree.sub (hfl'.const_smul ((4*Real.pi)⁻¹))).add (hj'.const_smul ((4*Real.pi)⁻¹))
  refine hall.congr (fun a _ => ?_)
  simp only [msMagneticBoundary, Pi.smul_apply, smul_eq_mul]
  rfl
theorem species_magnetic_physical_representation_before (hs : ClassicalUpTo σ s H) (hm : SmoothOnFiniteHorizons s)
    {T : ℝ} (hT : 0<T) (hTH : T<H) (x : Vec) (i : Fin 3) :
    s.B (T,x) i = msMagneticBoundary σ s T x i 0 +
      (4*Real.pi)⁻¹ * ∑ b, σ.weight b *
        (∫ z in ball (0:Vec) T, RVM.retardedMagneticDensity (kernelSlice σ s b) T x (x+z) i) := by
  have hc := hs.compact
  have hD : ∀ b, IntegrableOn (fun z => RVM.retardedMagneticDensity (kernelSlice σ s b) T x (x+z) i)
      (ball (0:Vec) T) := fun b =>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp
      (RVM.integrableOn_retardedMagneticDensity_le (s:=kernelSlice σ s b) (hs.f1 b)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.E1)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.B1) (sourceSlice_compact hc b) hT.le le_rfl x)
  have hsum := tendsto_finset_sum Finset.univ (fun b _ =>
    (RVM.integral_ball_radius_tendsto hT (hD b)).const_mul (σ.weight b))
  have hlim := (RVM.tendsto_right_of_continuousOn_Icc (show 0<T/2 by linarith)
    (continuousOn_msMagneticBoundary_before hs hm hT x i)).add (hsum.const_mul ((4*Real.pi)⁻¹))
  have heq : (fun a : ℝ => msMagneticBoundary σ s T x i a + (4*Real.pi)⁻¹ * ∑ b, σ.weight b *
      (∫ z in ball (0:Vec) (T-a), RVM.retardedMagneticDensity (kernelSlice σ s b) T x (x+z) i)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun _ => s.B (T,x) i) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with a ha
    have he := species_shifted_magnetic_representation_before hs hm ha.1 (show 0<T-a by linarith [ha.2]) (by linarith) x i
    rw [show a+(T-a)=T by ring] at he
    rw [he]
    simp only [msMagneticBoundary, mul_sub, Finset.sum_sub_distrib]
    ring
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds |>.symm
def msCutoff (τ H : ℝ) (s : Solution ι) : Solution ι :=
  ⟨fun b => RVM.upperTimeExtend τ H (s.f b), RVM.upperTimeExtend τ H s.E, RVM.upperTimeExtend τ H s.B⟩
omit [Fintype ι] in
lemma msCutoff_eq {τ t : ℝ} (hτH : τ < H) (ht : t ≤ τ) (s : Solution ι) :
    (∀ b z, (msCutoff τ H s).f b (t,z)=s.f b (t,z)) ∧
    (∀ x, (msCutoff τ H s).E (t,x)=s.E (t,x)) ∧
    (∀ x, (msCutoff τ H s).B (t,x)=s.B (t,x)) :=
  ⟨fun b => RVM.upperTimeExtend_eq hτH ht (s.f b), RVM.upperTimeExtend_eq hτH ht s.E,
    RVM.upperTimeExtend_eq hτH ht s.B⟩
lemma SmoothClassicalPrefix.msCutoff_smooth (hs : SmoothClassicalPrefix σ d s H) {τ : ℝ} (hτH : τ < H) :
    SmoothOnFiniteHorizons (msCutoff τ H s) := by
  intro T _hT
  exact ⟨fun b => (RVM.contDiffOn_upperTimeExtend hτH (hs.f_smooth b)).mono (fun _ hp => hp.1),
    (RVM.contDiffOn_upperTimeExtend hτH hs.E_smooth).mono (fun _ hp => hp.1),
    (RVM.contDiffOn_upperTimeExtend hτH hs.B_smooth).mono (fun _ hp => hp.1)⟩
lemma msCutoff_equations {τ : ℝ} (hτH : τ < H) (hs : EquationsBefore σ s H) :
    EquationsBefore σ (msCutoff τ H s) τ := by
  intro t ht htτ
  have hh := hs t ht (htτ.trans hτH)
  have hf (b : ι) (x v : Vec) := RVM.derivWithin_upperTimeExtend hτH htτ (s.f b) (x,v) (Ici 0)
  have hE (x : Vec) := RVM.derivWithin_upperTimeExtend hτH htτ s.E x (Ici 0)
  have hB (x : Vec) := RVM.derivWithin_upperTimeExtend hτH htτ s.B x (Ici 0)
  simp only [msCutoff]
  simp only [hf,hE,hB]
  simpa only [RVM.upperTimeExtend,RVM.upperTimeCut_one hτH htτ.le,one_smul] using hh
lemma SmoothClassicalPrefix.msCutoff_classicalUpTo (hs : SmoothClassicalPrefix σ d s H) {τ : ℝ}
    (hτH : τ < H) : ClassicalUpTo σ (msCutoff τ H s) τ := by
  refine ⟨fun b => (RVM.contDiffOn_upperTimeExtend hτH (hs.f_smooth b)).of_le (by decide),
    (RVM.contDiffOn_upperTimeExtend hτH hs.E_smooth).of_le (by decide),
    (RVM.contDiffOn_upperTimeExtend hτH hs.B_smooth).of_le (by decide),?_,
    msCutoff_equations hτH hs.equations⟩
  obtain ⟨K,hK,hk⟩ := hs.compact
  intro T _hT
  refine ⟨K,hK,?_⟩
  intro b t ht
  by_cases htH : t ≤ H
  · exact (tsupport_smul_subset_right (fun _ : Phase => RVM.upperTimeCut τ H t)
      (fun z => s.f b (t,z))).trans (hk b t ⟨ht.1,htH⟩)
  · simp only [msCutoff,RVM.upperTimeExtend,
      RVM.upperTimeCut_zero hτH (show (τ+H)/2 ≤ t by linarith),zero_smul]
    change tsupport (0 : Phase → ℝ) ⊆ K
    simp only [tsupport_zero,empty_subset]
lemma vec_of_components {F U : Vec} {g : ι → Vec} {c : ι → ℝ}
    (he : ∀ i : Fin 3, F i = U i + (4*Real.pi)⁻¹ * ∑ b, c b * g b i) :
    F = U + ∑ b, c b • ((4*Real.pi)⁻¹ • g b) := by
  ext i
  rw [he,PiLp.add_apply,vec_finsum_apply,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro b _
  simp only [PiLp.smul_apply,smul_eq_mul]; ring
theorem SmoothClassicalPrefix.ms_physical_vectors (hs : SmoothClassicalPrefix σ d s H) {t : ℝ}
    (ht : 0<t) (htH : t<H) (x : Vec) :
    (s.E (t,x)=msElectricBoundaryField σ (msDatumBoundarySolution d) t x + ∑ b, σ.weight b •
      ((4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, RVM.retardedElectricDensity (kernelSlice σ s b) t x (x+z))) ∧
    (s.B (t,x)=msMagneticBoundaryField σ (msDatumBoundarySolution d) t x + ∑ b, σ.weight b •
      ((4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, RVM.retardedMagneticDensity (kernelSlice σ s b) t x (x+z))) ∧
    (∀ b, IntegrableOn (fun z => RVM.retardedElectricDensity (kernelSlice σ s b) t x (x+z)) (ball (0:Vec) t)) ∧
    (∀ b, IntegrableOn (fun z => RVM.retardedMagneticDensity (kernelSlice σ s b) t x (x+z)) (ball (0:Vec) t)) := by
  let τ := (t+H)/2
  have htτ : t<τ := by dsimp [τ]; linarith
  have hτH : τ<H := by dsimp [τ]; linarith
  have hτ0 : 0≤τ := ht.le.trans htτ.le
  let a := msCutoff τ H s
  have ha : ClassicalUpTo σ a τ := hs.msCutoff_classicalUpTo hτH
  have ham : SmoothOnFiniteHorizons a := hs.msCutoff_smooth hτH
  have h0 := msCutoff_eq hτH hτ0 s
  have hf0 : ∀ b z, a.f b (0,z)=(msDatumBoundarySolution d).f b (0,z) := fun b z =>
    (h0.1 b z).trans (hs.initial_f b z)
  have hE0 : ∀ x, a.E (0,x)=(msDatumBoundarySolution d).E (0,x) := fun x => (h0.2.1 x).trans (hs.initial_E x)
  have hB0 : ∀ x, a.B (0,x)=(msDatumBoundarySolution d).B (0,x) := fun x => (h0.2.2 x).trans (hs.initial_B x)
  have hdens (b : ι) (z : Vec) :
      RVM.retardedElectricDensity (kernelSlice σ a b) t x (x+z)=RVM.retardedElectricDensity (kernelSlice σ s b) t x (x+z) := by
    have hh := msCutoff_eq hτH ((sub_le_self t (norm_nonneg (x-(x+z)))).trans htτ.le) s
    unfold RVM.retardedElectricDensity
    simp only [RVM.coneRadius,kernelSlice,hh.1,hh.2.1,hh.2.2,a]
  have hmdens (b : ι) (z : Vec) :
      RVM.retardedMagneticDensity (kernelSlice σ a b) t x (x+z)=RVM.retardedMagneticDensity (kernelSlice σ s b) t x (x+z) := by
    simp only [RVM.retardedMagneticDensity,hdens]
  have hie (b : ι) := RVM.integrableOn_retardedElectricDensity_le (s:=kernelSlice σ a b) (ha.f1 b)
    ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
    (sourceSlice_compact ha.compact b) ht.le le_rfl x
  have hib (b : ι) := RVM.integrableOn_retardedMagneticDensity_le (s:=kernelSlice σ a b) (ha.f1 b)
    ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
    (sourceSlice_compact ha.compact b) ht.le le_rfl x
  have hproj : ∀ (F : Vec → Vec) (hF : IntegrableOn F (ball (0:Vec) t)) (k : Fin 3),
      (∫ z in ball (0:Vec) t, F z) k = ∫ z in ball (0:Vec) t, F z k := fun F hF k =>
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) k).integral_comp_comm hF).symm
  have hEa := vec_of_components (F:=a.E (t,x)) (U:=msElectricBoundaryField σ (msDatumBoundarySolution d) t x)
    (g:=fun b => ∫ z in ball (0:Vec) t, RVM.retardedElectricDensity (kernelSlice σ a b) t x (x+z)) (c:=σ.weight)
    (fun i => by
      rw [species_electric_physical_representation_before ha ham ht htτ x i,
        msElectricBoundary_initial_congr hf0 hE0 hB0 ht x i]
      simp only [msElectricBoundaryField, hproj _ (hie _)])
  have hBa := vec_of_components (F:=a.B (t,x)) (U:=msMagneticBoundaryField σ (msDatumBoundarySolution d) t x)
    (g:=fun b => ∫ z in ball (0:Vec) t, RVM.retardedMagneticDensity (kernelSlice σ a b) t x (x+z)) (c:=σ.weight)
    (fun i => by
      rw [species_magnetic_physical_representation_before ha ham ht htτ x i,
        msMagneticBoundary_initial_congr hf0 hE0 hB0 ht x i]
      simp only [msMagneticBoundaryField, hproj _ (hib _)])
  have hte := msCutoff_eq hτH htτ.le s
  rw [hte.2.1 x] at hEa
  rw [hte.2.2 x] at hBa
  simp only [hdens] at hEa hie
  simp only [hmdens] at hBa hib
  exact ⟨hEa,hBa,hie,hib⟩
end
end OAI.RVMS
end
section

namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
omit [Fintype ι] in
lemma norm_iteratedFDeriv_wsum {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype ι]
    (w : ι → ℝ) {g : ι → U → ℝ} (hg : ∀ b, ContDiff ℝ ∞ (g b)) (k : ℕ) (x : U) :
    ‖iteratedFDeriv ℝ k (fun y => ∑ b, w b * g b y) x‖ ≤ ∑ b, |w b| * ‖iteratedFDeriv ℝ k (g b) x‖ := by
  have h : ∀ b ∈ (Finset.univ : Finset ι), ContDiff ℝ k (fun y => w b * g b y) :=
    fun b _ => (contDiff_const.mul (hg b)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_sum h, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hh := RVM.norm_iteratedFDeriv_const_smul (hg b) k (w b) x
  simp only [smul_eq_mul, Real.norm_eq_abs] at hh
  rw [hh]
def signedDensity (σ : Species ι) (d : Datum ι) : Phase → ℝ := fun z => ∑ b, σ.weight b * d.f₀ b z
lemma signedDensity_smooth (hd : Admissible σ d) : ContDiff ℝ ∞ (signedDensity σ d) :=
  ContDiff.sum fun b _ => contDiff_const.mul (hd.1 b)
lemma signedDensity_compact (hd : Admissible σ d) : HasCompactSupport (signedDensity σ d) := by
  refine HasCompactSupport.intro (isCompact_iUnion fun b => hd.2.1 b) ?_
  intro z hz
  simp only [mem_iUnion, not_exists] at hz
  exact Finset.sum_eq_zero fun b _ => by
    rw [image_eq_zero_of_notMem_tsupport (hz b), mul_zero]
lemma slice_integrable (hd : Admissible σ d) (b : ι) (y : Vec) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {w : Vec → W} (hw : Continuous w) :
    Integrable (fun v => d.f₀ b (y,v) • w v) :=
  RVM.datum_velocity_integrable (hd.1 b).continuous (hd.2.1 b) (H:=fun p => w p.2)
    (hw.comp continuous_snd).continuousOn y (RVM.basis 0)
    (by change ‖(PiLp.single 2 0 (1:ℝ) : Vec)‖=1; simp)
lemma totalRho_datum (hd : Admissible σ d) (y : Vec) :
    totalRho σ (msDatumBoundarySolution d) (0,y) = RVM.rho (signedDensity σ d) y := by
  have hi (b : ι) : Integrable (fun v => σ.weight b * d.f₀ b (y,v)) := by
    simpa only [smul_eq_mul, mul_one] using (slice_integrable hd b y (w:=fun _ => (1:ℝ)) continuous_const).const_mul (σ.weight b)
  simp only [totalRho, msDatumBoundarySolution, RVM.rho, signedDensity]
  rw [integral_finset_sum _ (fun b _ => hi b)]
  exact Finset.sum_congr rfl fun b _ => (integral_const_mul _ _).symm
lemma totalCurrent_datum (hd : Admissible σ d) (y : Vec) :
    totalCurrent σ (msDatumBoundarySolution d) (0,y) = RVM.current (signedDensity σ d) y := by
  have hi (b : ι) : Integrable (fun v => (σ.weight b * d.f₀ b (y,v)) • RVM.velocity v) := by
    refine ((slice_integrable hd b y (RVM.contDiff_velocity (k:=1)).continuous).smul (σ.weight b)).congr (Eventually.of_forall fun v => ?_)
    simp [smul_smul]
  simp only [totalCurrent, msDatumBoundarySolution, RVM.current, signedDensity, Finset.sum_smul]
  rw [integral_finset_sum _ (fun b _ => hi b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_smul]; congr 1; funext v; rw [smul_smul]
lemma signed_current_eq_integral (hd : Admissible σ d) (x : Vec) (j : Fin 3) :
    RVM.current (signedDensity σ d) x j = ∫ v, signedDensity σ d (x,v) * velocity v j := by
  have hi := RVM.datum_velocity_integrable (signedDensity_smooth hd).continuous (signedDensity_compact hd)
    (((RVM.contDiff_velocity (k:=1)).continuous.comp continuous_snd).continuousOn)
    x (RVM.basis 0) (by change ‖(PiLp.single 2 0 (1:ℝ) : Vec)‖=1; simp)
  exact RVM.integral_vec_apply hi j
lemma signed_waveCurrent (hd : Admissible σ d) (t : ℝ) (x : Vec) (i : Fin 3) :
    RVM.datumWeightedSphere (signedDensity σ d) (fun p => velocity p.2 i) (t,x) =
      RVM.waveK (fun y => RVM.current (signedDensity σ d) y i) (t,x) := by
  simp only [RVM.datumWeightedSphere, RVM.waveK, RVM.sphereSum, integral_const_mul,
    signed_current_eq_integral hd]
lemma signed_magneticMoment (hd : Admissible σ d) (t : ℝ) (x : Vec) (i : Fin 3) :
    RVM.datumWeightedSphere (signedDensity σ d) (fun p => p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
      p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i)) (t,x)=
      (4*Real.pi)⁻¹*(∫ a : RVM.Sphere,
        t*a.1 (RVM.curlA i)*RVM.current (signedDensity σ d) (x+t • a.1) (RVM.curlB i)-
        t*a.1 (RVM.curlB i)*RVM.current (signedDensity σ d) (x+t • a.1) (RVM.curlA i) ∂(RVM.sphereMeasure)) := by
  unfold RVM.datumWeightedSphere
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi (j : Fin 3) : Integrable (fun v => signedDensity σ d (x+t • a.1,v)*velocity v j) := by
    exact RVM.datum_velocity_integrable (signedDensity_smooth hd).continuous (signedDensity_compact hd)
      (((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).continuous.comp
        ((RVM.contDiff_velocity (k:=1)).continuous.comp continuous_snd)).continuousOn)
      (x+t • a.1) a.1 (RVM.sphere_norm a)
  simp_rw [mul_sub,show ∀ j k : Fin 3, ∀ v : Vec, signedDensity σ d (x+t • a.1,v)*(a.1 j*velocity v k)=
    a.1 j*(signedDensity σ d (x+t • a.1,v)*velocity v k) by intros; ring]
  rw [integral_sub ((hi _).const_mul _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    signed_current_eq_integral hd,signed_current_eq_integral hd]
  ring
lemma electric_flux_sum (hd : Admissible σ d) (t : ℝ) (ht : 0<t) (x : Vec) (i : Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.retardedElectricFlux (kernelSlice σ (msDatumBoundarySolution d) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)) =
    ∑ b, σ.weight b * RVM.datumWeightedSphere (d.f₀ b)
      (fun p => RVM.dot p.1 (RVM.datumElectricFluxKernel i (-p.1,p.2))) (t,x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let ds : RVM.Datum := ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb : (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.retardedElectricFlux (kernelSlice σ (msDatumBoundarySolution d) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)) =
      RVM.datumWeightedSphere (d.f₀ b) (fun p => RVM.dot p.1 (RVM.datumElectricFluxKernel i (-p.1,p.2))) (t,x) := by
    change (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.retardedElectricFlux (RVM.datumBoundarySolution ds) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)) = _
    simp_rw [RVM.datum_initial_electric_flux_normalised ds i ht]
    rw [RVM.datumWeightedSphere_flux (hd.1 b).continuous (hd.2.1 b) (RVM.continuousOn_datumElectricFluxKernel i)]
  rw [← hb]; ring
lemma magnetic_flux_sum (hd : Admissible σ d) (t : ℝ) (ht : 0<t) (x : Vec) (i : Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.retardedMagneticFlux (kernelSlice σ (msDatumBoundarySolution d) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)) =
    ∑ b, σ.weight b * RVM.datumWeightedSphere (d.f₀ b)
      (fun p => RVM.dot p.1 (RVM.datumMagneticFluxKernel i (-p.1,p.2))) (t,x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let ds : RVM.Datum := ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb : (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.retardedMagneticFlux (kernelSlice σ (msDatumBoundarySolution d) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)) =
      RVM.datumWeightedSphere (d.f₀ b) (fun p => RVM.dot p.1 (RVM.datumMagneticFluxKernel i (-p.1,p.2))) (t,x) := by
    change (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.retardedMagneticFlux (RVM.datumBoundarySolution ds) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)) = _
    simp_rw [RVM.datum_initial_magnetic_flux_normalised ds i ht]
    rw [RVM.datumWeightedSphere_flux (hd.1 b).continuous (hd.2.1 b) (RVM.continuousOn_datumMagneticFluxKernel i)]
  rw [← hb]; ring
end
end OAI.RVMS
end
section

namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma kernel_volterra_norm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {F : Vec → W} {t C : ℝ} (ht : 0≤t) (_ : 0≤C)
    (hF : IntegrableOn F (ball (0:Vec) t)) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ z, 0<‖z‖ → ‖z‖≤t → ‖F z‖≤C*g (t-‖z‖)/‖z‖^2) :
    ‖∫ z in ball (0:Vec) t, F z‖≤(4*Real.pi)*C*(∫ u in Icc (0:ℝ) t, g u) := by
  rw [integral_ball_polar_flip hF]
  have hr : IntegrableOn (fun r => C*g (t-r)) (Ioo (0:ℝ) t) :=
    ((continuous_const.mul (hg.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hin (a : Sphere) : ‖∫ r in Ioo (0:ℝ) t, r^2 • F (-(r • a.1))‖ ≤
      C*(∫ u in Icc (0:ℝ) t, g u) := by
    have hh := norm_integral_le_of_norm_le hr (f:=fun r => r^2 • F (-(r • a.1))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have he : ‖-(r • a.1)‖=r := by
        rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,sphere_norm,mul_one]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
      have hh := hb (-(r • a.1)) (by simpa only [he] using hr.1) (by simpa only [he] using hr.2.le)
      rw [he] at hh
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg r)).trans_eq (by field_simp [ne_of_gt hr.1]))
    apply hh.trans_eq
    rw [←integral_Icc_eq_integral_Ioo,integral_const_mul,integral_Icc_sub g ht]
  have hh := norm_integral_le_of_norm_le_const (μ:=sphereMeasure) (Filter.Eventually.of_forall hin)
  simpa only [sphere_area,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hh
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
local instance {α : Type*} [MeasureSpace α] {p : α → Prop} : MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
section SphereJets
local instance : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
lemma freeWave_derivative_bound_horizon {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (n : ℕ) (H : ℝ) {C : ℝ} (hC : 0≤C)
    (hg0 : ∀ x, ‖iteratedFDeriv ℝ n g x‖≤C)
    (hg1 : ∀ x, ‖iteratedFDeriv ℝ (n+1) g x‖≤C)
    (hh0 : ∀ x, ‖iteratedFDeriv ℝ n h x‖≤C)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) (x : Vec) :
    ‖iteratedFDeriv ℝ n (fun y => freeWave g h (t,y)) x‖≤(1+2*H)*C := by
  let A : Sphere → Vec → ℝ := fun a y => g (y+t • a.1)
  let B : Sphere → Vec → ℝ := fun a y => fderiv ℝ g (y+t • a.1) a.1
  let D : Sphere → Vec → ℝ := fun a y => h (y+t • a.1)
  have hA : SmoothCompactFamily A := SmoothCompactFamily.ofJoint
    (hg.comp (contDiff_snd.add ((contDiff_const (c:=t)).smul contDiff_fst))) continuous_subtype_val
  have hB : SmoothCompactFamily B := SmoothCompactFamily.ofJoint
    (((hg.fderiv_right (m:=∞) (by simp)).comp (contDiff_snd.add ((contDiff_const (c:=t)).smul contDiff_fst))).clm_apply
      contDiff_fst) continuous_subtype_val
  have hD : SmoothCompactFamily D := SmoothCompactFamily.ofJoint
    (hh.comp (contDiff_snd.add ((contDiff_const (c:=t)).smul contDiff_fst))) continuous_subtype_val
  have ha := sphere_average_derivative_bound hA n (fun a y => by
    dsimp only [A]; rw [iteratedFDeriv_comp_add_right]; exact hg0 _) x
  have hd := sphere_average_derivative_bound hD n (fun a y => by
    dsimp only [D]; rw [iteratedFDeriv_comp_add_right]; exact hh0 _) x
  have hb := sphere_average_derivative_bound hB n (fun a y => by
    change ‖iteratedFDeriv ℝ n (fun z => (fun w => fderiv ℝ g w a.1) (z+t • a.1)) y‖≤C
    rw [iteratedFDeriv_comp_add_right (f:=fun w => fderiv ℝ g w a.1) n (t • a.1) y]
    have hh' := norm_iteratedFDeriv_clm_apply_const (x:=y+t • a.1)
      (hg.fderiv_right (m:=∞) (by simp)).contDiffAt (by exact_mod_cast le_top : (n:ℕ∞ω)≤∞)
      (c:=a.1)
    rw [sphere_norm a,one_mul,norm_iteratedFDeriv_fderiv] at hh'
    exact hh'.trans (hg1 _)) x
  let a : Vec → ℝ := fun y => (4*Real.pi)⁻¹ • ∫ u, A u y ∂sphereMeasure
  let b : Vec → ℝ := fun y => (4*Real.pi)⁻¹ • ∫ u, B u y ∂sphereMeasure
  let c : Vec → ℝ := fun y => (4*Real.pi)⁻¹ • ∫ u, D u y ∂sphereMeasure
  have has : ContDiff ℝ ∞ a := (contDiff_integral_smoothFamily sphereMeasure hA).const_smul _
  have hbs : ContDiff ℝ ∞ b := (contDiff_integral_smoothFamily sphereMeasure hB).const_smul _
  have hcs : ContDiff ℝ ∞ c := (contDiff_integral_smoothFamily sphereMeasure hD).const_smul _
  have he : (fun y => freeWave g h (t,y))=(fun y => a y+t • b y+t • c y) := by
    funext y
    rw [freeWave_sphere hg]
    simp only [a,b,c,A,B,D,smul_eq_mul]
    ring
  rw [he]
  have hb' : ‖iteratedFDeriv ℝ n (fun y => t • b y) x‖≤t*C := by
    rw [iteratedFDeriv_const_smul_apply' ((hbs.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
      Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left hb ht.1
  have hc' : ‖iteratedFDeriv ℝ n (fun y => t • c y) x‖≤t*C := by
    rw [iteratedFDeriv_const_smul_apply' ((hcs.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
      Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left hd ht.1
  exact (norm_iteratedFDeriv_add_le (has.add (hbs.const_smul t)) (hcs.const_smul t) n x).trans
    ((add_le_add ((norm_iteratedFDeriv_add_le has (hbs.const_smul t) n x).trans
      (add_le_add ha hb')) hc').trans (by nlinarith [ht.2]))
end SphereJets
lemma BoundedSmooth.freeWave_coordinate_jets_horizon {E B : Vec → Vec}
    (hE : BoundedSmooth E) (hB : BoundedSmooth B) (H : ℝ) (hH : 0≤H) (n : ℕ) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc (0:ℝ) H, ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => freeWave (fun z => E z i) (fun z => curl B z i) (t,y)) x‖≤C ∧
      ‖iteratedFDeriv ℝ n (fun y => freeWave (fun z => B z i) (fun z => -curl E z i) (t,y)) x‖≤C := by
  obtain ⟨A,hA⟩ := hE.2 n
  obtain ⟨D,hD⟩ := hE.2 (n+1)
  obtain ⟨K,hK⟩ := hB.2 n
  obtain ⟨L,hL⟩ := hB.2 (n+1)
  let C := max A 0+2*max D 0+max K 0+2*max L 0
  have hC : 0≤C := by dsimp [C]; positivity
  have hAC : A≤C := by dsimp [C]; linarith [le_max_left A 0,le_max_right D 0,le_max_right K 0,le_max_right L 0]
  have hDC : 2*D≤C := by dsimp [C]; linarith [le_max_left D 0,le_max_right A 0,le_max_right K 0,le_max_right L 0]
  have hKC : K≤C := by dsimp [C]; linarith [le_max_left K 0,le_max_right D 0,le_max_right A 0,le_max_right L 0]
  have hLC : 2*L≤C := by dsimp [C]; linarith [le_max_left L 0,le_max_right D 0,le_max_right K 0,le_max_right A 0]
  have hD0 : 0≤D := (norm_nonneg _).trans (hD 0)
  have hL0 : 0≤L := (norm_nonneg _).trans (hL 0)
  have hp : ContDiff ℝ ∞ (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff
  refine ⟨(1+2*H)*C,by positivity,?_⟩
  intro t ht x
  constructor
  · apply freeWave_derivative_bound_horizon (hp.comp hE.1) (hp.comp (contDiff_curl hB.1)) n H hC
      (fun y => (norm_iteratedFDeriv_coordinate hE.1 n y i).trans ((hA y).trans hAC))
      (fun y => (norm_iteratedFDeriv_coordinate hE.1 (n+1) y i).trans ((hD y).trans (by linarith)))
      (fun y => (norm_iteratedFDeriv_curl_coordinate hB.1 n y i).trans
        ((mul_le_mul_of_nonneg_left (hL y) (by norm_num)).trans hLC)) ht x
  · apply freeWave_derivative_bound_horizon (hp.comp hB.1) (hp.comp (contDiff_curl hE.1) |>.neg) n H hC
      (fun y => (norm_iteratedFDeriv_coordinate hB.1 n y i).trans ((hK y).trans hKC))
      (fun y => (norm_iteratedFDeriv_coordinate hB.1 (n+1) y i).trans ((hL y).trans (by linarith))) _ ht x
    intro y
    change ‖iteratedFDeriv ℝ n (-(fun z => curl E z i)) y‖≤C
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact (norm_iteratedFDeriv_curl_coordinate hE.1 n y i).trans
      ((mul_le_mul_of_nonneg_left (hD y) (by norm_num)).trans hDC)
lemma datumWeightedSphere_smooth_bound_horizon {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {H : Vec × Vec → ℝ}
    (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)) (n : ℕ) (T : ℝ) (hT : 0≤T) :
    ContDiff ℝ ∞ (datumWeightedSphere f H) ∧ ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc (0:ℝ) T, ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => datumWeightedSphere f H (t,y)) x‖≤C := by
  obtain ⟨P,hP⟩ := (hc.image continuous_snd).isBounded.exists_norm_le
  have hzero (x v : Vec) (hv : v∉closedBall (0:Vec) P) : f (x,v)=0 := by
    by_contra hne
    exact hv (mem_closedBall_zero_iff.mpr (hP v ⟨(x,v),subset_tsupport _ hne,rfl⟩))
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (closedBall (0:Vec) P) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure (volume : Measure (closedBall (0:Vec) P)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  let α := Sphere × closedBall (0:Vec) P
  let μ : Measure α := sphereMeasure.prod volume
  let c : α → ℝ := fun a => H (a.1.1,a.2.1)
  let F : α → (ℝ × Vec) → ℝ := fun a p => f (p.2+p.1 • a.1.1,a.2.1)
  have hcc : Continuous c := hH.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun a => ⟨a.1.2,mem_univ _⟩)
  have hF : SmoothCompactFamily F := SmoothCompactFamily.ofJoint
    (hf.comp ((contDiff_snd.snd.add (contDiff_snd.fst.smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hG := hF.const_smul hcc
  have he : datumWeightedSphere f H=(fun p : ℝ × Vec => (4*Real.pi)⁻¹*p.1*(∫ a, c a*F a p ∂μ)) := by
    funext p
    have hint : Integrable (fun a : α => c a*F a p) μ :=
      (hcc.mul (hF.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi : (∫ a : α, c a*F a p ∂μ)=
        ∫ a : Sphere, ∫ v : Vec, f (p.2+p.1 • a.1,v)*H (a.1,v) ∂volume ∂sphereMeasure := by
      rw [show μ=sphereMeasure.prod volume from rfl,integral_prod _ hint]
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        dsimp only [c,F]
        rw [integral_subtype measurableSet_closedBall (fun v => H (a.1,v)*f (p.2+p.1 • a.1,v))]
        have hz : (∫ v in closedBall (0:Vec) P, H (a.1,v)*f (p.2+p.1 • a.1,v))=
            ∫ v : Vec, H (a.1,v)*f (p.2+p.1 • a.1,v) := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro v hv
          rw [hzero _ _ hv,mul_zero]
        rw [hz]
        apply integral_congr_ae
        exact ae_of_all _ (fun v => mul_comm _ _))
    rw [hi]
    simp only [datumWeightedSphere,integral_const_mul]
    ring
  have hs : ContDiff ℝ ∞ (datumWeightedSphere f H) := by
    rw [he]
    exact (contDiff_const.mul contDiff_fst).mul (contDiff_integral_smoothFamily μ hG)
  refine ⟨hs,?_⟩
  obtain ⟨D,hD,hd⟩ := smooth_compact_jets_bound hf hc n
  obtain ⟨L,hL⟩ := hcc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  let C := max L 0
  have hC : 0≤C := le_max_right _ _
  have hcB (a : α) : |c a|≤C := (hL a).trans (le_max_left _ _)
  refine ⟨(4*Real.pi)⁻¹*(T*(μ.real univ*(C*D))),by positivity,?_⟩
  intro t ht x
  have hFt : SmoothCompactFamily (fun a : α => fun y : Vec => f (y+t • a.1.1,a.2.1)) :=
    SmoothCompactFamily.ofJoint
      (hf.comp ((contDiff_snd.add ((contDiff_const (c:=t)).smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hGt := hFt.const_smul hcc
  have hj := norm_iteratedFDeriv_integral_le μ n hGt x
  have hb (a : α) : ‖iteratedFDeriv ℝ n (fun y => c a*f (y+t • a.1.1,a.2.1)) x‖≤C*D := by
    rw [show (fun y => c a*f (y+t • a.1.1,a.2.1))=(fun y => c a • (fun z => f (z,a.2.1)) (y+t • a.1.1)) from rfl,
      iteratedFDeriv_const_smul_apply' (((hFt.1 a).of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
      Real.norm_eq_abs,iteratedFDeriv_comp_add_right (f:=fun z => f (z,a.2.1)) n (t • a.1.1) x]
    exact mul_le_mul (hcB a) ((norm_iteratedFDeriv_phase_slice hf n _ _).trans (hd n le_rfl _))
      (norm_nonneg _) hC
  have hint : Integrable (fun a => ‖iteratedFDeriv ℝ n (fun y => c a • f (y+t • a.1.1,a.2.1)) x‖) μ :=
    ((hGt.2 n).comp (continuous_const.prodMk continuous_id)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hij := hj.trans (integral_mono hint (integrable_const (C*D)) hb)
  simp only [integral_const,smul_eq_mul] at hij
  have hej : (fun y => datumWeightedSphere f H (t,y))=
      (fun y => ((4*Real.pi)⁻¹*t) • (∫ a, c a • f (y+t • a.1.1,a.2.1) ∂μ)) := by
    funext y
    rw [he]
    rfl
  rw [hej,iteratedFDeriv_const_smul_apply' (((contDiff_integral_smoothFamily μ hGt).of_le
    (by exact_mod_cast le_top)).contDiffAt),norm_smul,Real.norm_of_nonneg (mul_nonneg (by positivity) ht.1 : 0≤(4*Real.pi)⁻¹*t)]
  exact (mul_le_mul_of_nonneg_left hij (mul_nonneg (by positivity) ht.1)).trans (by
    have hn : 0≤μ.real univ*(C*D) := by positivity
    calc
      _ = (4*Real.pi)⁻¹*(t*(μ.real univ*(C*D))) := by ring
      _ ≤ (4*Real.pi)⁻¹*(T*(μ.real univ*(C*D))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 hn) (by positivity))
end RVM
end
end OAI
end
section

namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
lemma electricConeBoundary_datum_jets_horizon (hd : Admissible σ d) (T : ℝ) (hT : 0≤T) (k : ℕ) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈Ioc (0:ℝ) T,
      ContDiff ℝ ∞ (fun x => msElectricBoundary σ (msDatumBoundarySolution d) t x i 0) ∧
      ∀ x, ‖iteratedFDeriv ℝ k (fun y => msElectricBoundary σ (msDatumBoundarySolution d) t y i 0) x‖≤C := by
  have hp (j : Fin 3) : ContDiff ℝ ∞ (fun v : Vec => v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩ := RVM.BoundedSmooth.freeWave_coordinate_jets_horizon hd.2.2.2.1 hd.2.2.2.2.1 T hT k i
  choose hFs B hB hflux using fun b => RVM.datumWeightedSphere_smooth_bound_horizon (hd.1 b) (hd.2.1 b)
    (RVM.continuousOn_fluxWeight (RVM.continuousOn_datumElectricFluxKernel i)) k T hT
  obtain ⟨hRs,D,hD,hrho⟩ := RVM.datumWeightedSphere_smooth_bound_horizon (signedDensity_smooth hd) (signedDensity_compact hd)
    (((hp i).continuous.comp continuous_fst).continuousOn) k T hT
  obtain ⟨hJs,L,hL,hcurrent⟩ := RVM.datumWeightedSphere_smooth_bound_horizon (signedDensity_smooth hd) (signedDensity_compact hd)
    (((hp i).continuous.comp ((RVM.contDiff_velocity (k:=1)).continuous.comp continuous_snd)).continuousOn) k T hT
  let a := RVM.freeWave (fun y => d.E₀ y i) (fun y => RVM.curl d.B₀ y i)
  let F := fun b => RVM.datumWeightedSphere (d.f₀ b) (fun p => RVM.dot p.1 (RVM.datumElectricFluxKernel i (-p.1,p.2)))
  let c := RVM.datumWeightedSphere (signedDensity σ d) (fun p => p.1 i)
  let e := RVM.datumWeightedSphere (signedDensity σ d) (fun p => velocity p.2 i)
  let ds : RVM.Datum := ⟨signedDensity σ d,d.E₀,d.B₀⟩
  have has : ContDiff ℝ ∞ a := RVM.contDiff_freeWave ((hp i).comp hd.2.2.2.1.1)
    ((hp i).comp (RVM.contDiff_curl hd.2.2.2.2.1.1))
  refine ⟨A+∑ b, |σ.weight b| * B b+D+L,by have := Finset.sum_nonneg fun b (_ : b∈Finset.univ) => mul_nonneg (abs_nonneg (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq : (fun x => msElectricBoundary σ (msDatumBoundarySolution d) t x i 0)=
      (fun x => a (t,x)-(∑ b, σ.weight b * F b (t,x))-c (t,x)-e (t,x)) := by
    funext x
    simp only [msElectricBoundary,sub_zero]
    rw [electric_flux_sum hd t ht.1 x i]
    simp_rw [totalRho_datum hd, totalCurrent_datum hd]
    rw [← RVM.datumWeightedSphere_rho ds, ← signed_waveCurrent hd]
    rfl
  rw [heq]
  have ha := has.comp ((contDiff_const (c:=t)).prodMk contDiff_id)
  have hb (b : ι) := (hFs b).comp ((contDiff_const (c:=t)).prodMk contDiff_id)
  have hs : ContDiff ℝ ∞ (fun y => ∑ b, σ.weight b * F b (t,y)) := ContDiff.sum fun b _ => contDiff_const.mul (hb b)
  have hc := hRs.comp ((contDiff_const (c:=t)).prodMk contDiff_id)
  have he := hJs.comp ((contDiff_const (c:=t)).prodMk contDiff_id)
  refine ⟨((ha.sub hs).sub hc).sub he,?_⟩
  intro x
  have hsum := (norm_iteratedFDeriv_wsum σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs_nonneg _))
  exact (RVM.norm_iteratedFDeriv_sub_le ((ha.sub hs).sub hc) he k x).trans (add_le_add
    ((RVM.norm_iteratedFDeriv_sub_le (ha.sub hs) hc k x).trans (add_le_add
      ((RVM.norm_iteratedFDeriv_sub_le ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).1 hsum))
        (hrho t ⟨ht.1.le,ht.2⟩ x))) (hcurrent t ⟨ht.1.le,ht.2⟩ x))
lemma magneticConeBoundary_datum_jets_horizon (hd : Admissible σ d) (T : ℝ) (hT : 0≤T) (k : ℕ) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈Ioc (0:ℝ) T,
      ContDiff ℝ ∞ (fun x => msMagneticBoundary σ (msDatumBoundarySolution d) t x i 0) ∧
      ∀ x, ‖iteratedFDeriv ℝ k (fun y => msMagneticBoundary σ (msDatumBoundarySolution d) t y i 0) x‖≤C := by
  have hp (j : Fin 3) : ContDiff ℝ ∞ (fun v : Vec => v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩ := RVM.BoundedSmooth.freeWave_coordinate_jets_horizon hd.2.2.2.1 hd.2.2.2.2.1 T hT k i
  choose hFs B hB hflux using fun b => RVM.datumWeightedSphere_smooth_bound_horizon (hd.1 b) (hd.2.1 b)
    (RVM.continuousOn_fluxWeight (RVM.continuousOn_datumMagneticFluxKernel i)) k T hT
  obtain ⟨hRs,D,hD,hmoment⟩ := RVM.datumWeightedSphere_smooth_bound_horizon (signedDensity_smooth hd) (signedDensity_compact hd)
    ((RVM.continuous_datumMagneticMoment i).continuousOn) k T hT
  let a := RVM.freeWave (fun y => d.B₀ y i) (fun y => -RVM.curl d.E₀ y i)
  let F := fun b => RVM.datumWeightedSphere (d.f₀ b) (fun p => RVM.dot p.1 (RVM.datumMagneticFluxKernel i (-p.1,p.2)))
  let c := RVM.datumWeightedSphere (signedDensity σ d) (fun p => p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
    p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i))
  have has : ContDiff ℝ ∞ a := RVM.contDiff_freeWave ((hp i).comp hd.2.2.2.2.1.1)
    (((hp i).comp (RVM.contDiff_curl hd.2.2.2.1.1)).neg)
  refine ⟨A+∑ b, |σ.weight b| * B b+D,by have := Finset.sum_nonneg fun b (_ : b∈Finset.univ) => mul_nonneg (abs_nonneg (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq : (fun x => msMagneticBoundary σ (msDatumBoundarySolution d) t x i 0)=
      (fun x => a (t,x)-(∑ b, σ.weight b * F b (t,x))+c (t,x)) := by
    funext x
    simp only [msMagneticBoundary,sub_zero]
    rw [magnetic_flux_sum hd t ht.1 x i]
    simp_rw [totalCurrent_datum hd]
    rw [← signed_magneticMoment hd]
    rfl
  rw [heq]
  have ha := has.comp ((contDiff_const (c:=t)).prodMk contDiff_id)
  have hb (b : ι) := (hFs b).comp ((contDiff_const (c:=t)).prodMk contDiff_id)
  have hs : ContDiff ℝ ∞ (fun y => ∑ b, σ.weight b * F b (t,y)) := ContDiff.sum fun b _ => contDiff_const.mul (hb b)
  have hc := hRs.comp ((contDiff_const (c:=t)).prodMk contDiff_id)
  refine ⟨(ha.sub hs).add hc,?_⟩
  intro x
  have hsum := (norm_iteratedFDeriv_wsum σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs_nonneg _))
  exact (RVM.norm_iteratedFDeriv_add_le (ha.sub hs) hc k x).trans (add_le_add
    ((RVM.norm_iteratedFDeriv_sub_le ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).2 hsum))
    (hmoment t ⟨ht.1.le,ht.2⟩ x))
lemma datum_boundary_global_jets_horizon (hd : Admissible σ d) (T : ℝ) (hT : 0≤T) (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧
      (∀ x, ‖iteratedFDeriv ℝ k d.E₀ x‖≤C ∧ ‖iteratedFDeriv ℝ k d.B₀ x‖≤C) ∧
      ∀ t∈Ioc (0:ℝ) T,
        (ContDiff ℝ ∞ (msElectricBoundaryField σ (msDatumBoundarySolution d) t) ∧
          ContDiff ℝ ∞ (msMagneticBoundaryField σ (msDatumBoundarySolution d) t)) ∧
        ∀ x, ‖iteratedFDeriv ℝ k (msElectricBoundaryField σ (msDatumBoundarySolution d) t) x‖≤C ∧
          ‖iteratedFDeriv ℝ k (msMagneticBoundaryField σ (msDatumBoundarySolution d) t) x‖≤C := by
  choose CE hCE he using electricConeBoundary_datum_jets_horizon hd T hT k
  choose CB hCB hb using magneticConeBoundary_datum_jets_horizon hd T hT k
  obtain ⟨D,hD⟩ := hd.2.2.2.1.2 k
  obtain ⟨L,hL⟩ := hd.2.2.2.2.1.2 k
  let C := max D 0+max L 0+∑ i, (CE i+CB i)
  have hC : 0≤C := add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (Finset.sum_nonneg (fun i _ => add_nonneg (hCE i) (hCB i)))
  have hEC (i) : CE i≤C := by
    have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [le_max_right D 0,le_max_right L 0,hCB i]
  have hBC (i) : CB i≤C := by
    have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [le_max_right D 0,le_max_right L 0,hCE i]
  refine ⟨3*C,by positivity,?_,?_⟩
  · intro x
    have hS : 0≤∑ i, (CE i+CB i) := Finset.sum_nonneg (fun i _ => add_nonneg (hCE i) (hCB i))
    constructor
    · exact (hD x).trans (by dsimp [C]; linarith [le_max_left D 0,le_max_right L 0])
    · exact (hL x).trans (by dsimp [C]; linarith [le_max_left L 0,le_max_right D 0])
  · intro t ht
    have hes : ContDiff ℝ ∞ (msElectricBoundaryField σ (msDatumBoundarySolution d) t) :=
      contDiff_euclidean.mpr (fun i => (he i t ht).1)
    have hbs : ContDiff ℝ ∞ (msMagneticBoundaryField σ (msDatumBoundarySolution d) t) :=
      contDiff_euclidean.mpr (fun i => (hb i t ht).1)
    refine ⟨⟨hes,hbs⟩,fun x => ⟨?_,?_⟩⟩
    · exact RVM.norm_iteratedFDeriv_vec_le hes k hC (fun i y => ((he i t ht).2 y).trans (hEC i)) x
    · exact RVM.norm_iteratedFDeriv_vec_le hbs k hC (fun i y => ((hb i t ht).2 y).trans (hBC i)) x
end
end OAI.RVMS
end
section

namespace OAI
noncomputable section
namespace RVM
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section
local instance : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance {α : Type*} [MeasureSpace α] {p : α → Prop} : MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
end
section
local instance {α : Type*} [MeasureSpace α] {p : α → Prop} : MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
end
section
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
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM
lemma radial_volterra_majorant_integrable {t C : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun z : Vec => C*g (t-‖z‖)/‖z‖^2) (ball (0:Vec) t) := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Vec) t).exists_bound_of_continuousOn
    (f:=fun z : Vec => C*g (t-‖z‖)) (by fun_prop)
  apply integrableOn_ball_of_punctured_bound (α:=2) (C:=D) (by norm_num)
  · intro z hz
    have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz.2
    exact ((continuous_const.mul (hg.comp (continuous_const.sub continuous_norm))).continuousAt.div
      (continuous_norm.pow 2).continuousAt (pow_ne_zero 2 hn)).continuousWithinAt
  · intro z hz hzt
    rw [norm_div,norm_pow,norm_norm,Real.rpow_neg (norm_nonneg z),Real.rpow_two]
    exact (div_le_div_of_nonneg_right (hD z (by
      simpa only [mem_closedBall,dist_zero_right] using hzt.le)) (sq_nonneg _)).trans_eq (by ring)
lemma kernel_volterra_norm_subset {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {F : Vec → W} {t C : ℝ} {S : Set Vec}
    (ht : 0≤t) (hC : 0≤C) (hS : MeasurableSet S) (hsub : S⊆ball (0:Vec) t)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u∈Icc (0:ℝ) t,0≤g u)
    (hb : ∀ z∈S,z≠0 → ‖F z‖≤C*g (t-‖z‖)/‖z‖^2) :
    ‖∫ z in S,F z‖≤(4*Real.pi)*C*(∫ u in Icc (0:ℝ) t,g u) := by
  let G : Vec → ℝ := fun z => C*g (t-‖z‖)/‖z‖^2
  have hG : IntegrableOn G (ball (0:Vec) t) := radial_volterra_majorant_integrable hg
  have hgball (z : Vec) (hz : z∈ball (0:Vec) t) : 0≤g (t-‖z‖) :=
    hg0 _ ⟨by
      have hh : ‖z‖<t := by simpa only [mem_ball,dist_zero_right] using hz
      exact sub_nonneg.mpr hh.le,
      sub_le_self _ (norm_nonneg z)⟩
  have hGb (z : Vec) (hz : z∈ball (0:Vec) t) : 0≤G z := by
    have hh := hgball z hz
    dsimp [G]; positivity
  have hh := norm_integral_le_of_norm_le (hG.mono_set hsub) (f:=F) (by
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    exact hb z hz hz0)
  apply hh.trans
  apply (setIntegral_mono_set hG (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hGb z hz) (ae_of_all _ (fun z hz => hsub hz))).trans
  apply (le_abs_self _).trans
  change ‖∫ z in ball (0:Vec) t,G z‖≤_
  apply kernel_volterra_norm ht hC hG hg
  intro z hz hzt
  dsimp [G]
  have hgzt := hg0 (t-‖z‖) ⟨sub_nonneg.mpr hzt,sub_le_self _ (norm_nonneg z)⟩
  rw [abs_of_nonneg (by positivity)]
lemma uniform_normalised_integrand_curvature_horizon (A P L R : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Icc (0:ℝ) R, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ a : Vec → ℝ, ∀ E B : Vec → Vec,
      (∀ x, |a x|≤A ∧ ‖E x‖≤L ∧ ‖B x‖≤L) →
      ∀ Hf H M N : ℝ, 0≤Hf → 0≤H → 0≤M → 0≤N →
      CurvatureBound a Hf → CurvatureBound E H → CurvatureBound B H →
      (∀ x y, |a y-a x|≤M*‖y-x‖) →
      (∀ x y, ‖E y-E x‖≤N*‖y-x‖ ∧ ‖B y-B x‖≤N*‖y-x‖) →
      CurvatureBound (fun x => normalisedPhysicalIntegrand ((r,n,v),(a x,E x,B x)))
        (C*(Hf+H+2*(M+N)^2)) := by
  let K : Set (ℝ × Vec × Vec) := Icc (0:ℝ) R ×ˢ sphere (0:Vec) 1 ×ˢ closedBall (0:Vec) P
  let S : Set (ℝ × Vec × Vec) := closedBall (0:ℝ) A ×ˢ closedBall (0:Vec) L ×ˢ closedBall (0:Vec) L
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hc : Convex ℝ S := (convex_closedBall _ _).prod ((convex_closedBall _ _).prod (convex_closedBall _ _))
  obtain ⟨C,hC,hb⟩ := compact_parameter_curvature (X:=Vec) hK hS hc
    (g:=normalisedPhysicalIntegrand) (fun q hq => normalisedPhysicalIntegrand_smoothAt
      ((cone_denom_pos q.1.2.2 q.1.2.1 (mem_sphere_zero_iff_norm.mp hq.1.2.1)).ne'))
  refine ⟨C,hC,?_⟩
  intro r hr n hn v hv a E B hbnd Hf H M N hHf hH hM hN ha hE hB haL hEBL
  apply hb (r,n,v) ⟨hr,mem_sphere_zero_iff_norm.mpr hn,mem_closedBall_zero_iff.mpr hv⟩
    (fun x => (a x,E x,B x))
    (fun x => ⟨by simpa only [mem_closedBall_zero_iff,Real.norm_eq_abs] using (hbnd x).1,
      mem_closedBall_zero_iff.mpr (hbnd x).2.1,mem_closedBall_zero_iff.mpr (hbnd x).2.2⟩)
    (Hf+H) (M+N) (add_nonneg hM hN)
  · exact (ha.mono (le_add_of_nonneg_right hH)).prodMk
      ((hE.mono (le_add_of_nonneg_left hHf)).prodMk (hB.mono (le_add_of_nonneg_left hHf)))
  · intro x y
    apply max_le
    · exact (haL x y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (norm_nonneg _))
    · exact max_le (((hEBL x y).1).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (norm_nonneg _)))
        ((hEBL x y).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (norm_nonneg _)))
lemma uniform_physical_integrand_curvature_horizon (A P L R : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) R, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ a : Vec → ℝ, ∀ E B : Vec → Vec,
      (∀ x, |a x|≤A ∧ ‖E x‖≤L ∧ ‖B x‖≤L) →
      ∀ Hf H M N : ℝ, 0≤Hf → 0≤H → 0≤M → 0≤N →
      CurvatureBound a Hf → CurvatureBound E H → CurvatureBound B H →
      (∀ x y, |a y-a x|≤M*‖y-x‖) →
      (∀ x y, ‖E y-E x‖≤N*‖y-x‖ ∧ ‖B y-B x‖≤N*‖y-x‖) →
      CurvatureBound (fun x => (a x*(1-dot n (velocity v))) •
        physicalElectricKernel r n (velocity v) (fderiv ℝ velocity v (E x+cross (velocity v) (B x))))
        (C*(Hf+H+2*(M+N)^2)/r^2) := by
  obtain ⟨C,hC,hb⟩ := uniform_normalised_integrand_curvature_horizon A P L R
  refine ⟨C,hC,?_⟩
  intro r hr n hn v hv a E B hbnd Hf H M N hHf hH hM hN ha hE hB haL hEBL x w
  have hh := hb r ⟨hr.1.le,hr.2⟩ n hn v hv a E B hbnd Hf H M N hHf hH hM hN ha hE hB haL hEBL x w
  simp only [normalisedPhysicalIntegrand_eq hr.1.ne'] at hh
  rw [show (2:ℝ) • (r^2 • ((a x*(1-dot n (velocity v))) •
      physicalElectricKernel r n (velocity v) (fderiv ℝ velocity v (E x+cross (velocity v) (B x)))))=
      r^2 • ((2:ℝ) • ((a x*(1-dot n (velocity v))) •
      physicalElectricKernel r n (velocity v) (fderiv ℝ velocity v (E x+cross (velocity v) (B x))))) by module,
    ← smul_add,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] at hh
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos hr.1)).mpr (by simpa only [mul_comm] using hh)
lemma uniform_physical_integral_curvature_horizon (A P L R : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) R, ∀ n : Vec, ‖n‖=1 →
      ∀ f : Vec → Vec → ℝ, (∀ x, Continuous (f x)) → (∀ x, HasCompactSupport (f x)) →
      (∀ x v, |f x v|≤A) → (∀ x v, P<‖v‖ → f x v=0) →
      ∀ E B : Vec → Vec, (∀ x, ‖E x‖≤L ∧ ‖B x‖≤L) →
      ∀ Hf H M N : ℝ, 0≤Hf → 0≤H → 0≤M → 0≤N →
      (∀ v, CurvatureBound (fun x => f x v) Hf) → CurvatureBound E H → CurvatureBound B H →
      (∀ v x y, |f y v-f x v|≤M*‖y-x‖) →
      (∀ x y, ‖E y-E x‖≤N*‖y-x‖ ∧ ‖B y-B x‖≤N*‖y-x‖) →
      CurvatureBound (fun x => ∫ v : Vec, (f x v*(1-dot n (velocity v))) •
        physicalElectricKernel r n (velocity v) (fderiv ℝ velocity v (E x+cross (velocity v) (B x))))
        (C*(Hf+H+2*(M+N)^2)/r^2) := by
  obtain ⟨K,hK,hk⟩ := uniform_physical_integrand_curvature_horizon A P L R
  refine ⟨K*volume.real (closedBall (0:Vec) P),by positivity,?_⟩
  intro r hr n hn f hf hc hab hs E B hEB Hf H M N hHf hH hM hN hfc hEc hBc hfL hEBL
  let g : Vec → Vec → Vec := fun v x => (f x v*(1-dot n (velocity v))) •
    physicalElectricKernel r n (velocity v) (fderiv ℝ velocity v (E x+cross (velocity v) (B x)))
  have hint (x : Vec) : Integrable (fun v => g v x) :=
    integrable_physical_integrand (hf x) (hc x) hr.1.ne' hn (E x) (B x)
  have he (x : Vec) : (∫ v in closedBall (0:Vec) P, g v x)=∫ v, g v x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    simp only [g,hs x v (by simpa only [mem_closedBall_zero_iff,not_le] using hv),zero_mul,zero_smul]
  let : IsFiniteMeasure (volume.restrict (closedBall (0:Vec) P)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (isCompact_closedBall (0:Vec) P).measure_lt_top⟩
  have hbound : ∀ᵐ v ∂volume.restrict (closedBall (0:Vec) P),
      CurvatureBound (g v) (K*(Hf+H+2*(M+N)^2)/r^2) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
    exact hk r hr n hn v (mem_closedBall_zero_iff.mp hv) (fun x => f x v) E B
      (fun x => ⟨hab x v,hEB x⟩) Hf H M N hHf hH hM hN (hfc v) hEc hBc (hfL v) hEBL
  have hh := CurvatureBound.integral (fun x => (hint x).restrict) hbound
  simp only [he,Measure.real,Measure.restrict_apply_univ] at hh
  convert hh using 1
  simp only [Measure.real]
  ring
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma boundary_integral_curvature_volterra {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : Vec → U → W} {a : U → W} {t C D : ℝ} {g : ℝ → ℝ}
    (ht : 0≤t) (hC : 0≤C) (hg : Continuous g) (hg0 : ∀ u∈Icc (0:ℝ) t,0≤g u)
    (hF : ∀ x, IntegrableOn (fun z => F z x) (ball (0:Vec) t))
    (ha : CurvatureBound a D)
    (hFc : ∀ z : Vec, 0<‖z‖ → ‖z‖≤t → CurvatureBound (F z) (C*g (t-‖z‖)/‖z‖^2)) :
    CurvatureBound (fun x => a x+(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, F z x)
      (D+C*(∫ u in Icc (0:ℝ) t,g u)) := by
  intro x v
  have hp : IntegrableOn (fun z => F z (x+v)+F z (x-v)) (ball (0:Vec) t) := (hF (x+v)).add (hF (x-v))
  have hm : IntegrableOn (fun z => (2:ℝ) • F z x) (ball (0:Vec) t) := (hF x).smul (2:ℝ)
  have he : (a (x+v)+(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, F z (x+v))+
      (a (x-v)+(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, F z (x-v))-
      (2:ℝ) • (a x+(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, F z x)=
      (a (x+v)+a (x-v)-(2:ℝ) • a x)+(4*Real.pi)⁻¹ •
        ∫ z in ball (0:Vec) t, (F z (x+v)+F z (x-v)-(2:ℝ) • F z x) := by
    rw [integral_sub hp hm,integral_add (hF (x+v)) (hF (x-v)),integral_smul]
    module
  rw [he]
  have hb := kernel_volterra_norm_subset (F:=fun z => F z (x+v)+F z (x-v)-(2:ℝ) • F z x)
    ht (show 0≤C*‖v‖^2 by positivity) measurableSet_ball (Subset.refl _) hg hg0 (by
      intro z hz hz0
      exact (hFc z (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz).le x v).trans_eq (by ring))
  have hscale : ‖(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t,
      (F z (x+v)+F z (x-v)-(2:ℝ) • F z x)‖≤C*(∫ u in Icc (0:ℝ) t,g u)*‖v‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp)
  exact ((norm_add_le _ _).trans (add_le_add (ha x v) hscale)).trans_eq (by ring)
lemma retarded_density_curvature_volterra (A P L M N R : ℝ) (hM : 0≤M) (hN : 0≤N) :
    ∃ C : ℝ, 0≤C ∧ ∀ (s : Solution) (U : ℝ) (g : ℝ → ℝ), U≤R →
      RegularParticle s.f →
      (∀ r∈Icc (0:ℝ) U,0≤g r) →
      (∀ r∈Icc (0:ℝ) U,∀ x v,|s.f (r,x,v)|≤A) →
      (∀ r∈Icc (0:ℝ) U,∀ x v,P<‖v‖ → s.f (r,x,v)=0) →
      (∀ r∈Icc (0:ℝ) U,∀ x,‖s.E (r,x)‖≤L ∧ ‖s.B (r,x)‖≤L) →
      (∀ r∈Icc (0:ℝ) U,∀ v,CurvatureBound (fun x => s.f (r,x,v)) (g r)) →
      (∀ r∈Icc (0:ℝ) U,CurvatureBound (fun x => s.E (r,x)) (g r) ∧ CurvatureBound (fun x => s.B (r,x)) (g r)) →
      (∀ r∈Icc (0:ℝ) U,∀ v x y,|s.f (r,y,v)-s.f (r,x,v)|≤M*‖y-x‖) →
      SpatialFieldLip U N s.E s.B →
      ∀ t∈Icc (0:ℝ) U,∀ z : Vec,0<‖z‖ → ‖z‖≤t →
        CurvatureBound (fun x => retardedElectricDensity s t x (x+z)) (C*(1+g (t-‖z‖))/‖z‖^2) ∧
        CurvatureBound (fun x => retardedMagneticDensity s t x (x+z)) (C*(1+g (t-‖z‖))/‖z‖^2) := by
  obtain ⟨C,hC,hk⟩ := uniform_physical_integral_curvature_horizon A P L R
  refine ⟨C*(2+2*(M+N)^2),by positivity,?_⟩
  intro s U g hUR hreg hg0 hab hs hEB hfc hEBc hfL hEBL t ht z hz hzt
  have htime : t-‖z‖∈Icc (0:ℝ) U := ⟨by linarith,by linarith [ht.2,norm_nonneg z]⟩
  have hn : ‖-(‖z‖⁻¹ • z)‖=1 := by
    simpa only [coneDirection,coneRadius,sub_zero,zero_sub,norm_neg,smul_neg] using coneDirection_norm (x:=(0:Vec)) (y:=z) (norm_pos_iff.mp hz).symm
  have hslice (x : Vec) := hreg.slice htime.1 x
  have he : CurvatureBound (fun x => retardedElectricDensity s t x (x+z))
      (C*(g (t-‖z‖)+g (t-‖z‖)+2*(M+N)^2)/‖z‖^2) := by
    simp only [retardedElectricDensity,coneRadius_add,coneDirection_add]
    exact hk ‖z‖ ⟨hz,hzt.trans (ht.2.trans hUR)⟩ _ hn (fun x v => s.f (t-‖z‖,x+z,v))
      (fun x => (hslice (x+z)).1.continuous) (fun x => (hslice (x+z)).2)
      (fun x v => hab _ htime (x+z) v) (fun x v hv => hs _ htime (x+z) v hv)
      (fun x => s.E (t-‖z‖,x+z)) (fun x => s.B (t-‖z‖,x+z)) (fun x => hEB _ htime (x+z))
      _ _ M N (hg0 _ htime) (hg0 _ htime) hM hN (fun v => (hfc _ htime v).translate z)
      ((hEBc _ htime).1.translate z) ((hEBc _ htime).2.translate z)
      (fun v x y => by simpa only [add_sub_add_right_eq_sub] using hfL _ htime v (x+z) (y+z))
      (fun x y => by simpa only [add_sub_add_right_eq_sub] using hEBL _ htime (x+z) (y+z))
  have hm : C*(g (t-‖z‖)+g (t-‖z‖)+2*(M+N)^2)/‖z‖^2≤
      (C*(2+2*(M+N)^2))*(1+g (t-‖z‖))/‖z‖^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg (M+N))) (hg0 _ htime)]
  have he' := he.mono hm
  refine ⟨he',?_⟩
  simpa only [retardedMagneticDensity,coneDirection_add,hn,one_mul] using he'.cross_const_left (-(‖z‖⁻¹ • z))
end RVM
end
end OAI
end
section

namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
lemma setIntegral_affine_le {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) {c T S : ℝ}
    (hTS : T≤S) (hg0 : ∀ u∈Icc (0:ℝ) S, 0≤g u) (hc : 0≤c)
    (hpt : ∀ u∈Icc (0:ℝ) T, h u≤c*(1+g u)) :
    (∫ u in Icc (0:ℝ) T, h u)≤c*∫ u in Icc (0:ℝ) S, 1+g u := by
  calc (∫ u in Icc (0:ℝ) T, h u)≤∫ u in Icc (0:ℝ) T, c*(1+g u) :=
        setIntegral_mono_on hh.integrableOn_Icc (continuous_const.mul (continuous_const.add hg)).integrableOn_Icc
          measurableSet_Icc hpt
    _ = c*∫ u in Icc (0:ℝ) T, 1+g u := integral_const_mul _ _
    _ ≤ c*∫ u in Icc (0:ℝ) S, 1+g u := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply setIntegral_mono_set (continuous_const.add hg).integrableOn_Icc
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          change 0 ≤ 1+g u
          linarith [hg0 u hu]
        · exact (Icc_subset_Icc le_rfl hTS).eventuallyLE
lemma msCutoff_density_eq {s : Solution ι} {τ U t : ℝ} (hτU : τ<U) (htτ : t≤τ) (b : ι) (y z : Vec) :
    RVM.retardedElectricDensity (kernelSlice σ (msCutoff τ U s) b) t y (y+z) =
      RVM.retardedElectricDensity (kernelSlice σ s b) t y (y+z) ∧
    RVM.retardedMagneticDensity (kernelSlice σ (msCutoff τ U s) b) t y (y+z) =
      RVM.retardedMagneticDensity (kernelSlice σ s b) t y (y+z) := by
  have hh := msCutoff_eq hτU ((sub_le_self t (norm_nonneg (y-(y+z)))).trans htτ) s
  have he : RVM.retardedElectricDensity (kernelSlice σ (msCutoff τ U s) b) t y (y+z) =
      RVM.retardedElectricDensity (kernelSlice σ s b) t y (y+z) := by
    unfold RVM.retardedElectricDensity
    simp only [RVM.coneRadius,kernelSlice,hh.1,hh.2.1,hh.2.2]
  exact ⟨he, by simp only [RVM.retardedMagneticDensity,he]⟩
end
end OAI.RVMS
end
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}

section Curv
variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Fintype ι] in
lemma curvature_add {f g : U → W} {H K : ℝ} (hf : RVM.CurvatureBound f H) (hg : RVM.CurvatureBound g K) :
    RVM.CurvatureBound (fun x => f x + g x) (H+K) := by
  intro x h
  calc ‖(f (x+h)+g (x+h))+(f (x-h)+g (x-h))-(2:ℝ) • (f x+g x)‖
        = ‖(f (x+h)+f (x-h)-(2:ℝ) • f x)+(g (x+h)+g (x-h)-(2:ℝ) • g x)‖ := by congr 1; module
    _ ≤ ‖f (x+h)+f (x-h)-(2:ℝ) • f x‖+‖g (x+h)+g (x-h)-(2:ℝ) • g x‖ := norm_add_le _ _
    _ ≤ H*‖h‖^2+K*‖h‖^2 := add_le_add (hf x h) (hg x h)
    _ = (H+K)*‖h‖^2 := by ring

omit [Fintype ι] in
lemma curvature_smul {f : U → W} {H : ℝ} (c : ℝ) (hf : RVM.CurvatureBound f H) :
    RVM.CurvatureBound (fun x => c • f x) (|c| *H) := by
  intro x h
  calc ‖c • f (x+h)+c • f (x-h)-(2:ℝ) • (c • f x)‖ = ‖c • (f (x+h)+f (x-h)-(2:ℝ) • f x)‖ := by
        congr 1; module
    _ = |c| *‖f (x+h)+f (x-h)-(2:ℝ) • f x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| *(H*‖h‖^2) := mul_le_mul_of_nonneg_left (hf x h) (abs_nonneg _)
    _ = |c| *H*‖h‖^2 := by ring

lemma curvature_wsum {F : ι → U → W} {C : ι → ℝ} (w : ι → ℝ) (h : ∀ b, RVM.CurvatureBound (F b) (C b)) :
    RVM.CurvatureBound (fun x => ∑ b, w b • F b x) (∑ b, |w b| *C b) := by
  intro x hh
  have e : (∑ b, w b • F b (x+hh))+(∑ b, w b • F b (x-hh))-(2:ℝ) • ∑ b, w b • F b x =
      ∑ b, w b • (F b (x+hh)+F b (x-hh)-(2:ℝ) • F b x) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by module
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h b x hh) (abs_nonneg _)

omit [Fintype ι] in
lemma curvature_zero : RVM.CurvatureBound (fun _ : U => (0:W)) 0 := by
  intro x h; simp
end Curv

/-- Sum of the second spatial/phase jets of all species densities and both fields. -/
def msSecondJetSum (s : Solution ι) (t : ℝ) (z : Phase) : ℝ :=
  (∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (t,w)) z‖)+
  ‖iteratedFDeriv ℝ 2 (fun y => s.E (t,y)) z.1‖+‖iteratedFDeriv ℝ 2 (fun y => s.B (t,y)) z.1‖

lemma msSecondJetSum_nonneg (s : Solution ι) (t : ℝ) (z : Phase) : 0 ≤ msSecondJetSum s t z := by
  have := Finset.sum_nonneg (fun b (_ : b∈Finset.univ) => norm_nonneg (iteratedFDeriv ℝ 2 (fun w => s.f b (t,w)) z))
  unfold msSecondJetSum; positivity

def fieldSum (s : Solution ι) (t : ℝ) (z : Phase) := ‖iteratedFDeriv ℝ 2 (fun y => s.E (t,y)) z.1‖ + ‖iteratedFDeriv ℝ 2 (fun y => s.B (t,y)) z.1‖
theorem fieldVolterra (hd : Admissible σ d) (P L M N H : ℝ)
    (hL : 0≤L) (hM : 0≤M) (hN : 0≤N) (hH : 0≤H) :
    ∃ D K : ℝ, 0≤D ∧ 0≤K ∧ ∀ (s : Solution ι) (U : ℝ),
      BoundedClassicalPrefix σ d s U → 0<U → U≤H →
      (∀ b, ∀ u∈Icc (0:ℝ) U, ∀ y v, P<‖v‖ → s.f b (u,y,v)=0) →
      (∀ u∈Icc (0:ℝ) U, ∀ y, ‖s.E (u,y)‖≤L ∧ ‖s.B (u,y)‖≤L) →
      (∀ b, ∀ u∈Icc (0:ℝ) U, ∀ z w : Phase, |s.f b (u,z)-s.f b (u,w)|≤M*‖z-w‖) →
      RVM.SpatialFieldLip U N s.E s.B →
      ∀ g : ℝ → ℝ, Continuous g →
      (∀ u∈Icc (0:ℝ) U, ∀ z, msSecondJetSum s u z≤g u) →
      ∀ t∈Icc (0:ℝ) U, ∀ z, fieldSum s t z≤D+K*(∫ r in Icc (0:ℝ) t,1+g r) := by
  let Af := M*(2*|P|+1)
  let κs := ∑ b, |σ.kappa b|
  have hκs : 0≤κs := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hκb (b : ι) : |σ.kappa b|≤κs :=
    Finset.single_le_sum (fun i (_ : i∈Finset.univ) => abs_nonneg (σ.kappa i)) (Finset.mem_univ b)
  let Wt := ∑ b, |σ.weight b|
  have hWt : 0≤Wt := Finset.sum_nonneg fun b _ => abs_nonneg _
  obtain ⟨Kc,hKc,hden⟩ := RVM.retarded_density_curvature_volterra Af P (κs*L) M (κs*N) H hM (mul_nonneg hκs hN)
  obtain ⟨J,hJ,_,hJb⟩ := datum_boundary_global_jets_horizon hd H hH 2
  let cG := 3+2*κs
  let FD := 2*J
  let FK := Wt*(Kc*cG)
  have hFK : 0≤FK := by positivity
  refine ⟨12*FD,12*FK,by dsimp [FD]; positivity,by positivity,?_⟩
  intro s U hs hU hUH hP hEB hfL hEBL g hg hgb
  have hg0 : ∀ u∈Icc (0:ℝ) U,0≤g u := fun u hu => (msSecondJetSum_nonneg s u 0).trans (hgb u hu 0)
  have hS0 (u : ℝ) (z : Phase) : 0≤∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (u,w)) z‖ :=
    Finset.sum_nonneg fun b _ => norm_nonneg _
  have hf2 (b : ι) (u : ℝ) (hu : u∈Icc (0:ℝ) U) (z : Phase) :
      ‖iteratedFDeriv ℝ 2 (fun w => s.f b (u,w)) z‖≤g u := by
    have hh := hgb u hu z
    have h1 := Finset.single_le_sum (f:=fun b => ‖iteratedFDeriv ℝ 2 (fun w => s.f b (u,w)) z‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ b)
    unfold msSecondJetSum at hh
    linarith [norm_nonneg (iteratedFDeriv ℝ 2 (fun y => s.E (u,y)) z.1),
      norm_nonneg (iteratedFDeriv ℝ 2 (fun y => s.B (u,y)) z.1)]
  have hE2 (u : ℝ) (hu : u∈Icc (0:ℝ) U) (x : Vec) : ‖iteratedFDeriv ℝ 2 (fun y => s.E (u,y)) x‖≤g u := by
    have hh := hgb u hu (x,0)
    unfold msSecondJetSum at hh
    linarith [hS0 u (x,0),norm_nonneg (iteratedFDeriv ℝ 2 (fun y => s.B (u,y)) x)]
  have hB2 (u : ℝ) (hu : u∈Icc (0:ℝ) U) (x : Vec) : ‖iteratedFDeriv ℝ 2 (fun y => s.B (u,y)) x‖≤g u := by
    have hh := hgb u hu (x,0)
    unfold msSecondJetSum at hh
    linarith [hS0 u (x,0),norm_nonneg (iteratedFDeriv ℝ 2 (fun y => s.E (u,y)) x)]
  let G : ℝ → ℝ := fun u => (1+κs)*(2*g u)
  have hG : Continuous G := by fun_prop
  have hinterior : ∀ t∈Ioo (0:ℝ) U, ∀ z,
      fieldSum s t z≤(12*FD)+(12*FK)*(∫ r in Icc (0:ℝ) t,1+g r) := by
    intro t ht z
    let τ := (t+U)/2
    have htτ : t<τ := by dsimp [τ]; linarith [ht.2]
    have hτU : τ<U := by dsimp [τ]; linarith [ht.2]
    have hτ0 : 0≤τ := ht.1.le.trans htτ.le
    have heqa (u : ℝ) (hu : u≤τ) := msCutoff_eq hτU hu s
    have ha := hs.classical.msCutoff_classicalUpTo hτU
    have hsub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) U := fun u hu => ⟨hu.1,hu.2.trans ht.2.le⟩
    have hle (u : ℝ) (hu : u∈Icc (0:ℝ) t) : u≤τ := hu.2.trans htτ.le
    let I := ∫ r in Icc (0:ℝ) t,1+g r
    have hI : 0≤I := setIntegral_nonneg measurableSet_Icc (fun r hr => by linarith [hg0 r (hsub hr)])
    have hfc (b : ι) (r : ℝ) (hr : r∈Icc (0:ℝ) U) : RVM.CurvatureBound (fun w => s.f b (r,w)) (2*g r) :=
      RVM.curvature_of_second_derivative_bound ((hs.f_jets b).1.1 r hr) (hg0 r hr) (hf2 b r hr)
    have hEc (r : ℝ) (hr : r∈Icc (0:ℝ) U) : RVM.CurvatureBound (fun y => s.E (r,y)) (2*g r) :=
      RVM.curvature_of_second_derivative_bound (hs.E_jets.1.1 r hr) (hg0 r hr) (hE2 r hr)
    have hBc (r : ℝ) (hr : r∈Icc (0:ℝ) U) : RVM.CurvatureBound (fun y => s.B (r,y)) (2*g r) :=
      RVM.curvature_of_second_derivative_bound (hs.B_jets.1.1 r hr) (hg0 r hr) (hB2 r hr)
    have hkE (b : ι) (r : ℝ) (hr : r≤τ) :
        (fun x => (kernelSlice σ (msCutoff τ U s) b).E (r,x))=fun x => σ.kappa b • s.E (r,x) :=
      funext fun x => by simp only [kernelSlice,(heqa r hr).2.1]
    have hkB (b : ι) (r : ℝ) (hr : r≤τ) :
        (fun x => (kernelSlice σ (msCutoff τ U s) b).B (r,x))=fun x => σ.kappa b • s.B (r,x) :=
      funext fun x => by simp only [kernelSlice,(heqa r hr).2.2]
    have hkEc (b : ι) (r : ℝ) (hr : r∈Icc (0:ℝ) t) :
        RVM.CurvatureBound (fun x => (kernelSlice σ (msCutoff τ U s) b).E (r,x)) (|σ.kappa b| *(2*g r)) := by
      rw [hkE b r (hle r hr)]; exact curvature_smul _ (hEc r (hsub hr))
    have hkBc (b : ι) (r : ℝ) (hr : r∈Icc (0:ℝ) t) :
        RVM.CurvatureBound (fun x => (kernelSlice σ (msCutoff τ U s) b).B (r,x)) (|σ.kappa b| *(2*g r)) := by
      rw [hkB b r (hle r hr)]; exact curvature_smul _ (hBc r (hsub hr))
    have hkBb (b : ι) : ∀ r∈Icc (0:ℝ) t, ∀ x, ‖(kernelSlice σ (msCutoff τ U s) b).B (r,x)‖≤κs*L := by
      intro r hr x
      simp only [kernelSlice,(heqa r (hle r hr)).2.2,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hκb b) (hEB r (hsub hr) x).2 (norm_nonneg _) hκs
    have hkEb (b : ι) : ∀ r∈Icc (0:ℝ) t, ∀ x, ‖(kernelSlice σ (msCutoff τ U s) b).E (r,x)‖≤κs*L := by
      intro r hr x
      simp only [kernelSlice,(heqa r (hle r hr)).2.1,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hκb b) (hEB r (hsub hr) x).1 (norm_nonneg _) hκs
    have hkEx (b : ι) : ∀ r∈Icc (0:ℝ) t, ∀ x y, ‖(kernelSlice σ (msCutoff τ U s) b).E (r,y)-
        (kernelSlice σ (msCutoff τ U s) b).E (r,x)‖≤(κs*N)*‖y-x‖ := by
      intro r hr x y
      simp only [kernelSlice,(heqa r (hle r hr)).2.1,←smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (hκb b) (hEBL r (hsub hr) x y).1 (norm_nonneg _) hκs
    have hkBx (b : ι) : ∀ r∈Icc (0:ℝ) t, ∀ x y, ‖(kernelSlice σ (msCutoff τ U s) b).B (r,y)-
        (kernelSlice σ (msCutoff τ U s) b).B (r,x)‖≤(κs*N)*‖y-x‖ := by
      intro r hr x y
      simp only [kernelSlice,(heqa r (hle r hr)).2.2,←smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (hκb b) (hEBL r (hsub hr) x y).2 (norm_nonneg _) hκs
    -- retarded density curvature for each species slice
    have hdens (b : ι) := hden (kernelSlice σ (msCutoff τ U s) b) t G (ht.2.le.trans hUH)
      ⟨ha.f1 b,sourceSlice_compact ha.compact b⟩
      (fun r hr => by have := hg0 r (hsub hr); dsimp only [G]; positivity)
      (by
        intro r hr x v
        change |(msCutoff τ U s).f b (r,x,v)|≤Af
        rw [(heqa r (hle r hr)).1]
        by_cases hv : P < ‖v‖
        · rw [hP b r (hsub hr) x v hv, abs_zero]; dsimp [Af]; positivity
        · obtain ⟨q,hq⟩ := exists_norm_eq Vec (show 0 ≤ |P|+1 by positivity)
          have hh := hfL b r (hsub hr) (x,v) (x,q)
          rw [hP b r (hsub hr) x q (by linarith [le_abs_self P]), sub_zero] at hh
          simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg (v-q))] at hh
          apply hh.trans (mul_le_mul_of_nonneg_left _ hM)
          linarith [norm_sub_le v q, le_abs_self P, le_of_not_gt hv])
      (by
        intro r hr x v hv
        change (msCutoff τ U s).f b (r,x,v)=0
        rw [(heqa r (hle r hr)).1]
        exact hP b r (hsub hr) x v hv)
      (fun r hr x => ⟨hkEb b r hr x,hkBb b r hr x⟩)
      (by
        intro r hr v
        have hfun : (fun x => (kernelSlice σ (msCutoff τ U s) b).f (r,x,v))=fun x => s.f b (r,x,v) :=
          funext fun x => (heqa r (hle r hr)).1 b (x,v)
        rw [hfun]
        apply ((hfc b r (hsub hr)).spatial_slice v).mono
        have := hg0 r (hsub hr); dsimp only [G]; nlinarith)
      (by
        intro r hr
        have hg' := hg0 r (hsub hr)
        have hk : |σ.kappa b| *(2*g r)≤G r := by dsimp only [G]; nlinarith [hκb b]
        exact ⟨(hkEc b r hr).mono hk,(hkBc b r hr).mono hk⟩)
      (by
        intro r hr v x y
        change |(msCutoff τ U s).f b (r,y,v)-(msCutoff τ U s).f b (r,x,v)|≤M*‖y-x‖
        rw [(heqa r (hle r hr)).1,(heqa r (hle r hr)).1]
        have hh := hfL b r (hsub hr) (y,v) (x,v)
        simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg (y-x))] using hh)
      (fun r hr x y => ⟨hkEx b r hr x y,hkBx b r hr x y⟩)
    have hg1 : Continuous (fun u => 1+G u) := continuous_const.add hG
    have hg10 : ∀ u∈Icc (0:ℝ) t, 0≤1+G u := fun u hu => by
      have := hg0 u (hsub hu); dsimp only [G]; positivity
    have hIG : (∫ u in Icc (0:ℝ) t,1+G u)≤cG*I := by
      apply setIntegral_affine_le hg hg1 le_rfl (fun u hu => hg0 u (hsub hu)) (by positivity)
      intro u hu
      have h1 := hg0 u (hsub hu)
      dsimp only [G,cG]; nlinarith [mul_nonneg hκs h1]
    have hIG0 : 0≤∫ u in Icc (0:ℝ) t,1+G u := setIntegral_nonneg measurableSet_Icc hg10
    have hbd := hJb t ⟨ht.1,ht.2.le.trans hUH⟩
    have hsumbound : Wt*(Kc*(∫ u in Icc (0:ℝ) t,1+G u))≤FK*I := by
      dsimp only [FK]
      have := mul_le_mul_of_nonneg_left hIG hKc
      nlinarith [mul_le_mul_of_nonneg_left this hWt]
    have hEcurv : RVM.CurvatureBound (fun y => s.E (t,y)) (FD+FK*I) := by
      have hb (b : ι) := RVM.boundary_integral_curvature_volterra
        (F:=fun z x => RVM.retardedElectricDensity (kernelSlice σ (msCutoff τ U s) b) t x (x+z))
        ht.1.le hKc hg1 hg10
        (fun x => RVM.integrableOn_retardedElectricDensity_le (s:=kernelSlice σ (msCutoff τ U s) b) (ha.f1 b)
          ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
          (sourceSlice_compact ha.compact b) ht.1.le le_rfl x)
        curvature_zero (fun z hz hzt => (hdens b t ⟨ht.1.le,le_rfl⟩ z hz hzt).1)
      have hsum := curvature_add (RVM.curvature_of_second_derivative_bound hbd.1.1 hJ (fun x => (hbd.2 x).1))
        (curvature_wsum σ.weight hb)
      have hfun : (fun y => s.E (t,y))=fun x => msElectricBoundaryField σ (msDatumBoundarySolution d) t x+
          ∑ b, σ.weight b • ((0:Vec)+(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t,
            RVM.retardedElectricDensity (kernelSlice σ (msCutoff τ U s) b) t x (x+z)) := by
        funext x
        rw [(hs.classical.ms_physical_vectors ht.1 ht.2 x).1]
        simp only [zero_add,fun b y z => (msCutoff_density_eq (σ:=σ) (s:=s) hτU htτ.le b y z).1]
      rw [hfun]
      apply hsum.mono
      simp only [zero_add]
      rw [←Finset.sum_mul]
      dsimp only [FD]
      linarith
    have hBcurv : RVM.CurvatureBound (fun y => s.B (t,y)) (FD+FK*I) := by
      have hb (b : ι) := RVM.boundary_integral_curvature_volterra
        (F:=fun z x => RVM.retardedMagneticDensity (kernelSlice σ (msCutoff τ U s) b) t x (x+z))
        ht.1.le hKc hg1 hg10
        (fun x => RVM.integrableOn_retardedMagneticDensity_le (s:=kernelSlice σ (msCutoff τ U s) b) (ha.f1 b)
          ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
          (sourceSlice_compact ha.compact b) ht.1.le le_rfl x)
        curvature_zero (fun z hz hzt => (hdens b t ⟨ht.1.le,le_rfl⟩ z hz hzt).2)
      have hsum := curvature_add (RVM.curvature_of_second_derivative_bound hbd.1.2 hJ (fun x => (hbd.2 x).2))
        (curvature_wsum σ.weight hb)
      have hfun : (fun y => s.B (t,y))=fun x => msMagneticBoundaryField σ (msDatumBoundarySolution d) t x+
          ∑ b, σ.weight b • ((0:Vec)+(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t,
            RVM.retardedMagneticDensity (kernelSlice σ (msCutoff τ U s) b) t x (x+z)) := by
        funext x
        rw [(hs.classical.ms_physical_vectors ht.1 ht.2 x).2.1]
        simp only [zero_add,fun b y z => (msCutoff_density_eq (σ:=σ) (s:=s) hτU htτ.le b y z).2]
      rw [hfun]
      apply hsum.mono
      simp only [zero_add]
      rw [←Finset.sum_mul]
      dsimp only [FD]
      linarith
    have htU : t∈Icc (0:ℝ) U := ⟨ht.1.le,ht.2.le⟩
    have hFI : 0≤FD+FK*I := by dsimp only [FD]; positivity
    have he := hEcurv.second_derivative_bound hFI ((hs.E_jets.1.1 t htU).differentiable (by simp)) z.1
    have hb := hBcurv.second_derivative_bound hFI ((hs.B_jets.1.1 t htU).differentiable (by simp)) z.1
    unfold fieldSum; linarith
  intro t ht z
  have hcont : ContinuousOn (fun r => fieldSum s r z) (Icc (0:ℝ) U) := by
    unfold fieldSum
    apply ContinuousOn.add
    · exact (((hs.E_jets.1.2 2).comp (continuous_id.prodMk continuous_const).continuousOn (fun r hr => hr))).norm
    · exact (((hs.B_jets.1.2 2).comp (continuous_id.prodMk continuous_const).continuousOn (fun r hr => hr))).norm
  have hgc : ContinuousOn (fun r => (12*FD)+(12*FK)*(∫ u in Icc (0:ℝ) r,1+g u)) (Icc (0:ℝ) U) :=
    continuousOn_const.add (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_Icc
      ((continuous_const.add hg).continuousOn.integrableOn_compact isCompact_Icc)))
  apply le_on_closure (fun r hr => hinterior r hr z)
  · simpa only [_root_.closure_Ioo hU.ne] using hcont
  · simpa only [_root_.closure_Ioo hU.ne] using hgc
  · simpa only [_root_.closure_Ioo hU.ne] using ht

end
end OAI.RVMS

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
theorem exactField : H3 := by
  intro ι _ P I v pD A cap low f e d hd H R hH L M N hL hM hN
  let σ : OAI.RVMS.Species ι := ⟨fun i => P.charge i / (P.mass i * P.c^2), fun i => P.charge i / P.ε₀,
    fun i => div_ne_zero (P.charge_ne i) (mul_ne_zero (P.mass_pos i).ne' (pow_ne_zero _ P.c_pos.ne')), fun i => div_ne_zero (P.charge_ne i) P.ε₀_pos.ne', by
      intro i; rw [show P.charge i / P.ε₀ / (P.charge i / (P.mass i * P.c^2)) = (P.mass i * P.c^2) / P.ε₀ by field_simp [P.charge_ne i]]; exact div_pos (mul_pos (P.mass_pos i) (sq_pos_of_pos P.c_pos)) P.ε₀_pos⟩
  let d' : OAI.RVMS.Datum ι := ⟨d.f₀,d.E₀,d.B₀⟩
  obtain ⟨hf,hE,hB,he,hb,hρ,h0⟩ := hd
  have hd' : OAI.RVMS.Admissible σ d' := by
    refine ⟨fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2,hE,hB,he,hb,?_,h0⟩
    intro x; change divergence d.E₀ x = _; rw [hρ,chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; dsimp [σ,d']; ring
  obtain ⟨D,K,hD,hK,h⟩ := OAI.RVMS.fieldVolterra hd' R L M N H hL hM hN hH
  refine ⟨D,hD,K,hK,?_⟩
  intro U hU hUH s hs hR hlow g hg hgb t ht z
  let s' : OAI.RVMS.Solution ι := ⟨s.f,s.E,s.B⟩
  apply h s' U _ hU hUH hR hlow.1 hlow.2.1 hlow.2.2 g hg _ t ht z
  rotate_left
  · intro u hu w; simpa only [OAI.RVMS.msSecondJetSum, add_assoc] using hgb u hu w
  obtain ⟨ff,ee,bb,hn,hlp,⟨Q,hQ,hq⟩,eq,i₀,i₁,i₂,jets⟩ := hs
  have eq' : OAI.RVMS.SlabEquations σ s' U := eq
  have before : OAI.RVMS.EquationsBefore σ s' U := by
    intro t h₀ ht
    simpa only [OAI.RVM.derivWithin_Ici_eq_Icc_of_lt _ ht] using eq' t ⟨h₀,ht.le⟩
  refine ⟨⟨ff,ee,bb,fun t ht i => hn i t ht,hlp s.E (by simp),hlp s.B (by simp),⟨Q,hQ,hq⟩,before,i₀,i₁,i₂⟩,eq',?_,?_,?_⟩
  · intro i
    refine ⟨⟨fun t ht => (ff i).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht), JetSlab.sliceJets hU (ff i)⟩,?_⟩
    intro k
    have hc := (JetSlab.sliceJets hU (ff i) k).norm.mono (show Icc 0 U ×ˢ Q ⊆ _ from fun p hp => hp.1)
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod hQ).bddAbove_image hc
    refine ⟨max 0 C,le_max_left _ _,?_⟩; intro t ht z
    by_cases hz : z∈Q
    · exact (hC ⟨(t,z),⟨ht,hz⟩,rfl⟩).trans (le_max_right _ _)
    · have hzero : iteratedFDeriv ℝ k (fun w => s.f i (t,w)) z = 0 := by
        by_contra hnon; exact hz (hq i t ht (support_iteratedFDeriv_subset k hnon))
      change ‖iteratedFDeriv ℝ k (fun w => s.f i (t,w)) z‖ ≤ _; rw [hzero,norm_zero]; exact le_max_left _ _
  · refine ⟨⟨fun t ht => ee.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht),JetSlab.sliceJets hU ee⟩,?_⟩
    intro k; obtain ⟨C,hc⟩ := jets s.E (by simp) k; exact ⟨max 0 C,le_max_left _ _,fun t ht x => (hc t ht x).trans (le_max_right _ _)⟩
  · refine ⟨⟨fun t ht => bb.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht),JetSlab.sliceJets hU bb⟩,?_⟩
    intro k; obtain ⟨C,hc⟩ := jets s.B (by simp) k; exact ⟨max 0 C,le_max_left _ _,fun t ht x => (hc t ht x).trans (le_max_right _ _)⟩

end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.exactField
