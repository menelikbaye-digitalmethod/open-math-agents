import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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

-- Source: OAI.Analysis.VlasovMaxwellMS.Model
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
end RVMS
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Model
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
structure Datum where
  f₀ : Phase → ℝ
  E₀ : Vec → Vec
  B₀ : Vec → Vec
structure Solution where
  f : Particle
  E : Field
  B : Field
def particleHalfSpace : Set (ℝ × Phase) := {z | 0 ≤ z.1}
def fieldHalfSpace : Set (ℝ × Vec) := {z | 0 ≤ z.1}
def CompactOnFiniteHorizons (s : Solution) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ t ∈ Icc 0 T, tsupport (fun z => s.f (t, z)) ⊆ K
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Retarded.ConeMotion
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
open scoped Topology
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Flow.ExtendedLorentz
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
lemma hasDerivAt_particle_along_curve {f : Particle} {X V : ℝ → Vec}
    {t : ℝ} {u K : Vec} (hf : DifferentiableAt ℝ f (t,X t,V t))
    (hX : HasDerivAt X u t) (hV : HasDerivAt V K t) :
    HasDerivAt (fun s => f (s,X s,V s))
      (deriv (fun s => f (s,X t,V t)) t +
      (∑ i : Fin 3, u i * spatialPartial (fun y => f (t,y,V t)) (X t) i) +
      (∑ i : Fin 3, K i * spatialPartial (fun v' => f (t,X t,v')) (V t) i)) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hX.prodMk hV))
  rw [full_directional_derivative hf] at h
  exact h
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
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Geometry.ParticleBySpacetime
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace RVM
open scoped Topology
lemma fderiv_q_apply (v h : Vec) : fderiv ℝ q v h = dot (velocity v) h := by
  have hc : HasDerivAt (fun r : ℝ => v+r • h) h 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) v).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h)
    change HasDerivAt (fun r : ℝ => v+r • h) (0+(1 : ℝ) • h) 0 at hh
    simpa only [zero_add, one_smul] using hh
  have hv : HasFDerivAt q (fderiv ℝ q v) (v+(0 : ℝ) • h) := by
    simpa only [zero_smul, add_zero] using
      (contDiff_q.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v).hasFDerivAt
  have h₁ := hv.comp_hasDerivAt 0 hc
  have h₂ := hasDerivAt_particle_energy hc
  have he := h₁.unique h₂
  simpa using he
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Regularity.PositiveExtension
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
lemma contDiff_positiveTimeCut (a : ℝ) : ContDiff ℝ ∞ (positiveTimeCut a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (a/4))
lemma positiveTimeCut_zero {a t : ℝ} (ha : 0<a) (ht : t≤a/4) : positiveTimeCut a t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))
lemma positiveTimeCut_one {a t : ℝ} (ha : 0<a) (ht : a/2≤t) : positiveTimeCut a t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0<a/4)).mpr
  linarith
end PositiveExtension
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Continuation.IncrementBootstrap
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
lemma norm_fderiv_q_le (v : Vec) : ‖fderiv ℝ q v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro h
  rw [fderiv_q_apply,Real.norm_eq_abs,one_mul]
  calc
    _ ≤ ‖velocity v‖ * ‖h‖ := by simpa only [dot_eq_inner] using abs_real_inner_le_norm (velocity v) h
    _ ≤ ‖h‖ := mul_le_of_le_one_left (norm_nonneg h) (norm_velocity_lt_one v).le
lemma q_lipschitz (v w : Vec) : |q w-q v| ≤ ‖w-v‖ := by
  have h := (convex_univ : Convex ℝ (univ : Set Vec)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => contDiff_q.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) x)
    (fun x _ => norm_fderiv_q_le x) (mem_univ v) (mem_univ w)
  simpa only [Real.norm_eq_abs,one_mul] using h
lemma norm_relativistic_projection_le (u h : Vec) (hu : ‖u‖ ≤ 1) :
    ‖h-dot u h • u‖ ≤ ‖h‖ := by
  have hsq : ‖h-dot u h • u‖^2 = ‖h‖^2-2*(dot u h)^2+(dot u h)^2*‖u‖^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← dot_eq_inner,
      dot_smul_right,dot_comm h u]
    ring
  have hu2 : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hh := mul_le_mul_of_nonneg_left hu2 (sq_nonneg (dot u h))
  nlinarith [norm_nonneg (h-dot u h • u),norm_nonneg h,sq_nonneg (dot u h)]
lemma norm_fderiv_velocity_le (v : Vec) : ‖fderiv ℝ velocity v‖ ≤ (q v)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (q_pos v).le)
  intro h
  rw [fderiv_velocity_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos v))]
  exact mul_le_mul_of_nonneg_left
    (norm_relativistic_projection_le _ _ (norm_velocity_lt_one v).le)
    (inv_nonneg.mpr (q_pos v).le)
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Flow.LorentzPhase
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
def lorentzPhase (E B : Vec → Vec) (z : Phase) : Phase :=
  (velocity z.2, E z.1 + cross (velocity z.2) (B z.1))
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
lemma cutLorentz_regular {E B : Field} {χ : Vec → ℝ} {T : ℝ}
    (hE : ContDiffOn ℝ 1 E fieldHalfSpace) (hB : ContDiffOn ℝ 1 B fieldHalfSpace)
    (hχ : ContDiff ℝ 1 χ) :
    ContDiffOn ℝ 1 (cutLorentz E B χ) (Icc 0 T ×ˢ (univ : Set Phase)) := by
  have hx : ContDiff ℝ 1 (fun p : ℝ × Phase => (p.1,p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hm : MapsTo (fun p : ℝ × Phase => (p.1,p.2.1))
      (Icc 0 T ×ˢ (univ : Set Phase)) fieldHalfSpace := fun _ hp => hp.1.1
  have hu : ContDiff ℝ 1 (fun p : ℝ × Phase => velocity p.2.2) :=
    contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
  exact hu.contDiffOn.prodMk
    ((hχ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.smul
      ((hE.comp hx.contDiffOn hm).add
        (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm))
          (mapsTo_univ _ _))))
lemma cutLorentz_bounded {E B : Field} {T : ℝ} (_hT : 0 ≤ T) {x₀ : Vec}
    (hE : ContinuousOn E fieldHalfSpace) (hB : ContinuousOn B fieldHalfSpace)
    (χ : ContDiffBump x₀) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ z, ‖cutLorentz E B χ (t,z)‖ ≤ L := by
  have hsub : Icc 0 T ×ˢ closedBall x₀ χ.rOut ⊆ fieldHalfSpace := fun _ hp => hp.1.1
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
lemma exists_characteristic_on_slab {E B : Field} {T t₀ : ℝ} (hT : 0 ≤ T)
    (ht₀ : t₀ ∈ Icc 0 T) (hE : ContDiffOn ℝ 1 E fieldHalfSpace)
    (hB : ContDiffOn ℝ 1 B fieldHalfSpace) (x₀ v₀ : Vec) :
    ∃ X V : ℝ → Vec, X t₀=x₀ ∧ V t₀=v₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt X (velocity (V t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt V
        (E (t,X t)+cross (velocity (V t)) (B (t,X t))) (Icc 0 T) t) ∧
      LipschitzOnWith 1 X (Icc 0 T) := by
  let χ : ContDiffBump x₀ := ⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩ := cutLorentz_bounded hT hE.continuousOn hB.continuousOn χ
  obtain ⟨α,hα₀,hα⟩ := exists_bounded_ode_on_Icc hT ht₀ hL
    (cutLorentz_regular hE hB χ.contDiff) hbound (x₀,v₀)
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
    change dist (α t).1 x₀ ≤ T+1
    have hd : dist t t₀ ≤ T := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
    linarith
  refine ⟨(fun r => (α r).1),(fun r => (α r).2),congrArg Prod.fst hα₀,
    congrArg Prod.snd hα₀,hX,?_,hLip⟩
  intro t ht
  have hv : HasDerivWithinAt (fun r => (α r).2)
      (χ (α t).1 • (E (t,(α t).1)+cross (velocity (α t).2) (B (t,(α t).1)))) (Icc 0 T) t :=
    (hα t ht).snd
  simpa only [hone t ht,one_smul] using hv
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Maxwell.ExtendedField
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
end TimeFlow
def lorentzField (E B : Field) (z : ℝ × Phase) : Phase :=
  lorentzPhase (fun x => E (z.1,x)) (fun x => B (z.1,x)) z.2
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Flow.WithinFlow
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

-- Source: OAI.Analysis.VlasovMaxwell.Population.NullConeFlux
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
def velocityProjection (u b : Vec) : Vec := b - dot u b • u
lemma velocityProjection_norm (u b : Vec) (hu : ‖u‖ ≤ 1) :
    ‖velocityProjection u b‖ ≤ ‖b‖ := by
  have hsq : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  have he : ‖velocityProjection u b‖^2 =
      ‖b‖^2 - 2*(dot u b)^2+(dot u b)^2*‖u‖^2 := by
    rw [velocityProjection,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,inner_smul_right,← dot_eq_inner,dot_comm b u]
    ring
  have hh := mul_le_mul_of_nonneg_left hsq (sq_nonneg (dot u b))
  nlinarith [norm_nonneg (velocityProjection u b), norm_nonneg b]
lemma cross_sub_left (a b c : Vec) : cross (a-b) c = cross a c-cross b c := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma cross_sub_right (a b c : Vec) : cross a (b-c) = cross a b-cross a c := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma abs_dot_le (a b : Vec) : |dot a b| ≤ ‖a‖*‖b‖ := by
  rw [dot_eq_inner]
  exact abs_real_inner_le_norm a b
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.Geometry.UpperTimeCut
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
lemma upperTimeCut_nonneg (τ H t : ℝ) : 0 ≤ upperTimeCut τ H t :=
  Real.smoothTransition.nonneg _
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

-- Source: OAI.Analysis.VlasovMaxwell.LocalPDE.PicardBoundary
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma smooth_compact_lipschitz {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : U → W}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y, ‖f y-f x‖≤C*‖y-x‖ := by
  obtain ⟨D,hD⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hc.fderiv ℝ)
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro x y
  exact (convex_univ : Convex ℝ (univ : Set U)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by norm_num) z)
    (fun z _ => (hD z).trans (le_max_left _ _)) (mem_univ x) (mem_univ y)
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwell.LocalPDE.PicardContraction
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma velocity_global_lipschitz (v w : Vec) : ‖velocity w-velocity v‖≤‖w-v‖ := by
  have hh := (convex_univ : Convex ℝ (univ : Set Vec)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (contDiff_velocity (k:=1)).differentiable (by norm_num) x)
    (C:=1) (fun x _ => (norm_fderiv_velocity_le x).trans ((inv_le_one₀ (q_pos x)).mpr (by
      have hq := q_sq x
      nlinarith [q_pos x,sq_nonneg ‖x‖]))) (mem_univ v) (mem_univ w)
  simpa only [one_mul] using hh
lemma lorentzField_difference_bound {E B E' B' : Field} {t L N D : ℝ}
    (hL : 0≤L) (hN : 0≤N) (hD : 0≤D)
    (hB : ∀ x, ‖B (t,x)‖≤L)
    (hEx : ∀ x y, ‖E (t,y)-E (t,x)‖≤N*‖y-x‖)
    (hBx : ∀ x y, ‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEd : ∀ x, ‖E (t,x)-E' (t,x)‖≤D)
    (hBd : ∀ x, ‖B (t,x)-B' (t,x)‖≤D) (z z' : Phase) :
    ‖lorentzField E B (t,z)-lorentzField E' B' (t,z')‖≤(1+2*N+L)*‖z-z'‖+2*D := by
  have hpos : ‖z.1-z'.1‖≤‖z-z'‖ := by simpa only [Prod.fst_sub] using norm_fst_le (z-z')
  have hvel : ‖z.2-z'.2‖≤‖z-z'‖ := by simpa only [Prod.snd_sub] using norm_snd_le (z-z')
  have hu : ‖velocity z.2‖≤1 := (norm_velocity_lt_one _).le
  have hu' : ‖velocity z'.2‖≤1 := (norm_velocity_lt_one _).le
  have hUd : ‖velocity z.2-velocity z'.2‖≤‖z-z'‖ := (velocity_global_lipschitz z'.2 z.2).trans hvel
  have hF : ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))-
      (E' (t,z'.1)+cross (velocity z'.2) (B' (t,z'.1)))‖≤(2*N+L)*‖z-z'‖+2*D := by
    have he : E (t,z.1)+cross (velocity z.2) (B (t,z.1))-
        (E' (t,z'.1)+cross (velocity z'.2) (B' (t,z'.1)))=
        (E (t,z.1)-E (t,z'.1))+(E (t,z'.1)-E' (t,z'.1))+
        cross (velocity z.2-velocity z'.2) (B (t,z.1))+
        cross (velocity z'.2) (B (t,z.1)-B (t,z'.1))+
        cross (velocity z'.2) (B (t,z'.1)-B' (t,z'.1)) := by
      rw [cross_sub_left,cross_sub_right,cross_sub_right]
      abel
    rw [he]
    have h₁ := (hEx z'.1 z.1).trans (mul_le_mul_of_nonneg_left hpos hN)
    have h₂ := hEd z'.1
    have h₃ := (norm_cross_le _ _).trans (mul_le_mul hUd (hB z.1) (norm_nonneg _) (norm_nonneg _))
    have h₄ := (norm_cross_le _ _).trans (mul_le_mul hu' ((hBx z'.1 z.1).trans
      (mul_le_mul_of_nonneg_left hpos hN)) (norm_nonneg _) zero_le_one)
    have h₅ := (norm_cross_le _ _).trans (mul_le_mul hu' (hBd z'.1) (norm_nonneg _) zero_le_one)
    have hh := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅)
    exact hh.trans_eq (by ring)
  simp only [lorentzField]
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub]
  apply max_le
  · exact hUd.trans (by nlinarith [norm_nonneg (z-z')])
  · exact hF.trans (by nlinarith [norm_nonneg (z-z')])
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

-- Source: OAI.Analysis.VlasovMaxwell.Regularity.CurvatureBounds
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
lemma smooth_compact_curvature {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : U → W}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ H : ℝ, 0≤H ∧ CurvatureBound f H := by
  obtain ⟨H,hH,hD⟩ := smooth_compact_lipschitz
    (hf.fderiv_right (by decide)) (hc.fderiv ℝ)
  exact ⟨2*H,by positivity,curvature_of_fderiv_lipschitz (hf.differentiable (by simp)) hH hD⟩
lemma CurvatureBound.triple {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H L : ℝ} (hc : CurvatureBound f H) (hH : 0≤H) (_hL : 0≤L)
    (hl : ∀ x y, ‖f y-f x‖≤L*‖y-x‖) (a b c : U) :
    ‖f a+f b-(2:ℝ) • f c‖≤H*‖a-b‖^2+L*‖a+b-(2:ℝ) • c‖ := by
  let m := (1/2:ℝ) • (a+b)
  let v := (1/2:ℝ) • (a-b)
  have hp : m+v=a := by dsimp [m,v]; module
  have hm : m-v=b := by dsimp [m,v]; module
  have hb := hc m v
  rw [hp,hm] at hb
  have hv : ‖v‖≤‖a-b‖ := by dsimp [v]; rw [norm_smul,Real.norm_eq_abs]; norm_num; nlinarith [norm_nonneg (a-b)]
  have hmd : (2:ℝ) • (m-c)=a+b-(2:ℝ) • c := by dsimp [m]; module
  have hde : f a+f b-(2:ℝ) • f c =
      (f a+f b-(2:ℝ) • f m)+(2:ℝ) • (f m-f c) := by module
  rw [hde]
  have hh := hl c m
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)
  have hscale : 2*‖m-c‖=‖a+b-(2:ℝ) • c‖ := by rw [← hmd,norm_smul,Real.norm_eq_abs]; norm_num
  have hscale' := congrArg (fun r : ℝ => L*r) hscale
  have hnorm : ‖(2:ℝ) • (f m-f c)‖≤L*‖a+b-(2:ℝ) • c‖ := by
    rw [norm_smul,Real.norm_eq_abs]; norm_num
    nlinarith [hh',hscale']
  exact (norm_add_le _ _).trans (add_le_add (hb.trans
    (mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hv) hH)) hnorm)
lemma inverse_q_lipschitz (v w : Vec) : |(q w)⁻¹-(q v)⁻¹|≤‖w-v‖ := by
  have hv : 1≤q v := by nlinarith [q_sq v,q_pos v,sq_nonneg ‖v‖]
  have hw : 1≤q w := by nlinarith [q_sq w,q_pos w,sq_nonneg ‖w‖]
  have he : (q w)⁻¹-(q v)⁻¹=(q v-q w)/(q w*q v) := by field_simp
  rw [he,abs_div,abs_of_pos (mul_pos (q_pos w) (q_pos v)),abs_sub_comm]
  exact (div_le_self (abs_nonneg _) (by nlinarith : 1≤q w*q v)).trans (q_lipschitz v w)
lemma velocityProjection_parameter_lipschitz {u v : Vec} (hu : ‖u‖≤1) (hv : ‖v‖≤1) (h : Vec) :
    ‖velocityProjection u h-velocityProjection v h‖≤2*‖u-v‖*‖h‖ := by
  have he : velocityProjection u h-velocityProjection v h=
      -(dot (u-v) h • u+dot v h • (u-v)) := by
    simp only [velocityProjection,dot_sub_left,sub_smul,smul_sub]
    module
  rw [he,norm_neg]
  have h₁ : ‖dot (u-v) h • u‖≤‖u-v‖*‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (abs_dot_le _ _) hu (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h₂ : ‖dot v h • (u-v)‖≤‖u-v‖*‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_right ((abs_dot_le v h).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg h))) (norm_nonneg (u-v))
    exact hh.trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
lemma fderiv_velocity_lipschitz (v w : Vec) :
    ‖fderiv ℝ velocity w-fderiv ℝ velocity v‖≤3*‖w-v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hu := (norm_velocity_lt_one w).le
  have hv := (norm_velocity_lt_one v).le
  have hh : (1:ℝ)≤q v := by nlinarith [q_sq v,q_pos v,sq_nonneg ‖v‖]
  have hq : 0≤(q v)⁻¹ := inv_nonneg.mpr (q_pos v).le
  have hq1 : (q v)⁻¹≤1 := (inv_le_one₀ (q_pos v)).mpr hh
  have he : (fderiv ℝ velocity w-fderiv ℝ velocity v) h =
      ((q w)⁻¹-(q v)⁻¹) • velocityProjection (velocity w) h+
      (q v)⁻¹ • (velocityProjection (velocity w) h-velocityProjection (velocity v) h) := by
    simp only [sub_apply,fderiv_velocity_apply,velocityProjection,sub_smul,smul_sub]
    module
  rw [he]
  have h₁ : ‖((q w)⁻¹-(q v)⁻¹) • velocityProjection (velocity w) h‖≤‖w-v‖*‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (inverse_q_lipschitz v w) (velocityProjection_norm _ _ hu)
      (norm_nonneg _) (norm_nonneg _)
  have h₂ : ‖(q v)⁻¹ • (velocityProjection (velocity w) h-velocityProjection (velocity v) h)‖≤
      2*‖w-v‖*‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
    have hp := (velocityProjection_parameter_lipschitz hu hv h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (velocity_global_lipschitz v w)
        (by norm_num)) (norm_nonneg h))
    exact (mul_le_mul hq1 hp (norm_nonneg _) zero_le_one).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
lemma velocity_curvature : CurvatureBound velocity 6 := by
  convert curvature_of_fderiv_lipschitz
    (contDiff_velocity.differentiable (by simp : (∞:ℕ∞ω)≠0)) (by norm_num : (0:ℝ)≤3)
    fderiv_velocity_lipschitz using 1
  norm_num
lemma CurvatureBound.precomp_linear {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {H : ℝ}
    (hf : CurvatureBound f H) (hH : 0≤H) (A : U →L[ℝ] V) (hA : ∀ v, ‖A v‖≤‖v‖) :
    CurvatureBound (f ∘ A) H := by
  intro x v
  simp only [Function.comp_def,map_add,map_sub]
  exact (hf (A x) (A v)).trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hA v)) hH)
lemma CurvatureBound.add {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K) :
    CurvatureBound (fun x => f x+g x) (H+K) := by
  intro x v
  have he : f (x+v)+g (x+v)+(f (x-v)+g (x-v))-(2:ℝ) • (f x+g x)=
      (f (x+v)+f (x-v)-(2:ℝ) • f x)+(g (x+v)+g (x-v)-(2:ℝ) • g x) := by module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (hf x v) (hg x v))).trans_eq (by ring)
lemma CurvatureBound.cross_product {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f g : U → Vec} {A B L N H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K)
    (hA : 0≤A) (_hB : 0≤B) (hL : 0≤L) (_hN : 0≤N) (hH : 0≤H) (_hK : 0≤K)
    (hfb : ∀ x, ‖f x‖≤A) (hgb : ∀ x, ‖g x‖≤B)
    (hfl : ∀ x y, ‖f y-f x‖≤L*‖y-x‖) (hgl : ∀ x y, ‖g y-g x‖≤N*‖y-x‖) :
    CurvatureBound (fun x => cross (f x) (g x)) (H*B+A*K+2*L*N) := by
  intro x v
  have he : cross (f (x+v)) (g (x+v))+cross (f (x-v)) (g (x-v))-
      (2:ℝ) • cross (f x) (g x)=
      cross (f (x+v)+f (x-v)-(2:ℝ) • f x) (g x)+
      cross (f x) (g (x+v)+g (x-v)-(2:ℝ) • g x)+
      cross (f (x+v)-f x) (g (x+v)-g x)+cross (f (x-v)-f x) (g (x-v)-g x) := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have h₁ := (norm_cross_le _ _).trans (mul_le_mul (hf x v) (hgb x) (norm_nonneg _) (by positivity))
  have h₂ := (norm_cross_le _ _).trans (mul_le_mul (hfb x) (hg x v) (norm_nonneg _) hA)
  have h₃ : ‖cross (f (x+v)-f x) (g (x+v)-g x)‖≤(L*‖v‖)*(N*‖v‖) := by
    have hp := hfl x (x+v)
    have hq := hgl x (x+v)
    simp only [add_sub_cancel_left] at hp hq
    exact (norm_cross_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) (by positivity))
  have h₄ : ‖cross (f (x-v)-f x) (g (x-v)-g x)‖≤(L*‖v‖)*(N*‖v‖) := by
    have hp := hfl x (x-v)
    have hq := hgl x (x-v)
    simp only [sub_sub_cancel_left,norm_neg] at hp hq
    exact (norm_cross_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) (by positivity))
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)).trans_eq (by ring)
lemma lorentzField_curvature {E B : Field} {t L N H : ℝ}
    (hL : 0≤L) (hN : 0≤N) (hH : 0≤H)
    (hBb : ∀ x, ‖B (t,x)‖≤L)
    (hBx : ∀ x y, ‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEc : CurvatureBound (fun x => E (t,x)) H)
    (hBc : CurvatureBound (fun x => B (t,x)) H) :
    CurvatureBound (fun z => lorentzField E B (t,z)) (6+6*L+2*H+2*N) := by
  let u : Phase → Vec := fun z => velocity z.2
  let g : Phase → Vec := fun z => B (t,z.1)
  have hu : CurvatureBound u 6 := velocity_curvature.precomp_linear (by norm_num)
    (ContinuousLinearMap.snd ℝ Vec Vec) (fun z => norm_snd_le z)
  have hg : CurvatureBound g H := hBc.precomp_linear hH
    (ContinuousLinearMap.fst ℝ Vec Vec) (fun z => norm_fst_le z)
  have he : CurvatureBound (fun z : Phase => E (t,z.1)) H := hEc.precomp_linear hH
    (ContinuousLinearMap.fst ℝ Vec Vec) (fun z => norm_fst_le z)
  have hul (z w : Phase) : ‖u w-u z‖≤1*‖w-z‖ := by
    change ‖velocity w.2-velocity z.2‖≤1*‖w-z‖
    rw [one_mul]
    exact (velocity_global_lipschitz z.2 w.2).trans (norm_snd_le (w-z))
  have hgl (z w : Phase) : ‖g w-g z‖≤N*‖w-z‖ :=
    (hBx z.1 w.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (w-z)) hN)
  have hc := hu.cross_product hg (by norm_num) hL (by norm_num) hN (by norm_num) hH
    (fun z => (norm_velocity_lt_one z.2).le) (fun z => hBb z.1) hul hgl
  have hforce := he.add hc
  intro z v
  change ‖(u (z+v),E (t,(z+v).1)+cross (u (z+v)) (g (z+v)))+
    (u (z-v),E (t,(z-v).1)+cross (u (z-v)) (g (z-v)))-
    (2:ℝ) • (u z,E (t,z.1)+cross (u z) (g z))‖≤_
  rw [Prod.norm_def,max_le_iff]
  constructor
  · have hh := hu z v
    simp only [Prod.fst_sub,Prod.fst_add,Prod.smul_fst]
    nlinarith [hh,sq_nonneg ‖v‖,mul_nonneg hL (sq_nonneg ‖v‖),
      mul_nonneg hH (sq_nonneg ‖v‖),mul_nonneg hN (sq_nonneg ‖v‖)]
  · have hh := hforce z v
    simp only [Prod.snd_sub,Prod.snd_add,Prod.smul_snd]
    nlinarith [hh,sq_nonneg ‖v‖]
lemma CurvatureBound.mono {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H K : ℝ} (hf : CurvatureBound f H) (h : H≤K) : CurvatureBound f K :=
  fun x v => (hf x v).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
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
lemma variable_integral_gronwall_bound {f b : ℝ → ℝ} (hf : Continuous f)
    (hb : Continuous b) {a T : ℝ} (hb0 : ∀ t∈Icc (0:ℝ) T,0≤b t)
    (hbound : ∀ t∈Icc (0:ℝ) T,f t≤a+∫ r in 0..t,b r*f r) :
    ∀ t∈Icc (0:ℝ) T,f t≤a*Real.exp (∫ r in 0..t,b r) := by
  let G : ℝ → ℝ := fun t => a+∫ r in 0..t,b r*f r
  let B : ℝ → ℝ := fun t => ∫ r in 0..t,b r
  have hG : Continuous G := continuous_const.add
    (intervalIntegral.continuous_primitive (hb.mul hf).intervalIntegrable 0)
  have hB : Continuous B := intervalIntegral.continuous_primitive hb.intervalIntegrable 0
  have hdG (t : ℝ) : HasDerivAt G (b t*f t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right ((hb.mul hf).intervalIntegrable 0 t)
      (hb.mul hf).stronglyMeasurable.stronglyMeasurableAtFilter (hb.mul hf).continuousAt).const_add a
  have hdB (t : ℝ) : HasDerivAt B (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  let H : ℝ → ℝ := fun t => Real.exp (-B t)*G t
  have hdH (t : ℝ) : HasDerivAt H
      (Real.exp (-B t)*(b t*f t-b t*G t)) t := by
    have hd := ((hdB t).neg.exp.mul (hdG t))
    change HasDerivAt H ((Real.exp (-B t))*(-b t)*G t+Real.exp (-B t)*(b t*f t)) t at hd
    convert hd using 1
    ring
  have hmono : AntitoneOn H (Icc (0:ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((Real.continuous_exp.comp hB.neg).mul hG).continuousOn) (fun t ht => (hdH t).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv H t ≤ 0
    rw [(hdH t).deriv]
    have ht' : t∈Icc (0:ℝ) T := interior_subset ht
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hbound t ht') (hb0 t ht'))
  intro t ht
  have hh := hmono (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1
  have hh' : Real.exp (-B t)*G t≤a := by
    simpa only [H,G,B,intervalIntegral.integral_same,add_zero,neg_zero,Real.exp_zero,one_mul] using hh
  have hs := mul_le_mul_of_nonneg_left hh' (Real.exp_pos (B t)).le
  have he : Real.exp (B t)*(Real.exp (-B t)*G t)=G t := by
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [he] at hs
  exact (hbound t ht).trans (by simpa only [G,B,mul_comm] using hs)
lemma variable_integral_gronwall_bound_on {f b : ℝ → ℝ} {a T : ℝ} (hT : 0≤T)
    (hf : ContinuousOn f (Icc (0:ℝ) T)) (hb : ContinuousOn b (Icc (0:ℝ) T))
    (hb0 : ∀ t∈Icc (0:ℝ) T,0≤b t)
    (hbound : ∀ t∈Icc (0:ℝ) T,f t≤a+∫ r in 0..t,b r*f r) :
    ∀ t∈Icc (0:ℝ) T,f t≤a*Real.exp (∫ r in 0..t,b r) := by
  let p : ℝ → ℝ := fun r => max 0 (min T r)
  have hp : ∀ r, p r∈Icc (0:ℝ) T := fun r =>
    ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have he (r : ℝ) (hr : r∈Icc (0:ℝ) T) : p r=r := by
    dsimp [p]; rw [min_eq_right hr.2,max_eq_right hr.1]
  have hcp : Continuous p := by fun_prop
  have hh := variable_integral_gronwall_bound
    (hf.comp_continuous hcp hp) (hb.comp_continuous hcp hp)
    (fun r hr => hb0 (p r) (hp r)) (a:=a) (T:=T) (fun r hr => by
      simpa only [Function.comp_apply,he r hr] using (hbound r hr).trans_eq
        (congrArg (a+·) (intervalIntegral.integral_congr (fun u hu => by
          have hu' : u∈Icc (0:ℝ) T := ⟨(uIcc_of_le hr.1 ▸ hu).1,(uIcc_of_le hr.1 ▸ hu).2.trans hr.2⟩
          simp only [he u hu']))))
  intro t ht
  have hi : (∫ r in 0..t,(b ∘ p) r)=∫ r in 0..t,b r :=
    intervalIntegral.integral_congr (fun r hr => by
      have hr' : r∈Icc (0:ℝ) T := ⟨(uIcc_of_le ht.1 ▸ hr).1,(uIcc_of_le ht.1 ▸ hr).2.trans ht.2⟩
      simp only [Function.comp_apply,he r hr'])
  have hout := hh t ht
  rw [hi] at hout
  simpa only [Function.comp_apply,he t ht] using hout
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma norm_ode_volterra_bound {z dz : ℝ → E} {b : ℝ → ℝ} {T : ℝ} (hT : 0≤T)
    (hz : ContinuousOn z (Icc (0:ℝ) T)) (hdz : ContinuousOn dz (Icc (0:ℝ) T))
    (hb : ContinuousOn b (Icc (0:ℝ) T)) (hb0 : ∀ r∈Icc (0:ℝ) T,0≤b r)
    (hder : ∀ r∈Ioo (0:ℝ) T,HasDerivAt z (dz r) r)
    (hbound : ∀ r∈Icc (0:ℝ) T,‖dz r‖≤b r*‖z r‖) :
    ∀ t∈Icc (0:ℝ) T,‖z t‖≤‖z 0‖*Real.exp (∫ r in 0..t,b r) := by
  apply variable_integral_gronwall_bound_on hT hz.norm hb hb0
  intro t ht
  have hsub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := fun r hr => ⟨hr.1,hr.2.trans ht.2⟩
  have hi : IntervalIntegrable dz volume 0 t := (hdz.mono hsub).intervalIntegrable_of_Icc ht.1
  have he : ∫ r in 0..t,dz r=z t-z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hz.mono hsub)
      (fun r hr => hder r ⟨hr.1,hr.2.trans_le ht.2⟩) hi
  calc
    ‖z t‖ = ‖z 0+∫ r in 0..t,dz r‖ := by rw [he]; congr 1; abel
    _ ≤ ‖z 0‖+∫ r in 0..t,‖dz r‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
    _ ≤ ‖z 0‖+∫ r in 0..t,b r*‖z r‖ := by
      apply add_le_add le_rfl
      apply intervalIntegral.integral_mono_on ht.1 hi.norm
        (((hb.mul hz.norm).mono hsub).intervalIntegrable_of_Icc ht.1)
      exact fun r hr => hbound r (hsub hr)
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section
lemma continuousOn_lorentz_along {E B : Field} {α : ℝ → Phase} {T : ℝ}
    (hE : ContDiffOn ℝ 1 E fieldHalfSpace) (hB : ContDiffOn ℝ 1 B fieldHalfSpace)
    (hα : ContinuousOn α (Icc (0:ℝ) T)) :
    ContinuousOn (fun r => lorentzField E B (r,α r)) (Icc (0:ℝ) T) := by
  have hx : ContinuousOn (fun r => (r,(α r).1)) (Icc (0:ℝ) T) := continuousOn_id.prodMk hα.fst
  have hm : MapsTo (fun r => (r,(α r).1)) (Icc (0:ℝ) T) fieldHalfSpace := fun r hr => hr.1
  have hu : ContinuousOn (fun r => velocity (α r).2) (Icc (0:ℝ) T) :=
    (contDiff_velocity (k:=1)).continuous.comp_continuousOn hα.snd
  exact hu.prodMk ((hE.continuousOn.comp hx hm).add
    ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.prodMk (hB.continuousOn.comp hx hm))))
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma norm_ode_inhomogeneous_bound {z dz : ℝ → E} {c : ℝ → ℝ} {T K : ℝ}
    (hT : 0≤T) (hK : 0≤K)
    (hz : ContinuousOn z (Icc (0:ℝ) T)) (hdz : ContinuousOn dz (Icc (0:ℝ) T))
    (hc : ContinuousOn c (Icc (0:ℝ) T)) (hc0 : ∀ r∈Icc (0:ℝ) T,0≤c r)
    (hder : ∀ r∈Ioo (0:ℝ) T,HasDerivAt z (dz r) r)
    (hbound : ∀ r∈Icc (0:ℝ) T,‖dz r‖≤K*‖z r‖+c r) :
    ∀ t∈Icc (0:ℝ) T,‖z t‖≤(‖z 0‖+∫ r in 0..T,c r)*Real.exp (K*t) := by
  have hb : ∀ t∈Icc (0:ℝ) T,‖z t‖≤(‖z 0‖+∫ r in 0..T,c r)+∫ r in 0..t,K*‖z r‖ := by
    intro t ht
    have hsub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := fun r hr => ⟨hr.1,hr.2.trans ht.2⟩
    have hi : IntervalIntegrable dz volume 0 t := (hdz.mono hsub).intervalIntegrable_of_Icc ht.1
    have he : ∫ r in 0..t,dz r=z t-z 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hz.mono hsub)
        (fun r hr => hder r ⟨hr.1,hr.2.trans_le ht.2⟩) hi
    have hci : IntervalIntegrable c volume 0 t := (hc.mono hsub).intervalIntegrable_of_Icc ht.1
    have hki : IntervalIntegrable (fun r => K*‖z r‖) volume 0 t := ((continuousOn_const.mul hz.norm).mono hsub).intervalIntegrable_of_Icc ht.1
    have hcle : (∫ r in 0..t,c r)≤∫ r in 0..T,c r := by
      apply intervalIntegral.integral_mono_interval (μ:=volume) le_rfl ht.1 ht.2 _
        (hc.intervalIntegrable_of_Icc hT)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hc0 r ⟨hr.1.le,hr.2⟩
    calc
      ‖z t‖ = ‖z 0+∫ r in 0..t,dz r‖ := by rw [he]; congr 1; abel
      _ ≤ ‖z 0‖+∫ r in 0..t,‖dz r‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
      _ ≤ ‖z 0‖+∫ r in 0..t,K*‖z r‖+c r := by
        apply add_le_add le_rfl
        exact intervalIntegral.integral_mono_on ht.1 hi.norm (hki.add hci) (fun r hr => hbound r (hsub hr))
      _ ≤ _ := by rw [intervalIntegral.integral_add hki hci]; linarith
  have hh := variable_integral_gronwall_bound_on hT hz.norm continuousOn_const (fun _ _ => hK) hb
  intro t ht
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t K] using hh t ht
lemma backward_norm_ode_uniform_bound {z dz : ℝ → E} {T K : ℝ}
    (hT : 0≤T) (hK : 0≤K)
    (hz : ContinuousOn z (Icc (0:ℝ) T)) (hdz : ContinuousOn dz (Icc (0:ℝ) T))
    (hder : ∀ r∈Ioo (0:ℝ) T,HasDerivAt z (dz r) r)
    (hbound : ∀ r∈Icc (0:ℝ) T,‖dz r‖≤K*‖z r‖) :
    ∀ t∈Icc (0:ℝ) T,‖z t‖≤‖z T‖*Real.exp (K*T) := by
  have hm : MapsTo (fun r:ℝ => T-r) (Icc (0:ℝ) T) (Icc (0:ℝ) T) :=
    fun r hr => ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  have hc : Continuous (fun r:ℝ => T-r) := continuous_const.sub continuous_id
  have he (r : ℝ) (hr : r∈Ioo (0:ℝ) T) :
      HasDerivAt (fun u => z (T-u)) (-dz (T-r)) r := by
    have hd := (hder (T-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩).scomp r
      ((hasDerivAt_id r).const_sub T)
    simpa only [one_smul,neg_smul,Function.comp_def] using hd
  have hh := norm_ode_volterra_bound hT (hz.comp hc.continuousOn hm)
    (hdz.neg.comp hc.continuousOn hm) continuousOn_const (fun _ _ => hK) he (fun r hr => by
      simpa only [Function.comp_apply,Pi.neg_apply,norm_neg] using hbound (T-r) (hm hr))
  intro t ht
  have h := hh (T-t) (hm ht)
  simp only [Function.comp_apply,sub_zero,sub_sub_cancel,intervalIntegral.integral_const,smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1])) (norm_nonneg _))
lemma backward_norm_ode_inhomogeneous_bound {z dz : ℝ → E} {c : ℝ → ℝ} {T K : ℝ}
    (hT : 0≤T) (hK : 0≤K)
    (hz : ContinuousOn z (Icc (0:ℝ) T)) (hdz : ContinuousOn dz (Icc (0:ℝ) T))
    (hc : ContinuousOn c (Icc (0:ℝ) T)) (hc0 : ∀ r∈Icc (0:ℝ) T,0≤c r)
    (hder : ∀ r∈Ioo (0:ℝ) T,HasDerivAt z (dz r) r)
    (hbound : ∀ r∈Icc (0:ℝ) T,‖dz r‖≤K*‖z r‖+c r) :
    ‖z 0‖≤(‖z T‖+∫ r in 0..T,c r)*Real.exp (K*T) := by
  have hm : MapsTo (fun r:ℝ => T-r) (Icc (0:ℝ) T) (Icc (0:ℝ) T) :=
    fun r hr => ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  have hc' : Continuous (fun r:ℝ => T-r) := continuous_const.sub continuous_id
  have he (r : ℝ) (hr : r∈Ioo (0:ℝ) T) :
      HasDerivAt (fun u => z (T-u)) (-dz (T-r)) r := by
    have hd := (hder (T-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩).scomp r
      ((hasDerivAt_id r).const_sub T)
    simpa only [one_smul,neg_smul,Function.comp_def] using hd
  have hh := norm_ode_inhomogeneous_bound hT hK (hz.comp hc'.continuousOn hm)
    (hdz.neg.comp hc'.continuousOn hm) (hc.comp hc'.continuousOn hm)
    (fun r hr => hc0 (T-r) (hm hr)) he (fun r hr => by
      simpa only [Function.comp_apply,Pi.neg_apply,norm_neg] using hbound (T-r) (hm hr)) T ⟨hT,le_rfl⟩
  simpa only [Function.comp_apply,sub_self,sub_zero,intervalIntegral.integral_comp_sub_left] using hh
end
lemma characteristic_separation_uniform {E B : Field} {α γ : ℝ → Phase} {T L N : ℝ}
    (hT : 0≤T) (hL : 0≤L) (hN : 0≤N)
    (hE : ContDiffOn ℝ 1 E fieldHalfSpace) (hB : ContDiffOn ℝ 1 B fieldHalfSpace)
    (hα : ContinuousOn α (Icc (0:ℝ) T)) (hγ : ContinuousOn γ (Icc (0:ℝ) T))
    (hdα : ∀ r∈Ioo (0:ℝ) T,HasDerivAt α (lorentzField E B (r,α r)) r)
    (hdγ : ∀ r∈Ioo (0:ℝ) T,HasDerivAt γ (lorentzField E B (r,γ r)) r)
    (hBb : ∀ r∈Icc (0:ℝ) T,∀ x,‖B (r,x)‖≤L)
    (hEx : ∀ r∈Icc (0:ℝ) T,∀ x y,‖E (r,y)-E (r,x)‖≤N*‖y-x‖)
    (hBx : ∀ r∈Icc (0:ℝ) T,∀ x y,‖B (r,y)-B (r,x)‖≤N*‖y-x‖) :
    ∀ r∈Icc (0:ℝ) T,‖α r-γ r‖≤‖α T-γ T‖*Real.exp ((1+2*N+L)*T) := by
  apply backward_norm_ode_uniform_bound hT (by positivity : 0≤1+2*N+L) (hα.sub hγ)
    ((continuousOn_lorentz_along hE hB hα).sub (continuousOn_lorentz_along hE hB hγ))
    (fun r hr => (hdα r hr).sub (hdγ r hr))
  intro r hr
  exact (lorentzField_difference_bound hL hN (D:=0) le_rfl (hBb r hr) (hEx r hr) (hBx r hr)
    (by intros; simp) (by intros; simp) (α r) (γ r)).trans_eq (by simp)
lemma characteristic_curvature_volterra {E B : Field} {α β γ : ℝ → Phase}
    {T L N : ℝ} {g : ℝ → ℝ} {z v : Phase}
    (hT : 0≤T) (hL : 0≤L) (hN : 0≤N)
    (hE : ContDiffOn ℝ 1 E fieldHalfSpace) (hB : ContDiffOn ℝ 1 B fieldHalfSpace)
    (hα : ContinuousOn α (Icc (0:ℝ) T)) (hβ : ContinuousOn β (Icc (0:ℝ) T))
    (hγ : ContinuousOn γ (Icc (0:ℝ) T))
    (hdα : ∀ r∈Ioo (0:ℝ) T,HasDerivAt α (lorentzField E B (r,α r)) r)
    (hdβ : ∀ r∈Ioo (0:ℝ) T,HasDerivAt β (lorentzField E B (r,β r)) r)
    (hdγ : ∀ r∈Ioo (0:ℝ) T,HasDerivAt γ (lorentzField E B (r,γ r)) r)
    (hαT : α T=z+v) (hβT : β T=z-v) (hγT : γ T=z)
    (hBb : ∀ r∈Icc (0:ℝ) T,∀ x,‖B (r,x)‖≤L)
    (hEx : ∀ r∈Icc (0:ℝ) T,∀ x y,‖E (r,y)-E (r,x)‖≤N*‖y-x‖)
    (hBx : ∀ r∈Icc (0:ℝ) T,∀ x y,‖B (r,y)-B (r,x)‖≤N*‖y-x‖)
    (hg : ContinuousOn g (Icc (0:ℝ) T)) (hg0 : ∀ r∈Icc (0:ℝ) T,0≤g r)
    (hEc : ∀ r∈Icc (0:ℝ) T,CurvatureBound (fun x => E (r,x)) (g r))
    (hBc : ∀ r∈Icc (0:ℝ) T,CurvatureBound (fun x => B (r,x)) (g r)) :
    ‖α 0+β 0-(2:ℝ) • γ 0‖≤
      (4*(Real.exp ((1+2*N+L)*T))^3*(∫ r in 0..T,6+6*L+2*g r+2*N))*‖v‖^2 := by
  let K := 1+2*N+L
  let Q := Real.exp (K*T)
  let C := fun r => 6+6*L+2*g r+2*N
  let δ := fun r => α r+β r-(2:ℝ) • γ r
  let dδ := fun r => lorentzField E B (r,α r)+lorentzField E B (r,β r)-
    (2:ℝ) • lorentzField E B (r,γ r)
  have hK : 0≤K := by dsimp [K]; positivity
  have hQ : 0<Q := Real.exp_pos _
  have hC : ∀ r∈Icc (0:ℝ) T,0≤C r := by intro r hr; dsimp [C]; have := hg0 r hr; positivity
  have hdc : ContinuousOn δ (Icc (0:ℝ) T) := (hα.add hβ).sub (hγ.const_smul (2:ℝ))
  have hddc : ContinuousOn dδ (Icc (0:ℝ) T) :=
    ((continuousOn_lorentz_along hE hB hα).add (continuousOn_lorentz_along hE hB hβ)).sub
      ((continuousOn_lorentz_along hE hB hγ).const_smul (2:ℝ))
  have hder : ∀ r∈Ioo (0:ℝ) T,HasDerivAt δ (dδ r) r :=
    fun r hr => ((hdα r hr).add (hdβ r hr)).sub ((hdγ r hr).const_smul (2:ℝ))
  have hsep := characteristic_separation_uniform hT hL hN hE hB hα hβ hdα hdβ hBb hEx hBx
  have hdT : δ T=0 := by dsimp [δ]; rw [hαT,hβT,hγT]; module
  have hb : ∀ r∈Icc (0:ℝ) T,‖dδ r‖≤K*‖δ r‖+(4*Q^2*‖v‖^2)*C r := by
    intro r hr
    have hf := lorentzField_curvature hL hN (hg0 r hr) (hBb r hr) (hBx r hr) (hEc r hr) (hBc r hr)
    have hfl (a b : Phase) : ‖lorentzField E B (r,b)-lorentzField E B (r,a)‖≤K*‖b-a‖ := by
      simpa only [mul_zero,add_zero] using lorentzField_difference_bound hL hN (D:=0) le_rfl
        (hBb r hr) (hEx r hr) (hBx r hr) (by intros; simp) (by intros; simp) b a
    have htr := hf.triple (hC r hr) hK hfl (α r) (β r) (γ r)
    have hs := hsep r hr
    rw [hαT,hβT,show z+v-(z-v)=(2:ℝ) • v by module,norm_smul,Real.norm_eq_abs] at hs
    norm_num at hs
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*‖v‖*Q)).mpr hs
    have hh := mul_le_mul_of_nonneg_left hsq (hC r hr)
    change ‖_‖≤K*‖α r+β r-(2:ℝ) • γ r‖+_
    nlinarith [htr,hh]
  have hc : ContinuousOn (fun r => (4*Q^2*‖v‖^2)*C r) (Icc (0:ℝ) T) := by dsimp [C]; fun_prop
  have hh := backward_norm_ode_inhomogeneous_bound hT hK hdc hddc hc
    (fun r hr => mul_nonneg (by positivity) (hC r hr)) hder hb
  rw [hdT,norm_zero,zero_add,intervalIntegral.integral_const_mul] at hh
  exact hh.trans_eq (by dsimp [δ,Q,K,C]; ring)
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

-- Source: OAI.Analysis.VlasovMaxwell.LocalPDE.SlabEquations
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

-- Source: OAI.Analysis.VlasovMaxwell.Regularity.SpatialJets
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

-- Source: OAI.Analysis.VlasovMaxwellMS.Geometry.SpeciesPhysicalDivision
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι]
/-- A density and the common fields. This slice need not solve single-species Maxwell. -/
def sourceSlice (s : Solution ι) (b : ι) : RVM.Solution := ⟨s.f b,s.E,s.B⟩
omit [Fintype ι] in
lemma sourceSlice_compact {s : Solution ι} (hc : CompactOnFiniteHorizons s) (b : ι) :
    RVM.CompactOnFiniteHorizons (sourceSlice s b) := by
  intro T ht
  obtain ⟨K,hK,h⟩ := hc T ht
  exact ⟨K,hK,h b⟩
end
end OAI.RVMS

-- Source: OAI.Analysis.VlasovMaxwellMS.Retarded.SpeciesPhysicalKernel
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι}
/-- Kernel adapter only: these scaled fields need not solve Maxwell for this density. -/
def kernelSlice (σ : Species ι) (s : Solution ι) (b : ι) : RVM.Solution :=
  ⟨s.f b, fun p => σ.kappa b • s.E p, fun p => σ.kappa b • s.B p⟩
end
end OAI.RVMS

-- Source: OAI.Analysis.VlasovMaxwell.LocalPDE.StrongLocalExistence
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

-- Source: OAI.Analysis.VlasovMaxwellMS.Continuation.SpeciesPrefix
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

-- Source: OAI.Analysis.VlasovMaxwellMS.Continuation.SpeciesPrefixRepresentation
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι} {H : ℝ}
/-- Classical regularity on the half-space, with the equations required only before `H`. -/
structure ClassicalUpTo (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop where
  f1 : ∀ b, ContDiffOn ℝ 1 (s.f b) particleHalfSpace
  E1 : ContDiffOn ℝ 1 s.E fieldHalfSpace
  B1 : ContDiffOn ℝ 1 s.B fieldHalfSpace
  compact : CompactOnFiniteHorizons s
  eq : EquationsBefore σ s H
/-- Multispecies upper time cutoff of a prefix (generalizes OpenAI `cutoffPrefix`). -/
def msCutoff (τ H : ℝ) (s : Solution ι) : Solution ι :=
  ⟨fun b => RVM.upperTimeExtend τ H (s.f b), RVM.upperTimeExtend τ H s.E, RVM.upperTimeExtend τ H s.B⟩
omit [Fintype ι] in
lemma msCutoff_eq {τ t : ℝ} (hτH : τ < H) (ht : t ≤ τ) (s : Solution ι) :
    (∀ b z, (msCutoff τ H s).f b (t,z)=s.f b (t,z)) ∧
    (∀ x, (msCutoff τ H s).E (t,x)=s.E (t,x)) ∧
    (∀ x, (msCutoff τ H s).B (t,x)=s.B (t,x)) :=
  ⟨fun b => RVM.upperTimeExtend_eq hτH ht (s.f b), RVM.upperTimeExtend_eq hτH ht s.E,
    RVM.upperTimeExtend_eq hτH ht s.B⟩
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
end
end OAI.RVMS

-- Source: OAI.Analysis.VlasovMaxwellMS.Continuation.VlasovOnlyKernels
namespace OAI
noncomputable section
open Filter Set
open MeasureTheory Set
open Set
open Set Filter MeasureTheory
open Set Filter MeasureTheory Metric
open Set Filter Metric MeasureTheory
open Set MeasureTheory
open Set MeasureTheory Filter
open Set MeasureTheory Filter Metric
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Metric
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Metric ODE
open scoped ContDiff
open scoped ENNReal
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff ENNReal
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff NNReal ENNReal
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology NNReal
open scoped Topology NNReal ContDiff
open scoped Topology Pointwise
namespace RVM
def VlasovBefore (s : Solution) (H : ℝ) : Prop := ∀ t, 0 ≤ t → t < H →
  (∀ x v,
    derivWithin (fun t' => s.f (t', x, v)) (Ici 0) t +
    (∑ i : Fin 3, velocity v i * spatialPartial (fun y => s.f (t, y, v)) x i) +
    (∑ i : Fin 3, (s.E (t, x) + cross (velocity v) (s.B (t, x))) i *
      spatialPartial (fun v' => s.f (t, x, v')) v i) = 0) ∧ True
def ClassicalVBefore (d : Datum) (s : Solution) (H : ℝ) : Prop :=
  ContDiffOn ℝ 1 s.f particleHalfSpace ∧
  ContDiffOn ℝ 1 s.E fieldHalfSpace ∧ ContDiffOn ℝ 1 s.B fieldHalfSpace ∧
  (∀ t, 0 ≤ t → ∀ z, 0 ≤ s.f (t, z)) ∧
  True ∧ True ∧
  CompactOnFiniteHorizons s ∧ VlasovBefore s H ∧
  (∀ z, s.f (0, z) = d.f₀ z) ∧ True ∧ True
end RVM
namespace RVM
end RVM
namespace RVM
end RVM
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM
end RVM
namespace RVM
end RVM
namespace RVM
end RVM
namespace RVM
end RVM
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM
lemma transport_on_characteristic_before_vb {s : Solution} {X V : ℝ → Vec} {T U : ℝ}
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (heq : VlasovBefore s U)
    (hT : 0≤T) (hTU : T≤U)
    (hXc : ContinuousOn X (Icc 0 T)) (hVc : ContinuousOn V (Icc 0 T))
    (hX : ∀ t∈Ioo 0 T,HasDerivAt X (velocity (V t)) t)
    (hV : ∀ t∈Ioo 0 T,HasDerivAt V (s.E (t,X t)+cross (velocity (V t)) (s.B (t,X t))) t) :
    s.f (T,X T,V T)=s.f (0,X 0,V 0) := by
  rcases hT.eq_or_lt with h|h
  · simp [←h]
  have hc : ContinuousOn (fun t => s.f (t,X t,V t)) (Icc 0 T) :=
    hf.continuousOn.comp (continuousOn_id.prodMk (hXc.prodMk hVc)) (fun t ht => ht.1)
  have hd : ∀ t∈Ioo 0 T,HasDerivAt (fun r => s.f (r,X r,V r)) (0:ℝ) t := by
    intro t ht
    have hder := hasDerivAt_particle_along_curve
      (particle_differentiableAt_positive hf ht.1 (X t) (V t)) (hX t ht) (hV t ht)
    have hpde := (heq t ht.1.le (ht.2.trans_le hTU)).1 (X t) (V t)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at hpde
    exact hpde ▸ hder
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun r => s.f (r,X r,V r)) (fun _ => 0) h hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt h)))
end RVM
namespace RVM
end RVM
namespace RVM
universe u
end RVM
namespace RVM
lemma exists_phase_characteristic_before_vb {d : Datum} {s : Solution} {T U : ℝ}
    (hs : ClassicalVBefore d s U) (hT : 0≤T) (hTU : T≤U) (z : Phase) :
    ∃ α : ℝ → Phase, α T=z ∧ ContinuousOn α (Icc (0:ℝ) T) ∧
      (∀ r∈Ioo (0:ℝ) T,HasDerivAt α (lorentzField s.E s.B (r,α r)) r) ∧
      s.f (T,z)=d.f₀ (α 0) := by
  obtain ⟨X,V,hXT,hVT,hX,hV,_⟩ := exists_characteristic_on_slab hT ⟨hT,le_rfl⟩ hs.2.1 hs.2.2.1 z.1 z.2
  have hXc : ContinuousOn X (Icc 0 T) := fun r hr => (hX r hr).continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 T) := fun r hr => (hV r hr).continuousWithinAt
  have hdX := fun r hr => (hX r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hdV := fun r hr => (hV r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hf := transport_on_characteristic_before_vb hs.1 hs.2.2.2.2.2.2.2.1 hT hTU hXc hVc hdX hdV
  rw [hXT,hVT,hs.2.2.2.2.2.2.2.2.1] at hf
  exact ⟨fun r => (X r,V r),by simp [hXT,hVT],hXc.prodMk hVc,
    fun r hr => (hdX r hr).prodMk (hdV r hr),hf⟩
end RVM
namespace RVM
lemma particle_curvature_volterra_before_vb {d : Datum} {s : Solution} {T U A D L N : ℝ}
    {g : ℝ → ℝ} (hs : ClassicalVBefore d s U) (hT : 0≤T) (hTU : T≤U)
    (hA : 0≤A) (hD : 0≤D) (hL : 0≤L) (hN : 0≤N)
    (h₀ : ∀ z w,|d.f₀ z-d.f₀ w|≤A*‖z-w‖) (hc₀ : CurvatureBound d.f₀ D)
    (hg : ContinuousOn g (Icc (0:ℝ) T)) (hg0 : ∀ r∈Icc (0:ℝ) T,0≤g r)
    (hBb : ∀ r∈Icc (0:ℝ) T,∀ x,‖s.B (r,x)‖≤L)
    (hEx : ∀ r∈Icc (0:ℝ) T,∀ x y,‖s.E (r,y)-s.E (r,x)‖≤N*‖y-x‖)
    (hBx : ∀ r∈Icc (0:ℝ) T,∀ x y,‖s.B (r,y)-s.B (r,x)‖≤N*‖y-x‖)
    (hEc : ∀ r∈Icc (0:ℝ) T,CurvatureBound (fun x => s.E (r,x)) (g r))
    (hBc : ∀ r∈Icc (0:ℝ) T,CurvatureBound (fun x => s.B (r,x)) (g r)) :
    CurvatureBound (fun z => s.f (T,z))
      (4*D*(Real.exp ((1+2*N+L)*T))^2+
        A*4*(Real.exp ((1+2*N+L)*T))^3*(∫ r in 0..T,6+6*L+2*g r+2*N)) := by
  intro z v
  obtain ⟨α,hαT,hα,hdα,hfα⟩ := exists_phase_characteristic_before_vb hs hT hTU (z+v)
  obtain ⟨β,hβT,hβ,hdβ,hfβ⟩ := exists_phase_characteristic_before_vb hs hT hTU (z-v)
  obtain ⟨γ,hγT,hγ,hdγ,hfγ⟩ := exists_phase_characteristic_before_vb hs hT hTU z
  have hfL (a b : Phase) : ‖d.f₀ b-d.f₀ a‖≤A*‖b-a‖ := h₀ b a
  have ht := hc₀.triple hD hA hfL (α 0) (β 0) (γ 0)
  have hc := characteristic_curvature_volterra hT hL hN hs.2.1 hs.2.2.1 hα hβ hγ
    hdα hdβ hdγ hαT hβT hγT hBb hEx hBx hg hg0 hEc hBc
  have hsep := characteristic_separation_uniform hT hL hN hs.2.1 hs.2.2.1 hα hβ
    hdα hdβ hBb hEx hBx 0 ⟨le_rfl,hT⟩
  rw [hαT,hβT,show z+v-(z-v)=(2:ℝ) • v by module,norm_smul,Real.norm_eq_abs] at hsep
  norm_num at hsep
  have hp := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsep
  have hd := mul_le_mul_of_nonneg_left hp hD
  have ha := mul_le_mul_of_nonneg_left hc hA
  simp only [hfα,hfβ,hfγ]
  nlinarith [ht,hd,ha]
end RVM
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM
end RVM
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM.Magnetic
end RVM.Magnetic
namespace RVM
end RVM
namespace RVM
end RVM
namespace RVM
end RVM
end
end OAI

-- Source: OAI.Analysis.VlasovMaxwellMS.Continuation.SpeciesGradient
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
lemma species_particle_lipschitz (hd : Admissible σ d) (b : ι) :
    ∃ A : ℝ, 0≤A ∧ ∀ z w, |d.f₀ b z-d.f₀ b w|≤A*‖z-w‖ := by
  obtain ⟨A,hA⟩ := ((hd.1 b).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hd.2.1 b).fderiv ℝ)
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro z w
  have hh := (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd.1 b).differentiable (by simp) z) (C:=max A 0)
    (fun z _ => (hA z).trans (le_max_left A 0)) (mem_univ w) (mem_univ z)
  simpa only [Real.norm_eq_abs] using hh
/-- One-species datum of species `b` (used only through its density). -/
def sliceDatum (d : Datum ι) (b : ι) : RVM.Datum := ⟨d.f₀ b, d.E₀, d.B₀⟩
lemma SmoothClassicalPrefix.cutoff_slice {s : Solution ι} {U τ V : ℝ} (hs : SmoothClassicalPrefix σ d s U)
    (hτ0 : 0 ≤ τ) (hτU : τ < U) (hVτ : V ≤ τ) (b : ι) :
    RVM.ClassicalVBefore (sliceDatum d b) (kernelSlice σ (msCutoff τ U s) b) V := by
  have ha := hs.msCutoff_classicalUpTo hτU
  refine ⟨ha.f1 b, (contDiffOn_const (c:=σ.kappa b)).smul ha.E1, (contDiffOn_const (c:=σ.kappa b)).smul ha.B1,
    ?_, trivial, trivial, sourceSlice_compact ha.compact b, ?_, ?_, trivial, trivial⟩
  · intro t ht z
    change 0 ≤ RVM.upperTimeExtend τ U (s.f b) (t,z)
    by_cases htU : t ≤ U
    · exact mul_nonneg (RVM.upperTimeCut_nonneg τ U t) (hs.nonnegative t ⟨ht,htU⟩ b z)
    · simp only [RVM.upperTimeExtend, RVM.upperTimeCut_zero hτU (show (τ+U)/2 ≤ t by linarith),
        zero_smul, le_refl]
  · intro r hr hrV
    refine ⟨fun x v => ?_, trivial⟩
    have h := (ha.eq r hr (hrV.trans_le hVτ)).1 b x v
    simp only [kernelSlice, RVM.cross_smul_right, ← smul_add]
    exact h
  · intro z
    exact ((msCutoff_eq hτU hτ0 s).1 b z).trans (hs.initial_f b z)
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
end
end OAI.RVMS

-- Source: OAI.Analysis.VlasovMaxwellMS.Continuation.SpeciesSecondJet
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
section Curv
variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
omit [Fintype ι] in
lemma curvature_smul {f : U → W} {H : ℝ} (c : ℝ) (hf : RVM.CurvatureBound f H) :
    RVM.CurvatureBound (fun x => c • f x) (|c| *H) := by
  intro x h
  calc ‖c • f (x+h)+c • f (x-h)-(2:ℝ) • (c • f x)‖ = ‖c • (f (x+h)+f (x-h)-(2:ℝ) • f x)‖ := by
        congr 1; module
    _ = |c| *‖f (x+h)+f (x-h)-(2:ℝ) • f x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| *(H*‖h‖^2) := mul_le_mul_of_nonneg_left (hf x h) (abs_nonneg _)
    _ = |c| *H*‖h‖^2 := by ring
end Curv
/-- Sum of the second spatial/phase jets of all species densities and both fields. -/
def msSecondJetSum (s : Solution ι) (t : ℝ) (z : Phase) : ℝ :=
  (∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (t,w)) z‖)+
  ‖iteratedFDeriv ℝ 2 (fun y => s.E (t,y)) z.1‖+‖iteratedFDeriv ℝ 2 (fun y => s.B (t,y)) z.1‖
lemma msSecondJetSum_nonneg (s : Solution ι) (t : ℝ) (z : Phase) : 0 ≤ msSecondJetSum s t z := by
  have := Finset.sum_nonneg (fun b (_ : b∈Finset.univ) => norm_nonneg (iteratedFDeriv ℝ 2 (fun w => s.f b (t,w)) z))
  unfold msSecondJetSum; positivity
end
end OAI.RVMS

namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
theorem particleOnly (hd : Admissible σ d) (P L M N H : ℝ)
    (hL : 0≤L) (hM : 0≤M) (hN : 0≤N) (hH : 0≤H) :
    ∃ D K : ℝ, 0≤D ∧ 0≤K ∧ ∀ (s : Solution ι) (U : ℝ),
      BoundedClassicalPrefix σ d s U → 0<U → U≤H →
      (∀ b, ∀ u∈Icc (0:ℝ) U, ∀ y v, P<‖v‖ → s.f b (u,y,v)=0) →
      (∀ u∈Icc (0:ℝ) U, ∀ y, ‖s.E (u,y)‖≤L ∧ ‖s.B (u,y)‖≤L) →
      (∀ b, ∀ u∈Icc (0:ℝ) U, ∀ z w : Phase, |s.f b (u,z)-s.f b (u,w)|≤M*‖z-w‖) →
      RVM.SpatialFieldLip U N s.E s.B →
      ∀ g : ℝ → ℝ, Continuous g →
      (∀ u∈Icc (0:ℝ) U, ∀ z, msSecondJetSum s u z≤g u) →
      ∀ t∈Icc (0:ℝ) U, ∀ z, (∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (t,w)) z‖)≤D+K*(∫ r in Icc (0:ℝ) t,1+g r) := by
  let κs := ∑ b, |σ.kappa b|
  have hκs : 0≤κs := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hκb (b : ι) : |σ.kappa b|≤κs :=
    Finset.single_le_sum (fun i (_ : i∈Finset.univ) => abs_nonneg (σ.kappa i)) (Finset.mem_univ b)
  choose Ab hAb hAbl using species_particle_lipschitz hd
  choose Db hDb hDbc using fun b => RVM.smooth_compact_curvature (hd.1 b) (hd.2.1 b)
  let Q := Real.exp ((1+2*(κs*N)+κs*L)*H)
  have hQ : 0<Q := Real.exp_pos _
  let cP := 6+6*(κs*L)+4*(1+κs)+2*(κs*N)
  have hcP : 0≤cP := by positivity
  let Pb : ι → ℝ := fun b => 4*Db b*Q^2
  let Kb : ι → ℝ := fun b => Ab b*4*Q^3*cP
  have hPb (b : ι) : 0≤Pb b := by have := hDb b; positivity
  have hKb (b : ι) : 0≤Kb b := by have := hAb b; positivity
  have hSP : 0≤∑ b, Pb b := Finset.sum_nonneg fun b _ => hPb b
  have hSK : 0≤∑ b, Kb b := Finset.sum_nonneg fun b _ => hKb b
  refine ⟨6*(∑ b, Pb b),6*(∑ b, Kb b),by positivity,by positivity,?_⟩
  intro s U hs hU hUH hP hEB hfL hEBL g hg hgb
  have hg0 : ∀ u∈Icc (0:ℝ) U,0≤g u := fun u hu => (msSecondJetSum_nonneg s u 0).trans (hgb u hu 0)
  have hS0 (u : ℝ) (z : Phase) : 0≤∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (u,w)) z‖ :=
    Finset.sum_nonneg fun b _ => norm_nonneg _
  have hE2 (u : ℝ) (hu : u∈Icc (0:ℝ) U) (x : Vec) : ‖iteratedFDeriv ℝ 2 (fun y => s.E (u,y)) x‖≤g u := by
    have hh := hgb u hu (x,0)
    unfold msSecondJetSum at hh
    linarith [hS0 u (x,0),norm_nonneg (iteratedFDeriv ℝ 2 (fun y => s.B (u,y)) x)]
  have hB2 (u : ℝ) (hu : u∈Icc (0:ℝ) U) (x : Vec) : ‖iteratedFDeriv ℝ 2 (fun y => s.B (u,y)) x‖≤g u := by
    have hh := hgb u hu (x,0)
    unfold msSecondJetSum at hh
    linarith [hS0 u (x,0),norm_nonneg (iteratedFDeriv ℝ 2 (fun y => s.E (u,y)) x)]
  have hinterior : ∀ t∈Ioo (0:ℝ) U, ∀ z,
      (∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (t,w)) z‖)≤(6*(∑ b, Pb b))+(6*(∑ b, Kb b))*(∫ r in Icc (0:ℝ) t,1+g r) := by
    intro t ht z
    let τ := (t+U)/2
    have htτ : t<τ := by dsimp [τ]; linarith [ht.2]
    have hτU : τ<U := by dsimp [τ]; linarith [ht.2]
    have hτ0 : 0≤τ := ht.1.le.trans htτ.le
    have heqa (u : ℝ) (hu : u≤τ) := msCutoff_eq hτU hu s
    have hsub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) U := fun u hu => ⟨hu.1,hu.2.trans ht.2.le⟩
    have hle (u : ℝ) (hu : u∈Icc (0:ℝ) t) : u≤τ := hu.2.trans htτ.le
    let I := ∫ r in Icc (0:ℝ) t,1+g r
    have hI : 0≤I := setIntegral_nonneg measurableSet_Icc (fun r hr => by linarith [hg0 r (hsub hr)])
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
    -- particle curvature
    have hpart (b : ι) : RVM.CurvatureBound (fun w => s.f b (t,w)) (Pb b+Kb b*I) := by
      have hcs := hs.classical.cutoff_slice hτ0 hτU le_rfl b
      have hh := RVM.particle_curvature_volterra_before_vb (g:=fun r => |σ.kappa b| *(2*g r)) hcs ht.1.le htτ.le
        (hAb b) (hDb b) (mul_nonneg hκs hL) (mul_nonneg hκs hN) (hAbl b) (hDbc b)
        (by fun_prop : Continuous fun r => |σ.kappa b| *(2*g r)).continuousOn
        (fun r hr => by have := hg0 r (hsub hr); positivity)
        (hkBb b) (hkEx b) (hkBx b) (hkEc b) (hkBc b)
      have hfun : (fun z => (kernelSlice σ (msCutoff τ U s) b).f (t,z))=fun z => s.f b (t,z) :=
        funext fun z => (heqa t htτ.le).1 b z
      rw [hfun] at hh
      apply hh.mono
      have hQt : Real.exp ((1+2*(κs*N)+κs*L)*t)≤Q := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ht.2.le.trans hUH) (by positivity))
      have hIntP : (∫ r in 0..t,6+6*(κs*L)+2*(|σ.kappa b| *(2*g r))+2*(κs*N))≤cP*I := by
        rw [intervalIntegral.integral_of_le ht.1.le,←integral_Icc_eq_integral_Ioc]
        apply setIntegral_affine_le hg (by fun_prop) le_rfl (fun u hu => hg0 u (hsub hu)) hcP
        intro u hu
        have h1 := hg0 u (hsub hu); have h2 := hκb b; have h3 := abs_nonneg (σ.kappa b)
        dsimp only [cP]
        nlinarith [mul_nonneg h3 h1,mul_nonneg hκs h1,mul_le_mul_of_nonneg_right h2 h1,
          mul_nonneg (mul_nonneg hκs hL) h1,mul_nonneg (mul_nonneg hκs hN) h1]
      have h0 : 0≤∫ r in 0..t,6+6*(κs*L)+2*(|σ.kappa b| *(2*g r))+2*(κs*N) := by
        apply intervalIntegral.integral_nonneg ht.1.le
        intro r hr
        have := hg0 r (hsub hr); have := abs_nonneg (σ.kappa b)
        positivity
      dsimp only [Pb,Kb]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hQt 2) (by have := hDb b; positivity)
      · exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hQt 3)
          (by have := hAb b; positivity)) hIntP h0 (by have := hAb b; positivity)).trans_eq (by ring)
    have htU : t∈Icc (0:ℝ) U := ⟨ht.1.le,ht.2.le⟩
    have hp : (∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (t,w)) z‖)≤∑ b, 6*(Pb b+Kb b*I) :=
      Finset.sum_le_sum fun b _ => (hpart b).second_derivative_bound (by have := hPb b; have := hKb b; positivity)
        (((hs.f_jets b).1.1 t htU).differentiable (by simp)) z
    have hps : (∑ b, 6*(Pb b+Kb b*I))=6*(∑ b, Pb b)+6*(∑ b, Kb b)*I := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
      ring
    exact hp.trans_eq hps
  intro t ht z
  have hcont : ContinuousOn (fun r => (∑ b, ‖iteratedFDeriv ℝ 2 (fun w => s.f b (r,w)) z‖)) (Icc (0:ℝ) U) := by
    exact continuousOn_finset_sum _ fun b _ =>
          ((((hs.f_jets b).1.2 2).comp (continuous_id.prodMk continuous_const).continuousOn (fun r hr => hr))).norm
  have hgc : ContinuousOn (fun r => (6*(∑ b, Pb b))+(6*(∑ b, Kb b))*(∫ u in Icc (0:ℝ) r,1+g u)) (Icc (0:ℝ) U) :=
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
theorem exactJet : H2 := by
  intro ι _ P I v pD A cap low f e d hd H R hH L M N hL hM hN
  let σ : OAI.RVMS.Species ι := ⟨fun i => P.charge i / (P.mass i * P.c^2), fun i => P.charge i / P.ε₀,
    fun i => div_ne_zero (P.charge_ne i) (mul_ne_zero (P.mass_pos i).ne' (pow_ne_zero _ P.c_pos.ne')), fun i => div_ne_zero (P.charge_ne i) P.ε₀_pos.ne', by
      intro i; rw [show P.charge i / P.ε₀ / (P.charge i / (P.mass i * P.c^2)) = (P.mass i * P.c^2) / P.ε₀ by field_simp [P.charge_ne i]]; exact div_pos (mul_pos (P.mass_pos i) (sq_pos_of_pos P.c_pos)) P.ε₀_pos⟩
  let d' : OAI.RVMS.Datum ι := ⟨d.f₀,d.E₀,d.B₀⟩
  obtain ⟨hf,hE,hB,he,hb,hρ,h0⟩ := hd
  have hd' : OAI.RVMS.Admissible σ d' := by
    refine ⟨fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2,hE,hB,he,hb,?_,h0⟩
    intro x; change divergence d.E₀ x = _; rw [hρ,chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; dsimp [σ,d']; ring
  obtain ⟨D,K,hD,hK,h⟩ := OAI.RVMS.particleOnly hd' R L M N H hL hM hN hH
  refine ⟨D,hD,K,hK,?_⟩
  intro U hU hUH s hs hR hl g hg hgb
  let s' : OAI.RVMS.Solution ι := ⟨s.f,s.E,s.B⟩
  apply h s' U _ hU hUH hR hl.1 hl.2.1 hl.2.2 g hg
  · intro r hr w
    change (_ + _ + _) ≤ g r
    rw [add_assoc]
    exact hgb r hr w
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


theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.exactJet
