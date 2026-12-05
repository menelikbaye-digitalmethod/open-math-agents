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

def vm1 (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, vm1 (fun y => F y i) x i

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![vm1 (fun y => F y 2) x 1 - vm1 (fun y => F y 1) x 2,
    vm1 (fun y => F y 0) x 2 - vm1 (fun y => F y 2) x 0,
    vm1 (fun y => F y 1) x 0 - vm1 (fun y => F y 0) x 1]

def rho (g : Phase → ℝ) (x : Vec) : ℝ := ∫ v : Vec, g (x, v)
def current (g : Phase → ℝ) (x : Vec) : Vec :=
  ∫ v : Vec, g (x, v) • velocity v

structure Datum where
  f₀ : Phase → ℝ
  E₀ : Vec → Vec
  B₀ : Vec → Vec

structure Solution where
  f : Particle
  E : Field
  B : Field

def vm12 : Set (ℝ × Phase) := {z | 0 ≤ z.1}
def vm35 : Set (ℝ × Vec) := {z | 0 ≤ z.1}

def vm3 (s : Solution) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ t ∈ Icc 0 T, tsupport (fun z => s.f (t, z)) ⊆ K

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

lemma vm31 (v : Vec) : ‖velocity v‖ < 1 := by
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (q_pos v))]
  rw [← div_eq_inv_mul]
  exact (div_lt_one (q_pos v)).2 (norm_lt_q v)

lemma dot_comm (a b : Vec) : dot a b = dot b a := by
  simp only [dot, mul_comm]

lemma dot_sub_left (a b c : Vec) : dot (a - b) c = dot a c - dot b c := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_smul_left (r : ℝ) (a b : Vec) : dot (r • a) b = r * dot a b := by
  simp [dot, mul_assoc, Finset.mul_sum]

lemma dot_sub_right (a b c : Vec) : dot a (b - c) = dot a b - dot a c := by
  rw [dot_comm, dot_sub_left, dot_comm b a, dot_comm c a]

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
  linarith [vm31 v]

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

lemma vm6 {k : ℕ∞ω} : ContDiff ℝ k velocity := by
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

lemma particle_differentiableAt_positive {s : Solution}
    (hreg : ContDiffOn ℝ 1 s.f vm12) {t : ℝ} (ht : 0 < t) (x v : Vec) :
    DifferentiableAt ℝ s.f (t,x,v) := by
  have hnhds : vm12 ∈ nhds (t,x,v) := by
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
      (vm6.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v).hasFDerivAt
  have h₁ := hv.comp_hasDerivAt 0 hc
  have h₂ := hasDerivAt_particle_velocity hc
  have he := h₁.unique h₂
  simpa using he

lemma spatialPartial_velocity (v : Vec) (i j : Fin 3) :
    vm1 (fun w => velocity w j) v i =
      (q v)⁻¹ * ((if i=j then 1 else 0)-velocity v i*velocity v j) := by
  have hv : DifferentiableAt ℝ velocity v := vm6.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v
  have hj := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
  have hp := congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i)) hj.fderiv
  have h : vm1 (fun w => velocity w j) v i =
      (fderiv ℝ velocity v (basis i)) j := by
    convert hp using 1 <;> rfl
  rw [h, fderiv_velocity_apply]
  simp [basis, dot, eq_comm]

lemma spatialPartial_mul {f g : Vec → ℝ} {x : Vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    vm1 (fun y => f y*g y) x i =
      f x*vm1 g x i+g x*vm1 f x i := by
  change fderiv ℝ (f*g) x (basis i) = _
  rw [fderiv_mul hf hg]
  rfl

lemma spatialPartial_sub {f g : Vec → ℝ} {x : Vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    vm1 (fun y => f y-g y) x i =
      vm1 f x i-vm1 g x i := by
  change fderiv ℝ (f-g) x (basis i) = _
  rw [fderiv_sub hf hg]
  rfl

lemma divergence_magnetic_force (v B : Vec) :
    divergence (fun w => cross (velocity w) B) v = 0 := by
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun w : Vec => velocity w j) v :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).differentiableAt.comp v
      (vm6.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v)
  simp only [divergence, Fin.sum_univ_succ]
  change vm1 (fun w => velocity w 1 * B 2 - velocity w 2 * B 1) v 0 +
    (vm1 (fun w => velocity w 2 * B 0 - velocity w 0 * B 2) v 1 +
    (vm1 (fun w => velocity w 0 * B 1 - velocity w 1 * B 0) v 2 + 0)) = 0
  simp only [spatialPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),
    spatialPartial_mul (hd _) (differentiableAt_const _), spatialPartial_velocity]
  simp [vm1]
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
  have hi (i : Fin 3) : Integrable (fun x => vm1 (fun y => F y i) x i) :=
    (((hfi i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hci i).fderiv_apply ℝ (basis i))
  rw [show (fun x => divergence F x) =
    (fun x => ∑ i : Fin 3, vm1 (fun y => F y i) x i) from rfl,
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [vm1, integral_directional_derivative_zero (hfi _) (hci _),
    Finset.sum_const_zero]

lemma integral_mul_spatialPartial {F g : Vec → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (i : Fin 3) :
    (∫ v, F v * vm1 g v i) =
      -(∫ v, vm1 F v i * g v) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  · exact (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hF.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

lemma contDiff_lorentz (E B : Vec) {k : ℕ∞ω} :
    ContDiff ℝ k (fun v => E+cross (velocity v) B) := by
  exact contDiff_const.add (contDiff_cross.comp (vm6.prodMk contDiff_const))

lemma divergence_lorentz (v E B : Vec) :
    divergence (fun w => E+cross (velocity w) B) v = 0 := by
  have hh (i : Fin 3) : vm1 (fun w => (E+cross (velocity w) B) i) v i =
      vm1 (fun w => cross (velocity w) B i) v i := by
    simp only [PiLp.add_apply, vm1]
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

lemma vm27 {W : Type*} [Zero W]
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
  apply vm27 hK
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
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hc : vm3 s) (ht : 0 < t) :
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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

namespace RVM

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
    (norm_relativistic_projection_le _ _ (vm31 v).le)
    (inv_nonneg.mpr (q_pos v).le)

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

lemma vm45 {G : ℝ × Vec → ℝ} {t : ℝ} {x : Vec}
    (hG : DifferentiableAt ℝ G (t,x)) (i : Fin 3) :
    vm1 (fun y => G (t,y)) x i = fderiv ℝ G (t,x) (0,basis i) := by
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
  have hI (i : Fin 3) : Integrable (fun x => g x * vm1 (fun y => F y i) x i) :=
    (hg.continuous.mul (((hFi i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hJ (i : Fin 3) : Integrable (fun x => F x i * vm1 g x i) :=
    ((hFi i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basis i)).mul_left
  simp only [divergence, Finset.mul_sum]
  conv_rhs => enter [1,2,x]; rw [clm_sum_basis]
  change (∫ x, ∑ i : Fin 3, g x * vm1 (fun y => F y i) x i) =
    -(∫ x, ∑ i : Fin 3, F x i * vm1 g x i)
  rw [integral_finsetSum _ (fun i _ => hI i), integral_finsetSum _ (fun i _ => hJ i)]
  simp_rw [mul_comm (g _) (vm1 _ _ _)]
  have he (i : Fin 3) : (∫ x, vm1 (fun y => F y i) x i * g x) =
      -(∫ x, F x i * vm1 g x i) := by
    have hh := integral_mul_spatialPartial (hFi i) hg hc i
    linarith
  simp only [he, Finset.sum_neg_distrib]

end RVM

end

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace RVM

lemma continuous_divergence {F : Vec → Vec} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  unfold divergence vm1
  apply continuous_finsetSum
  intro i _
  have hi : ContDiff ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF
  exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const

def vm28 (f : Particle) : Prop :=
  ContDiffOn ℝ 1 f vm12 ∧
    vm3 ⟨f,0,0⟩

lemma vm28.local_data {f : Particle} (hf : vm28 f)
    {t : ℝ} (ht : 0 < t) (x : Vec) :
    ∃ (U : Set (ℝ × Vec)) (K : Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      ContDiffOn ℝ 1 (particleBySpacetime f) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v ∉ K, particleBySpacetime f (p,v) = 0 :=
  particle_spacetime_local_data (s := ⟨f,0,0⟩) x hf.1 hf.2 ht

lemma vm28.slice {f : Particle} (hf : vm28 f)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    ContDiff ℝ 1 (fun v : Vec => f (t,x,v)) ∧ HasCompactSupport (fun v : Vec => f (t,x,v)) := by
  constructor
  · apply contDiffOn_univ.mp
    exact hf.1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun _ _ => ht)
  · obtain ⟨K,hK,hz⟩ := hf.2 t ht
    apply vm27 (hK.image continuous_snd)
    intro v hv
    by_contra hn
    exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hn),rfl⟩

lemma vm28.moment_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Particle} (hf : vm28 f) {w : Vec → W} (hw : Continuous w)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    Integrable (fun v : Vec => f (t,x,v) • w v) := by
  obtain ⟨hs,hc⟩ := hf.slice ht x
  exact (hs.continuous.smul hw).integrable_of_hasCompactSupport hc.smul_right

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology NNReal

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
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology NNReal RealInnerProductSpace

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

def vm19 (R ε r : ℝ) : ℝ :=
  (2*r/ε)*deriv Real.smoothTransition ((R^2-r^2)/ε)

lemma continuous_radialConeWeight (R ε : ℝ) : Continuous (vm19 R ε) := by
  have hθ := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  exact ((continuous_const.mul continuous_id).div_const ε).mul
    (hθ.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε))

lemma radialConeWeight_nonneg {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (R : ℝ) :
    0 ≤ vm19 R ε r :=
  mul_nonneg (by positivity) (deriv_transition_nonneg _)

lemma deriv_radial_cone (R ε r : ℝ) :
    HasDerivAt (fun z => Real.smoothTransition ((R^2-z^2)/ε))
      (-vm19 R ε r) r := by
  have hθ := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hh := (hθ _).hasDerivAt.comp r
    (((hasDerivAt_const r (R^2)).sub ((hasDerivAt_id r).pow 2)).div_const ε)
  convert! hh using 1
  simp only [vm19,Pi.sub_apply,id_eq,Pi.pow_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub]
  ring

lemma radialConeWeight_mass {R : ℝ} (hR : 0 ≤ R) (ε : ℝ) :
    (∫ r in 0..R, vm19 R ε r) = Real.smoothTransition (R^2/ε) := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε)).continuousOn
    (fun r _ => deriv_radial_cone R ε r)
    ((continuous_radialConeWeight R ε).neg.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_neg] at hf
  simp only [Function.comp_def,Pi.sub_apply,Pi.pow_apply,id_eq,sub_self,zero_div,Real.smoothTransition.zero,zero_sub,zero_pow (by norm_num : 2 ≠ 0),sub_zero] at hf
  linarith

lemma radialConeWeight_local {R ε δ r : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεδ : ε < R*δ) (hr : r ∈ Icc 0 R) (hfar : δ ≤ R-r) :
    vm19 R ε r = 0 := by
  have ha : 1 < (R^2-r^2)/ε := by
    apply (lt_div_iff₀ hε).mpr
    have hh : ε < R*(R-r) := hεδ.trans_le (mul_le_mul_of_nonneg_left hfar hR.le)
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  simp [vm19,deriv_transition_zero_gt_one ha]

lemma radialConeWeight_tendsto {R : ℝ} (hR : 0 < R) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 R)) :
    Filter.Tendsto (fun ε => ∫ r in 0..R, vm19 R ε r * F r)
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
  have hw : ContinuousOn (vm19 R ε) (Icc 0 R) := (continuous_radialConeWeight R ε).continuousOn
  have hwI := (continuous_radialConeWeight R ε).intervalIntegrable (μ := volume) 0 R
  have hFI : IntervalIntegrable (fun r => vm19 R ε r * F r) volume 0 R :=
    (hw.mul hF).intervalIntegrable_of_Icc (μ := volume) hR.le
  have hm : (∫ r in 0..R, vm19 R ε r) = 1 := by
    rw [radialConeWeight_mass hR.le]
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using (lt_of_lt_of_le hε.2 (min_le_left _ _)).le)
  have heq : (∫ r in 0..R, vm19 R ε r * F r) - F R =
      ∫ r in 0..R, vm19 R ε r * (F r-F R) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hFI (hwI.mul_const _),intervalIntegral.integral_mul_const,hm,one_mul]
  have hb : ‖∫ r in 0..R, vm19 R ε r * (F r-F R)‖ ≤ η/2 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hR.le
      (g := fun r => vm19 R ε r * (η/2)) (μ := volume)
      (ae_of_all _ (fun r hr => show ‖vm19 R ε r * (F r-F R)‖ ≤
          vm19 R ε r * (η/2) from by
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
    vm19 R ε r = 0 := by
  have ha : (R^2-r^2)/ε < 0 := by
    apply div_neg_of_neg_of_pos _ hε
    nlinarith [sq_lt_sq₀ hR (hR.trans hr.le) |>.mpr hr]
  simp [vm19,deriv_transition_zero_neg ha]

lemma radialConeWeight_integral_Ioi {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (F : ℝ → ℝ) :
    (∫ r in Ioi 0, vm19 R ε r * F r) =
      ∫ r in 0..R, vm19 R ε r * F r := by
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
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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
  vm27 (isCompact_closedBall (0:Vec) R) (fun _ hx => ballCutoff_zero hR hε hx)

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
      ∫ r in 0..R, vm19 R ε r *
        (∫ n : Sphere, r^2*dot n.1 (F (r • n.1)) ∂sphereMeasure) := by
  let G : Vec → ℝ := fun x => (2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)
  have hG : Continuous G := by
    exact (continuous_const.mul (((Real.smoothTransition.contDiff (n:=2)).continuous_deriv
      (by simp)).comp ((continuous_const.sub (continuous_id.norm.pow 2)).div_const ε))).mul
      (continuous_dot.comp (continuous_id.prodMk hF.continuous))
  have hK : HasCompactSupport G := by
    apply vm27 (isCompact_closedBall (0:Vec) R)
    intro x hx
    have hr : R<‖x‖ := by simpa only [mem_closedBall_zero_iff,not_le] using hx
    have harg : (R^2-‖x‖^2)/ε<0 := by
      apply div_neg_of_neg_of_pos _ hε
      nlinarith [norm_nonneg x]
    simp [G,deriv_transition_zero_neg harg]
  have he (r : ℝ) (n : Sphere) : r^2 • G (r • n.1) =
      vm19 R ε r * (r^2*dot n.1 (F (r • n.1))) := by
    have hn : ‖r • n.1‖^2=r^2 := by simp [norm_smul,Real.norm_eq_abs,sq_abs]
    simp only [G,hn,vm19,dot_smul_left,smul_eq_mul]
    ring
  change (∫ x : Vec, G x) = _
  rw [integral_polar (hG.integrable_of_hasCompactSupport hK)]
  simp_rw [he,radialConeWeight_integral_Ioi hR hε]
  have hc : Continuous (fun p : ℝ × Sphere => vm19 R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1 • p.2.1)))) :=
    ((continuous_radialConeWeight R ε).comp continuous_fst).mul
      ((continuous_fst.pow 2).mul (continuous_dot.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))))
  have hi : Integrable (fun p : ℝ × Sphere => vm19 R ε p.1 *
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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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
    vm1 (fun y => sphereSum g (r,y)) x i =
      sphereSum (fun y => vm1 g y i) (r,x) := by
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
  unfold vm1 sphereSum
  change (fderiv ℝ (fun y => ∫ n : Sphere, F (y,n.1) ∂sphereMeasure) x) (basis i) = _
  rw [hd,ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (basis i)]
  apply integral_congr_ae
  exact ae_of_all _ hDa

lemma vm34 {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => vm1 g x i) :=
  ((contDiff_infty_iff_fderiv.mp hg).2).clm_apply contDiff_const

lemma gradient_apply (g : Vec → ℝ) (x : Vec) (i : Fin 3) :
    gradient g x i = vm1 g x i := by
  have h := inner_gradient_left (𝕜:=ℝ) (f:=g) (x:=x) (y:=basis i)
  rw [← dot_eq_inner] at h
  simpa [dot,basis,vm1] using h

lemma laplace_eq_sum (g : Vec → ℝ) (x : Vec) :
    laplace g x = ∑ i : Fin 3, vm1 (fun y => vm1 g y i) x i := by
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
  have he : ∀ i, (fun y => vm1 (fun z => sphereSum g (r,z)) y i) =
      (fun y => sphereSum (fun z => vm1 g z i) (r,y)) := by
    intro i
    funext y
    exact sphereSum_spatialPartial (hg.of_le (by simp)) r y i
  calc
    _ = ∑ i : Fin 3, vm1 (fun y => sphereSum (fun z => vm1 g z i) (r,y)) x i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he i]
    _ = ∑ i : Fin 3, sphereSum (fun y => vm1 (fun z => vm1 g z i) y i) (r,x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sphereSum_spatialPartial ((vm34 hg i).of_le (by simp)) r x i
    _ = sphereSum (laplace g) (r,x) := by
      rw [← sphereSum_sum Finset.univ (fun i _ =>
        (vm34 (vm34 hg i) i).continuous)]
      congr 1
      funext y
      exact (laplace_eq_sum g y).symm

lemma spatialPartial_translate {g : Vec → ℝ} (hg : Differentiable ℝ g)
    (c x : Vec) (i : Fin 3) :
    vm1 (fun y => g (c+y)) x i = vm1 g (c+x) i := by
  have h := (hg (c+x)).hasFDerivAt.comp x
    ((hasFDerivAt_const c x).add (hasFDerivAt_id x))
  change HasFDerivAt (fun y => g (c+y)) _ x at h
  unfold vm1
  rw [h.fderiv]
  simp

lemma laplace_translate {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (c x : Vec) :
    laplace (fun y => g (c+y)) x = laplace g (c+x) := by
  rw [laplace_eq_sum,laplace_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => vm1 (fun z => g (c+z)) y i) =
      fun y => vm1 g (c+y) i := by
    funext y
    exact spatialPartial_translate (hg.differentiable (by simp)) c y i
  rw [he]
  exact spatialPartial_translate ((vm34 hg i).differentiable (by simp)) c x i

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
    vm1 (fun y => c*g y) x i = c*vm1 g x i := by
  unfold vm1
  rw [((hg x).hasFDerivAt.const_mul c).fderiv]
  simp

lemma laplace_const_mul {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (x : Vec) :
    laplace (fun y => c*g y) x = c*laplace g x := by
  simp only [laplace_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => vm1 (fun z => c*g z) y i) =
      fun y => c*vm1 g y i := by
    funext y
    exact spatialPartial_const_mul (hg.differentiable (by simp)) c y i
  rw [he,spatialPartial_const_mul ((vm34 hg i).differentiable (by simp))]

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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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

lemma vm11 {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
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

lemma vm16 {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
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
    exact vm16 (hF.differentiable (by simp)) r x
  rw [he]
  exact vm16 ((vm11 hF (1,0)).differentiable (by simp)) t x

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
  have he : (fun y => vm1 (fun z => F (t,z)) y i) =
      fun y => dirD F (0,basis i) (t,y) := by
    funext y
    exact vm45 (hF.differentiable (by simp) (t,y)) i
  rw [he]
  exact vm45 ((vm11 hF (0,basis i)).differentiable (by simp) (t,x)) i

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
      dirD_volterra (vm11 hF ((0,basis i),0)) (0,basis i) (t,x)
  simp_rw [he']
  have hc (i : Fin 3) : Continuous (fun s => dirD (dirD F ((0,basis i),0))
      ((0,basis i),0) ((t,x),s)) :=
    (vm11 (vm11 hF _) _).continuous.comp (continuous_const.prodMk continuous_id)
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
  rw [hdir,dirD_prod_left ((vm11 hF _).differentiable (by simp))]

def vm50 (ρ : ℝ × Vec → ℝ) (z : (ℝ × Vec) × ℝ) : ℝ :=
  waveK (fun y => ρ (z.2,y)) (z.1.1-z.2,z.1.2)

def sourceWave (ρ : ℝ × Vec → ℝ) : ℝ × Vec → ℝ := volterra (vm50 ρ)

lemma contDiff_sourceWaveKernel {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (vm50 ρ) := by
  have hF : ContDiff ℝ ∞ (fun z : ((ℝ × Vec) × ℝ) × Vec =>
      ρ (z.1.2,z.1.1.2+(z.1.1.1-z.1.2) • z.2)) := by
    apply hρ.comp
    apply (contDiff_snd.comp contDiff_fst).prodMk
    apply (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).add
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).sub
      (contDiff_snd.comp contDiff_fst)).smul contDiff_snd
  exact contDiff_const.mul (((contDiff_fst.comp contDiff_fst).sub contDiff_snd).mul
    (contDiff_integral_sphere hF))

lemma vm18 {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (sourceWave ρ) := contDiff_volterra (contDiff_sourceWaveKernel hρ)

lemma sourceWaveKernel_boundary (ρ : ℝ × Vec → ℝ) (p : ℝ × Vec) :
    vm50 ρ (p,p.1) = 0 := by
  simp [vm50,waveK]

lemma sourceWave_timeDerivative {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    dirD (sourceWave ρ) (1,0) = volterra (dirD (vm50 ρ) ((1,0),0)) := by
  funext p
  simpa only [sourceWave,one_mul,sourceWaveKernel_boundary,zero_add] using
    dirD_volterra (contDiff_sourceWaveKernel hρ) (1,0) p

lemma sourceWaveKernel_timeDerivative {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (t s : ℝ) (x : Vec) :
    dirD (vm50 ρ) ((1,0),0) ((t,x),s) =
      deriv (fun r => waveK (fun y => ρ (s,y)) (r,x)) (t-s) := by
  have hK := contDiff_sourceWaveKernel hρ
  rw [← dirD_prod_left (hK.differentiable (by simp)) (1,0) (t,x) s]
  have hs : ContDiff ℝ ∞ (fun p => vm50 ρ (p,s)) :=
    hK.comp (contDiff_id.prodMk contDiff_const)
  rw [← vm16 (hs.differentiable (by simp))]
  change deriv (fun r => waveK (fun y => ρ (s,y)) (r-s,x)) t = _
  exact deriv_comp_sub_const (fun r => waveK (fun y => ρ (s,y)) (r,x)) s t

lemma sourceWaveKernel_secondTime {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (t s : ℝ) (x : Vec) :
    dirD (dirD (vm50 ρ) ((1,0),0)) ((1,0),0) ((t,x),s) =
      deriv (deriv (fun r => waveK (fun y => ρ (s,y)) (r,x))) (t-s) := by
  have hK := vm11 (contDiff_sourceWaveKernel hρ) ((1,0),0)
  rw [← dirD_prod_left (hK.differentiable (by simp)) (1,0) (t,x) s]
  have hs : ContDiff ℝ ∞ (fun p => dirD (vm50 ρ) ((1,0),0) (p,s)) :=
    hK.comp (contDiff_id.prodMk contDiff_const)
  rw [← vm16 (hs.differentiable (by simp))]
  have he : (fun r => dirD (vm50 ρ) ((1,0),0) ((r,x),s)) =
      fun r => deriv (fun u => waveK (fun y => ρ (s,y)) (u,x)) (r-s) := by
    funext r
    exact sourceWaveKernel_timeDerivative hρ r s x
  rw [he,deriv_comp_sub_const]

lemma sourceWave_initial_value (ρ : ℝ × Vec → ℝ) (x : Vec) :
    sourceWave ρ (0,x) = 0 := by simp [sourceWave,volterra]

lemma sourceWave_initial_velocity {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Vec) :
    deriv (fun t => sourceWave ρ (t,x)) 0 = 0 := by
  rw [vm16 ((vm18 hρ).differentiable (by simp)),sourceWave_timeDerivative hρ]
  simp [volterra]

lemma sourceWave_equation {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Vec)
    {t : ℝ} (ht : 0≤t) :
    deriv (deriv (fun r => sourceWave ρ (r,x))) t =
      laplace (fun y => sourceWave ρ (t,y)) x + ρ (t,x) := by
  rw [deriv_deriv_slice_eq_dirD (vm18 hρ),sourceWave_timeDerivative hρ,
    dirD_volterra (vm11 (contDiff_sourceWaveKernel hρ) ((1,0),0)),one_mul,
    sourceWaveKernel_timeDerivative hρ t t x,sub_self]
  have hρt : ContDiff ℝ ∞ (fun y => ρ (t,y)) := hρ.comp (contDiff_const.prodMk contDiff_id)
  rw [waveK_initial_velocity hρt]
  change _ = laplace (fun y => volterra (vm50 ρ) (t,y)) x + _
  rw [laplace_volterra (contDiff_sourceWaveKernel hρ),add_comm]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hst : s≤t := (by simpa only [uIcc_of_le ht] using hs : s ∈ Icc 0 t).2
  dsimp only
  rw [sourceWaveKernel_secondTime hρ]
  have hρs : ContDiff ℝ ∞ (fun y => ρ (s,y)) := hρ.comp (contDiff_const.prodMk contDiff_id)
  exact waveK_equation hρs x (sub_nonneg.mpr hst)

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace

lemma vm4 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → Vec} (hF : ContDiff ℝ ∞ F) (i : Fin 3) : ContDiff ℝ ∞ (fun x => F x i) :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF

lemma contDiff_curl {F : Vec → Vec} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (curl F) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> exact (vm34 (vm4 hF _) _).sub
    (vm34 (vm4 hF _) _)

lemma spatialPartial_sum {ι : Type*} (s : Finset ι) {f : ι → Vec → ℝ}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (x : Vec) (j : Fin 3) :
    vm1 (fun y => ∑ i ∈ s, f i y) x j = ∑ i ∈ s, vm1 (f i) x j := by
  unfold vm1
  rw [fderiv_fun_sum (fun i hi => hf i hi x)]
  simp

lemma spatialPartial_comm {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vec) (i j : Fin 3) :
    vm1 (fun y => vm1 g y i) x j =
      vm1 (fun y => vm1 g y j) x i :=
  dirD_comm hg (basis i) (basis j) x

lemma curl_curl_component {F : Vec → Vec} (hF : ContDiff ℝ ∞ F) (x : Vec) (i : Fin 3) :
    curl (curl F) x i = vm1 (divergence F) x i-laplace (fun y => F y i) x := by
  have hc (i j : Fin 3) : DifferentiableAt ℝ (fun y => vm1 (fun z => F z i) y j) x :=
    (vm34 (vm4 hF i) j).differentiable (by simp) x
  have hsum : vm1 (divergence F) x i =
      ∑ j : Fin 3, vm1 (fun y => vm1 (fun z => F z j) y j) x i := by
    apply spatialPartial_sum
    intro j _
    exact (vm34 (vm4 hF j) j).differentiable (by simp)
  rw [hsum,laplace_eq_sum]
  fin_cases i <;> simp [curl, Fin.sum_univ_succ]
  all_goals simp only [spatialPartial_sub (hc _ _) (hc _ _)]
  · rw [spatialPartial_comm (vm4 hF 1) x 0 1,
      spatialPartial_comm (vm4 hF 2) x 0 2]
    ring
  · rw [spatialPartial_comm (vm4 hF 2) x 1 2,
      spatialPartial_comm (vm4 hF 0) x 1 0]
    ring
  · rw [spatialPartial_comm (vm4 hF 0) x 2 0,
      spatialPartial_comm (vm4 hF 1) x 2 1]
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
    vm27 hK (hz t ht)
  have hgDapply (v : ℝ × Vec) : HasCompactSupport (fun x => fderiv ℝ g (t,x) v) := by
    apply vm27 hDc
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_apply]
  have hIt : Integrable (fun x => fderiv ℝ g (t,x) (1,0) * e (t,x)) :=
    ((hgD.clm_apply continuous_const).mul hEc).integrable_of_hasCompactSupport
      (hgDapply (1,0)).mul_right
  have hIa : Integrable (fun x => g (t,x) * divergence (fun y => S (t,y)) x) :=
    (hgg.continuous.mul (continuous_divergence hS)).integrable_of_hasCompactSupport hgC.mul_right
  have hIs : Integrable (fun x => fderiv ℝ (fun y => g (t,y)) x (S (t,x))) :=
    ((hgg.continuous_fderiv (by simp)).clm_apply hS.continuous).integrable_of_hasCompactSupport
      (vm27 (hgC.fderiv ℝ) (by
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
    hTc.integrable_of_hasCompactSupport ((vm27 (isCompact_closedBall x₀ R)
      (hgz T ⟨hT,le_rfl⟩)).mul_right)
  have hae := (integral_eq_zero_iff_of_nonneg hGn hI).mp hGT
  have hpoint := congrFun (Measure.eq_of_ae_eq (μ:=volume) hae hTc continuous_const) x₀
  have hval : g (T,x₀)=1 := by simp [g,coneCutoff,coneArgument,R]
  simpa only [hval,one_mul,Pi.zero_apply] using hpoint

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace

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
    simp only [sourceWave,volterra,vm50,waveK,sphereSum]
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
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace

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
  have hm (i : Fin 3) : vm1 (fun y => g y * F y i) x i =
      g x * vm1 (fun y => F y i) x i + F x i * vm1 g x i :=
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
  exact vm11 hu (0,basis i)

lemma waveGradient_slice {u : ℝ × Vec → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (x : Vec) :
    waveGradient u (t,x) = gradient (fun y => u (t,y)) x := by
  ext i
  rw [waveGradient_apply,gradient_apply,vm45 (hu (t,x))]
  rfl

lemma divergence_waveGradient {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    divergence (fun y => waveGradient u (t,y)) x = laplace (fun y => u (t,y)) x := by
  have he : (fun y => waveGradient u (t,y)) = gradient (fun y => u (t,y)) :=
    funext (waveGradient_slice (hu.differentiable (by simp)) t)
  rw [he]
  rfl

lemma waveGradient_time {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    deriv (fun r => waveGradient u (r,x)) t = waveGradient (dirD u (1,0)) (t,x) := by
  rw [vm16 ((contDiff_waveGradient hu).differentiable (by simp))]
  ext i
  rw [← dirD_component ((contDiff_waveGradient hu).differentiable (by simp)),waveGradient_apply]
  exact dirD_comm hu (0,basis i) (1,0) (t,x)

def waveEnergy (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : ℝ :=
  ((dirD u (1,0) p)^2+‖waveGradient u p‖^2)/2

def waveFlux (u : ℝ × Vec → ℝ) (p : ℝ × Vec) : Vec :=
  -(dirD u (1,0) p) • waveGradient u p

lemma contDiff_waveEnergy {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (waveEnergy u) :=
  (((vm11 hu (1,0)).pow 2).add ((contDiff_waveGradient hu).norm_sq ℝ)).div_const 2

lemma contDiff_waveFlux {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (waveFlux u) := (vm11 hu (1,0)).neg.smul (contDiff_waveGradient hu)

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
      ((vm11 hu (1,0)).differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hx : DifferentiableAt ℝ (fun r : ℝ => waveGradient u (r,x)) t := by
    exact DifferentiableAt.comp (f:=fun r : ℝ => (r,x)) (g:=waveGradient u) t
      ((contDiff_waveGradient hu).differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hd := ((ht.hasDerivAt.pow 2).add hx.hasDerivAt.norm_sq).div_const 2
  change HasDerivAt (fun r => waveEnergy u (r,x)) _ t at hd
  rw [hd.deriv,vm16 ((vm11 hu (1,0)).differentiable (by simp)),
    waveGradient_time hu,← dot_eq_inner]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma waveFlux_divergence {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Vec) :
    divergence (fun y => waveFlux u (t,y)) x =
      -dirD u (1,0) (t,x)*laplace (fun y => u (t,y)) x -
      dot (waveGradient u (t,x)) (waveGradient (dirD u (1,0)) (t,x)) := by
  have ht : DifferentiableAt ℝ (fun y : Vec => dirD u (1,0) (t,y)) x :=
    ((vm11 hu (1,0)).differentiable (by simp) (t,x)).comp x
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
    unfold vm1
    rw [fderiv_fun_neg,neg_apply]
    congr 1
    exact vm45 ((vm11 hu (1,0)).differentiable (by simp) (t,x)) i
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
  rw [dirD_comm (vm11 hF a) a e]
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
  (vm11 (vm11 hu (1,0)) (1,0)).sub
    (ContDiff.sum (fun i _ => vm11 (vm11 hu (0,basis i)) (0,basis i)))

lemma waveBox_sub {u v : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    waveBox (fun p => u p-v p) = fun p => waveBox u p-waveBox v p := by
  have hdd (e a p : ℝ × Vec) :
      dirD (dirD (fun p => u p-v p) e) a p =
      dirD (dirD u e) a p-dirD (dirD v e) a p := by
    rw [dirD_sub (hu.differentiable (by simp)) (hv.differentiable (by simp)),
      dirD_sub ((vm11 hu e).differentiable (by simp))
        ((vm11 hv e).differentiable (by simp))]
  funext p
  simp only [waveBox,hdd,Finset.sum_sub_distrib]
  ring

lemma waveBox_add {u v : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    waveBox (fun p => u p+v p) = fun p => waveBox u p+waveBox v p := by
  have hdd (e a p : ℝ × Vec) :
      dirD (dirD (fun p => u p+v p) e) a p =
      dirD (dirD u e) a p+dirD (dirD v e) a p := by
    rw [dirD_add (hu.differentiable (by simp)) (hv.differentiable (by simp)),
      dirD_add ((vm11 hu e).differentiable (by simp))
        ((vm11 hv e).differentiable (by simp))]
  funext p
  simp only [waveBox,hdd,Finset.sum_add_distrib]
  ring

lemma waveBox_dirD {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u) (e : ℝ × Vec) (p : ℝ × Vec) :
    waveBox (dirD u e) p = dirD (waveBox u) e p := by
  have hf := (vm11 (vm11 hu (1,0)) (1,0)).differentiable (by simp)
  have hi (i : Fin 3) :=
    (vm11 (vm11 hu (0,basis i)) (0,basis i)).differentiable (by simp)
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
  rw [waveBox_dirD hu,← vm16 ((contDiff_waveBox hu).differentiable (by simp))]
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
  (vm11 (contDiff_waveK hg) (1,0)).add (contDiff_waveK hh)

lemma freeWave_initial {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vec) :
    freeWave g h (0,x)=g x := by
  rw [freeWave,← vm16 ((contDiff_waveK hg).differentiable (by simp)),
    waveK_initial_velocity hg,waveK_zero,add_zero]

lemma freeWave_initial_velocity {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (x : Vec) :
    deriv (fun t => freeWave g h (t,x)) 0 = h x := by
  rw [vm16 ((contDiff_freeWave hg hh).differentiable (by simp))]
  change dirD (fun p => dirD (waveK g) (1,0) p+waveK h p) (1,0) (0,x)=_
  rw [dirD_add ((vm11 (contDiff_waveK hg) (1,0)).differentiable (by simp))
    ((contDiff_waveK hh).differentiable (by simp))]
  dsimp only
  rw [← deriv_deriv_slice_eq_dirD (contDiff_waveK hg),waveK_equation hg x (by norm_num),
    ← vm16 ((contDiff_waveK hh).differentiable (by simp)),waveK_initial_velocity hh]
  simp only [waveK_zero]
  simp [laplace,divergence,gradient,vm1]

lemma freeWave_box {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {t : ℝ} (ht : 0<t) (x : Vec) : waveBox (freeWave g h) (t,x)=0 := by
  unfold freeWave
  rw [waveBox_add (vm11 (contDiff_waveK hg) (1,0)) (contDiff_waveK hh)]
  dsimp only
  rw [waveBox_timeDerivative_zero (contDiff_waveK hg) (fun _ hr y => waveK_box hg hr.le y) ht x,
    waveK_box hh ht.le,zero_add]

lemma sourceWave_box {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) {t : ℝ} (ht : 0≤t) (x : Vec) :
    waveBox (sourceWave ρ) (t,x)=ρ (t,x) := by
  rw [waveBox_eq (vm18 hρ),sourceWave_equation hρ x ht]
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
    ← vm16 (hu.differentiable (by simp)),h1]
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
    rw [vm16 (hu.differentiable (by simp))]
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
    rw [vm16 ((hu.sub hv).differentiable (by simp)),
      dirD_sub (hu.differentiable (by simp)) (hv.differentiable (by simp))]
    dsimp only
    rw [← vm16 (hu.differentiable (by simp)),
      ← vm16 (hv.differentiable (by simp)),h1,sub_self]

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
  exact (vm4 (vm11 hF _) _).sub
    (vm4 (vm11 hF _) _)

lemma spaceCurl_slice {F : Field} (hF : Differentiable ℝ F) (t : ℝ) (x : Vec) :
    spaceCurl F (t,x) = curl (fun y => F (t,y)) x := by
  have hc (i : Fin 3) : Differentiable ℝ (fun p => F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiable.comp hF
  have hh (i j : Fin 3) : vm1 (fun y => F (t,y) i) x j =
      dirD F (0,basis j) (t,x) i := by
    rw [vm45 (hc i (t,x))]
    exact dirD_component hF (t,x) (0,basis j) i
  ext i
  fin_cases i <;> simp [spaceCurl_apply,curl,curlA,curlB,hh]

lemma dirD_spaceCurl {F : Field} (hF : ContDiff ℝ ∞ F) (e p : ℝ × Vec) :
    dirD (spaceCurl F) e p = spaceCurl (dirD F e) p := by
  ext i
  rw [← dirD_component ((contDiff_spaceCurl hF).differentiable (by simp))]
  change dirD (fun q => dirD F (0,basis (curlA i)) q (curlB i) -
    dirD F (0,basis (curlB i)) q (curlA i)) e p = _
  rw [dirD_sub ((vm4 (vm11 hF _) _).differentiable (by simp))
    ((vm4 (vm11 hF _) _).differentiable (by simp))]
  dsimp only
  rw [dirD_component ((vm11 hF _).differentiable (by simp)),
    dirD_component ((vm11 hF _).differentiable (by simp)),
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
      vm1 (divergence (fun y => F (t,y))) x i-laplace (fun y => F (t,y) i) x := by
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
  rw [hh,dirD_component ((vm11 hF e).differentiable (by simp))]

lemma waveBox_component_eq {F : Field} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Vec) (i : Fin 3) :
    waveBox (fun p => F p i) (t,x) = dirD (dirD F (1,0)) (1,0) (t,x) i -
      laplace (fun y => F (t,y) i) x := by
  rw [waveBox_eq (vm4 hF i),
    deriv_deriv_slice_eq_dirD (vm4 hF i),dirD_dirD_component hF]

lemma maxwell_electric_wave {E B j : Field} {ρ : ℝ × Vec → ℝ} {a b t : ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j)
    (hEt : ∀ r ∈ Ioo a b, ∀ x, dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt : ∀ r ∈ Ioo a b, ∀ x, dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv : ∀ r ∈ Ioo a b, ∀ x, divergence (fun y => E (r,y)) x=ρ (r,x))
    (ht : t ∈ Ioo a b) (x : Vec) (i : Fin 3) :
    waveBox (fun p => E p i) (t,x) = -vm1 (fun y => ρ (t,y)) x i-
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
  simp [vm1]
end RVM

end

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace

namespace RVM

lemma dirD_spatial_slice {F : ℝ × Vec → ℝ} (hF : Differentiable ℝ F)
    (t : ℝ) (x : Vec) (i : Fin 3) :
    dirD F (0,basis i) (t,x)=vm1 (fun y => F (t,y)) x i :=
  (vm45 (hF (t,x)) i).symm

lemma waveBox_dirD_sourceWave {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {t : ℝ} (ht : 0<t) (x : Vec) (e : ℝ × Vec) :
    waveBox (dirD (sourceWave ρ) e) (t,x)=dirD ρ e (t,x) := by
  rw [waveBox_dirD (vm18 hρ)]
  apply dirD_eq_of_eventuallyEq
  exact positive_time_eventuallyEq (fun r hr y => sourceWave_box hρ hr.le y) ht x

lemma sourceWave_space_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) (i : Fin 3) : dirD (sourceWave ρ) (0,basis i) (0,x)=0 := by
  rw [dirD_spatial_slice ((vm18 hρ).differentiable (by simp))]
  have hh : (fun y => sourceWave ρ (0,y)) = fun _ => (0:ℝ) :=
    funext (sourceWave_initial_value ρ)
  rw [hh]
  simp [vm1]

lemma sourceWave_time_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) : dirD (sourceWave ρ) (1,0) (0,x)=0 := by
  rw [← vm16 ((vm18 hρ).differentiable (by simp)),
    sourceWave_initial_velocity hρ]

lemma sourceWave_time_time_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) : dirD (dirD (sourceWave ρ) (1,0)) (1,0) (0,x)=ρ (0,x) := by
  rw [← deriv_deriv_slice_eq_dirD (vm18 hρ),
    sourceWave_equation hρ x (le_refl 0)]
  have hh : (fun y => sourceWave ρ (0,y)) = fun _ => (0:ℝ) :=
    funext (sourceWave_initial_value ρ)
  rw [hh]
  simp [laplace,divergence,vm1]

lemma sourceWave_space_time_initial {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : Vec) (i : Fin 3) :
    dirD (dirD (sourceWave ρ) (0,basis i)) (1,0) (0,x)=0 := by
  rw [dirD_comm (vm18 hρ),
    dirD_spatial_slice ((vm11 (vm18 hρ) _).differentiable (by simp))]
  have hh : (fun y => dirD (sourceWave ρ) (1,0) (0,y)) = fun _ => (0:ℝ) :=
    funext (sourceWave_time_initial hρ)
  rw [hh]
  simp [vm1]

def vm24 (ρ : ℝ × Vec → ℝ) (j : Field) (i : Fin 3) : ℝ × Vec → ℝ :=
  fun p => -dirD (sourceWave ρ) (0,basis i) p - dirD (sourceWave (fun q => j q i)) (1,0) p

lemma contDiff_electricPotentialComponent {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (i : Fin 3) :
    ContDiff ℝ ∞ (vm24 ρ j i) :=
  (vm11 (vm18 hρ) _).neg.sub
    (vm11 (vm18 (vm4 hj i)) _)

lemma electricPotentialComponent_initial {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (x : Vec) (i : Fin 3) :
    vm24 ρ j i (0,x)=0 := by
  simp only [vm24,sourceWave_space_initial hρ,
    sourceWave_time_initial (vm4 hj i),neg_zero,sub_zero]

lemma electricPotentialComponent_initial_velocity {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) (x : Vec) (i : Fin 3) :
    deriv (fun t => vm24 ρ j i (t,x)) 0 = -j (0,x) i := by
  rw [vm16 ((contDiff_electricPotentialComponent hρ hj i).differentiable (by simp))]
  unfold vm24
  rw [dirD_sub ((vm11 (vm18 hρ) _).neg.differentiable (by simp))
    ((vm11 (vm18 (vm4 hj i)) _).differentiable (by simp))]
  dsimp only
  simp only [dirD,fderiv_fun_neg,neg_apply]
  change -dirD (dirD (sourceWave ρ) (0,basis i)) (1,0) (0,x) -
    dirD (dirD (sourceWave (fun p => j p i)) (1,0)) (1,0) (0,x) = _
  rw [sourceWave_space_time_initial hρ,sourceWave_time_time_initial (vm4 hj i)]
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
    waveBox (vm24 ρ j i) (t,x)=
      -vm1 (fun y => ρ (t,y)) x i - dirD j (1,0) (t,x) i := by
  unfold vm24
  rw [waveBox_sub (vm11 (vm18 hρ) _).neg
    (vm11 (vm18 (vm4 hj i)) _),
    waveBox_neg]
  dsimp only
  rw [waveBox_dirD_sourceWave hρ ht,waveBox_dirD_sourceWave (vm4 hj i) ht,
    dirD_spatial_slice (hρ.differentiable (by simp)),dirD_component (hj.differentiable (by simp))]

lemma maxwell_electric_potential_representation {E B j : Field} {ρ : ℝ × Vec → ℝ} {T : ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j)
    (hρ : ContDiff ℝ ∞ ρ) (hT : 0≤T)
    (hEt : ∀ r ∈ Icc 0 T, ∀ x, dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt : ∀ r ∈ Ioo 0 T, ∀ x, dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv : ∀ r ∈ Ioo 0 T, ∀ x, divergence (fun y => E (r,y)) x=ρ (r,x))
    (x : Vec) (i : Fin 3) :
    E (T,x) i = freeWave (fun y => E (0,y) i) (fun y => spaceCurl B (0,y) i) (T,x) +
      vm24 ρ j i (T,x) := by
  have hg := vm4 (contDiff_field_slice hE 0) i
  have hh := vm4 (contDiff_field_slice (contDiff_spaceCurl hB) 0) i
  have hfree := contDiff_freeWave hg hh
  have hpot := contDiff_electricPotentialComponent hρ hj i
  apply wave_unique_on (vm4 hE i) (hfree.add hpot) hT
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
    have hpdy : DifferentiableAt ℝ (fun t => vm24 ρ j i (t,y)) 0 := by
      exact (((hpot.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    rw [deriv_fun_add hfdy hpdy,
      freeWave_initial_velocity hg hh,electricPotentialComponent_initial_velocity hρ hj,
      vm16 ((vm4 hE i).differentiable (by simp)),
      dirD_component (hE.differentiable (by simp)),hEt 0 ⟨le_rfl,hT⟩]
    rfl
def vm25 (j : Field) (i : Fin 3) : ℝ × Vec → ℝ :=
  fun p => dirD (sourceWave (fun q => j q (curlB i))) (0,basis (curlA i)) p -
    dirD (sourceWave (fun q => j q (curlA i))) (0,basis (curlB i)) p

lemma contDiff_magneticPotentialComponent {j : Field} (hj : ContDiff ℝ ∞ j) (i : Fin 3) :
    ContDiff ℝ ∞ (vm25 j i) :=
  (vm11 (vm18 (vm4 hj _)) _).sub
    (vm11 (vm18 (vm4 hj _)) _)

lemma magneticPotentialComponent_initial {j : Field} (hj : ContDiff ℝ ∞ j) (x : Vec) (i : Fin 3) :
    vm25 j i (0,x)=0 := by
  simp only [vm25,sourceWave_space_initial (vm4 hj _),sub_self]

lemma magneticPotentialComponent_initial_velocity {j : Field} (hj : ContDiff ℝ ∞ j)
    (x : Vec) (i : Fin 3) : deriv (fun t => vm25 j i (t,x)) 0 = 0 := by
  rw [vm16 ((contDiff_magneticPotentialComponent hj i).differentiable (by simp))]
  unfold vm25
  rw [dirD_sub ((vm11 (vm18 (vm4 hj _)) _).differentiable (by simp))
    ((vm11 (vm18 (vm4 hj _)) _).differentiable (by simp))]
  dsimp only
  rw [sourceWave_space_time_initial (vm4 hj _),
    sourceWave_space_time_initial (vm4 hj _),sub_self]

lemma magneticPotentialComponent_box {j : Field} (hj : ContDiff ℝ ∞ j)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    waveBox (vm25 j i) (t,x)=spaceCurl j (t,x) i := by
  unfold vm25
  rw [waveBox_sub (vm11 (vm18 (vm4 hj _)) _)
    (vm11 (vm18 (vm4 hj _)) _)]
  dsimp only
  rw [waveBox_dirD_sourceWave (vm4 hj _) ht,
    waveBox_dirD_sourceWave (vm4 hj _) ht,
    dirD_component (hj.differentiable (by simp)),dirD_component (hj.differentiable (by simp))]
  rfl

lemma maxwell_magnetic_potential_representation {E B j : Field} {T : ℝ}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hj : ContDiff ℝ ∞ j) (hT : 0≤T)
    (hEt : ∀ r ∈ Ioo 0 T, ∀ x, dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt : ∀ r ∈ Icc 0 T, ∀ x, dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv : ∀ r ∈ Ioo 0 T, ∀ x, divergence (fun y => B (r,y)) x=0)
    (x : Vec) (i : Fin 3) :
    B (T,x) i = freeWave (fun y => B (0,y) i) (fun y => -spaceCurl E (0,y) i) (T,x) +
      vm25 j i (T,x) := by
  have hg := vm4 (contDiff_field_slice hB 0) i
  have hh := (vm4 (contDiff_field_slice (contDiff_spaceCurl hE) 0) i).neg
  have hfree := contDiff_freeWave hg hh
  have hpot := contDiff_magneticPotentialComponent hj i
  apply wave_unique_on (vm4 hB i) (hfree.add hpot) hT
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
    have hpdy : DifferentiableAt ℝ (fun t => vm25 j i (t,y)) 0 := by
      exact (((hpot.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    rw [deriv_fun_add hfdy hpdy,
      freeWave_initial_velocity hg hh,magneticPotentialComponent_initial_velocity hj,
      vm16 ((vm4 hB i).differentiable (by simp)),
      dirD_component (hB.differentiable (by simp)),hBt 0 ⟨le_rfl,hT⟩]
    simp
end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace

namespace RVM

def vm5 (r : ℝ) (n u b : Vec) : Vec :=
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

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

lemma integrableOn_norm_rpow_neg {α R : ℝ} (hα : α<3) :
    IntegrableOn (fun z : Vec => ‖z‖ ^ (-α)) (ball (0:Vec) R) := by
  apply integrableOn_ball_of_norm_le_rpow (by simp) (C:=1) (α:=α) (by simpa using hα)
  · exact ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]; simp)
  · exact (continuous_norm.measurable.pow measurable_const).aestronglyMeasurable

lemma integral_ball_norm_rpow_neg {α R : ℝ} (hα : α<3) (hR : 0≤R) :
    (∫ z in ball (0:Vec) R, ‖z‖ ^ (-α)) =
      (4*Real.pi) * R^(3-α)/(3-α) := by
  rw [← integral_indicator measurableSet_ball,
    integral_polar ((integrableOn_norm_rpow_neg hα).integrable_indicator measurableSet_ball)]
  have he (n : Sphere) :
      (∫ r in Ioi (0:ℝ), r^2 • (ball (0:Vec) R).indicator
        (fun z => ‖z‖^(-α)) (r • n.1)) = R^(3-α)/(3-α) := by
    have heq : ∀ r ∈ Ioi (0:ℝ), r^2 • (ball (0:Vec) R).indicator
        (fun z => ‖z‖^(-α)) (r • n.1) =
        (Ioo (0:ℝ) R).indicator (fun r => r^(2-α)) r := by
      intro r hr
      change 0<r at hr
      have hn : ‖r • n.1‖=r := by simp [norm_smul,abs_of_pos hr]
      by_cases h : r<R
      · rw [indicator_of_mem (show r • n.1 ∈ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using h),
          indicator_of_mem (show r ∈ Ioo (0:ℝ) R from ⟨hr,h⟩),hn,smul_eq_mul]
        rw [← Real.rpow_two,← Real.rpow_add hr]
        congr 1
      · rw [indicator_of_notMem (show r • n.1 ∉ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using h),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) R from fun hh => h hh.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi heq,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR,integral_rpow (Or.inl (by linarith : -1<2-α))]
    have hne : 2-α+1≠0 := by linarith
    rw [Real.zero_rpow hne,sub_zero]
    rw [show 2-α+1=3-α by ring]
  simp_rw [he]
  rw [integral_const,smul_eq_mul,sphere_area]
  ring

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
def vm0 (x y : Vec) : Vec := (coneRadius x y)⁻¹ • (x-y)

lemma vm22 {x y : Vec} (h : x≠y) : ‖vm0 x y‖=1 := by
  have hr : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  simp [vm0,coneRadius,norm_smul,hr.ne']

lemma hasDerivAt_coneRadius {Y : ℝ → Vec} {u x : Vec} {s : ℝ}
    (hY : HasDerivAt Y u s) (h : x≠Y s) :
    HasDerivAt (coneRadius x ∘ Y) (-dot (vm0 x (Y s)) u) s := by
  have hh := hasDerivAt_norm_nonzero ((hasDerivAt_const s x).sub hY)
    (sub_ne_zero.mpr h)
  convert hh using 1
  · rfl
  · simp only [vm0,coneRadius,dot_smul_left,zero_sub,Pi.sub_apply]
    simp only [dot,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
    ring

lemma hasDerivAt_eulerian_direction {Y : ℝ → Vec} {u x : Vec} {s : ℝ}
    (hY : HasDerivAt Y u s) (h : x≠Y s) :
    HasDerivAt (vm0 x ∘ Y)
      ((coneRadius x (Y s))⁻¹ •
        (dot (vm0 x (Y s)) u • vm0 x (Y s)-u)) s := by
  have hr := hasDerivAt_coneRadius hY h
  have hr0 : coneRadius x (Y s)≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hh := (hr.inv hr0).smul ((hasDerivAt_const s x).sub hY)
  convert hh using 1 <;> try rfl
  ext i
  simp only [vm0,coneRadius,Function.comp_apply,Pi.inv_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,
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
      (1-dot n u) • vm5 r n u b := by
  ext i
  simp only [vm5,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma retarded_transport_chain {f : Particle} {x y v u K : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y) :
    fderiv ℝ (fun z : Phase => f (t-coneRadius x z.1,z)) (y,v) (u,K) =
      fderiv ℝ f (t-coneRadius x y,y,v) (dot (vm0 x y) u,u,K) := by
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
      -(1-dot (vm0 x y) u)*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) := by
  rw [retarded_transport_chain hf hxy]
  have hv : (dot (vm0 x y) u,u,K) =
      (1,u,K)-(1-dot (vm0 x y) u) • ((1:ℝ),(0:Vec),(0:Vec)) := by
    ext <;> simp
  rw [hv,map_sub,map_smul,heq]
  simp only [smul_eq_mul,zero_sub,neg_mul]

lemma dot_gradient_direction (g : Vec → ℝ) (y w : Vec) :
    dot (gradient g y) w=fderiv ℝ g y w := by
  rw [dot_comm,clm_sum_basis]
  simp only [dot,gradient_apply,vm1]

lemma divergence_const_rvm (w y : Vec) : divergence (fun _ : Vec => w) y=0 := by
  simp [divergence,vm1]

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

lemma vm39 {x y : Vec} (h : x≠y) :
    DifferentiableAt ℝ (vm0 x) y :=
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
    (hd : 1-dot (vm0 x y) u≠0) :
    fderiv ℝ (fun z => eulerianG (coneRadius x z) (vm0 x z) u) y u =
      ((1-dot u u)/((coneRadius x y)^2*(1-dot (vm0 x y) u)^2)) •
        (vm0 x y-u) - ((coneRadius x y)^2)⁻¹ • vm0 x y := by
  have hr0 : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hg := differentiableAt_eulerianG (differentiableAt_coneRadius hxy)
    (vm39 hxy) (differentiableAt_const u) hr0 hd
  apply fderiv_of_line_rvm hg
  have hc := hasDerivAt_line_rvm y u
  have hxy' : x≠y+(0:ℝ) • u := by simpa only [zero_smul,add_zero] using hxy
  have hh := hasDerivAt_eulerianG_space
    (r := fun s => coneRadius x (y+s • u)) (n := fun s => vm0 x (y+s • u))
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
  have hv := (vm6.differentiable (by simp : (1 : ℕ∞ω)≠0)) v
  apply fderiv_of_line_rvm (differentiableAt_eulerianG
    (differentiableAt_const r) (differentiableAt_const n) hv hr hd)
  have hvel := hasDerivAt_particle_velocity (hasDerivAt_line_rvm v K)
  have hh := hasDerivAt_eulerianG_velocity hvel hr
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [zero_smul,add_zero,fderiv_velocity_apply] using hh

def retardedG (x : Vec) (z : Phase) : Vec :=
  eulerianG (coneRadius x z.1) (vm0 x z.1) (velocity z.2)

lemma differentiableAt_retardedG {x y v : Vec} (hxy : x≠y) :
    DifferentiableAt ℝ (retardedG x) (y,v) := by
  apply differentiableAt_eulerianG (r := fun z : Phase => coneRadius x z.1)
    (n := fun z : Phase => vm0 x z.1) (u := fun z : Phase => velocity z.2)
  · exact (differentiableAt_coneRadius hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact (vm39 hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact ((vm6.differentiable (by simp : (1 : ℕ∞ω)≠0)) v).comp
      (f:=Prod.snd) (y,v) differentiableAt_snd
  · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  · exact (cone_denom_pos v (vm0 x y) (vm22 hxy)).ne'

lemma fderiv_retardedG {x y v K : Vec} (hxy : x≠y) :
    fderiv ℝ (retardedG x) (y,v) (velocity v,K) =
      (1-dot (vm0 x y) (velocity v)) •
        vm5 (coneRadius x y) (vm0 x y) (velocity v)
          (fderiv ℝ velocity v K) - ((coneRadius x y)^2)⁻¹ • vm0 x y := by
  have hd := (cone_denom_pos v (vm0 x y) (vm22 hxy)).ne'
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [← fderiv_phase_split (differentiableAt_retardedG hxy)]
  change fderiv ℝ (fun z => eulerianG (coneRadius x z) (vm0 x z) (velocity v)) y
    (velocity v)+fderiv ℝ (fun w => eulerianG (coneRadius x y) (vm0 x y) (velocity w)) v K = _
  rw [fderiv_eulerianG_space hxy hd,fderiv_eulerianG_velocity hr hd]
  have he := eulerian_kernel_decomposition (coneRadius x y) (vm0 x y)
    (velocity v) (fderiv ℝ velocity v K) hr hd
  exact eq_sub_of_add_eq (by simpa only [add_assoc,add_left_comm,add_comm] using he)

def vm9 (f : Particle) (t : ℝ) (x : Vec) (z : Phase) : ℝ :=
  f (t-coneRadius x z.1,z)

lemma differentiableAt_retardedDensity {f : Particle} {x y v : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y) :
    DifferentiableAt ℝ (vm9 f t x) (y,v) := by
  have hi : DifferentiableAt ℝ (fun z : Phase => (t-coneRadius x z.1,z)) (y,v) :=
    ((differentiableAt_const t).sub ((differentiableAt_coneRadius hxy).comp
      (f:=Prod.fst) (y,v) differentiableAt_fst)).prodMk differentiableAt_id
  exact hf.comp (f := fun z : Phase => (t-coneRadius x z.1,z)) (y,v) hi

lemma vm44 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : H → Vec} {z e : H} (hg : DifferentiableAt ℝ g z) (i : Fin 3) :
    fderiv ℝ (fun w => g w i) z e=(fderiv ℝ g z e) i := by
  have h := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp z hg.hasFDerivAt
  convert congrArg (fun L : H →L[ℝ] ℝ => L e) h.fderiv using 1 <;> rfl

lemma retardedG_deficit_component {x y v : Vec} (hxy : x≠y) (i : Fin 3) :
    (1-dot (vm0 x y) (velocity v))*retardedG x (y,v) i =
      (vm0 x y i-velocity v i)/coneRadius x y := by
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (cone_denom_pos v (vm0 x y) (vm22 hxy)).ne'
  simp only [retardedG,eulerianG,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp

lemma retarded_electric_density_identity {f : Particle} {x y v E B : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y)
    (heq : fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i : Fin 3) :
    ((coneRadius x y)^2)⁻¹*vm0 x y i*f (t-coneRadius x y,y,v) +
      (vm0 x y i-velocity v i)/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))*
        vm5 (coneRadius x y) (vm0 x y) (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B)) i -
      divergence (fun z => (vm9 f t x (z,v)*retardedG x (z,v) i) • velocity v) y -
      divergence (fun w => (vm9 f t x (y,w)*retardedG x (y,w) i) •
        (E+cross (velocity w) B)) v := by
  have hR := differentiableAt_retardedDensity hf hxy
  have hG := differentiableAt_retardedG (v:=v) hxy
  have hGi : DifferentiableAt ℝ (fun z : Phase => retardedG x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (y,v) hG
  have hK := (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv := phase_divergence_transport (u:=velocity v) (hR.mul hGi) hK
  rw [divergence_lorentz,mul_zero,add_zero,fderiv_mul hR hGi] at hdiv
  simp only [add_apply,smul_apply,smul_eq_mul] at hdiv
  rw [vm44 hG i,fderiv_retardedG hxy] at hdiv
  have htr : fderiv ℝ (vm9 f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (vm0 x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    retarded_transport_identity hf hxy heq
  rw [htr] at hdiv
  simp only [vm9,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hdiv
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
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,vm44 hF,
      vm44 hG]
    ring
  ext i
  rw [← vm44 hcross i]
  fin_cases i
  · exact hp 1 2
  · exact hp 2 0
  · exact hp 0 1

lemma fderiv_coneDirection_apply {x y u : Vec} (hxy : x≠y) :
    fderiv ℝ (vm0 x) y u = (coneRadius x y)⁻¹ •
      (dot (vm0 x y) u • vm0 x y-u) := by
  apply fderiv_of_line_rvm (vm39 hxy)
  have hh := hasDerivAt_eulerian_direction (hasDerivAt_line_rvm y u)
    (by simpa only [zero_smul,add_zero] using hxy)
  convert hh using 1 <;> first | rfl | simp only [zero_smul,add_zero]

lemma eulerian_cross_direction {r : ℝ} {n u : Vec} (hr : r≠0)
    (hd : 1-dot n u≠0) :
    cross (r⁻¹ • (dot n u • n-u)) (eulerianG r n u) = (r^2)⁻¹ • cross n u := by
  ext i
  fin_cases i <;> dsimp [cross,eulerianG] <;> field_simp <;> ring

def retardedH (x : Vec) (z : Phase) : Vec := cross (vm0 x z.1) (retardedG x z)

lemma differentiableAt_retardedH {x y v : Vec} (hxy : x≠y) :
    DifferentiableAt ℝ (retardedH x) (y,v) := by
  exact (contDiff_cross (k:=1)).differentiable (by simp) _ |>.comp
    (f:=fun z : Phase => (vm0 x z.1,retardedG x z)) (y,v)
    (((vm39 hxy).comp (f:=Prod.fst) (y,v)
      differentiableAt_fst).prodMk (differentiableAt_retardedG hxy))

lemma fderiv_retardedH {x y v K : Vec} (hxy : x≠y) :
    fderiv ℝ (retardedH x) (y,v) (velocity v,K) =
      (1-dot (vm0 x y) (velocity v)) • cross (vm0 x y)
        (vm5 (coneRadius x y) (vm0 x y) (velocity v)
          (fderiv ℝ velocity v K)) +
      ((coneRadius x y)^2)⁻¹ • cross (vm0 x y) (velocity v) := by
  have hn : DifferentiableAt ℝ (fun z : Phase => vm0 x z.1) (y,v) :=
    (vm39 hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  have he : fderiv ℝ (fun z : Phase => vm0 x z.1) (y,v) (velocity v,K) =
      (coneRadius x y)⁻¹ • (dot (vm0 x y) (velocity v) • vm0 x y-velocity v) := by
    have hfst : HasFDerivAt (Prod.fst : Phase → Vec) (ContinuousLinearMap.fst ℝ Vec Vec) (y,v) :=
      hasFDerivAt_fst
    have hd := (vm39 hxy).hasFDerivAt.comp (y,v) hfst
    have hh : fderiv ℝ (fun z : Phase => vm0 x z.1) (y,v) (velocity v,K) =
        fderiv ℝ (vm0 x) y (velocity v) := by
      convert congrArg (fun L : Phase →L[ℝ] Vec => L (velocity v,K)) hd.fderiv using 1 <;> rfl
    rw [hh,fderiv_coneDirection_apply hxy]
  change fderiv ℝ (fun z : Phase => cross (vm0 x z.1) (retardedG x z)) (y,v) _ = _
  rw [fderiv_cross_apply hn (differentiableAt_retardedG hxy),he,
    fderiv_retardedG hxy]
  have hc := eulerian_cross_direction
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (vm0 x y) (vm22 hxy)).ne'
  change cross _ (eulerianG _ _ _)+_=_
  change cross _ (eulerianG (coneRadius x y) (vm0 x y) (velocity v))+_=_
  change cross ((coneRadius x y)⁻¹ • _) (eulerianG (coneRadius x y) _ _) = _ at hc
  rw [hc]
  ext i
  fin_cases i <;> dsimp [cross,coneRadius] <;> ring

lemma retardedH_deficit_component {x y v : Vec} (hxy : x≠y) (i : Fin 3) :
    (1-dot (vm0 x y) (velocity v))*retardedH x (y,v) i =
      -(cross (vm0 x y) (velocity v)) i/coneRadius x y := by
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (cone_denom_pos v (vm0 x y) (vm22 hxy)).ne'
  fin_cases i <;> dsimp [retardedH,retardedG,eulerianG,cross] <;> field_simp <;> ring

lemma retarded_magnetic_density_identity {f : Particle} {x y v E B : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t-coneRadius x y,y,v)) (hxy : x≠y)
    (heq : fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i : Fin 3) :
    -((coneRadius x y)^2)⁻¹*cross (vm0 x y) (velocity v) i*f (t-coneRadius x y,y,v) -
      cross (vm0 x y) (velocity v) i/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))*
        cross (vm0 x y)
          (vm5 (coneRadius x y) (vm0 x y) (velocity v)
            (fderiv ℝ velocity v (E+cross (velocity v) B))) i -
      divergence (fun z => (vm9 f t x (z,v)*retardedH x (z,v) i) • velocity v) y -
      divergence (fun w => (vm9 f t x (y,w)*retardedH x (y,w) i) •
        (E+cross (velocity w) B)) v := by
  have hR := differentiableAt_retardedDensity hf hxy
  have hH := differentiableAt_retardedH (v:=v) hxy
  have hHi : DifferentiableAt ℝ (fun z : Phase => retardedH x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (y,v) hH
  have hK := (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv := phase_divergence_transport (u:=velocity v) (hR.mul hHi) hK
  rw [divergence_lorentz,mul_zero,add_zero,fderiv_mul hR hHi] at hdiv
  simp only [add_apply,smul_apply,smul_eq_mul] at hdiv
  rw [vm44 hH i,fderiv_retardedH hxy] at hdiv
  have htr : fderiv ℝ (vm9 f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (vm0 x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    retarded_transport_identity hf hxy heq
  rw [htr] at hdiv
  simp only [vm9,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hdiv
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
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

lemma vm23 {k : ℕ∞ω} :
    ContDiff ℝ k (fun z : Vec × Vec => dot z.1 z.2) := by
  unfold dot
  fun_prop

lemma contDiff_eulerianG_velocity {k : ℕ∞ω} {r : ℝ} {n : Vec}
    (hr : r≠0) (hn : ‖n‖=1) :
    ContDiff ℝ k (fun v => eulerianG r n (velocity v)) := by
  have hd : ContDiff ℝ k (fun v => 1-dot n (velocity v)) :=
    contDiff_const.sub (vm23.comp (contDiff_const.prodMk vm6))
  exact ((contDiff_const.mul hd).inv (fun v => mul_ne_zero hr (cone_denom_pos v n hn).ne')).smul
    (contDiff_const.sub vm6)

lemma contDiff_retardedG_velocity {k : ℕ∞ω} {x y : Vec} (hxy : x≠y) :
    ContDiff ℝ k (fun v => retardedG x (y,v)) := by
  change ContDiff ℝ k (fun v => eulerianG (coneRadius x y) (vm0 x y) (velocity v))
  have hr : coneRadius x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  exact contDiff_eulerianG_velocity hr (vm22 hxy)

lemma contDiff_particle_velocity_profile {s : Solution} {t : ℝ} (ht : 0≤t) (x : Vec)
    (hf : ContDiffOn ℝ 1 s.f vm12) :
    ContDiff ℝ 1 (fun v => s.f (t,x,v)) := by
  apply contDiffOn_univ.mp
  exact hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    (fun _ _ => ht)

lemma compactSupport_particle_velocity_profile {s : Solution} {t : ℝ} (ht : 0≤t) (x : Vec)
    (hc : vm3 s) :
    HasCompactSupport (fun v => s.f (t,x,v)) := by
  obtain ⟨K,hK,hz⟩ := hc t ht
  apply vm27 (hK.image continuous_snd)
  intro v hv
  by_contra hne
  exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hne),rfl⟩

lemma integrable_divergence_compact {F : Vec → Vec}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) : Integrable (divergence F) := by
  apply (continuous_divergence hF).integrable_of_hasCompactSupport
  change HasCompactSupport (∑ i : Fin 3, fun x => vm1 (fun y => F y i) x i)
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
  unfold divergence vm1
  simp_rw [vm44 hi]
  simp_rw [fderiv_integral_uniform_support_apply hU hK hy hF hz,
    integral_vec_apply (hint _)]
  rw [← integral_finsetSum _ (fun i _ => hinti i)]
  apply integral_congr_ae
  filter_upwards [] with v
  apply Finset.sum_congr rfl
  intro i _
  have hsliceD : DifferentiableAt ℝ (fun z => F (z,v)) y :=
    (hdiff v).comp y (differentiableAt_id.prodMk (differentiableAt_const v))
  rw [vm44 hsliceD,hslice]

lemma contDiffAt_coneRadius {k : ℕ∞ω} {x y : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (coneRadius x) y :=
  (contDiffAt_const.sub contDiffAt_id).norm ℝ (sub_ne_zero.mpr hxy)

lemma contDiffAt_coneDirection {k : ℕ∞ω} {x y : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (vm0 x) y :=
  ((contDiffAt_coneRadius hxy).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))).smul
    (contDiffAt_const.sub contDiffAt_id)

lemma contDiffAt_retardedG {k : ℕ∞ω} {x y v : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (retardedG x) (y,v) := by
  have hr : ContDiffAt ℝ k (fun z : Phase => coneRadius x z.1) (y,v) :=
    (contDiffAt_coneRadius (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn : ContDiffAt ℝ k (fun z : Phase => vm0 x z.1) (y,v) :=
    (contDiffAt_coneDirection (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu : ContDiffAt ℝ k (fun z : Phase => velocity z.2) (y,v) :=
    vm6.contDiffAt.comp (y,v) contDiffAt_snd
  have hd : ContDiffAt ℝ k (fun z : Phase => 1-dot (vm0 x z.1) (velocity z.2)) (y,v) :=
    contDiffAt_const.sub (vm23.contDiffAt.comp (y,v) (hn.prodMk hu))
  exact ((hr.mul hd).inv (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (vm0 x y) (vm22 hxy)).ne')).smul (hn.sub hu)

lemma contDiffAt_retardedH {k : ℕ∞ω} {x y v : Vec} (hxy : x≠y) :
    ContDiffAt ℝ k (retardedH x) (y,v) :=
  contDiff_cross.contDiffAt.comp (y,v)
    (((contDiffAt_coneDirection (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst).prodMk
      (contDiffAt_retardedG hxy))

lemma contDiffAt_retardedDensity {k : ℕ∞ω} {f : Particle} {x y v : Vec} {t : ℝ}
    (hf : ContDiffAt ℝ k f (t-coneRadius x y,y,v)) (hxy : x≠y) :
    ContDiffAt ℝ k (vm9 f t x) (y,v) := by
  have hr : ContDiffAt ℝ k (fun z : Phase => coneRadius x z.1) (y,v) :=
    (contDiffAt_coneRadius (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hm : ContDiffAt ℝ k (fun z : Phase => (t-coneRadius x z.1,z)) (y,v) :=
    ((contDiffAt_const (c:=t)).sub hr).prodMk contDiffAt_id
  exact hf.comp (f:=fun z : Phase => (t-coneRadius x z.1,z)) (y,v) hm

lemma particle_contDiffAt_positive {k : ℕ∞ω} {f : Particle}
    (hf : ContDiffOn ℝ k f vm12) {t : ℝ} (ht : 0<t) (x v : Vec) :
    ContDiffAt ℝ k f (t,x,v) := by
  have hn : vm12 ∈ 𝓝 (t,x,v) :=
    mem_of_superset ((isOpen_lt continuous_const
      (continuous_fst : Continuous (Prod.fst : ℝ × Phase → ℝ))).mem_nhds ht)
      (fun z hz => show 0≤z.1 from hz.le)
  exact (hf _ ht.le).contDiffAt hn

def vm17 (t : ℝ) (x : Vec) : Set Vec :=
  {y | x≠y ∧ 0<t-coneRadius x y}

lemma vm43 (t : ℝ) (x : Vec) : IsOpen (vm17 t x) := by
  have h₁ : IsOpen {y : Vec | y≠x} := isOpen_ne
  have h₂ : IsOpen {y : Vec | 0<t-coneRadius x y} :=
    isOpen_lt continuous_const (continuous_const.sub ((continuous_const.sub continuous_id).norm))
  convert h₁.inter h₂ using 1
  ext y
  simp only [vm17,mem_ofPred_eq,mem_inter_iff,ne_comm]

lemma retarded_local_data {s : Solution} (hf : ContDiffOn ℝ 1 s.f vm12)
    (hc : vm3 s) {t : ℝ} (ht : 0≤t) (x : Vec) :
    ∃ K : Set Vec, IsCompact K ∧
      ContDiffOn ℝ 1 (vm9 s.f t x) (vm17 t x ×ˢ univ) ∧
      ∀ y ∈ vm17 t x, ∀ v ∉ K, vm9 s.f t x (y,v)=0 := by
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
  unfold divergence vm1
  apply Finset.sum_congr rfl
  intro i _
  have hd : DifferentiableAt ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  have hm : HasFDerivAt (fun z : Vec => (z,v)) ((ContinuousLinearMap.id ℝ Vec).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hh := hd.hasFDerivAt.comp (f:=fun z : Vec => (z,v)) y hm
  have hslice : DifferentiableAt ℝ (fun z => F (z,v)) y := hh.differentiableAt
  rw [vm44 hslice i]
  change (fderiv ℝ F (y,v) (basis i,0)) i = _
  rw [show fderiv ℝ (fun z => F (z,v)) y =
      (fderiv ℝ F (y,v)).comp ((ContinuousLinearMap.id ℝ Vec).prod 0) from hh.fderiv]
  rfl

lemma classical_retarded_flux_calculus {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0<t-coneRadius x y)
    {G : Phase → ℝ}
    (hG : ∀ z ∈ vm17 t x, ∀ v, ContDiffAt ℝ 1 G (z,v)) :
    Integrable (fun v : Vec => divergence
      (fun z => (vm9 s.f t x (z,v)*G (z,v)) • velocity v) y) ∧
    divergence (fun z => ∫ v : Vec, (vm9 s.f t x (z,v)*G (z,v)) • velocity v) y =
      ∫ v : Vec, divergence (fun z => (vm9 s.f t x (z,v)*G (z,v)) • velocity v) y := by
  have ht0 : 0≤t := by have hr := norm_nonneg (x-y); change 0<t-‖x-y‖ at ht; linarith
  obtain ⟨K,hK,hF,hz⟩ := retarded_local_data hf hc ht0 x
  have hG' : ContDiffOn ℝ 1 G (vm17 t x ×ˢ univ) :=
    fun z hz => (hG z.1 hz.1 z.2).contDiffWithinAt
  have hcF : ContDiffOn ℝ 1
      (fun z : Phase => (vm9 s.f t x z*G z) • velocity z.2)
      (vm17 t x ×ˢ univ) :=
    (hF.mul hG').smul ((vm6.comp contDiff_snd).contDiffOn)
  have hzero : ∀ z ∈ vm17 t x, ∀ v ∉ K,
      (vm9 s.f t x (z,v)*G (z,v)) • velocity v=0 := by
    intro z hz' v hv
    rw [hz z hz' v hv,zero_mul,zero_smul]
  have hU := vm43 t x
  have hy : y ∈ vm17 t x := ⟨hxy,ht⟩
  have hi := integrable_spatial_divergence_uniform_support
    (F := fun z : Phase => (vm9 s.f t x z*G z) • velocity z.2)
    hU hK hy hcF hzero
  have he := divergence_integral_uniform_support
    (F := fun z : Phase => (vm9 s.f t x z*G z) • velocity z.2)
    hU hK hy hcF hzero
  exact ⟨hi,he⟩

lemma vm29 {r : ℝ} {n : Vec}
    (hr : r≠0) (hn : ‖n‖=1) (E B : Vec) :
    Continuous (fun v => vm5 r n (velocity v)
      (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  have hu : Continuous velocity := (vm6 (k:=1)).continuous
  have hb : Continuous (fun v => fderiv ℝ velocity v (E+cross (velocity v) B)) :=
    ((vm6 (k:=1)).continuous_fderiv (by simp)).clm_apply
      (contDiff_lorentz (k:=1) E B).continuous
  have hd : Continuous (fun v => 1-dot n (velocity v)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hd0 (v : Vec) : 1-dot n (velocity v)≠0 := (cone_denom_pos v n hn).ne'
  have hnum : Continuous (fun v => 1-dot (velocity v) (velocity v)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp (hu.prodMk hu))
  have hnb : Continuous (fun v => dot n (fderiv ℝ velocity v (E+cross (velocity v) B))) :=
    (vm23 (k:=1)).continuous.comp (continuous_const.prodMk hb)
  exact ((hnum.div (continuous_const.mul (hd.pow 3)) (fun v => mul_ne_zero (pow_ne_zero 2 hr)
      (pow_ne_zero 3 (hd0 v)))).smul (continuous_const.sub hu)).add
    (((continuous_const.mul (hd.pow 3)).inv₀ (fun v => mul_ne_zero hr (pow_ne_zero 3 (hd0 v)))).smul
      ((hnb.smul (continuous_const.sub hu)).sub (hd.smul hb)))

lemma classical_retarded_integral_identity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0<t-coneRadius x y)
    {G : Phase → ℝ} {C L : Vec → ℝ}
    (hG : ∀ z ∈ vm17 t x, ∀ v, ContDiffAt ℝ 1 G (z,v))
    (hC : Continuous C)
    (heq : ∀ v, L v = vm9 s.f t x (y,v)*C v -
      divergence (fun z => (vm9 s.f t x (z,v)*G (z,v)) • velocity v) y -
      divergence (fun w => (vm9 s.f t x (y,w)*G (y,w)) •
        (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) v) :
    (∫ v : Vec, L v) = (∫ v : Vec, vm9 s.f t x (y,v)*C v) -
      divergence (fun z => ∫ v : Vec, (vm9 s.f t x (z,v)*G (z,v)) • velocity v) y := by
  have hfp := contDiff_particle_velocity_profile ht.le y hf
  have hfcp := compactSupport_particle_velocity_profile ht.le y hc
  have hGp : ContDiff ℝ 1 (fun v => G (y,v)) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hG y ⟨hxy,ht⟩ v).comp (f:=fun w : Vec => (y,w)) v
      (contDiffAt_const.prodMk contDiffAt_id)
  have hcv : Integrable (fun v : Vec => vm9 s.f t x (y,v)*C v) :=
    (hfp.continuous.mul hC).integrable_of_hasCompactSupport hfcp.mul_right
  obtain ⟨hsi,hse⟩ := classical_retarded_flux_calculus hf hc hxy ht hG
  have hvg : ContDiff ℝ 1 (fun w => (vm9 s.f t x (y,w)*G (y,w)) •
      (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) :=
    (hfp.mul hGp).smul (contDiff_lorentz _ _)
  have hvcp : HasCompactSupport (fun w => (vm9 s.f t x (y,w)*G (y,w)) •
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
  simpa only [sourceWave,volterra,vm50,waveK,sphereSum,radiusWaveKernel,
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
    vm24 ρ j i p =
      -sourceWave (dirD ρ (0,basis i)) p -
        (waveK (fun y => j (0,y) i) p + sourceWave (dirD (fun z => j z i) (1,0)) p) := by
  unfold vm24
  rw [dirD_sourceWave hρ,dirD_sourceWave (vm4 hj i)]
  simp

lemma magneticPotentialComponent_source {j : Field} (hj : ContDiff ℝ ∞ j)
    (i : Fin 3) (p : ℝ × Vec) :
    vm25 j i p =
      sourceWave (dirD (fun z => j z (curlB i)) (0,basis (curlA i))) p -
      sourceWave (dirD (fun z => j z (curlA i)) (0,basis (curlB i))) p := by
  unfold vm25
  rw [dirD_sourceWave (vm4 hj _),dirD_sourceWave (vm4 hj _)]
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
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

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

lemma vm13 {g : Vec → ℝ} (hg : Continuous g)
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
  have hi₁ := integrableOn_ball_div_norm_pow ((vm11 hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂ := vm13 ((vm11 hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃ := vm13 (hρ.continuous.comp harg) 2 (by norm_num) t i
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
  have hi₁ := integrableOn_ball_div_norm_pow ((vm11 hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂ := vm13 ((vm11 hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃ := vm13 (hρ.continuous.comp harg) 2 (by norm_num) t i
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
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

lemma sourceWave_spatial_ibp {ρ : ℝ × Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    sourceWave (dirD ρ (0,basis i)) (t,x) = (4*Real.pi)⁻¹ *
      ((∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n : Sphere, t*n.1 i*ρ (0,x+t • n.1) ∂sphereMeasure) := by
  rw [sourceWave_ball (vm11 hρ _).continuous ht.le x,conePotential_spatial_ibp hρ ht]

lemma electricPotentialComponent_ball {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    vm24 ρ j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
          dirD (fun p => j p i) (1,0) (t-‖z‖,x+z)/‖z‖) -
      (4*Real.pi)⁻¹ * (∫ n : Sphere, t*n.1 i*ρ (0,x+t • n.1) ∂sphereMeasure) -
      waveK (fun y => j (0,y) i) (t,x) := by
  rw [electricPotentialComponent_source hρ hj,sourceWave_spatial_ibp hρ ht,
    sourceWave_ball (vm11 (vm4 hj i) _).continuous ht.le x]
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have h₁ : IntegrableOn (fun z : Vec => z i/‖z‖^3*ρ (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    vm13 (hρ.continuous.comp harg) 2 (by norm_num) t i
  have h₂ : IntegrableOn (fun z : Vec => z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    vm13 ((vm11 hρ _).continuous.comp harg) 1 (by norm_num) t i
  have h₃ := integrable_conePotential (vm11 (vm4 hj i) (1,0)).continuous ht.le x
  have hneg : IntegrableOn (fun z : Vec => -(z i/‖z‖^3*ρ (t-‖z‖,x+z))) (ball (0:Vec) t) := h₁.neg
  rw [integral_add h₂ h₁,integral_sub (Integrable.sub' hneg h₂) h₃,
    integral_sub hneg h₂,integral_neg]
  ring

lemma magneticPotentialComponent_ball {j : Field} (hj : ContDiff ℝ ∞ j)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    vm25 j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        z (curlA i)/‖z‖^2*dirD (fun p => j p (curlB i)) (1,0) (t-‖z‖,x+z) +
        z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
        (z (curlB i)/‖z‖^2*dirD (fun p => j p (curlA i)) (1,0) (t-‖z‖,x+z) +
        z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))) +
      (4*Real.pi)⁻¹ * (∫ n : Sphere,
        t*n.1 (curlA i)*j (0,x+t • n.1) (curlB i) -
        t*n.1 (curlB i)*j (0,x+t • n.1) (curlA i) ∂sphereMeasure) := by
  rw [magneticPotentialComponent_source hj,
    sourceWave_spatial_ibp (vm4 hj _) ht,
    sourceWave_spatial_ibp (vm4 hj _) ht]
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have hi (a b : Fin 3) : IntegrableOn (fun z : Vec =>
      z a/‖z‖^2*dirD (fun p => j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (vm13
      ((vm11 (vm4 hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (vm13
        ((vm4 hj b).continuous.comp harg) 2 (by norm_num) t a)
  have hb (a b : Fin 3) : Integrable (fun n : Sphere => t*n.1 a*j (0,x+t • n.1) b) sphereMeasure := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ a).comp continuous_subtype_val)).mul
        ((vm4 hj b).continuous.comp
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
    hc.integrable_of_hasCompactSupport (vm27 hK (hz p hp))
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
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun y => ∫ v : Vec,
      (vm9 s.f t x (y,v)*retardedG x (y,v) i) • velocity v)
      (vm17 t x) := by
  obtain ⟨K,hK,hF,hz⟩ := retarded_local_data hf hc ht x
  have hG : ContDiffOn ℝ 1 (fun z => retardedG x z i) (vm17 t x ×ˢ univ) := by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retardedG hz.1.1)).contDiffWithinAt
  apply contDiffOn_integral_uniform_support (vm43 t x) hK
    ((hF.mul hG).smul (vm6.comp contDiff_snd).contDiffOn)
  intro y hy v hv
  change (vm9 s.f t x (y,v)*retardedG x (y,v) i) • velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]

lemma divergence_add_right {F : Vec → Vec} (x z : Vec) :
    divergence (fun y => F (x+y)) z=divergence F (x+z) := by
  unfold divergence vm1
  congr 1
  funext i
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i)) (fderiv_comp_add_left (f:=fun y => F y i) (x:=z) x)

lemma vm40 (x z : Vec) : coneRadius x (x+z)=‖z‖ := by
  unfold coneRadius
  rw [show x-(x+z) = -z by abel,norm_neg]

lemma retarded_flux_norm_bound {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, 0<‖z‖ → ‖z‖≤R →
      ‖∫ v : Vec, (vm9 s.f t x (x+z,v)*retardedG x (x+z,v) i) • velocity v‖≤C/‖z‖ := by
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
    (vm6 (k:=1)).continuous.comp continuous_snd
  have hd : Continuous (fun p : (Vec × Vec) × Vec => 1-dot p.1.2 (velocity p.2)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp (continuous_fst.snd.prodMk hu))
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
  let n := vm0 x (x+z)
  have hn : ‖n‖=1 := vm22 hxy
  have hp : (z,n) ∈ P := ⟨by simpa only [mem_closedBall_zero_iff] using hzR,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
  have he : (∫ v : Vec, (vm9 s.f t x (x+z,v)*retardedG x (x+z,v) i) • velocity v) =
      ‖z‖⁻¹ • ∫ v : Vec, F ((z,n),v) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [vm9,retardedG,eulerianG,vm40,PiLp.smul_apply,smul_eq_mul,
      mul_inv_rev,PiLp.sub_apply,F,smul_smul]
    congr 1
    ring
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz0.le)]
  calc
    ‖z‖⁻¹*‖∫ v : Vec, F ((z,n),v)‖ ≤ ‖z‖⁻¹*C :=
      mul_le_mul_of_nonneg_left (hbound (z,n) hp) (inv_nonneg.mpr hz0.le)
    _ = C/‖z‖ := by ring

lemma retarded_flux_tip {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    Tendsto (fun ε : ℝ => ∫ n : Sphere, ε^2*dot n.1
      (∫ v : Vec, (vm9 s.f t x (x+ε • n.1,v)*
        retardedG x (x+ε • n.1,v) i) • velocity v) ∂sphereMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hbound⟩ := retarded_flux_norm_bound hf hc (show 0≤t/2 by linarith)
    (show t/2<t by linarith) x i
  apply spherical_flux_tendsto_zero (C:=C) (R:=t/2)
    (F:=fun z => ∫ v : Vec, (vm9 s.f t x (x+z,v)*retardedG x (x+z,v) i) • velocity v)
    (show 0<t/2 by linarith)
  intro z hz hzR
  exact hbound z hz hzR.le
end RVM

end

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

def vm41 (r : ℝ) (n u b : Vec) : Vec :=
  ((1-dot u u)/(1-dot n u)^3) • (n-u) +
    (r/(1-dot n u)^3) • ((dot n b) • (n-u)-(1-dot n u) • b)

lemma normalisedElectricKernel_eq {r : ℝ} (hr : r≠0) (n u b : Vec) :
    vm41 r n u b=r^2 • vm5 r n u b := by
  ext i
  simp only [vm41,vm5,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp

lemma continuousOn_normalisedElectricKernel {H : Type*} [TopologicalSpace H]
    {r : H → ℝ} {n u b : H → Vec} {S : Set H}
    (hr : ContinuousOn r S) (hn : ContinuousOn n S) (hu : ContinuousOn u S)
    (hb : ContinuousOn b S) (hd : ∀ z ∈ S, 1-dot (n z) (u z)≠0) :
    ContinuousOn (fun z => vm41 (r z) (n z) (u z) (b z)) S := by
  have hdot (f g : H → Vec) (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
      ContinuousOn (fun z => dot (f z) (g z)) S :=
    (vm23 (k:=1)).continuous.comp_continuousOn (hf.prodMk hg)
  have hD : ContinuousOn (fun z => 1-dot (n z) (u z)) S :=
    continuousOn_const.sub (hdot n u hn hu)
  have hp : ∀ z ∈ S, (1-dot (n z) (u z))^3≠0 := fun z hz => pow_ne_zero 3 (hd z hz)
  exact (((continuousOn_const.sub (hdot u u hu hu)).div (hD.pow 3) hp).smul (hn.sub hu)).add
    ((hr.div (hD.pow 3) hp).smul (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))

def vm7 (s : Solution) (t : ℝ) (x y : Vec) : Vec :=
  ∫ v : Vec, (s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))) •
    vm5 (coneRadius x y) (vm0 x y) (velocity v)
      (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))

def vm10 (s : Solution) (t : ℝ) (x : Vec) (i : Fin 3) (y : Vec) : Vec :=
  ∫ v : Vec, (vm9 s.f t x (y,v)*retardedG x (y,v) i) • velocity v

lemma field_contDiffAt_positive {k : ℕ∞ω} {F : Field}
    (hF : ContDiffOn ℝ k F vm35) {t : ℝ} (ht : 0<t) (x : Vec) :
    ContDiffAt ℝ k F (t,x) := by
  have hn : vm35 ∈ 𝓝 (t,x) :=
    mem_of_superset ((isOpen_lt continuous_const
      (continuous_fst : Continuous (Prod.fst : ℝ × Vec → ℝ))).mem_nhds ht)
      (fun p hp => show 0≤p.1 from hp.le)
  exact (hF _ ht.le).contDiffAt hn

lemma contDiffAt_physicalElectricKernel {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ∞ω} {r : H → ℝ} {n u b : H → Vec} {z : H}
    (hr : ContDiffAt ℝ k r z) (hn : ContDiffAt ℝ k n z) (hu : ContDiffAt ℝ k u z)
    (hb : ContDiffAt ℝ k b z) (hr0 : r z≠0) (hd0 : 1-dot (n z) (u z)≠0) :
    ContDiffAt ℝ k (fun p => vm5 (r p) (n p) (u p) (b p)) z := by
  have hdot (f g : H → Vec) (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
      ContDiffAt ℝ k (fun p => dot (f p) (g p)) z :=
    vm23.contDiffAt.comp z (hf.prodMk hg)
  have hD : ContDiffAt ℝ k (fun p => 1-dot (n p) (u p)) z :=
    contDiffAt_const.sub (hdot n u hn hu)
  exact (((contDiffAt_const.sub (hdot u u hu hu)).div ((hr.pow 2).mul (hD.pow 3))
      (mul_ne_zero (pow_ne_zero 2 hr0) (pow_ne_zero 3 hd0))).smul (hn.sub hu)).add
    (((hr.mul (hD.pow 3)).inv (mul_ne_zero hr0 (pow_ne_zero 3 hd0))).smul
      (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))

lemma contDiffAt_retardedElectricIntegrand {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContDiffOn ℝ 1 s.E vm35) (hB : ContDiffOn ℝ 1 s.B vm35)
    {t : ℝ} {x y v : Vec} (hxy : x≠y) (ht : 0<t-coneRadius x y) :
    ContDiffAt ℝ 1 (fun z : Phase =>
      (s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (vm0 x z.1) (velocity z.2))) •
        vm5 (coneRadius x z.1) (vm0 x z.1) (velocity z.2)
          (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+
            cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))))) (y,v) := by
  have hr : ContDiffAt ℝ 1 (fun z : Phase => coneRadius x z.1) (y,v) :=
    (contDiffAt_coneRadius (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn : ContDiffAt ℝ 1 (fun z : Phase => vm0 x z.1) (y,v) :=
    (contDiffAt_coneDirection (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu : ContDiffAt ℝ 1 (fun z : Phase => velocity z.2) (y,v) :=
    vm6.contDiffAt.comp (y,v) contDiffAt_snd
  have harg : ContDiffAt ℝ 1 (fun z : Phase => (t-coneRadius x z.1,z.1)) (y,v) :=
    (contDiffAt_const.sub hr).prodMk contDiffAt_fst
  have he := (field_contDiffAt_positive hE ht y).comp (y,v) harg
  have hm := (field_contDiffAt_positive hB ht y).comp (y,v) harg
  have hcross : ContDiffAt ℝ 1 (fun z : Phase =>
      cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))) (y,v) :=
    contDiff_cross.contDiffAt.comp (y,v) (hu.prodMk hm)
  have hdf : ContDiff ℝ 1 (fderiv ℝ velocity) :=
    (vm6 (k:=2)).fderiv_right (by norm_num)
  have hb : ContDiffAt ℝ 1 (fun z : Phase => fderiv ℝ velocity z.2
      (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))) (y,v) :=
    (hdf.contDiffAt.comp (y,v) contDiffAt_snd).clm_apply (he.add hcross)
  have hd0 : 1-dot (vm0 x y) (velocity v)≠0 :=
    (cone_denom_pos v _ (vm22 hxy)).ne'
  have hk := contDiffAt_physicalElectricKernel hr hn hu hb
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) hd0
  exact ((contDiffAt_retardedDensity (particle_contDiffAt_positive hf ht y v) hxy).mul
    (contDiffAt_const.sub (vm23.contDiffAt.comp (y,v) (hn.prodMk hu)))).smul hk

lemma contDiffOn_retardedElectricDensity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContDiffOn ℝ 1 s.E vm35) (hB : ContDiffOn ℝ 1 s.B vm35)
    (hc : vm3 s) {t : ℝ} (ht : 0≤t) (x : Vec) :
    ContDiffOn ℝ 1 (vm7 s t x) (vm17 t x) := by
  obtain ⟨K,hK,_,hz⟩ := retarded_local_data hf hc ht x
  unfold vm7
  apply contDiffOn_integral_uniform_support (n:=1)
    (F:=fun z : Phase => (s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (vm0 x z.1) (velocity z.2))) •
      vm5 (coneRadius x z.1) (vm0 x z.1) (velocity z.2)
        (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))))
    (vm43 t x) hK
  · intro z hz
    exact (contDiffAt_retardedElectricIntegrand hf hE hB hz.1.1 hz.1.2).contDiffWithinAt
  · intro y hy v hv
    change (vm9 s.f t x (y,v)*_) • _=0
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

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

lemma vm28.time_moment_derivative {f : Particle} (hf : vm28 f)
    {w : Vec → ℝ} (hw : ContDiff ℝ 1 w) {t : ℝ} (ht : 0<t) (x : Vec) :
    dirD (fun p : ℝ × Vec => ∫ v : Vec, w v*f (p.1,p.2,v)) (1,0) (t,x) =
      ∫ v : Vec, w v*fderiv ℝ f (t,x,v) (1,0,0) := by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩ := hf.local_data ht x
  change fderiv ℝ (fun p => ∫ v : Vec, w v*particleBySpacetime f (p,v)) (t,x) (1,0)=_
  rw [fderiv_weighted_integral_uniform_support_apply hU hK hp hF hw hzero]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [fderiv_particleBySpacetime (particle_differentiableAt_positive (s:=⟨f,0,0⟩) hf.1 ht x v)]

lemma vm28.time_moment_integrable {f : Particle} (hf : vm28 f)
    {w : Vec → ℝ} (hw : Continuous w) {t : ℝ} (ht : 0<t) (x : Vec) :
    Integrable (fun v : Vec => w v*fderiv ℝ f (t,x,v) (1,0,0)) := by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩ := hf.local_data ht x
  have hi := integrable_param_fderiv_apply_weight hU hK hp hF hw hzero (((1:ℝ),(0:Vec)),(0:Vec))
  simpa only [fderiv_particleBySpacetime (particle_differentiableAt_positive (s:=⟨f,0,0⟩) hf.1 ht x _)] using hi

lemma vm28.scalar_moment_integrable {f : Particle} (hf : vm28 f)
    {w : Vec → ℝ} (hw : Continuous w) {t : ℝ} (ht : 0≤t) (x : Vec) :
    Integrable (fun v : Vec => w v*f (t,x,v)) := by
  simpa only [smul_eq_mul,mul_comm] using hf.moment_integrable hw ht x

lemma current_eq_integral_component {f : Particle} (hf : vm28 f)
    {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    current (fun z => f (t,z)) x i = ∫ v : Vec, velocity v i*f (t,x,v) := by
  have hi := hf.moment_integrable (vm6 (k:=1)).continuous ht x
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hi
  simpa only [current,PiLp.proj_apply,PiLp.smul_apply,smul_eq_mul,mul_comm] using he.symm

lemma dirD_rho {f : Particle} (hf : vm28 f) {t : ℝ} (ht : 0<t) (x : Vec) :
    dirD (fun p : ℝ × Vec => rho (fun z => f (p.1,z)) p.2) (1,0) (t,x) =
      ∫ v : Vec, fderiv ℝ f (t,x,v) (1,0,0) := by
  simpa only [one_mul,rho] using hf.time_moment_derivative (contDiff_const (c:=(1:ℝ))) ht x

lemma dirD_current_component {f : Particle} (hf : vm28 f)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    dirD (fun p : ℝ × Vec => current (fun z => f (p.1,z)) p.2 i) (1,0) (t,x) =
      ∫ v : Vec, velocity v i*fderiv ℝ f (t,x,v) (1,0,0) := by
  have he : (fun p : ℝ × Vec => current (fun z => f (p.1,z)) p.2 i) =ᶠ[𝓝 (t,x)]
      (fun p : ℝ × Vec => ∫ v : Vec, velocity v i*f (p.1,p.2,v)) := by
    filter_upwards [((isOpen_lt continuous_const (continuous_fst : Continuous (Prod.fst : ℝ × Vec → ℝ))).mem_nhds ht)] with p hp
    exact current_eq_integral_component hf hp.le p.2 i
  unfold dirD
  rw [he.fderiv_eq]
  exact hf.time_moment_derivative ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp vm6) ht x

def vm37 (ρ : ℝ × Vec → ℝ) (j : Field)
    (t : ℝ) (x : Vec) (i : Fin 3) (z : Vec) : ℝ :=
  -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
    dirD (fun p => j p i) (1,0) (t-‖z‖,x+z)/‖z‖

lemma integrableOn_electricMomentDensity {ρ : ℝ × Vec → ℝ} {j : Field}
    (hρ : ContDiff ℝ ∞ ρ) (hj : ContDiff ℝ ∞ j) {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    IntegrableOn (vm37 ρ j t x i) (ball (0:Vec) t) := by
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  exact ((vm13 (hρ.continuous.comp harg) 2 (by norm_num) t i).neg.sub
    (vm13 ((vm11 hρ _).continuous.comp harg) 1 (by norm_num) t i)).sub
    (integrable_conePotential (vm11 (vm4 hj i) (1,0)).continuous ht x)

lemma retardedElectricDensity_component {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    vm7 s t x y i =
    ∫ v : Vec, s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))*
      vm5 (coneRadius x y) (vm0 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y)))) i := by
  have hr : vm28 s.f := ⟨hf,hc⟩
  obtain ⟨hreg,hcomp⟩ := hr.slice ht y
  have hd : Continuous (fun v => 1-dot (vm0 x y) (velocity v)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp
      (continuous_const.prodMk (vm6 (k:=1)).continuous))
  have hk := vm29
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (vm22 hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hi : Integrable (fun v : Vec => (s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))) •
      vm5 (coneRadius x y) (vm0 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) :=
    ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hi
  simpa only [vm7,PiLp.proj_apply,PiLp.smul_apply,smul_eq_mul] using he.symm

lemma coneDirection_add (x z : Vec) : vm0 x (x+z)=-(‖z‖⁻¹ • z) := by
  unfold vm0
  rw [vm40,show x-(x+z) = -z by abel,smul_neg]

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace Pointwise NNReal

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
open MeasureTheory Set Filter Metric ODE
open scoped ContDiff Topology RealInnerProductSpace Pointwise NNReal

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

open MeasureTheory Set Filter Metric ODE
open scoped ContDiff Topology RealInnerProductSpace Pointwise NNReal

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

noncomputable section

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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
  unfold Matrix.trace divergence vm1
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
    exact (vm6.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
      (((hE z.1).comp z differentiableAt_fst).add
        ((contDiff_cross.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) _).comp z
          ((vm6.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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
    vm6.comp (contDiff_snd.comp contDiff_snd)
  exact hu.prodMk ((hE.comp hx).add (contDiff_cross.comp (hu.prodMk (hB.comp hx))))

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

section WithinFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def vm26 (f : ℝ × E → E) (z : ℝ × E) : E →L[ℝ] E :=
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
    ContDiffOn ℝ 1 (vm26 f) (Icc 0 T ×ˢ (univ : Set E)) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hh := (hf.fderivWithin hu (m := 1) (by norm_num)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  apply hh.congr
  intro z hz
  exact (hasFDerivAt_time_slice (hf.of_le (by norm_num)) hz.1 z.2).fderiv

def withinVariationalField (f : ℝ × E → E) (χ : (E →L[ℝ] E) → ℝ)
    (z : ℝ × (E × (E →L[ℝ] E))) : E × (E →L[ℝ] E) :=
  (f (z.1,z.2.1),χ z.2.2 • (vm26 f (z.1,z.2.1)).comp z.2.2)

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

lemma vm33 {F : Type*} [PseudoMetricSpace F]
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
    (hd : ∀ t ∈ Icc 0 T, ∀ x, ‖vm26 f (t,x)‖ ≤ K)
    (χ : ContDiffBump (0 : E →L[ℝ] E)) {t : ℝ} (ht : t ∈ Icc 0 T) (z : E × (E →L[ℝ] E)) :
    ‖withinVariationalField f χ (t,z)‖ ≤ max L (K*χ.rOut) := by
  change max ‖f (t,z.1)‖ ‖χ z.2 • (vm26 f (t,z.1)).comp z.2‖ ≤ _
  refine max_le ((hb t ht _).trans (le_max_left _ _)) ?_
  by_cases hz : χ z.2 = 0
  · simp only [hz,zero_smul,norm_zero]
    exact hL.trans (le_max_left _ _)
  have hnorm : ‖z.2‖ ≤ χ.rOut := by
    have hh : z.2 ∈ Metric.ball 0 χ.rOut := by rwa [← χ.support_eq]
    exact (show ‖z.2‖ < χ.rOut by simpa only [Metric.mem_ball,dist_zero_right] using hh).le
  calc
    _ = χ z.2 * ‖(vm26 f (t,z.1)).comp z.2‖ := by rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖(vm26 f (t,z.1)).comp z.2‖ := mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖vm26 f (t,z.1)‖ * ‖z.2‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K*χ.rOut := mul_le_mul (hd t ht _) hnorm (norm_nonneg _) hK
    _ ≤ _ := le_max_right _ _
lemma exists_within_variational_flow {f : ℝ × E → E} {T L K : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E)))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L)
    (hd : ∀ t ∈ Icc 0 T, ∀ x, ‖vm26 f (t,x)‖ ≤ K) (x₀ : E) :
    ∃ α : E → ℝ → E, ∃ A : E → ℝ → (E →L[ℝ] E), ∃ L' : ℝ≥0,
      (∀ x ∈ closedBall x₀ (1/2 : ℝ), α x 0 = x ∧ A x 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (A x)
          ((vm26 f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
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
      HasDerivWithinAt (A x) (χ (A x t) • (vm26 f (t,α x t)).comp (A x t)) (Icc 0 T) t :=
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
          _ ≤ ‖(vm26 f (t,α x t)).comp (A x t)‖ := mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          _ ≤ ‖vm26 f (t,α x t)‖ * ‖A x t‖ := ContinuousLinearMap.opNorm_comp_le _ _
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
        ((vm26 f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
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
      LipschitzOnWith LD (vm26 f ∘ (fun x => (s,x))) (closedBall x₀ R) := by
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
      HasDerivWithinAt (A x) ((vm26 f (s,α x s)).comp (A x s)) (Ici s) s :=
    (hxs.2.2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hb := variational_remainder_bound (f := fun t x => f (t,x))
    (D := fun s => vm26 f (s,α x s))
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
          ((vm26 f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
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
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) : ‖vm26 g (t,x)‖ ≤ max 0 K := by
    by_cases hx : x ∈ closedBall x₀ χ.rOut
    · exact (hK ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)
    have he : (fun y => g (t,y)) =ᶠ[𝓝 x] 0 := by
      have hn : x ∉ tsupport (χ : E → ℝ) := by rwa [χ.tsupport_eq]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change χ y • f (t,y) = 0
      simp only [hy,Pi.zero_apply,zero_smul]
    have hzero : vm26 g (t,x) = 0 := by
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
    have he : vm26 g (t,α x t) = vm26 f (t,α x t) :=
      (hlocal hx ht).fderiv_eq
    simpa only [he] using hh.2.2.2.1 t ht

lemma exists_bounded_within_volume_flow_joint {f : ℝ × E → E} {T L : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L)
    (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ : Set E)))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖f (t,x)‖ ≤ L)
    (hdiv : ∀ t ∈ Icc 0 T, ∀ x, LinearMap.trace ℝ E (vm26 f (t,x)).toLinearMap = 0)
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
  have hαc := vm33 (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.1) (fun t ht => (hLip t ht).1)
  have hAc := vm33 (fun x hx =>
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
    vm6.comp (contDiff_snd.comp contDiff_snd)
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
  · exact (vm31 z.2).le.trans (le_max_left _ _)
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
          (mul_le_of_le_one_left (norm_nonneg (B (t,z.1))) (vm31 z.2).le)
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
    LinearMap.trace ℝ Phase (vm26 (cutLorentz E B χ) (t,z)).toLinearMap = 0 := by
  rw [vm26,cutLorentz_eq_lorentzPhase]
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
    exact_mod_cast (vm31 (α z t).2).le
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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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
    vm6.comp (contDiff_snd.comp contDiff_snd)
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
      (fun t _ => by exact_mod_cast (vm31 (α t).2).le)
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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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

open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal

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
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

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

def vm15 (s : Solution) (t : ℝ) (x y : Vec) : Vec :=
  cross (vm0 x y) (vm7 s t x y)

def vm8 (s : Solution) (t : ℝ) (x : Vec) (i : Fin 3) (y : Vec) : Vec :=
  ∫ v : Vec, (vm9 s.f t x (y,v)*retardedH x (y,v) i) • velocity v

lemma integrable_retardedElectricDensity_integrand {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) :
    Integrable (fun v : Vec =>
      (s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))) •
        vm5 (coneRadius x y) (vm0 x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) := by
  obtain ⟨hreg,hcomp⟩ := (show vm28 s.f from ⟨hf,hc⟩).slice ht y
  have hd : Continuous (fun v => 1-dot (vm0 x y) (velocity v)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp
      (continuous_const.prodMk (vm6 (k:=1)).continuous))
  have hk := vm29
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (vm22 hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  exact ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)

lemma retardedMagneticDensity_component {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    vm15 s t x y i =
    ∫ v : Vec, s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))*
      cross (vm0 x y) (vm5 (coneRadius x y) (vm0 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) i := by
  have hi := integrable_retardedElectricDensity_integrand hf hc hxy ht
  have hcross := (crossCLM (vm0 x y)).integrable_comp hi
  unfold vm15 vm7
  rw [← integral_cross_left hi]
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hcross
  simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smul_eq_mul] using he.symm

lemma integrable_retarded_flux_integrand {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    Integrable (fun v : Vec => (vm9 s.f t x (y,v)*retardedG x (y,v) i) • velocity v) := by
  obtain ⟨hreg,hcomp⟩ := (show vm28 s.f from ⟨hf,hc⟩).slice ht y
  have hG : Continuous (fun v : Vec => retardedG x (y,v) i) :=
    (PiLp.continuous_apply 2 _ i).comp (contDiff_retardedG_velocity (k:=1) hxy).continuous
  exact ((hreg.continuous.mul hG).smul (vm6 (k:=1)).continuous).integrable_of_hasCompactSupport
    (hcomp.mul_right.smul_right)

lemma retardedMagneticFlux_components {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {x y : Vec} {t : ℝ} (hxy : x≠y) (ht : 0≤t-coneRadius x y) (i : Fin 3) :
    vm8 s t x i y =
      vm0 x y (curlA i) • vm10 s t x (curlB i) y -
      vm0 x y (curlB i) • vm10 s t x (curlA i) y := by
  have hA : Integrable (fun v : Vec => vm0 x y (curlA i) •
      ((vm9 s.f t x (y,v)*retardedG x (y,v) (curlB i)) • velocity v)) :=
    (integrable_retarded_flux_integrand hf hc hxy ht (curlB i)).fun_smul (vm0 x y (curlA i))
  have hB : Integrable (fun v : Vec => vm0 x y (curlB i) •
      ((vm9 s.f t x (y,v)*retardedG x (y,v) (curlA i)) • velocity v)) :=
    (integrable_retarded_flux_integrand hf hc hxy ht (curlA i)).fun_smul (vm0 x y (curlB i))
  unfold vm8 vm10
  rw [← integral_smul,← integral_smul,← integral_sub hA hB]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [retardedH,cross_apply_cyclic]
  simp only [smul_smul,← sub_smul]
  congr 1
  ring

lemma contDiffOn_retardedMagnetic_flux {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {t : ℝ} (ht : 0≤t) (x : Vec) (i : Fin 3) :
    ContDiffOn ℝ 1 (vm8 s t x i) (vm17 t x) := by
  obtain ⟨K,hK,hF,hz⟩ := retarded_local_data hf hc ht x
  have hG : ContDiffOn ℝ 1 (fun z => retardedH x z i) (vm17 t x ×ˢ univ) := by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retardedH hz.1.1)).contDiffWithinAt
  apply contDiffOn_integral_uniform_support (vm43 t x) hK
    ((hF.mul hG).smul (vm6.comp contDiff_snd).contDiffOn)
  intro y hy v hv
  change (vm9 s.f t x (y,v)*retardedH x (y,v) i) • velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]

lemma retarded_magnetic_flux_norm_bound {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {t R : ℝ} (hR : 0≤R) (hRt : R<t) (x : Vec) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, 0<‖z‖ → ‖z‖≤R →
      ‖vm8 s t x i (x+z)‖≤C/‖z‖ := by
  obtain ⟨CA,hCA,hA⟩ := retarded_flux_norm_bound hf hc hR hRt x (curlA i)
  obtain ⟨CB,hCB,hB⟩ := retarded_flux_norm_bound hf hc hR hRt x (curlB i)
  refine ⟨CA+CB,add_nonneg hCA hCB,?_⟩
  intro z hz hzR
  have hxy : x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht : 0≤t-coneRadius x (x+z) := by rw [vm40]; linarith
  have hn (j : Fin 3) : ‖vm0 x (x+z) j‖≤1 :=
    (PiLp.norm_apply_le _ j).trans_eq (vm22 hxy)
  rw [retardedMagneticFlux_components hf hc hxy ht i]
  calc
    _ ≤ ‖vm0 x (x+z) (curlA i) • vm10 s t x (curlB i) (x+z)‖ +
        ‖vm0 x (x+z) (curlB i) • vm10 s t x (curlA i) (x+z)‖ := norm_sub_le _ _
    _ ≤ CB/‖z‖+CA/‖z‖ := by
      apply add_le_add
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans (hB z hz hzR)
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans (hA z hz hzR)
    _ = (CA+CB)/‖z‖ := by ring

lemma retarded_magnetic_flux_tip {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    Tendsto (fun ε : ℝ => ∫ n : Sphere, ε^2*dot n.1
      (vm8 s t x i (x+ε • n.1)) ∂sphereMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hbound⟩ := retarded_magnetic_flux_norm_bound hf hc (show 0≤t/2 by linarith)
    (show t/2<t by linarith) x i
  apply spherical_flux_tendsto_zero (C:=C) (R:=t/2)
    (F:=fun z => vm8 s t x i (x+z)) (show 0<t/2 by linarith)
  intro z hz hzR
  exact hbound z hz hzR.le
end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

lemma contDiffOn_retardedMagneticDensity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContDiffOn ℝ 1 s.E vm35) (hB : ContDiffOn ℝ 1 s.B vm35)
    (hc : vm3 s) {t : ℝ} (ht : 0≤t) (x : Vec) :
    ContDiffOn ℝ 1 (vm15 s t x) (vm17 t x) := by
  intro y hy
  have hn : ContDiffAt ℝ 1 (vm0 x) y := contDiffAt_coneDirection hy.1
  exact (contDiff_cross.contDiffAt.comp y (hn.prodMk
    ((contDiffOn_retardedElectricDensity hf hE hB hc ht x).contDiffAt
      ((vm43 t x).mem_nhds hy)))).contDiffWithinAt

def vm38 (j : Field) (t : ℝ) (x : Vec) (i : Fin 3) (z : Vec) : ℝ :=
  z (curlA i)/‖z‖^2*dirD (fun p => j p (curlB i)) (1,0) (t-‖z‖,x+z) +
    z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
    (z (curlB i)/‖z‖^2*dirD (fun p => j p (curlA i)) (1,0) (t-‖z‖,x+z) +
    z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))

lemma integrableOn_magneticMomentDensity {j : Field} (hj : ContDiff ℝ ∞ j)
    (t : ℝ) (x : Vec) (i : Fin 3) :
    IntegrableOn (vm38 j t x i) (ball (0:Vec) t) := by
  have harg : Continuous (fun z : Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add continuous_id)
  have hi (a b : Fin 3) : IntegrableOn (fun z : Vec =>
      z a/‖z‖^2*dirD (fun p => j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (vm13
      ((vm11 (vm4 hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (vm13
        ((vm4 hj b).continuous.comp harg) 2 (by norm_num) t a)
  exact (hi _ _).sub (hi _ _)

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

lemma retarded_weighted_integral_bound_le {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {s : Solution} (hf : ContDiffOn ℝ 1 s.f vm12)
    (hc : vm3 s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec)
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
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContinuousOn s.E vm35) (hB : ContinuousOn s.B vm35)
    (hc : vm3 s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : Vec, 0<‖z‖ → ‖z‖≤R →
      ‖∫ v : Vec, (s.f (t-coneRadius x (x+z),x+z,v)*
        (1-dot (vm0 x (x+z)) (velocity v))) •
        vm5 (coneRadius x (x+z)) (vm0 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x (x+z),x+z)+
            cross (velocity v) (s.B (t-coneRadius x (x+z),x+z))))‖≤C/‖z‖^2 := by
  let S : Set ((Vec × Vec) × Vec) := (closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ
  let u : (Vec × Vec) × Vec → Vec := fun p => velocity p.2
  let n : (Vec × Vec) × Vec → Vec := fun p => p.1.2
  let b : (Vec × Vec) × Vec → Vec := fun p => fderiv ℝ velocity p.2
    (s.E (t-‖p.1.1‖,x+p.1.1)+cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1)))
  have hu : Continuous u := (vm6 (k:=1)).continuous.comp continuous_snd
  have hn : Continuous n := continuous_fst.snd
  have harg : Continuous (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk (continuous_const.add continuous_fst.fst)
  have hmap : MapsTo (fun p : (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) S vm35 := by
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
    (((vm6 (k:=1)).continuous_fderiv (by simp)).comp continuous_snd).continuousOn.clm_apply (he.add hcross)
  have hD : Continuous (fun p : (Vec × Vec) × Vec => 1-dot (n p) (u p)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp (hn.prodMk hu))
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
  have hh := hbound z hzR (vm0 x (x+z)) (vm22 hxy)
  have heq : (∫ v : Vec, s.f (t-‖z‖,x+z,v) •
      ((1-dot (vm0 x (x+z)) (velocity v)) •
        vm41 ‖z‖ (vm0 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))) =
      ‖z‖^2 • ∫ v : Vec, (s.f (t-‖z‖,x+z,v)*(1-dot (vm0 x (x+z)) (velocity v))) •
        vm5 ‖z‖ (vm0 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [normalisedElectricKernel_eq hz0.ne']
    simp only [smul_smul]
    congr 1
    ring
  change ‖∫ v : Vec, s.f (t-‖z‖,x+z,v) •
      ((1-dot (vm0 x (x+z)) (velocity v)) •
        vm41 ‖z‖ (vm0 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))‖≤C at hh
  rw [heq,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  simp only [vm40]
  apply (le_div_iff₀ (sq_pos_of_pos hz0)).mpr
  simpa only [mul_comm] using hh

lemma integrableOn_retardedElectricDensity_le {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContDiffOn ℝ 1 s.E vm35) (hB : ContDiffOn ℝ 1 s.B vm35)
    (hc : vm3 s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec) :
    IntegrableOn (fun z => vm7 s t x (x+z)) (ball (0:Vec) R) := by
  have ht : 0≤t := le_trans hR hRt
  have hcont := (contDiffOn_retardedElectricDensity hf hE hB hc ht x).continuousOn
  have hm : MapsTo (fun z : Vec => x+z) (ball (0:Vec) R \ {0}) (vm17 t x) := by
    intro z hz
    have hn : ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero : z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [vm40]
      linarith
  have hcont' := hcont.comp (continuous_const.add continuous_id).continuousOn hm
  obtain ⟨C,_,hbound⟩ := retarded_electric_kernel_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply integrableOn_ball_of_punctured_bound (C:=C) (α:=2) (by norm_num) hcont'
  intro z hz hzR
  have hh := hbound z hz hzR.le
  change ‖vm7 s t x (x+z)‖≤C*‖z‖^(-(2:ℝ))
  rw [Real.rpow_neg (norm_nonneg z),Real.rpow_two]
  exact hh

lemma integrableOn_retardedMagneticDensity_le {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContDiffOn ℝ 1 s.E vm35) (hB : ContDiffOn ℝ 1 s.B vm35)
    (hc : vm3 s) {t R : ℝ} (hR : 0≤R) (hRt : R≤t) (x : Vec) :
    IntegrableOn (fun z => vm15 s t x (x+z)) (ball (0:Vec) R) := by
  have ht : 0≤t := le_trans hR hRt
  have hm : MapsTo (fun z : Vec => x+z) (ball (0:Vec) R \ {0}) (vm17 t x) := by
    intro z hz
    have hn : ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero : z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [vm40]
      linarith
  have hcont := (contDiffOn_retardedMagneticDensity hf hE hB hc ht x).continuousOn.comp
    (continuous_const.add continuous_id).continuousOn hm
  obtain ⟨C,_,hbound⟩ := retarded_electric_kernel_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply integrableOn_ball_of_punctured_bound (α:=2) (C:=C) (by norm_num) hcont
  intro z hz hzR
  have hxy : x≠x+z := (hm ⟨by simpa only [mem_ball_zero_iff] using hzR,by simpa only [mem_singleton_iff] using norm_pos_iff.mp hz⟩).1
  calc
    ‖vm15 s t x (x+z)‖ ≤ ‖vm0 x (x+z)‖*‖vm7 s t x (x+z)‖ := norm_cross_le _ _
    _ = ‖vm7 s t x (x+z)‖ := by rw [vm22 hxy,one_mul]
    _ ≤ C/‖z‖^2 := hbound z hz hzR.le
    _ = C*‖z‖^(-(2:ℝ)) := by rw [Real.rpow_neg (norm_nonneg z),Real.rpow_two]; rfl

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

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
  rw [freeWave,← vm16 ((contDiff_waveK hg).differentiable (by simp))]
  have hd := ((hasDerivAt_id r).mul (sphereSum_radial_deriv (hg.of_le (by simp)) x r)).const_mul ((4*Real.pi)⁻¹)
  change HasDerivAt (fun t => waveK g (t,x)) _ r at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,waveK,sphereSum]

lemma coneBoundary_radius {T a : ℝ} (hT : 0<T) (ha : a ∈ Icc 0 (T/2)) {n : Vec}
    (hn : n ∈ sphere (0:Vec) 1) (x : Vec) : coneRadius x (x+(T-a) • n)=T-a := by
  rw [vm40,norm_smul,Real.norm_of_nonneg (by linarith [ha.2]),
    show ‖n‖=1 by simpa only [mem_sphere,dist_zero_right] using hn,mul_one]

lemma coneBoundary_ne {T a : ℝ} (hT : 0<T) (ha : a ∈ Icc 0 (T/2)) {n : Vec}
    (hn : n ∈ sphere (0:Vec) 1) (x : Vec) : x≠x+(T-a) • n := by
  intro he
  have hh := coneBoundary_radius hT ha hn x
  rw [← he,coneRadius,sub_self,norm_zero] at hh
  linarith [ha.2]

lemma continuousOn_weighted_cone_boundary {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {s : Solution} (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {T : ℝ} (hT : 0<T) (x : Vec) {w : Phase → W}
    (hw : ∀ z : Phase, x≠z.1 → ContinuousAt w z) :
    ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, s.f (p.1,x+(T-p.1) • p.2,v) •
      w (x+(T-p.1) • p.2,v)) (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  obtain ⟨K,hK,hz⟩ := hc T hT.le
  let S : Set (ℝ × Vec) := Icc 0 (T/2) ×ˢ sphere (0:Vec) 1
  have harg : Continuous (fun p : (ℝ × Vec) × Vec => (p.1.1,x+(T-p.1.1) • p.1.2,p.2)) :=
    continuous_fst.fst.prodMk ((continuous_const.add
      ((continuous_const.sub continuous_fst.fst).smul continuous_fst.snd)).prodMk continuous_snd)
  have hcf := hf.continuousOn.comp harg.continuousOn (show MapsTo _ (S ×ˢ univ) vm12 from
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
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {T : ℝ} (hT : 0<T) (x : Vec) (i : Fin 3) :
    ContinuousOn (fun p : ℝ × Vec => vm10 s T x i (x+(T-p.1) • p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  have hw (z : Phase) (hz : x≠z.1) : ContinuousAt (fun z : Phase => retardedG x z i • velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retardedG (k:=1) hz).continuousAt).smul
      ((vm6 (k:=1)).continuous.comp continuous_snd).continuousAt
  apply (continuousOn_weighted_cone_boundary hf hc hT x hw).congr
  intro p hp
  unfold vm10 vm9
  dsimp only
  rw [coneBoundary_radius hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]

lemma continuousOn_magnetic_flux_boundary {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    {T : ℝ} (hT : 0<T) (x : Vec) (i : Fin 3) :
    ContinuousOn (fun p : ℝ × Vec => vm8 s T x i (x+(T-p.1) • p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  have hw (z : Phase) (hz : x≠z.1) : ContinuousAt (fun z : Phase => retardedH x z i • velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retardedH (k:=1) hz).continuousAt).smul
      ((vm6 (k:=1)).continuous.comp continuous_snd).continuousAt
  apply (continuousOn_weighted_cone_boundary hf hc hT x hw).congr
  intro p hp
  unfold vm8 vm9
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
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace RVM

def spaceDiv (F : Field) (p : ℝ × Vec) : ℝ :=
  ∑ i : Fin 3, dirD F (0, basis i) p i

lemma spaceDiv_slice {F : Field} (hF : Differentiable ℝ F) (t : ℝ) (x : Vec) :
    spaceDiv F (t,x) = divergence (fun y => F (t,y)) x := by
  unfold spaceDiv divergence
  apply Finset.sum_congr rfl
  intro i _
  have hc : Differentiable ℝ (fun p => F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).differentiable.comp hF
  rw [vm45 (hc (t,x))]
  exact (dirD_component hF (t,x) (0,basis i) i).symm

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace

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
  exact_mod_cast (vm31 (F.flow z t).2).le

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
    · exact (vm31 _).le.trans (le_max_left _ _)
    · calc
        _ ≤ ‖E (t,(F.flow z t).1)‖+‖B (t,(F.flow z t).1)‖ := by
          exact (norm_add_le _ _).trans (add_le_add le_rfl
            ((norm_cross_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (vm31 _).le)))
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
    ContDiff ℝ ∞ (vm26 f) := by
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
    vm33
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
    vm33
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.1)
      (fun t ht => (hLip t ht).1)
  have hAc : ContinuousOn (fun w : ℝ × E => A w.2 w.1)
      (Icc 0 T ×ˢ closedBall (g z.2) (1/2 : ℝ)) :=
    vm33
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.2.1)
      (fun t ht => (hLip t ht).2)
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod (isCompact_closedBall (g z.2) (1/2 : ℝ))).bddAbove_image
    (hβc.prodMk hAc).norm
  let F : ℝ × (E × (E →L[ℝ] E)) → E × (E →L[ℝ] E) :=
    fun w => (f (w.1,w.2.1),(vm26 f (w.1,w.2.1)).comp w.2.2)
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

structure vm30 (E B : Field) where
  forward : Phase → ℝ → Phase
  backward : ℝ × Phase → Phase
  initial : ∀ z, forward z 0 = z
  ode : ∀ z t, HasDerivAt (forward z) (lorentzField E B (t,forward z t)) t
  smooth_forward : ContDiff ℝ ∞ (fun w : ℝ × Phase => forward w.2 w.1)
  smooth_backward : ContDiff ℝ ∞ backward
  left_inverse : ∀ t z, backward (t,forward z t) = z
  right_inverse : ∀ t z, forward (backward (t,z)) t = z

lemma exists_smoothLorentzFlow {E B : Field}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) : Nonempty (vm30 E B) := by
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

namespace vm30

variable {E B : Field} (F : vm30 E B)

end vm30

end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace RVM

namespace vm30

end vm30

def TransportFor (s : Solution) (E B : Field) : Prop := ∀ t (z : Phase),
  fderiv ℝ s.f (t,z) (1,lorentzField E B (t,z))=0

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

section
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

lemma tendsto_right_of_continuousOn_Icc {W : Type*} [TopologicalSpace W]
    {F : ℝ → W} {R : ℝ} (hR : 0<R) (hF : ContinuousOn F (Icc 0 R)) :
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

lemma transport_retarded_electric_integral_identity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    (hV : TransportFor s s.E s.B) {x y : Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (i : Fin 3) :
    (∫ v : Vec, ((coneRadius x y)^2)⁻¹*vm0 x y i*s.f (t-coneRadius x y,y,v) +
      (vm0 x y i-velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v : Vec, s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))*
        vm5 (coneRadius x y) (vm0 x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+
            cross (velocity v) (s.B (t-coneRadius x y,y)))) i) -
      divergence (fun z => ∫ v : Vec,
        (vm9 s.f t x (z,v)*retardedG x (z,v) i) • velocity v) y := by
  have hG : ∀ z ∈ vm17 t x, ∀ v,
      ContDiffAt ℝ 1 (fun z => retardedG x z i) (z,v) := by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retardedG hz.1)
  have hu : Continuous velocity := (vm6 (k:=1)).continuous
  have hd : Continuous (fun v => 1-dot (vm0 x y) (velocity v)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk := vm29
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (vm22 hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hki : Continuous (fun v => vm5 (coneRadius x y) (vm0 x y)
      (velocity v) (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+
        cross (velocity v) (s.B (t-coneRadius x y,y)))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp hk
  have hid := classical_retarded_integral_identity
    (L := fun v => ((coneRadius x y)^2)⁻¹*vm0 x y i*s.f (t-coneRadius x y,y,v) +
      (vm0 x y i-velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [vm9,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf' := particle_differentiableAt_positive hf ht y v
  have hv : fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,velocity v,s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y)))=0 := by
    exact hV (t-coneRadius x y) (y,v)
  simpa only [vm9,mul_assoc] using retarded_electric_density_identity hf' hxy hv i

lemma transport_retarded_magnetic_integral_identity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    (hV : TransportFor s s.E s.B) {x y : Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (i : Fin 3) :
    (∫ v : Vec, -((coneRadius x y)^2)⁻¹*cross (vm0 x y) (velocity v) i*s.f (t-coneRadius x y,y,v) -
      cross (vm0 x y) (velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v : Vec, s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))*
        cross (vm0 x y) (vm5 (coneRadius x y) (vm0 x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+
            cross (velocity v) (s.B (t-coneRadius x y,y))))) i) -
      divergence (fun z => ∫ v : Vec,
        (vm9 s.f t x (z,v)*retardedH x (z,v) i) • velocity v) y := by
  have hG : ∀ z ∈ vm17 t x, ∀ v,
      ContDiffAt ℝ 1 (fun z => retardedH x z i) (z,v) := by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retardedH hz.1)
  have hu : Continuous velocity := (vm6 (k:=1)).continuous
  have hd : Continuous (fun v => 1-dot (vm0 x y) (velocity v)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk := vm29
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (vm22 hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hkc : Continuous (fun v => cross (vm0 x y)
      (vm5 (coneRadius x y) (vm0 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+
          cross (velocity v) (s.B (t-coneRadius x y,y)))))) :=
    (contDiff_cross (k:=1)).continuous.comp (continuous_const.prodMk hk)
  have hki : Continuous (fun v => cross (vm0 x y)
      (vm5 (coneRadius x y) (vm0 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+
          cross (velocity v) (s.B (t-coneRadius x y,y))))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp hkc
  have hid := classical_retarded_integral_identity
    (L := fun v => -((coneRadius x y)^2)⁻¹*cross (vm0 x y) (velocity v) i*s.f (t-coneRadius x y,y,v) -
      cross (vm0 x y) (velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [vm9,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf' := particle_differentiableAt_positive hf ht y v
  have hv : fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,velocity v,s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y)))=0 := by
    exact hV (t-coneRadius x y) (y,v)
  simpa only [vm9,mul_assoc] using retarded_magnetic_density_identity hf' hxy hv i

lemma transport_retarded_electric_moment_identity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    (hV : TransportFor s s.E s.B) {x y : Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (i : Fin 3) :
    ((coneRadius x y)^2)⁻¹*vm0 x y i*rho (fun z => s.f (t-coneRadius x y,z)) y +
      (vm0 x y i/coneRadius x y)*
        dirD (fun p : ℝ × Vec => rho (fun z => s.f (p.1,z)) p.2) (1,0) (t-coneRadius x y,y) -
      (coneRadius x y)⁻¹*
        dirD (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 i) (1,0) (t-coneRadius x y,y) =
    (∫ v : Vec, s.f (t-coneRadius x y,y,v)*(1-dot (vm0 x y) (velocity v))*
      vm5 (coneRadius x y) (vm0 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y)))) i) -
    divergence (fun z => ∫ v : Vec,
      (vm9 s.f t x (z,v)*retardedG x (z,v) i) • velocity v) y := by
  have hr : vm28 s.f := ⟨hf,hc⟩
  have hvel : ContDiff ℝ 1 (fun v => velocity v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp vm6
  have hfI : Integrable (fun v : Vec => s.f (t-coneRadius x y,y,v)) := by
    simpa only [one_mul] using hr.scalar_moment_integrable (continuous_const (y:=(1:ℝ))) ht.le y
  have htI : Integrable (fun v : Vec => fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) := by
    simpa only [one_mul] using hr.time_moment_integrable (continuous_const (y:=(1:ℝ))) ht y
  have hjI := hr.time_moment_integrable hvel.continuous ht y
  have hsum : Integrable (fun v : Vec =>
      ((coneRadius x y)^2)⁻¹*vm0 x y i*s.f (t-coneRadius x y,y,v) +
      (vm0 x y i/coneRadius x y)*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) :=
    (hfI.const_mul _).add (htI.const_mul _)
  rw [dirD_rho hr ht y,dirD_current_component hr ht y i,rho]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hfI.const_mul _) (htI.const_mul _),
    ← integral_sub hsum (hjI.const_mul _)]
  convert transport_retarded_electric_integral_identity hf hc hV hxy ht i using 1
  congr 1
  funext v
  dsimp only
  ring

lemma transport_retarded_magnetic_moment_identity {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    (hV : TransportFor s s.E s.B) {x y : Vec} {t : ℝ}
    (hxy : x≠y) (ht : 0<t-coneRadius x y) (i : Fin 3) :
    -((coneRadius x y)^2)⁻¹*cross (vm0 x y) (current (fun z => s.f (t-coneRadius x y,z)) y) i -
      (coneRadius x y)⁻¹*(vm0 x y (curlA i)*
        dirD (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        vm0 x y (curlB i)*
        dirD (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y)) =
      vm15 s t x y i - divergence (vm8 s t x i) y := by
  have hr : vm28 s.f := ⟨hf,hc⟩
  have hcv : ContDiff ℝ 1 (fun v : Vec => cross (vm0 x y) (velocity v) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp
      (contDiff_cross.comp (contDiff_const.prodMk vm6))
  have hi := hr.moment_integrable (vm6 (k:=1)).continuous ht.le y
  have hcross : cross (vm0 x y) (current (fun z => s.f (t-coneRadius x y,z)) y) i =
      ∫ v : Vec, cross (vm0 x y) (velocity v) i*s.f (t-coneRadius x y,y,v) := by
    have hi' := (crossCLM (vm0 x y)).integrable_comp hi
    have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hi'
    unfold current
    rw [← integral_cross_left hi]
    simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smul_eq_mul,mul_comm] using he.symm
  have hdt : vm0 x y (curlA i)*
        dirD (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        vm0 x y (curlB i)*
        dirD (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y) =
      ∫ v : Vec, cross (vm0 x y) (velocity v) i*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0) := by
    have hInt (k : Fin 3) : Integrable (fun v : Vec => velocity v k*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) := hr.time_moment_integrable
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) k).continuous.comp (vm6 (k:=1)).continuous) ht y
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
  unfold vm8
  convert transport_retarded_magnetic_integral_identity hf hc hV hxy ht i using 1
  congr 1
  funext v
  dsimp only
  ring

lemma electricMomentDensity_transport {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    (hV : TransportFor s s.E s.B) {t : ℝ} (x : Vec) (i : Fin 3)
    {z : Vec} (hz : z≠0) (hzt : ‖z‖<t) :
    vm37 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z =
      vm7 s t x (x+z) i -
        divergence (vm10 s t x i) (x+z) := by
  have hxy : x≠x+z := by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht : 0<t-coneRadius x (x+z) := by rw [vm40]; linarith
  have he := transport_retarded_electric_moment_identity hf hc hV hxy ht i
  rw [← retardedElectricDensity_component hf hc hxy ht.le i] at he
  change _ = _ - divergence (vm10 s t x i) (x+z) at he
  rw [← he]
  simp only [vm37,vm40,coneDirection_add,PiLp.neg_apply,
    PiLp.smul_apply,smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring

lemma magneticMomentDensity_transport {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12) (hc : vm3 s)
    (hV : TransportFor s s.E s.B) {t : ℝ} (x : Vec) (i : Fin 3)
    {z : Vec} (hz : z≠0) (hzt : ‖z‖<t) :
    vm38 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z =
      vm15 s t x (x+z) i -
        divergence (vm8 s t x i) (x+z) := by
  have hxy : x≠x+z := by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht : 0<t-coneRadius x (x+z) := by rw [vm40]; linarith
  have he := transport_retarded_magnetic_moment_identity hf hc hV hxy ht i
  rw [← he]
  simp only [vm38,vm40,coneDirection_add,PiLp.neg_apply,
    PiLp.smul_apply,smul_eq_mul,cross_apply_cyclic]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring

lemma divergence_ball_singular_closed_outer {t : ℝ} (ht : 0<t) {F : Vec → Vec}
    (hF : ∀ z, 0<‖z‖ → ‖z‖<t → ContDiffAt ℝ 1 F z)
    (hi : IntegrableOn (divergence F) (ball (0:Vec) t))
    (hzero : Tendsto (fun ε : ℝ => ∫ n : Sphere,
      ε^2*dot n.1 (F (ε • n.1)) ∂sphereMeasure) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hb : ContinuousOn (fun p : ℝ × Vec => F ((t-p.1) • p.2))
      (Icc 0 (t/2) ×ˢ sphere (0:Vec) 1)) :
    (∫ z in ball (0:Vec) t, divergence F z) =
      ∫ n : Sphere, t^2*dot n.1 (F (t • n.1)) ∂sphereMeasure := by
  have hG : ContinuousOn (fun a : ℝ => ∫ n : Sphere,
      (t-a)^2*dot n.1 (F ((t-a) • n.1)) ∂sphereMeasure) (Icc 0 (t/2)) := by
    apply continuousOn_integral_sphere (F:=fun p : ℝ × Vec =>
      (t-p.1)^2*dot p.2 (F ((t-p.1) • p.2)))
    exact ((continuous_const.sub continuous_fst).pow 2).continuousOn.mul
      ((vm23 (k:=1)).continuous.comp_continuousOn
        (continuous_snd.continuousOn.prodMk hb))
  have hlim := tendsto_right_of_continuousOn_Icc (show 0<t/2 by linarith) hG
  simp only [sub_zero] at hlim
  have he : (fun a : ℝ => ∫ z in ball (0:Vec) (t-a), divergence F z) =ᶠ[𝓝[>] (0:ℝ)]
      (fun a => ∫ n : Sphere, (t-a)^2*dot n.1 (F ((t-a) • n.1)) ∂sphereMeasure) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha
    exact divergence_ball_singular (show 0<t-a by linarith [ha.2])
      (show t-a<t by linarith [ha.1]) hF (hi.mono_set (ball_subset_ball (by linarith [ha.1]))) hzero
  exact tendsto_nhds_unique (integral_ball_radius_tendsto ht hi) (hlim.congr' he.symm)

lemma integrated_electricMomentDensity_transport {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContDiffOn ℝ 1 s.E vm35) (hB : ContDiffOn ℝ 1 s.B vm35)
    (hc : vm3 s) (hV : TransportFor s s.E s.B)
    (hρ : ContDiff ℝ ∞ (fun p : ℝ × Vec => rho (fun q => s.f (p.1,q)) p.2))
    (hj : ContDiff ℝ ∞ (fun p : ℝ × Vec => current (fun q => s.f (p.1,q)) p.2))
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    (∫ z in ball (0:Vec) t, vm37 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) =
      (∫ z in ball (0:Vec) t, vm7 s t x (x+z) i) -
      ∫ n : Sphere, t^2*dot n.1 (vm10 s t x i (x+t • n.1)) ∂sphereMeasure := by
  have hM := integrableOn_electricMomentDensity hρ hj ht.le x i
  have hD := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp
    (integrableOn_retardedElectricDensity_le hf hE hB hc ht.le le_rfl x)
  change IntegrableOn (fun z : Vec => vm7 s t x (x+z) i) (ball (0:Vec) t) at hD
  let F : Vec → Vec := fun z => vm10 s t x i (x+z)
  have he : (fun z => divergence F z) =ᵐ[volume.restrict (ball (0:Vec) t)]
      (fun z => vm7 s t x (x+z) i - vm37 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    have hh := electricMomentDensity_transport hf hc hV x i hz0
      (by simpa only [mem_ball_zero_iff] using hz)
    dsimp only [F]
    rw [divergence_add_right]
    linarith
  have hF : ∀ z : Vec, 0<‖z‖ → ‖z‖<t → ContDiffAt ℝ 1 F z := by
    intro z hz hzt
    have hxy : x≠x+z := by
      intro h
      apply (norm_pos_iff.mp hz)
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    have hp : x+z ∈ vm17 t x := ⟨hxy,by rw [vm40]; linarith⟩
    exact ((contDiffOn_retarded_flux hf hc ht.le x i).contDiffAt
      ((vm43 t x).mem_nhds hp)).comp z
        (contDiffAt_const.add contDiffAt_id)
  have hi : IntegrableOn (divergence F) (ball (0:Vec) t) := (hD.sub hM).congr he.symm
  have hg := divergence_ball_singular_closed_outer ht hF hi
    (retarded_flux_tip hf hc ht x i)
    (continuousOn_electric_flux_boundary hf hc ht x i)
  have hh : (∫ z in ball (0:Vec) t, divergence F z) =
      (∫ z in ball (0:Vec) t, vm7 s t x (x+z) i) -
      (∫ z in ball (0:Vec) t, vm37 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    rw [integral_congr_ae he,integral_sub hD hM]
  change _ = ∫ n : Sphere, t^2*dot n.1 (vm10 s t x i (x+t • n.1)) ∂sphereMeasure at hg
  linarith

lemma integrated_magneticMomentDensity_transport {s : Solution}
    (hf : ContDiffOn ℝ 1 s.f vm12)
    (hE : ContDiffOn ℝ 1 s.E vm35) (hB : ContDiffOn ℝ 1 s.B vm35)
    (hc : vm3 s) (hV : TransportFor s s.E s.B)
    (hj : ContDiff ℝ ∞ (fun p : ℝ × Vec => current (fun q => s.f (p.1,q)) p.2))
    {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    (∫ z in ball (0:Vec) t, vm38 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) =
      (∫ z in ball (0:Vec) t, vm15 s t x (x+z) i) -
      ∫ n : Sphere, t^2*dot n.1 (vm8 s t x i (x+t • n.1)) ∂sphereMeasure := by
  have hM := integrableOn_magneticMomentDensity hj t x i
  have hD := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp
    (integrableOn_retardedMagneticDensity_le hf hE hB hc ht.le le_rfl x)
  change IntegrableOn (fun z : Vec => vm15 s t x (x+z) i) (ball (0:Vec) t) at hD
  let F : Vec → Vec := fun z => vm8 s t x i (x+z)
  have he : (fun z => divergence F z) =ᵐ[volume.restrict (ball (0:Vec) t)]
      (fun z => vm15 s t x (x+z) i - vm38 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    have hh := magneticMomentDensity_transport hf hc hV x i hz0
      (by simpa only [mem_ball_zero_iff] using hz)
    dsimp only [F]
    rw [divergence_add_right]
    linarith
  have hF : ∀ z : Vec, 0<‖z‖ → ‖z‖<t → ContDiffAt ℝ 1 F z := by
    intro z hz hzt
    have hxy : x≠x+z := by
      intro h
      apply (norm_pos_iff.mp hz)
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    have hp : x+z ∈ vm17 t x := ⟨hxy,by rw [vm40]; linarith⟩
    exact ((contDiffOn_retardedMagnetic_flux hf hc ht.le x i).contDiffAt
      ((vm43 t x).mem_nhds hp)).comp z
        (contDiffAt_const.add contDiffAt_id)
  have hi : IntegrableOn (divergence F) (ball (0:Vec) t) := (hD.sub hM).congr he.symm
  have hg := divergence_ball_singular_closed_outer ht hF hi
    (retarded_magnetic_flux_tip hf hc ht x i)
    (continuousOn_magnetic_flux_boundary hf hc ht x i)
  have hh : (∫ z in ball (0:Vec) t, divergence F z) =
      (∫ z in ball (0:Vec) t, vm15 s t x (x+z) i) -
      (∫ z in ball (0:Vec) t, vm38 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    rw [integral_congr_ae he,integral_sub hD hM]
  change _ = ∫ n : Sphere, t^2*dot n.1 (vm8 s t x i (x+t • n.1)) ∂sphereMeasure at hg
  linarith

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology NNReal RealInnerProductSpace Pointwise

namespace RVM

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

end

section

namespace OAI

noncomputable section

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

def vm14 (d : Datum) : Solution :=
  ⟨fun p => d.f₀ p.2,fun p => d.E₀ p.2,fun p => d.B₀ p.2⟩

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

lemma datum_velocity_support {f : Phase → ℝ} (hc : HasCompactSupport f) :
    ∃ K : Set Vec, IsCompact K ∧ ∀ y v, v∉K → f (y,v)=0 := by
  refine ⟨Prod.snd '' tsupport f,hc.image continuous_snd,?_⟩
  intro y v hv
  by_contra h
  exact hv ⟨(y,v),subset_tsupport _ h,rfl⟩

lemma datum_integrand_continuousOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Phase → ℝ} {H : Vec × Vec → W} (hf : Continuous f)
    (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)) :
    ContinuousOn (fun p : (Vec × Vec) × Vec => f (p.1.1,p.2) • H (p.1.2,p.2))
      ((univ ×ˢ sphere (0:Vec) 1) ×ˢ univ) := by
  exact (hf.comp (continuous_fst.fst.prodMk continuous_snd)).continuousOn.smul
    (hH.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
      (fun _ h => ⟨h.1.2,mem_univ _⟩))

lemma continuousOn_datum_velocity_integral {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : Phase → ℝ} {H : Vec × Vec → W} (hf : Continuous f) (hc : HasCompactSupport f)
    (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)) :
    ContinuousOn (fun p : Vec × Vec => ∫ v : Vec, f (p.1,v) • H (p.2,v))
      (univ ×ˢ sphere (0:Vec) 1) := by
  obtain ⟨K,hK,hz⟩ := datum_velocity_support hc
  apply continuousOn_integral_uniform_support hK (datum_integrand_continuousOn hf hH)
  intro p hp v hv
  rw [hz p.1 v hv,zero_smul]

def datumElectricFluxKernel (i : Fin 3) (p : Vec × Vec) : Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*(p.1 i-velocity p.2 i)) • velocity p.2

def datumMagneticFluxKernel (i : Fin 3) (p : Vec × Vec) : Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*cross p.1 (p.1-velocity p.2) i) • velocity p.2

lemma continuousOn_datumElectricFluxKernel (i : Fin 3) :
    ContinuousOn (datumElectricFluxKernel i) (sphere (0:Vec) 1 ×ˢ univ) := by
  have hu : Continuous (fun p : Vec × Vec => velocity p.2) :=
    (vm6 (k:=1)).continuous.comp continuous_snd
  have hd : Continuous (fun p : Vec × Vec => 1-dot p.1 (velocity p.2)) := continuous_const.sub ((vm23 (k:=1)).continuous.comp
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
    (vm6 (k:=1)).continuous.comp continuous_snd
  have hd : Continuous (fun p : Vec × Vec => 1-dot p.1 (velocity p.2)) := continuous_const.sub ((vm23 (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi : ContinuousOn (fun p : Vec × Vec => (1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ) := hd.continuousOn.inv₀ (by
    intro p hp
    exact (cone_denom_pos p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  have hc := (contDiff_cross (k:=1)).continuous.comp
    (continuous_fst.prodMk (continuous_fst.sub hu))
  exact (hdi.mul ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp hc).continuousOn).smul hu.continuousOn

lemma datumElectricFlux_eq (d : Datum) (t : ℝ) (x y : Vec) (i : Fin 3) :
    vm10 (vm14 d) t x i y =
      (coneRadius x y)⁻¹ • ∫ v : Vec, d.f₀ (y,v) • datumElectricFluxKernel i (vm0 x y,v) := by
  unfold vm10
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [vm9,vm14,retardedG,eulerianG,
    PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,datumElectricFluxKernel,mul_inv_rev,smul_smul]
  congr 1
  ring

lemma datumMagneticFlux_eq (d : Datum) (t : ℝ) (x y : Vec) (i : Fin 3) :
    vm8 (vm14 d) t x i y =
      (coneRadius x y)⁻¹ • ∫ v : Vec, d.f₀ (y,v) • datumMagneticFluxKernel i (vm0 x y,v) := by
  unfold vm8
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [vm9,vm14,retardedH,retardedG,eulerianG,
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

open MeasureTheory Set Filter Metric ODE
open scoped Topology Pointwise NNReal ContDiff RealInnerProductSpace ENNReal

namespace RVM

end RVM
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace RVM

lemma vm32 (v : Vec) (i : Fin 3) : |v i|≤‖v‖ := by
  exact (PiLp.norm_apply_le v i)

lemma norm_le_three_of_coordinate_bound {v : Vec} {C : ℝ} (hC : 0≤C)
    (h : ∀ i : Fin 3, |v i|≤C) : ‖v‖≤3*C := by
  have hsq (i : Fin 3) : (v i)^2≤C^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using h i)
  have hnorm := dot_self v
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hnorm
  change v 0*v 0+(v 1*v 1+v 2*v 2)=‖v‖^2 at hnorm
  nlinarith [hsq 0,hsq 1,hsq 2,norm_nonneg v]

lemma norm_initial_cone_flux {d : Datum} {C : ℝ} (i : Fin 3)
    (hb : ∀ t x y, x≠y → ‖vm10 (vm14 d) t x i y‖≤C/coneRadius x y)
    {t : ℝ} (ht : 0<t) (x : Vec) (n : Sphere) :
    |t^2*dot n.1 (vm10 (vm14 d) t x i (x+t • n.1))|≤C*t := by
  have hr : coneRadius x (x+t • n.1)=t := by
    simpa only [sub_zero] using coneBoundary_radius ht
      (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
  have hxy : x≠x+t • n.1 := by
    intro he
    have hh : coneRadius x (x+t • n.1)=0 := by rw [← he,coneRadius,sub_self,norm_zero]
    linarith
  have hnorm : ‖n.1‖=1 := by simpa only [mem_sphere,dist_zero_right] using n.2
  have hf := hb t x (x+t • n.1) hxy
  rw [hr] at hf
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  have ha : |dot (n.1 : Vec) (vm10 (vm14 d) t x i (x+t • n.1))| ≤
      ‖n.1‖*‖vm10 (vm14 d) t x i (x+t • n.1)‖ := by
    simpa only [dot_eq_inner] using
      abs_real_inner_le_norm (n.1 : Vec) (vm10 (vm14 d) t x i (x+t • n.1))
  calc
    _ ≤ t^2*(‖n.1‖*‖vm10 (vm14 d) t x i (x+t • n.1)‖) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg t)
    _ ≤ t^2*(C/t) := by rw [hnorm,one_mul]; gcongr
    _ = C*t := by field_simp

lemma norm_initial_magnetic_cone_flux {d : Datum} {C : ℝ} (i : Fin 3)
    (hb : ∀ t x y, x≠y → ‖vm8 (vm14 d) t x i y‖≤C/coneRadius x y)
    {t : ℝ} (ht : 0<t) (x : Vec) (n : Sphere) :
    |t^2*dot n.1 (vm8 (vm14 d) t x i (x+t • n.1))|≤C*t := by
  have hr : coneRadius x (x+t • n.1)=t := by
    simpa only [sub_zero] using coneBoundary_radius ht
      (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
  have hxy : x≠x+t • n.1 := by
    intro he
    have hh : coneRadius x (x+t • n.1)=0 := by rw [← he,coneRadius,sub_self,norm_zero]
    linarith
  have hnorm : ‖n.1‖=1 := by simpa only [mem_sphere,dist_zero_right] using n.2
  have hf := hb t x (x+t • n.1) hxy
  rw [hr] at hf
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  have ha : |dot (n.1 : Vec) (vm8 (vm14 d) t x i (x+t • n.1))| ≤
      ‖n.1‖*‖vm8 (vm14 d) t x i (x+t • n.1)‖ := by
    simpa only [dot_eq_inner] using
      abs_real_inner_le_norm (n.1 : Vec) (vm8 (vm14 d) t x i (x+t • n.1))
  calc
    _ ≤ t^2*(‖n.1‖*‖vm8 (vm14 d) t x i (x+t • n.1)‖) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg t)
    _ ≤ t^2*(C/t) := by rw [hnorm,one_mul]; gcongr
    _ = C*t := by field_simp

lemma norm_sphere_integral_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Sphere → W} {C : ℝ} (hb : ∀ n, ‖g n‖≤C) :
    ‖∫ n, g n ∂sphereMeasure‖≤C*(4*Real.pi) := by
  simpa only [sphere_area] using norm_integral_le_of_norm_le_const (μ:=sphereMeasure) (ae_of_all _ hb)

lemma vm51 {g : Sphere → ℝ} {C : ℝ} (hb : ∀ n, |g n|≤C) :
    |∫ n, g n ∂sphereMeasure|≤C*(4*Real.pi) := by
  simpa only [Real.norm_eq_abs] using norm_sphere_integral_le (g:=g) (C:=C) hb

lemma waveK_bound_of_bounded {g : Vec → ℝ} {C : ℝ} (hb : ∀ x, |g x|≤C)
    {t : ℝ} (ht : 0≤t) (x : Vec) : |waveK g (t,x)|≤t*C := by
  have hh := norm_sphere_integral_le (g:=fun n : Sphere => g (x+t • n.1))
    (fun n => hb (x+t • n.1))
  simp only [Real.norm_eq_abs] at hh
  dsimp only [waveK,sphereSum]
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹),abs_of_nonneg ht]
  calc
    _ ≤ (4*Real.pi)⁻¹*(t*(C*(4*Real.pi))) := by gcongr
    _ = t*C := by field_simp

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

lemma freeWave_bound_global {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    {C : ℝ} (hC : 0≤C) (hg0 : ∀ x, |g x|≤C)
    (hgd : ∀ x n : Vec, ‖n‖=1 → |fderiv ℝ g x n|≤C)
    (hh0 : ∀ x, |h x|≤C) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (x : Vec) :
    |freeWave g h (t,x)|≤3*C := by
  have h₁ := vm51 (fun n : Sphere => hg0 (x+t • n.1))
  have h₂ := vm51 (fun n : Sphere => hgd (x+t • n.1) n.1
    (mem_sphere_zero_iff_norm.mp n.2))
  have h₃ := vm51 (fun n : Sphere => hh0 (x+t • n.1))
  have hp : 0≤(4*Real.pi)⁻¹ := by positivity
  rw [freeWave_sphere hg]
  calc
    _ ≤ (4*Real.pi)⁻¹*(C*(4*Real.pi)+t*(C*(4*Real.pi)))+
        (4*Real.pi)⁻¹*(t*(C*(4*Real.pi))) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_of_nonneg hp]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ hp
        exact (abs_add_le _ _).trans (add_le_add h₁ (by
          rw [abs_mul,abs_of_nonneg ht.1]
          exact mul_le_mul_of_nonneg_left h₂ ht.1))
      · apply mul_le_mul_of_nonneg_left _ hp
        rw [abs_mul,abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left h₃ ht.1
    _ = C+2*t*C := by field_simp; ring
    _ ≤ 3*C := by nlinarith [ht.2]

lemma vm42 {F G : Sphere → ℝ} {C : ℝ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ n, |F n-G n|≤C) :
    |(∫ n, F n ∂sphereMeasure)-(∫ n, G n ∂sphereMeasure)|≤C*(4*Real.pi) := by
  rw [← integral_sub (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact vm51 h

lemma waveK_lipschitz {g : Vec → ℝ} (hg : Continuous g) {C : ℝ}
    (h : ∀ x y, |g y-g x|≤C*‖y-x‖) {t : ℝ} (ht : 0≤t) (x y : Vec) :
    |waveK g (t,y)-waveK g (t,x)|≤t*C*‖y-x‖ := by
  have hc (x : Vec) : Continuous (fun n : Sphere => g (x+t • n.1)) :=
    hg.comp (continuous_const.add ((continuous_const : Continuous (fun _ : Sphere => t)).smul continuous_subtype_val))
  have hh := vm42 (hc y) (hc x) (C:=C*‖y-x‖) (by
    intro n
    simpa only [add_sub_add_right_eq_sub] using h (x+t • n.1) (y+t • n.1))
  simp only [waveK,← mul_sub]
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹),abs_mul,abs_of_nonneg ht]
  calc
    _ ≤ (4*Real.pi)⁻¹*(t*(C*‖y-x‖*(4*Real.pi))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ht) (by positivity)
    _ = t*C*‖y-x‖ := by field_simp

lemma freeWave_lipschitz {g h : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (hh : Continuous h)
    {C : ℝ} (hC : 0≤C)
    (hg0 : ∀ x y, |g y-g x|≤C*‖y-x‖)
    (hgd : ∀ x y n : Vec, ‖n‖=1 → |fderiv ℝ g y n-fderiv ℝ g x n|≤C*‖y-x‖)
    (hh0 : ∀ x y, |h y-h x|≤C*‖y-x‖)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (x y : Vec) :
    |freeWave g h (t,y)-freeWave g h (t,x)|≤3*C*‖y-x‖ := by
  have hc (z : Vec) : Continuous (fun n : Sphere => g (z+t • n.1)) :=
    hg.continuous.comp (continuous_const.add ((continuous_const : Continuous (fun _ : Sphere => t)).smul continuous_subtype_val))
  have hd (z : Vec) : Continuous (fun n : Sphere => fderiv ℝ g (z+t • n.1) n.1) :=
    ((hg.continuous_fderiv (by simp)).comp
      (continuous_const.add ((continuous_const : Continuous (fun _ : Sphere => t)).smul continuous_subtype_val))).clm_apply continuous_subtype_val
  have hh' (z : Vec) : Continuous (fun n : Sphere => h (z+t • n.1)) :=
    hh.comp (continuous_const.add ((continuous_const : Continuous (fun _ : Sphere => t)).smul continuous_subtype_val))
  have A := vm42 (hc y) (hc x) (by intro n; simpa only [add_sub_add_right_eq_sub] using hg0 (x+t • n.1) (y+t • n.1))
  have B := vm42 (hd y) (hd x) (by intro n; simpa only [add_sub_add_right_eq_sub] using hgd (x+t • n.1) (y+t • n.1) n.1 (mem_sphere_zero_iff_norm.mp n.2))
  have D := vm42 (hh' y) (hh' x) (by intro n; simpa only [add_sub_add_right_eq_sub] using hh0 (x+t • n.1) (y+t • n.1))
  rw [freeWave_sphere hg,freeWave_sphere hg]
  have he : ∀ a b c d e f : ℝ, (4*Real.pi)⁻¹*(a+t*b)+(4*Real.pi)⁻¹*(t*c)-
      ((4*Real.pi)⁻¹*(d+t*e)+(4*Real.pi)⁻¹*(t*f))=
      (4*Real.pi)⁻¹*((a-d)+t*(b-e)+t*(c-f)) := by intros; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹)]
  calc
    _ ≤ (4*Real.pi)⁻¹*(C*‖y-x‖*(4*Real.pi)+t*(C*‖y-x‖*(4*Real.pi))+t*(C*‖y-x‖*(4*Real.pi))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (abs_add_le _ _).trans
        apply add_le_add A
        simpa only [abs_mul,abs_of_nonneg ht.1] using mul_le_mul_of_nonneg_left B ht.1
      · simpa only [abs_mul,abs_of_nonneg ht.1] using mul_le_mul_of_nonneg_left D ht.1
    _ = (1+2*t)*C*‖y-x‖ := by field_simp; ring
    _ ≤ 3*C*‖y-x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hC

lemma weighted_sphere_mean_lipschitz {g : Vec → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : 0≤C) (h : ∀ x y, |g y-g x|≤C*‖y-x‖)
    {w : Sphere → ℝ} (hw : Continuous w) (hwb : ∀ n, |w n|≤1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (x y : Vec) :
    |(4*Real.pi)⁻¹*(∫ n : Sphere, t*w n*g (y+t • n.1) ∂sphereMeasure)-
      (4*Real.pi)⁻¹*(∫ n : Sphere, t*w n*g (x+t • n.1) ∂sphereMeasure)|≤C*‖y-x‖ := by
  have hc (z : Vec) : Continuous (fun n : Sphere => t*w n*g (z+t • n.1)) :=
    (continuous_const.mul hw).mul (hg.comp (continuous_const.add
      ((continuous_const : Continuous (fun _ : Sphere => t)).smul continuous_subtype_val)))
  have hh := vm42 (hc y) (hc x) (C:=C*‖y-x‖) (by
    intro n
    rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg ht.1]
    have hh' : |g (y+t • n.1)-g (x+t • n.1)|≤C*‖y-x‖ := by
      simpa only [add_sub_add_right_eq_sub] using h (x+t • n.1) (y+t • n.1)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hwb n) ht.1) hh' (abs_nonneg _) (by simpa only [mul_one] using ht.1)).trans
      (by simpa only [mul_one] using mul_le_of_le_one_left (by positivity : 0≤C*‖y-x‖) ht.2))
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by field_simp)

lemma datum_initial_electric_flux_normalised (d : Datum) (i : Fin 3)
    {t : ℝ} (ht : 0<t) (x : Vec) (n : Sphere) :
    t^2*dot n.1 (vm10 (vm14 d) t x i (x+t • n.1))=
      t*dot n.1 (∫ v, d.f₀ (x+t • n.1,v) • datumElectricFluxKernel i (-n.1,v)) := by
  have hn : ‖t • n.1‖=t := by simp only [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumElectricFlux_eq,vm40,coneDirection_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
  field_simp

lemma datum_initial_magnetic_flux_normalised (d : Datum) (i : Fin 3)
    {t : ℝ} (ht : 0<t) (x : Vec) (n : Sphere) :
    t^2*dot n.1 (vm8 (vm14 d) t x i (x+t • n.1))=
      t*dot n.1 (∫ v, d.f₀ (x+t • n.1,v) • datumMagneticFluxKernel i (-n.1,v)) := by
  have hn : ‖t • n.1‖=t := by simp only [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumMagneticFlux_eq,vm40,coneDirection_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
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

lemma uniform_normalised_physical_kernel (P L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Icc (0:ℝ) 1, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ E B : Vec, ‖E‖≤L → ‖B‖≤L →
      ‖(1-dot n (velocity v)) • vm41 r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤C := by
  let K : Set (ℝ × Vec × Vec × Vec × Vec) :=
    Icc 0 1 ×ˢ sphere (0:Vec) 1 ×ˢ closedBall (0:Vec) P ×ˢ
      closedBall (0:Vec) L ×ˢ closedBall (0:Vec) L
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
  let r : (ℝ × Vec × Vec × Vec × Vec) → ℝ := Prod.fst
  let n : (ℝ × Vec × Vec × Vec × Vec) → Vec := fun p => p.2.1
  let v : (ℝ × Vec × Vec × Vec × Vec) → Vec := fun p => p.2.2.1
  let E : (ℝ × Vec × Vec × Vec × Vec) → Vec := fun p => p.2.2.2.1
  let B : (ℝ × Vec × Vec × Vec × Vec) → Vec := fun p => p.2.2.2.2
  have hr : Continuous r := continuous_fst
  have hn : Continuous n := continuous_snd.fst
  have hv : Continuous v := continuous_snd.snd.fst
  have hE : Continuous E := continuous_snd.snd.snd.fst
  have hB : Continuous B := continuous_snd.snd.snd.snd
  have hu := (vm6 (k:=1)).continuous.comp hv
  have ha : Continuous (fun p => fderiv ℝ velocity (v p) (E p+cross (velocity (v p)) (B p))) :=
    (((vm6 (k:=1)).continuous_fderiv (by simp)).comp hv).clm_apply
      (hE.add ((contDiff_cross (k:=1)).continuous.comp (hu.prodMk hB)))
  have hd : Continuous (fun p => 1-dot (n p) (velocity (v p))) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp (hn.prodMk hu))
  have hk := hd.continuousOn.smul (continuousOn_normalisedElectricKernel
    hr.continuousOn hn.continuousOn hu.continuousOn ha.continuousOn (S:=K) (by
      intro p hp
      exact (cone_denom_pos (v p) (n p) (by simpa only [n,mem_sphere,dist_zero_right] using hp.2.1)).ne'))
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hk).isBounded.exists_norm_le
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro r hr n hn v hv E B hE hB
  apply le_trans (hC _ ⟨(r,n,v,E,B),?_,rfl⟩) (le_max_right _ _)
  exact ⟨hr,by simpa only [mem_sphere,dist_zero_right] using hn,
    by simpa only [mem_closedBall_zero_iff] using hv,
    by simpa only [mem_closedBall_zero_iff] using hE,
    by simpa only [mem_closedBall_zero_iff] using hB⟩

lemma uniform_physical_kernel (P L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ E B : Vec, ‖E‖≤L → ‖B‖≤L →
      ‖(1-dot n (velocity v)) • vm5 r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤C/r^2 := by
  obtain ⟨C,hC,hb⟩ := uniform_normalised_physical_kernel P L
  refine ⟨C,hC,?_⟩
  intro r hr n hn v hv E B hE hB
  have hh := hb r ⟨hr.1.le,hr.2⟩ n hn v hv E B hE hB
  rw [normalisedElectricKernel_eq hr.1.ne',smul_comm (1-dot n (velocity v)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] at hh
  exact (le_div_iff₀ (sq_pos_of_pos hr.1)).mpr (by simpa only [mul_comm] using hh)

lemma physical_integral_bound {A P C r : ℝ} {n E B : Vec} {f : Vec → ℝ}
    (hA : 0≤A)
    (hbound : ∀ v : Vec, ‖v‖≤P →
      ‖(1-dot n (velocity v)) • vm5 r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤C/r^2)
    (hf : ∀ v, |f v|≤A) (hs : ∀ v, P<‖v‖ → f v=0) :
    ‖∫ v : Vec, (f v*(1-dot n (velocity v))) • vm5 r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤
      (A*C*volume.real (closedBall (0:Vec) P))/r^2 := by
  let g : Vec → Vec := fun v => (f v*(1-dot n (velocity v))) • vm5 r n (velocity v)
    (fderiv ℝ velocity v (E+cross (velocity v) B))
  have he : (∫ v in closedBall (0:Vec) P, g v)=∫ v, g v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have hv' : P<‖v‖ := by simpa only [mem_closedBall_zero_iff,not_le] using hv
    simp [g,hs v hv']
  change ‖∫ v, g v‖≤_
  rw [← he]
  have hb : ∀ v∈closedBall (0:Vec) P, ‖g v‖≤A*(C/r^2) := by
    intro v hv
    have hv' : ‖v‖≤P := mem_closedBall_zero_iff.mp hv
    dsimp [g]
    rw [mul_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hf v) (hbound v hv') (norm_nonneg _) hA
  have hh := norm_setIntegral_le_of_norm_le_const (μ:=volume) (isCompact_closedBall (0:Vec) P).measure_lt_top hb
  exact hh.trans_eq (by ring)

lemma uniform_retarded_density_bound (A P L : ℝ) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ (s : Solution) (T : ℝ), T≤1 →
      (∀ t∈Icc 0 T, ∀ z, |s.f (t,z)|≤A) →
      (∀ t∈Icc 0 T, ∀ (x v : Vec), s.f (t,x,v)≠0 →
        ‖v‖≤P ∧ ‖s.E (t,x)‖≤L ∧ ‖s.B (t,x)‖≤L) →
      ∀ t∈Icc 0 T, ∀ (x z : Vec), 0<‖z‖ → ‖z‖≤t →
        ‖vm7 s t x (x+z)‖≤C/‖z‖^2 ∧
        ‖vm15 s t x (x+z)‖≤C/‖z‖^2 := by
  obtain ⟨K,hK,hk⟩ := uniform_physical_kernel P L
  refine ⟨A*K*volume.real (closedBall (0:Vec) P),by positivity,?_⟩
  intro s T hT hf hs t ht x z hz hzt
  have htime : t-‖z‖∈Icc 0 T := ⟨by linarith,by linarith [ht.2,norm_nonneg z]⟩
  have hxy : x≠x+z := by
    intro he
    have hh : z=0 := add_left_cancel (show x+z=x+0 by simpa using he.symm)
    exact (norm_pos_iff.mp hz) hh
  have he : ‖vm7 s t x (x+z)‖≤
      (A*K*volume.real (closedBall (0:Vec) P))/‖z‖^2 := by
    by_cases hn : ∃ v : Vec, s.f (t-‖z‖,x+z,v)≠0
    · obtain ⟨v,hv⟩ := hn
      have hEB := hs _ htime _ v hv
      unfold vm7
      rw [vm40]
      apply physical_integral_bound hA
      · intro u hu
        exact hk ‖z‖ ⟨hz,hzt.trans (ht.2.trans hT)⟩ _ (vm22 hxy)
          u hu _ _ hEB.2.1 hEB.2.2
      · intro u
        exact hf _ htime (x+z,u)
      · intro u hu
        by_contra hnu
        exact (not_lt_of_ge (hs _ htime _ u hnu).1) hu
    · have hzero : ∀ v : Vec, s.f (t-‖z‖,x+z,v)=0 := by simpa using hn
      simp only [vm7,vm40,hzero,zero_mul,zero_smul,integral_zero,norm_zero]
      positivity
  refine ⟨he,?_⟩
  exact (norm_cross_le _ _).trans (by simpa only [vm22 hxy,one_mul] using he)

lemma kernel_tip_le_on {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Vec → W} {C R : ℝ} (hR : 0≤R) (hF : IntegrableOn F (ball (0:Vec) R))
    (hb : ∀ᵐ z ∂volume.restrict (ball (0:Vec) R), ‖F z‖≤C/‖z‖^2) :
    ‖∫ z in ball (0:Vec) R, F z‖≤4*Real.pi*C*R := by
  have hbound : ∀ᵐ z ∂volume.restrict (ball (0:Vec) R), ‖F z‖≤C*‖z‖^(-(2:ℝ)) := by
    simpa only [Real.rpow_neg (norm_nonneg _),Real.rpow_two,div_eq_mul_inv] using hb
  have hi := integrableOn_norm_rpow_neg (R:=R) (by norm_num : (2:ℝ)<3)
  calc
    _ ≤ ∫ z in ball (0:Vec) R, ‖F z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in ball (0:Vec) R, C*‖z‖^(-(2:ℝ)) := integral_mono_ae hF.norm (hi.const_mul C) hbound
    _ = 4*Real.pi*C*R := by
      rw [integral_const_mul,integral_ball_norm_rpow_neg (by norm_num : (2:ℝ)<3) hR]
      norm_num only [show (3:ℝ)-2=1 by norm_num,Real.rpow_one,div_one]
      ring

namespace vm30

lemma spatial_travel_bound {E B : Field} (F : vm30 E B) (z : Phase)
    {T t : ℝ} (ht : t∈Icc 0 T) : ‖(F.forward z t).1-z.1‖≤t := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun r => (F.forward z r).1) (f':=fun r => velocity (F.forward z r).2)
    (fun r (_ : r∈Icc 0 T) => ((ContinuousLinearMap.fst ℝ Vec Vec).hasFDerivAt.comp_hasDerivAt r (F.ode z r)).hasDerivWithinAt)
    (fun r (_ : r∈Ico 0 T) => (vm31 _).le) t ht
  simpa only [F.initial,one_mul,sub_zero] using hh

lemma momentum_travel_bound {E B : Field} (F : vm30 E B) (z : Phase)
    {T t R L : ℝ} (ht : t∈Icc 0 T) (hz : ‖z.1‖+T≤R)
    (_hL : 0≤L) (hE : ∀ r∈Icc 0 T, ∀ x : Vec, ‖x‖≤R → ‖E (r,x)‖≤L)
    (hB : ∀ r∈Icc 0 T, ∀ x : Vec, ‖x‖≤R → ‖B (r,x)‖≤L) :
    ‖(F.forward z t).2-z.2‖≤(2*L)*t := by
  have hspace (r : ℝ) (hr : r∈Icc 0 T) : ‖(F.forward z r).1‖≤R := by
    calc
      _ ≤ ‖(F.forward z r).1-z.1‖+‖z.1‖ := norm_le_norm_sub_add _ _
      _ ≤ r+‖z.1‖ := add_le_add (F.spatial_travel_bound z hr) le_rfl
      _ ≤ R := by linarith [hr.2]
  have hb (r : ℝ) (hr : r∈Ico 0 T) :
      ‖E (r,(F.forward z r).1)+cross (velocity (F.forward z r).2) (B (r,(F.forward z r).1))‖≤2*L := by
    have hh := Ico_subset_Icc_self hr
    calc
      _ ≤ ‖E (r,(F.forward z r).1)‖+‖cross (velocity (F.forward z r).2) (B (r,(F.forward z r).1))‖ := norm_add_le _ _
      _ ≤ L + 1*L := add_le_add (hE r hh _ (hspace r hh))
        ((norm_cross_le _ _).trans (mul_le_mul (vm31 _).le
          (hB r hh _ (hspace r hh)) (norm_nonneg _) (by norm_num)))
      _ = 2*L := by ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun r => (F.forward z r).2)
    (f':=fun r => E (r,(F.forward z r).1)+cross (velocity (F.forward z r).2) (B (r,(F.forward z r).1)))
    (fun r (_ : r∈Icc 0 T) => ((ContinuousLinearMap.snd ℝ Vec Vec).hasFDerivAt.comp_hasDerivAt r (F.ode z r)).hasDerivWithinAt) hb t ht
  simpa only [F.initial,sub_zero] using hh

lemma transport_for {E B : Field} (F : vm30 E B) {s : Solution}
    (hf : ContDiff ℝ ∞ s.f) (hV : TransportFor s E B) (t : ℝ) (z : Phase) :
    s.f (t,F.forward z t)=s.f (0,z) := by
  have hd (r : ℝ) : HasDerivAt (fun r => s.f (r,F.forward z r)) (0:ℝ) r := by
    have hh := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (F.ode z r))
    change HasDerivAt (fun r => s.f (r,F.forward z r))
      (fderiv ℝ s.f (r,F.forward z r) (1,lorentzField E B (r,F.forward z r))) r at hh
    rw [hV] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  simpa only [F.initial] using he

lemma transport_for_inverse {E B : Field} (F : vm30 E B) {s : Solution}
    (hf : ContDiff ℝ ∞ s.f) (hV : TransportFor s E B) (t : ℝ) (z : Phase) :
    s.f (t,z)=s.f (0,F.backward (t,z)) := by
  simpa only [F.right_inverse] using F.transport_for hf hV t (F.backward (t,z))

lemma transported_sup_bound {E B : Field} (F : vm30 E B) {s : Solution}
    (hf : ContDiff ℝ ∞ s.f) (hV : TransportFor s E B) {A : ℝ}
    (hA : ∀ z, |s.f (0,z)|≤A) (t : ℝ) (z : Phase) : |s.f (t,z)|≤A := by
  rw [F.transport_for_inverse hf hV]
  exact hA _

lemma transported_phase_bound {E B : Field} (F : vm30 E B) {s : Solution}
    (hf : ContDiff ℝ ∞ s.f) (hV : TransportFor s E B) {R₀ P₀ T L t : ℝ}
    (h₀ : ∀ z : Phase, s.f (0,z)≠0 → ‖z.1‖≤R₀ ∧ ‖z.2‖≤P₀)
    (hL : 0≤L) (hE : ∀ r∈Icc 0 T, ∀ x : Vec, ‖x‖≤R₀+T → ‖E (r,x)‖≤L)
    (hB : ∀ r∈Icc 0 T, ∀ x : Vec, ‖x‖≤R₀+T → ‖B (r,x)‖≤L)
    (ht : t∈Icc 0 T) (z : Phase) (hz : s.f (t,z)≠0) :
    ‖z.1‖≤R₀+t ∧ ‖z.2‖≤P₀+2*L*t := by
  let z₀ := F.backward (t,z)
  have he : F.forward z₀ t=z := F.right_inverse t z
  have hz₀ : s.f (0,z₀)≠0 := by
    rw [← F.transport_for_inverse hf hV]
    exact hz
  have hb := h₀ z₀ hz₀
  have hx := F.spatial_travel_bound z₀ ht
  have hv := F.momentum_travel_bound z₀ ht (by linarith [hb.1]) hL hE hB
  rw [he] at hx hv
  constructor
  · exact (norm_le_norm_sub_add z.1 z₀.1).trans (by linarith [hb.1])
  · exact (norm_le_norm_sub_add z.2 z₀.2).trans (by linarith [hb.2])

end vm30

lemma scaled_kernel_tip_le_on {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Vec → W} {C R : ℝ} (hR : 0≤R) (hF : IntegrableOn F (ball (0:Vec) R))
    (hb : ∀ᵐ z ∂volume.restrict (ball (0:Vec) R), ‖F z‖≤C/‖z‖^2) :
    ‖(4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) R, F z‖≤C*R := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(4*Real.pi)⁻¹)]
  calc
    _ ≤ (4*Real.pi)⁻¹*(4*Real.pi*C*R) :=
      mul_le_mul_of_nonneg_left (kernel_tip_le_on hR hF hb) (by positivity)
    _ = C*R := by field_simp

end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

def LocalFieldBound (T R L : ℝ) (E B : Field) : Prop :=
  ∀ t∈Icc 0 T, ∀ x : Vec, ‖x‖≤R → ‖E (t,x)‖≤L ∧ ‖B (t,x)‖≤L

def LocalParticleBound (T A R P : ℝ) (f : Particle) : Prop :=
  ∀ t∈Icc 0 T, ∀ x v : Vec, |f (t,x,v)|≤A ∧
    (f (t,x,v)≠0 → ‖x‖≤R ∧ ‖v‖≤P)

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
    ContDiffAt ℝ k (fun p => vm41 (r p) (n p) (u p) (b p)) z := by
  have hdot (f g : H → Vec) (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
      ContDiffAt ℝ k (fun p => dot (f p) (g p)) z :=
    vm23.contDiffAt.comp z (hf.prodMk hg)
  have hD : ContDiffAt ℝ k (fun p => 1-dot (n p) (u p)) z :=
    contDiffAt_const.sub (hdot n u hn hu)
  exact (((contDiffAt_const.sub (hdot u u hu hu)).div (hD.pow 3) (pow_ne_zero 3 hd)).smul
      (hn.sub hu)).add ((hr.div (hD.pow 3) (pow_ne_zero 3 hd)).smul
      (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))

def vm49 (p : (ℝ × Vec × Vec) × (ℝ × Vec × Vec)) : Vec :=
  (p.2.1*(1-dot p.1.2.1 (velocity p.1.2.2))) •
    vm41 p.1.1 p.1.2.1 (velocity p.1.2.2)
      (fderiv ℝ velocity p.1.2.2 (p.2.2.1+cross (velocity p.1.2.2) p.2.2.2))

lemma normalisedPhysicalIntegrand_smoothAt {p : (ℝ × Vec × Vec) × (ℝ × Vec × Vec)}
    (hd : 1-dot p.1.2.1 (velocity p.1.2.2)≠0) :
    ContDiffAt ℝ ∞ vm49 p := by
  let v : ((ℝ × Vec × Vec) × (ℝ × Vec × Vec)) → Vec := fun p => p.1.2.2
  have hv : ContDiff ℝ ∞ v := contDiff_fst.snd.snd
  have hu : ContDiff ℝ ∞ (fun p => velocity (v p)) := vm6.comp hv
  have hb : ContDiff ℝ ∞ (fun p => fderiv ℝ velocity (v p)
      (p.2.2.1+cross (velocity (v p)) p.2.2.2)) :=
    (((vm6 (k:=∞)).fderiv_right (by simp)).comp hv).clm_apply
      (contDiff_snd.snd.fst.add (contDiff_cross.comp (hu.prodMk contDiff_snd.snd.snd)))
  have hD : ContDiff ℝ ∞ (fun p => 1-dot p.1.2.1 (velocity (v p))) :=
    contDiff_const.sub (vm23.comp (contDiff_fst.snd.fst.prodMk hu))
  exact (contDiffAt_snd.fst.mul hD.contDiffAt).smul
    (contDiffAt_normalisedElectricKernel contDiffAt_fst.fst contDiffAt_fst.snd.fst
      hu.contDiffAt hb.contDiffAt hd)

lemma uniform_normalised_integrand_lipschitz (A P L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Icc (0:ℝ) 1, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ a b : ℝ, |a|≤A → |b|≤A →
      ∀ E B E' B' : Vec, ‖E‖≤L → ‖B‖≤L → ‖E'‖≤L → ‖B'‖≤L →
      ‖vm49 ((r,n,v),(a,E,B))-
        vm49 ((r,n,v),(b,E',B'))‖≤
          C*max |a-b| (max ‖E-E'‖ ‖B-B'‖) := by
  let K : Set (ℝ × Vec × Vec) := Icc (0:ℝ) 1 ×ˢ sphere (0:Vec) 1 ×ˢ closedBall (0:Vec) P
  let S : Set (ℝ × Vec × Vec) := closedBall (0:ℝ) A ×ˢ closedBall (0:Vec) L ×ˢ closedBall (0:Vec) L
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hc : Convex ℝ S := (convex_closedBall _ _).prod ((convex_closedBall _ _).prod (convex_closedBall _ _))
  obtain ⟨C,hC,hb⟩ := compact_parameter_lipschitz hK hS hc (g:=vm49) (by
    intro p hp
    apply (normalisedPhysicalIntegrand_smoothAt ?_).of_le (by simp)
    exact (cone_denom_pos p.1.2.2 p.1.2.1
      (by simpa only [mem_sphere,dist_zero_right] using hp.1.2.1)).ne')
  refine ⟨C,hC,?_⟩
  intro r hr n hn v hv a b ha hb' E B E' B' hE hB hE' hB'
  have hh := hb (r,n,v) ⟨hr,by simpa only [mem_sphere,dist_zero_right] using hn,
      by simpa only [mem_closedBall_zero_iff] using hv⟩
    (b,E',B') ⟨by simpa only [mem_closedBall_zero_iff,Real.norm_eq_abs] using hb',
      by simpa only [mem_closedBall_zero_iff] using hE',by simpa only [mem_closedBall_zero_iff] using hB'⟩
    (a,E,B) ⟨by simpa only [mem_closedBall_zero_iff,Real.norm_eq_abs] using ha,
      by simpa only [mem_closedBall_zero_iff] using hE,by simpa only [mem_closedBall_zero_iff] using hB⟩
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using hh

lemma normalisedPhysicalIntegrand_eq {r : ℝ} (hr : r≠0) (n v : Vec) (a : ℝ) (E B : Vec) :
    vm49 ((r,n,v),(a,E,B)) = r^2 •
      ((a*(1-dot n (velocity v))) • vm5 r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  simp only [vm49,normalisedElectricKernel_eq hr]
  exact smul_comm _ _ _

lemma uniform_physical_integrand_lipschitz (A P L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ a b : ℝ, |a|≤A → |b|≤A →
      ∀ E B E' B' : Vec, ‖E‖≤L → ‖B‖≤L → ‖E'‖≤L → ‖B'‖≤L →
      ‖(a*(1-dot n (velocity v))) • vm5 r n (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B))-
        (b*(1-dot n (velocity v))) • vm5 r n (velocity v)
          (fderiv ℝ velocity v (E'+cross (velocity v) B'))‖≤
          (C/r^2)*max |a-b| (max ‖E-E'‖ ‖B-B'‖) := by
  obtain ⟨C,hC,hb⟩ := uniform_normalised_integrand_lipschitz A P L
  refine ⟨C,hC,?_⟩
  intro r hr n hn v hv a b ha hb' E B E' B' hE hB hE' hB'
  have hh := hb r ⟨hr.1.le,hr.2⟩ n hn v hv a b ha hb' E B E' B' hE hB hE' hB'
  rw [normalisedPhysicalIntegrand_eq hr.1.ne',normalisedPhysicalIntegrand_eq hr.1.ne',
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] at hh
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos hr.1)).mpr (by simpa only [mul_comm] using hh)

lemma integrable_physical_integrand {f : Vec → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) {r : ℝ} (hr : r≠0) {n : Vec} (hn : ‖n‖=1) (E B : Vec) :
    Integrable (fun v : Vec => (f v*(1-dot n (velocity v))) •
      vm5 r n (velocity v) (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  have hd : Continuous (fun v => 1-dot n (velocity v)) :=
    continuous_const.sub ((vm23 (k:=1)).continuous.comp
      (continuous_const.prodMk (vm6 (k:=1)).continuous))
  exact ((hf.mul hd).smul (vm29 hr hn E B)).integrable_of_hasCompactSupport
    (hc.mul_right.smul_right)

lemma uniform_physical_integral_lipschitz (A P L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ n : Vec, ‖n‖=1 →
      ∀ f g : Vec → ℝ, Continuous f → Continuous g → HasCompactSupport f → HasCompactSupport g →
      (∀ v, |f v|≤A ∧ |g v|≤A) → (∀ v, P<‖v‖ → f v=0 ∧ g v=0) →
      ∀ E B E' B' : Vec, ‖E‖≤L → ‖B‖≤L → ‖E'‖≤L → ‖B'‖≤L →
      ∀ D : ℝ, (∀ v, |f v-g v|≤D) → ‖E-E'‖≤D → ‖B-B'‖≤D →
      ‖(∫ v : Vec, (f v*(1-dot n (velocity v))) • vm5 r n (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B)))-
        (∫ v : Vec, (g v*(1-dot n (velocity v))) • vm5 r n (velocity v)
          (fderiv ℝ velocity v (E'+cross (velocity v) B')))‖≤ C*D/r^2 := by
  obtain ⟨K,hK,hk⟩ := uniform_physical_integrand_lipschitz A P L
  refine ⟨K*volume.real (closedBall (0:Vec) P),by positivity,?_⟩
  intro r hr n hn f g hf hg hfc hgc hab hs E B E' B' hE hB hE' hB' D hD hEd hBd
  rw [← integral_sub (integrable_physical_integrand hf hfc hr.1.ne' hn E B)
    (integrable_physical_integrand hg hgc hr.1.ne' hn E' B')]
  let H : Vec → Vec := fun v =>
    (f v*(1-dot n (velocity v))) • vm5 r n (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B))-
    (g v*(1-dot n (velocity v))) • vm5 r n (velocity v)
          (fderiv ℝ velocity v (E'+cross (velocity v) B'))
  change ‖∫ v, H v‖≤_
  have he : (∫ v in closedBall (0:Vec) P, H v)=∫ v, H v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    obtain ⟨hvf,hvg⟩ := hs v (by simpa only [mem_closedBall_zero_iff,not_le] using hv)
    simp only [H,hvf,hvg,zero_mul,zero_smul,sub_self]
  rw [← he]
  have hh := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (isCompact_closedBall (0:Vec) P).measure_lt_top (C:=(K/r^2)*D) (f:=H) (by
      intro v hv
      exact (hk r hr n hn v (mem_closedBall_zero_iff.mp hv) (f v) (g v) (hab v).1 (hab v).2
        E B E' B' hE hB hE' hB').trans
          (mul_le_mul_of_nonneg_left (max_le (hD v) (max_le hEd hBd)) (by positivity)))
  exact hh.trans_eq (by ring)

lemma uniform_retarded_density_lipschitz (A P L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (s s' : Solution) (T : ℝ), T≤1 →
      ContDiff ℝ ∞ s.f → ContDiff ℝ ∞ s'.f →
      vm3 s → vm3 s' →
      (∀ t∈Icc 0 T, ∀ x v, |s.f (t,x,v)|≤A ∧ |s'.f (t,x,v)|≤A) →
      (∀ t∈Icc 0 T, ∀ x v, P<‖v‖ → s.f (t,x,v)=0 ∧ s'.f (t,x,v)=0) →
      (∀ t∈Icc 0 T, ∀ x, ‖s.E (t,x)‖≤L ∧ ‖s.B (t,x)‖≤L ∧
        ‖s'.E (t,x)‖≤L ∧ ‖s'.B (t,x)‖≤L) →
      ∀ t∈Icc 0 T, ∀ x x' z : Vec, 0<‖z‖ → ‖z‖≤t → ∀ D : ℝ,
      (∀ v, |s.f (t-‖z‖,x+z,v)-s'.f (t-‖z‖,x'+z,v)|≤D) →
      ‖s.E (t-‖z‖,x+z)-s'.E (t-‖z‖,x'+z)‖≤D →
      ‖s.B (t-‖z‖,x+z)-s'.B (t-‖z‖,x'+z)‖≤D →
        ‖vm7 s t x (x+z)-vm7 s' t x' (x'+z)‖≤C*D/‖z‖^2 ∧
        ‖vm15 s t x (x+z)-vm15 s' t x' (x'+z)‖≤C*D/‖z‖^2 := by
  obtain ⟨C,hC,hk⟩ := uniform_physical_integral_lipschitz A P L
  refine ⟨C,hC,?_⟩
  intro s s' T hT hf hf' hc hc' hab hs hEB t ht x x' z hz hzt D hD hEd hBd
  have htime : t-‖z‖∈Icc 0 T := ⟨by linarith,by linarith [ht.2,norm_nonneg z]⟩
  have hxy : x≠x+z := by
    intro he
    have hh : z=0 := add_left_cancel (show x+z=x+0 by simpa using he.symm)
    exact (norm_pos_iff.mp hz) hh
  have hn : ‖-(‖z‖⁻¹ • z)‖=1 := by simpa only [coneDirection_add] using vm22 hxy
  obtain ⟨hfc,hcomp⟩ := (show vm28 s.f from ⟨(hf.of_le (by simp)).contDiffOn,hc⟩).slice htime.1 (x+z)
  obtain ⟨hgc,hcomp'⟩ := (show vm28 s'.f from ⟨(hf'.of_le (by simp)).contDiffOn,hc'⟩).slice htime.1 (x'+z)
  have he : ‖vm7 s t x (x+z)-vm7 s' t x' (x'+z)‖≤C*D/‖z‖^2 := by
    simp only [vm7,vm40,coneDirection_add]
    exact hk ‖z‖ ⟨hz,hzt.trans (ht.2.trans hT)⟩ _ hn _ _ hfc.continuous hgc.continuous hcomp hcomp'
      (fun v => ⟨(hab _ htime (x+z) v).1,(hab _ htime (x'+z) v).2⟩)
      (fun v hv => ⟨(hs _ htime (x+z) v hv).1,(hs _ htime (x'+z) v hv).2⟩)
      _ _ _ _ (hEB _ htime (x+z)).1 (hEB _ htime (x+z)).2.1
      (hEB _ htime (x'+z)).2.2.1 (hEB _ htime (x'+z)).2.2.2 D hD hEd hBd
  refine ⟨he,?_⟩
  simp only [vm15,coneDirection_add,← cross_sub_right]
  exact (norm_cross_le _ _).trans (by simpa only [hn,one_mul] using he)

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

lemma velocity_global_lipschitz (v w : Vec) : ‖velocity w-velocity v‖≤‖w-v‖ := by
  have hh := (convex_univ : Convex ℝ (univ : Set Vec)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (vm6 (k:=1)).differentiable (by norm_num) x)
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
  have hu : ‖velocity z.2‖≤1 := (vm31 _).le
  have hu' : ‖velocity z'.2‖≤1 := (vm31 _).le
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

lemma gronwallBound_le_exp_linear {δ K ε t : ℝ} (hK : 0<K) (hε : 0≤ε) (_ht : 0≤t) :
    gronwallBound δ K ε t≤(δ+ε*t)*Real.exp (K*t) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have h := Real.add_one_le_exp (-(K*t))
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (K*t)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero (K*t))] at hmul
  have hx : Real.exp (K*t)-1≤K*t*Real.exp (K*t) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hx (div_nonneg hε hK.le)
  have he : ε/K*(K*t*Real.exp (K*t))=ε*t*Real.exp (K*t) := by field_simp
  rw [he] at hh
  nlinarith

lemma vm30.backward_stability {E B E' B' : Field}
    (F : vm30 E B) (G : vm30 E' B') {T L N D : ℝ}
    (hL : 0≤L) (hN : 0≤N) (hD : 0≤D)
    (hB : ∀ t∈Icc 0 T, ∀ x, ‖B (t,x)‖≤L)
    (hEx : ∀ t∈Icc 0 T, ∀ x y, ‖E (t,y)-E (t,x)‖≤N*‖y-x‖)
    (hBx : ∀ t∈Icc 0 T, ∀ x y, ‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEd : ∀ t∈Icc 0 T, ∀ x, ‖E (t,x)-E' (t,x)‖≤D)
    (hBd : ∀ t∈Icc 0 T, ∀ x, ‖B (t,x)-B' (t,x)‖≤D)
    {t : ℝ} (ht : t∈Icc 0 T) (z z' : Phase) :
    ‖F.backward (t,z)-G.backward (t,z')‖≤
      (‖z-z'‖+2*D*t)*Real.exp ((1+2*N+L)*t) := by
  let α : ℝ → Phase := fun u => F.forward (F.backward (t,z)) (t-u)
  let β : ℝ → Phase := fun u => G.forward (G.backward (t,z')) (t-u)
  let K := 1+2*N+L
  have hK : 0<K := by dsimp [K]; linarith
  have hα (u : ℝ) : HasDerivAt α (-lorentzField E B (t-u,α u)) u := by
    have hh := (F.ode (F.backward (t,z)) (t-u)).scomp u ((hasDerivAt_id u).const_sub t)
    simpa only [α, Function.comp_def,one_smul,neg_smul] using hh
  have hβ (u : ℝ) : HasDerivAt β (-lorentzField E' B' (t-u,β u)) u := by
    have hh := (G.ode (G.backward (t,z')) (t-u)).scomp u ((hasDerivAt_id u).const_sub t)
    simpa only [β, Function.comp_def,one_smul,neg_smul] using hh
  have hfc : ContinuousOn (fun u => α u-β u) (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun u => (hα u).continuousAt).continuousOn.sub
      (continuous_iff_continuousAt.mpr fun u => (hβ u).continuousAt).continuousOn
  have h₀ : ‖α 0-β 0‖≤‖z-z'‖ := by simp [α,β,F.right_inverse,G.right_inverse]
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hfc
    (fun u _ => ((hα u).sub (hβ u)).hasDerivWithinAt) (K:=K) (ε:=2*D) h₀
    (fun u hu => by
      have htime : t-u∈Icc 0 T := ⟨by linarith [hu.2],by linarith [ht.2,hu.1]⟩
      simpa only [neg_sub_neg,norm_sub_rev] using
        lorentzField_difference_bound hL hN hD (hB _ htime) (hEx _ htime) (hBx _ htime)
          (hEd _ htime) (hBd _ htime) (α u) (β u)) t ⟨ht.1,le_rfl⟩
  simp only [α,β,sub_self,F.initial,G.initial,sub_zero] at hh
  exact hh.trans (gronwallBound_le_exp_linear hK (by positivity) ht.1)

lemma transported_comparison {d : Datum} {s s' : Solution} {E B E' B' : Field}
    (hf : ContDiff ℝ ∞ s.f) (hg : ContDiff ℝ ∞ s'.f)
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (hE' : ContDiff ℝ ∞ E') (hB' : ContDiff ℝ ∞ B')
    (hV : TransportFor s E B) (hV' : TransportFor s' E' B')
    (h₀ : ∀ z, s.f (0,z)=d.f₀ z) (h₀' : ∀ z, s'.f (0,z)=d.f₀ z)
    {T A L N D : ℝ} (hA : 0≤A) (hL : 0≤L) (hN : 0≤N) (hD : 0≤D)
    (ha : ∀ z w, |d.f₀ z-d.f₀ w|≤A*‖z-w‖)
    (hBb : ∀ t∈Icc 0 T, ∀ x, ‖B (t,x)‖≤L)
    (hEx : ∀ t∈Icc 0 T, ∀ x y, ‖E (t,y)-E (t,x)‖≤N*‖y-x‖)
    (hBx : ∀ t∈Icc 0 T, ∀ x y, ‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEd : ∀ t∈Icc 0 T, ∀ x, ‖E (t,x)-E' (t,x)‖≤D)
    (hBd : ∀ t∈Icc 0 T, ∀ x, ‖B (t,x)-B' (t,x)‖≤D)
    {t : ℝ} (ht : t∈Icc 0 T) (z z' : Phase) :
    |s.f (t,z)-s'.f (t,z')|≤A*(‖z-z'‖+2*D*t)*Real.exp ((1+2*N+L)*t) := by
  obtain ⟨F⟩ := exists_smoothLorentzFlow hE hB
  obtain ⟨G⟩ := exists_smoothLorentzFlow hE' hB'
  rw [F.transport_for_inverse hf hV,G.transport_for_inverse hg hV',h₀,h₀']
  exact (ha _ _).trans ((mul_le_mul_of_nonneg_left
    (F.backward_stability G hL hN hD hBb hEx hBx hEd hBd ht z z') hA).trans_eq (by ring))

def GlobalFieldBound (T L : ℝ) (E B : Field) : Prop :=
  ∀ t∈Icc 0 T, ∀ x : Vec, ‖E (t,x)‖≤L ∧ ‖B (t,x)‖≤L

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
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

lemma vm36 {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {H : Vec × Vec → W} (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ))
    (A P : ℝ) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ f : Phase → ℝ,
      (∀ z, |f z|≤A) → (∀ x v, P<‖v‖ → f (x,v)=0) →
      ∀ y n : Vec, ‖n‖=1 → ‖∫ v : Vec, f (y,v) • H (n,v)‖≤C := by
  let K := closedBall (0:Vec) P
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := ((isCompact_sphere (0:Vec) 1).prod hK).exists_bound_of_continuousOn
    (hH.mono (by intro p hp; exact ⟨hp.1,mem_univ _⟩))
  let D := max B 0
  have hD : 0≤D := le_max_right _ _
  refine ⟨A*D*(volume K).toReal,by positivity,?_⟩
  intro f hf hp y n hn
  have hn' : n∈sphere (0:Vec) 1 := mem_sphere_zero_iff_norm.mpr hn
  have he : (∫ v in K, f (y,v) • H (n,v))=(∫ v, f (y,v) • H (n,v)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [hp y v (by simpa only [K,mem_closedBall,dist_zero_right,not_le] using hv),zero_smul]
  rw [←he]
  have hb : ∀ v∈K, ‖f (y,v) • H (n,v)‖≤A*D := by
    intro v hv
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hf (y,v)) ((hB (n,v) ⟨hn',hv⟩).trans (le_max_left _ _)) (norm_nonneg _) hA
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hb

lemma vm46 {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {H : Vec × Vec → W} (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ))
    (A P : ℝ) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ f : Phase → ℝ, Continuous f →
      (∀ x y v, |f (y,v)-f (x,v)|≤A*‖y-x‖) → (∀ x v, P<‖v‖ → f (x,v)=0) →
      ∀ x y n : Vec, ‖n‖=1 →
      ‖(∫ v, f (y,v) • H (n,v))-(∫ v, f (x,v) • H (n,v))‖≤C*‖y-x‖ := by
  let K := closedBall (0:Vec) P
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := ((isCompact_sphere (0:Vec) 1).prod hK).exists_bound_of_continuousOn
    (hH.mono (by intro p hp; exact ⟨hp.1,mem_univ _⟩))
  let D := max B 0
  have hD : 0≤D := le_max_right _ _
  refine ⟨A*D*(volume K).toReal,by positivity,?_⟩
  intro f hf hfl hp x y n hn
  have hz (z v : Vec) (hv : v∉K) : f (z,v)=0 :=
    hp z v (by simpa only [K,mem_closedBall,dist_zero_right,not_le] using hv)
  have hn' : n∈sphere (0:Vec) 1 := mem_sphere_zero_iff_norm.mpr hn
  have hint (z : Vec) : Integrable (fun v => f (z,v) • H (n,v)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hf.comp (continuous_const.prodMk continuous_id)).smul
        (hH.comp_continuous (continuous_const.prodMk continuous_id) (fun v => ⟨hn',mem_univ v⟩))
    · exact HasCompactSupport.intro hK (fun v hv => by rw [hz z v hv,zero_smul])
  rw [← integral_sub (hint y) (hint x)]
  have he : (∫ v in K, f (y,v) • H (n,v)-f (x,v) • H (n,v))=
      ∫ v, f (y,v) • H (n,v)-f (x,v) • H (n,v) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    simp only [hz _ v hv,zero_smul,sub_self]
  rw [← he]
  have hb : ∀ v∈K, ‖f (y,v) • H (n,v)-f (x,v) • H (n,v)‖≤ A*‖y-x‖*D := by
    intro v hv
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hfl x y v) ((hB (n,v) ⟨hn',hv⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  exact (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hb).trans_eq (by simp only [Measure.real]; ring)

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

lemma coordinate_bounds_of_low_jets {F : Vec → Vec} (hF : ContDiff ℝ ∞ F)
    {C : ℝ} (hC : 0≤C) (hjets : ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤C) :
    ∀ x : Vec, ‖F x‖≤3*C ∧
      (∀ i v, |fderiv ℝ (fun y => F y i) x v|≤(3*C)*‖v‖) ∧ ∀ i, |curl F x i|≤3*C := by
  have hA := hjets 0 (by norm_num)
  have hD := hjets 1 (by norm_num)
  have hD' : ∀ x, ‖fderiv ℝ F x‖≤ C := by
    intro x
    have hh : ‖fderiv ℝ F x‖≤C := by simpa only [norm_iteratedFDeriv_one] using hD x
    exact hh.trans le_rfl
  have hfd (x v : Vec) (i : Fin 3) : |fderiv ℝ (fun y => F y i) x v|≤ C*‖v‖ := by
    rw [coordinate_fderiv_apply (hF.differentiable (by simp))]
    exact (vm32 _ i).trans (((fderiv ℝ F x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD' x) (norm_nonneg v)))
  intro x
  refine ⟨?_,?_,?_⟩
  · have hh : ‖F x‖≤C := by simpa only [norm_iteratedFDeriv_zero] using hA x
    linarith [hC]
  · intro i v
    exact (hfd x v i).trans (mul_le_mul_of_nonneg_right (by
      linarith [hC]) (norm_nonneg v))
  · intro i
    have he : curl F x i=vm1 (fun y => F y (curlB i)) x (curlA i)-
        vm1 (fun y => F y (curlA i)) x (curlB i) := by
      fin_cases i <;> simp [curl,curlA,curlB]
    rw [he]
    have ha := hfd x (basis (curlA i)) (curlB i)
    have hb := hfd x (basis (curlB i)) (curlA i)
    simp only [show ∀ j : Fin 3, ‖basis j‖=1 by intro j; simp [basis,PiLp.norm_single],mul_one] at ha hb
    exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by linarith [hC]))

lemma iterated_lipschitz_of_bound {F : Vec → Vec} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) {C : ℝ} (hb : ∀ x, ‖iteratedFDeriv ℝ (n+1) F x‖≤C) (x y : Vec) :
    ‖iteratedFDeriv ℝ n F y-iteratedFDeriv ℝ n F x‖≤C*‖y-x‖ := by
  exact (convex_univ : Convex ℝ (univ : Set Vec)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ContDiff.differentiable_iteratedFDeriv (n:=∞) (m:=n) (by exact_mod_cast ENat.natCast_lt_top n) hF z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hb z) (mem_univ x) (mem_univ y)

lemma spatial_lipschitz_of_low_jets {F : Vec → Vec} (hF : ContDiff ℝ ∞ F)
    {C : ℝ} (hC : 0≤C) (hjets : ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤C) :
    ∀ x y : Vec, ‖F y-F x‖≤(3*C)*‖y-x‖ ∧
      (∀ i v, |fderiv ℝ (fun z => F z i) y v-fderiv ℝ (fun z => F z i) x v|≤(3*C)*‖y-x‖*‖v‖) ∧
      ∀ i, |curl F y i-curl F x i|≤(3*C)*‖y-x‖ := by
  have hD := hjets 1 (by norm_num)
  let A := C
  have hA : 0≤A := hC
  have hval (x y : Vec) : ‖F y-F x‖≤A*‖y-x‖ := by
    apply (convex_univ : Convex ℝ (univ : Set Vec)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hF.differentiable (by simp) z) _ (mem_univ x) (mem_univ y)
    intro z _
    have hh : ‖fderiv ℝ F z‖≤C := by simpa only [norm_iteratedFDeriv_one] using hD z
    exact hh.trans le_rfl
  let B := C
  have hB : 0≤B := hC
  have hb := iterated_lipschitz_of_bound hF 1 (hjets 2 le_rfl)
  have hder (x y v : Vec) : ‖fderiv ℝ F y v-fderiv ℝ F x v‖≤B*‖y-x‖*‖v‖ := by
    have hh := (iteratedFDeriv ℝ 1 F y-iteratedFDeriv ℝ 1 F x).le_opNorm (fun _ => v)
    simp only [sub_apply,iteratedFDeriv_one_apply,Fin.prod_univ_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg v))
  have hder' (x y v : Vec) (i : Fin 3) :
      |fderiv ℝ (fun z => F z i) y v-fderiv ℝ (fun z => F z i) x v|≤B*‖y-x‖*‖v‖ := by
    rw [coordinate_fderiv_apply (hF.differentiable (by simp)),coordinate_fderiv_apply (hF.differentiable (by simp))]
    exact (vm32 (fderiv ℝ F y v-fderiv ℝ F x v) i).trans (hder x y v)
  suffices hh : ∀ x y : Vec, ‖F y-F x‖≤(A+2*B)*‖y-x‖ ∧
    (∀ i v, |fderiv ℝ (fun z => F z i) y v-fderiv ℝ (fun z => F z i) x v|≤(A+2*B)*‖y-x‖*‖v‖) ∧
    ∀ i, |curl F y i-curl F x i|≤(A+2*B)*‖y-x‖ by
    convert hh using 1
    dsimp [A,B]
    ring_nf
  intro x y
  refine ⟨(hval x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),?_,?_⟩
  · intro i v
    exact (hder' x y v i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _))
  · intro i
    have he (z : Vec) : curl F z i=vm1 (fun u => F u (curlB i)) z (curlA i)-
        vm1 (fun u => F u (curlA i)) z (curlB i) := by
      fin_cases i <;> simp [curl,curlA,curlB]
    rw [he y,he x,show ∀ a b c d : ℝ, (a-b)-(c-d)=(a-c)-(b-d) by intros; ring]
    have ha := hder' x y (basis (curlA i)) (curlB i)
    have hb' := hder' x y (basis (curlB i)) (curlA i)
    simp only [show ∀ j : Fin 3, ‖basis j‖=1 by intro j; simp [basis,PiLp.norm_single],mul_one] at ha hb'
    exact (abs_sub _ _).trans ((add_le_add ha hb').trans (by nlinarith [norm_nonneg (y-x)]))

lemma freeWave_coordinate_bound_of_low_jets {E B : Vec → Vec}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    {C : ℝ} (hC : 0≤C)
    (hEj : ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k E x‖≤C)
    (hBj : ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k B x‖≤C) (i : Fin 3) :
    ∀ t∈Icc (0:ℝ) 1, ∀ x : Vec,
      |freeWave (fun y => E y i) (fun y => curl B y i) (t,x)|≤18*C ∧
      |freeWave (fun y => B y i) (fun y => -curl E y i) (t,x)|≤18*C := by
  let A := 3*C
  let D := 3*C
  have hA : 0≤A := by positivity
  have hD : 0≤D := by positivity
  have hAb := coordinate_bounds_of_low_jets hE hC hEj
  have hDb := coordinate_bounds_of_low_jets hB hC hBj
  have hproj : ContDiff ℝ ∞ (fun v : Vec => v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff
  have he : 18*C=3*(A+D) := by dsimp [A,D]; ring
  rw [he]
  intro t ht x
  constructor
  · apply freeWave_bound_global (hproj.comp hE) (add_nonneg hA hD) _ _ _ ht
    · intro y
      exact (vm32 _ i).trans ((hAb y).1.trans (le_add_of_nonneg_right hD))
    · intro y n hn
      have hh : |fderiv ℝ (fun u => E u i) y n|≤A := by simpa only [hn,mul_one] using (hAb y).2.1 i n
      exact hh.trans (le_add_of_nonneg_right hD)
    · intro y
      exact (hDb y).2.2 i |>.trans (le_add_of_nonneg_left hA)
  · apply freeWave_bound_global (hproj.comp hB) (add_nonneg hA hD) _ _ _ ht
    · intro y
      exact (vm32 _ i).trans ((hDb y).1.trans (le_add_of_nonneg_left hA))
    · intro y n hn
      have hh : |fderiv ℝ (fun u => B u i) y n|≤D := by simpa only [hn,mul_one] using (hDb y).2.1 i n
      exact hh.trans (le_add_of_nonneg_left hA)
    · intro y
      rw [abs_neg]
      exact (hAb y).2.2 i |>.trans (le_add_of_nonneg_right hD)

lemma freeWave_coordinate_lipschitz_of_low_jets {E B : Vec → Vec}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    {C : ℝ} (hC : 0≤C)
    (hEj : ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k E x‖≤C)
    (hBj : ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k B x‖≤C) (i : Fin 3) :
    ∀ t∈Icc (0:ℝ) 1, ∀ x y : Vec,
      |freeWave (fun z => E z i) (fun z => curl B z i) (t,y)-
        freeWave (fun z => E z i) (fun z => curl B z i) (t,x)|≤18*C*‖y-x‖ ∧
      |freeWave (fun z => B z i) (fun z => -curl E z i) (t,y)-
        freeWave (fun z => B z i) (fun z => -curl E z i) (t,x)|≤18*C*‖y-x‖ := by
  let A := 3*C
  let D := 3*C
  have hA : 0≤A := by positivity
  have hD : 0≤D := by positivity
  have hAb := spatial_lipschitz_of_low_jets hE hC hEj
  have hDb := spatial_lipschitz_of_low_jets hB hC hBj
  have hproj : ContDiff ℝ ∞ (fun v : Vec => v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff
  have he : 18*C=3*(A+D) := by dsimp [A,D]; ring
  rw [he]
  intro t ht x y
  constructor
  · apply freeWave_lipschitz (hproj.comp hE)
      (hproj.continuous.comp (contDiff_curl hB).continuous) (add_nonneg hA hD) _ _ _ ht
    · intro z z'
      exact (vm32 (E z'-E z) i).trans ((hAb z z').1.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (norm_nonneg _)))
    · intro z z' n hn
      have hh : |fderiv ℝ (fun u => E u i) z' n-fderiv ℝ (fun u => E u i) z n|≤A*‖z'-z‖ := by
        simpa only [hn,mul_one] using (hAb z z').2.1 i n
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (norm_nonneg _))
    · intro z z'
      exact ((hDb z z').2.2 i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (norm_nonneg _))
  · apply freeWave_lipschitz (hproj.comp hB)
      ((hproj.continuous.comp (contDiff_curl hE).continuous).neg) (add_nonneg hA hD) _ _ _ ht
    · intro z z'
      exact (vm32 (B z'-B z) i).trans ((hDb z z').1.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (norm_nonneg _)))
    · intro z z' n hn
      have hh : |fderiv ℝ (fun u => B u i) z' n-fderiv ℝ (fun u => B u i) z n|≤D*‖z'-z‖ := by
        simpa only [hn,mul_one] using (hDb z z').2.1 i n
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (norm_nonneg _))
    · intro z z'
      simpa only [Function.comp_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm] using
        ((hAb z z').2.2 i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (norm_nonneg _))

end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

variable {ι : Type*} {d : ι → Datum}
variable {A P L J : ℝ} (hA : 0≤A) (hL : 0≤L) (hJ : 0≤J)
variable (hf : ∀ j z, |(d j).f₀ z|≤A)
variable (hp : ∀ j x v, P<‖v‖ → (d j).f₀ (x,v)=0)
variable (hl : ∀ j x y v, |(d j).f₀ (y,v)-(d j).f₀ (x,v)|≤L*‖y-x‖)
variable (hEj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (d j).E₀ x‖≤J)
variable (hBj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (d j).B₀ x‖≤J)

include hA hf hp in
lemma family_datum_moment_bounds :
    ∃ C : ℝ, 0≤C ∧ ∀ j x, |rho (d j).f₀ x|≤C ∧ ‖current (d j).f₀ x‖≤C := by
  obtain ⟨B,hB,hb⟩ := vm36 (H:=fun _ => (1:ℝ)) continuousOn_const A P hA
  obtain ⟨C,hC,hc⟩ := vm36
    (((vm6 (k:=1)).continuous.comp continuous_snd).continuousOn) A P hA
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  intro j x
  constructor
  · have hh := hb (d j).f₀ (hf j) (hp j) x (basis 0) (by simp [basis,PiLp.norm_single])
    simp only [smul_eq_mul,mul_one,Real.norm_eq_abs] at hh
    exact hh.trans (le_add_of_nonneg_right hC)
  · exact (hc (d j).f₀ (hf j) (hp j) x (basis 0) (by simp [basis,PiLp.norm_single])).trans (le_add_of_nonneg_left hB)

include hA hf hp in
lemma family_datumElectricFlux_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ j (t : ℝ) (x y : Vec), x≠y →
      ‖vm10 (vm14 (d j)) t x i y‖≤C/coneRadius x y := by
  obtain ⟨C,hC,hbound⟩ := vm36 (continuousOn_datumElectricFluxKernel i) A P hA
  refine ⟨C,hC,?_⟩
  intro j t x y hxy
  rw [datumElectricFlux_eq,norm_smul,coneRadius,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (x-y)))]
  simpa only [div_eq_mul_inv,mul_comm C,coneRadius] using
    mul_le_mul_of_nonneg_left (hbound (d j).f₀ (hf j) (hp j) y (vm0 x y) (vm22 hxy))
      (inv_nonneg.mpr (norm_nonneg _))

include hA hf hp in
lemma family_datumMagneticFlux_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ j (t : ℝ) (x y : Vec), x≠y →
      ‖vm8 (vm14 (d j)) t x i y‖≤C/coneRadius x y := by
  obtain ⟨C,hC,hbound⟩ := vm36 (continuousOn_datumMagneticFluxKernel i) A P hA
  refine ⟨C,hC,?_⟩
  intro j t x y hxy
  rw [datumMagneticFlux_eq,norm_smul,coneRadius,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (x-y)))]
  simpa only [div_eq_mul_inv,mul_comm C,coneRadius] using
    mul_le_mul_of_nonneg_left (hbound (d j).f₀ (hf j) (hp j) y (vm0 x y) (vm22 hxy))
      (inv_nonneg.mpr (norm_nonneg _))

end RVM

end

end OAI

end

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

def vm1 (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, vm1 (fun y => F y i) x i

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

def vm3 (s : Solution ι) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ a, ∀ t ∈ Icc 0 T, tsupport (fun z => s.f a (t, z)) ⊆ K

end RVMS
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

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]

theorem picard_particle_bound {σ : Species ι} {s : Solution ι} {E B : Field}
    (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) (hf : ∀ b, ContDiff ℝ ∞ (s.f b))
    (hV : TransportFor σ s E B) {A R P L T : ℝ} (hL : 0 ≤ L) 
    (h0 : ∀ b z, |s.f b (0,z)| ≤ A) (hs : ∀ b (z : Phase), s.f b (0,z) ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ P)
    (hEB : RVM.LocalFieldBound T (R+T) L E B) (b : ι) :
    RVM.LocalParticleBound T A (R+T) (P+2*|σ.kappa b| *L*T) (s.f b) := by
  let q : RVM.Solution := ⟨s.f b,E,B⟩
  let e : RVM.Field := fun p => σ.kappa b • E p
  let m : RVM.Field := fun p => σ.kappa b • B p
  obtain ⟨F⟩ := RVM.exists_smoothLorentzFlow (show ContDiff ℝ ∞ e from (contDiff_const (c:=σ.kappa b)).smul hE)
    (show ContDiff ℝ ∞ m from (contDiff_const (c:=σ.kappa b)).smul hB)
  have hv : RVM.TransportFor q e m := by
    intro t z
    change fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • E (t,z.1)+RVM.cross (velocity z.2) (σ.kappa b • B (t,z.1))) = 0
    rw [RVM.cross_smul_right, ← smul_add]; exact hV b t z
  have hscale (v : Vec) (h : ‖v‖ ≤ L) : ‖σ.kappa b • v‖ ≤ |σ.kappa b| *L := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  intro t ht x v
  refine ⟨F.transported_sup_bound (s:=q) (hf b) hv (h0 b) t (x,v),?_⟩
  intro hn
  have hh := F.transported_phase_bound (s:=q) (hf b) hv (hs b) (mul_nonneg (abs_nonneg _) hL)
    (fun r hr y hy => hscale _ (hEB r hr y hy).1) (fun r hr y hy => hscale _ (hEB r hr y hy).2) ht (x,v) hn
  exact ⟨hh.1.trans (by linarith [ht.2]),hh.2.trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*(|σ.kappa b| *L) by positivity)])⟩
end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5

namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι]

/-- A density and the common fields. This slice need not solve single-species Maxwell. -/
def sourceSlice (s : Solution ι) (b : ι) : RVM.Solution := ⟨s.f b,s.E,s.B⟩

omit [Fintype ι] in
lemma sourceSlice_compact {s : Solution ι} (hc : vm3 s) (b : ι) :
    RVM.vm3 (sourceSlice s b) := by
  intro T ht
  obtain ⟨K,hK,h⟩ := hc T ht
  exact ⟨K,hK,h b⟩

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι}
/-- Kernel adapter only: these scaled fields need not solve Maxwell for this density. -/
def kernelSlice (σ : Species ι) (s : Solution ι) (b : ι) : RVM.Solution :=
  ⟨s.f b, fun p => σ.kappa b • s.E p, fun p => σ.kappa b • s.B p⟩
end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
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

/-- Total signed charge density as a spacetime function. -/
def totalRho (σ : Species ι) (s : Solution ι) : ℝ × Vec → ℝ :=
  fun p => ∑ b, σ.weight b * RVM.rho (fun z => s.f b (p.1,z)) p.2
/-- Total signed current as a spacetime field. -/
def totalCurrent (σ : Species ι) (s : Solution ι) : RVM.Field :=
  fun p => ∑ b, σ.weight b • RVM.current (fun z => s.f b (p.1,z)) p.2

lemma electricMomentDensity_finsum {ρ : ι → ℝ × Vec → ℝ} {j : ι → RVM.Field} (c : ι → ℝ)
    (hρ : ∀ b, ContDiff ℝ ∞ (ρ b)) (hj : ∀ b, ContDiff ℝ ∞ (j b)) (T : ℝ) (x : Vec) (i : Fin 3) (z : Vec) :
    RVM.vm37 (fun p => ∑ b, c b * ρ b p) (fun p => ∑ b, c b • j b p) T x i z =
      ∑ b, c b * RVM.vm37 (ρ b) (j b) T x i z := by
  unfold RVM.vm37
  have hji : (fun p => (∑ b, c b • j b p) i) = fun p => ∑ b, c b * j b p i := by
    funext p; exact vec_finsum_apply c (fun b => j b p) i
  rw [hji, dirD_finsum c (fun b => (hρ b).differentiable (by simp)),
    dirD_finsum c (fun b => (RVM.vm4 (hj b) i).differentiable (by simp))]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma magneticMomentDensity_finsum {j : ι → RVM.Field} (c : ι → ℝ)
    (hj : ∀ b, ContDiff ℝ ∞ (j b)) (T : ℝ) (x : Vec) (i : Fin 3) (z : Vec) :
    RVM.vm38 (fun p => ∑ b, c b • j b p) T x i z =
      ∑ b, c b * RVM.vm38 (j b) T x i z := by
  unfold RVM.vm38
  have hji : ∀ k : Fin 3, (fun p => (∑ b, c b • j b p) k) = fun p => ∑ b, c b * j b p k := by
    intro k; funext p; exact vec_finsum_apply c (fun b => j b p) k
  rw [hji, hji, dirD_finsum c (fun b => (RVM.vm4 (hj b) _).differentiable (by simp)),
    dirD_finsum c (fun b => (RVM.vm4 (hj b) _).differentiable (by simp))]
  simp only [vec_finsum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Multispecies electric cone-boundary term (initial-time data at time `a`). -/
def vm47 (σ : Species ι) (s : Solution ι) (T : ℝ) (x : Vec) (i : Fin 3) (a : ℝ) : ℝ :=
  RVM.freeWave (fun y => s.E (a,y) i) (fun y => RVM.curl (fun z => s.B (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, (T-a)^2*RVM.dot n.1
      (RVM.vm10 (kernelSlice σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.sphereMeasure)) -
    (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere, (T-a)*n.1 i*totalRho σ s (a,x+(T-a) • n.1) ∂(RVM.sphereMeasure)) -
    RVM.waveK (fun y => totalCurrent σ s (a,y) i) (T-a,x)

/-- Multispecies magnetic cone-boundary term. -/
def vm48 (σ : Species ι) (s : Solution ι) (T : ℝ) (x : Vec) (i : Fin 3) (a : ℝ) : ℝ :=
  RVM.freeWave (fun y => s.B (a,y) i) (fun y => -RVM.curl (fun z => s.E (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, (T-a)^2*RVM.dot n.1
      (RVM.vm8 (kernelSlice σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.sphereMeasure)) +
    (4*Real.pi)⁻¹ * (∫ n : RVM.Sphere,
      (T-a)*n.1 (RVM.curlA i)*totalCurrent σ s (a,x+(T-a) • n.1) (RVM.curlB i) -
      (T-a)*n.1 (RVM.curlB i)*totalCurrent σ s (a,x+(T-a) • n.1) (RVM.curlA i) ∂(RVM.sphereMeasure))

def vm20 (σ : Species ι) (s : Solution ι) (t : ℝ) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i => vm47 σ s t x i 0)
def vm21 (σ : Species ι) (s : Solution ι) (t : ℝ) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i => vm48 σ s t x i 0)

lemma msElectricBoundary_initial_congr {s s' : Solution ι}
    (hf : ∀ b z, s.f b (0,z)=s'.f b (0,z)) (hE : ∀ x, s.E (0,x)=s'.E (0,x))
    (hB : ∀ x, s.B (0,x)=s'.B (0,x)) {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    vm47 σ s t x i 0 = vm47 σ s' t x i 0 := by
  have hflux (b : ι) (n : RVM.Sphere) : RVM.vm10 (kernelSlice σ s b) t x i (x+t • n.1)=
      RVM.vm10 (kernelSlice σ s' b) t x i (x+t • n.1) := by
    have hr : RVM.coneRadius x (x+t • n.1)=t := by
      simpa only [sub_zero] using RVM.coneBoundary_radius ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.vm10 RVM.vm9
    dsimp only
    rw [hr,sub_self]
    simp only [kernelSlice]
    simp_rw [hf b]
  unfold vm47
  simp only [sub_zero]
  simp_rw [hE,hB,hflux]
  simp only [totalRho,totalCurrent,RVM.rho,RVM.current,hf]

lemma msMagneticBoundary_initial_congr {s s' : Solution ι}
    (hf : ∀ b z, s.f b (0,z)=s'.f b (0,z)) (hE : ∀ x, s.E (0,x)=s'.E (0,x))
    (hB : ∀ x, s.B (0,x)=s'.B (0,x)) {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    vm48 σ s t x i 0 = vm48 σ s' t x i 0 := by
  have hflux (b : ι) (n : RVM.Sphere) : RVM.vm8 (kernelSlice σ s b) t x i (x+t • n.1)=
      RVM.vm8 (kernelSlice σ s' b) t x i (x+t • n.1) := by
    have hr : RVM.coneRadius x (x+t • n.1)=t := by
      simpa only [sub_zero] using RVM.coneBoundary_radius ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.vm8 RVM.vm9
    dsimp only
    rw [hr,sub_self]
    simp only [kernelSlice]
    simp_rw [hf b]
  unfold vm48
  simp only [sub_zero]
  simp_rw [hE,hB,hflux]
  simp only [totalCurrent,RVM.current,hf]

/-- The time-independent solution built from initial data (boundary terms only read time 0). -/
def vm2 (d : Datum ι) : Solution ι :=
  ⟨fun b p => d.f₀ b p.2, fun p => d.E₀ p.2, fun p => d.B₀ p.2⟩

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {E B : Field}
private lemma frozen_transport (hV : TransportFor σ s E B) (b : ι) :
    RVM.TransportFor (kernelSlice σ {s with E:=E,B:=B} b) (kernelSlice σ {s with E:=E,B:=B} b).E (kernelSlice σ {s with E:=E,B:=B} b).B := by
  intro t z
  change fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • E (t,z.1)+RVM.cross (velocity z.2) (σ.kappa b • B (t,z.1))) = 0
  rw [RVM.cross_smul_right, ← smul_add]; exact hV b t z

theorem mixed_electric_coordinate (hf : ∀ b, ContDiff ℝ ∞ (s.f b)) (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (he : ContDiff ℝ ∞ s.E) (hb : ContDiff ℝ ∞ s.B) (hc : vm3 s)
    (hV : TransportFor σ s E B) (hM : MaxwellFor σ s)
    (hr : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2))
    (hj : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)) {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    s.E (t,x) i = vm47 σ s t x i 0 + (4*Real.pi)⁻¹ *
      ∑ b, σ.weight b * (∫ z in ball (0:Vec) t, RVM.vm7 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z) i) := by
    have hR : ContDiff ℝ ∞ (totalRho σ s) := ContDiff.sum fun b _ => (contDiff_const (c:=σ.weight b)).mul (hr b)
    have hJ : ContDiff ℝ ∞ (totalCurrent σ s) := ContDiff.sum fun b _ => (contDiff_const (c:=σ.weight b)).smul (hj b)
    have hz := RVM.maxwell_electric_potential_representation he hb hJ hR ht.le
      (fun r h y => (hM r h.1 y).1) (fun r h y => (hM r h.1.le y).2.1)
      (fun r h y => by rw [← RVM.spaceDiv_slice (he.differentiable (by simp))]; exact (hM r h.1.le y).2.2.1) x i
    rw [RVM.electricPotentialComponent_ball hR hJ ht] at hz
    change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t, RVM.vm37 (totalRho σ s) (totalCurrent σ s) t x i z) - _ - _) at hz
    have H (b : ι) := RVM.integrated_electricMomentDensity_transport (s:=kernelSlice σ {s with E:=E,B:=B} b)
      (((hf b).of_le (by simp)).contDiffOn) (((contDiff_const (c:=σ.kappa b)).smul hE).of_le (by simp)).contDiffOn
      (((contDiff_const (c:=σ.kappa b)).smul hB).of_le (by simp)).contDiffOn (sourceSlice_compact hc b) (frozen_transport hV b) (hr b) (hj b) ht x i
    unfold totalRho totalCurrent at hz
    simp_rw [electricMomentDensity_finsum σ.weight (fun b => hr b) hj] at hz
    rw [integral_finset_sum _ (fun b _ => (RVM.integrableOn_electricMomentDensity (hr b) (hj b) ht.le x i).const_mul _)] at hz
    dsimp only [kernelSlice] at H
    simp_rw [integral_const_mul, H] at hz
    simp_rw [RVM.spaceCurl_slice (hb.differentiable (by simp))] at hz
    simp only [vm47, totalCurrent, totalRho, sub_zero, mul_sub, Finset.sum_sub_distrib] at hz ⊢
    rw [hz]; simp only [kernelSlice, RVM.vm10, RVM.vm8]; ring

theorem mixed_magnetic_coordinate (hf : ∀ b, ContDiff ℝ ∞ (s.f b)) (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (he : ContDiff ℝ ∞ s.E) (hb : ContDiff ℝ ∞ s.B) (hc : vm3 s)
    (hV : TransportFor σ s E B) (hM : MaxwellFor σ s)
    (hr : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2))
    (hj : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)) {t : ℝ} (ht : 0<t) (x : Vec) (i : Fin 3) :
    s.B (t,x) i = vm48 σ s t x i 0 + (4*Real.pi)⁻¹ *
      ∑ b, σ.weight b * (∫ z in ball (0:Vec) t, RVM.vm15 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z) i) := by
    have hR : ContDiff ℝ ∞ (totalRho σ s) := ContDiff.sum fun b _ => (contDiff_const (c:=σ.weight b)).mul (hr b)
    have hJ : ContDiff ℝ ∞ (totalCurrent σ s) := ContDiff.sum fun b _ => (contDiff_const (c:=σ.weight b)).smul (hj b)
    have hz := RVM.maxwell_magnetic_potential_representation he hb hJ ht.le
      (fun r h y => (hM r h.1.le y).1) (fun r h y => (hM r h.1 y).2.1)
      (fun r h y => by rw [← RVM.spaceDiv_slice (hb.differentiable (by simp))]; exact (hM r h.1.le y).2.2.2) x i
    rw [RVM.magneticPotentialComponent_ball hJ ht] at hz
    change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t, RVM.vm38 (totalCurrent σ s) t x i z) + _) at hz
    have H (b : ι) := RVM.integrated_magneticMomentDensity_transport (s:=kernelSlice σ {s with E:=E,B:=B} b)
      (((hf b).of_le (by simp)).contDiffOn) (((contDiff_const (c:=σ.kappa b)).smul hE).of_le (by simp)).contDiffOn
      (((contDiff_const (c:=σ.kappa b)).smul hB).of_le (by simp)).contDiffOn (sourceSlice_compact hc b) (frozen_transport hV b) (hj b) ht x i
    unfold totalCurrent at hz
    simp_rw [magneticMomentDensity_finsum σ.weight hj] at hz
    rw [integral_finset_sum _ (fun b _ => (RVM.integrableOn_magneticMomentDensity (hj b) t x i).const_mul _)] at hz
    dsimp only [kernelSlice] at H
    simp_rw [integral_const_mul, H] at hz
    simp_rw [RVM.spaceCurl_slice (he.differentiable (by simp))] at hz
    simp only [vm48, totalCurrent, totalRho, sub_zero, mul_sub, Finset.sum_sub_distrib] at hz ⊢
    rw [hz]; simp only [kernelSlice, RVM.vm10, RVM.vm8]; ring

private lemma bound_sum {F U : Vec} {g : ι → Vec → Vec} {c C : ι → ℝ} {D t : ℝ}
    (ht : 0<t) (hU : ‖U‖ ≤ D) (hi : ∀ b, IntegrableOn (g b) (ball (0:Vec) t))
    (hrep : ∀ i : Fin 3, F i = U i + (4*Real.pi)⁻¹ * ∑ b, c b * ∫ z in ball (0:Vec) t, g b z i)
    (hd : ∀ b z, 0<‖z‖ → ‖z‖≤t → ‖g b z‖≤ C b / ‖z‖^2) :
    ‖F‖ ≤ D + (∑ b, |c b| * C b)*t := by
  let I (b : ι) := (4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, g b z
  have hI b : ‖I b‖ ≤ C b*t := by
    apply RVM.scaled_kernel_tip_le_on ht.le (hi b)
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    exact hd b z (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz).le
  have hproj (b : ι) (i : Fin 3) : (∫ z in ball (0:Vec) t, g b z) i = ∫ z in ball (0:Vec) t, g b z i :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm (hi b)).symm
  have eq : F = U + ∑ b, c b • I b := by
    ext i
    rw [hrep, PiLp.add_apply, vec_finsum_apply, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    simp only [I,PiLp.smul_apply,smul_eq_mul,hproj]; ring
  rw [eq, Finset.sum_mul]; apply (norm_add_le _ _).trans (add_le_add hU ((norm_sum_le _ _).trans _))
  apply Finset.sum_le_sum; intro b _; rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hI b) (abs_nonneg _)

theorem mixed_fields_bound (hf : ∀ b, ContDiff ℝ ∞ (s.f b)) (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B)
    (he : ContDiff ℝ ∞ s.E) (hb : ContDiff ℝ ∞ s.B) (hc : vm3 s)
    (hV : TransportFor σ s E B) (hM : MaxwellFor σ s)
    (hr : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2))
    (hj : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)) {t D : ℝ} (ht : 0<t) (x : Vec) (C : ι → ℝ)
    (hD : ‖vm20 σ s t x‖ ≤ D ∧ ‖vm21 σ s t x‖ ≤ D)
    (hd : ∀ b (z : Vec), 0<‖z‖ → ‖z‖≤t →
      ‖RVM.vm7 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z)‖ ≤ C b / ‖z‖^2 ∧
      ‖RVM.vm15 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z)‖ ≤ C b / ‖z‖^2) :
    ‖s.E (t,x)‖ ≤ D + (∑ b, |σ.weight b| * C b)*t ∧ ‖s.B (t,x)‖ ≤ D + (∑ b, |σ.weight b| * C b)*t := by
  constructor
  · exact bound_sum (g:=fun b z => RVM.vm7 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z)) ht hD.1
      (fun b => RVM.integrableOn_retardedElectricDensity_le (s:=kernelSlice σ {s with E:=E,B:=B} b)
        (((hf b).of_le (by simp)).contDiffOn) (((contDiff_const (c:=σ.kappa b)).smul hE).of_le (by simp)).contDiffOn
        (((contDiff_const (c:=σ.kappa b)).smul hB).of_le (by simp)).contDiffOn (sourceSlice_compact hc b) ht.le le_rfl x)
      (mixed_electric_coordinate hf hE hB he hb hc hV hM hr hj ht x) (fun b z hz hzt => (hd b z hz hzt).1)
  · exact bound_sum (g:=fun b z => RVM.vm15 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z)) ht hD.2
      (fun b => RVM.integrableOn_retardedMagneticDensity_le (s:=kernelSlice σ {s with E:=E,B:=B} b)
        (((hf b).of_le (by simp)).contDiffOn) (((contDiff_const (c:=σ.kappa b)).smul hE).of_le (by simp)).contDiffOn
        (((contDiff_const (c:=σ.kappa b)).smul hB).of_le (by simp)).contDiffOn (sourceSlice_compact hc b) ht.le le_rfl x)
      (mixed_magnetic_coordinate hf hE hB he hb hc hV hM hr hj ht x) (fun b z hz hzt => (hd b z hz hzt).2)
end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {E B : Field}

structure PicardStepRegular (σ : Species ι) (s : Solution ι) (E B : Field) : Prop where
  hf : ∀ b, ContDiff ℝ ∞ (s.f b)
  hE : ContDiff ℝ ∞ E
  hB : ContDiff ℝ ∞ B
  he : ContDiff ℝ ∞ s.E
  hb : ContDiff ℝ ∞ s.B
  hc : vm3 s
  hv : TransportFor σ s E B
  hm : MaxwellFor σ s
  hr : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2)
  hj : ∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)
private lemma bound_sum_next {F U : Vec} {g : ι → Vec → Vec} {c C : ι → ℝ} {D t : ℝ}
    (ht : 0<t) (hU : ‖U‖ ≤ D) (hi : ∀ b, IntegrableOn (g b) (ball (0:Vec) t))
    (hrep : ∀ i : Fin 3, F i = U i + (4*Real.pi)⁻¹ * ∑ b, c b * ∫ z in ball (0:Vec) t, g b z i)
    (hd : ∀ b z, 0<‖z‖ → ‖z‖≤t → ‖g b z‖≤ C b / ‖z‖^2) :
    ‖F‖ ≤ D + (∑ b, |c b| * C b)*t := by
  let I (b : ι) := (4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t, g b z
  have hI b : ‖I b‖ ≤ C b*t := by
    apply RVM.scaled_kernel_tip_le_on ht.le (hi b)
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    exact hd b z (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz).le
  have hproj (b : ι) (i : Fin 3) : (∫ z in ball (0:Vec) t, g b z) i = ∫ z in ball (0:Vec) t, g b z i :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm (hi b)).symm
  have eq : F = U + ∑ b, c b • I b := by
    ext i
    rw [hrep, PiLp.add_apply, vec_finsum_apply, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    simp only [I,PiLp.smul_apply,smul_eq_mul,hproj]; ring
  rw [eq, Finset.sum_mul]; apply (norm_add_le _ _).trans (add_le_add hU ((norm_sum_le _ _).trans _))
  apply Finset.sum_le_sum; intro b _; rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hI b) (abs_nonneg _)

private lemma compare_sum {F G U V : Vec} {f g : ι → Vec → Vec} {c C : ι → ℝ} {D t : ℝ}
    (ht : 0<t) (hU : ‖U-V‖ ≤ D) (hf : ∀ b, IntegrableOn (f b) (ball (0:Vec) t))
    (hg : ∀ b, IntegrableOn (g b) (ball (0:Vec) t))
    (hF : ∀ i : Fin 3, F i = U i + (4*Real.pi)⁻¹ * ∑ b, c b * ∫ z in ball (0:Vec) t, f b z i)
    (hG : ∀ i : Fin 3, G i = V i + (4*Real.pi)⁻¹ * ∑ b, c b * ∫ z in ball (0:Vec) t, g b z i)
    (hd : ∀ b z, 0<‖z‖ → ‖z‖≤t → ‖f b z-g b z‖≤ C b / ‖z‖^2) :
    ‖F-G‖ ≤ D + (∑ b, |c b| * C b)*t := by
  apply bound_sum_next (g:=fun b z => f b z-g b z) ht hU (fun b => (hf b).sub (hg b)) _ hd
  intro i
  have pr (g : Vec → Vec) (h : Integrable g (volume.restrict (ball (0:Vec) t))) : IntegrableOn (fun z => g z i) (ball (0:Vec) t) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp h
  simp only [PiLp.sub_apply,hF,hG,integral_sub (pr _ (hf _)) (pr _ (hg _)),mul_sub,Finset.sum_sub_distrib]; ring
private lemma electric_integrable (h : PicardStepRegular σ s E B) (b : ι) {t : ℝ} (ht : 0<t) (x : Vec) :
    IntegrableOn (fun z => RVM.vm7 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z)) (ball (0:Vec) t) :=
  RVM.integrableOn_retardedElectricDensity_le (s:=kernelSlice σ {s with E:=E,B:=B} b)
    (((h.hf b).of_le (by simp)).contDiffOn) (((contDiff_const (c:=σ.kappa b)).smul h.hE).of_le (by simp)).contDiffOn
    (((contDiff_const (c:=σ.kappa b)).smul h.hB).of_le (by simp)).contDiffOn (sourceSlice_compact h.hc b) ht.le le_rfl x
private lemma magnetic_integrable (h : PicardStepRegular σ s E B) (b : ι) {t : ℝ} (ht : 0<t) (x : Vec) :
    IntegrableOn (fun z => RVM.vm15 (kernelSlice σ {s with E:=E,B:=B} b) t x (x+z)) (ball (0:Vec) t) :=
  RVM.integrableOn_retardedMagneticDensity_le (s:=kernelSlice σ {s with E:=E,B:=B} b)
    (((h.hf b).of_le (by simp)).contDiffOn) (((contDiff_const (c:=σ.kappa b)).smul h.hE).of_le (by simp)).contDiffOn
    (((contDiff_const (c:=σ.kappa b)).smul h.hB).of_le (by simp)).contDiffOn (sourceSlice_compact h.hc b) ht.le le_rfl x
theorem uniform_picard_comparison (σ : Species ι) (A P L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {s s' : Solution ι} {E B E' B' : Field},
      PicardStepRegular σ s E B → PicardStepRegular σ s' E' B' →
      ∀ T : ℝ, T≤1 →
      (∀ b r, r∈Icc 0 T → ∀ x v, |s.f b (r,x,v)|≤A ∧ |s'.f b (r,x,v)|≤A) →
      (∀ b r, r∈Icc 0 T → ∀ x v, P<‖v‖ → s.f b (r,x,v)=0 ∧ s'.f b (r,x,v)=0) →
      RVM.GlobalFieldBound T L E B → RVM.GlobalFieldBound T L E' B' →
      ∀ t∈Ioc 0 T, ∀ x x' : Vec, ∀ D H J : ℝ,
      (‖vm20 σ s t x-vm20 σ s' t x'‖≤D ∧
       ‖vm21 σ s t x-vm21 σ s' t x'‖≤D) →
      (∀ b r, r∈Icc 0 T → ∀ z v, |s.f b (r,x+z,v)-s'.f b (r,x'+z,v)|≤H) →
      (∀ r∈Icc 0 T, ∀ z, ‖E (r,x+z)-E' (r,x'+z)‖≤J ∧ ‖B (r,x+z)-B' (r,x'+z)‖≤J) →
      ‖s.E (t,x)-s'.E (t,x')‖≤D+C*(max H J)*t ∧ ‖s.B (t,x)-s'.B (t,x')‖≤D+C*(max H J)*t := by
  choose c hc hk using fun b => RVM.uniform_retarded_density_lipschitz A P (|σ.kappa b| *L)
  let K := fun b => 1+|σ.kappa b|
  refine ⟨∑ b, |σ.weight b| *(c b*K b), Finset.sum_nonneg (fun b _ => by have := hc b; dsimp [K]; positivity),?_⟩
  intro s s' E B E' B' a a' T hT hab hp hEB hEB' t ht x x' D H J hbd hf hdiff
  let m := max H J
  have hm : 0 ≤ m := (norm_nonneg _).trans (((hdiff 0 ⟨le_rfl,ht.1.le.trans ht.2⟩ 0).1).trans (le_max_right H J))
  let S := fun b => kernelSlice σ {s with E:=E,B:=B} b
  let S' := fun b => kernelSlice σ {s' with E:=E',B:=B'} b
  have scale (b : ι) {v : Vec} {l : ℝ} (h : ‖v‖≤l) : ‖σ.kappa b • v‖≤|σ.kappa b| *l := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have dens (b : ι) (z : Vec) (hz : 0<‖z‖) (hzt : ‖z‖≤t) : ‖RVM.vm7 (S b) t x (x+z)-RVM.vm7 (S' b) t x' (x'+z)‖ ≤ c b*(K b*m)/‖z‖^2 ∧ ‖RVM.vm15 (S b) t x (x+z)-RVM.vm15 (S' b) t x' (x'+z)‖ ≤ c b*(K b*m)/‖z‖^2 := by
    have hr : t-‖z‖∈Icc 0 T := ⟨by linarith,by linarith [ht.2,norm_nonneg z]⟩
    have sc {u v : Vec} (h : ‖u-v‖≤J) : ‖σ.kappa b • u-σ.kappa b • v‖ ≤ K b*m := by
      rw [← smul_sub]; exact (scale b (h.trans (le_max_right H J))).trans (by dsimp [K]; nlinarith)
    exact hk b (S b) (S' b) T hT (a.hf b) (a'.hf b) (sourceSlice_compact a.hc b) (sourceSlice_compact a'.hc b)
      (hab b) (hp b) (fun r hr y => ⟨scale b (hEB r hr y).1,scale b (hEB r hr y).2,scale b (hEB' r hr y).1,scale b (hEB' r hr y).2⟩)
      t ⟨ht.1.le,ht.2⟩ x x' z hz hzt (K b*m) (fun v => ((hf b _ hr z v).trans (le_max_left H J)).trans (by dsimp [K]; nlinarith [mul_nonneg (abs_nonneg (σ.kappa b)) hm]))
      (sc (hdiff _ hr z).1) (sc (hdiff _ hr z).2)
  have eq : (∑ b, |σ.weight b| *(c b*K b))*max H J = ∑ b, |σ.weight b| *(c b*(K b*m)) := by
    simp [Finset.sum_mul,m,mul_assoc]
  rw [eq]; constructor
  · exact compare_sum ht.1 hbd.1 (fun b => electric_integrable a b ht.1 x) (fun b => electric_integrable a' b ht.1 x')
      (mixed_electric_coordinate a.hf a.hE a.hB a.he a.hb a.hc a.hv a.hm a.hr a.hj ht.1 x)
      (mixed_electric_coordinate a'.hf a'.hE a'.hB a'.he a'.hb a'.hc a'.hv a'.hm a'.hr a'.hj ht.1 x')
      (fun b z hz hzt => (dens b z hz hzt).1)
  · exact compare_sum ht.1 hbd.2 (fun b => magnetic_integrable a b ht.1 x) (fun b => magnetic_integrable a' b ht.1 x')
      (mixed_magnetic_coordinate a.hf a.hE a.hB a.he a.hb a.hc a.hv a.hm a.hr a.hj ht.1 x)
      (mixed_magnetic_coordinate a'.hf a'.hE a'.hB a'.he a'.hb a'.hc a'.hv a'.hm a'.hr a'.hj ht.1 x')
      (fun b z hz hzt => (dens b z hz hzt).2)
end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
def FieldDelta (T D : ℝ) (E B E' B' : Field) := ∀ t ∈ Icc 0 T, ∀ x : Vec,
  ‖E (t,x)-E' (t,x)‖ ≤ D ∧ ‖B (t,x)-B' (t,x)‖ ≤ D
def FieldSpatialLip (T N : ℝ) (E B : Field) := ∀ t ∈ Icc 0 T, ∀ x y : Vec,
  ‖E (t,y)-E (t,x)‖ ≤ N*‖y-x‖ ∧ ‖B (t,y)-B (t,x)‖ ≤ N*‖y-x‖

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
open scoped ContDiff
variable {ι : Type} [Fintype ι]
structure IteratedStep (σ : Species ι) (d : Datum ι) (T A R P : ℝ) (s prev : Solution ι) : Prop where
  reg : PicardStepRegular σ s prev.E prev.B
  nonneg : ∀ b p, 0 ≤ s.f b p
  eL : TimeContinuousL2 s.E
  bL : TimeContinuousL2 s.B
  f0 : ∀ b z, s.f b (0,z)=d.f₀ b z
  e0 : ∀ x, s.E (0,x)=d.E₀ x
  b0 : ∀ x, s.B (0,x)=d.B₀ x
  particles : ∀ b, RVM.LocalParticleBound T A R P (s.f b)

variable {σ : Species ι} {d : Datum ι}
end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι}
structure DatumRestartControl (σ : Species ι) (d : Datum ι) (A R P D D₁ A₁ : ℝ) : Prop where
  particle : ∀ b z, |d.f₀ b z|≤A
  support : ∀ b (z : Phase), d.f₀ b z≠0 → ‖z.1‖≤R ∧ ‖z.2‖≤P
  fields : ∀ x, ‖d.E₀ x‖≤D ∧ ‖d.B₀ x‖≤D
  boundary : ∀ t∈Ioc (0:ℝ) 1, ∀ x,
    ‖vm20 σ (vm2 d) t x‖≤D ∧
    ‖vm21 σ (vm2 d) t x‖≤D
  fields_lip : ∀ x y, ‖d.E₀ y-d.E₀ x‖≤D₁*‖y-x‖ ∧ ‖d.B₀ y-d.B₀ x‖≤D₁*‖y-x‖
  boundary_lip : ∀ t∈Ioc (0:ℝ) 1, ∀ x y,
    ‖vm20 σ (vm2 d) t y-vm20 σ (vm2 d) t x‖≤D₁*‖y-x‖ ∧
    ‖vm21 σ (vm2 d) t y-vm21 σ (vm2 d) t x‖≤D₁*‖y-x‖
  particle_lip : ∀ b (z w : Phase), |d.f₀ b z-d.f₀ b w|≤A₁*‖z-w‖

variable {A R P D D₁ A₁ : ℝ}
private lemma common_bounds {g : ι → ℝ} : ∃ M : ℝ, 0 ≤ M ∧ ∀ b, g b ≤ M := by
  refine ⟨∑ b, |g b|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun b => (le_abs_self _).trans ?_⟩
  exact Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg (g i)) (Finset.mem_univ b)

theorem family_picard_invariance (hA : 0≤A) (hR : 0≤R) (hP : 0≤P) (hD : 0≤D) :
    ∃ T L : ℝ, 0<T ∧ T≤1 ∧ 0<L ∧ ∀ (d : Datum ι), DatumRestartControl σ d A R P D D₁ A₁ → 
      RVM.GlobalFieldBound T L (fun p => d.E₀ p.2) (fun p => d.B₀ p.2) ∧
      ∀ U ≤ T, ∀ E B : Field, ContDiff ℝ ∞ E → ContDiff ℝ ∞ B → RVM.GlobalFieldBound U L E B →
      ∀ s : Solution ι, (∀ b, ContDiff ℝ ∞ (s.f b)) → ContDiff ℝ ∞ s.E → ContDiff ℝ ∞ s.B →
      vm3 s → TransportFor σ s E B → MaxwellFor σ s →
      (∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2)) →
      (∀ b, ContDiff ℝ ∞ (fun p : ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)) →
      (∀ b z, s.f b (0,z)=d.f₀ b z) → (∀ x, s.E (0,x)=d.E₀ x) → (∀ x, s.B (0,x)=d.B₀ x) →
      (∀ b, RVM.LocalParticleBound U A (R+1) (P+1) (s.f b)) ∧ RVM.GlobalFieldBound U L s.E s.B := by
  obtain ⟨K,hK,hkm⟩ := common_bounds (g:=fun b => |σ.kappa b|)
  let L := D+1
  have hL : 0<L := by dsimp [L]; linarith
  obtain ⟨C,hC,hden⟩ := RVM.uniform_retarded_density_bound A (P+1) (K*L) hA
  let W := ∑ b, |σ.weight b| * C
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hC
  let Q := 1 + 2*K*L + W
  have hQ : 0<Q := by dsimp [Q]; positivity
  let T := min 1 (1/Q)
  have hT : 0<T := lt_min (by norm_num) (one_div_pos.mpr hQ)
  have ht1 : T≤1 := min_le_left _ _
  have htQ : T*Q≤1 := (le_div_iff₀ hQ).mp (min_le_right _ _)
  have gains (u : ℝ) (hu : u≤T) (c : ℝ) (hc : 0≤c) (hcq : c≤Q) : c*u≤1 := by
    calc c*u ≤ c*T := mul_le_mul_of_nonneg_left hu hc
         _ ≤ Q*T := mul_le_mul_of_nonneg_right hcq hT.le
         _ ≤ 1 := by linarith
  have hDL : D≤L := by dsimp [L]; linarith
  refine ⟨T,L,hT,ht1,hL,?_⟩
  intro d cap
  have hinit := cap.fields
  have hbd := cap.boundary
  refine ⟨fun _ _ x => ⟨(hinit x).1.trans hDL,(hinit x).2.trans hDL⟩,?_⟩
  intro U hU E B hE hB hEB s hf he hb hc hv hm hrho hj h0 he0 hb0
  have part (b : ι) : RVM.LocalParticleBound U A (R+1) (P+1) (s.f b) := by
    have hp0 (i : ι) (z : Phase) (hn : s.f i (0,z)≠0) : ‖z.1‖≤R ∧ ‖z.2‖≤P := by
      rw [h0] at hn
      exact cap.support i z hn
    have hh := picard_particle_bound hE hB hf hv hL.le (fun i z => by rw [h0]; exact cap.particle i z) hp0 (T:=U) (fun t ht x _ => hEB t ht x) b
    intro t ht x v
    refine ⟨(hh t ht x v).1,fun hn => ?_⟩
    obtain ⟨hx,hv'⟩ := (hh t ht x v).2 hn
    have cg := gains U hU (2*|σ.kappa b| *L) (by positivity) (by dsimp [Q]; nlinarith [mul_le_mul_of_nonneg_right (hkm b) hL.le])
    exact ⟨by linarith,by linarith⟩
  refine ⟨part,?_⟩
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with e|hpos
  · subst t; rw [he0,hb0]; exact ⟨(hinit x).1.trans hDL,(hinit x).2.trans hDL⟩
  have bd := hbd t ⟨hpos,ht.2.trans (hU.trans ht1)⟩ x
  have be : vm20 σ s t x = vm20 σ (vm2 d) t x := by
    ext i; exact msElectricBoundary_initial_congr (s':=vm2 d) h0 he0 hb0 hpos x i
  have bb : vm21 σ s t x = vm21 σ (vm2 d) t x := by
    ext i; exact msMagneticBoundary_initial_congr (s':=vm2 d) h0 he0 hb0 hpos x i
  rw [← be,← bb] at bd
  have scale (b : ι) (v : Vec) (h : ‖v‖≤L) : ‖σ.kappa b • v‖≤K*L := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul (hkm b) h (norm_nonneg _) hK
  have bound := mixed_fields_bound hf hE hB he hb hc hv hm hrho hj hpos x (fun _ => C) bd (fun b =>
    hden (kernelSlice σ {s with E:=E,B:=B} b) U (hU.trans ht1)
      (fun r hr z => (part b r hr z.1 z.2).1) (fun r hr y v hn =>
        ⟨((part b r hr y v).2 hn).2,scale b _ (hEB r hr y).1,scale b _ (hEB r hr y).2⟩) t ht x)
  have hw := gains t (ht.2.trans hU) W hW (by dsimp [Q]; nlinarith [mul_nonneg hK hL.le])
  have h : D+W*t ≤ L := by dsimp [L]; linarith
  exact ⟨bound.1.trans h,bound.2.trans h⟩
private lemma familyFrozen {s : Solution ι} {E B : Field} (h : TransportFor σ s E B) (b : ι) :
    RVM.TransportFor (kernelSlice σ {s with E:=E,B:=B} b) (fun p => σ.kappa b • E p) (fun p => σ.kappa b • B p) := by
  intro t z
  change fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • E (t,z.1)+RVM.cross (velocity z.2) (σ.kappa b • B (t,z.1))) = 0
  rw [RVM.cross_smul_right, ← smul_add]; exact h b t z

theorem family_transported_phase_lip (hA₁ : 0≤A₁) {L N : ℝ} (hL : 0≤L) (hN : 0≤N) :
    ∃ G : ℝ, 0≤G ∧ ∀ (d : Datum ι), DatumRestartControl σ d A R P D D₁ A₁ → ∀ {s : Solution ι} {E B : Field}, PicardStepRegular σ s E B →
    (∀ b z, s.f b (0,z)=d.f₀ b z) → ∀ {T : ℝ}, T≤1 → RVM.GlobalFieldBound T L E B →
    FieldSpatialLip T N E B → ∀ b t, t∈Icc 0 T → ∀ z w, |s.f b (t,z)-s.f b (t,w)|≤G*‖z-w‖ := by
  let k := fun b => |σ.kappa b|
  let M := fun b => 1+2*(k b*N)+k b*L
  let g := fun b => A₁*Real.exp (M b)
  have hg b : 0≤g b := by dsimp [g,k]; positivity
  refine ⟨∑ b, g b, Finset.sum_nonneg (fun b _ => hg b),?_⟩
  intro d cap s E B h h0 T hT hEB hx b t ht z w
  have scale {u : Vec} {l : ℝ} (hu : ‖u‖≤l) : ‖σ.kappa b • u‖≤k b*l := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have sc {u v : Vec} {l : ℝ} (hu : ‖u-v‖≤l) : ‖σ.kappa b • u-σ.kappa b • v‖≤k b*l := by rw [← smul_sub]; exact scale hu
  have hk : 0≤k b := abs_nonneg _
  have hh := RVM.transported_comparison (d:=⟨d.f₀ b,d.E₀,d.B₀⟩) (h.hf b) (h.hf b)
    ((contDiff_const (c:=σ.kappa b)).smul h.hE) ((contDiff_const (c:=σ.kappa b)).smul h.hB)
    ((contDiff_const (c:=σ.kappa b)).smul h.hE) ((contDiff_const (c:=σ.kappa b)).smul h.hB)
    (familyFrozen h.hv b) (familyFrozen h.hv b) (h0 b) (h0 b) hA₁
    (mul_nonneg hk hL) (mul_nonneg hk hN) (D:=0) le_rfl (fun u v => cap.particle_lip b u v)
    (fun r hr y => scale (hEB r hr y).2)
    (fun r hr x y => by rw [mul_assoc]; exact sc (hx r hr x y).1)
    (fun r hr x y => by rw [mul_assoc]; exact sc (hx r hr x y).2)
    (by intros; simp) (by intros; simp) ht z w
  simp only [mul_zero,zero_mul,add_zero] at hh
  have hm : 0≤M b := by dsimp [M]; positivity
  have he : Real.exp (M b*t)≤Real.exp (M b) := Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left (ht.2.trans hT) hm)
  have hsum := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => hg j) (Finset.mem_univ b)
  apply hh.trans
  calc
    _ ≤ A₁*‖z-w‖*Real.exp (M b) := mul_le_mul_of_nonneg_left he (mul_nonneg hA₁ (norm_nonneg _))
    _ = g b*‖z-w‖ := by dsimp [g]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

theorem family_transported_delta (hA₁ : 0≤A₁) {L N : ℝ} (hL : 0≤L) (hN : 0≤N) :
    ∃ G : ℝ, 0≤G ∧ ∀ (d : Datum ι), DatumRestartControl σ d A R P D D₁ A₁ → ∀ {s s' : Solution ι} {E B E' B' : Field},
    PicardStepRegular σ s E B → PicardStepRegular σ s' E' B' →
    (∀ b z, s.f b (0,z)=d.f₀ b z) → (∀ b z, s'.f b (0,z)=d.f₀ b z) →
    ∀ {T D : ℝ}, T≤1 → 0≤D → RVM.GlobalFieldBound T L E B → FieldSpatialLip T N E B →
    FieldDelta T D E B E' B' → ∀ b t, t ∈ Icc 0 T → ∀ z, |s.f b (t,z)-s'.f b (t,z)|≤G*D*t := by
  let k := fun b => |σ.kappa b|
  let M := fun b => 1+2*(k b*N)+k b*L
  let g := fun b => A₁*(2*k b)*Real.exp (M b)
  have hg b : 0≤g b := by dsimp [g,k]; positivity
  refine ⟨∑ b, g b, Finset.sum_nonneg (fun b _ => hg b),?_⟩
  intro d cap s s' E B E' B' h h' h0 h0' T D hT hD hEB hx hdiff b t ht z
  have scale {u : Vec} {l : ℝ} (hu : ‖u‖≤l) : ‖σ.kappa b • u‖≤k b*l := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have sc {u v : Vec} {l : ℝ} (hu : ‖u-v‖≤l) : ‖σ.kappa b • u-σ.kappa b • v‖≤k b*l := by rw [← smul_sub]; exact scale hu
  have hk : 0≤k b := abs_nonneg _
  have hh := RVM.transported_comparison (d:=⟨d.f₀ b,d.E₀,d.B₀⟩) (h.hf b) (h'.hf b)
    ((contDiff_const (c:=σ.kappa b)).smul h.hE) ((contDiff_const (c:=σ.kappa b)).smul h.hB)
    ((contDiff_const (c:=σ.kappa b)).smul h'.hE) ((contDiff_const (c:=σ.kappa b)).smul h'.hB)
    (familyFrozen h.hv b) (familyFrozen h'.hv b) (h0 b) (h0' b) hA₁
    (mul_nonneg hk hL) (mul_nonneg hk hN) (mul_nonneg hk hD) (fun u v => cap.particle_lip b u v)
    (fun r hr y => scale (hEB r hr y).2)
    (fun r hr x y => by rw [mul_assoc]; exact sc (hx r hr x y).1)
    (fun r hr x y => by rw [mul_assoc]; exact sc (hx r hr x y).2)
    (fun r hr x => sc (hdiff r hr x).1) (fun r hr x => sc (hdiff r hr x).2) ht z z
  simp only [sub_self,norm_zero,zero_add] at hh
  have hm : 0≤M b := by dsimp [M]; positivity
  have he : Real.exp (M b*t)≤Real.exp (M b) := Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left (ht.2.trans hT) hm)
  have hsum := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => hg j) (Finset.mem_univ b)
  apply hh.trans
  calc
    _ ≤ A₁*(2*(k b*D)*t)*Real.exp (M b) := mul_le_mul_of_nonneg_left he (by have := ht.1; positivity)
    _ = g b*D*t := by unfold g; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hD) ht.1

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι}
namespace Slice
open RVM
variable {η : Type*} {d : η → RVM.Datum}
variable (hd : ∀ j, Continuous (d j).f₀ ∧ HasCompactSupport (d j).f₀)
variable {A P L J : ℝ} (hA : 0≤A) (hL : 0≤L) (hJ : 0≤J)
variable (hf : ∀ j z, |(d j).f₀ z|≤A)
variable (hp : ∀ j x v, P<‖v‖ → (d j).f₀ (x,v)=0)
variable (hl : ∀ j x y v, |(d j).f₀ (y,v)-(d j).f₀ (x,v)|≤L*‖y-x‖)
variable (hEj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (d j).E₀ x‖≤J)
variable (hBj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (d j).B₀ x‖≤J)

include hd hL hp hl in
lemma family_datum_moment_lipschitz :
    ∃ C : ℝ, 0≤C ∧ ∀ j x y, |RVM.rho (d j).f₀ y-RVM.rho (d j).f₀ x|≤C*‖y-x‖ ∧
      ‖RVM.current (d j).f₀ y-RVM.current (d j).f₀ x‖≤C*‖y-x‖ := by
  obtain ⟨B,hB,hb⟩ := vm46 (H:=fun _ => (1:ℝ)) continuousOn_const L P hL
  obtain ⟨C,hC,hc⟩ := vm46
    (((vm6 (k:=1)).continuous.comp continuous_snd).continuousOn) L P hL
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  intro j x y
  constructor
  · have hh := hb (d j).f₀ (hd j).1 (hl j) (hp j) x y (RVM.basis 0) (by simp [RVM.basis,PiLp.norm_single])
    simp only [smul_eq_mul,mul_one,Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (norm_nonneg _))
  · exact (hc (d j).f₀ (hd j).1 (hl j) (hp j) x y (RVM.basis 0) (by simp [RVM.basis,PiLp.norm_single])).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (norm_nonneg _))

include hd hL hp hl in
lemma family_datum_sphere_flux_lipschitz {H : Vec × Vec → Vec}
    (hH : ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ j, ∀ t∈Icc (0:ℝ) 1, ∀ x y : Vec,
      |(4*Real.pi)⁻¹*(∫ n : Sphere, t*RVM.dot n.1 (∫ v, (d j).f₀ (y+t • n.1,v) • H (-n.1,v)) ∂sphereMeasure)-
        (4*Real.pi)⁻¹*(∫ n : Sphere, t*RVM.dot n.1 (∫ v, (d j).f₀ (x+t • n.1,v) • H (-n.1,v)) ∂sphereMeasure)|≤C*‖y-x‖ := by
  obtain ⟨C,hC,hb⟩ := vm46 hH L P hL
  refine ⟨C,hC,?_⟩
  intro q t ht x y
  have hhf := (hd q).1
  have hhc := (hd q).2
  have hb := hb (d q).f₀ hhf (hl q) (hp q)
  have hn (n : Sphere) : ‖n.1‖=1 := mem_sphere_zero_iff_norm.mp n.2
  have hc' (z : Vec) : Continuous (fun n : Sphere =>
      t*RVM.dot n.1 (∫ v, (d q).f₀ (z+t • n.1,v) • H (-n.1,v))) := by
    have hI : Continuous (fun n : Sphere => ∫ v, (d q).f₀ (z+t • n.1,v) • H (-n.1,v)) := by
      apply (continuousOn_datum_velocity_integral hhf hhc hH).comp_continuous
        ((continuous_const.add ((continuous_const : Continuous (fun _ : Sphere => t)).smul continuous_subtype_val)).prodMk continuous_subtype_val.neg)
      intro n
      exact ⟨mem_univ _,by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using hn n⟩
    exact continuous_const.mul ((vm23 (k:=1)).continuous.comp (continuous_subtype_val.prodMk hI))
  have hh := vm42 (hc' y) (hc' x) (C:=C*‖y-x‖) (by
    intro n
    rw [← mul_sub,← dot_sub_right,abs_mul,abs_of_nonneg ht.1]
    have hbd : ‖(∫ v, (d q).f₀ (y+t • n.1,v) • H (-n.1,v))-
        (∫ v, (d q).f₀ (x+t • n.1,v) • H (-n.1,v))‖≤C*‖y-x‖ := by
      simpa only [add_sub_add_right_eq_sub] using hb (x+t • n.1) (y+t • n.1) (-n.1) (by simpa only [norm_neg] using hn n)
    exact (mul_le_mul_of_nonneg_left ((abs_dot_le _ _).trans
      (by simpa only [hn n,one_mul] using hbd)) ht.1).trans
        (mul_le_of_le_one_left (by positivity) ht.2))
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by field_simp)

end Slice
variable {η : Type*} {data : η → Datum ι} (had : ∀ j, Admissible σ (data j))
variable {Amp P Lip Jet : ℝ} (hAmp : 0≤Amp) (hLip : 0≤Lip) (hJet : 0≤Jet)
variable (hf : ∀ j b z, |(data j).f₀ b z|≤Amp)
variable (hp : ∀ j b x v, P<‖v‖ → (data j).f₀ b (x,v)=0)
variable (hl : ∀ j b x y v, |(data j).f₀ b (y,v)-(data j).f₀ b (x,v)|≤Lip*‖y-x‖)
variable (hEj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (data j).E₀ x‖≤Jet)
variable (hBj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (data j).B₀ x‖≤Jet)
private def sliceD (d : Datum ι) (b : ι) : RVM.Datum := ⟨d.f₀ b,d.E₀,d.B₀⟩
private abbrev Q (σ : Species ι) (d : Datum ι) (x : Vec) := totalRho σ (vm2 d) (0,x)
private abbrev J (σ : Species ι) (d : Datum ι) (x : Vec) := totalCurrent σ (vm2 d) (0,x)
private lemma sumlip (w C : ι → ℝ) (F : ι → Vec → ℝ) (p : ℝ) (x y : Vec)
    (h : ∀ b, |p*F b y-p*F b x|≤C b*‖y-x‖) :
    |p*(∑ b, w b*F b y)-p*(∑ b, w b*F b x)|≤(∑ b, |w b| *C b)*‖y-x‖ := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro b _
  rw [mul_left_comm p, mul_left_comm p, ← mul_sub, abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h b) (abs_nonneg _)
include hAmp hf hp in
lemma family_datum_moment_bounds : ∃ D : ℝ, 0≤D ∧ ∀ j x,
    |totalRho σ (vm2 (data j)) (0,x)|≤D ∧ ‖totalCurrent σ (vm2 (data j)) (0,x)‖≤D := by
  choose C hC h using fun b => RVM.family_datum_moment_bounds (d:=fun j => sliceD (data j) b) hAmp (fun j => hf j b) (fun j => hp j b)
  refine ⟨∑ b, |σ.weight b| * C b, Finset.sum_nonneg (fun b _ => mul_nonneg (abs_nonneg _) (hC b)),?_⟩
  intro j x
  constructor
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro b _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h b j x).1 (abs_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum; intro b _; rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h b j x).2 (abs_nonneg _)
include had hLip hp hl in
lemma family_datum_moment_lipschitz : ∃ C : ℝ, 0≤C ∧ ∀ j x y, |Q σ (data j) y-Q σ (data j) x|≤C*‖y-x‖ ∧ ‖J σ (data j) y-J σ (data j) x‖≤C*‖y-x‖ := by
  choose C hC hb using fun b => Slice.family_datum_moment_lipschitz (d:=fun j => sliceD (data j) b) (fun j => ⟨((had j).1 b).continuous,(had j).2.1 b⟩) hLip (fun j => hp j b) (fun j => hl j b)
  refine ⟨∑ b, |σ.weight b| *C b, Finset.sum_nonneg (fun b _ => mul_nonneg (abs_nonneg _) (hC b)),?_⟩
  intro j x y
  simp only [Q,J,totalRho,totalCurrent,vm2,← Finset.sum_sub_distrib,Finset.sum_mul,← mul_sub,← smul_sub]
  constructor
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro b _; rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb b j x y).1 (abs_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum; intro b _; rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb b j x y).2 (abs_nonneg _)

include had hAmp hJet hf hp hEj hBj in
lemma family_electricConeBoundary_datum_bound_global
    (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ j, ∀ t∈Ioc (0:ℝ) 1, ∀ x : Vec,
      |vm47 σ (vm2 (data j)) t x i 0|≤C := by
  have hproj : ContDiff ℝ ∞ (fun v : Vec => v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff
  choose C hC hflux using fun b => RVM.family_datumElectricFlux_bound (d:=fun j => sliceD (data j) b) hAmp (fun j => hf j b) (fun j => hp j b) i
  obtain ⟨D,hD,hmom⟩ := family_datum_moment_bounds (σ:=σ) hAmp hf hp
  refine ⟨18*Jet+((∑ b, |σ.weight b| * C b)+2*D),by exact add_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg (fun b _ => mul_nonneg (abs_nonneg _) (hC b))) (by positivity)),?_⟩
  intro j t ht x
  have hfree := RVM.freeWave_coordinate_bound_of_low_jets (had j).2.2.2.1.1 (had j).2.2.2.2.1.1 hJet (hEj j) (hBj j) i
  have hmom := hmom j
  have hflux' (b : ι) : |∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.vm10 (kernelSlice σ (vm2 (data j)) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)|≤
      (C b*t)*(4*Real.pi) := by
    exact RVM.vm51 (fun n => RVM.norm_initial_cone_flux (d:=sliceD (data j) b) i (hflux b j) ht.1 x n)
  have hrho : |∫ n : RVM.Sphere, t*n.1 i*totalRho σ (vm2 (data j)) (0,x+t • n.1) ∂(RVM.sphereMeasure)|≤
      (t*D)*(4*Real.pi) := by
    apply RVM.vm51
    intro n
    have hn : |n.1 i|≤1 := by
      exact (RVM.vm32 n.1 i).trans_eq (mem_sphere_zero_iff_norm.mp n.2)
    rw [abs_mul,abs_mul,abs_of_pos ht.1]
    calc
      _ ≤ t*1*D := mul_le_mul (mul_le_mul_of_nonneg_left hn ht.1.le)
        (hmom (x+t • n.1)).1 (abs_nonneg _) (mul_nonneg ht.1.le zero_le_one)
      _ = t*D := by ring
  have hj : |RVM.waveK (fun y => totalCurrent σ (vm2 (data j)) (0,y) i) (t,x)|≤t*D :=
    RVM.waveK_bound_of_bounded (fun y => (RVM.vm32 (totalCurrent σ (vm2 (data j)) (0,y)) i).trans (hmom y).2) ht.1.le x
  have hp : 0≤(4*Real.pi)⁻¹ := by positivity
  have hn1b (b : ι) : |(4*Real.pi)⁻¹*(∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.vm10 (kernelSlice σ (vm2 (data j)) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure))|≤C b*t := by
    rw [abs_mul,abs_of_nonneg hp]
    calc
      _ ≤ (4*Real.pi)⁻¹*((C b*t)*(4*Real.pi)) := mul_le_mul_of_nonneg_left (hflux' b) hp
      _ = C b*t := by field_simp
  have hn1 : |(4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.vm10 (kernelSlice σ (vm2 (data j)) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure))| ≤ (∑ b, |σ.weight b| * C b)*t := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro b _
    rw [mul_left_comm, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn1b b) (abs_nonneg _)
  have hn2 : |(4*Real.pi)⁻¹*(∫ n : RVM.Sphere, t*n.1 i*totalRho σ (vm2 (data j)) (0,x+t • n.1) ∂(RVM.sphereMeasure))|≤t*D := by
    rw [abs_mul,abs_of_nonneg hp]
    calc
      _ ≤ (4*Real.pi)⁻¹*((t*D)*(4*Real.pi)) := mul_le_mul_of_nonneg_left hrho hp
      _ = t*D := by field_simp
  have hf := (hfree t ⟨ht.1.le,ht.2⟩ x).1
  simp only [vm47,sub_zero]
  exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hf hn1)) hn2)) hj)).trans (by
      nlinarith [ht.2, mul_le_mul_of_nonneg_left ht.2 (Finset.sum_nonneg (s:=Finset.univ) (fun b _ => mul_nonneg (abs_nonneg (σ.weight b)) (hC b)))])

include had hLip hJet hp hl hEj hBj in
lemma family_electricConeBoundary_datum_lipschitz (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ j, ∀ t∈Ioc (0:ℝ) 1, ∀ x y : Vec,
      |vm47 σ (vm2 (data j)) t y i 0-
        vm47 σ (vm2 (data j)) t x i 0|≤C*‖y-x‖ := by
  choose K hK hk using fun b => Slice.family_datum_sphere_flux_lipschitz (d:=fun j => sliceD (data j) b) (fun j => ⟨((had j).1 b).continuous,(had j).2.1 b⟩) hLip (fun j => hp j b) (fun j => hl j b)
    (RVM.continuousOn_datumElectricFluxKernel i)
  let B := ∑ b, |σ.weight b| *K b
  have hB : 0≤B := Finset.sum_nonneg (fun b _ => mul_nonneg (abs_nonneg _) (hK b))
  obtain ⟨D,hD,hmom⟩ := family_datum_moment_lipschitz had hLip hp hl
  refine ⟨18*Jet+B+2*D,by positivity,?_⟩
  intro j t ht x y
  have hfree := RVM.freeWave_coordinate_lipschitz_of_low_jets (had j).2.2.2.1.1 (had j).2.2.2.2.1.1 hJet (hEj j) (hBj j) i
  have hmom := hmom j
  have hm : Continuous (Q σ (data j)) ∧ Continuous (J σ (data j)) := by
    constructor
    · exact (LipschitzWith.of_dist_le' (K:=D) (fun x y => by
        simpa only [dist_eq_norm,Real.norm_eq_abs] using (hmom y x).1)).continuous
    · exact (LipschitzWith.of_dist_le' (K:=D) (fun x y => by
        simpa only [dist_eq_norm] using (hmom y x).2)).continuous
  have hproj : Continuous (fun v : Vec => v i) := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous
  have hrho := RVM.weighted_sphere_mean_lipschitz hm.1 hD (fun x y => (hmom x y).1)
    (hproj.comp continuous_subtype_val) (fun n => (RVM.vm32 n.1 i).trans_eq (mem_sphere_zero_iff_norm.mp n.2))
    ⟨ht.1.le,ht.2⟩ x y
  have hj := RVM.waveK_lipschitz (hproj.comp hm.2)
    (fun x y => (RVM.vm32 (J σ (data j) y-J σ (data j) x) i).trans (hmom x y).2) ht.1.le x y
  have he : t*D*‖y-x‖≤D*‖y-x‖ := by
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hD ht.2) (norm_nonneg _)
  simp only [vm47,sub_zero]
  have hflux := sumlip σ.weight K (fun b z => ∫ n : RVM.Sphere, t^2*RVM.dot n.1
    (RVM.vm10 (kernelSlice σ (vm2 (data j)) b) t z i (z+t • n.1)) ∂(RVM.sphereMeasure)) (4*Real.pi)⁻¹ x y (by
      intro b
      let ds : RVM.Datum := ⟨(data j).f₀ b,(data j).E₀,(data j).B₀⟩
      have heq (z : Vec) (n : RVM.Sphere) := RVM.datum_initial_electric_flux_normalised ds i ht.1 z n
      change |(4*Real.pi)⁻¹*(∫ n : RVM.Sphere, t^2*RVM.dot n.1 (RVM.vm10 (RVM.vm14 ds) t y i (y+t • n.1)) ∂(RVM.sphereMeasure))-(4*Real.pi)⁻¹*(∫ n : RVM.Sphere, t^2*RVM.dot n.1 (RVM.vm10 (RVM.vm14 ds) t x i (x+t • n.1)) ∂(RVM.sphereMeasure))|≤_
      simp_rw [heq]; exact hk b j t ⟨ht.1.le,ht.2⟩ x y)
  have halg (a b c e a' b' c' e' : ℝ) : (a-b-c-e)-(a'-b'-c'-e')=(a-a')-(b-b')-(c-c')-(e-e') := by ring
  rw [halg]
  exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x y).1
      hflux)) hrho)) (hj.trans he))).trans_eq (by ring)

include had hAmp hJet hf hp hEj hBj in
lemma family_magneticConeBoundary_datum_bound_global
    (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ j, ∀ t∈Ioc (0:ℝ) 1, ∀ x : Vec,
      |vm48 σ (vm2 (data j)) t x i 0|≤C := by
  have hproj : ContDiff ℝ ∞ (fun v : Vec => v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).contDiff
  choose C hC hflux using fun b => RVM.family_datumMagneticFlux_bound (d:=fun j => sliceD (data j) b) hAmp (fun j => hf j b) (fun j => hp j b) i
  obtain ⟨D,hD,hmom⟩ := family_datum_moment_bounds (σ:=σ) hAmp hf hp
  refine ⟨18*Jet+((∑ b, |σ.weight b| * C b)+2*D),by exact add_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg (fun b _ => mul_nonneg (abs_nonneg _) (hC b))) (by positivity)),?_⟩
  intro idx t ht x
  have hfree := RVM.freeWave_coordinate_bound_of_low_jets (had idx).2.2.2.1.1 (had idx).2.2.2.2.1.1 hJet (hEj idx) (hBj idx) i
  have hmom := hmom idx
  have hflux' (b : ι) : |∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.vm8 (kernelSlice σ (vm2 (data idx)) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure)|≤
      (C b*t)*(4*Real.pi) := by
    exact RVM.vm51 (fun n => RVM.norm_initial_magnetic_cone_flux (d:=sliceD (data idx) b) i (hflux b idx) ht.1 x n)
  have hem (n : RVM.Sphere) (j k : Fin 3) :
      |t*n.1 j*totalCurrent σ (vm2 (data idx)) (0,x+t • n.1) k|≤t*D := by
    have hn : |n.1 j|≤1 :=
      (RVM.vm32 n.1 j).trans_eq (mem_sphere_zero_iff_norm.mp n.2)
    have hj : |totalCurrent σ (vm2 (data idx)) (0,x+t • n.1) k|≤D :=
      (RVM.vm32 _ k).trans (hmom _).2
    rw [abs_mul,abs_mul,abs_of_pos ht.1]
    calc
      _ ≤ t*1*D := mul_le_mul (mul_le_mul_of_nonneg_left hn ht.1.le)
        hj (abs_nonneg _) (mul_nonneg ht.1.le zero_le_one)
      _ = _ := by ring
  have hj : |∫ n : RVM.Sphere,
      t*n.1 (RVM.curlA i)*totalCurrent σ (vm2 (data idx)) (0,x+t • n.1) (RVM.curlB i)-
      t*n.1 (RVM.curlB i)*totalCurrent σ (vm2 (data idx)) (0,x+t • n.1) (RVM.curlA i) ∂(RVM.sphereMeasure)|≤
      (2*t*D)*(4*Real.pi) := by
    apply RVM.vm51
    intro n
    exact (abs_sub _ _).trans ((add_le_add (hem n _ _) (hem n _ _)).trans (by ring_nf; rfl))
  have hp : 0≤(4*Real.pi)⁻¹ := by positivity
  have hn1b (b : ι) : |(4*Real.pi)⁻¹*(∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.vm8 (kernelSlice σ (vm2 (data idx)) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure))|≤C b*t := by
    rw [abs_mul,abs_of_nonneg hp]
    calc
      _ ≤ (4*Real.pi)⁻¹*((C b*t)*(4*Real.pi)) := mul_le_mul_of_nonneg_left (hflux' b) hp
      _ = C b*t := by field_simp
  have hn1 : |(4*Real.pi)⁻¹ * ∑ b, σ.weight b * (∫ n : RVM.Sphere, t^2*RVM.dot n.1
      (RVM.vm8 (kernelSlice σ (vm2 (data idx)) b) t x i (x+t • n.1)) ∂(RVM.sphereMeasure))| ≤ (∑ b, |σ.weight b| * C b)*t := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro b _
    rw [mul_left_comm, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn1b b) (abs_nonneg _)
  have hn2 : |(4*Real.pi)⁻¹*(∫ n : RVM.Sphere,
      t*n.1 (RVM.curlA i)*totalCurrent σ (vm2 (data idx)) (0,x+t • n.1) (RVM.curlB i)-
      t*n.1 (RVM.curlB i)*totalCurrent σ (vm2 (data idx)) (0,x+t • n.1) (RVM.curlA i) ∂(RVM.sphereMeasure))|≤2*t*D := by
    rw [abs_mul,abs_of_nonneg hp]
    calc
      _ ≤ (4*Real.pi)⁻¹*((2*t*D)*(4*Real.pi)) := mul_le_mul_of_nonneg_left hj hp
      _ = 2*t*D := by field_simp
  have hf := (hfree t ⟨ht.1.le,ht.2⟩ x).2
  simp only [vm48,sub_zero]
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hf hn1)) hn2)).trans (by
      nlinarith [ht.2, mul_le_mul_of_nonneg_left ht.2 (Finset.sum_nonneg (s:=Finset.univ) (fun b _ => mul_nonneg (abs_nonneg (σ.weight b)) (hC b)))])

include had hLip hJet hp hl hEj hBj in
lemma family_magneticConeBoundary_datum_lipschitz (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ j, ∀ t∈Ioc (0:ℝ) 1, ∀ x y : Vec,
      |vm48 σ (vm2 (data j)) t y i 0-
        vm48 σ (vm2 (data j)) t x i 0|≤C*‖y-x‖ := by
  choose K hK hk using fun b => Slice.family_datum_sphere_flux_lipschitz (d:=fun j => sliceD (data j) b) (fun j => ⟨((had j).1 b).continuous,(had j).2.1 b⟩) hLip (fun j => hp j b) (fun j => hl j b)
    (RVM.continuousOn_datumMagneticFluxKernel i)
  let B := ∑ b, |σ.weight b| *K b
  have hB : 0≤B := Finset.sum_nonneg (fun b _ => mul_nonneg (abs_nonneg _) (hK b))
  obtain ⟨D,hD,hmom⟩ := family_datum_moment_lipschitz had hLip hp hl
  refine ⟨18*Jet+B+2*D,by positivity,?_⟩
  intro idx t ht x y
  have hfree := RVM.freeWave_coordinate_lipschitz_of_low_jets (had idx).2.2.2.1.1 (had idx).2.2.2.2.1.1 hJet (hEj idx) (hBj idx) i
  have hmom := hmom idx
  have hjc : Continuous (J σ (data idx)) := (LipschitzWith.of_dist_le' (K:=D) (fun x y => by
    simpa only [dist_eq_norm] using (hmom y x).2)).continuous
  have hproj (j : Fin 3) : Continuous (fun v : Vec => v j) := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j).continuous
  let F : Vec → RVM.Sphere → ℝ := fun z n => t*n.1 (RVM.curlA i)*J σ (data idx) (z+t • n.1) (RVM.curlB i)-
    t*n.1 (RVM.curlB i)*J σ (data idx) (z+t • n.1) (RVM.curlA i)
  have hfc (z : Vec) : Continuous (F z) := by
    have hg (j k : Fin 3) : Continuous (fun n : RVM.Sphere => t*n.1 j*J σ (data idx) (z+t • n.1) k) :=
      (continuous_const.mul ((hproj j).comp continuous_subtype_val)).mul
        (((hproj k).comp hjc).comp (continuous_const.add
          ((continuous_const : Continuous (fun _ : RVM.Sphere => t)).smul continuous_subtype_val)))
    exact (hg _ _).sub (hg _ _)
  have hh := RVM.vm42 (hfc y) (hfc x) (C:=2*D*‖y-x‖) (by
    intro n
    have hterm (j k : Fin 3) : |t*n.1 j*J σ (data idx) (y+t • n.1) k-
        t*n.1 j*J σ (data idx) (x+t • n.1) k|≤D*‖y-x‖ := by
      rw [← mul_sub,abs_mul,abs_mul,abs_of_pos ht.1]
      have hn : |n.1 j|≤1 := (RVM.vm32 n.1 j).trans_eq (mem_sphere_zero_iff_norm.mp n.2)
      have hj : |J σ (data idx) (y+t • n.1) k-J σ (data idx) (x+t • n.1) k|≤D*‖y-x‖ := by
        simpa only [PiLp.sub_apply,add_sub_add_right_eq_sub] using
          (RVM.vm32 (J σ (data idx) (y+t • n.1)-J σ (data idx) (x+t • n.1)) k).trans
            (hmom (x+t • n.1) (y+t • n.1)).2
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hn ht.1.le) hj (abs_nonneg _) (by simpa using ht.1.le)).trans
        (by simpa only [mul_one] using mul_le_of_le_one_left (by positivity : 0≤D*‖y-x‖) ht.2)
    dsimp [F]
    rw [show ∀ a b c e : ℝ, (a-b)-(c-e)=(a-c)-(b-e) by intros; ring]
    exact ((abs_sub _ _).trans (add_le_add (hterm _ _) (hterm _ _))).trans_eq (by ring))
  have hj : |(4*Real.pi)⁻¹*(∫ n, F y n ∂(RVM.sphereMeasure))-
      (4*Real.pi)⁻¹*(∫ n, F x n ∂(RVM.sphereMeasure))|≤2*D*‖y-x‖ := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤(4*Real.pi)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by field_simp)
  simp only [vm48,sub_zero]
  have hflux := sumlip σ.weight K (fun b z => ∫ n : RVM.Sphere, t^2*RVM.dot n.1
    (RVM.vm8 (kernelSlice σ (vm2 (data idx)) b) t z i (z+t • n.1)) ∂(RVM.sphereMeasure)) (4*Real.pi)⁻¹ x y (by
      intro b
      let ds : RVM.Datum := ⟨(data idx).f₀ b,(data idx).E₀,(data idx).B₀⟩
      have heq (z : Vec) (n : RVM.Sphere) := RVM.datum_initial_magnetic_flux_normalised ds i ht.1 z n
      change |(4*Real.pi)⁻¹*(∫ n : RVM.Sphere, t^2*RVM.dot n.1 (RVM.vm8 (RVM.vm14 ds) t y i (y+t • n.1)) ∂(RVM.sphereMeasure))-(4*Real.pi)⁻¹*(∫ n : RVM.Sphere, t^2*RVM.dot n.1 (RVM.vm8 (RVM.vm14 ds) t x i (x+t • n.1)) ∂(RVM.sphereMeasure))|≤_
      simp_rw [heq]; exact hk b idx t ⟨ht.1.le,ht.2⟩ x y)
  have halg (a b c a' b' c' : ℝ) : (a-b+c)-(a'-b'+c')=(a-a')-(b-b')+(c-c') := by ring
  rw [halg]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x y).2 hflux)) hj)).trans_eq (by ring)

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι}
variable {A R P D D₁ A₁ : ℝ}
theorem family_spatial_picard_invariance (hD₁ : 0≤D₁) (hA₁ : 0≤A₁) (Aout Pout : ℝ) {L : ℝ} (hL : 0≤L) :
    ∃ N τ : ℝ, 0≤N ∧ 0<τ ∧ τ≤1 ∧ ∀ (d : Datum ι), DatumRestartControl σ d A R P D D₁ A₁ → (∀ x y, ‖d.E₀ y-d.E₀ x‖≤N*‖y-x‖ ∧ ‖d.B₀ y-d.B₀ x‖≤N*‖y-x‖) ∧
    ∀ {T : ℝ}, T≤τ → ∀ {s : Solution ι} {E B : Field}, PicardStepRegular σ s E B →
    (∀ b z, s.f b (0,z)=d.f₀ b z) → (∀ x, s.E (0,x)=d.E₀ x) → (∀ x, s.B (0,x)=d.B₀ x) →
    (∀ b r, r∈Icc 0 T → ∀ x v, |s.f b (r,x,v)|≤Aout) →
    (∀ b r, r∈Icc 0 T → ∀ x v, Pout<‖v‖ → s.f b (r,x,v)=0) →
    RVM.GlobalFieldBound T L E B → FieldSpatialLip T N E B → FieldSpatialLip T N s.E s.B := by
  let N := D₁+1
  have hN : 0≤N := by dsimp [N]; linarith
  obtain ⟨G,hG,hf⟩ := family_transported_phase_lip (σ:=σ) (A:=A) (R:=R) (P:=P) (D:=D) (D₁:=D₁) (A₁:=A₁) hA₁ hL hN
  obtain ⟨C,hC,hc⟩ := uniform_picard_comparison σ Aout Pout L
  let K := C*max G N+1
  have hm : 0 ≤ max G N := hG.trans (le_max_left _ _)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨N,min 1 (1/K),hN,lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro d cap
  have h0 := cap.fields_lip
  have hbd := cap.boundary_lip
  have hinit x y := And.imp (fun h => le_trans h (mul_le_mul_of_nonneg_right (show D₁≤N by dsimp [N]; linarith) (norm_nonneg (y-x)))) (fun h => le_trans h (mul_le_mul_of_nonneg_right (show D₁≤N by dsimp [N]; linarith) (norm_nonneg (y-x)))) (h0 x y)
  refine ⟨hinit,?_⟩
  intro T hT s E B a hf0 he hb ha hp eb hx t ht x y
  have h1 := hT.trans (min_le_left _ _)
  obtain hz | hz := eq_or_lt_of_le ht.1
  · subst t; simpa only [he,hb] using hinit x y
  have hbe (z : Vec) : vm20 σ s t z = vm20 σ (vm2 d) t z := by
    ext i; exact msElectricBoundary_initial_congr (s':=vm2 d) hf0 he hb hz z i
  have hbm (z : Vec) : vm21 σ s t z = vm21 σ (vm2 d) t z := by
    ext i; exact msMagneticBoundary_initial_congr (s':=vm2 d) hf0 he hb hz z i
  have hh := hc a a T h1 (fun b r hr z v => ⟨ha b r hr z v,ha b r hr z v⟩) (fun b r hr z v hv => ⟨hp b r hr z v hv,hp b r hr z v hv⟩) eb eb t ⟨hz,ht.2⟩ y x (D₁*‖y-x‖) (G*‖y-x‖) (N*‖y-x‖) (by simp only [hbe,hbm]; exact hbd t ⟨hz,ht.2.trans h1⟩ x y)
    (fun b r hr z v => by simpa [Prod.norm_def] using hf d cap a hf0 h1 eb hx b r hr (y+z,v) (x+z,v))
    (fun r hr z => by simpa only [add_sub_add_right_eq_sub] using hx r hr (x+z) (y+z))
  have hs := (le_div_iff₀ hK).mp (ht.2.trans (hT.trans (min_le_right _ _)))
  have hk : C*max G N*t≤1 := by dsimp [K] at hs; nlinarith [ht.1]
  have hf' : D₁*‖y-x‖+C*max (G*‖y-x‖) (N*‖y-x‖)*t≤N*‖y-x‖ := by
    rw [← max_mul_of_nonneg _ _ (norm_nonneg _)]
    dsimp [N]; nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (y-x))]
  exact ⟨hh.1.trans hf',hh.2.trans hf'⟩
theorem family_picard_half_contraction (hA₁ : 0≤A₁) (Aout Pout : ℝ) {L N : ℝ} (hL : 0≤L) (hN : 0≤N) :
    ∃ τ : ℝ, 0<τ ∧ τ≤1 ∧ ∀ (d : Datum ι), DatumRestartControl σ d A R P D D₁ A₁ → ∀ {T D : ℝ}, T≤τ → 0≤D →
    ∀ {s s' : Solution ι} {E B E' B' : Field},
    PicardStepRegular σ s E B → PicardStepRegular σ s' E' B' →
    (∀ b z, s.f b (0,z)=d.f₀ b z) → (∀ b z, s'.f b (0,z)=d.f₀ b z) →
    (∀ x, s.E (0,x)=s'.E (0,x)) → (∀ x, s.B (0,x)=s'.B (0,x)) →
    (∀ b r, r∈Icc 0 T → ∀ x v, |s.f b (r,x,v)|≤Aout ∧ |s'.f b (r,x,v)|≤Aout) →
    (∀ b r, r∈Icc 0 T → ∀ x v, Pout<‖v‖ → s.f b (r,x,v)=0 ∧ s'.f b (r,x,v)=0) →
    RVM.GlobalFieldBound T L E B → RVM.GlobalFieldBound T L E' B' → FieldSpatialLip T N E B →
    FieldDelta T D E B E' B' → FieldDelta T (D/2) s.E s.B s'.E s'.B := by
  obtain ⟨G,hG,hf⟩ := family_transported_delta (σ:=σ) (A:=A) (R:=R) (P:=P) (D:=D) (D₁:=D₁) (A₁:=A₁) hA₁ hL hN
  obtain ⟨C,hC,hc⟩ := uniform_picard_comparison σ Aout Pout L
  let K := 1+C*(G+1)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨min 1 (1/(2*K)),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro d cap T δ hT hD s s' E B E' B' a a' h0 h0' he hb ha hp eb eb' hx hdiff t ht x
  have h1 := hT.trans (min_le_left _ _)
  obtain hz | hz := eq_or_lt_of_le ht.1
  · subst t; simp [he x,hb x]; positivity
  have htrace b z := (h0 b z).trans (h0' b z).symm
  have hbe : vm20 σ s t x = vm20 σ s' t x := by
    ext i; exact msElectricBoundary_initial_congr htrace he hb hz x i
  have hbm : vm21 σ s t x = vm21 σ s' t x := by
    ext i; exact msMagneticBoundary_initial_congr htrace he hb hz x i
  have hh := hc a a' T h1 ha hp eb eb' t ⟨hz,ht.2⟩ x x 0 (G*δ) δ (by simp [hbe,hbm])
    (fun b r hr z v => (hf d cap a a' h0 h0' h1 hD eb hx hdiff b r hr (x+z,v)).trans (by simpa using mul_le_mul_of_nonneg_left (hr.2.trans h1) (mul_nonneg hG hD)))
    (fun r hr z => hdiff r hr (x+z))
  have hm : max (G*δ) δ ≤ (G+1)*δ := max_le (by nlinarith) (by nlinarith [mul_nonneg hG hD])
  have hs := (le_div_iff₀ (by positivity : 0<2*K)).mp (ht.2.trans (hT.trans (min_le_right _ _)))
  have hkt : C*(G+1)*t≤1/2 := by dsimp [K] at hs; nlinarith [ht.1]
  have hfinal : 0+C*max (G*δ) δ*t≤δ/2 := calc
    _ ≤ C*((G+1)*δ)*t := by rw [zero_add]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC) ht.1
    _ = (C*(G+1)*t)*δ := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hkt hD]
  exact ⟨hh.1.trans hfinal,hh.2.trans hfinal⟩

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι}
lemma family_datum_restart_control {η : Type*} {d : η → Datum ι}
    (hd : ∀ j, Admissible σ (d j)) {A R P L J : ℝ}
    (hA : 0≤A) (hL : 0≤L) (hJ : 0≤J)
    (hf : ∀ j b z, |(d j).f₀ b z|≤A)
    (hrp : ∀ j b (z : Phase), (d j).f₀ b z≠0 → ‖z.1‖≤R ∧ ‖z.2‖≤P)
    (hl : ∀ j b z w, |(d j).f₀ b z-(d j).f₀ b w|≤L*‖z-w‖)
    (hEj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (d j).E₀ x‖≤J)
    (hBj : ∀ j k, k≤2 → ∀ x, ‖iteratedFDeriv ℝ k (d j).B₀ x‖≤J) :
    ∃ D D₁ : ℝ, 0≤D ∧ 0≤D₁ ∧ ∀ j, DatumRestartControl σ (d j) A R P D D₁ L := by
  have hp (j : η) (b : ι) (x v : Vec) (hv : P<‖v‖) : (d j).f₀ b (x,v)=0 := by
    by_contra hh
    exact (not_le_of_gt hv) (hrp j b (x,v) hh).2
  have hfl (j : η) (b : ι) (x y v : Vec) : |(d j).f₀ b (y,v)-(d j).f₀ b (x,v)|≤L*‖y-x‖ := by
    simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using hl j b (y,v) (x,v)
  choose CE hCE hEe using family_electricConeBoundary_datum_bound_global hd hA hJ hf hp hEj hBj
  choose CB hCB hBb using family_magneticConeBoundary_datum_bound_global hd hA hJ hf hp hEj hBj
  choose LE hLE hEl using family_electricConeBoundary_datum_lipschitz hd hL hJ hp hfl hEj hBj
  choose LB hLB hBl using family_magneticConeBoundary_datum_lipschitz hd hL hJ hp hfl hEj hBj
  let S := ∑ i : Fin 3, (CE i+CB i)
  let N := ∑ i : Fin 3, (LE i+LB i)
  have hS : 0≤S := Finset.sum_nonneg fun i _ => add_nonneg (hCE i) (hCB i)
  have hN : 0≤N := Finset.sum_nonneg fun i _ => add_nonneg (hLE i) (hLB i)
  have hEC (i : Fin 3) : CE i≤S := by
    have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [S]; linarith [hCB i]
  have hBC (i : Fin 3) : CB i≤S := by
    have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [S]; linarith [hCE i]
  have hEL (i : Fin 3) : LE i≤N := by
    have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => add_nonneg (hLE j) (hLB j)) (Finset.mem_univ i)
    dsimp [N]; linarith [hLB i]
  have hBL (i : Fin 3) : LB i≤N := by
    have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => add_nonneg (hLE j) (hLB j)) (Finset.mem_univ i)
    dsimp [N]; linarith [hLE i]
  refine ⟨3*S+J,3*N+3*J,by positivity,by positivity,?_⟩
  intro j
  refine ⟨hf j,hrp j,?_,?_,?_,?_,hl j⟩
  · intro x
    have he : ‖(d j).E₀ x‖≤J := by simpa only [norm_iteratedFDeriv_zero] using hEj j 0 (by norm_num) x
    have hb : ‖(d j).B₀ x‖≤J := by simpa only [norm_iteratedFDeriv_zero] using hBj j 0 (by norm_num) x
    exact ⟨he.trans (by linarith),hb.trans (by linarith)⟩
  · intro t ht x
    exact ⟨(RVM.norm_le_three_of_coordinate_bound hS (v:=vm20 σ (vm2 (d j)) t x)
      (fun i => (hEe i j t ht x).trans (hEC i))).trans (by linarith),
      (RVM.norm_le_three_of_coordinate_bound hS (v:=vm21 σ (vm2 (d j)) t x)
      (fun i => (hBb i j t ht x).trans (hBC i))).trans (by linarith)⟩
  · intro x y
    have he := (RVM.spatial_lipschitz_of_low_jets (hd j).2.2.2.1.1 hJ (hEj j) x y).1
    have hb := (RVM.spatial_lipschitz_of_low_jets (hd j).2.2.2.2.1.1 hJ (hBj j) x y).1
    exact ⟨he.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
      hb.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  · intro t ht x y
    have he := RVM.norm_le_three_of_coordinate_bound (mul_nonneg hN (norm_nonneg (y-x)))
      (v:=vm20 σ (vm2 (d j)) t y-vm20 σ (vm2 (d j)) t x)
      (fun i => (hEl i j t ht x y).trans (mul_le_mul_of_nonneg_right (hEL i) (norm_nonneg _)))
    have hb := RVM.norm_le_three_of_coordinate_bound (mul_nonneg hN (norm_nonneg (y-x)))
      (v:=vm21 σ (vm2 (d j)) t y-vm21 σ (vm2 (d j)) t x)
      (fun i => (hBl i j t ht x y).trans (mul_le_mul_of_nonneg_right (hBL i) (norm_nonneg _)))
    constructor
    · exact he.trans (by nlinarith [mul_nonneg hJ (norm_nonneg (y-x))])
    · exact hb.trans (by nlinarith [mul_nonneg hJ (norm_nonneg (y-x))])

end
end OAI.RVMS

end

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

end
end SlabSource
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations SlabSource Set Filter MeasureTheory Metric
open scoped ContDiff
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro ι _ P v ctl J hJ
  let I := {d : Datum ι // Admissible P d ∧ ctl J d}
  let ds := fun j : I => conv j.1
  have had (j : I) : OAI.RVMS.Admissible (species P) (ds j) := adm' P _ j.2.1
  obtain ⟨D,D₁,hD,hD₁,caps⟩ := OAI.RVMS.family_datum_restart_control had (R:=J) (P:=J) hJ hJ hJ
    (fun j => j.2.2.1) (fun j i z hz => ⟨(le_max_left _ _).trans (j.2.2.2.1 i z hz),(le_max_right _ _).trans (j.2.2.2.1 i z hz)⟩)
    (fun j => j.2.2.2.2.1) (fun j => j.2.2.2.2.2 _ (by simp [ds,conv])) (fun j => j.2.2.2.2.2 _ (by simp [ds,conv]))
  obtain ⟨a,L,ha,ha1,hL,hi₀⟩ := OAI.RVMS.family_picard_invariance (σ:=species P) (A:=J) (R:=J) (P:=J) (D:=D) (D₁:=D₁) (A₁:=J) hJ hJ hJ hD
  obtain ⟨N,b,hN,hb,_,hsp₀⟩ := OAI.RVMS.family_spatial_picard_invariance (σ:=species P) (A:=J) (R:=J) (P:=J) (D:=D) (D₁:=D₁) (A₁:=J) hD₁ hJ J (J+1) hL.le
  obtain ⟨c,hc,_,hcstep₀⟩ := OAI.RVMS.family_picard_half_contraction (σ:=species P) (A:=J) (R:=J) (P:=J) (D:=D) (D₁:=D₁) (A₁:=J) hJ J (J+1) hL.le hN
  let T := min a (min b c)
  have ta : T≤a := min_le_left _ _
  have tb : T≤b := (min_le_right _ _).trans (min_le_left _ _)
  have tc : T≤c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T,L,N,lt_min ha (lt_min hb hc),ta.trans ha1,hL.le,hN,?_⟩
  intro _ d hd hc _ _ u e0 b0 st
  let j : I := ⟨d,hd,hc⟩
  have cap := caps j
  obtain ⟨hi,hinv⟩ := hi₀ _ cap
  obtain ⟨hiN,hsp⟩ := hsp₀ _ cap
  let U (n : ℕ) : OAI.RVMS.Solution ι := ⟨(u n).f,(u n).E,(u n).B⟩
  have sm n : ContDiff ℝ ∞ (u n).E ∧ ContDiff ℝ ∞ (u n).B := by
    cases n with
    | zero => rw [e0,b0]; exact ⟨hd.2.1.1.comp contDiff_snd,hd.2.2.1.1.comp contDiff_snd⟩
    | succ n => exact ⟨(st n).2.1,(st n).2.2.1⟩
  have reg n : OAI.RVMS.PicardStepRegular (species P) (U (n+1)) (U n).E (U n).B := by
    obtain ⟨hf,he,hb,_,hk,_,_,_,_,_,hr,hj,hm,hv⟩ := st n
    refine ⟨hf,(sm n).1,(sm n).2,he,hb,hk,hv,?_,hr,hj⟩
    intro t ht x
    rw [OAI.RVM.spaceCurl_slice (hb.differentiable (by simp)),OAI.RVM.spaceCurl_slice (he.differentiable (by simp)),OAI.RVM.spaceDiv_slice (he.differentiable (by simp)),OAI.RVM.spaceDiv_slice (hb.differentiable (by simp))]
    exact hm t ht x
  let Bn n := OAI.RVM.GlobalFieldBound T L (U n).E (U n).B ∧ OAI.RVMS.FieldSpatialLip T N (U n).E (U n).B
  have next n (h : Bn n) : OAI.RVMS.IteratedStep (species P) (conv d) T J (J+1) (J+1) (U (n+1)) (U n) ∧ Bn (n+1) := by
    obtain ⟨hf,he,hb',hn,hk,hel,hbl,f0,e0',b0',_,_,_,_⟩ := st n
    have r := reg n
    obtain ⟨part,gb⟩ := hinv T ta _ _ r.hE r.hB h.1 _ r.hf r.he r.hb r.hc r.hv r.hm r.hr r.hj f0 e0' b0'
    have lip := hsp tb r f0 e0' b0' (fun i t ht x p => (part i t ht x p).1)
      (fun i t ht x p hp => by by_contra hh; exact (not_le.mpr hp) ((part i t ht x p).2 hh).2) h.1 h.2
    exact ⟨⟨r,hn,hel,hbl,f0,e0',b0',part⟩,gb,lip⟩
  have bound n : Bn n := by
    induction n with
    | zero =>
      change OAI.RVM.GlobalFieldBound T L (u 0).E (u 0).B ∧ OAI.RVMS.FieldSpatialLip T N (u 0).E (u 0).B
      rw [e0,b0]; exact ⟨fun t ht x => hi t ⟨ht.1,ht.2.trans ta⟩ x,fun _ _ => hiN⟩
    | succ n ih => exact (next n ih).2
  have step n := (next n (bound n)).1
  have delta (n : ℕ) : OAI.RVMS.FieldDelta T (2*L*(1/2)^n) (U (n+1)).E (U (n+1)).B (U n).E (U n).B := by
    induction n with
    | zero =>
      intro t ht x
      obtain ⟨e,b'⟩ := (bound 0).1 t ht x
      obtain ⟨e',b''⟩ := (bound 1).1 t ht x
      simp only [pow_zero,mul_one]
      constructor
      · exact (norm_sub_le ..).trans ((add_le_add e' e).trans (by linarith))
      · exact (norm_sub_le ..).trans ((add_le_add b'' b').trans (by linarith))
    | succ n ih =>
      rw [show 2*L*(1/2:ℝ)^(n+1) = (2*L*(1/2)^n)/2 by rw [pow_succ]; ring]
      apply hcstep₀ _ cap tc (by positivity) (step (n+1)).reg (step n).reg (step (n+1)).f0 (step n).f0
        (fun x => ((step (n+1)).e0 x).trans ((step n).e0 x).symm) (fun x => ((step (n+1)).b0 x).trans ((step n).b0 x).symm)
        (fun i t ht x p => ⟨((step (n+1)).particles i t ht x p).1,((step n).particles i t ht x p).1⟩) _
        (bound (n+1)).1 (bound n).1 (bound (n+1)).2 ih
      intro i t ht x p hp
      constructor <;> by_contra h
      · exact (not_le.mpr hp) ((((step (n+1)).particles i t ht x p).2 h).2)
      · exact (not_le.mpr hp) ((((step n).particles i t ht x p).2 h).2)
  refine ⟨?_,?_,?_⟩
  · intro n i t ht z
    have h := (step n).particles i t ht z.1 z.2
    exact ⟨h.1,fun hh => max_le (h.2 hh).1 (h.2 hh).2⟩
  · intro n t ht x y; exact ⟨((bound n).1 t ht x).1,((bound n).2 t ht y x).1,(delta n t ht x).1⟩
  · intro n t ht x y; exact ⟨((bound n).1 t ht x).2,((bound n).2 t ht y x).2,(delta n t ht x).2⟩
