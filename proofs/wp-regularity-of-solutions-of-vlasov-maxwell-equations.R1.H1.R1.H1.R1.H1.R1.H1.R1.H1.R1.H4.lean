import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
/- Modified: normalized bounded-field family and momentum continuation. -/
/- Modified: controlled normalized local existence, endpoint controls and closed-slab pasting. -/
/- Modified: common Picard sequence and separate slab limit theorems. -/
/- Modified: limit passage restricted to the physical closed slab. -/
noncomputable section
namespace Limits
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Pointwise RealInnerProductSpace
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

structure Solution where
  f : Particle
  E : Field
  B : Field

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

lemma dot_eq_inner (a b : Vec) : dot a b = inner ℝ a b := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma dot_self (a : Vec) : dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]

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

def lorentzPhase (E B : Vec → Vec) (z : Phase) : Phase :=
  (velocity z.2, E z.1 + cross (velocity z.2) (B z.1))

def lorentzField (E B : Field) (z : ℝ × Phase) : Phase :=
  lorentzPhase (fun x => E (z.1,x)) (fun x => B (z.1,x)) z.2

lemma cross_smul_right (a b : Vec) (c : ℝ) : cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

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

lemma cross_sub_right (a b c : Vec) : cross a (b-c) = cross a b-cross a c := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

def GlobalFieldBound (T L : ℝ) (E B : Field) : Prop :=
  ∀ t∈Icc 0 T, ∀ x : Vec, ‖E (t,x)‖≤L ∧ ‖B (t,x)‖≤L

def PhaseParticleLip (T M : ℝ) (f : Particle) : Prop :=
  ∀ t∈Icc 0 T, ∀ z z' : Phase, |f (t,z)-f (t,z')|≤M*‖z-z'‖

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

lemma CurvatureBound.add {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K) :
    CurvatureBound (fun x => f x+g x) (H+K) := by
  intro x v
  have he : f (x+v)+g (x+v)+(f (x-v)+g (x-v))-(2:ℝ) • (f x+g x)=
      (f (x+v)+f (x-v)-(2:ℝ) • f x)+(g (x+v)+g (x-v)-(2:ℝ) • g x) := by module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (hf x v) (hg x v))).trans_eq (by ring)

lemma CurvatureBound.neg {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hf : CurvatureBound f H) : CurvatureBound (fun x => -f x) H := by
  intro x v
  simpa only [← neg_add,smul_neg,neg_sub_neg,norm_sub_rev] using hf x v

lemma CurvatureBound.sub {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K) :
    CurvatureBound (fun x => f x-g x) (H+K) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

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

lemma CurvatureBound.taylor {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) (x v : U) :
    ‖f (x+v)-f x-fderiv ℝ f x v‖≤H*‖v‖^2 := by
  let q : ℕ → W := fun n => (2:ℝ)^n • (f (x+(1/2:ℝ)^n • v)-f x)
  have hD : HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
    have hd := (hf (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v))
    simpa only [zero_smul,add_zero,one_smul,zero_add,Function.comp_def,Pi.add_apply,id_eq] using hd
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall (fun n => by simp only [mem_Ioi]; positivity)⟩
  have hq : Tendsto q atTop (𝓝 (fderiv ℝ f x v)) := by
    simpa [Function.comp_def,q,← inv_pow] using hD.tendsto_slope_zero_right.comp hp
  have hb (n : ℕ) : dist (q n) (q (n+1))≤(H*‖v‖^2/2)*(1/2:ℝ)^n := by
    let r : ℝ := (1/2:ℝ)^n
    have hr : 0≤r := by dsimp [r]; positivity
    have hn : 0≤(2:ℝ)^n := by positivity
    have hinv : (2:ℝ)^n*r=1 := by dsimp [r]; rw [← mul_pow]; norm_num
    have hcent := hc (x+(r/2) • v) ((r/2) • v)
    rw [show (x+(r/2) • v)+(r/2) • v=x+r • v by module,
      show (x+(r/2) • v)-(r/2) • v=x by module,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤r/2)] at hcent
    have he : q n-q (n+1)=(2:ℝ)^n • (f (x+r • v)+f x-(2:ℝ) • f (x+(r/2) • v)) := by
      dsimp only [q]
      rw [pow_succ,pow_succ]
      change (2:ℝ)^n • (f (x+r • v)-f x)-((2:ℝ)^n*2) • (f (x+(r*(1/2)) • v)-f x)=_
      rw [show r*(1/2)=r/2 by ring]
      module
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    apply (mul_le_mul_of_nonneg_left hcent hn).trans
    have heq : (2:ℝ)^n*(H*(r/2*‖v‖)^2)=(H*‖v‖^2/4)*r := by
      calc
        _ = (H*‖v‖^2/4)*((2:ℝ)^n*r)*r := by ring
        _ = _ := by rw [hinv]; ring
    rw [heq]
    change (H*‖v‖^2/4)*r≤(H*‖v‖^2/2)*r
    gcongr
    nlinarith [mul_nonneg hH (sq_nonneg ‖v‖)]
  have hh := dist_le_of_le_geometric_of_tendsto₀ (r:=(1/2:ℝ)) (C:=H*‖v‖^2/2) (by norm_num) hb hq
  simpa only [q,pow_zero,one_smul,dist_eq_norm,show (H*‖v‖^2/2)/(1-(1/2:ℝ))=H*‖v‖^2 by ring] using hh

lemma fderiv_bound_of_curvature {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H ε δ : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) (hb : ∀ x, ‖f x‖≤ε) (hε : 0≤ε) (hδ : 0<δ) (x : U) :
    ‖fderiv ℝ f x‖≤2*ε/δ+H*δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hv' : ‖v‖≤1 := hv.le
  have ht := hc.taylor hH hf x (δ • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ,map_smul] at ht
  have hb' : ‖f (x+δ • v)-f x‖≤2*ε := (norm_sub_le _ _).trans (by linarith [hb (x+δ • v),hb x])
  have hD : δ*‖fderiv ℝ f x v‖≤2*ε+H*δ^2 := by
    have hh := norm_sub_le (f (x+δ • v)-f x) (f (x+δ • v)-f x-δ • fderiv ℝ f x v)
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hδ] at hh
    have hv2 : ‖v‖^2≤1 := by nlinarith [norm_nonneg v]
    nlinarith [mul_le_mul_of_nonneg_left hv2 (show 0≤H*δ^2 by positivity)]
  have hD' : ‖fderiv ℝ f x v‖≤2*ε/δ+H*δ := by
    have hD' : ‖fderiv ℝ f x v‖≤(2*ε+H*δ^2)/δ :=
      (le_div_iff₀ hδ).mpr (by nlinarith [hD])
    convert hD' using 1
    field_simp
  simpa only [div_one] using hD'

lemma fderiv_difference_bound_of_curvature {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H ε δ : ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfc : CurvatureBound f H) (hgc : CurvatureBound g H) (hH : 0≤H)
    (hfg : ∀ x, ‖f x-g x‖≤ε) (hε : 0≤ε) (hδ : 0<δ) (x : U) :
    ‖fderiv ℝ f x-fderiv ℝ g x‖≤2*ε/δ+2*H*δ := by
  have hb := fderiv_bound_of_curvature (hfc.sub hgc) (add_nonneg hH hH) (hf.sub hg) hfg hε hδ x
  change ‖fderiv ℝ (f-g) x‖≤_ at hb
  rwa [fderiv_sub (hf x) (hg x),← two_mul H] at hb

lemma uniform_spatial_derivative_limit {X U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → X × U → W} {f : X × U → W} {S : Set X} {H : ℝ} (hH : 0≤H)
    (hF : ∀ n, ∀ t∈S, Differentiable ℝ (fun x => F n (t,x)))
    (hc : ∀ n, ∀ t∈S, CurvatureBound (fun x => F n (t,x)) H)
    (hlim : TendstoUniformlyOn F f atTop {p | p.1∈S}) :
    ∃ D : X × U → (U →L[ℝ] W),
      TendstoUniformlyOn (fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2) D atTop {p | p.1∈S} ∧
      ∀ t∈S, ∀ x, HasFDerivAt (fun x => f (t,x)) (D (t,x)) x := by
  let DF : ℕ → X × U → (U →L[ℝ] W) := fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2
  have huc : UniformCauchySeqOn DF atTop {p | p.1∈S} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let δ := ε/(8*(H+1))
    let η := ε*δ/8
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨K,hK⟩ := Metric.uniformCauchySeqOn_iff.mp hlim.uniformCauchySeqOn η hη
    refine ⟨K,?_⟩
    intro m hm n hn p hp
    have hh := fderiv_difference_bound_of_curvature (hF m p.1 hp) (hF n p.1 hp)
      (hc m p.1 hp) (hc n p.1 hp) hH
      (fun x => (show ‖F m (p.1,x)-F n (p.1,x)‖<η by simpa only [dist_eq_norm] using hK m hm n hn (p.1,x) hp).le)
      hη.le hδ p.2
    rw [dist_eq_norm]
    apply hh.trans_lt
    have hd : δ*(8*(H+1))=ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
    have he : 2*η/δ=ε/4 := by dsimp [η]; field_simp; ring
    rw [he]
    nlinarith [mul_nonneg hH hδ.le]
  have hpoint (p : X × U) : ∃ a : U →L[ℝ] W, p.1∈S → Tendsto (fun n => DF n p) atTop (𝓝 a) := by
    by_cases hp : p.1∈S
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (huc.cauchySeq hp)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose D hD using hpoint
  have hdlim := huc.tendstoUniformlyOn_of_tendsto (fun p hp => hD p hp)
  refine ⟨D,hdlim,?_⟩
  intro t ht x
  have hds : TendstoUniformly (fun n x => DF n (t,x)) (fun x => D (t,x)) atTop := by
    simpa only [Function.comp_def,preimage_ofPred_eq,ht,ofPred_true,tendstoUniformlyOn_univ] using hdlim.comp (fun x : U => (t,x))
  exact hasFDerivAt_of_tendstoUniformly hds (fun n x => (hF n t ht x).hasFDerivAt)
    (fun x => hlim.tendsto_at (x:=(t,x)) ht) x

def PhaseParticleCurvature (T H : ℝ) (f : Particle) : Prop :=
  ∀ t∈Icc 0 T, CurvatureBound (fun z => f (t,z)) H

lemma hasFDerivWithinAt_uniform_limit_convex {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℕ → U → W} {DF : ℕ → U → (U →L[ℝ] W)}
    {f : U → W} {D : U → (U →L[ℝ] W)} {S : Set U}
    (hS : Convex ℝ S) (hcont : ContinuousOn D S)
    (hder : ∀ n, ∀ x∈S, HasFDerivWithinAt (F n) (DF n x) S x)
    (hD : TendstoUniformlyOn DF D atTop S)
    (hf : ∀ x∈S, Tendsto (fun n => F n x) atTop (𝓝 (f x))) {x : U} (hx : x∈S) :
    HasFDerivWithinAt f (D x) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) (ε/2) (by positivity)
  have hunif := Metric.tendstoUniformlyOn_iff.mp hD (ε/2) (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ),self_mem_nhdsWithin] with y hy hyS
  apply le_of_tendsto (((hf y hyS).sub (hf x hx)).sub tendsto_const_nhds).norm
  filter_upwards [hunif] with n hn
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hder n z hz.2).mono inter_subset_right) _
    ((convex_ball _ _).inter hS) ⟨mem_ball_self hδ,hx⟩ ⟨hy,hyS⟩
  intro z hz
  have ha := hn z hz.2
  have hb := hnear hz.2 hz.1
  rw [dist_eq_norm,norm_sub_rev] at ha
  rw [dist_eq_norm] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (D z) _).trans (by linarith)

lemma fderiv_spatial_slice {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} (hF : Differentiable ℝ F) (p : ℝ × U) :
    fderiv ℝ (fun x => F (p.1,x)) p.2=(fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ U) :=
  ((hF p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

def assembleDerivative {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Dt : W) (Dx : U →L[ℝ] W) : (ℝ × U) →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ ℝ U).smulRight Dt+Dx.comp (ContinuousLinearMap.snd ℝ ℝ U)

lemma fderiv_eq_assemble {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} (hF : Differentiable ℝ F) (p : ℝ × U) :
    fderiv ℝ F p=assembleDerivative (fderiv ℝ F p (1,0)) (fderiv ℝ (fun x => F (p.1,x)) p.2) := by
  rw [fderiv_spatial_slice hF]
  apply ContinuousLinearMap.ext
  intro z
  change fderiv ℝ F p z=z.1 • fderiv ℝ F p (1,0)+fderiv ℝ F p (0,z.2)
  rw [← map_smul,← map_add]
  congr 1
  ext <;> simp

lemma uniform_assembleDerivative {X U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → X → W} {D : ℕ → X → (U →L[ℝ] W)}
    {a : X → W} {d : X → (U →L[ℝ] W)} {S : Set X}
    (hA : TendstoUniformlyOn A a atTop S) (hD : TendstoUniformlyOn D d atTop S) :
    TendstoUniformlyOn (fun n x => assembleDerivative (A n x) (D n x))
      (fun x => assembleDerivative (a x) (d x)) atTop S := by
  have ha := ((ContinuousLinearMap.smulRightL ℝ (ℝ × U) W (ContinuousLinearMap.fst ℝ ℝ U)).uniformContinuous).comp_tendstoUniformlyOn hA
  have hd := (((ContinuousLinearMap.compL ℝ (ℝ × U) U W).flip (ContinuousLinearMap.snd ℝ ℝ U)).uniformContinuous).comp_tendstoUniformlyOn hD
  exact ha.add hd

lemma uniform_clm_apply_bounded {X U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → X → (U →L[ℝ] W)} {U' : ℕ → X → U}
    {a : X → (U →L[ℝ] W)} {u : X → U} {S : Set X} {M N : ℝ}
    (hM : 0≤M) (hN : 0≤N)
    (hA : TendstoUniformlyOn A a atTop S) (hu : TendstoUniformlyOn U' u atTop S)
    (hbA : ∀ n, ∀ x∈S, ‖A n x‖≤M) (hbu : ∀ x∈S, ‖u x‖≤N) :
    TendstoUniformlyOn (fun n x => A n x (U' n x)) (fun x => a x (u x)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(2*(M+N+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hnA hnu x hx
  rw [dist_comm,dist_eq_norm]
  have h1 := hnA x hx
  have h2 := hnu x hx
  rw [dist_comm,dist_eq_norm] at h1 h2
  have he : A n x (U' n x)-a x (u x)=A n x (U' n x-u x)+(A n x-a x) (u x) := by simp
  rw [he]
  apply (norm_add_le _ _).trans_lt
  have hb1 : ‖A n x (U' n x-u x)‖≤M*δ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hbA n x hx) h2.le (norm_nonneg _) hM)
  have hb2 : ‖(A n x-a x) (u x)‖≤δ*N := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul h1.le (hbu x hx) (norm_nonneg _) hδ.le)
  have hd : δ*(2*(M+N+1))=ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
  nlinarith

lemma c1_slab_uniform_derivative {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℕ → ℝ × U → W} {f : ℝ × U → W} {D : ℝ × U → ((ℝ × U) →L[ℝ] W)} {T : ℝ}
    (hT : 0<T) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hf : TendstoUniformlyOn F f atTop {p | p.1∈Icc 0 T})
    (hD : TendstoUniformlyOn (fun n p => fderiv ℝ (F n) p) D atTop {p | p.1∈Icc 0 T}) :
    ContDiffOn ℝ 1 f {p | p.1∈Icc 0 T} ∧
      ∀ p, p.1∈Icc 0 T → HasFDerivWithinAt f (D p) {p | p.1∈Icc 0 T} p := by
  have he : {p : ℝ × U | p.1∈Icc 0 T}=Icc 0 T ×ˢ (univ : Set U) := by ext p; simp
  have hconv : Convex ℝ {p : ℝ × U | p.1∈Icc 0 T} := by rw [he]; exact (convex_Icc (𝕜:=ℝ) 0 T).prod (convex_univ : Convex ℝ (univ : Set U))
  have hu : UniqueDiffOn ℝ {p : ℝ × U | p.1∈Icc 0 T} := by rw [he]; exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hDc : ContinuousOn D {p | p.1∈Icc 0 T} := hD.continuousOn
    (Frequently.of_forall fun n => ((hF n).continuous_fderiv (by simp)).continuousOn)
  have hd (p : ℝ × U) (hp : p.1∈Icc 0 T) := hasFDerivWithinAt_uniform_limit_convex hconv hDc
    (fun n q hq => (((hF n).differentiable (by simp)) q).hasFDerivAt.hasFDerivWithinAt)
    hD (fun q hq => hf.tendsto_at hq) hp
  refine ⟨?_,hd⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n:=0) hu).mpr
  exact ⟨by simp, D, contDiffOn_zero.mpr hDc,hd⟩

lemma lorentzField_same_point_bound (E B E' B' : Field) (p : ℝ × Phase) :
    ‖lorentzField E B p-lorentzField E' B' p‖≤
      ‖E (p.1,p.2.1)-E' (p.1,p.2.1)‖+‖B (p.1,p.2.1)-B' (p.1,p.2.1)‖ := by
  have he : E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))-
      (E' (p.1,p.2.1)+cross (velocity p.2.2) (B' (p.1,p.2.1)))=
      E (p.1,p.2.1)-E' (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1)-B' (p.1,p.2.1)) := by
    rw [cross_sub_right]; abel
  have hb := (norm_cross_le (velocity p.2.2) (B (p.1,p.2.1)-B' (p.1,p.2.1))).trans
    (mul_le_mul_of_nonneg_right (norm_velocity_lt_one p.2.2).le (norm_nonneg _))
  change max ‖velocity p.2.2-velocity p.2.2‖
    ‖E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))-
      (E' (p.1,p.2.1)+cross (velocity p.2.2) (B' (p.1,p.2.1)))‖≤_
  rw [sub_self,norm_zero,he]
  exact max_le (by positivity) ((norm_add_le _ _).trans (add_le_add le_rfl (by simpa only [one_mul] using hb)))

lemma uniform_lorentzField {E B : ℕ → Field} {e b : Field} {T : ℝ}
    (hE : TendstoUniformlyOn E e atTop {p | p.1∈Icc 0 T})
    (hB : TendstoUniformlyOn B b atTop {p | p.1∈Icc 0 T}) :
    TendstoUniformlyOn (fun n => lorentzField (E n) (B n)) (lorentzField e b) atTop {p | p.1∈Icc 0 T} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hE (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hB (ε/2) (by positivity)] with n hnE hnB p hp
  have he := hnE (p.1,p.2.1) hp
  have hb := hnB (p.1,p.2.1) hp
  rw [dist_comm,dist_eq_norm] at he hb ⊢
  exact (lorentzField_same_point_bound _ _ _ _ p).trans_lt (by linarith)

lemma lorentzField_norm_bound {E B : Field} {T L : ℝ}
    (hL : 0≤L) (hb : GlobalFieldBound T L E B) (p : ℝ × Phase) (hp : p.1∈Icc 0 T) :
    ‖lorentzField E B p‖≤1+2*L := by
  have hh := hb p.1 hp p.2.1
  have hc := (norm_cross_le (velocity p.2.2) (B (p.1,p.2.1))).trans
    (mul_le_mul (norm_velocity_lt_one p.2.2).le hh.2 (norm_nonneg _) zero_le_one)
  change max ‖velocity p.2.2‖ ‖E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))‖≤_
  exact max_le ((norm_velocity_lt_one p.2.2).le.trans (by linarith))
    ((norm_add_le _ _).trans (by linarith))

lemma derivWithin_slab_assemble {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} {a : W} {A : U →L[ℝ] W} {t T : ℝ} {x : U}
    (hT : 0<T) (ht : t∈Icc 0 T)
    (hd : HasFDerivWithinAt F (assembleDerivative a A) {p | p.1∈Icc 0 T} (t,x)) :
    derivWithin (fun r => F (r,x)) (Icc 0 T) t=a := by
  have hh := hd.comp_hasDerivWithinAt t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt (s:=Icc 0 T))
    (fun r hr => hr)
  have he : assembleDerivative a A (1,0)=a := by simp [assembleDerivative]
  simpa only [Function.comp_def,id_eq,he] using hh.derivWithin (uniqueDiffOn_Icc hT t ht)

lemma particle_derivative_from_transport {S : ℕ → Solution}
    {E B : Field} {f : Particle} {T H M L : ℝ} (hH : 0≤H) (hM : 0≤M) (hL : 0≤L)
    (hr : ∀ n, ContDiff ℝ ∞ (S (n+1)).f)
    (htransport : ∀ n, ∀ t∈Icc 0 T,∀ z, fderiv ℝ (S (n+1)).f (t,z) (1,lorentzField (S n).E (S n).B (t,z))=0)
    (hc : ∀ n, PhaseParticleCurvature T H (S (n+1)).f)
    (hlip : ∀ n, PhaseParticleLip T M (S (n+1)).f)
    (hlb : GlobalFieldBound T L E B)
    (hfl : TendstoUniformlyOn (fun n => (S (n+1)).f) f atTop {p | p.1∈Icc 0 T})
    (hEl : TendstoUniformlyOn (fun n => (S n).E) E atTop {p | p.1∈Icc 0 T})
    (hBl : TendstoUniformlyOn (fun n => (S n).B) B atTop {p | p.1∈Icc 0 T}) :
    ∃ Z : ℝ × Phase → (Phase →L[ℝ] ℝ),
      TendstoUniformlyOn (fun n p => fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2) Z atTop {p | p.1∈Icc 0 T} ∧
      (∀ t∈Icc 0 T, ∀ z, HasFDerivAt (fun w => f (t,w)) (Z (t,z)) z) ∧
      TendstoUniformlyOn (fun n p => fderiv ℝ (S (n+1)).f p)
        (fun p => assembleDerivative (-Z p (lorentzField E B p)) (Z p)) atTop {p | p.1∈Icc 0 T} := by
  have hs (n : ℕ) (t : ℝ) : Differentiable ℝ (fun z => (S (n+1)).f (t,z)) :=
    ((hr n).differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)
  obtain ⟨Z,hZ,hdZ⟩ := uniform_spatial_derivative_limit hH (fun n t ht => hs n t) hc hfl
  have hbZ (n : ℕ) (p : ℝ × Phase) (hp : p.1∈Icc 0 T) :
      ‖fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2‖≤M := by
    apply norm_fderiv_le_of_lip' ℝ hM
    exact Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hlip n p.1 hp z p.2
  have heval := uniform_clm_apply_bounded hM (show 0≤1+2*L by positivity)
    hZ (uniform_lorentzField hEl hBl) hbZ (lorentzField_norm_bound hL hlb)
  have hh := uniform_assembleDerivative heval.neg hZ
  refine ⟨Z,hZ,hdZ,hh.congr (Eventually.of_forall fun n p hp => ?_)⟩
  symm
  change fderiv ℝ (S (n+1)).f p=assembleDerivative
    (-fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2 (lorentzField (S n).E (S n).B p))
    (fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2)
  rw [fderiv_eq_assemble ((hr n).differentiable (by simp))]
  congr 1
  have ht := htransport n p.1 hp p.2
  change fderiv ℝ (S (n+1)).f p (1,lorentzField (S n).E (S n).B p)=0 at ht
  have he : ((1 : ℝ),lorentzField (S n).E (S n).B p)=(1,0)+(0,lorentzField (S n).E (S n).B p) := by simp
  rw [he,map_add] at ht
  rw [fderiv_spatial_slice ((hr n).differentiable (by simp))]
  exact eq_neg_of_add_eq_zero_left ht
end Limits
end
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Filter Metric MeasureTheory
open scoped ContDiff Topology
noncomputable section
private lemma ampLimit {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {T : ℝ} {g : ℕ → ℝ × V → W} {h : ℝ × V → W}
    (conv : TendstoUniformlyOn g h atTop {p | p.1∈Icc 0 T})
    (jet : ∃ C : ℝ, ∀ n, ∀ t∈Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 0 (fun y => g n (t,y)) x‖≤C) :
    ∃ C : ℝ, (∀ n t, t∈Icc 0 T → ∀ x, ‖g n (t,x)‖≤C) ∧ ∀ t, t∈Icc 0 T → ∀ x, ‖h (t,x)‖≤C := by
  obtain ⟨C,hC⟩ := jet
  have hn n t (ht : t∈Icc 0 T) x : ‖g n (t,x)‖≤C := by simpa only [norm_iteratedFDeriv_zero] using hC n t ht x
  exact ⟨C,hn,fun t ht x => le_of_tendsto ((conv.tendsto_at (x:=(t,x)) ht).norm) (.of_forall fun n => hn n t ht x)⟩
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro ι _ P v T hT I A u s hf he hb tr
  obtain ⟨CE,_,e⟩ := ampLimit he.2.1 (he.2.2 0)
  obtain ⟨CB,_,b⟩ := ampLimit hb.2.1 (hb.2.2 0)
  let L := max 0 (max CE CB)
  have hL : 0≤L := le_max_left _ _
  suffices h : ∀ i, ContDiffOn ℝ 1 (s.f i) (densitySlab T) ∧ ∀ t∈I,∀ x p,
      derivWithin (fun r => s.f i (r,x,p)) I t + (∑ j,v p j * partialDeriv (fun y => s.f i (t,y,p)) x j) +
      (∑ j,((P.charge i/(P.mass i*P.c^2)) • (s.E (t,x)+cross (v p) (s.B (t,x)))) j * partialDeriv (fun w => s.f i (t,x,w)) p j)=0 from
    ⟨fun i => (h i).1,fun t ht i => (h i).2 t ht⟩
  intro i
  let k := P.charge i/(P.mass i*P.c^2)
  let S : ℕ → Limits.Solution := fun n => ⟨(u n).f i,k • (u n).E,k • (u n).B⟩
  obtain ⟨C2,c2⟩ := (hf i).2.2 2
  obtain ⟨C1,c1⟩ := (hf i).2.2 1
  have cur n : Limits.PhaseParticleCurvature T (2 * max 0 C2) (S (n+1)).f := by
    intro t ht
    apply Limits.curvature_of_second_derivative_bound (((hf i).1 (n+1)).comp (contDiff_const.prodMk contDiff_id)) (le_max_left _ _)
    exact fun x => (c2 _ _ ht x).trans (le_max_right _ _)
  have lip n : Limits.PhaseParticleLip T (max 0 C1) (S (n+1)).f := by
    intro t ht z z'
    change ‖(u (n+1)).f i (t,z) - (u (n+1)).f i (t,z')‖≤_
    apply (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (((hf i).1 (n+1)).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y) _ (mem_univ z') (mem_univ z)
    intro y _; rw [← norm_iteratedFDeriv_one]; exact (c1 _ _ ht y).trans (le_max_right _ _)
  have eqn n t (ht : t∈I) z : fderiv ℝ (S (n+1)).f (t,z) (1,Limits.lorentzField (S n).E (S n).B (t,z))=0 := by
    change fderiv ℝ ((u (n+1)).f i) (t,z) (1,Limits.velocity z.2,k • (u n).E (t,z.1)+Limits.cross _ (k • (u n).B (t,z.1)))=0
    rw [Limits.cross_smul_right,← smul_add]; exact tr n i t ht z
  have conv := (hf i).2.1.seq_tendstoUniformlyOn (fun n => n+1) (tendsto_add_atTop_nat 1)
  obtain ⟨Z,_,hz,df⟩ := Limits.particle_derivative_from_transport (S:=S) (by positivity : 0≤2*max 0 C2) (le_max_left 0 C1) (mul_nonneg (abs_nonneg k) hL)
    (fun n => (hf i).1 (n+1)) eqn cur lip (E:=k • s.E) (B:=k • s.B) (by
      intro t ht x; simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs]; exact ⟨mul_le_mul_of_nonneg_left ((e t ht x).trans ((le_max_left CE CB).trans (le_max_right 0 _))) (abs_nonneg _),mul_le_mul_of_nonneg_left ((b t ht x).trans ((le_max_right CE CB).trans (le_max_right 0 _))) (abs_nonneg _)⟩) conv
    ((k • ContinuousLinearMap.id ℝ Vec).uniformContinuous.comp_tendstoUniformlyOn he.2.1)
    ((k • ContinuousLinearMap.id ℝ Vec).uniformContinuous.comp_tendstoUniformlyOn hb.2.1)
  obtain ⟨hc,hd⟩ := Limits.c1_slab_uniform_derivative hT (fun n => (hf i).1 (n+1)) conv df
  refine ⟨hc,?_⟩; intro t ht x p
  rw [Limits.derivWithin_slab_assemble hT ht (hd (t,x,p) ht)]
  simp only [partialDeriv,show basis = Limits.basis from rfl]
  rw [← Limits.clm_sum_basis,← Limits.clm_sum_basis,add_assoc,Limits.fderiv_phase_split (hz t ht (x,p)).differentiableAt,(hz t ht (x,p)).fderiv]
  simp only [Limits.lorentzField,Limits.lorentzPhase,Pi.smul_apply,Limits.cross_smul_right,smul_add]
  exact neg_add_cancel _
end
