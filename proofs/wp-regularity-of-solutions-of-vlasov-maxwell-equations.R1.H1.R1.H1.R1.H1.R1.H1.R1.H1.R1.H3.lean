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

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))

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

lemma contDiff_q {k : ℕ∞ω} : ContDiff ℝ k q := by
  exact ((contDiff_const : ContDiff ℝ k (fun _ : Vec => (1 : ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v => by positivity)

lemma contDiff_velocity {k : ℕ∞ω} : ContDiff ℝ k velocity := by
  exact (contDiff_q.inv (fun v => ne_of_gt (q_pos v))).smul contDiff_id

lemma compactSupport_of_zero_off {W : Type*} [Zero W]
    {K : Set Vec} {g : Vec → W} (hK : IsCompact K)
    (hz : ∀ v ∉ K, g v = 0) : HasCompactSupport g := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro v hv
  by_contra hn
  exact hv (hz v hn)

def LocalParticleBound (T A R P : ℝ) (f : Particle) : Prop :=
  ∀ t∈Icc 0 T, ∀ x v : Vec, |f (t,x,v)|≤A ∧
    (f (t,x,v)≠0 → ‖x‖≤R ∧ ‖v‖≤P)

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

lemma uniform_compact_moment {X W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → X → Vec → ℝ} {f : X → Vec → ℝ} {S : Set X} {P : ℝ}
    (hF : ∀ n, ∀ p∈S, Continuous (F n p)) (hf : ∀ p∈S, Continuous (f p))
    (hSF : ∀ n, ∀ p∈S, ∀ v : Vec, P<‖v‖ → F n p v=0)
    (hSf : ∀ p∈S, ∀ v : Vec, P<‖v‖ → f p v=0)
    (hlim : TendstoUniformlyOn (fun n (p : X × Vec) => F n p.1 p.2)
      (fun p => f p.1 p.2) atTop {p | p.1∈S})
    {ψ : Vec → W} (hψ : Continuous ψ) (hbψ : ∀ v, ‖ψ v‖≤1) :
    TendstoUniformlyOn (fun n p => ∫ v, F n p v • ψ v) (fun p => ∫ v, f p v • ψ v) atTop S := by
  let K := closedBall (0:Vec) P
  have hK : IsCompact K := isCompact_closedBall _ _
  have hkiF (n : ℕ) (p : X) (hp : p∈S) : HasCompactSupport (F n p) :=
    compactSupport_of_zero_off hK (fun v hv => hSF n p hp v (by simpa only [K,mem_closedBall_zero_iff,not_le] using hv))
  have hkif (p : X) (hp : p∈S) : HasCompactSupport (f p) :=
    compactSupport_of_zero_off hK (fun v hv => hSf p hp v (by simpa only [K,mem_closedBall_zero_iff,not_le] using hv))
  have hiF (n : ℕ) (p : X) (hp : p∈S) : Integrable (fun v => F n p v • ψ v) :=
    ((hF n p hp).smul hψ).integrable_of_hasCompactSupport (hkiF n p hp).smul_right
  have hif (p : X) (hp : p∈S) : Integrable (fun v => f p v • ψ v) :=
    ((hf p hp).smul hψ).integrable_of_hasCompactSupport (hkif p hp).smul_right
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(volume.real K+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn p hp
  rw [dist_eq_norm,← integral_sub (hif p hp) (hiF n p hp)]
  have he : (∫ v in K, f p v • ψ v-F n p v • ψ v)=∫ v, f p v • ψ v-F n p v • ψ v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have hv' : P<‖v‖ := by simpa only [K,mem_closedBall_zero_iff,not_le] using hv
    simp [hSf p hp v hv',hSF n p hp v hv']
  rw [← he]
  have hb : ∀ v∈K, ‖f p v • ψ v-F n p v • ψ v‖≤δ := by
    intro v hv
    have hh := hn (p,v) hp
    rw [dist_eq_norm,Real.norm_eq_abs] at hh
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hh.le (hbψ v) (norm_nonneg _) hδ.le).trans_eq (mul_one δ)
  apply (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hb).trans_lt
  have hd : δ*(volume.real K+1)=ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
  nlinarith

lemma continuous_velocity_slice {f : Particle} {T t : ℝ}
    (hf : ContinuousOn f {p | p.1∈Icc 0 T}) (ht : t∈Icc 0 T) (x : Vec) :
    Continuous (fun v => f (t,x,v)) := by
  apply continuousOn_univ.mp
  apply hf.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
  exact fun _ _ => ht

lemma uniform_source_moments {f : ℕ → Particle} {g : Particle} {T A R P : ℝ}
    (hf : ∀ n, ContinuousOn (f n) {p | p.1∈Icc 0 T})
    (hg : ContinuousOn g {p | p.1∈Icc 0 T})
    (hbF : ∀ n, LocalParticleBound T A R P (f n)) (hbG : LocalParticleBound T A R P g)
    (hl : TendstoUniformlyOn f g atTop {p | p.1∈Icc 0 T}) :
    TendstoUniformlyOn (fun n (p : ℝ × Vec) => rho (fun z => f n (p.1,z)) p.2)
      (fun p => rho (fun z => g (p.1,z)) p.2) atTop {p | p.1∈Icc 0 T} ∧
    TendstoUniformlyOn (fun n (p : ℝ × Vec) => current (fun z => f n (p.1,z)) p.2)
      (fun p => current (fun z => g (p.1,z)) p.2) atTop {p | p.1∈Icc 0 T} := by
  have hcF (n : ℕ) (p : ℝ × Vec) (hp : p.1∈Icc 0 T) : Continuous (fun v => f n (p.1,p.2,v)) :=
    continuous_velocity_slice (hf n) hp p.2
  have hcG (p : ℝ × Vec) (hp : p.1∈Icc 0 T) : Continuous (fun v => g (p.1,p.2,v)) :=
    continuous_velocity_slice hg hp p.2
  have hsF (n : ℕ) (p : ℝ × Vec) (hp : p.1∈Icc 0 T) (v : Vec) (hv : P<‖v‖) : f n (p.1,p.2,v)=0 := by
    by_contra hn
    exact (not_le_of_gt hv) ((hbF n p.1 hp p.2 v).2 hn).2
  have hsG (p : ℝ × Vec) (hp : p.1∈Icc 0 T) (v : Vec) (hv : P<‖v‖) : g (p.1,p.2,v)=0 := by
    by_contra hn
    exact (not_le_of_gt hv) ((hbG p.1 hp p.2 v).2 hn).2
  have hl' := hl.comp (fun p : (ℝ × Vec) × Vec => (p.1.1,p.1.2,p.2))
  have hr := uniform_compact_moment hcF hcG hsF hsG hl' (continuous_const (y:=(1:ℝ))) (fun v => by norm_num)
  have hj := uniform_compact_moment hcF hcG hsF hsG hl' (contDiff_velocity (k:=1)).continuous
    (fun v => (norm_velocity_lt_one v).le)
  constructor
  · convert hr using 1; simp only [smul_eq_mul,mul_one,rho]; rfl
  · exact hj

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

def curlMap : (Vec →L[ℝ] Vec) →L[ℝ] Vec :=
  ({ toFun := fun A => WithLp.toLp 2 ![A (basis 1) 2-A (basis 2) 1,
        A (basis 2) 0-A (basis 0) 2,A (basis 0) 1-A (basis 1) 0]
     map_add' := by intro A B; ext i; fin_cases i <;> simp <;> ring
     map_smul' := by intro r A; ext i; fin_cases i <;> simp <;> ring } :
       (Vec →L[ℝ] Vec) →ₗ[ℝ] Vec).toContinuousLinearMap

lemma curl_eq_curlMap {g : Vec → Vec} (hg : Differentiable ℝ g) (x : Vec) :
    curl g x=curlMap (fderiv ℝ g x) := by
  have hi (i j : Fin 3) : spatialPartial (fun y => g y i) x j=(fderiv ℝ g x (basis j)) i := by
    have hh := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
    change HasFDerivAt (fun y => g y i) _ x at hh
    rw [spatialPartial,hh.fderiv]
    rfl
  ext i
  fin_cases i <;> simp [curl,curlMap,hi]

def divMap : (Vec →L[ℝ] Vec) →L[ℝ] ℝ :=
  ({ toFun := fun A => ∑ i : Fin 3, A (basis i) i
     map_add' := by intro A B; simp [Finset.sum_add_distrib]
     map_smul' := by intro r A; simp [Finset.mul_sum] } :
       (Vec →L[ℝ] Vec) →ₗ[ℝ] ℝ).toContinuousLinearMap

lemma divergence_eq_divMap {g : Vec → Vec} (hg : Differentiable ℝ g) (x : Vec) :
    divergence g x=divMap (fderiv ℝ g x) := by
  change (∑ i : Fin 3, spatialPartial (fun y => g y i) x i)=∑ i : Fin 3, (fderiv ℝ g x) (basis i) i
  apply Finset.sum_congr rfl
  intro i hi
  have hh := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
  change HasFDerivAt (fun y => g y i) _ x at hh
  rw [spatialPartial,hh.fderiv]
  rfl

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

lemma weighted_uniform_sum {ι : Type} [Fintype ι] {X W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set X}
    {F : ι → ℕ → X → W} {g : ι → X → W} (w : ι → ℝ)
    (h : ∀ b, TendstoUniformlyOn (F b) (g b) atTop s) :
    TendstoUniformlyOn (fun n x => ∑ b, w b • F b n x) (fun x => ∑ b, w b • g b x) atTop s := by
  classical
  generalize (Finset.univ : Finset ι) = I
  induction I using Finset.induction_on with
  | empty => rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; exact .of_forall fun n x hx => by simpa using hε
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (((w i • ContinuousLinearMap.id ℝ W).uniformContinuous.comp_tendstoUniformlyOn (h i)).add ih)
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
private lemma sliceLimit {T : ℝ} {g : ℕ → Field} {h : Field}
    (sm : ∀ n, ContDiff ℝ ∞ (g n)) (conv : TendstoUniformlyOn g h atTop {p | p.1∈Icc 0 T})
    (jet : ∃ C : ℝ, ∀ n, ∀ t∈Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => g n (t,y)) x‖≤C) :
    ∃ D : ℝ × Vec → (Vec →L[ℝ] Vec), TendstoUniformlyOn (fun n p => fderiv ℝ (fun y=>g n (p.1,y)) p.2) D atTop {p | p.1∈Icc 0 T} ∧ ∀ t∈Icc 0 T, ∀ x,HasFDerivAt (fun y => h (t,y)) (D (t,x)) x := by
  obtain ⟨C,c⟩ := jet
  apply Limits.uniform_spatial_derivative_limit (by positivity : 0≤2 * max 0 C) _ _ conv
  · intro n t _; exact ((sm n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  · intro n t ht; apply Limits.curvature_of_second_derivative_bound ((sm n).comp (contDiff_const.prodMk contDiff_id)) (le_max_left _ _)
    exact fun x => (c n t ht x).trans (le_max_right _ _)
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro ι _ P v T hT I A u s hf he hb K hm
  obtain ⟨K,hK,cap⟩ := K
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:Phase)
  have supp n i t (ht : t∈I) x p (hn : (u n).f i (t,x,p) ≠ 0) : ‖x‖≤R ∧ ‖p‖≤R := by
    have hh := hR (cap n i t ht (subset_tsupport _ hn))
    exact max_le_iff.mp (mem_closedBall_zero_iff.mp hh)
  have mom i : TendstoUniformlyOn (fun n (p : ℝ × Vec) => Limits.rho (fun z => (u n).f i (p.1,z)) p.2)
      (fun p => Limits.rho (fun z => s.f i (p.1,z)) p.2) atTop {p | p.1∈I} ∧
    TendstoUniformlyOn (fun n (p : ℝ × Vec) => Limits.current (fun z => (u n).f i (p.1,z)) p.2)
      (fun p => Limits.current (fun z => s.f i (p.1,z)) p.2) atTop {p | p.1∈I} := by
    obtain ⟨C,hn,hs⟩ := ampLimit (hf i).2.1 ((hf i).2.2 0)
    apply Limits.uniform_source_moments (fun n => ((hf i).1 n).continuous.continuousOn) ((hf i).2.1.continuousOn (.of_forall fun n => ((hf i).1 n).continuous.continuousOn)) (A:=C) (R:=R) (P:=R) _ _ (hf i).2.1
    · exact fun n t ht x p => ⟨hn n t ht (x,p),supp n i t ht x p⟩
    · intro t ht x p; refine ⟨hs t ht (x,p),?_⟩; intro hn
      by_contra h; apply hn; apply tendsto_nhds_unique ((hf i).2.1.tendsto_at (x:=(t,x,p)) ht)
      apply tendsto_const_nhds.congr; intro n; exact (not_ne_iff.mp (fun ne => h (supp n i t ht x p ne))).symm
  let wt := fun i => P.charge i / P.ε₀
  have dr := Limits.weighted_uniform_sum wt (fun i => (mom i).1)
  have dj := Limits.weighted_uniform_sum wt (fun i => (mom i).2)
  obtain ⟨XE,de,hdE⟩ := sliceLimit he.1 he.2.1 (he.2.2 2)
  obtain ⟨XB,db,hdB⟩ := sliceLimit hb.1 hb.2.1 (hb.2.2 2)
  have se n t : Differentiable ℝ (fun y => (u n).E (t,y)) := ((he.1 n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have sb n t : Differentiable ℝ (fun y => (u n).B (t,y)) := ((hb.1 n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have fullE := Limits.uniform_assembleDerivative ((Limits.curlMap.uniformContinuous.comp_tendstoUniformlyOn db).sub dj) de
  have fullB := Limits.uniform_assembleDerivative ((Limits.curlMap.uniformContinuous.comp_tendstoUniformlyOn de).neg) db
  obtain ⟨ec,ed⟩ := Limits.c1_slab_uniform_derivative hT he.1 he.2.1 (fullE.congr (.of_forall fun n p hp => by
    change Limits.assembleDerivative _ _ = fderiv ℝ (u n).E p
    rw [Limits.fderiv_eq_assemble ((he.1 n).differentiable (by simp))]; congr 1
    have eq := (hm n p.1 hp p.2).1
    change _ = Limits.curl _ _ - _ at eq
    rw [Limits.curl_eq_curlMap (sb n p.1)] at eq; exact eq.symm))
  obtain ⟨bc,bd⟩ := Limits.c1_slab_uniform_derivative hT hb.1 hb.2.1 (fullB.congr (.of_forall fun n p hp => by
    change Limits.assembleDerivative _ _ = fderiv ℝ (u n).B p
    rw [Limits.fderiv_eq_assemble ((hb.1 n).differentiable (by simp))]; congr 1
    have eq := (hm n p.1 hp p.2).2.1
    change _ = -Limits.curl _ _ at eq
    rw [Limits.curl_eq_curlMap (se n p.1)] at eq; exact eq.symm))
  refine ⟨ec,bc,?_⟩; intro t ht
  have sle : Differentiable ℝ (fun y => s.E (t,y)) := fun x => (hdE t ht x).differentiableAt
  have slb : Differentiable ℝ (fun y => s.B (t,y)) := fun x => (hdB t ht x).differentiableAt
  refine ⟨?_,?_,?_,?_⟩ <;> intro x
  · change _ - Limits.curl _ _ = _
    rw [Limits.derivWithin_slab_assemble hT ht (ed (t,x) ht),Limits.curl_eq_curlMap slb,(hdB t ht x).fderiv]; dsimp only [Pi.sub_apply,Function.comp_apply,Limits.current,wt]; rw [sub_sub_cancel_left]; rfl
  · change _ + Limits.curl _ _ = _
    rw [Limits.derivWithin_slab_assemble hT ht (bd (t,x) ht),Limits.curl_eq_curlMap sle,(hdE t ht x).fderiv]; exact neg_add_cancel _
  · change Limits.divergence _ _ = _; rw [Limits.divergence_eq_divMap sle,(hdE t ht x).fderiv]
    apply tendsto_nhds_unique ((Limits.divMap.uniformContinuous.comp_tendstoUniformlyOn de).tendsto_at (x:=(t,x)) ht)
    apply (dr.tendsto_at (x:=(t,x)) ht).congr; intro n
    exact ((Limits.divergence_eq_divMap (se n t) x).symm.trans (hm n t ht x).2.2.1).symm
  · change Limits.divergence _ _ = _; rw [Limits.divergence_eq_divMap slb,(hdB t ht x).fderiv]
    apply tendsto_nhds_unique ((Limits.divMap.uniformContinuous.comp_tendstoUniformlyOn db).tendsto_at (x:=(t,x)) ht)
    apply tendsto_const_nhds.congr; intro n
    exact ((Limits.divergence_eq_divMap (sb n t) x).symm.trans (hm n t ht x).2.2.2).symm
end
