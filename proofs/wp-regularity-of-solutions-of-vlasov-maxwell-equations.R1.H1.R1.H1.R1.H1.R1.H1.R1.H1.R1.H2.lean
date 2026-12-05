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

end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM
universe u v

lemma contDiff_fderiv_slice {A U W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : A × U → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : A × U => fderiv ℝ (fun x => F (p.1,x)) p.2) := by
  have he (p : A × U) : fderiv ℝ (fun x => F (p.1,x)) p.2 =
      (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ A U) := by
    have hin : HasFDerivAt (fun x : U => (p.1,x)) (ContinuousLinearMap.inr ℝ A U) p.2 := by
      convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
    exact ((hF.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
  simp_rw [he]
  exact (hF.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

lemma smooth_spatial_limit_nat {A U : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (k : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : ℕ → A × U → W} {f : A × U → W} {S : Set A},
      (∀ n, ContDiff ℝ ∞ (F n)) →
      (∀ j : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈S → ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => F n (t,y)) x‖≤C) →
      TendstoUniformlyOn F f atTop {p | p.1∈S} →
      (∀ t∈S, ContDiff ℝ k (fun x => f (t,x))) ∧
      ContinuousOn (fun p : A × U => iteratedFDeriv ℝ k (fun x => f (p.1,x)) p.2) {p | p.1∈S} ∧
      TendstoUniformlyOn (fun n (p : A × U) => iteratedFDeriv ℝ k (fun x => F n (p.1,x)) p.2)
        (fun p : A × U => iteratedFDeriv ℝ k (fun x => f (p.1,x)) p.2) atTop {p | p.1∈S} := by
  induction k with
  | zero =>
    intro W _ _ _ F f S hF hb hl
    have hc : ContinuousOn f {p | p.1∈S} := hl.continuousOn
      (Frequently.of_forall fun n => (hF n).continuous.continuousOn)
    refine ⟨fun t ht => contDiff_zero.mpr (hc.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ht)),?_,?_⟩
    · simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryFin0 ℝ U W).symm.continuous.comp_continuousOn hc
    · simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryFin0 ℝ U W).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hl
  | succ k ih =>
    intro W _ _ _ F f S hF hb hl
    obtain ⟨C,hC,hCb⟩ := hb 2
    obtain ⟨D,hD,hd⟩ := uniform_spatial_derivative_limit (by positivity : 0≤2*C)
      (fun n t ht => ((hF n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (fun n t ht => curvature_of_second_derivative_bound
        ((hF n).comp (contDiff_const.prodMk contDiff_id)) hC (hCb n t ht)) hl
    let DF : ℕ → A × U → (U →L[ℝ] W) := fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2
    let df : A × U → (U →L[ℝ] W) := fun p => fderiv ℝ (fun x => f (p.1,x)) p.2
    have hdl : TendstoUniformlyOn DF df atTop {p | p.1∈S} :=
      hD.congr_right (fun p hp => (hd p.1 hp p.2).fderiv.symm)
    have hdb : ∀ j : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈S → ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => DF n (t,y)) x‖≤C := by
      intro j
      obtain ⟨C,hC,hCb⟩ := hb (j+1)
      exact ⟨C,hC,fun n t ht x => by simpa only [DF,norm_iteratedFDeriv_fderiv] using hCb n t ht x⟩
    obtain ⟨hsc,hjc,hjl⟩ := ih (fun n => contDiff_fderiv_slice (hF n)) hdb hdl
    refine ⟨?_,?_,?_⟩
    · intro t ht
      rw [show (↑(k+1) : ℕ∞ω)=↑k+1 by simp,contDiff_succ_iff_fderiv]
      exact ⟨fun x => (hd t ht x).differentiableAt,by simp,hsc t ht⟩
    · simpa only [df,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryRightEquiv' ℝ k U W).symm.continuous.comp_continuousOn hjc
    · simpa only [DF,df,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryRightEquiv' ℝ k U W).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hjl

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

lemma spatiallySmoothSlab_of_uniform_jets {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → ℝ × U → W} {f : ℝ × U → W} {T : ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈Icc (0:ℝ) T → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => F n (t,y)) x‖≤C)
    (hl : TendstoUniformlyOn F f atTop {p | p.1∈Icc (0:ℝ) T}) :
    SpatiallySmoothSlab T f := by
  refine ⟨?_,?_⟩
  · intro t ht
    rw [contDiff_infty]
    exact fun n => (smooth_spatial_limit_nat n hF hb hl).1 t ht
  · exact fun n => (smooth_spatial_limit_nat n hF hb hl).2.1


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

lemma boundedSpatiallySmoothSlab_of_uniform_jets {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → ℝ × U → W} {f : ℝ × U → W} {T : ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈Icc (0:ℝ) T → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => F n (t,y)) x‖≤C)
    (hl : TendstoUniformlyOn F f atTop {p | p.1∈Icc (0:ℝ) T}) :
    BoundedSpatiallySmoothSlab T f := by
  refine ⟨spatiallySmoothSlab_of_uniform_jets hF hb hl,?_⟩
  intro k
  obtain ⟨C,hC,hCb⟩ := hb k
  refine ⟨C,hC,?_⟩
  intro t ht x
  have hj := (smooth_spatial_limit_nat k hF hb hl).2.2.tendsto_at (x:=(t,x)) ht
  exact le_of_tendsto hj.norm (Eventually.of_forall fun n => hCb n t ht x)











end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM









end RVM

end

end OAI

end


theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V W _ _ _ _ _ _ T hT I A g h ha
  obtain ⟨sm,lim,b⟩ := ha
  have b' k := (b k).choose_spec
  have hh := OAI.RVM.boundedSpatiallySmoothSlab_of_uniform_jets sm (fun k => ⟨max ((b k).choose) 0, le_max_right _ _, fun n t ht x => (b' k n t ht x).trans (le_max_left _ _)⟩) lim
  exact ⟨hh.1.1,hh.1.2, fun k => ⟨(hh.2 k).choose,(hh.2 k).choose_spec.2⟩⟩
