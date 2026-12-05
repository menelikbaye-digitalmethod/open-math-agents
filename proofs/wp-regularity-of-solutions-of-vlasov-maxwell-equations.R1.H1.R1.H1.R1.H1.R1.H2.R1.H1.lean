import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6. Credit: @my-other-github-account. Modified for the finite-species Maxwell conditional first spatial gradient estimate.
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
noncomputable section
open _root_ renaming NormedAddCommGroup → NormGroup, DifferentiableAt → DiffAt, continuous_const → cConst, mul_le_mul_of_nonneg_left → mulLeft, mul_le_mul_of_nonneg_right → mulRight, ContinuousLinearMap → CLMap, continuous_fst → cFst, continuous_snd → cSnd, norm_nonneg → norm0, contDiff_const → cdConst, differentiableAt_const → daConst, ContinuousOn → ContOn, ContDiffAt → CDAt, ContDiffOn → CDOn, ContDiff → CD, iteratedFDeriv → iterD, continuous_subtype_val → cVal, HasCompactSupport → CptSupp, hasFDerivAt_const → fdConst, continuous_id → cId, norm_smul → normSmul, contDiff_fst → cdFst, contDiff_snd → cdSnd, differentiableAt_id → daId, contDiffAt_const → cdaConst, hasDerivAt_const → dConst, hasFDerivAt_id → fdId, mul_nonneg → mul0, Continuous → Cont, NormedSpace → NSpace, abs_nonneg → abs0, sub_zero → subZero, smul_eq_mul → smulMul
open Filter Set Metric ODE MeasureTheory
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Pointwise
section
namespace OAI
section
namespace RVMS
abbrev Vec:= EuclideanSpace ℝ (Fin 3)
abbrev Phase:= Vec×Vec
abbrev Particle:= ℝ×Phase→ ℝ
abbrev Field:= ℝ×Vec→ Vec
def q (v:Vec):ℝ:= Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v:Vec):Vec:= (q v)⁻¹•v
def basis (i:Fin 3):Vec:= WithLp.toLp 2 (Pi.single i (1:ℝ))
def cross (a b:Vec):Vec:= WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1,a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
def spPartial (g:Vec→ ℝ) (x:Vec) (i:Fin 3):ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F:Vec→ Vec) (x:Vec):ℝ :=
  ∑ i:Fin 3,spPartial (fun y=>F y i) x i
def curl (F:Vec→ Vec) (x:Vec):Vec:= WithLp.toLp 2
  ![spPartial (fun y=>F y 2) x 1 - spPartial (fun y=>F y 1) x 2,
    spPartial (fun y=>F y 0) x 2 - spPartial (fun y=>F y 2) x 0,
    spPartial (fun y=>F y 1) x 0 - spPartial (fun y=>F y 0) x 1]
structure Species (ι:Type) [Fintype ι] where
  kappa:ι→ ℝ
  weight:ι→ ℝ
  kappa_ne:∀ a,kappa a≠0
  weight_ne:∀ a,weight a≠0
  ratio_pos:∀ a,0 < weight a / kappa a
variable {ι:Type} [Fintype ι]
def rho (σ:Species ι) (g:ι→ Phase→ ℝ) (x:Vec):ℝ :=
  ∑ a,σ.weight a * ∫ v:Vec,g a (x,v)
def current (σ:Species ι) (g:ι→ Phase→ ℝ) (x:Vec):Vec :=
  ∑ a,σ.weight a•∫ v:Vec,g a (x,v)•velocity v
structure Datum (ι:Type) where
  f₀:ι→ Phase→ ℝ
  E₀:Vec→ Vec
  B₀:Vec→ Vec
def BoundedSmth (F:Vec→ Vec):Prop :=
  CD ℝ ∞ F ∧ ∀ n:ℕ,∃ C:ℝ,∀ x:Vec,
    ‖iterD ℝ n F x‖≤ C
def Admissible (σ:Species ι) (d:Datum ι):Prop :=
  (∀ a,CD ℝ ∞ (d.f₀ a)) ∧ (∀ a,CptSupp (d.f₀ a)) ∧ (∀ a z,0≤ d.f₀ a z) ∧
  BoundedSmth d.E₀ ∧ BoundedSmth d.B₀ ∧
  MemLp d.E₀ 2 volume ∧ MemLp d.B₀ 2 volume ∧
  (∀ x,divergence d.E₀ x = rho σ d.f₀ x) ∧
  (∀ x,divergence d.B₀ x = 0)
structure Solution (ι:Type) where
  f:ι→ Particle
  E:Field
  B:Field
def partHalfSpace:Set (ℝ×Phase):= {z | 0≤ z.1}
def fieldHalfSpace:Set (ℝ×Vec):= {z | 0≤ z.1}
def partSlab (T:ℝ):Set (ℝ×Phase):= {z | z.1∈Icc 0 T}
def fieldSlab (T:ℝ):Set (ℝ×Vec):= {z | z.1∈Icc 0 T}
def CptOnFinHors (s:Solution ι):Prop :=
  ∀ T:ℝ,0≤ T→ ∃ K:Set Phase,IsCompact K ∧
    ∀ a,∀ t∈Icc 0 T,tsupport (fun z=>s.f a (t,z)) ⊆ K
def SmthOnFinHors (s:Solution ι):Prop:= ∀ T:ℝ,0≤ T →
  (∀ a,CDOn ℝ ∞ (s.f a) (partSlab T)) ∧
  CDOn ℝ ∞ s.E (fieldSlab T) ∧ CDOn ℝ ∞ s.B (fieldSlab T)
end RVMS
end
end OAI
end
section
namespace OAI
section
namespace RVM
abbrev Vec:= EuclideanSpace ℝ (Fin 3)
abbrev Phase:= Vec×Vec
abbrev Particle:= ℝ×Phase→ ℝ
abbrev Field:= ℝ×Vec→ Vec
def q (v:Vec):ℝ:= Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v:Vec):Vec:= (q v)⁻¹•v
def basis (i:Fin 3):Vec:= WithLp.toLp 2 (Pi.single i (1:ℝ))
def dot (a b:Vec):ℝ:= ∑ i:Fin 3,a i * b i
def cross (a b:Vec):Vec:= WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1,a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
def spPartial (g:Vec→ ℝ) (x:Vec) (i:Fin 3):ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F:Vec→ Vec) (x:Vec):ℝ :=
  ∑ i:Fin 3,spPartial (fun y=>F y i) x i
def curl (F:Vec→ Vec) (x:Vec):Vec:= WithLp.toLp 2
  ![spPartial (fun y=>F y 2) x 1 - spPartial (fun y=>F y 1) x 2,
    spPartial (fun y=>F y 0) x 2 - spPartial (fun y=>F y 2) x 0,
    spPartial (fun y=>F y 1) x 0 - spPartial (fun y=>F y 0) x 1]
def rho (g:Phase→ ℝ) (x:Vec):ℝ:= ∫ v:Vec,g (x,v)
def current (g:Phase→ ℝ) (x:Vec):Vec :=
  ∫ v:Vec,g (x,v)•velocity v
structure Datum where
  f₀:Phase→ ℝ
  E₀:Vec→ Vec
  B₀:Vec→ Vec
def BoundedSmth (F:Vec→ Vec):Prop :=
  CD ℝ ∞ F ∧ ∀ n:ℕ,∃ C:ℝ,∀ x:Vec,
    ‖iterD ℝ n F x‖≤ C
structure Solution where
  f:Particle
  E:Field
  B:Field
def partHalfSpace:Set (ℝ×Phase):= {z | 0≤ z.1}
def fieldHalfSpace:Set (ℝ×Vec):= {z | 0≤ z.1}
def partSlab (T:ℝ):Set (ℝ×Phase):= {z | z.1∈Icc 0 T}
def fieldSlab (T:ℝ):Set (ℝ×Vec):= {z | z.1∈Icc 0 T}
def CptOnFinHors (s:Solution):Prop :=
  ∀ T:ℝ,0≤ T→ ∃ K:Set Phase,IsCompact K ∧
    ∀ t∈Icc 0 T,tsupport (fun z=>s.f (t,z)) ⊆ K
def SmthOnFinHors (s:Solution):Prop:= ∀ T:ℝ,0≤ T →
  CDOn ℝ ∞ s.f (partSlab T) ∧
  CDOn ℝ ∞ s.E (fieldSlab T) ∧ CDOn ℝ ∞ s.B (fieldSlab T)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma q_pos (v:Vec):0 < q v:=by
  exact Real.sqrt_pos.2 (by positivity)
lemma q_sq (v:Vec):q v ^ 2 = 1 + ‖v‖ ^ 2:=by
  exact Real.sq_sqrt (by positivity)
lemma norm_lt_q (v:Vec):‖v‖ < q v:=by
  have hp:= q_pos v
  have hs:= q_sq v
  nlinarith [sq_nonneg ‖v‖,norm0 v]
lemma norm_vel_lt_one (v:Vec):‖velocity v‖ < 1:=by
  rw [velocity,normSmul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (q_pos v))]
  rw [← div_eq_inv_mul]
  exact (div_lt_one (q_pos v)).2 (norm_lt_q v)
lemma dot_comm (a b:Vec):dot a b = dot b a:=by
  simp only [dot,mul_comm]
lemma dot_add_left (a b c:Vec):dot (a + b) c = dot a c + dot b c:=by
  simp [dot,add_mul,Finset.sum_add_distrib]
lemma dot_sub_left (a b c:Vec):dot (a - b) c = dot a c - dot b c:=by
  simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul_left (r:ℝ) (a b:Vec):dot (r•a) b = r * dot a b:=by
  simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_add_right (a b c:Vec):dot a (b + c) = dot a b + dot a c:=by
  rw [dot_comm,dot_add_left,dot_comm b a,dot_comm c a]
lemma dot_smul_right (r:ℝ) (a b:Vec):dot a (r•b) = r * dot a b:=by
  rw [dot_comm,dot_smul_left,dot_comm b a]
lemma dot_eq_inner (a b:Vec):dot a b = inner ℝ a b:=by
  simp [dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
lemma dot_self (a:Vec):dot a a = ‖a‖ ^ 2:=by
  rw [dot_eq_inner,real_inner_self_eq_norm_sq]
lemma dot_le_norm (a b:Vec):dot a b≤ ‖a‖ * ‖b‖:=by
  rw [dot_eq_inner]
  exact real_inner_le_norm a b
lemma cone_denom_pos (v n:Vec) (hn:‖n‖ = 1) :
    0 < 1 - dot n (velocity v):=by
  have h:= dot_le_norm n (velocity v)
  rw [hn,one_mul] at h
  linarith [norm_vel_lt_one v]
lemma hasDerivAt_dot {f g:ℝ→ Vec} {f' g':Vec} {s:ℝ}
    (hf:HasDerivAt f f' s) (hg:HasDerivAt g g' s) :
    HasDerivAt (fun t=>dot (f t) (g t))
      (dot (f s) g' + dot f' (g s)) s:=by
  simpa only [dot_eq_inner] using hf.inner ℝ hg
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma hasDerivAt_part_energy {V:ℝ→ Vec} {K:Vec} {s:ℝ}
    (hV:HasDerivAt V K s) :
    HasDerivAt (fun t=>q (V t)) (dot (velocity (V s)) K) s:=by
  have hp:1+‖V s‖^2≠0:= ne_of_gt (by positivity)
  have h:= ((hV.norm_sq).const_add 1).sqrt hp
  convert h using 1 <;> try rfl
  rw [velocity,dot_smul_left,dot_eq_inner]
  dsimp [q]
  have hq:Real.sqrt (1+‖V s‖^2)≠0:= ne_of_gt (q_pos (V s))
  field_simp
lemma hasDerivAt_part_vel {V:ℝ→ Vec} {K:Vec} {s:ℝ}
    (hV:HasDerivAt V K s) :
    HasDerivAt (fun t=>velocity (V t))
      ((q (V s))⁻¹•(K-dot (velocity (V s)) K•velocity (V s))) s:=by
  have hq:= hasDerivAt_part_energy hV
  have h:= (hq.inv (ne_of_gt (q_pos (V s)))).smul hV
  convert h using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,velocity,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smulMul]
  ring
lemma contDiff_q {k:ℕ∞ω}:CD ℝ k q:=by
  exact ((cdConst:CD ℝ k (fun _:Vec=>(1:ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v=>by positivity)
lemma contDiff_vel {k:ℕ∞ω}:CD ℝ k velocity:=by
  exact (contDiff_q.inv (fun v=>ne_of_gt (q_pos v))).smul contDiff_id
lemma contDiff_cross {k:ℕ∞ω}:CD ℝ k (fun z:Vec×Vec=>cross z.1 z.2):=by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change CD ℝ k (fun z:Vec×Vec=>z.1 1 * z.2 2 - z.1 2 * z.2 1)
    fun_prop
  · change CD ℝ k (fun z:Vec×Vec=>z.1 2 * z.2 0 - z.1 0 * z.2 2)
    fun_prop
  · change CD ℝ k (fun z:Vec×Vec=>z.1 0 * z.2 1 - z.1 1 * z.2 0)
    fun_prop
lemma sum_basis (v:Vec):∑ i:Fin 3,v i•basis i = v:=by
  ext j
  simp [basis,Pi.single_apply]
lemma clm_sum_basis (L:Vec →L[ℝ] ℝ) (v:Vec) :
    L v = ∑ i:Fin 3,v i * L (basis i):=by
  conv_lhs=>rw [← sum_basis v]
  simp only [map_sum,map_smul,smulMul]
lemma full_diral_der {f:Particle} {t:ℝ} {x v u K:Vec}
    (hf:DiffAt ℝ f (t,x,v)) :
    fderiv ℝ f (t,x,v) (1,u,K) =
      deriv (fun t'=>f (t',x,v)) t +
      (∑ i:Fin 3,u i * spPartial (fun y=>f (t,y,v)) x i) +
      (∑ i:Fin 3,K i * spPartial (fun v'=>f (t,x,v')) v i):=by
  let L:= fderiv ℝ f (t,x,v)
  have hT:= hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (dConst t (x,v)))
  have hιX:HasFDerivAt (fun y:Vec=>(t,y,v))
      ((0:Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x:=by
    exact (fdConst t x).prodMk
      ((fdId x).prodMk (fdConst v x))
  have hιV:HasFDerivAt (fun y:Vec=>(t,x,y))
      ((0:Vec →L[ℝ] ℝ).prod ((0:Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v:=by
    exact (fdConst t v).prodMk
      ((fdConst x v).prodMk (fdId v))
  have hX:= hf.hasFDerivAt.comp x hιX
  have hV:= hf.hasFDerivAt.comp v hιV
  have ht:deriv (fun t'=>f (t',x,v)) t = L (1,0,0):=by
    have h:= hT.deriv
    exact h
  have hx:fderiv ℝ (fun y=>f (t,y,v)) x u = L (0,u,0):=by
    have h:= congrArg (fun F:Vec →L[ℝ] ℝ=>F u) hX.fderiv
    convert h using 1 <;> rfl
  have hv:fderiv ℝ (fun v'=>f (t,x,v')) v K = L (0,0,K):=by
    have h:= congrArg (fun F:Vec →L[ℝ] ℝ=>F K) hV.fderiv
    convert h using 1 <;> rfl
  change L (1,u,K) = deriv (fun t'=>f (t',x,v)) t +
    (∑ i:Fin 3,u i * fderiv ℝ (fun y=>f (t,y,v)) x (basis i)) +
    (∑ i:Fin 3,K i * fderiv ℝ (fun v'=>f (t,x,v')) v (basis i))
  rw [← clm_sum_basis,← clm_sum_basis,ht,hx,hv]
  rw [← map_add,← map_add]
  congr 1
  ext <;> simp
lemma hasDerivAt_part_along_curve {f:Particle} {X V:ℝ→ Vec}
    {t:ℝ} {u K:Vec} (hf:DiffAt ℝ f (t,X t,V t))
    (hX:HasDerivAt X u t) (hV:HasDerivAt V K t) :
    HasDerivAt (fun s=>f (s,X s,V s))
      (deriv (fun s=>f (s,X t,V t)) t +
      (∑ i:Fin 3,u i * spPartial (fun y=>f (t,y,V t)) (X t) i) +
      (∑ i:Fin 3,K i * spPartial (fun v'=>f (t,X t,v')) (V t) i)) t:=by
  have h:= hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hX.prodMk hV))
  rw [full_diral_der hf] at h
  exact h
lemma part_diffAt_pos {s:Solution}
    (hreg:CDOn ℝ 1 s.f partHalfSpace) {t:ℝ} (ht:0 < t) (x v:Vec) :
    DiffAt ℝ s.f (t,x,v):=by
  have hnhds:partHalfSpace∈nhds (t,x,v):=by
    have hopen:IsOpen {z:ℝ×Phase | 0 < z.1} :=
      isOpen_lt cConst cFst
    apply Filter.mem_of_superset (hopen.mem_nhds ht)
    intro z hz
    change 0≤ z.1
    exact le_of_lt hz
  exact ((hreg (t,x,v) ht.le).contDiffAt hnhds).differentiableAt (by norm_num)
lemma cross_dot_square (a b:Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2:=by
  simp [dot,cross,Fin.sum_univ_succ]
  ring
lemma norm_cross_le (a b:Vec):‖cross a b‖≤ ‖a‖*‖b‖:=by
  have h:= cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm0 (cross a b),norm0 a,norm0 b,
    mul0 (norm0 a) (norm0 b),sq_nonneg (dot a b)]
lemma fderiv_vel_apply (v h:Vec) :
    fderiv ℝ velocity v h = (q v)⁻¹•(h-dot (velocity v) h•velocity v):=by
  have hc:HasDerivAt (fun r:ℝ=>v+r•h) h 0:=by
    have hh:= (dConst (0:ℝ) v).add
      ((hasDerivAt_id (0:ℝ)).smul_const h)
    change HasDerivAt (fun r:ℝ=>v+r•h) (0+(1:ℝ)•h) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hv:HasFDerivAt velocity (fderiv ℝ velocity v) (v+(0:ℝ)•h):=by
    simpa only [zero_smul,add_zero] using
      (contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0) v).hasFDerivAt
  have h₁:= hv.comp_hasDerivAt 0 hc
  have h₂:= hasDerivAt_part_vel hc
  have he:= h₁.unique h₂
  simpa using he
lemma spPartial_vel (v:Vec) (i j:Fin 3) :
    spPartial (fun w=>velocity w j) v i =
      (q v)⁻¹ * ((if i=j then 1 else 0)-velocity v i*velocity v j):=by
  have hv:DiffAt ℝ velocity v:= contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0) v
  have hj:= (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
  have hp:= congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i)) hj.fderiv
  have h:spPartial (fun w=>velocity w j) v i =
      (fderiv ℝ velocity v (basis i)) j:=by
    convert hp using 1 <;> rfl
  rw [h,fderiv_vel_apply]
  simp [basis,dot,eq_comm]
lemma spPartial_mul {f g:Vec→ ℝ} {x:Vec}
    (hf:DiffAt ℝ f x) (hg:DiffAt ℝ g x) (i:Fin 3) :
    spPartial (fun y=>f y*g y) x i =
      f x*spPartial g x i+g x*spPartial f x i:=by
  change fderiv ℝ (f*g) x (basis i) = _
  rw [fderiv_mul hf hg]
  rfl
lemma spPartial_sub {f g:Vec→ ℝ} {x:Vec}
    (hf:DiffAt ℝ f x) (hg:DiffAt ℝ g x) (i:Fin 3) :
    spPartial (fun y=>f y-g y) x i =
      spPartial f x i-spPartial g x i:=by
  change fderiv ℝ (f-g) x (basis i) = _
  rw [fderiv_sub hf hg]
  rfl
lemma divg_mag_force (v B:Vec) :
    divergence (fun w=>cross (velocity w) B) v = 0:=by
  have hd (j:Fin 3):DiffAt ℝ (fun w:Vec=>velocity w j) v :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) j).differentiableAt.comp v
      (contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0) v)
  simp only [divergence,Fin.sum_univ_succ]
  change spPartial (fun w=>velocity w 1 * B 2 - velocity w 2 * B 1) v 0 +
    (spPartial (fun w=>velocity w 2 * B 0 - velocity w 0 * B 2) v 1 +
    (spPartial (fun w=>velocity w 0 * B 1 - velocity w 1 * B 0) v 2 + 0)) = 0
  simp only [spPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),
    spPartial_mul (hd _) (daConst _),spPartial_vel]
  simp [spPartial]
  ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma intg_diral_der_zero {g:Vec→ ℝ}
    (hg:CD ℝ 1 g) (hc:CptSupp g) (v:Vec) :
    (∫ x,fderiv ℝ g x v) = 0:=by
  have hid:Integrable (fun x=>fderiv ℝ g x v) :=
    ((hg.continuous_fderiv (by simp)).clm_apply cConst).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h:= integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:= (volume:Measure Vec)) (f:= fun _=>(1:ℝ)) (g:= g) (v:= v)
    (by simp)
    (by simpa using hid)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _=>daConst 1)
    (fun x _=>hg.differentiable (by simp) x)
  simpa using h
lemma intg_divg_zero {F:Vec→ Vec}
    (hF:CD ℝ 1 F) (hc:CptSupp F) :
    (∫ x,divergence F x) = 0:=by
  have hfi (i:Fin 3):CD ℝ 1 (fun x=>F x i) :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
  have hci (i:Fin 3):CptSupp (fun x=>F x i):=by
    exact hc.comp_left (g:= fun v:Vec=>v i) (by simp)
  have hi (i:Fin 3):Integrable (fun x=>spPartial (fun y=>F y i) x i) :=
    (((hfi i).continuous_fderiv (by simp)).clm_apply cConst).integrable_of_hasCompactSupport
      ((hci i).fderiv_apply ℝ (basis i))
  rw [show (fun x=>divergence F x) =
    (fun x=>∑ i:Fin 3,spPartial (fun y=>F y i) x i) from rfl,
    integral_finsetSum _ (fun i _=>hi i)]
  simp only [spPartial,intg_diral_der_zero (hfi _) (hci _),
    Finset.sum_const_zero]
lemma intg_mul_spPartial {F g:Vec→ ℝ}
    (hF:CD ℝ 1 F) (hg:CD ℝ 1 g) (hc:CptSupp g)
    (i:Fin 3) :
    (∫ v,F v * spPartial g v i) =
      -(∫ v,spPartial F v i * g v):=by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hF.continuous_fderiv (by simp)).clm_apply cConst).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply cConst)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  · exact (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _=>hF.differentiable (by simp) x
  · exact fun x _=>hg.differentiable (by simp) x
lemma contDiff_lorentz (E B:Vec) {k:ℕ∞ω} :
    CD ℝ k (fun v=>E+cross (velocity v) B):=by
  exact contDiff_const.add (contDiff_cross.comp (contDiff_vel.prodMk cdConst))
lemma divg_lorentz (v E B:Vec) :
    divergence (fun w=>E+cross (velocity w) B) v = 0:=by
  have hh (i:Fin 3):spPartial (fun w=>(E+cross (velocity w) B) i) v i =
      spPartial (fun w=>cross (velocity w) B i) v i:=by
    simp only [PiLp.add_apply,spPartial]
    rw [fderiv_const_add]
  simpa only [divergence,hh] using divg_mag_force v B
lemma hasFDerivAt_intg_unif_supp
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    HasFDerivAt (fun x=>∫ v:Vec,F (x,v))
      ((∫ v:Vec,fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ H Vec)) p:=by
  have h:= hasFDerivAt_convolution_right_with_param
    (μ:= (volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
    (g:= fun x v=>F (x,v)) hU hK (fun x v hx hv=>hzero x hx v hv)
    (locallyIntegrable_const (1:ℝ)) hF (p,0) hp
  have hi:HasFDerivAt (fun x:H=>(x,(0:Vec)))
      (ContinuousLinearMap.inl ℝ H Vec) p:=by
    convert (fdId p).prodMk (fdConst (0:Vec) p) using 1 <;> rfl
  have hc:= h.comp p hi
  have hls:(ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W) 1 =
      ContinuousLinearMap.id ℝ W:=by ext w; simp
  change HasFDerivAt (fun x=>convolution (fun _=>(1:ℝ)) (fun v=>F (x,v))
    (ContinuousLinearMap.lsmul ℝ ℝ) volume 0)
    ((convolution (fun _=>(1:ℝ)) (fun v=>fderiv ℝ F (p,v))
      (ContinuousLinearMap.precompR (H×Vec) (ContinuousLinearMap.lsmul ℝ ℝ)) volume 0).comp
      (ContinuousLinearMap.inl ℝ H Vec)) p at hc
  simp only [convolution_def,zero_sub,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.precompR_apply,ContinuousLinearMap.compL_apply,hls,
    ContinuousLinearMap.id_comp] at hc
  have hn (x:H):(∫ v:Vec,F (x,-v)) = ∫ v:Vec,F (x,v) :=
    integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
  have hn':(∫ v:Vec,fderiv ℝ F (p,-v)) = ∫ v:Vec,fderiv ℝ F (p,v) :=
    integral_neg_eq_self (fun v:Vec=>fderiv ℝ F (p,v)) volume
  simpa only [hn,hn'] using hc
lemma cptSupp_of_zero_off {W:Type*} [Zero W]
    {K:Set Vec} {g:Vec→ W} (hK:IsCompact K)
    (hz:∀ v ∉ K,g v = 0):CptSupp g:=by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro v hv
  by_contra hn
  exact hv (hz v hn)
lemma cptSupp_param_fderiv
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    CptSupp (fun v:Vec=>fderiv ℝ F (p,v)):=by
  apply cptSupp_of_zero_off hK
  intro v hv
  have hn:U ×ˢ Kᶜ∈𝓝 (p,v) :=
    (hU.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hp,hv⟩
  have hz:F =ᶠ[𝓝 (p,v)] (fun _=>0):=by
    filter_upwards [hn] with y hy
    exact hzero y.1 hy.1 y.2 hy.2
  simpa only [fderiv_const_apply] using hz.fderiv_eq (𝕜:= ℝ)
lemma integ_param_fderiv
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    Integrable (fun v:Vec=>fderiv ℝ F (p,v)):=by
  have hc:Cont (fun v:Vec=>fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk cId) (fun _=>⟨hp,mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport (cptSupp_param_fderiv hU hK hp hzero)
lemma fderiv_intg_unif_supp_apply
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) (b:H) :
    fderiv ℝ (fun x=>∫ v:Vec,F (x,v)) p b =
      ∫ v:Vec,fderiv ℝ F (p,v) (b,0):=by
  rw [(hasFDerivAt_intg_unif_supp hU hK hp hF hzero).fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using
    (ContinuousLinearMap.integral_apply (integ_param_fderiv hU hK hp hF hzero) (b,0))
lemma fderiv_wt_param {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H×Vec→ ℝ} {w:Vec→ ℝ} {p:H} {v:Vec}
    (hF:DiffAt ℝ F (p,v)) (hw:DiffAt ℝ w v) (b:H) :
    fderiv ℝ (fun z:H×Vec=>w z.2 * F z) (p,v) (b,0) =
      w v * fderiv ℝ F (p,v) (b,0):=by
  have hdw:= hw.hasFDerivAt.comp (p,v) (hasFDerivAt_snd (𝕜:= ℝ) (p:= (p,v)))
  have he:= congrArg (fun L:(H×Vec) →L[ℝ] ℝ=>L (b,0)) (hdw.mul hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun z:H×Vec=>w z.2 * F z) (p,v) (b,0) =
    w v * fderiv ℝ F (p,v) (b,0) + F (p,v) * fderiv ℝ w v 0 at he
  simpa only [map_zero,mul_zero,add_zero] using he
lemma fderiv_wt_intg_unif_supp_apply
    {H:Type*} [NormGroup H] [NSpace ℝ H]
    {U:Set H} {K:Set Vec} {F:H×Vec→ ℝ} {p:H} {w:Vec→ ℝ}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ)) (hw:CD ℝ 1 w)
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) (b:H) :
    fderiv ℝ (fun x=>∫ v:Vec,w v * F (x,v)) p b =
      ∫ v:Vec,w v * fderiv ℝ F (p,v) (b,0):=by
  have hG:CDOn ℝ 1 (fun z:H×Vec=>w z.2 * F z) (U ×ˢ univ) :=
    (hw.comp cdSnd).contDiffOn.mul hF
  rw [fderiv_intg_unif_supp_apply hU hK hp hG
    (fun x hx v hv=>by simp only [hzero x hx v hv,mul_zero])]
  apply integral_congr_ae
  filter_upwards [] with v
  exact fderiv_wt_param
    (((hF (p,v) ⟨hp,mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by simp))
    (hw.differentiable (by simp) v) b
lemma integ_param_fderiv_apply_weight
    {H:Type*} [NormGroup H] [NSpace ℝ H]
    {U:Set H} {K:Set Vec} {F:H×Vec→ ℝ} {p:H} {w:Vec→ ℝ}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ)) (hw:Cont w)
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) (b:H×Vec) :
    Integrable (fun v=>w v * fderiv ℝ F (p,v) b):=by
  have hc:Cont (fun v:Vec=>fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk cId) (fun _=>⟨hp,mem_univ _⟩)
  apply (hw.mul (hc.clm_apply cConst)).integrable_of_hasCompactSupport
  apply (cptSupp_param_fderiv hU hK hp hzero).comp_left
    (g:= fun L:(H×Vec) →L[ℝ] ℝ=>L b) (by simp) |>.mul_left
def partBySpacetime (f:Particle):(ℝ×Vec)×Vec→ ℝ :=
  fun z=>f (z.1.1,z.1.2,z.2)
lemma contDiff_reassociate {k:ℕ∞ω} :
    CD ℝ k (fun z:(ℝ×Vec)×Vec=>(z.1.1,z.1.2,z.2)) :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk cdSnd)
lemma part_spacetime_local_data {s:Solution} {t:ℝ} (x:Vec)
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hc:CptOnFinHors s) (ht:0 < t) :
    ∃ (U:Set (ℝ×Vec)) (K:Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x)∈U ∧
      CDOn ℝ 1 (partBySpacetime s.f) (U ×ˢ univ) ∧
      ∀ p∈U,∀ v ∉ K,partBySpacetime s.f (p,v) = 0:=by
  obtain ⟨K₀,hK₀,hzero⟩:= hc (t+1) (by linarith)
  let U:Set (ℝ×Vec):= {p | p.1∈Ioo 0 (t+1)}
  refine ⟨U,Prod.snd '' K₀,isOpen_Ioo.preimage cFst,
    hK₀.image cSnd,⟨ht,by linarith⟩,?_,?_⟩
  · exact hf.comp contDiff_reassociate.contDiffOn (fun z hz=>le_of_lt hz.1.1)
  · intro p hp v hv
    change s.f (p.1,p.2,v) = 0
    by_contra hn
    have hh:(p.2,v)∈tsupport (fun z=>s.f (p.1,z)):= subset_tsupport _ hn
    have hm:= hzero p.1 ⟨le_of_lt hp.1,le_of_lt hp.2⟩ hh
    exact hv ⟨(p.2,v),hm,rfl⟩
lemma fderiv_partBySpacetime {f:Particle} {t:ℝ} {x v u K:Vec}
    (hf:DiffAt ℝ f (t,x,v)) :
    fderiv ℝ (partBySpacetime f) ((t,x),v) ((1,u),K) =
      fderiv ℝ f (t,x,v) (1,u,K):=by
  let A:((ℝ×Vec)×Vec) →L[ℝ] (ℝ×Phase) :=
    ((ContinuousLinearMap.fst ℝ ℝ Vec).comp
      (ContinuousLinearMap.fst ℝ (ℝ×Vec) Vec)).prod
      (((ContinuousLinearMap.snd ℝ ℝ Vec).comp
        (ContinuousLinearMap.fst ℝ (ℝ×Vec) Vec)).prod
          (ContinuousLinearMap.snd ℝ (ℝ×Vec) Vec))
  have hA:HasFDerivAt (fun z:(ℝ×Vec)×Vec=>(z.1.1,z.1.2,z.2)) A
      ((t,x),v) :=
    hasFDerivAt_fst.fst.prodMk (hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd)
  have he:= congrArg (fun L:((ℝ×Vec)×Vec) →L[ℝ] ℝ=>L ((1,u),K))
    (hf.hasFDerivAt.comp ((t,x),v) hA).fderiv
  exact he
lemma contDiffOn_intg_unif_supp
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {n:ℕ∞} {U:Set H} {K:Set Vec} {F:H×Vec→ W}
    (hU:IsOpen U) (hK:IsCompact K)
    (hF:CDOn ℝ n F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    CDOn ℝ n (fun x=>∫ v:Vec,F (x,v)) U:=by
  have h:= contDiffOn_convolution_right_with_param_comp
    (μ:= (volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
    (v:= fun _:H=>(0:Vec)) contDiffOn_const (g:= fun x v=>F (x,v))
    hU hK (fun x v hx hv=>hzero x hx v hv) (locallyIntegrable_const (1:ℝ)) hF
  have hn (x:H):convolution (fun _:Vec=>(1:ℝ)) (fun v=>F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v:Vec,F (x,v):=by
    simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
    exact integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
  simpa only [hn] using h
lemma intg_vec_apply {g:Vec→ Vec} (hg:Integrable g) (i:Fin 3) :
    (∫ v:Vec,g v) i = ∫ v:Vec,g v i:=by
  exact ((PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hg).symm
def partEnergy (s:Solution) (p:ℝ×Vec):ℝ :=
  ∫ v:Vec,q v * s.f (p.1,p.2,v)
def partFlux (s:Solution) (p:ℝ×Vec):Vec :=
  ∫ v:Vec,s.f (p.1,p.2,v)•v
def totalEnergy (s:Solution) (p:ℝ×Vec):ℝ :=
  (‖s.E p‖^2 + ‖s.B p‖^2)/2 + partEnergy s p
def totalFlux (s:Solution) (p:ℝ×Vec):Vec :=
  cross (s.E p) (s.B p) + partFlux s p
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma deriv_time_slice {W:Type*} [NormGroup W] [NSpace ℝ W]
    {G:ℝ×Vec→ W} {t:ℝ} {x:Vec} (hG:DiffAt ℝ G (t,x)) :
    deriv (fun r=>G (r,x)) t = fderiv ℝ G (t,x) (1,0) :=
  (hG.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (dConst t x))).deriv
lemma spPartial_time_slice {G:ℝ×Vec→ ℝ} {t:ℝ} {x:Vec}
    (hG:DiffAt ℝ G (t,x)) (i:Fin 3) :
    spPartial (fun y=>G (t,y)) x i = fderiv ℝ G (t,x) (0,basis i):=by
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i))
    (hG.hasFDerivAt.comp x ((fdConst t x).prodMk (fdId x))).fderiv
lemma field_diffAt_pos {F:Field}
    (hF:CDOn ℝ 1 F fieldHalfSpace) {t:ℝ} (ht:0 < t) (x:Vec) :
    DiffAt ℝ F (t,x):=by
  apply (hF.contDiffAt _).differentiableAt (by simp)
  apply Filter.mem_of_superset
    ((isOpen_lt cConst cFst).mem_nhds ht)
  intro z hz
  change 0≤ z.1
  exact le_of_lt hz
lemma contOn_intg_unif_supp
    {H W:Type*} [TopologicalSpace H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W}
    (hK:IsCompact K) (hF:ContOn F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    ContOn (fun x=>∫ v:Vec,F (x,v)) U:=by
  have h:= continuousOn_convolution_right_with_param_comp
    (μ:= (volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
    (v:= fun _:H=>(0:Vec)) continuousOn_const (g:= fun x v=>F (x,v))
    hK (fun x v hx hv=>hzero x hx v hv) (locallyIntegrable_const (1:ℝ)) hF
  have hn (x:H):convolution (fun _:Vec=>(1:ℝ)) (fun v=>F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v:Vec,F (x,v):=by
    simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
    exact integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
  simpa only [hn] using h
lemma intg_mul_divg {F:Vec→ Vec} {g:Vec→ ℝ}
    (hF:CD ℝ 1 F) (hg:CD ℝ 1 g) (hc:CptSupp g) :
    (∫ x,g x * divergence F x) = -(∫ x,fderiv ℝ g x (F x)):=by
  have hFi (i:Fin 3):CD ℝ 1 (fun x=>F x i) :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
  have hI (i:Fin 3):Integrable (fun x=>g x * spPartial (fun y=>F y i) x i) :=
    (hg.continuous.mul (((hFi i).continuous_fderiv (by simp)).clm_apply cConst)).integrable_of_hasCompactSupport hc.mul_right
  have hJ (i:Fin 3):Integrable (fun x=>F x i * spPartial g x i) :=
    ((hFi i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply cConst)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basis i)).mul_left
  simp only [divergence,Finset.mul_sum]
  conv_rhs=>enter [1,2,x]; rw [clm_sum_basis]
  change (∫ x,∑ i:Fin 3,g x * spPartial (fun y=>F y i) x i) =
    -(∫ x,∑ i:Fin 3,F x i * spPartial g x i)
  rw [integral_finsetSum _ (fun i _=>hI i),integral_finsetSum _ (fun i _=>hJ i)]
  simp_rw [mul_comm (g _) (spPartial _ _ _)]
  have he (i:Fin 3):(∫ x,spPartial (fun y=>F y i) x i * g x) =
      -(∫ x,F x i * spPartial g x i):=by
    have hh:= intg_mul_spPartial (hFi i) hg hc i
    linarith
  simp only [he,Finset.sum_neg_distrib]
end RVM
end
namespace RVM
lemma cont_divg {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    Cont (divergence F):=by
  unfold divergence spPartial
  apply continuous_finsetSum
  intro i _
  have hi:CD ℝ 1 (fun x=>F x i) :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
  exact (hi.continuous_fderiv (by simp)).clm_apply cConst
def RegPart (f:Particle):Prop :=
  CDOn ℝ 1 f partHalfSpace ∧
    CptOnFinHors ⟨f,0,0⟩
lemma RegPart.local_data {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0 < t) (x:Vec) :
    ∃ (U:Set (ℝ×Vec)) (K:Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x)∈U ∧
      CDOn ℝ 1 (partBySpacetime f) (U ×ˢ univ) ∧
      ∀ p∈U,∀ v ∉ K,partBySpacetime f (p,v) = 0 :=
  part_spacetime_local_data (s:= ⟨f,0,0⟩) x hf.1 hf.2 ht
lemma RegPart.slice {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0≤ t) (x:Vec) :
    CD ℝ 1 (fun v:Vec=>f (t,x,v)) ∧ CptSupp (fun v:Vec=>f (t,x,v)):=by
  constructor
  · apply contDiffOn_univ.mp
    exact hf.1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun _ _=>ht)
  · obtain ⟨K,hK,hz⟩:= hf.2 t ht
    apply cptSupp_of_zero_off (hK.image cSnd)
    intro v hv
    by_contra hn
    exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hn),rfl⟩
def partMom {W:Type*} [NormGroup W] [NSpace ℝ W]
    (f:Particle) (w:Vec→ W) (p:ℝ×Vec):W :=
  ∫ v:Vec,f (p.1,p.2,v)•w v
lemma RegPart.mom_integ {W:Type*} [NormGroup W] [NSpace ℝ W]
    {f:Particle} (hf:RegPart f) {w:Vec→ W} (hw:Cont w)
    {t:ℝ} (ht:0≤ t) (x:Vec) :
    Integrable (fun v:Vec=>f (t,x,v)•w v):=by
  obtain ⟨hs,hc⟩:= hf.slice ht x
  exact (hs.continuous.smul hw).integrable_of_hasCompactSupport hc.smul_right
lemma RegPart.mom_cont_slab {W:Type*}
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {f:Particle} (hf:RegPart f) {w:Vec→ W} (hw:Cont w)
    {T:ℝ} (hT:0≤ T) :
    ContOn (partMom f w) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  obtain ⟨K,hK,hzero⟩:= hf.2 T hT
  change ContOn (fun p:ℝ×Vec=>∫ v:Vec,f (p.1,p.2,v)•w v) _
  apply contOn_intg_unif_supp
    (F:= fun z:(ℝ×Vec)×Vec=>f (z.1.1,z.1.2,z.2)•w z.2) (hK.image cSnd)
  · apply ContinuousOn.smul ?_ (hw.comp cSnd).continuousOn
    exact hf.1.continuousOn.comp (contDiff_reassociate (k:= 1)).continuous.continuousOn
      (fun z hz=>hz.1.1.1)
  · intro p hp v hv
    have hz:f (p.1,p.2,v) = 0:=by
      by_contra hn
      exact hv ⟨(p.2,v),hzero p.1 hp.1 (subset_tsupport _ hn),rfl⟩
    simp only [hz,zero_smul]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
abbrev Sphere:= sphere (0:Vec) 1
abbrev surfμ:Measure Sphere:= (volume:Measure Vec).toSphere
lemma intg_radial_measure {W:Type*} [NormGroup W] [NSpace ℝ W]
    (f:ℝ→ W) :
    (∫ r:Ioi (0:ℝ),f r ∂Measure.volumeIoiPow 2) = ∫ r in Ioi (0:ℝ),r^2•f r:=by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r=>Real.toNNReal (r^2)•f r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change (r^2).toNNReal•f r = r^2•f r
    rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal
lemma integ_polar {W:Type*} [NormGroup W] [NSpace ℝ W]
    {f:Vec→ W} (hf:Integrable f) :
    Integrable (fun p:Sphere×Ioi (0:ℝ)=>f (p.2.1•p.1.1))
      (surfμ.prod (Measure.volumeIoiPow 2)):=by
  have h:= (volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)
    (g:= fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
  simp only [Function.comp_def,Homeomorph.symm_apply_apply] at h
  have hi:Integrable (fun z:({0}ᶜ:Set Vec)=>f z.1) (volume.comap Subtype.val):=by
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have:= h.mp hi
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,finrank_euclideanSpace_fin,
    Nat.reduceSub] using this
lemma intg_polar {W:Type*} [NormGroup W] [NSpace ℝ W]
    {f:Vec→ W} (hf:Integrable f) :
    (∫ y:Vec,f y) = ∫ n:Sphere,∫ r in Ioi (0:ℝ),r^2•f (r•n.1) ∂volume ∂surfμ:=by
  calc
    _ = ∫ z:({0}ᶜ:Set Vec),f z.1 ∂volume.comap Subtype.val:=by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ p:Sphere×Ioi (0:ℝ),f (p.2.1•p.1.1)
        ∂surfμ.prod (Measure.volumeIoiPow 2):=by
      have h:= (volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)
        (fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫ n:Sphere,∫ r:Ioi (0:ℝ),f (r.1•n.1) ∂Measure.volumeIoiPow 2
        ∂surfμ:= integral_prod _ (integ_polar hf)
    _ = _:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun n=>intg_radial_measure (fun r=>f (r•n.1)))
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def coneArgument (T ε:ℝ) (x₀:Vec) (p:ℝ×Vec):ℝ :=
  ((T-p.1)^2 - ‖p.2-x₀‖^2)/ε
def coneCutoff (T ε:ℝ) (x₀:Vec) (p:ℝ×Vec):ℝ :=
  Real.smoothTransition (coneArgument T ε x₀ p)
lemma deriv_transition_nonneg (u:ℝ):0≤ deriv Real.smoothTransition u :=
  Real.smoothTransition.monotone.deriv_nonneg
lemma deriv_transition_zero_neg {u:ℝ} (hu:u < 0) :
    deriv Real.smoothTransition u = 0:=by
  have he:Real.smoothTransition =ᶠ[𝓝 u] fun _=>(0:ℝ):=by
    filter_upwards [gt_mem_nhds hu] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le
  rw [he.deriv_eq,deriv_const]
lemma coneArgument_neg_outside {T ε t:ℝ} (hε:0 < ε) (ht:t∈Icc 0 T)
    {x x₀:Vec} (hx:x ∉ closedBall x₀ T):coneArgument T ε x₀ (t,x) < 0:=by
  have hr:T < ‖x-x₀‖:=by simpa [mem_closedBall,dist_eq_norm] using hx
  dsimp [coneArgument]
  apply div_neg_of_neg_of_pos _ hε
  have hR:0≤ T-t:= sub_nonneg.mpr ht.2
  have he:T-t < ‖x-x₀‖:= lt_of_le_of_lt (sub_le_self _ ht.1) hr
  nlinarith [sq_lt_sq₀ hR (norm0 (x-x₀)) |>.mpr he]
lemma coneCutoff_zero_outside {T ε t:ℝ} (hε:0 < ε) (ht:t∈Icc 0 T)
    {x x₀:Vec} (hx:x ∉ closedBall x₀ T):coneCutoff T ε x₀ (t,x) = 0 :=
  Real.smoothTransition.zero_of_nonpos (coneArgument_neg_outside hε ht hx).le
def coneShellFlux (s:Solution) (T ε:ℝ) (x₀:Vec) (p:ℝ×Vec):ℝ :=
  (2/ε)*deriv Real.smoothTransition (coneArgument T ε x₀ p) *
    ((T-p.1)*totalEnergy s p + ⟪p.2-x₀,totalFlux s p⟫)
lemma deriv_transition_zero_gt_one {u:ℝ} (hu:1 < u) :
    deriv Real.smoothTransition u = 0:=by
  have he:Real.smoothTransition =ᶠ[𝓝 u] fun _=>(1:ℝ):=by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact Real.smoothTransition.one_of_one_le hv.le
  rw [he.deriv_eq,deriv_const]
def radialConeWeight (R ε r:ℝ):ℝ :=
  (2*r/ε)*deriv Real.smoothTransition ((R^2-r^2)/ε)
lemma cont_radialConeWeight (R ε:ℝ):Cont (radialConeWeight R ε):=by
  have hθ:= (Real.smoothTransition.contDiff (n:= 2)).continuous_deriv (by simp)
  exact ((continuous_const.mul cId).div_const ε).mul
    (hθ.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε))
lemma radialConeWeight_nonneg {ε r:ℝ} (hε:0 < ε) (hr:0≤ r) (R:ℝ) :
    0≤ radialConeWeight R ε r :=
  mul0 (by positivity) (deriv_transition_nonneg _)
lemma deriv_radial_cone (R ε r:ℝ) :
    HasDerivAt (fun z=>Real.smoothTransition ((R^2-z^2)/ε))
      (-radialConeWeight R ε r) r:=by
  have hθ:= (Real.smoothTransition.contDiff (n:= 1)).differentiable (by simp)
  have hh:= (hθ _).hasDerivAt.comp r
    (((dConst r (R^2)).sub ((hasDerivAt_id r).pow 2)).div_const ε)
  convert! hh using 1
  simp only [radialConeWeight,Pi.sub_apply,id_eq,Pi.pow_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub]
  ring
lemma radialConeWeight_mass {R:ℝ} (hR:0≤ R) (ε:ℝ) :
    (∫ r in 0..R,radialConeWeight R ε r) = Real.smoothTransition (R^2/ε):=by
  have hf:= intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε)).continuousOn
    (fun r _=>deriv_radial_cone R ε r)
    ((cont_radialConeWeight R ε).neg.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_neg] at hf
  simp only [Function.comp_def,Pi.sub_apply,Pi.pow_apply,id_eq,sub_self,zero_div,Real.smoothTransition.zero,zero_sub,zero_pow (by norm_num:2≠0),subZero] at hf
  linarith
lemma radialConeWeight_local {R ε δ r:ℝ} (hR:0 < R) (hε:0 < ε)
    (hεδ:ε < R*δ) (hr:r∈Icc 0 R) (hfar:δ≤ R-r) :
    radialConeWeight R ε r = 0:=by
  have ha:1 < (R^2-r^2)/ε:=by
    apply (lt_div_iff₀ hε).mpr
    have hh:ε < R*(R-r):= hεδ.trans_le (mulLeft hfar hR.le)
    nlinarith [mul0 hr.1 (sub_nonneg.mpr hr.2)]
  simp [radialConeWeight,deriv_transition_zero_gt_one ha]
lemma radialConeWeight_tendsto {R:ℝ} (hR:0 < R) {F:ℝ→ ℝ}
    (hF:ContOn F (Icc 0 R)) :
    Filter.Tendsto (fun ε=>∫ r in 0..R,radialConeWeight R ε r * F r)
      (𝓝[>] (0:ℝ)) (𝓝 (F R)):=by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ,hδ,hclose⟩:= (Metric.continuousWithinAt_iff.mp (hF R ⟨hR.le,le_rfl⟩))
    (η/2) (by positivity)
  have hev:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),0 < ε ∧ ε < min (R^2) (R*δ):=by
    apply Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity:0 < min (R^2) (R*δ)))
    intro ε hε
    exact hε
  filter_upwards [hev] with ε hε
  have hw:ContOn (radialConeWeight R ε) (Icc 0 R):= (cont_radialConeWeight R ε).continuousOn
  have hwI:= (cont_radialConeWeight R ε).intervalIntegrable (μ:= volume) 0 R
  have hFI:IntervalIntegrable (fun r=>radialConeWeight R ε r * F r) volume 0 R :=
    (hw.mul hF).intervalIntegrable_of_Icc (μ:= volume) hR.le
  have hm:(∫ r in 0..R,radialConeWeight R ε r) = 1:=by
    rw [radialConeWeight_mass hR.le]
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using (lt_of_lt_of_le hε.2 (min_le_left _ _)).le)
  have heq:(∫ r in 0..R,radialConeWeight R ε r * F r) - F R =
      ∫ r in 0..R,radialConeWeight R ε r * (F r-F R):=by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hFI (hwI.mul_const _),intervalIntegral.integral_mul_const,hm,one_mul]
  have hb:‖∫ r in 0..R,radialConeWeight R ε r * (F r-F R)‖≤ η/2:=by
    have hh:= intervalIntegral.norm_integral_le_of_norm_le hR.le
      (g:= fun r=>radialConeWeight R ε r * (η/2)) (μ:= volume)
      (ae_of_all _ (fun r hr=>show ‖radialConeWeight R ε r * (F r-F R)‖ ≤
          radialConeWeight R ε r * (η/2) from by
        have hr':r∈Icc 0 R:= ⟨hr.1.le,hr.2⟩
        have hp:= radialConeWeight_nonneg hε.1 hr'.1 R
        by_cases hd:δ≤ R-r
        · rw [radialConeWeight_local hR hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _)) hr' hd]
          simp
        · have hd':dist r R < δ:=by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2)]
            linarith
          have hc:= hclose hr' hd'
          rw [Real.dist_eq] at hc
          simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hp]
          exact mulLeft hc.le hp)) (hwI.mul_const _)
    simpa only [intervalIntegral.integral_mul_const,hm,one_mul] using hh
  rw [dist_eq_norm,heq]
  exact hb.trans_lt (by linarith)
lemma sph_norm (n:Sphere):‖n.1‖ = 1:=by
  simpa only [mem_sphere,dist_zero_right] using n.2
lemma radialConeWeight_zero_above {R ε r:ℝ} (hR:0≤ R) (hε:0 < ε) (hr:R < r) :
    radialConeWeight R ε r = 0:=by
  have ha:(R^2-r^2)/ε < 0:=by
    apply div_neg_of_neg_of_pos _ hε
    nlinarith [sq_lt_sq₀ hR (hR.trans hr.le) |>.mpr hr]
  simp [radialConeWeight,deriv_transition_zero_neg ha]
lemma radialConeWeight_intg_Ioi {R ε:ℝ} (hR:0≤ R) (hε:0 < ε)
    (F:ℝ→ ℝ) :
    (∫ r in Ioi 0,radialConeWeight R ε r * F r) =
      ∫ r in 0..R,radialConeWeight R ε r * F r:=by
  rw [intervalIntegral.integral_of_le hR]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro r hr
  have hrr:R < r:=by
    by_contra hn
    exact hr.2 ⟨hr.1,not_lt.mp hn⟩
  rw [radialConeWeight_zero_above hR hε hrr,zero_mul]
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma cont_dot:Cont (fun p:Vec×Vec=>dot p.1 p.2):=by
  simp only [dot_eq_inner]
  exact continuous_fst.inner cSnd
def ballCutoff (R ε:ℝ) (x:Vec):ℝ :=
  Real.smoothTransition ((R^2-‖x‖^2)/ε)
lemma contDiff_ballCutoff (R ε:ℝ) {k:ℕ∞} :
    CD ℝ k (ballCutoff R ε):=by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const ε)
lemma ballCutoff_fderiv (R ε:ℝ) (x h:Vec) :
    fderiv ℝ (ballCutoff R ε) x h =
      -(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x h:=by
  have hθ:= (Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)
  have hi:= ((fdConst (R^2) x).sub ((fdId x).norm_sq)).const_smul ε⁻¹
  have harg:(fun y:Vec=>ε⁻¹•(R^2-‖y‖^2)) =
      (fun y:Vec=>(R^2-‖y‖^2)/ε):=by
    ext y
    simp [smulMul,div_eq_mul_inv,mul_comm]
  change HasFDerivAt (fun y:Vec=>ε⁻¹•(R^2-‖y‖^2)) _ x at hi
  rw [harg] at hi
  have hh:= (hθ _).hasDerivAt.comp_hasFDerivAt x hi
  change HasFDerivAt (ballCutoff R ε) _ x at hh
  rw [hh.fderiv]
  simp [smulMul,div_eq_mul_inv,← dot_eq_inner]
  ring
lemma ballCutoff_zero {R ε:ℝ} (hR:0≤R) (hε:0<ε) {x:Vec}
    (hx:x ∉ closedBall (0:Vec) R):ballCutoff R ε x=0:=by
  have hh:= coneCutoff_zero_outside hε (show (0:ℝ)∈Icc 0 R from ⟨le_rfl,hR⟩) hx
  simpa only [coneCutoff,coneArgument,ballCutoff,subZero] using hh
lemma ballCutoff_cpt {R ε:ℝ} (hR:0≤R) (hε:0<ε) :
    CptSupp (ballCutoff R ε) :=
  cptSupp_of_zero_off (isCompact_closedBall (0:Vec) R) (fun _ hx=>ballCutoff_zero hR hε hx)
lemma ballCutoff_tendsto {R:ℝ} {x:Vec} (hR:0<R) :
    Tendsto (fun ε=>ballCutoff R ε x) (𝓝[>] (0:ℝ))
      (𝓝 ((ball (0:Vec) R).indicator (fun _=>(1:ℝ)) x)):=by
  by_cases hxr:‖x‖<R
  · rw [indicator_of_mem (by simpa only [mem_ball_zero_iff] using hxr)]
    have hsq:0<R^2-‖x‖^2:=by nlinarith [norm0 x]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hsq] with ε hε
    symm
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using hε.2.le)
  · have hrx:R≤‖x‖:= le_of_not_gt hxr
    rw [indicator_of_notMem (by simpa only [mem_ball_zero_iff] using hxr)]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    symm
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hε.le
    nlinarith [norm0 x]
lemma ballCutoff_intg_tendsto {R:ℝ} (hR:0<R) {F:Vec→ ℝ}
    (hF:Cont F) :
    Tendsto (fun ε=>∫ x,ballCutoff R ε x * F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R,F x)):=by
  have hh:Tendsto (fun ε=>∫ x,ballCutoff R ε x * F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,(ball (0:Vec) R).indicator F x)):=by
    apply tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0:Vec) R).indicator (fun x=>‖F x‖))
    · exact Eventually.of_forall (fun ε=>((contDiff_ballCutoff R ε (k:=1)).continuous.mul hF).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [] with x
      by_cases hx:x∈closedBall (0:Vec) R
      · rw [indicator_of_mem hx,norm_mul,ballCutoff,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm0 _) (Real.smoothTransition.le_one _)
      · rw [indicator_of_notMem hx,ballCutoff_zero hR.le hε hx,zero_mul,norm_zero]
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (hF.norm.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R))
    · filter_upwards [] with x
      have ht:= (ballCutoff_tendsto (x:=x) hR).mul_const (F x)
      convert ht using 1
      by_cases hx:x∈ball (0:Vec) R <;> simp [hx]
  simpa only [integral_indicator measurableSet_ball] using hh
lemma ballCutoff_divg {R ε:ℝ} (hR:0≤R) (hε:0<ε)
    {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    (∫ x,ballCutoff R ε x * divergence F x) =
      ∫ x,(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x):=by
  rw [intg_mul_divg hF (contDiff_ballCutoff R ε) (ballCutoff_cpt hR hε),← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ballCutoff_fderiv]
  ring
lemma ballShell_polar {R ε:ℝ} (hR:0≤R) (hε:0<ε)
    {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    (∫ x:Vec,(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)) =
      ∫ r in 0..R,radialConeWeight R ε r *
        (∫ n:Sphere,r^2*dot n.1 (F (r•n.1)) ∂surfμ):=by
  let G:Vec→ ℝ:= fun x=>(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)
  have hG:Cont G:=by
    exact (continuous_const.mul (((Real.smoothTransition.contDiff (n:=2)).continuous_deriv
      (by simp)).comp ((continuous_const.sub (continuous_id.norm.pow 2)).div_const ε))).mul
      (cont_dot.comp (continuous_id.prodMk hF.continuous))
  have hK:CptSupp G:=by
    apply cptSupp_of_zero_off (isCompact_closedBall (0:Vec) R)
    intro x hx
    have hr:R<‖x‖:=by simpa only [mem_closedBall_zero_iff,not_le] using hx
    have harg:(R^2-‖x‖^2)/ε<0:=by
      apply div_neg_of_neg_of_pos _ hε
      nlinarith [norm0 x]
    simp [G,deriv_transition_zero_neg harg]
  have he (r:ℝ) (n:Sphere):r^2•G (r•n.1) =
      radialConeWeight R ε r * (r^2*dot n.1 (F (r•n.1))):=by
    have hn:‖r•n.1‖^2=r^2:=by simp [normSmul,Real.norm_eq_abs,sq_abs]
    simp only [G,hn,radialConeWeight,dot_smul_left,smulMul]
    ring
  change (∫ x:Vec,G x) = _
  rw [intg_polar (hG.integrable_of_hasCompactSupport hK)]
  simp_rw [he,radialConeWeight_intg_Ioi hR hε]
  have hc:Cont (fun p:ℝ×Sphere=>radialConeWeight R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1•p.2.1)))) :=
    ((cont_radialConeWeight R ε).comp cFst).mul
      ((continuous_fst.pow 2).mul (cont_dot.comp
        ((continuous_subtype_val.comp cSnd).prodMk
          (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp cSnd))))))
  have hi:Integrable (fun p:ℝ×Sphere=>radialConeWeight R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1•p.2.1))))
      ((volume.restrict (uIoc 0 R)).prod surfμ):=by
    let:IsFiniteMeasure surfμ:= inferInstance
    let:IsFiniteMeasureOnCompacts ((volume:Measure ℝ).prod surfμ) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ:= (volume:Measure ℝ).prod surfμ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi]
  apply intervalIntegral.integral_congr
  intro r _
  exact integral_const_mul _ _
lemma divg_ball {R:ℝ} (hR:0<R) {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    (∫ x in ball (0:Vec) R,divergence F x) =
      ∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ:=by
  have hc:Cont (fun p:ℝ×Sphere=>p.1^2*dot p.2.1 (F (p.1•p.2.1))) :=
    (continuous_fst.pow 2).mul (cont_dot.comp
      ((continuous_subtype_val.comp cSnd).prodMk
        (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp cSnd)))))
  have hh:Cont (fun r=>∫ n:Sphere,r^2*dot n.1 (F (r•n.1)) ∂surfμ):=by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
    intro r n _ hn
    exact (hn (mem_univ n)).elim
  have hleft:= ballCutoff_intg_tendsto hR (cont_divg hF)
  have hright:= radialConeWeight_tendsto hR hh.continuousOn
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [ballCutoff_divg hR.le hε hF,ballShell_polar hR.le hε hF]
end RVM
end
namespace RVM
lemma hasFDerivAt_intg_sph
    {H W:Type*} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {F:H×Vec→ W} (hF:CD ℝ 1 F) (p:H) :
    HasFDerivAt (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ)
      (∫ n:Sphere,(fderiv ℝ F (p,n.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
        ∂surfμ) p:=by
  let D:H×Sphere→ H →L[ℝ] W:= fun z=>
    (fderiv ℝ F (z.1,z.2.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
  have hD:Cont D:=by
    exact ((hF.continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp cSnd))).clm_comp cConst
  obtain ⟨C,hC⟩:= ((isCompact_closedBall p 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall p 1) (bound:=fun _=>C) (F':=fun x n=>D (x,n))
    (closedBall_mem_nhds p (by norm_num))
  · exact Eventually.of_forall (fun x=>(hF.continuous.comp
      (continuous_const.prodMk cVal)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk cVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk cId)).aestronglyMeasurable
  · exact ae_of_all _ (fun n x hx=>hC _ ⟨(x,n),⟨hx,mem_univ n⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun n x _=>(hF.differentiable (by simp) (x,n.1)).hasFDerivAt.comp x
      (by convert (fdId x).prodMk (fdConst n.1 x) using 1 <;> rfl))
lemma cont_intg_sph
    {H W:Type*} [TopologicalSpace H] [NormGroup W] [NSpace ℝ W]
    {F:H×Vec→ W} (hF:Cont F) :
    Cont (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ):=by
  have hc:Cont (fun p:H×Sphere=>F (p.1,p.2.1)) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp cSnd))
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
  intro x n _ hn
  exact (hn (mem_univ n)).elim
lemma contDiff_intg_sph_nat
    {H:Type} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
    (k:ℕ):∀ {W:Type*} [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {F:H×Vec→ W},CD ℝ k F →
      CD ℝ k (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ):=by
  induction k with
  | zero=>
    intro W _ _ _ F hF
    exact contDiff_zero.mpr (cont_intg_sph hF.continuous)
  | succ k ih=>
    intro W _ _ _ F hF
    have hF1:CD ℝ 1 F:= hF.of_le (by exact_mod_cast Nat.succ_pos k)
    let D:H×Vec→ H →L[ℝ] W:= fun z=>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H Vec)
    have hD:CD ℝ k D :=
      ((contDiff_succ_iff_fderiv.mp hF).2.2).clm_comp cdConst
    have he:fderiv ℝ (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ) =
        (fun x=>∫ n:Sphere,D (x,n.1) ∂surfμ):=by
      funext x
      exact (hasFDerivAt_intg_sph hF1 x).fderiv
    rw [show (↑(k+1):ℕ∞ω) = ↑k+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hasFDerivAt_intg_sph hF1 x).differentiableAt,?_,?_⟩
    · simp
    · rw [he]
      exact ih hD
lemma contDiff_intg_sph
    {H:Type} {W:Type*} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {F:H×Vec→ W} (hF:CD ℝ ∞ F) :
    CD ℝ ∞ (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ):=by
  rw [contDiff_infty]
  intro k
  exact contDiff_intg_sph_nat k (contDiff_infty.mp hF k)
def sphereSum (g:Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  ∫ n:Sphere,g (p.2+p.1•n.1) ∂surfμ
lemma contDiff_sphSum {g:Vec→ ℝ} (hg:CD ℝ ∞ g) :
    CD ℝ ∞ (sphereSum g):=by
  apply contDiff_intg_sph (F:=fun p:(ℝ×Vec)×Vec=>g (p.1.2+p.1.1•p.2))
  exact hg.comp ((contDiff_snd.comp cdFst).add
    ((contDiff_fst.comp cdFst).smul cdSnd))
lemma sphSum_radial_deriv {g:Vec→ ℝ} (hg:CD ℝ 1 g) (x:Vec) (r:ℝ) :
    HasDerivAt (fun t=>sphereSum g (t,x))
      (∫ n:Sphere,fderiv ℝ g (x+r•n.1) n.1 ∂surfμ) r:=by
  let F:ℝ×Vec→ ℝ:= fun p=>g (x+p.1•p.2)
  have hF:CD ℝ 1 F:= hg.comp (contDiff_const.add (contDiff_fst.smul cdSnd))
  have hd:= (hasFDerivAt_intg_sph hF r).hasDerivAt
  have hDa (n:Sphere):((fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) 1 = fderiv ℝ g (x+r•n.1) n.1:=by
    have hfst:HasFDerivAt (fun p:ℝ×Vec=>p.1)
        (ContinuousLinearMap.fst ℝ ℝ Vec) (r,n.1):= hasFDerivAt_fst
    have hsnd:HasFDerivAt (fun p:ℝ×Vec=>p.2)
        (ContinuousLinearMap.snd ℝ ℝ Vec) (r,n.1):= hasFDerivAt_snd
    have hi:= (fdConst x (r,n.1)).add (hfst.smul hsnd)
    have he:= ((hg.differentiable (by simp)) (x+r•n.1)).hasFDerivAt.comp (r,n.1) hi
    change HasFDerivAt F _ (r,n.1) at he
    rw [he.fderiv]
    simp
  have hc:Cont (fun n:Sphere=>(fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk cVal)).clm_comp cConst
  rw [ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) 1] at hd
  simp_rw [hDa] at hd
  exact hd
lemma intg_ball_polar {g:Vec→ ℝ} (hg:Cont g) {R:ℝ} (hR:0≤R) :
    (∫ x in ball (0:Vec) R,g x) =
      ∫ r in 0..R,r^2*sphereSum g (r,0):=by
  have hi:Integrable ((ball (0:Vec) R).indicator g) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((hg.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball,intg_polar hi]
  have he (n:Sphere):(∫ r in Ioi (0:ℝ),r^2•(ball (0:Vec) R).indicator g (r•n.1)) =
      ∫ r in 0..R,r^2*g (r•n.1):=by
    have hf:∀ r∈Ioi (0:ℝ),r^2•(ball (0:Vec) R).indicator g (r•n.1) =
        (Ioo (0:ℝ) R).indicator (fun r=>r^2*g (r•n.1)) r:=by
      intro r hr
      change 0 < r at hr
      have hn:‖r•n.1‖=r:=by simp [normSmul,abs_of_pos hr]
      by_cases hh:r<R
      · rw [indicator_of_mem (show r•n.1∈ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r∈Ioo (0:ℝ) R from ⟨hr,hh⟩),smulMul]
      · rw [indicator_of_notMem (show r•n.1 ∉ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) R from fun h=>hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hR]
  simp_rw [he]
  have hc:Cont (fun p:ℝ×Sphere=>p.1^2*g (p.1•p.2.1)) :=
    (continuous_fst.pow 2).mul (hg.comp (continuous_fst.smul
      (continuous_subtype_val.comp cSnd)))
  have hi2:Integrable (fun p:ℝ×Sphere=>p.1^2*g (p.1•p.2.1))
      ((volume.restrict (uIoc 0 R)).prod surfμ):=by
    let:IsFiniteMeasure surfμ:= inferInstance
    let:IsFiniteMeasureOnCompacts ((volume:Measure ℝ).prod surfμ) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ:= (volume:Measure ℝ).prod surfμ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [sphereSum,zero_add]
  exact integral_const_mul _ _
def laplace (g:Vec→ ℝ):Vec→ ℝ:= divergence (gradient g)
lemma contDiff_grad {g:Vec→ ℝ} (hg:CD ℝ ∞ g) :
    CD ℝ ∞ (gradient g):=by
  exact (InnerProductSpace.toDual ℝ Vec).symm.contDiff.comp
    (contDiff_infty_iff_fderiv.mp hg).2
lemma cont_laplace {g:Vec→ ℝ} (hg:CD ℝ ∞ g):Cont (laplace g) :=
  cont_divg ((contDiff_grad hg).of_le (by simp))
lemma sphSum_flux {g:Vec→ ℝ} (hg:CD ℝ ∞ g) {R:ℝ} (hR:0<R) :
    R^2 * deriv (fun r=>sphereSum g (r,0)) R =
      ∫ r in 0..R,r^2*sphereSum (laplace g) (r,0):=by
  rw [(sphSum_radial_deriv (hg.of_le (by simp)) 0 R).deriv]
  have hdiv:= divg_ball hR ((contDiff_grad hg).of_le (by simp))
  change (∫ x in ball (0:Vec) R,laplace g x) = _ at hdiv
  rw [intg_ball_polar (cont_laplace hg) hR.le] at hdiv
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
section
namespace RVM
lemma cont_sphSum {g:Vec→ ℝ} (hg:Cont g):Cont (sphereSum g):=by
  apply cont_intg_sph (F:=fun p:(ℝ×Vec)×Vec=>g (p.1.2+p.1.1•p.2))
  exact hg.comp ((continuous_snd.comp cFst).add
    ((continuous_fst.comp cFst).smul cSnd))
lemma sphSum_radial_darboux_zero {g:Vec→ ℝ} (hg:CD ℝ ∞ g)
    {R:ℝ} (hR:0<R) :
    2*deriv (fun r=>sphereSum g (r,0)) R +
      R*deriv (deriv (fun r=>sphereSum g (r,0))) R =
      R*sphereSum (laplace g) (R,0):=by
  let F:ℝ→ ℝ:= fun r=>sphereSum g (r,0)
  have hF:CD ℝ ∞ F:= (contDiff_sphSum hg).comp (contDiff_id.prodMk cdConst)
  have hFd:CD ℝ ∞ (deriv F):= (contDiff_infty_iff_deriv.mp hF).2
  let H:ℝ→ ℝ:= fun r=>r^2*sphereSum (laplace g) (r,0)
  have hh:Cont H:= (continuous_id.pow 2).mul
    ((cont_sphSum (cont_laplace hg)).comp (continuous_id.prodMk cConst))
  have he:(fun r=>r^2*deriv F r) =ᶠ[𝓝 R] (fun r=>∫ s in 0..r,H s):=by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    exact sphSum_flux hg hr
  have hl:= ((hasDerivAt_id R).pow 2).mul
    (hFd.differentiable (by simp) R).hasDerivAt
  have hr:= intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 R)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  have h:= hl.unique (hr.congr_of_eventuallyEq he)
  dsimp only [H] at h
  norm_num at h
  change 2*deriv F R+R*deriv (deriv F) R=R*sphereSum (laplace g) (R,0)
  nlinarith
lemma sphSum_radial_wave_zero {g:Vec→ ℝ} (hg:CD ℝ ∞ g)
    {R:ℝ} (hR:0<R) :
    deriv (deriv (fun r=>r*sphereSum g (r,0))) R =
      R*sphereSum (laplace g) (R,0):=by
  let F:ℝ→ ℝ:= fun r=>sphereSum g (r,0)
  have hF:CD ℝ ∞ F:= (contDiff_sphSum hg).comp (contDiff_id.prodMk cdConst)
  have hFd:CD ℝ ∞ (deriv F):= (contDiff_infty_iff_deriv.mp hF).2
  have hd:deriv (fun r=>r*F r) = fun r=>F r+r*deriv F r:=by
    funext r
    change deriv (id * F) r = _
    convert ((hasDerivAt_id r).mul (hF.differentiable (by simp) r).hasDerivAt).deriv using 1; simp
  change deriv (deriv (fun r=>r*F r)) R = _
  rw [hd]
  change deriv (F + id * deriv F) R = _
  rw [((hF.differentiable (by simp) R).hasDerivAt.add
    ((hasDerivAt_id R).mul (hFd.differentiable (by simp) R).hasDerivAt)).deriv]
  have h:= sphSum_radial_darboux_zero hg hR
  change 2*deriv F R+R*deriv (deriv F) R = _ at h
  dsimp only [id]
  nlinarith
lemma contDiff_spPartial {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (i:Fin 3) :
    CD ℝ ∞ (fun x=>spPartial g x i) :=
  ((contDiff_infty_iff_fderiv.mp hg).2).clm_apply cdConst
lemma grad_apply (g:Vec→ ℝ) (x:Vec) (i:Fin 3) :
    gradient g x i = spPartial g x i:=by
  have h:= inner_gradient_left (𝕜:=ℝ) (f:=g) (x:=x) (y:=basis i)
  rw [← dot_eq_inner] at h
  simpa [dot,basis,spPartial] using h
lemma laplace_eq_sum (g:Vec→ ℝ) (x:Vec) :
    laplace g x = ∑ i:Fin 3,spPartial (fun y=>spPartial g y i) x i:=by
  simp only [laplace,divergence,grad_apply]
lemma spPartial_translate {g:Vec→ ℝ} (hg:Differentiable ℝ g)
    (c x:Vec) (i:Fin 3) :
    spPartial (fun y=>g (c+y)) x i = spPartial g (c+x) i:=by
  have h:= (hg (c+x)).hasFDerivAt.comp x
    ((fdConst c x).add (fdId x))
  change HasFDerivAt (fun y=>g (c+y)) _ x at h
  unfold spPartial
  rw [h.fderiv]
  simp
lemma laplace_translate {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (c x:Vec) :
    laplace (fun y=>g (c+y)) x = laplace g (c+x):=by
  rw [laplace_eq_sum,laplace_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he:(fun y=>spPartial (fun z=>g (c+z)) y i) =
      fun y=>spPartial g (c+y) i:=by
    funext y
    exact spPartial_translate (hg.differentiable (by simp)) c y i
  rw [he]
  exact spPartial_translate ((contDiff_spPartial hg i).differentiable (by simp)) c x i
lemma sphSum_radial_wave {g:Vec→ ℝ} (hg:CD ℝ ∞ g)
    (x:Vec) {R:ℝ} (hR:0<R) :
    deriv (deriv (fun r=>r*sphereSum g (r,x))) R =
      R*sphereSum (laplace g) (R,x):=by
  have hs (r:ℝ):sphereSum (fun y=>g (x+y)) (r,0) = sphereSum g (r,x):=by
    simp only [sphereSum,zero_add]
  have hl (r:ℝ):sphereSum (laplace (fun y=>g (x+y))) (r,0) =
      sphereSum (laplace g) (r,x):=by
    simp only [sphereSum,laplace_translate hg,zero_add]
  have hx:CD ℝ ∞ (fun y=>g (x+y)):= hg.comp (contDiff_const.add contDiff_id)
  convert sphSum_radial_wave_zero hx hR using 1
  · congr 2
    funext r
    rw [hs]
  · rw [hl]
lemma contDiff_laplace {g:Vec→ ℝ} (hg:CD ℝ ∞ g):CD ℝ ∞ (laplace g):=by
  have he:laplace g = fun x=>∑ i:Fin 3,spPartial (fun y=>spPartial g y i) x i :=
    funext (laplace_eq_sum g)
  rw [he]
  exact ContDiff.sum (fun i _=>contDiff_spPartial (contDiff_spPartial hg i) i)
lemma sph_area:surfμ.real univ = 4*Real.pi:=by
  rw [surfμ,Measure.toSphere_real_apply_univ]
  simp only [Vec,finrank_euclideanSpace,Measure.real,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity:0≤Real.pi*4/3)]
  norm_num
  ring
def waveK (g:Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  (4*Real.pi)⁻¹ * (p.1*sphereSum g p)
lemma contDiff_waveK {g:Vec→ ℝ} (hg:CD ℝ ∞ g):CD ℝ ∞ (waveK g) :=
  contDiff_const.mul (contDiff_fst.mul (contDiff_sphSum hg))
lemma waveK_zero (g:Vec→ ℝ) (x:Vec):waveK g (0,x)=0:=by simp [waveK]
lemma waveK_init_vel {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (x:Vec) :
    deriv (fun t=>waveK g (t,x)) 0 = g x:=by
  have hd:= ((hasDerivAt_id (0:ℝ)).mul
    (sphSum_radial_deriv (hg.of_le (by simp)) x 0)).const_mul ((4*Real.pi)⁻¹)
  change HasDerivAt (fun t=>waveK g (t,x)) _ 0 at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,zero_mul,add_zero,sphereSum,zero_smul,add_zero,integral_const,
    smulMul,sph_area]
  field_simp
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] (F:H→ W) (e x:H):W :=
  fderiv ℝ F x e
lemma contDiff_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:H→ W}
    (hF:CD ℝ ∞ F) (e:H):CD ℝ ∞ (dirD F e) :=
  (contDiff_infty_iff_fderiv.mp hF).2.clm_apply cdConst
lemma dirD_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:H→ W}
    (hF:CD ℝ ∞ F) (e v x:H) :
    dirD (dirD F e) v x = fderiv ℝ (fderiv ℝ F) x v e:=by
  unfold dirD
  rw [fderiv_clm_apply ((contDiff_infty_iff_fderiv.mp hF).2.differentiable (by simp) x)
    (daConst e)]
  simp
lemma dirD_comm {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:H→ W}
    (hF:CD ℝ ∞ F) (e v x:H) :
    dirD (dirD F e) v x = dirD (dirD F v) e x:=by
  rw [dirD_dirD hF,dirD_dirD hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by first | exact ENat.LEInfty.out | (simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) | simp)).eq v e
lemma deriv_slice_eq_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:ℝ×H→ W}
    (hF:Differentiable ℝ F) (t:ℝ) (x:H) :
    deriv (fun r=>F (r,x)) t = dirD F (1,0) (t,x):=by
  exact ((hF (t,x)).hasFDerivAt.comp t
    ((fdId (𝕜:=ℝ) t).prodMk (fdConst (𝕜:=ℝ) x t))).hasDerivAt.deriv
lemma deriv_deriv_slice_eq_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:ℝ×H→ W}
    (hF:CD ℝ ∞ F) (t:ℝ) (x:H) :
    deriv (deriv (fun r=>F (r,x))) t = dirD (dirD F (1,0)) (1,0) (t,x):=by
  have he:deriv (fun r=>F (r,x)) = fun r=>dirD F (1,0) (r,x):=by
    funext r
    exact deriv_slice_eq_dirD (hF.differentiable (by simp)) r x
  rw [he]
  exact deriv_slice_eq_dirD ((contDiff_dirD hF (1,0)).differentiable (by simp)) t x
def volterra {H:Type*} (F:(ℝ×H)×ℝ→ ℝ) (p:ℝ×H):ℝ :=
  ∫ s in 0..p.1,F (p,s)
lemma laplace_slice_eq_dirD {F:ℝ×Vec→ ℝ} (hF:CD ℝ ∞ F) (t:ℝ) (x:Vec) :
    laplace (fun y=>F (t,y)) x =
      ∑ i:Fin 3,dirD (dirD F (0,basis i)) (0,basis i) (t,x):=by
  rw [laplace_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he:(fun y=>spPartial (fun z=>F (t,z)) y i) =
      fun y=>dirD F (0,basis i) (t,y):=by
    funext y
    exact spPartial_time_slice (hF.differentiable (by simp) (t,y)) i
  rw [he]
  exact spPartial_time_slice ((contDiff_dirD hF (0,basis i)).differentiable (by simp) (t,x)) i
def sourceWaveKer (ρ:ℝ×Vec→ ℝ) (z:(ℝ×Vec)×ℝ):ℝ :=
  waveK (fun y=>ρ (z.2,y)) (z.1.1-z.2,z.1.2)
def sourceWave (ρ:ℝ×Vec→ ℝ):ℝ×Vec→ ℝ:= volterra (sourceWaveKer ρ)
lemma contDiff_sourceWaveKer {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ) :
    CD ℝ ∞ (sourceWaveKer ρ):=by
  have hF:CD ℝ ∞ (fun z:((ℝ×Vec)×ℝ)×Vec=>
      ρ (z.1.2,z.1.1.2+(z.1.1.1-z.1.2)•z.2)):=by
    apply hρ.comp
    apply (contDiff_snd.comp cdFst).prodMk
    apply (contDiff_snd.comp (contDiff_fst.comp cdFst)).add
    exact ((contDiff_fst.comp (contDiff_fst.comp cdFst)).sub
      (contDiff_snd.comp cdFst)).smul cdSnd
  exact contDiff_const.mul (((contDiff_fst.comp cdFst).sub cdSnd).mul
    (contDiff_intg_sph hF))
lemma contDiff_comp {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H→ Vec} (hF:CD ℝ ∞ F) (i:Fin 3):CD ℝ ∞ (fun x=>F x i) :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
lemma contDiff_curl {F:Vec→ Vec} (hF:CD ℝ ∞ F):CD ℝ ∞ (curl F):=by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> exact (contDiff_spPartial (contDiff_comp hF _) _).sub
    (contDiff_spPartial (contDiff_comp hF _) _)
lemma spPartial_sum {ι:Type*} (s:Finset ι) {f:ι→ Vec→ ℝ}
    (hf:∀ i∈s,Differentiable ℝ (f i)) (x:Vec) (j:Fin 3) :
    spPartial (fun y=>∑ i∈s,f i y) x j = ∑ i∈s,spPartial (f i) x j:=by
  unfold spPartial
  rw [fderiv_fun_sum (fun i hi=>hf i hi x)]
  simp
lemma spPartial_comm {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (x:Vec) (i j:Fin 3) :
    spPartial (fun y=>spPartial g y i) x j =
      spPartial (fun y=>spPartial g y j) x i :=
  dirD_comm hg (basis i) (basis j) x
lemma curl_curl_comp {F:Vec→ Vec} (hF:CD ℝ ∞ F) (x:Vec) (i:Fin 3) :
    curl (curl F) x i = spPartial (divergence F) x i-laplace (fun y=>F y i) x:=by
  have hc (i j:Fin 3):DiffAt ℝ (fun y=>spPartial (fun z=>F z i) y j) x :=
    (contDiff_spPartial (contDiff_comp hF i) j).differentiable (by simp) x
  have hsum:spPartial (divergence F) x i =
      ∑ j:Fin 3,spPartial (fun y=>spPartial (fun z=>F z j) y j) x i:=by
    apply spPartial_sum
    intro j _
    exact (contDiff_spPartial (contDiff_comp hF j) j).differentiable (by simp)
  rw [hsum,laplace_eq_sum]
  fin_cases i <;> simp [curl,Fin.sum_univ_succ]
  all_goals simp only [spPartial_sub (hc _ _) (hc _ _)]
  · rw [spPartial_comm (contDiff_comp hF 1) x 0 1,
      spPartial_comm (contDiff_comp hF 2) x 0 2]
    ring
  · rw [spPartial_comm (contDiff_comp hF 2) x 1 2,
      spPartial_comm (contDiff_comp hF 0) x 1 0]
    ring
  · rw [spPartial_comm (contDiff_comp hF 0) x 2 0,
      spPartial_comm (contDiff_comp hF 1) x 2 1]
    ring
section CompactParameter
variable {α:Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [CompactSpace α] [SecondCountableTopology α] (μ:Measure α) [IsFiniteMeasure μ]
  {ι:α→ Vec} (hι:Cont ι)
include hι
end CompactParameter
lemma integ_conePot {ρ:ℝ×Vec→ ℝ} (hρ:Cont ρ)
    {t:ℝ} (_ht:0≤t) (x:Vec) :
    IntegrableOn (fun z:Vec=>ρ (t-‖z‖,x+z)/‖z‖) (ball 0 t):=by
  have hc:Cont (fun z:Vec=>ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add cId))
  obtain ⟨C,hC⟩:= ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp)
    (α:=1) (C:=C) (by simp)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh:= hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_norm,Real.rpow_neg_one,div_eq_mul_inv]
    exact mulRight hh (inv_nonneg.mpr (norm0 z))
  · exact (hc.measurable.div continuous_norm.measurable).aestronglyMeasurable
lemma sourceWave_ball {ρ:ℝ×Vec→ ℝ} (hρ:Cont ρ)
    {t:ℝ} (ht:0≤t) (x:Vec) :
    sourceWave ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ z in ball (0:Vec) t,ρ (t-‖z‖,x+z)/‖z‖:=by
  have hi:= (integ_conePot hρ ht x).integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball,intg_polar hi]
  have he (n:Sphere) :
      (∫ r in Ioi (0:ℝ),r^2•(ball (0:Vec) t).indicator
        (fun z=>ρ (t-‖z‖,x+z)/‖z‖) (r•n.1)) =
      ∫ r in 0..t,r*ρ (t-r,x+r•n.1):=by
    have hf:∀ r∈Ioi (0:ℝ),r^2•(ball (0:Vec) t).indicator
        (fun z=>ρ (t-‖z‖,x+z)/‖z‖) (r•n.1) =
        (Ioo (0:ℝ) t).indicator (fun r=>r*ρ (t-r,x+r•n.1)) r:=by
      intro r hr
      change 0<r at hr
      have hn:‖r•n.1‖=r:=by simp [normSmul,abs_of_pos hr]
      by_cases hh:r<t
      · rw [indicator_of_mem (show r•n.1∈ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r∈Ioo (0:ℝ) t from ⟨hr,hh⟩),smulMul,hn]
        field_simp
      · rw [indicator_of_notMem (show r•n.1 ∉ ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) t from fun h=>hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ht]
  simp_rw [he]
  have hc:Cont (fun p:ℝ×Sphere=>p.1*ρ (t-p.1,x+p.1•p.2.1)) :=
    continuous_fst.mul (hρ.comp ((continuous_const.sub cFst).prodMk
      (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp cSnd)))))
  have hi2:Integrable (fun p:ℝ×Sphere=>p.1*ρ (t-p.1,x+p.1•p.2.1))
      ((volume.restrict (uIoc 0 t)).prod surfμ):=by
    let:IsFiniteMeasure surfμ:= inferInstance
    let:IsFiniteMeasureOnCompacts ((volume:Measure ℝ).prod surfμ) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le ht,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ:= (volume:Measure ℝ).prod surfμ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  have hs:sourceWave ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ s in 0..t,(t-s)*(∫ n:Sphere,ρ (s,x+(t-s)•n.1) ∂surfμ):=by
    simp only [sourceWave,volterra,sourceWaveKer,waveK,sphereSum]
    exact intervalIntegral.integral_const_mul _ _
  rw [hs]
  congr 1
  calc
    _ = ∫ r in 0..t,r*(∫ n:Sphere,ρ (t-r,x+r•n.1) ∂surfμ):=by
      have hh:= intervalIntegral.integral_comp_sub_left
        (fun r=>r*(∫ n:Sphere,ρ (t-r,x+r•n.1) ∂surfμ)) (a:=0) (b:=t) t
      simpa only [sub_self,subZero,sub_sub_cancel] using hh
    _ = _:= intervalIntegral.integral_congr (fun r _=>(integral_const_mul _ _).symm)
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma dirD_comp {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H→ Vec} (hF:Differentiable ℝ F) (p e:H) (i:Fin 3) :
    dirD (fun z=>F z i) e p = dirD F e p i:=by
  have h:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp p (hF p).hasFDerivAt
  change HasFDerivAt (fun z=>F z i) _ p at h
  unfold dirD
  rw [h.fderiv]
  rfl
lemma divg_smul {g:Vec→ ℝ} {F:Vec→ Vec} {x:Vec}
    (hg:DiffAt ℝ g x) (hF:DiffAt ℝ F x) :
    divergence (fun y=>g y•F y) x =
      dot (gradient g x) (F x) + g x * divergence F x:=by
  have hc (i:Fin 3):DiffAt ℝ (fun y=>F y i) x :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp x hF
  have hm (i:Fin 3):spPartial (fun y=>g y * F y i) x i =
      g x * spPartial (fun y=>F y i) x i + F x i * spPartial g x i :=
    spPartial_mul hg (hc i) i
  simp only [divergence,PiLp.smul_apply,smulMul,hm,dot,
    grad_apply,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
def waveGrad (u:ℝ×Vec→ ℝ) (p:ℝ×Vec):Vec :=
  WithLp.toLp 2 (fun i=>dirD u (0,basis i) p)
lemma dirD_sub {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F G:H→ W}
    (hF:Differentiable ℝ F) (hG:Differentiable ℝ G) (e:H) :
    dirD (fun p=>F p-G p) e = fun p=>dirD F e p-dirD G e p:=by
  funext p
  simp only [dirD,fderiv_fun_sub (hF p) (hG p),sub_apply]
def waveBox (u:ℝ×Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  dirD (dirD u (1,0)) (1,0) p -
    ∑ i:Fin 3,dirD (dirD u (0,basis i)) (0,basis i) p
lemma waveBox_eq {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (t:ℝ) (x:Vec) :
    waveBox u (t,x) = deriv (deriv (fun r=>u (r,x))) t -laplace (fun y=>u (t,y)) x:=by
  rw [deriv_deriv_slice_eq_dirD hu,laplace_slice_eq_dirD hu]
  rfl
lemma contDiff_waveBox {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u):CD ℝ ∞ (waveBox u) :=
  (contDiff_dirD (contDiff_dirD hu (1,0)) (1,0)).sub
    (ContDiff.sum (fun i _=>contDiff_dirD (contDiff_dirD hu (0,basis i)) (0,basis i)))
def freeWave (g h:Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  dirD (waveK g) (1,0) p + waveK h p
lemma contDiff_freeWave {g h:Vec→ ℝ} (hg:CD ℝ ∞ g) (hh:CD ℝ ∞ h) :
    CD ℝ ∞ (freeWave g h) :=
  (contDiff_dirD (contDiff_waveK hg) (1,0)).add (contDiff_waveK hh)
def curlA:Fin 3→ Fin 3:= ![1,2,0]
def curlB:Fin 3→ Fin 3:= ![2,0,1]
def spaceCurl (F:Field) (p:ℝ×Vec):Vec :=
  WithLp.toLp 2 (fun i=>dirD F (0,basis (curlA i)) p (curlB i) -
    dirD F (0,basis (curlB i)) p (curlA i))
lemma spaceCurl_apply (F:Field) (p:ℝ×Vec) (i:Fin 3) :
    spaceCurl F p i = dirD F (0,basis (curlA i)) p (curlB i) -
      dirD F (0,basis (curlB i)) p (curlA i):= rfl
lemma contDiff_spaceCurl {F:Field} (hF:CD ℝ ∞ F):CD ℝ ∞ (spaceCurl F):=by
  apply contDiff_euclidean.mpr
  intro i
  exact (contDiff_comp (contDiff_dirD hF _) _).sub
    (contDiff_comp (contDiff_dirD hF _) _)
lemma spaceCurl_slice {F:Field} (hF:Differentiable ℝ F) (t:ℝ) (x:Vec) :
    spaceCurl F (t,x) = curl (fun y=>F (t,y)) x:=by
  have hc (i:Fin 3):Differentiable ℝ (fun p=>F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiable.comp hF
  have hh (i j:Fin 3):spPartial (fun y=>F (t,y) i) x j =
      dirD F (0,basis j) (t,x) i:=by
    rw [spPartial_time_slice (hc i (t,x))]
    exact dirD_comp hF (t,x) (0,basis j) i
  ext i
  fin_cases i <;> simp [spaceCurl_apply,curl,curlA,curlB,hh]
lemma dirD_spaceCurl {F:Field} (hF:CD ℝ ∞ F) (e p:ℝ×Vec) :
    dirD (spaceCurl F) e p = spaceCurl (dirD F e) p:=by
  ext i
  rw [← dirD_comp ((contDiff_spaceCurl hF).differentiable (by simp))]
  change dirD (fun q=>dirD F (0,basis (curlA i)) q (curlB i) -
    dirD F (0,basis (curlB i)) q (curlA i)) e p = _
  rw [dirD_sub ((contDiff_comp (contDiff_dirD hF _) _).differentiable (by simp))
    ((contDiff_comp (contDiff_dirD hF _) _).differentiable (by simp))]
  dsimp only
  rw [dirD_comp ((contDiff_dirD hF _).differentiable (by simp)),
    dirD_comp ((contDiff_dirD hF _).differentiable (by simp)),
    dirD_comm hF (0,basis (curlA i)) e,dirD_comm hF (0,basis (curlB i)) e]
  rfl
lemma spaceCurl_sub {F G:Field} (hF:Differentiable ℝ F) (hG:Differentiable ℝ G) :
    spaceCurl (fun p=>F p-G p) = fun p=>spaceCurl F p-spaceCurl G p:=by
  funext p
  ext i
  simp only [spaceCurl_apply,dirD_sub hF hG,PiLp.sub_apply]
  ring
lemma spaceCurl_neg (F:Field):spaceCurl (fun p=>-F p) = fun p=>-spaceCurl F p:=by
  funext p
  ext i
  simp [spaceCurl_apply,dirD,fderiv_fun_neg,PiLp.neg_apply]
  ring
lemma contDiff_field_slice {F:Field} (hF:CD ℝ ∞ F) (t:ℝ) :
    CD ℝ ∞ (fun x=>F (t,x)):= hF.comp (contDiff_const.prodMk contDiff_id)
lemma spaceCurl_spaceCurl_comp {F:Field} (hF:CD ℝ ∞ F)
    (t:ℝ) (x:Vec) (i:Fin 3) :
    spaceCurl (spaceCurl F) (t,x) i =
      spPartial (divergence (fun y=>F (t,y))) x i-laplace (fun y=>F (t,y) i) x:=by
  rw [spaceCurl_slice ((contDiff_spaceCurl hF).differentiable (by simp))]
  have he:(fun y=>spaceCurl F (t,y)) = curl (fun y=>F (t,y)) :=
    funext (spaceCurl_slice (hF.differentiable (by simp)) t)
  rw [he,curl_curl_comp (contDiff_field_slice hF t)]
lemma dirD_eq_of_eventuallyEq {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F G:H→ W} {p:H}
    (h:F =ᶠ[𝓝 p] G) (e:H):dirD F e p = dirD G e p:=by
  unfold dirD
  rw [h.fderiv_eq]
lemma spaceCurl_eq_of_eventuallyEq {F G:Field} {p:ℝ×Vec}
    (h:F =ᶠ[𝓝 p] G):spaceCurl F p=spaceCurl G p:=by
  ext i
  simp only [spaceCurl_apply,dirD_eq_of_eventuallyEq h]
lemma interval_time_eventuallyEq {W:Type*} {F G:ℝ×Vec→ W} {a b t:ℝ}
    (h:∀ r∈Ioo a b,∀ x,F (r,x)=G (r,x)) (ht:t∈Ioo a b) (x:Vec) :
    F =ᶠ[𝓝 (t,x)] G:=by
  filter_upwards [(isOpen_Ioo.preimage cFst).mem_nhds ht] with p hp
  exact h p.1 hp p.2
lemma dirD_dirD_comp {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H→ Vec} (hF:CD ℝ ∞ F) (e v p:H) (i:Fin 3) :
    dirD (dirD (fun q=>F q i) e) v p = dirD (dirD F e) v p i:=by
  have hh:dirD (fun q=>F q i) e = fun q=>dirD F e q i :=
    funext (fun q=>dirD_comp (hF.differentiable (by simp)) q e i)
  rw [hh,dirD_comp ((contDiff_dirD hF e).differentiable (by simp))]
lemma waveBox_comp_eq {F:Field} (hF:CD ℝ ∞ F) (t:ℝ) (x:Vec) (i:Fin 3) :
    waveBox (fun p=>F p i) (t,x) = dirD (dirD F (1,0)) (1,0) (t,x) i -
      laplace (fun y=>F (t,y) i) x:=by
  rw [waveBox_eq (contDiff_comp hF i),
    deriv_deriv_slice_eq_dirD (contDiff_comp hF i),dirD_dirD_comp hF]
lemma maxwell_elec_wave {E B j:Field} {ρ:ℝ×Vec→ ℝ} {a b t:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j)
    (hEt:∀ r∈Ioo a b,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Ioo a b,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo a b,∀ x,divergence (fun y=>E (r,y)) x=ρ (r,x))
    (ht:t∈Ioo a b) (x:Vec) (i:Fin 3) :
    waveBox (fun p=>E p i) (t,x) = -spPartial (fun y=>ρ (t,y)) x i-
      dirD j (1,0) (t,x) i:=by
  have hdd:= dirD_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD E (1,0)) (G:=fun p=>spaceCurl B p-j p) hEt ht x) (1,0)
  rw [dirD_sub ((contDiff_spaceCurl hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hdd
  dsimp only at hdd
  rw [dirD_spaceCurl hB] at hdd
  have hc:= spaceCurl_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD B (1,0)) (G:=fun p=>-spaceCurl E p) hBt ht x)
  rw [spaceCurl_neg] at hc
  rw [hc] at hdd
  rw [waveBox_comp_eq hE,hdd,PiLp.sub_apply,PiLp.neg_apply,
    spaceCurl_spaceCurl_comp hE]
  have hd:divergence (fun y=>E (t,y)) = fun y=>ρ (t,y):= funext (hDiv t ht)
  rw [hd]
  ring
lemma maxwell_mag_wave {E B j:Field} {a b t:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j)
    (hEt:∀ r∈Ioo a b,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Ioo a b,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo a b,∀ x,divergence (fun y=>B (r,y)) x=0)
    (ht:t∈Ioo a b) (x:Vec) (i:Fin 3) :
    waveBox (fun p=>B p i) (t,x) = spaceCurl j (t,x) i:=by
  have hdd:= dirD_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD B (1,0)) (G:=fun p=>-spaceCurl E p) hBt ht x) (1,0)
  have hn:dirD (fun p=>-spaceCurl E p) (1,0) (t,x) = -dirD (spaceCurl E) (1,0) (t,x):=by
    simp [dirD,fderiv_fun_neg]
  rw [hn,dirD_spaceCurl hE] at hdd
  have hc:= spaceCurl_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD E (1,0)) (G:=fun p=>spaceCurl B p-j p) hEt ht x)
  rw [spaceCurl_sub ((contDiff_spaceCurl hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hc
  dsimp only at hc
  rw [hc] at hdd
  rw [waveBox_comp_eq hB,hdd,PiLp.neg_apply,PiLp.sub_apply,
    spaceCurl_spaceCurl_comp hB]
  have hd:divergence (fun y=>B (t,y)) = fun _=>(0:ℝ):= funext (hDiv t ht)
  rw [hd]
  simp [spPartial]
end RVM
end
namespace RVM
lemma dirD_sp_slice {F:ℝ×Vec→ ℝ} (hF:Differentiable ℝ F)
    (t:ℝ) (x:Vec) (i:Fin 3) :
    dirD F (0,basis i) (t,x)=spPartial (fun y=>F (t,y)) x i :=
  (spPartial_time_slice (hF (t,x)) i).symm
def elecPotComp (ρ:ℝ×Vec→ ℝ) (j:Field) (i:Fin 3):ℝ×Vec→ ℝ :=
  fun p=>-sourceWave (dirD ρ (0,basis i)) p - (waveK (fun y=>j (0,y) i) p + sourceWave (dirD (fun z=>j z i) (1,0)) p)
def magPotComp (j:Field) (i:Fin 3):ℝ×Vec→ ℝ :=
  fun p=>sourceWave (dirD (fun z=>j z (curlB i)) (0,basis (curlA i))) p - sourceWave (dirD (fun z=>j z (curlA i)) (0,basis (curlB i))) p
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
section PositiveExtension
variable {H W:Type*} [NormGroup H] [NSpace ℝ H]
  [NormGroup W] [NSpace ℝ W]
def posTimeCut (a t:ℝ):ℝ:= Real.smoothTransition ((t-a/4)/(a/4))
def posTimeExtend (a:ℝ) (F:ℝ×H→ W) (p:ℝ×H):W :=
  posTimeCut a p.1•F p
def posTimeShift (a:ℝ) (F:ℝ×H→ W) (p:ℝ×H):W :=
  posTimeExtend a F (a+p.1,p.2)
lemma contDiff_posTimeCut (a:ℝ):CD ℝ ∞ (posTimeCut a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub cdConst).div_const (a/4))
lemma posTimeCut_zero {a t:ℝ} (ha:0<a) (ht:t≤a/4):posTimeCut a t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))
lemma posTimeCut_one {a t:ℝ} (ha:0<a) (ht:a/2≤t):posTimeCut a t=1:=by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity:0<a/4)).mpr
  linarith
lemma contDiff_posTimeExtend {a:ℝ} (ha:0<a) {F:ℝ×H→ W}
    (hF:∀ p,0<p.1→ CDAt ℝ ∞ F p):CD ℝ ∞ (posTimeExtend a F):=by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp:0<p.1
  · exact ((contDiff_posTimeCut a).comp cdFst).contDiffAt.smul (hF p hp)
  · have he:posTimeExtend a F =ᶠ[𝓝 p] (fun _=>0):=by
      have hnh:{q:ℝ×H | q.1<a/4}∈𝓝 p :=
        (isOpen_lt cFst cConst).mem_nhds (show p.1<a/4 by linarith)
      filter_upwards [hnh] with q hq
      simp only [posTimeExtend,posTimeCut_zero ha hq.le,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
omit [NSpace ℝ H] in
lemma posTimeExtend_eventually_eq {a:ℝ} (ha:0<a) (F:ℝ×H→ W)
    {p:ℝ×H} (hp:a/2<p.1):posTimeExtend a F =ᶠ[𝓝 p] F:=by
  filter_upwards [(isOpen_lt cConst cFst).mem_nhds hp] with q hq
  simp only [posTimeExtend,posTimeCut_one ha hq.le,one_smul]
lemma contDiff_posTimeShift {a:ℝ} (ha:0<a) {F:ℝ×H→ W}
    (hF:∀ p,0<p.1→ CDAt ℝ ∞ F p):CD ℝ ∞ (posTimeShift a F) :=
  (contDiff_posTimeExtend ha hF).comp ((contDiff_const.add cdFst).prodMk cdSnd)
omit [NormGroup H] [NSpace ℝ H] in
lemma posTimeShift_eq {a t:ℝ} (ha:0<a) (ht:0≤t) (F:ℝ×H→ W) (x:H) :
    posTimeShift a F (t,x)=F (a+t,x):=by
  change posTimeCut a (a+t)•F (a+t,x)=_
  rw [posTimeCut_one ha (by linarith),one_smul]
lemma fderiv_posTimeShift {a t:ℝ} (ha:0<a) (ht:0≤t) {F:ℝ×H→ W} (x:H)
    (hF:DiffAt ℝ F (a+t,x)) :
    fderiv ℝ (posTimeShift a F) (t,x)=fderiv ℝ F (a+t,x):=by
  have he:= posTimeExtend_eventually_eq ha F (show a/2<(a+t,x).1 by dsimp; linarith)
  have hD:HasFDerivAt (fun p:ℝ×H=>(a+p.1,p.2)) (ContinuousLinearMap.id ℝ (ℝ×H)) (t,x):=by
    simpa only [Prod.add_def,zero_add,id_eq] using
      (fdId (𝕜:=ℝ) (t,x)).const_add (a,0)
  have hP:DiffAt ℝ (posTimeExtend a F) (a+t,x):= hF.congr_of_eventuallyEq he
  have h:= hP.hasFDerivAt.comp (t,x) hD
  change HasFDerivAt (posTimeShift a F) _ (t,x) at h
  rw [h.fderiv,he.fderiv_eq]
  simp
end PositiveExtension
lemma SmthOnFinHors.field_pos {s:Solution} (hs:SmthOnFinHors s)
    {p:ℝ×Vec} (hp:0<p.1):CDAt ℝ ∞ s.E p ∧ CDAt ℝ ∞ s.B p:=by
  have hT:0≤p.1+1:=by linarith
  have hn:fieldSlab (p.1+1)∈𝓝 p:=by
    have hnh:{q:ℝ×Vec | q.1∈Ioo 0 (p.1+1)}∈𝓝 p :=
      (isOpen_Ioo.preimage cFst).mem_nhds ⟨hp,by linarith⟩
    exact mem_of_superset hnh (fun q hq=>⟨hq.1.le,hq.2.le⟩)
  exact ⟨(hs _ hT).2.1.contDiffAt hn,(hs _ hT).2.2.contDiffAt hn⟩
lemma SmthOnFinHors.part_pos {s:Solution} (hs:SmthOnFinHors s)
    {p:ℝ×Phase} (hp:0<p.1):CDAt ℝ ∞ s.f p:=by
  have hT:0≤p.1+1:=by linarith
  apply (hs _ hT).1.contDiffAt
  exact mem_of_superset ((isOpen_Ioo.preimage (cFst:Cont (Prod.fst:ℝ×Phase→ ℝ))).mem_nhds
    (show p.1∈Ioo 0 (p.1+1) from ⟨hp,by linarith⟩)) (fun q hq=>⟨hq.1.le,hq.2.le⟩)
lemma SmthOnFinHors.moms_pos {s:Solution} (hs:SmthOnFinHors s)
    (hc:CptOnFinHors s) {p:ℝ×Vec} (hp:0<p.1) :
    CDAt ℝ ∞ (fun q:ℝ×Vec=>rho (fun z=>s.f (q.1,z)) q.2) p ∧
    CDAt ℝ ∞ (fun q:ℝ×Vec=>current (fun z=>s.f (q.1,z)) q.2) p:=by
  let U:Set (ℝ×Vec):= {q | q.1∈Ioo 0 (p.1+1)}
  have hU:IsOpen U:= isOpen_Ioo.preimage cFst
  have hpU:p∈U:= ⟨hp,by linarith⟩
  have hT:0≤p.1+1:=by linarith
  obtain ⟨K,hK,hz⟩:= hc _ hT
  have hF:CDOn ℝ ∞ (partBySpacetime s.f) (U ×ˢ (univ:Set Vec)):=by
    intro z hz'
    apply (hs.part_pos hz'.1.1).comp (f:=fun w:(ℝ×Vec)×Vec=>(w.1.1,w.1.2,w.2)) z
      ((contDiff_reassociate).contDiffAt) |>.contDiffWithinAt
  have hzero:∀ q∈U,∀ v ∉ Prod.snd '' K,partBySpacetime s.f (q,v)=0:=by
    intro q hq v hv
    by_contra hne
    exact hv ⟨(q.2,v),hz q.1 ⟨hq.1.le,hq.2.le⟩ (subset_tsupport _ hne),rfl⟩
  have hr:= contDiffOn_intg_unif_supp hU (hK.image cSnd) hF hzero
  have hJ:CDOn ℝ ∞ (fun z:(ℝ×Vec)×Vec=>partBySpacetime s.f z•velocity z.2)
      (U ×ˢ univ):= hF.smul ((contDiff_vel.comp cdSnd).contDiffOn)
  have hzeroJ:∀ q∈U,∀ v ∉ Prod.snd '' K,partBySpacetime s.f (q,v)•velocity v=0:=by
    intro q hq v hv
    rw [hzero q hq v hv,zero_smul]
  have hj:= contDiffOn_intg_unif_supp hU (hK.image cSnd) hJ hzeroJ
  exact ⟨hr.contDiffAt (hU.mem_nhds hpU),hj.contDiffAt (hU.mem_nhds hpU)⟩
lemma spaceCurl_posTimeShift {a t:ℝ} (ha:0<a) (ht:0≤t) {F:Field}
    (hF:∀ p,0<p.1→ CDAt ℝ ∞ F p) (x:Vec) :
    spaceCurl (posTimeShift a F) (t,x)=curl (fun y=>F (a+t,y)) x:=by
  rw [spaceCurl_slice ((contDiff_posTimeShift ha hF).differentiable (by simp))]
  congr 1
  funext y
  exact posTimeShift_eq ha ht F y
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma norm_relativistic_proj_le (u h:Vec) (hu:‖u‖≤ 1) :
    ‖h-dot u h•u‖≤ ‖h‖:=by
  have hsq:‖h-dot u h•u‖^2 = ‖h‖^2-2*(dot u h)^2+(dot u h)^2*‖u‖^2:=by
    rw [norm_sub_sq_real,normSmul,Real.norm_eq_abs,mul_pow,sq_abs,← dot_eq_inner,
      dot_smul_right,dot_comm h u]
    ring
  have hu2:‖u‖^2≤ 1:=by nlinarith [norm0 u]
  have hh:= mulLeft hu2 (sq_nonneg (dot u h))
  nlinarith [norm0 (h-dot u h•u),norm0 h,sq_nonneg (dot u h)]
lemma norm_fderiv_vel_le (v:Vec):‖fderiv ℝ velocity v‖≤ (q v)⁻¹:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (q_pos v).le)
  intro h
  rw [fderiv_vel_apply,normSmul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos v))]
  exact mulLeft
    (norm_relativistic_proj_le _ _ (norm_vel_lt_one v).le)
    (inv_nonneg.mpr (q_pos v).le)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def physElecKer (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(r^2*(1-dot n u)^3))•(n-u) +
    (r*(1-dot n u)^3)⁻¹•((dot n b)•(n-u)-(1-dot n u)•b)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma intOn_norm_rpow_neg {α R:ℝ} (hα:α<3) :
    IntegrableOn (fun z:Vec=>‖z‖ ^ (-α)) (ball (0:Vec) R):=by
  apply integrableOn_ball_of_norm_le_rpow (by simp) (C:=1) (α:=α) (by simpa using hα)
  · exact ae_of_all _ (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm0 z) _)]; simp)
  · exact (continuous_norm.measurable.pow measurable_const).aestronglyMeasurable
lemma dot_zero_right_rvm (a:Vec):dot a 0=0:=by simp [dot]
lemma dot_zero_left_rvm (a:Vec):dot 0 a=0:=by simp [dot]
lemma hasDerivAt_norm_nonzero {Y:ℝ→ Vec} {u:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h0:Y s≠0) :
    HasDerivAt (fun t=>‖Y t‖) (dot (Y s) u / ‖Y s‖) s:=by
  have hn:= (hY.differentiableAt.norm ℝ h0).hasDerivAt
  have he:= (hn.pow 2).unique hY.norm_sq
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner] at he
  have hr:‖Y s‖≠0:= norm_ne_zero_iff.mpr h0
  have he':deriv (fun t=>‖Y t‖) s = dot (Y s) u / ‖Y s‖:=by
    apply (eq_div_iff hr).mpr
    linarith
  rwa [he'] at hn
def coneRadius (x y:Vec):ℝ:= ‖x-y‖
def coneDir (x y:Vec):Vec:= (coneRadius x y)⁻¹•(x-y)
lemma coneDir_norm {x y:Vec} (h:x≠y):‖coneDir x y‖=1:=by
  have hr:0<‖x-y‖:= norm_pos_iff.mpr (sub_ne_zero.mpr h)
  simp [coneDir,coneRadius,normSmul,hr.ne']
lemma hasDerivAt_crad {Y:ℝ→ Vec} {u x:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h:x≠Y s) :
    HasDerivAt (coneRadius x ∘ Y) (-dot (coneDir x (Y s)) u) s:=by
  have hh:= hasDerivAt_norm_nonzero ((dConst s x).sub hY)
    (sub_ne_zero.mpr h)
  convert hh using 1
  · rfl
  · simp only [coneDir,coneRadius,dot_smul_left,zero_sub,Pi.sub_apply]
    simp only [dot,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
    ring
lemma hasDerivAt_eulerian_dir {Y:ℝ→ Vec} {u x:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h:x≠Y s) :
    HasDerivAt (coneDir x ∘ Y)
      ((coneRadius x (Y s))⁻¹ •
        (dot (coneDir x (Y s)) u•coneDir x (Y s)-u)) s:=by
  have hr:= hasDerivAt_crad hY h
  have hr0:coneRadius x (Y s)≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hh:= (hr.inv hr0).smul ((dConst s x).sub hY)
  convert hh using 1 <;> try rfl
  ext i
  simp only [coneDir,coneRadius,Function.comp_apply,Pi.inv_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,
      PiLp.sub_apply,PiLp.smul_apply,smulMul,zero_sub,dot_smul_left]
  ring
def eulerianG (r:ℝ) (n u:Vec):Vec:= (r*(1-dot n u))⁻¹•(n-u)
lemma hasDerivAt_eulerianG_space {r:ℝ→ ℝ} {n:ℝ→ Vec} {u:Vec} {s:ℝ}
    (hr:HasDerivAt r (-dot (n s) u) s)
    (hn:HasDerivAt n ((r s)⁻¹•(dot (n s) u•n s-u)) s)
    (hr0:r s≠0) (hd:1-dot (n s) u≠0) :
    HasDerivAt (fun t=>eulerianG (r t) (n t) u)
      (((1-dot u u)/((r s)^2*(1-dot (n s) u)^2))•(n s-u) -
        ((r s)^2)⁻¹•n s) s:=by
  have hd':= (dConst s (1:ℝ)).sub (hasDerivAt_dot hn (dConst s u))
  have hh:= ((hr.mul hd').inv (mul_ne_zero hr0 hd)).smul
    (hn.sub (dConst s u))
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smulMul,dot_smul_left,dot_sub_left,
      dot_zero_right_rvm,zero_add,subZero,zero_sub]
  field_simp
  ring
lemma hasDerivAt_eulerianG_vel {u:ℝ→ Vec} {b n:Vec} {r s:ℝ}
    (hu:HasDerivAt u b s) (hr:r≠0) (hd:1-dot n (u s)≠0) :
    HasDerivAt (fun t=>eulerianG r n (u t))
      ((r*(1-dot n (u s))^2)⁻¹ •
        ((dot n b)•(n-u s)-(1-dot n (u s))•b)) s:=by
  have hd':= (dConst s (1:ℝ)).sub (hasDerivAt_dot (dConst s n) hu)
  have hh:= (((dConst s r).mul hd').inv (mul_ne_zero hr hd)).smul
    ((dConst s n).sub hu)
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smulMul,dot_zero_left_rvm,zero_add,zero_mul,zero_sub]
  field_simp
  ring
lemma eulerian_ker_decomposition (r:ℝ) (n u b:Vec)
    (hr:r≠0) (hd:1-dot n u≠0) :
    (r^2)⁻¹•n +
      (((1-dot u u)/(r^2*(1-dot n u)^2))•(n-u)-(r^2)⁻¹•n) +
      (r*(1-dot n u)^2)⁻¹•((dot n b)•(n-u)-(1-dot n u)•b) =
      (1-dot n u)•physElecKer r n u b:=by
  ext i
  simp only [physElecKer,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smulMul]
  field_simp
  ring
lemma ret_tr_chain {f:Particle} {x y v u K:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y) :
    fderiv ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v) (u,K) =
      fderiv ℝ f (t-coneRadius x y,y,v) (dot (coneDir x y) u,u,K):=by
  let Y:ℝ→ Vec:= fun s=>y+s•u
  let V:ℝ→ Vec:= fun s=>v+s•K
  have hY:HasDerivAt Y u 0:=by
    have hh:= (dConst (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
    change HasDerivAt Y (0+(1:ℝ)•u) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hV:HasDerivAt V K 0:=by
    have hh:= (dConst (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const K)
    change HasDerivAt V (0+(1:ℝ)•K) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hr:= hasDerivAt_crad hY (by simpa [Y] using hxy)
  have hc:= ((dConst (0:ℝ) t).sub hr).prodMk (hY.prodMk hV)
  have hf':HasFDerivAt f (fderiv ℝ f (t-coneRadius x y,y,v))
      (t-coneRadius x (Y 0),Y 0,V 0):=by simpa only [Y,V,zero_smul,add_zero] using hf.hasFDerivAt
  have hh:= hf'.comp_hasDerivAt (0:ℝ) hc
  have hinner:DiffAt ℝ (fun z:Phase=>(t-coneRadius x z.1,z)) (y,v):=by
    refine ((daConst t).sub ?_).prodMk daId
    exact ((daConst x).sub differentiableAt_fst).norm ℝ (sub_ne_zero.mpr hxy)
  have houter:= hf.comp (f:= fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) hinner
  have ho':HasFDerivAt (fun z:Phase=>f (t-coneRadius x z.1,z))
      (fderiv ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v)) (Y 0,V 0):=by
    convert houter.hasFDerivAt using 1 <;> try rfl
    simp only [Y,V,zero_smul,add_zero]
  have hh':= ho'.comp_hasDerivAt (0:ℝ) (hY.prodMk hV)
  have he:= hh'.unique hh
  simpa only [Y,V,zero_smul,add_zero,zero_sub,neg_neg] using he
lemma ret_tr_ident {f:Particle} {x y v u K:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (heq:fderiv ℝ f (t-coneRadius x y,y,v) (1,u,K)=0) :
    fderiv ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v) (u,K) =
      -(1-dot (coneDir x y) u)*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0):=by
  rw [ret_tr_chain hf hxy]
  have hv:(dot (coneDir x y) u,u,K) =
      (1,u,K)-(1-dot (coneDir x y) u)•((1:ℝ),(0:Vec),(0:Vec)):=by
    ext <;> simp
  rw [hv,map_sub,map_smul,heq]
  simp only [smulMul,zero_sub,neg_mul]
lemma dot_grad_dir (g:Vec→ ℝ) (y w:Vec) :
    dot (gradient g y) w=fderiv ℝ g y w:=by
  rw [dot_comm,clm_sum_basis]
  simp only [dot,grad_apply,spPartial]
lemma divg_const_rvm (w y:Vec):divergence (fun _:Vec=>w) y=0:=by
  simp [divergence,spPartial]
lemma fderiv_phase_split {H:Type*} [NormGroup H] [NSpace ℝ H]
    {g:Phase→ H} {y v u K:Vec} (hg:DiffAt ℝ g (y,v)) :
    fderiv ℝ (fun z=>g (z,v)) y u+fderiv ℝ (fun w=>g (y,w)) v K =
      fderiv ℝ g (y,v) (u,K):=by
  have hiy:HasFDerivAt (fun z:Vec=>(z,v))
      ((ContinuousLinearMap.id ℝ Vec).prod (0:Vec →L[ℝ] Vec)) y :=
    (fdId y).prodMk (fdConst v y)
  have hiv:HasFDerivAt (fun w:Vec=>(y,w))
      ((0:Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) v :=
    (fdConst y v).prodMk (fdId v)
  have hy:= hg.hasFDerivAt.comp y hiy
  have hv:= hg.hasFDerivAt.comp v hiv
  have hy':fderiv ℝ (fun z=>g (z,v)) y u=fderiv ℝ g (y,v) (u,0):=by
    convert congrArg (fun L:Vec →L[ℝ] H=>L u) hy.fderiv using 1 <;> rfl
  have hv':fderiv ℝ (fun w=>g (y,w)) v K=fderiv ℝ g (y,v) (0,K):=by
    convert congrArg (fun L:Vec →L[ℝ] H=>L K) hv.fderiv using 1 <;> rfl
  rw [hy',hv']
  rw [← map_add]
  congr 1
  ext <;> simp
lemma phase_divg_tr {g:Phase→ ℝ} {K:Vec→ Vec} {y v u:Vec}
    (hg:DiffAt ℝ g (y,v)) (hK:DiffAt ℝ K v) :
    divergence (fun z=>g (z,v)•u) y+divergence (fun w=>g (y,w)•K w) v =
      fderiv ℝ g (y,v) (u,K v)+g (y,v)*divergence K v:=by
  have hy:DiffAt ℝ (fun z=>g (z,v)) y :=
    hg.comp (f:= fun z=>(z,v)) y (differentiableAt_id.prodMk (daConst v))
  have hv:DiffAt ℝ (fun w=>g (y,w)) v :=
    hg.comp (f:= fun w=>(y,w)) v ((daConst y).prodMk daId)
  rw [divg_smul hy (daConst u),divg_smul hv hK,
    divg_const_rvm,mul_zero,add_zero,dot_grad_dir,dot_grad_dir,
    ← add_assoc,fderiv_phase_split hg]
lemma hasDerivAt_line_rvm (y u:Vec) :
    HasDerivAt (fun s:ℝ=>y+s•u) u 0:=by
  have hh:= (dConst (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  change HasDerivAt (fun s:ℝ=>y+s•u) (0+(1:ℝ)•u) 0 at hh
  simpa only [zero_add,one_smul] using hh
lemma fderiv_of_line_rvm {H:Type*} [NormGroup H] [NSpace ℝ H]
    {g:Vec→ H} {y u:Vec} {w:H} (hg:DiffAt ℝ g y)
    (hc:HasDerivAt (fun s:ℝ=>g (y+s•u)) w 0):fderiv ℝ g y u=w:=by
  have h:HasFDerivAt g (fderiv ℝ g y) (y+(0:ℝ)•u):=by
    simpa only [zero_smul,add_zero] using hg.hasFDerivAt
  exact (h.comp_hasDerivAt 0 (hasDerivAt_line_rvm y u)).unique hc
lemma diffAt_crad {x y:Vec} (h:x≠y) :
    DiffAt ℝ (coneRadius x) y :=
  ((daConst x).sub daId).norm ℝ (sub_ne_zero.mpr h)
lemma diffAt_coneDir {x y:Vec} (h:x≠y) :
    DiffAt ℝ (coneDir x) y :=
  ((diffAt_crad h).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))).smul
    ((daConst x).sub daId)
lemma diffAt_eulerianG {H:Type*} [NormGroup H] [NSpace ℝ H]
    {r:H→ ℝ} {n u:H→ Vec} {s:H}
    (hr:DiffAt ℝ r s) (hn:DiffAt ℝ n s)
    (hu:DiffAt ℝ u s) (hr0:r s≠0) (hd:1-dot (n s) (u s)≠0) :
    DiffAt ℝ (fun z=>eulerianG (r z) (n z) (u z)) s:=by
  have hdot:DiffAt ℝ (fun z=>dot (n z) (u z)) s:=by
    simpa only [dot_eq_inner] using hn.inner ℝ hu
  exact ((hr.mul ((daConst (1:ℝ)).sub hdot)).inv
    (mul_ne_zero hr0 hd)).smul (hn.sub hu)
lemma fderiv_eulerianG_space {x y u:Vec} (hxy:x≠y)
    (hd:1-dot (coneDir x y) u≠0) :
    fderiv ℝ (fun z=>eulerianG (coneRadius x z) (coneDir x z) u) y u =
      ((1-dot u u)/((coneRadius x y)^2*(1-dot (coneDir x y) u)^2)) •
        (coneDir x y-u) - ((coneRadius x y)^2)⁻¹•coneDir x y:=by
  have hr0:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hg:= diffAt_eulerianG (diffAt_crad hxy)
    (diffAt_coneDir hxy) (daConst u) hr0 hd
  apply fderiv_of_line_rvm hg
  have hc:= hasDerivAt_line_rvm y u
  have hxy':x≠y+(0:ℝ)•u:=by simpa only [zero_smul,add_zero] using hxy
  have hh:= hasDerivAt_eulerianG_space
    (r:= fun s=>coneRadius x (y+s•u)) (n:= fun s=>coneDir x (y+s•u))
    (u:= u) (s:= 0) (hasDerivAt_crad hc hxy')
    (hasDerivAt_eulerian_dir hc hxy')
    (by simpa only [zero_smul,add_zero] using hr0)
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [Function.comp_apply,zero_smul,add_zero] using hh
lemma fderiv_eulerianG_vel {r:ℝ} {n v K:Vec} (hr:r≠0)
    (hd:1-dot n (velocity v)≠0) :
    fderiv ℝ (fun w=>eulerianG r n (velocity w)) v K =
      (r*(1-dot n (velocity v))^2)⁻¹ •
        ((dot n (fderiv ℝ velocity v K))•(n-velocity v)-
          (1-dot n (velocity v))•(fderiv ℝ velocity v K)):=by
  have hv:= (contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0)) v
  apply fderiv_of_line_rvm (diffAt_eulerianG
    (daConst r) (daConst n) hv hr hd)
  have hvel:= hasDerivAt_part_vel (hasDerivAt_line_rvm v K)
  have hh:= hasDerivAt_eulerianG_vel hvel hr
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [zero_smul,add_zero,fderiv_vel_apply] using hh
def retardedG (x:Vec) (z:Phase):Vec :=
  eulerianG (coneRadius x z.1) (coneDir x z.1) (velocity z.2)
lemma diffAt_retG {x y v:Vec} (hxy:x≠y) :
    DiffAt ℝ (retardedG x) (y,v):=by
  apply diffAt_eulerianG (r:= fun z:Phase=>coneRadius x z.1)
    (n:= fun z:Phase=>coneDir x z.1) (u:= fun z:Phase=>velocity z.2)
  · exact (diffAt_crad hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact (diffAt_coneDir hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact ((contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0)) v).comp
      (f:=Prod.snd) (y,v) differentiableAt_snd
  · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  · exact (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
lemma fderiv_retG {x y v K:Vec} (hxy:x≠y) :
    fderiv ℝ (retardedG x) (y,v) (velocity v,K) =
      (1-dot (coneDir x y) (velocity v)) •
        physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v K) - ((coneRadius x y)^2)⁻¹•coneDir x y:=by
  have hd:= (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  have hr:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [← fderiv_phase_split (diffAt_retG hxy)]
  change fderiv ℝ (fun z=>eulerianG (coneRadius x z) (coneDir x z) (velocity v)) y
    (velocity v)+fderiv ℝ (fun w=>eulerianG (coneRadius x y) (coneDir x y) (velocity w)) v K = _
  rw [fderiv_eulerianG_space hxy hd,fderiv_eulerianG_vel hr hd]
  have he:= eulerian_ker_decomposition (coneRadius x y) (coneDir x y)
    (velocity v) (fderiv ℝ velocity v K) hr hd
  exact eq_sub_of_add_eq (by simpa only [add_assoc,add_left_comm,add_comm] using he)
def retDens (f:Particle) (t:ℝ) (x:Vec) (z:Phase):ℝ :=
  f (t-coneRadius x z.1,z)
lemma diffAt_retDens {f:Particle} {x y v:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y) :
    DiffAt ℝ (retDens f t x) (y,v):=by
  have hi:DiffAt ℝ (fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) :=
    ((daConst t).sub ((diffAt_crad hxy).comp
      (f:=Prod.fst) (y,v) differentiableAt_fst)).prodMk daId
  exact hf.comp (f:= fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) hi
lemma fderiv_vec_comp_at {H:Type*} [NormGroup H] [NSpace ℝ H]
    {g:H→ Vec} {z e:H} (hg:DiffAt ℝ g z) (i:Fin 3) :
    fderiv ℝ (fun w=>g w i) z e=(fderiv ℝ g z e) i:=by
  have h:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp z hg.hasFDerivAt
  convert congrArg (fun L:H →L[ℝ] ℝ=>L e) h.fderiv using 1 <;> rfl
lemma retG_deficit_comp {x y v:Vec} (hxy:x≠y) (i:Fin 3) :
    (1-dot (coneDir x y) (velocity v))*retardedG x (y,v) i =
      (coneDir x y i-velocity v i)/coneRadius x y:=by
  have hr:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd:= (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  simp only [retardedG,eulerianG,PiLp.smul_apply,PiLp.sub_apply,smulMul]
  field_simp
lemma ret_elec_dens_ident {f:Particle} {x y v E B:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (heq:fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i:Fin 3) :
    ((coneRadius x y)^2)⁻¹*coneDir x y i*f (t-coneRadius x y,y,v) +
      (coneDir x y i-velocity v i)/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
        physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B)) i -
      divergence (fun z=>(retDens f t x (z,v)*retardedG x (z,v) i)•velocity v) y -
      divergence (fun w=>(retDens f t x (y,w)*retardedG x (y,w) i) •
        (E+cross (velocity w) B)) v:=by
  have hR:= diffAt_retDens hf hxy
  have hG:= diffAt_retG (v:=v) hxy
  have hGi:DiffAt ℝ (fun z:Phase=>retardedG x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp (y,v) hG
  have hK:= (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv:= phase_divg_tr (u:=velocity v) (hR.mul hGi) hK
  rw [divg_lorentz,mul_zero,add_zero,fderiv_mul hR hGi] at hdiv
  simp only [add_apply,smul_apply,smulMul] at hdiv
  rw [fderiv_vec_comp_at hG i,fderiv_retG hxy] at hdiv
  have htr:fderiv ℝ (retDens f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (coneDir x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    ret_tr_ident hf hxy heq
  rw [htr] at hdiv
  simp only [retDens,PiLp.sub_apply,PiLp.smul_apply,smulMul] at hdiv
  have hgd:= retG_deficit_comp (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0))*hgd
lemma fderiv_cross_apply {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F G:H→ Vec} {z e:H} (hF:DiffAt ℝ F z)
    (hG:DiffAt ℝ G z) :
    fderiv ℝ (fun w=>cross (F w) (G w)) z e =
      cross (fderiv ℝ F z e) (G z)+cross (F z) (fderiv ℝ G z e):=by
  have hi (A:H→ Vec) (hA:DiffAt ℝ A z) (i:Fin 3) :
      DiffAt ℝ (fun w=>A w i) z :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp z hA
  have hcross:DiffAt ℝ (fun w=>cross (F w) (G w)) z :=
    (contDiff_cross (k:=1)).differentiable (by simp) _ |>.comp z (hF.prodMk hG)
  have hmul (i j:Fin 3):DiffAt ℝ (fun w=>F w i*G w j) z :=
    (hi F hF i).mul (hi G hG j)
  have hp (i j:Fin 3):fderiv ℝ (fun w=>F w i*G w j-F w j*G w i) z e =
      (fderiv ℝ F z e) i*G z j-(fderiv ℝ F z e) j*G z i +
      (F z i*(fderiv ℝ G z e) j-F z j*(fderiv ℝ G z e) i):=by
    rw [fderiv_fun_sub (hmul i j) (hmul j i),
      fderiv_fun_mul (hi F hF i) (hi G hG j),fderiv_fun_mul (hi F hF j) (hi G hG i)]
    simp only [sub_apply,add_apply,smul_apply,smulMul,fderiv_vec_comp_at hF,
      fderiv_vec_comp_at hG]
    ring
  ext i
  rw [← fderiv_vec_comp_at hcross i]
  fin_cases i
  · exact hp 1 2
  · exact hp 2 0
  · exact hp 0 1
lemma fderiv_coneDir_apply {x y u:Vec} (hxy:x≠y) :
    fderiv ℝ (coneDir x) y u = (coneRadius x y)⁻¹ •
      (dot (coneDir x y) u•coneDir x y-u):=by
  apply fderiv_of_line_rvm (diffAt_coneDir hxy)
  have hh:= hasDerivAt_eulerian_dir (hasDerivAt_line_rvm y u)
    (by simpa only [zero_smul,add_zero] using hxy)
  convert hh using 1 <;> first | rfl | simp only [zero_smul,add_zero]
lemma eulerian_cross_dir {r:ℝ} {n u:Vec} (hr:r≠0)
    (hd:1-dot n u≠0) :
    cross (r⁻¹•(dot n u•n-u)) (eulerianG r n u) = (r^2)⁻¹•cross n u:=by
  ext i
  fin_cases i <;> dsimp [cross,eulerianG] <;> field_simp <;> ring
def retardedH (x:Vec) (z:Phase):Vec:= cross (coneDir x z.1) (retardedG x z)
lemma diffAt_retH {x y v:Vec} (hxy:x≠y) :
    DiffAt ℝ (retardedH x) (y,v):=by
  exact (contDiff_cross (k:=1)).differentiable (by simp) _ |>.comp
    (f:=fun z:Phase=>(coneDir x z.1,retardedG x z)) (y,v)
    (((diffAt_coneDir hxy).comp (f:=Prod.fst) (y,v)
      differentiableAt_fst).prodMk (diffAt_retG hxy))
lemma fderiv_retH {x y v K:Vec} (hxy:x≠y) :
    fderiv ℝ (retardedH x) (y,v) (velocity v,K) =
      (1-dot (coneDir x y) (velocity v))•cross (coneDir x y)
        (physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v K)) +
      ((coneRadius x y)^2)⁻¹•cross (coneDir x y) (velocity v):=by
  have hn:DiffAt ℝ (fun z:Phase=>coneDir x z.1) (y,v) :=
    (diffAt_coneDir hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  have he:fderiv ℝ (fun z:Phase=>coneDir x z.1) (y,v) (velocity v,K) =
      (coneRadius x y)⁻¹•(dot (coneDir x y) (velocity v)•coneDir x y-velocity v):=by
    have hfst:HasFDerivAt (Prod.fst:Phase→ Vec) (ContinuousLinearMap.fst ℝ Vec Vec) (y,v) :=
      hasFDerivAt_fst
    have hd:= (diffAt_coneDir hxy).hasFDerivAt.comp (y,v) hfst
    have hh:fderiv ℝ (fun z:Phase=>coneDir x z.1) (y,v) (velocity v,K) =
        fderiv ℝ (coneDir x) y (velocity v):=by
      convert congrArg (fun L:Phase →L[ℝ] Vec=>L (velocity v,K)) hd.fderiv using 1 <;> rfl
    rw [hh,fderiv_coneDir_apply hxy]
  change fderiv ℝ (fun z:Phase=>cross (coneDir x z.1) (retardedG x z)) (y,v) _ = _
  rw [fderiv_cross_apply hn (diffAt_retG hxy),he,
    fderiv_retG hxy]
  have hc:= eulerian_cross_dir
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  change cross _ (eulerianG _ _ _)+_=_
  change cross _ (eulerianG (coneRadius x y) (coneDir x y) (velocity v))+_=_
  change cross ((coneRadius x y)⁻¹•_) (eulerianG (coneRadius x y) _ _) = _ at hc
  rw [hc]
  ext i
  fin_cases i <;> dsimp [cross,coneRadius] <;> ring
lemma retH_deficit_comp {x y v:Vec} (hxy:x≠y) (i:Fin 3) :
    (1-dot (coneDir x y) (velocity v))*retardedH x (y,v) i =
      -(cross (coneDir x y) (velocity v)) i/coneRadius x y:=by
  have hr:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd:= (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  fin_cases i <;> dsimp [retardedH,retardedG,eulerianG,cross] <;> field_simp <;> ring
lemma ret_mag_dens_ident {f:Particle} {x y v E B:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (heq:fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i:Fin 3) :
    -((coneRadius x y)^2)⁻¹*cross (coneDir x y) (velocity v) i*f (t-coneRadius x y,y,v) -
      cross (coneDir x y) (velocity v) i/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
        cross (coneDir x y)
          (physElecKer (coneRadius x y) (coneDir x y) (velocity v)
            (fderiv ℝ velocity v (E+cross (velocity v) B))) i -
      divergence (fun z=>(retDens f t x (z,v)*retardedH x (z,v) i)•velocity v) y -
      divergence (fun w=>(retDens f t x (y,w)*retardedH x (y,w) i) •
        (E+cross (velocity w) B)) v:=by
  have hR:= diffAt_retDens hf hxy
  have hH:= diffAt_retH (v:=v) hxy
  have hHi:DiffAt ℝ (fun z:Phase=>retardedH x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp (y,v) hH
  have hK:= (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv:= phase_divg_tr (u:=velocity v) (hR.mul hHi) hK
  rw [divg_lorentz,mul_zero,add_zero,fderiv_mul hR hHi] at hdiv
  simp only [add_apply,smul_apply,smulMul] at hdiv
  rw [fderiv_vec_comp_at hH i,fderiv_retH hxy] at hdiv
  have htr:fderiv ℝ (retDens f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (coneDir x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    ret_tr_ident hf hxy heq
  rw [htr] at hdiv
  simp only [retDens,PiLp.add_apply,PiLp.smul_apply,smulMul] at hdiv
  have hhd:= retH_deficit_comp (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0))*hhd
def holeCutoff (ε:ℝ) (x:Vec):ℝ:= 1-ballCutoff (ε/2) (ε^2/8) x
lemma contDiff_holeCutoff (ε:ℝ) {k:ℕ∞}:CD ℝ k (holeCutoff ε) :=
  contDiff_const.sub (contDiff_ballCutoff _ _)
lemma holeCutoff_zero {ε:ℝ} (hε:0<ε) {x:Vec} (hx:‖x‖<ε/4) :
    holeCutoff ε x=0:=by
  rw [holeCutoff,ballCutoff,Real.smoothTransition.one_of_one_le,sub_self]
  apply (le_div_iff₀ (by positivity:0<ε^2/8)).mpr
  nlinarith [sq_nonneg (ε/4-‖x‖),norm0 x]
lemma holeCutoff_one {ε:ℝ} (hε:0<ε) {x:Vec} (hx:ε/2≤‖x‖) :
    holeCutoff ε x=1:=by
  rw [holeCutoff,ballCutoff,Real.smoothTransition.zero_of_nonpos,subZero]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [sq_nonneg (‖x‖-ε/2)]
lemma holeCutoff_eventually_one {ε:ℝ} (hε:0<ε) {x:Vec} (hx:ε/2<‖x‖) :
    holeCutoff ε =ᶠ[𝓝 x] (fun _=>1):=by
  have hn:{y:Vec | ε/2<‖y‖}∈𝓝 x :=
    (isOpen_lt cConst continuous_norm).mem_nhds hx
  filter_upwards [hn] with y hy
  exact holeCutoff_one hε hy.le
lemma contDiff_holeCutoff_smul {ε:ℝ} {F:Vec→ Vec} (hε:0<ε)
    (hF:∀ x≠0,CDAt ℝ 1 F x) :
    CD ℝ 1 (fun x=>holeCutoff ε x•F x):=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    have he:(fun x=>holeCutoff ε x•F x) =ᶠ[𝓝 (0:Vec)] (fun _=>0):=by
      filter_upwards [ball_mem_nhds (0:Vec) (by positivity:0<ε/4)] with y hy
      rw [holeCutoff_zero hε (by simpa only [mem_ball_zero_iff] using hy),zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiff_holeCutoff ε).contDiffAt.smul (hF x hx)
lemma divg_congr_eventually {F G:Vec→ Vec} {x:Vec} (h:F =ᶠ[𝓝 x] G) :
    divergence F x=divergence G x:=by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i))
    ((h.fun_comp (fun w:Vec=>w i)).fderiv_eq (𝕜:=ℝ))
lemma divg_holeCutoff {ε:ℝ} {F:Vec→ Vec} {x:Vec} (hε:0<ε)
    (hx:ε/2<‖x‖) :
    divergence (fun z=>holeCutoff ε z•F z) x = divergence F x:=by
  apply divg_congr_eventually
  filter_upwards [holeCutoff_eventually_one hε hx] with y hy
  rw [hy,one_smul]
lemma divg_annulus {ε R:ℝ} (hε:0<ε) (hεR:ε≤R) {F:Vec→ Vec}
    (hF:∀ x≠0,CDAt ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ) -
      (∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ):=by
  let G:Vec→ Vec:= fun x=>holeCutoff ε x•F x
  have hG:= contDiff_holeCutoff_smul hε hF
  have hD:Cont (divergence G):= cont_divg hG
  have hi:IntegrableOn (divergence G) (ball (0:Vec) R) :=
    (hD.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall
  have hd:(∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ x in ball (0:Vec) R,divergence G x) - (∫ x in ball (0:Vec) ε,divergence G x):=by
    rw [← setIntegral_sdiff measurableSet_ball hi (ball_subset_ball hεR)]
    apply setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
    intro x hx
    apply (divg_holeCutoff hε _).symm
    have hh:ε≤‖x‖:=by simpa only [mem_ball_zero_iff,not_lt] using hx.2
    linarith
  rw [hd,divg_ball (hε.trans_le hεR) hG,divg_ball hε hG]
  have hval (c:ℝ) (hc:ε≤c) (n:Sphere):G (c•n.1)=F (c•n.1):=by
    dsimp [G]
    rw [holeCutoff_one hε,one_smul]
    have hn:‖n.1‖=1:= sph_norm n
    rw [normSmul,Real.norm_of_nonneg (hε.le.trans hc),hn,mul_one]
    linarith
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with n
  · change R^2*dot n.1 (G (R•n.1)) = _
    rw [hval R hεR]
  · change ε^2*dot n.1 (G (ε•n.1)) = _
    rw [hval ε le_rfl]
section
lemma contDiff_dot_pair {k:ℕ∞ω} :
    CD ℝ k (fun z:Vec×Vec=>dot z.1 z.2):=by
  unfold dot
  fun_prop
lemma contDiff_eulerianG_vel {k:ℕ∞ω} {r:ℝ} {n:Vec}
    (hr:r≠0) (hn:‖n‖=1) :
    CD ℝ k (fun v=>eulerianG r n (velocity v)):=by
  have hd:CD ℝ k (fun v=>1-dot n (velocity v)) :=
    contDiff_const.sub (contDiff_dot_pair.comp (contDiff_const.prodMk contDiff_vel))
  exact ((contDiff_const.mul hd).inv (fun v=>mul_ne_zero hr (cone_denom_pos v n hn).ne')).smul
    (contDiff_const.sub contDiff_vel)
lemma contDiff_retG_vel {k:ℕ∞ω} {x y:Vec} (hxy:x≠y) :
    CD ℝ k (fun v=>retardedG x (y,v)):=by
  change CD ℝ k (fun v=>eulerianG (coneRadius x y) (coneDir x y) (velocity v))
  have hr:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  exact contDiff_eulerianG_vel hr (coneDir_norm hxy)
lemma contDiff_part_vel_profile {s:Solution} {t:ℝ} (ht:0≤t) (x:Vec)
    (hf:CDOn ℝ 1 s.f partHalfSpace) :
    CD ℝ 1 (fun v=>s.f (t,x,v)):=by
  apply contDiffOn_univ.mp
  exact hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    (fun _ _=>ht)
lemma cptSupp_part_vel_profile {s:Solution} {t:ℝ} (ht:0≤t) (x:Vec)
    (hc:CptOnFinHors s) :
    CptSupp (fun v=>s.f (t,x,v)):=by
  obtain ⟨K,hK,hz⟩:= hc t ht
  apply cptSupp_of_zero_off (hK.image cSnd)
  intro v hv
  by_contra hne
  exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hne),rfl⟩
lemma integ_divg_cpt {F:Vec→ Vec}
    (hF:CD ℝ 1 F) (hc:CptSupp F):Integrable (divergence F):=by
  apply (cont_divg hF).integrable_of_hasCompactSupport
  change CptSupp (∑ i:Fin 3,fun x=>spPartial (fun y=>F y i) x i)
  apply HasCompactSupport.finset_sum
  intro i _
  exact (hc.comp_left (g:=fun v:Vec=>v i) (by simp)).fderiv_apply ℝ (basis i)
lemma divg_intg_unif_supp
    {U:Set Vec} {K:Set Vec} {F:Phase→ Vec} {y:Vec}
    (hU:IsOpen U) (hK:IsCompact K) (hy:y∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hz:∀ x∈U,∀ v ∉ K,F (x,v)=0) :
    Integrable (fun v:Vec=>divergence (fun z=>F (z,v)) y) ∧
    divergence (fun z=>∫ v:Vec,F (z,v)) y =
      ∫ v:Vec,divergence (fun z=>F (z,v)) y:=by
  have hdiff (v:Vec):DiffAt ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  have hi:= (hasFDerivAt_intg_unif_supp hU hK hy hF hz).differentiableAt
  have hc:Cont (fun v:Vec=>fderiv ℝ F (y,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk cId) (fun _=>⟨hy,mem_univ _⟩)
  have hcs:= cptSupp_param_fderiv hU hK hy hz
  have hint (i:Fin 3):Integrable (fun v:Vec=>fderiv ℝ F (y,v) (basis i,0)) :=
    (hc.clm_apply cConst).integrable_of_hasCompactSupport
      (hcs.comp_left (g:=fun L:Phase →L[ℝ] Vec=>L (basis i,0)) (by simp))
  have hinti (i:Fin 3):Integrable (fun v:Vec=>(fderiv ℝ F (y,v) (basis i,0)) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp (hint i)
  have hslice (v e:Vec):fderiv ℝ (fun z=>F (z,v)) y e = fderiv ℝ F (y,v) (e,0):=by
    have hm:HasFDerivAt (fun z:Vec=>(z,v))
        ((ContinuousLinearMap.id ℝ Vec).prod 0) y :=
      (fdId y).prodMk (fdConst v y)
    have hh:= (hdiff v).hasFDerivAt.comp (f:=fun z:Vec=>(z,v)) y hm
    convert congrArg (fun L:Vec →L[ℝ] Vec=>L e) hh.fderiv using 1 <;> rfl
  have he (v:Vec):divergence (fun z=>F (z,v)) y = ∑ i:Fin 3,(fderiv ℝ F (y,v) (basis i,0)) i:=by
    unfold divergence spPartial
    have hd:DiffAt ℝ (fun z=>F (z,v)) y:= (hdiff v).comp y (differentiableAt_id.prodMk (daConst v))
    simp_rw [fderiv_vec_comp_at (show DiffAt ℝ (fun z=>F (z,v)) y from hd),hslice]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _=>hinti i),?_⟩
  unfold divergence spPartial
  simp_rw [fderiv_vec_comp_at hi,fderiv_intg_unif_supp_apply hU hK hy hF hz,intg_vec_apply (hint _)]
  rw [integral_finset_sum _ (fun i _=>hinti i)]
lemma contDiffAt_crad {k:ℕ∞ω} {x y:Vec} (hxy:x≠y) :
    CDAt ℝ k (coneRadius x) y :=
  (contDiffAt_const.sub contDiffAt_id).norm ℝ (sub_ne_zero.mpr hxy)
lemma contDiffAt_coneDir {k:ℕ∞ω} {x y:Vec} (hxy:x≠y) :
    CDAt ℝ k (coneDir x) y :=
  ((contDiffAt_crad hxy).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))).smul
    (contDiffAt_const.sub contDiffAt_id)
lemma contDiffAt_retG {k:ℕ∞ω} {x y v:Vec} (hxy:x≠y) :
    CDAt ℝ k (retardedG x) (y,v):=by
  have hr:CDAt ℝ k (fun z:Phase=>coneRadius x z.1) (y,v) :=
    (contDiffAt_crad (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn:CDAt ℝ k (fun z:Phase=>coneDir x z.1) (y,v) :=
    (contDiffAt_coneDir (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu:CDAt ℝ k (fun z:Phase=>velocity z.2) (y,v) :=
    contDiff_vel.contDiffAt.comp (y,v) contDiffAt_snd
  have hd:CDAt ℝ k (fun z:Phase=>1-dot (coneDir x z.1) (velocity z.2)) (y,v) :=
    contDiffAt_const.sub (contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk hu))
  exact ((hr.mul hd).inv (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne')).smul (hn.sub hu)
lemma contDiffAt_retH {k:ℕ∞ω} {x y v:Vec} (hxy:x≠y) :
    CDAt ℝ k (retardedH x) (y,v) :=
  contDiff_cross.contDiffAt.comp (y,v)
    (((contDiffAt_coneDir (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst).prodMk
      (contDiffAt_retG hxy))
lemma contDiffAt_retDens {k:ℕ∞ω} {f:Particle} {x y v:Vec} {t:ℝ}
    (hf:CDAt ℝ k f (t-coneRadius x y,y,v)) (hxy:x≠y) :
    CDAt ℝ k (retDens f t x) (y,v):=by
  have hr:CDAt ℝ k (fun z:Phase=>coneRadius x z.1) (y,v) :=
    (contDiffAt_crad (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hm:CDAt ℝ k (fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) :=
    ((cdaConst (c:=t)).sub hr).prodMk contDiffAt_id
  exact hf.comp (f:=fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) hm
lemma part_contDiffAt_pos {k:ℕ∞ω} {f:Particle}
    (hf:CDOn ℝ k f partHalfSpace) {t:ℝ} (ht:0<t) (x v:Vec) :
    CDAt ℝ k f (t,x,v):=by
  have hn:partHalfSpace∈𝓝 (t,x,v) :=
    mem_of_superset ((isOpen_lt cConst
      (cFst:Cont (Prod.fst:ℝ×Phase→ ℝ))).mem_nhds ht)
      (fun z hz=>show 0≤z.1 from hz.le)
  exact (hf _ ht.le).contDiffAt hn
def retSpaceDomain (t:ℝ) (x:Vec):Set Vec :=
  {y | x≠y ∧ 0<t-coneRadius x y}
lemma isOpen_retSpaceDomain (t:ℝ) (x:Vec):IsOpen (retSpaceDomain t x):=by
  have h₁:IsOpen {y:Vec | y≠x}:= isOpen_ne
  have h₂:IsOpen {y:Vec | 0<t-coneRadius x y} :=
    isOpen_lt cConst (continuous_const.sub ((continuous_const.sub cId).norm))
  convert h₁.inter h₂ using 1
  ext y
  simp only [retSpaceDomain,mem_ofPred_eq,mem_inter_iff,ne_comm]
lemma ret_local_data {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hc:CptOnFinHors s) {t:ℝ} (ht:0≤t) (x:Vec) :
    ∃ K:Set Vec,IsCompact K ∧
      CDOn ℝ 1 (retDens s.f t x) (retSpaceDomain t x ×ˢ univ) ∧
      ∀ y∈retSpaceDomain t x,∀ v ∉ K,retDens s.f t x (y,v)=0:=by
  obtain ⟨K,hK,hz⟩:= hc t ht
  refine ⟨Prod.snd '' K,hK.image cSnd,?_,?_⟩
  · intro z hz
    exact (contDiffAt_retDens
      (part_contDiffAt_pos hf hz.1.2 z.1 z.2) hz.1.1).contDiffWithinAt
  · intro y hy v hv
    by_contra hne
    have htime:t-coneRadius x y∈Icc 0 t :=
      ⟨hy.2.le,sub_le_self _ (norm0 _)⟩
    exact hv ⟨(y,v),hz _ htime (subset_tsupport _ hne),rfl⟩
lemma cls_ret_flux_calculus {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0<t-coneRadius x y)
    {G:Phase→ ℝ}
    (hG:∀ z∈retSpaceDomain t x,∀ v,CDAt ℝ 1 G (z,v)) :
    Integrable (fun v:Vec=>divergence
      (fun z=>(retDens s.f t x (z,v)*G (z,v))•velocity v) y) ∧
    divergence (fun z=>∫ v:Vec,(retDens s.f t x (z,v)*G (z,v))•velocity v) y =
      ∫ v:Vec,divergence (fun z=>(retDens s.f t x (z,v)*G (z,v))•velocity v) y:=by
  have ht0:0≤t:=by have hr:= norm0 (x-y); change 0<t-‖x-y‖ at ht; linarith
  obtain ⟨K,hK,hF,hz⟩:= ret_local_data hf hc ht0 x
  have hG':CDOn ℝ 1 G (retSpaceDomain t x ×ˢ univ) :=
    fun z hz=>(hG z.1 hz.1 z.2).contDiffWithinAt
  have hcF:CDOn ℝ 1
      (fun z:Phase=>(retDens s.f t x z*G z)•velocity z.2)
      (retSpaceDomain t x ×ˢ univ) :=
    (hF.mul hG').smul ((contDiff_vel.comp cdSnd).contDiffOn)
  have hzero:∀ z∈retSpaceDomain t x,∀ v ∉ K,
      (retDens s.f t x (z,v)*G (z,v))•velocity v=0:=by
    intro z hz' v hv
    rw [hz z hz' v hv,zero_mul,zero_smul]
  have hU:= isOpen_retSpaceDomain t x
  have hy:y∈retSpaceDomain t x:= ⟨hxy,ht⟩
  exact divg_intg_unif_supp
    (F:= fun z:Phase=>(retDens s.f t x z*G z)•velocity z.2)
    hU hK hy hcF hzero
lemma cont_physElecKer_vel {r:ℝ} {n:Vec}
    (hr:r≠0) (hn:‖n‖=1) (E B:Vec) :
    Cont (fun v=>physElecKer r n (velocity v)
      (fderiv ℝ velocity v (E+cross (velocity v) B))):=by
  have hu:Cont velocity:= (contDiff_vel (k:=1)).continuous
  have hb:Cont (fun v=>fderiv ℝ velocity v (E+cross (velocity v) B)) :=
    ((contDiff_vel (k:=1)).continuous_fderiv (by simp)).clm_apply
      (contDiff_lorentz (k:=1) E B).continuous
  have hd:Cont (fun v=>1-dot n (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hd0 (v:Vec):1-dot n (velocity v)≠0:= (cone_denom_pos v n hn).ne'
  have hnum:Cont (fun v=>1-dot (velocity v) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hu.prodMk hu))
  have hnb:Cont (fun v=>dot n (fderiv ℝ velocity v (E+cross (velocity v) B))) :=
    (contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hb)
  exact ((hnum.div (continuous_const.mul (hd.pow 3)) (fun v=>mul_ne_zero (pow_ne_zero 2 hr)
      (pow_ne_zero 3 (hd0 v)))).smul (continuous_const.sub hu)).add
    (((continuous_const.mul (hd.pow 3)).inv₀ (fun v=>mul_ne_zero hr (pow_ne_zero 3 (hd0 v)))).smul
      ((hnb.smul (continuous_const.sub hu)).sub (hd.smul hb)))
lemma cls_ret_intg_ident {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0<t-coneRadius x y)
    {G:Phase→ ℝ} {C L:Vec→ ℝ}
    (hG:∀ z∈retSpaceDomain t x,∀ v,CDAt ℝ 1 G (z,v))
    (hC:Cont C)
    (heq:∀ v,L v = retDens s.f t x (y,v)*C v -
      divergence (fun z=>(retDens s.f t x (z,v)*G (z,v))•velocity v) y -
      divergence (fun w=>(retDens s.f t x (y,w)*G (y,w)) •
        (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) v) :
    (∫ v:Vec,L v) = (∫ v:Vec,retDens s.f t x (y,v)*C v) -
      divergence (fun z=>∫ v:Vec,(retDens s.f t x (z,v)*G (z,v))•velocity v) y:=by
  have hfp:= contDiff_part_vel_profile ht.le y hf
  have hfcp:= cptSupp_part_vel_profile ht.le y hc
  have hGp:CD ℝ 1 (fun v=>G (y,v)):=by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hG y ⟨hxy,ht⟩ v).comp (f:=fun w:Vec=>(y,w)) v
      (contDiffAt_const.prodMk contDiffAt_id)
  have hcv:Integrable (fun v:Vec=>retDens s.f t x (y,v)*C v) :=
    (hfp.continuous.mul hC).integrable_of_hasCompactSupport hfcp.mul_right
  obtain ⟨hsi,hse⟩:= cls_ret_flux_calculus hf hc hxy ht hG
  have hvg:CD ℝ 1 (fun w=>(retDens s.f t x (y,w)*G (y,w)) •
      (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) :=
    (hfp.mul hGp).smul (contDiff_lorentz _ _)
  have hvcp:CptSupp (fun w=>(retDens s.f t x (y,w)*G (y,w)) •
      (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) :=
    hfcp.mul_right.smul_right
  have hsub:= integral_sub (hcv.sub hsi) (integ_divg_cpt hvg hvcp)
  have hsub':= integral_sub hcv hsi
  simp only [Pi.sub_apply] at hsub hsub'
  simp_rw [heq]
  rw [hsub,hsub',intg_divg_zero hvg hvcp,subZero,hse]
lemma ballCutoff_one {R ε:ℝ} (hε:0<ε) {x:Vec}
    (hx:ε≤R^2-‖x‖^2):ballCutoff R ε x=1:=by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ hε).mpr (by simpa using hx)
lemma ballCutoff_eventually_one {R ε:ℝ} (hε:0<ε) {x:Vec}
    (hx:ε<R^2-‖x‖^2):ballCutoff R ε =ᶠ[𝓝 x] (fun _=>1):=by
  filter_upwards [(isOpen_lt cConst (continuous_const.sub (continuous_norm.pow 2))).mem_nhds hx]
    with y hy
  exact ballCutoff_one hε hy.le
lemma divg_annulus_local {ε R T:ℝ} (hε:0<ε) (hεR:ε≤R) (hRT:R<T)
    {F:Vec→ Vec} (hF:∀ x,0<‖x‖→ ‖x‖<T→ CDAt ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ) -
      (∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ):=by
  let C:= (R+T)/2
  let δ:= C^2-R^2
  have hR:0<R:= hε.trans_le hεR
  have hRC:R<C:=by dsimp [C]; linarith
  have hCT:C<T:=by dsimp [C]; linarith
  have hC:0<C:= hR.trans hRC
  have hδ:0<δ:=by dsimp [δ]; nlinarith
  let G:Vec→ Vec:= fun x=>ballCutoff C δ x•F x
  have hG:∀ x≠0,CDAt ℝ 1 G x:=by
    intro x hx
    by_cases hxt:‖x‖<T
    · exact (contDiff_ballCutoff C δ).contDiffAt.smul (hF x (norm_pos_iff.mpr hx) hxt)
    · have hcx:C<‖x‖:= hCT.trans_le (not_lt.mp hxt)
      have he:G =ᶠ[𝓝 x] (fun _=>0):=by
        filter_upwards [(isOpen_lt cConst continuous_norm).mem_nhds hcx] with y hy
        dsimp [G]
        rw [ballCutoff_zero hC.le hδ (by simpa only [mem_closedBall_zero_iff,not_le] using hy),zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hD:∀ x∈ball (0:Vec) R,divergence G x=divergence F x:=by
    intro x hx
    have hxR:‖x‖<R:=by simpa only [mem_ball_zero_iff] using hx
    apply divg_congr_eventually
    filter_upwards [ballCutoff_eventually_one hδ (show δ<C^2-‖x‖^2 by
      dsimp [δ]; nlinarith [norm0 x])] with y hy
    dsimp [G]
    rw [hy,one_smul]
  have hV (c:ℝ) (hc:0≤c) (hcR:c≤R) (n:Sphere):G (c•n.1)=F (c•n.1):=by
    have hn:‖c•n.1‖=c:=by rw [normSmul,Real.norm_of_nonneg hc,sph_norm,mul_one]
    dsimp [G]
    rw [ballCutoff_one hδ (by rw [hn]; dsimp [δ]; nlinarith),one_smul]
  rw [setIntegral_congr_fun (g:=divergence G) (measurableSet_ball.diff measurableSet_ball)
    (fun x hx=>(hD x hx.1).symm),divg_annulus hε hεR hG]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with n
  · rw [hV R hR.le le_rfl]
  · rw [hV ε hε.le hεR]
lemma intg_annulus_tendsto {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {R:ℝ} (hF:IntegrableOn F (ball (0:Vec) R)) :
    Tendsto (fun ε:ℝ=>∫ x in ball (0:Vec) R \ ball (0:Vec) ε,F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in ball (0:Vec) R,F x)):=by
  have ht:Tendsto (fun ε:ℝ=>∫ x in ball (0:Vec) R,
      (ball (0:Vec) ε)ᶜ.indicator F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R,F x)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖F x‖)
    · exact Eventually.of_forall (fun ε=>hF.aestronglyMeasurable.indicator measurableSet_ball.compl)
    · exact Eventually.of_forall (fun ε=>ae_of_all _ (fun x=>norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Vec))] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hx)] with ε hε
      symm
      exact indicator_of_mem (show x∈(ball (0:Vec) ε)ᶜ by
        simp only [mem_compl_iff,mem_ball_zero_iff]; exact not_lt_of_ge hε.2.le) F
  simpa only [setIntegral_indicator measurableSet_ball.compl,sdiff_eq_compl_inter,inter_comm] using ht
lemma divg_ball_singular {R T:ℝ} (hR:0<R) (hRT:R<T)
    {F:Vec→ Vec} (hF:∀ x,0<‖x‖→ ‖x‖<T→ CDAt ℝ 1 F x)
    (hi:IntegrableOn (divergence F) (ball (0:Vec) R))
    (hzero:Tendsto (fun ε:ℝ=>∫ n:Sphere,
      ε^2*dot n.1 (F (ε•n.1)) ∂surfμ) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (∫ x in ball (0:Vec) R,divergence F x) =
      ∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ:=by
  have he:(fun ε:ℝ=>∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =ᶠ[𝓝[>] 0]
      (fun ε=>(∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ) -
        (∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ)):=by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact divg_annulus_local hε.1 hε.2.le hRT hF
  apply tendsto_nhds_unique (intg_annulus_tendsto hi)
  simpa only [subZero] using (tendsto_const_nhds.sub hzero).congr' he.symm
end
def coneSpCoeff (x y v e:Vec):ℝ :=
  dot (coneDir x y) e/(1-dot (coneDir x y) (velocity v))
def coneSpLift (x y v e:Vec):Vec :=
  e+coneSpCoeff x y v e•velocity v
lemma coneSpCoeff_ident {x y:Vec} (hxy:x≠y) (v e:Vec) :
    dot (coneDir x y) (coneSpLift x y v e)=coneSpCoeff x y v e:=by
  have hd:= (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  simp only [coneSpLift,dot_add_right,dot_smul_right,coneSpCoeff]
  field_simp
  ring
lemma ret_sp_division {f:Particle} {x y v K e:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (heq:fderiv ℝ f (t-coneRadius x y,y,v) (1,velocity v,K)=0) :
    fderiv ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v)
      (coneSpLift x y v e,coneSpCoeff x y v e•K)=
    fderiv ℝ f (t-coneRadius x y,y,v) (0,e,0):=by
  rw [ret_tr_chain hf hxy,coneSpCoeff_ident hxy]
  have hv:(coneSpCoeff x y v e,coneSpLift x y v e,
      coneSpCoeff x y v e•K) =
      ((0:ℝ),e,(0:Vec))+coneSpCoeff x y v e•((1:ℝ),velocity v,K):=by
    ext <;> simp [coneSpLift]
  rw [hv,map_add,map_smul,heq,smul_zero,add_zero]
lemma phase_divg_split {g:Phase→ ℝ} {W V:Phase→ Vec} {y v:Vec}
    (hg:DiffAt ℝ g (y,v))
    (hW:DiffAt ℝ W (y,v)) (hV:DiffAt ℝ V (y,v)) :
    divergence (fun z=>g (z,v)•W (z,v)) y+
      divergence (fun w=>g (y,w)•V (y,w)) v =
      fderiv ℝ g (y,v) (W (y,v),V (y,v))+
      g (y,v)*(divergence (fun z=>W (z,v)) y+divergence (fun w=>V (y,w)) v):=by
  have hy:DiffAt ℝ (fun z:Vec=>(z,v)) y :=
    differentiableAt_id.prodMk (daConst v)
  have hv:DiffAt ℝ (fun w:Vec=>(y,w)) v :=
    (daConst y).prodMk daId
  have hgy:DiffAt ℝ (fun z=>g (z,v)) y:= hg.comp y hy
  have hWy:DiffAt ℝ (fun z=>W (z,v)) y:= hW.comp y hy
  have hgv:DiffAt ℝ (fun w=>g (y,w)) v:= hg.comp v hv
  have hVv:DiffAt ℝ (fun w=>V (y,w)) v:= hV.comp v hv
  rw [divg_smul hgy hWy,
    divg_smul hgv hVv,
    dot_grad_dir,dot_grad_dir]
  rw [←fderiv_phase_split hg]
  ring
lemma diffAt_coneSpCoeff {x y v e:Vec} (hxy:x≠y) :
    DiffAt ℝ (fun z:Phase=>coneSpCoeff x z.1 z.2 e) (y,v):=by
  have hn:DiffAt ℝ (fun z:Phase=>coneDir x z.1) (y,v) :=
    (diffAt_coneDir hxy).comp (f:=fun z:Phase=>z.1) (y,v) differentiableAt_fst
  have hu:DiffAt ℝ (fun z:Phase=>velocity z.2) (y,v) :=
    (contDiff_vel.differentiable (by simp:(∞:ℕ∞ω)≠0) v).comp
      (f:=fun z:Phase=>z.2) (y,v) differentiableAt_snd
  have he:DiffAt ℝ (fun z:Phase=>dot (coneDir x z.1) e) (y,v):=by
    simpa only [dot_eq_inner] using hn.inner ℝ (daConst e)
  have hd:DiffAt ℝ (fun z:Phase=>1-dot (coneDir x z.1) (velocity z.2)) (y,v):=by
    exact (daConst (1:ℝ)).sub (by simpa only [dot_eq_inner] using hn.inner ℝ hu)
  change DiffAt ℝ (fun z:Phase=>dot (coneDir x z.1) e /
    (1-dot (coneDir x z.1) (velocity z.2))) (y,v)
  exact he.mul (hd.inv (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne')
lemma ret_sp_divg {f:Particle} {K:Phase→ Vec} {k:Phase→ ℝ}
    {x y v e:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (hK:DiffAt ℝ K (y,v)) (hk:DiffAt ℝ k (y,v))
    (heq:fderiv ℝ f (t-coneRadius x y,y,v) (1,velocity v,K (y,v))=0) :
    k (y,v)*fderiv ℝ f (t-coneRadius x y,y,v) (0,e,0)=
      divergence (fun z=>(f (t-coneRadius x z,z,v)*k (z,v))•coneSpLift x z v e) y+
      divergence (fun w=>(f (t-coneRadius x y,y,w)*k (y,w)) •
        (coneSpCoeff x y w e•K (y,w))) v-
      f (t-coneRadius x y,y,v)*
        (divergence (fun z=>k (z,v)•coneSpLift x z v e) y+
          divergence (fun w=>k (y,w)•(coneSpCoeff x y w e•K (y,w))) v):=by
  have hi:DiffAt ℝ (fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) :=
    ((daConst t).sub
      ((diffAt_crad hxy).comp (f:=fun z:Phase=>z.1) (y,v) differentiableAt_fst)).prodMk daId
  have hg:DiffAt ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v) :=
    hf.comp (f:=fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) hi
  have hc:= diffAt_coneSpCoeff (v:=v) (e:=e) hxy
  have hu:DiffAt ℝ (fun z:Phase=>velocity z.2) (y,v) :=
    (contDiff_vel.differentiable (by simp:(∞:ℕ∞ω)≠0) v).comp
      (f:=fun z:Phase=>z.2) (y,v) differentiableAt_snd
  have hW:DiffAt ℝ (fun z:Phase=>k z•coneSpLift x z.1 z.2 e) (y,v) :=
    hk.smul ((daConst e).add (hc.smul hu))
  have hV:DiffAt ℝ (fun z:Phase=>k z •
      (coneSpCoeff x z.1 z.2 e•K z)) (y,v):= hk.smul (hc.smul hK)
  have hh:= phase_divg_split hg hW hV
  dsimp only at hh
  have hp:(k (y,v)•coneSpLift x y v e,
      k (y,v)•(coneSpCoeff x y v e•K (y,v))) =
      k (y,v)•(coneSpLift x y v e,coneSpCoeff x y v e•K (y,v)):= rfl
  rw [hp,map_smul,ret_sp_division hf hxy heq] at hh
  simp only [smulMul] at hh
  simpa only [←smul_smul,smulMul] using (eq_sub_iff_add_eq.mpr hh.symm)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma sph_flux_norm_le {F:Vec→ Vec} {ε C:ℝ} (hε:0<ε)
    (hF:∀ z:Vec,‖z‖=ε→ ‖F z‖≤C/ε) :
    ‖∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ‖≤ C*ε*(4*Real.pi):=by
  have hb (n:Sphere):‖ε^2*dot n.1 (F (ε•n.1))‖≤C*ε:=by
    have hn:‖ε•n.1‖=ε:=by rw [normSmul,Real.norm_of_nonneg hε.le,sph_norm,mul_one]
    have hd:‖dot n.1 (F (ε•n.1))‖≤C/ε:=by
      calc
        _≤ ‖n.1‖*‖F (ε•n.1)‖:=by
          simpa only [dot_eq_inner,Real.norm_eq_abs] using abs_real_inner_le_norm (n.1:Vec) (F (ε•n.1))
        _≤ C/ε:=by rw [sph_norm,one_mul]; exact hF _ hn
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg ε)]
    calc
      ε^2*‖dot n.1 (F (ε•n.1))‖≤ε^2*(C/ε):= mulLeft hd (sq_nonneg ε)
      _ = C*ε:=by field_simp [hε.ne']
  simpa only [sph_area] using (norm_integral_le_of_norm_le_const (μ:= surfμ) (ae_of_all _ hb))
lemma sph_flux_tendsto_zero {F:Vec→ Vec} {R C:ℝ} (hR:0<R)
    (hF:∀ z:Vec,0<‖z‖→ ‖z‖<R→ ‖F z‖≤C/‖z‖) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply squeeze_zero_norm' (a:=fun ε=>C*ε*(4*Real.pi))
  · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    apply sph_flux_norm_le hε.1
    intro z hz
    simpa only [hz] using hF z (by rw [hz]; exact hε.1) (by rw [hz]; exact hε.2)
  · simpa using ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const (4*Real.pi) :
      Tendsto (fun ε:ℝ=>C*ε*(4*Real.pi)) (𝓝[>] (0:ℝ)) (𝓝 (C*0*(4*Real.pi))))
lemma fderiv_norm_apply_rvm {z:Vec} (hz:z≠0) (w:Vec) :
    fderiv ℝ (fun y:Vec=>‖y‖) z w=dot z w/‖z‖:=by
  have hc:HasDerivAt (fun r:ℝ=>z+r•w) w 0:=by
    have hh:= (dConst (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const w)
    change HasDerivAt (fun r:ℝ=>z+r•w) (0+(1:ℝ)•w) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hd:HasFDerivAt (fun y:Vec=>‖y‖) (fderiv ℝ (fun y:Vec=>‖y‖) z) (z+(0:ℝ)•w):=by
    simpa using (differentiableAt_id.norm ℝ hz).hasFDerivAt
  have hn:= hd.comp_hasDerivAt (0:ℝ) hc
  have hm:= hasDerivAt_norm_nonzero hc (by simpa using hz)
  simpa using hn.unique hm
lemma fderiv_conePot_apply {ρ:ℝ×Vec→ ℝ} {t:ℝ} {x z:Vec}
    (hρ:DiffAt ℝ ρ (t-‖z‖,x+z)) (hz:z≠0) (w:Vec) :
    fderiv ℝ (fun y:Vec=>ρ (t-‖y‖,x+y)/‖y‖) z w =
      fderiv ℝ ρ (t-‖z‖,x+z) (0,w)/‖z‖ -
      dot z w/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      dot z w/‖z‖^3 * ρ (t-‖z‖,x+z):=by
  have hn:DiffAt ℝ (fun y:Vec=>‖y‖) z:= differentiableAt_id.norm ℝ hz
  have hi:= ((fdConst t z).sub hn.hasFDerivAt).prodMk
    ((fdConst x z).add (fdId z))
  have hp:= hρ.hasFDerivAt.comp z hi
  have hh:= hp.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)
  change HasFDerivAt (fun y:Vec=>ρ (t-‖y‖,x+y)*‖y‖⁻¹) _ z at hh
  simp_rw [div_eq_mul_inv] at ⊢
  rw [hh.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    add_apply,ContinuousLinearMap.id_apply,
    smulMul,zero_sub,zero_add,neg_apply,fderiv_norm_apply_rvm hz,ContinuousLinearMap.toSpanSingleton_apply]
  have he:(- (dot z w/‖z‖),w) = ((0:ℝ),w)-(dot z w/‖z‖)•((1:ℝ),(0:Vec)):=by ext <;> simp
  rw [he,map_sub,map_smul]
  unfold dirD
  simp only [smulMul,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma divg_conePot {ρ:ℝ×Vec→ ℝ} {t:ℝ} {x z:Vec}
    (hρ:DiffAt ℝ ρ (t-‖z‖,x+z)) (hz:z≠0) (i:Fin 3) :
    divergence (fun y:Vec=>(ρ (t-‖y‖,x+y)/‖y‖)•basis i) z =
      dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖ -
      z i/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      z i/‖z‖^3 * ρ (t-‖z‖,x+z):=by
  have hn:DiffAt ℝ (fun y:Vec=>‖y‖) z:= differentiableAt_id.norm ℝ hz
  have harg:DiffAt ℝ (fun y:Vec=>(t-‖y‖,x+y)) z :=
    ((daConst t).sub hn).prodMk ((daConst x).add daId)
  have hg:DiffAt ℝ (fun y:Vec=>ρ (t-‖y‖,x+y)/‖y‖) z :=
    by
      have hp:DiffAt ℝ (fun y:Vec=>ρ (t-‖y‖,x+y)) z:= hρ.comp z harg
      exact (hp.hasFDerivAt.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)).differentiableAt
  rw [divg_smul hg (daConst _),divg_const_rvm,mul_zero,add_zero,
    dot_grad_dir,fderiv_conePot_apply hρ hz]
  simp [dot,basis,dirD]
lemma intOn_ball_div_norm_pow {g:Vec→ ℝ} (hg:Cont g)
    (k:ℕ) (hk:k<3) (R:ℝ) :
    IntegrableOn (fun z:Vec=>g z/‖z‖^k) (ball (0:Vec) R):=by
  obtain ⟨C,hC⟩:= ((isCompact_closedBall (0:Vec) R).image hg).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp) (α:=(k:ℝ)) (C:=C) (by simpa using hk)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh:= hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_pow,norm_norm,Real.rpow_neg (norm0 z),Real.rpow_natCast,div_eq_mul_inv]
    exact mulRight hh (inv_nonneg.mpr (pow_nonneg (norm0 z) k))
  · exact (hg.measurable.div (continuous_norm.pow k).measurable).aestronglyMeasurable
lemma norm_dir_coord_le (z:Vec) (i:Fin 3):‖z i/‖z‖‖≤1:=by
  by_cases hz:z=0
  · simp [hz]
  rw [norm_div,norm_norm,div_le_one (norm_pos_iff.mpr hz)]
  exact PiLp.norm_apply_le z i
lemma intOn_ball_dir_div_norm_pow {g:Vec→ ℝ} (hg:Cont g)
    (k:ℕ) (hk:k<3) (R:ℝ) (i:Fin 3) :
    IntegrableOn (fun z:Vec=>z i/‖z‖^(k+1)*g z) (ball (0:Vec) R):=by
  have hm:Measurable (fun z:Vec=>z i/‖z‖):= (PiLp.continuous_apply 2 _ i).measurable.div continuous_norm.measurable
  have hi:= (intOn_ball_div_norm_pow hg k hk R).bdd_mul
    hm.aestronglyMeasurable (ae_of_all _ (fun z=>norm_dir_coord_le z i))
  apply hi.congr
  filter_upwards [] with z
  simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring
lemma contDiffAt_conePot {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ)
    (t:ℝ) (x:Vec) {z:Vec} (hz:z≠0) :
    CDAt ℝ ∞ (fun y:Vec=>ρ (t-‖y‖,x+y)/‖y‖) z:=by
  have hn:CDAt ℝ ∞ (fun y:Vec=>‖y‖) z:= contDiffAt_id.norm ℝ hz
  have hp:CDAt ℝ ∞ (fun y:Vec=>ρ (t-‖y‖,x+y)) z :=
    hρ.contDiffAt.comp z ((contDiffAt_const.sub hn).prodMk (contDiffAt_const.add contDiffAt_id))
  exact hp.div hn (norm_ne_zero_iff.mpr hz)
lemma cone_balance {T R:ℝ} (ht:0<T) (hr:T<R) {M D:Vec→ ℝ} {F:Vec→ Vec}
    (hm:IntegrableOn M (ball 0 T)) (hd:IntegrableOn D (ball 0 T))
    (he:∀ z≠0,‖z‖<T→ divergence F z = D z-M z)
    (hf:∀ z,0<‖z‖→ ‖z‖<R→ CDAt ℝ 1 F z)
    (hz:Tendsto (fun r:ℝ=>∫ n:Sphere,r^2*dot n.1 (F (r•n.1)) ∂surfμ) (𝓝[>] 0) (𝓝 0)) :
    (∫ z in ball 0 T,D z) = (∫ z in ball 0 T,M z) + ∫ n:Sphere,T^2*dot n.1 (F (T•n.1)) ∂surfμ:=by
  have e:divergence F =ᵐ[volume.restrict (ball 0 T)] (fun z=>D z-M z):=by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z h h0
    exact he z h0 (mem_ball_zero_iff.mp h)
  have v:= divg_ball_singular ht hr hf ((hd.sub hm).congr e.symm) hz
  rw [integral_congr_ae e,integral_sub hd hm] at v; linarith
lemma conePot_tip_flux {ρ:ℝ×Vec→ ℝ} (hρ:Cont ρ)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1
      ((ρ (t-‖ε•n.1‖,x+ε•n.1)/‖ε•n.1‖)•basis i) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hc:Cont (fun z:Vec=>ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add cId))
  obtain ⟨C,hC⟩:= ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply sph_flux_tendsto_zero (F:=fun z:Vec=>(ρ (t-‖z‖,x+z)/‖z‖)•basis i)
    (C:=C*‖basis i‖) ht
  intro z hz hzt
  have hh:= hC _ ⟨z,(by simpa only [mem_closedBall_zero_iff] using hzt.le),rfl⟩
  rw [normSmul,norm_div,norm_norm]
  calc
    ‖ρ (t-‖z‖,x+z)‖/‖z‖*‖basis i‖≤ C/‖z‖*‖basis i‖ :=
      mulRight (div_le_div_of_nonneg_right hh hz.le) (norm0 _)
    _ = C*‖basis i‖/‖z‖:=by ring
lemma conePot_sp_ibp {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    (∫ z in ball (0:Vec) t,dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖) =
      (∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ:=by
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have hi₁:= intOn_ball_div_norm_pow ((contDiff_dirD hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂:= intOn_ball_dir_div_norm_pow ((contDiff_dirD hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃:= intOn_ball_dir_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i
  have hg:= cone_balance ht (show t<t+1 by linarith) (F:=fun z:Vec=>(ρ (t-‖z‖,x+z)/‖z‖)•basis i)
    (hi₂.add hi₃) hi₁ (fun z hz _=>by simpa only [Pi.add_apply,Function.comp_apply,pow_one,← sub_sub] using divg_conePot (hρ.differentiable (by simp) _) hz i)
    (fun z hz _=>((contDiffAt_conePot hρ t x (norm_ne_zero_iff.mp hz.ne')).of_le (by simp)).smul cdaConst)
    (conePot_tip_flux hρ.continuous ht x i)
  have hb:(∫ n:Sphere,t^2*dot n.1 ((ρ (t-‖t•n.1‖,x+t•n.1)/‖t•n.1‖)•basis i) ∂surfμ) =
      ∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ:=by
    apply integral_congr_ae
    filter_upwards [] with n
    have hn:‖t•n.1‖=t:=by rw [normSmul,Real.norm_of_nonneg ht.le,sph_norm,mul_one]
    rw [hn,sub_self,dot_smul_right]
    have hd:dot n.1 (basis i)=n.1 i:=by simp [dot,basis]
    rw [hd]
    field_simp
  rw [hb] at hg; simpa only [Pi.add_apply,Function.comp_apply,pow_one] using hg
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma sourceWave_sp_ibp {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    sourceWave (dirD ρ (0,basis i)) (t,x) = (4*Real.pi)⁻¹ *
      ((∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ):=by
  rw [sourceWave_ball (contDiff_dirD hρ _).continuous ht.le x,conePot_sp_ibp hρ ht]
lemma elecPotComp_ball {ρ:ℝ×Vec→ ℝ} {j:Field}
    (hρ:CD ℝ ∞ ρ) (hj:CD ℝ ∞ j)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    elecPotComp ρ j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
          dirD (fun p=>j p i) (1,0) (t-‖z‖,x+z)/‖z‖) -
      (4*Real.pi)⁻¹ * (∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ) -
      waveK (fun y=>j (0,y) i) (t,x):=by
  rw [elecPotComp,sourceWave_sp_ibp hρ ht,
    sourceWave_ball (contDiff_dirD (contDiff_comp hj i) _).continuous ht.le x]
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have h₁:IntegrableOn (fun z:Vec=>z i/‖z‖^3*ρ (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    intOn_ball_dir_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i
  have h₂:IntegrableOn (fun z:Vec=>z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    intOn_ball_dir_div_norm_pow ((contDiff_dirD hρ _).continuous.comp harg) 1 (by norm_num) t i
  have h₃:= integ_conePot (contDiff_dirD (contDiff_comp hj i) (1,0)).continuous ht.le x
  have hneg:IntegrableOn (fun z:Vec=>-(z i/‖z‖^3*ρ (t-‖z‖,x+z))) (ball (0:Vec) t):= h₁.neg
  rw [integral_add h₂ h₁,integral_sub (Integrable.sub' hneg h₂) h₃,
    integral_sub hneg h₂,integral_neg]
  ring
lemma magPotComp_ball {j:Field} (hj:CD ℝ ∞ j)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    magPotComp j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        z (curlA i)/‖z‖^2*dirD (fun p=>j p (curlB i)) (1,0) (t-‖z‖,x+z) +
        z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
        (z (curlB i)/‖z‖^2*dirD (fun p=>j p (curlA i)) (1,0) (t-‖z‖,x+z) +
        z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))) +
      (4*Real.pi)⁻¹ * (∫ n:Sphere,
        t*n.1 (curlA i)*j (0,x+t•n.1) (curlB i) -
        t*n.1 (curlB i)*j (0,x+t•n.1) (curlA i) ∂surfμ):=by
  rw [magPotComp,
    sourceWave_sp_ibp (contDiff_comp hj _) ht,
    sourceWave_sp_ibp (contDiff_comp hj _) ht]
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have hi (a b:Fin 3):IntegrableOn (fun z:Vec=>
      z a/‖z‖^2*dirD (fun p=>j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (intOn_ball_dir_div_norm_pow
      ((contDiff_dirD (contDiff_comp hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (intOn_ball_dir_div_norm_pow
        ((contDiff_comp hj b).continuous.comp harg) 2 (by norm_num) t a)
  have hb (a b:Fin 3):Integrable (fun n:Sphere=>t*n.1 a*j (0,x+t•n.1) b) surfμ:=by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ a).comp cVal)).mul
        ((contDiff_comp hj b).continuous.comp
          ((cConst:Cont (fun _:Sphere=>(0:ℝ))).prodMk
            (continuous_const.add ((cConst:Cont (fun _:Sphere=>t)).smul
              (cVal:Cont (fun n:Sphere=>(n.1:Vec)))))))
    · exact HasCompactSupport.of_compactSpace _
  rw [integral_sub (hi _ _) (hi _ _),integral_sub (hb _ _) (hb _ _)]
  ring
lemma unif_intg_bound_cpt {H W:Type*}
    [TopologicalSpace H] [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {P:Set H} {K:Set Vec} {F:H×Vec→ W}
    (hP:IsCompact P) (hK:IsCompact K)
    (hF:ContOn F (P ×ˢ univ)) (hz:∀ p∈P,∀ v ∉ K,F (p,v)=0) :
    ∃ C:ℝ,0≤C ∧ ∀ p∈P,‖∫ v:Vec,F (p,v)‖≤C:=by
  obtain ⟨C,hC⟩:= ((hP.prod hK).image_of_continuousOn (hF.mono (by intro z hz; exact ⟨hz.1,mem_univ _⟩))).isBounded.exists_norm_le
  refine ⟨max C 0*volume.real K,mul0 (le_max_right _ _) (measureReal_nonneg),?_⟩
  intro p hp
  have hc:Cont (fun v:Vec=>F (p,v)) :=
    hF.comp_continuous (continuous_const.prodMk cId) (fun v=>⟨hp,mem_univ _⟩)
  have hi:Integrable (fun v:Vec=>F (p,v)) :=
    hc.integrable_of_hasCompactSupport (cptSupp_of_zero_off hK (hz p hp))
  have hfi:(∫ v:Vec,F (p,v))=∫ v in K,F (p,v):=by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz p hp)
  rw [hfi]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    (∫ v in K,‖F (p,v)‖)≤ ∫ v in K,max C 0:=by
      apply integral_mono_ae hi.norm.integrableOn
        (integrableOn_const (hK.measure_lt_top.ne))
      filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
      exact le_trans (hC _ ⟨(p,v),⟨hp,hv⟩,rfl⟩) (le_max_left _ _)
    _ = max C 0*volume.real K:=by simp [mul_comm]
lemma contDiffOn_ret_flux {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    CDOn ℝ 1 (fun y=>∫ v:Vec,
      (retDens s.f t x (y,v)*retardedG x (y,v) i)•velocity v)
      (retSpaceDomain t x):=by
  obtain ⟨K,hK,hF,hz⟩:= ret_local_data hf hc ht x
  have hG:CDOn ℝ 1 (fun z=>retardedG x z i) (retSpaceDomain t x ×ˢ univ):=by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retG hz.1.1)).contDiffWithinAt
  apply contDiffOn_intg_unif_supp (isOpen_retSpaceDomain t x) hK
    ((hF.mul hG).smul (contDiff_vel.comp cdSnd).contDiffOn)
  intro y hy v hv
  change (retDens s.f t x (y,v)*retardedG x (y,v) i)•velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma divg_add_right {F:Vec→ Vec} (x z:Vec) :
    divergence (fun y=>F (x+y)) z=divergence F (x+z):=by
  unfold divergence spPartial
  congr 1
  funext i
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i)) (fderiv_comp_add_left (f:=fun y=>F y i) (x:=z) x)
lemma crad_add (x z:Vec):coneRadius x (x+z)=‖z‖:=by
  unfold coneRadius
  rw [show x-(x+z) = -z by abel,norm_neg]
lemma ret_wt_intg_bound_le {W:Type*}
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec)
    {A:(Vec×Vec)×Vec→ W}
    (hA:ContOn A ((closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ)) :
    ∃ C:ℝ,0≤C ∧ ∀ z:Vec,‖z‖≤R→ ∀ n:Vec,‖n‖=1 →
      ‖∫ v:Vec,s.f (t-‖z‖,x+z,v)•A ((z,n),v)‖≤C:=by
  have ht:0≤t:= le_trans hR hRt
  obtain ⟨K,hK,hz⟩:= hc t ht
  let P:Set (Vec×Vec):= closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1
  have hP:IsCompact P:= (isCompact_closedBall (0:Vec) R).prod (isCompact_sphere (0:Vec) 1)
  have harg:Cont (fun p:(Vec×Vec)×Vec=>(t-‖p.1.1‖,x+p.1.1,p.2)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk
      ((continuous_const.add continuous_fst.fst).prodMk cSnd)
  have htime (z:Vec) (hz':z∈closedBall (0:Vec) R):t-‖z‖∈Icc 0 t:=by
    have hn:‖z‖≤R:=by simpa only [mem_closedBall_zero_iff] using hz'
    exact ⟨by linarith,sub_le_self _ (norm0 _)⟩
  have hcf:ContOn (fun p:(Vec×Vec)×Vec=>s.f (t-‖p.1.1‖,x+p.1.1,p.2)) (P ×ˢ univ) :=
    hf.continuousOn.comp harg.continuousOn (fun p hp=>(htime p.1.1 hp.1.1).1)
  have hzero:∀ p∈P,∀ v ∉ Prod.snd '' K,s.f (t-‖p.1‖,x+p.1,v)•A (p,v)=0:=by
    intro p hp v hv
    have hsf:s.f (t-‖p.1‖,x+p.1,v)=0:=by
      by_contra hne
      exact hv ⟨(x+p.1,v),hz _ (htime p.1 hp.1) (subset_tsupport _ hne),rfl⟩
    rw [hsf,zero_smul]
  obtain ⟨C,hC,hb⟩:= unif_intg_bound_cpt hP (hK.image cSnd) (hcf.smul hA) hzero
  refine ⟨C,hC,?_⟩
  intro z hz n hn
  exact hb (z,n) ⟨by simpa only [mem_closedBall_zero_iff] using hz,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
lemma cone_mom_tip {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0<t) (x:Vec) {q:Phase→ ℝ} {J:Phase→ ℝ}
    (hj:∀ p:Phase,‖p.1‖=1→ ContinuousAt J p)
    (hq:∀ z v:Vec,z≠0→ q (x+z,v) = ‖z‖⁻¹ * J (coneDir x (x+z),v)) :
    Tendsto (fun r:ℝ=>∫ n:Sphere,r^2*dot n.1
      (∫ v:Vec,(retDens s.f t x (x+r•n.1,v)*q (x+r•n.1,v))•velocity v) ∂surfμ) (𝓝[>] 0) (𝓝 0):=by
  let A:(Vec×Vec)×Vec→ Vec:= fun p=>J (p.1.2,p.2)•velocity p.2
  have hA:ContOn A ((closedBall (0:Vec) t ×ˢ sphere (0:Vec) 1) ×ˢ univ):=by
    intro p hp
    exact (((hj (p.1.2,p.2) (by simpa only [mem_sphere,dist_zero_right] using hp.1.2)).comp (f:=fun p:(Vec×Vec)×Vec=>(p.1.2,p.2))
      (continuous_fst.snd.prodMk cSnd).continuousAt).smul
      ((contDiff_vel (k:=1)).continuous.comp cSnd).continuousAt).continuousWithinAt
  obtain ⟨C,_,hb⟩:= ret_wt_intg_bound_le hf hc ht.le le_rfl x hA
  apply sph_flux_tendsto_zero (R:=t) (C:=C) (F:=fun z=>∫ v:Vec,(retDens s.f t x (x+z,v)*q (x+z,v))•velocity v) ht
  intro z hz hzt
  have hxy:x≠x+z:=by simpa using (norm_pos_iff.mp hz)
  have h:= hb z hzt.le _ (coneDir_norm hxy)
  have he:(∫ v:Vec,(retDens s.f t x (x+z,v)*q (x+z,v))•velocity v) =
      ‖z‖⁻¹•∫ v:Vec,s.f (t-‖z‖,x+z,v)•A ((z,coneDir x (x+z)),v):=by
    rw [← integral_smul]; apply integral_congr_ae; filter_upwards [] with v
    simp only [hq z v (norm_pos_iff.mp hz),retDens,crad_add,A,smul_smul]; congr 1; ring
  rw [he,normSmul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),div_eq_mul_inv,mul_comm C]
  exact mulLeft h (inv_nonneg.mpr hz.le)
lemma unitG_cont {p:Phase} (h:‖p.1‖=1):ContinuousAt (fun q:Phase=>eulerianG 1 q.1 (velocity q.2)) p :=
  (diffAt_eulerianG (daConst (1:ℝ)) differentiableAt_fst
    ((contDiff_vel (k:=1)).differentiable (by simp) _ |>.comp p differentiableAt_snd) one_ne_zero (cone_denom_pos _ _ h).ne').continuousAt
lemma ret_flux_tip {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1
      (∫ v:Vec,(retDens s.f t x (x+ε•n.1,v)*
        retardedG x (x+ε•n.1,v) i)•velocity v) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply cone_mom_tip hf hc ht x (q:=fun z=>retardedG x z i) (J:=fun p=>eulerianG 1 p.1 (velocity p.2) i)
  · exact fun _ h=>(PiLp.continuous_apply 2 _ i).continuousAt.comp (unitG_cont h)
  · intro z v _; simp [retardedG,eulerianG,crad_add,PiLp.smul_apply,mul_inv_rev]; ring
end RVM
end
namespace RVM
def normlisedElecKer (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(1-dot n u)^3)•(n-u) +
    (r/(1-dot n u)^3)•((dot n b)•(n-u)-(1-dot n u)•b)
lemma normlisedElecKer_eq {r:ℝ} (hr:r≠0) (n u b:Vec) :
    normlisedElecKer r n u b=r^2•physElecKer r n u b:=by
  ext i
  simp only [normlisedElecKer,physElecKer,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smulMul]
  field_simp
lemma contOn_normlisedElecKer {H:Type*} [TopologicalSpace H]
    {r:H→ ℝ} {n u b:H→ Vec} {S:Set H}
    (hr:ContOn r S) (hn:ContOn n S) (hu:ContOn u S)
    (hb:ContOn b S) (hd:∀ z∈S,1-dot (n z) (u z)≠0) :
    ContOn (fun z=>normlisedElecKer (r z) (n z) (u z) (b z)) S:=by
  have hdot (f g:H→ Vec) (hf:ContOn f S) (hg:ContOn g S) :
      ContOn (fun z=>dot (f z) (g z)) S :=
    (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (hf.prodMk hg)
  have hD:ContOn (fun z=>1-dot (n z) (u z)) S :=
    continuousOn_const.sub (hdot n u hn hu)
  have hp:∀ z∈S,(1-dot (n z) (u z))^3≠0:= fun z hz=>pow_ne_zero 3 (hd z hz)
  exact (((continuousOn_const.sub (hdot u u hu hu)).div (hD.pow 3) hp).smul (hn.sub hu)).add
    ((hr.div (hD.pow 3) hp).smul (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
def retElecDens (s:Solution) (t:ℝ) (x y:Vec):Vec :=
  ∫ v:Vec,(s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))) •
    physElecKer (coneRadius x y) (coneDir x y) (velocity v)
      (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))
def retElecFlux (s:Solution) (t:ℝ) (x:Vec) (i:Fin 3) (y:Vec):Vec :=
  ∫ v:Vec,(retDens s.f t x (y,v)*retardedG x (y,v) i)•velocity v
lemma field_contDiffAt_pos {k:ℕ∞ω} {F:Field}
    (hF:CDOn ℝ k F fieldHalfSpace) {t:ℝ} (ht:0<t) (x:Vec) :
    CDAt ℝ k F (t,x):=by
  have hn:fieldHalfSpace∈𝓝 (t,x) :=
    mem_of_superset ((isOpen_lt cConst
      (cFst:Cont (Prod.fst:ℝ×Vec→ ℝ))).mem_nhds ht)
      (fun p hp=>show 0≤p.1 from hp.le)
  exact (hF _ ht.le).contDiffAt hn
lemma contDiffAt_physElecKer {H:Type*} [NormGroup H] [NSpace ℝ H]
    {k:ℕ∞ω} {r:H→ ℝ} {n u b:H→ Vec} {z:H}
    (hr:CDAt ℝ k r z) (hn:CDAt ℝ k n z) (hu:CDAt ℝ k u z)
    (hb:CDAt ℝ k b z) (hr0:r z≠0) (hd0:1-dot (n z) (u z)≠0) :
    CDAt ℝ k (fun p=>physElecKer (r p) (n p) (u p) (b p)) z:=by
  have hdot (f g:H→ Vec) (hf:CDAt ℝ k f z) (hg:CDAt ℝ k g z) :
      CDAt ℝ k (fun p=>dot (f p) (g p)) z :=
    contDiff_dot_pair.contDiffAt.comp z (hf.prodMk hg)
  have hD:CDAt ℝ k (fun p=>1-dot (n p) (u p)) z :=
    contDiffAt_const.sub (hdot n u hn hu)
  exact (((contDiffAt_const.sub (hdot u u hu hu)).div ((hr.pow 2).mul (hD.pow 3))
      (mul_ne_zero (pow_ne_zero 2 hr0) (pow_ne_zero 3 hd0))).smul (hn.sub hu)).add
    (((hr.mul (hD.pow 3)).inv (mul_ne_zero hr0 (pow_ne_zero 3 hd0))).smul
      (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
lemma contDiffAt_retElecIntegrand {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    {t:ℝ} {x y v:Vec} (hxy:x≠y) (ht:0<t-coneRadius x y) :
    CDAt ℝ 1 (fun z:Phase=>
      (s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (coneDir x z.1) (velocity z.2))) •
        physElecKer (coneRadius x z.1) (coneDir x z.1) (velocity z.2)
          (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+
            cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))))) (y,v):=by
  have hr:CDAt ℝ 1 (fun z:Phase=>coneRadius x z.1) (y,v) :=
    (contDiffAt_crad (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn:CDAt ℝ 1 (fun z:Phase=>coneDir x z.1) (y,v) :=
    (contDiffAt_coneDir (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu:CDAt ℝ 1 (fun z:Phase=>velocity z.2) (y,v) :=
    contDiff_vel.contDiffAt.comp (y,v) contDiffAt_snd
  have harg:CDAt ℝ 1 (fun z:Phase=>(t-coneRadius x z.1,z.1)) (y,v) :=
    (contDiffAt_const.sub hr).prodMk contDiffAt_fst
  have he:= (field_contDiffAt_pos hE ht y).comp (y,v) harg
  have hm:= (field_contDiffAt_pos hB ht y).comp (y,v) harg
  have hcross:CDAt ℝ 1 (fun z:Phase=>
      cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))) (y,v) :=
    contDiff_cross.contDiffAt.comp (y,v) (hu.prodMk hm)
  have hdf:CD ℝ 1 (fderiv ℝ velocity) :=
    (contDiff_vel (k:=2)).fderiv_right (by norm_num)
  have hb:CDAt ℝ 1 (fun z:Phase=>fderiv ℝ velocity z.2
      (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))) (y,v) :=
    (hdf.contDiffAt.comp (y,v) contDiffAt_snd).clm_apply (he.add hcross)
  have hd0:1-dot (coneDir x y) (velocity v)≠0 :=
    (cone_denom_pos v _ (coneDir_norm hxy)).ne'
  have hk:= contDiffAt_physElecKer hr hn hu hb
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) hd0
  exact ((contDiffAt_retDens (part_contDiffAt_pos hf ht y v) hxy).mul
    (contDiffAt_const.sub (contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk hu)))).smul hk
lemma contDiffOn_retElecDens {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t:ℝ} (ht:0≤t) (x:Vec) :
    CDOn ℝ 1 (retElecDens s t x) (retSpaceDomain t x):=by
  obtain ⟨K,hK,_,hz⟩:= ret_local_data hf hc ht x
  unfold retElecDens
  apply contDiffOn_intg_unif_supp (n:=1)
    (F:=fun z:Phase=>(s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (coneDir x z.1) (velocity z.2))) •
      physElecKer (coneRadius x z.1) (coneDir x z.1) (velocity z.2)
        (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))))
    (isOpen_retSpaceDomain t x) hK
  · intro z hz
    exact (contDiffAt_retElecIntegrand hf hE hB hz.1.1 hz.1.2).contDiffWithinAt
  · intro y hy v hv
    change (retDens s.f t x (y,v)*_)•_=0
    rw [hz y hy v hv,zero_mul,zero_smul]
lemma intOn_ball_of_punctured_bound {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {R C α:ℝ} (hα:α<3)
    (hF:ContOn F (ball (0:Vec) R \ {0}))
    (hb:∀ z:Vec,0<‖z‖→ ‖z‖<R→ ‖F z‖≤C*‖z‖^(-α)) :
    IntegrableOn F (ball (0:Vec) R):=by
  have hae:(ball (0:Vec) R \ ({0}:Set Vec):Set Vec) =ᵐ[volume] (ball (0:Vec) R:Set Vec):=by
    filter_upwards [volume.ae_ne (0:Vec)] with z hz
    change (z∈ball (0:Vec) R ∧ z ∉ ({0}:Set Vec)) = (z∈ball (0:Vec) R)
    simp [hz]
  have hmeas:AEStronglyMeasurable F (volume.restrict (ball (0:Vec) R)):=by
    rw [← Measure.restrict_congr_set hae]
    exact hF.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))
  apply ((intOn_norm_rpow_neg hα).const_mul C).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
  exact hb z (norm_pos_iff.mpr hz0) (by simpa only [mem_ball_zero_iff] using hz)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma RegPart.time_mom_der {f:Particle} (hf:RegPart f)
    {w:Vec→ ℝ} (hw:CD ℝ 1 w) {t:ℝ} (ht:0<t) (x:Vec) :
    dirD (fun p:ℝ×Vec=>∫ v:Vec,w v*f (p.1,p.2,v)) (1,0) (t,x) =
      ∫ v:Vec,w v*fderiv ℝ f (t,x,v) (1,0,0):=by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩:= hf.local_data ht x
  change fderiv ℝ (fun p=>∫ v:Vec,w v*partBySpacetime f (p,v)) (t,x) (1,0)=_
  rw [fderiv_wt_intg_unif_supp_apply hU hK hp hF hw hzero]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [fderiv_partBySpacetime (part_diffAt_pos (s:=⟨f,0,0⟩) hf.1 ht x v)]
lemma RegPart.time_mom_integ {f:Particle} (hf:RegPart f)
    {w:Vec→ ℝ} (hw:Cont w) {t:ℝ} (ht:0<t) (x:Vec) :
    Integrable (fun v:Vec=>w v*fderiv ℝ f (t,x,v) (1,0,0)):=by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩:= hf.local_data ht x
  have hi:= integ_param_fderiv_apply_weight hU hK hp hF hw hzero (((1:ℝ),(0:Vec)),(0:Vec))
  simpa only [fderiv_partBySpacetime (part_diffAt_pos (s:=⟨f,0,0⟩) hf.1 ht x _)] using hi
lemma RegPart.scalar_mom_integ {f:Particle} (hf:RegPart f)
    {w:Vec→ ℝ} (hw:Cont w) {t:ℝ} (ht:0≤t) (x:Vec) :
    Integrable (fun v:Vec=>w v*f (t,x,v)):=by
  simpa only [smulMul,mul_comm] using hf.mom_integ hw ht x
lemma curr_eq_intg_comp {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    current (fun z=>f (t,z)) x i = ∫ v:Vec,velocity v i*f (t,x,v):=by
  have hi:= hf.mom_integ (contDiff_vel (k:=1)).continuous ht x
  have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hi
  simpa only [current,PiLp.proj_apply,PiLp.smul_apply,smulMul,mul_comm] using he.symm
lemma dirD_rho {f:Particle} (hf:RegPart f) {t:ℝ} (ht:0<t) (x:Vec) :
    dirD (fun p:ℝ×Vec=>rho (fun z=>f (p.1,z)) p.2) (1,0) (t,x) =
      ∫ v:Vec,fderiv ℝ f (t,x,v) (1,0,0):=by
  simpa only [one_mul,rho] using hf.time_mom_der (cdConst (c:=(1:ℝ))) ht x
lemma dirD_curr_comp {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    dirD (fun p:ℝ×Vec=>current (fun z=>f (p.1,z)) p.2 i) (1,0) (t,x) =
      ∫ v:Vec,velocity v i*fderiv ℝ f (t,x,v) (1,0,0):=by
  have he:(fun p:ℝ×Vec=>current (fun z=>f (p.1,z)) p.2 i) =ᶠ[𝓝 (t,x)]
      (fun p:ℝ×Vec=>∫ v:Vec,velocity v i*f (p.1,p.2,v)):=by
    filter_upwards [((isOpen_lt cConst (cFst:Cont (Prod.fst:ℝ×Vec→ ℝ))).mem_nhds ht)] with p hp
    exact curr_eq_intg_comp hf hp.le p.2 i
  unfold dirD
  rw [he.fderiv_eq]
  exact hf.time_mom_der ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp contDiff_vel) ht x
def shiftedRho (s:Solution) (a:ℝ):ℝ×Vec→ ℝ :=
  posTimeShift a (fun p:ℝ×Vec=>rho (fun z=>s.f (p.1,z)) p.2)
def shCurr (s:Solution) (a:ℝ):Field :=
  posTimeShift a (fun p:ℝ×Vec=>current (fun z=>s.f (p.1,z)) p.2)
def elecMomDens (ρ:ℝ×Vec→ ℝ) (j:Field)
    (t:ℝ) (x:Vec) (i:Fin 3) (z:Vec):ℝ :=
  -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
    dirD (fun p=>j p i) (1,0) (t-‖z‖,x+z)/‖z‖
lemma intOn_elecMomDens {ρ:ℝ×Vec→ ℝ} {j:Field}
    (hρ:CD ℝ ∞ ρ) (hj:CD ℝ ∞ j) {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    IntegrableOn (elecMomDens ρ j t x i) (ball (0:Vec) t):=by
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  exact ((intOn_ball_dir_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i).neg.sub
    (intOn_ball_dir_div_norm_pow ((contDiff_dirD hρ _).continuous.comp harg) 1 (by norm_num) t i)).sub
    (integ_conePot (contDiff_dirD (contDiff_comp hj i) (1,0)).continuous ht x)
lemma retElecDens_comp {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0≤t-coneRadius x y) (i:Fin 3) :
    retElecDens s t x y i =
    ∫ v:Vec,s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
      physElecKer (coneRadius x y) (coneDir x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y)))) i:=by
  have hr:RegPart s.f:= ⟨hf,hc⟩
  obtain ⟨hreg,hcomp⟩:= hr.slice ht y
  have hd:Cont (fun v=>1-dot (coneDir x y) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
      (continuous_const.prodMk (contDiff_vel (k:=1)).continuous))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hi:Integrable (fun v:Vec=>(s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))) •
      physElecKer (coneRadius x y) (coneDir x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) :=
    ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
  have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hi
  simpa only [retElecDens,PiLp.proj_apply,PiLp.smul_apply,smulMul] using he.symm
lemma coneDir_add (x z:Vec):coneDir x (x+z)=-(‖z‖⁻¹•z):=by
  unfold coneDir
  rw [crad_add,show x-(x+z) = -z by abel,smul_neg]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def lorentzPhase (E B:Vec→ Vec) (z:Phase):Phase :=
  (velocity z.2,E z.1 + cross (velocity z.2) (B z.1))
end RVM
namespace RVM
lemma exists_bounded_ode_on_Icc {H:Type*} [NormGroup H]
    [NSpace ℝ H] [FiniteDimensional ℝ H] {f:ℝ×H→ H}
    {a b t₀ L:ℝ} (hab:a≤ b) (ht₀:t₀∈Icc a b) (hL:0≤ L)
    (hf:CDOn ℝ 1 f (Icc a b ×ˢ (univ:Set H)))
    (hb:∀ t∈Icc a b,∀ z,‖f (t,z)‖≤ L) (z₀:H) :
    ∃ α:ℝ→ H,α t₀ = z₀ ∧
      ∀ t∈Icc a b,HasDerivWithinAt α (f (t,α t)) (Icc a b) t:=by
  let R:ℝ≥0:= ⟨L*(b-a),mul0 hL (sub_nonneg.mpr hab)⟩
  have hsub:Icc a b ×ˢ closedBall z₀ (R:ℝ) ⊆ Icc a b ×ˢ (univ:Set H) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩:= (hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall z₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall z₀ (R:ℝ)))
  have hpic:IsPicardLindelof (fun t z=>f (t,z)) ⟨t₀,ht₀⟩ z₀ R 0 ⟨L,hL⟩ K:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z)∈Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w)∈Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht=>⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L * max (b-t₀) (t₀-a)≤ (R:ℝ)-0
      simp only [subZero]
      exact mulLeft (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])) hL
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
def cutLorentz (E B:Field) (χ:Vec→ ℝ) (p:ℝ×Phase):Phase :=
  (velocity p.2.2,χ p.2.1•(E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))))
lemma cutLorentz_reg_slab {E B:Field} {χ:Vec→ ℝ} {T:ℝ}
    (hE:CDOn ℝ 1 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:CDOn ℝ 1 B (Icc 0 T ×ˢ (univ:Set Vec)))
    (hχ:CD ℝ 1 χ) :
    CDOn ℝ 1 (cutLorentz E B χ) (Icc 0 T ×ˢ (univ:Set Phase)):=by
  have hx:CD ℝ 1 (fun p:ℝ×Phase=>(p.1,p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp cdSnd)
  have hm:MapsTo (fun p:ℝ×Phase=>(p.1,p.2.1))
      (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):= fun _ hp=>⟨hp.1,mem_univ _⟩
  have hu:CD ℝ 1 (fun p:ℝ×Phase=>velocity p.2.2) :=
    contDiff_vel.comp (contDiff_snd.comp cdSnd)
  exact hu.contDiffOn.prodMk
    ((hχ.comp (contDiff_fst.comp cdSnd)).contDiffOn.smul
      ((hE.comp hx.contDiffOn hm).add
        (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm))
          (mapsTo_univ _ _))))
lemma cutLorentz_bounded_slab {E B:Field} {T:ℝ} (_hT:0≤ T) {x₀:Vec}
    (hE:ContOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContOn B (Icc 0 T ×ˢ (univ:Set Vec)))
    (χ:ContDiffBump x₀) :
    ∃ L:ℝ,0≤ L ∧ ∀ t∈Icc 0 T,∀ z,‖cutLorentz E B χ (t,z)‖≤ L:=by
  have hsub:Icc 0 T ×ˢ closedBall x₀ χ.rOut ⊆ (Icc 0 T ×ˢ (univ:Set Vec)):= fun _ hp=>⟨hp.1,mem_univ _⟩
  obtain ⟨M,hM⟩:= (isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((hE.norm.add hB.norm).mono hsub)
  refine ⟨max 1 M,(zero_le_one.trans (le_max_left _ _)),?_⟩
  intro t ht z
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_vel_lt_one z.2).le.trans (le_max_left _ _)
  change ‖χ z.1•(E (t,z.1)+cross (velocity z.2) (B (t,z.1)))‖≤ max 1 M
  by_cases hχ:χ z.1 = 0
  · simp only [hχ,zero_smul,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  have hz:z.1∈closedBall x₀ χ.rOut:= ball_subset_closedBall (by
    rw [← χ.support_eq]
    exact hχ)
  calc
    _ = χ z.1 * ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖:=by
      rw [normSmul,Real.norm_of_nonneg χ.nonneg]
    _≤ ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ :=
      mul_le_of_le_one_left (norm0 _) χ.le_one
    _≤ ‖E (t,z.1)‖+‖B (t,z.1)‖:=by
      have hc:‖cross (velocity z.2) (B (t,z.1))‖≤ ‖B (t,z.1)‖ :=
        (norm_cross_le (velocity z.2) (B (t,z.1))).trans
          (mul_le_of_le_one_left (norm0 (B (t,z.1))) (norm_vel_lt_one z.2).le)
      exact (norm_add_le (E (t,z.1)) (cross (velocity z.2) (B (t,z.1)))).trans
        (add_le_add le_rfl hc)
    _≤ M:= hM ⟨(t,z.1),⟨ht,hz⟩,rfl⟩
    _≤ _:= le_max_right _ _
lemma char_slab {E B:Field} {T t₀:ℝ} (hT:0≤ T)
    (ht₀:t₀∈Icc 0 T) (hE:CDOn ℝ 1 E (Icc 0 T ×ˢ (univ:Set Vec)))
    (hB:CDOn ℝ 1 B (Icc 0 T ×ˢ (univ:Set Vec))) (x₀ v₀:Vec) :
    ∃ X V:ℝ→ Vec,X t₀=x₀ ∧ V t₀=v₀ ∧
      (∀ t∈Icc 0 T,HasDerivWithinAt X (velocity (V t)) (Icc 0 T) t) ∧
      (∀ t∈Icc 0 T,HasDerivWithinAt V
        (E (t,X t)+cross (velocity (V t)) (B (t,X t))) (Icc 0 T) t) ∧
      LipschitzOnWith 1 X (Icc 0 T):=by
  let χ:ContDiffBump x₀:= ⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩:= cutLorentz_bounded_slab hT hE.continuousOn hB.continuousOn χ
  obtain ⟨α,hα₀,hα⟩:= exists_bounded_ode_on_Icc hT ht₀ hL
    (cutLorentz_reg_slab hE hB χ.contDiff) hbound (x₀,v₀)
  have hX:∀ t∈Icc 0 T,HasDerivWithinAt (fun r=>(α r).1)
      (velocity (α t).2) (Icc 0 T) t:= fun t ht=>(hα t ht).fst
  have hLip:LipschitzOnWith 1 (fun r=>(α r).1) (Icc 0 T) :=
    (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hX
      (fun t _=>by exact_mod_cast (norm_vel_lt_one (α t).2).le)
  have hone:∀ t∈Icc 0 T,χ (α t).1=1:=by
    intro t ht
    apply χ.one_of_mem_closedBall
    have hdist:= hLip.dist_le_mul t ht t₀ ht₀
    simp only [hα₀,NNReal.coe_one,one_mul] at hdist
    change dist (α t).1 x₀≤ T+1
    have hd:dist t t₀≤ T:=by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
    linarith
  refine ⟨(fun r=>(α r).1),(fun r=>(α r).2),congrArg Prod.fst hα₀,
    congrArg Prod.snd hα₀,hX,?_,hLip⟩
  intro t ht
  have hv:HasDerivWithinAt (fun r=>(α r).2)
      (χ (α t).1•(E (t,(α t).1)+cross (velocity (α t).2) (B (t,(α t).1)))) (Icc 0 T) t :=
    (hα t ht).snd
  simpa only [hone t ht,one_smul] using hv
lemma exists_char_on_slab {E B:Field} {T t₀:ℝ} (hT:0≤ T)
    (ht₀:t₀∈Icc 0 T) (hE:CDOn ℝ 1 E fieldHalfSpace)
    (hB:CDOn ℝ 1 B fieldHalfSpace) (x₀ v₀:Vec) :
    ∃ X V:ℝ→ Vec,X t₀=x₀ ∧ V t₀=v₀ ∧
      (∀ t∈Icc 0 T,HasDerivWithinAt X (velocity (V t)) (Icc 0 T) t) ∧
      (∀ t∈Icc 0 T,HasDerivWithinAt V
        (E (t,X t)+cross (velocity (V t)) (B (t,X t))) (Icc 0 T) t) ∧
      LipschitzOnWith 1 X (Icc 0 T):=by
  exact char_slab hT ht₀ (hE.mono (fun _ h=>h.1.1)) (hB.mono (fun _ h=>h.1.1)) x₀ v₀
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def lorentzField (E B:Field) (z:ℝ×Phase):Phase :=
  lorentzPhase (fun x=>E (z.1,x)) (fun x=>B (z.1,x)) z.2
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_smul_right (a b:Vec) (c:ℝ):cross a (c•b) = c•cross a b:=by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma exists_lorentz_ode_on_slab {E B:Field} {T t₀:ℝ} (hT:0≤ T)
    (ht₀:t₀∈Icc 0 T) (hE:CDOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec)))
    (hB:CDOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase) :
    ∃ α:ℝ→ Phase,α t₀=z₀ ∧
      ∀ t∈Icc 0 T,HasDerivWithinAt α (lorentzField E B (t,α t)) (Icc 0 T) t:=by
  obtain ⟨X,V,hx,hv,hX,hV,_⟩:= char_slab hT ht₀ (hE.of_le (by norm_num)) (hB.of_le (by norm_num)) z₀.1 z₀.2
  exact ⟨fun t=>(X t,V t),Prod.ext hx hv,fun t ht=>(hX t ht).prodMk (hV t ht)⟩
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_apply_cyclic (n v:Vec) (i:Fin 3) :
    cross n v i=n (curlA i)*v (curlB i)-n (curlB i)*v (curlA i):=by
  fin_cases i <;> simp [cross,curlA,curlB]
def crossCLM (n:Vec):Vec →L[ℝ] Vec :=
  LinearMap.mkContinuous
    { toFun:= cross n
      map_add':=by intro a b; ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul':=by intro a b; exact cross_smul_right n b a }
    ‖n‖ (fun v=>norm_cross_le n v)
lemma crossCLM_apply (n v:Vec):crossCLM n v=cross n v:= rfl
lemma intg_cross_left {F:Vec→ Vec} (hF:Integrable F) (n:Vec) :
    (∫ v:Vec,cross n (F v))=cross n (∫ v:Vec,F v) :=
  (crossCLM n).integral_comp_comm hF
def retMagDens (s:Solution) (t:ℝ) (x y:Vec):Vec :=
  cross (coneDir x y) (retElecDens s t x y)
def retMagFlux (s:Solution) (t:ℝ) (x:Vec) (i:Fin 3) (y:Vec):Vec :=
  ∫ v:Vec,(retDens s.f t x (y,v)*retardedH x (y,v) i)•velocity v
lemma integ_retElecDens_integrand {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0≤t-coneRadius x y) :
    Integrable (fun v:Vec=>
      (s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))) •
        physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))):=by
  obtain ⟨hreg,hcomp⟩:= (show RegPart s.f from ⟨hf,hc⟩).slice ht y
  have hd:Cont (fun v=>1-dot (coneDir x y) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
      (continuous_const.prodMk (contDiff_vel (k:=1)).continuous))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  exact ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
lemma retMagDens_comp {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0≤t-coneRadius x y) (i:Fin 3) :
    retMagDens s t x y i =
    ∫ v:Vec,s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
      cross (coneDir x y) (physElecKer (coneRadius x y) (coneDir x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) i:=by
  have hi:= integ_retElecDens_integrand hf hc hxy ht
  have hcross:= (crossCLM (coneDir x y)).integrable_comp hi
  unfold retMagDens retElecDens
  rw [← intg_cross_left hi]
  have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hcross
  simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smulMul] using he.symm
lemma contDiffOn_retMag_flux {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    CDOn ℝ 1 (retMagFlux s t x i) (retSpaceDomain t x):=by
  obtain ⟨K,hK,hF,hz⟩:= ret_local_data hf hc ht x
  have hG:CDOn ℝ 1 (fun z=>retardedH x z i) (retSpaceDomain t x ×ˢ univ):=by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retH hz.1.1)).contDiffWithinAt
  apply contDiffOn_intg_unif_supp (isOpen_retSpaceDomain t x) hK
    ((hF.mul hG).smul (contDiff_vel.comp cdSnd).contDiffOn)
  intro y hy v hv
  change (retDens s.f t x (y,v)*retardedH x (y,v) i)•velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma ret_mag_flux_tip {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1
      (retMagFlux s t x i (x+ε•n.1)) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply cone_mom_tip hf hc ht x (q:=fun z=>retardedH x z i) (J:=fun p=>cross p.1 (eulerianG 1 p.1 (velocity p.2)) i)
  · exact fun _ h=>(PiLp.continuous_apply 2 _ i).continuousAt.comp ((contDiff_cross (k:=1)).continuous.continuousAt.comp (continuousAt_fst.prodMk (unitG_cont h)))
  · intro z v _; simp [retardedH,retardedG,eulerianG,crad_add,cross_smul_right,PiLp.smul_apply,mul_inv_rev]; ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma contDiffOn_retMagDens {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t:ℝ} (ht:0≤t) (x:Vec) :
    CDOn ℝ 1 (retMagDens s t x) (retSpaceDomain t x):=by
  intro y hy
  have hn:CDAt ℝ 1 (coneDir x) y:= contDiffAt_coneDir hy.1
  exact (contDiff_cross.contDiffAt.comp y (hn.prodMk
    ((contDiffOn_retElecDens hf hE hB hc ht x).contDiffAt
      ((isOpen_retSpaceDomain t x).mem_nhds hy)))).contDiffWithinAt
def magMomDens (j:Field) (t:ℝ) (x:Vec) (i:Fin 3) (z:Vec):ℝ :=
  z (curlA i)/‖z‖^2*dirD (fun p=>j p (curlB i)) (1,0) (t-‖z‖,x+z) +
    z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
    (z (curlB i)/‖z‖^2*dirD (fun p=>j p (curlA i)) (1,0) (t-‖z‖,x+z) +
    z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))
lemma intOn_magMomDens {j:Field} (hj:CD ℝ ∞ j)
    (t:ℝ) (x:Vec) (i:Fin 3) :
    IntegrableOn (magMomDens j t x i) (ball (0:Vec) t):=by
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have hi (a b:Fin 3):IntegrableOn (fun z:Vec=>
      z a/‖z‖^2*dirD (fun p=>j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (intOn_ball_dir_div_norm_pow
      ((contDiff_dirD (contDiff_comp hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (intOn_ball_dir_div_norm_pow
        ((contDiff_comp hj b).continuous.comp harg) 2 (by norm_num) t a)
  exact (hi _ _).sub (hi _ _)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma ret_elec_ker_norm_bound_le {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:ContOn s.E fieldHalfSpace) (hB:ContOn s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec) :
    ∃ C:ℝ,0≤C ∧ ∀ z:Vec,0<‖z‖→ ‖z‖≤R →
      ‖∫ v:Vec,(s.f (t-coneRadius x (x+z),x+z,v)*
        (1-dot (coneDir x (x+z)) (velocity v))) •
        physElecKer (coneRadius x (x+z)) (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x (x+z),x+z)+
            cross (velocity v) (s.B (t-coneRadius x (x+z),x+z))))‖≤C/‖z‖^2:=by
  let S:Set ((Vec×Vec)×Vec):= (closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ
  let u:(Vec×Vec)×Vec→ Vec:= fun p=>velocity p.2
  let n:(Vec×Vec)×Vec→ Vec:= fun p=>p.1.2
  let b:(Vec×Vec)×Vec→ Vec:= fun p=>fderiv ℝ velocity p.2
    (s.E (t-‖p.1.1‖,x+p.1.1)+cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1)))
  have hu:Cont u:= (contDiff_vel (k:=1)).continuous.comp cSnd
  have hn:Cont n:= continuous_fst.snd
  have harg:Cont (fun p:(Vec×Vec)×Vec=>(t-‖p.1.1‖,x+p.1.1)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk (continuous_const.add continuous_fst.fst)
  have hmap:MapsTo (fun p:(Vec×Vec)×Vec=>(t-‖p.1.1‖,x+p.1.1)) S fieldHalfSpace:=by
    intro p hp
    have hnz:‖p.1.1‖≤R:=by simpa only [mem_closedBall_zero_iff] using hp.1.1
    change 0≤t-‖p.1.1‖
    linarith
  have he:= hE.comp harg.continuousOn hmap
  have hm:= hB.comp harg.continuousOn hmap
  have hcross:ContOn (fun p:(Vec×Vec)×Vec=>
      cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1))) S :=
    (contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hm)
  have hb:ContOn b S :=
    (((contDiff_vel (k:=1)).continuous_fderiv (by simp)).comp cSnd).continuousOn.clm_apply (he.add hcross)
  have hD:Cont (fun p:(Vec×Vec)×Vec=>1-dot (n p) (u p)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hn.prodMk hu))
  have hD0 (p:(Vec×Vec)×Vec) (hp:p∈S):1-dot (n p) (u p)≠0:=by
    apply (cone_denom_pos _ _ ?_).ne'
    simpa only [n,mem_sphere,dist_zero_right] using hp.1.2
  have hN:= contOn_normlisedElecKer (S:=S)
    continuous_fst.fst.norm.continuousOn hn.continuousOn hu.continuousOn hb hD0
  obtain ⟨C,hC,hbound⟩:= ret_wt_intg_bound_le hf hc hR hRt x (hD.continuousOn.smul hN)
  refine ⟨C,hC,?_⟩
  intro z hz0 hzR
  have hxy:x≠x+z:=by
    intro h
    apply (norm_pos_iff.mp hz0)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have hh:= hbound z hzR (coneDir x (x+z)) (coneDir_norm hxy)
  have heq:(∫ v:Vec,s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDir x (x+z)) (velocity v)) •
        normlisedElecKer ‖z‖ (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))) =
      ‖z‖^2•∫ v:Vec,(s.f (t-‖z‖,x+z,v)*(1-dot (coneDir x (x+z)) (velocity v))) •
        physElecKer ‖z‖ (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))):=by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [normlisedElecKer_eq hz0.ne']
    simp only [smul_smul]
    congr 1
    ring
  change ‖∫ v:Vec,s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDir x (x+z)) (velocity v)) •
        normlisedElecKer ‖z‖ (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))‖≤C at hh
  rw [heq,normSmul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  simp only [crad_add]
  apply (le_div_iff₀ (sq_pos_of_pos hz0)).mpr
  simpa only [mul_comm] using hh
lemma intOn_retElecDens_le {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec) :
    IntegrableOn (fun z=>retElecDens s t x (x+z)) (ball (0:Vec) R):=by
  have ht:0≤t:= le_trans hR hRt
  have hcont:= (contDiffOn_retElecDens hf hE hB hc ht x).continuousOn
  have hm:MapsTo (fun z:Vec=>x+z) (ball (0:Vec) R \ {0}) (retSpaceDomain t x):=by
    intro z hz
    have hn:‖z‖<R:=by simpa only [mem_ball_zero_iff] using hz.1
    have hzero:z≠0:=by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [crad_add]
      linarith
  have hcont':= hcont.comp (continuous_const.add cId).continuousOn hm
  obtain ⟨C,_,hbound⟩:= ret_elec_ker_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply intOn_ball_of_punctured_bound (C:=C) (α:=2) (by norm_num) hcont'
  intro z hz hzR
  have hh:= hbound z hz hzR.le
  change ‖retElecDens s t x (x+z)‖≤C*‖z‖^(-(2:ℝ))
  rw [Real.rpow_neg (norm0 z),Real.rpow_two]
  exact hh
lemma intOn_retMagDens_le {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec) :
    IntegrableOn (fun z=>retMagDens s t x (x+z)) (ball (0:Vec) R):=by
  have ht:0≤t:= le_trans hR hRt
  have hm:MapsTo (fun z:Vec=>x+z) (ball (0:Vec) R \ {0}) (retSpaceDomain t x):=by
    intro z hz
    have hn:‖z‖<R:=by simpa only [mem_ball_zero_iff] using hz.1
    have hzero:z≠0:=by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [crad_add]
      linarith
  have hcont:= (contDiffOn_retMagDens hf hE hB hc ht x).continuousOn.comp
    (continuous_const.add cId).continuousOn hm
  obtain ⟨C,_,hbound⟩:= ret_elec_ker_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply intOn_ball_of_punctured_bound (α:=2) (C:=C) (by norm_num) hcont
  intro z hz hzR
  have hxy:x≠x+z:= (hm ⟨by simpa only [mem_ball_zero_iff] using hzR,by simpa only [mem_singleton_iff] using norm_pos_iff.mp hz⟩).1
  calc
    ‖retMagDens s t x (x+z)‖≤ ‖coneDir x (x+z)‖*‖retElecDens s t x (x+z)‖:= norm_cross_le _ _
    _ = ‖retElecDens s t x (x+z)‖:=by rw [coneDir_norm hxy,one_mul]
    _≤ C/‖z‖^2:= hbound z hz hzR.le
    _ = C*‖z‖^(-(2:ℝ)):=by rw [Real.rpow_neg (norm0 z),Real.rpow_two]; rfl
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma contOn_intg_sph {H W:Type*} [TopologicalSpace H]
    [NormGroup W] [NSpace ℝ W] {S:Set H} {F:H×Vec→ W}
    (hF:ContOn F (S ×ˢ sphere (0:Vec) 1)) :
    ContOn (fun p=>∫ n:Sphere,F (p,n.1) ∂surfμ) S:=by
  have hc:ContOn (fun p:H×Sphere=>F (p.1,p.2.1)) (S ×ˢ univ) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp cSnd)).continuousOn
      (fun p hp=>⟨hp.1,p.2.2⟩)
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc
  intro p n _ hn
  exact (hn (mem_univ n)).elim
lemma intg_ball_rad_tendsto {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {t:ℝ} (ht:0<t) (hF:IntegrableOn F (ball (0:Vec) t)) :
    Tendsto (fun a:ℝ=>∫ z in ball (0:Vec) (t-a),F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)):=by
  have hh:Tendsto (fun a:ℝ=>∫ z in ball (0:Vec) t,
      (ball (0:Vec) (t-a)).indicator F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun z=>‖F z‖)
    · exact Eventually.of_forall (fun a=>hF.aestronglyMeasurable.indicator measurableSet_ball)
    · exact Eventually.of_forall (fun a=>ae_of_all _ (fun z=>norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hn:‖z‖<t:=by simpa only [mem_ball_zero_iff] using hz
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (show 0<t-‖z‖ by linarith)] with a ha
      symm
      apply indicator_of_mem
      simpa only [mem_ball_zero_iff] using (show ‖z‖<t-a by linarith [ha.2])
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  rw [setIntegral_indicator measurableSet_ball,inter_eq_right.mpr (ball_subset_ball (by linarith [ha.1]))]
lemma freeWave_sph {g h:Vec→ ℝ} (hg:CD ℝ ∞ g) (r:ℝ) (x:Vec) :
    freeWave g h (r,x) = (4*Real.pi)⁻¹ *
      ((∫ n:Sphere,g (x+r•n.1) ∂surfμ) +
        r*(∫ n:Sphere,fderiv ℝ g (x+r•n.1) n.1 ∂surfμ)) +
      (4*Real.pi)⁻¹ * (r*∫ n:Sphere,h (x+r•n.1) ∂surfμ):=by
  rw [freeWave,← deriv_slice_eq_dirD ((contDiff_waveK hg).differentiable (by simp))]
  have hd:= ((hasDerivAt_id r).mul (sphSum_radial_deriv (hg.of_le (by simp)) x r)).const_mul ((4*Real.pi)⁻¹)
  change HasDerivAt (fun t=>waveK g (t,x)) _ r at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,waveK,sphereSum]
lemma contDiff_slab_slice {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:ℝ×Vec→ W} {k:ℕ∞ω} {T a:ℝ}
    (hF:CDOn ℝ k F (Icc 0 T ×ˢ (univ:Set Vec))) (ha:a∈Icc 0 T) :
    CD ℝ k (fun y=>F (a,y)):=by
  apply contDiffOn_univ.mp
  exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _=>⟨ha,mem_univ y⟩)
def spaceDer (f:ℝ×Vec→ Vec) (z:ℝ×Vec):Vec →L[ℝ] Vec :=
  fderiv ℝ (fun x=>f (z.1,x)) z.2
lemma hasFDerivAt_time_slice {f:ℝ×Vec→ Vec} {T:ℝ}
    (hf:CDOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Vec))) {t:ℝ} (ht:t∈Icc 0 T) (x:Vec) :
    HasFDerivAt (fun y=>f (t,y))
      ((fderivWithin ℝ f (Icc 0 T ×ˢ (univ:Set Vec)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec)) x:=by
  have hh:= (hf.differentiableOn (by norm_num) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
  exact hh.comp_hasFDerivAt x ((fdConst t x).prodMk (fdId x))
    (Filter.Eventually.of_forall (fun _=>⟨ht,mem_univ _⟩))
lemma contDiffOn_spaceDer {f:ℝ×Vec→ Vec} {T:ℝ} (hT:0 < T)
    (hf:CDOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set Vec))) :
    CDOn ℝ 1 (spaceDer f) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have hu:UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ:Set Vec)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hh:= (hf.fderivWithin hu (m:= 1) (by norm_num)).clm_comp
    (contDiffOn_const (c:= ContinuousLinearMap.inr ℝ ℝ Vec))
  apply hh.congr
  intro z hz
  exact (hasFDerivAt_time_slice (hf.of_le (by norm_num)) hz.1 z.2).fderiv
lemma spPartial_spaceDer {F:Field} {T a:ℝ}
    (hF:CDOn ℝ 1 F (Icc 0 T ×ˢ (univ:Set Vec))) (ha:a∈Icc 0 T)
    (y:Vec) (i j:Fin 3) :
    spPartial (fun z=>F (a,z) i) y j = spaceDer F (a,y) (basis j) i:=by
  have h:= hasFDerivAt_time_slice hF ha y
  have hi:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp y h
  change HasFDerivAt (fun z=>F (a,z) i) _ y at hi
  rw [spPartial,hi.fderiv,spaceDer,h.fderiv]
  rfl
lemma contOn_slab_curl {F:Field} {T:ℝ} (hT:0<T)
    (hF:CDOn ℝ 2 F (Icc 0 T ×ˢ (univ:Set Vec))) :
    ContOn (fun p:ℝ×Vec=>curl (fun y=>F (p.1,y)) p.2)
      (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have hc:= (contDiffOn_spaceDer hT hF).continuousOn
  have hh (i j:Fin 3):ContOn
      (fun p:ℝ×Vec=>spPartial (fun y=>F (p.1,y) i) p.2 j)
      (Icc 0 T ×ˢ (univ:Set Vec)):=by
    have ht:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
      (hc.clm_apply (continuousOn_const (c:=basis j)))
    apply ht.congr
    intro p hp
    exact spPartial_spaceDer (hF.of_le (by decide)) hp.1 p.2 i j
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> exact (hh _ _).sub (hh _ _)
lemma contOn_freeWave_slab {F:Field} {H:ℝ×Vec→ ℝ} {T:ℝ} (hT:0<T)
    (hF:CDOn ℝ ∞ F (Icc 0 T ×ˢ (univ:Set Vec)))
    (hH:ContOn H (Icc 0 T ×ˢ (univ:Set Vec))) (x:Vec) (i:Fin 3) :
    ContOn (fun a:ℝ=>freeWave (fun y=>F (a,y) i) (fun y=>H (a,y)) (T-a,x))
      (Icc 0 T):=by
  let S:Set (ℝ×Vec):= Icc 0 T ×ˢ sphere (0:Vec) 1
  let A:ℝ×Vec→ ℝ×Vec:= fun p=>(p.1,x+(T-p.1)•p.2)
  have hA:Cont A:= continuous_fst.prodMk
    (continuous_const.add ((continuous_const.sub cFst).smul cSnd))
  have hmap:MapsTo A S (Icc 0 T ×ˢ (univ:Set Vec)):= fun p hp=>⟨hp.1,mem_univ _⟩
  have hval:ContOn (fun p:ℝ×Vec=>F (p.1,x+(T-p.1)•p.2) i) S :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
      (hF.continuousOn.comp hA.continuousOn hmap)
  have hder:ContOn (fun p:ℝ×Vec=>spaceDer F (p.1,x+(T-p.1)•p.2) p.2 i) S :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
      (((contDiffOn_spaceDer hT (hF.of_le (by decide))).continuousOn.comp hA.continuousOn hmap).clm_apply
        continuous_snd.continuousOn)
  have hH':= hH.comp hA.continuousOn hmap
  have hv:= contOn_intg_sph hval
  have hd:= contOn_intg_sph hder
  have hh:= contOn_intg_sph hH'
  have he:= (hv.add (((continuousOn_const (c:=T)).sub continuousOn_id).mul hd)).const_mul ((4*Real.pi)⁻¹)
  have he':= he.add ((((continuousOn_const (c:=T)).sub continuousOn_id).mul hh).const_mul ((4*Real.pi)⁻¹))
  apply he'.congr
  intro a ha
  have hf:= contDiff_comp (contDiff_slab_slice hF ha) i
  dsimp only [A,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq,Function.comp_apply]
  rw [freeWave_sph hf]
  congr 2
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with n
  have h:= hasFDerivAt_time_slice (hF.of_le (by decide)) ha (x+(T-a)•n.1)
  have hi:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp _ h
  change HasFDerivAt (fun y=>F (a,y) i) _ (x+(T-a)•n.1) at hi
  rw [hi.fderiv,spaceDer,h.fderiv]
  rfl
lemma coneBdry_rad {T a:ℝ} (hT:0<T) (ha:a∈Icc 0 (T/2)) {n:Vec}
    (hn:n∈sphere (0:Vec) 1) (x:Vec):coneRadius x (x+(T-a)•n)=T-a:=by
  rw [crad_add,normSmul,Real.norm_of_nonneg (by linarith [ha.2]),
    show ‖n‖=1 by simpa only [mem_sphere,dist_zero_right] using hn,mul_one]
lemma coneBdry_ne {T a:ℝ} (hT:0<T) (ha:a∈Icc 0 (T/2)) {n:Vec}
    (hn:n∈sphere (0:Vec) 1) (x:Vec):x≠x+(T-a)•n:=by
  intro he
  have hh:= coneBdry_rad hT ha hn x
  rw [← he,coneRadius,sub_self,norm_zero] at hh
  linarith [ha.2]
lemma contOn_wt_cone_bdry {W:Type*}
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) {w:Phase→ W}
    (hw:∀ z:Phase,x≠z.1→ ContinuousAt w z) :
    ContOn (fun p:ℝ×Vec=>∫ v:Vec,s.f (p.1,x+(T-p.1)•p.2,v) •
      w (x+(T-p.1)•p.2,v)) (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  obtain ⟨K,hK,hz⟩:= hc T hT.le
  let S:Set (ℝ×Vec):= Icc 0 (T/2) ×ˢ sphere (0:Vec) 1
  have harg:Cont (fun p:(ℝ×Vec)×Vec=>(p.1.1,x+(T-p.1.1)•p.1.2,p.2)) :=
    continuous_fst.fst.prodMk ((continuous_const.add
      ((continuous_const.sub continuous_fst.fst).smul continuous_fst.snd)).prodMk cSnd)
  have hcf:= hf.continuousOn.comp harg.continuousOn (show MapsTo _ (S ×ˢ univ) partHalfSpace from
    fun p hp=>hp.1.1.1)
  have hwc:ContOn (fun p:(ℝ×Vec)×Vec=>w (x+(T-p.1.1)•p.1.2,p.2)) (S ×ˢ univ):=by
    intro p hp
    exact ((hw _ (coneBdry_ne hT hp.1.1 hp.1.2 x)).comp
      (harg.snd.continuousAt)).continuousWithinAt
  apply contOn_intg_unif_supp (hK.image cSnd) (hcf.smul hwc)
  intro p hp v hv
  have ht:p.1∈Icc 0 T:= ⟨hp.1.1,by linarith [hp.1.2]⟩
  have hfz:s.f (p.1,x+(T-p.1)•p.2,v)=0:=by
    by_contra hne
    exact hv ⟨(x+(T-p.1)•p.2,v),hz _ ht (subset_tsupport _ hne),rfl⟩
  change s.f (p.1,x+(T-p.1)•p.2,v)•w (x+(T-p.1)•p.2,v)=0
  rw [hfz,zero_smul]
lemma contOn_elec_flux_bdry {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (fun p:ℝ×Vec=>retElecFlux s T x i (x+(T-p.1)•p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  have hw (z:Phase) (hz:x≠z.1):ContinuousAt (fun z:Phase=>retardedG x z i•velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retG (k:=1) hz).continuousAt).smul
      ((contDiff_vel (k:=1)).continuous.comp cSnd).continuousAt
  apply (contOn_wt_cone_bdry hf hc hT x hw).congr
  intro p hp
  unfold retElecFlux retDens
  dsimp only
  rw [coneBdry_rad hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]
lemma contOn_mag_flux_bdry {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (fun p:ℝ×Vec=>retMagFlux s T x i (x+(T-p.1)•p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  have hw (z:Phase) (hz:x≠z.1):ContinuousAt (fun z:Phase=>retardedH x z i•velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retH (k:=1) hz).continuousAt).smul
      ((contDiff_vel (k:=1)).continuous.comp cSnd).continuousAt
  apply (contOn_wt_cone_bdry hf hc hT x hw).congr
  intro p hp
  unfold retMagFlux retDens
  dsimp only
  rw [coneBdry_rad hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
def VlasovOn (f:Particle) (E B:Field) (T:ℝ):Prop :=
  ∀ t∈Ioo 0 T,∀ x v,
    deriv (fun r=>f (r,x,v)) t +
      (∑ i:Fin 3,velocity v i * spPartial (fun y=>f (t,y,v)) x i) +
      (∑ i:Fin 3,(E (t,x)+cross (velocity v) (B (t,x))) i *
        spPartial (fun w=>f (t,x,w)) v i) = 0
end RVM
end
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma tendsto_right_of_contOn_Icc {W:Type*} [TopologicalSpace W]
    {F:ℝ→ W} {R:ℝ} (hR:0<R) (hF:ContOn F (Icc 0 R)) :
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)):=by
  apply (hF 0 ⟨le_rfl,hR.le⟩).mono_left
  apply le_inf nhdsWithin_le_nhds
  apply Filter.le_principal_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  exact ⟨ha.1.le,ha.2.le⟩
lemma RegPart.rho_cont_slab {f:Particle} (hf:RegPart f)
    {T:ℝ} (hT:0≤T):ContOn (fun p:ℝ×Vec=>rho (fun z=>f (p.1,z)) p.2)
      (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have h:= hf.mom_cont_slab (w:=fun _=>(1:ℝ)) cConst hT
  change ContOn (fun p:ℝ×Vec=>∫ v,f (p.1,p.2,v)•(1:ℝ)) _ at h
  simpa only [rho,smulMul,mul_one] using h
lemma RegPart.curr_cont_slab {f:Particle} (hf:RegPart f)
    {T:ℝ} (hT:0≤T):ContOn (fun p:ℝ×Vec=>current (fun z=>f (p.1,z)) p.2)
      (Icc 0 T ×ˢ (univ:Set Vec)) :=
  hf.mom_cont_slab (contDiff_vel (k:=1)).continuous hT
lemma contOn_cone_bdry_comp {W:Type*} [TopologicalSpace W] {H:ℝ×Vec→ W}
    {T:ℝ} (hT:0<T) (hH:ContOn H (Icc 0 T ×ˢ (univ:Set Vec))) (x:Vec) :
    ContOn (fun p:ℝ×Vec=>H (p.1,x+(T-p.1)•p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  apply hH.comp (continuous_fst.prodMk
    (continuous_const.add ((continuous_const.sub cFst).smul cSnd))).continuousOn
  intro p hp
  exact ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,mem_univ _⟩
end RVM
end
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_sub_left (a b c:Vec):cross (a-b) c = cross a c-cross b c:=by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma cross_sub_right (a b c:Vec):cross a (b-c) = cross a b-cross a c:=by
  ext i
  fin_cases i <;> simp [cross] <;> ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_add_right (a b c:Vec):cross a (b+c)=cross a b+cross a c :=
  (crossCLM a).map_add b c
def datumBdrySol (d:Datum):Solution :=
  ⟨fun p=>d.f₀ p.2,fun p=>d.E₀ p.2,fun p=>d.B₀ p.2⟩
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def upperTimeCut (τ H t:ℝ):ℝ:= posTimeCut (2*(H-τ)) (H-t)
lemma contDiff_upperTimeCut (τ H:ℝ):CD ℝ ∞ (upperTimeCut τ H) :=
  (contDiff_posTimeCut _).comp (contDiff_const.sub contDiff_id)
lemma upperTimeCut_nonneg (τ H t:ℝ):0≤ upperTimeCut τ H t :=
  Real.smoothTransition.nonneg _
lemma upperTimeCut_one {τ H t:ℝ} (hτ:τ < H) (ht:t≤ τ) :
    upperTimeCut τ H t = 1:=by
  apply posTimeCut_one (by linarith)
  linarith
lemma upperTimeCut_zero {τ H t:ℝ} (hτ:τ < H) (ht:(τ+H)/2≤ t) :
    upperTimeCut τ H t = 0:=by
  apply posTimeCut_zero (by linarith)
  linarith
section Generic
variable {X W:Type*} [NormGroup X] [NSpace ℝ X]
  [NormGroup W] [NSpace ℝ W]
def upperTimeExtend (τ H:ℝ) (F:ℝ×X→ W) (p:ℝ×X):W :=
  upperTimeCut τ H p.1•F p
omit [NormGroup X] [NSpace ℝ X] in
lemma upperTimeExtend_eq {τ H t:ℝ} (hτ:τ < H) (ht:t≤ τ)
    (F:ℝ×X→ W) (x:X):upperTimeExtend τ H F (t,x)=F (t,x):=by
  simp only [upperTimeExtend,upperTimeCut_one hτ ht,one_smul]
omit [NSpace ℝ X] in
lemma upperTimeExtend_eventually_zero {τ H:ℝ} (hτ:τ < H)
    (F:ℝ×X→ W) {p:ℝ×X} (hp:(τ+H)/2 < p.1) :
    upperTimeExtend τ H F =ᶠ[𝓝 p] (fun _=>0):=by
  filter_upwards [(isOpen_lt cConst cFst).mem_nhds hp] with q hq
  simp only [upperTimeExtend,upperTimeCut_zero hτ hq.le,zero_smul]
lemma contDiffOn_upperTimeExtend {τ H:ℝ} (hτ:τ < H) {F:ℝ×X→ W}
    (hF:CDOn ℝ ∞ F {p | p.1∈Icc 0 H}) :
    CDOn ℝ ∞ (upperTimeExtend τ H F) {p | 0≤ p.1}:=by
  intro p hp
  by_cases hpt:p.1 < H
  · have hlocal:{q:ℝ×X | q.1∈Icc 0 H}∈𝓝[{q | 0≤ q.1}] p:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cFst cConst).mem_nhds hpt),
        self_mem_nhdsWithin] with q hq hq0
      exact ⟨hq0,hq.le⟩
    exact (((contDiff_upperTimeCut τ H).comp cdFst).contDiffAt.contDiffWithinAt).smul
      ((hF p ⟨hp,hpt.le⟩).mono_of_mem_nhdsWithin hlocal)
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (upperTimeExtend_eventually_zero hτ F (show (τ+H)/2 < p.1 by linarith))).contDiffWithinAt
omit [NormGroup X] [NSpace ℝ X] in
lemma derivWithin_upperTimeExtend {τ H t:ℝ} (hτ:τ < H) (ht:t < τ)
    (F:ℝ×X→ W) (x:X) (S:Set ℝ) :
    derivWithin (fun r=>upperTimeExtend τ H F (r,x)) S t =
      derivWithin (fun r=>F (r,x)) S t:=by
  have he:(fun r=>upperTimeExtend τ H F (r,x)) =ᶠ[𝓝 t] (fun r=>F (r,x)):=by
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
section
namespace RVM
lemma intg_ball_polar_flip {W:Type*} [NormGroup W] [NSpace ℝ W]
    {g:Vec→W} {R:ℝ} (hg:IntegrableOn g (ball (0:Vec) R)) :
    (∫z in ball (0:Vec) R,g z)=
      ∫n:Sphere,∫r in Ioo (0:ℝ) R,r^2•g (-(r•n.1)) ∂volume ∂surfμ:=by
  classical
  let H:= (ball (0:Vec) R).indicator g
  have hi:Integrable H:= (integrable_indicator_iff measurableSet_ball).mpr hg
  rw [←integral_indicator measurableSet_ball]
  change (∫z,H z)=_
  rw [←integral_neg_eq_self H volume,intg_polar hi.comp_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun n=>by
    dsimp only
    have he:∀r∈Ioi (0:ℝ),r^2•H (-(r•n.1))=
        (Iio R).indicator (fun r=>r^2•g (-(r•n.1))) r:=by
      intro r hr
      have hnorm:‖-(r•n.1)‖=r:=by
        rw [norm_neg,normSmul,Real.norm_eq_abs,abs_of_pos hr,sph_norm,mul_one]
      by_cases h:r<R
      · rw [show H (-(r•n.1))=g (-(r•n.1)) from indicator_of_mem
          (show -(r•n.1)∈ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          indicator_of_mem (show r∈Iio R from h)]
      · rw [show H (-(r•n.1))=0 from indicator_of_notMem
          (show -(r•n.1)∉ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          smul_zero,indicator_of_notMem (show r∉Iio R from h)]
    rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio]
    rfl)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
variable {U V W Z:Type*} [NormGroup U] [NSpace ℝ U]
  [NormGroup V] [NSpace ℝ V] [NormGroup W] [NSpace ℝ W]
  [NormGroup Z] [NSpace ℝ Z]
lemma norm_iteratedFDeriv_precomp_contraction (f:V→ W) (hf:CD ℝ ∞ f)
    (L:U →L[ℝ] V) (hL:‖L‖≤ 1) (n:ℕ) (x:U) :
    ‖iterD ℝ n (f ∘ L) x‖≤ ‖iterD ℝ n f (L x)‖:=by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  exact ((iterD ℝ n f (L x)).norm_compContinuousLinearMap_le _).trans (by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mulLeft (pow_le_one₀ (norm0 _) hL) (norm0 _)).trans_eq (mul_one _))
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
universe u v
section SpatialDerivatives
variable {A E W:Type*} [NormGroup A] [NSpace ℝ A]
  [NormGroup E] [NSpace ℝ E] [NormGroup W] [NSpace ℝ W]
lemma contDiff_iteratedFDeriv_slice {F:A×E→ W} (hF:CD ℝ ∞ F) (n:ℕ) :
    CD ℝ ∞ (fun p:A×E=>iterD ℝ n (fun x=>F (p.1,x)) p.2):=by
  induction n with
  | zero=>
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp hF
  | succ n ih=>
    let G:A×E→ (E [×n]→L[ℝ] W):= fun p=>iterD ℝ n (fun x=>F (p.1,x)) p.2
    change CD ℝ ∞ G at ih
    have he (p:A×E):fderiv ℝ (fun x=>G (p.1,x)) p.2 =
        (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ A E):=by
      have hin:HasFDerivAt (fun x:E=>(p.1,x)) (ContinuousLinearMap.inr ℝ A E) p.2:=by
        convert (fdConst p.1 p.2).prodMk (fdId p.2) using 1 <;> rfl
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    change CD ℝ ∞ (fun p:A×E=>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n+1)=>E) W).symm (fderiv ℝ (fun x=>G (p.1,x)) p.2))
    simp_rw [he]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n+1)=>E) W).symm.contDiff.comp
      ((ih.fderiv_right (m:=∞) (by simp)).clm_comp cdConst)
end SpatialDerivatives
section CompactFamily
variable {α:Type v} {E:Type u} [TopologicalSpace α]
  [NormGroup E] [NSpace ℝ E]
variable {W:Type u} [NormGroup W] [NSpace ℝ W]
def SmthCptFam (F:α→ E→ W):Prop :=
  (∀ a,CD ℝ ∞ (F a)) ∧ ∀ n:ℕ,
    Cont (fun p:E×α=>iterD ℝ n (F p.2) p.1)
lemma SmthCptFam.ofJoint {A:Type*} [NormGroup A] [NSpace ℝ A]
    {G:A×E→ W} (hG:CD ℝ ∞ G) {ι:α→ A} (hι:Cont ι) :
    SmthCptFam (fun a x=>G (ι a,x)):=by
  refine ⟨fun a=>hG.comp (contDiff_const.prodMk contDiff_id),fun n=>?_⟩
  exact (contDiff_iteratedFDeriv_slice hG n).continuous.comp
    ((hι.comp cSnd).prodMk cFst)
lemma SmthCptFam.continuous {F:α→ E→ W} (hF:SmthCptFam F) :
    Cont (fun p:E×α=>F p.2 p.1):=by
  have h:= (continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h
lemma SmthCptFam.derivFam {F:α→ E→ W} (hF:SmthCptFam F) :
    SmthCptFam (fun a=>fderiv ℝ (F a)):=by
  refine ⟨fun a=>(hF.1 a).fderiv_right (m:=∞) (by simp),fun n=>?_⟩
  have he (p:E×α):iterD ℝ n (fderiv ℝ (F p.2)) p.1 =
      continuousMultilinearCurryRightEquiv' ℝ n E W (iterD ℝ (n+1) (F p.2) p.1):=by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E W).continuous.comp (hF.2 (n+1))
variable [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
  [ProperSpace E] [CompleteSpace W]
omit [CompleteSpace W] in
lemma hasFDerivAt_intg_smthFam (μ:Measure α) [IsFiniteMeasure μ]
    {F:α→ E→ W} (hF:SmthCptFam F) (x:E) :
    HasFDerivAt (fun y=>∫ a,F a y ∂μ) (∫ a,fderiv ℝ (F a) x ∂μ) x:=by
  have hD:= hF.derivFam.continuous
  obtain ⟨C,hC⟩:= ((isCompact_closedBall x 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall x 1) (bound:=fun _=>C) (F':=fun y a=>fderiv ℝ (F a) y)
    (closedBall_mem_nhds x (by norm_num))
  · exact Eventually.of_forall (fun y=>(hF.continuous.comp
      (continuous_const.prodMk cId)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk cId)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk cId)).aestronglyMeasurable
  · exact ae_of_all _ (fun a y hy=>hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun a y _=>((hF.1 a).differentiable (by simp) y).hasFDerivAt)
lemma contDiff_intg_smthFam_nat (μ:Measure α) [IsFiniteMeasure μ] (n:ℕ) :
    ∀ {W:Type u} [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
      {F:α→ E→ W},SmthCptFam F→ CD ℝ n (fun x=>∫ a,F a x ∂μ):=by
  induction n with
  | zero=>
    intro W _ _ _ F hF
    apply contDiff_zero.mpr
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hF.continuous.continuousOn
    intro x a _ ha
    exact (ha (mem_univ a)).elim
  | succ n ih=>
    intro W _ _ _ F hF
    rw [show (↑(n+1):ℕ∞ω) = ↑n+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hasFDerivAt_intg_smthFam μ hF x).differentiableAt,by simp,?_⟩
    have he:fderiv ℝ (fun x=>∫ a,F a x ∂μ) = (fun x=>∫ a,fderiv ℝ (F a) x ∂μ):=by
      funext x
      exact (hasFDerivAt_intg_smthFam μ hF x).fderiv
    rw [he]
    exact ih hF.derivFam
lemma contDiff_intg_smthFam (μ:Measure α) [IsFiniteMeasure μ]
    {F:α→ E→ W} (hF:SmthCptFam F):CD ℝ ∞ (fun x=>∫ a,F a x ∂μ):=by
  rw [contDiff_infty]
  exact fun n=>contDiff_intg_smthFam_nat μ n hF
lemma norm_iteratedFDeriv_intg_le (μ:Measure α) [IsFiniteMeasure μ] (n:ℕ) :
    ∀ {W:Type u} [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
      {F:α→ E→ W},SmthCptFam F→ ∀ x,
      ‖iterD ℝ n (fun y=>∫ a,F a y ∂μ) x‖ ≤
        ∫ a,‖iterD ℝ n (F a) x‖ ∂μ:=by
  induction n with
  | zero=>
    intro W _ _ _ F hF x
    simpa only [norm_iteratedFDeriv_zero] using norm_integral_le_integral_norm (fun a=>F a x)
  | succ n ih=>
    intro W _ _ _ F hF x
    rw [← norm_iteratedFDeriv_fderiv]
    have he:fderiv ℝ (fun y=>∫ a,F a y ∂μ) = (fun y=>∫ a,fderiv ℝ (F a) y ∂μ):=by
      funext y
      exact (hasFDerivAt_intg_smthFam μ hF y).fderiv
    rw [he]
    simpa only [norm_iteratedFDeriv_fderiv] using ih hF.derivFam x
end CompactFamily
variable {E W:Type u} [NormGroup E] [NSpace ℝ E] [ProperSpace E]
  [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma datum_vel_supp {f:Phase→ ℝ} (hc:CptSupp f) :
    ∃ K:Set Vec,IsCompact K ∧ ∀ y v,v∉K→ f (y,v)=0:=by
  refine ⟨Prod.snd '' tsupport f,hc.image cSnd,?_⟩
  intro y v hv
  by_contra h
  exact hv ⟨(y,v),subset_tsupport _ h,rfl⟩
def datumElecFluxKer (i:Fin 3) (p:Vec×Vec):Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*(p.1 i-velocity p.2 i))•velocity p.2
def datumMagFluxKer (i:Fin 3) (p:Vec×Vec):Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*cross p.1 (p.1-velocity p.2) i)•velocity p.2
lemma contOn_datumElecFluxKer (i:Fin 3) :
    ContOn (datumElecFluxKer i) (sphere (0:Vec) 1 ×ˢ univ):=by
  have hu:Cont (fun p:Vec×Vec=>velocity p.2) :=
    (contDiff_vel (k:=1)).continuous.comp cSnd
  have hd:Cont (fun p:Vec×Vec=>1-dot p.1 (velocity p.2)):= continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi:ContOn (fun p:Vec×Vec=>(1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ):= hd.continuousOn.inv₀ (by
    intro p hp
    exact (cone_denom_pos p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  exact (hdi.mul (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp cFst).sub
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hu)).continuousOn).smul hu.continuousOn
lemma contOn_datumMagFluxKer (i:Fin 3) :
    ContOn (datumMagFluxKer i) (sphere (0:Vec) 1 ×ˢ univ):=by
  have hu:Cont (fun p:Vec×Vec=>velocity p.2) :=
    (contDiff_vel (k:=1)).continuous.comp cSnd
  have hd:Cont (fun p:Vec×Vec=>1-dot p.1 (velocity p.2)):= continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi:ContOn (fun p:Vec×Vec=>(1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ):= hd.continuousOn.inv₀ (by
    intro p hp
    exact (cone_denom_pos p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  have hc:= (contDiff_cross (k:=1)).continuous.comp
    (continuous_fst.prodMk (continuous_fst.sub hu))
  exact (hdi.mul ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hc).continuousOn).smul hu.continuousOn
lemma datumElecFlux_eq (d:Datum) (t:ℝ) (x y:Vec) (i:Fin 3) :
    retElecFlux (datumBdrySol d) t x i y =
      (coneRadius x y)⁻¹•∫ v:Vec,d.f₀ (y,v)•datumElecFluxKer i (coneDir x y,v):=by
  unfold retElecFlux
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [retDens,datumBdrySol,retardedG,eulerianG,
    PiLp.smul_apply,PiLp.sub_apply,smulMul,datumElecFluxKer,mul_inv_rev,smul_smul]
  congr 1
  ring
lemma datumMagFlux_eq (d:Datum) (t:ℝ) (x y:Vec) (i:Fin 3) :
    retMagFlux (datumBdrySol d) t x i y =
      (coneRadius x y)⁻¹•∫ v:Vec,d.f₀ (y,v)•datumMagFluxKer i (coneDir x y,v):=by
  unfold retMagFlux
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [retDens,datumBdrySol,retardedH,retardedG,eulerianG,
    cross_smul_right,PiLp.smul_apply,smulMul,datumMagFluxKer,mul_inv_rev,smul_smul]
  congr 1
  ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma norm_coordinate_le (v:Vec) (i:Fin 3):|v i|≤‖v‖:=by
  exact (PiLp.norm_apply_le v i)
lemma norm_le_three_of_coordinate_bound {v:Vec} {C:ℝ} (hC:0≤C)
    (h:∀ i:Fin 3,|v i|≤C):‖v‖≤3*C:=by
  have hsq (i:Fin 3):(v i)^2≤C^2:= sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using h i)
  have hnorm:= dot_self v
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hnorm
  change v 0*v 0+(v 1*v 1+v 2*v 2)=‖v‖^2 at hnorm
  nlinarith [hsq 0,hsq 1,hsq 2,norm0 v]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma coordinate_fderiv_apply {F:Vec→ Vec} (hF:Differentiable ℝ F)
    (x v:Vec) (i:Fin 3):fderiv ℝ (fun y=>F y i) x v = (fderiv ℝ F x v) i:=by
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L v)
    (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv)
lemma datum_init_elec_flux_normlised (d:Datum) (i:Fin 3)
    {t:ℝ} (ht:0<t) (x:Vec) (n:Sphere) :
    t^2*dot n.1 (retElecFlux (datumBdrySol d) t x i (x+t•n.1))=
      t*dot n.1 (∫ v,d.f₀ (x+t•n.1,v)•datumElecFluxKer i (-n.1,v)):=by
  have hn:‖t•n.1‖=t:=by simp only [normSmul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumElecFlux_eq,crad_add,coneDir_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
  field_simp
lemma datum_init_mag_flux_normlised (d:Datum) (i:Fin 3)
    {t:ℝ} (ht:0<t) (x:Vec) (n:Sphere) :
    t^2*dot n.1 (retMagFlux (datumBdrySol d) t x i (x+t•n.1))=
      t*dot n.1 (∫ v,d.f₀ (x+t•n.1,v)•datumMagFluxKer i (-n.1,v)):=by
  have hn:‖t•n.1‖=t:=by simp only [normSmul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumMagFlux_eq,crad_add,coneDir_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
  field_simp
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma vel_global_lipschitz (v w:Vec):‖velocity w-velocity v‖≤‖w-v‖:=by
  have hh:= (convex_univ:Convex ℝ (univ:Set Vec)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>(contDiff_vel (k:=1)).differentiable (by norm_num) x)
    (C:=1) (fun x _=>(norm_fderiv_vel_le x).trans ((inv_le_one₀ (q_pos x)).mpr (by
      have hq:= q_sq x
      nlinarith [q_pos x,sq_nonneg ‖x‖]))) (mem_univ v) (mem_univ w)
  simpa only [one_mul] using hh
lemma lorentzField_difference_bound {E B E' B':Field} {t L N D:ℝ}
    (hL:0≤L) (hN:0≤N) (hD:0≤D)
    (hB:∀ x,‖B (t,x)‖≤L)
    (hEx:∀ x y,‖E (t,y)-E (t,x)‖≤N*‖y-x‖)
    (hBx:∀ x y,‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEd:∀ x,‖E (t,x)-E' (t,x)‖≤D)
    (hBd:∀ x,‖B (t,x)-B' (t,x)‖≤D) (z z':Phase) :
    ‖lorentzField E B (t,z)-lorentzField E' B' (t,z')‖≤(1+2*N+L)*‖z-z'‖+2*D:=by
  have hpos:‖z.1-z'.1‖≤‖z-z'‖:=by simpa only [Prod.fst_sub] using norm_fst_le (z-z')
  have hvel:‖z.2-z'.2‖≤‖z-z'‖:=by simpa only [Prod.snd_sub] using norm_snd_le (z-z')
  have hu:‖velocity z.2‖≤1:= (norm_vel_lt_one _).le
  have hu':‖velocity z'.2‖≤1:= (norm_vel_lt_one _).le
  have hUd:‖velocity z.2-velocity z'.2‖≤‖z-z'‖:= (vel_global_lipschitz z'.2 z.2).trans hvel
  have hF:‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))-
      (E' (t,z'.1)+cross (velocity z'.2) (B' (t,z'.1)))‖≤(2*N+L)*‖z-z'‖+2*D:=by
    have he:E (t,z.1)+cross (velocity z.2) (B (t,z.1))-
        (E' (t,z'.1)+cross (velocity z'.2) (B' (t,z'.1)))=
        (E (t,z.1)-E (t,z'.1))+(E (t,z'.1)-E' (t,z'.1))+
        cross (velocity z.2-velocity z'.2) (B (t,z.1))+
        cross (velocity z'.2) (B (t,z.1)-B (t,z'.1))+
        cross (velocity z'.2) (B (t,z'.1)-B' (t,z'.1)):=by
      rw [cross_sub_left,cross_sub_right,cross_sub_right]
      abel
    rw [he]
    have h₁:= (hEx z'.1 z.1).trans (mulLeft hpos hN)
    have h₂:= hEd z'.1
    have h₃:= (norm_cross_le _ _).trans (mul_le_mul hUd (hB z.1) (norm0 _) (norm0 _))
    have h₄:= (norm_cross_le _ _).trans (mul_le_mul hu' ((hBx z'.1 z.1).trans
      (mulLeft hpos hN)) (norm0 _) zero_le_one)
    have h₅:= (norm_cross_le _ _).trans (mul_le_mul hu' (hBd z'.1) (norm0 _) zero_le_one)
    have hh:= (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅)
    exact hh.trans_eq (by ring)
  simp only [lorentzField]
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub]
  apply max_le
  · exact hUd.trans (by nlinarith [norm0 (z-z')])
  · exact hF.trans (by nlinarith [norm0 (z-z')])
end RVM
end
end
end OAI
end
section
namespace OAI
section
namespace RVM
section
lemma variable_intg_gronwall_bound {f b:ℝ→ ℝ} (hf:Cont f)
    (hb:Cont b) {a T:ℝ} (hb0:∀ t∈Icc (0:ℝ) T,0≤b t)
    (hbound:∀ t∈Icc (0:ℝ) T,f t≤a+∫ r in 0..t,b r*f r) :
    ∀ t∈Icc (0:ℝ) T,f t≤a*Real.exp (∫ r in 0..t,b r):=by
  let G:ℝ→ ℝ:= fun t=>a+∫ r in 0..t,b r*f r
  let B:ℝ→ ℝ:= fun t=>∫ r in 0..t,b r
  have hG:Cont G:= continuous_const.add
    (intervalIntegral.continuous_primitive (hb.mul hf).intervalIntegrable 0)
  have hB:Cont B:= intervalIntegral.continuous_primitive hb.intervalIntegrable 0
  have hdG (t:ℝ):HasDerivAt G (b t*f t) t:=by
    exact (intervalIntegral.integral_hasDerivAt_right ((hb.mul hf).intervalIntegrable 0 t)
      (hb.mul hf).stronglyMeasurable.stronglyMeasurableAtFilter (hb.mul hf).continuousAt).const_add a
  have hdB (t:ℝ):HasDerivAt B (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  let H:ℝ→ ℝ:= fun t=>Real.exp (-B t)*G t
  have hdH (t:ℝ):HasDerivAt H
      (Real.exp (-B t)*(b t*f t-b t*G t)) t:=by
    have hd:= ((hdB t).neg.exp.mul (hdG t))
    change HasDerivAt H ((Real.exp (-B t))*(-b t)*G t+Real.exp (-B t)*(b t*f t)) t at hd
    convert hd using 1
    ring
  have hmono:AntitoneOn H (Icc (0:ℝ) T):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((Real.continuous_exp.comp hB.neg).mul hG).continuousOn) (fun t ht=>(hdH t).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv H t≤ 0
    rw [(hdH t).deriv]
    have ht':t∈Icc (0:ℝ) T:= interior_subset ht
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    exact sub_nonpos.mpr (mulLeft (hbound t ht') (hb0 t ht'))
  intro t ht
  have hh:= hmono (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1
  have hh':Real.exp (-B t)*G t≤a:=by
    simpa only [H,G,B,intervalIntegral.integral_same,add_zero,neg_zero,Real.exp_zero,one_mul] using hh
  have hs:= mulLeft hh' (Real.exp_pos (B t)).le
  have he:Real.exp (B t)*(Real.exp (-B t)*G t)=G t:=by
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [he] at hs
  exact (hbound t ht).trans (by simpa only [G,B,mul_comm] using hs)
lemma variable_intg_gronwall_bound_on {f b:ℝ→ ℝ} {a T:ℝ} (hT:0≤T)
    (hf:ContOn f (Icc (0:ℝ) T)) (hb:ContOn b (Icc (0:ℝ) T))
    (hb0:∀ t∈Icc (0:ℝ) T,0≤b t)
    (hbound:∀ t∈Icc (0:ℝ) T,f t≤a+∫ r in 0..t,b r*f r) :
    ∀ t∈Icc (0:ℝ) T,f t≤a*Real.exp (∫ r in 0..t,b r):=by
  let p:ℝ→ ℝ:= fun r=>max 0 (min T r)
  have hp:∀ r,p r∈Icc (0:ℝ) T:= fun r=>
    ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have he (r:ℝ) (hr:r∈Icc (0:ℝ) T):p r=r:=by
    dsimp [p]; rw [min_eq_right hr.2,max_eq_right hr.1]
  have hcp:Cont p:=by fun_prop
  have hh:= variable_intg_gronwall_bound
    (hf.comp_continuous hcp hp) (hb.comp_continuous hcp hp)
    (fun r hr=>hb0 (p r) (hp r)) (a:=a) (T:=T) (fun r hr=>by
      simpa only [Function.comp_apply,he r hr] using (hbound r hr).trans_eq
        (congrArg (a+·) (intervalIntegral.integral_congr (fun u hu=>by
          have hu':u∈Icc (0:ℝ) T:= ⟨(uIcc_of_le hr.1 ▸ hu).1,(uIcc_of_le hr.1 ▸ hu).2.trans hr.2⟩
          simp only [he u hu']))))
  intro t ht
  have hi:(∫ r in 0..t,(b ∘ p) r)=∫ r in 0..t,b r :=
    intervalIntegral.integral_congr (fun r hr=>by
      have hr':r∈Icc (0:ℝ) T:= ⟨(uIcc_of_le ht.1 ▸ hr).1,(uIcc_of_le ht.1 ▸ hr).2.trans ht.2⟩
      simp only [Function.comp_apply,he r hr'])
  have hout:= hh t ht
  rw [hi] at hout
  simpa only [Function.comp_apply,he t ht] using hout
universe u
variable {E:Type u} [NormGroup E] [NSpace ℝ E] [CompleteSpace E]
lemma norm_ode_volterra_bound {z dz:ℝ→ E} {b:ℝ→ ℝ} {T:ℝ} (hT:0≤T)
    (hz:ContOn z (Icc (0:ℝ) T)) (hdz:ContOn dz (Icc (0:ℝ) T))
    (hb:ContOn b (Icc (0:ℝ) T)) (hb0:∀ r∈Icc (0:ℝ) T,0≤b r)
    (hder:∀ r∈Ioo (0:ℝ) T,HasDerivAt z (dz r) r)
    (hbound:∀ r∈Icc (0:ℝ) T,‖dz r‖≤b r*‖z r‖) :
    ∀ t∈Icc (0:ℝ) T,‖z t‖≤‖z 0‖*Real.exp (∫ r in 0..t,b r):=by
  apply variable_intg_gronwall_bound_on hT hz.norm hb hb0
  intro t ht
  have hsub:Icc (0:ℝ) t ⊆ Icc (0:ℝ) T:= fun r hr=>⟨hr.1,hr.2.trans ht.2⟩
  have hi:IntervalIntegrable dz volume 0 t:= (hdz.mono hsub).intervalIntegrable_of_Icc ht.1
  have he:∫ r in 0..t,dz r=z t-z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hz.mono hsub)
      (fun r hr=>hder r ⟨hr.1,hr.2.trans_le ht.2⟩) hi
  calc
    ‖z t‖ = ‖z 0+∫ r in 0..t,dz r‖:=by rw [he]; congr 1; abel
    _≤ ‖z 0‖+∫ r in 0..t,‖dz r‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
    _≤ ‖z 0‖+∫ r in 0..t,b r*‖z r‖:=by
      apply add_le_add le_rfl
      apply intervalIntegral.integral_mono_on ht.1 hi.norm
        (((hb.mul hz.norm).mono hsub).intervalIntegrable_of_Icc ht.1)
      exact fun r hr=>hbound r (hsub hr)
lemma backward_norm_ode_volterra_bound {z dz:ℝ→ E} {b:ℝ→ ℝ} {T:ℝ} (hT:0≤T)
    (hz:ContOn z (Icc (0:ℝ) T)) (hdz:ContOn dz (Icc (0:ℝ) T))
    (hb:ContOn b (Icc (0:ℝ) T)) (hb0:∀ r∈Icc (0:ℝ) T,0≤b r)
    (hder:∀ r∈Ioo (0:ℝ) T,HasDerivAt z (dz r) r)
    (hbound:∀ r∈Icc (0:ℝ) T,‖dz r‖≤b r*‖z r‖) :
    ‖z 0‖≤‖z T‖*Real.exp (∫ r in 0..T,b r):=by
  have hm:MapsTo (fun r:ℝ=>T-r) (Icc (0:ℝ) T) (Icc (0:ℝ) T) :=
    fun r hr=>⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  have hc:Cont (fun r:ℝ=>T-r):= continuous_const.sub cId
  have he (r:ℝ) (hr:r∈Ioo (0:ℝ) T) :
      HasDerivAt (fun u=>z (T-u)) (-dz (T-r)) r:=by
    have hd:= (hder (T-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩).scomp r
      ((hasDerivAt_id r).const_sub T)
    simpa only [one_smul,neg_smul,Function.comp_def] using hd
  have hh:= norm_ode_volterra_bound hT (hz.comp hc.continuousOn hm)
    (hdz.neg.comp hc.continuousOn hm) (hb.comp hc.continuousOn hm)
    (fun r hr=>hb0 (T-r) (hm hr)) he (fun r hr=>by
      simpa only [Function.comp_apply,Pi.neg_apply,norm_neg] using hbound (T-r) (hm hr)) T ⟨hT,le_rfl⟩
  simpa only [Function.comp_apply,sub_self,subZero,intervalIntegral.integral_comp_sub_left] using hh
end
section
lemma contOn_lorentz_along {E B:Field} {α:ℝ→ Phase} {T:ℝ}
    (hE:CDOn ℝ 1 E fieldHalfSpace) (hB:CDOn ℝ 1 B fieldHalfSpace)
    (hα:ContOn α (Icc (0:ℝ) T)) :
    ContOn (fun r=>lorentzField E B (r,α r)) (Icc (0:ℝ) T):=by
  have hx:ContOn (fun r=>(r,(α r).1)) (Icc (0:ℝ) T):= continuousOn_id.prodMk hα.fst
  have hm:MapsTo (fun r=>(r,(α r).1)) (Icc (0:ℝ) T) fieldHalfSpace:= fun r hr=>hr.1
  have hu:ContOn (fun r=>velocity (α r).2) (Icc (0:ℝ) T) :=
    (contDiff_vel (k:=1)).continuous.comp_continuousOn hα.snd
  exact hu.prodMk ((hE.continuousOn.comp hx hm).add
    ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.prodMk (hB.continuousOn.comp hx hm))))
lemma char_separation_volterra {E B:Field} {α γ:ℝ→ Phase} {T L:ℝ}
    {g:ℝ→ ℝ} (hT:0≤T) (hL:0≤L)
    (hE:CDOn ℝ 1 E fieldHalfSpace) (hB:CDOn ℝ 1 B fieldHalfSpace)
    (hα:ContOn α (Icc (0:ℝ) T)) (hγ:ContOn γ (Icc (0:ℝ) T))
    (hdα:∀ r∈Ioo (0:ℝ) T,HasDerivAt α (lorentzField E B (r,α r)) r)
    (hdγ:∀ r∈Ioo (0:ℝ) T,HasDerivAt γ (lorentzField E B (r,γ r)) r)
    (hg:ContOn g (Icc (0:ℝ) T)) (hg0:∀ r∈Icc (0:ℝ) T,0≤g r)
    (hBb:∀ r∈Icc (0:ℝ) T,∀ x,‖B (r,x)‖≤L)
    (hEx:∀ r∈Icc (0:ℝ) T,∀ x y,‖E (r,y)-E (r,x)‖≤g r*‖y-x‖)
    (hBx:∀ r∈Icc (0:ℝ) T,∀ x y,‖B (r,y)-B (r,x)‖≤g r*‖y-x‖) :
    ‖α 0-γ 0‖≤‖α T-γ T‖*Real.exp (∫ r in 0..T,1+2*g r+L):=by
  apply backward_norm_ode_volterra_bound hT (hα.sub hγ)
    ((contOn_lorentz_along hE hB hα).sub (contOn_lorentz_along hE hB hγ))
    ((continuousOn_const.add (continuousOn_const.mul hg)).add continuousOn_const)
    (fun r hr=>by change 0≤1+2*g r+L; linarith [hg0 r hr]) (fun r hr=>(hdα r hr).sub (hdγ r hr))
  intro r hr
  change ‖lorentzField E B (r,α r)-lorentzField E B (r,γ r)‖≤(1+2*g r+L)*‖α r-γ r‖
  simpa only [mul_zero,add_zero] using lorentzField_difference_bound hL (hg0 r hr)
    (D:=0) le_rfl (hBb r hr) (hEx r hr) (hBx r hr) (by intros; simp) (by intros; simp) (α r) (γ r)
universe u
variable {E:Type u} [NormGroup E] [NSpace ℝ E] [CompleteSpace E]
end
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma smth_cpt_jets_bound {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f:U→ W}
    (hf:CD ℝ ∞ f) (hc:CptSupp f) (n:ℕ) :
    ∃ C:ℝ,0≤ C ∧ ∀ i:ℕ,i≤ n→ ∀ x,‖iterD ℝ i f x‖≤ C:=by
  have hb (i:Fin (n+1)):∃ C:ℝ,0≤ C ∧ ∀ x,‖iterD ℝ i f x‖≤ C:=by
    obtain ⟨C,hC⟩:= (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv (i:ℕ))
    exact ⟨max C 0,le_max_right _ _,fun x=>(hC x).trans (le_max_left _ _)⟩
  choose C hC hbound using hb
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i hi x
  exact (hbound ⟨i,by omega⟩ x).trans (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ _))
lemma norm_iteratedFDeriv_phase_slice {f:Phase→ ℝ} (hf:CD ℝ ∞ f)
    (n:ℕ) (x v:Vec) :
    ‖iterD ℝ n (fun y=>f (y,v)) x‖≤ ‖iterD ℝ n f (x,v)‖:=by
  let g:Phase→ ℝ:= fun z=>f (z+(0,v))
  have hg:CD ℝ ∞ g:= hf.comp (contDiff_id.add cdConst)
  have hh:= norm_iteratedFDeriv_precomp_contraction g hg (ContinuousLinearMap.inl ℝ Vec Vec)
    (by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp only [ContinuousLinearMap.inl_apply,Prod.norm_mk,norm_zero,max_eq_left (norm0 w),one_mul]
      exact le_rfl) n x
  simpa only [g,Function.comp_def,ContinuousLinearMap.inl_apply,iteratedFDeriv_comp_add_right,
    Prod.mk_add_mk,add_zero,zero_add] using hh
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma intg_Icc_sub (H:ℝ→ ℝ) {t:ℝ} (ht:0≤t) :
    (∫ r in Icc (0:ℝ) t,H (t-r))=∫ r in Icc (0:ℝ) t,H r:=by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,subZero]
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
section
universe u v
lemma SmthCptFam.const_smul {α:Type v} {E W:Type u} [TopologicalSpace α]
    [NormGroup E] [NSpace ℝ E] [NormGroup W] [NSpace ℝ W]
    {F:α→ E→ W} (hF:SmthCptFam F) {c:α→ ℝ} (hc:Cont c) :
    SmthCptFam (fun a x=>c a•F a x):=by
  refine ⟨fun a=>(hF.1 a).const_smul _,fun n=>?_⟩
  have he (p:E×α):iterD ℝ n (fun x=>c p.2•F p.2 x) p.1 =
      c p.2•iterD ℝ n (F p.2) p.1 :=
    iteratedFDeriv_const_smul_apply' ((hF.1 p.2).of_le (by exact_mod_cast le_top)).contDiffAt
  simp_rw [he]
  exact (hc.comp cSnd).smul (hF.2 n)
lemma norm_iteratedFDeriv_add_le {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f g:U→ W}
    (hf:CD ℝ ∞ f) (hg:CD ℝ ∞ g) (n:ℕ) (x:U) :
    ‖iterD ℝ n (fun y=>f y+g y) x‖ ≤
      ‖iterD ℝ n f x‖+‖iterD ℝ n g x‖:=by
  change ‖iterD ℝ n (f+g) x‖≤ _
  rw [iteratedFDeriv_add_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_add_le _ _
lemma norm_iteratedFDeriv_sub_le {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f g:U→ W}
    (hf:CD ℝ ∞ f) (hg:CD ℝ ∞ g) (n:ℕ) (x:U) :
    ‖iterD ℝ n (fun y=>f y-g y) x‖ ≤
      ‖iterD ℝ n f x‖+‖iterD ℝ n g x‖:=by
  change ‖iterD ℝ n (f-g) x‖≤ _
  rw [iteratedFDeriv_sub_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_sub_le _ _
local instance:CompactSpace Sphere:= isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
lemma sph_average_der_bound {W:Type} [NormGroup W] [NSpace ℝ W]
    [CompleteSpace W] {F:Sphere→ Vec→ W} (hF:SmthCptFam F) (n:ℕ) {C:ℝ}
    (hC:∀ a x,‖iterD ℝ n (F a) x‖≤C) (x:Vec) :
    ‖iterD ℝ n (fun y=>(4*Real.pi)⁻¹•∫ a,F a y ∂surfμ) x‖≤ C:=by
  have hI:= contDiff_intg_smthFam surfμ hF
  rw [iteratedFDeriv_const_smul_apply' ((hI.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
    Real.norm_of_nonneg (by positivity:0≤(4*Real.pi)⁻¹)]
  have hi:= norm_iteratedFDeriv_intg_le surfμ n hF x
  have hint:Integrable (fun a=>‖iterD ℝ n (F a) x‖) surfμ :=
    ((hF.2 n).comp (continuous_const.prodMk cId)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb:= integral_mono hint (integrable_const C) (fun a=>hC a x)
  simp only [integral_const,smulMul,sph_area] at hb
  exact (mulLeft (hi.trans hb) (by positivity)).trans_eq (by field_simp)
end
section
local instance {α:Type*} [MeasureSpace α] {p:α→ Prop}:MeasureSpace (Subtype p):= Measure.Subtype.measureSpace
def datumWtSph (f:Phase→ ℝ) (H:Vec×Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  (4*Real.pi)⁻¹*(∫ a:Sphere,p.1*(∫ v:Vec,f (p.2+p.1•a.1,v)*H (a.1,v)) ∂surfμ)
end
lemma norm_iteratedFDeriv_coordinate {U:Type*} [NormGroup U] [NSpace ℝ U]
    {F:U→ Vec} (hF:CD ℝ ∞ F) (n:ℕ) (x:U) (i:Fin 3) :
    ‖iterD ℝ n (fun y=>F y i) x‖≤‖iterD ℝ n F x‖:=by
  let L:= PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [L,PiLp.proj_apply,one_mul,Real.norm_eq_abs] using norm_coordinate_le v i
  have hh:= L.norm_iteratedFDeriv_comp_left (x:=x) hF.contDiffAt (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞))
  exact hh.trans ((mulRight hL (norm0 _)).trans_eq (one_mul _))
lemma norm_iteratedFDeriv_curl_coordinate {F:Vec→ Vec} (hF:CD ℝ ∞ F)
    (n:ℕ) (x:Vec) (i:Fin 3) :
    ‖iterD ℝ n (fun y=>curl F y i) x‖≤2*‖iterD ℝ (n+1) F x‖:=by
  have he:(fun y=>curl F y i)=(fun y=>(fderiv ℝ F y (basis (curlA i))) (curlB i)-
      (fderiv ℝ F y (basis (curlB i))) (curlA i)):=by
    funext y
    fin_cases i <;> simp [curl,curlA,curlB,spPartial,coordinate_fderiv_apply (hF.differentiable (by simp))]
  have hd:= hF.fderiv_right (m:=∞) (by simp)
  have ha (a b:Fin 3):‖iterD ℝ n (fun y=>fderiv ℝ F y (basis a) b) x‖≤
      ‖iterD ℝ (n+1) F x‖:=by
    have hb:= norm_iteratedFDeriv_clm_apply_const hd.contDiffAt
      (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞)) (x:=x) (c:=basis a)
    have hba:‖basis a‖=1:=by
      change ‖(PiLp.single 2 a (1:ℝ):Vec)‖=1
      simp
    rw [hba,one_mul,norm_iteratedFDeriv_fderiv] at hb
    exact (norm_iteratedFDeriv_coordinate (hd.clm_apply cdConst) n x b).trans hb
  rw [he]
  have haS:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) (curlB i)).contDiff.comp (hd.clm_apply (cdConst (c:=basis (curlA i))))
  have hbS:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) (curlA i)).contDiff.comp (hd.clm_apply (cdConst (c:=basis (curlB i))))
  exact (norm_iteratedFDeriv_sub_le haS hbS n x).trans ((add_le_add (ha _ _) (ha _ _)).trans_eq (by ring))
end RVM
end
namespace RVM
lemma datum_vel_integ {W:Type*} [NormGroup W] [NSpace ℝ W]
    [CompleteSpace W] {f:Phase→ ℝ} (hf:Cont f) (hc:CptSupp f)
    {H:Vec×Vec→ W} (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ))
    (x n:Vec) (hn:‖n‖=1):Integrable (fun v=>f (x,v)•H (n,v)):=by
  obtain ⟨K,hK,hz⟩:= datum_vel_supp hc
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hf.comp (continuous_const.prodMk cId)).smul
      (hH.comp_continuous (continuous_const.prodMk cId)
        (fun v=>⟨mem_sphere_zero_iff_norm.mpr hn,mem_univ v⟩))
  · exact HasCompactSupport.intro hK (fun v hv=>by rw [hz x v hv,zero_smul])
lemma datumWtSph_flux {f:Phase→ ℝ} (hf:Cont f) (hc:CptSupp f)
    {H:Vec×Vec→ Vec} (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ)) (t:ℝ) (x:Vec) :
    datumWtSph f (fun p=>dot p.1 (H (-p.1,p.2))) (t,x)=
      (4*Real.pi)⁻¹*(∫ a:Sphere,t*dot a.1 (∫ v,f (x+t•a.1,v)•H (-a.1,v)) ∂surfμ):=by
  unfold datumWtSph
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi:= datum_vel_integ hf hc hH (x+t•a.1) (-a.1) (by rw [norm_neg,sph_norm a])
  have he:= (innerSL ℝ a.1).integral_comp_comm hi
  simp only [innerSL_apply_apply,←dot_eq_inner,dot_smul_right] at he
  rw [←he]
lemma contOn_fluxWeight {H:Vec×Vec→ Vec}
    (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ)) :
    ContOn (fun p:Vec×Vec=>dot p.1 (H (-p.1,p.2))) (sphere (0:Vec) 1 ×ˢ univ):=by
  exact (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (hH.comp
    (continuous_fst.neg.prodMk cSnd).continuousOn (by
      intro p hp
      exact ⟨by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using hp.1,mem_univ _⟩)))
lemma datumWtSph_rho (d:Datum) (t:ℝ) (x:Vec) (i:Fin 3) :
    datumWtSph d.f₀ (fun p=>p.1 i) (t,x)=
      (4*Real.pi)⁻¹*(∫ a:Sphere,t*a.1 i*rho d.f₀ (x+t•a.1) ∂surfμ):=by
  unfold datumWtSph rho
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
section
namespace RVM
lemma cont_datumMagMom (i:Fin 3) :
    Cont (fun p:Vec×Vec=>p.1 (curlA i)*velocity p.2 (curlB i)-
      p.1 (curlB i)*velocity p.2 (curlA i)):=by
  have hp (j:Fin 3):Cont (fun v:Vec=>v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous
  exact ((hp _).comp cFst |>.mul ((hp _).comp ((contDiff_vel (k:=1)).continuous.comp cSnd))).sub
    ((hp _).comp cFst |>.mul ((hp _).comp ((contDiff_vel (k:=1)).continuous.comp cSnd)))
lemma norm_iteratedFDeriv_vec_le {U:Type*} [NormGroup U] [NSpace ℝ U]
    {F:U→ Vec} (hF:CD ℝ ∞ F) (n:ℕ) {C:ℝ} (hC:0≤C)
    (h:∀ i:Fin 3,∀ x,‖iterD ℝ n (fun y=>F y i) x‖≤C) (x:U) :
    ‖iterD ℝ n F x‖≤3*C:=by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hb (i:Fin 3):|(iterD ℝ n F x v) i|≤C*(∏ j,‖v j‖):=by
    have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).iteratedFDeriv_comp_left (x:=x)
      hF.contDiffAt (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞))
    have ha:= ((iterD ℝ n (fun y=>F y i) x).le_opNorm v).trans
      (mulRight (h i x) (Finset.prod_nonneg (fun _ _=>norm0 _)))
    change ‖iterD ℝ n ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i) ∘ F) x v‖≤_ at ha
    rw [he] at ha
    exact ha
  exact (norm_le_three_of_coordinate_bound (mul0 hC (Finset.prod_nonneg (fun _ _=>norm0 _))) hb).trans_eq (by ring)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma norm_iteratedFDeriv_const_smul {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f:U→ W}
    (hf:CD ℝ ∞ f) (n:ℕ) (c:ℝ) (x:U) :
    ‖iterD ℝ n (fun y=>c•f y) x‖=‖c‖*‖iterD ℝ n f x‖:=by
  rw [iteratedFDeriv_const_smul_apply' ((hf.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma derivWithin_Ici_eq_Icc_of_lt {W:Type*} [NormGroup W] [NSpace ℝ W]
    (f:ℝ→ W) {t T:ℝ} (ht:t<T) :
    derivWithin f (Ici 0) t=derivWithin f (Icc 0 T) t:=by
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds ht] with r hr
  change (0≤r) = (0≤r ∧ r≤T)
  exact propext ⟨fun h=>⟨h,hr.le⟩,fun h=>h.1⟩
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
section
section
def SplySmthSlab {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] (T:ℝ) (F:ℝ×U→ W):Prop :=
  (∀ t∈Icc (0:ℝ) T,CD ℝ ∞ (fun x=>F (t,x))) ∧
    ∀ k:ℕ,ContOn (fun p:ℝ×U=>iterD ℝ k (fun x=>F (p.1,x)) p.2)
      {p | p.1∈Icc (0:ℝ) T}
universe u
variable {U V W Z:Type u} [NormGroup U] [NSpace ℝ U]
  [NormGroup V] [NSpace ℝ V] [NormGroup W] [NSpace ℝ W]
  [NormGroup Z] [NSpace ℝ Z] {n:ℕ∞} {J:Set ℝ}
end
section
universe u
variable {U:Type u} [NormGroup U] [NSpace ℝ U] {n:ℕ∞} {J:Set ℝ}
end
universe u
variable {U V W Z:Type u} [NormGroup U] [NSpace ℝ U]
  [NormGroup V] [NSpace ℝ V] [NormGroup W] [NSpace ℝ W]
  [NormGroup Z] [NSpace ℝ Z] {n:ℕ∞} {J:Set ℝ}
end
section
section
universe u
variable {H V A:Type u} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
  [NormGroup V] [NSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ:Measure A} [IsFiniteMeasure μ] {v:A→ V} (hv:Cont v)
  {S:Set H} (hSc:IsClosed S) (hSv:Convex ℝ S) (hSu:UniqueDiffOn ℝ S)
end
universe u
variable {U V A:Type u} [NormGroup U] [NSpace ℝ U] [ProperSpace U]
  [NormGroup V] [NSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {μ:Measure A} [IsFiniteMeasure μ] {v:A→ V} (hv:Cont v)
  {T:ℝ} (hT:0<T) (n:ℕ)
end
universe u
variable {U W:Type u} [NormGroup U] [NSpace ℝ U] [ProperSpace U]
  [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
  {J:Set ℝ} {F G:ℝ×U→ W}
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma intg_annulus_polar {W:Type*} [NormGroup W] [NSpace ℝ W]
    {g:Vec→W} {ε R:ℝ} (hε:0<ε)
    (hg:IntegrableOn g (ball (0:Vec) R \ ball (0:Vec) ε)) :
    (∫z in ball (0:Vec) R \ ball (0:Vec) ε,g z)=
      ∫n:Sphere,∫r in Ico ε R,r^2•g (r•n.1) ∂volume ∂surfμ:=by
  classical
  let H:= (ball (0:Vec) R \ ball (0:Vec) ε).indicator g
  have hm:MeasurableSet (ball (0:Vec) R \ ball (0:Vec) ε):= measurableSet_ball.diff measurableSet_ball
  have hi:Integrable H:= (integrable_indicator_iff hm).mpr hg
  rw [←integral_indicator hm]
  change (∫z,H z)=_
  rw [intg_polar hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun n=>by
    dsimp only
    have he:∀r∈Ioi (0:ℝ),r^2•H (r•n.1)=
        (Ico ε R).indicator (fun r=>r^2•g (r•n.1)) r:=by
      intro r hr
      have hnorm:‖r•n.1‖=r:=by
        rw [normSmul,Real.norm_eq_abs,abs_of_pos hr,sph_norm,mul_one]
      have hmem:r•n.1∈ball (0:Vec) R \ ball (0:Vec) ε ↔ r∈Ico ε R:=by
        simp only [Set.mem_sdiff,mem_ball_zero_iff,hnorm,mem_Ico,not_lt]
        exact and_comm
      by_cases h:r∈Ico ε R
      · rw [show H (r•n.1)=g (r•n.1) from indicator_of_mem (hmem.mpr h) g,
          indicator_of_mem h]
      · rw [show H (r•n.1)=0 from indicator_of_notMem (fun hh=>h (hmem.mp hh)) g,
          smul_zero,indicator_of_notMem h]
    rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Ico]
    have hset:Ioi (0:ℝ) ∩ Ico ε R=Ico ε R:=by
      ext r
      simp only [mem_inter_iff,mem_Ioi,mem_Ico]
      exact ⟨fun h=>h.2,fun h=>⟨hε.trans_le h.1,h⟩⟩
    rw [hset])
end RVM
end
namespace RVM
def trAngularCore (n u:Vec):Vec :=
  ((1-dot u u)/(1-dot n u)^2)•(n-u)
def sourceAngularCore (n u b:Vec):Vec :=
  ((1-dot n u)^2)⁻¹•((dot n b)•(n-u)-(1-dot n u)•b)
lemma physElecKer_eulerian_split {r:ℝ} {n u:Vec} (b:Vec)
    (hr:r≠0) (hd:1-dot n u≠0) :
    (1-dot n u)•physElecKer r n u b =
      (r^2)⁻¹•trAngularCore n u+r⁻¹•sourceAngularCore n u b:=by
  ext i
  simp only [physElecKer,trAngularCore,sourceAngularCore,
    PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smulMul]
  field_simp
lemma crad_zero_smul {r:ℝ} (hr:0<r) (z:Vec) :
    coneRadius 0 (r•z)=r*coneRadius 0 z:=by
  simp only [coneRadius,zero_sub,norm_neg,normSmul,Real.norm_eq_abs,abs_of_pos hr]
lemma coneDir_zero_smul {r:ℝ} (hr:0<r) (z:Vec) :
    coneDir 0 (r•z)=coneDir 0 z:=by
  rw [coneDir,crad_zero_smul hr,zero_sub,←smul_neg,
    mul_inv_rev,smul_smul]
  rw [mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
  simp only [coneDir,zero_sub]
lemma contDiffAt_trAngularCore {U:Type*} [NormGroup U] [NSpace ℝ U]
    {n u:U→ Vec} {z:U} {k:ℕ∞ω}
    (hn:CDAt ℝ k n z) (hu:CDAt ℝ k u z)
    (hd:1-dot (n z) (u z)≠0) :
    CDAt ℝ k (fun w=>trAngularCore (n w) (u w)) z:=by
  have hdu:= contDiff_dot_pair.contDiffAt.comp z (hu.prodMk hu)
  have hdn:= contDiff_dot_pair.contDiffAt.comp z (hn.prodMk hu)
  exact ((contDiffAt_const.sub hdu).div ((contDiffAt_const.sub hdn).pow 2)
    (pow_ne_zero 2 hd)).smul (hn.sub hu)
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma divg_phase_first {F:Phase→ Vec} {p:Phase}
    (hF:DiffAt ℝ F p) :
    divergence (fun z=>F (z,p.2)) p.1 =
      ∑ j:Fin 3,(fderiv ℝ F p (basis j,0)) j:=by
  have hP:= (fdId (𝕜:=ℝ) p.1).prodMk (fdConst p.2 p.1)
  have hh:= hF.hasFDerivAt.comp p.1 hP
  change HasFDerivAt (fun z:Vec=>F (z,p.2)) _ p.1 at hh
  unfold divergence spPartial
  congr 1
  funext j
  rw [fderiv_vec_comp_at hh.differentiableAt j,hh.fderiv]
  rfl
lemma divg_phase_second {F:Phase→ Vec} {p:Phase}
    (hF:DiffAt ℝ F p) :
    divergence (fun z=>F (p.1,z)) p.2 =
      ∑ j:Fin 3,(fderiv ℝ F p (0,basis j)) j:=by
  have hP:= (fdConst p.1 p.2).prodMk (fdId (𝕜:=ℝ) p.2)
  have hh:= hF.hasFDerivAt.comp p.2 hP
  change HasFDerivAt (fun z:Vec=>F (p.1,z)) _ p.2 at hh
  unfold divergence spPartial
  congr 1
  funext j
  rw [fderiv_vec_comp_at hh.differentiableAt j,hh.fderiv]
  rfl
lemma cont_divg_phase_slices {U:Set Vec} {F:Phase→ Vec} {y:Vec}
    (hU:IsOpen U) (hy:y∈U) (hF:CDOn ℝ 1 F (U ×ˢ univ)) :
    Cont (fun v=>divergence (fun z=>F (z,v)) y) ∧
    Cont (fun v=>divergence (fun z=>F (y,z)) v):=by
  have hc:Cont (fun v:Vec=>fderiv ℝ F (y,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk cId) (fun _=>⟨hy,mem_univ _⟩)
  have hd (v:Vec):DiffAt ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  constructor
  · simp_rw [divg_phase_first (hd _)]
    exact continuous_finsetSum _ (fun j _=>
      (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp (hc.clm_apply cConst))
  · simp_rw [divg_phase_second (hd _)]
    exact continuous_finsetSum _ (fun j _=>
      (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp (hc.clm_apply cConst))
lemma phase_division_intg {U K:Set Vec} {g:Phase→ ℝ} {W V:Phase→ Vec}
    {y:Vec} {L:Vec→ ℝ}
    (hU:IsOpen U) (hK:IsCompact K) (hy:y∈U)
    (hg:CDOn ℝ 1 g (U ×ˢ univ))
    (hW:CDOn ℝ 1 W (U ×ˢ univ))
    (hV:CDOn ℝ 1 V (U ×ˢ univ))
    (hz:∀ z∈U,∀ v∉K,g (z,v)=0)
    (heq:∀ v,L v = divergence (fun z=>g (z,v)•W (z,v)) y+
      divergence (fun w=>g (y,w)•V (y,w)) v-
      g (y,v)*(divergence (fun z=>W (z,v)) y+divergence (fun w=>V (y,w)) v)) :
    Integrable L ∧ (∫ v,L v) =
      divergence (fun z=>∫ v,g (z,v)•W (z,v)) y-
      ∫ v,g (y,v)*(divergence (fun z=>W (z,v)) y+divergence (fun w=>V (y,w)) v):=by
  have hgw:= hg.smul hW
  have hgV:= hg.smul hV
  have hzw:∀ z∈U,∀ v∉K,(g (z,v)•W (z,v))=0:=by
    intro z hu v hv
    rw [hz z hu v hv,zero_smul]
  obtain ⟨hsi,hse⟩:= divg_intg_unif_supp hU hK hy hgw hzw
  change Integrable (fun v=>divergence (fun z=>g (z,v)•W (z,v)) y) at hsi
  change divergence (fun z=>∫ v,g (z,v)•W (z,v)) y =
    ∫ v,divergence (fun z=>g (z,v)•W (z,v)) y at hse
  have hvc:CD ℝ 1 (fun w=>g (y,w)•V (y,w)):=by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hgV.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).comp v
      (contDiffAt_const.prodMk contDiffAt_id)
  have hgs:CptSupp (fun v=>g (y,v)) :=
    cptSupp_of_zero_off hK (hz y hy)
  have hvcp:CptSupp (fun w=>g (y,w)•V (y,w)):= hgs.smul_right
  have hvi:= integ_divg_cpt hvc hvcp
  have hgc:Cont (fun v=>g (y,v)) :=
    hg.continuousOn.comp_continuous (continuous_const.prodMk cId) (fun _=>⟨hy,mem_univ _⟩)
  have hci:Integrable (fun v=>g (y,v)*(divergence (fun z=>W (z,v)) y+
      divergence (fun w=>V (y,w)) v)) :=
    (hgc.mul ((cont_divg_phase_slices hU hy hW).1.add
      (cont_divg_phase_slices hU hy hV).2)).integrable_of_hasCompactSupport hgs.mul_right
  have he:L = fun v=>divergence (fun z=>g (z,v)•W (z,v)) y+
      divergence (fun w=>g (y,w)•V (y,w)) v-
      g (y,v)*(divergence (fun z=>W (z,v)) y+divergence (fun w=>V (y,w)) v):= funext heq
  rw [he]
  refine ⟨(hsi.add hvi).sub hci,?_⟩
  have hsub:= integral_sub (hsi.add hvi) hci
  have hadd:= integral_add hsi hvi
  simp only [Pi.add_apply] at hsub hadd hse
  rw [hsub,hadd,intg_divg_zero hvc hvcp,add_zero,←hse]
lemma contDiffAt_coneSpCoeff_phase {k:ℕ∞ω} {x y v e:Vec} (hxy:x≠y) :
    CDAt ℝ k (fun z:Phase=>coneSpCoeff x z.1 z.2 e) (y,v):=by
  have hn:= (contDiffAt_coneDir (k:=k) hxy).comp (y,v) contDiffAt_fst
  have hu:CDAt ℝ k (fun z:Phase=>velocity z.2) (y,v) :=
    contDiff_vel.contDiffAt.comp (y,v) contDiffAt_snd
  have hde:= contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk (cdaConst (c:=e)))
  have hdu:= contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk hu)
  exact hde.div (contDiffAt_const.sub hdu) (cone_denom_pos v _ (coneDir_norm hxy)).ne'
lemma contOn_phase_divgs {U:Set Vec} {F:Phase→ Vec}
    (hU:IsOpen U) (hF:CDOn ℝ 1 F (U ×ˢ univ)) :
    ContOn (fun p:Phase=>divergence (fun z=>F (z,p.2)) p.1) (U ×ˢ univ) ∧
    ContOn (fun p:Phase=>divergence (fun z=>F (p.1,z)) p.2) (U ×ˢ univ):=by
  have hc:= hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl
  have hd (p:Phase) (hp:p∈U ×ˢ univ):DiffAt ℝ F p :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
  have hb (e:Phase) (j:Fin 3) :
      ContOn (fun p=>(fderiv ℝ F p e) j) (U ×ˢ univ) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp_continuousOn
      (hc.clm_apply continuousOn_const)
  constructor
  · apply ContinuousOn.congr (continuousOn_finsetSum _ (fun j _=>hb (basis j,0) j))
    intro p hp
    exact divg_phase_first (hd p hp)
  · apply ContinuousOn.congr (continuousOn_finsetSum _ (fun j _=>hb (0,basis j) j))
    intro p hp
    exact divg_phase_second (hd p hp)
lemma contOn_divg_of_isOpen {U:Set Vec} {F:Vec→ Vec}
    (hU:IsOpen U) (hF:CDOn ℝ 1 F U):ContOn (divergence F) U:=by
  have hc:= hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have hd (p:Vec) (hp:p∈U):DiffAt ℝ F p :=
    (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  apply ContinuousOn.congr (f:=fun p=>∑ j:Fin 3,(fderiv ℝ F p (basis j)) j)
  · apply continuousOn_finsetSum
    intro j _
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp_continuousOn
      (hc.clm_apply continuousOn_const)
  · intro p hp
    unfold divergence spPartial
    simp_rw [fderiv_vec_comp_at (hd p hp)]
lemma phase_division_annulus {U K:Set Vec} {g:Phase→ ℝ} {W V:Phase→ Vec}
    {L:Phase→ ℝ} {ε R T:ℝ}
    (hU:IsOpen U) (hK:IsCompact K) (hε:0<ε) (hεR:ε≤R) (hRT:R<T)
    (hdom:∀ z:Vec,0<‖z‖→ ‖z‖<T→ z∈U)
    (hg:CDOn ℝ 1 g (U ×ˢ univ))
    (hW:CDOn ℝ 1 W (U ×ˢ univ))
    (hV:CDOn ℝ 1 V (U ×ˢ univ))
    (hz:∀ z∈U,∀ v∉K,g (z,v)=0)
    (heq:∀ z∈U,∀ v,L (z,v)=divergence (fun y=>g (y,v)•W (y,v)) z+
      divergence (fun w=>g (z,w)•V (z,w)) v-
      g (z,v)*(divergence (fun y=>W (y,v)) z+divergence (fun w=>V (z,w)) v)) :
    (∫ z in ball (0:Vec) R \ ball (0:Vec) ε,∫ v,L (z,v)) =
      (∫ n:Sphere,R^2*dot n.1 (∫ v,g (R•n.1,v)•W (R•n.1,v)) ∂surfμ)-
      (∫ n:Sphere,ε^2*dot n.1 (∫ v,g (ε•n.1,v)•W (ε•n.1,v)) ∂surfμ)-
      ∫ z in ball (0:Vec) R \ ball (0:Vec) ε,∫ v,
        g (z,v)*(divergence (fun y=>W (y,v)) z+divergence (fun w=>V (z,w)) v):=by
  let F:Vec→ Vec:= fun z=>∫ v,g (z,v)•W (z,v)
  have hF:CDOn ℝ 1 F U :=
    contDiffOn_intg_unif_supp hU hK (hg.smul hW) (by
      intro z hu v hv
      change g (z,v)•W (z,v)=0
      rw [hz z hu v hv,zero_smul])
  let A:= ball (0:Vec) R \ ball (0:Vec) ε
  let C:= closedBall (0:Vec) R \ ball (0:Vec) ε
  have hC:IsCompact C:= (isCompact_closedBall _ _).diff isOpen_ball
  have hAU:A⊆C:= fun z hz=>⟨ball_subset_closedBall hz.1,hz.2⟩
  have hCU:C⊆U:=by
    intro z hz
    have hzr:‖z‖≤R:=by simpa only [mem_closedBall_zero_iff] using hz.1
    have hze:ε≤‖z‖:=by simpa only [mem_ball_zero_iff,not_lt] using hz.2
    exact hdom z (hε.trans_le hze) (hzr.trans_lt hRT)
  have hDz:IntegrableOn (divergence F) A :=
    (((contOn_divg_of_isOpen hU hF).mono hCU).integrableOn_compact hC).mono_set hAU
  let B:Phase→ ℝ:= fun p=>
    g p*(divergence (fun y=>W (y,p.2)) p.1+divergence (fun w=>V (p.1,w)) p.2)
  have hB:ContOn B (U ×ˢ univ):= hg.continuousOn.mul
    ((contOn_phase_divgs hU hW).1.add (contOn_phase_divgs hU hV).2)
  have hBi:ContOn (fun z=>∫ v,B (z,v)) U:=by
    apply continuousOn_integral_of_compact_support (k:=K) hK hB
    intro z v hu hv
    dsimp [B]
    rw [hz z hu v hv,zero_mul]
  have hBint:IntegrableOn (fun z=>∫ v,B (z,v)) A :=
    (hBi.mono hCU).integrableOn_compact hC |>.mono_set hAU
  have hD:= divg_annulus_local hε hεR hRT (F:=F) (by
    intro z hz ht
    exact hF.contDiffAt (hU.mem_nhds (hdom z hz ht)))
  have he (z:Vec) (hzA:z∈A):(∫ v,L (z,v))=divergence F z-∫ v,B (z,v) :=
    (phase_division_intg hU hK (hCU (hAU hzA)) hg hW hV hz (heq z (hCU (hAU hzA)))).2
  rw [setIntegral_congr_fun (g:=fun z=>divergence F z-∫v,B (z,v))
    (measurableSet_ball.diff measurableSet_ball) he,integral_sub hDz hBint,hD]
end RVM
end
namespace RVM
def spTranslatePart (x:Vec) (f:Particle):Particle :=
  fun p=>f (p.1,x+p.2.1,p.2.2)
lemma spTranslatePart_add (x:Vec) (f:Particle) :
    spTranslatePart x f = fun p=>f ((0,x,0)+p):=by
  funext p
  change f (p.1,x+p.2.1,p.2.2) = f (0+p.1,x+p.2.1,0+p.2.2)
  rw [zero_add,zero_add]
lemma fderiv_spTranslatePart (x:Vec) (f:Particle) (p:ℝ×Phase) :
    fderiv ℝ (spTranslatePart x f) p = fderiv ℝ f (p.1,x+p.2.1,p.2.2):=by
  rw [spTranslatePart_add,fderiv_comp_add_left]
  change fderiv ℝ f (0+p.1,x+p.2.1,0+p.2.2)=_
  rw [zero_add,zero_add]
lemma sh_ret_local_data {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0≤t) (x:Vec) :
    ∃ K:Set Vec,IsCompact K ∧
      CDOn ℝ 1 (retDens (spTranslatePart x s.f) t 0)
        (retSpaceDomain t 0 ×ˢ univ) ∧
      ∀ z∈retSpaceDomain t 0,∀ v∉K,
        retDens (spTranslatePart x s.f) t 0 (z,v)=0:=by
  obtain ⟨K,hK,hg,hz⟩:= ret_local_data hf hc ht x
  have hmap (z:Vec) (hz:z∈retSpaceDomain t 0):x+z∈retSpaceDomain t x:=by
    refine ⟨?_,?_⟩
    · intro he
      have hh:z=0:= add_left_cancel (show x+z=x+0 by simpa only [add_zero] using he.symm)
      exact hz.1 hh.symm
    · rw [crad_add]
      simpa only [coneRadius,zero_sub,norm_neg] using hz.2
  refine ⟨K,hK,?_,?_⟩
  · have hshift:CD ℝ 1 (fun p:Phase=>(x+p.1,p.2)) :=
      ((cdConst (c:=x)).add cdFst).prodMk cdSnd
    have hm:MapsTo (fun p:Phase=>(x+p.1,p.2))
        (retSpaceDomain t 0 ×ˢ univ) (retSpaceDomain t x ×ˢ univ) :=
      fun p hp=>⟨hmap p.1 hp.1,hp.2⟩
    have hh:= hg.comp hshift.contDiffOn hm
    convert hh using 1
    funext p
    simp [retDens,spTranslatePart,coneRadius]
  · intro z hzu v hv
    have hh:= hz (x+z) (hmap z hzu) v hv
    simpa [retDens,spTranslatePart,coneRadius] using hh
lemma sh_ret_sp_divg {f:Particle} {K:Phase→ Vec} {k:Phase→ ℝ}
    {x z v e:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius 0 z,x+z,v)) (hz:(0:Vec)≠z)
    (hK:DiffAt ℝ K (z,v)) (hk:DiffAt ℝ k (z,v))
    (heq:fderiv ℝ f (t-coneRadius 0 z,x+z,v) (1,velocity v,K (z,v))=0) :
    k (z,v)*fderiv ℝ f (t-coneRadius 0 z,x+z,v) (0,e,0)=
      divergence (fun y=>(f (t-coneRadius 0 y,x+y,v)*k (y,v))•coneSpLift 0 y v e) z+
      divergence (fun w=>(f (t-coneRadius 0 z,x+z,w)*k (z,w)) •
        (coneSpCoeff 0 z w e•K (z,w))) v-
      f (t-coneRadius 0 z,x+z,v)*
        (divergence (fun y=>k (y,v)•coneSpLift 0 y v e) z+
          divergence (fun w=>k (z,w)•(coneSpCoeff 0 z w e•K (z,w))) v):=by
  have hf':DiffAt ℝ (spTranslatePart x f) (t-coneRadius 0 z,z,v):=by
    rw [spTranslatePart_add]
    apply DifferentiableAt.comp (f:=fun p:ℝ×Phase=>(0,x,0)+p) _ ?_
      ((daConst _).add daId)
    change DiffAt ℝ f (0+(t-coneRadius 0 z),x+z,0+v)
    simpa only [zero_add] using hf
  have heq':fderiv ℝ (spTranslatePart x f) (t-coneRadius 0 z,z,v)
      (1,velocity v,K (z,v))=0:=by
    rw [fderiv_spTranslatePart]
    exact heq
  have hh:= ret_sp_divg (e:=e) hf' hz hK hk heq'
  simpa only [fderiv_spTranslatePart,spTranslatePart] using hh
lemma ret_sp_annulus {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x e:Vec} {t ε R:ℝ} (hε:0<ε) (hεR:ε≤R) (hRt:R<t)
    {k:Phase→ ℝ} {K:Phase→ Vec}
    (hk:CDOn ℝ 1 k (retSpaceDomain t 0 ×ˢ univ))
    (hK:CDOn ℝ 1 K (retSpaceDomain t 0 ×ˢ univ))
    (heq:∀ z∈retSpaceDomain t 0,∀ v,
      fderiv ℝ s.f (t-coneRadius 0 z,x+z,v) (1,velocity v,K (z,v))=0) :
    (∫ z in ball (0:Vec) R \ ball (0:Vec) ε,
      ∫ v,k (z,v)*fderiv ℝ s.f (t-coneRadius 0 z,x+z,v) (0,e,0)) =
      (∫ n:Sphere,R^2*dot n.1 (∫ v,
        (s.f (t-R,x+R•n.1,v)*k (R•n.1,v))•coneSpLift 0 (R•n.1) v e) ∂surfμ)-
      (∫ n:Sphere,ε^2*dot n.1 (∫ v,
        (s.f (t-ε,x+ε•n.1,v)*k (ε•n.1,v))•coneSpLift 0 (ε•n.1) v e) ∂surfμ)-
      ∫ z in ball (0:Vec) R \ ball (0:Vec) ε,∫ v,
        s.f (t-coneRadius 0 z,x+z,v)*
        (divergence (fun y=>k (y,v)•coneSpLift 0 y v e) z+
          divergence (fun w=>k (z,w)•(coneSpCoeff 0 z w e•K (z,w))) v):=by
  have ht:0<t:= (hε.trans_le hεR).trans hRt
  obtain ⟨S,hS,hg,hzero⟩:= sh_ret_local_data hf hc ht.le x
  have hU:= isOpen_retSpaceDomain t 0
  have hco:CDOn ℝ 1 (fun z:Phase=>coneSpCoeff 0 z.1 z.2 e)
      (retSpaceDomain t 0 ×ˢ univ):= fun p hp=>
    (contDiffAt_coneSpCoeff_phase hp.1.1).contDiffWithinAt
  have hu:CDOn ℝ 1 (fun z:Phase=>velocity z.2) (retSpaceDomain t 0 ×ˢ univ) :=
    (contDiff_vel.comp cdSnd).contDiffOn
  have hW:CDOn ℝ 1 (fun z:Phase=>k z•coneSpLift 0 z.1 z.2 e)
      (retSpaceDomain t 0 ×ˢ univ) :=
    hk.smul ((contDiffOn_const (c:=e)).add (hco.smul hu))
  have hV:CDOn ℝ 1 (fun z:Phase=>k z•(coneSpCoeff 0 z.1 z.2 e•K z))
      (retSpaceDomain t 0 ×ˢ univ):= hk.smul (hco.smul hK)
  have hh:= phase_division_annulus
    (L:=fun p=>k p*fderiv ℝ s.f (t-coneRadius 0 p.1,x+p.1,p.2) (0,e,0))
    hU hS hε hεR hRt (by
      intro z hz hzt
      refine ⟨(norm_pos_iff.mp hz).symm,?_⟩
      simpa only [coneRadius,zero_sub,norm_neg] using sub_pos.mpr hzt)
    hg hW hV hzero (by
      intro z hzu v
      have hp:= sh_ret_sp_divg (e:=e)
        (part_diffAt_pos hf hzu.2 (x+z) v) hzu.1
        ((hK.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hzu,mem_univ _⟩)).differentiableAt (by simp))
        ((hk.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hzu,mem_univ _⟩)).differentiableAt (by simp))
        (heq z hzu v)
      simpa only [retDens,spTranslatePart,smul_smul,smulMul,mul_assoc] using hp)
  have hrad (a:ℝ) (ha:0≤a) (n:Sphere):coneRadius 0 (a•n.1)=a:=by
    simp only [coneRadius,zero_sub,norm_neg,normSmul,Real.norm_of_nonneg ha,sph_norm,mul_one]
  simpa only [retDens,spTranslatePart,smul_smul,smulMul,mul_assoc,
    hrad R (hε.le.trans hεR),hrad ε hε.le] using hh
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def trConeCoeff (i:Fin 3) (p:Phase):ℝ :=
  ((coneRadius 0 p.1)^2)⁻¹*trAngularCore (coneDir 0 p.1) (velocity p.2) i
def coneLorentz (s:Solution) (t:ℝ) (x:Vec) (p:Phase):Vec :=
  s.E (t-coneRadius 0 p.1,x+p.1)+cross (velocity p.2) (s.B (t-coneRadius 0 p.1,x+p.1))
lemma trConeCoeff_contDiffAt (i:Fin 3) {p:Phase} (hp:p.1≠0) :
    CDAt ℝ 1 (trConeCoeff i) p:=by
  have hz:(0:Vec)≠p.1:= hp.symm
  have hr:= (contDiffAt_crad (k:=1) hz).comp p contDiffAt_fst
  have hn:= (contDiffAt_coneDir (k:=1) hz).comp p contDiffAt_fst
  have hu:CDAt ℝ 1 (fun z:Phase=>velocity z.2) p :=
    contDiff_vel.contDiffAt.comp p contDiffAt_snd
  have hA:= contDiffAt_trAngularCore hn hu (cone_denom_pos p.2 _ (coneDir_norm hz)).ne'
  have hi:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp p hA
  exact ((hr.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))).mul hi
lemma coneLorentz_contDiffAt {s:Solution}
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    {t:ℝ} (x:Vec) {p:Phase} (hp:p.1≠0) (ht:0<t-coneRadius 0 p.1) :
    CDAt ℝ 1 (coneLorentz s t x) p:=by
  have hr:= (contDiffAt_crad (k:=1) hp.symm).comp p contDiffAt_fst
  have hu:CDAt ℝ 1 (fun z:Phase=>velocity z.2) p :=
    contDiff_vel.contDiffAt.comp p contDiffAt_snd
  have ha:CDAt ℝ 1 (fun z:Phase=>(t-coneRadius 0 z.1,x+z.1)) p :=
    (contDiffAt_const.sub hr).prodMk (contDiffAt_const.add contDiffAt_fst)
  have he:= (field_contDiffAt_pos hE ht (x+p.1)).comp p ha
  have hb:= (field_contDiffAt_pos hB ht (x+p.1)).comp p ha
  exact he.add (contDiff_cross.contDiffAt.comp p (hu.prodMk hb))
end RVM
end
end OAI
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι]
def sourceSlice (s:Solution ι) (b:ι):RVM.Solution:= ⟨s.f b,s.E,s.B⟩
omit [Fintype ι] in
lemma sourceSlice_cpt {s:Solution ι} (hc:CptOnFinHors s) (b:ι) :
    RVM.CptOnFinHors (sourceSlice s b):=by
  intro T ht
  obtain ⟨K,hK,h⟩:= hc T ht
  exact ⟨K,hK,h b⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {s:Solution ι} {d:Datum ι}
def kerSlice (σ:Species ι) (s:Solution ι) (b:ι):RVM.Solution :=
  ⟨s.f b,fun p=>σ.kappa b•s.E p,fun p=>σ.kappa b•s.B p⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS.MomentDivision
open OAI.RVM
section
lemma cls_ret_elec_intg_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    (∫ v:RVM.Vec,((coneRadius x y)^2)⁻¹*coneDir x y i*s.f (t-coneRadius x y,y,v) +
      (coneDir x y i-RVM.velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v:RVM.Vec,s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDir x y) (RVM.velocity v))*
        physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
          (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
            RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) -
      RVM.divergence (fun z=>∫ v:RVM.Vec,
        (retDens s.f t x (z,v)*retardedG x (z,v) i)•RVM.velocity v) y:=by
  have hG:∀ z∈retSpaceDomain t x,∀ v,
      CDAt ℝ 1 (fun z=>retardedG x z i) (z,v):=by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retG hz.1)
  have hu:Cont RVM.velocity:= (contDiff_vel (k:=1)).continuous
  have hd:Cont (fun v=>1-RVM.dot (coneDir x y) (RVM.velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hki:Cont (fun v=>physElecKer (coneRadius x y) (coneDir x y)
      (RVM.velocity v) (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
        RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hk
  have hid:= cls_ret_intg_ident
    (L:= fun v=>((coneRadius x y)^2)⁻¹*coneDir x y i*s.f (t-coneRadius x y,y,v) +
      (coneDir x y i-RVM.velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [retDens,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf':= part_diffAt_pos hf ht y v
  have hv:fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,RVM.velocity v,s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))=0:=by
    exact heq ht
      ((sub_le_self t (norm0 (x-y))).trans_lt hth) y v
  simpa only [retDens,mul_assoc] using ret_elec_dens_ident hf' hxy hv i
lemma cls_ret_mag_intg_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    (∫ v:RVM.Vec,-((coneRadius x y)^2)⁻¹*RVM.cross (coneDir x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v) -
      RVM.cross (coneDir x y) (RVM.velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v:RVM.Vec,s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDir x y) (RVM.velocity v))*
        RVM.cross (coneDir x y) (physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
          (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
            RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y))))) i) -
      RVM.divergence (fun z=>∫ v:RVM.Vec,
        (retDens s.f t x (z,v)*retardedH x (z,v) i)•RVM.velocity v) y:=by
  have hG:∀ z∈retSpaceDomain t x,∀ v,
      CDAt ℝ 1 (fun z=>retardedH x z i) (z,v):=by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retH hz.1)
  have hu:Cont RVM.velocity:= (contDiff_vel (k:=1)).continuous
  have hd:Cont (fun v=>1-RVM.dot (coneDir x y) (RVM.velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hkc:Cont (fun v=>RVM.cross (coneDir x y)
      (physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
          RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))))) :=
    (contDiff_cross (k:=1)).continuous.comp (continuous_const.prodMk hk)
  have hki:Cont (fun v=>RVM.cross (coneDir x y)
      (physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
          RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y))))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hkc
  have hid:= cls_ret_intg_ident
    (L:= fun v=>-((coneRadius x y)^2)⁻¹*RVM.cross (coneDir x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v) -
      RVM.cross (coneDir x y) (RVM.velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [retDens,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf':= part_diffAt_pos hf ht y v
  have hv:fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,RVM.velocity v,s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))=0:=by
    exact heq ht
      ((sub_le_self t (norm0 (x-y))).trans_lt hth) y v
  simpa only [retDens,mul_assoc] using ret_mag_dens_ident hf' hxy hv i
lemma cls_ret_elec_mom_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    ((coneRadius x y)^2)⁻¹*coneDir x y i*RVM.rho (fun z=>s.f (t-coneRadius x y,z)) y +
      (coneDir x y i/coneRadius x y)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.rho (fun z=>s.f (p.1,z)) p.2) (1,0) (t-coneRadius x y,y) -
      (coneRadius x y)⁻¹*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 i) (1,0) (t-coneRadius x y,y) =
    (∫ v:RVM.Vec,s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDir x y) (RVM.velocity v))*
      physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) -
    RVM.divergence (fun z=>∫ v:RVM.Vec,
      (retDens s.f t x (z,v)*retardedG x (z,v) i)•RVM.velocity v) y:=by
  have hr:RegPart s.f:= ⟨hf,hc⟩
  have hvel:CD ℝ 1 (fun v=>RVM.velocity v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp contDiff_vel
  have hfI:Integrable (fun v:RVM.Vec=>s.f (t-coneRadius x y,y,v)):=by
    simpa only [one_mul] using hr.scalar_mom_integ (cConst (y:=(1:ℝ))) ht.le y
  have htI:Integrable (fun v:RVM.Vec=>fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)):=by
    simpa only [one_mul] using hr.time_mom_integ (cConst (y:=(1:ℝ))) ht y
  have hjI:= hr.time_mom_integ hvel.continuous ht y
  have hsum:Integrable (fun v:RVM.Vec=>
      ((coneRadius x y)^2)⁻¹*coneDir x y i*s.f (t-coneRadius x y,y,v) +
      (coneDir x y i/coneRadius x y)*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) :=
    (hfI.const_mul _).add (htI.const_mul _)
  rw [dirD_rho hr ht y,dirD_curr_comp hr ht y i,RVM.rho]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hfI.const_mul _) (htI.const_mul _),
    ← integral_sub hsum (hjI.const_mul _)]
  convert cls_ret_elec_intg_ident_bef hf hc heq hxy ht hth i using 1
  congr 1
  funext v
  dsimp only
  ring
lemma cls_ret_mag_mom_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    -((coneRadius x y)^2)⁻¹*RVM.cross (coneDir x y) (RVM.current (fun z=>s.f (t-coneRadius x y,z)) y) i -
      (coneRadius x y)⁻¹*(coneDir x y (curlA i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        coneDir x y (curlB i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y)) =
      retMagDens s t x y i - RVM.divergence (retMagFlux s t x i) y:=by
  have hr:RegPart s.f:= ⟨hf,hc⟩
  have hcv:CD ℝ 1 (fun v:RVM.Vec=>RVM.cross (coneDir x y) (RVM.velocity v) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp
      (contDiff_cross.comp (contDiff_const.prodMk contDiff_vel))
  have hi:= hr.mom_integ (contDiff_vel (k:=1)).continuous ht.le y
  have hcross:RVM.cross (coneDir x y) (RVM.current (fun z=>s.f (t-coneRadius x y,z)) y) i =
      ∫ v:RVM.Vec,RVM.cross (coneDir x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v):=by
    have hi':= (crossCLM (coneDir x y)).integrable_comp hi
    have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hi'
    unfold RVM.current
    rw [← intg_cross_left hi]
    simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smulMul,mul_comm] using he.symm
  have hdt:coneDir x y (curlA i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        coneDir x y (curlB i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y) =
      ∫ v:RVM.Vec,RVM.cross (coneDir x y) (RVM.velocity v) i*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0):=by
    have hInt (k:Fin 3):Integrable (fun v:RVM.Vec=>RVM.velocity v k*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)):= hr.time_mom_integ
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).continuous.comp (contDiff_vel (k:=1)).continuous) ht y
    rw [dirD_curr_comp hr ht y,dirD_curr_comp hr ht y,
      ← integral_const_mul,← integral_const_mul,← integral_sub ((hInt _).const_mul _) ((hInt _).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [cross_apply_cyclic]
    ring
  rw [hcross,hdt,retMagDens_comp hf hc hxy ht.le i,
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hr.scalar_mom_integ hcv.continuous ht.le y).const_mul _)
      ((hr.time_mom_integ hcv.continuous ht y).const_mul _)]
  unfold retMagFlux
  convert cls_ret_mag_intg_ident_bef hf hc heq hxy ht hth i using 1
  congr 1
  funext v
  dsimp only
  ring
def VB (s:RVM.Solution) (H:ℝ):Prop :=
  CDOn ℝ 1 s.f RVM.partHalfSpace ∧ CDOn ℝ 1 s.E RVM.fieldHalfSpace ∧
  CDOn ℝ 1 s.B RVM.fieldHalfSpace ∧ True ∧ True ∧ True ∧ RVM.CptOnFinHors s ∧
  (∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,
    fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) ∧ True
lemma contDiff_sh_moms_bef {s:RVM.Solution} {H:ℝ} (hs:VB s H)
    (hm:RVM.SmthOnFinHors s) {a:ℝ} (ha:0<a) :
    CD ℝ ∞ (shiftedRho s a) ∧ CD ℝ ∞ (shCurr s a) :=
  ⟨contDiff_posTimeShift ha (fun _p hp=>(hm.moms_pos hs.2.2.2.2.2.2.1 hp).1),
   contDiff_posTimeShift ha (fun _p hp=>(hm.moms_pos hs.2.2.2.2.2.2.1 hp).2)⟩
lemma VB.regPart {s:RVM.Solution} {H:ℝ}
    (hs:VB s H):RegPart s.f:= ⟨hs.1,hs.2.2.2.2.2.2.1⟩
lemma elecMomDens_actual_bef {s:RVM.Solution} {H:ℝ}
    (hs:VB s H) (hm:RVM.SmthOnFinHors s) {a T:ℝ} (ha:0<a) (hH:a+T < H)
    (x:RVM.Vec) (i:Fin 3) {z:RVM.Vec} (hz:z≠0) (hzt:‖z‖<T) :
    elecMomDens (shiftedRho s a) (shCurr s a) T x i z =
      retElecDens s (a+T) x (x+z) i -
      RVM.divergence (retElecFlux s (a+T) x i) (x+z):=by
  have hc:= hs.2.2.2.2.2.2.1
  have hxy:x≠x+z:=by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht:0<a+T-coneRadius x (x+z):=by rw [crad_add]; linarith
  have hp:0<a+(T-‖z‖):=by linarith
  have hρ:= (hm.moms_pos hc (p:=(a+(T-‖z‖),x+z)) hp).1
  have hj:= (hm.moms_pos hc (p:=(a+(T-‖z‖),x+z)) hp).2
  have hji:DiffAt ℝ (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 i)
      (a+(T-‖z‖),x+z) :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp _ hj).differentiableAt (by simp)
  have herr:(fun p=>shCurr s a p i)=
      posTimeShift a (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 i):=by
    funext p
    simp only [shCurr,posTimeShift,posTimeExtend,PiLp.smul_apply,smulMul]
  unfold elecMomDens
  rw [herr]
  have hρeq:shiftedRho s a (T-‖z‖,x+z)=RVM.rho (fun q=>s.f (a+(T-‖z‖),q)) (x+z) :=
    posTimeShift_eq ha (sub_nonneg.mpr hzt.le) _ _
  rw [hρeq]
  unfold dirD shiftedRho
  rw [fderiv_posTimeShift ha (sub_nonneg.mpr hzt.le) _ (hρ.differentiableAt (by simp)),
    fderiv_posTimeShift ha (sub_nonneg.mpr hzt.le) _ hji]
  have he:= cls_ret_elec_mom_ident_bef hs.1 hc hs.2.2.2.2.2.2.2.1 hxy ht hH i
  rw [← retElecDens_comp hs.1 hc hxy ht.le i] at he
  change _ = _ - RVM.divergence (retElecFlux s (a+T) x i) (x+z) at he
  rw [← he]
  simp only [crad_add,coneDir_add,PiLp.neg_apply,PiLp.smul_apply,smulMul,
    dirD,show a+T-‖z‖=a+(T-‖z‖) by ring]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
private lemma phys_flux_intg {x:RVM.Vec} {a T:ℝ} (ha:0<a) (hT:0<T)
    {M D:RVM.Vec→ ℝ} {F:RVM.Vec→ RVM.Vec}
    (hm:IntegrableOn M (ball 0 T)) (hd:IntegrableOn D (ball 0 T))
    (he:∀ z≠0,‖z‖<T→ M z = D z - RVM.divergence F (x+z))
    (hF:CDOn ℝ 1 F (retSpaceDomain (a+T) x))
    (hz:Tendsto (fun r:ℝ=>∫ n:Sphere,r^2*RVM.dot n.1 (F (x+r•n.1)) ∂surfμ) (𝓝[>] 0) (𝓝 0)) :
    (∫ z in ball 0 T,M z) = (∫ z in ball 0 T,D z) - ∫ n:Sphere,T^2*RVM.dot n.1 (F (x+T•n.1)) ∂surfμ:=by
  let G:= fun z=>F (x+z)
  have hG (z:RVM.Vec) (h:0<‖z‖) (ht:‖z‖<a+T):CDAt ℝ 1 G z:=by
    have hm':x+z∈retSpaceDomain (a+T) x:= ⟨by simpa using (norm_pos_iff.mp h),by rw [crad_add]; linarith⟩
    exact (hF.contDiffAt ((isOpen_retSpaceDomain _ _).mem_nhds hm')).comp z (contDiffAt_const.add contDiffAt_id)
  have v:= cone_balance hT (show T<a+T by linarith) hm hd (F:=G) (fun z h₀ h=>by
    change RVM.divergence (fun z=>F (x+z)) z = _
    rw [divg_add_right,he z h₀ h]; ring) hG hz
  dsimp only [G] at v; linarith
lemma magMomDens_actual_bef {s:RVM.Solution} {H:ℝ}
    (hs:VB s H) (hm:RVM.SmthOnFinHors s) {a T:ℝ} (ha:0<a) (hH:a+T < H)
    (x:RVM.Vec) (i:Fin 3) {z:RVM.Vec} (hz:z≠0) (hzt:‖z‖<T) :
    magMomDens (shCurr s a) T x i z =
      retMagDens s (a+T) x (x+z) i -
      RVM.divergence (retMagFlux s (a+T) x i) (x+z):=by
  have hc:= hs.2.2.2.2.2.2.1
  have hxy:x≠x+z:=by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht:0<a+T-coneRadius x (x+z):=by rw [crad_add]; linarith
  have hp:0<a+(T-‖z‖):=by linarith
  have hj:= (hm.moms_pos hc (p:=(a+(T-‖z‖),x+z)) hp).2
  have hji (k:Fin 3):DiffAt ℝ
      (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 k) (a+(T-‖z‖),x+z) :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).contDiff.contDiffAt.comp _ hj).differentiableAt (by simp)
  have herr (k:Fin 3):(fun p=>shCurr s a p k)=
      posTimeShift a (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 k):=by
    funext p
    simp only [shCurr,posTimeShift,posTimeExtend,PiLp.smul_apply,smulMul]
  have hjder (k:Fin 3):dirD (fun p=>shCurr s a p k) (1,0) (T-‖z‖,x+z) =
      dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 k) (1,0) (a+(T-‖z‖),x+z):=by
    rw [herr]
    unfold dirD
    rw [fderiv_posTimeShift ha (sub_nonneg.mpr hzt.le) _ (hji k)]
  have hjval:shCurr s a (T-‖z‖,x+z)=RVM.current (fun q=>s.f (a+(T-‖z‖),q)) (x+z) :=
    posTimeShift_eq ha (sub_nonneg.mpr hzt.le) _ _
  unfold magMomDens
  rw [hjder,hjder,hjval]
  have he:= cls_ret_mag_mom_ident_bef hs.1 hc hs.2.2.2.2.2.2.2.1 hxy ht hH i
  rw [← he,cross_apply_cyclic]
  simp only [crad_add,coneDir_add,PiLp.neg_apply,PiLp.smul_apply,smulMul,
    show a+T-‖z‖=a+(T-‖z‖) by ring]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
end
end OAI.RVMS.MomentDivision
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {s:Solution ι} {d:Datum ι}
lemma dirD_finsum {F:ι→ ℝ×Vec→ ℝ} (c:ι→ ℝ) (hF:∀ b,Differentiable ℝ (F b))
    (e p:ℝ×Vec) :
    RVM.dirD (fun q=>∑ b,c b * F b q) e p = ∑ b,c b * RVM.dirD (F b) e p:=by
  have h:HasFDerivAt (fun q=>∑ b,c b * F b q) (∑ b,c b•fderiv ℝ (F b) p) p :=
    HasFDerivAt.fun_sum (fun b _=>((hF b p).hasFDerivAt.const_mul (c b)))
  simp only [RVM.dirD,h.fderiv,ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.coe_smul',Pi.smul_apply,
    smulMul]
lemma vec_finsum_apply (c:ι→ ℝ) (j:ι→ Vec) (k:Fin 3) :
    (∑ b,c b•j b) k = ∑ b,c b * j b k:=by
  simp
def totalRho (σ:Species ι) (s:Solution ι):ℝ×Vec→ ℝ :=
  fun p=>∑ b,σ.weight b * RVM.rho (fun z=>s.f b (p.1,z)) p.2
def totalCurr (σ:Species ι) (s:Solution ι):RVM.Field :=
  fun p=>∑ b,σ.weight b•RVM.current (fun z=>s.f b (p.1,z)) p.2
lemma shift_totalRho (a:ℝ):RVM.posTimeShift a (totalRho σ s) =
    fun p=>∑ b,σ.weight b * RVM.shiftedRho (kerSlice σ s b) a p:=by
  funext p
  simp only [RVM.posTimeShift,RVM.posTimeExtend,RVM.shiftedRho,totalRho,smulMul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [kerSlice]
  ring
lemma shift_totalCurr (a:ℝ):RVM.posTimeShift a (totalCurr σ s) =
    fun p=>∑ b,σ.weight b•RVM.shCurr (kerSlice σ s b) a p:=by
  funext p
  simp only [RVM.posTimeShift,RVM.posTimeExtend,RVM.shCurr,totalCurr,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [kerSlice]
  exact smul_comm _ _ _
def fieldOnly (s:Solution ι):RVM.Solution:= ⟨fun _=>0,s.E,s.B⟩
omit [Fintype ι] in
lemma fieldOnly_smth (hm:SmthOnFinHors s):RVM.SmthOnFinHors (fieldOnly s) :=
  fun T hT=>⟨contDiffOn_const,(hm T hT).2.1,(hm T hT).2.2⟩
lemma kerSlice_smth (hm:SmthOnFinHors s) (b:ι) :
    RVM.SmthOnFinHors (kerSlice σ s b) :=
  fun T hT=>⟨(hm T hT).1 b,(contDiffOn_const (c:=σ.kappa b)).smul (hm T hT).2.1,
    (contDiffOn_const (c:=σ.kappa b)).smul (hm T hT).2.2⟩
lemma elecMomDens_finsum {ρ:ι→ ℝ×Vec→ ℝ} {j:ι→ RVM.Field} (c:ι→ ℝ)
    (hρ:∀ b,CD ℝ ∞ (ρ b)) (hj:∀ b,CD ℝ ∞ (j b)) (T:ℝ) (x:Vec) (i:Fin 3) (z:Vec) :
    RVM.elecMomDens (fun p=>∑ b,c b * ρ b p) (fun p=>∑ b,c b•j b p) T x i z =
      ∑ b,c b * RVM.elecMomDens (ρ b) (j b) T x i z:=by
  unfold RVM.elecMomDens
  have hji:(fun p=>(∑ b,c b•j b p) i) = fun p=>∑ b,c b * j b p i:=by
    funext p; exact vec_finsum_apply c (fun b=>j b p) i
  rw [hji,dirD_finsum c (fun b=>(hρ b).differentiable (by simp)),
    dirD_finsum c (fun b=>(RVM.contDiff_comp (hj b) i).differentiable (by simp))]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
lemma magMomDens_finsum {j:ι→ RVM.Field} (c:ι→ ℝ)
    (hj:∀ b,CD ℝ ∞ (j b)) (T:ℝ) (x:Vec) (i:Fin 3) (z:Vec) :
    RVM.magMomDens (fun p=>∑ b,c b•j b p) T x i z =
      ∑ b,c b * RVM.magMomDens (j b) T x i z:=by
  unfold RVM.magMomDens
  have hji:∀ k:Fin 3,(fun p=>(∑ b,c b•j b p) k) = fun p=>∑ b,c b * j b p k:=by
    intro k; funext p; exact vec_finsum_apply c (fun b=>j b p) k
  rw [hji,hji,dirD_finsum c (fun b=>(RVM.contDiff_comp (hj b) _).differentiable (by simp)),
    dirD_finsum c (fun b=>(RVM.contDiff_comp (hj b) _).differentiable (by simp))]
  simp only [vec_finsum_apply,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
def msElecBdry (σ:Species ι) (s:Solution ι) (T:ℝ) (x:Vec) (i:Fin 3) (a:ℝ):ℝ :=
  RVM.freeWave (fun y=>s.E (a,y) i) (fun y=>RVM.curl (fun z=>s.B (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) -
    (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,(T-a)*n.1 i*totalRho σ s (a,x+(T-a)•n.1) ∂(RVM.surfμ)) -
    RVM.waveK (fun y=>totalCurr σ s (a,y) i) (T-a,x)
def msMagBdry (σ:Species ι) (s:Solution ι) (T:ℝ) (x:Vec) (i:Fin 3) (a:ℝ):ℝ :=
  RVM.freeWave (fun y=>s.B (a,y) i) (fun y=>-RVM.curl (fun z=>s.E (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) +
    (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,
      (T-a)*n.1 (RVM.curlA i)*totalCurr σ s (a,x+(T-a)•n.1) (RVM.curlB i) -
      (T-a)*n.1 (RVM.curlB i)*totalCurr σ s (a,x+(T-a)•n.1) (RVM.curlA i) ∂(RVM.surfμ))
def msElecBdryField (σ:Species ι) (s:Solution ι) (t:ℝ) (x:Vec):Vec :=
  WithLp.toLp 2 (fun i=>msElecBdry σ s t x i 0)
def msMagBdryField (σ:Species ι) (s:Solution ι) (t:ℝ) (x:Vec):Vec :=
  WithLp.toLp 2 (fun i=>msMagBdry σ s t x i 0)
lemma msElecBdry_init_congr {s s':Solution ι}
    (hf:∀ b z,s.f b (0,z)=s'.f b (0,z)) (hE:∀ x,s.E (0,x)=s'.E (0,x))
    (hB:∀ x,s.B (0,x)=s'.B (0,x)) {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    msElecBdry σ s t x i 0 = msElecBdry σ s' t x i 0:=by
  have hflux (b:ι) (n:RVM.Sphere):RVM.retElecFlux (kerSlice σ s b) t x i (x+t•n.1)=
      RVM.retElecFlux (kerSlice σ s' b) t x i (x+t•n.1):=by
    have hr:RVM.coneRadius x (x+t•n.1)=t:=by
      simpa only [subZero] using RVM.coneBdry_rad ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.retElecFlux RVM.retDens
    dsimp only
    rw [hr,sub_self]
    simp only [kerSlice]
    simp_rw [hf b]
  unfold msElecBdry
  simp only [subZero]
  simp_rw [hE,hB,hflux]
  simp only [totalRho,totalCurr,RVM.rho,RVM.current,hf]
lemma msMagBdry_init_congr {s s':Solution ι}
    (hf:∀ b z,s.f b (0,z)=s'.f b (0,z)) (hE:∀ x,s.E (0,x)=s'.E (0,x))
    (hB:∀ x,s.B (0,x)=s'.B (0,x)) {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    msMagBdry σ s t x i 0 = msMagBdry σ s' t x i 0:=by
  have hflux (b:ι) (n:RVM.Sphere):RVM.retMagFlux (kerSlice σ s b) t x i (x+t•n.1)=
      RVM.retMagFlux (kerSlice σ s' b) t x i (x+t•n.1):=by
    have hr:RVM.coneRadius x (x+t•n.1)=t:=by
      simpa only [subZero] using RVM.coneBdry_rad ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.retMagFlux RVM.retDens
    dsimp only
    rw [hr,sub_self]
    simp only [kerSlice]
    simp_rw [hf b]
  unfold msMagBdry
  simp only [subZero]
  simp_rw [hE,hB,hflux]
  simp only [totalCurr,RVM.current,hf]
def msDatumBdrySol (d:Datum ι):Solution ι :=
  ⟨fun b p=>d.f₀ b p.2,fun p=>d.E₀ p.2,fun p=>d.B₀ p.2⟩
end
end OAI.RVMS
end
section
namespace OAI
section
section
namespace RVM
def BoundedSplySmthSlab {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] (T:ℝ) (F:ℝ×U→ W):Prop :=
  SplySmthSlab T F ∧ ∀ k:ℕ,∃ C:ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) T,∀ x,
    ‖iterD ℝ k (fun y=>F (t,y)) x‖≤C
end RVM
end
end
end OAI
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι]
def EquationsBef (σ:Species ι) (s:Solution ι) (H:ℝ):Prop:= ∀ t,0≤ t→ t < H →
  (∀ a x v,
    derivWithin (fun t'=>s.f a (t',x,v)) (Ici 0) t +
    (∑ i:Fin 3,velocity v i * spPartial (fun y=>s.f a (t,y,v)) x i) +
    (∑ i:Fin 3,(σ.kappa a•(s.E (t,x) + cross (velocity v) (s.B (t,x)))) i *
      spPartial (fun v'=>s.f a (t,x,v')) v i) = 0) ∧
  (∀ x,derivWithin (fun t'=>s.E (t',x)) (Ici 0) t -
    curl (fun y=>s.B (t,y)) x = -current σ (fun a z=>s.f a (t,z)) x) ∧
  (∀ x,derivWithin (fun t'=>s.B (t',x)) (Ici 0) t +
    curl (fun y=>s.E (t,y)) x = 0) ∧
  (∀ x,divergence (fun y=>s.E (t,y)) x = rho σ (fun a z=>s.f a (t,z)) x) ∧
  (∀ x,divergence (fun y=>s.B (t,y)) x = 0)
def SlabEquations (σ:Species ι) (s:Solution ι) (H:ℝ):Prop:= ∀ t∈Icc 0 H,
  (∀ a x v,
    derivWithin (fun t'=>s.f a (t',x,v)) (Icc 0 H) t +
    (∑ i:Fin 3,velocity v i * spPartial (fun y=>s.f a (t,y,v)) x i) +
    (∑ i:Fin 3,(σ.kappa a•(s.E (t,x) + cross (velocity v) (s.B (t,x)))) i *
      spPartial (fun v'=>s.f a (t,x,v')) v i) = 0) ∧
  (∀ x,derivWithin (fun t'=>s.E (t',x)) (Icc 0 H) t -
    curl (fun y=>s.B (t,y)) x = -current σ (fun a z=>s.f a (t,z)) x) ∧
  (∀ x,derivWithin (fun t'=>s.B (t',x)) (Icc 0 H) t +
    curl (fun y=>s.E (t,y)) x = 0) ∧
  (∀ x,divergence (fun y=>s.E (t,y)) x = rho σ (fun a z=>s.f a (t,z)) x) ∧
  (∀ x,divergence (fun y=>s.B (t,y)) x = 0)
structure SmthClsPrefix (σ:Species ι) (d:Datum ι) (s:Solution ι) (H:ℝ):Prop where
  f_smooth:∀ b,CDOn ℝ ∞ (s.f b) (partSlab H)
  E_smooth:CDOn ℝ ∞ s.E (fieldSlab H)
  B_smooth:CDOn ℝ ∞ s.B (fieldSlab H)
  nonnegative:∀ t∈Icc 0 H,∀ b z,0≤ s.f b (t,z)
  E_L2:∃ F₂:ℝ→ Lp Vec 2 (volume:Measure Vec),ContOn F₂ (Icc 0 H) ∧
    ∀ t∈Icc 0 H,(F₂ t:Vec→ Vec) =ᵐ[volume] (fun x=>s.E (t,x))
  B_L2:∃ F₂:ℝ→ Lp Vec 2 (volume:Measure Vec),ContOn F₂ (Icc 0 H) ∧
    ∀ t∈Icc 0 H,(F₂ t:Vec→ Vec) =ᵐ[volume] (fun x=>s.B (t,x))
  compact:∃ K:Set Phase,IsCompact K ∧ ∀ b,∀ t∈Icc 0 H,tsupport (fun z=>s.f b (t,z)) ⊆ K
  equations:EquationsBef σ s H
  initial_f:∀ b z,s.f b (0,z)=d.f₀ b z
  initial_E:∀ x,s.E (0,x)=d.E₀ x
  initial_B:∀ x,s.B (0,x)=d.B₀ x
structure BoundedClsPrefix (σ:Species ι) (d:Datum ι) (s:Solution ι) (T:ℝ):Prop where
  classical:SmthClsPrefix σ d s T
  closed_equations:SlabEquations σ s T
  f_jets:∀ b,RVM.BoundedSplySmthSlab T (s.f b)
  E_jets:RVM.BoundedSplySmthSlab T s.E
  B_jets:RVM.BoundedSplySmthSlab T s.B
end
end OAI.RVMS
end
namespace OAI.RVM
section
private def fan (u:ℝ×Vec→ ℝ) (x:Vec) (p:ℝ×ℝ):= waveK (fun y=>u (p.2,y)) (p.1,x)
private lemma fan_eq (u:ℝ×Vec→ ℝ) (x:Vec) (r s:ℝ):fan u x (r,s) = waveK (fun y=>u (s,y)) (r,x):= rfl
private lemma fan_smth {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec):CD ℝ ∞ (fan u x):=by
  apply contDiff_const.mul (contDiff_fst.mul (contDiff_intg_sph (F:=fun p:(ℝ×ℝ)×Vec=>u (p.1.2,x+p.1.1•p.2)) ?_))
  exact hu.comp ((contDiff_snd.comp cdFst).prodMk (contDiff_const.add ((contDiff_fst.comp cdFst).smul cdSnd)))
private lemma fan_time {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec):dirD (fan u x) (0,1) = fan (dirD u (1,0)) x:=by
  funext ⟨r,s⟩
  let F:ℝ×Vec→ ℝ:= fun p=>u (p.1,x+r•p.2)
  have hF:CD ℝ 1 F:= (hu.of_le (by simp)).comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul r)))
  have hw:= (((hasFDerivAt_intg_sph hF s).hasDerivAt.const_mul r).const_mul ((4*Real.pi)⁻¹))
  have h:= ((fan_smth hu x).differentiable (by simp) (r,s)).hasFDerivAt.comp_hasDerivAt s ((dConst s r).prodMk (hasDerivAt_id s))
  have he:= h.unique hw
  change dirD (fan u x) (0,1) (r,s) = _ at he
  rw [he]; unfold fan waveK sphereSum
  congr 1; congr 1
  rw [ContinuousLinearMap.integral_apply]
  · apply integral_congr_ae; filter_upwards [] with n
    have hh:= (hu.differentiable (by simp) (s,x+r•n.1)).hasFDerivAt.comp (f:=fun p:ℝ×Vec=>(p.1,x+r•p.2)) (s,n.1)
      ((hasFDerivAt_fst (𝕜:=ℝ)).prodMk (((hasFDerivAt_snd (𝕜:=ℝ)).const_smul r).const_add x))
    change HasFDerivAt F _ (s,n.1) at hh
    simp [hh.fderiv,dirD]
  · exact (((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk cVal)).clm_comp cConst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma fan_rad {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec) {r:ℝ} (hr:0<r) (s:ℝ) :
    dirD (dirD (fan u x) (1,0)) (1,0) (r,s) = waveK (laplace (fun y=>u (s,y))) (r,x):=by
  let g:= fun y=>u (s,y)
  have hg:CD ℝ ∞ g:= hu.comp (contDiff_const.prodMk contDiff_id)
  rw [← deriv_deriv_slice_eq_dirD (fan_smth hu x)]
  simp_rw [fan_eq]
  change deriv (deriv (fun z=>waveK g (z,x))) r = _
  have hf:CD ℝ ∞ (fun a=>a*sphereSum g (a,x)):= contDiff_id.mul ((contDiff_sphSum hg).comp (contDiff_id.prodMk cdConst))
  have e:deriv (fun a=>waveK g (a,x)) = fun a=>(4*Real.pi)⁻¹ * deriv (fun z=>z*sphereSum g (z,x)) a:= funext fun a=>((hf.differentiable (by simp) a).hasDerivAt.const_mul _).deriv
  rw [e,(((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) r).hasDerivAt.const_mul _).deriv,sphSum_radial_wave hg x hr]; rfl
private lemma fan_line {F:ℝ×ℝ→ ℝ} (h:CD ℝ ∞ F) (T s:ℝ) :
    HasDerivAt (fun a=>F (T-a,a)) (dirD F (0,1) (T-s,s)-dirD F (1,0) (T-s,s)) s:=by
  have hh:= (h.differentiable (by simp) (T-s,s)).hasFDerivAt.comp_hasDerivAt (f:=fun a:ℝ=>(T-a,a)) s
    (((dConst s T).sub (hasDerivAt_id s)).prodMk (hasDerivAt_id s))
  apply hh.congr_deriv
  unfold dirD
  rw [← map_sub]; congr 1 <;> ext <;> simp
private lemma fan_trace {F:ℝ×ℝ→ ℝ} (h:CD ℝ ∞ F) (T s:ℝ) :
    HasDerivAt (fun a=>dirD F (1,0) (T-a,a)+dirD F (0,1) (T-a,a))
    (dirD (dirD F (0,1)) (0,1) (T-s,s)-dirD (dirD F (1,0)) (1,0) (T-s,s)) s:=by
  apply HasDerivAt.congr_deriv ((fan_line (contDiff_dirD h (1,0)) T s).add (fan_line (contDiff_dirD h (0,1)) T s))
  rw [dirD_comm h (1,0) (0,1)]; ring
private lemma fan_box {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec) {r:ℝ} (hr:0<r) (s:ℝ) :
    dirD (dirD (fan u x) (0,1)) (0,1) (r,s) - dirD (dirD (fan u x) (1,0)) (1,0) (r,s) = waveK (fun y=>waveBox u (s,y)) (r,x):=by
  rw [fan_time hu,fan_time (contDiff_dirD hu _),fan_eq,fan_rad hu x hr]
  have h (n:Sphere):dirD (dirD u (1,0)) (1,0) (s,x+r•n.1) - laplace (fun y=>u (s,y)) (x+r•n.1) = waveBox u (s,x+r•n.1):=by rw [waveBox_eq hu,deriv_deriv_slice_eq_dirD hu]
  simp only [waveK,sphereSum,← mul_sub]
  have mapC:Cont (fun n:Sphere=>x + r•n.1):= continuous_const.add (continuous_subtype_val.const_smul r)
  have c₁:Cont (fun n:Sphere=>dirD (dirD u (1,0)) (1,0) (s,x+r•n.1)):= (contDiff_dirD (contDiff_dirD hu _) _).continuous.comp (continuous_const.prodMk mapC)
  have hg:CD ℝ ∞ (fun y=>u (s,y)):= hu.comp (contDiff_const.prodMk contDiff_id)
  have c₂:Cont (fun n:Sphere=>laplace (fun y=>u (s,y)) (x+r•n.1)):= (contDiff_laplace hg).continuous.comp mapC
  rw [← integral_sub (c₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (c₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  · simp only [h]
theorem wave_mean_rep {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec) {T:ℝ} (hT:0≤T) :
  u (T,x) = freeWave (fun y=>u (0,y)) (fun y=>dirD u (1,0) (0,y)) (T,x) + sourceWave (waveBox u) (T,x):=by
  let F:= fan u x
  let G:= fun a=>dirD F (1,0) (T-a,a)+dirD F (0,1) (T-a,a)
  let f:= fun a=>waveK (fun y=>waveBox u (a,y)) (T-a,x)
  have hF:= fan_smth hu x
  have hd (s:ℝ) (hs:s∈Ioo 0 T):HasDerivAt G (f s) s:=by rw [show f s = _ from (fan_box hu x (sub_pos.mpr hs.2) s).symm]; exact fan_trace hF T s
  have hc:Cont G:= ((contDiff_dirD hF _).continuous.comp ((continuous_const.sub cId).prodMk cId)).add ((contDiff_dirD hF _).continuous.comp ((continuous_const.sub cId).prodMk cId))
  have hf:Cont f:= (contDiff_sourceWaveKer (contDiff_waveBox hu)).continuous.comp (f:=fun a:ℝ=>((T,x),a)) (continuous_const.prodMk cId)
  have hi:= intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc.continuousOn hd (hf.intervalIntegrable _ _)
  have hs (s r:ℝ):dirD F (1,0) (r,s) = deriv (fun a=>waveK (fun y=>u (s,y)) (a,x)) r:=by rw [← deriv_slice_eq_dirD (hF.differentiable (by simp))]; simp only [F,fan_eq]
  have he:G T = u (T,x):=by simp only [G,sub_self,hs,F,fan_time hu,fan_eq,waveK_zero,add_zero]; exact waveK_init_vel (hu.comp (contDiff_const.prodMk contDiff_id)) x
  have hb:G 0 = freeWave (fun y=>u (0,y)) (fun y=>dirD u (1,0) (0,y)) (T,x):=by simp only [G,subZero,hs,F,fan_time hu,fan_eq,freeWave]; congr 1; apply deriv_slice_eq_dirD; exact (contDiff_waveK (hu.comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp)
  change sourceWave (waveBox u) (T,x) = G T - G 0 at hi
  linarith [he,hb]
end
end OAI.RVM
namespace OAI.RVM
section
private lemma k_sub {g h:Vec→ ℝ} (hg:Cont g) (hh:Cont h) (r:ℝ) (x:Vec):waveK (fun y=>g y-h y) (r,x) = waveK g (r,x)-waveK h (r,x):=by
  have hc:Cont (fun n:Sphere=>x+r•n.1):= continuous_const.add (continuous_subtype_val.const_smul r)
  have cg:Cont (fun n:Sphere=>g (x+r•n.1)):= hg.comp hc
  have ch:Cont (fun n:Sphere=>h (x+r•n.1)):= hh.comp hc
  simp only [waveK,sphereSum,integral_sub (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),mul_sub]
private lemma sw_split {u g h:ℝ×Vec→ ℝ} (hg:CD ℝ ∞ g) (hh:CD ℝ ∞ h) {T:ℝ} (hT:0≤T) (x:Vec) (he:∀ a∈Ioo 0 T,∀ y,u (a,y)=g (a,y)-h (a,y)):sourceWave u (T,x) = sourceWave g (T,x)-sourceWave h (T,x):=by
  have hi (v:ℝ×Vec→ ℝ) (hv:CD ℝ ∞ v):IntervalIntegrable (fun s=>sourceWaveKer v ((T,x),s)) volume 0 T:= ((contDiff_sourceWaveKer hv).continuous.comp (f:=fun a:ℝ=>((T,x),a)) (continuous_const.prodMk cId)).intervalIntegrable (μ:=volume) 0 T
  unfold sourceWave volterra
  rw [← intervalIntegral.integral_sub (hi g hg) (hi h hh)]
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  change waveK (fun y=>u (s,y)) (T-s,x) = _
  rw [funext (he s (by simpa only [uIoo_of_le hT] using hs))]
  exact k_sub (hg.continuous.comp (continuous_const.prodMk cId)) (hh.continuous.comp (continuous_const.prodMk cId)) _ _
private lemma sw_neg (g:ℝ×Vec→ ℝ) (T:ℝ) (x:Vec):sourceWave (fun p=>-g p) (T,x) = -sourceWave g (T,x):=by simp [sourceWave,volterra,sourceWaveKer,waveK,sphereSum,integral_neg]
lemma maxwell_elec_pot_representation {E B j:Field} {ρ:ℝ×Vec→ ℝ} {T:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j)
    (hρ:CD ℝ ∞ ρ) (hT:0≤T)
    (hEt:∀ r∈Icc 0 T,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Ioo 0 T,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo 0 T,∀ x,divergence (fun y=>E (r,y)) x=ρ (r,x))
    (x:Vec) (i:Fin 3) :
    E (T,x) i = freeWave (fun y=>E (0,y) i) (fun y=>spaceCurl B (0,y) i) (T,x) +
      elecPotComp ρ j i (T,x):=by
  have hρ':= contDiff_dirD hρ (0,basis i)
  have hj':= contDiff_dirD (contDiff_comp hj i) (1,0)
  have he:= wave_mean_rep (contDiff_comp hE i) x hT
  have hsrc:= sw_split (u:=waveBox (fun p=>E p i)) hρ'.neg hj' hT x (fun s hs y=>by
    rw [maxwell_elec_wave hE hB hj (fun s hs=>hEt s ⟨hs.1.le,hs.2.le⟩) hBt hDiv hs,dirD_comp (hj.differentiable (by simp))]; simp [dirD_sp_slice (hρ.differentiable (by simp))])
  rw [hsrc,sw_neg] at he
  simp only [freeWave,dirD_comp (hE.differentiable (by simp)),hEt 0 ⟨le_rfl,hT⟩,PiLp.sub_apply] at he
  rw [k_sub (contDiff_comp (contDiff_field_slice (contDiff_spaceCurl hB) 0) i).continuous (contDiff_comp (contDiff_field_slice hj 0) i).continuous] at he
  rw [elecPotComp]; unfold freeWave; linarith
lemma maxwell_mag_pot_representation {E B j:Field} {T:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j) (hT:0≤T)
    (hEt:∀ r∈Ioo 0 T,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Icc 0 T,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo 0 T,∀ x,divergence (fun y=>B (r,y)) x=0)
    (x:Vec) (i:Fin 3) :
    B (T,x) i = freeWave (fun y=>B (0,y) i) (fun y=>-spaceCurl E (0,y) i) (T,x) +
      magPotComp j i (T,x):=by
  have hsrc:= sw_split (u:=waveBox (fun p=>B p i)) (contDiff_dirD (contDiff_comp hj (curlB i)) (0,basis (curlA i))) (contDiff_dirD (contDiff_comp hj (curlA i)) (0,basis (curlB i))) hT x (fun s hs y=>by
    rw [maxwell_mag_wave hE hB hj hEt (fun s hs=>hBt s ⟨hs.1.le,hs.2.le⟩) hDiv hs]; simp only [dirD_comp (hj.differentiable (by simp))]; rfl)
  have he:= wave_mean_rep (contDiff_comp hB i) x hT
  rw [hsrc] at he
  simp only [dirD_comp (hB.differentiable (by simp)),hBt 0 ⟨le_rfl,hT⟩,PiLp.neg_apply] at he
  rwa [magPotComp]
end
end OAI.RVM
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {s:Solution ι} {d:Datum ι} {H:ℝ}
structure ClsUpTo (σ:Species ι) (s:Solution ι) (H:ℝ):Prop where
  f1:∀ b,CDOn ℝ 1 (s.f b) partHalfSpace
  E1:CDOn ℝ 1 s.E fieldHalfSpace
  B1:CDOn ℝ 1 s.B fieldHalfSpace
  compact:CptOnFinHors s
  eq:EquationsBef σ s H
lemma kerSlice_VB_bef (hs:ClsUpTo σ s H) (b:ι) :
    MomentDivision.VB (kerSlice σ s b) H:=by
  refine ⟨hs.f1 b,(contDiffOn_const (c:=σ.kappa b)).smul hs.E1,
    (contDiffOn_const (c:=σ.kappa b)).smul hs.B1,trivial,trivial,
    trivial,sourceSlice_cpt hs.compact b,?_,trivial⟩
  intro r hr hrH z v
  simp only [kerSlice,RVM.cross_smul_right,← smul_add]
  have hd:DiffAt ℝ (s.f b) (r,z,v) :=
    RVM.part_diffAt_pos (s:=sourceSlice s b) (hs.f1 b) hr z v
  rw [RVM.full_diral_der hd]
  have h:= (hs.eq r hr.le hrH).1 b z v
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hr)] at h
lemma totalMoms_pos_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {p:ℝ×Vec} (hp:0 < p.1) :
    CDAt ℝ ∞ (totalRho σ s) p ∧ CDAt ℝ ∞ (totalCurr σ s) p:=by
  have h:= fun b=>RVM.SmthOnFinHors.moms_pos (kerSlice_smth (σ:=σ) hm b)
    (sourceSlice_cpt hs.compact b) hp
  constructor
  · exact ContDiffAt.sum (fun b _=>(cdaConst (c:=σ.weight b)).mul (h b).1)
  · exact ContDiffAt.sum (fun b _=>(cdaConst (c:=σ.weight b)).smul (h b).2)
lemma shift_maxwell_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s) {a t:ℝ}
    (ha:0<a) (ht:0≤t) (htH:a+t<H) (x:Vec) :
    RVM.dirD (RVM.posTimeShift a s.E) (1,0) (t,x) =
      RVM.spaceCurl (RVM.posTimeShift a s.B) (t,x) - RVM.posTimeShift a (totalCurr σ s) (t,x) ∧
    RVM.dirD (RVM.posTimeShift a s.B) (1,0) (t,x) = -RVM.spaceCurl (RVM.posTimeShift a s.E) (t,x) ∧
    RVM.divergence (fun y=>RVM.posTimeShift a s.E (t,y)) x =
      RVM.posTimeShift a (totalRho σ s) (t,x) ∧
    RVM.divergence (fun y=>RVM.posTimeShift a s.B (t,y)) x = 0:=by
  have hat:0<a+t:=by linarith
  have hm':= fieldOnly_smth hm
  have heq:= hs.eq (a+t) hat.le htH
  have hE:= RVM.field_diffAt_pos hs.E1 hat x
  have hB:= RVM.field_diffAt_pos hs.B1 hat x
  have he:= heq.2.1 x
  have hb:= heq.2.2.1 x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat),RVM.deriv_time_slice hE] at he
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat),RVM.deriv_time_slice hB] at hb
  have hcE:= RVM.spaceCurl_posTimeShift ha ht (F:=s.E) (fun p hp=>(hm'.field_pos hp).1) x
  have hcB:= RVM.spaceCurl_posTimeShift ha ht (F:=s.B) (fun p hp=>(hm'.field_pos hp).2) x
  have hsE:(fun y=>RVM.posTimeShift a s.E (t,y))=(fun y=>s.E (a+t,y)) :=
    funext (RVM.posTimeShift_eq ha ht s.E)
  have hsB:(fun y=>RVM.posTimeShift a s.B (t,y))=(fun y=>s.B (a+t,y)) :=
    funext (RVM.posTimeShift_eq ha ht s.B)
  change fderiv ℝ s.E (a+t,x) (1,0) - curl (fun y=>s.B (a+t,y)) x = -totalCurr σ s (a+t,x) at he
  change fderiv ℝ s.B (a+t,x) (1,0) + curl (fun y=>s.E (a+t,y)) x = 0 at hb
  refine ⟨?_,?_,?_,?_⟩
  · unfold RVM.dirD
    rw [RVM.fderiv_posTimeShift ha ht x hE,hcB,RVM.posTimeShift_eq ha ht]
    change _ = curl (fun y=>s.B (a+t,y)) x - _
    exact (sub_eq_iff_eq_add.mp he).trans (by abel)
  · unfold RVM.dirD
    rw [RVM.fderiv_posTimeShift ha ht x hB,hcE]
    change _ = -curl (fun y=>s.E (a+t,y)) x
    exact eq_neg_of_add_eq_zero_left hb
  · rw [hsE,RVM.posTimeShift_eq ha ht]
    exact heq.2.2.2.1 x
  · rw [hsB]
    exact heq.2.2.2.2 x
private lemma species_pot {a T:ℝ} {x:Vec} (ha:0<a) (hT:0<T)
    (c:ι→ ℝ) {M D:ι→ Vec→ ℝ} {F:ι→ Vec→ Vec}
    (hm:∀ b,IntegrableOn (M b) (ball 0 T)) (hd:∀ b,IntegrableOn (D b) (ball 0 T))
    (he:∀ b z,z≠0→ ‖z‖<T→ M b z = D b z - RVM.divergence (F b) (x+z))
    (hf:∀ b,CDOn ℝ 1 (F b) (RVM.retSpaceDomain (a+T) x))
    (hz:∀ b,Tendsto (fun r:ℝ=>∫ n:RVM.Sphere,r^2*RVM.dot n.1 (F b (x+r•n.1)) ∂(RVM.surfμ)) (𝓝[>] 0) (𝓝 0)) :
    (∫ z in ball (0:Vec) T,∑ b,c b * M b z) = ∑ b,c b * ((∫ z in ball (0:Vec) T,D b z) -
      ∫ n:RVM.Sphere,T^2*RVM.dot n.1 (F b (x+T•n.1)) ∂(RVM.surfμ)):=by
  rw [integral_finset_sum _ (fun b _=>(hm b).const_mul _)]
  apply Finset.sum_congr rfl; intro b _; rw [integral_const_mul]; exact congrArg _
    (MomentDivision.phys_flux_intg ha hT (hm b) (hd b) (he b) (hf b) (hz b))
theorem species_sh_elec_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)    {a T:ℝ} (ha:0<a) (hT:0<T) (hH:a+T<H) (x:Vec) (i:Fin 3) :
    s.E (a+T,x) i =
      RVM.freeWave (fun y=>s.E (a,y) i) (fun y=>RVM.curl (fun z=>s.B (a,z)) y i) (T,x) +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        ((∫ z in ball (0:Vec) T,RVM.retElecDens (kerSlice σ s b) (a+T) x (x+z) i) -
          ∫ n:RVM.Sphere,T^2*RVM.dot n.1
            (RVM.retElecFlux (kerSlice σ s b) (a+T) x i (x+T•n.1)) ∂(RVM.surfμ)) -
      (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,T*n.1 i*totalRho σ s (a,x+T•n.1) ∂(RVM.surfμ)) -
      RVM.waveK (fun y=>totalCurr σ s (a,y) i) (T,x):=by
  have hm':= fieldOnly_smth hm
  have hρ:= RVM.contDiff_posTimeShift ha (fun p hp=>(totalMoms_pos_bef hs hm hp).1)
  have hj:= RVM.contDiff_posTimeShift ha (fun p hp=>(totalMoms_pos_bef hs hm hp).2)
  have hE:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).1)
  have hB:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).2)
  have hh:= RVM.maxwell_elec_pot_representation hE hB hj hρ hT.le
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1 (by linarith [hr.2]) y).1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).2.1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).2.2.1) x i
  rw [RVM.posTimeShift_eq ha hT.le,RVM.elecPotComp_ball hρ hj hT] at hh
  change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) T,
      RVM.elecMomDens (RVM.posTimeShift a (totalRho σ s))
        (RVM.posTimeShift a (totalCurr σ s)) T x i z) - _ - _) at hh
  have hVB:= fun b=>kerSlice_VB_bef hs b
  have hsm:= fun b=>kerSlice_smth (σ:=σ) hm b
  have hmom:= fun b=>MomentDivision.contDiff_sh_moms_bef (hVB b) (hsm b) ha
  rw [shift_totalRho,shift_totalCurr] at hh
  simp_rw [elecMomDens_finsum σ.weight (fun b=>(hmom b).1) (fun b=>(hmom b).2)] at hh
  rw [species_pot ha hT σ.weight (F:=fun b=>RVM.retElecFlux (kerSlice σ s b) (a+T) x i)
    (D:=fun b z=>RVM.retElecDens (kerSlice σ s b) (a+T) x (x+z) i)
    (fun b=>RVM.intOn_elecMomDens (hmom b).1 (hmom b).2 hT.le x i)
    (fun b=>(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retElecDens_le (hVB b).1 (hVB b).2.1 (hVB b).2.2.1 (hVB b).2.2.2.2.2.2.1 hT.le (by linarith) x))
    (fun b _ h₀ hz=>MomentDivision.elecMomDens_actual_bef (hVB b) (hsm b) ha hH x i h₀ hz)
    (fun b=>RVM.contDiffOn_ret_flux (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)
    (fun b=>RVM.ret_flux_tip (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)] at hh
  have h0:∀ (F:ℝ×Vec→ ℝ) (y:Vec),RVM.posTimeShift a F (0,y) = F (a,y):= fun F y=>by
    rw [RVM.posTimeShift_eq ha le_rfl,add_zero]
  have h0v:∀ (F:RVM.Field) (y:Vec),RVM.posTimeShift a F (0,y) = F (a,y):= fun F y=>by
    rw [RVM.posTimeShift_eq ha le_rfl,add_zero]
  have hc:= fun y=>RVM.spaceCurl_posTimeShift ha le_rfl (F:=s.B)
    (fun p hp=>(hm'.field_pos hp).2) y
  simp only [add_zero] at hc
  simp only [fieldOnly,hc,h0v,RVM.shiftedRho,RVM.shCurr,h0] at hh
  rw [hh]
  simp only [totalRho,totalCurr,kerSlice]
  ring
theorem species_sh_mag_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {a T:ℝ} (ha:0<a) (hT:0<T) (hH:a+T<H) (x:Vec) (i:Fin 3) :
    s.B (a+T,x) i =
      RVM.freeWave (fun y=>s.B (a,y) i) (fun y=>-RVM.curl (fun z=>s.E (a,z)) y i) (T,x) +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        ((∫ z in ball (0:Vec) T,RVM.retMagDens (kerSlice σ s b) (a+T) x (x+z) i) -
          ∫ n:RVM.Sphere,T^2*RVM.dot n.1
            (RVM.retMagFlux (kerSlice σ s b) (a+T) x i (x+T•n.1)) ∂(RVM.surfμ)) +
      (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,
        T*n.1 (RVM.curlA i)*totalCurr σ s (a,x+T•n.1) (RVM.curlB i) -
        T*n.1 (RVM.curlB i)*totalCurr σ s (a,x+T•n.1) (RVM.curlA i) ∂(RVM.surfμ)):=by
  have hm':= fieldOnly_smth hm
  have hj:= RVM.contDiff_posTimeShift ha (fun p hp=>(totalMoms_pos_bef hs hm hp).2)
  have hE:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).1)
  have hB:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).2)
  have hh:= RVM.maxwell_mag_pot_representation hE hB hj hT.le
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1 (by linarith [hr.2]) y).2.1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).2.2.2) x i
  rw [RVM.posTimeShift_eq ha hT.le,RVM.magPotComp_ball hj hT] at hh
  change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) T,
      RVM.magMomDens (RVM.posTimeShift a (totalCurr σ s)) T x i z) + _) at hh
  have hVB:= fun b=>kerSlice_VB_bef hs b
  have hsm:= fun b=>kerSlice_smth (σ:=σ) hm b
  have hmom:= fun b=>MomentDivision.contDiff_sh_moms_bef (hVB b) (hsm b) ha
  rw [shift_totalCurr] at hh
  simp_rw [magMomDens_finsum σ.weight (fun b=>(hmom b).2)] at hh
  rw [species_pot ha hT σ.weight (F:=fun b=>RVM.retMagFlux (kerSlice σ s b) (a+T) x i)
    (D:=fun b z=>RVM.retMagDens (kerSlice σ s b) (a+T) x (x+z) i)
    (fun b=>RVM.intOn_magMomDens (hmom b).2 T x i)
    (fun b=>(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retMagDens_le (hVB b).1 (hVB b).2.1 (hVB b).2.2.1 (hVB b).2.2.2.2.2.2.1 hT.le (by linarith) x))
    (fun b _ h₀ hz=>MomentDivision.magMomDens_actual_bef (hVB b) (hsm b) ha hH x i h₀ hz)
    (fun b=>RVM.contDiffOn_retMag_flux (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)
    (fun b=>RVM.ret_mag_flux_tip (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)] at hh
  have h0v:∀ (F:RVM.Field) (y:Vec),RVM.posTimeShift a F (0,y) = F (a,y):= fun F y=>by
    rw [RVM.posTimeShift_eq ha le_rfl,add_zero]
  have hc:= fun y=>RVM.spaceCurl_posTimeShift ha le_rfl (F:=s.E)
    (fun p hp=>(hm'.field_pos hp).1) y
  simp only [add_zero] at hc
  simp only [fieldOnly,hc,h0v,RVM.shCurr] at hh
  rw [hh]
  simp only [totalCurr,kerSlice]
  ring
lemma totalRho_cont_slab_bef (hs:ClsUpTo σ s H) {T:ℝ} (hT:0≤ T) :
    ContOn (totalRho σ s) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have h:= fun b=>(MomentDivision.VB.regPart (kerSlice_VB_bef hs b)).rho_cont_slab hT
  exact continuousOn_finset_sum _ (fun b _=>(h b).const_smul (σ.weight b))
lemma totalCurr_cont_slab_bef (hs:ClsUpTo σ s H) {T:ℝ} (hT:0≤ T) :
    ContOn (totalCurr σ s) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have h:= fun b=>(MomentDivision.VB.regPart (kerSlice_VB_bef hs b)).curr_cont_slab hT
  exact continuousOn_finset_sum _ (fun b _=>(h b).const_smul (σ.weight b))
lemma contOn_msElecBdry_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (msElecBdry σ s T x i) (Icc 0 (T/2)):=by
  have hc:= hs.compact
  have hE:CDOn ℝ ∞ s.E (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.1.mono (fun p hp=>hp.1)
  have hB:CDOn ℝ ∞ s.B (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.2.mono (fun p hp=>hp.1)
  have hcurl:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
    (RVM.contOn_slab_curl hT (hB.of_le (by decide)))
  have hfree:= (RVM.contOn_freeWave_slab hT hE hcurl x i).mono
    (show Icc 0 (T/2) ⊆ Icc 0 T from fun a ha=>⟨ha.1,by linarith [ha.2]⟩)
  have hflux:∀ b,ContOn (fun a:ℝ=>∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) (Icc 0 (T/2)):=by
    intro b
    have hfl:= RVM.contOn_elec_flux_bdry (s:=kerSlice σ s b) (hs.f1 b)
      (sourceSlice_cpt hc b) hT x i
    have hdot:= (RVM.contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hfl)
    exact RVM.contOn_intg_sph
      ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).pow 2).mul hdot)
  have hfl':= continuousOn_finset_sum Finset.univ (fun b _=>(hflux b).const_smul (σ.weight b))
  have hrho:= RVM.contOn_cone_bdry_comp hT (totalRho_cont_slab_bef hs hT.le) x
  have hni:Cont (fun p:ℝ×Vec=>p.2 i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp cSnd
  have hrho':= RVM.contOn_intg_sph
    ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).mul hni.continuousOn).mul hrho)
  have hj:= RVM.contOn_cone_bdry_comp hT (totalCurr_cont_slab_bef hs hT.le) x
  have hji:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn hj
  have hj':= RVM.contOn_intg_sph hji
  have hall:= ((hfree.sub (hfl'.const_smul ((4*Real.pi)⁻¹))).sub
    (hrho'.const_smul ((4*Real.pi)⁻¹))).sub
      ((((continuousOn_const (c:=T)).sub continuousOn_id).mul hj').const_smul ((4*Real.pi)⁻¹))
  refine hall.congr (fun a _=>?_)
  simp only [msElecBdry,RVM.waveK,RVM.sphereSum,Pi.smul_apply,smulMul,
    Pi.sub_apply,Pi.mul_apply,id]
  rfl
theorem species_elec_phys_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (hTH:T<H) (x:Vec) (i:Fin 3) :
    s.E (T,x) i = msElecBdry σ s T x i 0 +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        (∫ z in ball (0:Vec) T,RVM.retElecDens (kerSlice σ s b) T x (x+z) i):=by
  have hc:= hs.compact
  have hD:∀ b,IntegrableOn (fun z=>RVM.retElecDens (kerSlice σ s b) T x (x+z) i)
      (ball (0:Vec) T):= fun b=>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retElecDens_le (s:=kerSlice σ s b) (hs.f1 b) ((contDiffOn_const (c:=σ.kappa b)).smul hs.E1)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.B1) (sourceSlice_cpt hc b) hT.le le_rfl x)
  have hsum:= tendsto_finset_sum Finset.univ (fun b _=>
    (RVM.intg_ball_rad_tendsto hT (hD b)).const_mul (σ.weight b))
  have hlim:= (RVM.tendsto_right_of_contOn_Icc (show 0<T/2 by linarith)
    (contOn_msElecBdry_bef hs hm hT x i)).add (hsum.const_mul ((4*Real.pi)⁻¹))
  have heq:(fun a:ℝ=>msElecBdry σ s T x i a + (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
      (∫ z in ball (0:Vec) (T-a),RVM.retElecDens (kerSlice σ s b) T x (x+z) i)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun _=>s.E (T,x) i):=by
    filter_upwards [Ioo_mem_nhdsGT hT] with a ha
    have he:= species_sh_elec_representation_bef hs hm ha.1 (show 0<T-a by linarith [ha.2]) (by linarith) x i
    rw [show a+(T-a)=T by ring] at he
    rw [he]
    simp only [msElecBdry,mul_sub,Finset.sum_sub_distrib]
    ring
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds |>.symm
lemma contOn_msMagBdry_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (msMagBdry σ s T x i) (Icc 0 (T/2)):=by
  have hc:= hs.compact
  have hE:CDOn ℝ ∞ s.E (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.1.mono (fun p hp=>hp.1)
  have hB:CDOn ℝ ∞ s.B (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.2.mono (fun p hp=>hp.1)
  have hcurl:= ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
    (RVM.contOn_slab_curl hT (hE.of_le (by decide)))).neg
  have hfree:= (RVM.contOn_freeWave_slab hT hB hcurl x i).mono
    (show Icc 0 (T/2) ⊆ Icc 0 T from fun a ha=>⟨ha.1,by linarith [ha.2]⟩)
  have hflux:∀ b,ContOn (fun a:ℝ=>∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) (Icc 0 (T/2)):=by
    intro b
    have hfl:= RVM.contOn_mag_flux_bdry (s:=kerSlice σ s b) (hs.f1 b)
      (sourceSlice_cpt hc b) hT x i
    have hdot:= (RVM.contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hfl)
    exact RVM.contOn_intg_sph
      ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).pow 2).mul hdot)
  have hfl':= continuousOn_finset_sum Finset.univ (fun b _=>(hflux b).const_smul (σ.weight b))
  have hj:= RVM.contOn_cone_bdry_comp hT (totalCurr_cont_slab_bef hs hT.le) x
  have hterm (j k:Fin 3):= (((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).mul
    (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp cSnd).continuousOn)).mul
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).continuous.comp_continuousOn hj)
  have hj':= RVM.contOn_intg_sph ((hterm (RVM.curlA i) (RVM.curlB i)).sub (hterm (RVM.curlB i) (RVM.curlA i)))
  have hall:= (hfree.sub (hfl'.const_smul ((4*Real.pi)⁻¹))).add (hj'.const_smul ((4*Real.pi)⁻¹))
  refine hall.congr (fun a _=>?_)
  simp only [msMagBdry,Pi.smul_apply,smulMul]
  rfl
theorem species_mag_phys_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (hTH:T<H) (x:Vec) (i:Fin 3) :
    s.B (T,x) i = msMagBdry σ s T x i 0 +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        (∫ z in ball (0:Vec) T,RVM.retMagDens (kerSlice σ s b) T x (x+z) i):=by
  have hc:= hs.compact
  have hD:∀ b,IntegrableOn (fun z=>RVM.retMagDens (kerSlice σ s b) T x (x+z) i)
      (ball (0:Vec) T):= fun b=>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retMagDens_le (s:=kerSlice σ s b) (hs.f1 b)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.E1)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.B1) (sourceSlice_cpt hc b) hT.le le_rfl x)
  have hsum:= tendsto_finset_sum Finset.univ (fun b _=>
    (RVM.intg_ball_rad_tendsto hT (hD b)).const_mul (σ.weight b))
  have hlim:= (RVM.tendsto_right_of_contOn_Icc (show 0<T/2 by linarith)
    (contOn_msMagBdry_bef hs hm hT x i)).add (hsum.const_mul ((4*Real.pi)⁻¹))
  have heq:(fun a:ℝ=>msMagBdry σ s T x i a + (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
      (∫ z in ball (0:Vec) (T-a),RVM.retMagDens (kerSlice σ s b) T x (x+z) i)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun _=>s.B (T,x) i):=by
    filter_upwards [Ioo_mem_nhdsGT hT] with a ha
    have he:= species_sh_mag_representation_bef hs hm ha.1 (show 0<T-a by linarith [ha.2]) (by linarith) x i
    rw [show a+(T-a)=T by ring] at he
    rw [he]
    simp only [msMagBdry,mul_sub,Finset.sum_sub_distrib]
    ring
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds |>.symm
def msCutoff (τ H:ℝ) (s:Solution ι):Solution ι :=
  ⟨fun b=>RVM.upperTimeExtend τ H (s.f b),RVM.upperTimeExtend τ H s.E,RVM.upperTimeExtend τ H s.B⟩
omit [Fintype ι] in
lemma msCutoff_eq {τ t:ℝ} (hτH:τ < H) (ht:t≤ τ) (s:Solution ι) :
    (∀ b z,(msCutoff τ H s).f b (t,z)=s.f b (t,z)) ∧
    (∀ x,(msCutoff τ H s).E (t,x)=s.E (t,x)) ∧
    (∀ x,(msCutoff τ H s).B (t,x)=s.B (t,x)) :=
  ⟨fun b=>RVM.upperTimeExtend_eq hτH ht (s.f b),RVM.upperTimeExtend_eq hτH ht s.E,
    RVM.upperTimeExtend_eq hτH ht s.B⟩
lemma SmthClsPrefix.msCutoff_smth (hs:SmthClsPrefix σ d s H) {τ:ℝ} (hτH:τ < H) :
    SmthOnFinHors (msCutoff τ H s):=by
  intro T _hT
  exact ⟨fun b=>(RVM.contDiffOn_upperTimeExtend hτH (hs.f_smooth b)).mono (fun _ hp=>hp.1),
    (RVM.contDiffOn_upperTimeExtend hτH hs.E_smooth).mono (fun _ hp=>hp.1),
    (RVM.contDiffOn_upperTimeExtend hτH hs.B_smooth).mono (fun _ hp=>hp.1)⟩
lemma msCutoff_equations {τ:ℝ} (hτH:τ < H) (hs:EquationsBef σ s H) :
    EquationsBef σ (msCutoff τ H s) τ:=by
  intro t ht htτ
  have hh:= hs t ht (htτ.trans hτH)
  have hf (b:ι) (x v:Vec):= RVM.derivWithin_upperTimeExtend hτH htτ (s.f b) (x,v) (Ici 0)
  have hE (x:Vec):= RVM.derivWithin_upperTimeExtend hτH htτ s.E x (Ici 0)
  have hB (x:Vec):= RVM.derivWithin_upperTimeExtend hτH htτ s.B x (Ici 0)
  simp only [msCutoff]
  simp only [hf,hE,hB]
  simpa only [RVM.upperTimeExtend,RVM.upperTimeCut_one hτH htτ.le,one_smul] using hh
lemma SmthClsPrefix.msCutoff_clsUpTo (hs:SmthClsPrefix σ d s H) {τ:ℝ}
    (hτH:τ < H):ClsUpTo σ (msCutoff τ H s) τ:=by
  refine ⟨fun b=>(RVM.contDiffOn_upperTimeExtend hτH (hs.f_smooth b)).of_le (by decide),
    (RVM.contDiffOn_upperTimeExtend hτH hs.E_smooth).of_le (by decide),
    (RVM.contDiffOn_upperTimeExtend hτH hs.B_smooth).of_le (by decide),?_,
    msCutoff_equations hτH hs.equations⟩
  obtain ⟨K,hK,hk⟩:= hs.compact
  intro T _hT
  refine ⟨K,hK,?_⟩
  intro b t ht
  by_cases htH:t≤ H
  · exact (tsupport_smul_subset_right (fun _:Phase=>RVM.upperTimeCut τ H t)
      (fun z=>s.f b (t,z))).trans (hk b t ⟨ht.1,htH⟩)
  · simp only [msCutoff,RVM.upperTimeExtend,
      RVM.upperTimeCut_zero hτH (show (τ+H)/2≤ t by linarith),zero_smul]
    change tsupport (0:Phase→ ℝ) ⊆ K
    simp only [tsupport_zero,empty_subset]
lemma vec_of_comps {F U:Vec} {g:ι→ Vec} {c:ι→ ℝ}
    (he:∀ i:Fin 3,F i = U i + (4*Real.pi)⁻¹ * ∑ b,c b * g b i) :
    F = U + ∑ b,c b•((4*Real.pi)⁻¹•g b):=by
  ext i
  rw [he,PiLp.add_apply,vec_finsum_apply,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro b _
  simp only [PiLp.smul_apply,smulMul]; ring
theorem SmthClsPrefix.ms_phys_vectors (hs:SmthClsPrefix σ d s H) {t:ℝ}
    (ht:0<t) (htH:t<H) (x:Vec) :
    (s.E (t,x)=msElecBdryField σ (msDatumBdrySol d) t x + ∑ b,σ.weight b •
      ((4*Real.pi)⁻¹•∫ z in ball (0:Vec) t,RVM.retElecDens (kerSlice σ s b) t x (x+z))) ∧
    (s.B (t,x)=msMagBdryField σ (msDatumBdrySol d) t x + ∑ b,σ.weight b •
      ((4*Real.pi)⁻¹•∫ z in ball (0:Vec) t,RVM.retMagDens (kerSlice σ s b) t x (x+z))) ∧
    (∀ b,IntegrableOn (fun z=>RVM.retElecDens (kerSlice σ s b) t x (x+z)) (ball (0:Vec) t)) ∧
    (∀ b,IntegrableOn (fun z=>RVM.retMagDens (kerSlice σ s b) t x (x+z)) (ball (0:Vec) t)):=by
  let τ:= (t+H)/2
  have htτ:t<τ:=by dsimp [τ]; linarith
  have hτH:τ<H:=by dsimp [τ]; linarith
  have hτ0:0≤τ:= ht.le.trans htτ.le
  let a:= msCutoff τ H s
  have ha:ClsUpTo σ a τ:= hs.msCutoff_clsUpTo hτH
  have ham:SmthOnFinHors a:= hs.msCutoff_smth hτH
  have h0:= msCutoff_eq hτH hτ0 s
  have hf0:∀ b z,a.f b (0,z)=(msDatumBdrySol d).f b (0,z):= fun b z=>
    (h0.1 b z).trans (hs.initial_f b z)
  have hE0:∀ x,a.E (0,x)=(msDatumBdrySol d).E (0,x):= fun x=>(h0.2.1 x).trans (hs.initial_E x)
  have hB0:∀ x,a.B (0,x)=(msDatumBdrySol d).B (0,x):= fun x=>(h0.2.2 x).trans (hs.initial_B x)
  have hdens (b:ι) (z:Vec) :
      RVM.retElecDens (kerSlice σ a b) t x (x+z)=RVM.retElecDens (kerSlice σ s b) t x (x+z):=by
    have hh:= msCutoff_eq hτH ((sub_le_self t (norm0 (x-(x+z)))).trans htτ.le) s
    unfold RVM.retElecDens
    simp only [RVM.coneRadius,kerSlice,hh.1,hh.2.1,hh.2.2,a]
  have hmdens (b:ι) (z:Vec) :
      RVM.retMagDens (kerSlice σ a b) t x (x+z)=RVM.retMagDens (kerSlice σ s b) t x (x+z):=by
    simp only [RVM.retMagDens,hdens]
  have hie (b:ι):= RVM.intOn_retElecDens_le (s:=kerSlice σ a b) (ha.f1 b)
    ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
    (sourceSlice_cpt ha.compact b) ht.le le_rfl x
  have hib (b:ι):= RVM.intOn_retMagDens_le (s:=kerSlice σ a b) (ha.f1 b)
    ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
    (sourceSlice_cpt ha.compact b) ht.le le_rfl x
  have hproj:∀ (F:Vec→ Vec) (hF:IntegrableOn F (ball (0:Vec) t)) (k:Fin 3),
      (∫ z in ball (0:Vec) t,F z) k = ∫ z in ball (0:Vec) t,F z k:= fun F hF k=>
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).integral_comp_comm hF).symm
  have hEa:= vec_of_comps (F:=a.E (t,x)) (U:=msElecBdryField σ (msDatumBdrySol d) t x)
    (g:=fun b=>∫ z in ball (0:Vec) t,RVM.retElecDens (kerSlice σ a b) t x (x+z)) (c:=σ.weight)
    (fun i=>by
      rw [species_elec_phys_representation_bef ha ham ht htτ x i,
        msElecBdry_init_congr hf0 hE0 hB0 ht x i]
      simp only [msElecBdryField,hproj _ (hie _)])
  have hBa:= vec_of_comps (F:=a.B (t,x)) (U:=msMagBdryField σ (msDatumBdrySol d) t x)
    (g:=fun b=>∫ z in ball (0:Vec) t,RVM.retMagDens (kerSlice σ a b) t x (x+z)) (c:=σ.weight)
    (fun i=>by
      rw [species_mag_phys_representation_bef ha ham ht htτ x i,
        msMagBdry_init_congr hf0 hE0 hB0 ht x i]
      simp only [msMagBdryField,hproj _ (hib _)])
  have hte:= msCutoff_eq hτH htτ.le s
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
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {d:Datum ι}
omit [Fintype ι] in
lemma norm_iteratedFDeriv_wsum {U:Type*} [NormGroup U] [NSpace ℝ U] [Fintype ι]
    (w:ι→ ℝ) {g:ι→ U→ ℝ} (hg:∀ b,CD ℝ ∞ (g b)) (k:ℕ) (x:U) :
    ‖iterD ℝ k (fun y=>∑ b,w b * g b y) x‖≤ ∑ b,|w b| * ‖iterD ℝ k (g b) x‖:=by
  have h:∀ b∈(Finset.univ:Finset ι),CD ℝ k (fun y=>w b * g b y) :=
    fun b _=>(contDiff_const.mul (hg b)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_sum h,Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _=>?_)
  have hh:= RVM.norm_iteratedFDeriv_const_smul (hg b) k (w b) x
  simp only [smulMul,Real.norm_eq_abs] at hh
  rw [hh]
def signedDens (σ:Species ι) (d:Datum ι):Phase→ ℝ:= fun z=>∑ b,σ.weight b * d.f₀ b z
lemma signedDens_smth (hd:Admissible σ d):CD ℝ ∞ (signedDens σ d) :=
  ContDiff.sum fun b _=>contDiff_const.mul (hd.1 b)
lemma signedDens_cpt (hd:Admissible σ d):CptSupp (signedDens σ d):=by
  refine HasCompactSupport.intro (isCompact_iUnion fun b=>hd.2.1 b) ?_
  intro z hz
  simp only [mem_iUnion,not_exists] at hz
  exact Finset.sum_eq_zero fun b _=>by
    rw [image_eq_zero_of_notMem_tsupport (hz b),mul_zero]
lemma slice_integ (hd:Admissible σ d) (b:ι) (y:Vec) {W:Type*} [NormGroup W]
    [NSpace ℝ W] [CompleteSpace W] {w:Vec→ W} (hw:Cont w) :
    Integrable (fun v=>d.f₀ b (y,v)•w v) :=
  RVM.datum_vel_integ (hd.1 b).continuous (hd.2.1 b) (H:=fun p=>w p.2)
    (hw.comp cSnd).continuousOn y (RVM.basis 0)
    (by change ‖(PiLp.single 2 0 (1:ℝ):Vec)‖=1; simp)
lemma totalRho_datum (hd:Admissible σ d) (y:Vec) :
    totalRho σ (msDatumBdrySol d) (0,y) = RVM.rho (signedDens σ d) y:=by
  have hi (b:ι):Integrable (fun v=>σ.weight b * d.f₀ b (y,v)):=by
    simpa only [smulMul,mul_one] using (slice_integ hd b y (w:=fun _=>(1:ℝ)) cConst).const_mul (σ.weight b)
  simp only [totalRho,msDatumBdrySol,RVM.rho,signedDens]
  rw [integral_finset_sum _ (fun b _=>hi b)]
  exact Finset.sum_congr rfl fun b _=>(integral_const_mul _ _).symm
lemma totalCurr_datum (hd:Admissible σ d) (y:Vec) :
    totalCurr σ (msDatumBdrySol d) (0,y) = RVM.current (signedDens σ d) y:=by
  have hi (b:ι):Integrable (fun v=>(σ.weight b * d.f₀ b (y,v))•RVM.velocity v):=by
    refine ((slice_integ hd b y (RVM.contDiff_vel (k:=1)).continuous).smul (σ.weight b)).congr (Eventually.of_forall fun v=>?_)
    simp [smul_smul]
  simp only [totalCurr,msDatumBdrySol,RVM.current,signedDens,Finset.sum_smul]
  rw [integral_finset_sum _ (fun b _=>hi b)]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [← integral_smul]; congr 1; funext v; rw [smul_smul]
lemma signed_curr_eq_intg (hd:Admissible σ d) (x:Vec) (j:Fin 3) :
    RVM.current (signedDens σ d) x j = ∫ v,signedDens σ d (x,v) * velocity v j:=by
  have hi:= RVM.datum_vel_integ (signedDens_smth hd).continuous (signedDens_cpt hd)
    (((RVM.contDiff_vel (k:=1)).continuous.comp cSnd).continuousOn)
    x (RVM.basis 0) (by change ‖(PiLp.single 2 0 (1:ℝ):Vec)‖=1; simp)
  exact RVM.intg_vec_apply hi j
lemma signed_waveCurr (hd:Admissible σ d) (t:ℝ) (x:Vec) (i:Fin 3) :
    RVM.datumWtSph (signedDens σ d) (fun p=>velocity p.2 i) (t,x) =
      RVM.waveK (fun y=>RVM.current (signedDens σ d) y i) (t,x):=by
  simp only [RVM.datumWtSph,RVM.waveK,RVM.sphereSum,integral_const_mul,
    signed_curr_eq_intg hd]
lemma signed_magMom (hd:Admissible σ d) (t:ℝ) (x:Vec) (i:Fin 3) :
    RVM.datumWtSph (signedDens σ d) (fun p=>p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
      p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i)) (t,x)=
      (4*Real.pi)⁻¹*(∫ a:RVM.Sphere,
        t*a.1 (RVM.curlA i)*RVM.current (signedDens σ d) (x+t•a.1) (RVM.curlB i)-
        t*a.1 (RVM.curlB i)*RVM.current (signedDens σ d) (x+t•a.1) (RVM.curlA i) ∂(RVM.surfμ)):=by
  unfold RVM.datumWtSph
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi (j:Fin 3):Integrable (fun v=>signedDens σ d (x+t•a.1,v)*velocity v j):=by
    exact RVM.datum_vel_integ (signedDens_smth hd).continuous (signedDens_cpt hd)
      (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp
        ((RVM.contDiff_vel (k:=1)).continuous.comp cSnd)).continuousOn)
      (x+t•a.1) a.1 (RVM.sph_norm a)
  simp_rw [mul_sub,show ∀ j k:Fin 3,∀ v:Vec,signedDens σ d (x+t•a.1,v)*(a.1 j*velocity v k)=
    a.1 j*(signedDens σ d (x+t•a.1,v)*velocity v k) by intros; ring]
  rw [integral_sub ((hi _).const_mul _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    signed_curr_eq_intg hd,signed_curr_eq_intg hd]
  ring
lemma elec_flux_sum (hd:Admissible σ d) (t:ℝ) (ht:0<t) (x:Vec) (i:Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
    ∑ b,σ.weight b * RVM.datumWtSph (d.f₀ b)
      (fun p=>RVM.dot p.1 (RVM.datumElecFluxKer i (-p.1,p.2))) (t,x):=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  let ds:RVM.Datum:= ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb:(4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
      RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumElecFluxKer i (-p.1,p.2))) (t,x):=by
    change (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retElecFlux (RVM.datumBdrySol ds) t x i (x+t•n.1)) ∂(RVM.surfμ)) = _
    simp_rw [RVM.datum_init_elec_flux_normlised ds i ht]
    rw [RVM.datumWtSph_flux (hd.1 b).continuous (hd.2.1 b) (RVM.contOn_datumElecFluxKer i)]
  rw [← hb]; ring
lemma mag_flux_sum (hd:Admissible σ d) (t:ℝ) (ht:0<t) (x:Vec) (i:Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
    ∑ b,σ.weight b * RVM.datumWtSph (d.f₀ b)
      (fun p=>RVM.dot p.1 (RVM.datumMagFluxKer i (-p.1,p.2))) (t,x):=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  let ds:RVM.Datum:= ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb:(4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
      RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumMagFluxKer i (-p.1,p.2))) (t,x):=by
    change (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retMagFlux (RVM.datumBdrySol ds) t x i (x+t•n.1)) ∂(RVM.surfμ)) = _
    simp_rw [RVM.datum_init_mag_flux_normlised ds i ht]
    rw [RVM.datumWtSph_flux (hd.1 b).continuous (hd.2.1 b) (RVM.contOn_datumMagFluxKer i)]
  rw [← hb]; ring
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {d:Datum ι}
lemma SlabEquations.equationsBef {s:Solution ι} {T:ℝ} (h:SlabEquations σ s T) :
    EquationsBef σ s T:=by
  intro t ht htT
  simpa only [RVM.derivWithin_Ici_eq_Icc_of_lt _ htT] using h t ⟨ht,htT.le⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι]
theorem SmthClsPrefix.scaled_vlasov {σ:Species ι} {d:Datum ι} {s:Solution ι} {T:ℝ}
    (hs:SmthClsPrefix σ d s T) (i:ι) :
    RVM.VlasovOn (s.f i) (fun p=>σ.kappa i•s.E p) (fun p=>σ.kappa i•s.B p) T:=by
  intro t ht x v
  have h:= (hs.equations t ht.1.le ht.2).1 i x v
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at h
  rw [RVM.cross_smul_right]
  rw [smul_add] at h
  exact h
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι}
lemma SmthClsPrefix.part_bound_datum {d:Datum ι} {s:Solution ι} {U A:ℝ}
    (hs:SmthClsPrefix σ d s U) (hU:0<U) (b:ι) (hA:∀ z,|d.f₀ b z|≤A) :
    ∀ t∈Icc (0:ℝ) U,∀ z,|s.f b (t,z)|≤A:=by
  intro t ht z
  obtain ⟨α,hα,ode⟩:= RVM.exists_lorentz_ode_on_slab hU.le ht
    ((contDiffOn_const (c:= σ.kappa b)).smul (hs.E_smooth.of_le (show (2:WithTop ℕ∞)≤ ↑(⊤:ℕ∞) by decide) |>.mono (fun _ hw=>hw.1)))
    ((contDiffOn_const (c:= σ.kappa b)).smul (hs.B_smooth.of_le (show (2:WithTop ℕ∞)≤ ↑(⊤:ℕ∞) by decide) |>.mono (fun _ hw=>hw.1))) z
  subst z
  rcases ht.1.eq_or_lt with ht0 | ht0
  · simp only [← ht0,hs.initial_f]; exact hA _
  have hsub:Icc 0 t ⊆ Icc 0 U:= fun _ h=>⟨h.1,h.2.trans ht.2⟩
  have hc:ContOn (fun r=>s.f b (r,α r)) (Icc 0 t) :=
    (hs.f_smooth b).continuousOn.comp (continuousOn_id.prodMk (fun r hr=>(ode r (hsub hr)).continuousWithinAt.mono hsub))
      (fun r hr=>hsub hr)
  have hd (r:ℝ) (hr:r∈Ioo 0 t):HasDerivAt (fun q=>s.f b (q,α q)) (0:ℝ) r:=by
    have hu:r∈Ioo 0 U:= ⟨hr.1,hr.2.trans_le ht.2⟩
    have hdiff:= ((hs.f_smooth b (r,α r) (Ioo_subset_Icc_self hu)).contDiffAt
      (Filter.mem_of_superset (prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) Filter.univ_mem) (fun _ h=>h.1))).differentiableAt (by simp)
    have hh:= (ode r (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have eq:= RVM.hasDerivAt_part_along_curve (X:= fun q=>(α q).1) (V:= fun q=>(α q).2) hdiff hh.fst hh.snd
    rw [← hs.scaled_vlasov b r hu (α r).1 (α r).2]
    exact eq
  obtain ⟨r,_,he⟩:= exists_hasDerivAt_eq_slope _ (fun _=>0) ht0 hc hd
  have heq:= sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr ht0.ne'))
  rw [heq,hs.initial_f]; exact hA _
lemma SmthClsPrefix.spaceBound {d:Datum ι} {s:Solution ι} {U A:ℝ}
    (hs:SmthClsPrefix σ d s U) (hU:0<U) (b:ι) (hA:∀ z, d.f₀ b z ≠ 0 → ‖z.1‖≤A) :
    ∀ t∈Icc (0:ℝ) U,∀ z, s.f b (t,z) ≠ 0 → ‖z.1‖≤A+t:=by
  intro t ht z hz
  obtain ⟨α,hα,ode⟩:= RVM.exists_lorentz_ode_on_slab hU.le ht
    ((contDiffOn_const (c:= σ.kappa b)).smul (hs.E_smooth.of_le (show (2:WithTop ℕ∞)≤ ↑(⊤:ℕ∞) by decide) |>.mono (fun _ hw=>hw.1)))
    ((contDiffOn_const (c:= σ.kappa b)).smul (hs.B_smooth.of_le (show (2:WithTop ℕ∞)≤ ↑(⊤:ℕ∞) by decide) |>.mono (fun _ hw=>hw.1))) z
  subst z
  rcases ht.1.eq_or_lt with ht0 | ht0
  · simp only [← ht0,hs.initial_f] at hz; simpa only [← ht0,add_zero] using hA _ hz
  have hsub:Icc 0 t ⊆ Icc 0 U:= fun _ h=>⟨h.1,h.2.trans ht.2⟩
  have hc:ContOn (fun r=>s.f b (r,α r)) (Icc 0 t) :=
    (hs.f_smooth b).continuousOn.comp (continuousOn_id.prodMk (fun r hr=>(ode r (hsub hr)).continuousWithinAt.mono hsub))
      (fun r hr=>hsub hr)
  have hd (r:ℝ) (hr:r∈Ioo 0 t):HasDerivAt (fun q=>s.f b (q,α q)) (0:ℝ) r:=by
    have hu:r∈Ioo 0 U:= ⟨hr.1,hr.2.trans_le ht.2⟩
    have hdiff:= ((hs.f_smooth b (r,α r) (Ioo_subset_Icc_self hu)).contDiffAt
      (Filter.mem_of_superset (prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) Filter.univ_mem) (fun _ h=>h.1))).differentiableAt (by simp)
    have hh:= (ode r (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have eq:= RVM.hasDerivAt_part_along_curve (X:= fun q=>(α q).1) (V:= fun q=>(α q).2) hdiff hh.fst hh.snd
    rw [← hs.scaled_vlasov b r hu (α r).1 (α r).2]
    exact eq
  obtain ⟨r,_,he⟩:= exists_hasDerivAt_eq_slope _ (fun _=>0) ht0 hc hd
  have heq:= sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr ht0.ne'))
  rw [heq,hs.initial_f] at hz
  have hX : ∀ r∈Icc 0 U,HasDerivWithinAt (fun q=>(α q).1) (RVM.velocity (α r).2) (Icc 0 U) r := fun r hr => (ode r hr).fst
  have hl : LipschitzOnWith 1 (fun q=>(α q).1) (Icc 0 U) := (convex_Icc 0 U).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hX (fun q _ => by exact_mod_cast (RVM.norm_vel_lt_one (α q).2).le)
  have hd := hl.dist_le_mul t ht 0 ⟨le_rfl,hU.le⟩
  simp only [dist_eq_norm,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1,NNReal.coe_one,one_mul] at hd
  have hh := norm_add_le ((α t).1-(α 0).1) (α 0).1
  rw [sub_add_cancel] at hh
  linarith [hA _ hz]
end
end OAI.RVMS
end
section
namespace OAI
section
namespace RVM
lemma ker_volterra_norm {W:Type*} [NormGroup W] [NSpace ℝ W]
    [CompleteSpace W] {F:Vec→ W} {t C:ℝ} (ht:0≤t) (_:0≤C)
    (hF:IntegrableOn F (ball (0:Vec) t)) {g:ℝ→ ℝ} (hg:Cont g)
    (hb:∀ z,0<‖z‖→ ‖z‖≤t→ ‖F z‖≤C*g (t-‖z‖)/‖z‖^2) :
    ‖∫ z in ball (0:Vec) t,F z‖≤(4*Real.pi)*C*(∫ u in Icc (0:ℝ) t,g u):=by
  rw [intg_ball_polar_flip hF]
  have hr:IntegrableOn (fun r=>C*g (t-r)) (Ioo (0:ℝ) t) :=
    ((continuous_const.mul (hg.comp (continuous_const.sub cId))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hin (a:Sphere):‖∫ r in Ioo (0:ℝ) t,r^2•F (-(r•a.1))‖ ≤
      C*(∫ u in Icc (0:ℝ) t,g u):=by
    have hh:= norm_integral_le_of_norm_le hr (f:=fun r=>r^2•F (-(r•a.1))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have he:‖-(r•a.1)‖=r:=by
        rw [norm_neg,normSmul,Real.norm_eq_abs,abs_of_pos hr.1,sph_norm,mul_one]
      rw [normSmul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
      have hh:= hb (-(r•a.1)) (by simpa only [he] using hr.1) (by simpa only [he] using hr.2.le)
      rw [he] at hh
      exact (mulLeft hh (sq_nonneg r)).trans_eq (by field_simp [ne_of_gt hr.1]))
    apply hh.trans_eq
    rw [←integral_Icc_eq_integral_Ioo,integral_const_mul,intg_Icc_sub g ht]
  have hh:= norm_integral_le_of_norm_le_const (μ:=surfμ) (Filter.Eventually.of_forall hin)
  simpa only [sph_area,smulMul,mul_assoc,mul_comm,mul_left_comm] using hh
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
local instance {α:Type*} [MeasureSpace α] {p:α→ Prop}:MeasureSpace (Subtype p):= Measure.Subtype.measureSpace
section SphereJets
local instance:CompactSpace Sphere:= isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
lemma freeWave_der_bound_hor {g h:Vec→ ℝ} (hg:CD ℝ ∞ g) (hh:CD ℝ ∞ h)
    (n:ℕ) (H:ℝ) {C:ℝ} (hC:0≤C)
    (hg0:∀ x,‖iterD ℝ n g x‖≤C)
    (hg1:∀ x,‖iterD ℝ (n+1) g x‖≤C)
    (hh0:∀ x,‖iterD ℝ n h x‖≤C)
    {t:ℝ} (ht:t∈Icc (0:ℝ) H) (x:Vec) :
    ‖iterD ℝ n (fun y=>freeWave g h (t,y)) x‖≤(1+2*H)*C:=by
  let A:Sphere→ Vec→ ℝ:= fun a y=>g (y+t•a.1)
  let B:Sphere→ Vec→ ℝ:= fun a y=>fderiv ℝ g (y+t•a.1) a.1
  let D:Sphere→ Vec→ ℝ:= fun a y=>h (y+t•a.1)
  have hA:SmthCptFam A:= SmthCptFam.ofJoint
    (hg.comp (contDiff_snd.add ((cdConst (c:=t)).smul cdFst))) cVal
  have hB:SmthCptFam B:= SmthCptFam.ofJoint
    (((hg.fderiv_right (m:=∞) (by simp)).comp (contDiff_snd.add ((cdConst (c:=t)).smul cdFst))).clm_apply
      cdFst) cVal
  have hD:SmthCptFam D:= SmthCptFam.ofJoint
    (hh.comp (contDiff_snd.add ((cdConst (c:=t)).smul cdFst))) cVal
  have ha:= sph_average_der_bound hA n (fun a y=>by
    dsimp only [A]; rw [iteratedFDeriv_comp_add_right]; exact hg0 _) x
  have hd:= sph_average_der_bound hD n (fun a y=>by
    dsimp only [D]; rw [iteratedFDeriv_comp_add_right]; exact hh0 _) x
  have hb:= sph_average_der_bound hB n (fun a y=>by
    change ‖iterD ℝ n (fun z=>(fun w=>fderiv ℝ g w a.1) (z+t•a.1)) y‖≤C
    rw [iteratedFDeriv_comp_add_right (f:=fun w=>fderiv ℝ g w a.1) n (t•a.1) y]
    have hh':= norm_iteratedFDeriv_clm_apply_const (x:=y+t•a.1)
      (hg.fderiv_right (m:=∞) (by simp)).contDiffAt (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞))
      (c:=a.1)
    rw [sph_norm a,one_mul,norm_iteratedFDeriv_fderiv] at hh'
    exact hh'.trans (hg1 _)) x
  let a:Vec→ ℝ:= fun y=>(4*Real.pi)⁻¹•∫ u,A u y ∂surfμ
  let b:Vec→ ℝ:= fun y=>(4*Real.pi)⁻¹•∫ u,B u y ∂surfμ
  let c:Vec→ ℝ:= fun y=>(4*Real.pi)⁻¹•∫ u,D u y ∂surfμ
  have has:CD ℝ ∞ a:= (contDiff_intg_smthFam surfμ hA).const_smul _
  have hbs:CD ℝ ∞ b:= (contDiff_intg_smthFam surfμ hB).const_smul _
  have hcs:CD ℝ ∞ c:= (contDiff_intg_smthFam surfμ hD).const_smul _
  have he:(fun y=>freeWave g h (t,y))=(fun y=>a y+t•b y+t•c y):=by
    funext y
    rw [freeWave_sph hg]
    simp only [a,b,c,A,B,D,smulMul]
    ring
  rw [he]
  have hb':‖iterD ℝ n (fun y=>t•b y) x‖≤t*C:=by
    rw [iteratedFDeriv_const_smul_apply' ((hbs.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
      Real.norm_of_nonneg ht.1]
    exact mulLeft hb ht.1
  have hc':‖iterD ℝ n (fun y=>t•c y) x‖≤t*C:=by
    rw [iteratedFDeriv_const_smul_apply' ((hcs.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
      Real.norm_of_nonneg ht.1]
    exact mulLeft hd ht.1
  exact (norm_iteratedFDeriv_add_le (has.add (hbs.const_smul t)) (hcs.const_smul t) n x).trans
    ((add_le_add ((norm_iteratedFDeriv_add_le has (hbs.const_smul t) n x).trans
      (add_le_add ha hb')) hc').trans (by nlinarith [ht.2]))
end SphereJets
lemma BoundedSmth.freeWave_coordinate_jets_hor {E B:Vec→ Vec}
    (hE:BoundedSmth E) (hB:BoundedSmth B) (H:ℝ) (hH:0≤H) (n:ℕ) (i:Fin 3) :
    ∃ C:ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) H,∀ x,
      ‖iterD ℝ n (fun y=>freeWave (fun z=>E z i) (fun z=>curl B z i) (t,y)) x‖≤C ∧
      ‖iterD ℝ n (fun y=>freeWave (fun z=>B z i) (fun z=>-curl E z i) (t,y)) x‖≤C:=by
  obtain ⟨A,hA⟩:= hE.2 n
  obtain ⟨D,hD⟩:= hE.2 (n+1)
  obtain ⟨K,hK⟩:= hB.2 n
  obtain ⟨L,hL⟩:= hB.2 (n+1)
  let C:= max A 0+2*max D 0+max K 0+2*max L 0
  have hC:0≤C:=by dsimp [C]; positivity
  have hAC:A≤C:=by dsimp [C]; linarith [le_max_left A 0,le_max_right D 0,le_max_right K 0,le_max_right L 0]
  have hDC:2*D≤C:=by dsimp [C]; linarith [le_max_left D 0,le_max_right A 0,le_max_right K 0,le_max_right L 0]
  have hKC:K≤C:=by dsimp [C]; linarith [le_max_left K 0,le_max_right D 0,le_max_right A 0,le_max_right L 0]
  have hLC:2*L≤C:=by dsimp [C]; linarith [le_max_left L 0,le_max_right D 0,le_max_right K 0,le_max_right A 0]
  have hD0:0≤D:= (norm0 _).trans (hD 0)
  have hL0:0≤L:= (norm0 _).trans (hL 0)
  have hp:CD ℝ ∞ (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff
  refine ⟨(1+2*H)*C,by positivity,?_⟩
  intro t ht x
  constructor
  · apply freeWave_der_bound_hor (hp.comp hE.1) (hp.comp (contDiff_curl hB.1)) n H hC
      (fun y=>(norm_iteratedFDeriv_coordinate hE.1 n y i).trans ((hA y).trans hAC))
      (fun y=>(norm_iteratedFDeriv_coordinate hE.1 (n+1) y i).trans ((hD y).trans (by linarith)))
      (fun y=>(norm_iteratedFDeriv_curl_coordinate hB.1 n y i).trans
        ((mulLeft (hL y) (by norm_num)).trans hLC)) ht x
  · apply freeWave_der_bound_hor (hp.comp hB.1) (hp.comp (contDiff_curl hE.1) |>.neg) n H hC
      (fun y=>(norm_iteratedFDeriv_coordinate hB.1 n y i).trans ((hK y).trans hKC))
      (fun y=>(norm_iteratedFDeriv_coordinate hB.1 (n+1) y i).trans ((hL y).trans (by linarith))) _ ht x
    intro y
    change ‖iterD ℝ n (-(fun z=>curl E z i)) y‖≤C
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact (norm_iteratedFDeriv_curl_coordinate hE.1 n y i).trans
      ((mulLeft (hD y) (by norm_num)).trans hDC)
lemma datumWtSph_smth_bound_hor {f:Phase→ ℝ} (hf:CD ℝ ∞ f)
    (hc:CptSupp f) {H:Vec×Vec→ ℝ}
    (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ)) (n:ℕ) (T:ℝ) (hT:0≤T) :
    CD ℝ ∞ (datumWtSph f H) ∧ ∃ C:ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) T,∀ x,
      ‖iterD ℝ n (fun y=>datumWtSph f H (t,y)) x‖≤C:=by
  obtain ⟨P,hP⟩:= (hc.image cSnd).isBounded.exists_norm_le
  have hzero (x v:Vec) (hv:v∉closedBall (0:Vec) P):f (x,v)=0:=by
    by_contra hne
    exact hv (mem_closedBall_zero_iff.mpr (hP v ⟨(x,v),subset_tsupport _ hne,rfl⟩))
  let:CompactSpace Sphere:= isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let:CompactSpace (closedBall (0:Vec) P):= isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let:IsFiniteMeasure (volume:Measure (closedBall (0:Vec) P)):= ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  let α:= Sphere×closedBall (0:Vec) P
  let μ:Measure α:= surfμ.prod volume
  let c:α→ ℝ:= fun a=>H (a.1.1,a.2.1)
  let F:α→ (ℝ×Vec)→ ℝ:= fun a p=>f (p.2+p.1•a.1.1,a.2.1)
  have hcc:Cont c:= hH.comp_continuous
    ((continuous_subtype_val.comp cFst).prodMk (continuous_subtype_val.comp cSnd))
    (fun a=>⟨a.1.2,mem_univ _⟩)
  have hF:SmthCptFam F:= SmthCptFam.ofJoint
    (hf.comp ((contDiff_snd.snd.add (contDiff_snd.fst.smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
    ((continuous_subtype_val.comp cFst).prodMk (continuous_subtype_val.comp cSnd))
  have hG:= hF.const_smul hcc
  have he:datumWtSph f H=(fun p:ℝ×Vec=>(4*Real.pi)⁻¹*p.1*(∫ a,c a*F a p ∂μ)):=by
    funext p
    have hint:Integrable (fun a:α=>c a*F a p) μ :=
      (hcc.mul (hF.continuous.comp (continuous_const.prodMk cId))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi:(∫ a:α,c a*F a p ∂μ)=
        ∫ a:Sphere,∫ v:Vec,f (p.2+p.1•a.1,v)*H (a.1,v) ∂volume ∂surfμ:=by
      rw [show μ=surfμ.prod volume from rfl,integral_prod _ hint]
      apply integral_congr_ae
      exact ae_of_all _ (fun a=>by
        dsimp only [c,F]
        rw [integral_subtype measurableSet_closedBall (fun v=>H (a.1,v)*f (p.2+p.1•a.1,v))]
        have hz:(∫ v in closedBall (0:Vec) P,H (a.1,v)*f (p.2+p.1•a.1,v))=
            ∫ v:Vec,H (a.1,v)*f (p.2+p.1•a.1,v):=by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro v hv
          rw [hzero _ _ hv,mul_zero]
        rw [hz]
        apply integral_congr_ae
        exact ae_of_all _ (fun v=>mul_comm _ _))
    rw [hi]
    simp only [datumWtSph,integral_const_mul]
    ring
  have hs:CD ℝ ∞ (datumWtSph f H):=by
    rw [he]
    exact (contDiff_const.mul cdFst).mul (contDiff_intg_smthFam μ hG)
  refine ⟨hs,?_⟩
  obtain ⟨D,hD,hd⟩:= smth_cpt_jets_bound hf hc n
  obtain ⟨L,hL⟩:= hcc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  let C:= max L 0
  have hC:0≤C:= le_max_right _ _
  have hcB (a:α):|c a|≤C:= (hL a).trans (le_max_left _ _)
  refine ⟨(4*Real.pi)⁻¹*(T*(μ.real univ*(C*D))),by positivity,?_⟩
  intro t ht x
  have hFt:SmthCptFam (fun a:α=>fun y:Vec=>f (y+t•a.1.1,a.2.1)) :=
    SmthCptFam.ofJoint
      (hf.comp ((contDiff_snd.add ((cdConst (c:=t)).smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
      ((continuous_subtype_val.comp cFst).prodMk (continuous_subtype_val.comp cSnd))
  have hGt:= hFt.const_smul hcc
  have hj:= norm_iteratedFDeriv_intg_le μ n hGt x
  have hb (a:α):‖iterD ℝ n (fun y=>c a*f (y+t•a.1.1,a.2.1)) x‖≤C*D:=by
    rw [show (fun y=>c a*f (y+t•a.1.1,a.2.1))=(fun y=>c a•(fun z=>f (z,a.2.1)) (y+t•a.1.1)) from rfl,
      iteratedFDeriv_const_smul_apply' (((hFt.1 a).of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
      Real.norm_eq_abs,iteratedFDeriv_comp_add_right (f:=fun z=>f (z,a.2.1)) n (t•a.1.1) x]
    exact mul_le_mul (hcB a) ((norm_iteratedFDeriv_phase_slice hf n _ _).trans (hd n le_rfl _))
      (norm0 _) hC
  have hint:Integrable (fun a=>‖iterD ℝ n (fun y=>c a•f (y+t•a.1.1,a.2.1)) x‖) μ :=
    ((hGt.2 n).comp (continuous_const.prodMk cId)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hij:= hj.trans (integral_mono hint (integrable_const (C*D)) hb)
  simp only [integral_const,smulMul] at hij
  have hej:(fun y=>datumWtSph f H (t,y))=
      (fun y=>((4*Real.pi)⁻¹*t)•(∫ a,c a•f (y+t•a.1.1,a.2.1) ∂μ)):=by
    funext y
    rw [he]
    rfl
  rw [hej,iteratedFDeriv_const_smul_apply' (((contDiff_intg_smthFam μ hGt).of_le
    (by exact_mod_cast le_top)).contDiffAt),normSmul,Real.norm_of_nonneg (mul0 (by positivity) ht.1:0≤(4*Real.pi)⁻¹*t)]
  exact (mulLeft hij (mul0 (by positivity) ht.1)).trans (by
    have hn:0≤μ.real univ*(C*D):=by positivity
    calc
      _ = (4*Real.pi)⁻¹*(t*(μ.real univ*(C*D))):=by ring
      _≤ (4*Real.pi)⁻¹*(T*(μ.real univ*(C*D))) :=
        mulLeft (mulRight ht.2 hn) (by positivity))
end RVM
end
end OAI
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {d:Datum ι}
lemma elecConeBdry_datum_jets_hor (hd:Admissible σ d) (T:ℝ) (hT:0≤T) (k:ℕ) (i:Fin 3) :
    ∃ C:ℝ,0≤C ∧ ∀ t∈Ioc (0:ℝ) T,
      CD ℝ ∞ (fun x=>msElecBdry σ (msDatumBdrySol d) t x i 0) ∧
      ∀ x,‖iterD ℝ k (fun y=>msElecBdry σ (msDatumBdrySol d) t y i 0) x‖≤C:=by
  have hp (j:Fin 3):CD ℝ ∞ (fun v:Vec=>v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩:= RVM.BoundedSmth.freeWave_coordinate_jets_hor hd.2.2.2.1 hd.2.2.2.2.1 T hT k i
  choose hFs B hB hflux using fun b=>RVM.datumWtSph_smth_bound_hor (hd.1 b) (hd.2.1 b)
    (RVM.contOn_fluxWeight (RVM.contOn_datumElecFluxKer i)) k T hT
  obtain ⟨hRs,D,hD,hrho⟩:= RVM.datumWtSph_smth_bound_hor (signedDens_smth hd) (signedDens_cpt hd)
    (((hp i).continuous.comp cFst).continuousOn) k T hT
  obtain ⟨hJs,L,hL,hcurrent⟩:= RVM.datumWtSph_smth_bound_hor (signedDens_smth hd) (signedDens_cpt hd)
    (((hp i).continuous.comp ((RVM.contDiff_vel (k:=1)).continuous.comp cSnd)).continuousOn) k T hT
  let a:= RVM.freeWave (fun y=>d.E₀ y i) (fun y=>RVM.curl d.B₀ y i)
  let F:= fun b=>RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumElecFluxKer i (-p.1,p.2)))
  let c:= RVM.datumWtSph (signedDens σ d) (fun p=>p.1 i)
  let e:= RVM.datumWtSph (signedDens σ d) (fun p=>velocity p.2 i)
  let ds:RVM.Datum:= ⟨signedDens σ d,d.E₀,d.B₀⟩
  have has:CD ℝ ∞ a:= RVM.contDiff_freeWave ((hp i).comp hd.2.2.2.1.1)
    ((hp i).comp (RVM.contDiff_curl hd.2.2.2.2.1.1))
  refine ⟨A+∑ b,|σ.weight b| * B b+D+L,by have:= Finset.sum_nonneg fun b (_:b∈Finset.univ)=>mul0 (abs0 (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq:(fun x=>msElecBdry σ (msDatumBdrySol d) t x i 0)=
      (fun x=>a (t,x)-(∑ b,σ.weight b * F b (t,x))-c (t,x)-e (t,x)):=by
    funext x
    simp only [msElecBdry,subZero]
    rw [elec_flux_sum hd t ht.1 x i]
    simp_rw [totalRho_datum hd,totalCurr_datum hd]
    rw [← RVM.datumWtSph_rho ds,← signed_waveCurr hd]
    rfl
  rw [heq]
  have ha:= has.comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hb (b:ι):= (hFs b).comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hs:CD ℝ ∞ (fun y=>∑ b,σ.weight b * F b (t,y)):= ContDiff.sum fun b _=>contDiff_const.mul (hb b)
  have hc:= hRs.comp ((cdConst (c:=t)).prodMk contDiff_id)
  have he:= hJs.comp ((cdConst (c:=t)).prodMk contDiff_id)
  refine ⟨((ha.sub hs).sub hc).sub he,?_⟩
  intro x
  have hsum:= (norm_iteratedFDeriv_wsum σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _=>mulLeft (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs0 _))
  exact (RVM.norm_iteratedFDeriv_sub_le ((ha.sub hs).sub hc) he k x).trans (add_le_add
    ((RVM.norm_iteratedFDeriv_sub_le (ha.sub hs) hc k x).trans (add_le_add
      ((RVM.norm_iteratedFDeriv_sub_le ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).1 hsum))
        (hrho t ⟨ht.1.le,ht.2⟩ x))) (hcurrent t ⟨ht.1.le,ht.2⟩ x))
lemma magConeBdry_datum_jets_hor (hd:Admissible σ d) (T:ℝ) (hT:0≤T) (k:ℕ) (i:Fin 3) :
    ∃ C:ℝ,0≤C ∧ ∀ t∈Ioc (0:ℝ) T,
      CD ℝ ∞ (fun x=>msMagBdry σ (msDatumBdrySol d) t x i 0) ∧
      ∀ x,‖iterD ℝ k (fun y=>msMagBdry σ (msDatumBdrySol d) t y i 0) x‖≤C:=by
  have hp (j:Fin 3):CD ℝ ∞ (fun v:Vec=>v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩:= RVM.BoundedSmth.freeWave_coordinate_jets_hor hd.2.2.2.1 hd.2.2.2.2.1 T hT k i
  choose hFs B hB hflux using fun b=>RVM.datumWtSph_smth_bound_hor (hd.1 b) (hd.2.1 b)
    (RVM.contOn_fluxWeight (RVM.contOn_datumMagFluxKer i)) k T hT
  obtain ⟨hRs,D,hD,hmoment⟩:= RVM.datumWtSph_smth_bound_hor (signedDens_smth hd) (signedDens_cpt hd)
    ((RVM.cont_datumMagMom i).continuousOn) k T hT
  let a:= RVM.freeWave (fun y=>d.B₀ y i) (fun y=>-RVM.curl d.E₀ y i)
  let F:= fun b=>RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumMagFluxKer i (-p.1,p.2)))
  let c:= RVM.datumWtSph (signedDens σ d) (fun p=>p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
    p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i))
  have has:CD ℝ ∞ a:= RVM.contDiff_freeWave ((hp i).comp hd.2.2.2.2.1.1)
    (((hp i).comp (RVM.contDiff_curl hd.2.2.2.1.1)).neg)
  refine ⟨A+∑ b,|σ.weight b| * B b+D,by have:= Finset.sum_nonneg fun b (_:b∈Finset.univ)=>mul0 (abs0 (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq:(fun x=>msMagBdry σ (msDatumBdrySol d) t x i 0)=
      (fun x=>a (t,x)-(∑ b,σ.weight b * F b (t,x))+c (t,x)):=by
    funext x
    simp only [msMagBdry,subZero]
    rw [mag_flux_sum hd t ht.1 x i]
    simp_rw [totalCurr_datum hd]
    rw [← signed_magMom hd]
    rfl
  rw [heq]
  have ha:= has.comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hb (b:ι):= (hFs b).comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hs:CD ℝ ∞ (fun y=>∑ b,σ.weight b * F b (t,y)):= ContDiff.sum fun b _=>contDiff_const.mul (hb b)
  have hc:= hRs.comp ((cdConst (c:=t)).prodMk contDiff_id)
  refine ⟨(ha.sub hs).add hc,?_⟩
  intro x
  have hsum:= (norm_iteratedFDeriv_wsum σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _=>mulLeft (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs0 _))
  exact (RVM.norm_iteratedFDeriv_add_le (ha.sub hs) hc k x).trans (add_le_add
    ((RVM.norm_iteratedFDeriv_sub_le ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).2 hsum))
    (hmoment t ⟨ht.1.le,ht.2⟩ x))
lemma datum_bdry_global_jets_hor (hd:Admissible σ d) (T:ℝ) (hT:0≤T) (k:ℕ) :
    ∃ C:ℝ,0≤C ∧
      (∀ x,‖iterD ℝ k d.E₀ x‖≤C ∧ ‖iterD ℝ k d.B₀ x‖≤C) ∧
      ∀ t∈Ioc (0:ℝ) T,
        (CD ℝ ∞ (msElecBdryField σ (msDatumBdrySol d) t) ∧
          CD ℝ ∞ (msMagBdryField σ (msDatumBdrySol d) t)) ∧
        ∀ x,‖iterD ℝ k (msElecBdryField σ (msDatumBdrySol d) t) x‖≤C ∧
          ‖iterD ℝ k (msMagBdryField σ (msDatumBdrySol d) t) x‖≤C:=by
  choose CE hCE he using elecConeBdry_datum_jets_hor hd T hT k
  choose CB hCB hb using magConeBdry_datum_jets_hor hd T hT k
  obtain ⟨D,hD⟩:= hd.2.2.2.1.2 k
  obtain ⟨L,hL⟩:= hd.2.2.2.2.1.2 k
  let C:= max D 0+max L 0+∑ i,(CE i+CB i)
  have hC:0≤C:= add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (Finset.sum_nonneg (fun i _=>add_nonneg (hCE i) (hCB i)))
  have hEC (i):CE i≤C:=by
    have hh:= Finset.single_le_sum (fun j (_:j∈Finset.univ)=>add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [le_max_right D 0,le_max_right L 0,hCB i]
  have hBC (i):CB i≤C:=by
    have hh:= Finset.single_le_sum (fun j (_:j∈Finset.univ)=>add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [le_max_right D 0,le_max_right L 0,hCE i]
  refine ⟨3*C,by positivity,?_,?_⟩
  · intro x
    have hS:0≤∑ i,(CE i+CB i):= Finset.sum_nonneg (fun i _=>add_nonneg (hCE i) (hCB i))
    constructor
    · exact (hD x).trans (by dsimp [C]; linarith [le_max_left D 0,le_max_right L 0])
    · exact (hL x).trans (by dsimp [C]; linarith [le_max_left L 0,le_max_right D 0])
  · intro t ht
    have hes:CD ℝ ∞ (msElecBdryField σ (msDatumBdrySol d) t) :=
      contDiff_euclidean.mpr (fun i=>(he i t ht).1)
    have hbs:CD ℝ ∞ (msMagBdryField σ (msDatumBdrySol d) t) :=
      contDiff_euclidean.mpr (fun i=>(hb i t ht).1)
    refine ⟨⟨hes,hbs⟩,fun x=>⟨?_,?_⟩⟩
    · exact RVM.norm_iteratedFDeriv_vec_le hes k hC (fun i y=>((he i t ht).2 y).trans (hEC i)) x
    · exact RVM.norm_iteratedFDeriv_vec_le hbs k hC (fun i y=>((hb i t ht).2 y).trans (hBC i)) x
end
end OAI.RVMS
end
section
namespace OAI
section
namespace RVM
lemma norm_intg_annulus_inverse_sq_le {W:Type*} [NormGroup W]
    [NSpace ℝ W] {F:Vec→ W} {ε R C:ℝ} (hε:0<ε) (hεR:ε≤R)
    (hC:0≤C) (hF:∀ z∈ball (0:Vec) R \ ball (0:Vec) ε,‖F z‖≤C/‖z‖^2) :
    ‖∫ z in ball (0:Vec) R \ ball (0:Vec) ε,F z‖≤4*Real.pi*C*R:=by
  have hR:0≤R:= hε.le.trans hεR
  by_cases hi:IntegrableOn F (ball (0:Vec) R \ ball (0:Vec) ε)
  · rw [intg_annulus_polar hε hi]
    have hn (n:Sphere):‖∫ r in Ico ε R,r^2•F (r•n.1)‖≤C*R:=by
      have hh:= norm_integral_le_of_norm_le_const (μ:=volume.restrict (Ico ε R))
        (f:=fun r=>r^2•F (r•n.1)) (C:=C) (by
          filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
          have hr0:0<r:= hε.trans_le hr.1
          have hnorm:‖r•n.1‖=r:=by
            simp only [normSmul,Real.norm_of_nonneg hr0.le,sph_norm,mul_one]
          have hb:= hF (r•n.1) (by
            simp only [Set.mem_sdiff,mem_ball,dist_zero_right,hnorm,not_lt]
            exact ⟨hr.2,hr.1⟩)
          rw [hnorm] at hb
          rw [normSmul,Real.norm_of_nonneg (sq_nonneg r)]
          exact (mulLeft hb (sq_nonneg r)).trans_eq (by field_simp))
      simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hεR)] at hh
      exact hh.trans (by nlinarith)
    have hh:= norm_integral_le_of_norm_le_const (μ:=surfμ) (ae_of_all _ hn)
    simpa only [sph_area,smulMul,mul_assoc,mul_comm,mul_left_comm] using hh
  · rw [integral_undef hi,norm_zero]
    positivity
lemma intg_symmetric_annulus_tendsto {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {t:ℝ} (ht:0<t) (hF:IntegrableOn F (ball (0:Vec) t)) :
    Tendsto (fun a:ℝ=>∫ z in ball (0:Vec) (t-a) \ ball (0:Vec) a,F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)):=by
  have hh:Tendsto (fun a:ℝ=>∫ z in ball (0:Vec) t,
      (ball (0:Vec) (t-a) \ ball (0:Vec) a).indicator F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun z=>‖F z‖)
    · exact Eventually.of_forall (fun a=>hF.aestronglyMeasurable.indicator (measurableSet_ball.diff measurableSet_ball))
    · exact Eventually.of_forall (fun a=>ae_of_all _ (fun z=>norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
      have hn:‖z‖<t:=by simpa only [mem_ball_zero_iff] using hz
      have hn0:0<‖z‖:= norm_pos_iff.mpr hz0
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (lt_min hn0 (show 0<t-‖z‖ by linarith))] with a ha
      symm
      apply indicator_of_mem
      simp only [Set.mem_sdiff,mem_ball,dist_zero_right,not_lt]
      exact ⟨by linarith [ha.2.trans_le (min_le_right _ _)],(ha.2.trans_le (min_le_left _ _)).le⟩
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  rw [setIntegral_indicator (measurableSet_ball.diff measurableSet_ball),inter_eq_right.mpr]
  intro z hz
  exact ball_subset_ball (by linarith [ha.1]:t-a≤t) hz.1
lemma norm_intg_ball_of_annulus_bound {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {t C:ℝ} (ht:0<t) (hF:IntegrableOn F (ball (0:Vec) t))
    (hb:∀ ε R:ℝ,0<ε→ ε≤R→ R<t→ ‖∫ z in ball (0:Vec) R \ ball (0:Vec) ε,F z‖≤C) :
    ‖∫ z in ball (0:Vec) t,F z‖≤C:=by
  apply le_of_tendsto (intg_symmetric_annulus_tendsto ht hF).norm
  filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with a ha
  exact hb a (t-a) ha.1 (by linarith [ha.2]) (by linarith [ha.1])
lemma part_sp_fderiv {f:Particle} {u:ℝ} {y v:Vec}
    (hf:DiffAt ℝ f (u,y,v)) (e:Vec) :
    fderiv ℝ (fun z=>f (u,z,v)) y e=fderiv ℝ f (u,y,v) (0,e,0):=by
  have hm:HasFDerivAt (fun z:Vec=>(u,z,v))
      ((0:Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) y :=
    (fdConst u y).prodMk ((fdId (𝕜:=ℝ) y).prodMk (fdConst v y))
  have hh:= hf.hasFDerivAt.comp (f:=fun z:Vec=>(u,z,v)) y hm
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L e) hh.fderiv
lemma tr_ker_vel_contDiff (i:Fin 3) {z:Vec} (hz:z≠0) :
    CD ℝ 1 (fun v=>trConeCoeff i (z,v)):=by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  exact (trConeCoeff_contDiffAt i hz).comp v (contDiffAt_const.prodMk contDiffAt_id)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma norm_vel_intg_bound {P C:ℝ} {g:Vec→ ℝ}
    (hzero:∀ v,P<‖v‖→ g v=0) (hb:∀ v,‖v‖≤P→ |g v|≤C) :
    ‖∫ v,g v‖≤volume.real (closedBall (0:Vec) P)*C:=by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=closedBall (0:Vec) P)
    (f:=g) (fun v hv=>hzero v (by simpa only [mem_closedBall,dist_zero_right,not_le] using hv))]
  let:IsFiniteMeasure (volume.restrict (closedBall (0:Vec) P)):= ⟨by
    rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hh:= norm_integral_le_of_norm_le_const (μ:=volume.restrict (closedBall (0:Vec) P)) (f:=g) (C:=C) (by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
    simpa only [Real.norm_eq_abs] using hb v (by simpa only [mem_closedBall,dist_zero_right] using hv))
  simpa only [Measure.real,Measure.restrict_apply_univ,smulMul,mul_comm] using hh
lemma ret_packet_sp_fderiv {F:Vec×Phase→ ℝ} {x z v:Vec}
    (hF:DiffAt ℝ F (x,z,v)) (e:Vec) :
    fderiv ℝ (fun y=>F (y,z,v)) x e=fderiv ℝ F (x,z,v) (e,0,0):=by
  have hh:= hF.hasFDerivAt.comp x ((fdId (𝕜:=ℝ) x).prodMk (fdConst (z,v) x))
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L e) hh.fderiv
lemma ret_packet_der_zero {F:Vec×Phase→ ℝ} {P t:ℝ}
    (hF:∀ p:Vec×Phase,p.2.1≠0→ ‖p.2.1‖<t→ CDAt ℝ 1 F p)
    (hz:∀ x z v:Vec,z≠0→ ‖z‖<t→ P<‖v‖→ F (x,z,v)=0)
    (x z v e:Vec) (hz0:z≠0) (hzt:‖z‖<t) (hv:P<‖v‖) :
    fderiv ℝ F (x,z,v) (e,0,0)=0:=by
  rw [←ret_packet_sp_fderiv ((hF (x,z,v) hz0 hzt).differentiableAt (by simp)) e]
  have he:(fun y=>F (y,z,v))=fun _=>(0:ℝ):= funext (fun y=>hz y z v hz0 hzt hv)
  rw [he]
  simp
lemma hasDerivAt_ret_packet_line {F:Vec×Phase→ ℝ} {t P:ℝ}
    (hF:∀ p:Vec×Phase,p.2.1≠0→ ‖p.2.1‖<t→ CDAt ℝ 1 F p)
    (hz:∀ x z v:Vec,z≠0→ ‖z‖<t→ P<‖v‖→ F (x,z,v)=0)
    (x z e:Vec) (a:ℝ) (hz0:z≠0) (hzt:‖z‖<t) :
    HasDerivAt (fun q:ℝ=>∫ v,F (x+q•e,z,v))
      (∫ v,fderiv ℝ F (x+a•e,z,v) (e,0,0)) a:=by
  let G:ℝ×Vec→ ℝ:= fun p=>F (x+p.1•e,z,p.2)
  have hG:CD ℝ 1 G:=by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (hF (x+p.1•e,z,p.2) hz0 hzt).comp p
      ((contDiffAt_const.add (contDiffAt_fst.smul cdaConst)).prodMk
        (contDiffAt_const.prodMk contDiffAt_snd))
  have hzero (q:ℝ) (_:q∈(univ:Set ℝ)) (v:Vec) (hv:v∉closedBall (0:Vec) P):G (q,v)=0 :=
    hz _ z v hz0 hzt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hv)
  have hd:= (hasFDerivAt_intg_unif_supp isOpen_univ (isCompact_closedBall (0:Vec) P)
    (mem_univ a) hG.contDiffOn hzero).differentiableAt.hasDerivAt
  rw [show deriv (fun q=>∫ v,G (q,v)) a = fderiv ℝ (fun q=>∫ v,G (q,v)) a 1 from rfl,
    fderiv_intg_unif_supp_apply isOpen_univ (isCompact_closedBall (0:Vec) P)
      (mem_univ a) hG.contDiffOn hzero] at hd
  apply hd.congr_deriv
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have hm:= ((fdConst x (a,v)).add ((hasFDerivAt_fst (𝕜:=ℝ)).smul_const e)).prodMk
    ((fdConst z (a,v)).prodMk (hasFDerivAt_snd (𝕜:=ℝ)))
  have hh:= ((hF (x+a•e,z,v) hz0 hzt).differentiableAt (by simp)).hasFDerivAt.comp (a,v) hm
  change HasFDerivAt G _ (a,v) at hh
  simpa using congrArg (fun L:(ℝ×Vec) →L[ℝ] ℝ=>L (1,0)) hh.fderiv
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM.Magnetic
def trAngularCore (n u:Vec):Vec :=
  cross n (RVM.trAngularCore n u)
def sourceAngularCore (n u b:Vec):Vec :=
  cross n (RVM.sourceAngularCore n u b)
lemma physMagKer_eulerian_split {r:ℝ} {n u:Vec} (b:Vec)
    (hr:r≠0) (hd:1-dot n u≠0) :
    (1-dot n u)•cross n (physElecKer r n u b) =
      (r^2)⁻¹•trAngularCore n u+r⁻¹•sourceAngularCore n u b:=by
  have hh:= congrArg (cross n) (RVM.physElecKer_eulerian_split b hr hd)
  simpa only [cross_smul_right,cross_add_right,trAngularCore,sourceAngularCore] using hh
lemma contDiffAt_trAngularCore {U:Type*} [NormGroup U] [NSpace ℝ U]
    {n u:U→ Vec} {z:U} {k:ℕ∞ω}
    (hn:CDAt ℝ k n z) (hu:CDAt ℝ k u z)
    (hd:1-dot (n z) (u z)≠0) :
    CDAt ℝ k (fun w=>trAngularCore (n w) (u w)) z:=by
  exact contDiff_cross.contDiffAt.comp z (hn.prodMk (RVM.contDiffAt_trAngularCore hn hu hd))
def trConeCoeff (i:Fin 3) (p:Phase):ℝ :=
  ((coneRadius 0 p.1)^2)⁻¹*trAngularCore (coneDir 0 p.1) (velocity p.2) i
def coneLorentz (s:Solution) (t:ℝ) (x:Vec) (p:Phase):Vec :=
  s.E (t-coneRadius 0 p.1,x+p.1)+cross (velocity p.2) (s.B (t-coneRadius 0 p.1,x+p.1))
lemma trConeCoeff_contDiffAt (i:Fin 3) {p:Phase} (hp:p.1≠0) :
    CDAt ℝ 1 (trConeCoeff i) p:=by
  have hz:(0:Vec)≠p.1:= hp.symm
  have hr:= (contDiffAt_crad (k:=1) hz).comp p contDiffAt_fst
  have hn:= (contDiffAt_coneDir (k:=1) hz).comp p contDiffAt_fst
  have hu:CDAt ℝ 1 (fun z:Phase=>velocity z.2) p :=
    contDiff_vel.contDiffAt.comp p contDiffAt_snd
  have hA:= contDiffAt_trAngularCore hn hu (cone_denom_pos p.2 _ (coneDir_norm hz)).ne'
  have hi:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp p hA
  exact ((hr.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))).mul hi
local instance {α:Type*} [MeasureSpace α] {p:α→ Prop}:MeasureSpace (Subtype p):= Measure.Subtype.measureSpace
end RVM.Magnetic
end
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma contDiffAt_sourceAngularCore {U:Type*} [NormGroup U] [NSpace ℝ U]
    {n u b:U→ Vec} {z:U} {k:ℕ∞ω}
    (hn:CDAt ℝ k n z) (hu:CDAt ℝ k u z) (hb:CDAt ℝ k b z)
    (hd:1-dot (n z) (u z)≠0) :
    CDAt ℝ k (fun w=>sourceAngularCore (n w) (u w) (b w)) z:=by
  have hnb:= contDiff_dot_pair.contDiffAt.comp z (hn.prodMk hb)
  have hnu:= contDiff_dot_pair.contDiffAt.comp z (hn.prodMk hu)
  exact (((contDiffAt_const.sub hnu).pow 2).inv (pow_ne_zero 2 hd)).smul
    ((hnb.smul (hn.sub hu)).sub ((contDiffAt_const.sub hnu).smul hb))
def sourceAngularProfile (i:Fin 3) (p:(Vec×Vec×Vec)×Vec):ℝ :=
  sourceAngularCore p.1.1 (velocity p.2)
    (fderiv ℝ velocity p.2 (p.1.2.1+cross (velocity p.2) p.1.2.2)) i
lemma sourceAngularProfile_contDiffAt (i:Fin 3) {p:(Vec×Vec×Vec)×Vec}
    (hd:1-dot p.1.1 (velocity p.2)≠0) :
    CDAt ℝ 1 (sourceAngularProfile i) p:=by
  have hn:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>z.1.1) p:= contDiffAt_fst.fst
  have hu:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>velocity z.2) p :=
    contDiff_vel.contDiffAt.comp p contDiffAt_snd
  have hforce:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>
      z.1.2.1+cross (velocity z.2) z.1.2.2) p :=
    contDiffAt_fst.snd.fst.add
      (contDiff_cross.contDiffAt.comp p (hu.prodMk contDiffAt_fst.snd.snd))
  have hdv:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>fderiv ℝ velocity z.2) p :=
    ((contDiff_vel (k:=2)).fderiv_right (by norm_num)).contDiffAt.comp p contDiffAt_snd
  exact (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp p
    (contDiffAt_sourceAngularCore hn hu (hdv.clm_apply hforce) hd)
def sourceFixedCoeff (v E B:Vec) (i:Fin 3) (z:Vec):ℝ :=
  (coneRadius 0 z)⁻¹*sourceAngularProfile i ((coneDir 0 z,E,B),v)
def sourceConeCoeff (s:Solution) (t:ℝ) (x:Vec) (i:Fin 3) (p:Phase):ℝ :=
  sourceFixedCoeff p.2 (s.E (t-coneRadius 0 p.1,x+p.1))
    (s.B (t-coneRadius 0 p.1,x+p.1)) i p.1
lemma sourceConeCoeff_contDiffAt {s:Solution}
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    {t:ℝ} (x:Vec) (i:Fin 3) {p:Phase} (hp:p.1≠0) (ht:0<t-coneRadius 0 p.1) :
    CDAt ℝ 1 (sourceConeCoeff s t x i) p:=by
  have hr:= (contDiffAt_crad (k:=1) hp.symm).comp p contDiffAt_fst
  have hn:= (contDiffAt_coneDir (k:=1) hp.symm).comp p contDiffAt_fst
  have ha:CDAt ℝ 1 (fun z:Phase=>(t-coneRadius 0 z.1,x+z.1)) p :=
    (contDiffAt_const.sub hr).prodMk (contDiffAt_const.add contDiffAt_fst)
  have he:= (field_contDiffAt_pos hE ht (x+p.1)).comp p ha
  have hb:= (field_contDiffAt_pos hB ht (x+p.1)).comp p ha
  have hc:= (sourceAngularProfile_contDiffAt i (p:=((coneDir 0 p.1,
      s.E (t-coneRadius 0 p.1,x+p.1),s.B (t-coneRadius 0 p.1,x+p.1)),p.2))
    (cone_denom_pos p.2 _ (coneDir_norm hp.symm)).ne').comp p
      ((hn.prodMk (he.prodMk hb)).prodMk contDiffAt_snd)
  exact (hr.inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.symm))).mul hc
lemma ret_spacetime_lipschitz (t:ℝ) (x:Vec) :
    LipschitzWith 1 (fun z:Vec=>(t-coneRadius 0 z,x+z)):=by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simp only [NNReal.coe_one,one_mul,Prod.dist_eq,coneRadius,zero_sub,norm_neg]
  apply max_le
  · rw [Real.dist_eq,show (t-‖y‖)-(t-‖z‖)=‖z‖-‖y‖ by ring,abs_sub_comm,dist_eq_norm]
    exact abs_norm_sub_norm_le y z
  · rw [dist_add_left]
lemma norm_fderiv_ret_fields {s:Solution} {t:ℝ} (x:Vec) {z:Vec}
    (hz:z≠0) (ht:0<t-coneRadius 0 z)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace) :
    ‖fderiv ℝ (fun y:Vec=>(s.E (t-coneRadius 0 y,x+y),s.B (t-coneRadius 0 y,x+y))) z‖≤
      max ‖fderiv ℝ s.E (t-coneRadius 0 z,x+z)‖ ‖fderiv ℝ s.B (t-coneRadius 0 z,x+z)‖:=by
  let a:Vec→ (ℝ×Vec):= fun y=>(t-coneRadius 0 y,x+y)
  have ha:DiffAt ℝ a z :=
    ((daConst t).sub (diffAt_crad hz.symm)).prodMk
      ((daConst x).add daId)
  have he:= (field_contDiffAt_pos hE ht (x+z)).differentiableAt (by simp)
  have hb:= (field_contDiffAt_pos hB ht (x+z)).differentiableAt (by simp)
  have hh:= (he.hasFDerivAt.prodMk hb.hasFDerivAt).comp z ha.hasFDerivAt
  change HasFDerivAt (fun y:Vec=>(s.E (a y),s.B (a y))) _ z at hh
  rw [hh.fderiv]
  have hn:‖fderiv ℝ a z‖≤1:= norm_fderiv_le_of_lipschitz ℝ (ret_spacetime_lipschitz t x)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mulLeft hn (norm0 _)).trans_eq
  simp only [mul_one,ContinuousLinearMap.opNorm_prod,Prod.norm_mk]
lemma ret_packet_inner_integ {F:Vec×Phase→ ℝ} {t P:ℝ}
    (hc:∀ p:Vec×Phase,p.2.1≠0→ ‖p.2.1‖<t→ ContinuousAt F p)
    (hz:∀ x z v:Vec,z≠0→ ‖z‖<t→ P<‖v‖→ F (x,z,v)=0)
    (x z:Vec) (hz0:z≠0) (hzt:‖z‖<t):Integrable (fun v=>F (x,z,v)):=by
  have hcont:Cont (fun v=>F (x,z,v)):= continuous_iff_continuousAt.mpr (fun v=>
    (hc (x,z,v) hz0 hzt).comp (f:=fun w:Vec=>(x,z,w)) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0:Vec) P)
    (fun v hv=>hz x z v hz0 hzt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hv)))
end RVM
end
namespace RVM.Magnetic
lemma contDiffAt_sourceAngularCore {U:Type*} [NormGroup U] [NSpace ℝ U]
    {n u b:U→ Vec} {z:U} {k:ℕ∞ω}
    (hn:CDAt ℝ k n z) (hu:CDAt ℝ k u z) (hb:CDAt ℝ k b z)
    (hd:1-dot (n z) (u z)≠0) :
    CDAt ℝ k (fun w=>sourceAngularCore (n w) (u w) (b w)) z:=by
  exact contDiff_cross.contDiffAt.comp z (hn.prodMk (RVM.contDiffAt_sourceAngularCore hn hu hb hd))
def sourceAngularProfile (i:Fin 3) (p:(Vec×Vec×Vec)×Vec):ℝ :=
  sourceAngularCore p.1.1 (velocity p.2)
    (fderiv ℝ velocity p.2 (p.1.2.1+cross (velocity p.2) p.1.2.2)) i
lemma sourceAngularProfile_contDiffAt (i:Fin 3) {p:(Vec×Vec×Vec)×Vec}
    (hd:1-dot p.1.1 (velocity p.2)≠0) :
    CDAt ℝ 1 (sourceAngularProfile i) p:=by
  have hn:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>z.1.1) p:= contDiffAt_fst.fst
  have hu:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>velocity z.2) p :=
    contDiff_vel.contDiffAt.comp p contDiffAt_snd
  have hforce:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>
      z.1.2.1+cross (velocity z.2) z.1.2.2) p :=
    contDiffAt_fst.snd.fst.add
      (contDiff_cross.contDiffAt.comp p (hu.prodMk contDiffAt_fst.snd.snd))
  have hdv:CDAt ℝ 1 (fun z:(Vec×Vec×Vec)×Vec=>fderiv ℝ velocity z.2) p :=
    ((contDiff_vel (k:=2)).fderiv_right (by norm_num)).contDiffAt.comp p contDiffAt_snd
  exact (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp p
    (contDiffAt_sourceAngularCore hn hu (hdv.clm_apply hforce) hd)
def sourceFixedCoeff (v E B:Vec) (i:Fin 3) (z:Vec):ℝ :=
  (coneRadius 0 z)⁻¹*sourceAngularProfile i ((coneDir 0 z,E,B),v)
def sourceConeCoeff (s:Solution) (t:ℝ) (x:Vec) (i:Fin 3) (p:Phase):ℝ :=
  sourceFixedCoeff p.2 (s.E (t-coneRadius 0 p.1,x+p.1))
    (s.B (t-coneRadius 0 p.1,x+p.1)) i p.1
lemma sourceConeCoeff_contDiffAt {s:Solution}
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    {t:ℝ} (x:Vec) (i:Fin 3) {p:Phase} (hp:p.1≠0) (ht:0<t-coneRadius 0 p.1) :
    CDAt ℝ 1 (sourceConeCoeff s t x i) p:=by
  have hr:= (contDiffAt_crad (k:=1) hp.symm).comp p contDiffAt_fst
  have hn:= (contDiffAt_coneDir (k:=1) hp.symm).comp p contDiffAt_fst
  have ha:CDAt ℝ 1 (fun z:Phase=>(t-coneRadius 0 z.1,x+z.1)) p :=
    (contDiffAt_const.sub hr).prodMk (contDiffAt_const.add contDiffAt_fst)
  have he:= (field_contDiffAt_pos hE ht (x+p.1)).comp p ha
  have hb:= (field_contDiffAt_pos hB ht (x+p.1)).comp p ha
  have hc:= (sourceAngularProfile_contDiffAt i (p:=((coneDir 0 p.1,
      s.E (t-coneRadius 0 p.1,x+p.1),s.B (t-coneRadius 0 p.1,x+p.1)),p.2))
    (cone_denom_pos p.2 _ (coneDir_norm hp.symm)).ne').comp p
      ((hn.prodMk (he.prodMk hb)).prodMk contDiffAt_snd)
  exact (hr.inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.symm))).mul hc
end RVM.Magnetic
end
end OAI
end
section
namespace OAI
section
section
namespace RVM.Magnetic
lemma tr_ker_vel_contDiff (i:Fin 3) {z:Vec} (hz:z≠0) :
    CD ℝ 1 (fun v=>trConeCoeff i (z,v)):=by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  exact (trConeCoeff_contDiffAt i hz).comp v (contDiffAt_const.prodMk contDiffAt_id)
end RVM.Magnetic
namespace RVM
lemma radial_volterra_majorant_integ {t C:ℝ} {g:ℝ→ ℝ} (hg:Cont g) :
    IntegrableOn (fun z:Vec=>C*g (t-‖z‖)/‖z‖^2) (ball (0:Vec) t):=by
  obtain ⟨D,hD⟩:= (isCompact_closedBall (0:Vec) t).exists_bound_of_continuousOn
    (f:=fun z:Vec=>C*g (t-‖z‖)) (by fun_prop)
  apply intOn_ball_of_punctured_bound (α:=2) (C:=D) (by norm_num)
  · intro z hz
    have hn:‖z‖≠0:= norm_ne_zero_iff.mpr hz.2
    exact ((continuous_const.mul (hg.comp (continuous_const.sub continuous_norm))).continuousAt.div
      (continuous_norm.pow 2).continuousAt (pow_ne_zero 2 hn)).continuousWithinAt
  · intro z hz hzt
    rw [norm_div,norm_pow,norm_norm,Real.rpow_neg (norm0 z),Real.rpow_two]
    exact (div_le_div_of_nonneg_right (hD z (by
      simpa only [mem_closedBall,dist_zero_right] using hzt.le)) (sq_nonneg _)).trans_eq (by ring)
lemma ker_volterra_norm_subset {W:Type*} [NormGroup W] [NSpace ℝ W]
    [CompleteSpace W] {F:Vec→ W} {t C:ℝ} {S:Set Vec}
    (ht:0≤t) (hC:0≤C) (hS:MeasurableSet S) (hsub:S⊆ball (0:Vec) t)
    {g:ℝ→ ℝ} (hg:Cont g) (hg0:∀ u∈Icc (0:ℝ) t,0≤g u)
    (hb:∀ z∈S,z≠0→ ‖F z‖≤C*g (t-‖z‖)/‖z‖^2) :
    ‖∫ z in S,F z‖≤(4*Real.pi)*C*(∫ u in Icc (0:ℝ) t,g u):=by
  let G:Vec→ ℝ:= fun z=>C*g (t-‖z‖)/‖z‖^2
  have hG:IntegrableOn G (ball (0:Vec) t):= radial_volterra_majorant_integ hg
  have hgball (z:Vec) (hz:z∈ball (0:Vec) t):0≤g (t-‖z‖) :=
    hg0 _ ⟨by
      have hh:‖z‖<t:=by simpa only [mem_ball,dist_zero_right] using hz
      exact sub_nonneg.mpr hh.le,
      sub_le_self _ (norm0 z)⟩
  have hGb (z:Vec) (hz:z∈ball (0:Vec) t):0≤G z:=by
    have hh:= hgball z hz
    dsimp [G]; positivity
  have hh:= norm_integral_le_of_norm_le (hG.mono_set hsub) (f:=F) (by
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    exact hb z hz hz0)
  apply hh.trans
  apply (setIntegral_mono_set hG (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hGb z hz) (ae_of_all _ (fun z hz=>hsub hz))).trans
  apply (le_abs_self _).trans
  change ‖∫ z in ball (0:Vec) t,G z‖≤_
  apply ker_volterra_norm ht hC hG hg
  intro z hz hzt
  dsimp [G]
  have hgzt:= hg0 (t-‖z‖) ⟨sub_nonneg.mpr hzt,sub_le_self _ (norm0 z)⟩
  rw [abs_of_nonneg (by positivity)]
end RVM
end
end
end OAI
end
section
namespace OAI
section
namespace RVM
def VlasovBef (s:Solution) (H:ℝ):Prop:= ∀ t,0≤ t→ t < H →
  (∀ x v,
    derivWithin (fun t'=>s.f (t',x,v)) (Ici 0) t +
    (∑ i:Fin 3,velocity v i * spPartial (fun y=>s.f (t,y,v)) x i) +
    (∑ i:Fin 3,(s.E (t,x) + cross (velocity v) (s.B (t,x))) i *
      spPartial (fun v'=>s.f (t,x,v')) v i) = 0) ∧ True
def ClsVBef (d:Datum) (s:Solution) (H:ℝ):Prop :=
  CDOn ℝ 1 s.f partHalfSpace ∧
  CDOn ℝ 1 s.E fieldHalfSpace ∧ CDOn ℝ 1 s.B fieldHalfSpace ∧
  (∀ t,0≤ t→ ∀ z,0≤ s.f (t,z)) ∧
  True ∧ True ∧
  CptOnFinHors s ∧ VlasovBef s H ∧
  (∀ z,s.f (0,z) = d.f₀ z) ∧ True ∧ True
end RVM
namespace RVM
lemma part_spacetime_vlasov_bef_vb {s:Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (heq:VlasovBef s H)
    {t:ℝ} (ht:0 < t) (hth:t < H) (x v:Vec) :
    fderiv ℝ (partBySpacetime s.f) ((t,x),v)
      ((1,velocity v),s.E (t,x) + cross (velocity v) (s.B (t,x))) = 0:=by
  have hd:= part_diffAt_pos hf ht x v
  rw [fderiv_partBySpacetime hd,full_diral_der hd]
  have he:= (heq t (le_of_lt ht) hth).1 x v
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he
end RVM
namespace RVM
lemma coneLorentz_vlasov_bef_vb {s:Solution} {H t:ℝ}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (heq:VlasovBef s H)
    (htH:t≤H) (x:Vec) {z:Vec} (hz:z∈retSpaceDomain t 0) (v:Vec) :
    fderiv ℝ s.f (t-coneRadius 0 z,x+z,v) (1,velocity v,coneLorentz s t x (z,v))=0:=by
  have hr:0<coneRadius 0 z:= norm_pos_iff.mpr (sub_ne_zero.mpr hz.1)
  have hh:= part_spacetime_vlasov_bef_vb hf heq hz.2 (by linarith:t-coneRadius 0 z<H) (x+z) v
  rw [fderiv_partBySpacetime (part_diffAt_pos hf hz.2 (x+z) v)] at hh
  exact hh
end RVM
namespace RVM
lemma tr_on_char_bef_vb {s:Solution} {X V:ℝ→ Vec} {T U:ℝ}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (heq:VlasovBef s U)
    (hT:0≤T) (hTU:T≤U)
    (hXc:ContOn X (Icc 0 T)) (hVc:ContOn V (Icc 0 T))
    (hX:∀ t∈Ioo 0 T,HasDerivAt X (velocity (V t)) t)
    (hV:∀ t∈Ioo 0 T,HasDerivAt V (s.E (t,X t)+cross (velocity (V t)) (s.B (t,X t))) t) :
    s.f (T,X T,V T)=s.f (0,X 0,V 0):=by
  rcases hT.eq_or_lt with h|h
  · simp [←h]
  have hc:ContOn (fun t=>s.f (t,X t,V t)) (Icc 0 T) :=
    hf.continuousOn.comp (continuousOn_id.prodMk (hXc.prodMk hVc)) (fun t ht=>ht.1)
  have hd:∀ t∈Ioo 0 T,HasDerivAt (fun r=>s.f (r,X r,V r)) (0:ℝ) t:=by
    intro t ht
    have hder:= hasDerivAt_part_along_curve
      (part_diffAt_pos hf ht.1 (X t) (V t)) (hX t ht) (hV t ht)
    have hpde:= (heq t ht.1.le (ht.2.trans_le hTU)).1 (X t) (V t)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at hpde
    exact hpde ▸ hder
  obtain ⟨r,hr,he⟩:= exists_hasDerivAt_eq_slope (fun r=>s.f (r,X r,V r)) (fun _=>0) h hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt h)))
end RVM
namespace RVM
lemma part_lipschitz_volterra_bef_vb {d:Datum} {s:Solution} {T U A L:ℝ}
    {g:ℝ→ ℝ} (hs:ClsVBef d s U) (hT:0≤T) (hTU:T≤U)
    (hA:0≤A) (hL:0≤L)
    (h₀:∀ z w,|d.f₀ z-d.f₀ w|≤A*‖z-w‖)
    (hg:ContOn g (Icc (0:ℝ) T)) (hg0:∀ r∈Icc (0:ℝ) T,0≤g r)
    (hBb:∀ r∈Icc (0:ℝ) T,∀ x,‖s.B (r,x)‖≤L)
    (hEx:∀ r∈Icc (0:ℝ) T,∀ x y,‖s.E (r,y)-s.E (r,x)‖≤g r*‖y-x‖)
    (hBx:∀ r∈Icc (0:ℝ) T,∀ x y,‖s.B (r,y)-s.B (r,x)‖≤g r*‖y-x‖)
    (z w:Phase) :
    |s.f (T,z)-s.f (T,w)|≤(A*Real.exp (∫ r in 0..T,1+2*g r+L))*‖z-w‖:=by
  obtain ⟨X,V,hXT,hVT,hX,hV,_⟩:= exists_char_on_slab hT ⟨hT,le_rfl⟩ hs.2.1 hs.2.2.1 z.1 z.2
  obtain ⟨Y,W,hYT,hWT,hY,hW,_⟩:= exists_char_on_slab hT ⟨hT,le_rfl⟩ hs.2.1 hs.2.2.1 w.1 w.2
  have hXc:ContOn X (Icc 0 T):= fun r hr=>(hX r hr).continuousWithinAt
  have hVc:ContOn V (Icc 0 T):= fun r hr=>(hV r hr).continuousWithinAt
  have hYc:ContOn Y (Icc 0 T):= fun r hr=>(hY r hr).continuousWithinAt
  have hWc:ContOn W (Icc 0 T):= fun r hr=>(hW r hr).continuousWithinAt
  have hdX:= fun r hr=>(hX r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hdV:= fun r hr=>(hV r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hdY:= fun r hr=>(hY r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hdW:= fun r hr=>(hW r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hf:= tr_on_char_bef_vb hs.1 hs.2.2.2.2.2.2.2.1 hT hTU hXc hVc hdX hdV
  have hf':= tr_on_char_bef_vb hs.1 hs.2.2.2.2.2.2.2.1 hT hTU hYc hWc hdY hdW
  rw [hXT,hVT,hs.2.2.2.2.2.2.2.2.1] at hf
  rw [hYT,hWT,hs.2.2.2.2.2.2.2.2.1] at hf'
  have hsep:= char_separation_volterra hT hL hs.2.1 hs.2.2.1 (hXc.prodMk hVc) (hYc.prodMk hWc)
    (fun r hr=>(hdX r hr).prodMk (hdV r hr)) (fun r hr=>(hdY r hr).prodMk (hdW r hr)) hg hg0 hBb hEx hBx
  simp only [hXT,hVT,hYT,hWT,Prod.mk.eta] at hsep
  change |s.f (T,z.1,z.2)-s.f (T,w.1,w.2)|≤_
  rw [hf,hf']
  exact (h₀ (X 0,V 0) (Y 0,W 0)).trans ((mulLeft hsep hA).trans_eq (by ring))
end RVM
namespace RVM
lemma part_grad_volterra_bef_vb {d:Datum} {s:Solution} {T U A L:ℝ}
    {g:ℝ→ ℝ} (hs:ClsVBef d s U) (hT:0≤T) (hTU:T≤U)
    (hA:0≤A) (hL:0≤L)
    (h₀:∀ z w,|d.f₀ z-d.f₀ w|≤A*‖z-w‖)
    (hg:ContOn g (Icc (0:ℝ) T)) (hg0:∀ r∈Icc (0:ℝ) T,0≤g r)
    (hBb:∀ r∈Icc (0:ℝ) T,∀ x,‖s.B (r,x)‖≤L)
    (hEx:∀ r∈Icc (0:ℝ) T,∀ x y,‖s.E (r,y)-s.E (r,x)‖≤g r*‖y-x‖)
    (hBx:∀ r∈Icc (0:ℝ) T,∀ x y,‖s.B (r,y)-s.B (r,x)‖≤g r*‖y-x‖) :
    ∀ t∈Icc (0:ℝ) T,∀ y v,
      ‖fderiv ℝ (fun z=>s.f (t,z,v)) y‖≤A*Real.exp (∫ r in 0..T,1+2*g r+L):=by
  intro t ht y v
  have hsub:Icc (0:ℝ) t ⊆ Icc (0:ℝ) T:= fun r hr=>⟨hr.1,hr.2.trans ht.2⟩
  have hβ:ContOn (fun r=>1+2*g r+L) (Icc (0:ℝ) T):=by fun_prop
  have hI:(∫ r in 0..t,1+2*g r+L)≤∫ r in 0..T,1+2*g r+L:=by
    apply intervalIntegral.integral_mono_interval (μ:=volume) le_rfl ht.1 ht.2 _ (hβ.intervalIntegrable_of_Icc hT)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change 0≤1+2*g r+L
    linarith [hg0 r ⟨hr.1.le,hr.2⟩]
  let N:= A*Real.exp (∫ r in 0..T,1+2*g r+L)
  have hN:0≤N:= mul0 hA (Real.exp_pos _).le
  have hLip:LipschitzWith ⟨N,hN⟩ (fun z=>s.f (t,z,v)):=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hh:= part_lipschitz_volterra_bef_vb hs ht.1 (ht.2.trans hTU) hA hL h₀
      (hg.mono hsub) (fun r hr=>hg0 r (hsub hr))
      (fun r hr=>hBb r (hsub hr)) (fun r hr=>hEx r (hsub hr)) (fun r hr=>hBx r (hsub hr)) (a,v) (b,v)
    have hnorm:‖(a,v)-(b,v)‖=‖a-b‖:=by simp [Prod.norm_def]
    rw [hnorm] at hh
    change ‖s.f (t,a,v)-s.f (t,b,v)‖≤N*‖a-b‖
    exact hh.trans (mulRight
      (mulLeft (Real.exp_le_exp.mpr hI) hA) (norm0 _))
  exact norm_fderiv_le_of_lipschitz ℝ hLip
universe u
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma retElecDens_split {s:Solution} {t:ℝ} (x z:Vec) (i:Fin 3)
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    (hz:z≠0) (ht:0≤t-coneRadius 0 z) :
    retElecDens s t x (x+z) i =
      (∫ v,trConeCoeff i (z,v)*s.f (t-coneRadius 0 z,x+z,v))+
      (∫ v,sourceConeCoeff s t x i (z,v)*s.f (t-coneRadius 0 z,x+z,v)):=by
  have hxy:x≠x+z:=by intro he; exact hz (add_left_cancel (show x+z=x+0 by simpa using he.symm))
  have hr:coneRadius x (x+z)=coneRadius 0 z:=by simp [coneRadius]
  have hn:coneDir x (x+z)=coneDir 0 z:=by simp [coneDir,coneRadius]
  obtain ⟨hreg,hcomp⟩:= (show RegPart s.f from ⟨hf,hc⟩).slice ht (x+z)
  have htc:Cont (fun v=>trConeCoeff i (z,v)):= (tr_ker_vel_contDiff i hz).continuous
  have hsc:Cont (fun v=>sourceConeCoeff s t x i (z,v)):=by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (contDiffAt_const.mul ((sourceAngularProfile_contDiffAt i
      (p:=((coneDir 0 z,s.E (t-coneRadius 0 z,x+z),s.B (t-coneRadius 0 z,x+z)),v))
      (cone_denom_pos v _ (coneDir_norm hz.symm)).ne').comp v
        (contDiffAt_const.prodMk contDiffAt_id))).continuousAt
  have hti:= (htc.mul hreg.continuous).integrable_of_hasCompactSupport (μ:=volume) hcomp.mul_left
  have hsi:= (hsc.mul hreg.continuous).integrable_of_hasCompactSupport (μ:=volume) hcomp.mul_left
  change Integrable (fun v=>trConeCoeff i (z,v)*s.f (t-coneRadius 0 z,x+z,v)) at hti
  change Integrable (fun v=>sourceConeCoeff s t x i (z,v)*s.f (t-coneRadius 0 z,x+z,v)) at hsi
  have hi:= integ_retElecDens_integrand hf hc hxy (by simpa only [hr] using ht)
  have hp:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hi
  simp only [PiLp.proj_apply] at hp
  rw [retElecDens,←hp,←integral_add hti hsi]
  apply integral_congr_ae
  exact ae_of_all _ (fun v=>by
    have hh:= congrArg (fun a:Vec=>a i) (physElecKer_eulerian_split
      (fderiv ℝ velocity v (s.E (t-coneRadius 0 z,x+z)+cross (velocity v) (s.B (t-coneRadius 0 z,x+z))))
      (show coneRadius 0 z≠0 by simpa [coneRadius] using hz) (cone_denom_pos v _ (coneDir_norm hz.symm)).ne')
    simp only [PiLp.smul_apply,smulMul,PiLp.add_apply] at hh
    simp only [PiLp.smul_apply,smulMul,hr,hn,
      trConeCoeff,sourceConeCoeff,sourceFixedCoeff,sourceAngularProfile]
    linear_combination s.f (t-coneRadius 0 z,x+z,v)*hh)
namespace Magnetic
lemma retMagDens_split {s:Solution} {t:ℝ} (x z:Vec) (i:Fin 3)
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    (hz:z≠0) (ht:0≤t-coneRadius 0 z) :
    retMagDens s t x (x+z) i =
      (∫ v,trConeCoeff i (z,v)*s.f (t-coneRadius 0 z,x+z,v))+
      (∫ v,sourceConeCoeff s t x i (z,v)*s.f (t-coneRadius 0 z,x+z,v)):=by
  have hxy:x≠x+z:=by intro he; exact hz (add_left_cancel (show x+z=x+0 by simpa using he.symm))
  have hr:coneRadius x (x+z)=coneRadius 0 z:=by simp [coneRadius]
  have hn:coneDir x (x+z)=coneDir 0 z:=by simp [coneDir,coneRadius]
  obtain ⟨hreg,hcomp⟩:= (show RegPart s.f from ⟨hf,hc⟩).slice ht (x+z)
  have htc:Cont (fun v=>trConeCoeff i (z,v)):= (tr_ker_vel_contDiff i hz).continuous
  have hsc:Cont (fun v=>sourceConeCoeff s t x i (z,v)):=by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (contDiffAt_const.mul ((sourceAngularProfile_contDiffAt i
      (p:=((coneDir 0 z,s.E (t-coneRadius 0 z,x+z),s.B (t-coneRadius 0 z,x+z)),v))
      (cone_denom_pos v _ (coneDir_norm hz.symm)).ne').comp v
        (contDiffAt_const.prodMk contDiffAt_id))).continuousAt
  have hti:= (htc.mul hreg.continuous).integrable_of_hasCompactSupport (μ:=volume) hcomp.mul_left
  have hsi:= (hsc.mul hreg.continuous).integrable_of_hasCompactSupport (μ:=volume) hcomp.mul_left
  change Integrable (fun v=>trConeCoeff i (z,v)*s.f (t-coneRadius 0 z,x+z,v)) at hti
  change Integrable (fun v=>sourceConeCoeff s t x i (z,v)*s.f (t-coneRadius 0 z,x+z,v)) at hsi
  rw [retMagDens_comp hf hc hxy (by simpa only [hr] using ht) i,←integral_add hti hsi]
  apply integral_congr_ae
  exact ae_of_all _ (fun v=>by
    have hh:= congrArg (fun a:Vec=>a i) (physMagKer_eulerian_split
      (fderiv ℝ velocity v (s.E (t-coneRadius 0 z,x+z)+cross (velocity v) (s.B (t-coneRadius 0 z,x+z))))
      (show coneRadius 0 z≠0 by simpa [coneRadius] using hz) (cone_denom_pos v _ (coneDir_norm hz.symm)).ne')
    simp only [PiLp.smul_apply,smulMul,PiLp.add_apply] at hh
    simp only [hr,hn,
      trConeCoeff,sourceConeCoeff,sourceFixedCoeff,sourceAngularProfile]
    linear_combination s.f (t-coneRadius 0 z,x+z,v)*hh)
end Magnetic
lemma hasDerivAt_vec_comp_line {g:Vec→ Vec} {x e:Vec} (i:Fin 3)
    (hg:DiffAt ℝ g x) :
    HasDerivAt (fun q:ℝ=>g (x+q•e) i) ((fderiv ℝ g x e) i) 0:=by
  have hl:HasDerivAt (fun q:ℝ=>x+q•e) e 0:=by
    convert ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x using 1 <;> first | rfl | simp
  have hg':HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ)•e):=by simpa only [zero_smul,add_zero] using hg.hasFDerivAt
  have hh:= hg'.comp_hasDerivAt (0:ℝ) hl
  have hp:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp_hasDerivAt (0:ℝ) hh
  simpa only [Function.comp_def,PiLp.proj_apply] using hp
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma curl_norm_le_grad {F:Vec→ Vec} (hF:Differentiable ℝ F) (x:Vec) :
    ‖curl F x‖≤6*‖fderiv ℝ F x‖:=by
  have hb:∀ i:Fin 3,|curl F x i|≤2*‖fderiv ℝ F x‖:=by
    intro i
    have he:curl F x i=spPartial (fun y=>F y (curlB i)) x (curlA i)-
        spPartial (fun y=>F y (curlA i)) x (curlB i):=by
      fin_cases i <;> simp [curl,curlA,curlB]
    have hb (j k:Fin 3):|spPartial (fun y=>F y k) x j|≤‖fderiv ℝ F x‖:=by
      rw [spPartial,coordinate_fderiv_apply hF]
      simpa only [show ‖basis j‖=1 by simp [basis,PiLp.norm_single],mul_one] using
        (norm_coordinate_le _ k).trans ((fderiv ℝ F x).le_opNorm (basis j))
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by ring))
  exact (norm_le_three_of_coordinate_bound (by positivity) hb).trans_eq (by ring)
lemma full_field_der_bound {F:Field} {t:ℝ} {x:Vec}
    (hF:DiffAt ℝ F (t,x)) :
    ‖fderiv ℝ F (t,x)‖≤‖deriv (fun r=>F (r,x)) t‖+‖fderiv ℝ (fun y=>F (t,y)) x‖:=by
  let L:= fderiv ℝ F (t,x)
  have ht:= hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (dConst t x))
  have hx:= hF.hasFDerivAt.comp x ((fdConst (c:=t) x).prodMk (fdId x))
  have hd (v:Vec):fderiv ℝ (fun y=>F (t,y)) x v=L (0,v):=by
    exact congrArg (fun K:Vec →L[ℝ] Vec=>K v) hx.fderiv
  have he:deriv (fun r=>F (r,x)) t=L (1,0):= ht.deriv
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm0 _) (norm0 _))
  intro p
  have hp:p=p.1•(1,0)+(0,p.2):=by ext <;> simp
  have hr:L p=p.1•deriv (fun r=>F (r,x)) t+fderiv ℝ (fun y=>F (t,y)) x p.2:=by
    rw [he,hd,hp,map_add,map_smul]
    simp
  change ‖L p‖≤_
  rw [hr]
  apply (norm_add_le _ _).trans
  rw [normSmul]
  have h₁:‖p.1‖≤‖p‖:= norm_fst_le p
  have h₂:‖p.2‖≤‖p‖:= norm_snd_le p
  have ha:= (fderiv ℝ (fun y=>F (t,y)) x).le_opNorm p.2
  nlinarith [mulRight h₁ (norm0 (deriv (fun r=>F (r,x)) t)),
    mulLeft h₂ (norm0 (fderiv ℝ (fun y=>F (t,y)) x))]
lemma curr_norm_bound_of_momum {f:Phase→ ℝ} {P A:ℝ}
    (hA:0≤A) (hfA:∀ y v,|f (y,v)|≤A) (hP:∀ y v,P<‖v‖→ f (y,v)=0) (x:Vec) :
    ‖current f x‖≤A*(volume (closedBall (0:Vec) P)).toReal:=by
  rw [current,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=closedBall (0:Vec) P)]
  · exact (norm_setIntegral_le_of_norm_le_const (C:=A) ((isCompact_closedBall (0:Vec) P).measure_lt_top) (by
      intro v _
      rw [normSmul,Real.norm_eq_abs]
      simpa only [mul_one] using
        mul_le_mul (hfA x v) (norm_vel_lt_one v).le (norm0 _) hA)).trans_eq (by rfl)
  · intro v hv
    have hh:P<‖v‖:=by simpa only [mem_closedBall,dist_zero_right,not_le] using hv
    rw [hP x v hh,zero_smul]
lemma sp_field_lipschitz_of_grad {F:Vec→ Vec} {L:ℝ}
    (hF:Differentiable ℝ F) (hL:∀ x,‖fderiv ℝ F x‖≤L) (x y:Vec) :
    ‖F x-F y‖≤L*‖x-y‖:=by
  exact (convex_univ:Convex ℝ (univ:Set Vec)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>hF z) (fun z _=>hL z) (mem_univ y) (mem_univ x)
lemma norm_clm_le_nine_comps (L:Vec →L[ℝ] Vec) {C:ℝ} (hC:0≤C)
    (hb:∀ i j:Fin 3,|L (basis j) i|≤C):‖L‖≤9*C:=by
  have hb' (j:Fin 3):‖L (basis j)‖≤3*C:= norm_le_three_of_coordinate_bound hC (fun i=>hb i j)
  apply L.opNorm_le_bound (by positivity)
  intro v
  have he:L v=∑ j:Fin 3,v j•L (basis j):=by
    conv_lhs=>rw [←sum_basis v]
    simp only [map_sum,map_smul]
  rw [he]
  calc
    _≤ ∑ j:Fin 3,‖v j•L (basis j)‖:= norm_sum_le _ _
    _≤ ∑ _j:Fin 3,‖v‖*(3*C):=by
      apply Finset.sum_le_sum
      intro j _
      rw [normSmul,Real.norm_eq_abs]
      exact mul_le_mul (norm_coordinate_le v j) (hb' j) (norm0 _) (norm0 v)
    _ = 9*C*‖v‖:=by simp; ring
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma log_one_add_mul_exp_le {C A I:ℝ} (hC:0≤C) (hA:0≤A) (hI:0≤I) :
    Real.log (1+C*(A*Real.exp I))≤Real.log (1+C*A)+I:=by
  have hCA:0≤C*A:= mul0 hC hA
  have hpos:0<1+C*A:=by linarith
  have he:1≤Real.exp I:= Real.one_le_exp hI
  have hh:1+C*(A*Real.exp I)≤(1+C*A)*Real.exp I:=by nlinarith
  apply (Real.log_le_log (by positivity) hh).trans_eq
  rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _),Real.log_exp]
lemma comp_le_double_sum {F:Fin 3→ Fin 3→ ℝ} (hF:∀ i j,0≤F i j) (i j:Fin 3) :
    F i j≤∑ i:Fin 3,∑ j:Fin 3,F i j:=by
  exact (Finset.single_le_sum (fun k _=>hF i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>hF k l)) (Finset.mem_univ i))
end RVM
end
end
end OAI
end
section
/- Credit: @my-other-github-account. Adapted from the OpenAI annulus polar integral (Apache-2.0). -/
section
namespace OAI.RVM
lemma shell_log_bound {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {a b C:ℝ} (ha:0<a) (hab:a≤b) (hC:0≤C)
    (hF:∀ z∈ball (0:Vec) b \ ball 0 a,‖F z‖≤C/‖z‖^3) :
    ‖∫ z in ball (0:Vec) b \ ball 0 a,F z‖≤4*Real.pi*(C*Real.log (b/a)):=by
  have hb:= ha.trans_le hab
  have hratio:1≤ b/a:= (one_le_div ha).mpr hab
  by_cases hi:IntegrableOn F (ball (0:Vec) b \ ball 0 a)
  · rw [intg_annulus_polar ha hi]
    have hn (n:Sphere):‖∫ r in Ico a b,r^2•F (r•n.1)‖≤ C*Real.log (b/a):=by
      have hg:IntegrableOn (fun r:ℝ=>C/r) (Ico a b):=by
        apply IntegrableOn.mono_set _ Ico_subset_Icc_self
        apply ContinuousOn.integrableOn_compact isCompact_Icc
        exact continuousOn_const.div continuousOn_id fun r hr=>(ha.trans_le hr.1).ne'
      apply (norm_integral_le_of_norm_le hg ?_).trans_eq
      · rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha hb]; rfl
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
        have hr0:= ha.trans_le hr.1
        have he:‖r•n.1‖=r:=by simp [normSmul,Real.norm_of_nonneg hr0.le]
        have h:= hF (r•n.1) (by simpa [mem_ball,he,not_lt] using And.intro hr.2 hr.1)
        rw [he] at h
        rw [normSmul,Real.norm_of_nonneg (sq_nonneg r)]
        exact (mulLeft h (sq_nonneg r)).trans_eq (by field_simp)
    simpa only [sph_area,smulMul,mul_assoc,mul_comm,mul_left_comm] using norm_integral_le_of_norm_le_const (μ:=surfμ) (ae_of_all _ hn)
  · rw [integral_undef hi,norm_zero]; positivity [Real.log_nonneg hratio]
end OAI.RVM
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM
namespace SharedCone
abbrev shell (a b:ℝ):= ball (0:Vec) b \ ball 0 a
lemma mixed_shell {F:Vec→ ℝ} {a b t A K:ℝ} {g:ℝ→ ℝ}
    (ha:0<a) (hab:a≤b) (hbt:b≤t) (hA:0≤A) (hK:0≤K)
    (hg:Cont g) (hg0:∀ u∈Icc (0:ℝ) t,0≤g u)
    (hf:∀ z∈shell a b,|F z|≤ A/‖z‖^3 + K*g (t-‖z‖)/‖z‖^2) :
    |∫ z in shell a b,F z|≤ 4*Real.pi*(A*Real.log (b/a)) + 4*Real.pi*K*∫ u in Icc (0:ℝ) t,g u:=by
  let J:= fun z:Vec=>A/‖z‖^3
  let W:= fun z:Vec=>K*g (t-‖z‖)/‖z‖^2
  have hs:shell a b ⊆ ball (0:Vec) t:= fun z hz=>ball_subset_ball hbt hz.1
  have hJ:IntegrableOn J (shell a b):=by
    apply IntegrableOn.mono_set (t:= closedBall (0:Vec) b \ ball 0 a) _ (fun z hz=>⟨ball_subset_closedBall hz.1,hz.2⟩)
    apply ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)
    apply continuousOn_const.div (continuous_norm.pow 3).continuousOn
    intro z hz
    exact pow_ne_zero _ (ha.trans_le (not_lt.mp (by simpa only [mem_ball,dist_zero_right] using hz.2))).ne'
  have hW:= (radial_volterra_majorant_integ (C:=K) hg (t:=t)).mono_set hs
  have h:= norm_integral_le_of_norm_le (hJ.add hW) (f:=F) (by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball:MeasurableSet (shell a b))] with z hz
    exact hf z hz)
  simp only [Pi.add_apply] at h
  rw [integral_add hJ hW] at h
  have j:= shell_log_bound (F:=J) ha hab hA (fun z _=>by dsimp [J]; rw [abs_of_nonneg (by positivity)])
  have w:= ker_volterra_norm_subset (F:=W) (ha.le.trans (hab.trans hbt)) hK
    (measurableSet_ball.diff measurableSet_ball) hs hg hg0 (by
      intro z hz _
      have hb':‖z‖<t:=by simpa only [mem_ball,dist_zero_right] using hs hz
      have hn:= hg0 (t-‖z‖) ⟨sub_nonneg.mpr hb'.le,sub_le_self _ (norm0 z)⟩
      dsimp [W]; rw [abs_of_nonneg (by positivity)])
  exact h.trans (add_le_add ((le_abs_self _).trans j) ((le_abs_self _).trans w))
variable {s:Solution} {t:ℝ} {x e:Vec} {k:Phase→ ℝ} {K:Phase→ Vec}
abbrev dens (s:Solution) (t:ℝ) (x e:Vec) (k:Phase→ ℝ) (z:Vec) :=
  ∫ v,k (z,v)*fderiv ℝ s.f (t-coneRadius 0 z,x+z,v) (0,e,0)
abbrev face (s:Solution) (t:ℝ) (x e:Vec) (k:Phase→ ℝ) (r:ℝ) :=
  ∫ n:Sphere,r^2*dot n.1 (∫ v,(s.f (t-r,x+r•n.1,v)*k (r•n.1,v))•coneSpLift 0 (r•n.1) v e) ∂surfμ
abbrev bulk (s:Solution) (t:ℝ) (x e:Vec) (k:Phase→ ℝ) (K:Phase→ Vec) (z:Vec) :=
  ∫ v,s.f (t-coneRadius 0 z,x+z,v)*(divergence (fun y=>k (y,v)•coneSpLift 0 y v e) z+
      divergence (fun w=>k (z,w)•(coneSpCoeff 0 z w e•K (z,w))) v)
lemma ker_shell {a b A B D:ℝ} {g:ℝ→ ℝ}
    (ha:0<a) (hab:a≤b) (hbt:b<t) (hA:0≤A) (hD:0≤D)
    (hg:Cont g) (hg0:∀ u∈Icc (0:ℝ) t,0≤g u)
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    (hk:CDOn ℝ 1 k (retSpaceDomain t 0 ×ˢ univ))
    (hK:CDOn ℝ 1 K (retSpaceDomain t 0 ×ˢ univ))
    (heq:∀ z∈retSpaceDomain t 0,∀ v,
      fderiv ℝ s.f (t-coneRadius 0 z,x+z,v) (1,velocity v,K (z,v))=0)
    (hface:∀ r∈Icc a b,|face s t x e k r|≤B)
    (hbulk:∀ z∈shell a b,|bulk s t x e k K z|≤ A/‖z‖^3 + D*g (t-‖z‖)/‖z‖^2) :
    |∫ z in shell a b,dens s t x e k z|≤ 2*B+4*Real.pi*(A*Real.log (b/a))+4*Real.pi*D*∫ u in Icc (0:ℝ) t,g u:=by
  have id:= ret_sp_annulus (e:=e) hf hc ha hab hbt hk hK heq
  change (∫ z in shell a b,dens s t x e k z) = face s t x e k b - face s t x e k a - ∫ z in shell a b,bulk s t x e k K z at id
  rw [id]
  have h:= mixed_shell ha hab hbt.le hA hD hg hg0 hbulk
  calc
    _≤ (|face s t x e k b| + |face s t x e k a|) + |∫ z in shell a b,bulk s t x e k K z| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _≤ _:=by linarith [hface a ⟨le_rfl,hab⟩,hface b ⟨hab,le_rfl⟩]

lemma whole {F:Vec→ ℝ} {t H N C B A W:ℝ} (ht:0<t) (htH:t≤H)
    (hN:0≤N) (hC:0≤C) (hB:0≤B) (hA:0≤A) (hW:0≤W)
    (hi:IntegrableOn F (ball 0 t))
    (near:∀ z∈ball (0:Vec) t,z≠0→ |F z|≤C*N/‖z‖^2)
    (far:∀ a b,0<a→ a≤b→ b<t→ |∫ z in shell a b,F z|≤B+A*Real.log (b/a)+W) :
    |∫ z in ball (0:Vec) t,F z|≤4*Real.pi*C+B+A*(Real.log (max 1 H)+Real.log (1+N))+W:=by
  let d:= (1+N)⁻¹
  have hp:0<1+N:=by linarith
  have hd:0<d:= inv_pos.mpr hp
  have hNd:N*d≤1:=by change N*(1+N)⁻¹≤1; rw [←div_eq_mul_inv]; exact (div_le_one hp).mpr (by linarith)
  have hL:= add_nonneg (Real.log_nonneg (le_max_left 1 H)) (Real.log_nonneg (by linarith:1≤1+N))
  apply norm_intg_ball_of_annulus_bound ht hi
  intro a b ha hab hbt
  have inner (r:ℝ) (hr:a≤r) (hrb:r≤b) (hrd:r≤d):|∫ z in shell a r,F z|≤4*Real.pi*C:=by
    have h:= norm_intg_annulus_inverse_sq_le (F:=F) ha hr (mul0 hC hN) (by
      intro z hz
      exact near z (ball_subset_ball (hrb.trans hbt.le) hz.1) (by rintro rfl; exact hz.2 (mem_ball_self ha)))
    calc
      _≤ _:= h
      _ = (4*Real.pi*C)*(N*r):=by ring
      _≤ (4*Real.pi*C)*1:= mulLeft ((mulLeft hrd hN).trans hNd) (by positivity)
      _ = _:= mul_one _
  have outer (r:ℝ) (hdr:d≤r) (hrb:r≤b):|∫ z in shell r b,F z|≤B+A*(Real.log (max 1 H)+Real.log (1+N))+W:=by
    have hr:= hd.trans_le hdr
    have hl:Real.log (b/r)≤Real.log (max 1 H)+Real.log (1+N):=by
      rw [Real.log_div (hr.trans_le hrb).ne' hr.ne']
      have hh:= Real.log_le_log hd hdr
      rw [show Real.log d = -Real.log (1+N) from Real.log_inv _] at hh
      linarith [Real.log_le_log (hr.trans_le hrb) (hbt.le.trans (htH.trans (le_max_right 1 H)))]
    linarith [far r b hr hrb hbt,mulLeft hl hA]
  change |∫ z in shell a b,F z|≤ _
  by_cases hb:b≤d
  · linarith [inner b hab le_rfl hb,mul0 hA hL]
  by_cases ha':d≤a
  · linarith [outer a ha' hab,(show 0≤4*Real.pi*C by positivity)]
  have h1:= (le_of_not_ge ha':a≤d)
  have h2:= (le_of_not_ge hb:d≤b)
  have split:(∫ z in shell a b,F z)=(∫ z in shell a d,F z)+(∫ z in shell d b,F z):=by
    simp only [shell]
    rw [setIntegral_sdiff measurableSet_ball (hi.mono_set (ball_subset_ball hbt.le)) (ball_subset_ball hab),
        setIntegral_sdiff measurableSet_ball (hi.mono_set (ball_subset_ball (h2.trans hbt.le))) (ball_subset_ball h1),
        setIntegral_sdiff measurableSet_ball (hi.mono_set (ball_subset_ball hbt.le)) (ball_subset_ball h2)]; ring
  rw [split]
  linarith [abs_add_le (∫ z in shell a d,F z) (∫ z in shell d b,F z),inner d h1 h2 le_rfl,outer d le_rfl h2]
end SharedCone
end OAI.RVM
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
lemma packet_integ_sq {F:Vec×Phase→ ℝ} {t P C:ℝ} (x:Vec)
    (hc:∀ p:Vec×Phase,p.2.1≠0→ ‖p.2.1‖<t→ ContinuousAt F p)
    (hz:∀ x z v:Vec,z≠0→ ‖z‖<t→ P<‖v‖→ F (x,z,v)=0)
    (hb:∀ x z v:Vec,z≠0→ ‖z‖<t→ ‖v‖≤P→ |F (x,z,v)|≤C/‖z‖^2) :
    IntegrableOn (fun z=>∫ v,F (x,z,v)) (ball (0:Vec) t):=by
  let A:= ball (0:Vec) t \ ({0}:Set Vec)
  have hC:ContOn (fun p:Phase=>F (x,p)) (A ×ˢ univ):=by
    intro p hp
    exact ((hc (x,p) hp.1.2 (by simpa only [mem_ball,dist_zero_right] using hp.1.1)).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hzero (z:Vec) (hza:z∈A) (v:Vec) (hv:v∉closedBall (0:Vec) P):F (x,z,v)=0 :=
    hz x z v hza.2 (by simpa only [mem_ball,dist_zero_right] using hza.1)
      (by simpa only [mem_closedBall,dist_zero_right,not_le] using hv)
  apply intOn_ball_of_punctured_bound (α:=2) (C:=volume.real (closedBall (0:Vec) P)*C)
    (by norm_num) (contOn_intg_unif_supp (isCompact_closedBall _ _) hC hzero)
  intro z hz0 hzt
  have hzn:= norm_pos_iff.mp hz0
  have hh:= norm_vel_intg_bound (hz x z · hzn hzt) (hb x z · hzn hzt)
  simpa only [Real.rpow_neg (norm0 z),Real.rpow_two,div_eq_mul_inv,mul_assoc] using hh
lemma packet_deriv_sq {F:Vec×Phase→ ℝ} {t P C D:ℝ}
    (hF:∀ p:Vec×Phase,p.2.1≠0→ ‖p.2.1‖<t→ CDAt ℝ 1 F p)
    (hz:∀ x z v:Vec,z≠0→ ‖z‖<t→ P<‖v‖→ F (x,z,v)=0)
    (hb:∀ x z v:Vec,z≠0→ ‖z‖<t→ ‖v‖≤P→ |F (x,z,v)|≤C/‖z‖^2)
    (x e:Vec) (a:ℝ)
    (hD:∀ x z v:Vec,z≠0→ ‖z‖<t→ ‖v‖≤P→ |fderiv ℝ F (x,z,v) (e,0,0)|≤D/‖z‖^2) :
    HasDerivAt (fun q:ℝ=>∫ z in ball (0:Vec) t,∫ v,F (x+q•e,z,v))
      (∫ z in ball (0:Vec) t,∫ v,fderiv ℝ F (x+a•e,z,v) (e,0,0)) a:=by
  let V:= volume.real (closedBall (0:Vec) P)
  have hfc:= fun p hp ht=>(hF p hp ht).continuousAt
  have hdc:∀ p:Vec×Phase,p.2.1≠0→ ‖p.2.1‖<t →
      ContinuousAt (fun p=>fderiv ℝ F p (e,0,0)) p:=by
    intro p hp ht
    exact ((hF p hp ht).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hdz:= fun x z v hz0 hzt hv=>ret_packet_der_zero hF hz x z v e hz0 hzt hv
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=univ)
    (bound:=fun z:Vec=>V*D*‖z‖^(-(2:ℝ))) (by simp)
    (Eventually.of_forall (fun q=>(packet_integ_sq (x+q•e) hfc hz hb).aestronglyMeasurable))
    (packet_integ_sq (x+a•e) hfc hz hb)
    (packet_integ_sq (x+a•e) hdc hdz hD).aestronglyMeasurable
    ?_ ((intOn_norm_rpow_neg (R:=t) (show (2:ℝ)<3 by norm_num)).const_mul (V*D)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hzball hz0
    intro q _
    have hzt:‖z‖<t:=by simpa only [mem_ball,dist_zero_right] using hzball
    have hh:= norm_vel_intg_bound (hdz (x+q•e) z · hz0 hzt) (hD (x+q•e) z · hz0 hzt)
    simpa only [V,Real.rpow_neg (norm0 z),Real.rpow_two,div_eq_mul_inv,mul_assoc] using hh
  · filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hzball hz0
    intro q _
    exact hasDerivAt_ret_packet_line hF hz x z e q hz0 (by simpa only [mem_ball,dist_zero_right] using hzball)
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
abbrev recPoint (t:ℝ) (x z v:Vec):= (t-coneRadius 0 z,x+z,v)
abbrev funK:= Vec×Phase→ ℝ
abbrev val (s:Solution) (t:ℝ) (k:funK) (p:Vec×Phase):= k p*s.f (recPoint t p.1 p.2.1 p.2.2)
abbrev recv (s:Solution) (t:ℝ) (k:funK) (e:Vec) (p:Vec×Phase) :=
  fderiv ℝ k p (e,0,0)*s.f (recPoint t p.1 p.2.1 p.2.2)
lemma time_mem {U t:ℝ} (htU:t≤U) {z:Vec} (hz:‖z‖<t):t-coneRadius 0 z∈Ioc (0:ℝ) U:=by
  simp only [coneRadius,zero_sub,norm_neg,mem_Ioc]; exact ⟨sub_pos.mpr hz,(sub_le_self _ (norm0 z)).trans htU⟩
lemma val_c1 {s:Solution} {t:ℝ} {k:funK} {p:Vec×Phase}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hk:CDAt ℝ 1 k p)
    (hz:p.2.1≠0) (ht:‖p.2.1‖<t):CDAt ℝ 1 (val s t k) p:=by
  have hr:= (contDiffAt_crad (k:=1) hz.symm).comp p (contDiffAt_snd.fst)
  exact hk.mul ((part_contDiffAt_pos hf (time_mem le_rfl ht).1 _ _).comp p
    ((contDiffAt_const.sub hr).prodMk ((contDiffAt_fst.add contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)))
lemma val_deriv {s:Solution} {t:ℝ} {k:funK} {x z v:Vec}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hk:CDAt ℝ 1 k (x,z,v))
    (hz:z≠0) (ht:‖z‖<t) (e:Vec) :
    fderiv ℝ (val s t k) (x,z,v) (e,0,0)=recv s t k e (x,z,v)+k (x,z,v)*fderiv ℝ s.f (recPoint t x z v) (0,e,0):=by
  rw [←ret_packet_sp_fderiv ((val_c1 hf hk hz ht).differentiableAt (by simp))]
  have h1:= (hk.differentiableAt (by simp)).hasFDerivAt.comp x ((fdId (𝕜:=ℝ) x).prodMk (fdConst (z,v) x))
  have h2:= (part_diffAt_pos hf (time_mem le_rfl ht).1 (x+z) v).hasFDerivAt.comp x
    ((fdConst (t-coneRadius 0 z) x).prodMk (((fdId (𝕜:=ℝ) x).add_const z).prodMk (fdConst v x)))
  exact (congrArg (fun L:Vec →L[ℝ] ℝ=>L e) (h1.mul h2).fderiv).trans (by simp [recv,recPoint,smulMul,mul_comm,add_comm]; exact Or.inl rfl)
lemma cpt_dens {s:Solution} {P U t N C:ℝ} {k:funK} {x z:Vec} (e:Vec)
    (htU:t≤U) (hzt:‖z‖<t) (hf:CDOn ℝ 1 s.f partHalfSpace) (hC:0≤C)
    (hP:∀ u∈Icc (0:ℝ) U,∀ y v,P<‖v‖→ s.f (u,y,v)=0)
    (hfN:∀ u∈Icc (0:ℝ) U,∀ y v,‖fderiv ℝ (fun z=>s.f (u,z,v)) y‖≤N)
    (hk:∀ v,‖v‖≤P→ |k (x,z,v)|≤C/‖z‖^2) :
    |dens s t x e (fun p=>k (x,p)) z|≤ (volume.real (closedBall (0:Vec) P)*C*‖e‖)*N/‖z‖^2:=by
  have hu:= time_mem htU hzt
  have hR (v:Vec):= part_sp_fderiv (part_diffAt_pos hf hu.1 (x+z) v) e
  apply (norm_vel_intg_bound (P:=P) (C:=(C/‖z‖^2)*(N*‖e‖)) ?_ ?_).trans_eq
  · ring
  · intro v hv
    rw [←hR,show (fun y=>s.f (t-coneRadius 0 z,y,v))=(fun _=>(0:ℝ)) from funext (fun y=>hP _ ⟨hu.1.le,hu.2⟩ y v hv)]; simp
  · intro v hv
    rw [abs_mul,←hR]
    exact mul_le_mul (hk v hv) ((ContinuousLinearMap.le_opNorm _ e).trans
      (mulRight (hfN _ ⟨hu.1.le,hu.2⟩ _ v) (norm0 _))) (abs0 _) (by positivity)
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
abbrev Args:= (ℝ×Phase)×Phase
abbrev AngularArgs:= (Vec×Vec×Vec)×Vec
structure Angular where
  T:Phase→ ℝ
  S:AngularArgs→ ℝ
  regT:∀ p,‖p.1‖=1→ CDAt ℝ 1 T p
  regS:∀ p,‖p.1.1‖=1→ CDAt ℝ 1 S p
def angular (mag:Bool) (i:Fin 3):Angular where
  T p:= if mag then Magnetic.trAngularCore p.1 (velocity p.2) i else trAngularCore p.1 (velocity p.2) i
  S:= if mag then Magnetic.sourceAngularProfile i else sourceAngularProfile i
  regT p hn:=by
    have hu:= (contDiff_vel (k:=1)).contDiffAt.comp p contDiffAt_snd
    have hd:= (cone_denom_pos p.2 p.1 hn).ne'
    have hi (w:Vec):CDAt ℝ 1 (fun y:Vec=>y i) w:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt
    cases mag
    · exact (hi _).comp p (contDiffAt_trAngularCore contDiffAt_fst hu hd)
    · exact (hi _).comp p (Magnetic.contDiffAt_trAngularCore contDiffAt_fst hu hd)
  regS p hn:=by
    cases mag
    · exact sourceAngularProfile_contDiffAt i (cone_denom_pos p.2 p.1.1 hn).ne'
    · exact Magnetic.sourceAngularProfile_contDiffAt i (cone_denom_pos p.2 p.1.1 hn).ne'
def scaled (a:Angular) (p:Args):ℝ :=
  (coneRadius 0 p.1.2.1 ^ 2)⁻¹*a.T (coneDir 0 p.1.2.1,p.1.2.2) +
  p.1.1*(coneRadius 0 p.1.2.1)⁻¹*a.S ((coneDir 0 p.1.2.1,p.2),p.1.2.2)
def sflux (a:Angular) (e:Vec) (p:Args):= scaled a p•coneSpLift 0 p.1.2.1 p.1.2.2 e
def vflux (a:Angular) (e:Vec) (p:Args):= scaled a p•(coneSpCoeff 0 p.1.2.1 p.1.2.2 e•(p.2.1+cross (velocity p.1.2.2) p.2.2))
set_option maxHeartbeats 1000000 in
lemma flux_smth (a:Angular) (e:Vec) (p:Args) (hz:p.1.2.1≠0) :
    CDAt ℝ 1 (scaled a) p ∧ CDAt ℝ 1 (sflux a e) p ∧ CDAt ℝ 1 (vflux a e) p:=by
  have hy:CDAt ℝ 1 (fun q:Args=>q.1.2.1) p:= contDiffAt_fst.snd.fst
  have hv:CDAt ℝ 1 (fun q:Args=>q.1.2.2) p:= contDiffAt_fst.snd.snd
  have hn:= (contDiffAt_coneDir (k:=1) hz.symm).comp p hy
  have hr:= (contDiffAt_crad (k:=1) hz.symm).comp p hy
  have hu:= (contDiff_vel (k:=1)).contDiffAt.comp p hv
  have hc:= (contDiffAt_coneSpCoeff_phase (e:=e) (k:=1) (v:=p.1.2.2) hz.symm).comp p (hy.prodMk hv)
  have hrr:coneRadius 0 p.1.2.1≠0:=by simpa [coneRadius] using hz
  have hT:= (a.regT (coneDir 0 p.1.2.1,p.1.2.2) (coneDir_norm hz.symm)).comp p (hn.prodMk hv)
  have hS:= (a.regS ((coneDir 0 p.1.2.1,p.2),p.1.2.2) (coneDir_norm hz.symm)).comp p ((hn.prodMk contDiffAt_snd).prodMk hv)
  have h:CDAt ℝ 1 (scaled a) p:= (((hr.pow 2).inv (pow_ne_zero 2 hrr)).mul hT).add
    (((show CDAt ℝ 1 (fun q:Args=>q.1.1) p from contDiffAt_fst.fst).mul (hr.inv hrr)).mul hS)
  exact ⟨h,h.smul (contDiffAt_const.add (hc.smul hu)),h.smul (hc.smul
    (contDiffAt_snd.fst.add (contDiff_cross.contDiffAt.comp p (hu.prodMk contDiffAt_snd.snd))))⟩
lemma cpt_jet {W:Type*} [NormGroup W] [NSpace ℝ W] {J:Args→ W}
    (hJ:∀ p,p.1.2.1≠0→ CDAt ℝ 1 J p) (H P M:ℝ) :
    ∃ C:ℝ,0≤C ∧ ∀ (r:ℝ) (y v E B:Vec),r∈Icc (0:ℝ) H→ ‖y‖=1→ ‖v‖≤P→ ‖E‖≤M→ ‖B‖≤M →
      ‖J ((r,y,v),E,B)‖≤C ∧ ‖fderiv ℝ J ((r,y,v),E,B)‖≤C:=by
  let K:Set Args:= (Icc (0:ℝ) H ×ˢ (sphere (0:Vec) 1 ×ˢ closedBall 0 P)) ×ˢ (closedBall (0:Vec) M ×ˢ closedBall (0:Vec) M)
  have hK:IsCompact K:= (isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have reg (p:Args) (hp:p∈K):= hJ p (by
    have hy:‖p.1.2.1‖=1:=by simpa only [mem_sphere,dist_zero_right] using hp.1.2.1
    exact norm_pos_iff.mp (by linarith))
  obtain ⟨C,hC⟩:= hK.exists_bound_of_continuousOn (f:=fun p=>(J p,fderiv ℝ J p))
    (fun p hp=>((reg p hp).continuousAt.prodMk ((reg p hp).continuousAt_fderiv (by simp))).continuousWithinAt)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro r y v E B hr hy hv he hb
  exact max_le_iff.mp ((hC ((r,y,v),E,B) (by simpa only [K,mem_prod,mem_sphere,mem_closedBall,dist_zero_right] using And.intro ⟨hr,hy,hv⟩ ⟨he,hb⟩)).trans (le_max_left _ _))
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
def fields (s:Solution) (t:ℝ) (p:Vec×Phase):Phase :=
  (s.E (t-coneRadius 0 p.2.1,p.1+p.2.1),s.B (t-coneRadius 0 p.2.1,p.1+p.2.1))
def args (s:Solution) (t r:ℝ) (p:Vec×Phase):Args:= ((r,r⁻¹•p.2.1,p.2.2),fields s t p)
def coeff (a:Angular) (s:Solution) (t:ℝ) (p:Vec×Phase):= scaled a (args s t 1 p)
lemma scaled_eq (a:Angular) (s:Solution) (t:ℝ) {r:ℝ} (hr:0<r) (p:Vec×Phase) :
    coeff a s t p = (r^2)⁻¹*scaled a (args s t r p):=by
  simp only [coeff,scaled,args,inv_one,one_smul,one_mul,crad_zero_smul (inv_pos.mpr hr),coneDir_zero_smul (inv_pos.mpr hr),mul_pow,mul_inv_rev,inv_inv,←inv_pow]
  field_simp [hr.ne'] <;> ring
lemma sflux_eq (a:Angular) (s:Solution) (t:ℝ) (x e v:Vec) {r:ℝ} (hr:0<r) :
    (fun z=>coeff a s t (x,z,v)•coneSpLift 0 z v e) =
    fun z=>(r^2)⁻¹•sflux a e (args s t r (x,z,v)):=by
  funext z
  simp only [sflux,args,coneSpLift,coneSpCoeff,coneDir_zero_smul (inv_pos.mpr hr),smul_smul,scaled_eq a s t hr]
lemma vflux_eq (a:Angular) (s:Solution) (t:ℝ) (x e z:Vec) {r:ℝ} (hr:0<r) :
    (fun v=>coeff a s t (x,z,v)•(coneSpCoeff 0 z v e•coneLorentz s t x (z,v))) =
    fun v=>(r^2)⁻¹•vflux a e (args s t r (x,z,v)):=by
  funext v
  simp only [vflux,args,fields,coneLorentz,coneSpCoeff,coneDir_zero_smul (inv_pos.mpr hr),smul_smul,scaled_eq a s t hr,mul_assoc]
lemma coeff_eq (m:Bool) (i:Fin 3) (s:Solution) (t:ℝ) (p:Vec×Phase) :
    coeff (angular m i) s t p = if m then Magnetic.trConeCoeff i p.2 + Magnetic.sourceConeCoeff s t p.1 i p.2 else
      trConeCoeff i p.2 + sourceConeCoeff s t p.1 i p.2:=by
  cases m <;> simp [coeff,scaled,args,fields,angular,trConeCoeff,sourceConeCoeff,sourceFixedCoeff,Magnetic.trConeCoeff,Magnetic.sourceConeCoeff,Magnetic.sourceFixedCoeff,Magnetic.coneLorentz,coneLorentz]
lemma div_le_of_vec {F:Vec→ Vec} {z:Vec} {A:ℝ} (hF:DiffAt ℝ F z)
    (hb:∀ j,‖fderiv ℝ F z (basis j)‖≤A):|divergence F z|≤3*A:=by
  unfold divergence spPartial
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤ ∑ _j:Fin 3,A:=by
      apply Finset.sum_le_sum
      intro j _; rw [fderiv_vec_comp_at hF j]; exact (norm_coordinate_le _ j).trans (hb j)
    _ = _:=by simp
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
section
variable {W:Type*} [NormGroup W] [NSpace ℝ W]
lemma scale_chain {J:Args→ W} {u:Vec} {z v:Vec→ Vec} {f:Vec→ Phase} {r C:ℝ}
    (hr:0<r) (hz:DiffAt ℝ z u) (hv:DiffAt ℝ v u) (hf:DiffAt ℝ f u)
    (hJ:DiffAt ℝ J ((r,r⁻¹•z u,v u),f u)) (hj:‖fderiv ℝ J ((r,r⁻¹•z u,v u),f u)‖≤C)
    (e:Vec) :
    ‖fderiv ℝ (fun y=>(r^2)⁻¹•J ((r,r⁻¹•z y,v y),f y)) u e‖≤
    C/r^2*(r⁻¹*‖fderiv ℝ z u e‖+‖fderiv ℝ v u e‖+‖fderiv ℝ f u e‖):=by
  have h:= (hJ.hasFDerivAt.comp u (((fdConst r u).prodMk
    ((hz.hasFDerivAt.const_smul r⁻¹).prodMk hv.hasFDerivAt)).prodMk hf.hasFDerivAt)).const_smul (r^2)⁻¹
  change HasFDerivAt (fun y=>(r^2)⁻¹•J ((r,r⁻¹•z y,v y),f y)) _ u at h
  rw [h.fderiv]; change ‖(r^2)⁻¹•(fderiv ℝ J _) ((0,r⁻¹•fderiv ℝ z u e,fderiv ℝ v u e),fderiv ℝ f u e)‖≤_
  rw [normSmul,Real.norm_of_nonneg (by positivity:0≤(r^2)⁻¹)]
  have hh:= (ContinuousLinearMap.le_opNorm (fderiv ℝ J ((r,r⁻¹•z u,v u),f u))
    ((0,r⁻¹•fderiv ℝ z u e,fderiv ℝ v u e),fderiv ℝ f u e)).trans (mulRight hj (norm0 _))
  apply (mulLeft hh (by positivity)).trans
  rw [show C/r^2=(r^2)⁻¹*C by ring,mul_assoc]
  apply mulLeft _ (by positivity)
  apply mulLeft _ ((norm0 _).trans hj)
  simp only [Prod.norm_mk,norm_zero]
  rw [normSmul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  simp only [max_le_iff]; constructor
  · constructor
    · positivity
    · constructor <;> linarith [norm0 (fderiv ℝ v u e),norm0 (fderiv ℝ f u e),mul0 (inv_nonneg.mpr hr.le) (norm0 (fderiv ℝ z u e))]
  · linarith [norm0 (fderiv ℝ v u e),mul0 (inv_nonneg.mpr hr.le) (norm0 (fderiv ℝ z u e))]
end
lemma coeff_c1 (a:Angular) (s:Solution) (t:ℝ) (p:Vec×Phase) (hz:p.2.1≠0) (ht:‖p.2.1‖<t)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace):CDAt ℝ 1 (coeff a s t) p:=by
  have hret:CDAt ℝ 1 (fun q:Vec×Phase=>(t-coneRadius 0 q.2.1,q.1+q.2.1)) p :=
    (contDiffAt_const.sub ((contDiffAt_crad hz.symm).comp p contDiffAt_snd.fst)).prodMk (contDiffAt_fst.add contDiffAt_snd.fst)
  have ht':= (time_mem le_rfl ht).1
  have hF:= ((field_contDiffAt_pos hE ht' _).comp p hret).prodMk ((field_contDiffAt_pos hB ht' _).comp p hret)
  apply (flux_smth a 0 (args s t 1 p) (by simpa [args] using hz)).1.comp p
  exact (contDiffAt_const.prodMk (((cdaConst (c:=(1:ℝ)⁻¹)).smul contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)).prodMk hF
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
structure Weights (a:Angular) (e:Vec) (H P M C:ℝ):Prop where
  c0:0≤C
  jet:∀ p:Args,p.1.1∈Icc (0:ℝ) H→ ‖p.1.2.1‖=1→ ‖p.1.2.2‖≤P→ ‖p.2.1‖≤M→ ‖p.2.2‖≤M →
    ‖scaled a p‖≤C ∧ ‖fderiv ℝ (scaled a) p‖≤C ∧ ‖sflux a e p‖≤C ∧ ‖fderiv ℝ (sflux a e) p‖≤C ∧ ‖fderiv ℝ (vflux a e) p‖≤C
lemma weights (a:Angular) (e:Vec) (H P M:ℝ):∃ C,Weights a e H P M C:=by
  obtain ⟨A,hA,ha⟩:= cpt_jet (fun p h=>(flux_smth a e p h).1) H P M
  obtain ⟨B,hB,hb⟩:= cpt_jet (fun p h=>(flux_smth a e p h).2.1) H P M
  obtain ⟨D,hD,hd⟩:= cpt_jet (fun p h=>(flux_smth a e p h).2.2) H P M
  refine ⟨A+B+D,by constructor
                   · positivity
                   · intro p hr hn hv he hf; have h1:= ha _ _ _ _ _ hr hn hv he hf; have h2:= hb _ _ _ _ _ hr hn hv he hf; have h3:= hd _ _ _ _ _ hr hn hv he hf; exact ⟨by linarith [h1.1],by linarith [h1.2],by linarith [h2.1],by linarith [h2.2],by linarith [h3.2]⟩⟩
section
variable {a:Angular} {s:Solution} {P M H C t:ℝ} {x z v e:Vec}
lemma unit_norm {z:Vec} (hz:z≠0):‖‖z‖⁻¹•z‖=1:=by simp [normSmul,hz]
def weights_at (w:Weights a e H P M C) (hz:z≠0) (hr:‖z‖≤H) (hv:‖v‖≤P)
    (he:‖(fields s t (x,z,v)).1‖≤M) (hb:‖(fields s t (x,z,v)).2‖≤M) :=
  w.jet (args s t ‖z‖ (x,z,v)) ⟨norm0 _,hr⟩ (unit_norm hz) hv he hb
lemma coeff_size (w:Weights a e H P M C) (hz:z≠0) (hr:‖z‖≤H) (hv:‖v‖≤P)
    (he:‖(fields s t (x,z,v)).1‖≤M) (hb:‖(fields s t (x,z,v)).2‖≤M):|coeff a s t (x,z,v)|≤C/‖z‖^2:=by
  rw [scaled_eq a s t (norm_pos_iff.mpr hz),abs_mul,abs_of_nonneg (by positivity:0≤(‖z‖^2)⁻¹),div_eq_inv_mul]
  exact mulLeft (weights_at w hz hr hv he hb).1 (by positivity)
lemma flux_size (w:Weights a e H P M C) (hz:z≠0) (hr:‖z‖≤H) (hv:‖v‖≤P)
    (he:‖(fields s t (x,z,v)).1‖≤M) (hb:‖(fields s t (x,z,v)).2‖≤M):‖coeff a s t (x,z,v)•coneSpLift 0 z v e‖≤C/‖z‖^2:=by
  have h:= congrFun (sflux_eq a s t x e v (norm_pos_iff.mpr hz)) z
  rw [h,normSmul,Real.norm_of_nonneg (by positivity:0≤(‖z‖^2)⁻¹),div_eq_inv_mul]
  exact mulLeft (weights_at w hz hr hv he hb).2.2.1 (by positivity)
lemma field_space_diff (hz:z≠0) (ht:‖z‖<t) (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace) :
    DiffAt ℝ (fun y=>fields s t (x,y,v)) z:=by
  have hd:= ((daConst t).sub (diffAt_crad hz.symm)).prodMk ((daConst x).add daId)
  exact (((field_contDiffAt_pos hE (time_mem le_rfl ht).1 (x+z)).differentiableAt (by simp)).comp z hd).prodMk
    (((field_contDiffAt_pos hB (time_mem le_rfl ht).1 (x+z)).differentiableAt (by simp)).comp z hd)
lemma flux_div (w:Weights a e H P M C) (hz:z≠0) (hr:‖z‖≤H) (hv:‖v‖≤P)
    (he:‖(fields s t (x,z,v)).1‖≤M) (hb:‖(fields s t (x,z,v)).2‖≤M)
    (ht:‖z‖<t) (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    {G:ℝ} (hg:max ‖fderiv ℝ s.E (t-coneRadius 0 z,x+z)‖ ‖fderiv ℝ s.B (t-coneRadius 0 z,x+z)‖≤G) :
    |divergence (fun y=>coeff a s t (x,y,v)•coneSpLift 0 y v e) z|≤3*(C/‖z‖^2*(‖z‖⁻¹+G)) ∧
    |divergence (fun u=>coeff a s t (x,z,u)•(coneSpCoeff 0 z u e•coneLorentz s t x (z,u))) v|≤3*(C/‖z‖^2):=by
  let r:= ‖z‖
  have hC:= w.c0
  have h:= weights_at w hz hr hv he hb
  have hpos:0<r:= norm_pos_iff.mpr hz
  have hn:(args s t r (x,z,v)).1.2.1≠0:= smul_ne_zero (inv_ne_zero hpos.ne') hz
  have reg:= flux_smth a e (args s t r (x,z,v)) hn
  have hsf:= field_space_diff (v:=v) hz ht hE hB (x:=x)
  have hs:‖fderiv ℝ (fun y=>fields s t (x,y,v)) z‖≤G:= (norm_fderiv_ret_fields x hz (time_mem le_rfl ht).1 hE hB).trans hg
  rw [sflux_eq a s t x e v hpos,vflux_eq a s t x e z hpos]
  constructor
  · apply div_le_of_vec
    · refine DifferentiableAt.const_smul (f:=fun y=>sflux a e (args s t r (x,y,v))) ?_ ((r^2)⁻¹)
      exact (reg.2.1.differentiableAt (by simp)).comp (f:=fun y=>args s t r (x,y,v)) z (((daConst r).prodMk ((differentiableAt_id.const_smul r⁻¹).prodMk (daConst v))).prodMk hsf)
    · intro j
      have hh:= scale_chain (J:=sflux a e) hpos (daId (𝕜:=ℝ) (x:=z)) (daConst v) hsf (reg.2.1.differentiableAt (by simp)) h.2.2.2.1 (basis j)
      have hbj:‖basis j‖=1:=by simp [basis,PiLp.norm_single]
      have hj:= (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y=>fields s t (x,y,v)) z) (basis j)).trans (mulRight hs (norm0 _))
      simp only [hbj,mul_one] at hj
      exact hh.trans (by simp [hbj]; gcongr)
  · apply div_le_of_vec
    · refine DifferentiableAt.const_smul (f:=fun u=>vflux a e (args s t r (x,z,u))) ?_ ((r^2)⁻¹)
      exact (reg.2.2.differentiableAt (by simp)).comp (f:=fun y=>args s t r (x,z,y)) v (((daConst r).prodMk ((daConst (r⁻¹•z)).prodMk daId)).prodMk (daConst (fields s t (x,z,v))))
    · intro j
      have hh:= scale_chain (J:=vflux a e) hpos (daConst z) (daId (𝕜:=ℝ) (x:=v)) (daConst (fields s t (x,z,v))) (reg.2.2.differentiableAt (by simp)) h.2.2.2.2 (basis j)
      simpa [basis,PiLp.norm_single,args,fields,r] using hh
end
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
section
variable {a:Angular} {s:Solution} {P M H C t G:ℝ} {x z v e:Vec}
lemma coeff_deriv (w:Weights a e H P M C) (hz:z≠0) (hr:‖z‖≤H) (hv:‖v‖≤P)
    (he:‖(fields s t (x,z,v)).1‖≤M) (hb:‖(fields s t (x,z,v)).2‖≤M)
    (ht:‖z‖<t) (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hg:max ‖fderiv ℝ s.E (t-coneRadius 0 z,x+z)‖ ‖fderiv ℝ s.B (t-coneRadius 0 z,x+z)‖≤G) :
    |fderiv ℝ (coeff a s t) (x,z,v) (e,0,0)|≤C/‖z‖^2*(G*‖e‖):=by
  let r:= ‖z‖
  have hp:0<r:= norm_pos_iff.mpr hz
  have hd:= (field_contDiffAt_pos hE (time_mem le_rfl ht).1 (x+z)).differentiableAt (by simp)
  have hb':= (field_contDiffAt_pos hB (time_mem le_rfl ht).1 (x+z)).differentiableAt (by simp)
  have hm:= (fdConst (t-coneRadius 0 z) x).prodMk ((fdId (𝕜:=ℝ) x).add_const z)
  have hh:= (hd.hasFDerivAt.prodMk hb'.hasFDerivAt).comp x hm
  change HasFDerivAt (fun y=>fields s t (y,z,v)) _ x at hh
  have hj:‖fderiv ℝ (fun y=>fields s t (y,z,v)) x e‖≤ G*‖e‖:=by
    rw [hh.fderiv]; change ‖((fderiv ℝ s.E (t-coneRadius 0 z,x+z)) ((0:ℝ),e),(fderiv ℝ s.B (t-coneRadius 0 z,x+z)) ((0:ℝ),e))‖≤_
    rw [Prod.norm_mk]; apply max_le
    · simpa [Prod.norm_mk] using (ContinuousLinearMap.le_opNorm (fderiv ℝ s.E (t-coneRadius 0 z,x+z)) ((0:ℝ),e)).trans (mulRight (max_le_iff.mp hg).1 (norm0 _))
    · simpa [Prod.norm_mk] using (ContinuousLinearMap.le_opNorm (fderiv ℝ s.B (t-coneRadius 0 z,x+z)) ((0:ℝ),e)).trans (mulRight (max_le_iff.mp hg).2 (norm0 _))
  have reg:= (flux_smth a e (args s t r (x,z,v)) (smul_ne_zero (inv_ne_zero hp.ne') hz)).1
  have hC:= w.c0
  have h:= scale_chain (z:=fun _:Vec=>z) (v:=fun _:Vec=>v) (J:=scaled a) hp (daConst z) (daConst v) hh.differentiableAt (reg.differentiableAt (by simp)) (weights_at w hz hr hv he hb).2.1 e
  rw [←ret_packet_sp_fderiv ((coeff_c1 a s t (x,z,v) hz ht hE hB).differentiableAt (by simp)),show (fun y=>coeff a s t (y,z,v)) = _ from funext (fun y=>scaled_eq a s t hp (y,z,v))]
  exact h.trans (by simp; gcongr)
end
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
structure Data (s:Solution) (U t P A M H N:ℝ) (g:ℝ→ ℝ):Prop where
  f1:CDOn ℝ 1 s.f partHalfSpace
  E1:CDOn ℝ 1 s.E fieldHalfSpace
  B1:CDOn ℝ 1 s.B fieldHalfSpace
  compact:CptOnFinHors s
  eqn:VlasovBef s U
  t0:0<t
  tU:t≤U
  UH:U≤H
  N0:0≤N
  gc:Cont g
  g0:∀ u∈Icc (0:ℝ) U,0≤g u
  f0:∀ u∈Icc (0:ℝ) U,∀ y v,|s.f (u,y,v)|≤A
  supp:∀ u∈Icc (0:ℝ) U,∀ y v,P<‖v‖→ s.f (u,y,v)=0
  EB:∀ u∈Icc (0:ℝ) U,∀ y,‖s.E (u,y)‖≤M ∧ ‖s.B (u,y)‖≤M
  grad:∀ u∈Ioc (0:ℝ) U,∀ y,‖fderiv ℝ s.E (u,y)‖≤g u ∧ ‖fderiv ℝ s.B (u,y)‖≤g u
  df:∀ u∈Icc (0:ℝ) U,∀ y v,‖fderiv ℝ (fun z=>s.f (u,z,v)) y‖≤N
abbrev vol (P:ℝ):= volume.real (closedBall (0:Vec) P)
variable {a:Angular} {e:Vec} {P M H t C A N U:ℝ} {s:Solution} {g:ℝ→ ℝ}
variable (w:Weights a e H P M C) (h:Data s U t P A M H N g)
include w h
lemma face_bound (hA:0≤A) (x:Vec) {r:ℝ} (hr:0<r) (hrt:r<t) :
    |face s t x e (fun p=>coeff a s t (x,p)) r|≤ 4*Real.pi*(vol P*A*C):=by
  have ht:t-r∈Icc (0:ℝ) U:= ⟨sub_nonneg.mpr hrt.le,(sub_le_self _ hr.le).trans h.tU⟩
  have hC:= w.c0
  have hs (n:Sphere):‖r^2*dot n.1 (∫ v,(s.f (t-r,x+r•n.1,v)*coeff a s t (x,r•n.1,v))•coneSpLift 0 (r•n.1) v e)‖≤ vol P*A*C:=by
    let z:= r•n.1
    have hn:‖z‖=r:=by simp [z,normSmul,abs_of_pos hr]
    have hz:z≠0:= norm_pos_iff.mp (hn.symm ▸ hr)
    have hu:t-coneRadius 0 z=t-r:=by simp [coneRadius,hn]
    let F:= fun v=>(s.f (t-r,x+z,v)*coeff a s t (x,z,v))•coneSpLift 0 z v e
    have hF:(∫ v,F v)=∫ v in closedBall (0:Vec) P,F v:= (setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv=>by
      simp [F,h.supp _ ht _ v (by simpa only [mem_closedBall,dist_zero_right,not_le] using hv)])).symm
    have hpt (v:Vec) (hv:v∈closedBall (0:Vec) P):‖F v‖≤A*(C/r^2):=by
      have he:= h.EB _ ht (x+z)
      have hh:= flux_size (s:=s) (t:=t) (x:=x) w hz (hn.symm ▸ hrt.le.trans (h.tU.trans h.UH)) (v:=v) (by simpa [mem_closedBall] using hv) (by simpa [fields,hu] using he.1) (by simpa [fields,hu] using he.2)
      rw [hn] at hh
      dsimp only [F]; rw [←smul_smul,normSmul]; exact mul_le_mul (h.f0 _ ht _ v) hh (norm0 _) hA
    let:IsFiniteMeasure (volume.restrict (closedBall (0:Vec) P)):= ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hi:= norm_integral_le_of_norm_le_const (μ:=volume.restrict (closedBall (0:Vec) P)) (ae_restrict_of_forall_mem measurableSet_closedBall hpt)
    change |r^2*dot n.1 (∫ v,F v)|≤_
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),dot_eq_inner,hF]
    have hd:= abs_real_inner_le_norm n.1 (∫ v in closedBall (0:Vec) P,F v)
    rw [sph_norm,one_mul] at hd
    apply (mulLeft (hd.trans hi) (sq_nonneg _)).trans_eq
    simp only [vol,Measure.real,Measure.restrict_apply_univ,smulMul]; field_simp
  simpa only [face,Real.norm_eq_abs,sph_area,smulMul,mul_comm] using norm_integral_le_of_norm_le_const (μ:=surfμ) (ae_of_all _ hs)
lemma bulk_bound (hA:0≤A) (x z:Vec) (hz:z≠0) (hzt:‖z‖<t) :
    |bulk s t x e (fun p=>coeff a s t (x,p)) (coneLorentz s t x) z|≤
    (vol P*A*(3*C))/‖z‖^3 + (vol P*A*(3*C))*(1+g (t-‖z‖))/‖z‖^2:=by
  have hu:= time_mem h.tU hzt
  have hc:t-coneRadius 0 z=t-‖z‖:=by simp [coneRadius]
  have he:= h.EB _ ⟨hu.1.le,hu.2⟩ (x+z)
  have hd:= h.grad _ hu (x+z)
  apply (norm_vel_intg_bound (P:=P) (C:=A*(3*(C/‖z‖^2*(‖z‖⁻¹+g (t-‖z‖)))+3*(C/‖z‖^2))) ?_ ?_).trans_eq
  · ring
  · intro v hv; rw [h.supp _ ⟨hu.1.le,hu.2⟩ _ v hv,zero_mul]
  · intro v hv
    have hh:= flux_div (v:=v) w hz (hzt.le.trans (h.tU.trans h.UH)) hv he.1 he.2 hzt h.E1 h.B1 (max_le hd.1 hd.2)
    rw [hc] at hh
    rw [abs_mul]; exact mul_le_mul (h.f0 _ ⟨hu.1.le,hu.2⟩ _ v) ((abs_add_le _ _).trans (add_le_add hh.1 hh.2)) (abs0 _) hA
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
variable {a:Angular} {e:Vec} {P M H t C A N U:ℝ} {s:Solution} {g:ℝ→ ℝ}
variable (w:Weights a e H P M C) (h:Data s U t P A M H N g)
include w h
abbrev L (P A C:ℝ):= 4*Real.pi*(vol P*A*(3*C))
abbrev B0 (P C A:ℝ) (e:Vec):= 4*Real.pi*(vol P*C*‖e‖)+2*(4*Real.pi*(vol P*A*C))
lemma dens_bound (hA:0≤A) (x:Vec)
    (hi:IntegrableOn (dens s t x e (fun p=>coeff a s t (x,p))) (ball 0 t)) :
    |∫ z in ball (0:Vec) t,dens s t x e (fun p=>coeff a s t (x,p)) z|≤
    B0 P C A e+L P A C*(Real.log (max 1 H)+Real.log (1+N))+L P A C*(∫ u in Icc (0:ℝ) t,1+g u):=by
  have hC:= w.c0
  have hV:0≤vol P:= measureReal_nonneg
  let F:= fun p:Phase=>coeff a s t (x,p)
  have hgt (u:ℝ) (hu:u∈Icc (0:ℝ) t):0≤1+g u:=by linarith [h.g0 u ⟨hu.1,hu.2.trans h.tU⟩]
  have hI:0≤∫ u in Icc (0:ℝ) t,1+g u:= setIntegral_nonneg measurableSet_Icc hgt
  apply whole h.t0 (h.tU.trans h.UH) h.N0 (by positivity:0≤vol P*C*‖e‖) (by positivity:0≤2*(4*Real.pi*(vol P*A*C))) (by dsimp [L]; positivity:0≤L P A C) (mul0 (by dsimp [L]; positivity) hI) hi
  · intro z hz hz0
    have hzt:‖z‖<t:= mem_ball_zero_iff.mp hz
    have hu:= time_mem h.tU hzt
    have he:= h.EB _ ⟨hu.1.le,hu.2⟩ (x+z)
    exact cpt_dens e h.tU hzt h.f1 hC h.supp h.df (fun v hv=>coeff_size w hz0 (hzt.le.trans (h.tU.trans h.UH)) hv he.1 he.2)
  · intro b d hb hbd hdt
    have hh:= ker_shell (k:=F) (K:=coneLorentz s t x) (e:=e) hb hbd hdt (mul0 (mul0 hV hA) (by positivity:0≤3*C)) (mul0 (mul0 hV hA) (by positivity:0≤3*C))
      (continuous_const.add h.gc) hgt h.f1 h.compact (by
        intro p hp
        have hzt:‖p.1‖<t:=by have hh:= hp.1.2; simp only [coneRadius,zero_sub,norm_neg] at hh; linarith
        exact ((coeff_c1 a s t (x,p) hp.1.1.symm hzt h.E1 h.B1).comp p (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
      (fun p hp=>(coneLorentz_contDiffAt h.E1 h.B1 x hp.1.1.symm hp.1.2).contDiffWithinAt)
      (fun z hz v=>coneLorentz_vlasov_bef_vb h.f1 h.eqn h.tU x hz v)
      (fun r hr=>face_bound w h hA x (hb.trans_le hr.1) (hr.2.trans_lt hdt)) (by
        intro z hz
        exact bulk_bound w h hA x z (by rintro rfl; exact hz.2 (mem_ball_self hb)) ((mem_ball_zero_iff.mp hz.1).trans hdt))
    exact hh.trans_eq (by dsimp [L]; ring)
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
variable {a:Angular} {e:Vec} {P M H t C A N U:ℝ} {s:Solution} {g:ℝ→ ℝ}
variable (w:Weights a e H P M C) (h:Data s U t P A M H N g)
include w h
abbrev J (P A C:ℝ) (e:Vec):= 4*Real.pi*(vol P*(C*A*‖e‖))
lemma master (hA:0≤A) (x:Vec) :
    ∃ d,HasDerivAt (fun q:ℝ=>∫ z in ball (0:Vec) t,∫ v,val s t (coeff a s t) (x+q•e,z,v)) d 0 ∧
    |d|≤B0 P C A e+L P A C*(Real.log (max 1 H)+Real.log (1+N))+(L P A C+J P A C e)*(∫ u in Icc (0:ℝ) t,1+g u):=by
  let k:= coeff a s t
  let F:= val s t k
  let R:= recv s t k e
  let D:= fun p:Vec×Phase=>fderiv ℝ F p (e,0,0)
  let Z:= fun p:Vec×Phase=>k p * fderiv ℝ s.f (recPoint t p.1 p.2.1 p.2.2) (0,e,0)
  have hC:= w.c0
  have hV:0≤vol P:= measureReal_nonneg
  have h0 (u:ℝ) (hu:u∈Icc (0:ℝ) t):0≤1+g u:=by linarith [h.g0 u ⟨hu.1,hu.2.trans h.tU⟩]
  have k1 (p:Vec×Phase) (hz:p.2.1≠0) (ht:‖p.2.1‖<t):= coeff_c1 a s t p hz ht h.E1 h.B1
  have f1 (p:Vec×Phase) (hz:p.2.1≠0) (ht:‖p.2.1‖<t):= val_c1 h.f1 (k1 p hz ht) hz ht
  have fs (x z v:Vec) (_:z≠0) (ht:‖z‖<t) (hv:P<‖v‖):F (x,z,v)=0:=by
    have hu:= time_mem h.tU ht; simp [F,val,recPoint,h.supp _ ⟨hu.1.le,hu.2⟩ _ v hv]
  have rs (x z v:Vec) (_:z≠0) (ht:‖z‖<t) (hv:P<‖v‖):R (x,z,v)=0:=by
    have hu:= time_mem h.tU ht; simp [R,recv,recPoint,h.supp _ ⟨hu.1.le,hu.2⟩ _ v hv]
  have ds:= fun x z v hz ht hv=>ret_packet_der_zero f1 fs x z v e hz ht hv
  have fc (p:Vec×Phase) (hz:p.2.1≠0) (ht:‖p.2.1‖<t):= (f1 p hz ht).continuousAt
  have dc (p:Vec×Phase) (hz:p.2.1≠0) (ht:‖p.2.1‖<t):ContinuousAt D p:= ((f1 p hz ht).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have rc (p:Vec×Phase) (hz:p.2.1≠0) (ht:‖p.2.1‖<t):ContinuousAt R p:=by
    have hr:= (contDiffAt_crad (k:=1) hz.symm).comp p contDiffAt_snd.fst
    apply (((k1 p hz ht).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).mul
    exact (part_contDiffAt_pos h.f1 (time_mem le_rfl ht).1 (p.1+p.2.1) p.2.2).continuousAt.comp (f:=fun q:Vec×Phase=>recPoint t q.1 q.2.1 q.2.2)
      ((continuousAt_const.sub hr.continuousAt).prodMk ((continuousAt_fst.add continuousAt_snd.fst).prodMk continuousAt_snd.snd))
  have fsize (x z v:Vec) (hz:z≠0) (ht:‖z‖<t) (hv:‖v‖≤P):|F (x,z,v)|≤C*A/‖z‖^2:=by
    have hu:= time_mem h.tU ht
    have he:= h.EB _ ⟨hu.1.le,hu.2⟩ (x+z)
    rw [show F (x,z,v)=k (x,z,v)*s.f (recPoint t x z v) from rfl,abs_mul]
    exact (mul_le_mul (coeff_size w hz (ht.le.trans (h.tU.trans h.UH)) hv he.1 he.2) (h.f0 _ ⟨hu.1.le,hu.2⟩ _ v) (abs0 _) (by positivity)).trans_eq (by ring)
  have rsize (x z v:Vec) (hz:z≠0) (ht:‖z‖<t) (hv:‖v‖≤P):|R (x,z,v)|≤C*A*‖e‖*g (t-‖z‖)/‖z‖^2:=by
    have hu:= time_mem h.tU ht
    have he:= h.EB _ ⟨hu.1.le,hu.2⟩ (x+z)
    have hg0:= h.g0 _ ⟨hu.1.le,hu.2⟩
    have hd:= h.grad _ hu (x+z)
    rw [show R (x,z,v)=fderiv ℝ k (x,z,v) (e,0,0)*s.f (recPoint t x z v) from rfl,abs_mul]
    apply (mul_le_mul (coeff_deriv w hz (ht.le.trans (h.tU.trans h.UH)) hv he.1 he.2 ht h.E1 h.B1 (max_le hd.1 hd.2)) (h.f0 _ ⟨hu.1.le,hu.2⟩ _ v) (abs0 _) (by positivity)).trans_eq
    simp [coneRadius]; ring
  obtain ⟨Q,hQ⟩:= isCompact_Icc.exists_bound_of_continuousOn (f:=g) h.gc.continuousOn (s:=Icc 0 U)
  have rbound (x z v:Vec) (hz:z≠0) (ht:‖z‖<t) (hv:‖v‖≤P):|R (x,z,v)|≤(C*A*‖e‖*Q)/‖z‖^2:=by
    apply (rsize x z v hz ht hv).trans; gcongr
    exact (le_abs_self _).trans (hQ _ ⟨sub_nonneg.mpr ht.le,(sub_le_self _ (norm0 z)).trans h.tU⟩)
  have idd (x z v:Vec) (hz:z≠0) (ht:‖z‖<t):D (x,z,v)=R (x,z,v)+Z (x,z,v):= val_deriv h.f1 (k1 _ hz ht) hz ht e
  have zbound (x z v:Vec) (hz:z≠0) (ht:‖z‖<t) (hv:‖v‖≤P):|Z (x,z,v)|≤(C*N*‖e‖)/‖z‖^2:=by
    have hu:= time_mem h.tU ht
    have he:= h.EB _ ⟨hu.1.le,hu.2⟩ (x+z)
    dsimp only [Z,recPoint]; rw [abs_mul,←part_sp_fderiv (part_diffAt_pos h.f1 hu.1 _ _) e]
    exact (mul_le_mul (coeff_size w hz (ht.le.trans (h.tU.trans h.UH)) hv he.1 he.2) ((ContinuousLinearMap.le_opNorm _ e).trans (mulRight (h.df _ ⟨hu.1.le,hu.2⟩ _ v) (norm0 _))) (abs0 _) (by positivity)).trans_eq (by ring)
  have dbound (x z v:Vec) (hz:z≠0) (ht:‖z‖<t) (hv:‖v‖≤P):|D (x,z,v)|≤(C*A*‖e‖*Q+C*N*‖e‖)/‖z‖^2:=by
    rw [idd x z v hz ht,add_div]; exact (abs_add_le _ _).trans (add_le_add (rbound x z v hz ht hv) (zbound x z v hz ht hv))
  have hd:= packet_deriv_sq f1 fs fsize x e 0 dbound
  simp only [zero_smul,add_zero] at hd
  refine ⟨_,hd,?_⟩
  have hdi:= packet_integ_sq x dc ds dbound
  have hri:= packet_integ_sq x rc rs rbound
  have heq:(fun z=>∫ v,Z (x,z,v)) =ᵐ[volume.restrict (ball (0:Vec) t)] (fun z=>(∫ v,D (x,z,v))-(∫ v,R (x,z,v))):=by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    have ht:= mem_ball_zero_iff.mp hz
    rw [←integral_sub (ret_packet_inner_integ dc ds x z hz0 ht) (ret_packet_inner_integ rc rs x z hz0 ht)]
    exact integral_congr_ae (ae_of_all _ (fun v=>by change Z (x,z,v)=D (x,z,v)-R (x,z,v); rw [idd x z v hz0 ht]; ring))
  have hzb:= dens_bound w h hA x ((hdi.sub hri).congr heq.symm)
  change |∫ z in ball (0:Vec) t,∫ v,Z (x,z,v)|≤_ at hzb
  rw [integral_congr_ae heq,integral_sub hdi hri] at hzb
  have hrb:= ker_volterra_norm_subset (F:=fun z=>∫ v,R (x,z,v)) h.t0.le (by positivity:0≤vol P*(C*A*‖e‖)) measurableSet_ball (Subset.rfl) (continuous_const.add h.gc) h0 (by
    intro z hz hz0
    have ht:= mem_ball_zero_iff.mp hz
    have hh:= norm_vel_intg_bound (rs x z · hz0 ht) (rsize x z · hz0 ht)
    apply hh.trans
    simp only [Pi.add_apply]
    rw [show vol P*(C*A*‖e‖)*(1+g (t-‖z‖))/‖z‖^2=vol P*(C*A*‖e‖/‖z‖^2)+vol P*(C*A*‖e‖*g (t-‖z‖)/‖z‖^2) by ring]; exact le_add_of_nonneg_left (by positivity))
  change |∫ z in ball (0:Vec) t,∫ v,D (x,z,v)|≤_
  have hb:= abs_add_le ((∫ z in ball (0:Vec) t,∫ v,D (x,z,v))-(∫ z in ball (0:Vec) t,∫ v,R (x,z,v))) (∫ z in ball (0:Vec) t,∫ v,R (x,z,v))
  rw [sub_add_cancel] at hb
  simp only [Real.norm_eq_abs,Pi.add_apply] at hrb
  dsimp only [J]; linarith
end OAI.RVM.SharedCone
end
section
/- Adapted from OpenAI openai/math@3344da5,Apache-2.0. Credit: @my-other-github-account. -/
section
namespace OAI.RVM.SharedCone
abbrev rho (m:Bool):= if m then retMagDens else retElecDens
lemma phys_eq (m:Bool) (i:Fin 3) (s:Solution) (t:ℝ) (x:Vec)
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace) :
    (∫ z in ball (0:Vec) t,rho m s t x (x+z) i) = ∫ z in ball (0:Vec) t,∫ v,val s t (coeff (angular m i) s t) (x,z,v):=by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
  have hu:= (time_mem le_rfl (mem_ball_zero_iff.mp hz)).1
  obtain ⟨hr,hcompact⟩:= (show RegPart s.f from ⟨hf,hc⟩).slice hu.le (x+z)
  have integr {k:Phase→ ℝ} (hk:∀ v:Vec,CDAt ℝ 1 k (z,v)):Integrable (fun v=>k (z,v)*s.f (t-coneRadius 0 z,x+z,v)):=by
    have hkc:Cont (fun v=>k (z,v)):= continuous_iff_continuousAt.mpr (fun v=>(hk v).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    exact (hkc.mul hr.continuous).integrable_of_hasCompactSupport (μ:=volume) hcompact.mul_left
  simp only [val,coeff_eq,recPoint]
  cases m
  · simp only [rho,Bool.false_eq_true,if_false,add_mul,retElecDens_split x z i hf hc hz0 hu.le]
    exact (integral_add (integr (fun v=>trConeCoeff_contDiffAt i hz0)) (integr (fun v=>sourceConeCoeff_contDiffAt hE hB x i hz0 hu))).symm
  · simp only [rho,if_true,add_mul,Magnetic.retMagDens_split x z i hf hc hz0 hu.le]
    exact (integral_add (integr (fun v=>Magnetic.trConeCoeff_contDiffAt i hz0)) (integr (fun v=>Magnetic.sourceConeCoeff_contDiffAt hE hB x i hz0 hu))).symm
lemma slice_deriv (m:Bool) (P A M H:ℝ) (e:Vec) (i:Fin 3) (hA:0≤A) (hH:0≤H) :
    ∃ B C D K:ℝ,0≤B ∧ 0≤C ∧ 0≤D ∧ 0≤K ∧
    ∀ (s:Solution) (U t N:ℝ) (x:Vec) (g:ℝ→ ℝ),
      CDOn ℝ 1 s.f partHalfSpace→ CDOn ℝ 1 s.E fieldHalfSpace →
      CDOn ℝ 1 s.B fieldHalfSpace→ CptOnFinHors s→ VlasovBef s U →
      0<t→ t<U→ U≤H→ 0≤N→ Cont g→ (∀ u∈Icc (0:ℝ) U,0≤g u) →
      (∀ u∈Icc (0:ℝ) U,∀ y v,|s.f (u,y,v)|≤A) →
      (∀ u∈Icc (0:ℝ) U,∀ y v,P<‖v‖→ s.f (u,y,v)=0) →
      (∀ u∈Icc (0:ℝ) U,∀ y,‖s.E (u,y)‖≤M ∧ ‖s.B (u,y)‖≤M) →
      (∀ u∈Ioc (0:ℝ) U,∀ y,‖fderiv ℝ s.E (u,y)‖≤g u ∧ ‖fderiv ℝ s.B (u,y)‖≤g u) →
      (∀ u∈Icc (0:ℝ) U,∀ y v,‖fderiv ℝ (fun z=>s.f (u,z,v)) y‖≤N) →
      ∃ L:ℝ,HasDerivAt (fun q:ℝ=>∫ z in ball (0:Vec) t,
          rho m s t (x+q•e) ((x+q•e)+z) i) L 0 ∧
        |L|≤B+D*Real.log (1+C*N)+K*(∫ u in Icc (0:ℝ) t,1+g u):=by
  obtain ⟨C,w⟩:= weights (angular m i) e H P M
  have hC:= w.c0
  have hV:0≤vol P:= measureReal_nonneg
  have hlog:= Real.log_nonneg (le_max_left 1 H)
  refine ⟨B0 P C A e+L P A C*Real.log (max 1 H),1,L P A C,L P A C+J P A C e,?_,by positivity,?_,?_,?_⟩
  · dsimp [B0,L]; positivity
  · dsimp [L]; positivity
  · dsimp [L,J]; positivity
  intro s U t N x g hf hE hB hc he ht htU hUH hN hg hg0 hA' hP hEB hDF hfN
  obtain ⟨d,hd,hb⟩:= master w (⟨hf,hE,hB,hc,he,ht,htU.le,hUH,hN,hg,hg0,hA',hP,hEB,hDF,hfN⟩:Data s U t P A M H N g) hA x
  refine ⟨d,?_,?_⟩
  · simp_rw [phys_eq m i s t _ hf hc hE hB]; exact hd
  · rw [one_mul]; linarith
end OAI.RVM.SharedCone
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {d:Datum ι}
lemma ms_curr_norm_bound {g:ι→ Phase→ ℝ} {P A:ℝ} (hA:0≤A)
    (hfA:∀ b y v,|g b (y,v)|≤A) (hP:∀ b y v,P<‖v‖→ g b (y,v)=0) (x:Vec) :
    ‖current σ g x‖≤(∑ b,|σ.weight b|)*(A*(volume (closedBall (0:Vec) P)).toReal):=by
  unfold current
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _=>?_
  rw [normSmul,Real.norm_eq_abs]
  exact mulLeft (RVM.curr_norm_bound_of_momum (f:=g b) hA (hfA b) (hP b) x)
    (abs0 _)
lemma ms_maxwell_full_der_bound {s:Solution ι} {U t P A g:ℝ}
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (heq:EquationsBef σ s U) (ht:0<t) (htU:t<U)
    (hA:0≤A) (hfA:∀ b y v,|s.f b (t,y,v)|≤A)
    (hP:∀ b y v,P<‖v‖→ s.f b (t,y,v)=0)
    (hb:∀ y,‖fderiv ℝ (fun z=>s.E (t,z)) y‖+‖fderiv ℝ (fun z=>s.B (t,z)) y‖≤g)
    (x:Vec) :
    ‖fderiv ℝ s.E (t,x)‖≤7*g+(∑ b,|σ.weight b|)*(A*(volume (closedBall (0:Vec) P)).toReal) ∧
    ‖fderiv ℝ s.B (t,x)‖≤7*g+(∑ b,|σ.weight b|)*(A*(volume (closedBall (0:Vec) P)).toReal):=by
  have he:= RVM.field_diffAt_pos hE ht x
  have hm:= RVM.field_diffAt_pos hB ht x
  have hes:Differentiable ℝ (fun y=>s.E (t,y)):= fun y=>
    (RVM.field_diffAt_pos hE ht y).comp y ((daConst t).prodMk daId)
  have hbs:Differentiable ℝ (fun y=>s.B (t,y)):= fun y=>
    (RVM.field_diffAt_pos hB ht y).comp y ((daConst t).prodMk daId)
  have eqE:= (heq t ht.le htU).2.1 x
  have eqB:= (heq t ht.le htU).2.2.1 x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at eqE eqB
  have hcb:‖curl (fun z=>s.B (t,z)) x‖≤6*‖fderiv ℝ (fun z=>s.B (t,z)) x‖ :=
    RVM.curl_norm_le_grad hbs x
  have hce:‖curl (fun z=>s.E (t,z)) x‖≤6*‖fderiv ℝ (fun z=>s.E (t,z)) x‖ :=
    RVM.curl_norm_le_grad hes x
  have hj:= ms_curr_norm_bound (σ:=σ) (g:=fun b z=>s.f b (t,z)) hA hfA hP x
  set J:= (∑ b,|σ.weight b|)*(A*(volume (closedBall (0:Vec) P)).toReal)
  have hj0:0≤J:=by positivity
  have heb:‖deriv (fun r=>s.E (r,x)) t‖≤6*‖fderiv ℝ (fun z=>s.B (t,z)) x‖+J:=by
    have hh:deriv (fun r=>s.E (r,x)) t=curl (fun z=>s.B (t,z)) x-current σ (fun b z=>s.f b (t,z)) x:=by
      have hh:= sub_eq_iff_eq_add.mp eqE
      rw [hh]; abel
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add hcb hj)
  have hbb:‖deriv (fun r=>s.B (r,x)) t‖≤6*‖fderiv ℝ (fun z=>s.E (t,z)) x‖:=by
    have hh:deriv (fun r=>s.B (r,x)) t=-curl (fun z=>s.E (t,z)) x:= eq_neg_of_add_eq_zero_left eqB
    simpa only [hh,norm_neg] using hce
  have hn:= hb x
  constructor
  · have hh:= RVM.full_field_der_bound he
    nlinarith [norm0 (fderiv ℝ (fun z=>s.E (t,z)) x),norm0 (fderiv ℝ (fun z=>s.B (t,z)) x)]
  · have hh:= RVM.full_field_der_bound hm
    nlinarith [norm0 (fderiv ℝ (fun z=>s.E (t,z)) x),norm0 (fderiv ℝ (fun z=>s.B (t,z)) x)]
lemma species_part_lipschitz (hd:Admissible σ d) (b:ι) :
    ∃ A:ℝ,0≤A ∧ ∀ z w,|d.f₀ b z-d.f₀ b w|≤A*‖z-w‖:=by
  obtain ⟨A,hA⟩:= ((hd.1 b).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hd.2.1 b).fderiv ℝ)
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro z w
  have hh:= (convex_univ:Convex ℝ (univ:Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(hd.1 b).differentiable (by simp) z) (C:=max A 0)
    (fun z _=>(hA z).trans (le_max_left A 0)) (mem_univ w) (mem_univ z)
  simpa only [Real.norm_eq_abs] using hh
def sliceDatum (d:Datum ι) (b:ι):RVM.Datum:= ⟨d.f₀ b,d.E₀,d.B₀⟩
lemma SmthClsPrefix.cutoff_slice {s:Solution ι} {U τ V:ℝ} (hs:SmthClsPrefix σ d s U)
    (hτ0:0≤ τ) (hτU:τ < U) (hVτ:V≤ τ) (b:ι) :
    RVM.ClsVBef (sliceDatum d b) (kerSlice σ (msCutoff τ U s) b) V:=by
  have ha:= hs.msCutoff_clsUpTo hτU
  refine ⟨ha.f1 b,(contDiffOn_const (c:=σ.kappa b)).smul ha.E1,(contDiffOn_const (c:=σ.kappa b)).smul ha.B1,
    ?_,trivial,trivial,sourceSlice_cpt ha.compact b,?_,?_,trivial,trivial⟩
  · intro t ht z
    change 0≤ RVM.upperTimeExtend τ U (s.f b) (t,z)
    by_cases htU:t≤ U
    · exact mul0 (RVM.upperTimeCut_nonneg τ U t) (hs.nonnegative t ⟨ht,htU⟩ b z)
    · simp only [RVM.upperTimeExtend,RVM.upperTimeCut_zero hτU (show (τ+U)/2≤ t by linarith),
        zero_smul,le_refl]
  · intro r hr hrV
    refine ⟨fun x v=>?_,trivial⟩
    have h:= (ha.eq r hr (hrV.trans_le hVτ)).1 b x v
    simp only [kerSlice,RVM.cross_smul_right,← smul_add]
    exact h
  · intro z
    exact ((msCutoff_eq hτU hτ0 s).1 b z).trans (hs.initial_f b z)
lemma setIntg_affine_le {g h:ℝ→ ℝ} (hg:Cont g) (hh:Cont h) {c T S:ℝ}
    (hTS:T≤S) (hg0:∀ u∈Icc (0:ℝ) S,0≤g u) (hc:0≤c)
    (hpt:∀ u∈Icc (0:ℝ) T,h u≤c*(1+g u)) :
    (∫ u in Icc (0:ℝ) T,h u)≤c*∫ u in Icc (0:ℝ) S,1+g u:=by
  calc (∫ u in Icc (0:ℝ) T,h u)≤∫ u in Icc (0:ℝ) T,c*(1+g u) :=
        setIntegral_mono_on hh.integrableOn_Icc (continuous_const.mul (continuous_const.add hg)).integrableOn_Icc
          measurableSet_Icc hpt
    _ = c*∫ u in Icc (0:ℝ) T,1+g u:= integral_const_mul _ _
    _≤ c*∫ u in Icc (0:ℝ) S,1+g u:=by
        apply mulLeft _ hc
        apply setIntegral_mono_set (continuous_const.add hg).integrableOn_Icc
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          change 0≤ 1+g u
          linarith [hg0 u hu]
        · exact (Icc_subset_Icc le_rfl hTS).eventuallyLE
lemma msCutoff_dens_eq {s:Solution ι} {τ U t:ℝ} (hτU:τ<U) (htτ:t≤τ) (b:ι) (y z:Vec) :
    RVM.retElecDens (kerSlice σ (msCutoff τ U s) b) t y (y+z) =
      RVM.retElecDens (kerSlice σ s b) t y (y+z) ∧
    RVM.retMagDens (kerSlice σ (msCutoff τ U s) b) t y (y+z) =
      RVM.retMagDens (kerSlice σ s b) t y (y+z):=by
  have hh:= msCutoff_eq hτU ((sub_le_self t (norm0 (y-(y+z)))).trans htτ) s
  have he:RVM.retElecDens (kerSlice σ (msCutoff τ U s) b) t y (y+z) =
      RVM.retElecDens (kerSlice σ s b) t y (y+z):=by
    unfold RVM.retElecDens
    simp only [RVM.coneRadius,kerSlice,hh.1,hh.2.1,hh.2.2]
  exact ⟨he,by simp only [RVM.retMagDens,he]⟩
theorem ms_comp_deriv (m : Bool) (hd:Admissible σ d) (P M H:ℝ) (e:Vec) (i:Fin 3)
    (hM:0≤M) (hH:0≤H) :
    ∃ B K:ℝ,0≤B ∧ 0≤K ∧ ∀ (s:Solution ι) (U t V:ℝ) (x:Vec) (g:ℝ→ ℝ),
      SmthClsPrefix σ d s U→ 0<t→ t<V→ V<U→ U≤H→ Cont g →
      (∀ u∈Icc (0:ℝ) U,0≤g u) →
      (∀ b,∀ u∈Icc (0:ℝ) U,∀ y v,P<‖v‖→ s.f b (u,y,v)=0) →
      (∀ u∈Icc (0:ℝ) U,∀ y,‖s.E (u,y)‖≤M ∧ ‖s.B (u,y)‖≤M) →
      (∀ u∈Icc (0:ℝ) U,∀ y,‖fderiv ℝ (fun z=>s.E (u,z)) y‖+‖fderiv ℝ (fun z=>s.B (u,z)) y‖≤g u) →
      |deriv (fun q:ℝ=>(if m then s.B else s.E) (t,x+q•e) i) 0|≤B+K*(∫ u in Icc (0:ℝ) V,1+g u):=by
  choose Ab hAb hAbl using species_part_lipschitz hd
  choose a ha using fun b=>(hd.1 b).continuous.bounded_above_of_compact_support (hd.2.1 b)
  let Af:= ∑ b,|a b|
  have hAf:0≤Af:= Finset.sum_nonneg fun b _=>abs0 _
  have hfa (b:ι) (z:Phase):|d.f₀ b z|≤Af:=by
    have h1:= ha b z
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i (_:i∈Finset.univ)=>abs0 (a i)) (Finset.mem_univ b)))
  obtain ⟨J,hJ,_,hJb⟩:= datum_bdry_global_jets_hor hd H hH 1
  let J0:= (∑ b,|σ.weight b|)*(Af*(volume (closedBall (0:Vec) P)).toReal)
  have hJ0:0≤J0:=by positivity
  choose Bb Cb Db Kb hBb hCb hDb hKb hslice using fun b=>
    RVM.SharedCone.slice_deriv m P Af (|σ.kappa b| *M) H e i hAf hH
  let c:= (4*Real.pi)⁻¹
  have hc:0≤c:=by positivity
  let Lc:ι→ ℝ:= fun b=>1+2*|σ.kappa b|+|σ.kappa b| *M
  let Gc:ι→ ℝ:= fun b=>1+|σ.kappa b| *(7+J0)
  let X:ι→ ℝ:= fun b=>Bb b+Db b*Real.log (1+Cb b*Ab b)
  let Y:ι→ ℝ:= fun b=>Db b*Lc b+Kb b*Gc b
  have hX (b:ι):0≤X b:= add_nonneg (hBb b) (mul0 (hDb b)
    (Real.log_nonneg (by nlinarith [mul0 (hCb b) (hAb b)])))
  have hY (b:ι):0≤Y b:=by
    have:= abs0 (σ.kappa b); have:= hDb b; have:= hKb b
    dsimp only [Y,Lc,Gc]; positivity
  refine ⟨J*‖e‖+c*∑ b,|σ.weight b| *X b,c*∑ b,|σ.weight b| *Y b,
    add_nonneg (by positivity) (mul0 hc (Finset.sum_nonneg fun b _=>mul0 (abs0 _) (hX b))),
    mul0 hc (Finset.sum_nonneg fun b _=>mul0 (abs0 _) (hY b)),?_⟩
  intro s U t V x g hs ht htV hVU hUH hg hg0 hP hEB hgb
  have hU:0<U:= ht.trans (htV.trans hVU)
  have hV0:0≤V:= ht.le.trans htV.le
  let τ:= (V+U)/2
  have hVτ:V<τ:=by dsimp [τ]; linarith
  have hτU:τ<U:=by dsimp [τ]; linarith
  have hτ0:0≤τ:= hV0.trans hVτ.le
  have htτ:t≤τ:= htV.le.trans hVτ.le
  have ha:= hs.msCutoff_clsUpTo hτU
  have heqa (u:ℝ) (hu:u≤τ):= msCutoff_eq hτU hu s
  have hsub:Icc (0:ℝ) V ⊆ Icc (0:ℝ) U:= Icc_subset_Icc le_rfl hVU.le
  have hfA:∀ b,∀ u∈Icc (0:ℝ) V,∀ y v,|(msCutoff τ U s).f b (u,y,v)|≤Af:=by
    intro b u hu y v
    rw [(heqa u (hu.2.trans hVτ.le)).1]
    exact hs.part_bound_datum hU b (hfa b) u (hsub hu) (y,v)
  have hPa:∀ b,∀ u∈Icc (0:ℝ) V,∀ y v,P<‖v‖→ (msCutoff τ U s).f b (u,y,v)=0:=by
    intro b u hu y v hv
    rw [(heqa u (hu.2.trans hVτ.le)).1]
    exact hP b u (hsub hu) y v hv
  have hfunE (u:ℝ) (hu:u≤τ):(fun z=>(msCutoff τ U s).E (u,z))=(fun z=>s.E (u,z)):= funext (heqa u hu).2.1
  have hfunB (u:ℝ) (hu:u≤τ):(fun z=>(msCutoff τ U s).B (u,z))=(fun z=>s.B (u,z)):= funext (heqa u hu).2.2
  have hsE (r:ℝ) (hr:r∈Icc (0:ℝ) U):CD ℝ ∞ (fun z=>s.E (r,z)) :=
    hs.E_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _=>hr)
  have hsB (r:ℝ) (hr:r∈Icc (0:ℝ) U):CD ℝ ∞ (fun z=>s.B (r,z)) :=
    hs.B_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _=>hr)
  have hEB':∀ b,∀ u∈Icc (0:ℝ) V,∀ y,‖(kerSlice σ (msCutoff τ U s) b).E (u,y)‖≤|σ.kappa b| *M ∧
      ‖(kerSlice σ (msCutoff τ U s) b).B (u,y)‖≤|σ.kappa b| *M:=by
    intro b u hu y
    simp only [kerSlice,normSmul,Real.norm_eq_abs,(heqa u (hu.2.trans hVτ.le)).2.1,
      (heqa u (hu.2.trans hVτ.le)).2.2]
    exact ⟨mulLeft (hEB u (hsub hu) y).1 (abs0 _),
      mulLeft (hEB u (hsub hu) y).2 (abs0 _)⟩
  have hDF':∀ b,∀ u∈Ioc (0:ℝ) V,∀ y,‖fderiv ℝ (kerSlice σ (msCutoff τ U s) b).E (u,y)‖≤|σ.kappa b| *(7*g u+J0) ∧
      ‖fderiv ℝ (kerSlice σ (msCutoff τ U s) b).B (u,y)‖≤|σ.kappa b| *(7*g u+J0):=by
    intro b u hu y
    have huτ:u<τ:= hu.2.trans_lt hVτ
    have hm:= ms_maxwell_full_der_bound (σ:=σ) (s:=(msCutoff τ U s)) (P:=P) (g:=g u) ha.E1 ha.B1 ha.eq hu.1 huτ hAf
      (fun b' y v=>hfA b' u ⟨hu.1.le,hu.2⟩ y v) (fun b' y v hv=>hPa b' u ⟨hu.1.le,hu.2⟩ y v hv)
      (fun y=>by rw [hfunE u huτ.le,hfunB u huτ.le]; exact hgb u (hsub ⟨hu.1.le,hu.2⟩) y) y
    have hdE:= (RVM.field_diffAt_pos ha.E1 hu.1 y).hasFDerivAt.const_smul (σ.kappa b)
    have hdB:= (RVM.field_diffAt_pos ha.B1 hu.1 y).hasFDerivAt.const_smul (σ.kappa b)
    change ‖fderiv ℝ (fun p=>σ.kappa b•(msCutoff τ U s).E p) (u,y)‖≤_ ∧ ‖fderiv ℝ (fun p=>σ.kappa b•(msCutoff τ U s).B p) (u,y)‖≤_
    rw [show fderiv ℝ (fun p=>σ.kappa b•(msCutoff τ U s).E p) (u,y) = σ.kappa b•fderiv ℝ (msCutoff τ U s).E (u,y) from hdE.fderiv,
      show fderiv ℝ (fun p=>σ.kappa b•(msCutoff τ U s).B p) (u,y) = σ.kappa b•fderiv ℝ (msCutoff τ U s).B (u,y) from hdB.fderiv,
      normSmul,normSmul,Real.norm_eq_abs]
    exact ⟨mulLeft hm.1 (abs0 _),mulLeft hm.2 (abs0 _)⟩
  have hfN:∀ b,∀ u∈Icc (0:ℝ) V,∀ y v,‖fderiv ℝ (fun z=>(kerSlice σ (msCutoff τ U s) b).f (u,z,v)) y‖≤
      Ab b*Real.exp (∫ r in 0..V,1+2*(|σ.kappa b| *g r)+|σ.kappa b| *M):=by
    intro b
    apply RVM.part_grad_volterra_bef_vb (g:=fun r=>|σ.kappa b| *g r) (hs.cutoff_slice hτ0 hτU hVτ.le b) hV0 le_rfl (hAb b)
      (mul0 (abs0 _) hM) (hAbl b) ((continuous_const.mul hg).continuousOn)
      (fun r hr=>mul0 (abs0 _) (hg0 r (hsub hr)))
      (fun r hr y=>(hEB' b r hr y).2)
    · intro r hr y z
      change ‖σ.kappa b•(msCutoff τ U s).E (r,z)-σ.kappa b•(msCutoff τ U s).E (r,y)‖≤|σ.kappa b| *g r*‖z-y‖
      rw [(heqa r (hr.2.trans hVτ.le)).2.1,(heqa r (hr.2.trans hVτ.le)).2.1,←smul_sub,normSmul,
        Real.norm_eq_abs,mul_assoc]
      apply mulLeft _ (abs0 _)
      apply RVM.sp_field_lipschitz_of_grad ((hsE r (hsub hr)).differentiable (by simp))
      intro w
      exact (le_add_of_nonneg_right (norm0 _)).trans (hgb r (hsub hr) w)
    · intro r hr y z
      change ‖σ.kappa b•(msCutoff τ U s).B (r,z)-σ.kappa b•(msCutoff τ U s).B (r,y)‖≤|σ.kappa b| *g r*‖z-y‖
      rw [(heqa r (hr.2.trans hVτ.le)).2.2,(heqa r (hr.2.trans hVτ.le)).2.2,←smul_sub,normSmul,
        Real.norm_eq_abs,mul_assoc]
      apply mulLeft _ (abs0 _)
      apply RVM.sp_field_lipschitz_of_grad ((hsB r (hsub hr)).differentiable (by simp))
      intro w
      exact (le_add_of_nonneg_left (norm0 _)).trans (hgb r (hsub hr) w)
  have hgk (b:ι):Cont (fun u=>|σ.kappa b| *(7*g u+J0)):=by fun_prop
  choose L hL hLb using fun b=>hslice b (kerSlice σ (msCutoff τ U s) b) V t
    (Ab b*Real.exp (∫ r in 0..V,1+2*(|σ.kappa b| *g r)+|σ.kappa b| *M)) x
    (fun u=>|σ.kappa b| *(7*g u+J0)) (ha.f1 b) ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1)
    ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1) (sourceSlice_cpt ha.compact b)
    (hs.cutoff_slice hτ0 hτU hVτ.le b).2.2.2.2.2.2.2.1 ht htV (hVU.le.trans hUH)
    (mul0 (hAb b) (Real.exp_pos _).le) (hgk b)
    (fun u hu=>mul0 (abs0 _) (by linarith [hg0 u (hsub hu)]))
    (hfA b) (hPa b) (hEB' b) (hDF' b) (hfN b)
  let bd:= (if m then msMagBdryField else msElecBdryField) σ (msDatumBdrySol d) t
  have Hb:=hJb t ⟨ht,(htV.trans hVU).le.trans hUH⟩
  have hboundary : CD ℝ ∞ bd := by cases m <;> first | exact Hb.1.1 | exact Hb.1.2
  have hbd:= RVM.hasDerivAt_vec_comp_line (x:=x) (e:=e) i (hboundary.differentiable (by simp)).differentiableAt
  have hbd_bound:|fderiv ℝ bd x e i|≤J*‖e‖:=by
    apply (RVM.norm_coordinate_le _ i).trans
    apply (ContinuousLinearMap.le_opNorm _ e).trans
    apply mulRight _ (norm0 e)
    cases m <;> first | simpa only [bd,norm_iteratedFDeriv_one,Bool.false_eq_true,if_false,if_true,reduceCtorEq] using (Hb.2 x).1 | simpa only [bd,norm_iteratedFDeriv_one,Bool.false_eq_true,if_false,if_true,reduceCtorEq] using (Hb.2 x).2
  have hproj:∀ (F:Vec→ Vec) (hF:IntegrableOn F (ball (0:Vec) t)),
      (∫ z in ball (0:Vec) t,F z) i = ∫ z in ball (0:Vec) t,F z i:= fun F hF=>
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hF).symm
  have hrep:(fun q:ℝ=>(if m then s.B else s.E) (t,x+q•e) i)=fun q:ℝ=>bd (x+q•e) i+∑ b,σ.weight b*(c*
      ∫ z in ball (0:Vec) t,RVM.SharedCone.rho m (kerSlice σ (msCutoff τ U s) b) t (x+q•e) ((x+q•e)+z) i):=by
    funext q
    have hv:= hs.ms_phys_vectors ht (htV.trans hVU) (x+q•e)
    cases m
    · have hh:= congrArg (fun w:Vec=>w i) hv.1
      simp only [PiLp.add_apply,vec_finsum_apply,PiLp.smul_apply,smulMul] at hh
      simp only [Bool.false_eq_true,if_false,if_true,reduceCtorEq]  
      rw [hh]
      congr 1
      refine Finset.sum_congr rfl fun b _=>?_
      congr 2
      rw [hproj _ (hv.2.2.1 b)]
      congr 1
      funext z
      simp only [RVM.SharedCone.rho,Bool.false_eq_true,if_false,if_true,reduceCtorEq]
      rw [(msCutoff_dens_eq (σ:=σ) hτU htτ b (x+q•e) z).1]
    · have hh:= congrArg (fun w:Vec=>w i) hv.2.1
      simp only [PiLp.add_apply,vec_finsum_apply,PiLp.smul_apply,smulMul] at hh
      simp only [Bool.false_eq_true,if_false,if_true,reduceCtorEq]  
      rw [hh]
      congr 1
      refine Finset.sum_congr rfl fun b _=>?_
      congr 2
      rw [hproj _ (hv.2.2.2 b)]
      congr 1
      funext z
      simp only [RVM.SharedCone.rho,Bool.false_eq_true,if_false,if_true,reduceCtorEq]
      rw [(msCutoff_dens_eq (σ:=σ) hτU htτ b (x+q•e) z).2]
  have htot:HasDerivAt (fun q:ℝ=>bd (x+q•e) i+∑ b,σ.weight b*(c*
      ∫ z in ball (0:Vec) t,RVM.SharedCone.rho m (kerSlice σ (msCutoff τ U s) b) t (x+q•e) ((x+q•e)+z) i))
      (fderiv ℝ bd x e i+∑ b,σ.weight b*(c*L b)) 0 :=
    hbd.add (HasDerivAt.fun_sum (u:=Finset.univ) (fun b _=>((hL b).const_mul c).const_mul (σ.weight b)))
  rw [hrep,htot.deriv]
  let IV:= ∫ u in Icc (0:ℝ) V,1+g u
  have hIV:0≤IV:= setIntegral_nonneg measurableSet_Icc (fun u hu=>by linarith [hg0 u (hsub hu)])
  have hper (b:ι):|L b|≤X b+Y b*IV:=by
    have hI0:0≤∫ r in 0..V,1+2*(|σ.kappa b| *g r)+|σ.kappa b| *M :=
      intervalIntegral.integral_nonneg hV0 (fun r hr=>by
        have:= hg0 r (hsub hr); have:= abs0 (σ.kappa b); positivity)
    have hlog:= RVM.log_one_add_mul_exp_le (hCb b) (hAb b) hI0
    have hIl:(∫ r in 0..V,1+2*(|σ.kappa b| *g r)+|σ.kappa b| *M)≤Lc b*IV:=by
      rw [intervalIntegral.integral_of_le hV0,←integral_Icc_eq_integral_Ioc]
      apply setIntg_affine_le hg (by fun_prop) le_rfl (fun u hu=>hg0 u (hsub hu))
        (by have:= abs0 (σ.kappa b); dsimp only [Lc]; positivity)
      intro u hu
      have h1:= hg0 u (hsub hu); have h2:= abs0 (σ.kappa b)
      dsimp only [Lc]; nlinarith [mul0 h2 h1,mul0 (mul0 h2 hM) h1]
    have hIg:(∫ u in Icc (0:ℝ) t,1+|σ.kappa b| *(7*g u+J0))≤Gc b*IV:=by
      apply setIntg_affine_le hg (by fun_prop) htV.le (fun u hu=>hg0 u (hsub hu))
        (by have:= abs0 (σ.kappa b); dsimp only [Gc]; positivity)
      intro u hu
      have h1:= hg0 u (hsub ⟨hu.1,hu.2.trans htV.le⟩); have h2:= abs0 (σ.kappa b)
      dsimp only [Gc]; nlinarith [mul0 h2 h1,mul0 (mul0 h2 hJ0) h1]
    have hh:= hLb b
    dsimp only [X,Y]
    nlinarith [mulLeft hlog (hDb b),mulLeft hIl (hDb b),
      mulLeft hIg (hKb b)]
  have hsum:|∑ b,σ.weight b*(c*L b)|≤c*(∑ b,|σ.weight b| *X b)+(c*∑ b,|σ.weight b| *Y b)*IV:=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b,|σ.weight b*(c*L b)|≤ ∑ b,|σ.weight b| *(c*(X b+Y b*IV)):=by
          refine Finset.sum_le_sum fun b _=>?_
          rw [abs_mul,abs_mul,abs_of_nonneg hc]
          exact mulLeft (mulLeft (hper b) hc) (abs0 _)
      _ = c*(∑ b,|σ.weight b| *X b)+(c*∑ b,|σ.weight b| *Y b)*IV:=by
          rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun b _=>by ring)
  calc |fderiv ℝ bd x e i+∑ b,σ.weight b*(c*L b)|≤ |fderiv ℝ bd x e i|+|∑ b,σ.weight b*(c*L b)| :=
        abs_add_le _ _
    _≤ J*‖e‖+(c*(∑ b,|σ.weight b| *X b)+(c*∑ b,|σ.weight b| *Y b)*IV):= add_le_add hbd_bound hsum
    _ = _:=by ring
lemma ms_fields_grad_comp (hd:Admissible σ d) (P M H:ℝ) (e:Vec) (i:Fin 3)
    (hM:0≤M) (hH:0≤H) :
    ∃ B K:ℝ,0≤B ∧ 0≤K ∧ ∀ (s:Solution ι) (U t:ℝ) (x:Vec) (g:ℝ→ ℝ),
      SmthClsPrefix σ d s U→ 0<t→ t<U→ U≤H→ Cont g →
      (∀ u∈Icc (0:ℝ) U,0≤g u) →
      (∀ b,∀ u∈Icc (0:ℝ) U,∀ y v,P<‖v‖→ s.f b (u,y,v)=0) →
      (∀ u∈Icc (0:ℝ) U,∀ y,‖s.E (u,y)‖≤M ∧ ‖s.B (u,y)‖≤M) →
      (∀ u∈Icc (0:ℝ) U,∀ y,‖fderiv ℝ (fun z=>s.E (u,z)) y‖+‖fderiv ℝ (fun z=>s.B (u,z)) y‖≤g u) →
      |deriv (fun q:ℝ=>s.E (t,x+q•e) i) 0|+|deriv (fun q:ℝ=>s.B (t,x+q•e) i) 0|≤
        B+K*(∫ u in Icc (0:ℝ) t,1+g u):=by
  obtain ⟨B,K,hB,hK,hE⟩:= ms_comp_deriv false hd P M H e i hM hH
  obtain ⟨D,L,hD,hL,hB'⟩:= ms_comp_deriv true hd P M H e i hM hH
  refine ⟨B+D,K+L,add_nonneg hB hD,add_nonneg hK hL,?_⟩
  intro s U t x g hs ht htU hUH hg hg0 hP hEB hgb
  have hin:∀ V∈Ioo t U,|deriv (fun q:ℝ=>s.E (t,x+q•e) i) 0|+|deriv (fun q:ℝ=>s.B (t,x+q•e) i) 0|≤
      (B+D)+(K+L)*(∫ u in Icc (0:ℝ) V,1+g u):=by
    intro V hV
    have he:= hE s U t V x g hs ht hV.1 hV.2 hUH hg hg0 hP hEB hgb
    have hb:= hB' s U t V x g hs ht hV.1 hV.2 hUH hg hg0 hP hEB hgb
    simp only [Bool.false_eq_true,if_false,if_true,reduceCtorEq] at he hb
    linarith
  have hc:ContOn (fun V=>(B+D)+(K+L)*(∫ u in Icc (0:ℝ) V,1+g u)) (Icc (0:ℝ) U) :=
    continuousOn_const.add (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_Icc
      ((continuous_const.add hg).continuousOn.integrableOn_compact isCompact_Icc)))
  apply le_on_closure hin continuousOn_const
  · rw [_root_.closure_Ioo htU.ne]
    exact hc.mono (fun V hV=>⟨ht.le.trans hV.1,hV.2⟩)
  · simp only [_root_.closure_Ioo htU.ne,mem_Icc,le_refl,htU.le,and_self]
theorem ms_prefix_sp_grad_volterra (hd:Admissible σ d) (P M H:ℝ) (hM:0≤M) (hH:0≤H) :
    ∃ B K:ℝ,0≤B ∧ 0≤K ∧
    ∀ (s:Solution ι) (U:ℝ),BoundedClsPrefix σ d s U→ 0<U→ U≤H →
      (∀ b,∀ u∈Icc (0:ℝ) U,∀ y v,P<‖v‖→ s.f b (u,y,v)=0) →
      (∀ u∈Icc (0:ℝ) U,∀ y,‖s.E (u,y)‖≤M ∧ ‖s.B (u,y)‖≤M) →
      ∀ g:ℝ→ ℝ,Cont g →
      (∀ u∈Icc (0:ℝ) U,∀ y,
        ‖fderiv ℝ (fun z=>s.E (u,z)) y‖+‖fderiv ℝ (fun z=>s.B (u,z)) y‖≤g u) →
      ∀ t∈Icc (0:ℝ) U,∀ x,
        ‖fderiv ℝ (fun z=>s.E (t,z)) x‖+‖fderiv ℝ (fun z=>s.B (t,z)) x‖≤
          B+K*(∫ u in Icc (0:ℝ) t,1+g u):=by
  choose B K hB hK hb using fun i j:Fin 3=>
    ms_fields_grad_comp hd P M H (RVM.basis j) i hM hH
  let D:= ∑ i:Fin 3,∑ j:Fin 3,B i j
  let L:= ∑ i:Fin 3,∑ j:Fin 3,K i j
  have hD:0≤D:= Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hB i j))
  have hL:0≤L:= Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hK i j))
  refine ⟨18*D,18*L,by positivity,by positivity,?_⟩
  intro s U hs hU hUH hP hEB g hg hgb
  have hg0:∀ u∈Icc (0:ℝ) U,0≤g u:= fun u hu=>
    (add_nonneg (norm0 _) (norm0 _)).trans (hgb u hu 0)
  have hinterior:∀ t∈Ioo (0:ℝ) U,∀ x,
      ‖fderiv ℝ (fun z=>s.E (t,z)) x‖+‖fderiv ℝ (fun z=>s.B (t,z)) x‖≤
        18*D+18*L*(∫ u in Icc (0:ℝ) t,1+g u):=by
    intro t ht x
    let I:= ∫ u in Icc (0:ℝ) t,1+g u
    have hI:0≤I:=by
      apply setIntegral_nonneg measurableSet_Icc
      intro u hu
      linarith [hg0 u ⟨hu.1,hu.2.trans ht.2.le⟩]
    have hcomp (i j:Fin 3) :
        |fderiv ℝ (fun z=>s.E (t,z)) x (RVM.basis j) i|+
        |fderiv ℝ (fun z=>s.B (t,z)) x (RVM.basis j) i|≤D+L*I:=by
      have hh:= hb i j s U t x g hs.classical ht.1 ht.2 hUH hg hg0 hP hEB hgb
      rw [(RVM.hasDerivAt_vec_comp_line i ((hs.E_jets.1.1 t ⟨ht.1.le,ht.2.le⟩).differentiable (by simp)).differentiableAt).deriv,
        (RVM.hasDerivAt_vec_comp_line i ((hs.B_jets.1.1 t ⟨ht.1.le,ht.2.le⟩).differentiable (by simp)).differentiableAt).deriv] at hh
      exact hh.trans (add_le_add (RVM.comp_le_double_sum hB i j)
        (mulRight (RVM.comp_le_double_sum hK i j) hI))
    have hC:0≤D+L*I:=by positivity
    have hEn:= RVM.norm_clm_le_nine_comps (fderiv ℝ (fun z=>s.E (t,z)) x) hC
      (fun i j=>(le_add_of_nonneg_right (abs0 _)).trans (hcomp i j))
    have hBn:= RVM.norm_clm_le_nine_comps (fderiv ℝ (fun z=>s.B (t,z)) x) hC
      (fun i j=>(le_add_of_nonneg_left (abs0 _)).trans (hcomp i j))
    nlinarith
  intro t ht x
  have hEc:ContOn (fun r=>‖fderiv ℝ (fun z=>s.E (r,z)) x‖) (Icc (0:ℝ) U):=by
    simpa only [Function.comp_def,id_eq,norm_iteratedFDeriv_one] using ((hs.E_jets.1.2 1).comp
      ((continuous_id.prodMk (cConst (y:=x))).continuousOn (s:=Icc (0:ℝ) U)) (fun r hr=>hr)).norm
  have hBc:ContOn (fun r=>‖fderiv ℝ (fun z=>s.B (r,z)) x‖) (Icc (0:ℝ) U):=by
    simpa only [Function.comp_def,id_eq,norm_iteratedFDeriv_one] using ((hs.B_jets.1.2 1).comp
      ((continuous_id.prodMk (cConst (y:=x))).continuousOn (s:=Icc (0:ℝ) U)) (fun r hr=>hr)).norm
  have hgc:ContOn (fun r=>18*D+18*L*(∫ u in Icc (0:ℝ) r,1+g u)) (Icc (0:ℝ) U) :=
    continuousOn_const.add (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_Icc
      ((continuous_const.add hg).continuousOn.integrableOn_compact isCompact_Icc)))
  apply le_on_closure (fun r hr=>hinterior r hr x)
  · rw [_root_.closure_Ioo hU.ne]
    intro r hr
    exact (hEc r hr).add (hBc r hr)
  · simpa only [_root_.closure_Ioo hU.ne] using hgc
  · simpa only [_root_.closure_Ioo hU.ne] using ht
end
end OAI.RVMS
end
/- Modified for closed-slab spatial derivatives. Adapted from OpenAI openai/math@3344da5,Apache-2.0. -/
namespace Endpoint
variable {V W:Type} [NormGroup V] [NSpace ℝ V] [NormGroup W] [NSpace ℝ W] {T:ℝ}
lemma smoothJets {F:ℝ×V→ W} (h:CDOn ℝ ∞ F {p | p.1∈Icc 0 T}) (k:ℕ) :
 CDOn ℝ ∞ (fun p:ℝ×V=>iterD ℝ k (fun y=>F (p.1,y)) p.2) {p | p.1∈Icc 0 T}:=by
  induction k with
  | zero=>simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using
      (continuousMultilinearCurryFin0 ℝ V W).symm.contDiff.comp_contDiffOn h
  | succ k ih=>
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    change CDOn ℝ ∞ (_ ∘ (fun p:ℝ×V=>fderiv ℝ (iterD ℝ k (fun y=>F (p.1,y))) p.2)) _
    let e:(V →L[ℝ] (V [×k]→L[ℝ] W)) ≃ₗᵢ[ℝ] (V [×(k+1)]→L[ℝ] W):= (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (k+1)=>V) W).symm
    refine (show CD ℝ ∞ e from by fun_prop).comp_contDiffOn ?_
    intro p hp
    let g:= fun (p:ℝ×V) (y:V)=>iterD ℝ k (fun z=>F (p.1,z)) y
    have hg:CDOn ℝ ∞ (Function.uncurry g) ({p:ℝ×V | p.1∈Icc 0 T} ×ˢ (univ:Set V)) :=
      ih.comp (contDiff_fst.fst.prodMk cdSnd).contDiffOn (fun _ hx=>hx.1)
    simpa only [fderivWithin_univ] using (hg (p,p.2) ⟨hp,mem_univ _⟩:ContDiffWithinAt ℝ ∞ _ _ (p,p.2)).fderivWithin (g:=Prod.snd) contDiff_snd.contDiffWithinAt uniqueDiffOn_univ (by simp) hp (fun _ _=>mem_univ _)
lemma slab {F:ℝ×V→ W} (h:CDOn ℝ ∞ F {p | p.1∈Icc 0 T}):OAI.RVM.SplySmthSlab T F :=
 ⟨fun _ ht=>h.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _=>ht),fun k=>(smoothJets h k).continuousOn⟩
lemma cptJets {F:ℝ×V→ W} (h:CDOn ℝ ∞ F {p | p.1∈Icc 0 T}) {K:Set V} (hK:IsCompact K) (hs:∀ t∈Icc 0 T,tsupport (fun y=>F (t,y)) ⊆ K):OAI.RVM.BoundedSplySmthSlab T F:=by
  refine ⟨slab h,fun k=>?_⟩
  obtain ⟨C,hC⟩:= ((isCompact_Icc.prod hK).image_of_continuousOn (((slab h).2 k).mono (fun _ hx=>hx.1))).isBounded.exists_norm_le
  refine ⟨max 0 C,le_max_left _ _,fun t ht x=>?_⟩
  by_cases hx:x∈K
  · exact (hC _ ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)
  · have hz:iterD ℝ k (fun y=>F (t,y)) x = 0:=by
      by_contra hn
      exact hx (hs t ht (support_iteratedFDeriv_subset k hn))
    simp [hz]
end Endpoint
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set MeasureTheory
namespace Endpoint
end Endpoint
end
/- Credit: @my-other-github-account. Exponentially weighted Volterra comparison. -/
open Set MeasureTheory Filter
open scoped Topology
namespace Endpoint
lemma weighted {α : Type*} (D C H : ℝ) (hD : 0≤D) (hC : 0≤C) :
    ∃ Z : ℝ, 0≤Z ∧ ∀ (U : ℝ), U≤H → ∀ (u : ℝ → α → ℝ),
      (∃ L : ℝ, 0≤L ∧ ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤L) →
      (∀ g : ℝ → ℝ, Continuous g →
        (∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤g t) →
        ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r)) →
      ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤Z := by
  let a := 2*C+1
  let e := fun t : ℝ => Real.exp (a*t)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : Continuous e := by dsimp [e]; fun_prop
  have he1 {t : ℝ} (ht : 0≤t) : 1≤e t := Real.one_le_exp (mul_nonneg ha ht)
  have integ {t : ℝ} (ht : 0≤t) : a*(∫ r in Icc (0:ℝ) t, e r)=e t-1 := by
    rw [←integral_const_mul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht]
    have deriv (r : ℝ) : HasDerivAt e (a*e r) r := by
      simpa [e,Function.comp_def,mul_comm] using (Real.hasDerivAt_exp (a*r)).comp r ((hasDerivAt_id r).const_mul a)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => deriv r) ((continuous_const.mul he).intervalIntegrable 0 t)]
    simp [e]
  let B := 2*D+1
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B*e H,mul_nonneg hB (Real.exp_pos _).le,?_⟩
  intro U hUH u ⟨L,hL,hb⟩ hv
  let q (n : ℕ) := L*(1/2:ℝ)^n
  have hind (n : ℕ) : ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤(B+q n)*e t := by
    induction n with
    | zero =>
      intro t ht x
      exact (hb t ht x).trans (by simp only [q,pow_zero,mul_one]; nlinarith [mul_le_mul_of_nonneg_left (he1 ht.1) (add_nonneg hB hL)])
    | succ n ih =>
      intro t ht x
      have hh := hv _ (continuous_const.mul he) ih t ht x
      change u t x ≤ D+C*(∫ r in Icc (0:ℝ) t,1+(B+q n)*e r) at hh
      have hq : 0≤q n := by dsimp [q]; positivity
      have hle := setIntegral_mono_on (μ:=volume) (s:=Icc (0:ℝ) t) (f:=fun r=>1+(B+q n)*e r) (g:=fun r=>(1+B+q n)*e r) (by apply ContinuousOn.integrableOn_compact isCompact_Icc; fun_prop) (by apply ContinuousOn.integrableOn_compact isCompact_Icc; fun_prop) measurableSet_Icc (fun r hr => by nlinarith [he1 hr.1])
      rw [integral_const_mul] at hle
      have hi : 0≤∫ r in Icc (0:ℝ) t,e r := setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
      have h := integ ht.1
      have h2 : 2*C*(∫ r in Icc (0:ℝ) t,e r)≤e t-1 := by dsimp [a] at h; nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤1+B+q n by linarith)
      have h4 := mul_le_mul_of_nonneg_left hle hC
      have h5 := he1 ht.1
      dsimp only [B] at *
      simp only [q,pow_succ] at *
      nlinarith [mul_nonneg hD (sub_nonneg.mpr h5)]
  intro t ht x
  have hh : Tendsto (fun n=>(B+q n)*e t) atTop (𝓝 (B*e t)) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).const_mul L
    simpa [q] using (tendsto_const_nhds.add h).mul_const (e t)
  exact (ge_of_tendsto hh (Eventually.of_forall fun n=>hind n t ht x)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hUH) ha)) hB)
end Endpoint

open Set MeasureTheory
open scoped ContDiff
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
namespace FieldCut
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  ∀ d, Admissible P d → ∀ H R : ℝ, 0≤H → ∃ M≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → ∀ t∈Icc 0 U, ∀ x, ‖s.E (t,x)‖≤M ∧ ‖s.B (t,x)‖≤M
def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  let grad := fun (s : Solution ι) (t : ℝ) (x : Vec) => ‖fderiv ℝ (fun y => s.E (t,y)) x‖ + ‖fderiv ℝ (fun y => s.B (t,y)) x‖
  ∀ d, Admissible P d → ∀ H R M : ℝ, 0≤H → 0≤M → ∃ B K : ℝ, 0≤B ∧ 0≤K ∧ ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → (∀ t∈Icc 0 U, ∀ x, ‖s.E (t,x)‖≤M ∧ ‖s.B (t,x)‖≤M) → ∀ g : ℝ → ℝ, Continuous g → (∀ t∈Icc 0 U, ∀ x, grad s t x≤g t) → ∀ t∈Icc 0 U, ∀ x, grad s t x≤B+K*(∫ r in Icc (0:ℝ) t, 1+g r)
end FieldCut
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace
namespace OAI.RVM
lemma physical_integral_bound {A P C r : ℝ} {n E B : Vec} {f : Vec → ℝ}
    (hA : 0≤A)
    (hbound : ∀ v : Vec, ‖v‖≤P →
      ‖(1-dot n (velocity v)) • physElecKer r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤C/r^2)
    (hf : ∀ v, |f v|≤A) (hs : ∀ v, P<‖v‖ → f v=0) :
    ‖∫ v : Vec, (f v*(1-dot n (velocity v))) • physElecKer r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤
      (A*C*volume.real (closedBall (0:Vec) P))/r^2 := by
  let g : Vec → Vec := fun v => (f v*(1-dot n (velocity v))) • physElecKer r n (velocity v)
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
lemma uniform_normalised_physical_kernel_horizon (P L H : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Icc (0:ℝ) H, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ E B : Vec, ‖E‖≤L → ‖B‖≤L →
      ‖(1-dot n (velocity v)) • normlisedElecKer r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤C := by
  let K : Set (ℝ × Vec × Vec × Vec × Vec) :=
    Icc 0 H ×ˢ sphere (0:Vec) 1 ×ˢ closedBall (0:Vec) P ×ˢ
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
  have hu := (contDiff_vel (k:=1)).continuous.comp hv
  have ha : Continuous (fun p => fderiv ℝ velocity (v p) (E p+cross (velocity (v p)) (B p))) :=
    (((contDiff_vel (k:=1)).continuous_fderiv (by simp)).comp hv).clm_apply
      (hE.add ((contDiff_cross (k:=1)).continuous.comp (hu.prodMk hB)))
  have hd : Continuous (fun p => 1-dot (n p) (velocity (v p))) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hn.prodMk hu))
  have hk := hd.continuousOn.smul (contOn_normlisedElecKer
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
lemma normalisedElectricKernel_affine_acceleration (r : ℝ) (n u b : Vec) (a : ℝ) :
    normlisedElecKer r n u (a • b)=
      (1-a) • normlisedElecKer r n u 0 + a • normlisedElecKer r n u b := by
  ext i
  simp only [normlisedElecKer,dot_smul_right,dot_zero_right_rvm,zero_smul,
    smul_zero,sub_zero,add_zero,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring
lemma uniform_normalised_physical_kernel_affine (P H : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Icc (0:ℝ) H, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ E B : Vec,
      ‖(1-dot n (velocity v)) • normlisedElecKer r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤C*(1+‖E‖+‖B‖) := by
  obtain ⟨C,hC,hb⟩ := uniform_normalised_physical_kernel_horizon P 1 H
  refine ⟨2*C,by positivity,?_⟩
  intro r hr n hn v hv E B
  let L : ℝ := 1+‖E‖+‖B‖
  have hL : 1≤L := by dsimp [L]; linarith [norm_nonneg E,norm_nonneg B]
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hE : ‖L⁻¹ • E‖≤1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0)]
    exact (inv_mul_le_one₀ hL0).mpr (by dsimp [L]; linarith [norm_nonneg E,norm_nonneg B])
  have hB : ‖L⁻¹ • B‖≤1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0)]
    exact (inv_mul_le_one₀ hL0).mpr (by dsimp [L]; linarith [norm_nonneg E,norm_nonneg B])
  have hsmall := hb r hr n hn v hv (L⁻¹ • E) (L⁻¹ • B) hE hB
  have hzero := hb r hr n hn v hv 0 0 (by simp) (by simp)
  let b := fderiv ℝ velocity v (L⁻¹ • E+cross (velocity v) (L⁻¹ • B))
  have hacc : fderiv ℝ velocity v (E+cross (velocity v) B)=L • b := by
    dsimp [b]
    rw [← map_smul,smul_add,cross_smul_right,smul_smul,smul_smul,
      mul_inv_cancel₀ hL0.ne',one_smul,one_smul]
  rw [hacc,normalisedElectricKernel_affine_acceleration,smul_add,
    smul_comm (1-dot n (velocity v)) (1-L),smul_comm (1-dot n (velocity v)) L]
  have hz : ‖(1-dot n (velocity v)) • normlisedElecKer r n (velocity v) 0‖≤C := by
    have hc0 : cross (velocity v) 0=0 := (crossCLM (velocity v)).map_zero
    simpa only [hc0,add_zero,map_zero] using hzero
  calc
    _ ≤ ‖(1-L) • ((1-dot n (velocity v)) • normlisedElecKer r n (velocity v) 0)‖ +
      ‖L • ((1-dot n (velocity v)) • normlisedElecKer r n (velocity v) b)‖ := norm_add_le _ _
    _ = (L-1)*‖(1-dot n (velocity v)) • normlisedElecKer r n (velocity v) 0‖ +
      L*‖(1-dot n (velocity v)) • normlisedElecKer r n (velocity v) b‖ := by
        simp only [norm_smul,Real.norm_eq_abs,
          abs_of_nonpos (by linarith : 1-L≤0),abs_of_pos hL0]; ring
    _ ≤ (L-1)*C+L*C := add_le_add (mul_le_mul_of_nonneg_left hz (by linarith))
      (mul_le_mul_of_nonneg_left hsmall hL0.le)
    _ ≤ (2*C)*(1+‖E‖+‖B‖) := by change _≤(2*C)*L; nlinarith
lemma uniform_physical_kernel_affine (P H : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) H, ∀ n : Vec, ‖n‖=1 →
      ∀ v : Vec, ‖v‖≤P → ∀ E B : Vec,
      ‖(1-dot n (velocity v)) • physElecKer r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤C*(1+‖E‖+‖B‖)/r^2 := by
  obtain ⟨C,hC,hb⟩ := uniform_normalised_physical_kernel_affine P H
  refine ⟨C,hC,?_⟩
  intro r hr n hn v hv E B
  have hh := hb r ⟨hr.1.le,hr.2⟩ n hn v hv E B
  rw [normlisedElecKer_eq hr.1.ne',smul_comm (1-dot n (velocity v)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] at hh
  exact (le_div_iff₀ (sq_pos_of_pos hr.1)).mpr (by simpa only [mul_comm] using hh)
lemma uniform_retarded_density_affine (A P H : ℝ) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ (s : Solution) (U : ℝ), U≤H →
      (∀ t∈Icc 0 U, ∀ z, |s.f (t,z)|≤A) →
      (∀ t∈Icc 0 U, ∀ x v, P<‖v‖ → s.f (t,x,v)=0) →
      ∀ t∈Icc 0 U, ∀ (x z : Vec), 0<‖z‖ → ‖z‖≤t →
        ‖retElecDens s t x (x+z)‖≤
          C*(1+‖s.E (t-‖z‖,x+z)‖+‖s.B (t-‖z‖,x+z)‖)/‖z‖^2 ∧
        ‖retMagDens s t x (x+z)‖≤
          C*(1+‖s.E (t-‖z‖,x+z)‖+‖s.B (t-‖z‖,x+z)‖)/‖z‖^2 := by
  obtain ⟨K,hK,hk⟩ := uniform_physical_kernel_affine P H
  refine ⟨A*K*volume.real (closedBall (0:Vec) P),by positivity,?_⟩
  intro s U hUH hf hs t ht x z hz hzt
  have htime : t-‖z‖∈Icc 0 U := ⟨by linarith,by linarith [ht.2,norm_nonneg z]⟩
  have hxy : x≠x+z := by
    intro he
    have hh : z=0 := add_left_cancel (show x+z=x+0 by simpa using he.symm)
    exact (norm_pos_iff.mp hz) hh
  have he : ‖retElecDens s t x (x+z)‖≤
      (A*K*volume.real (closedBall (0:Vec) P))*(1+‖s.E (t-‖z‖,x+z)‖+‖s.B (t-‖z‖,x+z)‖)/‖z‖^2 := by
    unfold retElecDens
    rw [crad_add]
    exact (physical_integral_bound hA
      (fun u hu => hk ‖z‖ ⟨hz,hzt.trans (ht.2.trans hUH)⟩ _ (coneDir_norm hxy) u hu _ _)
      (fun u => hf _ htime _) (fun u hu => hs _ htime _ u hu)).trans_eq (by ring)
  refine ⟨he,?_⟩
  exact (norm_cross_le _ _).trans (by simpa only [coneDir_norm hxy,one_mul] using he)
end OAI.RVM
namespace OAI.RVMS
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
lemma signed_kernel_sum_bound {w C : ι → ℝ} {I : ι → Vec} {J : ℝ}
    (hI : ∀ b, ‖I b‖≤(4*Real.pi)*C b*J) :
    ‖∑ b, w b • ((4*Real.pi)⁻¹ • I b)‖≤(∑ b, |w b| *C b)*J := by
  have hp : 0<4*Real.pi := by positivity
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  calc |w b| *((4*Real.pi)⁻¹*‖I b‖)≤|w b| *((4*Real.pi)⁻¹*((4*Real.pi)*C b*J)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hI b) (by positivity)) (abs_nonneg _)
    _ = |w b| *C b*J := by field_simp
theorem ms_prefix_field_volterra (hd : Admissible σ d) (P H : ℝ) (hH : 0≤H) :
    ∃ D C : ℝ, 0≤D ∧ 0≤C ∧ ∀ (U : ℝ), 0<U → U≤H → ∀ (s : Solution ι),
      SmthClsPrefix σ d s U →
      (∀ b, ∀ t∈Icc (0:ℝ) U, ∀ x v, P<‖v‖ → s.f b (t,x,v)=0) →
      ∀ g : ℝ → ℝ, Continuous g →
        (∀ t∈Icc (0:ℝ) U, ∀ x, ‖s.E (t,x)‖+‖s.B (t,x)‖≤g t) →
        ∀ t∈Icc (0:ℝ) U, ∀ x,
          ‖s.E (t,x)‖+‖s.B (t,x)‖≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r) := by
  choose a ha using fun b => (hd.1 b).continuous.bounded_above_of_compact_support (hd.2.1 b)
  let A := ∑ b, |a b|
  have hA : 0≤A := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hfa (b : ι) (z : Phase) : |d.f₀ b z|≤A := by
    have h1 := ha b z
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i (_ : i∈Finset.univ) => abs_nonneg (a i)) (Finset.mem_univ b)))
  choose K hK hk using fun _ : ι => RVM.uniform_retarded_density_affine A P H hA
  obtain ⟨D,hD,_,hDb⟩ := datum_bdry_global_jets_hor hd H hH 0
  let Cb : ι → ℝ := fun b => K b*(1+|σ.kappa b|)
  have hCb (b : ι) : 0≤Cb b := mul_nonneg (hK b) (by positivity)
  let C := ∑ b, |σ.weight b| *Cb b
  have hC : 0≤C := Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (hCb b)
  refine ⟨2*D,2*C,by positivity,by positivity,?_⟩
  intro U hU hUH s hs hP g hg hgb
  have hf (b : ι) := hs.part_bound_datum hU b (hfa b)
  have hinterior : ∀ t∈Ioo (0:ℝ) U, ∀ x,
      ‖s.E (t,x)‖+‖s.B (t,x)‖≤2*D+2*C*(∫ r in Icc (0:ℝ) t, 1+g r) := by
    intro t ht x
    have hv := hs.ms_phys_vectors ht.1 ht.2 x
    have hdens (b : ι) (z : Vec) (hz : 0<‖z‖) (hzt : ‖z‖≤t) :=
      hk b (kerSlice σ s b) U hUH (hf b) (hP b) t ⟨ht.1.le,ht.2.le⟩ x z hz hzt
    have hnum (b : ι) (z : Vec) (hz : 0<‖z‖) (hzt : ‖z‖≤t) :
        K b*(1+‖(kerSlice σ s b).E (t-‖z‖,x+z)‖+‖(kerSlice σ s b).B (t-‖z‖,x+z)‖)≤
          Cb b*(1+g (t-‖z‖)) := by
      have hh := hgb (t-‖z‖) ⟨by linarith,by linarith [norm_nonneg z,ht.2]⟩ (x+z)
      simp only [kerSlice,norm_smul,Real.norm_eq_abs]
      have hk0 := abs_nonneg (σ.kappa b)
      have hE0 := norm_nonneg (s.E (t-‖z‖,x+z))
      have hB0 := norm_nonneg (s.B (t-‖z‖,x+z))
      dsimp only [Cb]
      have hin : 1+|σ.kappa b| *‖s.E (t-‖z‖,x+z)‖+|σ.kappa b| *‖s.B (t-‖z‖,x+z)‖≤
          (1+|σ.kappa b|)*(1+g (t-‖z‖)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hin (hK b)]
    have hke (b : ι) := RVM.ker_volterra_norm (g:=fun r => 1+g r) ht.1.le (hCb b) (hv.2.2.1 b)
      (by fun_prop) (by
        intro z hz hzt
        exact (hdens b z hz hzt).1.trans (div_le_div_of_nonneg_right (hnum b z hz hzt) (sq_nonneg _)))
    have hkb (b : ι) := RVM.ker_volterra_norm (g:=fun r => 1+g r) ht.1.le (hCb b) (hv.2.2.2 b)
      (by fun_prop) (by
        intro z hz hzt
        exact (hdens b z hz hzt).2.trans (div_le_div_of_nonneg_right (hnum b z hz hzt) (sq_nonneg _)))
    have hb := (hDb t ⟨ht.1,ht.2.le.trans hUH⟩).2 x
    simp only [norm_iteratedFDeriv_zero] at hb
    have hse := signed_kernel_sum_bound (w:=σ.weight) (C:=Cb) (J:=∫ r in Icc (0:ℝ) t, 1+g r) hke
    have hsb := signed_kernel_sum_bound (w:=σ.weight) (C:=Cb) (J:=∫ r in Icc (0:ℝ) t, 1+g r) hkb
    have he : ‖s.E (t,x)‖≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r) := by
      rw [hv.1]; exact (norm_add_le _ _).trans (add_le_add hb.1 hse)
    have hm : ‖s.B (t,x)‖≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r) := by
      rw [hv.2.1]; exact (norm_add_le _ _).trans (add_le_add hb.2 hsb)
    linarith
  intro t ht x
  have hEc : ContinuousOn (fun r => s.E (r,x)) (Icc (0:ℝ) U) :=
    hs.E_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => hr)
  have hBc : ContinuousOn (fun r => s.B (r,x)) (Icc (0:ℝ) U) :=
    hs.B_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => hr)
  have hgc : ContinuousOn (fun t => 2*D+2*C*(∫ r in Icc (0:ℝ) t, 1+g r)) (Icc (0:ℝ) U) :=
    continuousOn_const.add (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_Icc
      ((continuous_const.add hg).continuousOn.integrableOn_compact isCompact_Icc)))
  apply le_on_closure (fun r hr => hinterior r hr x)
  · rw [_root_.closure_Ioo hU.ne]
    intro r hr
    exact (hEc r hr).norm.add (hBc r hr).norm
  · simpa only [_root_.closure_Ioo hU.ne] using hgc
  · simpa only [_root_.closure_Ioo hU.ne] using ht
theorem ms_bounded_momentum_field_bound (hd : Admissible σ d) (P H : ℝ) (hH : 0≤H) :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : ℝ), 0<U → U≤H → ∀ (s : Solution ι),
      BoundedClsPrefix σ d s U →
      (∀ b, ∀ t∈Icc (0:ℝ) U, ∀ x v, P<‖v‖ → s.f b (t,x,v)=0) →
      ∀ t∈Icc (0:ℝ) U, ∀ x, ‖s.E (t,x)‖+‖s.B (t,x)‖≤C := by
  obtain ⟨D,K,hD,hK,hv⟩ := ms_prefix_field_volterra hd P H hH
  obtain ⟨C,hC,hb⟩ := Endpoint.weighted (α:=Vec) D K H hD hK
  refine ⟨C,hC,?_⟩
  intro U hU hUH s hs hP
  apply hb U hUH (fun t x => ‖s.E (t,x)‖+‖s.B (t,x)‖)
  · obtain ⟨L,hL,hl⟩ := hs.E_jets.2 0
    obtain ⟨M,hM,hm⟩ := hs.B_jets.2 0
    refine ⟨L+M,add_nonneg hL hM,?_⟩
    intro t ht x
    simpa only [norm_iteratedFDeriv_zero] using add_le_add (hl t ht x) (hm t ht x)
  · exact hv U hU hUH s hs.classical hP
end OAI.RVMS
end
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set MeasureTheory
open scoped ContDiff
namespace Endpoint
theorem low : FieldCut.H1 := by
  intro ι _ P v A cap d hd H R hH
  let σ : OAI.RVMS.Species ι := ⟨fun i => P.charge i / (P.mass i * P.c^2),fun i => P.charge i / P.ε₀,fun i => div_ne_zero (P.charge_ne i) (mul_ne_zero (P.mass_pos i).ne' (pow_ne_zero _ P.c_pos.ne')),fun i => div_ne_zero (P.charge_ne i) P.ε₀_pos.ne',fun i => by
    rw [div_div_div_comm,div_self (P.charge_ne i),one_div]; exact inv_pos.mpr (div_pos P.ε₀_pos (mul_pos (P.mass_pos i) (sq_pos_of_pos P.c_pos)))⟩
  let d' : OAI.RVMS.Datum ι := ⟨d.f₀,d.E₀,d.B₀⟩
  obtain ⟨hf,hE,hB,he,hb,hde,hdb⟩ := hd
  have hd' : OAI.RVMS.Admissible σ d' := by
    refine ⟨fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2,hE,hB,he,hb,fun x => (hde x).trans ?_,hdb⟩
    rw [chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; dsimp [σ,d']; ring
  obtain ⟨C,hC,bc⟩ := OAI.RVMS.ms_bounded_momentum_field_bound hd' R H hH
  refine ⟨C,hC,?_⟩
  intro U hU hUH s hs hp
  obtain ⟨fs,es,bs,nonneg,lp,⟨K,hK,hk⟩,eq,fi,ei,bi,jets⟩ := hs
  let s' : OAI.RVMS.Solution ι := ⟨s.f,s.E,s.B⟩
  have eq' : OAI.RVMS.SlabEquations σ s' U := eq
  have pre : OAI.RVMS.SmthClsPrefix σ d' s' U := ⟨fs,es,bs,fun t ht i => nonneg i t ht,lp s.E (by simp), lp s.B (by simp),⟨K,hK,hk⟩,eq'.equationsBef,fi,ei,bi⟩
  have fj (F : Field) (hF : F∈({s.E,s.B} : Set Field)) (hsm : ContDiffOn ℝ ∞ F (fieldSlab U)) : OAI.RVM.BoundedSplySmthSlab U F := by
    refine ⟨slab hsm,fun k => ?_⟩; obtain ⟨Y,hy⟩ := jets F hF k
    exact ⟨max Y 0,le_max_right _ _,fun t ht x => (hy t ht x).trans (le_max_left _ _)⟩
  have pref : OAI.RVMS.BoundedClsPrefix σ d' s' U := ⟨pre,eq',fun i => cptJets (fs i) hK (hk i),fj s.E (by simp) es,fj s.B (by simp) bs⟩
  intro t ht x
  have hbnd := bc U hU hUH s' pref hp t ht x
  change ‖s.E (t,x)‖+‖s.B (t,x)‖ ≤ C at hbnd
  exact ⟨by linarith [norm_nonneg (s.B (t,x))],by linarith [norm_nonneg (s.E (t,x))]⟩
end Endpoint


namespace Endpoint
theorem exactGrad:FieldCut.H2:=by
  intro ι _ P v A cap grad d hd H R M hH hM
  let σ:OAI.RVMS.Species ι:= ⟨fun i=>P.charge i / (P.mass i * P.c^2),fun i=>P.charge i / P.ε₀,fun i=>div_ne_zero (P.charge_ne i) (mul_ne_zero (P.mass_pos i).ne' (pow_ne_zero _ P.c_pos.ne')),fun i=>div_ne_zero (P.charge_ne i) P.ε₀_pos.ne',fun i=>by
    rw [div_div_div_comm,div_self (P.charge_ne i),one_div]; exact inv_pos.mpr (div_pos P.ε₀_pos (mul_pos (P.mass_pos i) (sq_pos_of_pos P.c_pos)))⟩
  let d':OAI.RVMS.Datum ι:= ⟨d.f₀,d.E₀,d.B₀⟩
  obtain ⟨hf,hE,hB,he,hb,hde,hdb⟩:= hd
  have hd':OAI.RVMS.Admissible σ d':=by
    refine ⟨fun i=>(hf i).1,fun i=>(hf i).2.1,fun i=>(hf i).2.2,hE,hB,he,hb,fun x=>(hde x).trans ?_,hdb⟩
    rw [chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; dsimp [σ,d']; ring
  obtain ⟨b,k,hb,hk,rec⟩:= OAI.RVMS.ms_prefix_sp_grad_volterra hd' R M H hM hH
  refine ⟨b,k,hb,hk,?_⟩
  intro U hU hUH s hs hp hval
  obtain ⟨fs,es,bs,nonneg,lp,⟨K,hK,hk⟩,eq,fi,ei,bi,jets⟩:= hs
  let s':OAI.RVMS.Solution ι:= ⟨s.f,s.E,s.B⟩
  have eq':OAI.RVMS.SlabEquations σ s' U:= eq
  have pre:OAI.RVMS.SmthClsPrefix σ d' s' U:= ⟨fs,es,bs,fun t ht i=>nonneg i t ht,lp s.E (by simp),lp s.B (by simp),⟨K,hK,hk⟩,eq'.equationsBef,fi,ei,bi⟩
  have fj (F:Field) (hF:F∈({s.E,s.B}:Set Field)) (hsm:ContDiffOn ℝ ∞ F (fieldSlab U)):OAI.RVM.BoundedSplySmthSlab U F:=by
    refine ⟨slab hsm,fun k=>?_⟩; obtain ⟨Y,hy⟩:= jets F hF k
    exact ⟨max Y 0,le_max_right _ _,fun t ht x=>(hy t ht x).trans (le_max_left _ _)⟩
  have pref:OAI.RVMS.BoundedClsPrefix σ d' s' U:= ⟨pre,eq',fun i=>cptJets (fs i) hK (hk i),fj s.E (by simp) es,fj s.B (by simp) bs⟩
  exact rec s' U pref hU hUH hp hval
end Endpoint
open Set MeasureTheory
open scoped ContDiff
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
/- Credit: @my-other-github-account. Uniform slice controls from endpoint field-jet and particle-Lipschitz controls. -/
namespace TransportBounds
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  ∀ d, Admissible P d → ∀ H R : ℝ, 0≤H → ∃ M≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → (∀ t∈Icc 0 U, ∀ x, ‖s.B (t,x)‖≤M) ∧ (∀ t∈Icc 0 U, ∀ x y : Vec, ‖s.E (t,y)-s.E (t,x)‖ ≤ M*‖y-x‖ ∧ ‖s.B (t,y)-s.B (t,x)‖ ≤ M*‖y-x‖)
def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  ∀ d, Admissible P d → ∀ H M : ℝ, 0≤H → 0≤M → ∃ L≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → (∀ t∈Icc 0 U, ∀ x, ‖s.B (t,x)‖≤M) → (∀ t∈Icc 0 U, ∀ x y : Vec, ‖s.E (t,y)-s.E (t,x)‖ ≤ M*‖y-x‖ ∧ ‖s.B (t,y)-s.B (t,x)‖ ≤ M*‖y-x‖) → ∀ i, ∀ t∈Icc 0 U, ∀ z w, |s.f i (t,z)-s.f i (t,w)|≤L*‖z-w‖
end TransportBounds

open Set MeasureTheory
open scoped ContDiff
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
namespace FieldCut
theorem control : H1 → H2 → TransportBounds.H1 := by
  intro val step ι inst P v A cap d hd H R hH
  obtain ⟨M,hM,hm⟩ := val ι P d hd H R hH
  obtain ⟨B,K,hB,hK,rec⟩ := step ι P d hd H R M hH hM
  obtain ⟨Z,hZ,hz⟩ := Endpoint.weighted (α:=Vec) B K H hB hK
  refine ⟨max M Z,le_max_of_le_left hM,?_⟩
  intro U hU hUH s hs hp
  have vbd := hm U hU hUH s hs hp
  have gbd := hz U hUH _ ?_ (rec U hU hUH s hs hp vbd)
  · refine ⟨fun t ht x => ((vbd t ht x).2).trans (le_max_left _ _),?_⟩
    intro t ht x y
    have hsmooth (F : Field) (hf : ContDiffOn ℝ ∞ F (fieldSlab U)) : Differentiable ℝ (fun x => F (t,x)) :=
      (hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)).differentiable (by simp)
    have aux (F : Field) (hf : ContDiffOn ℝ ∞ F (fieldSlab U)) (hg : ∀ z, ‖fderiv ℝ (fun x => F (t,x)) z‖ ≤ Z) :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hsmooth F hf z) (fun z _ => (hg z).trans (le_max_right M Z)) (mem_univ x) (mem_univ y)
    constructor
    · apply aux _ hs.2.1; intro z; have hh := gbd t ht z; dsimp at hh; linarith [norm_nonneg (fderiv ℝ (fun y => s.B (t,y)) z)]
    · apply aux _ hs.2.2.1; intro z; have hh := gbd t ht z; dsimp at hh; linarith [norm_nonneg (fderiv ℝ (fun y => s.E (t,y)) z)]
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,jets⟩ := hs
    obtain ⟨C,hc⟩ := jets s.E (by simp) 1
    obtain ⟨L,hl⟩ := jets s.B (by simp) 1
    refine ⟨max 0 (C+L),le_max_left _ _,fun t ht x => ?_⟩
    exact (by simpa only [norm_iteratedFDeriv_one] using add_le_add (hc t ht x) (hl t ht x) : _ ≤ C+L).trans (le_max_right _ _)

end FieldCut

namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}
theorem transport (hd : Admissible σ d) (H M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : ℝ), 0<U → U≤H → ∀ (s : Solution ι), SmthClsPrefix σ d s U →
    (∀ t∈Icc 0 U, ∀ x, ‖s.B (t,x)‖≤M) → (∀ t∈Icc 0 U, ∀ x y : Vec, ‖s.E (t,y)-s.E (t,x)‖≤M*‖y-x‖ ∧ ‖s.B (t,y)-s.B (t,x)‖≤M*‖y-x‖) →
    ∀ b, ∀ t∈Icc 0 U, ∀ z w, |s.f b (t,z)-s.f b (t,w)|≤C*‖z-w‖ := by
  choose A hA hAb using species_part_lipschitz hd
  let κ := ∑ b, |σ.kappa b|
  have hκ : 0≤κ := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hκb (b : ι) : |σ.kappa b|≤κ :=
    Finset.single_le_sum (fun i (_ : i∈Finset.univ) => abs_nonneg (σ.kappa i)) (Finset.mem_univ b)
  let Am := ∑ b, A b
  have hAm (b : ι) : A b≤Am := Finset.single_le_sum (fun i (_ : i∈Finset.univ) => hA i) (Finset.mem_univ b)
  have hAm0 : 0≤Am := Finset.sum_nonneg fun b _ => hA b
  refine ⟨Am*Real.exp ((1+2*(κ*M)+κ*M)*H),by positivity,?_⟩
  intro U hU hUH s hs hMb hLip b t ht z w
  have hind : ∀ r∈Ioo (0:ℝ) U,|s.f b (r,z)-s.f b (r,w)|≤(Am*Real.exp ((1+2*(κ*M)+κ*M)*H))*‖z-w‖ := by
    intro r hr
    obtain ⟨τ,hrτ,hτU⟩ := exists_between hr.2
    have he (u : ℝ) (hu : u≤τ) := msCutoff_eq hτU hu s
    have ha := hs.cutoff_slice (hr.1.le.trans hrτ.le) hτU hrτ.le b
    have hsub : Icc (0:ℝ) r ⊆ Icc (0:ℝ) U := fun u hu => ⟨hu.1,hu.2.trans hr.2.le⟩
    have hBb : ∀ u∈Icc (0:ℝ) r,∀ y,‖(kerSlice σ (msCutoff τ U s) b).B (u,y)‖≤κ*M := by
      intro u hu y
      simp only [kerSlice,norm_smul,Real.norm_eq_abs,(he u (hu.2.trans hrτ.le)).2.2]
      exact mul_le_mul (hκb b) (hMb u (hsub hu) y)
        (norm_nonneg _) hκ
    have hEx : ∀ u∈Icc (0:ℝ) r,∀ y x,‖(kerSlice σ (msCutoff τ U s) b).E (u,x)-
        (kerSlice σ (msCutoff τ U s) b).E (u,y)‖≤(κ*M)*‖x-y‖ := by
      intro u hu y x
      simp only [kerSlice,(he u (hu.2.trans hrτ.le)).2.1,←smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      apply mul_le_mul (hκb b) _ (norm_nonneg _) hκ
      exact (hLip u (hsub hu) y x).1
    have hBx : ∀ u∈Icc (0:ℝ) r,∀ y x,‖(kerSlice σ (msCutoff τ U s) b).B (u,x)-
        (kerSlice σ (msCutoff τ U s) b).B (u,y)‖≤(κ*M)*‖x-y‖ := by
      intro u hu y x
      simp only [kerSlice,(he u (hu.2.trans hrτ.le)).2.2,←smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      apply mul_le_mul (hκb b) _ (norm_nonneg _) hκ
      exact (hLip u (hsub hu) y x).2
    have hh := RVM.part_lipschitz_volterra_bef_vb (g:=fun _ => κ*M) ha hr.1.le le_rfl (hA b)
      (mul_nonneg hκ hM) (hAb b) continuousOn_const (fun _ _ => mul_nonneg hκ hM) hBb hEx hBx z w
    change |(msCutoff τ U s).f b (r,z)-(msCutoff τ U s).f b (r,w)|≤_ at hh
    simp only [(he r hrτ.le).1,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul (hAm b)
      (Real.exp_le_exp.mpr (by nlinarith [hr.2.le.trans hUH,mul_nonneg hκ hM,mul_nonneg hκ hM]))
      (Real.exp_pos _).le hAm0) (norm_nonneg _))
  have hfc (z : Phase) : ContinuousOn (fun r => s.f b (r,z)) (Icc (0:ℝ) U) :=
    (hs.f_smooth b).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun r hr => hr)
  apply le_on_closure hind
  · rw [_root_.closure_Ioo hU.ne]
    intro r hr
    exact ((hfc z r hr).sub (hfc w r hr)).abs
  · exact continuousOn_const
  · simpa only [_root_.closure_Ioo hU.ne] using ht

end
end OAI.RVMS
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set MeasureTheory
open scoped ContDiff
theorem Endpoint.transport : TransportBounds.H2 := by
  intro ι _ P v A d hd H M hH hM
  let σ : OAI.RVMS.Species ι := ⟨fun i => P.charge i / (P.mass i * P.c^2),fun i => P.charge i / P.ε₀,fun i => div_ne_zero (P.charge_ne i) (mul_ne_zero (P.mass_pos i).ne' (pow_ne_zero _ P.c_pos.ne')),fun i => div_ne_zero (P.charge_ne i) P.ε₀_pos.ne',fun i => by
    rw [div_div_div_comm,div_self (P.charge_ne i),one_div]; exact inv_pos.mpr (div_pos P.ε₀_pos (mul_pos (P.mass_pos i) (sq_pos_of_pos P.c_pos)))⟩
  let d' : OAI.RVMS.Datum ι := ⟨d.f₀,d.E₀,d.B₀⟩
  obtain ⟨hf,hE,hB,he,hb,hde,hdb⟩ := hd
  have hd' : OAI.RVMS.Admissible σ d' := by
    refine ⟨fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2,hE,hB,he,hb,fun x => (hde x).trans ?_,hdb⟩
    rw [chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; dsimp [σ,d']; ring
  obtain ⟨C,hC,ht⟩ := OAI.RVMS.transport hd' H M hM
  refine ⟨C,hC,?_⟩
  intro U hU hUH s hs hB hL
  obtain ⟨fs,es,bs,nonneg,lp,⟨K,hK,hk⟩,eq,fi,ei,bi,jets⟩ := hs
  let s' : OAI.RVMS.Solution ι := ⟨s.f,s.E,s.B⟩
  have eq' : OAI.RVMS.SlabEquations σ s' U := eq
  have pre : OAI.RVMS.SmthClsPrefix σ d' s' U := ⟨fs,es,bs,fun t ht i => nonneg i t ht,lp s.E (by simp), lp s.B (by simp),⟨K,hK,hk⟩,eq'.equationsBef,fi,ei,bi⟩
  exact ht U hU hUH s' pre hB hL

namespace EndpointExtras
lemma common {ι : Type} [Fintype ι] (g : ι → ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ b, g b ≤ M := by
  refine ⟨∑ b, |g b|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun b => (le_abs_self _).trans ?_⟩
  exact Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg (g i)) (Finset.mem_univ b)
end EndpointExtras
open EndpointExtras in
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro ι _ P v A ctl D cap d hd H R hH
  have hd0 := hd
  let σ : OAI.RVMS.Species ι := ⟨fun i => P.charge i / (P.mass i * P.c^2),fun i => P.charge i / P.ε₀,fun i => div_ne_zero (P.charge_ne i) (mul_ne_zero (P.mass_pos i).ne' (pow_ne_zero _ P.c_pos.ne')),fun i => div_ne_zero (P.charge_ne i) P.ε₀_pos.ne',fun i => by
    rw [div_div_div_comm,div_self (P.charge_ne i),one_div]; exact inv_pos.mpr (div_pos P.ε₀_pos (mul_pos (P.mass_pos i) (sq_pos_of_pos P.c_pos)))⟩
  let d' : OAI.RVMS.Datum ι := ⟨d.f₀,d.E₀,d.B₀⟩
  obtain ⟨hf,hE,hB,he,hb,hde,hdb⟩ := hd
  have hd' : OAI.RVMS.Admissible σ d' := by
    refine ⟨fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2,hE,hB,he,hb,fun x => (hde x).trans ?_,hdb⟩
    rw [chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; dsimp [σ,d']; ring
  obtain ⟨C,hC,bc⟩ := Endpoint.low ι P d hd0 H R hH
  obtain ⟨N,hN,bn⟩ := FieldCut.control Endpoint.low Endpoint.exactGrad ι P d hd0 H R hH
  obtain ⟨L,hL,bl⟩ := Endpoint.transport ι P d hd0 H N hH hN
  choose a ha using fun i => (hf i).1.continuous.bounded_above_of_compact_support (hf i).2.1
  choose r hr using fun i => ((hf i).2.1.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨M,hM,bM⟩ := common a
  obtain ⟨S,hS,bS⟩ := common r
  let J := C+N+L+M+S+H+max R 0
  have hR : 0 ≤ max R 0 := le_max_right _ _
  refine ⟨J,by dsimp [J]; positivity,?_⟩
  intro U hU hUH s hs hp
  have h0 := bc U hU hUH s hs hp
  obtain ⟨bb,ll⟩ := bn U hU hUH s hs hp
  have hlip := bl U hU hUH s hs bb ll
  obtain ⟨fs,es,bs,nonneg,lp,⟨K,hK,hk⟩,eq,fi,ei,bi,jets⟩ := hs
  let s' : OAI.RVMS.Solution ι := ⟨s.f,s.E,s.B⟩
  have eq' : OAI.RVMS.SlabEquations σ s' U := eq
  have pre : OAI.RVMS.SmthClsPrefix σ d' s' U := ⟨fs,es,bs,fun t ht i => nonneg i t ht,lp s.E (by simp), lp s.B (by simp),⟨K,hK,hk⟩,eq'.equationsBef,fi,ei,bi⟩
  have ht : U∈Icc (0:ℝ) U := ⟨hU.le,le_rfl⟩
  refine ⟨fun i z => (pre.part_bound_datum hU i (fun w => (ha i w).trans (bM i)) U ht z).trans (by dsimp [J]; linarith),?_,?_,?_⟩
  · intro i z hz
    have hx := pre.spaceBound hU i (A:=S) (fun w hw => (hr i _ ⟨w,subset_tsupport _ hw,rfl⟩).trans (bS i)) U ht z hz
    have hvel : ‖z.2‖≤R := le_of_not_gt (fun hv => hz (hp i U ht z.1 z.2 hv))
    exact max_le (by dsimp [J]; linarith) (by dsimp [J]; linarith [le_max_left R 0])
  · intro i z w
    exact (hlip i U ht z w).trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) (norm_nonneg _))
  · intro F hF k hk' x
    have aux (F : Vec → Vec) (hF : ∀ x y, ‖F y-F x‖ ≤ N*‖y-x‖) : ‖fderiv ℝ F x‖ ≤ N := by
      have hh : LipschitzWith ⟨N,hN⟩ F := LipschitzWith.of_dist_le_mul (fun y z => hF z y)
      exact norm_fderiv_le_of_lipschitz ℝ hh
    have hE' := aux (fun x => s.E (U,x)) (fun x y => (ll U ht x y).1)
    have hB' := aux (fun x => s.B (U,x)) (fun x y => (ll U ht x y).2)
    have hv := h0 U ht x
    rcases mem_insert_iff.mp hF with rfl | hf'
    all_goals try (rw [mem_singleton_iff] at hf'; subst F)
    all_goals interval_cases k <;> simp only [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one] <;> dsimp [J,D] <;> linarith [hv.1,hv.2]
