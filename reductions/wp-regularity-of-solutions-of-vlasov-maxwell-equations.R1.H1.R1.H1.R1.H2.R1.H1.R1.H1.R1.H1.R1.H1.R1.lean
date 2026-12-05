import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal
noncomputable section
def H1 : Prop := ∀(ι:Type)[Fintype ι](S:Plasma ι)(d:Datum ι),Admissible S d→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
let v:=fun p=>(q p)⁻¹ • p
let k:=fun i=>S.charge i/(S.mass i*S.c^2)
let f:=fun i (z:Phase)=>(S.mass i*S.c)^3*d.f₀ i (z.1,(S.mass i*S.c) • z.2)
∀ H:ℝ,∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(s:Solution ι)(T:ℝ)(G:ι→Phase→ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T
let F:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
(∀ i z,G i z 0=z)→(∀ i z,∀ t∈J,HasDerivWithinAt (G i z) (v (G i z t).2,k i • F t (G i z t)) J t)→
(∀ i,∀ t∈J,Function.Surjective (G i · t))→(∀ i z,∀ t∈J,s.f i (t,G i z t)=f i z)→
(∀ i,ContDiffOn ℝ ∞ (s.f i) (densitySlab T))→(∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈J,tsupport (fun z=>s.f i (t,z))⊆K)→
(∀ e∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ e (fieldSlab T)∧∃ h:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn h J∧∀ t∈J,(h t:Vec→Vec)=ᵐ[volume] fun x=>e (t,x))→(∀ x,s.E (0,x)=d.E₀ x∧s.B (0,x)=S.c • d.B₀ x)→
(∀ t∈Ico 0 T,∀ x,derivWithin (fun r=>s.E (r,x)) (Ici 0) t-curl (fun y=>s.B (t,y)) x= -(∑ i,(S.charge i/S.ε₀) • ∫ p:Vec,s.f i (t,x,p) • v p)∧derivWithin (fun r=>s.B (r,x)) (Ici 0) t+curl (fun y=>s.E (t,y)) x=0)→
∀ i z a b I w,z∈tsupport (f i)→0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
let V:=fun j y t=>(G j y t).2
let L:=Real.log (2+P)
(∀ j y,f j y≠0→∀ t∈J,1024*q (V j y t)≤P)→(∀ t∈Icc a b,q (V i z t)∈Icc (w/8) (8*w))→
(∀ j y,y∈tsupport (f j)→∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (V j y t)∈Icc (2^n/8) (8*2^n))→‖V j y b-V j y a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))→
let B:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
let U:=fun t=>F t (G i z t)
let N:=∫⁻t in Icc a b,ENNReal.ofReal ‖k i • U t‖
N≤ENNReal.ofReal (C*Real.sqrt w*B)
def H2 : Prop := ∀(ι:Type)[Fintype ι](S:Plasma ι)(d:Datum ι),Admissible S d→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
let v:=fun p=>(q p)⁻¹ • p
let k:=fun i=>S.charge i/(S.mass i*S.c^2)
let f:=fun i (z:Phase)=>(S.mass i*S.c)^3*d.f₀ i (z.1,(S.mass i*S.c) • z.2)
∀ H D K:ℝ,0≤D→∃ C≥(0:ℝ),∀ M A:ℝ,1≤M→1≤A→∀ᶠ P:ℝ in atTop,1≤P→1≤Real.log (2+P)→
∀(s:Solution ι)(T:ℝ)(G:ι→Phase→ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T
let F:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
(∀ i z,G i z 0=z)→(∀ i z,∀ t∈J,HasDerivWithinAt (G i z) (v (G i z t).2,k i • F t (G i z t)) J t)→
(∀ i,∀ t∈J,Function.Surjective (G i · t))→(∀ i z,∀ t∈J,s.f i (t,G i z t)=f i z)→
(∀ i,ContDiffOn ℝ ∞ (s.f i) (densitySlab T))→(∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈J,tsupport (fun z=>s.f i (t,z))⊆K)→
(∀ e∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ e (fieldSlab T)∧∃ h:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn h J∧∀ t∈J,(h t:Vec→Vec)=ᵐ[volume] fun x=>e (t,x))→(∀ x,s.E (0,x)=d.E₀ x∧s.B (0,x)=S.c • d.B₀ x)→
(∀ t∈Ico 0 T,∀ x,derivWithin (fun r=>s.E (r,x)) (Ici 0) t-curl (fun y=>s.B (t,y)) x= -(∑ i,(S.charge i/S.ε₀) • ∫ p:Vec,s.f i (t,x,p) • v p)∧derivWithin (fun r=>s.B (r,x)) (Ici 0) t+curl (fun y=>s.E (t,y)) x=0)→
∀ i z a b I w,z∈tsupport (f i)→0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
let V:=fun j y t=>(G j y t).2
let L:=Real.log (2+P)
(∀ j y,f j y≠0→∀ t∈J,1024*q (V j y t)≤P)→(∀ t∈Icc a b,q (V i z t)∈Icc (w/8) (8*w))→
(∀ j y,y∈tsupport (f j)→∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (V j y t)∈Icc (2^n/8) (8*2^n))→‖V j y b-V j y a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))→
let B:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
let U:=fun t=>F t (G i z t)
let N:=∫⁻t in Icc a b,ENNReal.ofReal ‖k i • U t‖
∀(ψ:ℝ→ℝ)(g:ℝ→Vec),(∃ l:NNReal,LipschitzWith l ψ)→(∀ t,|ψ t|≤1)→(∀ t∉Icc a b,ψ t=0∧deriv ψ t=0)→(∀ t∈Icc a b,|deriv ψ t|≤D/I)→ψ T=0→(∀ t∈Ioo 0 T,‖g t‖≤K)→
ENNReal.ofReal ‖∫t in Ioo 0 T,ψ t • (U t-g t)‖≤ENNReal.ofReal (4*Real.pi)⁻¹*(ENNReal.ofReal (C*B)+ENNReal.ofReal (C*w^(-1/2:ℝ))*N)
def H3 : Prop := ∀ (E B : Field) (f : ℝ×Phase→ℝ) (k T : ℝ), 0<T →
let J:=Icc 0 T
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
let v:=fun p=>(q p)⁻¹ • p
let F:=fun t (z:Phase)=>k • (E (t,z.1)+cross (v z.2) (B (t,z.1)))
ContDiffOn ℝ ∞ f (densitySlab T) → ContDiffOn ℝ ∞ E (fieldSlab T) → ContDiffOn ℝ ∞ B (fieldSlab T) →
(∀t∈Ico 0 T,∀x p,derivWithin (fun r=>f (r,x,p)) (Ici 0) t+(∑ j,v p j*partialDeriv (fun y=>f (t,y,p)) x j)+(∑ j,(F t (x,p)) j*partialDeriv (fun w=>f (t,x,w)) p j)=0)→
(∃ C:ℝ,∀t∈J,∀x,‖E (t,x)‖+‖B (t,x)‖≤C)→
∃ G:Phase→ℝ→Phase,Continuous (fun w:ℝ×Phase=>G w.2 w.1)∧(∀z,G z 0=z)∧(∀t∈J,Function.Surjective (G · t))∧(∀z,∀t∈J,f (t,G z t)=f (0,z))∧(∀z,∀t∈J,HasDerivWithinAt (G z) (v (G z t).2,F t (G z t)) J t)∧∃ C≥(0:ℝ),∀z,∀a∈J,∀b∈J,‖(G z b).2-(G z a).2‖≤C*|b-a|
def H4 : Prop := ∀ (V F : ℝ→Vec) (T C M A P : ℝ),let L:=Real.log (2+P)
let q:=fun t=>Real.sqrt (1+‖V t‖^2)
let B:=fun (w I:ℝ)=>M*P*Real.sqrt I+A*I*(P^2*L/w)
0≤C→32≤M→1≤A→8*C≤M→16*C*M≤A→256*C^2≤A→1≤P→1≤L→
ContinuousOn V (Icc 0 T)→ ContinuousOn F (Icc 0 T)→(∀t∈Ioo 0 T,HasDerivAt V (F t) t)→
(∀ (n:ℕ) a b,0≤a→a≤b→b≤T→(∀t∈Icc a b,q t∈Icc ((2:ℝ)^n/8) (8*2^n))→‖V b-V a‖≤B (2^n) (b-a))→
∀ (n:ℕ) a b,let w:ℝ:=2^n;let I:=b-a;0≤a→a≤b→b≤T→1024*q a≤P→(∀t∈Icc a b,q t∈Icc (w/8) (8*w))→
(0<I→I≤1→I≤(w/P)^2→w≤P→∀(ψ:ℝ→ℝ),(∃ l:NNReal,LipschitzWith l ψ)→(∀t,|ψ t|≤1)→(∀t∉Icc a b,ψ t=0∧deriv ψ t=0)→(∀t∈Icc a b,|deriv ψ t|≤512/I)→ψ T=0→‖∫t in Ioo 0 T,ψ t • F t‖≤C*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w))→‖V b-V a‖≤B w I/2
open scoped Topology
set_option maxHeartbeats 2000000 in
private lemma continuousCross : Continuous (fun z : Vec × Vec => cross z.1 z.2) := by
  apply (show ContDiff ℝ 1 _ from ?_).continuous
  apply contDiff_euclidean.mpr
  intro i;fin_cases i
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1);fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2);fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0);fun_prop
private lemma continuousV : Continuous (fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹ • p) := by
  exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀ (fun p=>(Real.sqrt_pos.2 (show 0 < 1+‖p‖^2 by positivity)).ne')).smul continuous_id
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hdir hres hflow hramp ι inst S d hd v m Ap q J H hH
  classical
  let k:=fun i=>S.charge i/(S.mass i*S.c^2)
  let f:=fun i (z:Phase)=>(m i)^3*d.f₀ i (z.1,m i • z.2)
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let K:Set (ι×Phase):={z|z.2∈tsupport (f z.1)}
  have hK : IsCompact K := by
    have he : K = ⋃ i, (Prod.mk i) '' tsupport (f i) := by ext ⟨i,z⟩; simp [K]
    rw [he];apply isCompact_iUnion;intro i;apply IsCompact.image _ (Continuous.prodMk_right i)
    let e : Phase ≃ₜ Phase := (Homeomorph.refl Vec).prodCongr (Homeomorph.smul (Units.mk0 (m i) (mul_ne_zero (S.mass_pos i).ne' S.c_pos.ne')))
    exact (((hd.1 i).2.1.comp_homeomorph e).smul_left (f:=fun _=>(m i)^3))
  have hq : Continuous (fun z:ι×Phase=>q z.2.2) := by dsimp [q]; fun_prop
  obtain ⟨Q,hQ⟩ := (hK.image hq).bddAbove
  obtain ⟨Ca,hCa,hdir⟩ := hdir ι S d hd H
  obtain ⟨Cr,hCr,hres⟩ := hres ι S d hd H 512 0 (by norm_num)
  let κ := Finset.univ.sup (fun i=>‖k i‖₊)
  let C := (κ:ℝ)*((4*Real.pi)⁻¹*(Cr+Cr*Ca))
  have hC : 0≤C := by dsimp [C];positivity
  let M:=32+8*C
  let A:=1+16*C*M+256*C^2
  have hm : 32≤M := by dsimp [M];linarith
  have hm' : 0≤M := by linarith
  have hA : 1≤A := by dsimp [A];nlinarith [mul_nonneg hC hm',sq_nonneg C]
  obtain ⟨P₁,h₁⟩ := Filter.eventually_atTop.mp (hres M A (by linarith) hA)
  obtain ⟨P₂,h₂⟩ := Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_left _ 2 tendsto_id)).eventually (eventually_ge_atTop 1))
  refine ⟨M,by linarith,A,by linarith,max 1 (max P₁ P₂),Q,?_⟩
  intro T hT hTH s hs R ⟨i,t,ht,x,p,hRp,hne⟩
  obtain ⟨⟨hsf,hE,hB,hnn,hL,hcomp,heq,hfi,hEi,hBi⟩,hfield⟩ := hs
  choose G hG hinit hsur htr hode c hc hlip using fun i=>hflow s.E s.B (s.f i) (k i) T hT (hsf i) hE hB (fun t ht x p=>(heq t ht.1 ht.2).1 i x p) hfield
  let V:=fun (z:ι×Phase) t=>(G z.1 z.2 t).2
  have hV : Continuous (fun w:ℝ×(ι×Phase)=>V w.2 w.1) := by
    apply continuous_iff_continuousAt.mpr;intro w
    have hl : ∀ᶠ y:ℝ×(ι×Phase) in 𝓝 w,y.2.1=w.2.1 := (continuous_snd.fst.continuousAt : ContinuousAt (fun y:ℝ×(ι×Phase)=>y.2.1) w).eventually (show ∀ᶠ a in 𝓝 w.2.1,a=w.2.1 by simp [nhds_discrete])
    apply (((hG w.2.1).snd.comp (continuous_fst.prodMk continuous_snd.snd)).continuousAt).congr
    filter_upwards [hl] with y hy; dsimp [V];rw [hy]
  obtain ⟨z,hz⟩ := hsur i t ht (x,p)
  change G i z t=(x,p) at hz
  have ho : f i z≠0 := by change (m i)^3*d.f₀ i (z.1,m i • z.2)≠0; rw [←hfi,←htr i z t ht,hz];exact hne
  refine ⟨V,K,inferInstance,hK,hV,?_,⟨∑i,c i,Finset.sum_nonneg (fun i _=>hc i),?_⟩,?_,t,ht,(i,z),subset_tsupport _ ho,?_⟩
  · intro y hy;dsimp [V];rw [hinit];exact hQ ⟨y,hy,rfl⟩
  · intro y hy a ha b hb;exact (hlip y.1 y.2 a ha b hb).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _=>hc i) (Finset.mem_univ y.1)) (abs_nonneg _))
  · intro τ hτ j P inc hPmin hcap HB y hy n a b ha hab hb hband
    have hP:1≤P := (le_max_left _ _).trans hPmin
    have hP₁:P₁≤P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPmin
    have hlog:=h₂ P (((le_max_right _ _).trans (le_max_right _ _)).trans hPmin)
    let L:=Real.log (2+P)
    let U:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
    let F:=fun t=>k y.1 • U t (G y.1 y.2 t)
    have sub:Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2.le
    have hV₀ : Continuous (fun t=>G y.1 y.2 t) := (hG y.1).comp (continuous_id.prodMk continuous_const)
    have hF : ContinuousOn F (Icc 0 τ) := by
      have hz : Continuous (fun t=>(t,(G y.1 y.2 t).1)) := continuous_id.prodMk hV₀.fst
      have he := hE.continuousOn.comp hz.continuousOn (fun t (ht:t∈Icc 0 τ)=>sub ht)
      have hb := hB.continuousOn.comp hz.continuousOn (fun t (ht:t∈Icc 0 τ)=>sub ht)
      dsimp [F,U];apply ContinuousOn.smul (continuousOn_const (c:=k y.1));apply he.add
      exact continuousCross.comp_continuousOn (((continuousV.comp hV₀.snd).continuousOn).prodMk hb)
    apply hramp (V y) F τ C M A P hC hm hA (by dsimp [M];linarith) (by dsimp [A];nlinarith [sq_nonneg C]) (by dsimp [A];nlinarith [mul_nonneg hC hm']) hP hlog hV₀.snd.continuousOn hF (fun t ht=>((hode y.1 y.2 t (sub ⟨ht.1.le,ht.2.le⟩)).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans hτ.2))).snd) (fun n a b ha hab hb hband=>by simpa only [div_one] using HB y hy n a b ha hab hb hband) n a b ha hab hb (hcap a ⟨ha,hab.trans hb⟩ y hy) hband
    intro hI hI1 hIP hwP ψ hl hψ hout hdψ hψT
    let w:ℝ:=2^n;let I:=b-a
    have hw:1≤w := one_le_pow₀ (by norm_num)
    have hpre := fun i z (t:ℝ) (ht:t∈Icc 0 τ) =>(hode i z t (sub ht)).mono sub
    have htest := fun i z (t:ℝ) (ht:t∈Icc 0 τ) => (htr i z t (sub ht)).trans (hfi i z)
    have hcomp' : ∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈Icc 0 τ,tsupport (fun z=>s.f i (t,z))⊆K := by obtain ⟨K,hK,h⟩:=hcomp;exact ⟨K,hK,fun i t ht=>h i t (sub ht)⟩
    have hfields : ∀e∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ e (fieldSlab τ)∧∃ h:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn h (Icc 0 τ)∧∀t∈Icc 0 τ,(h t:Vec→Vec)=ᵐ[volume] fun x=>e (t,x) := by
      intro e he;obtain ⟨h,hh,h'⟩:=hL e he;refine ⟨?_,h,hh.mono sub,fun t ht=>h' t (sub ht)⟩;rcases Set.mem_insert_iff.mp he with rfl|he
      · exact hE.mono (fun _ ht=>sub ht)
      · obtain rfl:=Set.mem_singleton_iff.mp he;exact hB.mono (fun _ ht=>sub ht)
    have htransport := fun i z (hz:f i z≠0) t (ht:t∈Icc 0 τ)=>hcap t ht (i,z) (subset_tsupport _ hz)
    have hboot := fun i z (hz:z∈tsupport (f i)) n a b ha hab hb hband=>le_trans (HB (i,z) hz n a b ha hab hb hband) (le_of_eq (div_one _))
    have hd := hdir M A P (by linarith) hA hP hlog s τ G hτ.1 (hτ.2.le.trans hTH) hinit hpre (fun i t ht=>hsur i t (sub ht)) htest (fun i=>(hsf i).mono (fun _ ht=>sub ht)) hcomp' hfields (fun x=>⟨hEi x,hBi x⟩) (fun t ht x=>⟨(heq t ht.1 (ht.2.trans hτ.2)).2.1 x,(heq t ht.1 (ht.2.trans hτ.2)).2.2.1 x⟩) y.1 y.2 a b I w hy ha hb hab hI hI1 le_rfl hw hwP hIP htransport hband hboot
    have hr := h₁ P hP₁ hP hlog s τ G hτ.1 (hτ.2.le.trans hTH) hinit hpre (fun i t ht=>hsur i t (sub ht)) htest (fun i=>(hsf i).mono (fun _ ht=>sub ht)) hcomp' hfields (fun x=>⟨hEi x,hBi x⟩) (fun t ht x=>⟨(heq t ht.1 (ht.2.trans hτ.2)).2.1 x,(heq t ht.1 (ht.2.trans hτ.2)).2.2.1 x⟩) y.1 y.2 a b I w hy ha hb hab hI hI1 le_rfl hw hwP hIP htransport hband hboot ψ (fun _=>0) hl hψ hout hdψ hψT (fun _ _=>by simp)
    simp only [sub_zero] at hr
    let B:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
    have hB : 0≤B := by dsimp [B,L];positivity
    have hw0 : 0<w := zero_lt_one.trans_le hw
    have hwc : w^(-1/2:ℝ)*Real.sqrt w=1 := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hw0];norm_num
    let u:=fun t=>U t (G y.1 y.2 t)
    have hu: ‖∫t in Ioo 0 τ,ψ t • u t‖ ≤ ((4*Real.pi)⁻¹*(Cr+Cr*Ca))*B := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      apply hr.trans;apply (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hd))).trans_eq
      rw [←ENNReal.ofReal_mul (by positivity : 0≤Cr*w^(-1/2:ℝ)),←ENNReal.ofReal_add (by positivity : 0≤Cr*B) (by positivity),←ENNReal.ofReal_mul (by positivity : 0≤(4*Real.pi)⁻¹)]
      congr 1;change (4*Real.pi)⁻¹*(Cr*B+Cr*w^(-1/2:ℝ)*(Ca*Real.sqrt w*B))=_
      calc
        _=(4*Real.pi)⁻¹*(Cr*B+Cr*Ca*(w^(-1/2:ℝ)*Real.sqrt w)*B) := by ring
        _=_ := by rw [hwc];ring
    change ‖∫t in Ioo 0 τ,ψ t • (k y.1 • u t)‖≤C*B
    simp_rw [smul_comm (ψ _) (k y.1)];rw [integral_smul,norm_smul,Real.norm_eq_abs];dsimp only [C];rw [mul_assoc]
    exact mul_le_mul (Finset.le_sup (f:=fun i=>‖k i‖₊) (Finset.mem_univ y.1) : ‖k y.1‖₊ ≤ κ) hu (norm_nonneg _) κ.coe_nonneg
  · dsimp [V];rw [hz];apply hRp.trans;dsimp [q];nlinarith [Real.sq_sqrt (by positivity : 0≤1+‖p‖^2),Real.sqrt_nonneg (1+‖p‖^2)]
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
