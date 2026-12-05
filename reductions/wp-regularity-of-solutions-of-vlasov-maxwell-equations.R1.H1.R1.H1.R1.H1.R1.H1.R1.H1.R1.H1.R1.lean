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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d → ∀ E B : Field, ContDiff ℝ ∞ E → ContDiff ℝ ∞ B →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∃ s : Solution ι, (∀ i, ContDiff ℝ ∞ (s.f i)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧ (∀ i p, 0 ≤ s.f i p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧
  (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w))) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w) • v w)) ∧
  (∀ t,0≤t → ∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,s.f i (t,x,w) • v w) ∧ fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x ∧ divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,s.f i (t,x,w)) ∧ divergence (fun y=>s.B (t,y)) x=0) ∧
  ∀ i t (z : Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0
def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  ∀ J : ℝ,0≤J → ∃ T L N : ℝ,0<T ∧ T≤1 ∧ 0≤L ∧ 0≤N ∧ let I:=Icc 0 T; ∀ d,Admissible P d → ctl J d → let S := fun (s : Solution ι) (E B : Field) => (∀ i, ContDiff ℝ ∞ (s.f i)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧ (∀ i p, 0 ≤ s.f i p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w))) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w) • v w)) ∧ (∀ t,0≤t → ∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,s.f i (t,x,w) • v w) ∧ fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x ∧ divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,s.f i (t,x,w)) ∧ divergence (fun y=>s.B (t,y)) x=0) ∧ ∀ i t (z : Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0; let G := fun (g : ℕ→Field) => ∀ n,∀ t∈I,∀ x y,‖g n (t,x)‖≤L ∧ ‖g n (t,x)-g n (t,y)‖≤N*‖x-y‖ ∧ ‖g (n+1) (t,x)-g n (t,x)‖≤2*L*(1/2)^n; ∀ u : ℕ→Solution ι, (u 0).E=(fun p=>d.E₀ p.2) → (u 0).B=(fun p=>d.B₀ p.2) → (∀ n,S (u (n+1)) (u n).E (u n).B) → (∀ n i,∀ t∈I,∀ z : Phase,let r:=(u (n+1)).f i (t,z); |r|≤J ∧ (r≠0 → ‖z‖≤J+1)) ∧ G (fun n=>(u n).E) ∧ G (fun n=>(u n).B)
def H3 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∀ (d : Datum ι),Admissible P d → ∀ T J L N : ℝ,0<T → T≤1 → 0≤L → 0≤N → let I:=Icc 0 T; let S := fun (s : Solution ι) (E B : Field) => (∀ i, ContDiff ℝ ∞ (s.f i)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧ (∀ i p, 0 ≤ s.f i p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w))) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w) • v w)) ∧ (∀ t,0≤t → ∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,s.f i (t,x,w) • v w) ∧ fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x ∧ divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,s.f i (t,x,w)) ∧ divergence (fun y=>s.B (t,y)) x=0) ∧ ∀ i t (z : Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0; let G := fun (g : ℕ→Field) => ∀ n,∀ t∈I,∀ x y,‖g n (t,x)‖≤L ∧ ‖g n (t,x)-g n (t,y)‖≤N*‖x-y‖ ∧ ‖g (n+1) (t,x)-g n (t,x)‖≤2*L*(1/2)^n; ∀ u : ℕ→Solution ι, (u 0).E=(fun p=>d.E₀ p.2) → (u 0).B=(fun p=>d.B₀ p.2) → (∀ n,S (u (n+1)) (u n).E (u n).B) → (∀ n i,∀ t∈I,∀ z : Phase,let r:=(u (n+1)).f i (t,z); |r|≤J ∧ (r≠0 → ‖z‖≤J+1)) → G (fun n=>(u n).E) ∧ G (fun n=>(u n).B) → let B := fun {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ℕ→ℝ×V→W) => ∀ k : ℕ,∃ C : ℝ,∀ n,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>g n (t,y)) x‖≤C; (∀ i,B (fun n=>(u (n+1)).f i)) ∧ B (fun n=>(u (n+1)).E) ∧ B (fun n=>(u (n+1)).B)
def H4 : Prop := ∀ (ι :Type) [Fintype ι] (P :Plasma ι),
let v := fun p :Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∀ (d :Datum ι),Admissible P d→∀ T J L N :ℝ,0<T→T≤1→0≤L→0≤N→let I:=Icc 0 T; let S := fun (s :Solution ι) (E B :Field) => (∀ i, ContDiff ℝ ∞ (s.f i))∧ContDiff ℝ ∞ s.E∧ContDiff ℝ ∞ s.B∧(∀ i p, 0 ≤ s.f i p)∧CompactOnFiniteHorizons s∧TimeContinuousL2 s.E∧TimeContinuousL2 s.B∧(∀ i z,s.f i (0,z)=d.f₀ i z)∧(∀ x,s.E (0,x)=d.E₀ x)∧(∀ x,s.B (0,x)=d.B₀ x)∧(∀ i,ContDiff ℝ ∞ (fun p :ℝ×Vec => ∫ w :Vec,s.f i (p.1,p.2,w)))∧(∀ i,ContDiff ℝ ∞ (fun p :ℝ×Vec => ∫ w :Vec,s.f i (p.1,p.2,w) • v w))∧(∀ t,0≤t→∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w :Vec,s.f i (t,x,w) • v w)∧fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x∧divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w :Vec,s.f i (t,x,w))∧divergence (fun y=>s.B (t,y)) x=0)∧ ∀ i t (z :Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0; let G := fun (g :ℕ→Field) => ∀ n,∀ t∈I,∀ x y,‖g n (t,x)‖≤L∧‖g n (t,x)-g n (t,y)‖≤N*‖x-y‖∧‖g (n+1) (t,x)-g n (t,x)‖≤2*L*(1/2)^n; ∀ u :ℕ→Solution ι, (u 0).E=(fun p=>d.E₀ p.2)→(u 0).B=(fun p=>d.B₀ p.2)→(∀ n,S (u (n+1)) (u n).E (u n).B)→(∀ n i,∀ t∈I,∀ z :Phase,let r:=(u (n+1)).f i (t,z); |r|≤J∧(r≠0→‖z‖≤J+1))→G (fun n=>(u n).E)∧G (fun n=>(u n).B)→let w:=fun n=>u (n+1); ∃ s :Solution ι,(∀ i,TendstoUniformlyOn (fun n=>(w n).f i) (s.f i) atTop (densitySlab T))∧TendstoUniformlyOn (fun n=>(w n).E) (s.E) atTop (fieldSlab T)∧TendstoUniformlyOn (fun n=>(w n).B) (s.B) atTop (fieldSlab T)∧(∃ K :Set Phase,IsCompact K∧ ∀ n i,∀ t∈I,tsupport (fun z=>(w n).f i (t,z))⊆K)∧(∃ K :Set Phase,IsCompact K∧ ∀ i,∀ t∈I,tsupport (fun z=>s.f i (t,z))⊆K)∧(∀ i,∀ t∈I,∀ z,0 ≤ s.f i (t,z))∧(∀ F∈({s.E,s.B} :Set Field),∃ G :ℝ→Lp Vec 2 volume,ContinuousOn G I∧ ∀ t∈I,(G t :Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧(∀ i z,s.f i (0,z)=d.f₀ i z)∧(∀ x,s.E (0,x)=d.E₀ x)∧(∀ x,s.B (0,x)=d.B₀ x)
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro frozen coeff jets limit ι _ P v ctl J hJ
  obtain ⟨T,L,N,hT,h1,hL,hN,bounds⟩ := coeff ι P J hJ
  refine ⟨T,hT,?_⟩
  intro I d hd hc A
  let V := {q : Solution ι // ContDiff ℝ ∞ q.E ∧ ContDiff ℝ ∞ q.B}
  let seed : V := ⟨⟨fun i p=>d.f₀ i p.2,fun p=>d.E₀ p.2,fun p=>d.B₀ p.2⟩,hd.2.1.1.comp contDiff_snd,hd.2.2.1.1.comp contDiff_snd⟩
  let next (q : V) := (frozen ι P d hd q.1.E q.1.B q.2.1 q.2.2).choose
  have spec (q : V) := (frozen ι P d hd q.1.E q.1.B q.2.1 q.2.2).choose_spec
  let U : ℕ→V := Nat.rec seed (fun _ q=>⟨next q,(spec q).2.1,(spec q).2.2.1⟩)
  let u := fun n=>(U n).1
  have st n := spec (U n)
  obtain ⟨part,ctrl⟩ := bounds d hd hc u rfl rfl st
  obtain ⟨jf,je,jb⟩ := jets ι P d hd T J L N hT h1 hL hN u rfl rfl st part ctrl
  obtain ⟨s,f,e,b,K,K',aux⟩ := limit ι P d hd T J L N hT h1 hL hN u rfl rfl st part ctrl
  refine ⟨fun n=>u (n+1),s,fun i=>⟨fun n=>(st n).1 i,f i,jf i⟩,⟨fun n=>(st n).2.1,e,je⟩,⟨fun n=>(st n).2.2.1,b,jb⟩,K,K',?_,?_,aux⟩
  · intro n t ht x
    exact (st n).2.2.2.2.2.2.2.2.2.2.2.2.1 t ht.1 x
  · intro n i t ht z
    exact (st (n+1)).2.2.2.2.2.2.2.2.2.2.2.2.2 i t z
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
