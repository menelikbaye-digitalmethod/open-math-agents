import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
/- Modified: endpoint controls and scalar Volterra closure. -/
/- Modified: separate lower-order, particle-curvature and Maxwell-curvature estimates. -/
open Set
open scoped ContDiff Pointwise
namespace JetSlab
variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem sliceJets {F : ℝ × U → W} {T : ℝ} (hT : 0<T)
    (h : ContDiffOn ℝ ∞ F {p | p.1∈Icc (0:ℝ) T}) (k : ℕ) :
    ContinuousOn (fun p : ℝ × U => iteratedFDeriv ℝ k (fun x => F (p.1,x)) p.2) {p | p.1∈Icc (0:ℝ) T} := by
  let S := {p : ℝ × U | p.1∈Icc (0:ℝ) T}
  have hs : UniqueDiffOn ℝ S := by
    have he : S = Icc 0 T ×ˢ (univ : Set U) := by ext; simp [S]
    rw [he]; exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let i := ContinuousLinearMap.inr ℝ ℝ U
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F:=W) (fun _ : Fin k => i)
  apply (L.continuous.comp_continuousOn (h.continuousOn_iteratedFDerivWithin (m:=k) (by exact_mod_cast (le_top : (k:ℕ∞)≤⊤)) hs)).congr
  rintro ⟨t,x⟩ ht
  let a : ℝ × U := (t,0)
  let V := {p : ℝ × U | p.1 ∈ Icc (-t) (T-t)}
  have hV : UniqueDiffOn ℝ V := by
    have he : V = Icc (-t) (T-t) ×ˢ (univ : Set U) := by ext; simp [V]
    rw [he]; exact (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  have he : i ⁻¹' V = univ := by ext y; simpa [i,V,ContinuousLinearMap.inr_apply] using (show -t ≤ 0 ∧ 0 ≤ T-t from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hg : ContDiffOn ℝ ∞ (fun p => F (a+p)) V := h.comp (contDiffOn_const.add contDiffOn_id) (by intro p hp; exact ⟨by dsimp [a]; linarith [hp.1],by dsimp [a]; linarith [hp.2]⟩)
  have hv : a +ᵥ V = S := by
    ext p
    change (∃ y ∈ V, a + y = p) ↔ _
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨by dsimp [a]; linarith [hy.1], by dsimp [a]; linarith [hy.2]⟩
    · intro hp; refine ⟨p-a, ⟨?_,?_⟩,by abel⟩ <;> dsimp [a] <;> linarith [hp.1,hp.2]
  have hh := i.iteratedFDerivWithin_comp_right hg hV (he ▸ uniqueDiffOn_univ) (x:=x) (by change -t ≤ 0 ∧ 0 ≤ T-t; constructor <;> linarith [ht.1,ht.2]) (i:=k) (by exact_mod_cast (le_top : (k:ℕ∞)≤⊤))
  rw [he,iteratedFDerivWithin_univ,iteratedFDerivWithin_comp_add_left,hv] at hh
  simpa [Function.comp_def,i,a,L,S,ContinuousLinearMap.inr_apply] using hh
end JetSlab
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  let low := fun (s : Solution ι) (U L M N : ℝ) =>
    (∀ t∈Icc 0 U, ∀ x, ‖s.E (t,x)‖≤L ∧ ‖s.B (t,x)‖≤L) ∧
    (∀ i, ∀ t∈Icc 0 U, ∀ z w : Phase, |s.f i (t,z)-s.f i (t,w)|≤M*‖z-w‖) ∧
    ∀ t∈Icc 0 U, ∀ x y, ‖s.E (t,y)-s.E (t,x)‖≤N*‖y-x‖ ∧ ‖s.B (t,y)-s.B (t,x)‖≤N*‖y-x‖
  ∀ d, Admissible P d → ∀ H R : ℝ, 0≤H → ∃ L≥0, ∃ M≥0, ∃ N≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → low s U L M N
def H2 : Prop := ∀ (ι:Type) [Fintype ι] (P:Plasma ι),
  let I:=Icc (0:ℝ)
  let v:=fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹•p
  let pD:=partialDeriv
  let A:=fun (d:Datum ι) (U:ℝ) (n:Solution ι)=>(∀ i,ContDiffOn ℝ ∞ (n.f i) (densitySlab U))∧ContDiffOn ℝ ∞ n.E (fieldSlab U)∧ContDiffOn ℝ ∞ n.B (fieldSlab U)∧
  (∀ i,∀ t∈I U,∀ z,0≤n.f i (t,z))∧
  (∀ F∈({n.E,n.B}:Set Field),∃ G:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn G (I U)∧∀ t∈I U,(G t:Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧
  (∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈I U,tsupport (fun z=>n.f i (t,z)) ⊆ K)∧
  (∀ t∈I U,let dt:=fun (g:ℝ→Vec)=>derivWithin g (I U) t; (∀ i x p,derivWithin (fun r=>n.f i (r,x,p)) (I U) t+(∑ j,v p j*pD (fun y=>n.f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2))•(n.E (t,x)+cross (v p) (n.B (t,x)))) j*pD (fun w=>n.f i (t,x,w)) p j)=0)∧(∀ x,dt (fun r=>n.E (r,x)) - curl (fun y=>n.B (t,y)) x= -(∑ i,(P.charge i/P.ε₀)•∫ p:Vec,n.f i (t,x,p)•v p))∧(∀ x,dt (fun r=>n.B (r,x))+curl (fun y=>n.E (t,y)) x=0)∧(∀ x,divergence (fun y=>n.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*∫ p:Vec,n.f i (t,x,p))∧∀ x,divergence (fun y=>n.B (t,y)) x=0)∧
  (∀ i z,n.f i (0,z)=d.f₀ i z)∧(∀ x,n.E (0,x)=d.E₀ x)∧(∀ x,n.B (0,x)=d.B₀ x)∧∀ F∈({n.E,n.B}:Set Field),∀ k:ℕ,∃ C:ℝ,∀ t∈I U,∀ x,‖iteratedFDeriv ℝ k (fun y=>F (t,y)) x‖≤C
  let cap:=fun (R U:ℝ) (s:Solution ι)=>∀ i,∀ t∈I U,∀ x p,R<‖p‖→s.f i (t,x,p)=0
  let low:=fun (s:Solution ι) (U L M N:ℝ)=>
    (∀ t∈I U,∀ x,‖s.E (t,x)‖≤L∧‖s.B (t,x)‖≤L)∧
    (∀ i,∀ t∈I U,∀ z w:Phase,|s.f i (t,z)-s.f i (t,w)|≤M*‖z-w‖)∧
    ∀ t∈I U,∀ x y,‖s.E (t,y)-s.E (t,x)‖≤N*‖y-x‖∧‖s.B (t,y)-s.B (t,x)‖≤N*‖y-x‖
  let f:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>∑ i,‖iteratedFDeriv ℝ 2 (fun w=>s.f i (t,w)) z‖
  let e:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>‖iteratedFDeriv ℝ 2 (fun y=>s.E (t,y)) z.1‖+‖iteratedFDeriv ℝ 2 (fun y=>s.B (t,y)) z.1‖
  ∀ d,Admissible P d→∀ H R:ℝ,0≤H→∀ L M N:ℝ,0≤L→0≤M→0≤N→∃ D≥0,∃ K≥0,∀ U,0<U→U≤H→∀ s,A d U s→cap R U s→low s U L M N→∀ g:ℝ→ℝ,Continuous g→(∀ r∈I U,∀ w,f s r w+e s r w≤g r)→∀ t∈I U,∀ z,f s t z≤D+K*(∫ r in I t,1+g r)
def H3 : Prop := ∀ (ι:Type) [Fintype ι] (P:Plasma ι),
  let I:=Icc (0:ℝ)
  let v:=fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹•p
  let pD:=partialDeriv
  let A:=fun (d:Datum ι) (U:ℝ) (n:Solution ι)=>(∀ i,ContDiffOn ℝ ∞ (n.f i) (densitySlab U))∧ContDiffOn ℝ ∞ n.E (fieldSlab U)∧ContDiffOn ℝ ∞ n.B (fieldSlab U)∧
  (∀ i,∀ t∈I U,∀ z,0≤n.f i (t,z))∧
  (∀ F∈({n.E,n.B}:Set Field),∃ G:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn G (I U)∧∀ t∈I U,(G t:Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧
  (∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈I U,tsupport (fun z=>n.f i (t,z)) ⊆ K)∧
  (∀ t∈I U,let dt:=fun (g:ℝ→Vec)=>derivWithin g (I U) t; (∀ i x p,derivWithin (fun r=>n.f i (r,x,p)) (I U) t+(∑ j,v p j*pD (fun y=>n.f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2))•(n.E (t,x)+cross (v p) (n.B (t,x)))) j*pD (fun w=>n.f i (t,x,w)) p j)=0)∧(∀ x,dt (fun r=>n.E (r,x)) - curl (fun y=>n.B (t,y)) x= -(∑ i,(P.charge i/P.ε₀)•∫ p:Vec,n.f i (t,x,p)•v p))∧(∀ x,dt (fun r=>n.B (r,x))+curl (fun y=>n.E (t,y)) x=0)∧(∀ x,divergence (fun y=>n.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*∫ p:Vec,n.f i (t,x,p))∧∀ x,divergence (fun y=>n.B (t,y)) x=0)∧
  (∀ i z,n.f i (0,z)=d.f₀ i z)∧(∀ x,n.E (0,x)=d.E₀ x)∧(∀ x,n.B (0,x)=d.B₀ x)∧∀ F∈({n.E,n.B}:Set Field),∀ k:ℕ,∃ C:ℝ,∀ t∈I U,∀ x,‖iteratedFDeriv ℝ k (fun y=>F (t,y)) x‖≤C
  let cap:=fun (R U:ℝ) (s:Solution ι)=>∀ i,∀ t∈I U,∀ x p,R<‖p‖→s.f i (t,x,p)=0
  let low:=fun (s:Solution ι) (U L M N:ℝ)=>
    (∀ t∈I U,∀ x,‖s.E (t,x)‖≤L∧‖s.B (t,x)‖≤L)∧
    (∀ i,∀ t∈I U,∀ z w:Phase,|s.f i (t,z)-s.f i (t,w)|≤M*‖z-w‖)∧
    ∀ t∈I U,∀ x y,‖s.E (t,y)-s.E (t,x)‖≤N*‖y-x‖∧‖s.B (t,y)-s.B (t,x)‖≤N*‖y-x‖
  let f:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>∑ i,‖iteratedFDeriv ℝ 2 (fun w=>s.f i (t,w)) z‖
  let e:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>‖iteratedFDeriv ℝ 2 (fun y=>s.E (t,y)) z.1‖+‖iteratedFDeriv ℝ 2 (fun y=>s.B (t,y)) z.1‖
  ∀ d,Admissible P d→∀ H R:ℝ,0≤H→∀ L M N:ℝ,0≤L→0≤M→0≤N→∃ D≥0,∃ K≥0,∀ U,0<U→U≤H→∀ s,A d U s→cap R U s→low s U L M N→∀ g:ℝ→ℝ,Continuous g→(∀ r∈I U,∀ w,f s r w+e s r w≤g r)→∀ t∈I U,∀ z,e s t z≤D+K*(∫ r in I t,1+g r)
theorem main : H1 → H2 → H3 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro lo part field ι _ P v A cap d hd H R hH
  obtain ⟨L,hL,M,hM,N,hN,hlo⟩ := lo ι P d hd H R hH
  obtain ⟨a,ha,b,hb,hp⟩ := part ι P d hd H R hH L M N hL hM hN
  obtain ⟨c,hc,e,he,hf⟩ := field ι P d hd H R hH L M N hL hM hN
  refine ⟨a+c,add_nonneg ha hc,b+e,add_nonneg hb he,?_⟩
  intro U hU hUH s hs hR
  let f := fun (t : ℝ) (z : Phase) => ∑ i, ‖iteratedFDeriv ℝ 2 (fun w => s.f i (t,w)) z‖
  let E := fun (t : ℝ) (x : Vec) => ‖iteratedFDeriv ℝ 2 (fun y => s.E (t,y)) x‖
  let B := fun (t : ℝ) (x : Vec) => ‖iteratedFDeriv ℝ 2 (fun y => s.B (t,y)) x‖
  refine ⟨fun t z => f t z+(E t z.1+B t z.1),?_,?_,?_⟩
  · intro t ht x F hF
    have hf0 : 0≤f t (x,0) := Finset.sum_nonneg fun i _ => norm_nonneg _
    rcases Set.mem_insert_iff.mp hF with rfl | hF
    · change E t x ≤ f t (x,0)+(E t x+B t x); linarith [show 0≤B t x from norm_nonneg _]
    · rw [Set.mem_singleton_iff] at hF; subst F
      change B t x ≤ f t (x,0)+(E t x+B t x); linarith [show 0≤E t x from norm_nonneg _]
  · obtain ⟨ff,_,_,_,_,⟨Q,hQ,hq⟩,_,_,_,_,jets⟩ := hs
    have hbound (i : ι) : ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ z, ‖iteratedFDeriv ℝ 2 (fun w => s.f i (t,w)) z‖≤C := by
      have hj := (JetSlab.sliceJets hU (ff i) 2).norm.mono (show Icc 0 U ×ˢ Q ⊆ _ from fun p hp => hp.1)
      obtain ⟨C,hC⟩ := (isCompact_Icc.prod hQ).bddAbove_image hj
      refine ⟨max 0 C,?_⟩; intro t ht z
      by_cases hz : z∈Q
      · exact (hC ⟨(t,z),⟨ht,hz⟩,rfl⟩).trans (le_max_right _ _)
      · have hh : iteratedFDeriv ℝ 2 (fun w => s.f i (t,w)) z = 0 := by
          by_contra hn; exact hz (hq i t ht (support_iteratedFDeriv_subset 2 hn))
        rw [hh,norm_zero]; exact le_max_left _ _
    choose C hC using hbound
    obtain ⟨X,hX⟩ := jets s.E (by simp) 2
    obtain ⟨Y,hY⟩ := jets s.B (by simp) 2
    refine ⟨max 0 ((∑ i, C i)+(X+Y)),le_max_left _ _,?_⟩
    intro t ht z
    exact (add_le_add (Finset.sum_le_sum fun i _ => hC i t ht z) (add_le_add (hX t ht z.1) (hY t ht z.1))).trans (le_max_right _ _)
  · intro g hg hgb t ht z
    have hlow := hlo U hU hUH s hs hR
    have A₁ := hp U hU hUH s hs hR hlow g hg hgb t ht z
    have A₂ := hf U hU hUH s hs hR hlow g hg hgb t ht z
    rw [add_mul]; exact (add_le_add A₁ A₂).trans_eq (by ring)
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
