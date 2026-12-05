import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1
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
/- Modified: normalized Gauss datum and a single uniform low-control constant. -/
namespace NormalizedControl
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def moment (a : ι) := P.mass a * P.c
def fNorm (g : ι → Phase → ℝ) (a : ι) (z : Phase) := (moment P a)^3 * g a (z.1,moment P a • z.2)
theorem jac {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (h : 0 < r) (g : Vec → F) : (r^3) • (∫ p : Vec, g (r • p)) = ∫ p, g p := by
  rw [Measure.integral_comp_smul_of_nonneg volume g r (hR := h.le)]
  simp [Vec, smul_smul, h.ne']
def datum (d : Datum ι) : Datum ι := ⟨fNorm P d.f₀,d.E₀,fun x => P.c • d.B₀ x⟩
def phaseEquiv (r : ℝ) (hr : r ≠ 0) : Phase ≃ₜ Phase := (Homeomorph.refl Vec).prodCongr (Homeomorph.smul (Units.mk0 r hr))
theorem partial_mul (g : Vec → ℝ) (a : ℝ) (x : Vec) (i) : partialDeriv (fun y => a * g y) x i = a * partialDeriv g x i := by
  unfold partialDeriv; change fderiv ℝ (a • g) x _ = _; rw [fderiv_const_smul_field]; rfl
theorem div_scale (F : Vec → Vec) (b : ℝ) (x : Vec) : divergence (fun y => b • F y) x = b * divergence F x := by
  unfold divergence; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply partial_mul
theorem adm (d : Datum ι) (h : Admissible P d) : Admissible P (datum P d) := by
  obtain ⟨hf,hE,hB,e,b,de,db⟩ := h
  refine ⟨?_,hE,?_,e,b.const_smul P.c,?_,?_⟩
  · intro a
    have hm := mul_pos (P.mass_pos a) P.c_pos
    refine ⟨?_,((hf a).2.1.comp_homeomorph (phaseEquiv _ hm.ne')).smul_left (f := fun _ => (moment P a)^3),fun z => mul_nonneg (pow_nonneg hm.le _) ((hf a).2.2 _)⟩
    apply contDiff_const.mul; apply (hf a).1.comp; exact contDiff_fst.prodMk (contDiff_snd.const_smul (moment P a))
  · refine ⟨hB.1.const_smul P.c,?_⟩; intro n; obtain ⟨C,hC⟩ := hB.2 n
    refine ⟨‖P.c‖ * C,fun x => ?_⟩; change ‖iteratedFDeriv ℝ n (fun y => P.c • d.B₀ y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((contDiff_infty.mp hB.1 n).contDiffAt),norm_smul]; gcongr; apply hC
  · intro x; change divergence d.E₀ x = _; rw [de]; congr 1; unfold chargeDensity; apply Finset.sum_congr rfl; intro i _; congr 1
    change _ = ∫ v : Vec, (moment P i)^3 * d.f₀ i (x,moment P i • v)
    rw [integral_const_mul]; exact (jac _ (mul_pos (P.mass_pos i) P.c_pos) (fun v => d.f₀ i (x,v))).symm
  · intro x; change divergence (fun y => P.c • d.B₀ y) x = 0; rw [div_scale,db,mul_zero]
private lemma common {α : Type} [Fintype α] (a : α → ℝ) : ∃ J≥0, ∀ i, a i ≤ J := by
  exact ⟨∑ i, |a i|,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun i => (le_abs_self _).trans (Finset.single_le_sum (fun j (_ : j∈Finset.univ) => abs_nonneg (a j)) (Finset.mem_univ i))⟩
end
end NormalizedControl
open NormalizedControl OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro ι _ P d hd m g ctl
  have had : Admissible P g := adm P d hd
  refine ⟨had,?_⟩
  choose A hA using fun i => (had.1 i).1.continuous.bounded_above_of_compact_support (had.1 i).2.1
  choose R hR using fun i => (had.1 i).2.1.isBounded.exists_norm_le
  choose L hL using fun i => ((had.1 i).1.continuous_fderiv (by simp)).bounded_above_of_compact_support ((had.1 i).2.1.fderiv ℝ)
  choose E hE using had.2.1.2
  choose B hB using had.2.2.1.2
  obtain ⟨a,ha,hab⟩ := common A
  obtain ⟨r,hr,hrb⟩ := common R
  obtain ⟨l,hl,hlb⟩ := common L
  obtain ⟨e,he,heb⟩ := common (fun k : Fin 3 => E k)
  obtain ⟨b,hb,hbb⟩ := common (fun k : Fin 3 => B k)
  let J := a+r+l+e+b
  refine ⟨J,by positivity,fun i z => (hA i z).trans ((hab i).trans (by dsimp [J]; linarith)),fun i z hz => (hR i _ (subset_tsupport _ hz)).trans ((hrb i).trans (by dsimp [J]; linarith)),?_,?_⟩
  · intro i z w
    apply (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le (fun x _ => (had.1 i).1.differentiable (by simp) x) _ (mem_univ _) (mem_univ _)
    intro x _; exact (hL i x).trans ((hlb i).trans (by dsimp [J]; linarith))
  · intro F hF k hk x
    let j : Fin 3 := ⟨k,by omega⟩
    rcases mem_insert_iff.mp hF with rfl | h
    · exact (hE k x).trans ((heb j).trans (by dsimp [J]; linarith))
    · rw [mem_singleton_iff] at h; subst F; exact (hB k x).trans ((hbb j).trans (by dsimp [J]; linarith))
