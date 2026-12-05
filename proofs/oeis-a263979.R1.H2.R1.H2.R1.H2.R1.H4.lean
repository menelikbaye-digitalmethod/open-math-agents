import OMAReductions.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- Selected portions of PrimeNumberTheoremAnd, commit 3853b4ba456ebf0d441e46c68df49231b5ec0d8a.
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

/- HeckeModeBudget -/
section
namespace A263979HeckeBudget
private theorem negative_half {X : ℝ} (hX : 10000000000 ≤ X) :
    X ^ (-(1 / 2) : ℝ) ≤ 1 / 100000 := by
  rw [Real.rpow_neg (by linarith : 0 ≤ X)]
  simp only [one_div]
  apply (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith : 0 < X) _) (by norm_num)).2
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by linarith : (100000 : ℝ)^2 ≤ X)
private theorem negative_tenth {X : ℝ} (hX : 10000000000 ≤ X) :
    X ^ (-(1 / 10) : ℝ) ≤ 1 / 10 := by
  rw [Real.rpow_neg (by linarith : 0 ≤ X)]
  simp only [one_div]
  apply (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith : 0 < X) _) (by norm_num)).2
  rw [Real.le_rpow_inv_iff_of_pos (by norm_num) (by linarith : 0 ≤ X)
    (by norm_num : 0 < (10 : ℝ))]
  norm_num [Real.rpow_natCast]
  exact hX
theorem high_pair_numerator {X β M : ℝ} (hX : 10000000000 ≤ X)
    (hβlo : 1 / 2 ≤ β) (hβhi : β ≤ 1) (hM : 2 ≤ M) :
    (if 9 / 10 ≤ β then M else 10) * X ^ (β - 1) + 10 * X ^ (-β) ≤
      M + 2 / 100 := by
  have hXone : 1 ≤ X := by linarith
  by_cases hβ : 9 / 10 ≤ β
  · rw [if_pos hβ]
    have h₁ : X ^ (β - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hXone (sub_nonpos.mpr hβhi)
    have h₂ := (Real.rpow_le_rpow_of_exponent_le hXone (show -β ≤ -(1 / 2) by linarith)).trans
      (negative_half hX)
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ M by linarith)]
  · rw [if_neg hβ]
    have hs := negative_tenth hX
    have h₁ := (Real.rpow_le_rpow_of_exponent_le hXone
      (show β - 1 ≤ -(1 / 10) by linarith)).trans hs
    have h₂ := (Real.rpow_le_rpow_of_exponent_le hXone
      (show -β ≤ -(1 / 10) by linarith)).trans hs
    linarith
end A263979HeckeBudget
end

/- RadialCellBound -/
section
namespace A263979RadialCell
theorem center_bounds (L δ ε a m s c : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hm : m = L+δ) (ha : L ≤ a) (ha' : a ≤ L+2*δ)
    (hs : |Real.sin m-s| ≤ ε) (hc : |Real.cos m-c| ≤ ε) :
    |Real.sin a| ≤ |s|+ε+δ ∧
    |Real.sin a-a*Real.cos a| ≤ |s-m*c|+(1+m)*ε+(L+2*δ)*δ := by
  have hdist : |a-m| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
  have hm₀ : 0 ≤ m := by linarith
  have hR : 0 ≤ L+2*δ := by linarith
  have hs₀ := Real.abs_sin_sub_sin_le a m
  have hsin : |Real.sin a| ≤ |s|+ε+δ := by
    calc
      _ = |(Real.sin a-Real.sin m)+(Real.sin m-s)+s| := by ring_nf
      _ ≤ |(Real.sin a-Real.sin m)+(Real.sin m-s)|+|s| := abs_add_le _ _
      _ ≤ _ := by linarith only [abs_add_le (Real.sin a-Real.sin m) (Real.sin m-s),hs₀,hdist,hs]
  let f := fun x : ℝ => Real.sin x-x*Real.cos x
  have hf (x : ℝ) : HasDerivAt f (x*Real.sin x) x := by
    have hd := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
    rw [show x*Real.sin x = Real.cos x-(1*Real.cos x+x*(-Real.sin x)) by ring]
    exact hd
  have hbound (x : ℝ) (hx : x ∈ Set.Icc L (L+2*δ)) : ‖deriv f x‖ ≤ L+2*δ := by
    rw [(hf x).deriv,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hL.trans hx.1)]
    simpa only [mul_one] using mul_le_mul hx.2 (Real.abs_sin_le_one x) (abs_nonneg _) hR
  have hv := (convex_Icc L (L+2*δ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hf x).differentiableAt) hbound (x := m) (y := a)
    (show m ∈ Set.Icc L (L+2*δ) from ⟨by linarith,by linarith⟩) ⟨ha,ha'⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hv
  have hcenter : |f m-(s-m*c)| ≤ (1+m)*ε := by
    rw [show f m-(s-m*c) = (Real.sin m-s)-m*(Real.cos m-c) by dsimp [f]; ring]
    calc
      _ ≤ |Real.sin m-s|+|m*(Real.cos m-c)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hm₀]; linarith only [hs,mul_le_mul_of_nonneg_left hc hm₀]
  refine ⟨hsin,?_⟩
  calc
    |f a| = |(f a-f m)+(f m-(s-m*c))+(s-m*c)| := by ring_nf
    _ ≤ |(f a-f m)+(f m-(s-m*c))|+|s-m*c| := abs_add_le _ _
    _ ≤ _ := by
      linarith only [abs_add_le (f a-f m) (f m-(s-m*c)),hcenter,hv,mul_le_mul_of_nonneg_left hdist hR]
theorem normalizer_lower :
    (66604/10000:ℝ) ≤ (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3 := by
  have hexp : (665135/1000:ℝ) < Real.exp (13/2) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 21)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have hneg := Real.exp_pos (-(13/2))
  rw [le_div_iff₀ (by norm_num),Real.cosh_eq,Real.sinh_eq]
  linarith only [hexp,hneg]
noncomputable def factor (L : ℝ) : ℝ :=
  ((L^2+(13/2)^2)/(34657359/100000000)^2+401/100)/((66604/10000)*L^3)
private theorem factor_eq (x : ℝ) (hx : 0 < x) :
    factor x = 1/((66604/10000)*(34657359/100000000)^2*x) +
      (((13/2:ℝ)^2/(34657359/100000000)^2)+401/100)/((66604/10000)*x^3) := by
  unfold factor
  field_simp
  ring
theorem factor_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : factor y ≤ factor x := by
  rw [factor_eq x hx,factor_eq y (hx.trans_le hxy)]
  apply add_le_add
  · apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hxy (by norm_num)
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 3) (by norm_num)
theorem quotient_factor (t L : ℝ) (w : ℂ) (hL : 0 < L) (ha : L ≤ w.re)
    (hrad : (Real.log 2/2)^2*(t^2+4) ≤ w.re^2+(13/2)^2+401/100*(Real.log 2/2)^2) :
    let D : ℝ := (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3
    (t^2+4)*‖(Complex.sin w-w*Complex.cos w)/((D:ℂ)*w^3)‖ ≤
      factor L * ‖Complex.sin w-w*Complex.cos w‖ := by
  let h := Real.log 2/2
  let D : ℝ := (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3
  let q : ℝ := 34657359/100000000
  let d : ℝ := 66604/10000
  have hq : 0 < q := by norm_num [q]
  have hd : 0 < d := by norm_num [d]
  have hD : d ≤ D := normalizer_lower
  have hD' : 0 < D := hd.trans_le hD
  have hh : q ≤ h := by dsimp [q,h]; linarith only [Real.log_two_gt_d9]
  have hh' : 0 < h := hq.trans_le hh
  have hw : 0 < w.re := hL.trans_le ha
  have hw' : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm _)
  have hbase : 0 ≤ w.re^2+(13/2:ℝ)^2 := by positivity
  have ht : t^2+4 ≤ (w.re^2+(13/2:ℝ)^2)/q^2+401/100 := by
    change h^2*(t^2+4) ≤ w.re^2+(13/2)^2+401/100*h^2 at hrad
    have he : t^2+4-401/100 ≤ (w.re^2+(13/2:ℝ)^2)/h^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hrad]
    have hh₂ := div_le_div_of_nonneg_left hbase (pow_pos hq 2) (pow_le_pow_left₀ hq.le hh 2)
    linarith only [he,hh₂]
  have hcoef : (t^2+4)/(D*‖w‖^3) ≤ factor w.re := by
    change _ ≤ ((w.re^2+(13/2)^2)/q^2+401/100)/(d*w.re^3)
    calc
      _ ≤ (t^2+4)/(d*w.re^3) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul hD (pow_le_pow_left₀ hw.le (Complex.re_le_norm _) 3) (by positivity) hD'.le
      _ ≤ _ := div_le_div_of_nonneg_right ht (by positivity)
  change (t^2+4)*‖(Complex.sin w-w*Complex.cos w)/((D:ℂ)*w^3)‖ ≤ _
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD']
  calc
    _ = ((t^2+4)/(D*‖w‖^3))*‖Complex.sin w-w*Complex.cos w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef.trans (factor_anti hL ha)) (norm_nonneg _)
end A263979RadialCell
end

/- RadialShape -/
section
namespace A263979RadialShape
noncomputable def disk (b r : ℝ) : ℝ :=
  r * ∑' k : ℕ, ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
noncomputable def profile (b x : ℝ) : ℝ := disk b (1-x^2)
private theorem sq_rad_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ 1-x^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1+x by linarith [hx.1]) (sub_nonneg.mpr hx.2)]
theorem profile_nonneg (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ profile b x := by
  have hr := sq_rad_nonneg hx
  unfold profile disk
  exact mul_nonneg hr (tsum_nonneg fun k => by positivity)
theorem profile_as_series (b x : ℝ) : profile b x =
    ∑' k : ℕ, (b^2/4)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ)) * (1-x^2)^(k+1) := by
  unfold profile disk
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [mul_pow,pow_succ (1-x^2)]
  ring
end A263979RadialShape
end

/- RadialRegularity -/
section
namespace A263979RadialShape
private noncomputable def coefficient (k : ℕ) : ℝ :=
  1 / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
private theorem coefficient_radius :
    (FormalMultilinearSeries.ofScalars ℝ coefficient).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (by positivity)) _
    (Real.summable_pow_div_factorial (r:ℝ))
  intro k
  rw [FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs,abs_of_nonneg
    (by unfold coefficient; positivity)]
  calc
    coefficient k * (r:ℝ)^k = (r:ℝ)^k/((k.factorial:ℝ)*((k+1).factorial:ℝ)) := by
      unfold coefficient
      ring
    _ ≤ (r:ℝ)^k/(k.factorial:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (k+1))
private theorem series_analytic (x : ℝ) :
    AnalyticAt ℝ (FormalMultilinearSeries.ofScalarsSum coefficient) x := by
  let p := FormalMultilinearSeries.ofScalars ℝ coefficient
  have hrad : p.radius = ⊤ := coefficient_radius
  have hp := p.hasFPowerSeriesOnBall (by simp [hrad])
  apply hp.analyticAt_of_mem
  rw [hrad]
  simp
theorem disk_analyticAt (b r : ℝ) : AnalyticAt ℝ (disk b) r := by
  have h : disk b = fun t : ℝ =>
      t * FormalMultilinearSeries.ofScalarsSum coefficient ((b^2/4)*t) := by
    funext t
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    unfold disk
    congr 1
    apply tsum_congr
    intro k
    simp only [smul_eq_mul,coefficient]
    ring
  rw [h]
  exact analyticAt_id.mul ((series_analytic _).comp
    (analyticAt_const.mul analyticAt_id))
theorem profile_analyticAt (b x : ℝ) : AnalyticAt ℝ (profile b) x :=
  (disk_analyticAt b _).comp (analyticAt_const.sub (analyticAt_id.pow 2))
theorem profile_contDiff_one (b : ℝ) : ContDiff ℝ 1 (profile b) :=
  contDiff_iff_contDiffAt.mpr fun x => (profile_analyticAt b x).contDiffAt
end A263979RadialShape
end

/- RadialBetaIntegral -/
section
namespace A263979RadialBeta
open MeasureTheory
theorem beta_integral_recurrence (n : ℕ) :
    (2*(n:ℝ)+3)*(∫ x in (-1:ℝ)..1, (1-x^2)^(n+1)) =
    (2*(n:ℝ)+2)*(∫ x in (-1:ℝ)..1, (1-x^2)^n) := by
  let f (x : ℝ) := x*(1-x^2)^(n+1)
  let u (x : ℝ) := (2*(n:ℝ)+3)*(1-x^2)^(n+1)
  let v (x : ℝ) := (2*(n:ℝ)+2)*(1-x^2)^n
  have hderiv (x : ℝ) : HasDerivAt f (u x-v x) x := by
    have h := (hasDerivAt_id x).mul
      (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).pow (n+1))
    apply h.congr_deriv
    change 1*(1-x^2)^(n+1)+x*((n+1:ℕ)*(1-x^2)^(n+1-1)*(0-(2:ℕ)*x^(2-1)*1)) = u x-v x
    simp only [u,v, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, pow_one,
      Nat.cast_ofNat, one_mul, mul_one, zero_sub, pow_succ (1-x^2) n]
    ring
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hv : Continuous v := by dsimp [v]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
    (fun x _ => hderiv x) ((hu.sub hv).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)] at h
  dsimp [u,v,f] at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  norm_num at h
  linarith
theorem beta_integral (n : ℕ) :
    (∫ x in (-1:ℝ)..1, (1-x^2)^n) = 2*4^n*(n.factorial:ℝ)^2 / ((2*n+1).factorial:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h := beta_integral_recurrence n
    rw [ih] at h
    have h₀ : (0:ℝ)<(2*n+1).factorial := by positivity
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega, Nat.factorial_succ ((2*n+1)+1),
      Nat.factorial_succ (2*n+1), Nat.factorial_succ n, pow_succ (4:ℝ)]
    push_cast
    apply (eq_div_iff (by positivity)).mpr
    field_simp at h
    linear_combination (2*(n:ℝ)+2)*h
end A263979RadialBeta
end

/- RadialNormalizer -/
section
namespace A263979RadialNormalizer
open MeasureTheory
theorem hasSum_normalizer (b : ℝ) (hb : b ≠ 0) :
    HasSum (fun n : ℕ => 2 * ((n : ℝ) + 1) * b ^ (2*n) / ((2*n+3).factorial : ℝ))
      ((b * Real.cosh b - Real.sinh b) / b^3) := by
  let a (n : ℕ) : ℝ := b * (b ^ (2*n) / ((2*n).factorial : ℝ)) -
    b ^ (2*n+1) / ((2*n+1).factorial : ℝ)
  have hs : HasSum a (b * Real.cosh b - Real.sinh b) :=
    ((Real.hasSum_cosh b).mul_left b).sub (Real.hasSum_sinh b)
  have ha : a 0 = 0 := by norm_num [a]
  have hshift : HasSum (fun n : ℕ => a (n+1)) (b * Real.cosh b - Real.sinh b) := by
    simpa [ha] using (hasSum_nat_add_iff' 1).2 hs
  have hterm (n : ℕ) : a (n+1) / b^3 =
      2 * ((n : ℝ) + 1) * b ^ (2*n) / ((2*n+3).factorial : ℝ) := by
    have hf : ((2*n+3).factorial : ℝ) = ((2:ℝ)*n+3) * ((2*n+2).factorial : ℝ) := by
      rw [show 2*n+3 = (2*n+2)+1 by omega, Nat.factorial_succ]
      push_cast
      ring
    dsimp only [a]
    rw [show 2*(n+1) = 2*n+2 by omega, show 2*n+2+1 = 2*n+3 by omega, hf]
    rw [show 2*n+3 = (2*n+2)+1 by omega, pow_succ b (2*n+2), pow_add b (2*n) 2]
    have hfactorial : ((2*n+2).factorial : ℝ) ≠ 0 := by positivity
    have hlinear : (2:ℝ)*n+3 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [← hterm]
  exact hshift.div_const _
theorem integrated_radial_series (b : ℝ) (hb : b ≠ 0) :
    (∫ x in (-1 : ℝ)..1,
      ∑' n : ℕ, (b^2/4)^n / ((n.factorial : ℝ)*((n+1).factorial : ℝ)) *
        (1-x^2)^(n+1)) = 4 * ((b * Real.cosh b - Real.sinh b) / b^3) := by
  let coeff (n : ℕ) : ℝ := (b^2/4)^n / ((n.factorial : ℝ)*((n+1).factorial : ℝ))
  let g (n : ℕ) (x : ℝ) := coeff n * (1-x^2)^(n+1)
  have hc (n : ℕ) : 0 ≤ coeff n := by dsimp [coeff]; positivity
  have hcoeff : Summable coeff := by
    apply Summable.of_nonneg_of_le hc _ (Real.summable_pow_div_factorial (b^2/4))
    intro n
    dsimp [coeff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hp : (1 : ℝ) ≤ ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
    exact le_mul_of_one_le_right (by positivity) hp
  have hpoint (n : ℕ) (x : ℝ) (hx : x ∈ Set.uIoc (-1 : ℝ) 1) :
      ‖g n x‖ ≤ coeff n := by
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hlo : 0 ≤ x+1 := by linarith [hx.1]
    have hhi : 0 ≤ 1-x := by linarith [hx.2]
    have h : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg hlo hhi]
    have hu : 1-x^2 ≤ 1 := by linarith [sq_nonneg x]
    have hg : 0 ≤ g n x := mul_nonneg (hc n) (pow_nonneg h _)
    rw [Real.norm_eq_abs, abs_of_nonneg hg]
    exact mul_le_of_le_one_right (hc n) (pow_le_one₀ h hu)
  have hsum : HasSum (fun n : ℕ => ∫ x in (-1 : ℝ)..1, g n x)
      (∫ x in (-1 : ℝ)..1, ∑' n : ℕ, g n x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => coeff n) (fun n => ?_) (fun n => Filter.Eventually.of_forall (hpoint n))
      (.of_forall fun _ _ => hcoeff) intervalIntegrable_const (.of_forall fun x hx => ?_)
    · exact (show Continuous (g n) by dsimp [g]; fun_prop).aestronglyMeasurable
    · exact (Summable.of_norm_bounded hcoeff (fun n => hpoint n x hx)).hasSum
  have hint (n : ℕ) : (∫ x in (-1 : ℝ)..1, g n x) =
      4 * (2 * ((n : ℝ) + 1) * b^(2*n) / ((2*n+3).factorial : ℝ)) := by
    dsimp only [g, coeff]
    rw [intervalIntegral.integral_const_mul, A263979RadialBeta.beta_integral (n+1),
      show 2*(n+1)+1 = 2*n+3 by omega]
    have hf : ((n+1).factorial : ℝ) = ((n:ℝ)+1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_pow, ← pow_mul, pow_succ (4:ℝ), hf]
    have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hfac : ((2*n+3).factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
  have htotal := (hasSum_normalizer b hb).mul_left 4
  change (∫ x in (-1 : ℝ)..1, ∑' n : ℕ, g n x) = _
  rw [hsum.tsum_eq.symm, tsum_congr hint, htotal.tsum_eq]
theorem normalizer_pos (b : ℝ) (hb : b ≠ 0) :
    0 < (b * Real.cosh b - Real.sinh b) / b^3 := by
  have hh := hasSum_normalizer b hb
  have h := hh.summable.sum_le_tsum {0} (fun n _ => by
    rw [pow_mul b 2 n]
    positivity)
  rw [hh.tsum_eq] at h
  norm_num at h
  linarith
theorem logarithmic_radial_normalization (b h : ℝ) (hb : b ≠ 0) (hh : h ≠ 0) :
    let D := (b * Real.cosh b - Real.sinh b) / b^3
    (∫ u in -h..h, (1-(u/h)^2) *
      (∑' n : ℕ, ((b^2/4)*(1-(u/h)^2))^n /
        ((n.factorial : ℝ)*((n+1).factorial : ℝ))) / (4*h*D)) = 1 := by
  let D := (b * Real.cosh b - Real.sinh b) / b^3
  let F (x : ℝ) := ∑' n : ℕ, (b^2/4)^n / ((n.factorial : ℝ)*((n+1).factorial : ℝ)) *
    (1-x^2)^(n+1)
  have hD : D ≠ 0 := (normalizer_pos b hb).ne'
  have hscale := intervalIntegral.integral_comp_div (a := -h) (b := h) F hh
  simp only [neg_div,div_self hh,smul_eq_mul] at hscale
  have hintegral : (∫ u in -h..h, F (u/h)) = h * (4 * D) := by
    rw [hscale, show (∫ x in (-1 : ℝ)..1, F x) = 4 * D from integrated_radial_series b hb]
  change (∫ u in -h..h, _ / (4*h*D)) = 1
  rw [intervalIntegral.integral_div]
  have heq (u : ℝ) : (1-(u/h)^2) *
      (∑' n : ℕ, ((b^2/4)*(1-(u/h)^2))^n /
        ((n.factorial : ℝ)*((n+1).factorial : ℝ))) = F (u/h) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [mul_pow, pow_succ (1-(u/h)^2)]
    ring
  simp_rw [heq]
  rw [hintegral]
  field_simp
end A263979RadialNormalizer
end

/- RadialMixedMoments -/
section
namespace A263979RadialMixed
open MeasureTheory
private theorem even_moment_recurrence (n q : ℕ) :
    (2*(n:ℝ)+2*(q:ℝ)+3) * (∫ x in (-1:ℝ)..1, x^(2*(n+1))*(1-x^2)^q) =
    (2*(n:ℝ)+1) * (∫ x in (-1:ℝ)..1, x^(2*n)*(1-x^2)^q) := by
  let F (x : ℝ) := x^(2*n+1)*(1-x^2)^(q+1)
  let A (x : ℝ) := (2*(n:ℝ)+1)* (x^(2*n)*(1-x^2)^q)
  let B (x : ℝ) := (2*(n:ℝ)+2*(q:ℝ)+3)* (x^(2*(n+1))*(1-x^2)^q)
  have hderiv (x : ℝ) : HasDerivAt F (A x-B x) x := by
    have h := ((hasDerivAt_id x).pow (2*n+1)).mul
      (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).pow (q+1))
    apply h.congr_deriv
    change (↑(2*n+1 : ℕ):ℝ)*x^(2*n+1-1)*1*(1-x^2)^(q+1) +
      x^(2*n+1)*((↑(q+1 : ℕ):ℝ)*(1-x^2)^(q+1-1)*(0-(2:ℕ)*x^(2-1)*1)) = A x-B x
    simp only [A,B,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      show (2:ℕ)-1 = 1 by decide,pow_one,mul_one,zero_sub,pow_succ (1-x^2) q,
      show 2*(n+1) = 2*n+2 by omega,pow_add x (2*n) 2,pow_succ x (2*n)]
    ring
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
    (fun x _ => hderiv x) ((hA.sub hB).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at h
  dsimp [A,B,F] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  norm_num at h
  linarith
theorem even_mixed_moment (n q : ℕ) :
    (∫ x in (-1:ℝ)..1, x^(2*n)*(1-x^2)^q) =
    2*4^q*((2*n).factorial:ℝ)*(q.factorial:ℝ)*((n+q).factorial:ℝ) /
      ((n.factorial:ℝ)*((2*n+2*q+1).factorial:ℝ)) := by
  induction n with
  | zero => simpa [pow_two, mul_assoc] using A263979RadialBeta.beta_integral q
  | succ n ih =>
    let k := 2*n+2*q+1
    have h := even_moment_recurrence n q
    rw [ih] at h
    have hmul : (2*(n:ℝ)+2*(q:ℝ)+3) ≠ 0 := by positivity
    apply (mul_left_cancel₀ hmul)
    rw [h]
    have h1 : 2*(n+1) = (2*n)+1+1 := by omega
    have h2 : n+1+q = (n+q)+1 := by omega
    have h3 : 2*(n+1)+2*q+1 = k+1+1 := by dsimp [k]; omega
    rw [h3,h1,h2,Nat.factorial_succ ((2*n)+1),Nat.factorial_succ (2*n),
      Nat.factorial_succ (n+q),Nat.factorial_succ (k+1),Nat.factorial_succ k,
      Nat.factorial_succ n]
    dsimp only [k]
    push_cast
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hq : 2*(n:ℝ)+2*(q:ℝ)+2 ≠ 0 := by positivity
    have hq' : 2*(n:ℝ)+2*(q:ℝ)+1+1 ≠ 0 := by positivity
    field_simp
    ring
end A263979RadialMixed
end

/- RadialTransform -/
section
namespace A263979RadialTransform
open MeasureTheory Finset
private noncomputable def diskCoeff (b : ℝ) (k : ℕ) : ℝ :=
  (b^2/4)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
private theorem diskCoeff_nonneg (b : ℝ) (k : ℕ) : 0 ≤ diskCoeff b k := by
  unfold diskCoeff
  positivity
private theorem diskCoeff_summable (b : ℝ) : Summable (diskCoeff b) := by
  apply Summable.of_nonneg_of_le (diskCoeff_nonneg b) _ (Real.summable_pow_div_factorial (b^2/4))
  intro k
  unfold diskCoeff
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hk : (1:ℝ) ≤ (k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  exact le_mul_of_one_le_right (by positivity) hk
private noncomputable def cosineCoeff (z : ℂ) (n : ℕ) : ℂ :=
  (-z^2)^n / ((2*n).factorial:ℂ)
private theorem cosineCoeff_norm (z : ℂ) (n : ℕ) :
    ‖cosineCoeff z n‖ = ‖z‖^(2*n) / ((2*n).factorial:ℝ) := by
  unfold cosineCoeff
  rw [norm_div, norm_pow, norm_neg, norm_pow, ←pow_mul]
  simp
private theorem cosineCoeff_summable (z : ℂ) : Summable (fun n => ‖cosineCoeff z n‖) := by
  simp only [cosineCoeff_norm]
  have hinj : Function.Injective (fun n : ℕ => 2*n) := by
    intro i j h
    change 2*i = 2*j at h
    omega
  exact (Real.summable_pow_div_factorial ‖z‖).comp_injective hinj
private noncomputable def term (b : ℝ) (z : ℂ) (p : ℕ × ℕ) (x : ℝ) : ℂ :=
  (((diskCoeff b p.1 * (1-x^2)^(p.1+1) : ℝ) : ℂ)) *
    (cosineCoeff z p.2 * ((x : ℂ)^(2*p.2)))
private noncomputable def majorant (b : ℝ) (z : ℂ) (p : ℕ × ℕ) : ℝ :=
  diskCoeff b p.1 * ‖cosineCoeff z p.2‖
private theorem majorant_summable (b : ℝ) (z : ℂ) : Summable (majorant b z) := by
  exact (diskCoeff_summable b).mul_of_nonneg (cosineCoeff_summable z)
    (diskCoeff_nonneg b) (fun n => norm_nonneg (cosineCoeff z n))
private theorem term_bound (b : ℝ) (z : ℂ) (p : ℕ × ℕ) {x : ℝ}
    (hx : x ∈ Set.uIoc (-1:ℝ) 1) : ‖term b z p x‖ ≤ majorant b z p := by
  rw [Set.uIoc_of_le (by norm_num)] at hx
  have hn : 0 ≤ 1-x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith [hx.1]) (sub_nonneg.mpr hx.2)]
  have habs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le,hx.2⟩
  have hu : 1-x^2 ≤ 1 := by linarith [sq_nonneg x]
  have h₁ := pow_le_one₀ hn hu (n := p.1+1)
  have h₂ := pow_le_one₀ (abs_nonneg x) habs (n := 2*p.2)
  have hdc := diskCoeff_nonneg b p.1
  unfold term majorant
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg hdc (pow_nonneg hn _)), norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (diskCoeff b p.1 * 1) * (‖cosineCoeff z p.2‖ * 1) := by gcongr
    _ = _ := by simp
set_option maxHeartbeats 800000 in
private theorem term_sum (b : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.uIoc (-1:ℝ) 1) :
    HasSum (fun p : ℕ × ℕ => term b z p x)
      ((A263979RadialShape.profile b x : ℂ) * Complex.cos (z*x)) := by
  let l (k : ℕ) : ℝ := diskCoeff b k*(1-x^2)^(k+1)
  let r (n : ℕ) : ℂ := cosineCoeff z n * (x:ℂ)^(2*n)
  have hs : Summable (fun p : ℕ × ℕ => (l p.1 : ℂ) * r p.2) :=
    Summable.of_norm_bounded (majorant_summable b z) (fun p => term_bound b z p hx)
  rw [Set.uIoc_of_le (by norm_num)] at hx
  have hn : 0 ≤ 1-x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith [hx.1]) (sub_nonneg.mpr hx.2)]
  have hu : 1-x^2 ≤ 1 := by linarith [sq_nonneg x]
  have hreal : HasSum l (A263979RadialShape.profile b x) := by
    rw [A263979RadialShape.profile_as_series]
    have hl : Summable l := Summable.of_nonneg_of_le
      (fun k => mul_nonneg (diskCoeff_nonneg b k) (pow_nonneg hn _))
      (fun k => mul_le_of_le_one_right (diskCoeff_nonneg b k) (pow_le_one₀ hn hu))
      (diskCoeff_summable b)
    exact hl.hasSum
  have hl : HasSum (fun k : ℕ => (l k : ℂ)) (A263979RadialShape.profile b x : ℂ) :=
    Complex.hasSum_ofReal.mpr hreal
  have hr : HasSum r (Complex.cos (z*x)) := by
    have hrEq : r = fun n : ℕ => (-1)^n * (z*x)^(2*n) / ((2*n).factorial:ℂ) := by
      funext n
      unfold r cosineCoeff
      rw [neg_pow, pow_mul, mul_pow]
      ring
    rw [hrEq]
    exact Complex.hasSum_cos (z*x)
  have hh := HasSum.mul hl hr hs
  exact hh
private theorem integrated_term (b : ℝ) (z : ℂ) (k n : ℕ) :
    (∫ x in (-1:ℝ)..1, term b z (k,n) x) =
    (8:ℂ) * ((k+n+1).factorial:ℂ) * ((b:ℂ)^2)^k * (-z^2)^n /
      ((k.factorial:ℂ)*(n.factorial:ℂ)*((2*(k+n)+3).factorial:ℂ)) := by
  have hterm : (fun x => term b z (k,n) x) = fun x : ℝ =>
      ((diskCoeff b k : ℂ)* cosineCoeff z n) *
        (((x^(2*n)*(1-x^2)^(k+1) : ℝ) : ℂ)) := by
    funext x
    simp only [term, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [hterm, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    A263979RadialMixed.even_mixed_moment]
  unfold diskCoeff cosineCoeff
  push_cast
  rw [div_pow, pow_succ (4:ℂ), show n+(k+1)=k+n+1 by omega,
    show 2*n+2*(k+1)+1=2*(k+n)+3 by omega]
  have h₁ : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h₂ : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h₃ : ((k+1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+1)
  have h₄ : ((2*n).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*n)
  have h₅ : ((2*(k+n)+3).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*(k+n)+3)
  have h₆ : (4:ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring
theorem cosine_transform_series (b : ℝ) (z : ℂ) :
    (∫ x in (-1:ℝ)..1, (A263979RadialShape.profile b x : ℂ)*Complex.cos (z*x)) =
    ∑' n : ℕ, 8*((n:ℂ)+1)*((b:ℂ)^2-z^2)^n / ((2*n+3).factorial:ℂ) := by
  have hs : HasSum (fun p : ℕ × ℕ => ∫ x in (-1:ℝ)..1, term b z p x)
      (∫ x in (-1:ℝ)..1, (A263979RadialShape.profile b x : ℂ)*Complex.cos (z*x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ => majorant b z p) (fun p => ?_)
      (fun p => Filter.Eventually.of_forall (fun x hx => term_bound b z p hx))
      (.of_forall fun _ _ => majorant_summable b z) intervalIntegrable_const
      (.of_forall fun x hx => term_sum b z hx)
    exact (show Continuous (term b z p) by unfold term; fun_prop).aestronglyMeasurable
  let g (p : ℕ × ℕ) : ℂ := ∫ x in (-1:ℝ)..1, term b z p x
  have hgroup : (∑' p, g p) = ∑' m : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq g]
    have hsigma : Summable (fun p : Σ m : ℕ, Finset.HasAntidiagonal.antidiagonal m => g p.2) :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hs.summable
    change (∑' p : Σ m : ℕ, Finset.HasAntidiagonal.antidiagonal m, g p.2) = _
    rw [hsigma.tsum_sigma' (fun m => (hasSum_fintype _).summable)]
    simp only [tsum_fintype, Finset.sum_coe_sort]
  change HasSum g _ at hs
  rw [hs.tsum_eq.symm, hgroup]
  apply tsum_congr
  intro m
  rw [sub_eq_add_neg, (Commute.all ((b:ℂ)^2) (-z^2)).add_pow' m]
  simp only [nsmul_eq_mul, mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  rintro ⟨k,n⟩ hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  dsimp only [g, Prod.fst, Prod.snd]
  rw [integrated_term, ←hp', Nat.factorial_succ (k+n)]
  push_cast
  have hg : ((k+n).factorial:ℂ) = ((k+n).choose k : ℂ)*(k.factorial:ℂ)*(n.factorial:ℂ) := by
    exact_mod_cast (by simpa only [Nat.add_comm n k, Nat.mul_comm n.factorial k.factorial, mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial n k).symm :
      (k+n).factorial = (k+n).choose k * k.factorial * n.factorial)
  rw [hg]
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
end A263979RadialTransform
end

/- RadialTrigSeries -/
section
namespace A263979RadialTrig
theorem hasSum_radial_quotient (z : ℂ) (hz : z ≠ 0) :
    HasSum (fun n : ℕ => 2*((n:ℂ)+1)*(-z^2)^n / ((2*n+3).factorial:ℂ))
      ((Complex.sin z-z*Complex.cos z)/z^3) := by
  let a (n : ℕ) : ℂ := (-1)^n * z^(2*n+1) / ((2*n+1).factorial:ℂ) -
    z*((-1)^n * z^(2*n) / ((2*n).factorial:ℂ))
  have hs : HasSum a (Complex.sin z-z*Complex.cos z) :=
    (Complex.hasSum_sin z).sub ((Complex.hasSum_cos z).mul_left z)
  have ha : a 0 = 0 := by norm_num [a]
  have hshift : HasSum (fun n : ℕ => a (n+1)) (Complex.sin z-z*Complex.cos z) := by
    simpa [ha] using (hasSum_nat_add_iff' 1).2 hs
  have hterm (n : ℕ) : a (n+1)/z^3 =
      2*((n:ℂ)+1)*(-z^2)^n / ((2*n+3).factorial:ℂ) := by
    have hf : ((2*n+3).factorial:ℂ) = ((2:ℂ)*n+3)*((2*n+2).factorial:ℂ) := by
      rw [show 2*n+3 = (2*n+2)+1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hfac : ((2*n+2).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hlin : (2:ℂ)*n+3 ≠ 0 := by exact_mod_cast (show 2*n+3≠0 by omega)
    dsimp only [a]
    rw [show 2*(n+1) = 2*n+2 by omega,show 2*n+2+1 = 2*n+3 by omega,hf,
      show 2*n+3 = (2*n+2)+1 by omega,pow_succ z (2*n+2),pow_add z (2*n) 2,pow_succ (-1:ℂ),
      ← neg_one_mul (z^2),mul_pow,←pow_mul]
    field_simp
    ring
  simp_rw [← hterm]
  exact hshift.div_const _
end A263979RadialTrig
end

/- RadialFourier -/
section
namespace A263979RadialFourier
open MeasureTheory
private theorem exp_eq_cos_integral (b : ℝ) (z : ℂ) :
    (∫ x in (-1:ℝ)..1, (A263979RadialShape.profile b x : ℂ) * Complex.exp (Complex.I*z*x)) =
      ∫ x in (-1:ℝ)..1, (A263979RadialShape.profile b x : ℂ) * Complex.cos (z*x) := by
  let F (x : ℝ) : ℂ := (A263979RadialShape.profile b x : ℂ) * Complex.exp (Complex.I*z*x)
  have hF : Continuous F := by
    have h := (A263979RadialShape.profile_contDiff_one b).continuous
    unfold F
    fun_prop
  have hs (x : ℝ) : (A263979RadialShape.profile b x : ℂ) * Complex.cos (z*x) =
      (F x + F (-x))/2 := by
    have he : A263979RadialShape.profile b (-x) = A263979RadialShape.profile b x :=
      by simp [A263979RadialShape.profile]
    unfold Complex.cos F
    rw [he, ← mul_div_assoc, mul_add, Complex.ofReal_neg,
      show z*(x:ℂ)*Complex.I = Complex.I*z*x by ring,
      show -(z*(x:ℂ))*Complex.I = Complex.I*z*(-(x:ℂ)) by ring]
  simp_rw [hs]
  have hneg : Continuous (fun x : ℝ => F (-x)) := hF.comp continuous_neg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hF.intervalIntegrable _ _)
    (hneg.intervalIntegrable _ _), intervalIntegral.integral_comp_neg]
  simp only [neg_neg]
  change (∫ x in (-1:ℝ)..1, F x) = _
  ring
private theorem normalized_transform_scale (b h : ℝ) (hh : h ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    (∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ) : ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ))) =
      (∫ x in (-1:ℝ)..1, (A263979RadialShape.profile b x : ℂ) *
        Complex.exp (Complex.I*((h:ℂ)*z)*(x:ℂ))) / (4*D) := by
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  let F (x : ℝ) : ℂ := (A263979RadialShape.profile b x : ℂ) *
    Complex.exp (Complex.I*((h:ℂ)*z)*(x:ℂ))
  change (∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ) : ℂ) *
    Complex.exp (Complex.I*z*(u:ℂ))) = (∫ x in (-1:ℝ)..1, F x) / (4*D)
  have hcast : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hs (u : ℝ) : ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ) : ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ)) = F (u/h)/(4*(h:ℂ)*D) := by
    unfold F
    push_cast
    have he : Complex.I * ((h:ℂ)*z) * ((u:ℂ)/h) = Complex.I*z*(u:ℂ) := by
      field_simp
    rw [he]
    ring
  simp_rw [hs]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div F hh]
  simp only [neg_div, div_self hh, Complex.real_smul]
  have hD : (D : ℂ) ≠ 0 := by
    exact_mod_cast (A263979RadialNormalizer.normalizer_pos b hb).ne'
  field_simp
theorem profile_transform (b h : ℝ) (hb : b ≠ 0) (hh : h ≠ 0) (z w : ℂ)
    (hw : w ≠ 0) (hsq : w^2 = ((h:ℂ)*z)^2 - (b:ℂ)^2) :
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    (∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ):ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ))) = (Complex.sin w-w*Complex.cos w) / ((D:ℂ)*w^3) := by
  dsimp only
  rw [normalized_transform_scale b h hh hb z, exp_eq_cos_integral,
    A263979RadialTransform.cosine_transform_series,
    show (b:ℂ)^2-((h:ℂ)*z)^2 = -w^2 by rw [hsq]; ring]
  have hs := (A263979RadialTrig.hasSum_radial_quotient w hw).mul_left 4
  have he : (∑' n : ℕ, 8*((n:ℂ)+1)*(-w^2)^n/((2*n+3).factorial:ℂ)) =
      4*((Complex.sin w-w*Complex.cos w)/w^3) := by
    rw [← hs.tsum_eq]
    apply tsum_congr
    intro n
    ring
  rw [he]
  have hD : (((b*Real.cosh b-Real.sinh b)/b^3 : ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (A263979RadialNormalizer.normalizer_pos b hb).ne'
  field_simp
end A263979RadialFourier
end

/- RadialGridData -/
section
namespace A263979RadialGrid
open Finset
def halfWidth (lower upper : ℚ) : ℚ := (upper-lower)/2
def center (lower upper : ℚ) : ℚ := lower + halfWidth lower upper
def error : ℚ := 1/1000000000000
def taylor (parity : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ range 25, (-1)^k*x^(2*k+parity)/((2*k+parity).factorial:ℚ)
def sine (lower upper : ℚ) : ℚ := taylor 1 (center lower upper)
def cosine (lower upper : ℚ) : ℚ := taylor 0 (center lower upper)
def sinEnvelope (lower upper : ℚ) : ℚ := |sine lower upper| + error + halfWidth lower upper
def kernelEnvelope (lower upper : ℚ) : ℚ :=
  |sine lower upper - center lower upper * cosine lower upper| +
    (1+center lower upper)*error + upper*halfWidth lower upper
def factor (lower : ℚ) : ℚ :=
  ((lower^2+(13/2)^2)/(34657359/100000000)^2 + 4 + 1/100) / ((66604/10000)*lower^3)
def cellEnvelope (lower upper : ℚ) : ℚ := (factor lower)^2 *
  ((10025/10000*kernelEnvelope lower upper+491/100000)^2 +
   (upper*sinEnvelope lower upper*(701/10000)+2/10000)^2)
def check (M : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, lower, upper => decide (cellEnvelope lower upper < M^2)
  | n+1, lower, upper =>
    if cellEnvelope lower upper < M^2 then true else
      check M n lower (center lower upper) && check M n (center lower upper) upper
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem lower_cutoff_check : check (31/10) 9 (3811/1000) 10 = true := by
  decide +kernel
end A263979RadialGrid
end

/- RadialNarrowRoot -/
section
namespace A263979NarrowRoot
structure Bounds (A : ℝ) (z w : ℂ) : Prop where
  re_lower : A ≤ w.re
  im_upper : |w.im| ≤ 7/100
  radial : (Real.log 2/2)^2*(z.re^2+4) ≤ w.re^2+(13/2)^2+(401/100)*(Real.log 2/2)^2
theorem exists_root (z : ℂ) :
    ∃ w : ℂ, w^2 = (((Real.log 2/2:ℝ):ℂ)*z)^2-((13/2:ℝ):ℂ)^2 ∧ 0 ≤ w.re := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((((Real.log 2/2:ℝ):ℂ)*z)^2-((13/2:ℝ):ℂ)^2) (by decide : 0 < 2)
  by_cases hr : 0 ≤ w.re
  · exact ⟨w,hw,hr⟩
  · exact ⟨-w,by simpa using hw,by simpa using (le_of_not_ge hr : w.re ≤ 0)⟩
theorem at_cutoff (T A : ℝ) (hT : 1 ≤ T) (hA : 3811/1000 ≤ A)
    (hbudget : A^2 ≤ (34657359/100000000:ℝ)^2*(T^2-1/100)-(13/2)^2)
    (z w : ℂ) (ht : T ≤ |z.re|) (hη : |z.im| ≤ 1/10)
    (ha : 0 ≤ w.re) (hw : w^2 = (((Real.log 2/2:ℝ):ℂ)*z)^2-((13/2:ℝ):ℂ)^2) :
    Bounds A z w := by
  let h := Real.log 2/2
  let b : ℝ := 13/2
  change w^2 = ((h:ℂ)*z)^2-(b:ℂ)^2 at hw
  have e₁ := congrArg Complex.re hw
  have e₂ := congrArg Complex.im hw
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero] at e₁ e₂
  have hre : w.re^2-w.im^2 = h^2*(z.re^2-z.im^2)-(13/2)^2 := by
    change w.re^2-w.im^2 = h^2*(z.re^2-z.im^2)-b^2
    linarith only [e₁]
  have him : w.re*w.im = h^2*z.re*z.im := by linarith only [e₂]
  have hlo : (34657359/100000000:ℝ) ≤ h := by dsimp [h]; linarith only [Real.log_two_gt_d9]
  have hhi : h ≤ (34657360/100000000:ℝ) := by dsimp [h]; linarith only [Real.log_two_lt_d9]
  have hh₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 34657359/100000000) hlo 2
  have hh₂ := pow_le_pow_left₀ (by linarith : 0 ≤ h) hhi 2
  have hη₂ : z.im^2 ≤ (1/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hη 2
  have ht₂ : T^2 ≤ z.re^2 := by simpa using pow_le_pow_left₀ (by linarith) ht 2
  have hT₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hT 2
  have hprod := mul_le_mul hh₁
    (show T^2-1/100 ≤ z.re^2-z.im^2 by linarith only [ht₂,hη₂])
    (by linarith only [hT₂]) (sq_nonneg h)
  have ha₂ : A^2 ≤ w.re^2 := by linarith only [hre,hprod,hbudget,sq_nonneg w.im]
  have hmin := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3811/1000) hA 2
  have hra := (sq_le_sq₀ (by linarith : 0 ≤ A) ha).mp ha₂
  have hη₃ := mul_le_mul_of_nonneg_left hη₂ (sq_nonneg h)
  have hrad : h^2*(z.re^2+4) ≤ w.re^2+(13/2)^2+401/100*h^2 := by
    linarith only [hre,sq_nonneg w.im,hη₃]
  have hta : h^2*z.re^2 ≤ 4*w.re^2 := by linarith only [hrad,ha₂,hmin,hh₂,sq_nonneg h]
  have hapos : 0 < w.re := by linarith only [hra,hA]
  have hc' : w.im^2 ≤ 4*h^2*(1/10)^2 := by
    apply le_of_mul_le_mul_left (a := w.re^2) _ (pow_pos hapos 2)
    calc
      w.re^2*w.im^2 = (h^2*z.re*z.im)^2 := by rw [← him,mul_pow]
      _ ≤ (h^2*z.re)^2*(1/10)^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hη₂ (sq_nonneg _)
      _ = (h^2*(1/10)^2)*(h^2*z.re^2) := by ring
      _ ≤ (h^2*(1/10)^2)*(4*w.re^2) := mul_le_mul_of_nonneg_left hta (by positivity)
      _ = w.re^2*(4*h^2*(1/10)^2) := by ring
  refine ⟨hra,?_,hrad⟩
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  linarith only [hc',hh₂]
theorem cutoff_3 (z w : ℂ)
    (ht : 217417/10000 ≤ |z.re|) (hη : |z.im| ≤ 1/10)
    (ha : 0 ≤ w.re) (hw : w^2 = (((Real.log 2/2:ℝ):ℂ)*z)^2-((13/2:ℝ):ℂ)^2) :
    Bounds (3811/1000) z w :=
  at_cutoff (217417/10000) (3811/1000) (by norm_num) (by norm_num) (by norm_num) z w ht hη ha hw
end A263979NarrowRoot
end

/- RadialSmallNumerator -/
section
namespace A263979SmallNumerator
theorem hyperbolic_bounds (c : ℝ) (hc : |c| ≤ 7/100) :
    Real.cosh c ≤ 10025/10000 ∧ |Real.sinh c| ≤ 701/10000 := by
  have ep := Real.exp_bound (x := (7/100:ℝ)) (n := 4) (by norm_num) (by decide)
  have en := Real.exp_bound (x := -(7/100:ℝ)) (n := 4) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at ep en
  have hp := abs_le.mp ep
  have hn := abs_le.mp en
  constructor
  · apply (Real.cosh_le_cosh.mpr (show |c| ≤ |(7/100:ℝ)| by rwa [abs_of_pos (by norm_num : (0:ℝ)<7/100)])).trans
    rw [Real.cosh_eq]
    linarith only [hp.2,hn.2]
  · rw [Real.abs_sinh]
    apply (Real.sinh_le_sinh.mpr hc).trans
    rw [Real.sinh_eq]
    linarith only [hp.2,hn.1]
theorem sinh_residual (c : ℝ) (hc : |c| ≤ 7/100) :
    |Real.sinh c - c*Real.cosh c| ≤ 175/1000000 := by
  have aux (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 7/100) :
      |Real.sinh u - u*Real.cosh u| ≤ 175/1000000 := by
    rcases eq_or_lt_of_le hu with h|h
    · subst u
      norm_num
    have hD := A263979RadialNormalizer.normalizer_pos u h.ne'
    have hD' := (lt_div_iff₀ (by positivity : 0 < u^3)).mp hD
    have hcos := (hyperbolic_bounds u (by rwa [abs_of_nonneg hu])).1
    rw [abs_of_nonpos (by linarith only [hD'] : Real.sinh u-u*Real.cosh u ≤ 0)]
    nlinarith only [Real.self_le_sinh_iff.mpr hu, mul_le_mul_of_nonneg_left hcos hu,hu']
  by_cases hp : 0 ≤ c
  · exact aux c hp (by simpa [abs_of_nonneg hp] using hc)
  · have hn := le_of_not_ge hp
    have h := aux (-c) (by linarith) (by simpa [abs_of_nonpos hn] using hc)
    rw [Real.sinh_neg, Real.cosh_neg, neg_mul, neg_sub_neg, abs_sub_comm] at h
    exact h
theorem numerator_components (z : ℂ) :
    (Complex.sin z-z*Complex.cos z).re =
      Real.cosh z.im*(Real.sin z.re-z.re*Real.cos z.re)-z.im*Real.sinh z.im*Real.sin z.re ∧
    (Complex.sin z-z*Complex.cos z).im =
      z.re*Real.sin z.re*Real.sinh z.im+Real.cos z.re*(Real.sinh z.im-z.im*Real.cosh z.im) := by
  rw [Complex.sin_eq z, Complex.cos_eq z]
  constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re] <;> ring
theorem numerator_bounds (z : ℂ) (hc : |z.im| ≤ 7/100) :
    |(Complex.sin z-z*Complex.cos z).re| ≤
      (10025/10000)*|Real.sin z.re-z.re*Real.cos z.re|+491/100000 ∧
    |(Complex.sin z-z*Complex.cos z).im| ≤
      (701/10000)*|z.re| * |Real.sin z.re|+2/10000 := by
  obtain ⟨hcos,hsin⟩ := hyperbolic_bounds z.im hc
  have ha := Real.abs_sin_le_one z.re
  have hb := Real.abs_cos_le_one z.re
  obtain ⟨eRe,eIm⟩ := numerator_components z
  constructor
  · rw [eRe]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
    apply add_le_add (mul_le_mul_of_nonneg_right hcos (abs_nonneg _))
    calc
      _ ≤ (7/100*(701/10000):ℝ)*1 :=
        mul_le_mul (mul_le_mul hc hsin (abs_nonneg _) (by norm_num)) ha
          (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  · rw [eIm]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_mul]
    have hmain := mul_le_mul_of_nonneg_left hsin (mul_nonneg (abs_nonneg z.re) (abs_nonneg (Real.sin z.re)))
    have herr := mul_le_mul hb (sinh_residual z.im hc) (abs_nonneg _) (by norm_num)
    linarith only [hmain,herr]
end A263979SmallNumerator
end

/- RadialNarrowTail -/
section
namespace A263979NarrowTail
theorem trig_envelope (a : ℝ) :
    |Real.sin a - a*Real.cos a| ≤ Real.sqrt (1+a^2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (1+a^2)*((Real.sin a)^2+(Real.cos a)^2) := by
      nlinarith only [sq_nonneg (Real.cos a+a*Real.sin a)]
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
theorem numerator_norm (z : ℂ) (ha : 10 ≤ z.re) (hc : |z.im| ≤ 7/100) :
    ‖Complex.sin z-z*Complex.cos z‖ ≤ (1015/1000)*z.re := by
  let N := Complex.sin z-z*Complex.cos z
  have ha0 : 0 ≤ z.re := by linarith
  have ha2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) ha 2
  have he : Real.sqrt (1+z.re^2) ≤ 201/200*z.re := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [ha2]
  have ht := (trig_envelope z.re).trans he
  obtain ⟨hr,hi⟩ := A263979SmallNumerator.numerator_bounds z hc
  have hr' : |N.re| ≤ 101/100*z.re := by linarith only [hr,ht,ha]
  rw [abs_of_nonneg ha0] at hi
  have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one z.re)
    (show 0 ≤ 701/10000*z.re by positivity)
  have hi' : |N.im| ≤ 71/1000*z.re := by linarith only [hi,ha,hs]
  have hr2 := pow_le_pow_left₀ (abs_nonneg _) hr' 2
  have hi2 := pow_le_pow_left₀ (abs_nonneg _) hi' 2
  simp only [sq_abs] at hr2 hi2
  change ‖N‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [Complex.sq_norm_sub_sq_re N,hr2,hi2,sq_nonneg z.re]
theorem narrow_tail_quotient (t h D : ℝ) (z : ℂ)
    (hh : 34657359/100000000 ≤ h) (hD : 66604/10000 ≤ D)
    (ha : 10 ≤ z.re) (hc : |z.im| ≤ 7/100)
    (ht : h^2*(t^2+4) ≤ z.re^2+(13/2)^2+(401/100)*h^2) :
    (t^2+4)*‖(Complex.sin z-z*Complex.cos z)/((D:ℂ)*z^3)‖ < 1811/1000 := by
  have ha0 : 0 < z.re := by linarith
  have ha2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) ha 2
  have hh2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤34657359/100000000) hh 2
  have ht0 : 0 ≤ t^2+4 := by positivity
  have hT : t^2+4 ≤ (118831/10000)*z.re^2 := by
    by_cases H : 0 ≤ t^2+4-401/100
    · have hmul := mul_le_mul_of_nonneg_right hh2 H
      nlinarith only [ht,hmul,ha2]
    · linarith only [H,ha2]
  have hN := numerator_norm z ha hc
  have hnum := mul_le_mul_of_nonneg_left hN ht0
  have hts := mul_le_mul_of_nonneg_right hT ha0.le
  have hp : 0 < ‖z‖ := ha0.trans_le (Complex.re_le_norm _)
  have ha3 := pow_le_pow_left₀ ha0.le (Complex.re_le_norm z) 3
  have hprod := mul_le_mul (show (66604/10000:ℝ) ≤ D from hD) ha3
    (pow_nonneg ha0.le 3) (by linarith)
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < D),
    ← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith only [hnum,hts,hprod,pow_pos ha0 3]
theorem log_two_tail_quotient (t D : ℝ) (z : ℂ) (hD : 66604/10000 ≤ D)
    (ha : 10 ≤ z.re) (hc : |z.im| ≤ 7/100)
    (ht : (Real.log 2/2)^2*(t^2+4) ≤ z.re^2+(13/2)^2+(401/100)*(Real.log 2/2)^2) :
    (t^2+4)*‖(Complex.sin z-z*Complex.cos z)/((D:ℂ)*z^3)‖ < 183/100 := by
  exact (narrow_tail_quotient t _ D z (by linarith only [Real.log_two_gt_d9])
    hD ha hc ht).trans (by norm_num)
end A263979NarrowTail
end

/- RadialTaylor -/
section
namespace A263979RadialTaylor
open Finset
private noncomputable def TaylorTerm (parity : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (-1)^n * x^(2*n+parity) / ((2*n+parity).factorial:ℝ)
private theorem abs_term (parity : ℕ) (x : ℝ) (n : ℕ) :
    |TaylorTerm parity x n| = |x|^(2*n+parity) / ((2*n+parity).factorial:ℝ) := by
  unfold TaylorTerm
  simp [abs_div, abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ (2*n+parity).factorial by positivity)]
private theorem abs_term_succ (parity : ℕ) (x : ℝ) (n : ℕ) :
    |TaylorTerm parity x (n+1)| = |TaylorTerm parity x n| *
      (|x|^2 / ((2*(n:ℝ)+parity+1)*(2*(n:ℝ)+parity+2))) := by
  let k := 2*n+parity
  have hk : 2*(n+1)+parity = k+1+1 := by dsimp [k]; omega
  rw [abs_term, abs_term, hk, Nat.factorial_succ (k+1), Nat.factorial_succ k,
    pow_succ |x| (k+1), pow_succ |x| k]
  change _ = |x|^k / (k.factorial:ℝ) * (|x|^2 / _)
  push_cast
  dsimp only [k]
  push_cast
  have ha : (2*(n:ℝ)+(parity:ℝ)+1) ≠ 0 := by positivity
  have hb : (2*(n:ℝ)+(parity:ℝ)+1+1) ≠ 0 := by positivity
  have hc : (2*(n:ℝ)+(parity:ℝ)+2) ≠ 0 := by positivity
  field_simp
  ring
private theorem tail_majorant (parity : ℕ) (hp : parity ≤ 1) {x : ℝ} (hx : |x| ≤ 10) (k : ℕ) :
    |TaylorTerm parity x (k+25)| ≤ (1/100000000000000:ℝ)*(1/20:ℝ)^k := by
  induction k with
  | zero =>
    rw [zero_add, pow_zero, mul_one, abs_term]
    calc
      _ ≤ (10:ℝ)^(2*25+parity) / ((2*25+parity).factorial:ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
      _ ≤ _ := by interval_cases parity <;> norm_num [Nat.factorial_succ]
  | succ k ih =>
    rw [show k+1+25 = (k+25)+1 by omega, abs_term_succ, pow_succ (1/20:ℝ) k, ← mul_assoc]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hl : 51 ≤ 2*((k+25:ℕ):ℝ)+(parity:ℝ)+1 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) parity]
    have hu : 52 ≤ 2*((k+25:ℕ):ℝ)+(parity:ℝ)+2 := by linarith
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith only [hs, mul_le_mul hl hu (by norm_num) (by linarith)]
private theorem taylor_error (parity : ℕ) (hp : parity ≤ 1) {x v : ℝ} (hx : |x| ≤ 10)
    (hv : HasSum (TaylorTerm parity x) v) :
    |v-(∑ k ∈ range 25, TaylorTerm parity x k)| ≤ 1/1000000000000 := by
  let g (k : ℕ) := (1/100000000000000:ℝ)*(1/20:ℝ)^k
  have hg : HasSum g ((1/100000000000000:ℝ)*(1-1/20)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
      (by norm_num : (1/20:ℝ) < 1)).mul_left (1/100000000000000:ℝ)
  have hnorm : Summable (fun k : ℕ => ‖TaylorTerm parity x (k+25)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      simpa only [Real.norm_eq_abs] using tail_majorant parity hp hx k) hg.summable
  have h := (hasSum_nat_add_iff' 25).mpr hv
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' k : ℕ, ‖TaylorTerm parity x (k+25)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, g k := hnorm.tsum_le_tsum (fun k => by
      simpa only [Real.norm_eq_abs] using tail_majorant parity hp hx k) hg.summable
    _ ≤ _ := by rw [hg.tsum_eq]; norm_num
theorem sin_taylor {x : ℝ} (hx : |x| ≤ 10) :
    |Real.sin x - (∑ k ∈ range 25, (-1)^k*x^(2*k+1)/((2*k+1).factorial:ℝ))| ≤
      1/1000000000000 :=
  taylor_error 1 (by decide) hx (Real.hasSum_sin x)
theorem cos_taylor {x : ℝ} (hx : |x| ≤ 10) :
    |Real.cos x - (∑ k ∈ range 25, (-1)^k*x^(2*k)/((2*k).factorial:ℝ))| ≤
      1/1000000000000 :=
  taylor_error 0 (by decide) hx (Real.hasSum_cos x)
end A263979RadialTaylor
end

/- RadialNarrowStrip -/
section
namespace A263979NarrowStrip
open A263979RadialGrid
private theorem cast_taylor (parity : ℕ) (m : ℚ) :
    ((taylor parity m : ℚ):ℝ) =
      ∑ k ∈ Finset.range 25, (-1)^k*(m:ℝ)^(2*k+parity)/((2*k+parity).factorial:ℝ) := by
  unfold taylor
  push_cast
  rfl
private theorem interval_quotient (t M : ℝ) (w : ℂ) (L U : ℚ) (hM : 0 < M)
    (hL : 0 < (L:ℝ)) (ha : (L:ℝ) ≤ w.re) (ha' : w.re ≤ (U:ℝ))
    (hm : |((center L U:ℚ):ℝ)| ≤ 10) (hc : |w.im| ≤ 7/100)
    (hrad : (Real.log 2/2)^2*(t^2+4) ≤ w.re^2+(13/2)^2+401/100*(Real.log 2/2)^2)
    (hcell : ((cellEnvelope L U:ℚ):ℝ) < M^2) :
    let D : ℝ := (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3
    (t^2+4)*‖(Complex.sin w-w*Complex.cos w)/((D:ℂ)*w^3)‖ < M := by
  let num := Complex.sin w-w*Complex.cos w
  let F : ℝ := A263979RadialCell.factor L
  let A : ℝ := 10025/10000*(kernelEnvelope L U:ℝ)+491/100000
  let B : ℝ := (U:ℝ)*(sinEnvelope L U:ℝ)*(701/10000)+2/10000
  have hsin : |Real.sin (center L U:ℝ) - (sine L U:ℝ)| ≤ 1/10^12 := by
    rw [sine, cast_taylor]
    norm_num
    exact A263979RadialTaylor.sin_taylor hm
  have hcos : |Real.cos (center L U:ℝ) - (cosine L U:ℝ)| ≤ 1/10^12 := by
    rw [cosine, cast_taylor]
    norm_num
    exact A263979RadialTaylor.cos_taylor hm
  let δ : ℝ := halfWidth L U
  have hm' : (center L U:ℝ) = (L:ℝ)+δ := by norm_num [center,δ]
  have hu : (U:ℝ) = (L:ℝ)+2*δ := by
    dsimp [δ,halfWidth]
    push_cast
    ring
  have hδ : 0 ≤ δ := by linarith only [ha,ha',hu]
  have ⟨hse,hke⟩ := A263979RadialCell.center_bounds (L:ℝ) δ (1/10^12) w.re (center L U:ℝ)
    (sine L U:ℝ) (cosine L U:ℝ) hL.le hδ hm' ha (hu ▸ ha') hsin hcos
  have hse' : |Real.sin w.re| ≤ (sinEnvelope L U:ℝ) := by
    unfold sinEnvelope
    push_cast
    norm_num [error, δ] at hse ⊢
    exact hse
  have hke' : |Real.sin w.re - w.re*Real.cos w.re| ≤ (kernelEnvelope L U:ℝ) := by
    unfold kernelEnvelope
    push_cast
    norm_num [error] at hke ⊢
    rw [← hu] at hke
    exact hke
  obtain ⟨h₁,h₂⟩ := A263979SmallNumerator.numerator_bounds w hc
  have hA : |num.re| ≤ A := by
    change |(Complex.sin w-w*Complex.cos w).re| ≤ A
    unfold A
    linarith only [h₁, mul_le_mul_of_nonneg_left hke' (show (0:ℝ) ≤ 10025/10000 by norm_num)]
  have hw : 0 < w.re := hL.trans_le ha
  have hB : |num.im| ≤ B := by
    rw [abs_of_pos hw] at h₂
    have hmain := mul_le_mul ha' hse' (abs_nonneg _) (hw.le.trans ha')
    unfold B
    linarith only [h₂,mul_le_mul_of_nonneg_left hmain (show (0:ℝ)≤701/10000 by norm_num)]
  have hbound : ‖num‖^2 ≤ A^2+B^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have e₁ := pow_le_pow_left₀ (abs_nonneg _) hA 2
    have e₂ := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at e₁ e₂
    nlinarith only [e₁,e₂]
  have hF : 0 ≤ F := by dsimp [F,A263979RadialCell.factor]; positivity
  have htest : F^2*(A^2+B^2) < M^2 := by
    unfold cellEnvelope at hcell
    dsimp only [F,A,B,A263979RadialCell.factor]
    push_cast at hcell
    unfold factor at hcell
    push_cast at hcell
    convert hcell using 1
    ring
  have hfin : F*‖num‖ < M := by
    apply (sq_lt_sq₀ (mul_nonneg hF (norm_nonneg _)) hM.le).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg F)).trans_lt htest
  exact (A263979RadialCell.quotient_factor t (L:ℝ) w hL ha hrad).trans_lt hfin
private theorem from_check (M : ℚ) (d : ℕ) {L U : ℚ} {z w : ℂ}
    (hM : 0 < (M:ℝ)) (hL : 0 < (L:ℝ)) (hU : (U:ℝ) ≤ 10)
    (ha : (L:ℝ) ≤ w.re) (ha' : w.re ≤ (U:ℝ))
    (hc : |w.im| ≤ 7/100)
    (hrad : (Real.log 2/2)^2*(z.re^2+4) ≤ w.re^2+(13/2)^2+401/100*(Real.log 2/2)^2)
    (hcheck : check M d L U = true) :
    let D : ℝ := (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3
    (z.re^2+4)*‖(Complex.sin w-w*Complex.cos w)/((D:ℂ)*w^3)‖ < (M:ℝ) := by
  have center_eq (l u : ℚ) : (center l u:ℝ) = ((l:ℝ)+(u:ℝ))/2 := by
    unfold center halfWidth
    push_cast
    ring
  have interval_case {l u : ℚ} (hl : 0 < (l:ℝ)) (hu : (u:ℝ) ≤ 10)
      (hlw : (l:ℝ) ≤ w.re) (hwu : w.re ≤ (u:ℝ)) (ht : cellEnvelope l u < M^2) :
      (z.re^2+4)*‖(Complex.sin w-w*Complex.cos w)/
        (((13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3:ℝ)*w^3)‖ < (M:ℝ) := by
    have hm : |(center l u:ℝ)| ≤ 10 := by
      rw [center_eq]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact interval_quotient z.re M w l u hM hl hlw hwu hm hc hrad (by exact_mod_cast ht)
  induction d generalizing L U with
  | zero => exact interval_case hL hU ha ha' (of_decide_eq_true hcheck)
  | succ d ih =>
    by_cases hpass : cellEnvelope L U < M^2
    · exact interval_case hL hU ha ha' hpass
    · have htests : check M d L (center L U) = true ∧ check M d (center L U) U = true := by
        simpa only [check,if_neg hpass,Bool.and_eq_true] using hcheck
      have hmid := center_eq L U
      rcases le_total w.re (center L U:ℝ) with hle | hle
      · exact ih hL (by linarith) ha hle htests.1
      · exact ih (by linarith) hU hle ha' htests.2
private theorem from_checked_cutoff (start M : ℚ) (d : ℕ)
    (hstart : 0 < (start:ℝ)) (hM : (183/100:ℝ) ≤ (M:ℝ))
    (htable : check M d start 10 = true)
    {z w : ℂ} (hroot : A263979NarrowRoot.Bounds (start:ℝ) z w) :
    let D : ℝ := (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3
    (z.re^2+4)*‖(Complex.sin w-w*Complex.cos w)/((D:ℂ)*w^3)‖ < (M:ℝ) := by
  rcases le_or_gt 10 w.re with hlarge | hsmall
  · exact (A263979NarrowTail.log_two_tail_quotient z.re _ w
      A263979RadialCell.normalizer_lower hlarge hroot.im_upper hroot.radial).trans_le hM
  · exact from_check M d (by linarith) hstart (by norm_num)
      hroot.re_lower (by exact_mod_cast hsmall.le) hroot.im_upper hroot.radial htable
private noncomputable def h : ℝ := Real.log 2 / 2
private noncomputable def b : ℝ := 13 / 2
private noncomputable def D : ℝ := (b*Real.cosh b-Real.sinh b)/b^3
noncomputable def transform (z : ℂ) : ℂ :=
  ∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ):ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ))
private theorem transform_eq (z w : ℂ) (hw : w^2 = ((h:ℂ)*z)^2-(b:ℂ)^2)
    (hpos : 0 < w.re) :
    transform z = (Complex.sin w-w*Complex.cos w)/((D:ℂ)*w^3) := by
  have hw' : w ≠ 0 := by intro he; rw [he,Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  exact A263979RadialFourier.profile_transform b h (by norm_num [b])
    (half_pos (Real.log_pos (by norm_num))).ne' z w hw' hw
theorem narrow_lower (z : ℂ) (ht : 217417/10000 ≤ |z.re|) (hη : |z.im| ≤ 1/10) :
    (z.re^2+4)*‖transform z‖ < 310/100 := by
  obtain ⟨w,hw,hre⟩ := A263979NarrowRoot.exists_root z
  have hroot := A263979NarrowRoot.cutoff_3 z w ht hη hre hw
  rw [transform_eq z w hw (by linarith [hroot.re_lower])]
  have hroot' : A263979NarrowRoot.Bounds (((3811/1000:ℚ):ℝ)) z w := by
    rw [show (((3811/1000:ℚ):ℝ)) = (3811/1000:ℝ) by norm_num]
    exact hroot
  have hbound := from_checked_cutoff (3811/1000) (31/10) 9
    (by norm_num) (by norm_num) lower_cutoff_check hroot'
  norm_num [D,b] at hbound ⊢
  exact hbound
end A263979NarrowStrip
end

/- RadialWideStrip -/
section
namespace A263979WideStrip
private theorem trig_norm (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.cosh z.im ∧ ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have hp : ‖Complex.exp (z*Complex.I)‖ = Real.exp (-z.im) := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hn : ‖Complex.exp (-z*Complex.I)‖ = Real.exp z.im := by
    simp [Complex.norm_exp, Complex.mul_re]
  constructor
  · rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Real.cosh_eq]
    rw [Complex.norm_two]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [hn,hp] using norm_sub_le (Complex.exp (-z*Complex.I)) (Complex.exp (z*Complex.I))
  · rw [Complex.cos,norm_div,Real.cosh_eq]
    rw [Complex.norm_two]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [hp,hn,add_comm (Real.exp (-z.im)) (Real.exp z.im)] using norm_add_le (Complex.exp (z*Complex.I)) (Complex.exp (-z*Complex.I))
private theorem cosh_small {c : ℝ} (hc : |c| ≤ 7/10) : Real.cosh c ≤ 4/3 := by
  have fac (n : ℕ) : 2^n ≤ (2*n).factorial := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      calc
        _ ≤ (2*n+2)*(2*n+1)*((2*n).factorial) := by
          nlinarith [Nat.mul_le_mul_left 2 ih, Nat.mul_le_mul_right (2*n).factorial
            (show 2 ≤ (2*n+2)*(2*n+1) by nlinarith)]
        _ = _ := by ring
  have hshift : c^2/2 ≤ 1/4 := by
    have h := abs_le.mp hc
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 7/10+c by linarith [h.1])]
  have ht (n : ℕ) : c^(2*n)/((2*n).factorial:ℝ) ≤ (1/4:ℝ)^n := by
    rw [pow_mul]
    calc
      _ ≤ (c^2)^n / ((2:ℝ)^n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast fac n)
      _ = (c^2/2)^n := (div_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hshift _
  have h := (Real.hasSum_cosh c).summable.tsum_le_tsum ht
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [(Real.hasSum_cosh c).tsum_eq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  linarith only [h]
private theorem D_lower :
    (13/2:ℝ) < (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3 := by
  have hexp : 650 < Real.exp (13/2) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have hneg := Real.exp_pos (-(13/2))
  rw [lt_div_iff₀ (by norm_num),Real.cosh_eq,Real.sinh_eq]
  linarith only [hexp,hneg]
theorem wide_quotient (t : ℝ) (z : ℂ) (ha : 379/100 ≤ z.re) (hc : |z.im| ≤ 7/10)
    (ht : (Real.log 2/2)^2*(t^2+4) ≤ z.re^2+(13/2)^2+5*(Real.log 2/2)^2) :
    let D : ℝ := (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3
    (t^2+4)*‖(Complex.sin z-z*Complex.cos z)/((D:ℂ)*z^3)‖ < 10 := by
  dsimp only
  let D : ℝ := (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3
  let h := Real.log 2/2
  have hlow : (69/200:ℝ) < h := by dsimp [h]; linarith [Real.log_two_gt_d9]
  have hhigh : h < (347/1000:ℝ) := by dsimp [h]; linarith [Real.log_two_lt_d9]
  have hpos : 0 ≤ h := by linarith
  have hD : 13/2 < D := D_lower
  have haz : 0 < z.re := by linarith only [ha]
  have hnz : 0 < ‖z‖ := lt_of_lt_of_le haz (Complex.re_le_norm _)
  have hzn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos haz] at hzn
  have hs := (trig_norm z).1.trans (cosh_small hc)
  have hcos := (trig_norm z).2.trans (cosh_small hc)
  have num : ‖Complex.sin z-z*Complex.cos z‖ ≤ (4/3:ℝ)*(29/20)*z.re := by
    calc
      _ ≤ ‖Complex.sin z‖ + ‖z‖*‖Complex.cos z‖ := by simpa using norm_sub_le (Complex.sin z) (z*Complex.cos z)
      _ ≤ 4/3 + ‖z‖*(4/3) := add_le_add hs (mul_le_mul_of_nonneg_left hcos (norm_nonneg _))
      _ ≤ _ := by linarith only [hzn,ha,hc]
  have h2lo : (69/200:ℝ)^2 ≤ h^2 := pow_le_pow_left₀ (by norm_num) hlow.le _
  have h2hi : h^2 ≤ (347/1000:ℝ)^2 := pow_le_pow_left₀ hpos hhigh.le _
  have ha2 : (379/100:ℝ)^2 ≤ z.re^2 := pow_le_pow_left₀ (by norm_num) ha _
  have ht0 : 0 ≤ t^2+4 := by positivity
  have tbound : (t^2+4)*(69/200:ℝ)^2 ≤ 4*z.re^2 := by
    change h^2*(t^2+4) ≤ z.re^2+(13/2)^2+5*h^2 at ht
    have hh := mul_le_mul_of_nonneg_right h2lo ht0
    linarith only [ht,hh,h2hi,ha2]
  have finalnum : (t^2+4)*‖Complex.sin z-z*Complex.cos z‖ < 65*z.re^3 := by
    have h₁ := mul_le_mul_of_nonneg_left num ht0
    have h₂ := mul_le_mul_of_nonneg_right tbound haz.le
    nlinarith only [h₁,h₂, pow_pos haz 3]
  change (t^2+4)*‖(Complex.sin z-z*Complex.cos z)/((D:ℂ)*z^3)‖ < 10
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < D),
    ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have h₃ : z.re^3 ≤ ‖z‖^3 := pow_le_pow_left₀ haz.le (Complex.re_le_norm z) _
  have h₄ := mul_lt_mul_of_pos_right hD (pow_pos hnz 3)
  nlinarith only [finalnum,h₃,h₄]
private theorem root_bounds (t η : ℝ) (z : ℂ)
    (ht : 217417/10000 ≤ |t|) (hη : |η| ≤ 1) (ha : 0 ≤ z.re)
    (hre : z.re^2-z.im^2 = (Real.log 2/2)^2*(t^2-η^2)-(13/2)^2)
    (him : z.re*z.im = (Real.log 2/2)^2*t*η) :
    379/100 ≤ z.re ∧ |z.im| ≤ 7/10 ∧
      (Real.log 2/2)^2*(t^2+4) ≤ z.re^2+(13/2)^2+5*(Real.log 2/2)^2 := by
  let h := Real.log 2/2
  change z.re^2-z.im^2 = h^2*(t^2-η^2)-(13/2)^2 at hre
  change z.re*z.im = h^2*t*η at him
  have hlo : (34655/100000:ℝ) ≤ h := by dsimp [h]; linarith [Real.log_two_gt_d9]
  have hhi : h ≤ (347/1000:ℝ) := by dsimp [h]; linarith [Real.log_two_lt_d9]
  have hh₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 34655/100000) hlo 2
  have hh₂ := pow_le_pow_left₀ (by linarith : 0 ≤ h) hhi 2
  have hη₂ : η^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hη 2
  have ht₂ : (217417/10000:ℝ)^2 ≤ t^2 := by
    simpa using pow_le_pow_left₀ (by norm_num) ht 2
  have hprod := mul_le_mul hh₁
    (show (217417/10000:ℝ)^2-1 ≤ t^2-η^2 by linarith only [ht₂,hη₂])
    (by norm_num) (sq_nonneg h)
  have ha₂ : (379/100:ℝ)^2 ≤ z.re^2 := by linarith only [hre,hprod,sq_nonneg z.im]
  have hη₃ := mul_le_mul_of_nonneg_left hη₂ (sq_nonneg h)
  have hrad : h^2*(t^2+4) ≤ z.re^2+(13/2)^2+5*h^2 := by
    linarith only [hre,sq_nonneg z.im,hη₃]
  have hta : h^2*t^2 ≤ 4*z.re^2 := by linarith only [hrad,ha₂,hh₂,sq_nonneg h]
  have ha' : 379/100 ≤ z.re := (sq_le_sq₀ (by norm_num) ha).mp ha₂
  have hc' : z.im^2 ≤ 4*h^2 := by
    apply le_of_mul_le_mul_left (a := z.re^2) _ (by positivity : 0 < z.re^2)
    calc
      z.re^2*z.im^2 = (h^2*t*η)^2 := by rw [← him, mul_pow]
      _ ≤ (h^2*t)^2*1 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hη₂ (sq_nonneg _)
      _ = h^2*(h^2*t^2) := by ring
      _ ≤ h^2*(4*z.re^2) := mul_le_mul_of_nonneg_left hta (sq_nonneg h)
      _ = z.re^2*(4*h^2) := by ring
  have hc : |z.im| ≤ 7/10 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [hc',hh₂]
  exact ⟨ha',hc,hrad⟩
theorem r2_wide_strip (z : ℂ) (ht : 217417/10000 ≤ |z.re|) (hη : |z.im| ≤ 1) :
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    (z.re^2+4)*‖∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ):ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ))‖ < 10 := by
  let h := Real.log 2/2
  let b : ℝ := 13/2
  obtain ⟨w₀,hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (((h:ℂ)*z)^2-(b:ℂ)^2) (by decide : 0 < 2)
  obtain ⟨w,hw,hn⟩ : ∃ w : ℂ, w^2 = ((h:ℂ)*z)^2-(b:ℂ)^2 ∧ 0 ≤ w.re := by
    by_cases hn : 0 ≤ w₀.re
    · exact ⟨w₀,hw₀,hn⟩
    · exact ⟨-w₀,by simpa using hw₀,by simpa using (le_of_not_ge hn : w₀.re ≤ 0)⟩
  have e₁ := congrArg Complex.re hw
  have e₂ := congrArg Complex.im hw
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero] at e₁ e₂
  have hre : w.re^2-w.im^2 = h^2*(z.re^2-z.im^2)-b^2 := by linarith only [e₁]
  have him : w.re*w.im = h^2*z.re*z.im := by linarith only [e₂]
  obtain ⟨ha,hc,hrad⟩ := root_bounds z.re z.im w ht hη hn hre him
  have hw' : w ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at ha
    norm_num at ha
  dsimp only
  rw [A263979RadialFourier.profile_transform b h (by norm_num [b])
    (half_pos (Real.log_pos (by norm_num))).ne' z w hw' hw]
  exact wide_quotient z.re w ha hc hrad
end A263979WideStrip
end

/- RadialStripBound -/
section
namespace A263979RadialFourier
open MeasureTheory
theorem strip_bound (h : ℝ) (hh : 0 ≤ h) (W : ℝ → ℝ) (z : ℂ)
    (hW : IntervalIntegrable W volume (-h) h)
    (hpos : ∀ u ∈ Set.Icc (-h) h, 0 ≤ W u)
    (hmass : (∫ u in -h..h, W u) = 1) :
    ‖∫ u in -h..h, (W u : ℂ)*Complex.exp (Complex.I*z*(u:ℂ))‖ ≤
      Real.exp (h*|z.im|) := by
  calc
    _ ≤ ∫ u in -h..h, W u * Real.exp (h*|z.im|) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ (hW.mul_const _)
      apply Filter.Eventually.of_forall
      intro u hu
      have hw := hpos u (Set.Ioc_subset_Icc_self hu)
      have hu' : |u| ≤ h := abs_le.mpr ⟨hu.1.le,hu.2⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ hw
      apply Real.exp_le_exp.mpr
      have he : (Complex.I*z*(u:ℂ)).re = -(u*z.im) := by
        simp [Complex.mul_re,mul_comm]
      rw [he]
      calc
        -(u*z.im) ≤ |u*z.im| := neg_le_abs _
        _ = |u| * |z.im| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hu' (abs_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_mul_const,hmass,one_mul]
theorem profile_strip_bound (b h : ℝ) (hb : b ≠ 0) (hh : 0 < h) (z : ℂ) :
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    ‖∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ):ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ))‖ ≤ Real.exp (h*|z.im|) := by
  dsimp only
  apply strip_bound h hh.le
  · apply Continuous.intervalIntegrable
    exact ((A263979RadialShape.profile_contDiff_one b).continuous.comp
      (continuous_id.div_const h)).div_const _
  · intro u hu
    have hs : u/h ∈ Set.Icc (-(1:ℝ)) 1 := by
      exact ⟨(le_div_iff₀ hh).mpr (by linarith [hu.1]), (div_le_iff₀ hh).mpr (by linarith [hu.2])⟩
    apply div_nonneg (A263979RadialShape.profile_nonneg b hs)
    exact mul_nonneg (by positivity) (A263979RadialNormalizer.normalizer_pos b hb).le
  · exact A263979RadialNormalizer.logarithmic_radial_normalization b h hb hh.ne'
theorem r2_strip_bound (z : ℂ) :
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    ‖∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ):ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ))‖ ≤ Real.exp (h*|z.im|) :=
  profile_strip_bound _ _ (by norm_num) (half_pos (Real.log_pos (by norm_num))) z
end A263979RadialFourier
end

/- LowZeroPair -/
section
namespace A263979LowZeros
noncomputable def pairMass (β δ : ℝ) : ℝ :=
  (2-β)/((2-β)^2+δ^2) + (1+β)/((1+β)^2+δ^2)
theorem pair_mass_all_heights (β δ : ℝ) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    3/(δ^2+4) ≤ pairMass β δ := by
  have ha : 0 < 2-β := by linarith
  have hb : 0 < 1+β := by linarith
  have hA : (2-β)^2 ≤ 4 := by nlinarith [mul_nonneg h₀ (show 0 ≤ 4-β by linarith)]
  have hB : (1+β)^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 3+β by linarith)]
  unfold pairMass
  calc
    3/(δ^2+4) = (2-β)/(δ^2+4) + (1+β)/(δ^2+4) := by rw [←add_div]; ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
      (div_le_div_of_nonneg_left hb.le (by positivity) (by linarith))
end A263979LowZeros
end

/- HighZeroMass -/
section
namespace A263979HighZeros
noncomputable def mass (β γ : ℝ) : ℝ := (2-β)/((2-β)^2+γ^2)
noncomputable def term (X : ℝ) (H : ℂ → ℂ) (β γ : ℝ) : ℂ :=
  (X : ℂ)^(⟨β-1,γ⟩ : ℂ) * H ⟨γ,1-β⟩
private theorem term_norm (X : ℝ) (hX : 0 < X) (H : ℂ → ℂ) (β γ : ℝ) :
    ‖term X H β γ‖ = X^(β-1)*‖H ⟨γ,1-β⟩‖ := by
  simp [term,Complex.norm_cpow_eq_rpow_re_of_pos hX]
theorem sum_reflected {ι : Type*} (e : ι ≃ ι) (f m : ι → ℝ) (C : ℝ)
    (hf₀ : ∀ i, 0 ≤ f i) (hm : Summable m)
    (hp : ∀ i, f i+f (e i) ≤ C*(m i+m (e i))) :
    Summable f ∧ (∑' i,f i) ≤ C*∑' i,m i := by
  have hm' : Summable (fun i => m (e i)) := e.summable_iff.mpr hm
  have hbound := (hm.add hm').mul_left C
  have hfs : Summable f := Summable.of_nonneg_of_le hf₀ (fun i =>
    (le_add_of_nonneg_right (hf₀ (e i))).trans (hp i)) hbound
  have hfs' : Summable (fun i => f (e i)) := e.summable_iff.mpr hfs
  have htotal := (hfs.add hfs').tsum_le_tsum hp hbound
  change (∑' i, (f i+f (e i))) ≤ ∑' i, (C*(m i+m (e i))) at htotal
  rw [hfs.tsum_add hfs', tsum_mul_left, hm.tsum_add hm', e.tsum_eq f, e.tsum_eq m] at htotal
  exact ⟨hfs, by linarith⟩
theorem high_zero_mass {ι : Type*} (β γ : ι → ℝ) (e : ι ≃ ι) (X M R : ℝ) (H : ℂ → ℂ)
    (hX : 10000000000 ≤ X) (hM : 2 ≤ M) (hstrip : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (hre : ∀ i, β (e i) = 1-β i) (him : ∀ i, γ (e i) = γ i)
    (hfull : ∀ i, ((γ i)^2+4)*‖H ⟨γ i,1-β i⟩‖ ≤ 10)
    (hnear : ∀ i, 9/10 ≤ β i → ((γ i)^2+4)*‖H ⟨γ i,1-β i⟩‖ ≤ M)
    (hm : Summable fun i => mass (β i) (γ i)) (hR : (∑' i, mass (β i) (γ i)) ≤ R) :
    Summable (fun i => ‖term X H (β i) (γ i)‖) ∧
      (∑' i, ‖term X H (β i) (γ i)‖) ≤ (M+2/100)/3*R ∧
      ‖∑' i, term X H (β i) (γ i)‖ ≤ (M+2/100)/3*R := by
  let f (i : ι) := ‖term X H (β i) (γ i)‖
  let m (i : ι) := mass (β i) (γ i)
  let C := (M+2/100)/3
  have hc : 0 ≤ C := by dsimp [C]; linarith
  have hx : 0 < X := by linarith
  have bound (i : ι) (a : ℝ) (h : ((γ i)^2+4)*‖H ⟨γ i,1-β i⟩‖ ≤ a) :
      ((γ i)^2+4)*f i ≤ a*X^(β i-1) := by
    dsimp only [f]
    rw [term_norm _ hx]
    calc
      _ = (((γ i)^2+4)*‖H ⟨γ i,1-β i⟩‖)*X^(β i-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
  have ordered (i j : ι) (hb : 1/2 ≤ β i) (hr : β j = 1-β i) (hg : γ j = γ i) :
      f i + f j ≤ C*(m i+m j) := by
    have first := bound i (if 9/10 ≤ β i then M else 10) (by
      split_ifs with h
      · exact hnear i h
      · exact hfull i)
    have second := bound j 10 (hfull j)
    rw [hg, show β j-1 = -(β i) by linarith] at second
    have num := A263979HeckeBudget.high_pair_numerator hX hb (hstrip i).2 hM
    have den : 0 < (γ i)^2+4 := by positivity
    have hp : f i+f j ≤ (M+2/100)/((γ i)^2+4) := by
      apply (le_div_iff₀ den).mpr
      linarith only [first,second,num]
    have hmasses : 3/((γ i)^2+4) ≤ m i+m j := by
      dsimp only [m,mass]
      rw [hr,hg,show 2-(1-β i) = 1+β i by ring]
      exact A263979LowZeros.pair_mass_all_heights _ _ (hstrip i).1 (hstrip i).2
    calc
      _ ≤ (M+2/100)/((γ i)^2+4) := hp
      _ = C*(3/((γ i)^2+4)) := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmasses hc
  have pair (i : ι) : f i+f (e i) ≤ C*(m i+m (e i)) := by
    by_cases hi : 1/2 ≤ β i
    · exact ordered i (e i) hi (hre i) (him i)
    · have hh := ordered (e i) i (by linarith [hre i]) (by linarith [hre i]) (him i).symm
      rwa [add_comm (f (e i)),add_comm (m (e i))] at hh
  obtain ⟨hs,hg⟩ := sum_reflected e f m C (fun i => norm_nonneg _) hm pair
  have fin := hg.trans (mul_le_mul_of_nonneg_left hR hc)
  exact ⟨hs,fin,(norm_tsum_le_tsum_norm hs).trans fin⟩
end A263979HighZeros
end


namespace A263979Thin
open Complex A263979HighZeros

open scoped ComplexConjugate
noncomputable section

private abbrev H := A263979NarrowStrip.transform

theorem narrow_35 (z : ℂ) (ht : 35 ≤ |z.re|) (hi : |z.im| ≤ 1/10) :
    (z.re^2+4)*‖H z‖ ≤ 2 := by
  obtain ⟨w, hw, hnon⟩ := A263979NarrowRoot.exists_root z
  have hroot := A263979NarrowRoot.at_cutoff 35 10 (by norm_num) (by norm_num) (by norm_num)
    z w ht hi hnon hw
  have hpos : 0<w.re := by linarith only [hroot.re_lower]
  have hw0 : w≠0 := by rintro rfl; norm_num at hpos
  have htform := A263979RadialFourier.profile_transform (13/2:ℝ) (Real.log 2/2) (by norm_num)
    (half_pos (Real.log_pos (by norm_num))).ne' z w hw0 hw
  change H z = _ at htform
  rw [htform]
  exact (A263979NarrowTail.log_two_tail_quotient z.re _ w A263979RadialCell.normalizer_lower
    hroot.re_lower hroot.im_upper hroot.radial).le.trans (by norm_num)

private theorem low_factor (X β : ℝ) (hX : (10:ℝ)^35 ≤ X) (hβ : β≤17/20) :
    X^(β-1) ≤ 1/100000 := by
  have hX1 : 1≤X := by linarith
  have hr := Real.rpow_le_rpow_of_exponent_le hX1 (show β-1 ≤ -(7:ℝ)⁻¹ by linarith)
  rw [Real.rpow_neg (by linarith : 0≤X)] at hr
  have hu : 100000 ≤ X^((7:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (by linarith) (by norm_num)).2
    norm_num [Real.rpow_natCast] at hX ⊢
    exact hX
  exact hr.trans (by simpa only [one_div] using (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith : 0<X) ((7:ℝ)⁻¹)) (by norm_num : (0:ℝ)<100000)).2 hu)

private theorem strip_transform (t a : ℝ) (ha : 0≤a) (ha' : a≤1) :
    ‖H ⟨t,a⟩‖ ≤ 2 := by
  have h := A263979RadialFourier.r2_strip_bound (⟨t,a⟩:ℂ)
  change ‖H ⟨t,a⟩‖ ≤ Real.exp (Real.log 2/2*|a|) at h
  rw [abs_of_nonneg ha] at h
  apply h.trans
  calc
    _ ≤ Real.exp (Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
      have hp := mul_nonneg hlog (sub_nonneg.mpr ha')
      nlinarith
    _ = _ := Real.exp_log (by norm_num)

private theorem mass_nonneg {β t : ℝ} (h : β ≤ 1) : 0 ≤ mass β t := by
  unfold mass
  exact div_nonneg (by linarith) (by positivity)

private theorem mass_abs (β γ : ℝ) : mass β |γ| = mass β γ := by
  simp [mass, sq_abs]

private theorem norm_transform_neg_ordinate (t a : ℝ) : ‖H ⟨-t,a⟩‖ = ‖H ⟨t,a⟩‖ := by
  suffices H ⟨-t,a⟩ = conj (H ⟨t,a⟩) by rw [this, Complex.norm_conj]
  unfold H A263979NarrowStrip.transform
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  have hz : conj (⟨t,a⟩:ℂ) = -(⟨-t,a⟩:ℂ) := by
    apply Complex.ext <;> simp
  rw [hz, neg_mul_neg]

private theorem term_norm_abs {X : ℝ} (hx : 0 < X) (β γ : ℝ) :
    ‖term X H β |γ|‖ = ‖term X H β γ‖ := by
  rcases le_total 0 γ with hn | hn
  · rw [abs_of_nonneg hn]
  rw [abs_of_nonpos hn, term, term, norm_mul,norm_mul,
    norm_cpow_eq_rpow_re_of_pos hx,norm_cpow_eq_rpow_re_of_pos hx,norm_transform_neg_ordinate]

theorem bound_of_ordinates {ι : Type*} (β γ : ι → ℝ) (e : ι ≃ ι) (X : ℝ)
    (hXmin : (10:ℝ)^35≤X) (hstrip : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (hre : ∀ i, β (e i) = 1-β i) (him : ∀ i, |γ (e i)| = |γ i|)
    (hc : ∀ i, |γ i| ≤ 35 → β i ≤ 17/20)
    (hsm : Summable fun i => mass (β i) (γ i))
    (hall : ∑' i, mass (β i) (γ i) ≤ 36/100) :
    ‖∑' i, term X H (β i) (γ i)‖ ≤ 252/1000 := by
  have hX : 10000000000≤X := by linarith
  have hx : 0<X := by linarith
  let L : Set ι := {i | |γ i| ≤ 35}
  let B : Set ι := {i | ¬ |γ i| ≤ 35}
  have hB : B = Lᶜ := rfl
  let f (i : ι) := term X H (β i) (γ i)
  let m (i : ι) := mass (β i) (γ i)
  have low (i : L) : ‖f i‖ ≤ (2458/100000) * m i := by
    have ht : (γ i)^2≤35^2 := by
      rw [←sq_abs (γ i)]; exact pow_le_pow_left₀ (abs_nonneg _) i.2 2
    have hβ := hstrip i
    have hd : 0<2-β i := by linarith only [hβ.2]
    have hden : 0<(2-β i)^2+(γ i)^2 := by positivity
    have hm : 1/1229 ≤ m i := by
      dsimp [m,mass]
      apply (div_le_div_iff₀ (by norm_num) hden).2
      have hsq := pow_le_pow_left₀ (by linarith : 0≤2-β i) (by linarith : 2-β i≤2) 2
      linarith only [hsq,ht,hβ.2]
    dsimp only [f,term]
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx]
    have h0 := low_factor X (β i) hXmin (hc i i.2)
    have h1 := strip_transform (γ i) (1-β i) (by linarith) (by linarith)
    exact (mul_le_mul h0 h1 (norm_nonneg _) (by norm_num)).trans (by linarith only [hm])
  have hslo : Summable (fun i : L => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) low ((hsm.subtype L).mul_left _)
  have hlmass : (∑' i : L, m i) ≤ 36/100 :=
    ((hsm.subtype L).tsum_le_tsum_of_inj (Subtype.val : L → ι) Subtype.val_injective
      (fun i _ => mass_nonneg (hstrip i).2) (fun _ => le_rfl) hsm).trans hall
  have hlow : ‖∑' i : L, f i‖ ≤ 9/1000 := calc
    _ ≤ ∑' i : L, ‖f i‖ := norm_tsum_le_tsum_norm hslo
    _ ≤ ∑' i : L, (2458/100000) * m i := hslo.tsum_le_tsum low ((hsm.subtype L).mul_left _)
    _ ≤ _ := by rw [tsum_mul_left]; linarith
  let eB : B ≃ B := e.subtypeEquiv (fun i => by change (¬ |γ i| ≤ 35) ↔ (¬ |γ (e i)| ≤ 35); rw [him])
  have edge (i : B) : (217417/10000:ℝ) ≤ |γ i| := by
    have hi := lt_of_not_ge i.2
    linarith
  have full (i : B) : ((|γ i|)^2+4)*‖H ⟨|γ i|,1-β i⟩‖ ≤ 10 := by
    have hb := hstrip i
    have ht : (217417/10000:ℝ) ≤ abs |γ i| := by simpa only [abs_abs] using edge i
    exact (A263979WideStrip.r2_wide_strip (⟨|γ i|,1-β i⟩:ℂ) ht
      (abs_le.mpr ⟨by linarith,by linarith⟩)).le
  have near (i : B) (hb : 9/10 ≤ β i) : ((|γ i|)^2+4)*‖H ⟨|γ i|,1-β i⟩‖ ≤ 2 := by
    apply narrow_35 (⟨|γ i|,1-β i⟩:ℂ)
    · simpa only [abs_abs] using (lt_of_not_ge i.2).le
    · exact abs_le.mpr ⟨by linarith [(hstrip i).2],by linarith⟩
  have hmB : Summable (fun i : B => mass (β i) |γ i|) := by
    simp only [mass_abs]
    exact hsm.subtype B
  have hmB_le : (∑' i : B, mass (β i) |γ i|) ≤ 36/100 := by
    simp only [mass_abs]
    change (∑' i : {i : ι // ¬ |γ i| ≤ 35}, mass (β i.1) (γ i.1) ) ≤ 36/100
    exact ((hsm.subtype B).tsum_le_tsum_of_inj (Subtype.val : B → ι) Subtype.val_injective
      (fun i _ => mass_nonneg (hstrip i).2) (fun _ => le_rfl) hsm).trans hall
  obtain ⟨hshi,hhi,_⟩ := high_zero_mass (fun i : B => β i) (fun i : B => |γ i|)
    eB X 2 (36/100) H hX (by norm_num) (fun i => hstrip i)
    (fun i => hre i) (fun i => him i) full near hmB hmB_le
  simp only [term_norm_abs hx] at hshi hhi
  have htotal : ‖∑' i, f i‖ ≤ 252/1000 := by
    have hf : Summable f :=
      (summable_subtype_and_compl (s := L)).mp ⟨hslo.of_norm, hB ▸ hshi.of_norm⟩
    rw [← hf.tsum_subtype_add_tsum_subtype_compl L, ← hB]
    exact (norm_add_le _ _).trans (by linarith only [hlow,(norm_tsum_le_tsum_norm hshi).trans hhi])
  exact htotal

end
end A263979Thin

theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro I β γ
  dsimp only
  intro data Y hY
  obtain ⟨e,hs,hr,hi,hc,hm,ha⟩ := data
  have hX : (10:ℝ)^35 ≤ Real.sqrt 2 * Y := by
    have ha : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact hY.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (by linarith : 0≤Y))
  exact A263979Thin.bound_of_ordinates β γ e _ hX hs hr hi hc hm ha
