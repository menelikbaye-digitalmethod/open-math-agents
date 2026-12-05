import OMAReductions.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1

/-!
# The assembly of the prime-side traces for the Montgomery–Taylor window family

Step `riemannZeta.distinct_prop_lt.R2.H2.R1.H3.R1.H3`: for the window family `√(cos(√2 u/L))`, tapered at the ends
of `[-L/2, L/2]` and assumed admissible, bounds for the trace, for the Frobenius norm up to the Gamma and prime
parts of the bilinear form, and for the second moment of the Gamma density give the trace `∼ M` and the squared
Frobenius norm `∼ R_λ M`, in units of `L ∫ V²`.

## Provenance

This file is a single-file transfer of published Lean work to the pinned environment of the Left to Solve checker.
The mathematics is not new here.

* Zeta23, a Lean 4 formalization of critical-line zero-proportion theorems, Copyright 2026 Anthropic, PBC,
  https://github.com/anthropics/zeta-23-lean, Apache License, Version 2.0.
  Zeta23 includes software derived from PrimeNumberTheoremAnd
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), Copyright the PrimeNumberTheoremAnd contributors,
  Apache License, Version 2.0 (the declarations of the modules Zeta23.FromPNTPlus.*), some of which derive from
  mathlib (https://github.com/leanprover-community/mathlib4), Copyright the mathlib contributors, Apache License,
  Version 2.0.
* simple-zeros v1.0, Copyright 2026 Oliver D'Souza, https://github.com/Oliverds321/simple-zeros, a modified copy of
  Zeta23 with the added libraries ZetaS and others, Apache License, Version 2.0. See O. D'Souza, On the proportions
  of simple and of distinct zeros of the Riemann zeta function (2026), in that repository.
* New in this file (namespaces ZetaS.FinalD and OMALeaf): the assembly from abstract trace data
  (`ZetaS.FinalD.dataOf`, `factsOf`, `two_sided_of_tracesBounds`, `two_sided_of_bounds`), adapted from
  `ZetaS.TracesV.concreteFactsV` and `ZetaS.GramV.gram_asymptotics_V`, and the bridges to the statement over Mathlib
  only.

Changes made for this transfer: the declarations needed for the statement below were extracted from the modules
named in each `section` (in import order) and concatenated; unused declarations, comments, docstrings and file
headers were removed; local notations were expanded; options, attributes and commands that the checker does not
admit were removed or replaced; a few proofs were adapted to the pinned Mathlib. The new declarations are marked
in the list above. Nothing here is endorsed by the authors of the original works.

## Licence

Licensed under the Apache License, Version 2.0; the text of the licence follows.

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
open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))

def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

def ell1 (T : ℝ) : ℝ := l T + 2 * Real.log 2 - 1

def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)

def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re

def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n) / Real.sqrt n * Real.cos (τ * Real.log n)


structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x ≤ 0, ϱ x = 0
  eq_one : ∀ x ≥ 1, ϱ x = 1

structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ

structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w

structure Params.ValidQ (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  one_le_w : 1 ≤ P.w

theorem Params.Valid.validQ {P : Params} (hP : P.Valid) : P.ValidQ :=
  ⟨hP.taper, hP.lam_pos, hP.one_le_w⟩

namespace Params

variable (P : Params) (T : ℝ)

def L : ℝ := P.lam * l T

def X : ℝ := Real.exp (P.L T)

def lam1 : ℝ := P.L T / ell1 T

def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)

def calE : ℝ :=
  P.w / P.L T + (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) + T ^ (P.lam / 2 - 1)

end Params


end Zeta23

end
end

section
noncomputable section

open Matrix Finset Unitary
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

def specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n 𝕜 :=
  conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
    (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)))

lemma specMap_id {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    specMap hA id = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl


end RHLinalg

end
end

section
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ≤ C * x
  cheb1b : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x
  cheb1c : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤ C * Real.sqrt x / Real.log x
  cheb1d : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ C * x * Real.log x
  cheb2a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n - Real.log x ^ 2 / 2| ≤ C * Real.log x
  cheb2b : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n) - Real.log x ^ 3 / 6|
      ≤ C * Real.log x ^ 2

def MVHilbert (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x z : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * Real.sqrt (∑ r, ‖x r‖ ^ 2 / δ r) * Real.sqrt (∑ r, ‖z r‖ ^ 2 / δ r)

end Zeta23

end
end

section
noncomputable section

open Real

namespace Zeta23

def EvBound (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |f T| ≤ C * g T


end Zeta23

end
end

section
noncomputable section

open Matrix Finset RHLinalg
open scoped ComplexOrder

namespace Zeta23
namespace Assembly




section HF
open Real

def c₀ : ℝ := 2 * Real.log 2 - 1

lemma c₀_pos : 0 < c₀ := by
  have := Real.log_two_gt_d9; unfold c₀; linarith

lemma c₀_lt_one : c₀ < 1 := by
  have := Real.log_two_lt_d9; unfold c₀; linarith

lemma ell1_eq (T : ℝ) : ell1 T = l T + c₀ := by simp only [ell1, c₀]; ring

lemma lam1_eq (P : Params) (T : ℝ) : P.lam1 T = P.lam * l T / (l T + c₀) := by
  simp only [Params.lam1, Params.L, ell1_eq]

lemma lam1_le (P : Params) (T : ℝ) (hlam : 0 ≤ P.lam) (hl : 0 < l T) : P.lam1 T ≤ P.lam := by
  rw [lam1_eq]
  have hc := c₀_pos
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma sub_lam1_le (P : Params) (T : ℝ) (hlam : 0 ≤ P.lam) (hl : 0 < l T) :
    P.lam - P.lam1 T ≤ P.lam / l T := by
  rw [lam1_eq]
  have hc := c₀_pos; have hc1 := c₀_lt_one
  have h1 : P.lam - P.lam * l T / (l T + c₀) = P.lam * c₀ / (l T + c₀) := by
    field_simp; ring
  rw [h1, div_le_div_iff₀ (by linarith) hl]
  have h2 : c₀ * l T ≤ l T + c₀ := by nlinarith
  calc P.lam * c₀ * l T = P.lam * (c₀ * l T) := by ring
    _ ≤ P.lam * (l T + c₀) := mul_le_mul_of_nonneg_left h2 hlam

end HF



section TraceInputs

theorem trGhat_sub_N_le {a L N trGt C sqX : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : |trGt - a * L * N| ≤ C * (L * sqX)) :
    |(a * L)⁻¹ * trGt - N| ≤ C * sqX / a := by
  have haL : 0 < a * L := mul_pos ha hL
  have e : (a * L)⁻¹ * trGt - N = (a * L)⁻¹ * (trGt - a * L * N) := by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 haL), ← div_eq_inv_mul, div_le_iff₀ haL]
  calc |trGt - a * L * N| ≤ C * (L * sqX) := h
    _ = C * sqX / a * (a * L) := by field_simp

end TraceInputs


section Growth
open Filter Asymptotics Topology Real

lemma tendsto_l_atTop : Tendsto l atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))

lemma eventually_l_pos : ∀ᶠ T in atTop, 0 < l T := tendsto_l_atTop.eventually_gt_atTop 0

lemma eventually_one_le_l : ∀ᶠ T in atTop, 1 ≤ l T := tendsto_l_atTop.eventually_ge_atTop 1

lemma tendsto_L_atTop (P : Params) (hlam : 0 < P.lam) : Tendsto P.L atTop atTop :=
  tendsto_l_atTop.const_mul_atTop hlam

lemma log_eq_l_add {T : ℝ} (hT : 0 < T) : Real.log T = l T + Real.log (2 * π) := by
  rw [l, Real.log_div hT.ne' (by positivity)]; ring

lemma tendsto_Tl_atTop : Tendsto (fun T => T * l T) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_l_atTop

lemma sqrtX_eq (P : Params) {T : ℝ} (hT : 0 < T) :
    Real.sqrt (P.X T) = (T / (2 * π)) ^ (P.lam / 2) := by
  rw [Params.X, ← Real.exp_half, Params.L, l, Real.rpow_def_of_pos (by positivity)]
  congr 1; ring

lemma tendsto_rpow_halflam_sub_one (P : Params) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
  have : Tendsto (fun T : ℝ => T ^ (-(1 - P.lam / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  simpa [neg_sub] using this

lemma isLittleO_sqrtX_Tl (P : Params) (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) :
    (fun T => Real.sqrt (P.X T)) =o[atTop] fun T => T * l T := by
  refine (isLittleO_iff).2 fun c hc => ?_
  filter_upwards [(tendsto_rpow_halflam_sub_one P hlam1).eventually (eventually_le_nhds hc),
    eventually_gt_atTop 0, eventually_one_le_l] with T hTc hT hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by positivity), sqrtX_eq P hT]
  have h2π : T / (2 * π) ≤ T := div_le_self hT.le (by linarith [Real.pi_gt_three])
  calc (T / (2 * π)) ^ (P.lam / 2) ≤ T ^ (P.lam / 2) :=
        Real.rpow_le_rpow (by positivity) h2π (by linarith)
    _ = T * T ^ (P.lam / 2 - 1) := by
        conv_lhs => rw [show P.lam / 2 = 1 + (P.lam / 2 - 1) by ring]
        rw [Real.rpow_add hT, Real.rpow_one]
    _ ≤ T * c := mul_le_mul_of_nonneg_left hTc hT.le
    _ = c * T * 1 := by ring
    _ ≤ c * T * l T := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = c * (T * l T) := by ring

end Growth



section Main
open Filter Asymptotics Topology

lemma isLittleO_of_tendsto_zero_mul {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    (fun T => f T * g T) =o[atTop] g := by
  simpa using ((isLittleO_one_iff ℝ).2 hf).mul_isBigO (isBigO_refl g atTop)

lemma isBigO_one_of_abs_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ᶠ T in atTop, |f T| ≤ C) :
    f =O[atTop] (fun _ => (1:ℝ)) :=
  IsBigO.of_bound C (by simpa using h)

lemma isLittleO_of_bdd_mul {f g N : ℝ → ℝ} (hf : f =O[atTop] (fun _ => (1:ℝ)))
    (hg : g =o[atTop] N) : (fun T => f T * g T) =o[atTop] N := by
  simpa using hf.mul_isLittleO hg

end Main

section MainBC
open Filter Asymptotics Topology

variable {m : Type*} [Fintype m]

lemma eventually_calE_nonneg (P : Params) (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, 0 ≤ P.calE T := by
  filter_upwards [eventually_one_le_l, eventually_gt_atTop (0:ℝ)] with T hl hT
  have hL : 0 < P.L T := by simp only [Params.L]; nlinarith
  have hlog : 0 ≤ Real.log (l T) := Real.log_nonneg hl
  have hX : 0 < P.X T := Real.exp_pos _
  simp only [Params.calE]
  positivity

end MainBC

section CalE
open Filter Topology Real

lemma X_le_T (P : Params) (hlam1 : P.lam ≤ 1) {T : ℝ} (hT : 2 * π ≤ T) : P.X T ≤ T := by
  have hπ : 0 < 2 * π := by positivity
  have hb : 1 ≤ T / (2 * π) := by rwa [le_div_iff₀ hπ, one_mul]
  have hX : P.X T = (T / (2 * π)) ^ P.lam := by
    rw [Params.X, Params.L, l, Real.rpow_def_of_pos (by positivity)]; ring_nf
  rw [hX]
  calc (T / (2 * π)) ^ P.lam ≤ (T / (2 * π)) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hb hlam1
    _ = T / (2 * π) := Real.rpow_one _
    _ ≤ T := div_le_self (by linarith) (by linarith [Real.pi_gt_three])

theorem calE_tendsto_zero (P : Params) (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw : 0 ≤ P.w) :
    Tendsto P.calE atTop (𝓝 0) := by
  have h1 : Tendsto (fun T => P.w / P.L T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_L_atTop P hlam)
  have h2 : Tendsto (fun T : ℝ => Real.log T ^ 2 / T) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simpa using this
  have h3 : Tendsto (fun T => Real.log (l T) / l T) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact this.comp tendsto_l_atTop
  have h4 := tendsto_rpow_halflam_sub_one P hlam1
  have hsum : Tendsto (fun T => P.w / P.L T + (Real.log T ^ 2 / T + Real.log (l T) / l T)
      + T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
    simpa using (h1.add (h2.add h3)).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (eventually_calE_nonneg P hlam hw) ?_
  filter_upwards [eventually_one_le_l, eventually_ge_atTop (2 * π)] with T hl hT2π
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT2π
  have hlpos : 0 < l T := by linarith
  have hlogl : 0 ≤ Real.log (l T) := Real.log_nonneg hl
  have hlogl' : Real.log (l T) ≤ l T := by linarith [Real.log_le_sub_one_of_pos hlpos]
  have hllog : l T ≤ Real.log T := by
    rw [log_eq_l_add hT]
    have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith
  have hX := X_le_T P hlam1 hT2π
  have hXpos : 0 ≤ P.X T := (Real.exp_pos _).le

  have hmid : (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T)
      ≤ Real.log T ^ 2 / T + Real.log (l T) / l T := by
    have e : (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T)
        = l T * Real.log (l T) / T + P.X T * Real.log (l T) / (T * l T) := by
      field_simp
    rw [e]
    gcongr ?_ + ?_
    ·
      apply div_le_div_of_nonneg_right _ hT.le
      calc l T * Real.log (l T) ≤ l T * l T := mul_le_mul_of_nonneg_left hlogl' hlpos.le
        _ ≤ Real.log T * Real.log T := mul_le_mul hllog hllog hlpos.le (hlpos.le.trans hllog)
        _ = Real.log T ^ 2 := by ring
    ·
      rw [div_le_div_iff₀ (by positivity) hlpos]
      calc P.X T * Real.log (l T) * l T ≤ T * Real.log (l T) * l T := by gcongr
        _ = Real.log (l T) * (T * l T) := by ring
  simp only [Params.calE]
  linarith

end CalE

end Assembly
end Zeta23

end
end

section
namespace Mertens

open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

end Mertens
end

section
namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

theorem sum_vonMangoldt_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ≤ (Real.log 4 + 4) * x :=
  Chebyshev.psi_le_const_mul_self hx

section Cheb1b

open MeasureTheory intervalIntegral

private lemma sum_Icc_eq_sum_Ioc {c : ℕ → ℝ} (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Ioc 0 n, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hc, zero_add]

private lemma psi_eq_sum_Icc' (t : ℝ) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k = Chebyshev.psi t := by
  rw [sum_Icc_eq_sum_Ioc (by simp) ⌊t⌋₊]; rfl

private lemma abel_sqrt {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n
      = x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x
        + 2⁻¹ * ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t := by
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x,
      DifferentiableAt ℝ (fun t : ℝ => t ^ (-(2⁻¹ : ℝ))) t := fun t ht =>
    Real.differentiableAt_rpow_const_of_ne _ (by nlinarith [ht.1] : t ≠ 0)
  have hderiv : deriv (fun t : ℝ => t ^ (-(2⁻¹ : ℝ)))
      = fun t : ℝ => -(2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ) - 1) := Real.deriv_rpow_const' _
  have hf_int : IntegrableOn (deriv fun t : ℝ => t ^ (-(2⁻¹ : ℝ))) (Set.Icc 1 x) := by
    rw [hderiv]
    refine (ContinuousOn.mul continuousOn_const ?_).integrableOn_Icc
    intro t ht
    exact (Real.continuousAt_rpow_const t _
      (Or.inl (by nlinarith [ht.1] : t ≠ 0))).continuousWithinAt
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n) (by simp) x hf_diff hf_int
  have hL : ∑ k ∈ Icc 0 ⌊x⌋₊, (k : ℝ) ^ (-(2⁻¹ : ℝ)) * Λ k
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hrw : (k : ℝ) ^ (-(2⁻¹ : ℝ)) = (Real.sqrt k)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg k)]
      norm_num
    rw [hrw, div_eq_mul_inv, mul_comm]
  rw [hL, psi_eq_sum_Icc'] at habel
  have hI : (∫ t in Set.Ioc 1 x, deriv (fun t : ℝ => t ^ (-(2⁻¹ : ℝ))) t
        * ∑ k ∈ Icc 0 ⌊t⌋₊, (fun n => Λ n) k)
      = -(2⁻¹ : ℝ) * ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [hderiv]
    rw [← psi_eq_sum_Icc' t]
    ring
  rw [habel, hI]
  ring

private lemma integral_tail_bound {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t
      ≤ Real.log 4 * (2 * Real.sqrt x - 2) + Real.log x ^ 2 := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx

  set g : ℝ → ℝ := fun t => Real.log 4 * t ^ (-(2⁻¹ : ℝ)) + 2 * (Real.log t * t⁻¹) with hg
  have hcont_g : ContinuousOn g (Set.Icc 1 x) := by
    apply ContinuousOn.add
    · exact continuousOn_const.mul fun t ht =>
        (Real.continuousAt_rpow_const t _
          (Or.inl (by nlinarith [ht.1] : t ≠ 0))).continuousWithinAt
    · refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
      · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
      · exact continuousOn_inv₀.mono fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          nlinarith [ht.1]

  have hpoint : ∀ t ∈ Set.Ioc (1 : ℝ) x,
      t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t ≤ g t := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := ht.1.le
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
    have hψ : Chebyshev.psi t ≤ Real.log 4 * t + 2 * Real.sqrt t * Real.log t :=
      Chebyshev.psi_le ht1
    have hrnn : (0 : ℝ) ≤ t ^ (-(2⁻¹ : ℝ) - 1) := Real.rpow_nonneg ht0.le _
    calc t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t
        ≤ t ^ (-(2⁻¹ : ℝ) - 1) * (Real.log 4 * t + 2 * Real.sqrt t * Real.log t) :=
          mul_le_mul_of_nonneg_left hψ hrnn
      _ = g t := by
          rw [hg]
          have e1 : t ^ (-(2⁻¹ : ℝ) - 1) * t = t ^ (-(2⁻¹ : ℝ)) := by
            rw [← Real.rpow_add_one ht0.ne']
            ring_nf
          have e2 : t ^ (-(2⁻¹ : ℝ) - 1) * Real.sqrt t = t⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_neg_one t]
            norm_num
          calc t ^ (-(2⁻¹ : ℝ) - 1) * (Real.log 4 * t + 2 * Real.sqrt t * Real.log t)
              = Real.log 4 * (t ^ (-(2⁻¹ : ℝ) - 1) * t)
                + 2 * ((t ^ (-(2⁻¹ : ℝ) - 1) * Real.sqrt t) * Real.log t) := by ring
            _ = Real.log 4 * t ^ (-(2⁻¹ : ℝ)) + 2 * (Real.log t * t⁻¹) := by
                rw [e1, e2]; ring

  have hint_g : IntegrableOn g (Set.Ioc 1 x) :=
    (hcont_g.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmeas_f : AEStronglyMeasurable (fun t : ℝ => t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t)
      (volume.restrict (Set.Ioc 1 x)) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (Real.continuousAt_rpow_const t _
          (Or.inl (by nlinarith [(Set.mem_Ioc.mp ht).1] : t ≠ 0))).continuousWithinAt)
        measurableSet_Ioc)
    · exact (Chebyshev.psi_mono.measurable.aestronglyMeasurable).restrict
  have hint_f : IntegrableOn (fun t : ℝ => t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t)
      (Set.Ioc 1 x) := by
    refine Integrable.mono' (g := fun _ => (Real.log 4 + 4) * x)
      (integrableOn_const (by simp)) hmeas_f ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : (1 : ℝ) ≤ t := ht.1.le
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
    have h1 : t ^ (-(2⁻¹ : ℝ) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    have h2 : (0 : ℝ) ≤ Chebyshev.psi t := Chebyshev.psi_nonneg t
    have h3 : Chebyshev.psi t ≤ (Real.log 4 + 4) * x :=
      le_trans (Chebyshev.psi_mono ht.2) (Chebyshev.psi_le_const_mul_self hx0.le)
    have hrnn : (0 : ℝ) ≤ t ^ (-(2⁻¹ : ℝ) - 1) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn h2)]
    calc t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t ≤ 1 * Chebyshev.psi t :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = Chebyshev.psi t := one_mul _
      _ ≤ (Real.log 4 + 4) * x := h3

  refine le_trans (setIntegral_mono_on hint_f hint_g measurableSet_Ioc hpoint) ?_
  rw [← intervalIntegral.integral_of_le hx]
  have hi1 : IntervalIntegrable (fun t : ℝ => Real.log 4 * t ^ (-(2⁻¹ : ℝ))) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const t _
        (Or.inl (by nlinarith [ht.1] : t ≠ 0))).continuousWithinAt
  have hi2 : IntervalIntegrable (fun t : ℝ => 2 * (Real.log t * t⁻¹)) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
  rw [hg]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hv1 : ∫ t in (1:ℝ)..x, t ^ (-(2⁻¹ : ℝ)) = 2 * Real.sqrt x - 2 := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2⁻¹)))]
    rw [Real.one_rpow]
    rw [Real.sqrt_eq_rpow]
    norm_num
    ring
  have hv2 : ∫ t in (1:ℝ)..x, Real.log t * t⁻¹ = Real.log x ^ 2 / 2 := by
    have hftc : ∀ t ∈ Set.uIcc (1:ℝ) x,
        HasDerivAt (fun t : ℝ => Real.log t ^ 2 / 2) (Real.log t * t⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by nlinarith [ht.1]
      have h := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
      have heq : Real.log t * t⁻¹ = ((2 : ℕ) : ℝ) * Real.log t ^ (2 - 1) * t⁻¹ / 2 := by
        push_cast
        ring
      rw [heq]
      exact h
    have hint : IntervalIntegrable (fun t : ℝ => Real.log t * t⁻¹) volume 1 x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx]
      refine ContinuousOn.mul ?_ ?_
      · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
      · exact continuousOn_inv₀.mono fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          nlinarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
    simp [Real.log_one]
  rw [hv1, hv2]
  ring_nf
  nlinarith [Real.sqrt_nonneg x, Real.log_nonneg hx]

end Cheb1b

theorem sum_vonMangoldt_div_sqrt_le_precise {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n
      ≤ 2 * Real.log 4 * Real.sqrt x + 2 * Real.log x + Real.log x ^ 2 / 2 := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  rw [abel_sqrt hx]
  have h1 : x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x
      ≤ Real.log 4 * Real.sqrt x + 2 * Real.log x := by
    have hψ := Chebyshev.psi_le hx
    have hnn : (0 : ℝ) ≤ x ^ (-(2⁻¹ : ℝ)) := Real.rpow_nonneg hx0.le _
    have e1 : x ^ (-(2⁻¹ : ℝ)) * x = Real.sqrt x := by
      rw [← Real.rpow_add_one hx0.ne', Real.sqrt_eq_rpow]; norm_num
    have e2 : x ^ (-(2⁻¹ : ℝ)) * Real.sqrt x = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
    calc x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x
        ≤ x ^ (-(2⁻¹ : ℝ)) * (Real.log 4 * x + 2 * Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_left hψ hnn
      _ = Real.log 4 * (x ^ (-(2⁻¹ : ℝ)) * x)
          + 2 * (x ^ (-(2⁻¹ : ℝ)) * Real.sqrt x) * Real.log x := by ring
      _ = Real.log 4 * Real.sqrt x + 2 * Real.log x := by rw [e1, e2]; ring
  have h2 := integral_tail_bound hx
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith [h1, h2]

theorem sum_vonMangoldt_div_sqrt_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ (2 * Real.log 4 + 16) * Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have h := sum_vonMangoldt_div_sqrt_le_precise hx
  have hq : x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hlog : Real.log x ≤ 4 * x ^ ((4 : ℝ)⁻¹) := by
    have h4 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 4⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h4
    linarith
  have h14 : x ^ ((4 : ℝ)⁻¹) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hlognn : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have h14nn : (0 : ℝ) ≤ x ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have hsq : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by nlinarith [hlog, hlognn, hq, h14nn]
  have h2log : 2 * Real.log x ≤ 8 * Real.sqrt x := by nlinarith [hlog, h14, h14nn]
  nlinarith [h, hsq, h2log]

theorem sum_vonMangoldt_div_sqrt_le_three_explicit {x : ℝ}
    (hx : max 1 ((48 / (3 - 2 * Real.log 4)) ^ 4) ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x := by
  have hlog4lt : Real.log 4 < 3 / 2 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h2]; nlinarith [Real.log_two_lt_d9]
  set c : ℝ := 3 - 2 * Real.log 4 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hx' : max 1 ((48 / c) ^ 4) ≤ x := by rw [hc]; exact hx

  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx'
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have h := sum_vonMangoldt_div_sqrt_le_precise hx1
  have hlog8 : Real.log x ≤ 8 * x ^ ((8 : ℝ)⁻¹) := by
    have h8 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 8⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h8
    linarith
  have h18nn : (0 : ℝ) ≤ x ^ ((8 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have h14nn : (0 : ℝ) ≤ x ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have hq8 : x ^ ((8 : ℝ)⁻¹) * x ^ ((8 : ℝ)⁻¹) = x ^ ((4 : ℝ)⁻¹) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hsq : Real.log x ^ 2 ≤ 64 * x ^ ((4 : ℝ)⁻¹) := by
    nlinarith [hlog8, Real.log_nonneg hx1, hq8, h18nn]
  have h84 : x ^ ((8 : ℝ)⁻¹) ≤ x ^ ((4 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hbound : 2 * Real.log x + Real.log x ^ 2 / 2 ≤ 48 * x ^ ((4 : ℝ)⁻¹) := by
    nlinarith [hlog8, hsq, h84]
  have hxc : (48 / c) ^ 4 ≤ x := le_trans (le_max_right _ _) hx'
  have h48nn : (0 : ℝ) ≤ 48 / c := by positivity
  have hx14 : 48 / c ≤ x ^ ((4 : ℝ)⁻¹) := by
    have hmono := Real.rpow_le_rpow (by positivity) hxc (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    rwa [← Real.rpow_natCast (48 / c) 4, ← Real.rpow_mul h48nn,
      (by norm_num : ((4 : ℕ) : ℝ) * (4 : ℝ)⁻¹ = 1), Real.rpow_one] at hmono
  have hsqrt : Real.sqrt x = x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹) := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hkey : 48 * x ^ ((4 : ℝ)⁻¹) ≤ c * Real.sqrt x := by
    rw [hsqrt]
    have hc48 : c * (48 / c) = 48 := by field_simp
    have h1 : (48 : ℝ) ≤ c * x ^ ((4 : ℝ)⁻¹) := by
      have h2 := mul_le_mul_of_nonneg_left hx14 hcpos.le
      rwa [hc48] at h2
    calc 48 * x ^ ((4 : ℝ)⁻¹) ≤ (c * x ^ ((4 : ℝ)⁻¹)) * x ^ ((4 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 h14nn
      _ = c * (x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹)) := by ring
  nlinarith [h, hbound, hkey, hc]

theorem sum_vonMangoldt_div_sqrt_le_three :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x :=
  ⟨max 1 ((48 / (3 - 2 * Real.log 4)) ^ 4), fun _ hx => sum_vonMangoldt_div_sqrt_le_three_explicit hx⟩

theorem sum_one_div_sqrt_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hs : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1
    have h1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have h2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt hm1.le
    have key : 1 / Real.sqrt ((m : ℝ) + 1) ≤
        2 * Real.sqrt ((m : ℝ) + 1) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hs]
      nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)),
        Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg ((m : ℝ) + 1)]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [ih, key]

theorem sum_vonMangoldt_div_sqrt_mul_log_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤
      (4 * Real.log 4 + 40) * Real.sqrt x / Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  set R : ℕ := ⌊Real.sqrt x⌋₊ with hR
  have hsqx : Real.sqrt x ≤ x := (Real.sqrt_le_left hx0.le).mpr (by nlinarith)
  have hRle : R ≤ ⌊x⌋₊ := Nat.floor_le_floor hsqx
  have hsplit : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n))
      + ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) :=
    Finset.sum_Ioc_consecutive _ (Nat.zero_le R) hRle
  rw [← hsplit]

  have hpart1 : ∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)
      ≤ 2 * Real.sqrt R := by
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_one_div_sqrt_le R)
    obtain ⟨hn0, _⟩ := Finset.mem_Ioc.mp hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [vonMangoldt_apply_one]
    · have hncast : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h2.trans_lt' one_lt_two
      have hlogn : (0 : ℝ) < Real.log n := Real.log_pos hncast
      have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      calc Λ n / (Real.sqrt n * Real.log n)
          ≤ Real.log n / (Real.sqrt n * Real.log n) := by
            gcongr
            exact vonMangoldt_le_log
        _ = 1 / Real.sqrt n := by field_simp
  have hq : x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h14nn : (0 : ℝ) ≤ x ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have hsqR : Real.sqrt R ≤ x ^ ((4 : ℝ)⁻¹) := by
    have h1 : Real.sqrt (R : ℝ) ≤ Real.sqrt (Real.sqrt x) :=
      Real.sqrt_le_sqrt (Nat.floor_le (Real.sqrt_nonneg x))
    have h2 : Real.sqrt (Real.sqrt x) = x ^ ((4 : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx0.le]
      norm_num
    rwa [h2] at h1
  have hlog : Real.log x ≤ 4 * x ^ ((4 : ℝ)⁻¹) := by
    have h4 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 4⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h4
    linarith

  have hS := sum_vonMangoldt_div_sqrt_le hx1
  have hsub : ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / Real.sqrt n
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
    · exact Finset.Ioc_subset_Ioc (Nat.zero_le R) le_rfl
    · exact div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hpart2 : ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
      ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
    have step : ∀ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
        ≤ 2 / Real.log x * (Λ n / Real.sqrt n) := by
      intro n hn
      obtain ⟨hnR, _⟩ := Finset.mem_Ioc.mp hn
      have hsx : Real.sqrt x < (n : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt x)
        have hn1 : (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnR
        rw [hR] at hn1
        linarith
      have hsx0 : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans hsx0 hsx
      have hlogn : Real.log x / 2 ≤ Real.log n := by
        have := Real.log_le_log hsx0 hsx.le
        rwa [Real.log_sqrt hx0.le] at this
      have hlogn0 : (0 : ℝ) < Real.log n := lt_of_lt_of_le (by positivity) hlogn
      have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn0
      have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
      have ha : (0 : ℝ) ≤ Λ n / Real.sqrt n := div_nonneg hΛ hsn.le
      have hL2 : (0 : ℝ) < Real.log x / 2 := by positivity
      calc Λ n / (Real.sqrt n * Real.log n)
          = (Λ n / Real.sqrt n) / Real.log n := by rw [div_div]
        _ ≤ (Λ n / Real.sqrt n) / (Real.log x / 2) := by
            rw [div_le_div_iff₀ hlogn0 hL2]
            exact mul_le_mul_of_nonneg_left hlogn ha
        _ = 2 / Real.log x * (Λ n / Real.sqrt n) := by
            rw [div_div_eq_mul_div]
            ring
    calc ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
        ≤ ∑ n ∈ Ioc R ⌊x⌋₊, 2 / Real.log x * (Λ n / Real.sqrt n) :=
          Finset.sum_le_sum step
      _ = 2 / Real.log x * ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / Real.sqrt n := by
          rw [Finset.mul_sum]
      _ ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
          have h2l : (0 : ℝ) ≤ 2 / Real.log x := by positivity
          exact mul_le_mul_of_nonneg_left (le_trans hsub hS) h2l

  rw [le_div_iff₀ hlx]
  have e2 : 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) * Real.log x
      = 2 * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
    field_simp
  have hp1log : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
      ≤ 8 * Real.sqrt x := by
    have step1 : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
        ≤ (2 * Real.sqrt R) * Real.log x :=
      mul_le_mul_of_nonneg_right hpart1 hlx.le
    have step2 : (2 * Real.sqrt R) * Real.log x ≤ (2 * x ^ ((4 : ℝ)⁻¹)) * (4 * x ^ ((4 : ℝ)⁻¹)) := by
      have hsR0 : (0 : ℝ) ≤ Real.sqrt R := Real.sqrt_nonneg _
      nlinarith [hsqR, hlog, hlx, h14nn]
    have step3 : (2 * x ^ ((4 : ℝ)⁻¹)) * (4 * x ^ ((4 : ℝ)⁻¹)) = 8 * Real.sqrt x := by
      rw [← hq]; ring
    linarith
  have hp2log : (∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
      ≤ 2 * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
    calc (∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
        ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) * Real.log x :=
          mul_le_mul_of_nonneg_right hpart2 hlx.le
      _ = 2 * ((2 * Real.log 4 + 16) * Real.sqrt x) := e2
  have hfin : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)
      + ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
      = (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
        + (∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x := by ring
  rw [hfin]
  nlinarith [hp1log, hp2log]

theorem sum_vonMangoldt_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ (Real.log 4 + 4) * x * Real.log x := by
  have h0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
  have key : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n) * Real.log x := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
    have hnx : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hnN) (Nat.floor_le h0)
    have h1 : Λ n ≤ Real.log x :=
      le_trans vonMangoldt_le_log (Real.log_le_log (by exact_mod_cast hn0) hnx)
    calc Λ n ^ 2 = Λ n * Λ n := pow_two _
      _ ≤ Λ n * Real.log x := mul_le_mul_of_nonneg_left h1 vonMangoldt_nonneg
  refine key.trans ?_
  have h2 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ≤ (Real.log 4 + 4) * x :=
    Chebyshev.psi_le_const_mul_self h0
  have h3 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have h4 : (0 : ℝ) ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n :=
    Finset.sum_nonneg fun n _ => vonMangoldt_nonneg
  calc (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n) * Real.log x
      ≤ ((Real.log 4 + 4) * x) * Real.log x := mul_le_mul_of_nonneg_right h2 h3
    _ = (Real.log 4 + 4) * x * Real.log x := by ring

section Cheb2

open MeasureTheory

theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx

private noncomputable def Msum (t : ℝ) : ℝ := ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k

private noncomputable def M2sum (t : ℝ) : ℝ := ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k

private lemma Msum_eq_Ioc (t : ℝ) : Msum t = ∑ k ∈ Ioc 0 ⌊t⌋₊, Λ k / k :=
  sum_Icc_eq_sum_Ioc (by simp) ⌊t⌋₊

private lemma M2sum_eq_Ioc (t : ℝ) : M2sum t = ∑ k ∈ Ioc 0 ⌊t⌋₊, Λ k ^ 2 / k :=
  sum_Icc_eq_sum_Ioc (by simp) ⌊t⌋₊

private lemma Msum_mono : Monotone Msum := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
    fun n _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)

private lemma M2sum_mono : Monotone M2sum := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
    fun n _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)

private lemma Msum_nonneg (t : ℝ) : 0 ≤ Msum t :=
  Finset.sum_nonneg fun n _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)

private lemma M2sum_nonneg (t : ℝ) : 0 ≤ M2sum t :=
  Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)

private lemma abel_log_Msum {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n)
      = Real.log x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n
        - ∫ t in Set.Ioc 1 x, t⁻¹ * Msum t := by
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ Real.log t := fun t ht =>
    Real.differentiableAt_log (by nlinarith [ht.1])
  have hf_int : IntegrableOn (deriv Real.log) (Set.Icc 1 x) := by
    rw [Real.deriv_log']
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n / n) (by simp) x hf_diff hf_int
  have hL : ∑ k ∈ Icc 0 ⌊x⌋₊, Real.log k * ((fun n : ℕ => Λ n / n) k)
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n) := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  have hR : ∑ k ∈ Icc 0 ⌊x⌋₊, (fun n : ℕ => Λ n / n) k
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  rw [hL, hR] at habel
  rw [habel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [Real.deriv_log]
  rfl

private lemma abel_log_M2sum {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n ^ 2 / n)
      = Real.log x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n
        - ∫ t in Set.Ioc 1 x, t⁻¹ * M2sum t := by
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ Real.log t := fun t ht =>
    Real.differentiableAt_log (by nlinarith [ht.1])
  have hf_int : IntegrableOn (deriv Real.log) (Set.Icc 1 x) := by
    rw [Real.deriv_log']
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n ^ 2 / n) (by simp) x hf_diff hf_int
  have hL : ∑ k ∈ Icc 0 ⌊x⌋₊, Real.log k * ((fun n : ℕ => Λ n ^ 2 / n) k)
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n ^ 2 / n) := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  have hR : ∑ k ∈ Icc 0 ⌊x⌋₊, (fun n : ℕ => Λ n ^ 2 / n) k
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  rw [hL, hR] at habel
  rw [habel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [Real.deriv_log]
  rfl

private lemma integral_inv_Ioc {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t⁻¹ = Real.log x := by
  rw [← intervalIntegral.integral_of_le hx, integral_inv ?h]
  · rw [div_one]
  case h =>
    rw [Set.uIcc_of_le hx]
    intro h
    rw [Set.mem_Icc] at h
    linarith [h.1]

private lemma integral_inv_mul_log {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t = Real.log x ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le hx]
  have hftc : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ => Real.log t ^ 2 / 2) (t⁻¹ * Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by nlinarith [ht.1]
    have h := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
    have heq : t⁻¹ * Real.log t = ((2 : ℕ) : ℝ) * Real.log t ^ (2 - 1) * t⁻¹ / 2 := by
      push_cast
      ring
    rw [heq]
    exact h
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ * Real.log t) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  simp [Real.log_one]

private lemma integral_inv_mul_log_sq {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t ^ 2 = Real.log x ^ 3 / 3 := by
  rw [← intervalIntegral.integral_of_le hx]
  have hlogcont : ContinuousOn Real.log (Set.Icc 1 x) := fun t ht =>
    (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  have hftc : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ => Real.log t ^ 3 / 3) (t⁻¹ * Real.log t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by nlinarith [ht.1]
    have h := ((Real.hasDerivAt_log ht0).pow 3).div_const 3
    have heq : t⁻¹ * Real.log t ^ 2 = ((3 : ℕ) : ℝ) * Real.log t ^ (3 - 1) * t⁻¹ / 3 := by
      push_cast
      ring
    rw [heq]
    exact h
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ * Real.log t ^ 2) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.mul ?_ (hlogcont.pow 2)
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  simp [Real.log_one]

private lemma integrableOn_inv_mul_mono {M : ℝ → ℝ} (hmono : Monotone M)
    (hnn : ∀ t, 0 ≤ M t) {x : ℝ} (_hx : 1 ≤ x) :
    IntegrableOn (fun t : ℝ => t⁻¹ * M t) (Set.Ioc 1 x) := by
  refine Integrable.mono' (g := fun _ => M x)
    (integrableOn_const (by simp)) ?_ ?_
  · exact (measurable_inv.mul hmono.measurable).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : (1 : ℝ) < t := ht.1
    have hti : t⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right; linarith
    have h0 : (0 : ℝ) ≤ t⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hnn t))]
    calc t⁻¹ * M t ≤ 1 * M t := mul_le_mul_of_nonneg_right hti (hnn t)
      _ = M t := one_mul _
      _ ≤ M x := hmono ht.2

private lemma sum_log_mul_vonMangoldt_div_bound {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n)) - Real.log x ^ 2 / 2|
      ≤ 2 * (Real.log 4 + 4) * Real.log x := by
  set K : ℝ := Real.log 4 + 4 with hK
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hlx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have hMert : ∀ t : ℝ, 1 ≤ t → |Msum t - Real.log t| ≤ K := fun t ht => by
    rw [Msum_eq_Ioc]
    exact mertensFirst ht
  have habel := abel_log_Msum hx
  have hint_log : IntegrableOn (fun t : ℝ => t⁻¹ * Real.log t) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  have hint_M : IntegrableOn (fun t : ℝ => t⁻¹ * Msum t) (Set.Ioc 1 x) :=
    integrableOn_inv_mul_mono Msum_mono Msum_nonneg hx
  have hint_inv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have hint_diff : IntegrableOn (fun t : ℝ => t⁻¹ * (Msum t - Real.log t)) (Set.Ioc 1 x) :=
    ((hint_M.sub hint_log).congr_fun
      (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc)
  have hsplit : ∫ t in Set.Ioc 1 x, t⁻¹ * Msum t
      = (∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t)
        + ∫ t in Set.Ioc 1 x, t⁻¹ * (Msum t - Real.log t) := by
    rw [← MeasureTheory.integral_add hint_log hint_diff]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  have hE : |∫ t in Set.Ioc 1 x, t⁻¹ * (Msum t - Real.log t)| ≤ K * Real.log x := by
    have hb : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 x)),
        ‖t⁻¹ * (Msum t - Real.log t)‖ ≤ K * t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : (1 : ℝ) ≤ t := ht.1.le
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t⁻¹),
        mul_comm K t⁻¹]
      exact mul_le_mul_of_nonneg_left (hMert t ht1) (by positivity)
    calc |∫ t in Set.Ioc 1 x, t⁻¹ * (Msum t - Real.log t)|
        ≤ ∫ t in Set.Ioc 1 x, K * t⁻¹ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (hint_inv.const_mul K) hb
      _ = K * ∫ t in Set.Ioc 1 x, t⁻¹ := MeasureTheory.integral_const_mul K _
      _ = K * Real.log x := by rw [integral_inv_Ioc hx]
  have hMx : |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ K := mertensFirst hx
  rw [habel, hsplit, integral_inv_mul_log hx]
  have harr : Real.log x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n)
        - (Real.log x ^ 2 / 2 + ∫ t in Set.Ioc 1 x, t⁻¹ * (Msum t - Real.log t))
        - Real.log x ^ 2 / 2
      = Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)
        - ∫ t in Set.Ioc 1 x, t⁻¹ * (Msum t - Real.log t) := by ring
  rw [harr]
  have h1 : |Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)| ≤ Real.log x * K := by
    rw [abs_mul, abs_of_nonneg hlx]
    exact mul_le_mul_of_nonneg_left hMx hlx
  calc |Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)
        - ∫ t in Set.Ioc 1 x, t⁻¹ * (Msum t - Real.log t)|
      ≤ |Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)|
        + |∫ t in Set.Ioc 1 x, t⁻¹ * (Msum t - Real.log t)| := abs_sub _ _
    _ ≤ Real.log x * K + K * Real.log x := add_le_add h1 hE
    _ = 2 * K * Real.log x := by ring

private lemma sum_k_mul_half_pow_aux (K : ℕ) :
    (∑ k ∈ Icc 1 K, (k : ℝ) * (2⁻¹) ^ k) + ((K : ℝ) + 2) * (2⁻¹) ^ K ≤ 2 := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hp : ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ m * (2 : ℝ)⁻¹ := pow_succ _ _
    push_cast
    nlinarith [ih, hp, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m]

private lemma sum_k_mul_half_pow_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k : ℝ) * (2⁻¹) ^ k ≤ 2 := by
  have h := sum_k_mul_half_pow_aux K
  nlinarith [h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) K,
    (by positivity : (0 : ℝ) ≤ (K : ℝ) + 2)]

private lemma log_sq_div_sq_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log m ^ 2 / (m : ℝ) ^ 2 ≤ 64 * ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog : Real.log m ≤ 8 * (m : ℝ) ^ ((8 : ℝ)⁻¹) := by
    have h8 := Real.log_le_rpow_div hm0.le (by norm_num : (0 : ℝ) < 8⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h8
    linarith
  have h18nn : (0 : ℝ) ≤ (m : ℝ) ^ ((8 : ℝ)⁻¹) := Real.rpow_nonneg hm0.le _
  have hq8 : (m : ℝ) ^ ((8 : ℝ)⁻¹) * (m : ℝ) ^ ((8 : ℝ)⁻¹) = (m : ℝ) ^ ((4 : ℝ)⁻¹) := by
    rw [← Real.rpow_add hm0]; norm_num
  have hsq : Real.log m ^ 2 ≤ 64 * (m : ℝ) ^ ((4 : ℝ)⁻¹) := by
    nlinarith [hlog, Real.log_nonneg hm1, hq8, h18nn]
  have e : (m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2 = ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_sub hm0, ← Real.rpow_neg hm0.le]
    norm_num
  calc Real.log m ^ 2 / (m : ℝ) ^ 2
      ≤ 64 * (m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2 := by gcongr
    _ = 64 * ((m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2) := by ring
    _ = 64 * ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by rw [e]

private lemma defect_term_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
      ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · rw [← hk1]
    norm_num
    positivity
  · have hk2' : 2 ≤ k := hk2
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsplitpow : (p : ℝ) ^ k = (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hgepow : (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ (k - 2) :=
      pow_le_pow_left₀ (by norm_num) hp2 _
    have hden : (p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ k := by
      rw [hsplitpow]
      gcongr
    have hnum_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) * Real.log p ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h1 : ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
        ≤ ((k : ℝ) - 1) * Real.log p ^ 2 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) := by
      gcongr
    have e1 : ((k : ℝ) - 1) * Real.log p ^ 2 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2))
        = (((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹) * (Real.log p ^ 2 / (p : ℝ) ^ 2) := by
      field_simp
    have e2 : ((2 : ℝ) ^ (k - 2))⁻¹ = 4 * ((2 : ℝ) ^ k)⁻¹ := by
      have h4 : (2 : ℝ) ^ (k - 2) * 4 = 2 ^ k := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
      rw [← h4, mul_inv]
      field_simp
    have hfac_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹ :=
      mul_nonneg (by linarith) (by positivity)
    have hAP : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ :=
      mul_nonneg (by positivity) (by positivity)
    calc ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
        ≤ ((k : ℝ) - 1) * Real.log p ^ 2 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) := h1
      _ = (((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹) * (Real.log p ^ 2 / (p : ℝ) ^ 2) := e1
      _ ≤ (((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹) * (64 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
          mul_le_mul_of_nonneg_left (log_sq_div_sq_le hp.two_le) hfac_nn
      _ = (((k : ℝ) - 1) * (4 * ((2 : ℝ) ^ k)⁻¹)) * (64 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹) := by
          rw [e2]
      _ ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
          rw [inv_pow]
          nlinarith [hAP]

lemma rpow_inv_le_telescope {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 2 * (1 / Real.sqrt (m - 1) - 1 / Real.sqrt m) := by
  have hm1 : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_of_lt hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm2 : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm10 : (0:ℝ) < (m : ℝ) - 1 := by linarith
  have hs : 0 < Real.sqrt ((m:ℝ) - 1) := Real.sqrt_pos.mpr hm10
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hmono : Real.sqrt ((m:ℝ) - 1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt m * Real.sqrt m = (m:ℝ) := Real.mul_self_sqrt hm0.le
  have h2 : Real.sqrt ((m:ℝ) - 1) * Real.sqrt ((m:ℝ) - 1) = (m:ℝ) - 1 := Real.mul_self_sqrt hm10.le
  have hprod : (Real.sqrt m - Real.sqrt ((m:ℝ) - 1)) * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1)) = 1 := by
    nlinarith [h1, h2]
  have hdiff : 1 / Real.sqrt ((m:ℝ) - 1) - 1 / Real.sqrt m
      = 1 / (Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1))) := by
    rw [div_sub_div _ _ hs.ne' hsm.ne', one_mul, mul_one]
    rw [show Real.sqrt m - Real.sqrt ((m:ℝ) - 1)
        = 1 / (Real.sqrt m + Real.sqrt ((m:ℝ) - 1)) from by
      rw [eq_div_iff (by positivity)]
      exact hprod]
    rw [div_div]
    ring_nf
  have hsq : Real.sqrt m = (m:ℝ) ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow m
  have h32 : (m:ℝ) ^ ((3:ℝ)/2) = (m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2) := by
    rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]
    norm_num
  have hden : Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1))
      ≤ 2 * (m:ℝ) ^ ((3:ℝ)/2) := by
    calc Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1))
        ≤ Real.sqrt m * Real.sqrt m * (2 * Real.sqrt m) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmono hsm.le) (by linarith)
            (by positivity) (by positivity)
      _ = 2 * ((m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2)) := by
          rw [hsq]
          ring
      _ = 2 * (m:ℝ) ^ ((3:ℝ)/2) := by rw [h32]
  have h74 : (m:ℝ) ^ ((3:ℝ)/2) ≤ (m:ℝ) ^ ((7:ℝ)/4) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rw [hdiff]
  calc ((m:ℝ) ^ ((7:ℝ)/4))⁻¹ = 1 / ((m:ℝ) ^ ((7:ℝ)/4)) := (one_div _).symm
    _ ≤ 1 / ((m:ℝ) ^ ((3:ℝ)/2)) := one_div_le_one_div_of_le (by positivity) h74
    _ = 2 * (1 / (2 * (m:ℝ) ^ ((3:ℝ)/2))) := by
        field_simp
    _ ≤ 2 * (1 / (Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact one_div_le_one_div_of_le (by positivity) hden

lemma sum_range_rpow_inv_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (N + 1), ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 3 - 2 / Real.sqrt N := by
  induction N with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hN with h1 | h1
      ·
        have hn0 : n = 0 := by omega
        subst hn0
        norm_num [Finset.sum_range_succ, Real.sqrt_one]
      ·
        have hn1 : 1 ≤ n := by omega
        have htel := rpow_inv_le_telescope (m := n + 1) (by omega)
        have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
        rw [hcast] at htel
        rw [Finset.sum_range_succ]
        have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
        have hs1 : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        calc ∑ m ∈ Finset.range (n + 1), ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹
              + (((n + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 4))⁻¹
            ≤ (3 - 2 / Real.sqrt n) + 2 * (1 / Real.sqrt n - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
              exact add_le_add (ih hn1) htel
          _ = 3 - 2 / Real.sqrt ((n:ℝ) + 1) := by
              rw [hc2]
              field_simp
              ring
          _ = 3 - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [hc2]

lemma tsum_rpow_neg_seven_quarters_le :
    ∑' m : ℕ, ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 3 := by
  refine tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rcases Nat.eq_zero_or_pos M with h0 | hM
    · subst h0
      norm_num [Finset.sum_range_succ]
    · refine le_trans (sum_range_rpow_inv_le hM) ?_
      have : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
      have h2 : 0 < 2 / Real.sqrt M := by positivity
      linarith

lemma defect_bounded_explicit : ∀ x : ℝ,
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n ≤ 1537 := by
  intro x
  have hsum74 : Summable (fun m : ℕ => ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set B : ℝ := ∑' m : ℕ, ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ with hB
  have hBnn : (0 : ℝ) ≤ B := tsum_nonneg fun m => by positivity
  have hB3 : B ≤ 3 := by
    rw [hB]
    exact tsum_rpow_neg_seven_quarters_le
  rcases lt_or_ge x 0 with hxneg | hx0
  · rw [Nat.floor_of_nonpos hxneg.le]
    simp only [Finset.Ioc_self, Finset.sum_empty]
    positivity
  have hvanish : ∀ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n ≠ 0 → IsPrimePow n := by
    intro n _ hne
    by_contra hnot
    rw [vonMangoldt_eq_zero_iff.mpr hnot] at hne
    simp at hne
  rw [← Finset.sum_filter_of_ne hvanish,
    Chebyshev.sum_PrimePow_eq_sum_sum (fun n => Λ n * (Real.log n - Λ n) / n) hx0]
  have hinner : ∀ k ∈ Icc 1 ⌊Real.log x / Real.log 2⌋₊,
      (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ))
        ≤ 256 * B * ((k : ℝ) * (2⁻¹) ^ k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    have hstep : ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ)
        ≤ ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hΛ : Λ (p ^ k) = Real.log p := by
        rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hpp]
      have hlg : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log p := by
        rw [Nat.cast_pow, Real.log_pow]
      have heq : Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ)
          = ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k := by
        rw [hΛ, hlg, Nat.cast_pow]
        ring
      rw [heq]
      exact defect_term_le hk1 hpp
    refine hstep.trans ?_
    rw [← Finset.mul_sum]
    have hs : (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹) ≤ B :=
      hsum74.sum_le_tsum _ fun i _ => by positivity
    calc 256 * ((k : ℝ) * (2⁻¹) ^ k)
          * (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹)
        ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * B :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 256 * B * ((k : ℝ) * (2⁻¹) ^ k) := by ring
  refine le_trans (Finset.sum_le_sum hinner) ?_
  rw [← Finset.mul_sum]
  have h2 := sum_k_mul_half_pow_le ⌊Real.log x / Real.log 2⌋₊
  nlinarith [h2, hBnn, hB3]

theorem sum_vonMangoldt_sq_div_eq_explicit : ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n) - Real.log x ^ 2 / 2|
      ≤ (2 * (Real.log 4 + 4) + 1537 / Real.log 2) * Real.log x := by
  set CD : ℝ := 1537 with hCDdef
  have hCD : ∀ y : ℝ, ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * (Real.log n - Λ n) / n ≤ CD := by
    intro y
    rw [hCDdef]
    exact defect_bounded_explicit y
  have hCD0 : (0:ℝ) < CD := by rw [hCDdef]; norm_num
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  intro x hx
  show _ ≤ (2 * (Real.log 4 + 4) + CD / Real.log 2) * Real.log x
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have h1 := abs_le.mp (sum_log_mul_vonMangoldt_div_bound hx1)
  have hdiff : (∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n))
        - ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hD0 : 0 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n :=
    Finset.sum_nonneg fun n _ =>
      div_nonneg (mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr vonMangoldt_le_log))
        (Nat.cast_nonneg n)
  have hDle := hCD x
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hCDlog : CD ≤ CD / Real.log 2 * Real.log x := by
    have hkey : CD / Real.log 2 * Real.log 2 = CD := div_mul_cancel₀ CD hlog2pos.ne'
    calc CD = CD / Real.log 2 * Real.log 2 := hkey.symm
      _ ≤ CD / Real.log 2 * Real.log x :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hnn : (0 : ℝ) ≤ CD / Real.log 2 * Real.log x :=
    mul_nonneg (by positivity) (Real.log_nonneg hx1)
  rw [abs_le]
  constructor
  · nlinarith [h1.1, h1.2, hdiff, hD0, hDle, hCDlog, hnn]
  · nlinarith [h1.1, h1.2, hdiff, hD0, hDle, hCDlog, hnn]

theorem sum_vonMangoldt_sq_div_eq :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n) - Real.log x ^ 2 / 2| ≤ C * Real.log x := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  exact ⟨_, by positivity, sum_vonMangoldt_sq_div_eq_explicit⟩

theorem sum_vonMangoldt_sq_div_mul_log_sub_eq_explicit : ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)) -
        Real.log x ^ 3 / 6|
      ≤ ((2 * (Real.log 4 + 4) + 1537 / Real.log 2) / 2 + 1 / Real.log 2) * Real.log x ^ 2 := by
  set C2 : ℝ := 2 * (Real.log 4 + 4) + 1537 / Real.log 2 with hC2def
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hC2 : ∀ y : ℝ, 2 ≤ y → |(∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n ^ 2 / n) - Real.log y ^ 2 / 2|
      ≤ C2 * Real.log y := by
    intro y hy
    rw [hC2def]
    exact sum_vonMangoldt_sq_div_eq_explicit y hy
  have hC20 : (0:ℝ) < C2 := by
    rw [hC2def]
    have h4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  intro x hx
  show _ ≤ (C2 / 2 + 1 / Real.log 2) * Real.log x ^ 2
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)

  have habel := abel_log_M2sum hx1
  have hident : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)
      = ∫ t in Set.Ioc 1 x, t⁻¹ * M2sum t := by
    have e1 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)
        = Real.log x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n)
          - ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n ^ 2 / n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e1, habel]
    ring
  rw [hident]

  have hM2b : ∀ t ∈ Set.Ioc (1 : ℝ) x,
      |M2sum t - Real.log t ^ 2 / 2| ≤ C2 * Real.log t + 1 := by
    intro t ht
    have hlt0 : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht.1.le
    rcases le_or_gt 2 t with h2 | h2
    · have h := hC2 t h2
      rw [M2sum_eq_Ioc]
      have hC2log : (0 : ℝ) ≤ C2 * Real.log t := mul_nonneg hC20.le hlt0
      calc |(∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n ^ 2 / n) - Real.log t ^ 2 / 2| ≤ C2 * Real.log t := h
        _ ≤ C2 * Real.log t + 1 := by linarith
    · have ht1 : (1 : ℝ) < t := ht.1
      have hfl : ⌊t⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ t)]
        constructor
        · exact_mod_cast ht1.le
        · exact_mod_cast (by linarith : t < 1 + 1)
      have hM20 : M2sum t = 0 := by
        rw [M2sum_eq_Ioc, hfl]
        rw [show Finset.Ioc 0 1 = {1} from rfl]
        simp [vonMangoldt_apply_one]
      rw [hM20, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hlt2 : Real.log t ≤ Real.log 2 := Real.log_le_log (by linarith) h2.le
      have hl21 : Real.log 2 < 1 := by nlinarith [Real.log_two_lt_d9]
      nlinarith [mul_nonneg hC20.le hlt0]

  have hcont_logsq : IntegrableOn (fun t : ℝ => t⁻¹ * (Real.log t ^ 2 / 2)) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    have hlogcont : ContinuousOn Real.log (Set.Icc 1 x) := fun t ht =>
      (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
    refine ContinuousOn.mul ?_ ((hlogcont.pow 2).div_const 2)
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have hint_M2 : IntegrableOn (fun t : ℝ => t⁻¹ * M2sum t) (Set.Ioc 1 x) :=
    integrableOn_inv_mul_mono M2sum_mono M2sum_nonneg hx1
  have hint_diff : IntegrableOn
      (fun t : ℝ => t⁻¹ * (M2sum t - Real.log t ^ 2 / 2)) (Set.Ioc 1 x) :=
    ((hint_M2.sub hcont_logsq).congr_fun
      (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc)
  have hsplit : ∫ t in Set.Ioc 1 x, t⁻¹ * M2sum t
      = (∫ t in Set.Ioc 1 x, t⁻¹ * (Real.log t ^ 2 / 2))
        + ∫ t in Set.Ioc 1 x, t⁻¹ * (M2sum t - Real.log t ^ 2 / 2) := by
    rw [← MeasureTheory.integral_add hcont_logsq hint_diff]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  have hval : ∫ t in Set.Ioc 1 x, t⁻¹ * (Real.log t ^ 2 / 2) = Real.log x ^ 3 / 6 := by
    have e : ∫ t in Set.Ioc 1 x, t⁻¹ * (Real.log t ^ 2 / 2)
        = ∫ t in Set.Ioc 1 x, (t⁻¹ * Real.log t ^ 2) * (1 / 2) :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
    rw [e, MeasureTheory.integral_mul_const, integral_inv_mul_log_sq hx1]
    ring

  have hint_invlog : IntegrableOn (fun t : ℝ => t⁻¹ * Real.log t) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  have hint_inv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have hE : |∫ t in Set.Ioc 1 x, t⁻¹ * (M2sum t - Real.log t ^ 2 / 2)|
      ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x := by
    have hg_int : IntegrableOn (fun t : ℝ => C2 * (t⁻¹ * Real.log t) + t⁻¹) (Set.Ioc 1 x) :=
      (hint_invlog.const_mul C2).add hint_inv
    have hb : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 x)),
        ‖t⁻¹ * (M2sum t - Real.log t ^ 2 / 2)‖ ≤ C2 * (t⁻¹ * Real.log t) + t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : (1 : ℝ) ≤ t := ht.1.le
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
      have hti : (0 : ℝ) ≤ t⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hti]
      calc t⁻¹ * |M2sum t - Real.log t ^ 2 / 2| ≤ t⁻¹ * (C2 * Real.log t + 1) :=
            mul_le_mul_of_nonneg_left (hM2b t ht) hti
        _ = C2 * (t⁻¹ * Real.log t) + t⁻¹ := by ring
    calc |∫ t in Set.Ioc 1 x, t⁻¹ * (M2sum t - Real.log t ^ 2 / 2)|
        ≤ ∫ t in Set.Ioc 1 x, (C2 * (t⁻¹ * Real.log t) + t⁻¹) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le hg_int hb
      _ = C2 * (∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t) + ∫ t in Set.Ioc 1 x, t⁻¹ := by
          rw [MeasureTheory.integral_add (hint_invlog.const_mul C2) hint_inv,
            MeasureTheory.integral_const_mul]
      _ = C2 * (Real.log x ^ 2 / 2) + Real.log x := by
          rw [integral_inv_mul_log hx1, integral_inv_Ioc hx1]

  rw [hsplit, hval]
  have harr : Real.log x ^ 3 / 6
        + (∫ t in Set.Ioc 1 x, t⁻¹ * (M2sum t - Real.log t ^ 2 / 2))
        - Real.log x ^ 3 / 6
      = ∫ t in Set.Ioc 1 x, t⁻¹ * (M2sum t - Real.log t ^ 2 / 2) := by ring
  rw [harr]
  have hlogx2 : Real.log x ≤ Real.log x ^ 2 / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
    nlinarith [hlx]
  calc |∫ t in Set.Ioc 1 x, t⁻¹ * (M2sum t - Real.log t ^ 2 / 2)|
      ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x := hE
    _ ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x ^ 2 / Real.log 2 := by linarith
    _ = (C2 / 2 + 1 / Real.log 2) * Real.log x ^ 2 := by
        field_simp

theorem sum_vonMangoldt_sq_div_mul_log_sub_eq :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)) -
          Real.log x ^ 3 / 6| ≤ C * Real.log x ^ 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  exact ⟨_, by positivity, sum_vonMangoldt_sq_div_mul_log_sub_eq_explicit⟩

theorem chebyshevMertens : ChebyshevMertens where
  cheb1a := ⟨Real.log 4 + 4, fun x hx => sum_vonMangoldt_le (by linarith)⟩
  cheb1b := sum_vonMangoldt_div_sqrt_le_three
  cheb1c := ⟨4 * Real.log 4 + 40, fun x hx => sum_vonMangoldt_div_sqrt_mul_log_le hx⟩
  cheb1d := ⟨Real.log 4 + 4, fun x hx => sum_vonMangoldt_sq_le (by linarith)⟩
  cheb2a := by
    obtain ⟨C, _, h⟩ := sum_vonMangoldt_sq_div_eq
    exact ⟨C, fun x hx => h x hx⟩
  cheb2b := by
    obtain ⟨C, _, h⟩ := sum_vonMangoldt_sq_div_mul_log_sub_eq
    exact ⟨C, fun x hx => h x hx⟩

end Cheb2

end Cheb
end Zeta23
end

section
noncomputable section

namespace Zeta23

theorem taperProfile_smoothTransition : TaperProfile Real.smoothTransition where
  contDiff := Real.smoothTransition.contDiff
  monotone := Real.smoothTransition.monotone
  eq_zero := fun _ hx => Real.smoothTransition.zero_of_nonpos hx
  eq_one := fun _ hx => Real.smoothTransition.one_of_one_le hx

def stdProfile : ℝ → ℝ := Real.smoothTransition

theorem taperProfile_stdProfile : TaperProfile stdProfile := taperProfile_smoothTransition

end Zeta23

end
end

section
noncomputable section

open Finset Complex
open scoped BigOperators ComplexConjugate

namespace Zeta23

def MVDiag (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (x s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * ∑ r, ‖x r‖ ^ 2 / δ r

namespace MV

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def coef (freq : ι → ℝ) (r s : ι) : ℂ :=
  if r = s then 0 else (((freq r - freq s : ℝ) : ℂ))⁻¹

def B (freq : ι → ℝ) (x z : ι → ℂ) : ℂ := ∑ r, ∑ s, x r * conj (z s) * coef freq r s

def N2 (δ : ι → ℝ) (x : ι → ℂ) : ℝ := ∑ r, ‖x r‖ ^ 2 / δ r

lemma sum_eq_B (freq : ι → ℝ) (x z : ι → ℂ) :
    (∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ))
      = B freq x z := by
  unfold B coef
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

lemma polar_term (a b a' b' : ℂ) :
    a * conj b' = (1 / 4 : ℂ) * ((a + b) * conj (a' + b') - (a - b) * conj (a' - b')
      + I * ((a + I * b) * conj (a' + I * b')) - I * ((a - I * b) * conj (a' - I * b'))) := by
  simp only [map_add, map_sub, map_mul, Complex.conj_I]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination ((1/2 : ℂ) * a * conj b' - (1/2 : ℂ) * b * conj a') * hI

lemma B_polar (freq : ι → ℝ) (x z : ι → ℂ) :
    B freq x z = (1 / 4 : ℂ) * (B freq (x + z) (x + z) - B freq (x - z) (x - z)
      + I * B freq (x + I • z) (x + I • z) - I * B freq (x - I • z) (x - I • z)) := by
  unfold B
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [polar_term (x r) (z r) (x s) (z s)]
  ring

omit [DecidableEq ι] in

lemma N2_polar (δ : ι → ℝ) (x z : ι → ℂ) :
    N2 δ (x + z) + N2 δ (x - z) + N2 δ (x + I • z) + N2 δ (x - I • z)
      = 4 * (N2 δ x + N2 δ z) := by
  unfold N2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h1 := parallelogram_law_with_norm ℝ (x r) (z r)
  have h2 := parallelogram_law_with_norm ℝ (x r) (I * z r)
  have hI : ‖I * z r‖ = ‖z r‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  rw [hI] at h2
  have key : ‖x r + z r‖ ^ 2 + ‖x r - z r‖ ^ 2 + ‖x r + I * z r‖ ^ 2 + ‖x r - I * z r‖ ^ 2
      = 4 * (‖x r‖ ^ 2 + ‖z r‖ ^ 2) := by
    simp only [sq]; linarith [h1, h2]
  rw [show (4:ℝ) * (‖x r‖ ^ 2 / δ r + ‖z r‖ ^ 2 / δ r) = (4 * (‖x r‖ ^ 2 + ‖z r‖ ^ 2)) / δ r by
    ring, ← key]
  ring

omit [DecidableEq ι] in
lemma N2_nonneg {δ : ι → ℝ} (hδ : ∀ r, 0 < δ r) (x : ι → ℂ) : 0 ≤ N2 δ x :=
  sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (hδ r).le

omit [DecidableEq ι] in
lemma eq_zero_of_N2_eq_zero {δ : ι → ℝ} (hδ : ∀ r, 0 < δ r) {x : ι → ℂ} (h : N2 δ x = 0) :
    x = 0 := by
  unfold N2 at h
  have := (sum_eq_zero_iff_of_nonneg (fun r _ => div_nonneg (sq_nonneg _) (hδ r).le)).mp h
  funext r
  have hr := this r (mem_univ r)
  rw [div_eq_zero_iff] at hr
  rcases hr with hr | hr
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hr)
  · exact absurd hr (hδ r).ne'

lemma B_zero_left (freq : ι → ℝ) (z : ι → ℂ) : B freq 0 z = 0 := by simp [B]
lemma B_zero_right (freq : ι → ℝ) (x : ι → ℂ) : B freq x 0 = 0 := by simp [B]

lemma B_scale (freq : ι → ℝ) (x z : ι → ℂ) {t : ℝ} (ht : t ≠ 0) :
    B freq ((t : ℂ) • x) ((t⁻¹ : ℝ) • z) = B freq x z := by
  unfold B
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht)]
  linear_combination (x r * conj (z s) * coef freq r s) * this

omit [DecidableEq ι] in
lemma N2_scale (δ : ι → ℝ) (x : ι → ℂ) (t : ℝ) :
    N2 δ ((t : ℂ) • x) = t ^ 2 * N2 δ x := by
  unfold N2
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

omit [DecidableEq ι] in
lemma N2_real_smul (δ : ι → ℝ) (x : ι → ℂ) (t : ℝ) :
    N2 δ (t • x) = t ^ 2 * N2 δ x := by
  have : (t • x) = ((t : ℂ) • x) := by funext r; simp [Complex.real_smul]
  rw [this, N2_scale]

lemma norm_B_le_add {C : ℝ} (_hC : 0 ≤ C) {freq δ : ι → ℝ}
    (hdiag : ∀ y : ι → ℂ, ‖B freq y y‖ ≤ C * N2 δ y) (x z : ι → ℂ) :
    ‖B freq x z‖ ≤ C * (N2 δ x + N2 δ z) := by
  rw [B_polar]
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  calc ‖(1 / 4 : ℂ) * (B freq (x + z) (x + z) - B freq (x - z) (x - z)
        + I * B freq (x + I • z) (x + I • z) - I * B freq (x - I • z) (x - I • z))‖
      ≤ (1 / 4) * (‖B freq (x + z) (x + z)‖ + ‖B freq (x - z) (x - z)‖
        + ‖B freq (x + I • z) (x + I • z)‖ + ‖B freq (x - I • z) (x - I • z)‖) := by
        rw [norm_mul, h4]
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_mul, Complex.norm_I, one_mul]
        · rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (1 / 4) * (C * N2 δ (x + z) + C * N2 δ (x - z) + C * N2 δ (x + I • z)
        + C * N2 δ (x - I • z)) := by gcongr <;> exact hdiag _
    _ = C * (N2 δ x + N2 δ z) := by
        have := N2_polar δ x z
        linear_combination (C / 4) * this

lemma norm_B_le_sqrt {C : ℝ} (hC : 0 ≤ C) {freq δ : ι → ℝ} (hδ : ∀ r, 0 < δ r)
    (hdiag : ∀ y : ι → ℂ, ‖B freq y y‖ ≤ C * N2 δ y) (x z : ι → ℂ) :
    ‖B freq x z‖ ≤ 2 * C * Real.sqrt (N2 δ x) * Real.sqrt (N2 δ z) := by
  set u := Real.sqrt (N2 δ x) with hu
  set v := Real.sqrt (N2 δ z) with hv
  have hNx := N2_nonneg hδ x
  have hNz := N2_nonneg hδ z
  by_cases hx0 : N2 δ x = 0
  · rw [eq_zero_of_N2_eq_zero hδ hx0, B_zero_left, norm_zero]; positivity
  by_cases hz0 : N2 δ z = 0
  · rw [eq_zero_of_N2_eq_zero hδ hz0, B_zero_right, norm_zero]; positivity
  have hu0 : 0 < u := Real.sqrt_pos.mpr (lt_of_le_of_ne hNx (Ne.symm hx0))
  have hv0 : 0 < v := Real.sqrt_pos.mpr (lt_of_le_of_ne hNz (Ne.symm hz0))
  have hu2 : u ^ 2 = N2 δ x := Real.sq_sqrt hNx
  have hv2 : v ^ 2 = N2 δ z := Real.sq_sqrt hNz

  set t := Real.sqrt (v / u) with htdef
  have ht2 : t ^ 2 = v / u := Real.sq_sqrt (by positivity)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hscale := B_scale freq x z ht0.ne'
  rw [← hscale]
  refine (norm_B_le_add hC hdiag _ _).trans ?_
  rw [N2_scale, N2_real_smul, inv_pow, ht2, ← hu2, ← hv2]
  have : v / u * u ^ 2 + (v / u)⁻¹ * v ^ 2 = 2 * (u * v) := by
    field_simp
    ring
  rw [this]
  exact le_of_eq (by ring)

end MV

theorem MVHilbert_of_diag {C : ℝ} (hC : 0 ≤ C) (h : MVDiag C) : MVHilbert (2 * C) := by
  intro ι _ _ freq δ x z hinj hδ hsep
  rw [MV.sum_eq_B]
  have hdiag : ∀ y : ι → ℂ, ‖MV.B freq y y‖ ≤ C * MV.N2 δ y := by
    intro y
    have := h ι freq δ y hinj hδ hsep
    rw [MV.sum_eq_B] at this
    exact this
  exact MV.norm_B_le_sqrt hC hδ hdiag x z

theorem exists_MVHilbert_of_diag (h : ∃ C : ℝ, 0 < C ∧ MVDiag C) :
    ∃ C : ℝ, 0 < C ∧ MVHilbert C := by
  obtain ⟨C, hC, hd⟩ := h
  exact ⟨2 * C, by positivity, MVHilbert_of_diag hC.le hd⟩

end Zeta23

end
end

section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Adm (freq δ : ι → ℝ) : Prop where
  inj : Function.Injective freq
  pos : ∀ r, 0 < δ r
  le : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|

namespace Adm

variable {freq δ : ι → ℝ} (h : Adm freq δ)

def itv (t : ι) : Set ℝ := Set.Ioo (freq t - δ t / 2) (freq t + δ t / 2)

omit [Fintype ι] [DecidableEq ι] in

lemma centers_far (h : Adm freq δ) {t t' : ι} (htt : t ≠ t') :
    (δ t + δ t') / 2 ≤ |freq t - freq t'| := by
  have h1 := h.le t t' htt
  have h2 := h.le t' t htt.symm
  rw [abs_sub_comm] at h2
  rcases le_total (δ t) (δ t') with hd | hd <;> linarith

lemma itv_disjoint (h : Adm freq δ) :
    Set.univ.PairwiseDisjoint (fun t : ι => Adm.itv (freq := freq) (δ := δ) t) := by
  intro t _ t' _ htt
  have hfar := h.centers_far htt
  rw [Function.onFun, Set.disjoint_left]
  intro u hu hu'
  simp only [Adm.itv, Set.mem_Ioo] at hu hu'
  rcases abs_cases (freq t - freq t') with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] at hfar <;>
    linarith [hu.1, hu.2, hu'.1, hu'.2]

omit [Fintype ι] [DecidableEq ι] in

lemma abs_le_of_mem_itv (h : Adm freq δ) {s t : ι} (hts : t ≠ s) {u : ℝ}
    (hu : u ∈ Adm.itv (freq := freq) (δ := δ) t) :
    |freq s - u| ≤ 3 / 2 * |freq s - freq t| ∧ δ s / 2 ≤ |u - freq s| := by
  simp only [Adm.itv, Set.mem_Ioo] at hu
  have hut : |u - freq t| ≤ δ t / 2 := by rw [abs_le]; constructor <;> linarith
  have hst : δ t ≤ |freq s - freq t| := by rw [abs_sub_comm]; exact h.le t s hts
  have hss : δ s ≤ |freq s - freq t| := h.le s t (Ne.symm hts)
  constructor
  · calc |freq s - u| = |(freq s - freq t) + (freq t - u)| := by ring_nf
      _ ≤ |freq s - freq t| + |freq t - u| := abs_add_le _ _
      _ = |freq s - freq t| + |u - freq t| := by rw [abs_sub_comm (freq t) u]
      _ ≤ |freq s - freq t| + δ t / 2 := by linarith
      _ ≤ 3 / 2 * |freq s - freq t| := by linarith
  · have key : |freq s - freq t| ≤ |freq s - u| + |u - freq t| := by
      calc |freq s - freq t| = |(freq s - u) + (u - freq t)| := by ring_nf
        _ ≤ |freq s - u| + |u - freq t| := abs_add_le _ _
    rw [abs_sub_comm u (freq s)]
    linarith

lemma integral_inv_sq_Icc {a b c : ℝ} (hab : a ≤ b) (hc : c < a ∨ b < c) :
    ∫ u in Set.Icc a b, ((u - c) ^ 2)⁻¹ = (a - c)⁻¹ - (b - c)⁻¹ := by
  have h0 : (0:ℝ) ∉ Set.uIcc (a - c) (b - c) := by
    rw [Set.mem_uIcc]
    rcases hc with hc | hc
    · push Not; constructor <;> intro <;> nlinarith
    · push Not; constructor <;> intro <;> nlinarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have e1 : ∀ u : ℝ, ((u - c) ^ 2)⁻¹ = (u - c) ^ (-2 : ℤ) := by
    intro u; rw [zpow_neg]; norm_cast
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (-2:ℤ)) c,
    integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num [zpow_neg]
  ring

lemma integral_inv_four_Icc {a b c : ℝ} (hab : a ≤ b) (hc : c < a ∨ b < c) :
    ∫ u in Set.Icc a b, ((u - c) ^ 4)⁻¹ = ((a - c) ^ (3:ℕ))⁻¹ / 3 - ((b - c) ^ (3:ℕ))⁻¹ / 3 := by
  have h0 : (0:ℝ) ∉ Set.uIcc (a - c) (b - c) := by
    rw [Set.mem_uIcc]
    rcases hc with hc | hc
    · push Not; constructor <;> intro <;> nlinarith
    · push Not; constructor <;> intro <;> nlinarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have e1 : ∀ u : ℝ, ((u - c) ^ 4)⁻¹ = (u - c) ^ (-4 : ℤ) := by
    intro u; rw [zpow_neg]; norm_cast
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (-4:ℤ)) c,
    integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num [zpow_neg]
  norm_cast
  push_cast
  set A := ((b - c) ^ (3:ℕ))⁻¹
  set B := ((a - c) ^ (3:ℕ))⁻¹
  linarith

section MainSpacing
variable (h : Adm freq δ) (s : ι)

private def window (freq δ : ι → ℝ) (s : ι) (R : ℝ) : Set ℝ :=
  Set.Icc (freq s - R) (freq s - δ s / 2) ∪ Set.Icc (freq s + δ s / 2) (freq s + R)

private lemma mem_window (h : Adm freq δ) {s t : ι} (hts : t ≠ s) {R : ℝ}
    (hR : 3 / 2 * |freq s - freq t| ≤ R) {u : ℝ}
    (hu : u ∈ Adm.itv (freq := freq) (δ := δ) t) : u ∈ window freq δ s R := by
  have hb := h.abs_le_of_mem_itv hts hu
  have h1 : |u - freq s| ≤ R := by
    rw [abs_sub_comm]; exact hb.1.trans hR
  rcases le_total u (freq s) with hle | hle
  · left
    rw [abs_of_nonpos (by linarith : u - freq s ≤ 0)] at h1
    rw [abs_of_nonpos (by linarith : u - freq s ≤ 0)] at hb
    exact ⟨by linarith, by linarith [hb.2]⟩
  · right
    rw [abs_of_nonneg (by linarith : 0 ≤ u - freq s)] at h1
    rw [abs_of_nonneg (by linarith : 0 ≤ u - freq s)] at hb
    exact ⟨by linarith [hb.2], by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma window_integrable {s : ι} {R : ℝ} (hδs : 0 < δ s) {k : ℕ} (_hk : k ≠ 0) :
    MeasureTheory.IntegrableOn (fun u => ((u - freq s) ^ k)⁻¹) (window freq δ s R) := by
  have hcompact : IsCompact (window freq δ s R) := (isCompact_Icc).union isCompact_Icc
  refine ContinuousOn.integrableOn_compact hcompact ?_
  have hne : ∀ u ∈ window freq δ s R, (u - freq s) ^ k ≠ 0 := by
    intro u hu
    apply pow_ne_zero
    rcases hu with hu | hu
    · simp only [Set.mem_Icc] at hu; intro hh; nlinarith [hu.2]
    · simp only [Set.mem_Icc] at hu; intro hh; nlinarith [hu.1]
  exact ((continuous_sub_right (freq s)).pow k).continuousOn.inv₀ hne

theorem spacing_sq (h : Adm freq δ) (s : ι) :
    ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 2 ≤ 9 / δ s := by
  classical
  have hδs := h.pos s
  rcases Finset.eq_empty_or_nonempty (Finset.univ.erase s) with he | hne
  · rw [he, Finset.sum_empty]; positivity
  obtain ⟨t₀, ht₀⟩ := hne
  set g : ℝ → ℝ := fun u => ((u - freq s) ^ 2)⁻¹ with hg
  set M : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (fun t => |freq s - freq t|) with hM
  set R : ℝ := 3 / 2 * M + 1 with hR
  have hMle : ∀ t : ι, |freq s - freq t| ≤ M := fun t =>
    Finset.le_sup' (fun r => |freq s - freq r|) (Finset.mem_univ t)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hMle s)
  have hδM : δ s ≤ M := (h.le s t₀ (Finset.ne_of_mem_erase ht₀).symm).trans (hMle t₀)
  have hRδ : δ s / 2 ≤ R := by linarith

  have hintW : MeasureTheory.IntegrableOn g (window freq δ s R) :=
    window_integrable (freq := freq) (δ := δ) hδs two_ne_zero

  have hsub : ∀ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t ⊆ window freq δ s R := by
    intro t ht u hu
    exact mem_window h (Finset.ne_of_mem_erase ht) (by linarith [hMle t]) hu

  have hper : ∀ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 2
      ≤ 9 / 4 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
    intro t ht
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have hfst : (freq s - freq t) ≠ 0 := sub_ne_zero.2 fun hh => hts (h.inj hh.symm)
    have hpos2 : 0 < (freq s - freq t) ^ 2 := pow_two_pos_of_ne_zero hfst
    have hδt := h.pos t
    have hlow : ∀ u ∈ Adm.itv (freq := freq) (δ := δ) t,
        (9 / 4 * (freq s - freq t) ^ 2)⁻¹ ≤ g u := by
      intro u hu
      have hb := h.abs_le_of_mem_itv hts hu
      have hu0 : 0 < |u - freq s| := lt_of_lt_of_le (by linarith) hb.2
      have hsq : (u - freq s) ^ 2 ≤ 9 / 4 * (freq s - freq t) ^ 2 := by
        have h1 : |u - freq s| ≤ 3 / 2 * |freq s - freq t| := by
          rw [abs_sub_comm]; exact hb.1
        calc (u - freq s) ^ 2 = |u - freq s| ^ 2 := (sq_abs _).symm
          _ ≤ (3 / 2 * |freq s - freq t|) ^ 2 := by gcongr
          _ = 9 / 4 * |freq s - freq t| ^ 2 := by ring
          _ = 9 / 4 * (freq s - freq t) ^ 2 := by rw [sq_abs]
      have hupos : 0 < (u - freq s) ^ 2 := pow_two_pos_of_ne_zero (abs_pos.1 hu0)
      show _ ≤ ((u - freq s) ^ 2)⁻¹
      exact (inv_le_inv₀ (by positivity) hupos).2 hsq
    have hintT : MeasureTheory.IntegrableOn g (Adm.itv (freq := freq) (δ := δ) t) :=
      hintW.mono_set (hsub t ht)
    have h1 : ∫ _u in Adm.itv (freq := freq) (δ := δ) t, (9 / 4 * (freq s - freq t) ^ 2)⁻¹
        ≤ ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
      apply MeasureTheory.setIntegral_mono_on
      · exact MeasureTheory.integrableOn_const (by simp [Adm.itv])
      · exact hintT
      · exact measurableSet_Ioo
      · exact hlow
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at h1
    have hvol : (volume (Adm.itv (freq := freq) (δ := δ) t)).toReal = δ t := by
      rw [Adm.itv, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [MeasureTheory.measureReal_def, hvol] at h1
    calc δ t / (freq s - freq t) ^ 2
        = 9 / 4 * (δ t * (9 / 4 * (freq s - freq t) ^ 2)⁻¹) := by
          field_simp
      _ ≤ 9 / 4 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
          gcongr

  have hdisj : (↑(Finset.univ.erase s) : Set ι).PairwiseDisjoint
      (fun t => Adm.itv (freq := freq) (δ := δ) t) :=
    (h.itv_disjoint).subset (Set.subset_univ _)
  have hsum : ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u
      = ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
    rw [MeasureTheory.integral_biUnion_finset]
    · exact fun t _ => measurableSet_Ioo
    · exact hdisj
    · exact fun t ht => hintW.mono_set (hsub t ht)
  have hUsub : (⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t)
      ⊆ window freq δ s R := by
    simp only [Set.iUnion_subset_iff]
    exact fun t ht => hsub t ht
  have hUmono : ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u
      ≤ ∫ u in window freq δ s R, g u := by
    apply MeasureTheory.setIntegral_mono_set hintW
    · exact Filter.Eventually.of_forall fun u => by positivity
    · exact Filter.Eventually.of_forall hUsub

  have hwindow : ∫ u in window freq δ s R, g u ≤ 4 / δ s := by
    have hd : Disjoint (Set.Icc (freq s - R) (freq s - δ s / 2))
        (Set.Icc (freq s + δ s / 2) (freq s + R)) := by
      rw [Set.disjoint_left]
      intro u hu hu'
      simp only [Set.mem_Icc] at hu hu'
      linarith [hu.2, hu'.1]
    have hil : MeasureTheory.IntegrableOn g (Set.Icc (freq s - R) (freq s - δ s / 2)) :=
      hintW.mono_set Set.subset_union_left
    have hir : MeasureTheory.IntegrableOn g (Set.Icc (freq s + δ s / 2) (freq s + R)) :=
      hintW.mono_set Set.subset_union_right
    rw [window, MeasureTheory.setIntegral_union hd measurableSet_Icc hil hir]
    have hleft : ∫ u in Set.Icc (freq s - R) (freq s - δ s / 2), g u
        = (- R)⁻¹ + (δ s / 2)⁻¹ := by
      rw [hg]
      rw [integral_inv_sq_Icc (by linarith) (Or.inr (by linarith))]
      have e1 : freq s - R - freq s = -R := by ring
      have e2 : freq s - δ s / 2 - freq s = -(δ s / 2) := by ring
      rw [e1, e2]
      rw [inv_neg]
      ring
    have hright : ∫ u in Set.Icc (freq s + δ s / 2) (freq s + R), g u
        = (δ s / 2)⁻¹ - R⁻¹ := by
      rw [hg]
      rw [integral_inv_sq_Icc (by linarith) (Or.inl (by linarith))]
      have e1 : freq s + δ s / 2 - freq s = δ s / 2 := by ring
      have e2 : freq s + R - freq s = R := by ring
      rw [e1, e2]
    rw [hleft, hright]
    have hR0 : 0 < R := by linarith
    have : (δ s / 2)⁻¹ = 2 / δ s := by field_simp
    rw [this, inv_neg]
    have hRi : 0 < R⁻¹ := by positivity
    have h4 : 4 / δ s = 2 / δ s + 2 / δ s := by ring
    linarith

  calc ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 2
      ≤ ∑ t ∈ Finset.univ.erase s, 9 / 4 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u :=
        Finset.sum_le_sum hper
    _ = 9 / 4 * ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [Finset.mul_sum]
    _ = 9 / 4 * ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [hsum]
    _ ≤ 9 / 4 * (4 / δ s) := by
        have := hUmono.trans hwindow
        gcongr
    _ = 9 / δ s := by field_simp

end MainSpacing

theorem spacing_four (h : Adm freq δ) (s : ι) :
    ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 4 ≤ 27 / δ s ^ 3 := by
  classical
  have hδs := h.pos s
  rcases Finset.eq_empty_or_nonempty (Finset.univ.erase s) with he | hne
  · rw [he, Finset.sum_empty]; positivity
  obtain ⟨t₀, ht₀⟩ := hne
  set g : ℝ → ℝ := fun u => ((u - freq s) ^ 4)⁻¹ with hg
  set M : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (fun t => |freq s - freq t|) with hM
  set R : ℝ := 3 / 2 * M + 1 with hR
  have hMle : ∀ t : ι, |freq s - freq t| ≤ M := fun t =>
    Finset.le_sup' (fun r => |freq s - freq r|) (Finset.mem_univ t)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hMle s)
  have hδM : δ s ≤ M := (h.le s t₀ (Finset.ne_of_mem_erase ht₀).symm).trans (hMle t₀)
  have hRδ : δ s / 2 ≤ R := by linarith
  have hintW : MeasureTheory.IntegrableOn g (window freq δ s R) :=
    window_integrable (freq := freq) (δ := δ) hδs four_ne_zero
  have hsub : ∀ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t ⊆ window freq δ s R := by
    intro t ht u hu
    exact mem_window h (Finset.ne_of_mem_erase ht) (by linarith [hMle t]) hu
  have hper : ∀ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 4
      ≤ 81 / 16 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
    intro t ht
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have hfst : (freq s - freq t) ≠ 0 := sub_ne_zero.2 fun hh => hts (h.inj hh.symm)
    have hpos4 : 0 < (freq s - freq t) ^ 4 := by positivity
    have hδt := h.pos t
    have hlow : ∀ u ∈ Adm.itv (freq := freq) (δ := δ) t,
        (81 / 16 * (freq s - freq t) ^ 4)⁻¹ ≤ g u := by
      intro u hu
      have hb := h.abs_le_of_mem_itv hts hu
      have hu0 : 0 < |u - freq s| := lt_of_lt_of_le (by linarith) hb.2
      have hsq : (u - freq s) ^ 4 ≤ 81 / 16 * (freq s - freq t) ^ 4 := by
        have h1 : |u - freq s| ≤ 3 / 2 * |freq s - freq t| := by
          rw [abs_sub_comm]; exact hb.1
        calc (u - freq s) ^ 4 = |u - freq s| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
          _ ≤ (3 / 2 * |freq s - freq t|) ^ 4 := by gcongr
          _ = 81 / 16 * |freq s - freq t| ^ 4 := by ring
          _ = 81 / 16 * (freq s - freq t) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      have hupos : 0 < (u - freq s) ^ 4 := by
        have := abs_pos.1 hu0; positivity
      show _ ≤ ((u - freq s) ^ 4)⁻¹
      exact (inv_le_inv₀ (by positivity) hupos).2 hsq
    have hintT : MeasureTheory.IntegrableOn g (Adm.itv (freq := freq) (δ := δ) t) :=
      hintW.mono_set (hsub t ht)
    have h1 : ∫ _u in Adm.itv (freq := freq) (δ := δ) t, (81 / 16 * (freq s - freq t) ^ 4)⁻¹
        ≤ ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
      apply MeasureTheory.setIntegral_mono_on
      · exact MeasureTheory.integrableOn_const (by simp [Adm.itv])
      · exact hintT
      · exact measurableSet_Ioo
      · exact hlow
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at h1
    have hvol : (volume (Adm.itv (freq := freq) (δ := δ) t)).toReal = δ t := by
      rw [Adm.itv, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [MeasureTheory.measureReal_def, hvol] at h1
    calc δ t / (freq s - freq t) ^ 4
        = 81 / 16 * (δ t * (81 / 16 * (freq s - freq t) ^ 4)⁻¹) := by
          field_simp
      _ ≤ 81 / 16 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
          gcongr
  have hdisj : (↑(Finset.univ.erase s) : Set ι).PairwiseDisjoint
      (fun t => Adm.itv (freq := freq) (δ := δ) t) :=
    (h.itv_disjoint).subset (Set.subset_univ _)
  have hsum : ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u
      = ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
    rw [MeasureTheory.integral_biUnion_finset]
    · exact fun t _ => measurableSet_Ioo
    · exact hdisj
    · exact fun t ht => hintW.mono_set (hsub t ht)
  have hUsub : (⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t)
      ⊆ window freq δ s R := by
    simp only [Set.iUnion_subset_iff]
    exact fun t ht => hsub t ht
  have hUmono : ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u
      ≤ ∫ u in window freq δ s R, g u := by
    apply MeasureTheory.setIntegral_mono_set hintW
    · exact Filter.Eventually.of_forall fun u => by positivity
    · exact Filter.Eventually.of_forall hUsub
  have hwindow : ∫ u in window freq δ s R, g u ≤ 16 / (3 * δ s ^ 3) := by
    have hd : Disjoint (Set.Icc (freq s - R) (freq s - δ s / 2))
        (Set.Icc (freq s + δ s / 2) (freq s + R)) := by
      rw [Set.disjoint_left]
      intro u hu hu'
      simp only [Set.mem_Icc] at hu hu'
      linarith [hu.2, hu'.1]
    have hil : MeasureTheory.IntegrableOn g (Set.Icc (freq s - R) (freq s - δ s / 2)) :=
      hintW.mono_set Set.subset_union_left
    have hir : MeasureTheory.IntegrableOn g (Set.Icc (freq s + δ s / 2) (freq s + R)) :=
      hintW.mono_set Set.subset_union_right
    rw [window, MeasureTheory.setIntegral_union hd measurableSet_Icc hil hir]
    have hleft : ∫ u in Set.Icc (freq s - R) (freq s - δ s / 2), g u
        = -((R ^ (3:ℕ))⁻¹ / 3) + ((δ s / 2) ^ (3:ℕ))⁻¹ / 3 := by
      rw [hg, integral_inv_four_Icc (by linarith) (Or.inr (by linarith))]
      have e1 : freq s - R - freq s = -R := by ring
      have e2 : freq s - δ s / 2 - freq s = -(δ s / 2) := by ring
      rw [e1, e2]
      have e3 : (-R) ^ (3:ℕ) = -(R ^ (3:ℕ)) := by ring
      have e4 : (-(δ s / 2)) ^ (3:ℕ) = -((δ s / 2) ^ (3:ℕ)) := by ring
      rw [e3, e4, inv_neg, inv_neg]
      ring
    have hright : ∫ u in Set.Icc (freq s + δ s / 2) (freq s + R), g u
        = ((δ s / 2) ^ (3:ℕ))⁻¹ / 3 - (R ^ (3:ℕ))⁻¹ / 3 := by
      rw [hg, integral_inv_four_Icc (by linarith) (Or.inl (by linarith))]
      have e1 : freq s + δ s / 2 - freq s = δ s / 2 := by ring
      have e2 : freq s + R - freq s = R := by ring
      rw [e1, e2]
    rw [hleft, hright]
    have hR0 : 0 < R := by linarith
    have hRi : 0 < (R ^ (3:ℕ))⁻¹ := by positivity
    have hhalf : ((δ s / 2) ^ (3:ℕ))⁻¹ = 8 / δ s ^ 3 := by
      rw [div_pow]
      norm_num
    have h16 : 16 / (3 * δ s ^ 3) = 8 / δ s ^ 3 / 3 + 8 / δ s ^ 3 / 3 := by ring
    rw [hhalf]
    linarith
  calc ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 4
      ≤ ∑ t ∈ Finset.univ.erase s, 81 / 16 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u :=
        Finset.sum_le_sum hper
    _ = 81 / 16 * ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [Finset.mul_sum]
    _ = 81 / 16 * ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [hsum]
    _ ≤ 81 / 16 * (16 / (3 * δ s ^ 3)) := by
        have := hUmono.trans hwindow
        gcongr
    _ = 27 / δ s ^ 3 := by field_simp; ring

theorem two_point (h : Adm freq δ) {l m : ι} (hlm : l ≠ m) :
    ∑ k ∈ (Finset.univ.erase l).erase m,
        δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
      ≤ 36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2) := by
  classical
  have hδl := h.pos l
  have hδm := h.pos m
  have hflm : (freq l - freq m) ≠ 0 := sub_ne_zero.2 fun hh => hlm (h.inj hh)
  have hC : 0 < (freq l - freq m) ^ 2 := pow_two_pos_of_ne_zero hflm
  have esq : ∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2 := fun x y => by ring
  have hsplit : ∀ k ∈ (Finset.univ.erase l).erase m,
      δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
        ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)
          + δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
    intro k hk
    have hkm : k ≠ m := Finset.ne_of_mem_erase hk
    have hkl : k ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkl' : (freq k - freq l) ≠ 0 := sub_ne_zero.2 fun hh => hkl (h.inj hh)
    have hkm' : (freq k - freq m) ≠ 0 := sub_ne_zero.2 fun hh => hkm (h.inj hh)
    have hA : 0 < (freq k - freq l) ^ 2 := pow_two_pos_of_ne_zero hkl'
    have hB : 0 < (freq k - freq m) ^ 2 := pow_two_pos_of_ne_zero hkm'
    have hδk := h.pos k
    have htri : |freq l - freq m| ≤ |freq k - freq l| + |freq k - freq m| := by
      calc |freq l - freq m| = |(freq l - freq k) + (freq k - freq m)| := by ring_nf
        _ ≤ |freq l - freq k| + |freq k - freq m| := abs_add_le _ _
        _ = |freq k - freq l| + |freq k - freq m| := by rw [abs_sub_comm (freq l) (freq k)]
    have habs : 0 ≤ |freq l - freq m| := abs_nonneg _
    rcases le_total (|freq l - freq m| / 2) (|freq k - freq m|) with hP | hP
    ·
      have hBC : (freq l - freq m) ^ 2 / 4 ≤ (freq k - freq m) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hP 2
        rw [div_pow, sq_abs, sq_abs] at this
        linarith
      have key : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
          ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
        have h1 : (1:ℝ) / (freq k - freq m) ^ 2 ≤ 4 / (freq l - freq m) ^ 2 := by
          rw [div_le_div_iff₀ hB hC]
          linarith
        have e : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
            = (δ k / (freq l - freq k) ^ 2) * (1 / (freq k - freq m) ^ 2) := by
          rw [esq (freq k) (freq l), div_mul_eq_div_div, div_eq_mul_one_div]
        rw [e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hnn2 : 0 ≤ δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by positivity
      linarith
    ·
      have hAC : (freq l - freq m) ^ 2 / 4 ≤ (freq k - freq l) ^ 2 := by
        have h2 : |freq l - freq m| / 2 ≤ |freq k - freq l| := by linarith
        have := pow_le_pow_left₀ (by positivity) h2 2
        rw [div_pow, sq_abs, sq_abs] at this
        linarith
      have key : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
          ≤ δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
        have h1 : (1:ℝ) / (freq k - freq l) ^ 2 ≤ 4 / (freq l - freq m) ^ 2 := by
          rw [div_le_div_iff₀ hA hC]
          linarith
        have e : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
            = (δ k / (freq m - freq k) ^ 2) * (1 / (freq k - freq l) ^ 2) := by
          rw [mul_comm ((freq k - freq l) ^ 2) ((freq k - freq m) ^ 2),
            esq (freq k) (freq m), div_mul_eq_div_div, div_eq_mul_one_div]
        rw [e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hnn2 : 0 ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by positivity
      linarith
  calc ∑ k ∈ (Finset.univ.erase l).erase m,
        δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
      ≤ ∑ k ∈ (Finset.univ.erase l).erase m,
          (δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)
            + δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)) :=
        Finset.sum_le_sum hsplit
    _ = (∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq l - freq k) ^ 2)
          * (4 / (freq l - freq m) ^ 2)
        + (∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq m - freq k) ^ 2)
          * (4 / (freq l - freq m) ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    _ ≤ (9 / δ l) * (4 / (freq l - freq m) ^ 2) + (9 / δ m) * (4 / (freq l - freq m) ^ 2) := by
        have hsl : ∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq l - freq k) ^ 2
            ≤ 9 / δ l := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_of_mem_erase hk) ?_) (h.spacing_sq l)
          exact fun k _ _ => div_nonneg (h.pos k).le (sq_nonneg _)
        have hsm : ∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq m - freq k) ^ 2
            ≤ 9 / δ m := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hk, Finset.mem_univ k⟩) ?_)
            (h.spacing_sq m)
          exact fun k _ _ => div_nonneg (h.pos k).le (sq_nonneg _)
        gcongr
    _ = 36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2) := by
        field_simp
        ring

end Adm
end MV
end Zeta23

end
end

section
noncomputable section

open Finset Complex Matrix Unitary
open scoped BigOperators ComplexConjugate

namespace Zeta23
namespace MV

def EigenBound (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ), Adm freq δ →
    ∀ (u : ι → ℂ), ∑ n, ‖u n‖ ^ 2 = 1 → ∀ (μ : ℝ),
      (∀ m, ∑ n ∈ Finset.univ.erase m,
        ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * u n
          = (μ : ℂ) * Complex.I * u m) → |μ| ≤ C

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def kfun (freq δ : ι → ℝ) (r s : ι) : ℝ :=
  if r = s then 0 else Real.sqrt (δ r) * Real.sqrt (δ s) / (freq r - freq s)

omit [Fintype ι] in
lemma kfun_antisymm (freq δ : ι → ℝ) (r s : ι) : kfun freq δ s r = -kfun freq δ r s := by
  unfold kfun
  by_cases h : r = s
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, ← neg_div_neg_eq, neg_sub]; ring

def Mmat (freq δ : ι → ℝ) : Matrix ι ι ℂ := fun r s => (kfun freq δ r s : ℂ) * Complex.I

omit [Fintype ι] in
lemma Mmat_isHermitian (freq δ : ι → ℝ) : (Mmat freq δ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun r s => ?_
  simp only [Mmat, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    kfun_antisymm freq δ r s]
  push_cast
  ring

omit [DecidableEq ι] in

lemma star_dotProduct_self (v : ι → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

lemma star_dotProduct_mulVec_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    star x ⬝ᵥ (A *ᵥ x)
      = ((∑ i, hA.eigenvalues i *
          ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  set U : Matrix ι ι ℂ := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def
  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  conv_lhs => rw [← RHLinalg.specMap_id hA]
  unfold RHLinalg.specMap
  rw [conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec (star x) U, hsc, ← hc_def]
  simp only [id, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul', mul_left_comm]
  rfl

lemma sum_norm_sq_unitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    ∑ i, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  set U : Matrix ι ι ℂ := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def
  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  have h : star c ⬝ᵥ c = star x ⬝ᵥ x := by
    have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    rw [← hsc, hc_def, ← dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [star_dotProduct_self, star_dotProduct_self] at h
  exact_mod_cast h

lemma abs_eigenvalue_le {C : ℝ} (hb : EigenBound C) {freq δ : ι → ℝ} (h : Adm freq δ) (j : ι) :
    |(Mmat_isHermitian freq δ).eigenvalues j| ≤ C := by
  set hM := Mmat_isHermitian freq δ
  set ν : ℝ := hM.eigenvalues j
  set v : ι → ℂ := ⇑(hM.eigenvectorBasis j) with hvdef
  have hv : Mmat freq δ *ᵥ v = ν • v := hM.mulVec_eigenvectorBasis j
  have hunit : ∑ n, ‖v n‖ ^ 2 = 1 := by
    have h1 : ‖hM.eigenvectorBasis j‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
    rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]

  have heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
      ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * v n
        = ((-ν : ℝ) : ℂ) * Complex.I * v m := by
    intro m
    have hm := congrFun hv m
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at hm

    have hsplit : ∑ s, Mmat freq δ m s * v s
        = ∑ s ∈ Finset.univ.erase m, (kfun freq δ m s : ℂ) * Complex.I * v s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp [Mmat, kfun]
    rw [hsplit] at hm
    have hk : ∀ s ∈ Finset.univ.erase m, (kfun freq δ m s : ℂ) * Complex.I * v s
        = Complex.I * (((Real.sqrt (δ m) * Real.sqrt (δ s) / (freq m - freq s) : ℝ) : ℂ) * v s) := by
      intro s hs
      have hsm : m ≠ s := fun e => (Finset.mem_erase.mp hs).1 e.symm
      simp only [kfun, if_neg hsm]; ring
    rw [Finset.sum_congr rfl hk, ← Finset.mul_sum] at hm

    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    calc ∑ n ∈ Finset.univ.erase m,
          ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * v n
        = -Complex.I * (Complex.I * ∑ n ∈ Finset.univ.erase m,
            ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * v n) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * ((ν : ℂ) * v m) := by rw [hm]
      _ = ((-ν : ℝ) : ℂ) * Complex.I * v m := by push_cast; ring
  have := hb ι freq δ h v hunit (-ν) heig
  simpa using this

lemma norm_form_le {C : ℝ} (hb : EigenBound C) {freq δ : ι → ℝ} (h : Adm freq δ) (y : ι → ℂ) :
    ‖star y ⬝ᵥ (Mmat freq δ *ᵥ y)‖ ≤ C * ∑ i, ‖y i‖ ^ 2 := by
  set hM := Mmat_isHermitian freq δ
  rw [star_dotProduct_mulVec_eq hM, Complex.norm_real, Real.norm_eq_abs, ← sum_norm_sq_unitary hM y,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (abs_eigenvalue_le hb h i) (sq_nonneg _)

theorem mvDiag_of_eigenBound {C : ℝ} (hb : EigenBound C) : MVDiag C := by
  intro ι _ _ freq δ x hinj hpos hadm
  have h : Adm freq δ := ⟨hinj, hpos, hadm⟩

  set y : ι → ℂ := fun r => x r / (Real.sqrt (δ r) : ℂ) with hydef
  have hsq : ∀ r, (Real.sqrt (δ r) : ℂ) ≠ 0 := fun r => by
    exact_mod_cast (Real.sqrt_pos.mpr (hpos r)).ne'
  have hxy : ∀ r, x r = (Real.sqrt (δ r) : ℂ) * y r := fun r => by
    simp only [hydef]; field_simp [hsq r]

  have hnorm : ∑ r, ‖y r‖ ^ 2 = ∑ r, ‖x r‖ ^ 2 / δ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hydef, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hpos r).le]

  have hterm : ∀ r s, (if r = s then (0 : ℂ) else x r * conj (x s) / ((freq r - freq s : ℝ) : ℂ))
      = y r * conj (y s) * (kfun freq δ r s : ℂ) := by
    intro r s
    by_cases hrs : r = s
    · simp [hrs, kfun]
    · rw [if_neg hrs]
      simp only [kfun, if_neg hrs, hxy r, hxy s, map_mul, Complex.conj_ofReal]
      have hf : ((freq r - freq s : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (fun e => hrs (hinj e))
      push_cast
      field_simp
  have hsum : (∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (x s) / ((freq r - freq s : ℝ) : ℂ))
      = conj (star y ⬝ᵥ (Mmat freq δ *ᵥ y)) * Complex.I := by
    simp only [hterm, dotProduct, Matrix.mulVec, Mmat, Pi.star_apply, Complex.star_def, map_sum,
      map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (y r * conj (y s) * (kfun freq δ r s : ℂ)) * this
  rw [hsum, norm_mul, Complex.norm_I, mul_one, Complex.norm_conj, ← hnorm]
  exact norm_form_le hb h y

theorem mvHilbert_of_eigenBound {C : ℝ} (hC : 0 < C) (hb : EigenBound C) :
    ∃ C' : ℝ, 0 < C' ∧ MVHilbert C' :=
  exists_MVHilbert_of_diag ⟨C, hC, mvDiag_of_eigenBound hb⟩

end MV
end Zeta23

end
end

section
noncomputable section

open Finset Complex
open scoped BigOperators ComplexConjugate

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq : ι → ℝ}

private lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_mul_conj_comm (a b : ℂ) : (a * conj b).re = (b * conj a).re := by
  simp [Complex.mul_re]; ring

theorem eigen_identity' (hinj : Function.Injective freq) (c : ι → ℝ) (hc : ∀ r, 0 < c r)
    (u : ι → ℂ) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((c m * c n / (freq m - freq n) : ℝ) : ℂ) * u n = (μ : ℂ) * Complex.I * u m)
    (m : ι) :
    μ ^ 2 * ‖u m‖ ^ 2 =
      (∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
      + 2 * ∑ n ∈ Finset.univ.erase m,
          c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2 := by
  classical
  set S : Finset ι := Finset.univ.erase m with hSdef
  have hmemS : ∀ {n : ι}, n ∈ S → n ≠ m := fun h => (Finset.mem_erase.mp h).1
  have hfr : ∀ {n p : ι}, n ≠ p → freq n - freq p ≠ 0 :=
    fun h => sub_ne_zero.mpr (fun e => h (hinj e))

  set a : ι → ℝ := fun n => c m * c n / (freq m - freq n) with hadef
  set R : ι → ι → ℝ := fun n p => (u n * conj (u p)).re with hRdef
  have hRsymm : ∀ n p, R n p = R p n := fun n p => re_mul_conj_comm _ _
  have hRdiag : ∀ n, R n n = ‖u n‖ ^ 2 := fun n => (norm_sq_eq_re_mul_conj _).symm

  have hA : μ ^ 2 * ‖u m‖ ^ 2 = ∑ n ∈ S, ∑ p ∈ S, a n * a p * R n p := by
    have h1 : μ ^ 2 * ‖u m‖ ^ 2 = ‖(μ : ℂ) * Complex.I * u m‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, mul_pow,
        Real.norm_eq_abs, sq_abs]
    rw [h1, ← heig m, norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have : ((a n : ℝ) : ℂ) * u n * (((a p : ℝ) : ℂ) * conj (u p))
        = ((a n * a p : ℝ) : ℂ) * (u n * conj (u p)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]

  have hB : ∑ n ∈ S, ∑ p ∈ S, a n * a p * R n p
      = (∑ n ∈ S, a n * a n * R n n) + ∑ n ∈ S, ∑ p ∈ S.erase n, a n * a p * R n p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.add_sum_erase S _ hn]
  have hdiag : ∑ n ∈ S, a n * a n * R n n
      = ∑ n ∈ S, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := hfr (hmemS hn).symm
    rw [hRdiag]; simp only [hadef]; field_simp

  set G : ι → ι → ℝ := fun n p =>
    c m ^ 2 * c n * c p * R n p / ((freq m - freq n) * (freq n - freq p)) with hGdef
  have hF : ∀ n ∈ S, ∀ p ∈ S.erase n, a n * a p * R n p = G n p + G p n := by
    intro n hn p hp
    have hpn : p ≠ n := (Finset.mem_erase.mp hp).1
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    have h1 := hfr (hmemS hn).symm
    have h2 := hfr (hmemS hpS).symm
    have h3 := hfr hpn.symm
    have h4 := hfr hpn
    simp only [hadef, hGdef]
    rw [hRsymm p n]
    field_simp
    ring
  have hOff : ∑ n ∈ S, ∑ p ∈ S.erase n, a n * a p * R n p
      = 2 * ∑ n ∈ S, ∑ p ∈ S.erase n, G n p := by
    have hswap : ∑ n ∈ S, ∑ p ∈ S.erase n, G p n = ∑ n ∈ S, ∑ p ∈ S.erase n, G n p := by
      refine Finset.sum_comm' ?_
      intro n p
      simp only [Finset.mem_erase]
      tauto
    calc ∑ n ∈ S, ∑ p ∈ S.erase n, a n * a p * R n p
        = ∑ n ∈ S, ∑ p ∈ S.erase n, (G n p + G p n) := by
          refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun p hp => hF n hn p hp
      _ = (∑ n ∈ S, ∑ p ∈ S.erase n, G n p) + ∑ n ∈ S, ∑ p ∈ S.erase n, G p n := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_add_distrib
      _ = 2 * ∑ n ∈ S, ∑ p ∈ S.erase n, G n p := by rw [hswap]; ring

  have hInner : ∀ n ∈ S, ∑ p ∈ S.erase n, G n p
      = c m ^ 3 * c n * R m n / (freq m - freq n) ^ 2 := by
    intro n hn
    have hnm : n ≠ m := hmemS hn
    have h1 : freq m - freq n ≠ 0 := hfr hnm.symm
    have h1' : freq n - freq m ≠ 0 := hfr hnm
    have hcn : (c n : ℂ) ≠ 0 := by exact_mod_cast (hc n).ne'

    set W : ℂ := ∑ p ∈ S.erase n, ((c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p) with hWdef

    have hi : ∑ p ∈ S.erase n, G n p = c m ^ 2 * c n / (freq m - freq n) * (u n * W).re := by
      rw [hWdef, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpn : p ≠ n := (Finset.mem_erase.mp hp).1
      have h3 : freq n - freq p ≠ 0 := hfr hpn.symm
      have : u n * (((c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p))
          = ((c p / (freq n - freq p) : ℝ) : ℂ) * (u n * conj (u p)) := by ring
      rw [this, Complex.re_ofReal_mul]
      simp only [hGdef, hRdef]
      field_simp

    have hii : (c n : ℂ) * ((((c m / (freq n - freq m)) : ℝ) : ℂ) * conj (u m) + W)
        = -((μ : ℂ) * Complex.I * conj (u n)) := by
      have hconj := congrArg conj (heig n)
      rw [map_sum] at hconj
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at hconj

      have hmS : m ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ _⟩
      have hsplit := Finset.add_sum_erase (Finset.univ.erase n)
        (fun p => ((c n * c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p)) hmS
      have hSS : (Finset.univ.erase n).erase m = S.erase n := by
        rw [hSdef, Finset.erase_right_comm]
      rw [hSS] at hsplit
      rw [← hsplit] at hconj

      have hfac : ∀ p, ((c n * c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p)
          = (c n : ℂ) * (((c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p)) := by
        intro p; push_cast; ring
      simp only [hfac, ← Finset.mul_sum] at hconj
      rw [hWdef]
      linear_combination hconj

    have hiii : (u n * W).re = -(c m / (freq n - freq m)) * R n m := by
      have hW : W = -((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ)
          - (((c m / (freq n - freq m)) : ℝ) : ℂ) * conj (u m) := by
        field_simp
        linear_combination hii
      have hkill : (u n * (-((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ))).re = 0 := by
        have hz : u n * conj (u n) = ((‖u n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have e : u n * (-((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ))
            = -((μ : ℂ) / (c n : ℂ)) * (u n * conj (u n)) * Complex.I := by
          field_simp
        have : u n * (-((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ))
            = ((-(μ / c n) * ‖u n‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
          rw [e, hz]; push_cast; ring
        rw [this, Complex.re_ofReal_mul]; simp
      rw [hW, mul_sub, Complex.sub_re, hkill, zero_sub]
      have : u n * ((((c m / (freq n - freq m)) : ℝ) : ℂ) * conj (u m))
          = (((c m / (freq n - freq m)) : ℝ) : ℂ) * (u n * conj (u m)) := by ring
      rw [this, Complex.re_ofReal_mul]
      simp only [hRdef]; ring
    rw [hi, hiii, hRsymm n m]
    field_simp
    ring

  rw [hA, hB, hdiag, hOff, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hInner n hn]

end MV
end Zeta23

end
end

section
noncomputable section
open Real Finset
open scoped BigOperators

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

def Uform (freq δ : ι → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ m, ∑ n ∈ Finset.univ.erase m,
    δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * t m * t n / (freq m - freq n) ^ 2

lemma sum_erase_comm {M : Type*} [AddCommMonoid M] (F : ι → ι → M) :
    ∑ m, ∑ n ∈ Finset.univ.erase m, F m n = ∑ n, ∑ m ∈ Finset.univ.erase n, F m n := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun n => Finset.univ.erase n)]
  intro n m
  simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma sum_erase_erase_comm {M : Type*} [AddCommMonoid M] (m : ι) (G : ι → ι → M) :
    ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m, G n l
      = ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m, G n l := by
  rw [Finset.sum_comm' (t' := Finset.univ.erase m)
    (s' := fun l => (Finset.univ.erase l).erase m)]
  intro n l
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, Ne.symm h3⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, Ne.symm h2⟩

theorem Uform_le (h : Adm freq δ) (t : ι → ℝ) (ht : ∀ r, 0 ≤ t r) :
    Uform freq δ t ≤ 73 * ∑ n, t n ^ 2 := by
  classical
  set V : ℝ := ∑ n, t n ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun n _ => sq_nonneg _
  set f : ι → ι → ℝ := fun m n => δ m * Real.sqrt (δ m) * t m / (freq m - freq n) ^ 2 with hf
  have hf0 : ∀ m n, 0 ≤ f m n := by
    intro m n
    have := (h.pos m).le
    have := ht m
    rw [hf]
    positivity
  set B : ι → ℝ := fun n => ∑ m ∈ Finset.univ.erase n, f m n with hB
  have hU0 : 0 ≤ Uform freq δ t := by
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro n _
    have h1 := (h.pos m).le
    have h2 := (h.pos n).le
    have h3 := ht m
    have h4 := ht n
    positivity
  have hUeq : Uform freq δ t = ∑ n, t n * (Real.sqrt (δ n) * B n) := by
    rw [Uform, sum_erase_comm (fun m n => δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * t m * t n
      / (freq m - freq n) ^ 2)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hB, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hf]
    ring
  set W : ℝ := ∑ n, δ n * B n ^ 2 with hW
  have hCS : Uform freq δ t ^ 2 ≤ V * W := by
    rw [hUeq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t (fun n => Real.sqrt (δ n) * B n)
    calc (∑ n, t n * (Real.sqrt (δ n) * B n)) ^ 2
        ≤ (∑ n, t n ^ 2) * ∑ n, (Real.sqrt (δ n) * B n) ^ 2 := hcs
      _ = V * W := by
          rw [hV, hW]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_pow, Real.sq_sqrt (h.pos n).le]

  have hWeq : W = (∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n))
      + ∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
          δ n * (f m n * f l n) := by
    rw [hW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hB, sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ (fun l => δ n * (f m n * f l n)) hm]

  have hS : (∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n)) ≤ 27 * V := by
    rw [← sum_erase_comm (fun m n => δ n * (f m n * f m n))]
    have hper : ∀ m ∈ (Finset.univ : Finset ι),
        ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n) ≤ 27 * t m ^ 2 := by
      intro m _
      have hδm := h.pos m
      have hss : Real.sqrt (δ m) * Real.sqrt (δ m) = δ m := Real.mul_self_sqrt hδm.le
      have e2 : ∀ n, δ n * (f m n * f m n)
          = (δ m ^ 3 * t m ^ 2) * (δ n / (freq m - freq n) ^ 4) := by
        intro n
        rw [hf]
        have e3 : ((freq m - freq n) ^ 2) * ((freq m - freq n) ^ 2)
            = (freq m - freq n) ^ 4 := by ring
        field_simp
        rw [Real.sq_sqrt hδm.le]
      calc ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n)
          = (δ m ^ 3 * t m ^ 2) * ∑ n ∈ Finset.univ.erase m, δ n / (freq m - freq n) ^ 4 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => e2 n
        _ ≤ (δ m ^ 3 * t m ^ 2) * (27 / δ m ^ 3) := by
            have hnn : 0 ≤ δ m ^ 3 * t m ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_left (h.spacing_four m) hnn
        _ = 27 * t m ^ 2 := by field_simp
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n)
        ≤ ∑ m, 27 * t m ^ 2 := Finset.sum_le_sum hper
      _ = 27 * V := by rw [hV, Finset.mul_sum]

  have hT : (∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
        δ n * (f m n * f l n)) ≤ 72 * Uform freq δ t := by
    rw [← sum_erase_comm (fun m n => ∑ l ∈ (Finset.univ.erase n).erase m, δ n * (f m n * f l n))]
    have hswap : ∀ m : ι, ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m,
        δ n * (f m n * f l n)
        = ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m,
            δ n * (f m n * f l n) :=
      fun m => sum_erase_erase_comm m (fun n l => δ n * (f m n * f l n))
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m,
          δ n * (f m n * f l n)
        = ∑ m, ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m,
            δ n * (f m n * f l n) := Finset.sum_congr rfl fun m _ => hswap m
      _ ≤ ∑ m, ∑ l ∈ Finset.univ.erase m,
            (δ m * Real.sqrt (δ m) * t m) * (δ l * Real.sqrt (δ l) * t l)
              * (36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2)) := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l hl => ?_
          have hlm : l ≠ m := Finset.ne_of_mem_erase hl
          have hc1 : 0 ≤ δ m * Real.sqrt (δ m) * t m := by
            have := (h.pos m).le; have := ht m; positivity
          have hc2 : 0 ≤ δ l * Real.sqrt (δ l) * t l := by
            have := (h.pos l).le; have := ht l; positivity
          have hexp : ∑ n ∈ (Finset.univ.erase l).erase m, δ n * (f m n * f l n)
              = (δ m * Real.sqrt (δ m) * t m) * (δ l * Real.sqrt (δ l) * t l)
                * ∑ n ∈ (Finset.univ.erase l).erase m,
                    δ n / ((freq n - freq l) ^ 2 * (freq n - freq m) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hnm : n ≠ m := Finset.ne_of_mem_erase hn
            have hnl : n ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hn)
            have h1 : freq n - freq m ≠ 0 := sub_ne_zero.2 fun hh => hnm (h.inj hh)
            have h2 : freq n - freq l ≠ 0 := sub_ne_zero.2 fun hh => hnl (h.inj hh)
            simp only [hf]
            rw [show (freq m - freq n) ^ 2 = (freq n - freq m) ^ 2 by ring,
              show (freq l - freq n) ^ 2 = (freq n - freq l) ^ 2 by ring]
            field_simp
          rw [hexp]
          exact mul_le_mul_of_nonneg_left (h.two_point hlm) (mul_nonneg hc1 hc2)
      _ = ∑ m, ∑ l ∈ Finset.univ.erase m, 36 *
            (δ m * Real.sqrt (δ m) * Real.sqrt (δ l) * t m * t l / (freq m - freq l) ^ 2
              + δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl => ?_
          have hlm : l ≠ m := Finset.ne_of_mem_erase hl
          have hδl := h.pos l
          have hδm := h.pos m
          have hsl : Real.sqrt (δ l) * Real.sqrt (δ l) = δ l := Real.mul_self_sqrt hδl.le
          have hsm : Real.sqrt (δ m) * Real.sqrt (δ m) = δ m := Real.mul_self_sqrt hδm.le
          have hX : freq l - freq m ≠ 0 := sub_ne_zero.2 fun hh => hlm (h.inj hh)
          have hfe : (freq m - freq l) ^ 2 = (freq l - freq m) ^ 2 := by ring
          rw [hfe]
          field_simp
          ring
      _ = 36 * ((∑ m, ∑ l ∈ Finset.univ.erase m,
              δ m * Real.sqrt (δ m) * Real.sqrt (δ l) * t m * t l / (freq m - freq l) ^ 2)
            + ∑ m, ∑ l ∈ Finset.univ.erase m,
              δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 72 * Uform freq δ t := by
          have hsecond : (∑ m, ∑ l ∈ Finset.univ.erase m,
              δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2)
              = Uform freq δ t := by
            rw [sum_erase_comm (fun m l => δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m
              / (freq m - freq l) ^ 2)]
            rw [Uform]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            rw [show (freq m - freq l) ^ 2 = (freq l - freq m) ^ 2 by ring]
          rw [hsecond, Uform]
          ring

  have hq : Uform freq δ t ^ 2 ≤ V * (27 * V + 72 * Uform freq δ t) := by
    calc Uform freq δ t ^ 2 ≤ V * W := hCS
      _ = V * ((∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n))
          + ∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
              δ n * (f m n * f l n)) := by rw [hWeq]
      _ ≤ V * (27 * V + 72 * Uform freq δ t) := by
          apply mul_le_mul_of_nonneg_left _ hV0
          exact add_le_add hS hT
  nlinarith [hU0, hV0, sq_nonneg (Uform freq δ t - 73 * V), sq_nonneg V,
    mul_nonneg hU0 hV0, mul_nonneg hV0 hV0]

end MV
end Zeta23

end
end

section
noncomputable section
open Real Finset Complex
open scoped BigOperators ComplexConjugate

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

theorem eigen_bound (h : Adm freq δ) (u : ι → ℂ) (hu : ∑ n, ‖u n‖ ^ 2 = 1) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * u n
          = (μ : ℂ) * Complex.I * u m) :
    |μ| ≤ 13 := by
  classical
  set c : ι → ℝ := fun r => Real.sqrt (δ r) with hc
  have hcpos : ∀ r, 0 < c r := fun r => Real.sqrt_pos.2 (h.pos r)
  have hid := eigen_identity' h.inj c hcpos u μ heig
  have hsumid : μ ^ 2
      = (∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
        + 2 * ∑ m, ∑ n ∈ Finset.univ.erase m,
            c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2 := by
    calc μ ^ 2 = μ ^ 2 * ∑ m, ‖u m‖ ^ 2 := by rw [hu, mul_one]
      _ = ∑ m, μ ^ 2 * ‖u m‖ ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ m, ((∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
            + 2 * ∑ n ∈ Finset.univ.erase m,
                c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2) :=
          Finset.sum_congr rfl fun m _ => hid m
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS : (∑ m, ∑ n ∈ Finset.univ.erase m,
      (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2) ≤ 9 := by
    have e1 : ∀ m n, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2
        = (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) := by
      intro m n
      rw [hc]
      simp only [mul_pow, Real.sq_sqrt (h.pos m).le, Real.sq_sqrt (h.pos n).le,
        show (freq m - freq n) ^ 2 = (freq n - freq m) ^ 2 by ring]
      ring
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2
        = ∑ m, ∑ n ∈ Finset.univ.erase m, (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => e1 m n
      _ = ∑ n, ∑ m ∈ Finset.univ.erase n, (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) :=
          sum_erase_comm _
      _ = ∑ n, (δ n * ‖u n‖ ^ 2) * ∑ m ∈ Finset.univ.erase n, δ m / (freq n - freq m) ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ n, (δ n * ‖u n‖ ^ 2) * (9 / δ n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine mul_le_mul_of_nonneg_left (h.spacing_sq n) ?_
          have := (h.pos n).le
          positivity
      _ = ∑ n, 9 * ‖u n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hδn := (h.pos n).ne'
          field_simp
      _ = 9 := by rw [← Finset.mul_sum, hu, mul_one]
  have hT : |∑ m, ∑ n ∈ Finset.univ.erase m,
      c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| ≤ 73 := by
    have hper : ∀ m n : ι, |c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re
          / (freq m - freq n) ^ 2|
        ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖ / (freq m - freq n) ^ 2 := by
      intro m n
      have hre : |(u m * (starRingEnd ℂ) (u n)).re| ≤ ‖u m‖ * ‖u n‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
      have hcube : c m ^ 3 = δ m * Real.sqrt (δ m) := by
        rw [hc]
        calc Real.sqrt (δ m) ^ 3 = Real.sqrt (δ m) ^ 2 * Real.sqrt (δ m) := by ring
          _ = δ m * Real.sqrt (δ m) := by rw [Real.sq_sqrt (h.pos m).le]
      rw [abs_div, abs_of_nonneg (sq_nonneg (freq m - freq n)), abs_mul, hcube]
      have hnn : (0:ℝ) ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) := by
        have := (h.pos m).le
        have := (h.pos n).le
        positivity
      have h1 : |δ m * Real.sqrt (δ m) * (c n)| = δ m * Real.sqrt (δ m) * Real.sqrt (δ n) := by
        rw [hc, abs_of_nonneg hnn]
      rw [h1]
      calc δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * |(u m * (starRingEnd ℂ) (u n)).re|
            / (freq m - freq n) ^ 2
          ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * (‖u m‖ * ‖u n‖)
              / (freq m - freq n) ^ 2 := by gcongr
        _ = δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖
              / (freq m - freq n) ^ 2 := by ring
    calc |∑ m, ∑ n ∈ Finset.univ.erase m,
          c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2|
        ≤ ∑ m, |∑ n ∈ Finset.univ.erase m,
            c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, ∑ n ∈ Finset.univ.erase m,
            |c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| :=
          Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, ∑ n ∈ Finset.univ.erase m,
            δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖ / (freq m - freq n) ^ 2 :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hper m n
      _ = Uform freq δ (fun r => ‖u r‖) := rfl
      _ ≤ 73 * ∑ n, ‖u n‖ ^ 2 := Uform_le h _ fun r => norm_nonneg _
      _ = 73 := by rw [hu, mul_one]
  have hmain : μ ^ 2 ≤ 155 := by
    have h2 := abs_le.1 hT
    linarith [hS, h2.1, h2.2]
  nlinarith [abs_nonneg μ, sq_abs μ]

end MV
end Zeta23

end
end

section
noncomputable section

namespace Zeta23
namespace MV

theorem eigenBound_thirteen : EigenBound 13 :=
  fun _ι _ _ _freq _δ h u hu μ heig => eigen_bound h u hu μ heig

theorem mv_hilbert : ∃ C : ℝ, 0 < C ∧ MVHilbert C :=
  mvHilbert_of_eigenBound (by norm_num) eigenBound_thirteen

end MV
end Zeta23

end
end

section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

theorem paperFT_def (f : ℝ → ℂ) (z : ℂ) : paperFT f z = ∫ u : ℝ, f u * cexp (I * z * u) := rfl

theorem integral_const_mul_C (r : ℂ) (f : ℝ → ℂ) : (∫ a, r * f a) = r * ∫ a, f a :=
  integral_const_mul r f

theorem integral_mul_const_C (r : ℂ) (f : ℝ → ℂ) : (∫ a, f a * r) = (∫ a, f a) * r :=
  integral_mul_const r f

theorem paperFT_ofReal_eq_fourier (f : ℝ → ℂ) (s : ℝ) :
    paperFT f s = 𝓕 f (-s / (2 * π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold paperFT
  congr 1 with u
  rw [smul_eq_mul, mul_comm (f u)]
  congr 1
  congr 1
  push_cast
  field_simp

theorem fourier_eq_paperFT (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = paperFT f (-(2 * π * w)) := by
  have := paperFT_ofReal_eq_fourier f (-(2 * π * w))
  push_cast at this ⊢
  rw [this]
  field_simp

theorem norm_cexp_I_mul (z : ℂ) (u : ℝ) : ‖cexp (I * z * u)‖ = Real.exp (-(z.im * u)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_cexp_I_mul_le {z : ℂ} {u Λ : ℝ} (hu : |u| ≤ Λ) :
    ‖cexp (I * z * u)‖ ≤ Real.exp (|z.im| * Λ) := by
  rw [norm_cexp_I_mul, Real.exp_le_exp]
  calc -(z.im * u) ≤ |z.im * u| := neg_le_abs _
    _ = |z.im| * |u| := abs_mul _ _
    _ ≤ |z.im| * Λ := by gcongr

theorem norm_paperFT_le {f : ℝ → ℂ} {Λ : ℝ} (hfi : Integrable f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖f u‖ := by
  rw [paperFT_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  by_cases hu : f u = 0
  · simp [hu]
  · rw [mul_comm]
    gcongr
    exact norm_cexp_I_mul_le (hsupp u hu)

theorem paperFT_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (z : ℂ) :
    paperFT (deriv f) z = -(I * z) * paperFT f z := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfd : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf.differentiable (by norm_num) x).hasDerivAt
  have hv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => cexp (I * z * u)) (I * z * cexp (I * z * x)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => I * z * u) (I * z * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul (I * z)
    simpa [mul_comm] using h1.cexp
  have hcv : Continuous (fun u : ℝ => cexp (I * z * u)) := by fun_prop
  have hcv' : Continuous (fun u : ℝ => I * z * cexp (I * z * u)) := by fun_prop
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f)
    (v := fun u : ℝ => cexp (I * z * u)) (u' := deriv f)
    (v' := fun x : ℝ => I * z * cexp (I * z * x))
    (fun x _ => hfd x) (fun x _ => hv x)
    ((hf.continuous.mul hcv').integrable_of_hasCompactSupport hsupp.mul_right)
    ((hf'.mul hcv).integrable_of_hasCompactSupport hsupp.deriv.mul_right)
    ((hf.continuous.mul hcv).integrable_of_hasCompactSupport hsupp.mul_right)
  have : (fun u : ℝ => f u * (I * z * cexp (I * z * u))) = fun u => (I * z) * (f u * cexp (I * z * u)) := by
    funext u; ring
  rw [this, integral_const_mul] at key
  have key' : I * z * paperFT f z = -paperFT (deriv f) z := by
    rw [paperFT_def, paperFT_def]; exact key
  linear_combination key'

theorem paperFT_deriv_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (z : ℂ) : paperFT (deriv (deriv f)) z = -z ^ 2 * paperFT f z := by
  have h1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  rw [paperFT_deriv h1 hsupp.deriv, paperFT_deriv (hf.of_le (by norm_num)) hsupp]
  ring_nf
  rw [I_sq]
  ring

theorem hasCompactSupport_of_support_subset_abs {E : Type*} [Zero E] {f : ℝ → E} {Λ : ℝ}
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Λ) (b := Λ)) ?_
  intro u hu
  exact abs_le.mp (hsupp u hu)

theorem tsupport_subset_of_support_subset_abs {E : Type*} [Zero E] {f : ℝ → E} {Λ : ℝ}
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) : tsupport f ⊆ Icc (-Λ) Λ :=
  closure_minimal (fun u hu => abs_le.mp (hsupp u hu)) isClosed_Icc

theorem norm_paperFT_mul_sq_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv (deriv f) u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp2 : ∀ u, deriv (deriv f) u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f :=
      tsupport_deriv_subset (support_deriv_subset (Function.mem_support.mpr hu))
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv (deriv f)) :=
    (hf.deriv'.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv.deriv
  have := norm_paperFT_le hint hsupp2 z
  rw [paperFT_deriv_deriv hf hcs, norm_mul, norm_neg, norm_pow, mul_comm] at this
  exact this

end Zeta23
end

section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

theorem TaperProfile.nonneg {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) (x : ℝ) : 0 ≤ ϱ x := by
  rw [← hϱ.eq_zero 0 le_rfl]
  rcases le_total 0 x with h | h
  · exact hϱ.monotone h
  · rw [hϱ.eq_zero x h, hϱ.eq_zero 0 le_rfl]

theorem TaperProfile.le_one {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) (x : ℝ) : ϱ x ≤ 1 := by
  rw [← hϱ.eq_one 1 le_rfl]
  rcases le_total x 1 with h | h
  · exact hϱ.monotone h
  · rw [hϱ.eq_one x h, hϱ.eq_one 1 le_rfl]

namespace Taper

variable (ϱ : ℝ → ℝ) (L w : ℝ)

noncomputable def phi (u : ℝ) : ℝ := ϱ ((L / 2 - |u|) / w)

section Basic
variable {ϱ L w}

theorem phi_nonneg (hϱ : TaperProfile ϱ) (u : ℝ) : 0 ≤ phi ϱ L w u := hϱ.nonneg _

theorem phi_le_one (hϱ : TaperProfile ϱ) (u : ℝ) : phi ϱ L w u ≤ 1 := hϱ.le_one _

theorem phi_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phi ϱ L w u = 0 := by
  unfold phi
  apply hϱ.eq_zero
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

theorem phi_eq_one (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : |u| ≤ L / 2 - w) :
    phi ϱ L w u = 1 := by
  unfold phi
  apply hϱ.eq_one
  rw [ge_iff_le, le_div_iff₀ hw]
  linarith

theorem phi_eq_mul (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (u : ℝ) :
    phi ϱ L w u = ϱ ((L / 2 - u) / w) * ϱ ((L / 2 + u) / w) := by
  unfold phi
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, hϱ.eq_one ((L / 2 + u) / w), mul_one]
    rw [ge_iff_le, le_div_iff₀ hw]; linarith
  · rw [abs_of_nonpos h, hϱ.eq_one ((L / 2 - u) / w), one_mul]
    · ring_nf
    rw [ge_iff_le, le_div_iff₀ hw]; linarith

theorem phi_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 3 (phi ϱ L w) := by
  have : phi ϱ L w = fun u => ϱ ((L / 2 - u) / w) * ϱ ((L / 2 + u) / w) :=
    funext (phi_eq_mul hϱ hw hwL)
  rw [this]
  apply ContDiff.mul
  · exact hϱ.contDiff.comp (by fun_prop)
  · exact hϱ.contDiff.comp (by fun_prop)

theorem phi_continuous (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (phi ϱ L w) :=
  (phi_contDiff hϱ hw hwL).continuous

end Basic

end Taper

end Zeta23
end

section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

namespace Taper

section HfPhi
variable {ϱ : ℝ → ℝ} {L w : ℝ}

theorem deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun u => (f u : ℂ)) = fun u => ((deriv f u : ℝ) : ℂ) := by
  funext u
  exact ((hf u).hasDerivAt.ofReal_comp).deriv

end HfPhi

end Taper

end Zeta23
end

section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform ComplexConjugate

namespace Zeta23

theorem integral_ofReal_C (f : ℝ → ℝ) : ∫ x, (f x : ℂ) = ((∫ x, f x : ℝ) : ℂ) := integral_ofReal

theorem integral_conj_C (f : ℝ → ℂ) : ∫ x, conj (f x) = conj (∫ x, f x) := integral_conj

theorem integral_re_C {f : ℝ → ℂ} (hf : Integrable f) : ∫ x, (f x).re = (∫ x, f x).re :=
  integral_re hf

namespace Taper

section Generic

variable {v : ℝ → ℝ}

theorem conj_paperFT_ofReal (v : ℝ → ℝ) (z : ℂ) :
    conj (paperFT (fun u => (v u : ℂ)) z) = paperFT (fun u => (v u : ℂ)) (-conj z) := by
  rw [paperFT_def, paperFT_def, ← integral_conj_C]
  congr 1 with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem paperFT_neg_of_even (hv : ∀ u, v (-u) = v u) (z : ℂ) :
    paperFT (fun u => (v u : ℂ)) (-z) = paperFT (fun u => (v u : ℂ)) z := by
  rw [paperFT_def, paperFT_def]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1 with u
  rw [hv]
  congr 1
  push_cast
  ring_nf

theorem paperFT_ofReal_eq_re (hv : ∀ u, v (-u) = v u) (r : ℝ) :
    paperFT (fun u => (v u : ℂ)) r = ((paperFT (fun u => (v u : ℂ)) r).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [conj_paperFT_ofReal, Complex.conj_ofReal, paperFT_neg_of_even hv]

theorem contDiff_paperFT_ofReal {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ∞) : ContDiff ℝ n (fun r : ℝ => paperFT f r) := by
  have h1 : ContDiff ℝ n (𝓕 f) := by
    apply Real.contDiff_fourier
    intro k _
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact hs.norm.mul_left
  have h2 : (fun r : ℝ => paperFT f r) = fun r => 𝓕 f (-r / (2 * π)) :=
    funext (paperFT_ofReal_eq_fourier f)
  rw [h2]
  exact h1.comp (by fun_prop)

theorem contDiff_re_paperFT_ofReal {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ∞) : ContDiff ℝ n (fun r : ℝ => (paperFT f r).re) :=
  Complex.reCLM.contDiff.comp (contDiff_paperFT_ofReal hf hs n)

theorem integrable_of_abs_mul_one_add_sq_le {h : ℝ → ℝ} (hc : Continuous h) {K : ℝ}
    (hK : ∀ r, |h r| * (1 + r ^ 2) ≤ K) : Integrable h := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun r => ?_
  have hpos : 0 < 1 + r ^ 2 := by positivity
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hK r

theorem integrable_re_paperFT_sq_and {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) :
    Integrable (fun r : ℝ => (paperFT f r).re ^ 2) ∧
      Integrable (fun r : ℝ => (paperFT f r).re ^ 2 * |r|) := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcs
  set C₀ : ℝ := ∫ u, ‖f u‖
  set C₂ : ℝ := ∫ u, ‖deriv (deriv f) u‖
  set K : ℝ := C₀ + C₂

  have hG : ∀ r : ℝ, ‖paperFT f r‖ ≤ C₀ := by
    intro r
    simpa using norm_paperFT_le hfi hsupp (r : ℂ)
  have hG2 : ∀ r : ℝ, ‖paperFT f r‖ * r ^ 2 ≤ C₂ := by
    intro r
    have := norm_paperFT_mul_sq_le hf hsupp (r : ℂ)
    simpa [sq_abs] using this
  have hGK : ∀ r : ℝ, ‖paperFT f r‖ * (1 + r ^ 2) ≤ K := by
    intro r
    have := hG r; have := hG2 r
    simp only [K]; nlinarith
  have hGr : ∀ r : ℝ, ‖paperFT f r‖ * |r| ≤ K := by
    intro r
    refine le_trans ?_ (hGK r)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [abs_nonneg r, sq_abs r]
  have hre : ∀ r : ℝ, (paperFT f r).re ^ 2 ≤ ‖paperFT f r‖ ^ 2 := fun r =>
    sq_le_sq' (by linarith [abs_le.mp (Complex.abs_re_le_norm (paperFT f r))])
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hcont : Continuous fun r : ℝ => (paperFT f r).re :=
    (contDiff_re_paperFT_ofReal hf.continuous hcs 0).continuous
  constructor
  · apply integrable_of_abs_mul_one_add_sq_le (by fun_prop) (K := C₀ * K)
    intro r
    rw [abs_of_nonneg (sq_nonneg _)]
    calc (paperFT f r).re ^ 2 * (1 + r ^ 2)
        ≤ ‖paperFT f r‖ ^ 2 * (1 + r ^ 2) := mul_le_mul_of_nonneg_right (hre r) (by positivity)
      _ = ‖paperFT f r‖ * (‖paperFT f r‖ * (1 + r ^ 2)) := by ring
      _ ≤ C₀ * K := mul_le_mul (hG r) (hGK r) (by positivity) hC₀
  · apply integrable_of_abs_mul_one_add_sq_le (by fun_prop) (K := K * K)
    intro r
    rw [abs_of_nonneg (by positivity)]
    calc (paperFT f r).re ^ 2 * |r| * (1 + r ^ 2)
        ≤ ‖paperFT f r‖ ^ 2 * |r| * (1 + r ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hre r) (abs_nonneg r))
            (by positivity)
      _ = (‖paperFT f r‖ * |r|) * (‖paperFT f r‖ * (1 + r ^ 2)) := by ring
      _ ≤ K * K := mul_le_mul (hGr r) (hGK r) (by positivity) (le_trans (by positivity) (hGr r))

theorem ofReal_autocorr_eq_convolution (hv : ∀ u, v (-u) = v u) :
    (fun y => (Params.autocorr v y : ℂ)) =
      convolution (fun u => (v u : ℂ)) (fun u => (v u : ℂ)) (ContinuousLinearMap.mul ℂ ℂ)
        volume := by
  funext y
  rw [convolution_def, Params.autocorr, ← integral_ofReal_C, ← integral_neg_eq_self]
  congr 1 with t
  rw [hv, ContinuousLinearMap.mul_apply', neg_add_eq_sub]
  push_cast
  ring

theorem autocorr_continuous_of_even (hv : ∀ u, v (-u) = v u) (hc : Continuous v)
    (hs : HasCompactSupport v) : Continuous (Params.autocorr v) := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have : Continuous (fun y => (Params.autocorr v y : ℂ)) := by
    rw [ofReal_autocorr_eq_convolution hv]
    exact hsC.continuous_convolution_right (ContinuousLinearMap.mul ℂ ℂ)
      (hcC.locallyIntegrable) hcC
  simpa [Function.comp_def] using Complex.continuous_re.comp this

theorem autocorr_integrable_of_even (hv : ∀ u, v (-u) = v u) (hc : Continuous v)
    (hs : HasCompactSupport v) : Integrable (Params.autocorr v) := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable (fun u => (v u : ℂ)) := hcC.integrable_of_hasCompactSupport hsC
  have : Integrable (fun y => (Params.autocorr v y : ℂ)) := by
    rw [ofReal_autocorr_eq_convolution hv]
    exact hiC.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hiC
  simpa using this.re

theorem paperFT_autocorr (hv : ∀ u, v (-u) = v u) (hc : Continuous v) (hs : HasCompactSupport v)
    (r : ℝ) :
    paperFT (fun y => (Params.autocorr v y : ℂ)) r = (paperFT (fun u => (v u : ℂ)) r) ^ 2 := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable (fun u => (v u : ℂ)) := hcC.integrable_of_hasCompactSupport hsC
  rw [ofReal_autocorr_eq_convolution hv, paperFT_ofReal_eq_fourier, paperFT_ofReal_eq_fourier,
    Real.fourier_mul_convolution_eq hiC hiC, sq]

theorem integral_mul_cos_of_paperFT_eq {A G : ℝ → ℝ} (hA : Continuous A) (hAi : Integrable A)
    (hG : Integrable G) (hFT : ∀ r : ℝ, paperFT (fun u => (A u : ℂ)) r = (G r : ℂ)) (y : ℝ) :
    ∫ r, G r * Real.cos (r * y) = 2 * π * A y := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  set Ac : ℝ → ℂ := fun u => (A u : ℂ) with hAc
  have hF' : ∀ ξ : ℝ, 𝓕 Ac ξ = (G (-(2 * π) * ξ) : ℂ) := by
    intro ξ
    rw [fourier_eq_paperFT, ← hFT]
    congr 1
    push_cast
    ring
  have hF : 𝓕 Ac = fun ξ : ℝ => (G (-(2 * π) * ξ) : ℂ) := funext hF'
  have hFi : Integrable (𝓕 Ac) := by
    rw [hF]
    exact (hG.comp_mul_left' (by linarith : -(2 * π) ≠ 0)).ofReal
  have e1 : 𝓕⁻ (𝓕 Ac) y = Ac y :=
    hAi.ofReal.fourierInv_fourier_eq hFi (Complex.continuous_ofReal.comp hA).continuousAt
  set g : ℝ → ℂ := fun r => (G r : ℂ) * cexp ((-(y * r) : ℝ) * I) with hg
  have hgc : Continuous fun r : ℝ => cexp ((-(y * r) : ℝ) * I) := by fun_prop
  have hgi : Integrable g := by
    refine (hG.ofReal (𝕜 := ℂ)).norm.mono'
      ((hG.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul hgc.aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    simp only [hg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_rfl
  have e2 : 𝓕⁻ (𝓕 Ac) y = ∫ ξ, g (-(2 * π) * ξ) := by
    rw [fourierInv_eq_fourier_neg, fourier_eq_paperFT, paperFT_def]
    congr 1 with ξ
    rw [hF']
    simp only [hg]
    congr 2
    push_cast
    ring
  have e3 : (∫ r, g r).re = ∫ r, G r * Real.cos (r * y) := by
    rw [← integral_re_C hgi]
    congr 1 with r
    simp only [hg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm y r]
  have habs : |(-(2 * π))⁻¹| = (2 * π)⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos hπ]
  have e2b : (∫ ξ, g (-(2 * π) * ξ)) = ((2 * π)⁻¹ : ℝ) • ∫ r, g r := by
    have := Measure.integral_comp_mul_left g (-(2 * π))
    rw [habs] at this
    exact this
  have e4 : A y = (2 * π)⁻¹ * ∫ r, G r * Real.cos (r * y) := by
    have := congrArg Complex.re (e1.symm.trans (e2.trans e2b))
    rw [Complex.smul_re, smul_eq_mul, e3] at this
    simpa [hAc] using this
  rw [e4, ← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]

end Generic

section PhigA
variable {ϱ : ℝ → ℝ} {L w : ℝ}

theorem paperFT_ofReal_zero (f : ℝ → ℝ) :
    paperFT (fun u => (f u : ℂ)) 0 = ((∫ u, f u : ℝ) : ℂ) := by
  simp only [paperFT, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact integral_complex_ofReal

end PhigA

end Taper

end Zeta23
end

section
open Complex MeasureTheory Real Set Filter Topology Asymptotics
open scoped FourierTransform

namespace Zeta23

namespace Poisson

theorem isBigO_of_decay {g : ℝ → ℂ} {c h C : ℝ} (hh : h ≠ 0)
    (hg : ∀ w, ‖g w‖ * (1 + (c - w * h) ^ 2) ≤ C) :
    g =O[cocompact ℝ] fun w : ℝ => |w| ^ (-2 : ℝ) := by
  have hC : 0 ≤ C := le_trans (by positivity) (hg 0)
  refine IsBigO.of_bound (4 * C / h ^ 2) ?_
  have hev : ∀ᶠ w : ℝ in cocompact ℝ, max 1 (2 * |c| / |h|) ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with w hw
  rw [Real.norm_eq_abs] at hw
  have hw1 : 1 ≤ |w| := le_trans (le_max_left _ _) hw
  have hw2 : 2 * |c| / |h| ≤ |w| := le_trans (le_max_right _ _) hw
  have hhpos : 0 < |h| := abs_pos.mpr hh
  have h1 : |w| * |h| / 2 ≤ |c - w * h| := by
    have h3 : |w * h| - |c| ≤ |c - w * h| := by
      have := abs_sub_abs_le_abs_sub (w * h) c
      rw [abs_sub_comm] at this
      exact this
    rw [abs_mul] at h3
    rw [div_le_iff₀ hhpos] at hw2
    linarith
  have h2 : (|w| * |h| / 2) ^ 2 ≤ 1 + (c - w * h) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs] at this
    linarith
  have hnorm : ‖(|w| ^ (-2 : ℝ) : ℝ)‖ = (w ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _),
      Real.rpow_two, sq_abs]
  rw [hnorm]
  have hden : 0 < 1 + (c - w * h) ^ 2 := by positivity
  have hq : 0 < (|w| * |h| / 2) ^ 2 := by positivity
  have hw0 : w ≠ 0 := by intro h0; rw [h0, abs_zero] at hw1; linarith
  calc ‖g w‖ ≤ C / (1 + (c - w * h) ^ 2) := by rw [le_div_iff₀ hden]; exact hg w
    _ ≤ C / ((|w| * |h| / 2) ^ 2) := by gcongr
    _ = 4 * C / h ^ 2 * (w ^ 2)⁻¹ := by
      rw [div_pow, mul_pow, sq_abs, sq_abs]
      field_simp
      ring

variable (φ : ℝ → ℝ) (L T τ τ' : ℝ)

noncomputable def gInt (ξ u : ℝ) : ℂ :=
  (L : ℂ) * ((φ u : ℂ) * (φ (L * ξ - u) : ℂ) *
    cexp (I * (τ * u + τ' * (L * ξ - u) - T * L * ξ)))

noncomputable def Gaux (ξ : ℝ) : ℂ := ∫ u, gInt φ L T τ τ' ξ u

variable {φ L T τ τ'}

theorem gInt_eq_zero_of_not_mem (hL : 0 < L) (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0)
    {ξ u : ℝ} (h : ¬ (|ξ| < 1 ∧ |u| < L / 2)) : gInt φ L T τ τ' ξ u = 0 := by
  unfold gInt
  by_cases hu : |u| < L / 2
  · have hξ : 1 ≤ |ξ| := by
      by_contra h'
      exact h ⟨not_le.mp h', hu⟩
    have : L / 2 ≤ |L * ξ - u| := by
      have h4 : |L * ξ| - |u| ≤ |L * ξ - u| := abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, abs_of_pos hL] at h4
      nlinarith
    rw [hsupp _ this]
    simp
  · rw [hsupp u (not_lt.mp hu)]
    simp

theorem gInt_continuous (hφc : Continuous φ) :
    Continuous (Function.uncurry (gInt φ L T τ τ')) := by
  unfold gInt Function.uncurry
  fun_prop

theorem gInt_hasCompactSupport (hL : 0 < L) (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) :
    HasCompactSupport (Function.uncurry (gInt φ L T τ τ')) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -(L / 2)) (b := L / 2))) ?_
  rintro ⟨ξ, u⟩ hne
  rw [Function.mem_support, Function.uncurry_apply_pair] at hne
  by_contra hmem
  apply hne (gInt_eq_zero_of_not_mem hL hsupp _)
  rintro ⟨h1, h2⟩
  apply hmem
  rw [mem_prod, mem_Icc, mem_Icc]
  exact ⟨⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩,
    ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩⟩

theorem Gaux_continuous (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) : Continuous (Gaux φ L T τ τ') := by
  have : Gaux φ L T τ τ' = fun ξ => ∫ u in Icc (-(L / 2)) (L / 2), gInt φ L T τ τ' ξ u := by
    funext ξ
    unfold Gaux
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    apply gInt_eq_zero_of_not_mem hL hsupp
    rintro ⟨-, h2⟩
    apply hu
    rw [mem_Icc]
    exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  rw [this]
  exact continuous_parametric_integral_of_continuous (gInt_continuous hφc) isCompact_Icc

theorem Gaux_eq_zero (hL : 0 < L) (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) {ξ : ℝ}
    (hξ : 1 ≤ |ξ|) : Gaux φ L T τ τ' ξ = 0 := by
  unfold Gaux
  rw [← integral_zero]
  congr 1 with u
  apply gInt_eq_zero_of_not_mem hL hsupp
  rintro ⟨h1, -⟩
  linarith

theorem Gaux_zero (heven : ∀ u, φ (-u) = φ u) :
    Gaux φ L T τ τ' 0 = L * paperFT (fun u => ((φ u ^ 2 : ℝ) : ℂ)) ((τ - τ' : ℝ) : ℂ) := by
  unfold Gaux gInt
  rw [paperFT_def, integral_const_mul_C]
  congr 1
  congr 1 with u
  simp only [mul_zero, zero_sub, heven]
  push_cast
  ring_nf

theorem cexp_bookkeeping (hL : L ≠ 0) (ξ u w : ℝ) :
    cexp (I * (τ * u + τ' * (L * ξ - u) - T * L * ξ)) * cexp (↑(-2 * π * ξ * w) * I)
      = cexp (I * ↑(τ - (T + w * (2 * π / L))) * u)
        * cexp (I * ↑(τ' - (T + w * (2 * π / L))) * ↑(L * ξ - u)) := by
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem fourier_Gaux (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) (w : ℝ) :
    𝓕 (Gaux φ L T τ τ') w
      = paperFT (fun u => (φ u : ℂ)) ((τ - (T + w * (2 * π / L)) : ℝ) : ℂ)
        * paperFT (fun u => (φ u : ℂ)) ((τ' - (T + w * (2 * π / L)) : ℝ) : ℂ) := by
  set α : ℝ := τ - (T + w * (2 * π / L)) with hα
  set β : ℝ := τ' - (T + w * (2 * π / L)) with hβ

  set J : ℝ → ℝ → ℂ := fun ξ u => cexp (↑(-2 * π * ξ * w) * I) * gInt φ L T τ τ' ξ u with hJ
  have hJint : Integrable (Function.uncurry J) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry J) := by
      have := gInt_continuous (L := L) (T := T) (τ := τ) (τ' := τ') hφc
      simp only [hJ]
      apply Continuous.mul _ this
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply (gInt_hasCompactSupport (T := T) (τ := τ) (τ' := τ') hL hsupp).mono
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    simp only [hJ, Function.uncurry] at h0 ⊢
    rw [show p = (p.1, p.2) from rfl] at h0
    simp only at h0
    rw [h0, mul_zero]

  rw [Real.fourier_real_eq_integral_exp_smul]
  have step1 : (fun ξ : ℝ => cexp (↑(-2 * π * ξ * w) * I) • Gaux φ L T τ τ' ξ)
      = fun ξ => ∫ u, J ξ u := by
    funext ξ
    rw [smul_eq_mul, Gaux, hJ]
    beta_reduce
    rw [integral_const_mul_C]
  rw [step1]

  rw [integral_integral_swap hJint]

  have step3 : ∀ u : ℝ, ∫ ξ, J ξ u
      = (φ u : ℂ) * cexp (I * α * u) * paperFT (fun v => (φ v : ℂ)) β := by
    intro u

    set F0 : ℝ → ℂ := fun v => (φ v : ℂ) * cexp (I * β * (v : ℂ)) with hF0
    have hpt : ∀ ξ : ℝ, J ξ u = (φ u : ℂ) * cexp (I * α * u)
        * ((L : ℂ) * ((fun y : ℝ => F0 (y - u)) (L * ξ))) := by
      intro ξ
      simp only [hJ, gInt, hF0]
      have := cexp_bookkeeping (T := T) (τ := τ) (τ' := τ') hL.ne' ξ u w
      rw [← hα, ← hβ] at this
      calc cexp (↑(-2 * π * ξ * w) * I) * (↑L * (↑(φ u) * ↑(φ (L * ξ - u))
              * cexp (I * (↑τ * ↑u + ↑τ' * (↑L * ↑ξ - ↑u) - ↑T * ↑L * ↑ξ))))
          = ↑L * ↑(φ u) * ↑(φ (L * ξ - u)) * (cexp (I * (↑τ * ↑u + ↑τ' * (↑L * ↑ξ - ↑u)
              - ↑T * ↑L * ↑ξ)) * cexp (↑(-2 * π * ξ * w) * I)) := by ring
        _ = ↑L * ↑(φ u) * ↑(φ (L * ξ - u)) * (cexp (I * ↑α * ↑u) * cexp (I * ↑β * ↑(L * ξ - u))) := by
              rw [this]
        _ = _ := by push_cast; ring
    have hint : ∫ ξ, J ξ u = ∫ ξ, (φ u : ℂ) * cexp (I * α * u)
        * ((L : ℂ) * ((fun y : ℝ => F0 (y - u)) (L * ξ))) := by
      congr 1 with ξ; exact hpt ξ
    rw [hint, integral_const_mul_C, integral_const_mul_C,
      Measure.integral_comp_mul_left (fun y : ℝ => F0 (y - u)) L,
      integral_sub_right_eq_self F0 u, paperFT_def, abs_of_pos (inv_pos.mpr hL)]
    congr 1
    rw [← Complex.coe_smul, smul_eq_mul, ← mul_assoc, ofReal_inv,
      mul_inv_cancel₀ (ofReal_ne_zero.mpr hL.ne'), one_mul]
  simp_rw [step3]

  rw [integral_mul_const_C, paperFT_def, paperFT_def]

theorem hasSum_paperFT_mul_paperFT {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) (heven : ∀ u, φ (-u) = φ u)
    (hdecay : ∃ C, ∀ s : ℝ, ‖paperFT (fun u => (φ u : ℂ)) s‖ * (1 + s ^ 2) ≤ C)
    (T τ τ' : ℝ) :
    HasSum (fun k : ℤ => paperFT (fun u => (φ u : ℂ)) ((τ - (T + k * (2 * π / L)) : ℝ) : ℂ)
                        * paperFT (fun u => (φ u : ℂ)) ((τ' - (T + k * (2 * π / L)) : ℝ) : ℂ))
      (L * paperFT (fun u => ((φ u ^ 2 : ℝ) : ℂ)) ((τ - τ' : ℝ) : ℂ)) := by
  obtain ⟨C, hC⟩ := hdecay
  set G := Gaux φ L T τ τ' with hG
  have hGc : Continuous G := Gaux_continuous hL hφc hsupp

  have hGO : G =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    refine IsBigO.of_bound 0 ?_
    have hev : ∀ᶠ x : ℝ in cocompact ℝ, (1 : ℝ) ≤ ‖x‖ :=
      tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hev] with x hx
    rw [hG, Gaux_eq_zero hL hsupp (by simpa using hx)]
    simp

  have hφhat_bdd : ∀ s : ℝ, ‖paperFT (fun u => (φ u : ℂ)) s‖ ≤ C := by
    intro s
    have := hC s
    have h1 : ‖paperFT (fun u => (φ u : ℂ)) s‖ * 1 ≤ ‖paperFT (fun u => (φ u : ℂ)) s‖ * (1 + s ^ 2) := by
      gcongr; nlinarith
    linarith
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hφhat_bdd 0)
  have hFO : 𝓕 G =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    apply isBigO_of_decay (c := τ - T) (h := 2 * π / L) (C := C * C) (by positivity)
    intro w
    rw [hG, fourier_Gaux hL hφc hsupp w, norm_mul]
    have e1 : τ - T - w * (2 * π / L) = τ - (T + w * (2 * π / L)) := by ring
    rw [e1]
    calc ‖paperFT (fun u => (φ u : ℂ)) ↑(τ - (T + w * (2 * π / L)))‖
          * ‖paperFT (fun u => (φ u : ℂ)) ↑(τ' - (T + w * (2 * π / L)))‖
          * (1 + (τ - (T + w * (2 * π / L))) ^ 2)
        = (‖paperFT (fun u => (φ u : ℂ)) ↑(τ - (T + w * (2 * π / L)))‖
            * (1 + (τ - (T + w * (2 * π / L))) ^ 2))
          * ‖paperFT (fun u => (φ u : ℂ)) ↑(τ' - (T + w * (2 * π / L)))‖ := by ring
      _ ≤ C * C := by
        apply mul_le_mul (hC _) (hφhat_bdd _) (norm_nonneg _) hC0
  have hsum : Summable fun n : ℤ => 𝓕 G n :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hFO.comp_tendsto Int.tendsto_coe_cofinite)

  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hGc one_lt_two hGO hsum 0
  have lhs : ∑' n : ℤ, G (0 + n) = G 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_add, hG, Gaux_eq_zero hL hsupp]
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
  have rhs : ∑' n : ℤ, 𝓕 G n * fourier n ((0 : ℝ) : UnitAddCircle) = ∑' n : ℤ, 𝓕 G n := by
    congr 1 with n
    rw [fourier_coe_apply]
    simp
  rw [lhs, rhs] at key

  have hs : HasSum (fun n : ℤ => 𝓕 G n) (G 0) := by
    rw [key]; exact hsum.hasSum
  rw [hG, Gaux_zero heven] at hs
  convert hs using 1
  funext k
  rw [fourier_Gaux hL hφc hsupp]

end Poisson



end Zeta23
end

section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

namespace Taper

section GBounds

variable {ϱ : ℝ → ℝ} {L w : ℝ}

theorem volume_Icc_inter_shift (M y : ℝ) :
    (volume (Icc (-M) M ∩ Icc (-M - y) (M - y))).toReal = max (2 * M - |y|) 0 := by
  rw [Icc_inter_Icc, Real.volume_Icc, ENNReal.toReal_ofReal']
  congr 1
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith), min_eq_left (by linarith)]; ring

theorem integrable_indicator_Icc_inter (M y : ℝ) :
    Integrable ((Icc (-M) M ∩ Icc (-M - y) (M - y)).indicator (1 : ℝ → ℝ)) := by
  rw [Icc_inter_Icc]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((integrableOn_const_iff).mpr (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))

theorem autocorr_le_of_support (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u, 0 ≤ v u) (h1 : ∀ u, v u ≤ 1)
    (hz : ∀ u, M ≤ |u| → v u = 0) (y : ℝ) :
    Params.autocorr v y ≤ max (2 * M - |y|) 0 := by
  unfold Params.autocorr
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hle : ∀ u, v u * v (u + y) ≤ S.indicator 1 u := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply]
      exact mul_le_one₀ (h1 u) (h0 _) (h1 _)
    · rw [indicator_of_notMem hu]
      simp only [hS, mem_inter_iff, mem_Icc, not_and_or, not_le] at hu
      rcases hu with (hu | hu) | (hu | hu)
      · rw [hz u (by linarith [neg_le_abs u]), zero_mul]
      · rw [hz u (by linarith [le_abs_self u]), zero_mul]
      · rw [hz (u + y) (by linarith [neg_le_abs (u + y)]), mul_zero]
      · rw [hz (u + y) (by linarith [le_abs_self (u + y)]), mul_zero]
  calc ∫ u, v u * v (u + y) ≤ ∫ u, S.indicator 1 u :=
        integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (h0 _) (h0 _))
          (integrable_indicator_Icc_inter M y) (ae_of_all _ hle)
    _ = (volume S).toReal := integral_indicator_one hSm
    _ = max (2 * M - |y|) 0 := volume_Icc_inter_shift M y

theorem autocorr_eq_zero_of_support (v : ℝ → ℝ) {M : ℝ} (hz : ∀ u, M ≤ |u| → v u = 0) {y : ℝ}
    (hy : 2 * M ≤ |y|) : Params.autocorr v y = 0 := by
  unfold Params.autocorr
  have : (fun u => v u * v (u + y)) = fun _ => 0 := by
    funext u
    by_cases hu : M ≤ |u|
    · rw [hz u hu, zero_mul]
    · rw [hz (u + y) ?_, mul_zero]
      have := abs_sub_abs_le_abs_sub y (-u)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      have hu := not_le.mp hu
      linarith
  rw [this, integral_zero]

theorem autocorr_continuous_of_support (v : ℝ → ℝ) {M : ℝ} (hc : Continuous v)
    (hz : ∀ u, M ≤ |u| → v u = 0) : Continuous (Params.autocorr v) := by
  have : Params.autocorr v = fun y => ∫ u in Icc (-M) M, v u * v (u + y) := by
    funext y
    unfold Params.autocorr
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [hz u ?_, zero_mul]
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · linarith [neg_le_abs u]
    · linarith [le_abs_self u]
  rw [this]
  exact continuous_parametric_integral_of_continuous
    (by fun_prop : Continuous (fun p : ℝ × ℝ => v p.2 * v (p.2 + p.1))) isCompact_Icc

end GBounds

section Psi
variable {ϱ : ℝ → ℝ} {L w : ℝ}

theorem norm_paperFT_mul_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv f u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp1 : ∀ u, deriv f u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f := support_deriv_subset (Function.mem_support.mpr hu)
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv
  have := norm_paperFT_le hint hsupp1 z
  rw [paperFT_deriv hf hcs, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    mul_comm] at this
  exact this

end Psi

end Taper

end Zeta23
end

section
open Complex MeasureTheory Real Set Filter Topology

namespace Zeta23

namespace Params

variable (P : Params) (T : ℝ)

variable {P T}

theorem w_pos (hP : P.ValidQ) : 0 < P.w := lt_of_lt_of_le one_pos hP.one_le_w



end Params

end Zeta23
end

section
open Filter Topology

noncomputable section

namespace Zeta23


section M1

open Assembly

def paramsOf (ϱ : ℝ → ℝ) (lam : ℝ) : Params := ⟨ϱ, lam, 1⟩

lemma paramsOf_valid {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (paramsOf ϱ lam).Valid := ⟨hϱ, h0, h1, le_rfl⟩

end M1




end Zeta23

end
end

section
namespace Zeta23

open Real

theorem PiX_abs_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    |PiX X τ| ≤ 3 * Real.sqrt X / (1 + |τ|) := by
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπ0 : (0 : ℝ) < Real.pi := by linarith
  have hu : (0 : ℝ) < 1 + |τ| := by positivity
  have hu1 : (1 : ℝ) ≤ 1 + |τ| := by
    have := abs_nonneg τ
    linarith
  have hv : (0 : ℝ) < 1 / 4 + τ ^ 2 := by positivity
  have hq : (1 + |τ|) ^ 2 ≤ 5 * (1 / 4 + τ ^ 2) := by
    nlinarith [sq_nonneg (2 * |τ| - 1 / 2), sq_abs τ, abs_nonneg τ]
  have hsX : (1 : ℝ) ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hX
  have hsX0 : (0 : ℝ) < Real.sqrt X := by linarith
  have hsqrt5 : Real.sqrt 5 ≤ 9 / 4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    norm_num
  have hsqrt5nn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  set s : ℂ := 1 / 2 + Complex.I * (τ : ℂ) with hs
  have hsre : s.re = 1 / 2 := by simp [hs]
  have hsim : s.im = τ := by simp [hs]
  have hnormsq : ‖s‖ ^ 2 = 1 / 4 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]
    ring
  have hspos : (0 : ℝ) < ‖s‖ := by
    nlinarith [norm_nonneg s, hnormsq, hv]

  have hW : ‖(X : ℂ) ^ s - 1‖ ≤ 2 * Real.sqrt X := by
    have hcpow : ‖(X : ℂ) ^ s‖ = Real.sqrt X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, hsre, Real.sqrt_eq_rpow]
    calc ‖(X : ℂ) ^ s - 1‖ ≤ ‖(X : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.sqrt X + 1 := by rw [hcpow, norm_one]
      _ ≤ 2 * Real.sqrt X := by linarith
  have husqrt : 1 + |τ| ≤ Real.sqrt 5 * ‖s‖ := by
    have hsq : (1 + |τ|) ^ 2 ≤ (Real.sqrt 5 * ‖s‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hnormsq]
      exact hq
    nlinarith [hsq, hu.le, mul_nonneg hsqrt5nn hspos.le]

  have hPiX : PiX X τ = 1 / (2 * Real.pi * (1 / 4 + τ ^ 2))
      + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re := by
    simp only [PiX, hs]

  have hAu : |1 / (2 * Real.pi * (1 / 4 + τ ^ 2))| * (1 + |τ|) ≤ 5 / (2 * Real.pi) := by
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hu5v : 1 + |τ| ≤ 5 * (1 / 4 + τ ^ 2) := by nlinarith [hq, hu1]
    nlinarith [mul_nonneg hπ0.le (sub_nonneg.mpr hu5v)]
  have hBu : |(1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
      ≤ 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := by
    have hrew : |(((X : ℂ) ^ s - 1) / s).re| ≤ ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := by
      calc |(((X : ℂ) ^ s - 1) / s).re| ≤ ‖((X : ℂ) ^ s - 1) / s‖ :=
            Complex.abs_re_le_norm _
        _ = ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := norm_div _ _
    have hcore : |(((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
        ≤ 2 * Real.sqrt X * Real.sqrt 5 := by
      calc |(((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
          ≤ (‖(X : ℂ) ^ s - 1‖ / ‖s‖) * (1 + |τ|) :=
            mul_le_mul_of_nonneg_right hrew hu.le
        _ ≤ (‖(X : ℂ) ^ s - 1‖ / ‖s‖) * (Real.sqrt 5 * ‖s‖) := by
            have hfrac : (0 : ℝ) ≤ ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := by positivity
            exact mul_le_mul_of_nonneg_left husqrt hfrac
        _ = ‖(X : ℂ) ^ s - 1‖ * Real.sqrt 5 := by
            field_simp
        _ ≤ (2 * Real.sqrt X) * Real.sqrt 5 :=
            mul_le_mul_of_nonneg_right hW hsqrt5nn
        _ = 2 * Real.sqrt X * Real.sqrt 5 := by ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi), mul_assoc]
    calc 1 / Real.pi * (|(((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|))
        ≤ 1 / Real.pi * (2 * Real.sqrt X * Real.sqrt 5) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := by ring

  have hconst : 5 / (2 * Real.pi) + 2 * Real.sqrt 5 * Real.sqrt X / Real.pi
      ≤ 3 * Real.sqrt X := by
    have hinv : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hπ0.ne'
    have hinvpos : (0 : ℝ) < Real.pi⁻¹ := by positivity
    have hinv3 : Real.pi⁻¹ ≤ 1 / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      nlinarith [hinv, hπ]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e2 : (2 * Real.pi)⁻¹ = 2⁻¹ * Real.pi⁻¹ := by
      rw [mul_inv]
    rw [e2]
    nlinarith [hsqrt5, hsX, hinv3, hinvpos, hsX0,
      mul_nonneg hinvpos.le hsX0.le, mul_le_mul_of_nonneg_right hinv3 hsX0.le]

  rw [le_div_iff₀ hu, hPiX]
  calc |1 / (2 * Real.pi * (1 / 4 + τ ^ 2))
        + 1 / Real.pi * (((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
      ≤ (|1 / (2 * Real.pi * (1 / 4 + τ ^ 2))|
        + |1 / Real.pi * (((X : ℂ) ^ s - 1) / s).re|) * (1 + |τ|) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hu.le
    _ = |1 / (2 * Real.pi * (1 / 4 + τ ^ 2))| * (1 + |τ|)
        + |1 / Real.pi * (((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|) := by ring
    _ ≤ 5 / (2 * Real.pi) + 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := add_le_add hAu hBu
    _ ≤ 3 * Real.sqrt X := hconst

theorem PiX_continuous {X : ℝ} (hX : 0 < X) : Continuous (PiX X) := by
  have hXc0 : (X : ℂ) ≠ 0 := by
    exact_mod_cast hX.ne'
  have hscont : Continuous fun τ : ℝ => (1 / 2 + Complex.I * (τ : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hsne : ∀ τ : ℝ, (1 / 2 + Complex.I * (τ : ℂ)) ≠ 0 := by
    intro τ h
    have hre := congrArg Complex.re h
    simp at hre
  unfold PiX
  simp only []
  refine Continuous.add ?_ ?_
  · refine Continuous.div continuous_const ?_ fun τ => ?_
    · exact continuous_const.mul (continuous_const.add (continuous_pow 2))
    · positivity
  · refine continuous_const.mul (Complex.continuous_re.comp ?_)
    refine Continuous.div ?_ hscont hsne
    exact (hscont.const_cpow (Or.inl hXc0)).sub continuous_const


end Zeta23
end

section
noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

structure Setting where
  T : ℝ
  lam : ℝ
  w : ℝ

namespace Setting
variable (p : Setting)

abbrev l : ℝ := Zeta23.l p.T

def L : ℝ := p.lam * Zeta23.l p.T

def X : ℝ := Real.exp p.L

def h : ℝ := 2 * Real.pi / p.L

def tau (k : ℤ) : ℝ := p.T + k * p.h

end Setting

def acoef (n : ℕ) : ℝ := (Λ n : ℝ) / Real.sqrt n

def ycoef (n : ℕ) : ℝ := Real.log n

def primeRange (X : ℝ) : Finset ℕ := Finset.Ioc 0 ⌊X⌋₊

lemma PX_eq (X τ : ℝ) :
    Zeta23.PX X τ = -(1 / Real.pi) * ∑ n ∈ primeRange X, acoef n * Real.cos (τ * ycoef n) := rfl

structure LocalFun where

  phiHat : ℝ → ℝ

  Phi : ℝ → ℝ

  Aphi : ℝ → ℝ

  g : ℝ → ℝ

  a : ℝ

  b : ℝ

variable (p : Setting) (F : LocalFun)

def Mform (Φ : ℝ → ℝ) (T : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ q in (Set.Icc T (2 * T)) ×ˢ (Set.Icc T (2 * T)), (Φ (q.1 - q.2)) ^ 2 * u₁ q.1 * u₂ q.2

end PrimeSide
end Zeta23

end
end

section
noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

def psiA (cϱ : ℝ) (p : Setting) (r : ℝ) : ℝ :=
  if r = 0 then p.L else min p.L (min (2 / |r|) (cϱ / (p.w * r ^ 2)))

section MformLemmas
variable {Φ : ℝ → ℝ} {T : ℝ}

lemma Mform_integrableOn (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) :
    IntegrableOn (fun q : ℝ × ℝ => (Φ (q.1 - q.2)) ^ 2 * u q.1 * v q.2)
      ((Set.Icc T (2 * T)) ×ˢ (Set.Icc T (2 * T))) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply Continuous.continuousOn
  fun_prop

end MformLemmas


section Regime
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}

lemma Setting.X_pos (p : Setting) : 0 < p.X := Real.exp_pos _

lemma Setting.le_l_of_T {p : Setting} {l₀ : ℝ} (hT : 2 * π * Real.exp l₀ ≤ p.T) : l₀ ≤ p.l := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h : Real.exp l₀ ≤ p.T / (2 * π) := by rw [le_div_iff₀ h2π]; linarith
  calc l₀ = Real.log (Real.exp l₀) := (Real.log_exp _).symm
    _ ≤ Real.log (p.T / (2 * π)) := Real.log_le_log (Real.exp_pos _) h
    _ = p.l := rfl

lemma Setting.le_X_of_T {p : Setting} (hlam : 0 < p.lam) {x₀ : ℝ}
    (hT : 2 * π * Real.exp (|x₀| / p.lam) ≤ p.T) : x₀ ≤ p.X := by
  have hl : |x₀| / p.lam ≤ p.l := Setting.le_l_of_T hT
  have h1 : |x₀| ≤ p.lam * p.l := by rwa [div_le_iff₀' hlam] at hl
  calc x₀ ≤ |x₀| := le_abs_self _
    _ ≤ p.lam * p.l := h1
    _ ≤ Real.exp (p.lam * p.l) := by linarith [Real.add_one_le_exp (p.lam * p.l)]
    _ = p.X := rfl

structure LocalHypsCore (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where

  four_le_cϱ : 4 ≤ cϱ

  lam_pos : 0 < p.lam
  lam_le_one : p.lam ≤ 1

  one_le_w : 1 ≤ p.w
  w_le : p.w ≤ p.L / 8

  one_le_l : 1 ≤ p.l

  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r, F.phiHat (-r) = F.phiHat r

  phiHat_le_L : ∀ r, |F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r, |F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r, |F.phiHat r| * r ^ 2 ≤ cϱ / p.w

  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2 * |r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r, F.phiHat r ^ 2 * |r| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))

  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2 * r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r, F.phiHat r ^ 2 * r ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2

  phiHat_sq_integral : ∫ r, F.phiHat r ^ 2 = 2 * π * F.a * p.L

  phiHat_sq_fourier : ∀ y, ∫ r, F.phiHat r ^ 2 * Real.cos (r * y) = 2 * π * F.Aphi y

  g_nonneg : ∀ y, 0 ≤ F.g y
  g_le_Aphi : ∀ y, F.g y ≤ F.Aphi y
  Aphi_le : ∀ y, F.Aphi y ≤ max (p.L - |y|) 0

  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r, F.Phi (-r) = F.Phi r

  Phi_le_L : ∀ r, |F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r, |F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r, |F.Phi r| * r ^ 2 ≤ cϱ / p.w

  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2 * |x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x, F.Phi x ^ 2 * |x| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))

  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2 * x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x, F.Phi x ^ 2 * x ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2

  Phi_zero : F.Phi 0 = F.a * p.L

  Phi_sq_integral : ∫ x, F.Phi x ^ 2 = 2 * π * F.b * p.L

  Phi_sq_fourier : ∀ y, ∫ x, F.Phi x ^ 2 * Real.cos (x * y) = 2 * π * F.g y

  poisson : ∀ τ τ', HasSum (fun k : ℤ => F.phiHat (τ - p.tau k) * F.phiHat (τ' - p.tau k))
    (p.L * F.Phi (τ - τ'))

  b_ge_half : 1 / 2 ≤ F.b
  b_le_a : F.b ≤ F.a
  a_le_one : F.a ≤ 1

  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0, psiA cϱ p r ≤ 4 + 2 * Real.log (cϱ * p.L / (4 * p.w))
  integral_psi_sq_le : ∫ r, psiA cϱ p r ^ 2 ≤ 8 * p.L

  phiHat_le_psi : ∀ r, |F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r, |F.Phi r| ≤ psiA cϱ p r

  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ, |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / (1 + |τ|)

def EventuallyAtCore (cϱ lam : ℝ) (P : Setting → LocalFun → Prop) : Prop :=
  ∃ T₀ : ℝ, ∀ (p : Setting) (F : LocalFun), p.lam = lam → T₀ ≤ p.T → LocalHypsCore cϱ p F → P p F

lemma LocalHypsCore.eight_le_L (hF : LocalHypsCore cϱ p F) : 8 ≤ p.L := by
  linarith [hF.one_le_w, hF.w_le]

lemma LocalHypsCore.L_pos (hF : LocalHypsCore cϱ p F) : 0 < p.L := by
  linarith [hF.eight_le_L]

lemma LocalHypsCore.integral_Phi_sq_le (hF : LocalHypsCore cϱ p F) :
    ∫ x, F.Phi x ^ 2 ≤ 2 * π * p.L := by
  rw [hF.Phi_sq_integral]
  have hb1 : F.b ≤ 1 := hF.b_le_a.trans hF.a_le_one
  have hL := hF.L_pos
  calc 2 * π * F.b * p.L = (2 * π * p.L) * F.b := by ring
    _ ≤ (2 * π * p.L) * 1 := by gcongr
    _ = 2 * π * p.L := mul_one _

end Regime



end PrimeSide
end Zeta23

end
end

section
noncomputable section

open Real Filter Asymptotics Topology

namespace Zeta23

namespace EvBound

lemma mono_right' {f g g' : ℝ → ℝ} (h : EvBound f g) {c : ℝ} (hc : 0 < c)
    (hgg' : ∀ᶠ T in atTop, g T ≤ c * g' T) : EvBound f g' := by
  obtain ⟨C, hC, T₀, hT⟩ := h
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hgg'
  refine ⟨C * c, mul_pos hC hc, max T₀ T₁, fun T hT' => (hT T (le_of_max_le_left hT')).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT₁ T (le_of_max_le_right hT')) hC.le

lemma of_eventually_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in atTop, |f T| ≤ c * g T) : EvBound f g := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h
  exact ⟨c, hc, T₀, hT₀⟩

lemma eventually_le {f g : ℝ → ℝ} (h : EvBound f g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, |f T| ≤ C * g T := by
  obtain ⟨C, hC, T₀, hT⟩ := h
  exact ⟨C, hC, eventually_atTop.mpr ⟨T₀, hT⟩⟩

lemma add {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T + f₂ T) g := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁.eventually_le
  obtain ⟨C₂, hC₂, h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁, h₂] with T a b
  calc |f₁ T + f₂ T| ≤ |f₁ T| + |f₂ T| := abs_add_le _ _
    _ ≤ C₁ * g T + C₂ * g T := add_le_add a b
    _ = (C₁ + C₂) * g T := by ring

lemma const_mul {f g : ℝ → ℝ} (h : EvBound f g) (c : ℝ) :
    EvBound (fun T => c * f T) g := by
  obtain ⟨C, hC, h⟩ := h.eventually_le
  refine of_eventually_le (mul_pos (by positivity : (0:ℝ) < |c| + 1) hC) ?_
  filter_upwards [h, h.mono (fun T hT => (abs_nonneg _).trans hT)] with T a b
  rw [abs_mul, mul_assoc]
  calc |c| * |f T| ≤ |c| * (C * g T) := mul_le_mul_of_nonneg_left a (abs_nonneg c)
    _ ≤ (|c| + 1) * (C * g T) := by nlinarith

lemma of_abs_le {f f' g : ℝ → ℝ} (h : EvBound f g) (h' : ∀ᶠ T in atTop, |f' T| ≤ |f T|) :
    EvBound f' g := by
  obtain ⟨C, hC, h⟩ := h.eventually_le
  refine of_eventually_le hC ?_
  filter_upwards [h, h'] with T a b using b.trans a

lemma congr_left {f f' g : ℝ → ℝ} (h : EvBound f g) (h' : ∀ᶠ T in atTop, f' T = f T) :
    EvBound f' g := h.of_abs_le (h'.mono fun T hT => by rw [hT])

end EvBound

namespace PaperParams

lemma l_tendsto_atTop : Tendsto l atTop atTop := by
  unfold l
  exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))

lemma ell1_eq (T : ℝ) : ell1 T = l T + (2 * Real.log 2 - 1) := by unfold ell1; ring

lemma two_log_two_sub_one_pos : 0 < 2 * Real.log 2 - 1 := by
  have := Real.log_two_gt_d9
  linarith

lemma l_lt_ell1 (T : ℝ) : l T < ell1 T := by
  rw [ell1_eq]; linarith [two_log_two_sub_one_pos]

variable (P : Params)

lemma X_pos (T : ℝ) : 0 < P.X T := Real.exp_pos _

lemma X_eq_rpow {T : ℝ} (hT : 0 < T) : P.X T = (T / (2 * π)) ^ P.lam := by
  unfold Params.X Params.L l
  rw [Real.rpow_def_of_pos (div_pos hT (by positivity)), mul_comm]

lemma L_tendsto_atTop (hP : 0 < P.lam) : Tendsto P.L atTop atTop := by
  unfold Params.L
  exact l_tendsto_atTop.const_mul_atTop hP

lemma log_l_tendsto_atTop : Tendsto (fun T => Real.log (l T)) atTop atTop :=
  Real.tendsto_log_atTop.comp l_tendsto_atTop

lemma eventually_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ l T := l_tendsto_atTop.eventually_ge_atTop c

lemma eventually_log_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ Real.log (l T) :=
  log_l_tendsto_atTop.eventually_ge_atTop c

lemma eventually_L_ge (hlam : 0 < P.lam) (c : ℝ) : ∀ᶠ T in atTop, c ≤ P.L T :=
  (L_tendsto_atTop P hlam).eventually_ge_atTop c

lemma l_le_ell1 (T : ℝ) : l T ≤ ell1 T := (l_lt_ell1 T).le

lemma L_le_l (hlam1 : P.lam ≤ 1) {T : ℝ} (hl : 0 ≤ l T) : P.L T ≤ l T := by
  unfold Params.L; nlinarith

lemma sqrt_X_eq {T : ℝ} (hT : 0 < T) : Real.sqrt (P.X T) = (T / (2 * π)) ^ (P.lam / 2) := by
  rw [X_eq_rpow P hT, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

lemma sqrt_X_le_rpow (hlam : 0 < P.lam) {T : ℝ} (hT : 0 < T) :
    Real.sqrt (P.X T) ≤ T ^ (P.lam / 2) := by
  rw [sqrt_X_eq P hT]
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  rw [div_le_iff₀ (by positivity)]
  have := Real.pi_gt_three
  nlinarith

lemma eventually_X_le_T (_hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) : ∀ᶠ T in atTop, P.X T ≤ T := by
  filter_upwards [eventually_ge_atTop (2 * π)] with T hT
  have hπ := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  rw [X_eq_rpow P hT0]
  have h1 : 1 ≤ T / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc (T / (2 * π)) ^ P.lam ≤ (T / (2 * π)) ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hlam1
    _ = T / (2 * π) := Real.rpow_one _
    _ ≤ T := by rw [div_le_iff₀ (by positivity)]; nlinarith

lemma eventually_one_le_X (hlam : 0 < P.lam) : ∀ᶠ T in atTop, 1 ≤ P.X T := by
  filter_upwards [eventually_L_ge P hlam 0] with T hL
  simpa [Params.X] using Real.one_le_exp hL

lemma rpow_half_sub_one_mul {T : ℝ} (hT : 0 < T) (s : ℝ) : T ^ (s - 1) * T = T ^ s := by
  rw [Real.rpow_sub_one hT.ne', div_mul_cancel₀ _ hT.ne']

variable {P}

lemma calE_summands_nonneg (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, 0 ≤ P.w / P.L T ∧
      0 ≤ (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) ∧ 0 ≤ T ^ (P.lam / 2 - 1) := by
  filter_upwards [(L_tendsto_atTop P hlam).eventually_ge_atTop 0,
    l_tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop (0:ℝ)] with T hL hl hT
  refine ⟨div_nonneg hw hL, div_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (X_pos P T).le)
    (Real.log_nonneg hl)) (mul_nonneg hT (by linarith)), Real.rpow_nonneg hT _⟩

lemma calE_ge_w_div_L (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, P.w / P.L T ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨_, h2, h3⟩
  unfold Params.calE; linarith

lemma calE_ge_rpow (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, T ^ (P.lam / 2 - 1) ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨h1, h2, _⟩
  unfold Params.calE; linarith

lemma calE_ge_mid (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨h1, _, h3⟩
  unfold Params.calE; linarith

lemma calE_nonneg_eventually (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, 0 ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨h1, h2, h3⟩
  unfold Params.calE; linarith

theorem calE_tendsto_zero (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw : 0 ≤ P.w) :
    Tendsto P.calE atTop (𝓝 0) := by

  have h1 : Tendsto (fun T => P.w / P.L T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (L_tendsto_atTop P hlam)

  have h3 : Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
    have : P.lam / 2 - 1 = -(1 - P.lam / 2) := by ring
    rw [this]; exact tendsto_rpow_neg_atTop (by linarith)

  have h2a : Tendsto (fun T => l T ^ 2 / T) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop (2 * π) 0 2 (by positivity)).comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 2 * π by positivity))
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [Function.comp, l, id, add_zero]
    rw [mul_div_cancel₀ _ (by positivity)]

  have h2b : Tendsto (fun T => Real.log (l T) / l T) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp l_tendsto_atTop
    simpa [Function.comp_def] using this
  have hsum : Tendsto (fun T => P.w / P.L T + (l T ^ 2 / T + Real.log (l T) / l T)
      + T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
    simpa using (h1.add (h2a.add h2b)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (calE_nonneg_eventually hlam hw) ?_
  filter_upwards [eventually_l_ge 1, eventually_X_le_T P hlam hlam1, eventually_ge_atTop 1]
    with T hl hXT hT
  unfold Params.calE
  have hlog0 : 0 ≤ Real.log (l T) := Real.log_nonneg hl
  have hlogle : Real.log (l T) ≤ l T := Real.log_le_self (by linarith)
  have hX0 : 0 ≤ P.X T := (X_pos P T).le
  have hl0 : 0 < l T := by linarith only [hl]
  have hT0 : 0 < T := by linarith only [hT]
  have e1 : l T ^ 2 * Real.log (l T) / (T * l T) ≤ l T ^ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith only [hlogle, mul_nonneg (sq_nonneg (l T)) hT0.le]
  have e2 : P.X T * Real.log (l T) / (T * l T) ≤ Real.log (l T) / l T := by
    rw [div_le_div_iff₀ (by positivity) hl0]
    nlinarith only [hXT, mul_nonneg hlog0 hl0.le]
  have e3 : (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T)
      = l T ^ 2 * Real.log (l T) / (T * l T) + P.X T * Real.log (l T) / (T * l T) := by ring
  linarith only [e1, e2, e3]

end PaperParams

namespace PrimeSide

open PaperParams

structure Data (P : Params) where

  aT : ℝ → ℝ

  bT : ℝ → ℝ

  trG : ℝ → ℝ

  trG2 : ℝ → ℝ

  Ncnt : ℝ → ℝ

  Mtot : ℝ → ℝ

  Mmumu : ℝ → ℝ

  MPP : ℝ → ℝ

  MmuP : ℝ → ℝ

  MmuPi : ℝ → ℝ

  MPPi : ℝ → ℝ

  MPiPi : ℝ → ℝ

  intMu2 : ℝ → ℝ

  sumL2g : ℝ → ℝ

variable {P : Params} (D : Data P)


end PrimeSide

end Zeta23

end
end

section
noncomputable section

open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace Zeta23

namespace Params
variable (P : Params) (T : ℝ)

def toSetting : PrimeSide.Setting := ⟨T, P.lam, P.w⟩

@[simp] lemma toSetting_T : (P.toSetting T).T = T := rfl
@[simp] lemma toSetting_lam : (P.toSetting T).lam = P.lam := rfl
@[simp] lemma toSetting_w : (P.toSetting T).w = P.w := rfl
@[simp] lemma toSetting_L : (P.toSetting T).L = P.L T := rfl
@[simp] lemma toSetting_X : (P.toSetting T).X = P.X T := rfl
@[simp] lemma toSetting_l : (P.toSetting T).l = l T := rfl

end Params


end Zeta23

end
end

section
noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction ComplexConjugate

namespace Zeta23
namespace PrimeSide

section Basics

lemma one_le_of_mem_primeRange {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) : 1 ≤ n :=
  (Finset.mem_Ioc.mp hn).1

lemma acoef_nonneg (n : ℕ) : 0 ≤ acoef n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

lemma acoef_sq (n : ℕ) : acoef n ^ 2 = (Λ n : ℝ) ^ 2 / n := by
  unfold acoef; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

lemma acoef_sq_mul_two_mul {n : ℕ} (hn : 1 ≤ n) : acoef n ^ 2 * (2 * n) = 2 * (Λ n : ℝ) ^ 2 := by
  rw [acoef_sq]
  have : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

lemma acoef_one : acoef 1 = 0 := by simp [acoef, ArithmeticFunction.vonMangoldt_apply_one]

lemma acoef_eq_zero_or_two_le {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) :
    acoef n = 0 ∨ 2 ≤ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · left
    have : n = 1 := by have := one_le_of_mem_primeRange hn; omega
    subst this; exact acoef_one
  · exact Or.inr h

end Basics

section Shear
variable {Φ : ℝ → ℝ} {T : ℝ}

def shearHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma measurePreserving_shear :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) volume volume := by
  have := measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)
  rwa [← Measure.volume_eq_prod] at this

def Ix (T x : ℝ) : Set ℝ := Icc (max (T - x) T) (min (2 * T - x) (2 * T))

lemma measurableSet_Ix (T x : ℝ) : MeasurableSet (Ix T x) := by
  unfold Ix; exact measurableSet_Icc

lemma mem_Ix {T x τ' : ℝ} : τ' ∈ Ix T x ↔ x + τ' ∈ Icc T (2 * T) ∧ τ' ∈ Icc T (2 * T) := by
  simp only [Ix, Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h2, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, h3⟩, by linarith, h4⟩

lemma sqIntegral_shear (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ q in Icc T (2 * T) ×ˢ Icc T (2 * T), Φ (q.1 - q.2) ^ 2 * G q
      = ∫ x, Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ') := by
  set S := Icc T (2 * T) with hS
  have hSm : MeasurableSet (S ×ˢ S) := measurableSet_Icc.prod measurableSet_Icc
  set f : ℝ × ℝ → ℝ := fun q => Φ (q.1 - q.2) ^ 2 * G q with hf
  have hfint : IntegrableOn f (S ×ˢ S) := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn; fun_prop
  have hind : Integrable ((S ×ˢ S).indicator f) := (integrable_indicator_iff hSm).mpr hfint
  have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) :=
    shearHomeo.measurableEmbedding
  have hcomp : Integrable (fun z : ℝ × ℝ => (S ×ˢ S).indicator f (z.1 + z.2, z.2))
      (volume.prod volume) := by
    have := (measurePreserving_shear.integrable_comp_emb hemb).mpr hind
    rwa [Measure.volume_eq_prod] at this

  have hpt : ∀ x τ', (S ×ˢ S).indicator f (x + τ', τ')
      = (Ix T x).indicator (fun τ' => Φ x ^ 2 * G (x + τ', τ')) τ' := by
    intro x τ'
    by_cases h : τ' ∈ Ix T x
    · have h' : (x + τ', τ') ∈ S ×ˢ S := Set.mk_mem_prod (mem_Ix.mp h).1 (mem_Ix.mp h).2
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h, hf]
      simp
    · have h' : (x + τ', τ') ∉ S ×ˢ S := fun hh => h (mem_Ix.mpr ⟨hh.1, hh.2⟩)
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  calc ∫ q in S ×ˢ S, f q
      = ∫ q, (S ×ˢ S).indicator f q := (integral_indicator hSm).symm
    _ = ∫ z : ℝ × ℝ, (S ×ˢ S).indicator f (z.1 + z.2, z.2) :=
        (measurePreserving_shear.integral_comp hemb _).symm
    _ = ∫ x, ∫ τ', (S ×ˢ S).indicator f (x + τ', τ') := by
        rw [Measure.volume_eq_prod, integral_prod _ hcomp]
    _ = ∫ x, Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ') := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp_rw [hpt x]
        rw [integral_indicator (measurableSet_Ix T x), integral_const_mul]

lemma Ix_eq_empty (_hT : 0 ≤ T) {x : ℝ} (hx : T < |x|) : Ix T x = ∅ := by
  unfold Ix
  apply Set.Icc_eq_empty
  intro hle
  have h1 : T - x ≤ 2 * T := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
  have h2 : T ≤ 2 * T - x := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx; linarith
  · rw [abs_of_neg h] at hx; linarith

lemma Ix_le (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) :
    max (T - x) T ≤ min (2 * T - x) (2 * T) := by
  rw [abs_le] at hx
  simp only [max_le_iff, le_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma Ix_length {x : ℝ} :
    min (2 * T - x) (2 * T) - max (T - x) T = T - |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_neg h, min_eq_right (by linarith), max_eq_left (by linarith)]; ring

end Shear

section CosIntegral

lemma cos_mul_cos_eq (A B : ℝ) :
    Real.cos A * Real.cos B = (Real.cos (A - B) + Real.cos (A + B)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

def Jker (θ c α β : ℝ) : ℝ :=
  if θ = 0 then (β - α) * Real.cos c else (Real.sin (θ * β + c) - Real.sin (θ * α + c)) / θ

lemma intervalIntegral_cos_linear {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) :
    ∫ t in α..β, Real.cos (θ * t + c) = (Real.sin (θ * β + c) - Real.sin (θ * α + c)) / θ := by
  rw [intervalIntegral.integral_comp_mul_add (fun t => Real.cos t) hθ c, integral_cos,
    smul_eq_mul, inv_mul_eq_div]

lemma intervalIntegral_cos_linear_eq_Jker (θ c α β : ℝ) :
    ∫ t in α..β, Real.cos (θ * t + c) = Jker θ c α β := by
  unfold Jker
  split_ifs with hθ
  · subst hθ; simp [intervalIntegral.integral_const]
  · exact intervalIntegral_cos_linear hθ c α β

lemma Jker_zero (c α β : ℝ) : Jker 0 c α β = (β - α) * Real.cos c := by simp [Jker]

lemma Jker_of_ne {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) :
    Jker θ c α β = (Real.sin (θ * β + c) - Real.sin (θ * α + c)) / θ := by simp [Jker, hθ]

lemma abs_Jker_le {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) : |Jker θ c α β| ≤ 2 / |θ| := by
  rw [Jker_of_ne hθ, abs_div]
  gcongr
  calc |Real.sin (θ * β + c) - Real.sin (θ * α + c)|
      ≤ |Real.sin (θ * β + c)| + |Real.sin (θ * α + c)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

lemma continuous_Jker_offset (θ y T : ℝ) :
    Continuous fun x : ℝ => Jker θ (x * y) (max (T - x) T) (min (2 * T - x) (2 * T)) := by
  by_cases hθ : θ = 0
  · simp only [Jker, hθ, if_true]; fun_prop
  · simp only [Jker, hθ, if_false]; fun_prop

variable {T : ℝ}

lemma inner_cos_cos (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) (y y' : ℝ) :
    ∫ τ' in Ix T x, Real.cos ((x + τ') * y) * Real.cos (τ' * y')
      = (Jker (y - y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))
          + Jker (y + y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))) / 2 := by
  have hle := Ix_le hT hx
  unfold Ix
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral_cos_linear_eq_Jker, ← intervalIntegral_cos_linear_eq_Jker,
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  rw [cos_mul_cos_eq]
  congr 2 <;> (congr 1; ring)

end CosIntegral

section PairDecomp
variable {Φ : ℝ → ℝ} {T : ℝ}

def JmK (T y y' x : ℝ) : ℝ := Jker (y - y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))

def JpK (T y y' x : ℝ) : ℝ := Jker (y + y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))

lemma continuous_JmK (T y y' : ℝ) : Continuous (JmK T y y') := by
  unfold JmK; exact continuous_Jker_offset _ _ _
lemma continuous_JpK (T y y' : ℝ) : Continuous (JpK T y y') := by
  unfold JpK; exact continuous_Jker_offset _ _ _

def Aminus (Φ : ℝ → ℝ) (T y y' : ℝ) : ℝ := ∫ x in Icc (-T) T, Φ x ^ 2 * JmK T y y' x
def Aplus (Φ : ℝ → ℝ) (T y y' : ℝ) : ℝ := ∫ x in Icc (-T) T, Φ x ^ 2 * JpK T y y' x

lemma not_mem_Icc_neg {x : ℝ} (hx : x ∉ Icc (-T) T) : T < |x| := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · rcases lt_or_ge x 0 with hx0 | hx0
    · rw [abs_of_neg hx0]; linarith
    · rw [abs_of_nonneg hx0]; linarith
  · exact lt_of_lt_of_le h (le_abs_self x)

lemma Mform_cos_cos (hT : 0 ≤ T) (hΦ : Continuous Φ) (y y' : ℝ) :
    Mform Φ T (fun τ => Real.cos (τ * y)) (fun τ => Real.cos (τ * y'))
      = (Aminus Φ T y y' + Aplus Φ T y y') / 2 := by
  unfold Mform Aminus Aplus
  have h1 : (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * y) * Real.cos (q.2 * y'))
      = fun q => Φ (q.1 - q.2) ^ 2 *
          (fun q : ℝ × ℝ => Real.cos (q.1 * y) * Real.cos (q.2 * y')) q := by
    funext q; ring
  rw [h1, sqIntegral_shear hΦ (by fun_prop)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-T) T) ?zero]
  case zero =>
    intro x hx
    rw [Ix_eq_empty hT (not_mem_Icc_neg hx)]; simp
  have h2 : ∀ x ∈ Icc (-T) T,
      Φ x ^ 2 * ∫ τ' in Ix T x, Real.cos ((x + τ') * y) * Real.cos (τ' * y')
        = (Φ x ^ 2 * JmK T y y' x + Φ x ^ 2 * JpK T y y' x) / 2 := by
    intro x hx
    rw [inner_cos_cos hT (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)]
    unfold JmK JpK; ring
  rw [setIntegral_congr_fun measurableSet_Icc h2, integral_div, integral_add]
  · exact ((hΦ.pow 2).mul (continuous_JmK T y y')).integrableOn_Icc
  · exact ((hΦ.pow 2).mul (continuous_JpK T y y')).integrableOn_Icc

lemma JmK_diag (T y x : ℝ) : JmK T y y x = (T - |x|) * Real.cos (x * y) := by
  unfold JmK; rw [sub_self, Jker_zero, Ix_length]

lemma abs_Aminus_diag_sub_le (hT : 0 ≤ T) (hΦ : Continuous Φ)
    (hΦ2 : Integrable fun x => Φ x ^ 2) (hΦabs : Integrable fun x => Φ x ^ 2 * |x|) (y : ℝ) :
    |Aminus Φ T y y - T * ∫ x, Φ x ^ 2 * Real.cos (x * y)| ≤ ∫ x, Φ x ^ 2 * |x| := by
  unfold Aminus
  simp_rw [JmK_diag]
  set f : ℝ → ℝ := fun x => Φ x ^ 2 * ((T - |x|) * Real.cos (x * y)) with hf
  have hA : Integrable ((Icc (-T) T).indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous f).integrableOn_Icc)
  have hB : Integrable fun x => T * (Φ x ^ 2 * Real.cos (x * y)) := by
    refine (hΦ2.mul_bdd (c := 1) (by fun_prop) ?_).const_mul T
    exact Filter.Eventually.of_forall fun x => by
      simpa using Real.abs_cos_le_one (x * y)
  rw [← integral_indicator measurableSet_Icc, ← integral_const_mul, ← integral_sub hA hB]
  calc |∫ x, ((Icc (-T) T).indicator f x - T * (Φ x ^ 2 * Real.cos (x * y)))|
      ≤ ∫ x, |(Icc (-T) T).indicator f x - T * (Φ x ^ 2 * Real.cos (x * y))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, Φ x ^ 2 * |x| := by
        apply integral_mono (hA.sub hB).abs hΦabs
        intro x
        change |(Icc (-T) T).indicator f x - T * (Φ x ^ 2 * Real.cos (x * y))| ≤ Φ x ^ 2 * |x|
        have hc := Real.abs_cos_le_one (x * y)
        have hΦ0 : 0 ≤ Φ x ^ 2 := sq_nonneg _
        by_cases hx : x ∈ Icc (-T) T
        · rw [Set.indicator_of_mem hx, hf]
          simp only
          have : |x| ≤ T := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
          calc |Φ x ^ 2 * ((T - |x|) * Real.cos (x * y)) - T * (Φ x ^ 2 * Real.cos (x * y))|
              = Φ x ^ 2 * |x| * |Real.cos (x * y)| := by
                rw [show Φ x ^ 2 * ((T - |x|) * Real.cos (x * y)) - T * (Φ x ^ 2 * Real.cos (x * y))
                    = -(Φ x ^ 2 * |x| * Real.cos (x * y)) by ring, abs_neg, abs_mul, abs_mul,
                  abs_of_nonneg hΦ0, abs_abs]
            _ ≤ Φ x ^ 2 * |x| * 1 := by gcongr
            _ = Φ x ^ 2 * |x| := mul_one _
        · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hT,
            abs_of_nonneg hΦ0]
          have : T < |x| := not_mem_Icc_neg hx
          calc T * (Φ x ^ 2 * |Real.cos (x * y)|) ≤ |x| * (Φ x ^ 2 * 1) := by gcongr
            _ = Φ x ^ 2 * |x| := by ring

lemma abs_Aplus_le (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) {y y' : ℝ}
    (hyy : 0 < y + y') :
    |Aplus Φ T y y'| ≤ 2 / (y + y') * ∫ x, Φ x ^ 2 := by
  unfold Aplus
  have hne : y + y' ≠ 0 := hyy.ne'
  have hint : IntegrableOn (fun x => Φ x ^ 2 * JpK T y y' x) (Icc (-T) T) :=
    ((hΦ.pow 2).mul (continuous_JpK T y y')).integrableOn_Icc
  calc |∫ x in Icc (-T) T, Φ x ^ 2 * JpK T y y' x|
      ≤ ∫ x in Icc (-T) T, |Φ x ^ 2 * JpK T y y' x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Icc (-T) T, Φ x ^ 2 * (2 / (y + y')) := by
        apply setIntegral_mono_on hint.abs (hΦ2.integrableOn.mul_const _) measurableSet_Icc
        intro x _
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have := abs_Jker_le hne (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))
        rw [abs_of_pos hyy] at this
        exact this
    _ = 2 / (y + y') * ∫ x in Icc (-T) T, Φ x ^ 2 := by rw [integral_mul_const]; ring
    _ ≤ 2 / (y + y') * ∫ x, Φ x ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_le_integral hΦ2 (Filter.Eventually.of_forall fun x => sq_nonneg _)

def Cp (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (0:ℝ)..T, Φ x ^ 2 * Real.cos (x * y)
def Sp (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (0:ℝ)..T, Φ x ^ 2 * Real.sin (x * y)
def Cm (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (-T)..0, Φ x ^ 2 * Real.cos (x * y)
def Sm (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (-T)..0, Φ x ^ 2 * Real.sin (x * y)

lemma integral_sq_mul_sin_sub_sin (hΦ : Continuous Φ) (a b c₁ c₂ y y' : ℝ) :
    ∫ x in a..b, Φ x ^ 2 * (Real.sin (c₁ + x * y) - Real.sin (c₂ + x * y'))
      = (Real.sin c₁ * ∫ x in a..b, Φ x ^ 2 * Real.cos (x * y))
        + (Real.cos c₁ * ∫ x in a..b, Φ x ^ 2 * Real.sin (x * y))
        - ((Real.sin c₂ * ∫ x in a..b, Φ x ^ 2 * Real.cos (x * y'))
          + (Real.cos c₂ * ∫ x in a..b, Φ x ^ 2 * Real.sin (x * y'))) := by
  have e : ∀ x, Φ x ^ 2 * (Real.sin (c₁ + x * y) - Real.sin (c₂ + x * y'))
      = (Real.sin c₁ * (Φ x ^ 2 * Real.cos (x * y)) + Real.cos c₁ * (Φ x ^ 2 * Real.sin (x * y)))
        - (Real.sin c₂ * (Φ x ^ 2 * Real.cos (x * y'))
            + Real.cos c₂ * (Φ x ^ 2 * Real.sin (x * y'))) := by
    intro x; rw [Real.sin_add, Real.sin_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma sub_mul_Aminus_eq (hT : 0 ≤ T) (hΦ : Continuous Φ) {y y' : ℝ} (hθ : y - y' ≠ 0) :
    (y - y') * Aminus Φ T y y'
      = (Real.sin ((y - y') * (2 * T)) * Cm Φ T y + Real.cos ((y - y') * (2 * T)) * Sm Φ T y
          - (Real.sin ((y - y') * T) * Cm Φ T y' + Real.cos ((y - y') * T) * Sm Φ T y'))
        + (Real.sin ((y - y') * (2 * T)) * Cp Φ T y' + Real.cos ((y - y') * (2 * T)) * Sp Φ T y'
          - (Real.sin ((y - y') * T) * Cp Φ T y + Real.cos ((y - y') * T) * Sp Φ T y)) := by
  unfold Aminus Cm Sm Cp Sp
  have hcont : Continuous fun x => Φ x ^ 2 * ((y - y') * JmK T y y' x) := by
    have := continuous_JmK T y y'; fun_prop
  rw [← integral_const_mul]
  have e1 : ∀ x, (y - y') * (Φ x ^ 2 * JmK T y y' x) = Φ x ^ 2 * ((y - y') * JmK T y y' x) := by
    intro x; ring
  simp_rw [e1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]

  have hL : ∫ x in (-T)..0, Φ x ^ 2 * ((y - y') * JmK T y y' x)
      = ∫ x in (-T)..0, Φ x ^ 2 * (Real.sin ((y - y') * (2 * T) + x * y)
          - Real.sin ((y - y') * T + x * y')) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at hx
    simp only
    congr 1
    unfold JmK
    rw [max_eq_left (by linarith [hx.2]), min_eq_right (by linarith [hx.2]), Jker_of_ne hθ,
      mul_div_cancel₀ _ hθ]
    congr 1
    rw [show (y - y') * (T - x) + x * y = (y - y') * T + x * y' by ring]

  have hR : ∫ x in (0:ℝ)..T, Φ x ^ 2 * ((y - y') * JmK T y y' x)
      = ∫ x in (0:ℝ)..T, Φ x ^ 2 * (Real.sin ((y - y') * (2 * T) + x * y')
          - Real.sin ((y - y') * T + x * y)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    simp only
    congr 1
    unfold JmK
    rw [max_eq_right (by linarith [hx.1]), min_eq_left (by linarith [hx.1]), Jker_of_ne hθ,
      mul_div_cancel₀ _ hθ]
    congr 1
    rw [show (y - y') * (2 * T - x) + x * y = (y - y') * (2 * T) + x * y' by ring]
  rw [hL, hR, integral_sq_mul_sin_sub_sin hΦ, integral_sq_mul_sin_sub_sin hΦ]

lemma abs_halfMoment_le (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) {a b : ℝ}
    (hab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) :
    |∫ x in a..b, Φ x ^ 2 * g x| ≤ ∫ x, Φ x ^ 2 := by
  rw [intervalIntegral.integral_of_le hab]
  calc |∫ x in Ioc a b, Φ x ^ 2 * g x|
      ≤ ∫ x in Ioc a b, |Φ x ^ 2 * g x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioc a b, Φ x ^ 2 := by
        apply setIntegral_mono_on ?_ hΦ2.integrableOn measurableSet_Ioc
        · intro x _
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          calc Φ x ^ 2 * |g x| ≤ Φ x ^ 2 * 1 := by gcongr; exact hg1 x
            _ = Φ x ^ 2 := mul_one _
        · exact (((by fun_prop : Continuous fun x => Φ x ^ 2 * g x).integrableOn_Icc
            (a := a) (b := b)).mono_set Ioc_subset_Icc_self).abs
    _ ≤ ∫ x, Φ x ^ 2 :=
        setIntegral_le_integral hΦ2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)

lemma abs_Cp_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Cp Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 hT _ (by fun_prop) fun x => Real.abs_cos_le_one _
lemma abs_Sp_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Sp Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 hT _ (by fun_prop) fun x => Real.abs_sin_le_one _
lemma abs_Cm_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Cm Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 (by linarith) _ (by fun_prop) fun x => Real.abs_cos_le_one _
lemma abs_Sm_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Sm Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 (by linarith) _ (by fun_prop) fun x => Real.abs_sin_le_one _

end PairDecomp

section MVapply
variable {C : ℝ}

lemma inv_two_mul_le_abs_log_sub {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) :
    1 / (2 * (n:ℝ)) ≤ |Real.log n - Real.log m| := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hnm with h | h
  ·
    have hm1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    have hlog : 1 - ((m:ℝ) / n)⁻¹ ≤ Real.log ((m:ℝ) / n) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [inv_div, Real.log_div hm0.ne' hn0.ne'] at hlog
    have h2 : 1 / (2 * (n:ℝ)) ≤ (m - n) / m := by
      rw [div_le_div_iff₀ (by positivity) hm0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (by linarith : (0:ℝ) ≤ 2 * n - 1)]
    have h3 : ((m:ℝ) - n) / m = 1 - n / m := by field_simp
    rw [abs_sub_comm, abs_of_nonneg (by
      linarith [Real.log_le_log hn0 (by linarith : (n:ℝ) ≤ m)])]
    linarith
  ·
    have hm1 : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    have hlog : 1 - ((n:ℝ) / m)⁻¹ ≤ Real.log ((n:ℝ) / m) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [inv_div, Real.log_div hn0.ne' hm0.ne'] at hlog
    have h2 : 1 / (2 * (n:ℝ)) ≤ (n - m) / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]
      nlinarith
    have h3 : ((n:ℝ) - m) / n = 1 - m / n := by field_simp
    rw [abs_of_nonneg (by linarith [Real.log_le_log hm0 (by linarith : (m:ℝ) ≤ n)])]
    linarith

lemma MV_primeRange (hMV : Zeta23.MVHilbert C) (X : ℝ) (x z : ℕ → ℂ) :
    ‖∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))‖
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, ‖x n‖ ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, ‖z n‖ ^ 2 * (2 * n)) := by
  set S := primeRange X with hS
  have key := hMV S (fun r : S => Real.log ((r:ℕ):ℝ)) (fun r : S => 1 / (2 * ((r:ℕ):ℝ)))
    (fun r => x r) (fun r => z r) ?_ ?_ ?_
  · have e1 : (∑ r : S, ∑ s : S, if r = s then (0:ℂ) else
        x r * conj (z s) / ((Real.log ((r:ℕ):ℝ) - Real.log ((s:ℕ):ℝ) : ℝ) : ℂ))
        = ∑ n ∈ S, ∑ m ∈ S, (if n = m then (0:ℂ) else
            x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ)) := by
      simp_rw [Subtype.ext_iff]
      rw [Finset.sum_coe_sort S (fun n => ∑ s : S, if n = (s:ℕ) then (0:ℂ) else
            x n * conj (z s) / ((Real.log n - Real.log ((s:ℕ):ℝ) : ℝ) : ℂ))]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact Finset.sum_coe_sort S (fun m => if n = m then (0:ℂ) else
            x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))
    have e2 : ∀ (w : ℕ → ℂ), (∑ r : S, ‖w r‖ ^ 2 / (1 / (2 * ((r:ℕ):ℝ))))
        = ∑ n ∈ S, ‖w n‖ ^ 2 * (2 * n) := by
      intro w
      rw [Finset.sum_coe_sort S (fun n => ‖w n‖ ^ 2 / (1 / (2 * (n:ℝ))))]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [div_div_eq_mul_div, div_one]
    rw [e1, e2 x, e2 z] at key
    exact key
  · intro r s hrs
    apply Subtype.ext
    have hr : (0:ℝ) < ((r:ℕ):ℝ) := by exact_mod_cast one_le_of_mem_primeRange r.2
    have hs : (0:ℝ) < ((s:ℕ):ℝ) := by exact_mod_cast one_le_of_mem_primeRange s.2
    have : ((r:ℕ):ℝ) = ((s:ℕ):ℝ) := Real.log_injOn_pos (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr hs) hrs
    exact_mod_cast this
  · intro r
    have hr : (0:ℝ) < ((r:ℕ):ℝ) := by exact_mod_cast one_le_of_mem_primeRange r.2
    positivity
  · intro r s hrs
    exact inv_two_mul_le_abs_log_sub (one_le_of_mem_primeRange r.2)
      (one_le_of_mem_primeRange s.2) (fun h => hrs (Subtype.ext h))

lemma MV_real (hMV : Zeta23.MVHilbert C) (X c : ℝ) (u v : ℕ → ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.cos (c * (Real.log n - Real.log m)) / (Real.log n - Real.log m))|
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, u n ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, v n ^ 2 * (2 * n)) ∧
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.sin (c * (Real.log n - Real.log m)) / (Real.log n - Real.log m))|
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, u n ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, v n ^ 2 * (2 * n)) := by
  set x : ℕ → ℂ := fun n => (u n : ℂ) * Complex.exp ((c * Real.log n : ℝ) * Complex.I) with hx
  set z : ℕ → ℂ := fun n => (v n : ℂ) * Complex.exp ((c * Real.log n : ℝ) * Complex.I) with hz
  have key := MV_primeRange hMV X x z
  have hnx : ∀ n, ‖x n‖ ^ 2 = u n ^ 2 := by
    intro n
    simp only [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hnz : ∀ n, ‖z n‖ ^ 2 = v n ^ 2 := by
    intro n
    simp only [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [hnx, hnz] at key
  have hprod : ∀ n m, x n * conj (z m)
      = ((u n * v m : ℝ) : ℂ) * Complex.exp ((c * (Real.log n - Real.log m) : ℝ) * Complex.I) := by
    intro n m
    have harg : ((c * Real.log n : ℝ) : ℂ) * Complex.I
        + ((c * Real.log m : ℝ) : ℂ) * (starRingEnd ℂ) Complex.I
        = ((c * (Real.log n - Real.log m) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.conj_I]; push_cast; ring
    simp only [hx, hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [mul_mul_mul_comm, ← Complex.exp_add, harg]
    push_cast; ring
  have hre : (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))).re
      = ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.cos (c * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · simp
    · rw [hprod, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))).im
      = ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.sin (c * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · simp
    · rw [hprod, Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  constructor
  · rw [← hre]; exact (Complex.abs_re_le_norm _).trans key
  · rw [← him]; exact (Complex.abs_im_le_norm _).trans key

lemma MV_size_le (hC : 0 ≤ C) (X : ℝ) {w : ℕ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ n ∈ primeRange X, |w n| ≤ W) :
    C * Real.sqrt (∑ n ∈ primeRange X, acoef n ^ 2 * (2 * n))
        * Real.sqrt (∑ n ∈ primeRange X, (acoef n * w n) ^ 2 * (2 * n))
      ≤ 2 * C * W * ∑ n ∈ primeRange X, (Λ n : ℝ) ^ 2 ∧
    C * Real.sqrt (∑ n ∈ primeRange X, (acoef n * w n) ^ 2 * (2 * n))
        * Real.sqrt (∑ n ∈ primeRange X, acoef n ^ 2 * (2 * n))
      ≤ 2 * C * W * ∑ n ∈ primeRange X, (Λ n : ℝ) ^ 2 := by
  set Λ2 := ∑ n ∈ primeRange X, (Λ n : ℝ) ^ 2 with hΛ2
  have hΛ2nn : 0 ≤ Λ2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have h1 : ∑ n ∈ primeRange X, acoef n ^ 2 * (2 * n) = 2 * Λ2 := by
    rw [hΛ2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => acoef_sq_mul_two_mul (one_le_of_mem_primeRange hn)
  have h2 : ∑ n ∈ primeRange X, (acoef n * w n) ^ 2 * (2 * n) ≤ W ^ 2 * (2 * Λ2) := by
    rw [hΛ2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_pow, mul_comm (acoef n ^ 2), mul_assoc, acoef_sq_mul_two_mul (one_le_of_mem_primeRange hn)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (sq_abs (w n)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hw n hn) 2
  have hs1 : Real.sqrt (∑ n ∈ primeRange X, acoef n ^ 2 * (2 * n)) = Real.sqrt (2 * Λ2) := by
    rw [h1]
  have hs2 : Real.sqrt (∑ n ∈ primeRange X, (acoef n * w n) ^ 2 * (2 * n))
      ≤ W * Real.sqrt (2 * Λ2) := by
    calc Real.sqrt (∑ n ∈ primeRange X, (acoef n * w n) ^ 2 * (2 * n))
        ≤ Real.sqrt (W ^ 2 * (2 * Λ2)) := Real.sqrt_le_sqrt h2
      _ = W * Real.sqrt (2 * Λ2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hW]
  have hsq : Real.sqrt (2 * Λ2) * Real.sqrt (2 * Λ2) = 2 * Λ2 :=
    Real.mul_self_sqrt (by positivity)
  have hsnn : 0 ≤ Real.sqrt (2 * Λ2) := Real.sqrt_nonneg _
  constructor
  · rw [hs1]
    calc C * Real.sqrt (2 * Λ2) * Real.sqrt (∑ n ∈ primeRange X, (acoef n * w n) ^ 2 * (2 * n))
        ≤ C * Real.sqrt (2 * Λ2) * (W * Real.sqrt (2 * Λ2)) := by gcongr
      _ = C * W * (Real.sqrt (2 * Λ2) * Real.sqrt (2 * Λ2)) := by ring
      _ = 2 * C * W * Λ2 := by rw [hsq]; ring
  · rw [hs1]
    calc C * Real.sqrt (∑ n ∈ primeRange X, (acoef n * w n) ^ 2 * (2 * n)) * Real.sqrt (2 * Λ2)
        ≤ C * (W * Real.sqrt (2 * Λ2)) * Real.sqrt (2 * Λ2) := by gcongr
      _ = C * W * (Real.sqrt (2 * Λ2) * Real.sqrt (2 * Λ2)) := by ring
      _ = 2 * C * W * Λ2 := by rw [hsq]; ring

end MVapply

end PrimeSide
end Zeta23

end
end

section
noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

theorem O1_bound {C : ℝ} (hMV : Zeta23.MVHilbert C) (hC : 0 ≤ C) {Φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (X : ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℝ) else acoef n * acoef m * Aminus Φ T (Real.log n) (Real.log m))|
      ≤ 16 * C * (∫ x, Φ x ^ 2) * ∑ n ∈ primeRange X, (Λ n : ℝ) ^ 2 := by
  set W : ℝ := ∫ x, Φ x ^ 2 with hW
  have hW0 : 0 ≤ W := MeasureTheory.integral_nonneg fun x => sq_nonneg _
  set Λ2 : ℝ := ∑ n ∈ primeRange X, (Λ n : ℝ) ^ 2 with hΛ2
  have hΛ2nn : 0 ≤ Λ2 := Finset.sum_nonneg fun n _ => sq_nonneg _

  set S1 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    (fun k => acoef k * Cm Φ T (Real.log k)) n * acoef m
      * Real.sin ((2 * T) * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS1
  set S2 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    (fun k => acoef k * Sm Φ T (Real.log k)) n * acoef m
      * Real.cos ((2 * T) * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS2
  set S3 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    acoef n * (fun k => acoef k * Cm Φ T (Real.log k)) m
      * Real.sin (T * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS3
  set S4 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    acoef n * (fun k => acoef k * Sm Φ T (Real.log k)) m
      * Real.cos (T * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS4
  set S5 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    acoef n * (fun k => acoef k * Cp Φ T (Real.log k)) m
      * Real.sin ((2 * T) * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS5
  set S6 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    acoef n * (fun k => acoef k * Sp Φ T (Real.log k)) m
      * Real.cos ((2 * T) * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS6
  set S7 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    (fun k => acoef k * Cp Φ T (Real.log k)) n * acoef m
      * Real.sin (T * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS7
  set S8 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    (fun k => acoef k * Sp Φ T (Real.log k)) n * acoef m
      * Real.cos (T * (Real.log n - Real.log m)) / (Real.log n - Real.log m)) with hS8

  have hsplit : ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
      (if n = m then (0:ℝ) else acoef n * acoef m * Aminus Φ T (Real.log n) (Real.log m))
      = S1 + S2 - S3 - S4 + S5 + S6 - S7 - S8 := by
    rw [hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [if_neg hnm]
      have hθ : Real.log n - Real.log m ≠ 0 := by
        have hn1 := one_le_of_mem_primeRange hn
        have hm1 := one_le_of_mem_primeRange hm
        have hinj : Real.log n ≠ Real.log m := by
          rcases lt_or_gt_of_ne hnm with hlt | hgt
          · exact ne_of_lt (Real.log_lt_log (by exact_mod_cast hn1) (by exact_mod_cast hlt))
          · exact ne_of_gt (Real.log_lt_log (by exact_mod_cast hm1) (by exact_mod_cast hgt))
        exact sub_ne_zero.mpr hinj
      have hA := sub_mul_Aminus_eq (Φ := Φ) hT hΦ hθ
      have hAm : Aminus Φ T (Real.log n) (Real.log m)
          = ((Real.sin ((Real.log n - Real.log m) * (2 * T)) * Cm Φ T (Real.log n)
              + Real.cos ((Real.log n - Real.log m) * (2 * T)) * Sm Φ T (Real.log n)
              - (Real.sin ((Real.log n - Real.log m) * T) * Cm Φ T (Real.log m)
                + Real.cos ((Real.log n - Real.log m) * T) * Sm Φ T (Real.log m)))
            + (Real.sin ((Real.log n - Real.log m) * (2 * T)) * Cp Φ T (Real.log m)
              + Real.cos ((Real.log n - Real.log m) * (2 * T)) * Sp Φ T (Real.log m)
              - (Real.sin ((Real.log n - Real.log m) * T) * Cp Φ T (Real.log n)
                + Real.cos ((Real.log n - Real.log m) * T) * Sp Φ T (Real.log n))))
            / (Real.log n - Real.log m) := by
        rw [eq_div_iff hθ]
        rw [mul_comm]
        exact hA
      rw [hAm, mul_comm ((2 : ℝ) * T) (Real.log n - Real.log m),
        mul_comm T (Real.log n - Real.log m)]
      field_simp
      ring

  have hw_Cm : ∀ n ∈ primeRange X, |Cm Φ T (Real.log n)| ≤ W := fun n _ => abs_Cm_le hT hΦ hΦ2 _
  have hw_Sm : ∀ n ∈ primeRange X, |Sm Φ T (Real.log n)| ≤ W := fun n _ => abs_Sm_le hT hΦ hΦ2 _
  have hw_Cp : ∀ n ∈ primeRange X, |Cp Φ T (Real.log n)| ≤ W := fun n _ => abs_Cp_le hT hΦ hΦ2 _
  have hw_Sp : ∀ n ∈ primeRange X, |Sp Φ T (Real.log n)| ≤ W := fun n _ => abs_Sp_le hT hΦ hΦ2 _
  have hb1 : |S1| ≤ 2 * C * W * Λ2 := by
    rw [hS1]
    refine le_trans ((MV_real hMV X (2 * T)
      (fun k => acoef k * Cm Φ T (Real.log k)) acoef).2) ?_
    exact (MV_size_le hC X hW0 hw_Cm).2
  have hb2 : |S2| ≤ 2 * C * W * Λ2 := by
    rw [hS2]
    refine le_trans ((MV_real hMV X (2 * T)
      (fun k => acoef k * Sm Φ T (Real.log k)) acoef).1) ?_
    exact (MV_size_le hC X hW0 hw_Sm).2
  have hb3 : |S3| ≤ 2 * C * W * Λ2 := by
    rw [hS3]
    refine le_trans ((MV_real hMV X T
      acoef (fun k => acoef k * Cm Φ T (Real.log k))).2) ?_
    exact (MV_size_le hC X hW0 hw_Cm).1
  have hb4 : |S4| ≤ 2 * C * W * Λ2 := by
    rw [hS4]
    refine le_trans ((MV_real hMV X T
      acoef (fun k => acoef k * Sm Φ T (Real.log k))).1) ?_
    exact (MV_size_le hC X hW0 hw_Sm).1
  have hb5 : |S5| ≤ 2 * C * W * Λ2 := by
    rw [hS5]
    refine le_trans ((MV_real hMV X (2 * T)
      acoef (fun k => acoef k * Cp Φ T (Real.log k))).2) ?_
    exact (MV_size_le hC X hW0 hw_Cp).1
  have hb6 : |S6| ≤ 2 * C * W * Λ2 := by
    rw [hS6]
    refine le_trans ((MV_real hMV X (2 * T)
      acoef (fun k => acoef k * Sp Φ T (Real.log k))).1) ?_
    exact (MV_size_le hC X hW0 hw_Sp).1
  have hb7 : |S7| ≤ 2 * C * W * Λ2 := by
    rw [hS7]
    refine le_trans ((MV_real hMV X T
      (fun k => acoef k * Cp Φ T (Real.log k)) acoef).2) ?_
    exact (MV_size_le hC X hW0 hw_Cp).2
  have hb8 : |S8| ≤ 2 * C * W * Λ2 := by
    rw [hS8]
    refine le_trans ((MV_real hMV X T
      (fun k => acoef k * Sp Φ T (Real.log k)) acoef).1) ?_
    exact (MV_size_le hC X hW0 hw_Sp).2

  rw [hsplit]
  have habs : |S1 + S2 - S3 - S4 + S5 + S6 - S7 - S8|
      ≤ |S1| + |S2| + |S3| + |S4| + |S5| + |S6| + |S7| + |S8| := by
    have t1 := abs_add_le S1 S2
    have t2 := abs_sub (S1 + S2) S3
    have t3 := abs_sub (S1 + S2 - S3) S4
    have t4 := abs_add_le (S1 + S2 - S3 - S4) S5
    have t5 := abs_add_le (S1 + S2 - S3 - S4 + S5) S6
    have t6 := abs_sub (S1 + S2 - S3 - S4 + S5 + S6) S7
    have t7 := abs_sub (S1 + S2 - S3 - S4 + S5 + S6 - S7) S8
    linarith
  calc |S1 + S2 - S3 - S4 + S5 + S6 - S7 - S8|
      ≤ |S1| + |S2| + |S3| + |S4| + |S5| + |S6| + |S7| + |S8| := habs
    _ ≤ 8 * (2 * C * W * Λ2) := by linarith
    _ = 16 * C * W * Λ2 := by ring

end PrimeSide
end Zeta23

end
end

section
noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

variable {cϱ lam : ℝ}

def sumA2g (X : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ primeRange X, (Λ n : ℝ) ^ 2 / n * g (Real.log n)

section Basics
variable {p : Setting} {F : LocalFun}

lemma Setting.log_X (p : Setting) : Real.log p.X = p.L := Real.log_exp _

lemma LocalHypsCore.L_add_one_le_X (_hF : LocalHypsCore cϱ p F) : p.L + 1 ≤ p.X :=
  Real.add_one_le_exp _

lemma LocalHypsCore.two_le_X (hF : LocalHypsCore cϱ p F) : 2 ≤ p.X := by
  linarith [hF.L_add_one_le_X, hF.eight_le_L]

lemma LocalHypsCore.L_le_X (hF : LocalHypsCore cϱ p F) : p.L ≤ p.X := by
  linarith [hF.L_add_one_le_X]

end Basics


section Assembly
variable {Φ : ℝ → ℝ} {T : ℝ}

lemma sum_sum_eq_diag_add_offdiag (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ S, ∑ m ∈ S, f n m
      = ∑ n ∈ S, f n n + ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else f n m) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have e : ∀ m, f n m = (if n = m then f n m else 0) + (if n = m then 0 else f n m) := by
    intro m; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun m _ => e m), Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hn]

lemma Mform_PX_PX (hT : 0 ≤ T) (hΦ : Continuous Φ) (X : ℝ) :
    Mform Φ T (Zeta23.PX X) (Zeta23.PX X)
      = (1 / (2 * π ^ 2)) *
        ((∑ n ∈ primeRange X, acoef n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
          + (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              (if n = m then (0:ℝ) else acoef n * acoef m * Aminus Φ T (Real.log n) (Real.log m)))
          + ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)) := by

  have h1 : Mform Φ T (Zeta23.PX X) (Zeta23.PX X) = (1 / π ^ 2) *
      ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, acoef n * acoef m *
        Mform Φ T (fun τ => Real.cos (τ * Real.log n)) (fun τ => Real.cos (τ * Real.log m)) := by
    unfold Mform
    have hpt : ∀ q : ℝ × ℝ, Φ (q.1 - q.2) ^ 2 * Zeta23.PX X q.1 * Zeta23.PX X q.2
        = (1 / π ^ 2) * ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, acoef n * acoef m *
            (Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * Real.log n) * Real.cos (q.2 * Real.log m)) := by
      intro q
      rw [PX_eq, PX_eq]
      simp only [ycoef]
      rw [show ∀ A B : ℝ, Φ (q.1 - q.2) ^ 2 * (-(1 / π) * A) * (-(1 / π) * B)
          = (1 / π ^ 2) * (Φ (q.1 - q.2) ^ 2 * (A * B)) from fun A B => by ring,
        Finset.sum_mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    have hint : ∀ n m : ℕ, Integrable (fun q : ℝ × ℝ => acoef n * acoef m *
        (Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * Real.log n) * Real.cos (q.2 * Real.log m)))
        (volume.restrict (Icc T (2 * T) ×ˢ Icc T (2 * T))) := fun n m =>
      (Mform_integrableOn hΦ (u := fun τ => Real.cos (τ * Real.log n))
        (v := fun τ => Real.cos (τ * Real.log m)) (by fun_prop) (by fun_prop)).const_mul _
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hint n m))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ (fun m _ => hint n m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]

  have h2 : ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, acoef n * acoef m *
        Mform Φ T (fun τ => Real.cos (τ * Real.log n)) (fun τ => Real.cos (τ * Real.log m))
      = (1 / 2) * ((∑ n ∈ primeRange X, acoef n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
          + (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              (if n = m then (0:ℝ) else acoef n * acoef m * Aminus Φ T (Real.log n) (Real.log m)))
          + ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)) := by
    simp_rw [Mform_cos_cos hT hΦ]
    have e : ∀ n m : ℕ, acoef n * acoef m *
        ((Aminus Φ T (Real.log n) (Real.log m) + Aplus Φ T (Real.log n) (Real.log m)) / 2)
        = (1 / 2) * (acoef n * acoef m * Aminus Φ T (Real.log n) (Real.log m))
          + (1 / 2) * (acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)) := by
      intro n m; ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_sum_eq_diag_add_offdiag (primeRange X)
      (fun n m => acoef n * acoef m * Aminus Φ T (Real.log n) (Real.log m))]
    simp_rw [← sq]
    ring
  rw [h1, h2]
  ring

lemma diag_estimate (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2)
    (hΦabs : Integrable fun x => Φ x ^ 2 * |x|) {g : ℝ → ℝ}
    (hFT : ∀ y, ∫ x, Φ x ^ 2 * Real.cos (x * y) = 2 * π * g y) (X : ℝ) :
    |(1 / (2 * π ^ 2)) * (∑ n ∈ primeRange X, acoef n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
        - T / π * sumA2g X g|
      ≤ (1 / (2 * π ^ 2)) * (∑ n ∈ primeRange X, acoef n ^ 2) * ∫ x, Φ x ^ 2 * |x| := by
  have hπ : (0:ℝ) < π := Real.pi_pos
  have e : (1 / (2 * π ^ 2)) * (∑ n ∈ primeRange X, acoef n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
        - T / π * sumA2g X g
      = (1 / (2 * π ^ 2)) * ∑ n ∈ primeRange X, acoef n ^ 2 *
          (Aminus Φ T (Real.log n) (Real.log n) - T * ∫ x, Φ x ^ 2 * Real.cos (x * Real.log n)) := by
    unfold sumA2g
    simp_rw [hFT, ← acoef_sq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∑ n ∈ primeRange X, acoef n ^ 2 *
          (Aminus Φ T (Real.log n) (Real.log n) - T * ∫ x, Φ x ^ 2 * Real.cos (x * Real.log n))|
      ≤ ∑ n ∈ primeRange X, |acoef n ^ 2 *
          (Aminus Φ T (Real.log n) (Real.log n) - T * ∫ x, Φ x ^ 2 * Real.cos (x * Real.log n))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ primeRange X, acoef n ^ 2 * ∫ x, Φ x ^ 2 * |x| := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_Aminus_diag_sub_le hT hΦ hΦ2 hΦabs _) (sq_nonneg _)
    _ = (∑ n ∈ primeRange X, acoef n ^ 2) * ∫ x, Φ x ^ 2 * |x| := by rw [Finset.sum_mul]

lemma O2_estimate (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (X T : ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)|
      ≤ (∫ x, Φ x ^ 2) / Real.log 2 * (∑ n ∈ primeRange X, acoef n) ^ 2 := by
  have hW : 0 ≤ ∫ x, Φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hper : ∀ n ∈ primeRange X, ∀ m ∈ primeRange X,
      |acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)|
        ≤ acoef n * acoef m * ((∫ x, Φ x ^ 2) / Real.log 2) := by
    intro n hn m hm
    rw [abs_mul, abs_mul, abs_of_nonneg (acoef_nonneg n), abs_of_nonneg (acoef_nonneg m)]
    rcases acoef_eq_zero_or_two_le hn with h0 | hn2
    · simp [h0]
    rcases acoef_eq_zero_or_two_le hm with h0 | hm2
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (acoef_nonneg n) (acoef_nonneg m))
    have hyn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hym : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have hpos : 0 < Real.log n + Real.log m := by linarith
    calc |Aplus Φ T (Real.log n) (Real.log m)|
        ≤ 2 / (Real.log n + Real.log m) * ∫ x, Φ x ^ 2 := abs_Aplus_le hΦ hΦ2 hpos
      _ ≤ 2 / (2 * Real.log 2) * ∫ x, Φ x ^ 2 := by gcongr; linarith
      _ = (∫ x, Φ x ^ 2) / Real.log 2 := by field_simp
  calc |∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
          acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)|
      ≤ ∑ n ∈ primeRange X, |∑ m ∈ primeRange X,
          acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
          |acoef n * acoef m * Aplus Φ T (Real.log n) (Real.log m)| :=
        Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
          acoef n * acoef m * ((∫ x, Φ x ^ 2) / Real.log 2) :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hper n hn m hm
    _ = (∫ x, Φ x ^ 2) / Real.log 2 * (∑ n ∈ primeRange X, acoef n) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring

end Assembly

section Results

theorem prop_PP (hcheb : Zeta23.ChebyshevMertens) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (Zeta23.PX p.X) (Zeta23.PX p.X) - p.T / π * sumA2g p.X F.g|
        ≤ C * (p.L ^ 2 * p.X)) := by
  obtain ⟨CMV, hCMV, hMV⟩ := hMV
  obtain ⟨x₀, h1b⟩ := hcheb.cheb1b
  obtain ⟨C1d, h1d⟩ := hcheb.cheb1d
  obtain ⟨C2a, h2a⟩ := hcheb.cheb2a

  refine ⟨(1 / (2 * π ^ 2)) * ((1 / 2 + |C2a|) * (8 + 8 * |cϱ|) + 16 * CMV * (2 * π) * |C1d|
      + 2 * π / Real.log 2 * 9),
    max (2 * π * Real.exp (|x₀| / lam)) 1, fun p F hplam hT hF => ?_⟩
  beta_reduce

  have hT1 : 1 ≤ p.T := le_trans (le_max_right _ _) hT
  have hT0 : 0 ≤ p.T := by linarith
  have hX0 : x₀ ≤ p.X := Setting.le_X_of_T (hplam ▸ hlam.1)
    (by rw [hplam]; exact (le_max_left _ _).trans hT)
  have hX2 : 2 ≤ p.X := hF.two_le_X
  have hL8 : 8 ≤ p.L := hF.eight_le_L
  have hL1 : 1 ≤ p.L := by linarith
  have hLX : p.L ≤ p.X := hF.L_le_X
  have hlogX : Real.log p.X = p.L := p.log_X
  have hΦc : Continuous F.Phi := hF.Phi_contDiff.continuous
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set W := ∫ x, F.Phi x ^ 2 with hWdef
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  have hWle : W ≤ 2 * π * p.L := hF.integral_Phi_sq_le
  set ΛΦ := ∫ x, F.Phi x ^ 2 * |x| with hΛΦdef
  have hΛΦ0 : 0 ≤ ΛΦ := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _)

  have hΛΦle : ΛΦ ≤ (8 + 8 * |cϱ|) * p.L := by
    have h1 := hF.integral_Phi_sq_mul_abs_le
    have hc : 4 ≤ cϱ := hF.four_le_cϱ
    have hw : 1 ≤ p.w := hF.one_le_w
    have harg : 0 < cϱ * p.L / (4 * p.w) := by positivity
    have hlog : Real.log (cϱ * p.L / (4 * p.w)) ≤ cϱ * p.L / (4 * p.w) := by
      linarith [Real.log_le_sub_one_of_pos harg]
    have hfrac : cϱ * p.L / (4 * p.w) ≤ |cϱ| * p.L := by
      rw [div_le_iff₀ (by positivity), abs_of_nonneg (by linarith)]
      have hcL : 0 ≤ cϱ * p.L := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hcL (by linarith : (0:ℝ) ≤ 4 * p.w - 1)]
    calc ΛΦ ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w)) := h1
      _ ≤ 8 + 8 * (|cϱ| * p.L) := by linarith
      _ ≤ 8 * p.L + 8 * (|cϱ| * p.L) := by linarith
      _ = (8 + 8 * |cϱ|) * p.L := by ring

  have hsuma : ∑ n ∈ primeRange p.X, acoef n ≤ 3 * Real.sqrt p.X := h1b p.X hX0
  have hsuma0 : 0 ≤ ∑ n ∈ primeRange p.X, acoef n := Finset.sum_nonneg fun n _ => acoef_nonneg n
  have hsumΛ2 : ∑ n ∈ primeRange p.X, (Λ n : ℝ) ^ 2 ≤ |C1d| * p.X * p.L := by
    have := h1d p.X hX2
    rw [hlogX] at this
    refine this.trans ?_
    have hXL : 0 ≤ p.X * p.L := mul_nonneg (by linarith) (by linarith)
    calc C1d * p.X * p.L = C1d * (p.X * p.L) := by ring
      _ ≤ |C1d| * (p.X * p.L) := mul_le_mul_of_nonneg_right (le_abs_self _) hXL
      _ = |C1d| * p.X * p.L := by ring
  have hsuma2 : ∑ n ∈ primeRange p.X, acoef n ^ 2 ≤ (1 / 2 + |C2a|) * p.L ^ 2 := by
    have := h2a p.X hX2
    rw [hlogX] at this
    simp_rw [acoef_sq]
    have h3 := (abs_le.mp this).2
    unfold primeRange
    calc ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) ^ 2 / n ≤ p.L ^ 2 / 2 + C2a * p.L := by linarith
      _ ≤ p.L ^ 2 / 2 + |C2a| * p.L ^ 2 := by
          have : C2a * p.L ≤ |C2a| * p.L := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          have : |C2a| * p.L ≤ |C2a| * p.L ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); nlinarith
          linarith
      _ = (1 / 2 + |C2a|) * p.L ^ 2 := by ring

  have hD := diag_estimate hT0 hΦc hF.Phi_sq_integrable hF.Phi_sq_mul_abs_integrable
    hF.Phi_sq_fourier p.X
  have hO1 := O1_bound hMV hCMV.le hT0 hΦc hF.Phi_sq_integrable p.X
  have hO2 := O2_estimate hΦc hF.Phi_sq_integrable p.X p.T
  rw [Mform_PX_PX hT0 hΦc]
  set D := ∑ n ∈ primeRange p.X, acoef n ^ 2 * Aminus F.Phi p.T (Real.log n) (Real.log n)
  set O1 := ∑ n ∈ primeRange p.X, ∑ m ∈ primeRange p.X,
    (if n = m then (0:ℝ) else acoef n * acoef m * Aminus F.Phi p.T (Real.log n) (Real.log m))
  set O2 := ∑ n ∈ primeRange p.X, ∑ m ∈ primeRange p.X,
    acoef n * acoef m * Aplus F.Phi p.T (Real.log n) (Real.log m)
  have hk : (0:ℝ) < 1 / (2 * π ^ 2) := by positivity

  have bD : |1 / (2 * π ^ 2) * D - p.T / π * sumA2g p.X F.g|
      ≤ 1 / (2 * π ^ 2) * ((1 / 2 + |C2a|) * (8 + 8 * |cϱ|)) * (p.L ^ 2 * p.X) := by
    refine hD.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    calc (∑ n ∈ primeRange p.X, acoef n ^ 2) * ΛΦ
        ≤ ((1 / 2 + |C2a|) * p.L ^ 2) * ((8 + 8 * |cϱ|) * p.L) := by
          apply mul_le_mul hsuma2 hΛΦle hΛΦ0 (by positivity)
      _ ≤ ((1 / 2 + |C2a|) * p.L ^ 2) * ((8 + 8 * |cϱ|) * p.X) := by gcongr
      _ = (1 / 2 + |C2a|) * (8 + 8 * |cϱ|) * (p.L ^ 2 * p.X) := by ring
  have bO1 : |1 / (2 * π ^ 2) * O1| ≤ 1 / (2 * π ^ 2) * (16 * CMV * (2 * π) * |C1d|) * (p.L ^ 2 * p.X) := by
    rw [abs_mul, abs_of_pos hk, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    calc |O1| ≤ 16 * CMV * W * ∑ n ∈ primeRange p.X, (Λ n : ℝ) ^ 2 := hO1
      _ ≤ 16 * CMV * (2 * π * p.L) * (|C1d| * p.X * p.L) := by
          apply mul_le_mul _ hsumΛ2 (Finset.sum_nonneg fun n _ => sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hWle (by positivity)
      _ = 16 * CMV * (2 * π) * |C1d| * (p.L ^ 2 * p.X) := by ring
  have bO2 : |1 / (2 * π ^ 2) * O2| ≤ 1 / (2 * π ^ 2) * (2 * π / Real.log 2 * 9) * (p.L ^ 2 * p.X) := by
    rw [abs_mul, abs_of_pos hk, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    calc |O2| ≤ W / Real.log 2 * (∑ n ∈ primeRange p.X, acoef n) ^ 2 := hO2
      _ ≤ (2 * π * p.L) / Real.log 2 * (3 * Real.sqrt p.X) ^ 2 := by
          apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
          · exact div_le_div_of_nonneg_right hWle hlog2.le
          · exact pow_le_pow_left₀ hsuma0 hsuma 2
      _ = 2 * π / Real.log 2 * 9 * (p.L * p.X) := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      _ ≤ 2 * π / Real.log 2 * 9 * (p.L ^ 2 * p.X) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hLL : p.L ≤ p.L ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hLL (by linarith)

  have split : 1 / (2 * π ^ 2) * (D + O1 + O2) - p.T / π * sumA2g p.X F.g
      = (1 / (2 * π ^ 2) * D - p.T / π * sumA2g p.X F.g) + 1 / (2 * π ^ 2) * O1
        + 1 / (2 * π ^ 2) * O2 := by ring
  rw [split]
  calc |(1 / (2 * π ^ 2) * D - p.T / π * sumA2g p.X F.g) + 1 / (2 * π ^ 2) * O1 + 1 / (2 * π ^ 2) * O2|
      ≤ |1 / (2 * π ^ 2) * D - p.T / π * sumA2g p.X F.g| + |1 / (2 * π ^ 2) * O1|
        + |1 / (2 * π ^ 2) * O2| := abs_add_three _ _ _
    _ ≤ 1 / (2 * π ^ 2) * ((1 / 2 + |C2a|) * (8 + 8 * |cϱ|)) * (p.L ^ 2 * p.X)
        + 1 / (2 * π ^ 2) * (16 * CMV * (2 * π) * |C1d|) * (p.L ^ 2 * p.X)
        + 1 / (2 * π ^ 2) * (2 * π / Real.log 2 * 9) * (p.L ^ 2 * p.X) := by gcongr
    _ = (1 / (2 * π ^ 2)) * ((1 / 2 + |C2a|) * (8 + 8 * |cϱ|) + 16 * CMV * (2 * π) * |C1d|
      + 2 * π / Real.log 2 * 9) * (p.L ^ 2 * p.X) := by ring

end Results

end PrimeSide
end Zeta23

end
end

section
noncomputable section

open Real

namespace Zeta23
namespace ThmD

def cRatio (lam1 a b J : ℝ) : ℝ := lam1 * a ^ 2 / (b + lam1 ^ 2 * J)

structure TracesBoundsD (P : Params) (aT bT JT trG trG2 Ncnt : ℝ → ℝ) : Prop where

  tr1 : EvBound (fun T => trG T - aT T * P.L T * Ncnt T) (fun T => P.L T * Real.sqrt (P.X T))

  ratio : EvBound
    (fun T => trG T ^ 2 / trG2 T - cRatio (P.lam1 T) (aT T) (bT T) (JT T) * Ncnt T)
    (fun T => P.calE T * (cRatio (P.lam1 T) (aT T) (bT T) (JT T) * Ncnt T))

  frhat : EvBound
    (fun T => max (trG2 T / (aT T * P.L T) ^ 2
        - (cRatio (P.lam1 T) (aT T) (bT T) (JT T))⁻¹ * Ncnt T) 0)
    (fun T => P.calE T * ((cRatio (P.lam1 T) (aT T) (bT T) (JT T))⁻¹ * Ncnt T))

end ThmD
end Zeta23

end
end

section
noncomputable section

open Real Set MeasureTheory

namespace Zeta23
namespace ThmD

variable {ϱ : ℝ → ℝ} {lam L w : ℝ}


section AutocorrC1

open scoped Convolution

variable {h : ℝ → ℝ}

private theorem autocorr_eq_conv (heven : ∀ x : ℝ, h (-x) = h x) :
    Params.autocorr h = h ⋆[ContinuousLinearMap.mul ℝ ℝ] h := by
  funext y
  show ∫ u, h u * h (u + y) = ∫ t, h t * h (y - t)
  have e1 : ∫ u, h u * h (u + y) = ∫ t, h (t - y) * h t := by
    have := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
      (fun t => h (t - y) * h t) y
    rw [← this]
    apply MeasureTheory.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro u
    simp only [add_sub_cancel_right]
  rw [e1]
  apply MeasureTheory.integral_congr_ae
  apply MeasureTheory.ae_of_all
  intro t
  show h (t - y) * h t = h t * h (y - t)
  have e2 : h (t - y) = h (y - t) := by
    rw [show t - y = -(y - t) by ring, heven]
  rw [e2, mul_comm]

theorem autocorr_deriv_facts (hC : ContDiff ℝ 1 h) (hcs : HasCompactSupport h)
    (heven : ∀ x : ℝ, h (-x) = h x) (hb : ∀ u : ℝ, |h u| ≤ 1)
    (hI : ∫ u, |deriv h u| ≤ 2) :
    Differentiable ℝ (Params.autocorr h) ∧ Continuous (deriv (Params.autocorr h))
      ∧ ∀ y : ℝ, |deriv (Params.autocorr h) y| ≤ 2 := by
  have hloc : MeasureTheory.LocallyIntegrable h MeasureTheory.volume :=
    (hC.continuous.integrable_of_hasCompactSupport hcs).locallyIntegrable
  have hD : ∀ y : ℝ, HasDerivAt (Params.autocorr h)
      ((h ⋆[ContinuousLinearMap.mul ℝ ℝ] deriv h) y) y := by
    intro y
    rw [autocorr_eq_conv heven]
    exact HasCompactSupport.hasDerivAt_convolution_right _ hloc hcs hC y
  have hdiff : Differentiable ℝ (Params.autocorr h) := fun y => (hD y).differentiableAt
  have hderiv_eq : deriv (Params.autocorr h) = h ⋆[ContinuousLinearMap.mul ℝ ℝ] deriv h :=
    funext fun y => (hD y).deriv
  have hcs' : HasCompactSupport (deriv h) := hcs.deriv
  have hcont' : Continuous (deriv h) := hC.continuous_deriv le_rfl
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hderiv_eq]
    exact hcs'.continuous_convolution_right _ hloc hcont'
  · intro y
    rw [hderiv_eq]
    show |∫ t, h t * deriv h (y - t)| ≤ 2
    have hint' : MeasureTheory.Integrable (fun t => deriv h (y - t)) := by
      have h1 : MeasureTheory.Integrable (deriv h) :=
        hcont'.integrable_of_hasCompactSupport hcs'
      have h2 := h1.comp_sub_left y
      exact h2
    calc |∫ t, h t * deriv h (y - t)| ≤ ∫ t, |h t * deriv h (y - t)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t, |deriv h (y - t)| := by
          apply MeasureTheory.integral_mono_of_nonneg
            (MeasureTheory.ae_of_all _ fun t => abs_nonneg _) hint'.abs
            (MeasureTheory.ae_of_all _ fun t => ?_)
          show |h t * deriv h (y - t)| ≤ |deriv h (y - t)|
          rw [abs_mul]
          calc |h t| * |deriv h (y - t)| ≤ 1 * |deriv h (y - t)| :=
                mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)
            _ = |deriv h (y - t)| := one_mul _
      _ = ∫ t, |deriv h t| := by
          have := MeasureTheory.integral_sub_left_eq_self (fun t => |deriv h t|)
            (μ := MeasureTheory.volume) y
          exact this
      _ ≤ 2 := hI

end AutocorrC1

end ThmD
end Zeta23

end
end

section
noncomputable section

open Complex MeasureTheory Real Set Filter Topology

namespace Zeta23
namespace PsiC

variable {c L w : ℝ}

def psiC (c L w : ℝ) (r : ℝ) : ℝ :=
  if r = 0 then L else min L (min (2 / |r|) (c / (w * r ^ 2)))

lemma psiC_eq_psiA (c : ℝ) (p : PrimeSide.Setting) : psiC c p.L p.w = PrimeSide.psiA c p := by
  funext r; rfl

theorem psi_nonneg (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    0 ≤ psiC c L w r := by
  have hL : 0 ≤ L := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · exact hL
  · exact le_min hL (le_min (by positivity) (by positivity))

theorem psi_le_L (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r ≤ L := by
  unfold psiC
  split_ifs with hr
  · exact le_rfl
  · exact min_le_left _ _

theorem psi_mul_abs_le (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * |r| ≤ 2 := by
  unfold psiC
  split_ifs with hr
  · simp [hr]
  · have hra : 0 < |r| := abs_pos.mpr hr
    rw [← le_div_iff₀ hra]
    exact (min_le_right _ _).trans (min_le_left _ _)

theorem psi_mul_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * r ^ 2 ≤ c / w := by
  have hw0 : 0 < w := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · simp [hr]; positivity
  · have hr2 : 0 < r ^ 2 := by positivity
    rw [← le_div_iff₀ hr2, div_div, mul_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)

theorem psi_abs (r : ℝ) : psiC c L w |r| = psiC c L w r := by
  unfold psiC
  simp only [abs_eq_zero, abs_abs, sq_abs]

theorem psi_measurable : Measurable (psiC c L w) := by
  have h1 : Measurable (fun r : ℝ => min L (min (2 / |r|) (c / (w * r ^ 2)))) :=
    measurable_const.min ((measurable_const.div continuous_abs.measurable).min
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
  have : psiC c L w = Set.piecewise {(0:ℝ)} (fun _ => L) (fun r => min L (min (2 / |r|) (c / (w * r ^ 2)))) := by
    funext r
    unfold psiC
    by_cases hr : r = 0
    · rw [if_pos hr, Set.piecewise_eq_of_mem _ _ _ (by simp [hr])]
    · rw [if_neg hr, Set.piecewise_eq_of_notMem _ _ _ (by simp [hr])]
  rw [this]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const h1

theorem psi_le_rpow_neg_two (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) {r : ℝ}
    (hr : 0 < r) : psiC c L w r ≤ c / w * r ^ (-2:ℝ) := by
  have h := psi_mul_sq_le hc hw hwL r
  rw [Real.rpow_neg hr.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

noncomputable def psiMaj (c L w : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => L) r
    + c / w * ((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))

theorem psiMaj_integrable : Integrable (psiMaj c L w) := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => L)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  exact h1.add ((h2.add h3).const_mul _)

theorem psi_le_psiMaj (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r ≤ psiMaj c L w r := by
  have hw0 : 0 < w := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  unfold psiMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have := psi_le_L hc hw hwL r
    nlinarith [hind r, hind (-r), div_nonneg hc0 hw0.le]
  · rw [Set.indicator_of_notMem h, zero_add]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    ·
      have hr : 0 < -r := by linarith
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith), zero_add]
      have := psi_le_rpow_neg_two hc hw hwL hr
      rw [← psi_abs, abs_of_neg (by linarith)]
      exact this
    ·
      have hr : 0 < r := by linarith
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith), add_zero]
      exact psi_le_rpow_neg_two hc hw hwL hr

theorem psiints_consts (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    0 < 2 / L ∧ 0 < c / (2 * w) ∧ 2 / L ≤ c / (2 * w) ∧
    (c / (2 * w)) / (2 / L) = c * L / (4 * w) := by
  have hc := hc
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hL (by positivity)]; nlinarith
  · field_simp; ring

theorem indicator_psi_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) (r : ℝ) :
    (Ioi (0:ℝ)).indicator (psiC c L w) r
      ≤ (Ioc 0 (2 / L)).indicator (fun _ => L) r
        + (Ioc (2 / L) (c / (2 * w))).indicator (fun x => 2 * x⁻¹) r
        + (Ioi (c / (2 * w))).indicator (fun x => c / w * x ^ (-2:ℝ)) r := by
  obtain ⟨hA, hB, hAB, -⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  by_cases hr : r ∈ Ioi (0:ℝ)
  · have hr0 : 0 < r := hr
    rw [indicator_of_mem hr]
    by_cases h1 : r ≤ 2 / L
    · rw [indicator_of_mem (show r ∈ Ioc 0 (2 / L) from ⟨hr0, h1⟩),
        indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2 * w)) from
          fun h => not_lt.mpr h1 h.1),
        indicator_of_notMem (show r ∉ Ioi (c / (2 * w)) from
          fun h => not_lt.mpr (h1.trans hAB) h), add_zero, add_zero]
      exact psi_le_L hc hw hwL' r
    · rw [not_le] at h1
      by_cases h2 : r ≤ c / (2 * w)
      · rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_mem (show r ∈ Ioc (2 / L) (c / (2 * w)) from ⟨h1, h2⟩),
          indicator_of_notMem (show r ∉ Ioi (c / (2 * w)) from fun h => not_lt.mpr h2 h),
          zero_add, add_zero]
        have := psi_mul_abs_le hc hw hwL' r
        rw [abs_of_pos hr0] at this
        rw [← div_eq_mul_inv, le_div_iff₀ hr0]
        exact this
      · rw [not_le] at h2
        rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2 * w)) from
            fun h => not_le.mpr h2 h.2),
          indicator_of_mem (show r ∈ Ioi (c / (2 * w)) from h2), zero_add, zero_add]
        exact psi_le_rpow_neg_two hc hw hwL' hr0
  · rw [indicator_of_notMem hr]
    have hr0 : r ≤ 0 := not_lt.mp hr
    rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => hr h.1),
      indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2 * w)) from
        fun h => hr (lt_trans hA h.1)),
      indicator_of_notMem (show r ∉ Ioi (c / (2 * w)) from fun h => hr (lt_trans hB h)),
      add_zero, add_zero]

theorem integral_psi_Ioi_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r in Ioi 0, psiC c L w r ≤ 4 + 2 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (hc)
  set A := 2 / L with hAdef
  set B := c / (2 * w) with hBdef

  have i1 : IntegrableOn (fun _ : ℝ => L) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 2 * x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => c / w * x ^ (-2:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi

  have e1 : ∫ r, (Ioc 0 A).indicator (fun _ => L) r = 2 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]
    field_simp
  have e2 : ∫ r, (Ioc A B).indicator (fun x => 2 * x⁻¹) r = 2 * Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul, integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1, h.2]
  have e3 : ∫ r, (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [Real.rpow_neg_one, hBdef]
    field_simp
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ => L) r
      + (Ioc A B).indicator (fun x => 2 * x⁻¹) r) := I1.add I2
  calc ∫ r in Ioi 0, psiC c L w r
      = ∫ r, (Ioi (0:ℝ)).indicator (psiC c L w) r := (integral_indicator measurableSet_Ioi).symm
    _ ≤ ∫ r, ((Ioc 0 A).indicator (fun _ => L) r
          + (Ioc A B).indicator (fun x => 2 * x⁻¹) r
          + (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r => ?_) ((I1.add I2).add I3)
          (Eventually.of_forall fun r => indicator_psi_le hc hw hwL r)
        exact Set.indicator_nonneg (fun x _ => psi_nonneg hc hw hwL' x) _
    _ = (∫ r, ((Ioc 0 A).indicator (fun _ => L) r + (Ioc A B).indicator (fun x => 2 * x⁻¹) r))
          + ∫ r, (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r := integral_add I12 I3
    _ = ((∫ r, (Ioc 0 A).indicator (fun _ => L) r) + ∫ r, (Ioc A B).indicator (fun x => 2 * x⁻¹) r)
          + ∫ r, (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r := by
        rw [integral_add I1 I2]
    _ = 2 + 2 * Real.log (B / A) + 2 := by rw [e1, e2, e3]
    _ = 4 + 2 * Real.log (c * L / (4 * w)) := by rw [hBA]; ring

theorem integral_psi_sq_mul_abs_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (hc)
  set A := 2 / L with hAdef
  set B := c / (2 * w) with hBdef
  have hred : ∫ r, psiC c L w r ^ 2 * |r| = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 * r := by
    have h := integral_comp_abs (f := fun x => psiC c L w x ^ 2 * x)
    simp only [psi_abs] at h
    exact h
  rw [hred]

  have i1 : IntegrableOn (fun x : ℝ => L ^ 2 * x) (Ioc 0 A) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.mul continuousOn_id)
  have i2 : IntegrableOn (fun x : ℝ => 4 * x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
      + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r) := I1.add I2
  have I123 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
      + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
      + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r) := I12.add I3
  have hpt : ∀ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2 * x) r
      ≤ (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
        + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
        + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hc hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r ≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr, h1⟩),
          indicator_of_notMem (show r ∉ Ioc A B from fun h => not_lt.mpr h1 h.1),
          indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr (h1.trans hAB) h),
          add_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (psi_le_L hc hw hwL' r) 2) hr.le
      · have h1' : A < r := not_le.mp h1
        by_cases h2 : r ≤ B
        · rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_mem (show r ∈ Ioc A B from ⟨h1', h2⟩),
            indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr h2 h), zero_add, add_zero]
          have h := psi_mul_abs_le hc hw hwL' r
          rw [abs_of_pos hr] at h

          have h3 : psiC c L w r ≤ 2 * r⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
          calc psiC c L w r ^ 2 * r = (psiC c L w r * r) * psiC c L w r := by ring
            _ ≤ 2 * (2 * r⁻¹) := mul_le_mul h h3 h0 (by norm_num)
            _ = 4 * r⁻¹ := by ring
        · have h2' : B < r := not_le.mp h2
          rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_notMem (show r ∉ Ioc A B from fun h => h2 h.2),
            indicator_of_mem (show r ∈ Ioi B from h2'), zero_add, zero_add]
          have h := psi_le_rpow_neg_two hc hw hwL' hr
          have hcw : 0 ≤ c / w * r ^ (-2:ℝ) := by positivity
          calc psiC c L w r ^ 2 * r ≤ (c / w * r ^ (-2:ℝ)) ^ 2 * r := by
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) hr.le
            _ = (c / w) ^ 2 * r ^ (-3:ℝ) := by
                have hr' : r ≠ 0 := hr.ne'
                rw [mul_pow, ← Real.rpow_natCast (r ^ (-2:ℝ)) 2, ← Real.rpow_mul hr.le]
                norm_num
                field_simp
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioc A B from fun h => hr (lt_trans hA h.1)),
        indicator_of_notMem (show r ∉ Ioi B from fun h => hr (lt_trans hB h)), add_zero, add_zero]

  have e1 : ∫ r, (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r = 2 := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hA.le,
      intervalIntegral.integral_const_mul, integral_id, hAdef]
    field_simp
    ring
  have e2 : ∫ r, (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r = 4 * Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul, integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1, h.2]
  have e3 : ∫ r, (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [hBdef]
    field_simp
  calc 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 * r
      = 2 * ∫ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2 * x) r := by
        rw [integral_indicator measurableSet_Ioi]
    _ ≤ 2 * ∫ r, ((Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
          + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
          + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun r =>
            Set.indicator_nonneg (fun x hx => mul_nonneg (sq_nonneg _) (le_of_lt hx)) _) I123
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2 * (2 + 4 * Real.log (B / A) + 2) := by rw [integral_add I12 I3, integral_add I1 I2, e1, e2, e3]
    _ = 8 + 8 * Real.log (c * L / (4 * w)) := by rw [hBA]; ring

theorem integral_psi_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 ≤ 8 * L := by
  obtain ⟨hA, -, -, -⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  set A := 2 / L with hAdef
  have hred : ∫ r, psiC c L w r ^ 2 = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 := by
    have h := integral_comp_abs (f := fun x => psiC c L w x ^ 2)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun _ : ℝ => L ^ 2) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 4 * x ^ (-2:ℝ)) (Ioi A) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hA).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
      + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r) := I1.add I2
  have hpt : ∀ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2) r
      ≤ (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hc hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r ≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr, h1⟩),
          indicator_of_notMem (show r ∉ Ioi A from fun h => not_lt.mpr h1 h), add_zero]
        exact pow_le_pow_left₀ h0 (psi_le_L hc hw hwL' r) 2
      · have h1' : A < r := not_le.mp h1
        rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
          indicator_of_mem (show r ∈ Ioi A from h1'), zero_add]
        have h := psi_mul_abs_le hc hw hwL' r
        rw [abs_of_pos hr] at h
        have h2 : psiC c L w r ≤ 2 * r⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
        calc psiC c L w r ^ 2 ≤ (2 * r⁻¹) ^ 2 := pow_le_pow_left₀ h0 h2 2
          _ = 4 * r ^ (-2:ℝ) := by
              rw [Real.rpow_neg hr.le, Real.rpow_two]; ring
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioi A from fun h => hr (lt_trans hA h)), add_zero]
  have e1 : ∫ r, (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r = 2 * L := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]
    field_simp
  have e2 : ∫ r, (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r = 2 * L := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hA]
    norm_num
    rw [Real.rpow_neg_one, hAdef]
    field_simp
    ring
  calc 2 * ∫ r in Ioi 0, psiC c L w r ^ 2
      = 2 * ∫ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2) r := by
        rw [integral_indicator measurableSet_Ioi]
    _ ≤ 2 * ∫ r, ((Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
          + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun r => Set.indicator_nonneg (fun x _ => sq_nonneg _) _) I12
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2 * (2 * L + 2 * L) := by rw [integral_add I1 I2, e1, e2]
    _ = 8 * L := by ring

theorem psi_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (psiC c L w) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine (psiMaj_integrable (c := c) (L := L) (w := w)).mono'
    psi_measurable.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg hc hw hwL' r)]
  exact psi_le_psiMaj hc hw hwL' r

theorem psi_sq_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul L).mono'
    (psi_measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hc hw hwL' r
  have h1 := psi_le_L hc hw hwL' r
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

theorem psi_sq_mul_abs_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2 * |r|) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul 2).mono'
    ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hc hw hwL' r
  have h1 := psi_mul_abs_le hc hw hwL' r
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem integral_sq_mul_abs_le_of_le_psi (hc : 4 ≤ c) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) {F : ℝ → ℝ} (hF : ∀ r, |F r| ≤ psiC c L w r) :
    ∫ r, F r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (psi_sq_mul_abs_integrable hc hw hwL) (Eventually.of_forall fun r => ?_))
    (integral_psi_sq_mul_abs_le hc hw hwL)
  have h : F r ^ 2 ≤ psiC c L w r ^ 2 := by
    rw [← sq_abs (F r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF r) 2
  exact mul_le_mul_of_nonneg_right h (abs_nonneg r)

noncomputable def momMaj (C : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r
    + C ^ 2 * ((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))

theorem momMaj_integrable (C : ℝ) : Integrable (momMaj C) := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  exact h1.add ((h2.add h3).const_mul _)

theorem integral_momMaj (C : ℝ) : ∫ r, momMaj C r = 8 + 2 * C ^ 2 := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  have e1 : ∫ r, (Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r = 8 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have e2 : ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r = 1 := by
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  have e3 : ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r) = 1 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) volume
    rw [hneg]
    exact e2
  have h23 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := h2.add h3
  unfold momMaj
  calc ∫ r, ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r
        + C ^ 2 * ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)))
      = (∫ r, (Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r)
        + ∫ r, C ^ 2 * ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
        integral_add h1 (h23.const_mul _)
    _ = 8 + C ^ 2 * ((∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r)
          + ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := by
        rw [e1, integral_const_mul]
        congr 2
        exact integral_add h2 h3
    _ = 8 + 2 * C ^ 2 := by rw [e2, e3]; ring

theorem sq_mul_sq_le_momMaj {F : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) (r : ℝ) :
    F r ^ 2 * r ^ 2 ≤ momMaj C r := by
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  have hsq : ∀ s : ℝ, 1 < s → F r ^ 2 * s ^ 2 * s ^ 2 ≤ C ^ 2 → F r ^ 2 * s ^ 2 ≤ C ^ 2 * s ^ (-2:ℝ) := by
    intro s hs h
    have hs0 : 0 < s := by linarith
    rw [Real.rpow_neg hs0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h
  unfold momMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have hb : F r ^ 2 * r ^ 2 ≤ 4 := by
      have := h1 r
      have h0 : 0 ≤ |F r| * |r| := by positivity
      calc F r ^ 2 * r ^ 2 = (|F r| * |r|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = 4 := by norm_num
    nlinarith [hind r, hind (-r), sq_nonneg C]
  · rw [Set.indicator_of_notMem h, zero_add]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    have hFsq : F r ^ 2 * r ^ 2 * r ^ 2 ≤ C ^ 2 := by
      have := h2 r
      have h0 : 0 ≤ |F r| * r ^ 2 := by positivity
      calc F r ^ 2 * r ^ 2 * r ^ 2 = (|F r| * r ^ 2) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ C ^ 2 := pow_le_pow_left₀ h0 this 2
    rcases h with h | h
    ·
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith), zero_add]
      have := hsq (-r) (by linarith) (by simpa using hFsq)
      simpa using this
    ·
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith), add_zero]
      exact hsq r h hFsq

theorem integrable_sq_mul_sq_of_bounds {F : ℝ → ℝ} {C : ℝ} (hFc : Continuous F)
    (hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    Integrable (fun r => F r ^ 2 * r ^ 2) := by
  refine (momMaj_integrable C).mono' (by fun_prop) (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_sq_le_momMaj hC h1 h2 r

theorem integral_sq_mul_sq_le_of_bounds {F : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    ∫ r, F r ^ 2 * r ^ 2 ≤ 8 + 2 * C ^ 2 := by
  rw [← integral_momMaj C]
  exact integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (momMaj_integrable C) (Eventually.of_forall fun r => sq_mul_sq_le_momMaj hC h1 h2 r)

end PsiC
end Zeta23

end
end

section
noncomputable section

open Complex MeasureTheory Real Set Filter Topology

namespace Zeta23

structure AdmWindow (v : ℝ → ℝ) (L w c : ℝ) : Prop where
  one_le_w : 1 ≤ w
  w8 : 8 * w ≤ L
  four_le_c : 4 ≤ c
  even : ∀ u, v (-u) = v u
  nonneg : ∀ u, 0 ≤ v u
  le_one : ∀ u, v u ≤ 1
  contDiff : ContDiff ℝ 2 v
  support : ∀ u, L / 2 ≤ |u| → v u = 0
  l1_deriv : ∫ u, |deriv v u| ≤ 2
  l1_deriv_sq : ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2
  l1_deriv2 : ∫ u, |deriv (deriv v) u| ≤ c / w
  l1_deriv2_sq : ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c / w

namespace AdmWindow

section Defs
variable (v : ℝ → ℝ) (L : ℝ)

def vHat (z : ℂ) : ℂ := paperFT (fun u => (v u : ℂ)) z

def vHatR (r : ℝ) : ℝ := (vHat v r).re

def VPhi (z : ℂ) : ℂ := paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) z
def VPhiR (r : ℝ) : ℝ := (VPhi v r).re

def Av (y : ℝ) : ℝ := Params.autocorr v y

def gv (y : ℝ) : ℝ := Params.autocorr (fun u => v u ^ 2) y

def av : ℝ := L⁻¹ * ∫ u, v u ^ 2
def bv : ℝ := L⁻¹ * ∫ u, v u ^ 4

def localFun : PrimeSide.LocalFun := ⟨vHatR v, VPhiR v, Av v, gv v, av v L, bv v L⟩

end Defs

variable {v : ℝ → ℝ} {L w c : ℝ}

section Basic
variable (hW : AdmWindow v L w c)
include hW

lemma w_pos : 0 < w := lt_of_lt_of_le one_pos hW.one_le_w
lemma L_pos : 0 < L := by linarith [hW.one_le_w, hW.w8]
lemma two_w_le : 2 * w ≤ L := by linarith [hW.one_le_w, hW.w8]
lemma c_nonneg : 0 ≤ c := le_trans (by norm_num) hW.four_le_c

lemma continuous : Continuous v := hW.contDiff.continuous

lemma eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc (-(L / 2)) (L / 2)) : v u = 0 := by
  apply hW.support
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]

lemma hasCompactSupport : HasCompactSupport v :=
  HasCompactSupport.intro isCompact_Icc fun _ hu => hW.eq_zero_of_not_mem hu

lemma integrable : Integrable v := hW.continuous.integrable_of_hasCompactSupport hW.hasCompactSupport

lemma sq_even (u : ℝ) : v (-u) ^ 2 = v u ^ 2 := by rw [hW.even]

lemma sq_eq_zero (u : ℝ) (hu : L / 2 ≤ |u|) : v u ^ 2 = 0 := by
  rw [hW.support u hu, zero_pow two_ne_zero]

lemma sq_hasCompactSupport : HasCompactSupport (fun u => v u ^ 2) :=
  hW.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)

lemma sq_continuous : Continuous (fun u => v u ^ 2) := hW.continuous.pow 2

lemma integrable_pow {n : ℕ} (hn : 0 < n) : Integrable (fun u => v u ^ n) :=
  (hW.continuous.pow n).integrable_of_hasCompactSupport
    (hW.hasCompactSupport.comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))

lemma vC_continuous : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hW.continuous

lemma vC_hasCompactSupport : HasCompactSupport (fun u => (v u : ℂ)) :=
  hW.hasCompactSupport.comp_left Complex.ofReal_zero

lemma vC_contDiff : ContDiff ℝ 2 (fun u => (v u : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp hW.contDiff
  simpa [Function.comp_def] using this

lemma vC_supp : ∀ u, (v u : ℂ) ≠ 0 → |u| ≤ L / 2 := by
  intro u hu
  by_contra h
  exact hu (by rw [hW.support u (le_of_lt (not_le.mp h)), ofReal_zero])

lemma vSqC_continuous : Continuous (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp hW.sq_continuous

lemma vSqC_hasCompactSupport : HasCompactSupport (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
  hW.hasCompactSupport.comp_left (g := fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) (by simp)

lemma vSqC_contDiff : ContDiff ℝ 2 (fun u => (((v u) ^ 2 : ℝ) : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp (hW.contDiff.pow 2)
  simpa [Function.comp_def] using this

lemma vSqC_supp : ∀ u, (((v u) ^ 2 : ℝ) : ℂ) ≠ 0 → |u| ≤ L / 2 := by
  intro u hu
  apply hW.vC_supp u
  intro h
  apply hu
  rw [Complex.ofReal_eq_zero] at h
  simp [h]

lemma integral_le : ∫ u, v u ≤ L := by
  have hL : 0 ≤ L := hW.L_pos.le
  have hle : ∀ u, v u ≤ (Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ Icc (-(L / 2)) (L / 2)
    · rw [indicator_of_mem hu]; exact hW.le_one u
    · rw [indicator_of_notMem hu, hW.eq_zero_of_not_mem hu]
  calc ∫ u, v u ≤ ∫ u, (Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u := by
        apply integral_mono hW.integrable _ hle
        exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    _ = L := by
        rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
        ring

lemma sq_le_self (u : ℝ) : v u ^ 2 ≤ v u := by
  have h0 := hW.nonneg u; have h1 := hW.le_one u; nlinarith

lemma integral_sq_le : ∫ u, v u ^ 2 ≤ L :=
  le_trans (integral_mono (hW.integrable_pow two_pos) hW.integrable hW.sq_le_self) hW.integral_le

end Basic

section Bounds
variable (hW : AdmWindow v L w c)
include hW

lemma norm_vHat_le (z : ℂ) : ‖vHat v z‖ ≤ Real.exp (|z.im| * (L / 2)) * L := by
  have hint : Integrable (fun u => (v u : ℂ)) :=
    hW.vC_continuous.integrable_of_hasCompactSupport hW.vC_hasCompactSupport
  have h := norm_paperFT_le hint hW.vC_supp z
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  refine le_trans h ?_
  gcongr
  calc ∫ u, |v u| = ∫ u, v u := by congr 1 with u; exact abs_of_nonneg (hW.nonneg u)
    _ ≤ L := hW.integral_le

lemma norm_vHat_mul_sq_le (z : ℂ) :
    ‖vHat v z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (L / 2)) * ∫ u, |deriv (deriv v) u| := by
  have h := norm_paperFT_mul_sq_le hW.vC_contDiff hW.vC_supp z
  have hd1 : Differentiable ℝ v := hW.contDiff.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv v) := (hW.contDiff.deriv' (n := 1)).differentiable (by norm_num)
  rw [Taper.deriv_ofReal_comp hd1, Taper.deriv_ofReal_comp hd2] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma abs_vHatR_le_norm (r : ℝ) : |vHatR v r| ≤ ‖vHat v r‖ := Complex.abs_re_le_norm _

lemma abs_VPhiR_le_norm (r : ℝ) : |VPhiR v r| ≤ ‖VPhi v r‖ := Complex.abs_re_le_norm _

lemma abs_vHatR_le_L (r : ℝ) : |vHatR v r| ≤ L := by
  refine (hW.abs_vHatR_le_norm r).trans ?_
  simpa using hW.norm_vHat_le (r : ℂ)

lemma abs_vHatR_mul_abs_le (r : ℝ) : |vHatR v r| * |r| ≤ 2 := by
  have h := Taper.norm_paperFT_mul_le (hW.vC_contDiff.of_le (by norm_num)) hW.vC_supp (r : ℂ)
  rw [Taper.deriv_ofReal_comp (hW.contDiff.differentiable (by norm_num))] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  calc |vHatR v r| * |r| ≤ ‖vHat v r‖ * |r| :=
        mul_le_mul_of_nonneg_right (hW.abs_vHatR_le_norm r) (abs_nonneg r)
    _ ≤ ∫ u, |deriv v u| := h
    _ ≤ 2 := hW.l1_deriv

lemma abs_vHatR_mul_sq_le (r : ℝ) : |vHatR v r| * r ^ 2 ≤ c / w := by
  have h := hW.norm_vHat_mul_sq_le (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |vHatR v r| * r ^ 2 ≤ ‖vHat v r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (hW.abs_vHatR_le_norm r) (sq_nonneg r)
    _ ≤ ∫ u, |deriv (deriv v) u| := h
    _ ≤ c / w := hW.l1_deriv2

lemma abs_VPhiR_le_L (r : ℝ) : |VPhiR v r| ≤ L := by
  refine (hW.abs_VPhiR_le_norm r).trans ?_
  have hint : Integrable (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
    hW.vSqC_continuous.integrable_of_hasCompactSupport hW.vSqC_hasCompactSupport
  have h := norm_paperFT_le hint hW.vSqC_supp (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  refine h.trans ?_
  calc ∫ u, |v u ^ 2| = ∫ u, v u ^ 2 := by congr 1 with u; exact abs_of_nonneg (sq_nonneg _)
    _ ≤ L := hW.integral_sq_le

lemma abs_VPhiR_mul_abs_le (r : ℝ) : |VPhiR v r| * |r| ≤ 2 := by
  have h := Taper.norm_paperFT_mul_le (hW.vSqC_contDiff.of_le (by norm_num)) hW.vSqC_supp (r : ℂ)
  have hd1 : Differentiable ℝ (fun u => v u ^ 2) := (hW.contDiff.differentiable (by norm_num)).pow 2
  rw [Taper.deriv_ofReal_comp hd1] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  calc |VPhiR v r| * |r| ≤ ‖VPhi v r‖ * |r| :=
        mul_le_mul_of_nonneg_right (hW.abs_VPhiR_le_norm r) (abs_nonneg r)
    _ ≤ ∫ u, |deriv (fun u => v u ^ 2) u| := h
    _ ≤ 2 := hW.l1_deriv_sq

lemma abs_VPhiR_mul_sq_le (r : ℝ) : |VPhiR v r| * r ^ 2 ≤ c / w := by
  have h := norm_paperFT_mul_sq_le hW.vSqC_contDiff hW.vSqC_supp (r : ℂ)
  have hd1 : Differentiable ℝ (fun u => v u ^ 2) := (hW.contDiff.differentiable (by norm_num)).pow 2
  have hd2 : Differentiable ℝ (deriv (fun u => v u ^ 2)) :=
    (((hW.contDiff.pow 2).deriv' (n := 1)).differentiable (by norm_num))
  rw [Taper.deriv_ofReal_comp hd1, Taper.deriv_ofReal_comp hd2] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |VPhiR v r| * r ^ 2 ≤ ‖VPhi v r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (hW.abs_VPhiR_le_norm r) (sq_nonneg r)
    _ ≤ ∫ u, |deriv (deriv fun u => v u ^ 2) u| := h
    _ ≤ c / w := hW.l1_deriv2_sq

lemma abs_vHatR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |vHatR v r| ≤ PrimeSide.psiA c p r := by
  unfold PrimeSide.psiA
  rw [hL, hw]
  split_ifs with hr
  · exact hW.abs_vHatR_le_L r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (hW.abs_vHatR_le_L r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact hW.abs_vHatR_mul_abs_le r
    · rw [le_div_iff₀ (by have := hW.w_pos; positivity), show w * r ^ 2 = r ^ 2 * w by ring,
        ← mul_assoc, ← le_div_iff₀ hW.w_pos]
      exact hW.abs_vHatR_mul_sq_le r

lemma abs_VPhiR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |VPhiR v r| ≤ PrimeSide.psiA c p r := by
  unfold PrimeSide.psiA
  rw [hL, hw]
  split_ifs with hr
  · exact hW.abs_VPhiR_le_L r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (hW.abs_VPhiR_le_L r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact hW.abs_VPhiR_mul_abs_le r
    · rw [le_div_iff₀ (by have := hW.w_pos; positivity), show w * r ^ 2 = r ^ 2 * w by ring,
        ← mul_assoc, ← le_div_iff₀ hW.w_pos]
      exact hW.abs_VPhiR_mul_sq_le r

end Bounds

section Fourier
variable (hW : AdmWindow v L w c)
include hW

omit hW in
lemma vHat_ofReal (heven : ∀ u, v (-u) = v u) (r : ℝ) : vHat v r = (vHatR v r : ℂ) :=
  Taper.paperFT_ofReal_eq_re (v := v) heven r

lemma vHat_ofReal' (r : ℝ) : vHat v r = (vHatR v r : ℂ) := vHat_ofReal hW.even r

lemma VPhi_ofReal (r : ℝ) : VPhi v r = (VPhiR v r : ℂ) :=
  Taper.paperFT_ofReal_eq_re (v := fun u => v u ^ 2) hW.sq_even r

lemma vHatR_even (r : ℝ) : vHatR v (-r) = vHatR v r := by
  simp only [vHatR, vHat, Complex.ofReal_neg, Taper.paperFT_neg_of_even hW.even]

lemma VPhiR_even (r : ℝ) : VPhiR v (-r) = VPhiR v r := by
  simp only [VPhiR, VPhi, Complex.ofReal_neg]
  rw [Taper.paperFT_neg_of_even (v := fun u => v u ^ 2) hW.sq_even]

lemma vHatR_continuous : Continuous (vHatR v) :=
  (Taper.contDiff_re_paperFT_ofReal hW.vC_continuous hW.vC_hasCompactSupport 0).continuous

lemma VPhiR_continuous : Continuous (VPhiR v) :=
  (Taper.contDiff_re_paperFT_ofReal hW.vSqC_continuous hW.vSqC_hasCompactSupport 0).continuous

lemma VPhiR_contDiff_one : ContDiff ℝ 1 (VPhiR v) :=
  Taper.contDiff_re_paperFT_ofReal hW.vSqC_continuous hW.vSqC_hasCompactSupport 1

lemma VPhiR_zero : VPhiR v 0 = av v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [VPhiR, VPhi, Complex.ofReal_zero, Taper.paperFT_ofReal_zero, Complex.ofReal_re, av,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

lemma gv_zero : gv v 0 = bv v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [gv, Params.autocorr, bv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  congr 1; funext u; rw [add_zero]; ring

lemma Av_zero : Av v 0 = av v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [Av, Params.autocorr, av, mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  congr 1; funext u; rw [add_zero, sq]

lemma vHatR_sq_eq (r : ℝ) : ((vHatR v r) ^ 2 : ℂ) = paperFT (fun u => (Av v u : ℂ)) r := by
  have h := Taper.paperFT_autocorr (v := v) hW.even hW.continuous hW.hasCompactSupport r
  have h2 : paperFT (fun u => (v u : ℂ)) r = (vHatR v r : ℂ) := hW.vHat_ofReal' r
  rw [h2] at h
  exact h.symm

lemma VPhiR_sq_eq (r : ℝ) : ((VPhiR v r) ^ 2 : ℂ) = paperFT (fun u => (gv v u : ℂ)) r := by
  have h := Taper.paperFT_autocorr (v := fun u => v u ^ 2) hW.sq_even hW.sq_continuous
    hW.sq_hasCompactSupport r
  have h2 : paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) r = (VPhiR v r : ℂ) := hW.VPhi_ofReal r
  beta_reduce at h
  rw [h2] at h
  exact h.symm

lemma integrable_vHatR_sq : Integrable (fun r => vHatR v r ^ 2) :=
  (Taper.integrable_re_paperFT_sq_and hW.vC_contDiff hW.vC_supp).1

lemma integrable_vHatR_sq_mul_abs : Integrable (fun r => vHatR v r ^ 2 * |r|) :=
  (Taper.integrable_re_paperFT_sq_and hW.vC_contDiff hW.vC_supp).2

lemma integrable_VPhiR_sq : Integrable (fun x => VPhiR v x ^ 2) :=
  (Taper.integrable_re_paperFT_sq_and hW.vSqC_contDiff hW.vSqC_supp).1

lemma integrable_VPhiR_sq_mul_abs : Integrable (fun x => VPhiR v x ^ 2 * |x|) :=
  (Taper.integrable_re_paperFT_sq_and hW.vSqC_contDiff hW.vSqC_supp).2

lemma integrable_mul_shift (y : ℝ) : Integrable fun u => v u * v (u + y) := by
  have hc := hW.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => by
    rw [hW.eq_zero_of_not_mem hu, zero_mul]

lemma gv_nonneg (y : ℝ) : 0 ≤ gv v y :=
  integral_nonneg fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma gv_le_Av (y : ℝ) : gv v y ≤ Av v y := by
  unfold gv Av Params.autocorr
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hW.integrable_mul_shift y) (ae_of_all _ fun u => ?_)
  exact mul_le_mul (hW.sq_le_self _) (hW.sq_le_self _) (sq_nonneg _) (hW.nonneg _)

lemma Av_le (y : ℝ) : Av v y ≤ max (L - |y|) 0 := by
  have h := Taper.autocorr_le_of_support v (M := L / 2) hW.nonneg hW.le_one hW.support y
  rw [show 2 * (L / 2) = L by ring] at h
  exact h

lemma gv_eq_zero {y : ℝ} (hy : L ≤ |y|) : gv v y = 0 :=
  Taper.autocorr_eq_zero_of_support (fun u => v u ^ 2) (M := L / 2) hW.sq_eq_zero (by linarith)

lemma gv_continuous : Continuous (gv v) :=
  Taper.autocorr_continuous_of_support (fun u => v u ^ 2) (M := L / 2) hW.sq_continuous hW.sq_eq_zero

lemma integral_vHatR_sq_mul_cos (y : ℝ) :
    ∫ r, vHatR v r ^ 2 * Real.cos (r * y) = 2 * π * Av v y :=
  Taper.integral_mul_cos_of_paperFT_eq (A := Av v) (G := fun r => vHatR v r ^ 2)
    (Taper.autocorr_continuous_of_even hW.even hW.continuous hW.hasCompactSupport)
    (Taper.autocorr_integrable_of_even hW.even hW.continuous hW.hasCompactSupport)
    hW.integrable_vHatR_sq
    (fun r => by rw [← hW.vHatR_sq_eq r]; push_cast; ring) y

lemma integral_VPhiR_sq_mul_cos (y : ℝ) :
    ∫ x, VPhiR v x ^ 2 * Real.cos (x * y) = 2 * π * gv v y :=
  Taper.integral_mul_cos_of_paperFT_eq (A := gv v) (G := fun r => VPhiR v r ^ 2)
    (Taper.autocorr_continuous_of_even hW.sq_even hW.sq_continuous hW.sq_hasCompactSupport)
    (Taper.autocorr_integrable_of_even hW.sq_even hW.sq_continuous hW.sq_hasCompactSupport)
    hW.integrable_VPhiR_sq
    (fun r => by rw [← hW.VPhiR_sq_eq r]; push_cast; ring) y

lemma integral_vHatR_sq : ∫ r, vHatR v r ^ 2 = 2 * π * av v L * L := by
  have h := hW.integral_vHatR_sq_mul_cos 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  rw [h, hW.Av_zero]
  ring

lemma integral_VPhiR_sq : ∫ r, VPhiR v r ^ 2 = 2 * π * bv v L * L := by
  have h := hW.integral_VPhiR_sq_mul_cos 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  rw [h, hW.gv_zero]
  ring

end Fourier

section Poisson
variable (hW : AdmWindow v L w c)
include hW

lemma vHat_decay : ∃ C, ∀ s : ℝ, ‖paperFT (fun u => (v u : ℂ)) s‖ * (1 + s ^ 2) ≤ C := by
  refine ⟨L + ∫ u, |deriv (deriv v) u|, fun s => ?_⟩
  have h0 := hW.norm_vHat_le s
  have h2 := hW.norm_vHat_mul_sq_le s
  simp only [ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, norm_real,
    Real.norm_eq_abs, sq_abs] at h0 h2
  unfold vHat at h0 h2
  linarith

theorem hasSum_vHatR_mul (T τ τ' : ℝ) :
    HasSum (fun k : ℤ => vHatR v (τ - (T + k * (2 * π / L))) * vHatR v (τ' - (T + k * (2 * π / L))))
      (L * VPhiR v (τ - τ')) := by
  have h := Poisson.hasSum_paperFT_mul_paperFT hW.L_pos hW.continuous hW.support hW.even
    hW.vHat_decay T τ τ'
  have h2 := (Complex.reCLM.hasSum h)
  convert h2 using 1
  · funext k
    simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (v u : ℂ)) = vHat v from rfl, hW.vHat_ofReal', hW.vHat_ofReal']
    norm_cast
  · simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) = VPhi v from rfl, hW.VPhi_ofReal]
    norm_cast

end Poisson

section AB
variable (hW : AdmWindow v L w c)
include hW

lemma bv_le_av : bv v L ≤ av v L := by
  unfold bv av
  have hmono : ∫ u : ℝ, v u ^ 4 ≤ ∫ u : ℝ, v u ^ 2 := by
    refine integral_mono (hW.integrable_pow (by norm_num)) (hW.integrable_pow (by norm_num)) fun u => ?_
    have hp2 : v u ^ 2 ≤ 1 := pow_le_one₀ (hW.nonneg u) (hW.le_one u)
    have hp2n : (0 : ℝ) ≤ v u ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hp2 hp2n]
  exact mul_le_mul_of_nonneg_left hmono (by have := hW.L_pos; positivity)

lemma av_le_one : av v L ≤ 1 := by
  unfold av
  calc L⁻¹ * ∫ u : ℝ, v u ^ 2 ≤ L⁻¹ * L :=
        mul_le_mul_of_nonneg_left hW.integral_sq_le (by have := hW.L_pos; positivity)
    _ = 1 := inv_mul_cancel₀ hW.L_pos.ne'

end AB

end AdmWindow

end Zeta23

end
end

section
noncomputable section

open Real Set MeasureTheory

namespace Zeta23
namespace AdmWindow

theorem localHypsCore {v : ℝ → ℝ} {c : ℝ} (p : PrimeSide.Setting) (hW : AdmWindow v p.L p.w c)
    (hlam : 0 < p.lam) (hlam1 : p.lam ≤ 1) (hl : 1 ≤ p.l) (hX : 1 ≤ p.X)
    (hb : 1 / 2 ≤ bv v p.L) :
    PrimeSide.LocalHypsCore c p (localFun v p.L) := by
  have hc := hW.four_le_c
  have hw := hW.one_le_w
  have hwL := hW.w8
  have hcw : 0 ≤ c / p.w := div_nonneg hW.c_nonneg hW.w_pos.le
  have hψ1 : ∀ r, |vHatR v r| ≤ PsiC.psiC c p.L p.w r := fun r => by
    rw [PsiC.psiC_eq_psiA]; exact hW.abs_vHatR_le_psiA p rfl rfl r
  have hψ2 : ∀ r, |VPhiR v r| ≤ PsiC.psiC c p.L p.w r := fun r => by
    rw [PsiC.psiC_eq_psiA]; exact hW.abs_VPhiR_le_psiA p rfl rfl r
  exact {
    four_le_cϱ := hc
    lam_pos := hlam
    lam_le_one := hlam1
    one_le_w := hw
    w_le := by linarith
    one_le_l := hl
    phiHat_cont := hW.vHatR_continuous
    phiHat_even := hW.vHatR_even
    phiHat_le_L := hW.abs_vHatR_le_L
    phiHat_le_inv := hW.abs_vHatR_mul_abs_le
    phiHat_le_sq := hW.abs_vHatR_mul_sq_le
    phiHat_sq_integrable := hW.integrable_vHatR_sq
    phiHat_sq_mul_abs_integrable := hW.integrable_vHatR_sq_mul_abs
    integral_phiHat_sq_mul_abs_le := PsiC.integral_sq_mul_abs_le_of_le_psi hc hw hwL hψ1
    phiHat_sq_mul_sq_integrable :=
      PsiC.integrable_sq_mul_sq_of_bounds hW.vHatR_continuous hcw hW.abs_vHatR_mul_abs_le
        hW.abs_vHatR_mul_sq_le
    integral_phiHat_sq_mul_sq_le :=
      PsiC.integral_sq_mul_sq_le_of_bounds hcw hW.abs_vHatR_mul_abs_le hW.abs_vHatR_mul_sq_le
    phiHat_sq_integral := hW.integral_vHatR_sq
    phiHat_sq_fourier := hW.integral_vHatR_sq_mul_cos
    g_nonneg := hW.gv_nonneg
    g_le_Aphi := hW.gv_le_Av
    Aphi_le := hW.Av_le
    Phi_contDiff := hW.VPhiR_contDiff_one
    Phi_even := hW.VPhiR_even
    Phi_le_L := hW.abs_VPhiR_le_L
    Phi_le_inv := hW.abs_VPhiR_mul_abs_le
    Phi_le_sq := hW.abs_VPhiR_mul_sq_le
    Phi_sq_integrable := hW.integrable_VPhiR_sq
    Phi_sq_mul_abs_integrable := hW.integrable_VPhiR_sq_mul_abs
    integral_Phi_sq_mul_abs_le := PsiC.integral_sq_mul_abs_le_of_le_psi hc hw hwL hψ2
    Phi_sq_mul_sq_integrable :=
      PsiC.integrable_sq_mul_sq_of_bounds hW.VPhiR_continuous hcw hW.abs_VPhiR_mul_abs_le
        hW.abs_VPhiR_mul_sq_le
    integral_Phi_sq_mul_sq_le :=
      PsiC.integral_sq_mul_sq_le_of_bounds hcw hW.abs_VPhiR_mul_abs_le hW.abs_VPhiR_mul_sq_le
    Phi_zero := hW.VPhiR_zero
    Phi_sq_integral := hW.integral_VPhiR_sq
    Phi_sq_fourier := hW.integral_VPhiR_sq_mul_cos
    poisson := fun τ τ' => hW.hasSum_vHatR_mul p.T τ τ'
    b_ge_half := hb
    b_le_a := hW.bv_le_av
    a_le_one := hW.av_le_one
    psi_integrable := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.psi_integrable hc hw hwL
    psi_sq_integrable := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.psi_sq_integrable hc hw hwL
    integral_psi_Ioi_le := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.integral_psi_Ioi_le hc hw hwL
    integral_psi_sq_le := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.integral_psi_sq_le hc hw hwL
    phiHat_le_psi := hW.abs_vHatR_le_psiA p rfl rfl
    Phi_le_psi := hW.abs_VPhiR_le_psiA p rfl rfl
    PiX_cont := PiX_continuous p.X_pos
    PiX_bound := PiX_abs_le hX }

end AdmWindow
end Zeta23

end
end

section
noncomputable section

open Real Finset
open scoped ArithmeticFunction

namespace Zeta23
namespace ThmD

theorem abel_sum_close {c : ℕ → ℝ} {C₀ : ℝ} (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (hC₀ : ∀ t : ℝ, 2 ≤ t →
      |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - Real.log t ^ 2 / 2| ≤ C₀ * Real.log t) :
    ∀ (L X : ℝ) (g : ℝ → ℝ), 8 ≤ L → X = Real.exp L →
      Differentiable ℝ g → Continuous (deriv g) → (∀ y : ℝ, |deriv g y| ≤ 2) →
      (∀ y : ℝ, L ≤ y → g y = 0) →
      |(∑ n ∈ PrimeSide.primeRange X, c n * g (Real.log n)) - ∫ y in (0:ℝ)..L, g y * y|
        ≤ (2 * |C₀| + 10) * L ^ 2 := by
  classical
  intro L X g hL hX hgd hg'c hg'le hgsupp
  have hL0 : 0 < L := by linarith
  have hX1 : 1 < X := by
    rw [hX]
    calc (1:ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp L := Real.exp_lt_exp.mpr hL0
  have hX0 : 0 < X := by linarith
  have hlogX : Real.log X = L := by rw [hX, Real.log_exp]

  set f : ℝ → ℝ := fun t => g (Real.log t) with hfdef

  have hfderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (deriv g (Real.log t) / t) t := by
    intro t ht
    have h1 := (hgd (Real.log t)).hasDerivAt
    have h2 := Real.hasDerivAt_log ht.ne'
    have := h1.comp t h2
    rw [hfdef]
    exact this.congr_deriv (by ring)
  have hdiff : ∀ t ∈ Set.Icc (1:ℝ) X, DifferentiableAt ℝ f t := fun t ht =>
    (hfderiv t (by linarith [ht.1])).differentiableAt
  have hderiv_eq : Set.EqOn (deriv f) (fun t => deriv g (Real.log t) / t)
      (Set.Icc (1:ℝ) X) := fun t ht => (hfderiv t (by linarith [ht.1])).deriv
  have hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (1:ℝ) X) := by
    apply MeasureTheory.IntegrableOn.congr_fun _ (fun t ht => (hderiv_eq ht).symm)
      measurableSet_Icc
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ContinuousOn.div
    · exact (hg'c.comp_continuousOn (Real.continuousOn_log.mono (by
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        rw [h] at ht
        linarith [ht.1])))
    · exact continuousOn_id
    · intro t ht
      have := ht.1
      intro h
      rw [h] at this
      linarith

  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 (f := f) X hdiff hint
  have hfX : f X = 0 := by
    rw [hfdef]
    simp only
    rw [hlogX]
    exact hgsupp L le_rfl
  rw [hfX, zero_mul, zero_sub] at habel

  have hsum_eq : (∑ n ∈ PrimeSide.primeRange X, c n * g (Real.log n))
      = ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, f k * c k := by
    unfold PrimeSide.primeRange
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro n _
    rw [hfdef, mul_comm]

  have hSIoc : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k := by
    intro t
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, zero_add]
  have hSbound : ∀ t ∈ Set.Ioc (1:ℝ) X,
      |(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - Real.log t ^ 2 / 2| ≤ |C₀| * Real.log t + 1 := by
    intro t ht
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    rw [hSIoc t]
    rcases le_or_gt 2 t with h2 | h2
    · have := hC₀ t h2
      calc |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - Real.log t ^ 2 / 2| ≤ C₀ * Real.log t := this
        _ ≤ |C₀| * Real.log t := mul_le_mul_of_nonneg_right (le_abs_self C₀) hlogt
        _ ≤ |C₀| * Real.log t + 1 := by linarith
    ·
      have hfl : ⌊t⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (by linarith [ht.1] : (0:ℝ) ≤ t)]
        constructor
        · push_cast
          linarith [ht.1]
        · push_cast
          linarith
      rw [hfl]
      have he : Finset.Ioc 0 1 = {1} := rfl
      rw [he, Finset.sum_singleton, hc1]
      have hlt : Real.log t ^ 2 / 2 ≤ 1 := by
        have ha : Real.log t ≤ Real.log 2 := Real.log_le_log (by linarith [ht.1]) h2.le
        have hb : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
          linarith
        nlinarith [hlogt]
      calc |(0:ℝ) - Real.log t ^ 2 / 2| = Real.log t ^ 2 / 2 := by
            rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        _ ≤ 1 := hlt
        _ ≤ |C₀| * Real.log t + 1 := by
            linarith [mul_nonneg (abs_nonneg C₀) hlogt]

  have hlogcont : ContinuousOn Real.log (Set.Icc (1:ℝ) X) := by
    apply Real.continuousOn_log.mono
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0
    rw [h0] at ht
    linarith [ht.1]
  have hi1 : MeasureTheory.IntegrableOn
      (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc (1:ℝ) X) :=
    (integrableOn_mul_sum_Icc c (by norm_num : (0:ℝ) ≤ 1) hint).mono_set
      Set.Ioc_subset_Icc_self
  have hi2 : MeasureTheory.IntegrableOn (fun t => deriv f t * (Real.log t ^ 2 / 2))
      (Set.Ioc (1:ℝ) X) := by
    refine MeasureTheory.IntegrableOn.mono_set ?_ (Set.Ioc_subset_Icc_self)
    exact hint.mul_continuousOn ((hlogcont.pow 2).div_const 2) isCompact_Icc
  have herr : |(∫ t in Set.Ioc (1:ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      - ∫ t in Set.Ioc (1:ℝ) X, deriv f t * (Real.log t ^ 2 / 2)| ≤ (2 * |C₀| + 4) * L ^ 2 := by
    rw [← MeasureTheory.integral_sub hi1 hi2]

    have hmajint : MeasureTheory.IntegrableOn
        (fun t => 2 * |C₀| * Real.log t / t + 2 / t) (Set.Ioc (1:ℝ) X) := by
      refine MeasureTheory.IntegrableOn.mono_set ?_ (Set.Ioc_subset_Icc_self)
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.add
      · apply ContinuousOn.div (hlogcont.const_smul (2 * |C₀|) |>.congr ?_) continuousOn_id ?_
        · intro t ht
          simp [smul_eq_mul]
        · intro t ht h0
          simp only [id_eq] at h0
          rw [h0] at ht
          linarith [ht.1]
      · apply ContinuousOn.div continuousOn_const continuousOn_id ?_
        intro t ht h0
        simp only [id_eq] at h0
        rw [h0] at ht
        linarith [ht.1]
    have hptw : ∀ t ∈ Set.Ioc (1:ℝ) X,
        |deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - deriv f t * (Real.log t ^ 2 / 2)|
          ≤ 2 * |C₀| * Real.log t / t + 2 / t := by
      intro t ht
      have ht1 : 1 < t := ht.1
      have ht0 : 0 < t := by linarith
      have hfd : deriv f t = deriv g (Real.log t) / t :=
        hderiv_eq ⟨ht1.le, ht.2⟩
      have hfdabs : |deriv f t| ≤ 2 / t := by
        rw [hfd, abs_div, abs_of_pos ht0]
        exact div_le_div_of_nonneg_right (hg'le _) ht0.le
      have e : deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
          - deriv f t * (Real.log t ^ 2 / 2)
          = deriv f t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - Real.log t ^ 2 / 2) := by ring
      rw [e, abs_mul]
      calc |deriv f t| * |(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - Real.log t ^ 2 / 2|
          ≤ (2 / t) * (|C₀| * Real.log t + 1) := by
            apply mul_le_mul hfdabs (hSbound t ht) (abs_nonneg _) (by positivity)
        _ = 2 * |C₀| * Real.log t / t + 2 / t := by
            field_simp
            try ring
    have hmono : |∫ t in Set.Ioc (1:ℝ) X,
        (deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - deriv f t * (Real.log t ^ 2 / 2))|
        ≤ ∫ t in Set.Ioc (1:ℝ) X, (2 * |C₀| * Real.log t / t + 2 / t) := by
      calc |∫ t in Set.Ioc (1:ℝ) X,
          (deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - deriv f t * (Real.log t ^ 2 / 2))|
          ≤ ∫ t in Set.Ioc (1:ℝ) X,
            |deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - deriv f t * (Real.log t ^ 2 / 2)| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioc (1:ℝ) X, (2 * |C₀| * Real.log t / t + 2 / t) := by
            apply MeasureTheory.setIntegral_mono_on ((hi1.sub hi2).abs) hmajint
              measurableSet_Ioc hptw

    have hmaj_eval : ∫ t in Set.Ioc (1:ℝ) X, (2 * |C₀| * Real.log t / t + 2 / t)
        = |C₀| * L ^ 2 + 2 * L := by
      rw [← intervalIntegral.integral_of_le hX1.le]
      have hH : ∀ t ∈ Set.uIcc (1:ℝ) X, HasDerivAt
          (fun t => |C₀| * Real.log t ^ 2 + 2 * Real.log t)
          (2 * |C₀| * Real.log t / t + 2 / t) t := by
        intro t ht
        rw [Set.uIcc_of_le hX1.le] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlog := Real.hasDerivAt_log ht0.ne'
        have h1 : HasDerivAt (fun t => |C₀| * Real.log t ^ 2)
            (|C₀| * (2 * Real.log t * t⁻¹)) t := by
          have := ((hlog.pow 2)).const_mul |C₀|
          exact this.congr_deriv (by push_cast; ring)
        have h2 : HasDerivAt (fun t => 2 * Real.log t) (2 * t⁻¹) t := hlog.const_mul 2
        have := h1.add h2
        exact this.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH ?_]
      · rw [hlogX, Real.log_one]
        try ring
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hX1.le]
        apply ContinuousOn.add
        · apply ContinuousOn.div ?_ continuousOn_id ?_
          · exact (hlogcont.const_smul (2 * |C₀|)).congr (fun t ht => by simp [smul_eq_mul])
          · intro t ht h0
            simp only [id_eq] at h0
            rw [h0] at ht
            linarith [ht.1]
        · apply ContinuousOn.div continuousOn_const continuousOn_id ?_
          intro t ht h0
          simp only [id_eq] at h0
          rw [h0] at ht
          linarith [ht.1]
    rw [hmaj_eval] at hmono
    calc |∫ t in Set.Ioc (1:ℝ) X,
        (deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - deriv f t * (Real.log t ^ 2 / 2))|
        ≤ |C₀| * L ^ 2 + 2 * L := hmono
      _ ≤ (2 * |C₀| + 4) * L ^ 2 := by
          nlinarith [abs_nonneg C₀, sq_nonneg L]

  have hmain : ∫ t in Set.Ioc (1:ℝ) X, deriv f t * (Real.log t ^ 2 / 2)
      = -∫ y in (0:ℝ)..L, g y * y := by
    rw [← intervalIntegral.integral_of_le hX1.le]
    rw [intervalIntegral.integral_congr (g := fun t => (deriv g (Real.log t) / t)
        * (Real.log t ^ 2 / 2)) (by
      rw [Set.uIcc_of_le hX1.le]
      intro t ht
      simp only
      rw [hderiv_eq ht])]
    have hsub : ∫ t in (1:ℝ)..X, (deriv g (Real.log t) / t) * (Real.log t ^ 2 / 2)
        = ∫ y in (0:ℝ)..L, deriv g y * (y ^ 2 / 2) := by
      have hXL : Real.exp L = X := hX.symm
      have himg : Real.exp '' Set.uIcc (0:ℝ) L ⊆ {t : ℝ | 0 < t} := by
        rintro t ⟨y, _, rfl⟩
        exact Real.exp_pos y
      have hgcont : ContinuousOn (fun t => (deriv g (Real.log t) / t)
          * (Real.log t ^ 2 / 2)) {t : ℝ | 0 < t} := by
        have hlogc : ContinuousOn Real.log {t : ℝ | 0 < t} := by
          apply Real.continuousOn_log.mono
          intro t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro h0
          rw [h0] at ht
          exact lt_irrefl 0 (Set.mem_setOf_eq ▸ ht)
        apply ContinuousOn.mul
        · apply ContinuousOn.div (hg'c.comp_continuousOn hlogc) continuousOn_id
          intro t ht h0
          simp only [id_eq] at h0
          rw [h0] at ht
          exact lt_irrefl 0 (Set.mem_setOf_eq ▸ ht)
        · exact (hlogc.pow 2).div_const 2
      have := intervalIntegral.integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp)
        (g := fun t => (deriv g (Real.log t) / t) * (Real.log t ^ 2 / 2)) (a := (0:ℝ)) (b := L)
        (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
        (hgcont.mono himg)
      rw [Real.exp_zero, hXL] at this
      rw [← this]
      apply intervalIntegral.integral_congr
      intro y hy
      simp only [Function.comp_apply]
      rw [Real.log_exp]
      have he : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
      field_simp
      try ring
    rw [hsub]
    have hv : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
      intro y _
      have := (hasDerivAt_pow 2 y).div_const 2
      exact this.congr_deriv (by push_cast; ring)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g) (u' := deriv g) (v := fun y : ℝ => y ^ 2 / 2) (v' := fun y : ℝ => y)
      (fun y _ => (hgd y).hasDerivAt) hv (hg'c.intervalIntegrable 0 L)
      (continuous_id.intervalIntegrable 0 L)
    have hgL : g L = 0 := hgsupp L le_rfl
    rw [hgL] at hparts
    have e2 : ∫ y in (0:ℝ)..L, deriv g y * (y ^ 2 / 2)
        = -∫ y in (0:ℝ)..L, g y * y := by
      have : (∫ y in (0:ℝ)..L, g y * y)
          = 0 * (L ^ 2 / 2) - g 0 * (0 ^ 2 / 2) - ∫ y in (0:ℝ)..L, deriv g y * (y ^ 2 / 2) :=
        hparts
      have e3 : (0:ℝ) * (L ^ 2 / 2) - g 0 * (0 ^ 2 / 2) = 0 := by ring
      rw [e3, zero_sub] at this
      linarith
    exact e2

  rw [hsum_eq, habel]
  have e : -(∫ t in Set.Ioc (1:ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      - ∫ y in (0:ℝ)..L, g y * y
      = -((∫ t in Set.Ioc (1:ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
          - ∫ t in Set.Ioc (1:ℝ) X, deriv f t * (Real.log t ^ 2 / 2))
        - ((∫ t in Set.Ioc (1:ℝ) X, deriv f t * (Real.log t ^ 2 / 2))
          + ∫ y in (0:ℝ)..L, g y * y) := by ring
  rw [e]
  have hzero : (∫ t in Set.Ioc (1:ℝ) X, deriv f t * (Real.log t ^ 2 / 2))
      + ∫ y in (0:ℝ)..L, g y * y = 0 := by
    rw [hmain]
    ring
  rw [hzero]
  calc |-((∫ t in Set.Ioc (1:ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        - ∫ t in Set.Ioc (1:ℝ) X, deriv f t * (Real.log t ^ 2 / 2)) - 0|
      = |(∫ t in Set.Ioc (1:ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        - ∫ t in Set.Ioc (1:ℝ) X, deriv f t * (Real.log t ^ 2 / 2)| := by
        rw [sub_zero, abs_neg]
    _ ≤ (2 * |C₀| + 4) * L ^ 2 := herr
    _ ≤ (2 * |C₀| + 10) * L ^ 2 := by
        nlinarith [abs_nonneg C₀, sq_nonneg L]

theorem sumA2g_close (hcheb : Zeta23.ChebyshevMertens) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L X : ℝ) (g : ℝ → ℝ), 8 ≤ L → X = Real.exp L →
      Differentiable ℝ g → Continuous (deriv g) → (∀ y : ℝ, |deriv g y| ≤ 2) →
      (∀ y : ℝ, L ≤ y → g y = 0) →
      |PrimeSide.sumA2g X g - ∫ y in (0:ℝ)..L, g y * y| ≤ C * L ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := hcheb.cheb2a
  refine ⟨2 * |C₀| + 10, by positivity, fun L X g hL hX hgd hg'c hg'le hgsupp => ?_⟩
  exact abel_sum_close (c := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 / n)
    (by simp) (by simp [ArithmeticFunction.vonMangoldt_apply_one]) hC₀ L X g hL hX hgd hg'c
    hg'le hgsupp

end ThmD
end Zeta23

end
end

section
noncomputable section

open Real Filter

namespace Zeta23
namespace ThmD

structure DataD (P : Params) extends PrimeSide.Data P where

  JT : ℝ → ℝ

variable {P : Params} (D : DataD P)

structure FactsD : Prop where
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w

  ab_range : ∀ᶠ T in atTop,
    1 / 2 ≤ D.bT T ∧ D.bT T ≤ D.aT T ∧ D.aT T ≤ 1 ∧ 0 ≤ D.JT T ∧ D.JT T ≤ 1
  rvm : EvBound (fun T => D.Ncnt T - T * ell1 T / (2 * π)) l
  muints2 : EvBound (fun T => D.intMu2 T - T * ell1 T ^ 2 / (4 * π ^ 2))
      (fun T => T * ell1 T ^ 2 / (4 * π ^ 2) / l T ^ 2)
  prop_trace : EvBound (fun T => D.trG T - D.aT T * P.L T * D.Ncnt T)
      (fun T => P.L T * Real.sqrt (P.X T))
  lem_ends : EvBound (fun T => D.trG2 T - D.Mtot T)
      (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T))
  Msplit : ∀ᶠ T in atTop, D.Mtot T =
      D.Mmumu T + D.MPP T + 2 * D.MmuP T + 2 * D.MmuPi T + 2 * D.MPPi T + D.MPiPi T
  prop_mumu : EvBound (fun T => D.Mmumu T - 2 * π * D.bT T * P.L T * D.intMu2 T)
      (fun T => l T ^ 2 * Real.log (P.L T))
  prop_PP : EvBound (fun T => D.MPP T - T / π * D.sumL2g T) (fun T => P.L T ^ 2 * P.X T)

  sumJ : EvBound (fun T => D.sumL2g T - P.L T ^ 3 / 2 * D.JT T) (fun T => P.L T ^ 2)
  cross_muP : EvBound D.MmuP (fun T => l T * Real.sqrt (P.X T))
  cross_muPi : EvBound D.MmuPi (fun T => l T * P.L T * Real.sqrt (P.X T))
  cross_PPi : EvBound D.MPPi (fun T => P.L T * P.X T)
  cross_PiPi : EvBound D.MPiPi (fun T => P.L T * P.X T / T)

theorem tr2D_pointwise (T L ℓ lT X E S I2 b J G2 w CR Cμ Cs : ℝ)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hl : 1 ≤ lT) (hlog : 1 ≤ Real.log lT) (hX : 1 ≤ X)
    (hℓl : lT ≤ ℓ) (hLl : L ≤ lT) (hw : 1 ≤ w) (hL2w : 2 * w ≤ L)
    (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hJ0 : 0 ≤ J)
    (hE0 : 0 ≤ E) (hEw : w / L ≤ E) (hEmid : (lT ^ 2 + X) * Real.log lT / (T * lT) ≤ E)
    (hCR : 0 ≤ CR) (hCμ : 0 ≤ Cμ) (hCs : 0 ≤ Cs)
    (hR : |G2 - (2 * π * b * L * I2 + T / π * S)| ≤ CR * (L * lT * Real.log lT * (lT ^ 2 + X)))
    (hμ : |I2 - T * ℓ ^ 2 / (4 * π ^ 2)| ≤ Cμ * (T * ℓ ^ 2 / (4 * π ^ 2) / lT ^ 2))
    (hSJ : |S - L ^ 3 * J / 2| ≤ Cs * L ^ 2) :
    |G2 - T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)|
      ≤ (4 * π * CR + 2 * Cμ + 4 * Cs) * (E * (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J))) := by
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < lT := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := le_trans hl hℓl
  have hlog0 : 0 ≤ Real.log lT := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hb0 : 0 < b := by linarith
  set M₂ := T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) with hM₂def

  have hMa : T * L * ℓ ^ 2 / (4 * π) ≤ M₂ := by
    rw [hM₂def]
    have h1 : T * L * ℓ ^ 2 / (4 * π) = T * L / (2 * π) * (ℓ ^ 2 / 2) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg ℓ, sq_nonneg L]
  have hM0 : 0 ≤ M₂ := le_trans (by positivity) hMa
  have hEM0 : 0 ≤ E * M₂ := mul_nonneg hE0 hM0
  have hE_L : 1 / L ≤ E := le_trans (by gcongr) hEw
  have hE_l2 : 1 / lT ^ 2 ≤ E := by
    refine le_trans ?_ hE_L
    rw [div_le_div_iff₀ (by positivity) hL0, one_mul, one_mul]
    calc L ≤ lT := hLl
      _ = lT * 1 := (mul_one _).symm
      _ ≤ lT * lT := by gcongr
      _ = lT ^ 2 := (sq lT).symm

  have hA : L * lT * Real.log lT * (lT ^ 2 + X) ≤ 4 * π * (E * M₂) := by
    have h1 : (lT ^ 2 + X) * Real.log lT / (T * lT) * (T * L * ℓ ^ 2 / (4 * π)) ≤ E * M₂ :=
      mul_le_mul hEmid hMa (by positivity) hE0
    have h2 : 4 * π * ((lT ^ 2 + X) * Real.log lT / (T * lT) * (T * L * ℓ ^ 2 / (4 * π)))
        = L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT := by
      field_simp
    have h3 : L * lT * Real.log lT * (lT ^ 2 + X)
        ≤ L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT := by
      rw [le_div_iff₀ hl0]
      have hll : lT * lT ≤ ℓ ^ 2 := by
        rw [sq]
        exact mul_le_mul hℓl hℓl hl0.le hℓ0.le
      have h0 : 0 ≤ L * Real.log lT * (lT ^ 2 + X) := by positivity
      calc L * lT * Real.log lT * (lT ^ 2 + X) * lT
          = L * Real.log lT * (lT ^ 2 + X) * (lT * lT) := by ring
        _ ≤ L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 := by gcongr
    calc L * lT * Real.log lT * (lT ^ 2 + X)
        ≤ L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT := h3
      _ = 4 * π * ((lT ^ 2 + X) * Real.log lT / (T * lT) * (T * L * ℓ ^ 2 / (4 * π))) := h2.symm
      _ ≤ 4 * π * (E * M₂) := by gcongr

  have hB1 : |2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2))| ≤ 2 * Cμ * (E * M₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * π * b * L)]
    calc 2 * π * b * L * |I2 - T * ℓ ^ 2 / (4 * π ^ 2)|
        ≤ 2 * π * 1 * L * (Cμ * (T * ℓ ^ 2 / (4 * π ^ 2) / lT ^ 2)) := by gcongr
      _ = 2 * Cμ * ((1 / lT ^ 2) * (T * L * ℓ ^ 2 / (4 * π))) := by
          field_simp
          try ring
      _ ≤ 2 * Cμ * ((1 / lT ^ 2) * M₂) := by
          have h0 : (0:ℝ) ≤ 1 / lT ^ 2 := by positivity
          gcongr
      _ ≤ 2 * Cμ * (E * M₂) := by gcongr

  have hB3 : |T / π * (S - L ^ 3 * J / 2)| ≤ 4 * Cs * (E * M₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ T / π)]
    calc T / π * |S - L ^ 3 * J / 2| ≤ T / π * (Cs * L ^ 2) := by gcongr
      _ = 4 * Cs * ((L / ℓ ^ 2) * (T * L * ℓ ^ 2 / (4 * π))) := by
          field_simp
          try ring
      _ ≤ 4 * Cs * ((1 / L) * M₂) := by
          have hLℓ2 : L / ℓ ^ 2 ≤ 1 / L := by
            rw [div_le_div_iff₀ (by positivity) hL0]
            have hLℓ : L ≤ ℓ := le_trans hLl hℓl
            nlinarith
          have h0 : (0:ℝ) ≤ L / ℓ ^ 2 := by positivity
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc L / ℓ ^ 2 * (T * L * ℓ ^ 2 / (4 * π)) ≤ 1 / L * (T * L * ℓ ^ 2 / (4 * π)) := by
                gcongr
            _ ≤ 1 / L * M₂ := by
                have : (0:ℝ) ≤ 1 / L := by positivity
                gcongr
      _ ≤ 4 * Cs * (E * M₂) := by gcongr

  have hsplit : (2 * π * b * L * I2 + T / π * S) - M₂
      = 2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2)) + T / π * (S - L ^ 3 * J / 2) := by
    rw [hM₂def]
    field_simp
    ring
  calc |G2 - M₂|
      ≤ |G2 - (2 * π * b * L * I2 + T / π * S)|
        + |(2 * π * b * L * I2 + T / π * S) - M₂| := abs_sub_le _ _ _
    _ ≤ CR * (L * lT * Real.log lT * (lT ^ 2 + X))
        + (|2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2))| + |T / π * (S - L ^ 3 * J / 2)|) := by
        gcongr
        rw [hsplit]
        exact abs_add_le _ _
    _ ≤ CR * (4 * π * (E * M₂)) + (2 * Cμ * (E * M₂) + 4 * Cs * (E * M₂)) := by
        gcongr
    _ = (4 * π * CR + 2 * Cμ + 4 * Cs) * (E * M₂) := by ring

theorem eventually_const_mul_le_half {f : ℝ → ℝ} (hf : Tendsto f atTop (nhds 0)) {C : ℝ}
    (hC : 0 < C) : ∀ᶠ T in atTop, C * f T ≤ 1 / 2 := by
  filter_upwards [hf.eventually (Iio_mem_nhds (show (0:ℝ) < 1 / (2 * C) by positivity))] with T hT
  rw [lt_div_iff₀ (by positivity)] at hT
  linarith

set_option maxHeartbeats 800000 in

theorem ratioD_pointwise (T L ℓ lT E N G G2 A aa b J C₁ C₂ : ℝ)
    (hT : 1 ≤ T) (hL : 0 < L) (hℓ1 : 1 ≤ ℓ) (hℓl : lT ≤ ℓ) (hN0 : 0 < N) (hE0 : 0 ≤ E)
    (hET : 1 / T ≤ E) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : 1 / 2 ≤ aa) (hb : 1 / 2 ≤ b) (hJ0 : 0 ≤ J)
    (hs1 : C₁ * E ≤ 1 / 2) (hs2 : C₂ * E ≤ 1 / 2) (hTA : 2 * π * A ≤ T)
    (h1 : |G - aa * L * N| ≤ C₁ * (E * (aa * L * N)))
    (h2 : |G2 - T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)|
      ≤ C₂ * (E * (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J))))
    (hN : |N - T * ℓ / (2 * π)| ≤ A * lT) :
    |G ^ 2 / G2 - cRatio (L / ℓ) aa b J * N|
      ≤ 2 * (2 * π * A + 5 * C₁ + C₂) * (E * (cRatio (L / ℓ) aa b J * N)) := by
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha0 : 0 < aa := by linarith
  have hb0 : 0 < b := by linarith
  set M₂ := T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) with hM₂def
  have hden : 0 < b * ℓ ^ 2 + L ^ 2 * J := by
    have h1' : 0 < b * ℓ ^ 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg L) hJ0]
  have hM0 : 0 < M₂ := by
    rw [hM₂def]
    positivity
  set Φ₀ := cRatio (L / ℓ) aa b J * N with hΦ₀def
  have hdenR : 0 < b + (L / ℓ) ^ 2 * J := by
    have : 0 ≤ (L / ℓ) ^ 2 * J := by positivity
    linarith
  have hF0 : 0 < cRatio (L / ℓ) aa b J := by
    unfold cRatio
    apply div_pos (by positivity) hdenR
  have hΦ0 : 0 < Φ₀ := mul_pos hF0 hN0
  have key : Φ₀ * M₂ = (aa * L) ^ 2 * N * (T * ℓ / (2 * π)) := by
    rw [hΦ₀def, hM₂def]
    unfold cRatio
    field_simp
    try ring
  set α := G - aa * L * N with hαdef
  set bb := G2 - M₂ with hbbdef
  set δ := N - T * ℓ / (2 * π) with hδdef
  have hbb : |bb| ≤ C₂ * (E * M₂) := h2
  have hG2low : M₂ / 2 ≤ G2 := by
    have hx1 : -(C₂ * (E * M₂)) ≤ bb := (abs_le.mp hbb).1
    have hx2 : C₂ * (E * M₂) ≤ 1 / 2 * M₂ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs2 hM0.le
    have hx3 : bb = G2 - M₂ := hbbdef
    linarith
  have hG2pos : 0 < G2 := lt_of_lt_of_le (by positivity) hG2low
  have hid : G ^ 2 - Φ₀ * G2 = (aa * L) ^ 2 * N * δ + 2 * (aa * L * N) * α + α ^ 2 - Φ₀ * bb := by
    have hG : G = aa * L * N + α := by rw [hαdef]; ring
    have hG2 : G2 = M₂ + bb := by rw [hbbdef]; ring
    rw [hG, hG2, hδdef]
    linear_combination (-1 : ℝ) * key
  have hLN0 : 0 ≤ aa * L * N := by positivity
  have hNup : N ≤ T * ℓ / (2 * π) + A * ℓ := by
    have := (abs_le.mp hN).2
    nlinarith
  have hLN2 : (aa * L * N) ^ 2 ≤ 2 * (Φ₀ * M₂) := by
    rw [key]
    have h' : (aa * L * N) ^ 2 = (aa * L) ^ 2 * N * N := by ring
    rw [h']
    have hc : (aa * L) ^ 2 * N * N ≤ (aa * L) ^ 2 * N * (T * ℓ / (2 * π) + A * ℓ) :=
      mul_le_mul_of_nonneg_left hNup (by positivity)
    have hd : (aa * L) ^ 2 * N * (A * ℓ) ≤ (aa * L) ^ 2 * N * (T * ℓ / (2 * π)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have t1 : |(aa * L) ^ 2 * N * δ| ≤ 2 * π * A * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (aa * L) ^ 2 * N)]
    calc (aa * L) ^ 2 * N * |δ| ≤ (aa * L) ^ 2 * N * (A * ℓ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hN.trans (mul_le_mul_of_nonneg_left hℓl hA)
      _ = 2 * π * A * ((1 / T) * ((aa * L) ^ 2 * N * (T * ℓ / (2 * π)))) := by
          field_simp
          try ring
      _ = 2 * π * A * ((1 / T) * (Φ₀ * M₂)) := by rw [key]
      _ ≤ 2 * π * A * (E * (Φ₀ * M₂)) := by
          have h0 : 0 ≤ Φ₀ * M₂ := by positivity
          gcongr
  have t2 : |2 * (aa * L * N) * α| ≤ 4 * C₁ * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (aa * L * N))]
    calc 2 * (aa * L * N) * |α| ≤ 2 * (aa * L * N) * (C₁ * (E * (aa * L * N))) := by gcongr
      _ = 2 * C₁ * E * (aa * L * N) ^ 2 := by ring
      _ ≤ 2 * C₁ * E * (2 * (Φ₀ * M₂)) := by gcongr
      _ = 4 * C₁ * (E * (Φ₀ * M₂)) := by ring
  have t3 : |α ^ 2| ≤ C₁ * (E * (Φ₀ * M₂)) := by
    rw [abs_pow]
    calc |α| ^ 2 ≤ (C₁ * (E * (aa * L * N))) ^ 2 := by gcongr
      _ = (C₁ * E) * (C₁ * E) * (aa * L * N) ^ 2 := by ring
      _ ≤ (C₁ * E) * (1 / 2) * (2 * (Φ₀ * M₂)) := by
          have h0 : 0 ≤ C₁ * E := by positivity
          gcongr
      _ = C₁ * (E * (Φ₀ * M₂)) := by ring
  have t4 : |Φ₀ * bb| ≤ C₂ * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_pos hΦ0]
    calc Φ₀ * |bb| ≤ Φ₀ * (C₂ * (E * M₂)) := by gcongr
      _ = C₂ * (E * (Φ₀ * M₂)) := by ring
  have hnum : |G ^ 2 - Φ₀ * G2| ≤ (2 * π * A + 5 * C₁ + C₂) * (E * (Φ₀ * M₂)) := by
    rw [hid]
    calc |(aa * L) ^ 2 * N * δ + 2 * (aa * L * N) * α + α ^ 2 - Φ₀ * bb|
        ≤ |(aa * L) ^ 2 * N * δ| + |2 * (aa * L * N) * α| + |α ^ 2| + |Φ₀ * bb| := by
          refine (abs_sub _ _).trans ?_
          linarith [abs_add_three ((aa * L) ^ 2 * N * δ) (2 * (aa * L * N) * α) (α ^ 2)]
      _ ≤ 2 * π * A * (E * (Φ₀ * M₂)) + 4 * C₁ * (E * (Φ₀ * M₂)) + C₁ * (E * (Φ₀ * M₂))
          + C₂ * (E * (Φ₀ * M₂)) := by gcongr
      _ = (2 * π * A + 5 * C₁ + C₂) * (E * (Φ₀ * M₂)) := by ring
  have hq : G ^ 2 / G2 - Φ₀ = (G ^ 2 - Φ₀ * G2) / G2 := by
    field_simp
  rw [hq, abs_div, abs_of_pos hG2pos, div_le_iff₀ hG2pos]
  calc |G ^ 2 - Φ₀ * G2| ≤ (2 * π * A + 5 * C₁ + C₂) * (E * (Φ₀ * M₂)) := hnum
    _ = 2 * (2 * π * A + 5 * C₁ + C₂) * (E * Φ₀) * (M₂ / 2) := by ring
    _ ≤ 2 * (2 * π * A + 5 * C₁ + C₂) * (E * Φ₀) * G2 := by
        have h0 : 0 ≤ 2 * (2 * π * A + 5 * C₁ + C₂) * (E * Φ₀) := by positivity
        gcongr

section assemblyD
variable {D} (h : FactsD D)
include h

private lemma NcntD_lower : ∀ᶠ T in Filter.atTop, T * l T / (4 * π) ≤ D.Ncnt T := by
  obtain ⟨A, hA, hN⟩ := h.rvm.eventually_le
  filter_upwards [hN, Filter.eventually_ge_atTop (4 * π * A), PaperParams.eventually_l_ge 0]
    with T hN hTA hl
  have hπ := Real.pi_pos
  have h1 : -(A * l T) ≤ D.Ncnt T - T * ell1 T / (2 * π) := (abs_le.mp hN).1
  have h2 : T * l T ≤ T * ell1 T :=
    mul_le_mul_of_nonneg_left (PaperParams.l_le_ell1 T) (by nlinarith)
  have h3 : T * l T / (2 * π) ≤ T * ell1 T / (2 * π) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : T * l T / (4 * π) = T * l T / (2 * π) - T * l T / (4 * π) := by ring
  have h5 : A * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma T_le_NcntD : ∀ᶠ T in Filter.atTop, T ≤ 4 * π * D.Ncnt T := by
  filter_upwards [NcntD_lower h, PaperParams.eventually_l_ge 1, Filter.eventually_ge_atTop 0]
    with T hN hl hT
  have hπ := Real.pi_pos
  have : T * l T ≤ 4 * π * D.Ncnt T := by
    rw [div_le_iff₀ (by positivity)] at hN
    linarith
  nlinarith

private lemma NcntD_pos : ∀ᶠ T in Filter.atTop, 0 < D.Ncnt T := by
  filter_upwards [NcntD_lower h, PaperParams.eventually_l_ge 1, Filter.eventually_ge_atTop 1]
    with T hN hl hT
  have hπ := Real.pi_pos
  have h0 : (0:ℝ) < T * l T / (4 * π) := by positivity
  linarith

private lemma regimeD : ∀ᶠ T in Filter.atTop, 1 ≤ T ∧ 1 ≤ l T ∧ 1 ≤ Real.log (l T)
    ∧ 1 ≤ P.L T ∧ 1 ≤ P.X T ∧ P.L T ≤ l T ∧ P.X T ≤ T := by
  have hlam := h.lam_pos
  filter_upwards [Filter.eventually_ge_atTop 1, PaperParams.eventually_l_ge 1,
    PaperParams.eventually_log_l_ge 1, PaperParams.eventually_L_ge P hlam 1,
    PaperParams.eventually_one_le_X P hlam,
    PaperParams.eventually_X_le_T P hlam h.lam_le_one] with T h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, PaperParams.L_le_l P h.lam_le_one (by linarith), h6⟩

private lemma tr1'D : EvBound (fun T => D.trG T - D.aT T * P.L T * D.Ncnt T)
    (fun T => P.calE T * (D.aT T * P.L T * D.Ncnt T)) := by
  obtain ⟨C₁, hC₁, h1⟩ := h.prop_trace.eventually_le
  have hlam := h.lam_pos
  have hw : 0 ≤ P.w := by linarith [h.one_le_w]
  refine EvBound.of_eventually_le (c := 8 * π * C₁) (by positivity) ?_
  filter_upwards [h1, h.ab_range, PaperParams.calE_ge_rpow hlam hw,
    PaperParams.calE_nonneg_eventually hlam hw, T_le_NcntD h, NcntD_pos h,
    Filter.eventually_ge_atTop 1, PaperParams.eventually_L_ge P hlam 1]
    with T h1 hab hEr hE0 hTN hN0 hT1 hL1
  obtain ⟨hb2, hba, ha1, hJ0, hJ1⟩ := hab
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ P.L T := by linarith
  have ha2 : 1 / 2 ≤ D.aT T := le_trans hb2 hba
  have hB : C₁ * (P.L T * Real.sqrt (P.X T))
      ≤ 8 * π * C₁ * (P.calE T * (D.aT T * P.L T * D.Ncnt T)) := by
    have hs : Real.sqrt (P.X T) ≤ T ^ (P.lam / 2 - 1) * T := by
      rw [PaperParams.rpow_half_sub_one_mul hT0]
      exact PaperParams.sqrt_X_le_rpow P hlam hT0
    have hs2 : T ^ (P.lam / 2 - 1) * T ≤ P.calE T * (4 * π * D.Ncnt T) :=
      mul_le_mul hEr hTN hT0.le hE0
    calc C₁ * (P.L T * Real.sqrt (P.X T))
        ≤ C₁ * (P.L T * (P.calE T * (4 * π * D.Ncnt T))) := by gcongr; exact hs.trans hs2
      _ = 4 * π * C₁ * (P.calE T * (P.L T * D.Ncnt T)) := by ring
      _ ≤ 4 * π * C₁ * (P.calE T * ((2 * D.aT T) * P.L T * D.Ncnt T)) := by
          have h2a : (1:ℝ) ≤ 2 * D.aT T := by linarith
          have hnn : 0 ≤ P.calE T := hE0
          have hLN : 0 ≤ P.L T * D.Ncnt T := mul_nonneg hL0 hN0.le
          calc 4 * π * C₁ * (P.calE T * (P.L T * D.Ncnt T))
              = 4 * π * C₁ * (P.calE T * (1 * P.L T * D.Ncnt T)) := by ring
            _ ≤ 4 * π * C₁ * (P.calE T * (2 * D.aT T * P.L T * D.Ncnt T)) := by
                gcongr

      _ = 8 * π * C₁ * (P.calE T * (D.aT T * P.L T * D.Ncnt T)) := by ring
  exact le_trans h1 hB

end assemblyD

section assemblyD2
variable {D} (h : FactsD D)
include h

private def mainTr2D (P : Params) (D : DataD P) (T : ℝ) : ℝ :=
  T * P.L T / (2 * π) * (D.bT T * ell1 T ^ 2 + P.L T ^ 2 * D.JT T)

private lemma tr2_firstD : EvBound
    (fun T => D.trG2 T - (2 * π * D.bT T * P.L T * D.intMu2 T + T / π * D.sumL2g T))
    (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
  have e3 : EvBound (fun T => D.Mmumu T - 2 * π * D.bT T * P.L T * D.intMu2 T)
      (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
    refine h.prop_mumu.mono_right' one_pos ?_
    filter_upwards [regimeD h] with T ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩
    have hlogL : Real.log (P.L T) ≤ Real.log (l T) := Real.log_le_log (by linarith) hLl
    have hlogL0 : 0 ≤ Real.log (P.L T) := Real.log_nonneg hL
    calc l T ^ 2 * Real.log (P.L T) ≤ l T ^ 2 * Real.log (l T) := by gcongr
      _ = 1 * l T * Real.log (l T) * l T := by ring
      _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith
      _ = 1 * (P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := (one_mul _).symm
  have e4 : EvBound (fun T => D.MPP T - T / π * D.sumL2g T)
      (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
    refine h.prop_PP.mono_right' one_pos ?_
    filter_upwards [regimeD h] with T ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩
    calc P.L T ^ 2 * P.X T = P.L T * P.L T * 1 * P.X T := by ring
      _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith
      _ = 1 * (P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := (one_mul _).symm
  have hsqrtX : ∀ᶠ T in Filter.atTop, Real.sqrt (P.X T) ≤ P.X T := by
    filter_upwards [regimeD h] with T ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have e5 : EvBound D.MmuP (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
    refine h.cross_muP.mono_right' one_pos ?_
    filter_upwards [regimeD h, hsqrtX] with T ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ hs
    calc l T * Real.sqrt (P.X T) ≤ l T * P.X T := by gcongr
      _ = 1 * l T * 1 * (0 + P.X T) := by ring
      _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith
      _ = 1 * (P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := (one_mul _).symm
  have e6 : EvBound D.MmuPi (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
    refine h.cross_muPi.mono_right' one_pos ?_
    filter_upwards [regimeD h, hsqrtX] with T ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ hs
    calc l T * P.L T * Real.sqrt (P.X T) ≤ l T * P.L T * P.X T := by gcongr
      _ = P.L T * l T * 1 * (0 + P.X T) := by ring
      _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith
      _ = 1 * (P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := (one_mul _).symm
  have e7 : EvBound D.MPPi (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
    refine h.cross_PPi.mono_right' one_pos ?_
    filter_upwards [regimeD h] with T ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩
    calc P.L T * P.X T = P.L T * 1 * 1 * (0 + P.X T) := by ring
      _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith
      _ = 1 * (P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := (one_mul _).symm
  have e8 : EvBound D.MPiPi (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
    refine h.cross_PiPi.mono_right' one_pos ?_
    filter_upwards [regimeD h] with T ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩
    calc P.L T * P.X T / T ≤ P.L T * P.X T := div_le_self (by nlinarith) hT
      _ = P.L T * 1 * 1 * (0 + P.X T) := by ring
      _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith
      _ = 1 * (P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := (one_mul _).symm
  have S := h.lem_ends.add (e3.add (e4.add (((e5.const_mul 2).add (e6.const_mul 2)).add
    ((e7.const_mul 2).add e8))))
  refine S.congr_left ?_
  filter_upwards [h.Msplit] with T hM
  rw [hM]
  ring

private lemma tr2D : EvBound (fun T => D.trG2 T - mainTr2D P D T)
    (fun T => P.calE T * mainTr2D P D T) := by
  have hlam := h.lam_pos
  have hw1 := h.one_le_w
  have hw : 0 ≤ P.w := by linarith
  obtain ⟨CR, hCR, hR⟩ := (tr2_firstD h).eventually_le
  obtain ⟨Cμ, hCμ, hμ⟩ := h.muints2.eventually_le
  obtain ⟨Cs, hCs, hsj⟩ := h.sumJ.eventually_le
  refine EvBound.of_eventually_le (c := 4 * π * CR + 2 * Cμ + 4 * Cs) (by positivity) ?_
  filter_upwards [hR, hμ, hsj, h.ab_range, regimeD h, PaperParams.calE_ge_w_div_L hlam hw,
    PaperParams.calE_ge_mid hlam hw, PaperParams.calE_nonneg_eventually hlam hw,
    PaperParams.eventually_L_ge P hlam (2 * P.w)]
    with T hR hμ hsj hab hreg hEw hEmid hE0 hL2w
  obtain ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ := hreg
  obtain ⟨hb2, hba, ha1, hJ0, -⟩ := hab
  have hSJ : |D.sumL2g T - P.L T ^ 3 * D.JT T / 2| ≤ Cs * P.L T ^ 2 := by
    have e : P.L T ^ 3 * D.JT T / 2 = P.L T ^ 3 / 2 * D.JT T := by ring
    rw [e]
    exact hsj
  exact tr2D_pointwise T (P.L T) (ell1 T) (l T) (P.X T) (P.calE T) (D.sumL2g T) (D.intMu2 T)
    (D.bT T) (D.JT T) (D.trG2 T) P.w CR Cμ Cs hT hL hl hlog hX (PaperParams.l_le_ell1 T) hLl hw1 hL2w
    hb2 (hba.trans ha1) hJ0 hE0 hEw hEmid hCR.le hCμ.le hCs.le hR hμ hSJ

private lemma ratioD : EvBound
    (fun T => D.trG T ^ 2 / D.trG2 T - cRatio (P.lam1 T) (D.aT T) (D.bT T) (D.JT T) * D.Ncnt T)
    (fun T => P.calE T * (cRatio (P.lam1 T) (D.aT T) (D.bT T) (D.JT T) * D.Ncnt T)) := by
  have hlam := h.lam_pos
  have hlam1 := h.lam_le_one
  have hw : 0 ≤ P.w := by linarith [h.one_le_w]
  obtain ⟨C₁, hC₁, h1⟩ := (tr1'D h).eventually_le
  obtain ⟨C₂, hC₂, h2⟩ := (tr2D h).eventually_le
  obtain ⟨A, hA, hN⟩ := h.rvm.eventually_le
  have hcal := PaperParams.calE_tendsto_zero hlam hlam1 hw
  have hs1 := eventually_const_mul_le_half hcal hC₁
  have hs2 := eventually_const_mul_le_half hcal hC₂
  refine EvBound.of_eventually_le (c := 2 * (2 * π * A + 5 * C₁ + C₂)) (by positivity) ?_
  filter_upwards [h1, h2, hN, hs1, hs2, regimeD h, h.ab_range, PaperParams.calE_ge_rpow hlam hw,
    PaperParams.calE_nonneg_eventually hlam hw, NcntD_pos h, Filter.eventually_ge_atTop (2 * π * A)]
    with T h1 h2 hN hs1 hs2 hreg hab hEr hE0 hN0 hTA
  obtain ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ := hreg
  obtain ⟨hb2, hba, -, hJ0, -⟩ := hab
  have hET : 1 / T ≤ P.calE T := by
    refine le_trans ?_ hEr
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  exact ratioD_pointwise T (P.L T) (ell1 T) (l T) (P.calE T) (D.Ncnt T) (D.trG T) (D.trG2 T)
    A (D.aT T) (D.bT T) (D.JT T) C₁ C₂ hT (by linarith) (hl.trans (PaperParams.l_le_ell1 T)) (PaperParams.l_le_ell1 T)
    hN0 hE0 hET hA.le hC₁.le hC₂.le (le_trans hb2 hba) hb2 hJ0 hs1 hs2 hTA h1 h2 hN

end assemblyD2

theorem frhatD_pointwise (T L ℓ lT E N G2 A aa b J C₂ : ℝ)
    (hT : 1 ≤ T) (hL : 0 < L) (hℓ1 : 1 ≤ ℓ) (hℓl : lT ≤ ℓ) (hN0 : 0 < N) (hE0 : 0 ≤ E)
    (hET : 1 / T ≤ E) (hA : 0 ≤ A) (hC₂ : 0 ≤ C₂)
    (ha : 1 / 2 ≤ aa) (hb : 1 / 2 ≤ b) (hJ0 : 0 ≤ J)
    (hTA : 4 * π * A ≤ T)
    (h2 : |G2 - T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)|
      ≤ C₂ * (E * (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J))))
    (hN : |N - T * ℓ / (2 * π)| ≤ A * lT) :
    max (G2 / (aa * L) ^ 2 - (cRatio (L / ℓ) aa b J)⁻¹ * N) 0
      ≤ (4 * π * A + 2 * C₂) * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha0 : 0 < aa := by linarith
  have hb0 : 0 < b := by linarith
  set M₂ := T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) with hM₂def
  have hdenR : 0 < b + (L / ℓ) ^ 2 * J := by
    have : 0 ≤ (L / ℓ) ^ 2 * J := by positivity
    linarith
  have hc0 : 0 < cRatio (L / ℓ) aa b J := by
    unfold cRatio
    apply div_pos (by positivity) hdenR
  have hcinv0 : 0 ≤ (cRatio (L / ℓ) aa b J)⁻¹ := (inv_pos.mpr hc0).le

  have keyc : cRatio (L / ℓ) aa b J * M₂ = (aa * L) ^ 2 * (T * ℓ / (2 * π)) := by
    rw [hM₂def]
    unfold cRatio
    field_simp
    try ring
  have hM2aL : M₂ / (aa * L) ^ 2 = (cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)) := by
    rw [eq_comm, inv_mul_eq_div, div_eq_div_iff hc0.ne' (by positivity : ((aa * L) ^ 2 : ℝ) ≠ 0)]
    linear_combination -keyc

  have hNlow : T * ℓ / (4 * π) ≤ N := by
    have h1 := (abs_le.mp hN).1
    have hAl : A * lT ≤ T * ℓ / (4 * π) := by
      calc A * lT ≤ A * ℓ := by
            apply mul_le_mul_of_nonneg_left hℓl hA
        _ ≤ T / (4 * π) * ℓ := by
            apply mul_le_mul_of_nonneg_right _ hℓ0.le
            rw [le_div_iff₀ (by positivity)]
            linarith
        _ = T * ℓ / (4 * π) := by ring
    have he : T * ℓ / (4 * π) = T * ℓ / (2 * π) - T * ℓ / (4 * π) := by ring
    linarith
  have hTl2N : T * ℓ / (2 * π) ≤ 2 * N := by
    have he : T * ℓ / (2 * π) = 2 * (T * ℓ / (4 * π)) := by ring
    linarith
  have hAlEN : A * lT ≤ 4 * π * A * (E * N) := by
    calc A * lT ≤ A * ℓ := mul_le_mul_of_nonneg_left hℓl hA
      _ ≤ A * (4 * π * N / T) := by
          apply mul_le_mul_of_nonneg_left _ hA
          rw [le_div_iff₀ hT0]
          calc ℓ * T = 2 * π * (T * ℓ / (2 * π)) := by field_simp; try ring
            _ ≤ 2 * π * (2 * N) := by gcongr
            _ = 4 * π * N := by ring
      _ = 4 * π * A * ((1 / T) * N) := by field_simp; try ring
      _ ≤ 4 * π * A * (E * N) := by
          have h0 : 0 ≤ N := hN0.le
          gcongr

  have hup : G2 / (aa * L) ^ 2 - (cRatio (L / ℓ) aa b J)⁻¹ * N
      ≤ (4 * π * A + 2 * C₂) * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
    have hG2 : G2 ≤ M₂ + C₂ * (E * M₂) := by
      have := (abs_le.mp h2).2
      linarith
    have hM₂0 : 0 ≤ M₂ := by
      rw [hM₂def]
      have : 0 ≤ b * ℓ ^ 2 + L ^ 2 * J := by positivity
      positivity
    have step1 : G2 / (aa * L) ^ 2 ≤ (1 + C₂ * E) * (M₂ / (aa * L) ^ 2) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (aa * L) ^ 2)]
      calc G2 ≤ M₂ + C₂ * (E * M₂) := hG2
        _ = (1 + C₂ * E) * M₂ := by ring
        _ = (1 + C₂ * E) * (M₂ / (aa * L) ^ 2) * (aa * L) ^ 2 := by
            field_simp
    rw [hM2aL] at step1
    have step2 : (1 + C₂ * E) * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
        - (cRatio (L / ℓ) aa b J)⁻¹ * N
        ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
          + C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N)) := by
      have hd : T * ℓ / (2 * π) - N ≤ A * lT := by
        have := (abs_le.mp hN).1
        linarith
      have e : (1 + C₂ * E) * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
          - (cRatio (L / ℓ) aa b J)⁻¹ * N
          = (cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π) - N)
            + C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π))) := by
        ring
      rw [e]
      have t1' : (cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π) - N)
          ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT) :=
        mul_le_mul_of_nonneg_left hd hcinv0
      have t2' : C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
          ≤ C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hTl2N hcinv0
      linarith
    have t3' : (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
        ≤ 4 * π * A * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
      calc (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
          ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (4 * π * A * (E * N)) :=
            mul_le_mul_of_nonneg_left hAlEN hcinv0
        _ = 4 * π * A * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by ring
    calc G2 / (aa * L) ^ 2 - (cRatio (L / ℓ) aa b J)⁻¹ * N
        ≤ (1 + C₂ * E) * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
          - (cRatio (L / ℓ) aa b J)⁻¹ * N := by linarith
      _ ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
          + C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N)) := step2
      _ ≤ 4 * π * A * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N))
          + 2 * C₂ * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
          have e2 : C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N))
              = 2 * C₂ * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by ring
          linarith [t3', e2.le, e2.ge]
      _ = (4 * π * A + 2 * C₂) * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by ring
  exact max_le hup (by positivity)

private lemma frhatD {D : DataD P} (h : FactsD D) : EvBound
    (fun T => max (D.trG2 T / (D.aT T * P.L T) ^ 2
        - (cRatio (P.lam1 T) (D.aT T) (D.bT T) (D.JT T))⁻¹ * D.Ncnt T) 0)
    (fun T => P.calE T * ((cRatio (P.lam1 T) (D.aT T) (D.bT T) (D.JT T))⁻¹ * D.Ncnt T)) := by
  have hlam := h.lam_pos
  have hw : 0 ≤ P.w := by linarith [h.one_le_w]
  obtain ⟨C₂, hC₂, h2⟩ := (tr2D h).eventually_le
  obtain ⟨A, hA, hN⟩ := h.rvm.eventually_le
  refine EvBound.of_eventually_le (c := 4 * π * A + 2 * C₂) (by positivity) ?_
  filter_upwards [h2, hN, regimeD h, h.ab_range, PaperParams.calE_ge_rpow hlam hw,
    PaperParams.calE_nonneg_eventually hlam hw, NcntD_pos h,
    Filter.eventually_ge_atTop (4 * π * A)]
    with T h2 hN hreg hab hEr hE0 hN0 hTA
  obtain ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ := hreg
  obtain ⟨hb2, hba, -, hJ0, -⟩ := hab
  have hET : 1 / T ≤ P.calE T := by
    refine le_trans ?_ hEr
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  refine le_trans (le_of_eq (abs_of_nonneg (le_max_right _ _))) ?_
  exact frhatD_pointwise T (P.L T) (ell1 T) (l T) (P.calE T) (D.Ncnt T) (D.trG2 T)
    A (D.aT T) (D.bT T) (D.JT T) C₂ hT (by linarith) (hl.trans (PaperParams.l_le_ell1 T))
    (PaperParams.l_le_ell1 T) hN0 hE0 hET hA.le hC₂.le (le_trans hb2 hba) hb2 hJ0 hTA h2 hN

theorem tracesBoundsD_of_factsD (h : FactsD D) :
    TracesBoundsD P D.aT D.bT D.JT D.trG D.trG2 D.Ncnt where
  tr1 := h.prop_trace
  ratio := ratioD h
  frhat := frhatD h

end ThmD
end Zeta23

end
end

section
open Filter Real Topology

noncomputable section

namespace Zeta23
namespace ThmD

theorem tendsto_lam1 {P : Params} (hlam : 0 < P.lam) :
    Tendsto (fun T => P.lam1 T) atTop (𝓝 P.lam) := by
  have hl := Assembly.tendsto_l_atTop
  have hbound : ∀ᶠ T in atTop, P.lam - P.lam / l T ≤ P.lam1 T ∧ P.lam1 T ≤ P.lam := by
    filter_upwards [Assembly.eventually_l_pos] with T hlT
    exact ⟨by linarith [Assembly.sub_lam1_le P T hlam.le hlT],
      Assembly.lam1_le P T hlam.le hlT⟩
  have hlow : Tendsto (fun T => P.lam - P.lam / l T) atTop (𝓝 P.lam) := by
    have h0 : Tendsto (fun T => P.lam / l T) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hl
    have := tendsto_const_nhds (x := P.lam) (f := atTop (α := ℝ)) |>.sub h0
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hbound.mono fun T h => h.1) (hbound.mono fun T h => h.2)

theorem tendsto_of_close {P : Params} (hlam : 0 < P.lam) {f : ℝ → ℝ} {c C : ℝ}
    (hclose : ∀ᶠ T in atTop, |f T - c| ≤ C * P.w / P.L T) :
    Tendsto f atTop (𝓝 c) := by
  have hL := Assembly.tendsto_L_atTop P hlam
  have hz : Tendsto (fun T => C * P.w / P.L T) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hL
  have hdiff : Tendsto (fun T => f T - c) atTop (𝓝 0) :=
    squeeze_zero_norm' (hclose.mono fun T h => by simpa [Real.norm_eq_abs] using h) hz
  have := hdiff.add_const c
  simpa using this

end ThmD
end Zeta23

end
end

section
open scoped BigOperators ArithmeticFunction ComplexConjugate
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23
namespace XiPrime

def xi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

end XiPrime


namespace XiPrime

def vConv (v : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (-(1:ℝ)/2)..(1/2 - r), (v s * v (s + r))

def jWin (D : ℝ → ℝ) (lam : ℝ) (v : ℝ → ℝ) : ℝ := 2 * ∫ r in (0:ℝ)..1, (D (lam * r) * vConv v r)

def cWin (D : ℝ → ℝ) (lam : ℝ) (v : ℝ → ℝ) : ℝ :=
  lam * (∫ s in (-(1:ℝ)/2)..(1/2), v s) ^ 2 /
    ((∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + lam * jWin D lam v)

def _root_.Zeta23.Params.phiV (P : Params) (v : ℝ → ℝ) (T : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt (max 0 (v (u / P.L T))) * P.phi T u

end XiPrime
end Zeta23

end
end

section
noncomputable section

open Real Filter Topology MeasureTheory Set
open scoped BigOperators

namespace Zeta23
namespace XiPrime

open PrimeSide PaperParams


section Facts
variable {P : Params} {win : ℝ → ℝ → ℝ} {Fam : CoeffFamily} {cPi cW : ℝ} {Ncnt : ℝ → ℝ}

lemma gv_deriv_facts {v : ℝ → ℝ} {L w c : ℝ} (hW : AdmWindow v L w c) :
    Differentiable ℝ (AdmWindow.gv v) ∧ Continuous (deriv (AdmWindow.gv v))
      ∧ ∀ y : ℝ, |deriv (AdmWindow.gv v) y| ≤ 2 := by
  apply ThmD.autocorr_deriv_facts
  · exact (hW.contDiff.pow 2).of_le (by norm_num)
  · exact hW.sq_hasCompactSupport
  · intro x; exact hW.sq_even x
  · intro u
    rw [abs_of_nonneg (sq_nonneg _)]
    calc v u ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hW.nonneg u) (hW.le_one u) 2
      _ = 1 := one_pow 2
  · exact hW.l1_deriv_sq

end Facts

end XiPrime
end Zeta23

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Zeta23
namespace XiPrime

def phiM (f : ℝ → ℝ) (ϱ : ℝ → ℝ) (L w : ℝ) (u : ℝ) : ℝ := f u * Taper.phi ϱ L w u

variable {f : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w A B : ℝ}

theorem phiM_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phiM f ϱ L w u = 0 := by
  simp only [phiM, Taper.phi_eq_zero hϱ hw hu, mul_zero]

end XiPrime
end Zeta23

end
end

section
noncomputable section

open Real

namespace Zeta23
namespace Params

variable (P : Params) (v : ℝ → ℝ) (T : ℝ)

theorem phiV_eq (u : ℝ) :
    P.phiV v T u = Real.sqrt (max 0 (v (u / P.L T))) * Taper.phi P.ϱ (P.L T) P.w u := rfl

variable {P v}

theorem tendsto_L_of_valid (hP : P.Valid) : Filter.Tendsto P.L Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const (by positivity))
  exact (h.const_mul_atTop hP.lam_pos).congr fun T => by simp [Params.L, l]

end Params
end Zeta23

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Zeta23
namespace XiPrime

variable {ϱ : ℝ → ℝ} {L w : ℝ}

theorem edge_estimate {h p : ℝ → ℝ} {L w : ℝ} (_hL : 0 < L) (hw0 : 0 < w)
    (hwL : 2 * w ≤ L) (hh : ∀ u, |h u| ≤ 1) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    (hpl : ∀ u : ℝ, |u| ≤ L/2 - w → p u = 1) (hsupp : ∀ u : ℝ, L/2 ≤ |u| → p u = 0)
    (hpc : Continuous p) (hhc : Continuous h) :
    |(∫ u, h u * p u) - ∫ u in Set.Icc (-(L/2)) (L/2), h u| ≤ 2 * w := by
  have hrestr : ∫ u, h u * p u = ∫ u in Set.Icc (-(L/2)) (L/2), h u * p u := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have : L / 2 ≤ |x| := by
      rcases hx with hc | hc
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    rw [hsupp x this, mul_zero]
  have hIhp : MeasureTheory.IntegrableOn (fun u => h u * p u) (Set.Icc (-(L/2)) (L/2)) :=
    ((hhc.mul hpc).continuousOn).integrableOn_compact isCompact_Icc
  have hIh : MeasureTheory.IntegrableOn h (Set.Icc (-(L/2)) (L/2)) :=
    (hhc.continuousOn).integrableOn_compact isCompact_Icc
  have hsub : (∫ u, h u * p u) - ∫ u in Set.Icc (-(L/2)) (L/2), h u
      = ∫ u in Set.Icc (-(L/2)) (L/2), (h u * p u - h u) := by
    rw [hrestr, ← MeasureTheory.integral_sub hIhp hIh]
  rw [hsub]
  set maj : ℝ → ℝ := fun u => (Set.Icc (-(L/2)) (-(L/2) + w)).indicator (1 : ℝ → ℝ) u
      + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u with hmaj
  have hImaj : Integrable maj := by
    apply Integrable.add
    · exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    · exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hind0 : ∀ (s : Set ℝ) (u : ℝ), 0 ≤ s.indicator (1 : ℝ → ℝ) u := fun s u =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) u
  have hptw : ∀ u ∈ Set.Icc (-(L/2)) (L/2), |h u * p u - h u| ≤ maj u := by
    intro u hu
    have hmaj0 : 0 ≤ maj u := by
      rw [hmaj]
      exact add_nonneg (hind0 _ u) (hind0 _ u)
    rcases le_or_gt |u| (L/2 - w) with hpl' | hedge
    · rw [hpl u hpl', mul_one, sub_self, abs_zero]
      exact hmaj0
    · have hbound : |h u * p u - h u| ≤ 1 := by
        have e : h u * p u - h u = h u * (p u - 1) := by ring
        rw [e, abs_mul]
        calc |h u| * |p u - 1| ≤ 1 * 1 := by
              apply mul_le_mul (hh u) ?_ (abs_nonneg _) zero_le_one
              rw [abs_le]
              exact ⟨by linarith [hp0 u], by linarith [hp1 u]⟩
          _ = 1 := mul_one 1
      have hone : (1:ℝ) ≤ maj u := by
        rw [hmaj]
        show (1:ℝ) ≤ (Set.Icc (-(L/2)) (-(L/2) + w)).indicator (1 : ℝ → ℝ) u
          + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u
        rcases le_or_gt u 0 with hneg | hpos
        · have hu1 : u ∈ Set.Icc (-(L/2)) (-(L/2) + w) := by
            refine ⟨hu.1, ?_⟩
            have habs : |u| = -u := abs_of_nonpos hneg
            rw [habs] at hedge
            linarith
          have := hind0 (Set.Icc (L/2 - w) (L/2)) u
          rw [Set.indicator_of_mem hu1, Pi.one_apply]
          linarith
        · have hu1 : u ∈ Set.Icc (L/2 - w) (L/2) := by
            refine ⟨?_, hu.2⟩
            have habs : |u| = u := abs_of_pos hpos
            rw [habs] at hedge
            linarith
          have := hind0 (Set.Icc (-(L/2)) (-(L/2) + w)) u
          rw [Set.indicator_of_mem hu1, Pi.one_apply]
          linarith
      linarith
  calc |∫ u in Set.Icc (-(L/2)) (L/2), (h u * p u - h u)|
      ≤ ∫ u in Set.Icc (-(L/2)) (L/2), |h u * p u - h u| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ u in Set.Icc (-(L/2)) (L/2), maj u := by
        apply MeasureTheory.setIntegral_mono_on
          (((hhc.mul hpc).sub hhc).abs.continuousOn.integrableOn_compact isCompact_Icc)
          hImaj.integrableOn measurableSet_Icc hptw
    _ ≤ ∫ u, maj u :=
        MeasureTheory.setIntegral_le_integral hImaj
          (MeasureTheory.ae_of_all _ fun u => by
            rw [hmaj]
            apply add_nonneg <;> exact Set.indicator_nonneg (fun _ _ => zero_le_one) u)
    _ = 2 * w := by
        rw [hmaj]
        rw [MeasureTheory.integral_add
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))]
        rw [MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
          Real.volume_Icc, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
        ring

theorem integral_scale {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L) :
    ∫ u in (-(L/2))..(L/2), g (u / L) = L * ∫ s in (-(1:ℝ)/2)..(1/2), g s := by
  rw [intervalIntegral.integral_comp_div (f := g) hL.ne', smul_eq_mul,
    show -(L/2) / L = -(1:ℝ)/2 by field_simp; try ring,
    show L/2 / L = (1:ℝ)/2 by rw [div_div]; rw [div_eq_div_iff (by positivity) (by norm_num)]; ring]

variable {P : Params}

end XiPrime
end Zeta23

end
end

section
open Set Filter Topology intervalIntegral MeasureTheory

noncomputable section

namespace Zeta23
namespace XiPrime


section Limit
variable {D v : ℝ → ℝ}

theorem tendsto_cRatio_cWin {lam : ℝ} (h0 : 0 < lam) {lam1f aT bT JT : ℝ → ℝ}
    (hl1 : Tendsto lam1f atTop (𝓝 lam))
    (ha : Tendsto aT atTop (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), v s)))
    (hb : Tendsto bT atTop (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2)))
    (hJ : Tendsto JT atTop (𝓝 (jWin D lam v / lam)))
    (hden : 0 < (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + lam * jWin D lam v) :
    Tendsto (fun T => ThmD.cRatio (lam1f T) (aT T) (bT T) (JT T)) atTop (𝓝 (cWin D lam v)) := by
  set a := ∫ s in (-(1:ℝ)/2)..(1/2), v s
  set b := ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2
  have hnum : Tendsto (fun T => lam1f T * (aT T) ^ 2) atTop (𝓝 (lam * a ^ 2)) := hl1.mul (ha.pow 2)
  have hdenT : Tendsto (fun T => bT T + (lam1f T) ^ 2 * JT T) atTop
      (𝓝 (b + lam ^ 2 * (jWin D lam v / lam))) := hb.add ((hl1.pow 2).mul hJ)
  have hden' : b + lam ^ 2 * (jWin D lam v / lam) = b + lam * jWin D lam v := by
    congr 1; field_simp
  rw [hden'] at hdenT
  have hlim := hnum.div hdenT (ne_of_gt hden)
  unfold cWin
  exact hlim

theorem continuous_vConv (hv : Continuous v) : Continuous (vConv v) := by
  unfold vConv
  have h : Continuous (Function.uncurry fun (r s : ℝ) => v s * v (s + r)) := by
    exact (hv.comp continuous_snd).mul (hv.comp (continuous_snd.add continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h
    (continuous_const.sub continuous_id)

theorem tendsto_JT_of_autocorr_close {P : Params} (hP : P.Valid) (hD : ContinuousOn D (Icc 0 1))
    (hv : Continuous v) {g : ℝ → ℝ → ℝ} {C : ℝ}
    (hgc : ∀ᶠ T in atTop, Continuous (g T))
    (hg : ∀ᶠ T in atTop, ∀ y ∈ Icc (0:ℝ) (P.L T), |g T y - P.L T * vConv v (y / P.L T)| ≤ C * P.w) :
    Tendsto (fun T => 2 / P.L T ^ 3 * l T * ∫ y in (0:ℝ)..P.L T, (D (y / l T) * g T y))
      atTop (𝓝 (jWin D P.lam v / P.lam)) := by
  have hlam := hP.lam_pos
  have hlam1 := hP.lam_le_one

  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)

  have hev : ∀ᶠ T in atTop, |2 / P.L T ^ 3 * l T * (∫ y in (0:ℝ)..P.L T, (D (y / l T) * g T y))
      - jWin D P.lam v / P.lam| ≤ (2 * M * |C| / P.lam) * P.w / P.L T := by
    filter_upwards [Assembly.eventually_l_pos, hgc, hg] with T hl hgcT hgT
    have hL : 0 < P.L T := by unfold Params.L; exact mul_pos hlam hl
    have hLl : P.L T = P.lam * l T := rfl

    have hDl : ContinuousOn (fun r : ℝ => D (P.lam * r)) (Icc 0 1) := by
      refine hD.comp (continuous_const.mul continuous_id).continuousOn ?_
      intro r hr
      exact ⟨mul_nonneg hlam.le hr.1, by nlinarith [hr.2, hlam1, hr.1]⟩

    have hsub : ∫ y in (0:ℝ)..P.L T, (D (y / l T) * g T y)
        = P.L T * ∫ r in (0:ℝ)..1, (D (P.lam * r) * g T (P.L T * r)) := by
      have hc := intervalIntegral.integral_comp_mul_left (fun y => D (y / l T) * g T y) (ne_of_gt hL)
        (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hc
      have hker : (fun r => D (P.L T * r / l T) * g T (P.L T * r))
          = fun r => D (P.lam * r) * g T (P.L T * r) := by
        ext r
        have : P.L T * r / l T = P.lam * r := by rw [hLl]; field_simp
        rw [this]
      rw [hker] at hc
      rw [hc]; field_simp

    have htar : jWin D P.lam v / P.lam
        = 2 / (P.lam * P.L T) * ∫ r in (0:ℝ)..1, (D (P.lam * r) * (P.L T * vConv v r)) := by
      unfold jWin
      have : (fun r => D (P.lam * r) * (P.L T * vConv v r))
          = fun r => P.L T * (D (P.lam * r) * vConv v r) := by
        ext r; ring
      rw [this, intervalIntegral.integral_const_mul]
      field_simp
    have hJT : 2 / P.L T ^ 3 * l T * ∫ y in (0:ℝ)..P.L T, (D (y / l T) * g T y)
        = 2 / (P.lam * P.L T) * ∫ r in (0:ℝ)..1, (D (P.lam * r) * g T (P.L T * r)) := by
      rw [hsub]
      have hl' : l T = P.L T / P.lam := by rw [hLl]; field_simp
      rw [hl']
      field_simp
    rw [hJT, htar, ← mul_sub]

    have hi1 : IntervalIntegrable (fun r => D (P.lam * r) * g T (P.L T * r)) volume 0 1 :=
      (hDl.mul (hgcT.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable (fun r => D (P.lam * r) * (P.L T * vConv v r)) volume 0 1 :=
      (hDl.mul (continuous_const.mul (continuous_vConv hv)).continuousOn).intervalIntegrable_of_Icc
        zero_le_one
    rw [← intervalIntegral.integral_sub hi1 hi2]

    have hpt : ∀ r ∈ Set.uIoc (0:ℝ) 1,
        ‖D (P.lam * r) * g T (P.L T * r) - D (P.lam * r) * (P.L T * vConv v r)‖ ≤ M * (|C| * P.w) := by
      intro r hr
      rw [uIoc_of_le zero_le_one] at hr
      have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le, hr.2⟩
      rw [← mul_sub, norm_mul]
      have hy : P.L T * r ∈ Icc 0 (P.L T) := ⟨mul_nonneg hL.le hr'.1, by nlinarith [hr'.2, hL]⟩
      have hg1 := hgT (P.L T * r) hy
      have hdiv : P.L T * r / P.L T = r := by field_simp
      rw [hdiv] at hg1
      have hD1 : ‖D (P.lam * r)‖ ≤ M :=
        hM _ ⟨mul_nonneg hlam.le hr'.1, by nlinarith [hr'.2, hlam1, hr'.1]⟩
      have hg2 : ‖g T (P.L T * r) - P.L T * vConv v r‖ ≤ |C| * P.w := by
        rw [Real.norm_eq_abs]
        exact hg1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt (Params.w_pos hP.validQ)))
      exact mul_le_mul hD1 hg2 (norm_nonneg _) hM0
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / (P.lam * P.L T))]
    calc 2 / (P.lam * P.L T) * |∫ r in (0:ℝ)..1,
          (D (P.lam * r) * g T (P.L T * r) - D (P.lam * r) * (P.L T * vConv v r))|
        ≤ 2 / (P.lam * P.L T) * (M * (|C| * P.w)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 2 * M * |C| / P.lam * P.w / P.L T := by field_simp
  exact ThmD.tendsto_of_close hlam hev

end Limit



end XiPrime
end Zeta23

end
end

section
noncomputable section

open scoped BigOperators
open Matrix Filter Topology Asymptotics Finset

namespace ZetaS

def Jpsi (ψ : ℝ → ℝ) : ℝ :=
  ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v

def Rlam (lam : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2) + lam ^ 2 * Jpsi ψ)
    / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)

end ZetaS

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace ZetaS
namespace ProfileMoments

open Zeta23 Zeta23.XiPrime

structure CoreProfile (v : ℝ → ℝ) : Prop where
  cont : Continuous v
  nonneg : ∀ s, |s| ≤ 1 / 2 → 0 ≤ v s
  le_one : ∀ s, |s| ≤ 1 / 2 → v s ≤ 1

def fV (v : ℝ → ℝ) (L u : ℝ) : ℝ := Real.sqrt (max 0 (v (u / L)))

def mV (v : ℝ → ℝ) (L u : ℝ) : ℝ := min 1 (max 0 (v (u / L)))

theorem phiV_eq_phiM (P : Params) (v : ℝ → ℝ) (T : ℝ) :
    P.phiV v T = phiM (fV v (P.L T)) P.ϱ (P.L T) P.w := rfl

variable {v : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w : ℝ}

lemma mV_nonneg (u : ℝ) : 0 ≤ mV v L u := le_min zero_le_one (le_max_left _ _)
lemma mV_le_one (u : ℝ) : mV v L u ≤ 1 := min_le_left _ _
lemma abs_mV_le_one (u : ℝ) : |mV v L u| ≤ 1 := by
  rw [abs_of_nonneg (mV_nonneg u)]; exact mV_le_one u

lemma mV_continuous (hv : CoreProfile v) : Continuous (mV v L) := by
  unfold mV
  exact continuous_const.min (continuous_const.max (hv.cont.comp (continuous_id.div_const L)))

lemma core_abs (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) : |u / L| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith

lemma mV_core (hv : CoreProfile v) (hL : 0 < L) {u : ℝ} (hu : u ∈ Icc (-(L / 2)) (L / 2)) :
    mV v L u = v (u / L) := by
  have hc := core_abs hL (abs_le.mpr ⟨hu.1, hu.2⟩)
  unfold mV
  rw [max_eq_right (hv.nonneg _ hc), min_eq_right (hv.le_one _ hc)]

lemma phiV_sq_eq (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hL : 0 < L) (u : ℝ) :
    phiM (fV v L) ϱ L w u ^ 2 = mV v L u * Taper.phi ϱ L w u ^ 2 := by
  rcases le_or_gt (L / 2) |u| with hu | hu
  · simp only [phiM, Taper.phi_eq_zero hϱ hw hu]; ring
  · have hmem : u ∈ Icc (-(L / 2)) (L / 2) := abs_le.mp hu.le
    rw [phiM, mul_pow, mV_core hv hL hmem, fV, Real.sq_sqrt (le_max_left _ _),
      max_eq_right (hv.nonneg _ (core_abs hL hu.le))]

lemma phiV_pow_four_eq (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hL : 0 < L) (u : ℝ) :
    phiM (fV v L) ϱ L w u ^ 4 = mV v L u ^ 2 * Taper.phi ϱ L w u ^ 4 := by
  have : phiM (fV v L) ϱ L w u ^ 4 = (phiM (fV v L) ϱ L w u ^ 2) ^ 2 := by ring
  rw [this, phiV_sq_eq hv hϱ hw hL]; ring

theorem av_close (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    |AdmWindow.av (phiM (fV v L) ϱ L w) L - ∫ s in (-(1:ℝ)/2)..(1/2), v s| ≤ 2 * w / L := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hsub : (∫ s in (-(1:ℝ)/2)..(1/2), v s) = L⁻¹ * ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun u hu => mV_core hv hL hu),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(L/2) ≤ L/2), integral_scale hL]
    field_simp
  have hwin : ∫ u, phiM (fV v L) ϱ L w u ^ 2 = ∫ u, mV v L u * Taper.phi ϱ L w u ^ 2 :=
    integral_congr_ae (ae_of_all _ fun u => phiV_sq_eq hv hϱ hw0 hL u)
  unfold AdmWindow.av
  rw [hwin, hsub]
  have hcore := edge_estimate (h := mV v L) (p := fun u => Taper.phi ϱ L w u ^ 2) hL hw0 hwL'
    abs_mV_le_one (fun u => sq_nonneg _)
    (fun u => by
      calc Taper.phi ϱ L w u ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 2
        _ = 1 := one_pow 2)
    (fun u hu => by show Taper.phi ϱ L w u ^ 2 = 1; rw [Taper.phi_eq_one hϱ hw0 hu, one_pow])
    (fun u hu => by show Taper.phi ϱ L w u ^ 2 = 0; rw [Taper.phi_eq_zero hϱ hw0 hu, zero_pow two_ne_zero])
    ((Taper.phi_continuous hϱ hw0 hwL').pow 2) (mV_continuous hv)
  have e : L⁻¹ * (∫ u, mV v L u * Taper.phi ϱ L w u ^ 2) - L⁻¹ * ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u
      = L⁻¹ * ((∫ u, mV v L u * Taper.phi ϱ L w u ^ 2) - ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < L⁻¹)]
  calc L⁻¹ * |(∫ u, mV v L u * Taper.phi ϱ L w u ^ 2) - ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u|
      ≤ L⁻¹ * (2 * w) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 2 * w / L := by rw [div_eq_inv_mul]

theorem bv_close (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    |AdmWindow.bv (phiM (fV v L) ϱ L w) L - ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2| ≤ 2 * w / L := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hsub : (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) = L⁻¹ * ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Icc
        (fun u hu => by show mV v L u ^ 2 = v (u / L) ^ 2; rw [mV_core hv hL hu]),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(L/2) ≤ L/2),
      integral_scale (g := fun s => v s ^ 2) hL]
    field_simp
  have hwin : ∫ u, phiM (fV v L) ϱ L w u ^ 4 = ∫ u, mV v L u ^ 2 * Taper.phi ϱ L w u ^ 4 :=
    integral_congr_ae (ae_of_all _ fun u => phiV_pow_four_eq hv hϱ hw0 hL u)
  unfold AdmWindow.bv
  rw [hwin, hsub]
  have hcore := edge_estimate (h := fun u => mV v L u ^ 2) (p := fun u => Taper.phi ϱ L w u ^ 4) hL hw0 hwL'
    (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      calc mV v L u ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (mV_nonneg u) (mV_le_one u) 2
        _ = 1 := one_pow 2)
    (fun u => by positivity)
    (fun u => by
      calc Taper.phi ϱ L w u ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 4
        _ = 1 := one_pow 4)
    (fun u hu => by show Taper.phi ϱ L w u ^ 4 = 1; rw [Taper.phi_eq_one hϱ hw0 hu, one_pow])
    (fun u hu => by show Taper.phi ϱ L w u ^ 4 = 0; rw [Taper.phi_eq_zero hϱ hw0 hu]; norm_num)
    ((Taper.phi_continuous hϱ hw0 hwL').pow 4) ((mV_continuous hv).pow 2)
  have e : L⁻¹ * (∫ u, mV v L u ^ 2 * Taper.phi ϱ L w u ^ 4) - L⁻¹ * ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u ^ 2
      = L⁻¹ * ((∫ u, mV v L u ^ 2 * Taper.phi ϱ L w u ^ 4)
          - ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u ^ 2) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < L⁻¹)]
  calc L⁻¹ * |(∫ u, mV v L u ^ 2 * Taper.phi ϱ L w u ^ 4) - ∫ u in Set.Icc (-(L/2)) (L/2), mV v L u ^ 2|
      ≤ L⁻¹ * (2 * w) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 2 * w / L := by rw [div_eq_inv_mul]

theorem bv_ge_half (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L)
    (hb : 1 / 2 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2)
    (hLb : 2 * w / ((∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) - 1 / 2) ≤ L) :
    1 / 2 ≤ AdmWindow.bv (phiM (fV v L) ϱ L w) L := by
  have hL : 0 < L := by linarith
  have h := bv_close hv hϱ hw hwL
  set B := ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2
  have hB : 0 < B - 1 / 2 := by linarith
  have hq : 2 * w / L ≤ B - 1 / 2 := by
    rw [div_le_iff₀ hL]
    rw [div_le_iff₀ hB] at hLb
    linarith
  linarith [(abs_le.mp h).1]

theorem localHypsCore_eventually {P : Params} (hP : P.Valid) (hv : CoreProfile v) {c K : ℝ} (hK : 8 ≤ K)
    (hadm : ∀ T, K * P.w ≤ P.L T → AdmWindow (P.phiV v T) (P.L T) P.w c)
    (hb : 1 / 2 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      PrimeSide.LocalHypsCore c (P.toSetting T) (AdmWindow.localFun (P.phiV v T) (P.L T)) := by
  have hl : Tendsto l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hL : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
  have hX : ∀ᶠ T in atTop, 1 ≤ P.X T := by
    filter_upwards [hL.eventually_ge_atTop 0] with T h
    simpa [Params.X] using Real.one_le_exp h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hl.eventually_ge_atTop 1).and
    ((hL.eventually_ge_atTop (K * P.w)).and ((hL.eventually_ge_atTop
      (2 * P.w / ((∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) - 1 / 2))).and hX)))
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨h1, hK8, hLb, hX1⟩ := hT₀ T hT
  have hw := hP.one_le_w
  have h8 : 8 * P.w ≤ P.L T := by nlinarith
  exact AdmWindow.localHypsCore (P.toSetting T) (hadm T hK8) hP.lam_pos hP.lam_le_one h1 hX1
    (by rw [phiV_eq_phiM]; exact bv_ge_half hv hP.taper hw h8 hb hLb)

end ProfileMoments
end ZetaS

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace ZetaS
namespace ProfileAutocorr

open Zeta23 Zeta23.XiPrime ZetaS.ProfileMoments

variable {v : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w : ℝ}

def sharpV (v : ℝ → ℝ) (L : ℝ) (u : ℝ) : ℝ := (Set.Icc (-(L/2)) (L/2)).indicator (fun u => v (u / L)) u

theorem sharpV_autocorr_eq (hL : 0 < L) {y : ℝ} (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    ∫ u, sharpV v L u * sharpV v L (u + y) = L * vConv v (y / L) := by
  have hind : ∀ u : ℝ, sharpV v L u * sharpV v L (u + y)
      = (Set.Icc (-(L/2)) (L/2 - y)).indicator (fun u => v (u / L) * v ((u + y) / L)) u := by
    intro u
    unfold sharpV
    by_cases hu : u ∈ Set.Icc (-(L/2)) (L/2 - y)
    · have hu1 : u ∈ Set.Icc (-(L/2)) (L/2) := ⟨hu.1, by linarith [hu.2]⟩
      have hu2 : u + y ∈ Set.Icc (-(L/2)) (L/2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu1, Set.indicator_of_mem hu2]
    · rw [Set.indicator_of_notMem hu]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu
      · rw [Set.indicator_of_notMem (s := Set.Icc (-(L/2)) (L/2)) (a := u)
          (by rw [Set.mem_Icc]; push Not; intro h; linarith), zero_mul]
      · rw [Set.indicator_of_notMem (s := Set.Icc (-(L/2)) (L/2)) (a := u + y)
          (by rw [Set.mem_Icc]; push Not; intro h; linarith), mul_zero]
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hind),
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(L/2) ≤ L/2 - y)]
  have hsub := intervalIntegral.integral_comp_div (a := -(L/2)) (b := L/2 - y)
    (f := fun s => v s * v (s + y / L)) hL.ne'
  have e1 : -(L/2) / L = -(1:ℝ)/2 := by field_simp
  have e2 : (L/2 - y) / L = 1/2 - y / L := by field_simp
  rw [e1, e2, smul_eq_mul] at hsub
  unfold vConv
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [add_div]

theorem integral_abs_phiVsq_sub_sharp (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ∫ u, |phiM (fV v L) ϱ L w u ^ 2 - sharpV v L u| ≤ 2 * w := by
  have hL : 0 < L := by linarith
  set maj : ℝ → ℝ := fun u => (Set.Icc (-(L/2)) (-(L/2) + w)).indicator (1 : ℝ → ℝ) u
      + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u with hmaj
  have hImaj : Integrable maj := by
    apply Integrable.add <;>
      exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hind0 : ∀ (s : Set ℝ) (u : ℝ), 0 ≤ s.indicator (1 : ℝ → ℝ) u := fun s u =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) u
  have hpt : ∀ u : ℝ, |phiM (fV v L) ϱ L w u ^ 2 - sharpV v L u| ≤ maj u := by
    intro u
    have hmaj0 : 0 ≤ maj u := by
      rw [hmaj]
      exact add_nonneg (hind0 _ u) (hind0 _ u)
    have hval : phiM (fV v L) ϱ L w u ^ 2 = mV v L u * Taper.phi ϱ L w u ^ 2 := phiV_sq_eq hv hϱ hw hL u
    rcases le_or_gt |u| (L/2 - w) with hpl | hedge
    · have huIcc : u ∈ Set.Icc (-(L/2)) (L/2) := by
        rw [abs_le] at hpl
        constructor <;> [linarith [hpl.1]; linarith [hpl.2]]
      rw [hval, Taper.phi_eq_one hϱ hw hpl, one_pow, mul_one, mV_core hv hL huIcc]
      unfold sharpV
      rw [Set.indicator_of_mem huIcc, sub_self, abs_zero]
      exact hmaj0
    · rcases le_or_gt |u| (L/2) with hin | hout
      · have hbound : |phiM (fV v L) ϱ L w u ^ 2 - sharpV v L u| ≤ 1 := by
          have h1' : 0 ≤ phiM (fV v L) ϱ L w u ^ 2 := sq_nonneg _
          have h2' : phiM (fV v L) ϱ L w u ^ 2 ≤ 1 := by
            rw [hval]
            calc mV v L u * Taper.phi ϱ L w u ^ 2 ≤ 1 * 1 ^ 2 :=
                  mul_le_mul (mV_le_one u)
                    (pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 2)
                    (sq_nonneg _) zero_le_one
              _ = 1 := by norm_num
          have h3' : 0 ≤ sharpV v L u := by
            unfold sharpV
            apply Set.indicator_nonneg
            intro x hx
            exact hv.nonneg _ (core_abs hL (abs_le.mpr ⟨hx.1, hx.2⟩))
          have h4' : sharpV v L u ≤ 1 := by
            unfold sharpV
            by_cases hm : u ∈ Set.Icc (-(L/2)) (L/2)
            · rw [Set.indicator_of_mem hm]; exact hv.le_one _ (core_abs hL (abs_le.mpr ⟨hm.1, hm.2⟩))
            · rw [Set.indicator_of_notMem hm]; exact zero_le_one
          rw [abs_le]
          constructor <;> linarith
        have hone : (1:ℝ) ≤ maj u := by
          rw [hmaj]
          show (1:ℝ) ≤ (Set.Icc (-(L/2)) (-(L/2) + w)).indicator (1 : ℝ → ℝ) u
            + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u
          rcases le_or_gt u 0 with hneg | hpos
          · have hu1 : u ∈ Set.Icc (-(L/2)) (-(L/2) + w) := by
              refine ⟨?_, ?_⟩
              · have : |u| = -u := abs_of_nonpos hneg
                rw [this] at hin
                linarith
              · have : |u| = -u := abs_of_nonpos hneg
                rw [this] at hedge
                linarith
            have := hind0 (Set.Icc (L/2 - w) (L/2)) u
            rw [Set.indicator_of_mem hu1, Pi.one_apply]
            linarith
          · have hu1 : u ∈ Set.Icc (L/2 - w) (L/2) := by
              refine ⟨?_, ?_⟩
              · have : |u| = u := abs_of_pos hpos
                rw [this] at hedge
                linarith
              · have : |u| = u := abs_of_pos hpos
                rw [this] at hin
                linarith
            have := hind0 (Set.Icc (-(L/2)) (-(L/2) + w)) u
            rw [Set.indicator_of_mem hu1, Pi.one_apply]
            linarith
        linarith
      · have h1' : phiM (fV v L) ϱ L w u = 0 := phiM_eq_zero hϱ hw (le_of_lt hout)
        have h2' : sharpV v L u = 0 := by
          unfold sharpV
          apply Set.indicator_of_notMem
          intro hm
          have : |u| ≤ L / 2 := abs_le.mpr ⟨hm.1, hm.2⟩
          linarith
        rw [h1', h2']
        norm_num
        exact hmaj0
  calc ∫ u, |phiM (fV v L) ϱ L w u ^ 2 - sharpV v L u|
      ≤ ∫ u, maj u := by
        apply MeasureTheory.integral_mono_of_nonneg
          (MeasureTheory.ae_of_all _ fun u => abs_nonneg _) hImaj
          (MeasureTheory.ae_of_all _ hpt)
    _ = 2 * w := by
        rw [hmaj]
        rw [MeasureTheory.integral_add
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))),
          MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
          Real.volume_Icc, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
        ring

theorem gv_close (hv : CoreProfile v) (hϱ : TaperProfile ϱ) {c : ℝ}
    (hW : AdmWindow (phiM (fV v L) ϱ L w) L w c) {y : ℝ} (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    |AdmWindow.gv (phiM (fV v L) ϱ L w) y - L * vConv v (y / L)| ≤ 4 * w := by
  have hw0 : 0 < w := hW.w_pos
  have hwL' : 2 * w ≤ L := hW.two_w_le
  have hL : 0 < L := hW.L_pos
  set h : ℝ → ℝ := fun u => phiM (fV v L) ϱ L w u ^ 2 with hhdef
  set k : ℝ → ℝ := sharpV v L with hkdef
  have hh_cont : Continuous h := hW.sq_continuous
  have hh1 : ∀ u, |h u| ≤ 1 := by
    intro u
    rw [hhdef]
    simp only
    rw [abs_of_nonneg (sq_nonneg _)]
    calc phiM (fV v L) ϱ L w u ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hW.nonneg u) (hW.le_one u) 2
      _ = 1 := one_pow 2
  have hk_meas : Measurable k := by
    rw [hkdef]
    unfold sharpV
    exact Measurable.indicator (hv.cont.comp (continuous_id.div_const L)).measurable measurableSet_Icc
  have hk1 : ∀ u, |k u| ≤ 1 := by
    intro u
    rw [hkdef]
    unfold sharpV
    by_cases hm : u ∈ Set.Icc (-(L/2)) (L/2)
    · have hc := core_abs hL (abs_le.mpr ⟨hm.1, hm.2⟩)
      rw [Set.indicator_of_mem hm, abs_le]
      exact ⟨by linarith [hv.nonneg _ hc], hv.le_one _ hc⟩
    · rw [Set.indicator_of_notMem hm, abs_zero]
      exact zero_le_one
  have hcs : HasCompactSupport h := hW.sq_hasCompactSupport
  have hint_h : Integrable h := hh_cont.integrable_of_hasCompactSupport hcs
  have hint_k : Integrable k := by
    rw [hkdef]
    unfold sharpV
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      (((hv.cont.comp (continuous_id.div_const L)).continuousOn).integrableOn_compact isCompact_Icc)
  have hint_d : Integrable (fun u => h u - k u) := hint_h.sub hint_k
  have hint_hy : Integrable (fun u => h (u + y)) := hint_h.comp_add_right y
  have hint_ky : Integrable (fun u => k (u + y)) := hint_k.comp_add_right y
  have hint_dy : Integrable (fun u => h (u + y) - k (u + y)) := hint_hy.sub hint_ky
  have hmeas_hy : MeasureTheory.AEStronglyMeasurable (fun u => h (u + y)) MeasureTheory.volume :=
    hint_hy.aestronglyMeasurable
  have hint_p1 : Integrable (fun u => (h u - k u) * h (u + y)) := by
    have := hint_d.bdd_mul (c := 1) hmeas_hy (MeasureTheory.ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact hh1 (u + y))
    exact this.congr (MeasureTheory.ae_of_all _ fun u => by ring)
  have hint_p2 : Integrable (fun u => k u * (h (u + y) - k (u + y))) := by
    exact hint_dy.bdd_mul (c := 1) hk_meas.aestronglyMeasurable (MeasureTheory.ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact hk1 u)
  have hint_hh : Integrable (fun u => h u * h (u + y)) := by
    have := hint_h.bdd_mul (c := 1) hmeas_hy (MeasureTheory.ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact hh1 (u + y))
    exact this.congr (MeasureTheory.ae_of_all _ fun u => by ring)
  have hint_kk : Integrable (fun u => k u * k (u + y)) := by
    exact hint_ky.bdd_mul (c := 1) hk_meas.aestronglyMeasurable (MeasureTheory.ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact hk1 u)
  have hCk : ∫ u, k u * k (u + y) = L * vConv v (y / L) := sharpV_autocorr_eq hL hy0 hyL
  have hdecomp : Params.autocorr h y - L * vConv v (y / L)
      = (∫ u, (h u - k u) * h (u + y)) + ∫ u, k u * (h (u + y) - k (u + y)) := by
    have e1 : Params.autocorr h y - L * vConv v (y / L)
        = ∫ u, (h u * h (u + y) - k u * k (u + y)) := by
      rw [show Params.autocorr h y = ∫ u, h u * h (u + y) from rfl, ← hCk,
        MeasureTheory.integral_sub hint_hh hint_kk]
    rw [e1, ← MeasureTheory.integral_add hint_p1 hint_p2]
    apply MeasureTheory.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro u
    ring
  have hd2w := integral_abs_phiVsq_sub_sharp (L := L) hv hϱ hw0 hwL'
  have hint_dabs : Integrable (fun u => |h u - k u|) := hint_d.abs
  have hb1 : |∫ u, (h u - k u) * h (u + y)| ≤ 2 * w := by
    calc |∫ u, (h u - k u) * h (u + y)| ≤ ∫ u, |(h u - k u) * h (u + y)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ u, |h u - k u| := by
          apply MeasureTheory.integral_mono_of_nonneg
            (MeasureTheory.ae_of_all _ fun u => abs_nonneg _) hint_dabs
            (MeasureTheory.ae_of_all _ fun u => ?_)
          show |(h u - k u) * h (u + y)| ≤ |h u - k u|
          rw [abs_mul]
          calc |h u - k u| * |h (u + y)| ≤ |h u - k u| * 1 :=
                mul_le_mul_of_nonneg_left (hh1 (u + y)) (abs_nonneg _)
            _ = |h u - k u| := mul_one _
      _ ≤ 2 * w := hd2w
  have hb2 : |∫ u, k u * (h (u + y) - k (u + y))| ≤ 2 * w := by
    have htrans : ∫ u, |h (u + y) - k (u + y)| = ∫ u, |h u - k u| :=
      MeasureTheory.integral_add_right_eq_self (fun u => |h u - k u|) y
    calc |∫ u, k u * (h (u + y) - k (u + y))|
        ≤ ∫ u, |k u * (h (u + y) - k (u + y))| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ u, |h (u + y) - k (u + y)| := by
          apply MeasureTheory.integral_mono_of_nonneg
            (MeasureTheory.ae_of_all _ fun u => abs_nonneg _) (hint_dy.abs)
            (MeasureTheory.ae_of_all _ fun u => ?_)
          show |k u * (h (u + y) - k (u + y))| ≤ |h (u + y) - k (u + y)|
          rw [abs_mul]
          calc |k u| * |h (u + y) - k (u + y)| ≤ 1 * |h (u + y) - k (u + y)| :=
                mul_le_mul_of_nonneg_right (hk1 u) (abs_nonneg _)
            _ = _ := one_mul _
      _ = ∫ u, |h u - k u| := htrans
      _ ≤ 2 * w := hd2w
  show |Params.autocorr h y - L * vConv v (y / L)| ≤ 4 * w
  calc |Params.autocorr h y - L * vConv v (y / L)|
      = |(∫ u, (h u - k u) * h (u + y)) + ∫ u, k u * (h (u + y) - k (u + y))| := by rw [hdecomp]
    _ ≤ |∫ u, (h u - k u) * h (u + y)| + |∫ u, k u * (h (u + y) - k (u + y))| := abs_add_le _ _
    _ ≤ 4 * w := by linarith

def JTV (P : Params) (v : ℝ → ℝ) (T : ℝ) : ℝ :=
  2 / P.L T ^ 3 * ∫ y in (0:ℝ)..(P.L T), AdmWindow.gv (P.phiV v T) y * y

theorem tendsto_JTV {P : Params} (hP : P.Valid) (hv : CoreProfile v) {c : ℝ}
    (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV v T) (P.L T) P.w c) :
    Tendsto (JTV P v) atTop (𝓝 (jWin id P.lam v / P.lam)) := by
  have hL : Tendsto P.L atTop atTop := Params.tendsto_L_of_valid hP
  have hl : ∀ᶠ T in atTop, 0 < l T := by
    have hlt : Tendsto l atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
    exact hlt.eventually_gt_atTop 0
  have h8 : ∀ᶠ T in atTop, 8 * P.w ≤ P.L T := hL.eventually_ge_atTop _
  have hmain := tendsto_JT_of_autocorr_close (D := id) (v := v) (C := 4) hP continuousOn_id hv.cont
    (g := fun T => AdmWindow.gv (P.phiV v T))
    (by filter_upwards [h8] with T hT using (hadm T hT).gv_continuous)
    (by
      filter_upwards [h8] with T hT y hy
      have := gv_close hv hP.taper (by rw [← phiV_eq_phiM]; exact hadm T hT) hy.1 hy.2
      rwa [← phiV_eq_phiM] at this)
  refine hmain.congr' ?_
  filter_upwards [hl] with T hlT
  unfold JTV
  rw [mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [id]
  field_simp

theorem tendsto_cRatioV {P : Params} (hP : P.Valid) (hv : CoreProfile v) {c : ℝ}
    (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV v T) (P.L T) P.w c)
    (hden : 0 < (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + P.lam * jWin id P.lam v) :
    Tendsto (fun T => ThmD.cRatio (P.lam1 T) (AdmWindow.av (P.phiV v T) (P.L T))
      (AdmWindow.bv (P.phiV v T) (P.L T)) (JTV P v T)) atTop (𝓝 (cWin id P.lam v)) := by
  have hL : Tendsto P.L atTop atTop := Params.tendsto_L_of_valid hP
  have h8 : ∀ᶠ T in atTop, 8 * P.w ≤ P.L T := hL.eventually_ge_atTop _
  have hclose : ∀ {f : ℝ → ℝ} {x : ℝ}, (∀ᶠ T in atTop, |f T - x| ≤ 2 * P.w / P.L T) →
      Tendsto f atTop (𝓝 x) := by
    intro f x hf
    have h0 : Tendsto (fun T => 2 * P.w / P.L T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ h0
    filter_upwards [hf] with T hT
    rw [Real.norm_eq_abs]; exact hT
  have ha : Tendsto (fun T => AdmWindow.av (P.phiV v T) (P.L T)) atTop
      (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), v s)) := hclose (by
    filter_upwards [h8] with T hT
    rw [phiV_eq_phiM]; exact av_close hv hP.taper hP.one_le_w hT)
  have hb : Tendsto (fun T => AdmWindow.bv (P.phiV v T) (P.L T)) atTop
      (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2)) := hclose (by
    filter_upwards [h8] with T hT
    rw [phiV_eq_phiM]; exact bv_close hv hP.taper hP.one_le_w hT)
  exact tendsto_cRatio_cWin hP.lam_pos (ThmD.tendsto_lam1 hP.lam_pos) ha hb (tendsto_JTV hP hv hadm) hden

end ProfileAutocorr
end ZetaS

end
end

section
noncomputable section

open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace ZetaS
namespace TracesV

open Zeta23 Zeta23.ThmD Zeta23.PrimeSide Zeta23.PaperParams

def localFunV (P : Params) (v : ℝ → ℝ) (T : ℝ) : PrimeSide.LocalFun :=
  AdmWindow.localFun (P.phiV v T) (P.L T)

def LocalHypsCoreVEventually (P : Params) (v : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → PrimeSide.LocalHypsCore c (P.toSetting T) (localFunV P v T)

variable {P : Params} {v : ℝ → ℝ} {c : ℝ}

lemma evBound_of_eventuallyAtCoreV (hLoc : LocalHypsCoreVEventually P v c)
    {f g : Setting → LocalFun → ℝ}
    (h : ∃ C : ℝ, EventuallyAtCore c P.lam (fun p F => |f p F| ≤ C * g p F))
    (hg : ∀ᶠ T in atTop, 0 ≤ g (P.toSetting T) (localFunV P v T)) :
    EvBound (fun T => f (P.toSetting T) (localFunV P v T))
      (fun T => g (P.toSetting T) (localFunV P v T)) := by
  obtain ⟨T₀, hT₀⟩ := hLoc
  obtain ⟨C, T₁, hT₁⟩ := h
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hg
  refine ⟨max C 1, by positivity, max T₀ (max T₁ T₂), fun T hT => ?_⟩
  have h0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have h1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have h2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have := hT₁ (P.toSetting T) (localFunV P v T) rfl h1 (hT₀ T h0)
  calc |f (P.toSetting T) (localFunV P v T)| ≤ C * g (P.toSetting T) (localFunV P v T) := this
    _ ≤ max C 1 * g (P.toSetting T) (localFunV P v T) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hT₂ T h2)

end TracesV
end ZetaS

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace ZetaS
namespace CosWindow

open Zeta23 Zeta23.XiPrime

def cosW (α s : ℝ) : ℝ := Real.cos (α * s)

def aC (α : ℝ) : ℝ := 2 * Real.sin (α / 2) / α

def bC (α : ℝ) : ℝ := 1 / 2 + Real.sin α / (2 * α)

theorem integral_cosW {α : ℝ} (hα : α ≠ 0) :
    ∫ s in (-(1 / 2 : ℝ))..(1 / 2), cosW α s = aC α := by
  unfold cosW aC
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hα, integral_cos, smul_eq_mul,
    show α * -(1 / 2) = -(α / 2) by ring, show α * (1 / 2) = α / 2 by ring, Real.sin_neg]
  field_simp
  ring

theorem integral_cosW_sq {α : ℝ} (hα : α ≠ 0) :
    ∫ s in (-(1 / 2 : ℝ))..(1 / 2), cosW α s ^ 2 = bC α := by
  unfold cosW bC
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hα, integral_cos_sq, smul_eq_mul,
    show α * -(1 / 2) = -(α / 2) by ring, show α * (1 / 2) = α / 2 by ring, Real.sin_neg, Real.cos_neg,
    show Real.sin α = Real.sin (2 * (α / 2)) by ring_nf, Real.sin_two_mul]
  field_simp
  ring

variable {α L : ℝ}

end CosWindow
end ZetaS

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace ZetaS
namespace WindowInstances

open Zeta23 Zeta23.XiPrime ZetaS.ProfileMoments

theorem coreProfile_cosW {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) : CoreProfile (CosWindow.cosW α) where
  cont := by unfold CosWindow.cosW; fun_prop
  nonneg := fun s hs => by
    unfold CosWindow.cosW
    have hb : |α * s| ≤ 4 / 5 := by
      rw [abs_mul, abs_of_pos hα0]
      calc α * |s| ≤ 8 / 5 * (1 / 2) := mul_le_mul hα1 hs (abs_nonneg s) (by norm_num)
        _ = 4 / 5 := by norm_num
    have hpi := Real.pi_gt_three
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [neg_abs_le (α * s), le_abs_self (α * s)]
  le_one := fun s _ => Real.cos_le_one _

theorem half_lt_bC {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) : 1 / 2 < CosWindow.bC α := by
  unfold CosWindow.bC
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_gt_three])
  have : 0 < Real.sin α / (2 * α) := by positivity
  linarith

end WindowInstances
end ZetaS

end
end

section
noncomputable section

open Filter Asymptotics Topology Real RHLinalg

namespace ZetaS
namespace GramV

open Zeta23 Zeta23.ThmD Zeta23.Assembly ZetaS.ProfileMoments ZetaS.ProfileAutocorr ZetaS.TracesV

theorem frob_two_sided_alg {x y N cT R E₂ E₃ : ℝ} (hN : 0 < N) (hc : 0 < cT) (hy : 0 ≤ y) (hR0 : 0 ≤ R)
    (hR2 : 2 * R ≤ N) (hx : |x - N| ≤ R) (hE2 : 0 ≤ E₂) (hE3 : 0 ≤ E₃) (hE31 : E₃ < 1)
    (hup : y - N / cT ≤ E₂ * (N / cT)) (hratio : |x ^ 2 / y - cT * N| ≤ E₃ * (cT * N)) :
    |y - N / cT| ≤ ((E₂ + E₃) * N + 2 * R) / cT := by
  have hcN : 0 < cT * N := mul_pos hc hN
  have hy0 : 0 < y := by
    rcases hy.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, div_zero, zero_sub, abs_neg, abs_of_pos hcN] at hratio
      nlinarith
  have hq : x ^ 2 / y ≤ (1 + E₃) * (cT * N) := by
    have := (abs_le.mp hratio).2; linarith
  have hx2 : x ^ 2 ≤ (1 + E₃) * (cT * N) * y := by rwa [div_le_iff₀ hy0] at hq
  have hxlow : N - R ≤ x := by have := (abs_le.mp hx).1; linarith
  have hx0 : 0 ≤ N - R := by linarith
  have hsq : (N - R) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0 hxlow 2
  have key : N - 2 * R ≤ (1 + E₃) * (cT * y) := by
    have h1 : N * (N - 2 * R) ≤ N * ((1 + E₃) * (cT * y)) := by nlinarith
    exact le_of_mul_le_mul_left h1 hN
  have hcy : 0 ≤ cT * y := (mul_pos hc hy0).le
  have hlow : N - cT * y ≤ E₃ * N + 2 * R := by
    rcases le_or_gt (cT * y) N with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hE3]
    · nlinarith
  have hlow' : N / cT - y ≤ (E₃ * N + 2 * R) / cT := by
    rw [show N / cT - y = (N - cT * y) / cT by field_simp]
    exact div_le_div_of_nonneg_right hlow hc.le
  have hup' : y - N / cT ≤ ((E₂ + E₃) * N + 2 * R) / cT := by
    have : E₂ * (N / cT) ≤ ((E₂ + E₃) * N + 2 * R) / cT := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hc.le
      nlinarith [mul_nonneg hE3 hN.le]
    linarith
  rw [abs_le]
  constructor
  · have : (E₃ * N + 2 * R) / cT ≤ ((E₂ + E₃) * N + 2 * R) / cT := by
      apply div_le_div_of_nonneg_right _ hc.le
      nlinarith [mul_nonneg hE2 hN.le]
    linarith
  · exact hup'

end GramV
end ZetaS

end
end

section
noncomputable section

namespace ZetaS
namespace Z9

open Zeta23

section Fubini
open MeasureTheory Set

theorem int_r_vConv_eq_iter {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    ∫ r in (0 : ℝ)..1, r * XiPrime.vConv ψ r
      = ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∫ r in (0 : ℝ)..(1 / 2 - s), r * (ψ s * ψ (s + r)) := by
  let f : ℝ → ℝ → ℝ := fun r s => if s + r ≤ 1 / 2 then r * (ψ s * ψ (s + r)) else 0
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 + p.1 ≤ 1 / 2} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hg : Continuous fun p : ℝ × ℝ => p.1 * (ψ p.2 * ψ (p.2 + p.1)) := by fun_prop
  have hfu : Function.uncurry f
      = {p : ℝ × ℝ | p.2 + p.1 ≤ 1 / 2}.indicator (fun p : ℝ × ℝ => p.1 * (ψ p.2 * ψ (p.2 + p.1))) := by
    funext p
    obtain ⟨r, s⟩ := p
    simp only [Function.uncurry_apply_pair, f, Set.indicator_apply, mem_ofPred_eq]
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2)))) := by
    rw [Measure.prod_restrict, hfu]
    have h1 : IntegrableOn (fun p : ℝ × ℝ => p.1 * (ψ p.2 * ψ (p.2 + p.1)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) (volume.prod volume) :=
      hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 := h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact h2.indicator hS
  have hswap := integral_integral_swap hf_int

  have hL : EqOn (fun r => r * XiPrime.vConv ψ r)
      (fun r => ∫ s in Ioc (-(1 / 2 : ℝ)) (1 / 2), f r s) (Ioc (0 : ℝ) 1) := by
    intro r hr
    simp only
    unfold XiPrime.vConv
    rw [← intervalIntegral.integral_const_mul]
    have hm : (-(1 : ℝ) / 2) = -(1 / 2) := by norm_num
    have hle : -(1 / 2 : ℝ) ≤ 1 / 2 - r := by linarith [hr.2]
    rw [hm, intervalIntegral.integral_of_le hle]
    have hfi : ∀ s, f r s = (Iic (1 / 2 - r)).indicator (fun s => r * (ψ s * ψ (s + r))) s := by
      intro s
      simp only [f, Set.indicator_apply, mem_Iic]
      split_ifs <;> first | rfl | (exfalso; linarith)
    simp_rw [hfi]
    rw [setIntegral_indicator measurableSet_Iic]
    have hset : Ioc (-(1 / 2 : ℝ)) (1 / 2) ∩ Iic (1 / 2 - r) = Ioc (-(1 / 2 : ℝ)) (1 / 2 - r) := by
      ext s
      simp only [mem_Ioc, mem_inter_iff, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [hr.1]⟩, h2⟩
    rw [hset]

  have hR : EqOn (fun s => ∫ r in Ioc (0 : ℝ) 1, f r s)
      (fun s => ∫ r in (0 : ℝ)..(1 / 2 - s), r * (ψ s * ψ (s + r))) (Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro s hs
    simp only
    have hle : (0 : ℝ) ≤ 1 / 2 - s := by linarith [hs.2]
    rw [intervalIntegral.integral_of_le hle]
    have hfi : ∀ r, f r s = (Iic (1 / 2 - s)).indicator (fun r => r * (ψ s * ψ (s + r))) r := by
      intro r
      simp only [f, Set.indicator_apply, mem_Iic]
      split_ifs <;> first | rfl | (exfalso; linarith)
    simp_rw [hfi]
    rw [setIntegral_indicator measurableSet_Iic]
    have hset : Ioc (0 : ℝ) 1 ∩ Iic (1 / 2 - s) = Ioc (0 : ℝ) (1 / 2 - s) := by
      ext r
      simp only [mem_Ioc, mem_inter_iff, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [hs.1]⟩, h2⟩
    rw [hset]
  calc ∫ r in (0 : ℝ)..1, r * XiPrime.vConv ψ r
      = ∫ r in Ioc (0 : ℝ) 1, r * XiPrime.vConv ψ r := intervalIntegral.integral_of_le zero_le_one
    _ = ∫ r in Ioc (0 : ℝ) 1, ∫ s in Ioc (-(1 / 2 : ℝ)) (1 / 2), f r s :=
        setIntegral_congr_fun measurableSet_Ioc hL
    _ = ∫ s in Ioc (-(1 / 2 : ℝ)) (1 / 2), ∫ r in Ioc (0 : ℝ) 1, f r s := hswap
    _ = ∫ s in Ioc (-(1 / 2 : ℝ)) (1 / 2), ∫ r in (0 : ℝ)..(1 / 2 - s), r * (ψ s * ψ (s + r)) :=
        setIntegral_congr_fun measurableSet_Ioc hR
    _ = ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∫ r in (0 : ℝ)..(1 / 2 - s), r * (ψ s * ψ (s + r)) :=
        (intervalIntegral.integral_of_le (by norm_num)).symm

theorem int_r_slice_eq_max {ψ : ℝ → ℝ} (hcont : Continuous ψ) {u : ℝ}
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2) :
    ∫ r in (0 : ℝ)..(1 / 2 - u), r * (ψ u * ψ (u + r))
      = ∫ v in (-(1 / 2 : ℝ))..(1 / 2), max (v - u) 0 * ψ u * ψ v := by
  have hc : Continuous fun v => max (v - u) 0 * ψ u * ψ v := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := u) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h0 : ∫ v in (-(1 / 2 : ℝ))..u, max (v - u) 0 * ψ u * ψ v = 0 := by
    have hz : EqOn (fun v => max (v - u) 0 * ψ u * ψ v) (fun _ => (0 : ℝ)) (uIcc (-(1 / 2 : ℝ)) u) := by
      intro v hv
      rw [uIcc_of_le hu1] at hv
      show max (v - u) 0 * ψ u * ψ v = 0
      rw [max_eq_right (by linarith [hv.2])]
      ring
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have h1 : ∫ v in u..(1 / 2), max (v - u) 0 * ψ u * ψ v = ∫ v in u..(1 / 2), (v - u) * ψ u * ψ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu2] at hv
    rw [max_eq_left (by linarith [hv.1])]
  rw [h0, zero_add, h1]
  have hsub := intervalIntegral.integral_comp_add_right (fun v => (v - u) * ψ u * ψ v) u
    (a := 0) (b := 1 / 2 - u)
  rw [zero_add, sub_add_cancel] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [add_sub_cancel_right, add_comm r u]
  ring

theorem int_int_sub_eq_zero {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), (u - v) * ψ u * ψ v = 0 := by
  have hin : ∀ u, ∫ v in (-(1 / 2 : ℝ))..(1 / 2), (u - v) * ψ u * ψ v
      = (u * ψ u) * (∫ v in (-(1 / 2 : ℝ))..(1 / 2), ψ v)
        - ψ u * (∫ v in (-(1 / 2 : ℝ))..(1 / 2), v * ψ v) := by
    intro u
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun v _ => ?_
      ring
    · exact (by fun_prop : Continuous fun v => u * ψ u * ψ v).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun v => ψ u * (v * ψ v)).intervalIntegrable _ _
  simp_rw [hin]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  · ring
  · exact (by fun_prop : Continuous fun u => u * ψ u * ∫ v in (-(1 / 2 : ℝ))..(1 / 2), ψ v).intervalIntegrable _ _
  · exact (by fun_prop :
      Continuous fun u => ψ u * ∫ v in (-(1 / 2 : ℝ))..(1 / 2), v * ψ v).intervalIntegrable _ _

theorem two_int_r_vConv_eq_Jpsi {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    2 * ∫ r in (0 : ℝ)..1, r * XiPrime.vConv ψ r = Jpsi ψ := by
  have habs : ∀ u v : ℝ, |u - v| = (u - v) + 2 * max (v - u) 0 := by
    intro u v
    rcases le_total u v with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  have hin : ∀ u, ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v
      = (∫ v in (-(1 / 2 : ℝ))..(1 / 2), (u - v) * ψ u * ψ v)
        + 2 * ∫ v in (-(1 / 2 : ℝ))..(1 / 2), max (v - u) 0 * ψ u * ψ v := by
    intro u
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun v _ => ?_
      rw [habs]
      ring
    · exact (by fun_prop : Continuous fun v => (u - v) * ψ u * ψ v).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun v => 2 * (max (v - u) 0 * ψ u * ψ v)).intervalIntegrable _ _
  have hA : Continuous fun u => ∫ v in (-(1 / 2 : ℝ))..(1 / 2), (u - v) * ψ u * ψ v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) * ψ p.1 * ψ p.2) _ _
  have hB : Continuous fun u => ∫ v in (-(1 / 2 : ℝ))..(1 / 2), max (v - u) 0 * ψ u * ψ v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ => max (p.2 - p.1) 0 * ψ p.1 * ψ p.2) _ _
  unfold Jpsi
  simp_rw [hin]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _)
      ((show Continuous fun u => 2 * ∫ v in (-(1 / 2 : ℝ))..(1 / 2), max (v - u) 0 * ψ u * ψ v from
        continuous_const.mul hB).intervalIntegrable _ _),
    int_int_sub_eq_zero hcont, zero_add, intervalIntegral.integral_const_mul,
    int_r_vConv_eq_iter hcont]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by norm_num)] at hu
  exact int_r_slice_eq_max hcont hu.1 hu.2

end Fubini

theorem jWin_id_eq (ψ : ℝ → ℝ) (lam : ℝ) :
    XiPrime.jWin id lam ψ = lam * (2 * ∫ r in (0 : ℝ)..1, r * XiPrime.vConv ψ r) := by
  unfold XiPrime.jWin
  simp only [id, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem jWin_nonneg {ψ : ℝ → ℝ} (hcore : ∀ s, |s| ≤ 1 / 2 → 0 ≤ ψ s ∧ ψ s ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ XiPrime.jWin id lam ψ := by
  rw [jWin_id_eq]
  refine mul_nonneg hlam (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun r hr => ?_))
  refine mul_nonneg hr.1 (intervalIntegral.integral_nonneg (by linarith [hr.2]) fun s hs => ?_)
  have h1 : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, hr.1]⟩
  have h2 : |s + r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩
  exact mul_nonneg (hcore s h1).1 (hcore (s + r) h2).1

theorem cWin_inv_eq_Rlam {ψ : ℝ → ℝ} (hcont : Continuous ψ) (lam : ℝ) :
    (XiPrime.cWin id lam ψ)⁻¹ = Rlam lam ψ := by
  unfold XiPrime.cWin Rlam
  rw [inv_div, jWin_id_eq, two_int_r_vConv_eq_Jpsi hcont, show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num]
  ring

end Z9
end ZetaS

end
end

section
noncomputable section

open Filter

namespace ZetaS
namespace ZSeam

open Zeta23

lemma half_lt_aC {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) : 1 / 2 < CosWindow.aC α := by
  unfold CosWindow.aC
  have hs := Real.sin_gt_sub_cube (x := α / 2) (by linarith)
  rw [lt_div_iff₀ hα0]
  have h2 : α ^ 2 ≤ 64 / 25 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hα0.le]

end ZSeam
end ZetaS

end
end

section
open Filter Asymptotics Topology

namespace ZetaS
namespace FinalD

noncomputable def psiMT (s : ℝ) : ℝ := Real.cos (Real.sqrt 2 * s)

lemma sqrt_two_facts : 0 < Real.sqrt 2 ∧ 1 < Real.sqrt 2 ∧ Real.sqrt 2 ≤ 8 / 5 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨hs, by nlinarith, ?_⟩
  by_contra h
  push_neg at h
  nlinarith

end FinalD
end ZetaS
end

section
open Filter Asymptotics Topology

namespace OMALeaf

open Zeta23 ZetaS ZetaS.FinalD RHLinalg

noncomputable def Lw (lam T : ℝ) : ℝ := lam * Real.log (T / (2 * Real.pi))

noncomputable def Vw (lam T u : ℝ) : ℝ :=
  Real.sqrt (max 0 (Real.cos (Real.sqrt 2 * (u / Lw lam T)))) * Real.smoothTransition (Lw lam T / 2 - |u|)

variable {lam : ℝ}

end OMALeaf
end

section
open Filter Asymptotics Topology

namespace OMALeaf

open Zeta23 ZetaS ZetaS.FinalD RHLinalg

noncomputable def Mw (T : ℝ) : ℝ := T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) + 2 * Real.log 2 - 1)

lemma Mw_eq (T : ℝ) : Mw T = T / (2 * Real.pi) * ell1 T := rfl

end OMALeaf
end

section
noncomputable section

open Filter Asymptotics Topology Real RHLinalg

namespace ZetaS
namespace FinalD

open Zeta23 Zeta23.ThmD Zeta23.Assembly ZetaS.ProfileMoments ZetaS.ProfileAutocorr ZetaS.TracesV ZetaS.GramV

set_option maxHeartbeats 1600000 in
theorem two_sided_of_tracesBounds (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    {aT bT JT trG trG2 N : ℝ → ℝ} (hTr : TracesBoundsD P aT bT JT trG trG2 N)
    (hab : ∀ᶠ T in atTop, 1 / 2 ≤ bT T ∧ bT T ≤ aT T ∧ aT T ≤ 1 ∧ 0 ≤ JT T ∧ JT T ≤ 1)
    {c : ℝ} (hc0 : 0 < c) (hc : Tendsto (fun T => cRatio (P.lam1 T) (aT T) (bT T) (JT T)) atTop (𝓝 c))
    (hNtop : Tendsto N atTop atTop) (hoN : ∀ f : ℝ → ℝ, (f =o[atTop] fun T => T * l T) → f =o[atTop] N)
    (h2nn : ∀ T, 0 ≤ trG2 T) :
    (fun T => (aT T * P.L T)⁻¹ * trG T - N T) =o[atTop] N ∧
    (fun T => ((aT T * P.L T)⁻¹) ^ 2 * trG2 T - c⁻¹ * N T) =o[atTop] N := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  obtain ⟨C₁, hC₁, T₁, htr1⟩ := hTr.tr1
  obtain ⟨C₂, hC₂, T₂, hfr2⟩ := hTr.frhat
  obtain ⟨C₃, hC₃, T₃, hra⟩ := hTr.ratio
  set cT : ℝ → ℝ := fun T => cRatio (P.lam1 T) (aT T) (bT T) (JT T) with hcTdef
  set R₁ : ℝ → ℝ := fun T => C₁ * Real.sqrt (P.X T) / aT T with hR₁
  have hcT : Tendsto cT atTop (𝓝 c) := hc
  have hcinv : Tendsto (fun T => (cT T)⁻¹) atTop (𝓝 c⁻¹) := hcT.inv₀ hc0.ne'
  have hcalE := calE_tendsto_zero P hlam0 hlam1 (zero_le_one.trans hP.one_le_w)

  have o1 : R₁ =o[atTop] N := by
    have hbd : (fun T => C₁ / aT T) =O[atTop] (fun _ => (1:ℝ)) := by
      refine isBigO_one_of_abs_le (C := 2 * C₁) ?_
      filter_upwards [hab] with T ha2
      have ha1 : 1 / 2 ≤ aT T := ha2.1.trans ha2.2.1
      rw [abs_of_nonneg (div_nonneg hC₁.le (by linarith))]
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have := isLittleO_of_bdd_mul hbd
      (hoN _ (isLittleO_sqrtX_Tl P hlam0 hlam1))
    exact this.congr_left fun T => by simp only [hR₁]; ring
  have hapos : ∀ᶠ T in atTop, 1 / 2 ≤ aT T := hab.mono fun T h => h.1.trans h.2.1
  have hLpos : ∀ᶠ T in atTop, 0 < P.L T := (tendsto_L_atTop P hlam0).eventually_gt_atTop 0

  have htrb : ∀ᶠ T in atTop, |(aT T * P.L T)⁻¹ * trG T - N T| ≤ R₁ T := by
    filter_upwards [hapos, hLpos, eventually_ge_atTop T₁] with T haT hL hT1
    exact trGhat_sub_N_le (by linarith) hL (htr1 T hT1)
  have otr : (fun T => (aT T * P.L T)⁻¹ * trG T - N T) =o[atTop] N := by
    refine IsBigO.trans_isLittleO ?_ o1
    refine IsBigO.of_bound 1 ?_
    filter_upwards [htrb] with T h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact h.trans (le_abs_self _)
  refine ⟨otr, ?_⟩
  ·
    have hR2 : ∀ᶠ T in atTop, 2 * R₁ T ≤ N T := by
      have := o1.bound (show (0:ℝ) < 1 / 2 by norm_num)
      filter_upwards [this, hNtop.eventually_ge_atTop 0] with T h hN0
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN0] at h
      linarith [le_abs_self (R₁ T)]
    have hR0 : ∀ᶠ T in atTop, 0 ≤ R₁ T := by
      filter_upwards [hapos] with T haT
      exact div_nonneg (mul_nonneg hC₁.le (Real.sqrt_nonneg _)) (by linarith)
    have hE3 : ∀ᶠ T in atTop, C₃ * P.calE T < 1 := by
      have : Tendsto (fun T => C₃ * P.calE T) atTop (𝓝 0) := by simpa using hcalE.const_mul C₃
      exact this.eventually (gt_mem_nhds (by norm_num))
    have hEnn : ∀ᶠ T in atTop, 0 ≤ P.calE T := eventually_calE_nonneg P hlam0 (zero_le_one.trans hP.one_le_w)
    have hcTpos : ∀ᶠ T in atTop, 0 < cT T := hcT.eventually (lt_mem_nhds hc0)
    have hNpos : ∀ᶠ T in atTop, 0 < N T := hNtop.eventually_gt_atTop 0
    set err : ℝ → ℝ := fun T => ((C₂ + C₃) * P.calE T * N T + 2 * R₁ T) * (cT T)⁻¹
      + |(cT T)⁻¹ - c⁻¹| * N T with herr
    have hbound : ∀ᶠ T in atTop, |((aT T * P.L T)⁻¹) ^ 2 * trG2 T - c⁻¹ * N T| ≤ err T := by
      filter_upwards [hapos, hLpos, htrb, hR2, hR0, hE3, hEnn, hcTpos, hNpos,
        eventually_ge_atTop T₂, eventually_ge_atTop T₃] with T haT hL htb hR2T hR0T hE3T hEnnT hcTT hNT hT2 hT3
      have haL : 0 < aT T * P.L T := mul_pos (by linarith) hL
      set x := (aT T * P.L T)⁻¹ * trG T
      set y := ((aT T * P.L T)⁻¹) ^ 2 * trG2 T
      have hy0 : 0 ≤ y := mul_nonneg (sq_nonneg _) (h2nn T)

      have hup : y - N T / cT T ≤ (C₂ * P.calE T) * (N T / cT T) := by
        have h := hfr2 T hT2
        simp only at h
        have h1 : trG2 T / (aT T * P.L T) ^ 2 - (cT T)⁻¹ * N T
            ≤ C₂ * (P.calE T * ((cT T)⁻¹ * N T)) :=
          le_trans (le_trans (le_max_left _ 0) (le_abs_self _)) h
        have e1 : y = trG2 T / (aT T * P.L T) ^ 2 := by
          show ((aT T * P.L T)⁻¹) ^ 2 * trG2 T = _
          rw [inv_pow, div_eq_inv_mul]
        rw [e1, div_eq_inv_mul (N T)]
        calc trG2 T / (aT T * P.L T) ^ 2 - (cT T)⁻¹ * N T ≤ C₂ * (P.calE T * ((cT T)⁻¹ * N T)) := h1
          _ = C₂ * P.calE T * ((cT T)⁻¹ * N T) := by ring

      have hrat : |x ^ 2 / y - cT T * N T| ≤ (C₃ * P.calE T) * (cT T * N T) := by
        have h := hra T hT3
        simp only at h
        have e2 : x ^ 2 / y = trG T ^ 2 / trG2 T := by
          show ((aT T * P.L T)⁻¹ * trG T) ^ 2 / (((aT T * P.L T)⁻¹) ^ 2 * trG2 T) = _
          rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero haL.ne'))]
        rw [e2]
        calc |trG T ^ 2 / trG2 T - cT T * N T| ≤ C₃ * (P.calE T * (cT T * N T)) := h
          _ = C₃ * P.calE T * (cT T * N T) := by ring
      have hmain := frob_two_sided_alg hNT hcTT hy0 hR0T hR2T htb
        (mul_nonneg hC₂.le hEnnT) (mul_nonneg hC₃.le hEnnT) hE3T hup hrat
      have hdrift : |N T / cT T - c⁻¹ * N T| = |(cT T)⁻¹ - c⁻¹| * N T := by
        rw [div_eq_inv_mul, ← sub_mul, abs_mul, abs_of_pos hNT]
      calc |y - c⁻¹ * N T| ≤ |y - N T / cT T| + |N T / cT T - c⁻¹ * N T| := abs_sub_le _ _ _
        _ ≤ ((C₂ * P.calE T + C₃ * P.calE T) * N T + 2 * R₁ T) / cT T + |(cT T)⁻¹ - c⁻¹| * N T := by
          rw [hdrift]; linarith
        _ = err T := by rw [herr]; simp only; rw [div_eq_mul_inv]; ring

    have hcinvO : (fun T => (cT T)⁻¹) =O[atTop] (fun _ => (1:ℝ)) := by
      refine isBigO_one_of_abs_le (C := 2 * c⁻¹) ?_
      have hcpos : (0:ℝ) < c⁻¹ := inv_pos.mpr hc0
      filter_upwards [hcinv.eventually (eventually_ge_nhds hcpos),
        hcinv.eventually (eventually_le_nhds (show c⁻¹ < 2 * c⁻¹ by linarith))] with T h1 h2
      rw [abs_of_nonneg h1]; exact h2
    have oa : (fun T => (C₂ + C₃) * P.calE T * N T * (cT T)⁻¹) =o[atTop] N := by
      have hE0 : Tendsto (fun T => (C₂ + C₃) * P.calE T) atTop (𝓝 0) := by
        simpa using hcalE.const_mul (C₂ + C₃)
      have := isLittleO_of_bdd_mul hcinvO (isLittleO_of_tendsto_zero_mul (g := N) hE0)
      exact this.congr_left fun T => by ring
    have ob : (fun T => 2 * R₁ T * (cT T)⁻¹) =o[atTop] N := by
      have := isLittleO_of_bdd_mul hcinvO (o1.const_mul_left 2)
      exact this.congr_left fun T => by ring
    have oc : (fun T => |(cT T)⁻¹ - c⁻¹| * N T) =o[atTop] N := by
      refine isLittleO_of_tendsto_zero_mul ?_
      have : Tendsto (fun T => (cT T)⁻¹ - c⁻¹) atTop (𝓝 0) := by simpa using hcinv.sub_const c⁻¹
      simpa using this.abs
    have oerr : err =o[atTop] N := by
      have := (oa.add ob).add oc
      exact this.congr_left fun T => by rw [herr]; simp only; ring
    refine IsBigO.trans_isLittleO ?_ oerr
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hbound] with T h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact h.trans (le_abs_self _)

end FinalD
end ZetaS

end
end

section
noncomputable section

open Real Filter Topology MeasureTheory Asymptotics
open scoped BigOperators ArithmeticFunction

namespace ZetaS
namespace FinalD

open Zeta23 Zeta23.ThmD Zeta23.PrimeSide Zeta23.PaperParams Zeta23.Assembly ZetaS.ProfileMoments
  ZetaS.ProfileAutocorr ZetaS.TracesV OMALeaf

lemma Tl_isBigO_Mw : (fun T => T * Zeta23.l T) =O[atTop] Mw := by
  refine IsBigO.of_bound (2 * Real.pi) ?_
  filter_upwards [Assembly.eventually_one_le_l, eventually_ge_atTop (0 : ℝ)] with T hl hT
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have he1 : Zeta23.l T ≤ ell1 T := by unfold ell1; linarith
  have he0 : 0 ≤ ell1 T := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Mw_eq, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have : 2 * Real.pi * (T / (2 * Real.pi) * ell1 T) = T * ell1 T := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left he1 hT

lemma tendsto_Mw : Tendsto Mw atTop atTop := by
  have h := Tl_isBigO_Mw
  rw [isBigO_iff] at h
  obtain ⟨c, hc⟩ := h
  have hcpos : 0 < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' atTop ?_ (tendsto_Tl_atTop.atTop_div_const hcpos)
  filter_upwards [hc, Assembly.eventually_one_le_l, eventually_ge_atTop (0 : ℝ)] with T h hl hT
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hM0 : 0 ≤ Mw T := by
    rw [Mw_eq]
    have : 0 ≤ ell1 T := by unfold ell1; linarith [Real.log_two_gt_d9]
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hM0] at h
  rw [div_le_iff₀ hcpos]
  calc T * Zeta23.l T ≤ c * Mw T := h
    _ ≤ max c 1 * Mw T := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
    _ = Mw T * max c 1 := mul_comm _ _

variable {P : Params} {v : ℝ → ℝ} {c : ℝ}

def dataOf (P : Params) (v : ℝ → ℝ) (s1 s2 m2 : ℝ → ℝ) : DataD P where
  aT := fun T => (localFunV P v T).a
  bT := fun T => (localFunV P v T).b
  trG := fun T => (P.L T)⁻¹ * s1 T
  trG2 := fun T => (P.L T)⁻¹ ^ 2 * s2 T
  Ncnt := Mw
  Mtot := fun T => 2 * π * (localFunV P v T).b * P.L T * m2 T
    + Mform (localFunV P v T).Phi T (Zeta23.PX (P.X T)) (Zeta23.PX (P.X T))
  Mmumu := fun T => 2 * π * (localFunV P v T).b * P.L T * m2 T
  MPP := fun T => Mform (localFunV P v T).Phi T (Zeta23.PX (P.X T)) (Zeta23.PX (P.X T))
  MmuP := fun _ => 0
  MmuPi := fun _ => 0
  MPPi := fun _ => 0
  MPiPi := fun _ => 0
  intMu2 := m2
  sumL2g := fun T => sumA2g (P.X T) (localFunV P v T).g
  JT := fun T => 2 / P.L T ^ 3 * ∫ y in (0:ℝ)..(P.L T), (localFunV P v T).g y * y

lemma evBound_zero {g : ℝ → ℝ} (hg : ∀ᶠ T in atTop, 0 ≤ g T) : EvBound (fun _ => (0 : ℝ)) g := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hg
  exact ⟨1, one_pos, T₀, fun T hT => by simpa using hT₀ T hT⟩

set_option maxHeartbeats 1600000 in

theorem factsOf (hP : P.Valid) (hcheb : Zeta23.ChebyshevMertens) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV v T) (P.L T) P.w c)
    (hLoc : LocalHypsCoreVEventually P v c) (s1 s2 m2 : ℝ → ℝ)
    (hA1 : EvBound (fun T => (P.L T)⁻¹ * s1 T - (localFunV P v T).a * P.L T * Mw T)
      (fun T => P.L T * Real.sqrt (P.X T)))
    (hB : EvBound (fun T => (P.L T)⁻¹ ^ 2 * s2 T - 2 * π * (localFunV P v T).b * P.L T * m2 T
        - Mform (localFunV P v T).Phi T (Zeta23.PX (P.X T)) (Zeta23.PX (P.X T)))
      (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)))
    (hA3 : EvBound (fun T => m2 T - T * ell1 T ^ 2 / (4 * π ^ 2))
      (fun T => T * ell1 T ^ 2 / (4 * π ^ 2) / l T ^ 2)) :
    FactsD (dataOf P v s1 s2 m2) := by
  set D0 := dataOf P v s1 s2 m2 with hD0
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  have hreg : ∀ᶠ T in atTop, 0 ≤ T ∧ 0 ≤ l T ∧ 0 ≤ Real.log (l T) ∧ 0 ≤ P.L T ∧ 0 ≤ P.X T := by
    filter_upwards [eventually_ge_atTop 1, eventually_l_ge 1, eventually_log_l_ge 1,
      eventually_L_ge P hP.lam_pos 1, eventually_one_le_X P hP.lam_pos] with T h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨T₀, hT₀⟩ := id hLoc
  have e_PP := evBound_of_eventuallyAtCoreV hLoc
    (PrimeSide.prop_PP (cϱ := c) (lam := P.lam) hcheb hMV hlam) (by
    filter_upwards [hreg] with T ⟨hT, hl, hlog, hL, hX⟩
    exact mul_nonneg (sq_nonneg _) hX)
  have hEnn : ∀ᶠ T in atTop, 0 ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by
    filter_upwards [hreg] with T ⟨hT, hl, hlog, hL, hX⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg hL hl) hlog) (add_nonneg (sq_nonneg _) hX)
  refine ⟨hP.lam_pos, hP.lam_le_one, hP.one_le_w, ?ab_range, ?rvm, hA3, hA1, ?ends, ?Msplit, ?mumu, e_PP, ?sumJ,
    ?c1, ?c2, ?c3, ?c4⟩
  case rvm =>
    have : (fun T => D0.Ncnt T - T * ell1 T / (2 * π)) = fun _ => (0 : ℝ) := by
      funext T
      show Mw T - T * ell1 T / (2 * π) = 0
      rw [Mw_eq]
      ring
    rw [this]
    exact evBound_zero (by filter_upwards [hreg] with T h using h.2.1)
  case ends =>
    obtain ⟨C₁, hC₁, T₁, h1⟩ := hB
    refine ⟨C₁, hC₁, T₁, fun T hT => ?_⟩
    have a1 := h1 T hT
    simp only at a1
    show |(P.L T)⁻¹ ^ 2 * s2 T - (2 * π * (localFunV P v T).b * P.L T * m2 T
      + Mform (localFunV P v T).Phi T (Zeta23.PX (P.X T)) (Zeta23.PX (P.X T)))| ≤ _
    rw [← sub_sub]
    exact a1
  case Msplit =>
    exact Eventually.of_forall fun T => by
      show 2 * π * (localFunV P v T).b * P.L T * m2 T
          + Mform (localFunV P v T).Phi T (Zeta23.PX (P.X T)) (Zeta23.PX (P.X T))
        = 2 * π * (localFunV P v T).b * P.L T * m2 T
          + Mform (localFunV P v T).Phi T (Zeta23.PX (P.X T)) (Zeta23.PX (P.X T)) + 2 * 0 + 2 * 0 + 2 * 0 + 0
      ring
  case mumu =>
    have : (fun T => D0.Mmumu T - 2 * π * D0.bT T * P.L T * D0.intMu2 T) = fun _ => (0 : ℝ) := by
      funext T
      show 2 * π * (localFunV P v T).b * P.L T * m2 T - 2 * π * (localFunV P v T).b * P.L T * m2 T = 0
      ring
    rw [this]
    exact evBound_zero (by
      filter_upwards [hreg, eventually_L_ge P hP.lam_pos 1] with T ⟨hT, hl, hlog, hL, hX⟩ hL1
      exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hL1))
  case c1 =>
    exact evBound_zero (by
      filter_upwards [hreg] with T ⟨hT, hl, hlog, hL, hX⟩
      exact mul_nonneg hl (Real.sqrt_nonneg _))
  case c2 =>
    exact evBound_zero (by
      filter_upwards [hreg] with T ⟨hT, hl, hlog, hL, hX⟩
      exact mul_nonneg (mul_nonneg hl hL) (Real.sqrt_nonneg _))
  case c3 =>
    exact evBound_zero (by
      filter_upwards [hreg] with T ⟨hT, hl, hlog, hL, hX⟩
      exact mul_nonneg hL hX)
  case c4 =>
    exact evBound_zero (by
      filter_upwards [hreg] with T ⟨hT, hl, hlog, hL, hX⟩
      exact div_nonneg (mul_nonneg hL hX) hT)
  case ab_range =>
    filter_upwards [eventually_ge_atTop T₀, eventually_L_ge P hP.lam_pos 8,
      eventually_L_ge P hP.lam_pos (8 * P.w)] with T hT hL8 hLw
    have hF := hT₀ T hT
    have hL0 : 0 < P.L T := by linarith
    refine ⟨hF.b_ge_half, hF.b_le_a, hF.a_le_one, ?_, ?_⟩
    · apply mul_nonneg (by positivity)
      apply intervalIntegral.integral_nonneg (by linarith : (0:ℝ) ≤ P.L T)
      intro y hy
      exact mul_nonneg (hF.g_nonneg y) hy.1
    · have hgcont : Continuous (localFunV P v T).g := (XiPrime.gv_deriv_facts (hadm T hLw)).1.continuous
      have hgle : ∀ y ∈ Set.Icc (0:ℝ) (P.L T), (localFunV P v T).g y * y ≤ P.L T * y := by
        intro y hy
        apply mul_le_mul_of_nonneg_right _ hy.1
        calc (localFunV P v T).g y ≤ (localFunV P v T).Aphi y := hF.g_le_Aphi y
          _ ≤ max ((P.toSetting T).L - |y|) 0 := hF.Aphi_le y
          _ ≤ P.L T := by
              apply max_le _ hL0.le
              have := abs_nonneg y
              show (P.toSetting T).L - |y| ≤ P.L T
              have e : (P.toSetting T).L = P.L T := rfl
              rw [e]
              linarith
      have hIle : ∫ y in (0:ℝ)..(P.L T), (localFunV P v T).g y * y
          ≤ ∫ y in (0:ℝ)..(P.L T), P.L T * y := by
        apply intervalIntegral.integral_mono_on (by linarith : (0:ℝ) ≤ P.L T) ?_ ?_ hgle
        · exact (hgcont.mul continuous_id).intervalIntegrable 0 (P.L T)
        · exact (continuous_const.mul continuous_id).intervalIntegrable 0 (P.L T)
      have hIval : ∫ y in (0:ℝ)..(P.L T), P.L T * y = P.L T ^ 3 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      calc 2 / P.L T ^ 3 * ∫ y in (0:ℝ)..(P.L T), (localFunV P v T).g y * y
          ≤ 2 / P.L T ^ 3 * (P.L T ^ 3 / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← hIval]
            exact hIle
        _ = 1 := by field_simp
  case sumJ =>
    obtain ⟨C, hC0, hC⟩ := ThmD.sumA2g_close hcheb
    refine ⟨C, hC0, ?_⟩
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (eventually_L_ge P hP.lam_pos 8)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (eventually_L_ge P hP.lam_pos (8 * P.w))
    refine ⟨max T₀ (max T₁ T₂), fun T hT => ?_⟩
    have h1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    have h2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    have hL8 : 8 ≤ P.L T := hT₁ T h1
    have hLw : 8 * P.w ≤ P.L T := hT₂ T h2
    have hW := hadm T hLw
    have hg := XiPrime.gv_deriv_facts hW
    have hgsupp : ∀ y : ℝ, P.L T ≤ y → (localFunV P v T).g y = 0 := by
      intro y hy
      exact hW.gv_eq_zero (by rw [abs_of_nonneg (by linarith [hW.L_pos])]; exact hy)
    have key := hC (P.L T) (P.X T) (localFunV P v T).g hL8 (by
        show P.X T = Real.exp (P.L T)
        rfl) hg.1 hg.2.1 hg.2.2 hgsupp
    have e : P.L T ^ 3 / 2 * (JTV P v T)
        = ∫ y in (0:ℝ)..(P.L T), (localFunV P v T).g y * y := by
      show P.L T ^ 3 / 2 * (2 / P.L T ^ 3 * ∫ y in (0:ℝ)..(P.L T), (localFunV P v T).g y * y) = _
      have hL0 : 0 < P.L T := by linarith
      field_simp
    show |sumA2g (P.X T) (localFunV P v T).g - P.L T ^ 3 / 2 * (JTV P v T)|
      ≤ C * P.L T ^ 2
    rw [e]
    exact key

theorem two_sided_of_bounds (hP : P.Valid) (hlam : P.lam < 1) (hv : CoreProfile v)
    (hcheb : Zeta23.ChebyshevMertens) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV v T) (P.L T) P.w c)
    (ha : 1 / 2 < ∫ s in (-(1:ℝ)/2)..(1/2), v s) (hb : 1 / 2 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2)
    (hJ : 0 ≤ XiPrime.jWin id P.lam v) (s1 s2 m2 : ℝ → ℝ) (hnn : ∀ T, 0 ≤ s2 T)
    (hA1 : EvBound (fun T => (P.L T)⁻¹ * s1 T - (localFunV P v T).a * P.L T * Mw T)
      (fun T => P.L T * Real.sqrt (P.X T)))
    (hB : EvBound (fun T => (P.L T)⁻¹ ^ 2 * s2 T - 2 * π * (localFunV P v T).b * P.L T * m2 T
        - Mform (localFunV P v T).Phi T (Zeta23.PX (P.X T)) (Zeta23.PX (P.X T)))
      (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)))
    (hA3 : EvBound (fun T => m2 T - T * ell1 T ^ 2 / (4 * π ^ 2))
      (fun T => T * ell1 T ^ 2 / (4 * π ^ 2) / l T ^ 2)) :
    (fun T => ((localFunV P v T).a * P.L T)⁻¹ * ((P.L T)⁻¹ * s1 T) - Mw T) =o[atTop] Mw ∧
    (fun T => (((localFunV P v T).a * P.L T)⁻¹) ^ 2 * ((P.L T)⁻¹ ^ 2 * s2 T)
        - (XiPrime.cWin id P.lam v)⁻¹ * Mw T) =o[atTop] Mw := by
  have hLoc : LocalHypsCoreVEventually P v c := localHypsCore_eventually hP hv (K := 8) le_rfl hadm hb
  have hF := factsOf hP hcheb hMV hadm hLoc s1 s2 m2 hA1 hB hA3
  have hTr := tracesBoundsD_of_factsD _ hF
  have hLJ : 0 ≤ P.lam * XiPrime.jWin id P.lam v := mul_nonneg hP.lam_pos.le hJ
  have hden : 0 < (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + P.lam * XiPrime.jWin id P.lam v := by linarith
  have hc := tendsto_cRatioV hP hv hadm hden
  have hc0 : 0 < XiPrime.cWin id P.lam v := by
    unfold XiPrime.cWin
    exact div_pos (mul_pos hP.lam_pos (pow_pos (by linarith) 2)) hden
  exact two_sided_of_tracesBounds P hP hlam hTr hF.ab_range hc0 hc tendsto_Mw
    (fun f hf => hf.trans_isBigO Tl_isBigO_Mw) (fun T => mul_nonneg (by positivity) (hnn T))

end FinalD
end ZetaS

end
end

section
open Filter Asymptotics Topology

namespace OMALeaf

open Zeta23 Zeta23.PrimeSide

variable {v : ℝ → ℝ} {L c : ℝ}

lemma adm_of_inline
    (h : 8 ≤ L ∧ 4 ≤ c ∧ (∀ u, v (-u) = v u) ∧ (∀ u, 0 ≤ v u) ∧ (∀ u, v u ≤ 1) ∧ ContDiff ℝ 2 v ∧
      (∀ u, L / 2 ≤ |u| → v u = 0) ∧ ∫ u, |deriv v u| ≤ 2 ∧ ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2 ∧
      ∫ u, |deriv (deriv v) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c) :
    AdmWindow v L 1 c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨le_rfl, by linarith, h2, h3, h4, h5, h6, h7, h8, h9, by simpa using h10, by simpa using h11⟩

lemma phiV_eq_Vw (lam T : ℝ) : (paramsOf stdProfile lam).phiV ZetaS.FinalD.psiMT T = Vw lam T := by
  funext u
  rw [Params.phiV_eq]
  show Real.sqrt (max 0 (ZetaS.FinalD.psiMT (u / (lam * Zeta23.l T))))
    * stdProfile ((lam * Zeta23.l T / 2 - |u|) / 1) = _
  rw [div_one]
  rfl

end OMALeaf
end

section
open Filter Asymptotics Topology

namespace OMALeaf

open Zeta23 Zeta23.PrimeSide Zeta23.ThmD ZetaS ZetaS.FinalD ZetaS.TracesV

theorem leafP3 : OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1.H3 := by
  unfold OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1.H3
  dsimp only
  intro lam c h0 h1 hadm' s t m hnn hA1 hB hA3
  obtain ⟨hs, hs1, hα1⟩ := sqrt_two_facts
  have hP : (paramsOf stdProfile lam).Valid := paramsOf_valid taperProfile_stdProfile h0 h1.le
  have hcp : ProfileMoments.CoreProfile psiMT := WindowInstances.coreProfile_cosW hs hα1
  have hadm : ∀ T, 8 * (paramsOf stdProfile lam).w ≤ (paramsOf stdProfile lam).L T →
      AdmWindow ((paramsOf stdProfile lam).phiV psiMT T) ((paramsOf stdProfile lam).L T)
        (paramsOf stdProfile lam).w c := by
    intro T hT
    rw [phiV_eq_Vw]
    have h8 : 8 * (1 : ℝ) ≤ lam * Zeta23.l T := hT
    rw [mul_one] at h8
    exact adm_of_inline (hadm' T h8)
  have hLF : ∀ T, localFunV (paramsOf stdProfile lam) psiMT T = AdmWindow.localFun (Vw lam T) (Lw lam T) := by
    intro T
    unfold localFunV
    rw [phiV_eq_Vw]
    rfl
  have hhalf : (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) := by norm_num
  have ha : 1 / 2 < ∫ s in (-(1 : ℝ) / 2)..(1 / 2), psiMT s := by
    have := CosWindow.integral_cosW hs.ne'
    unfold CosWindow.cosW at this
    unfold psiMT
    rw [hhalf, this]
    exact ZSeam.half_lt_aC hs hα1
  have hb : 1 / 2 < ∫ s in (-(1 : ℝ) / 2)..(1 / 2), psiMT s ^ 2 := by
    have := CosWindow.integral_cosW_sq hs.ne'
    unfold CosWindow.cosW at this
    unfold psiMT
    rw [hhalf, this]
    exact WindowInstances.half_lt_bC hs hα1
  have hJ : 0 ≤ XiPrime.jWin id (paramsOf stdProfile lam).lam psiMT :=
    Z9.jWin_nonneg (fun s hs' => ⟨hcp.nonneg s hs', hcp.le_one s hs'⟩) h0.le
  have key := two_sided_of_bounds (P := paramsOf stdProfile lam) (v := psiMT) (c := c) hP h1 hcp
    Cheb.chebyshevMertens MV.mv_hilbert hadm ha hb hJ s t m hnn
    (by simp only [hLF]; exact hA1) (by simp only [hLF]; exact hB) hA3
  have hcont : Continuous psiMT := hcp.cont
  rw [Z9.cWin_inv_eq_Rlam hcont] at key
  simp only [hLF] at key
  have hnorm : ∀ T, ((AdmWindow.localFun (Vw lam T) (Lw lam T)).a * (paramsOf stdProfile lam).L T)⁻¹
      = (Lw lam T * ∫ u : ℝ, Vw lam T u ^ 2)⁻¹ * Lw lam T := by
    intro T
    show ((Lw lam T)⁻¹ * (∫ u : ℝ, Vw lam T u ^ 2) * Lw lam T)⁻¹ = _
    by_cases h : Lw lam T = 0
    · rw [h]; simp
    · field_simp
  constructor
  · refine key.1.congr_left fun T => ?_
    rw [hnorm T]
    show (Lw lam T * ∫ u : ℝ, Vw lam T u ^ 2)⁻¹ * Lw lam T * ((Lw lam T)⁻¹ * s T) - Mw T
      = s T / (Lw lam T * ∫ u : ℝ, Vw lam T u ^ 2) - Mw T
    by_cases h : Lw lam T = 0
    · rw [h]; simp
    · field_simp
  · refine key.2.congr_left fun T => ?_
    rw [hnorm T]
    show ((Lw lam T * ∫ u : ℝ, Vw lam T u ^ 2)⁻¹ * Lw lam T) ^ 2 * ((Lw lam T)⁻¹ ^ 2 * t T)
        - Rlam lam psiMT * Mw T
      = t T / (Lw lam T * ∫ u : ℝ, Vw lam T u ^ 2) ^ 2 - Rlam lam psiMT * Mw T
    by_cases h : Lw lam T = 0
    · rw [h]; simp
    · field_simp

end OMALeaf
end

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1.H3 :=
  OMALeaf.leafP3
