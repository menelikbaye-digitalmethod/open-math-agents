import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Complete one-site stabilization proof for the H1 statement introduced by
@strantalis in PR #69988. MathResearch, Jared Whalen (@CodeWhale44), using OpenAI Codex.

Ford and Konyagin, Trans. Amer. Math. Soc. 374 (2021), 923–953, Proposition 3,
equation (4.2), already establish the underlying single-integer joint carry
law for distinct large prime divisors. Here an elementary cofactor-frequency
argument proves the marked pair limit for this exact registered frequency.
The paper's result is not an axiom or an imported theorem in this file.
The reduction and its organizer notes credit @strantalis for the two-witness
observation, and @proxical, @usjpin, and @dongbei-vb for related work.

The proof first evaluates the one-prime moment using full arithmetic periods.
For the pair term write n = p q r, average the two modular digit tests over r,
then discard small neighborhoods of the exponent boundaries by Mertens.
The two moments imply stabilization by inclusion-exclusion. This result is a
single-site statement. The simultaneous short-gap assertion is separate.

Complete first-moment proof. Uses the PrimeNumberTheoremAnd project’s Apache-2.0
Mertens proofs, revision 55270df807213fc3584523d09e0311d7dc073ff5,
with blueprint markup and unneeded material removed. Original path:
PrimeNumberTheoremAnd/IEANTN/Mertens.lean.
Credit: the PrimeNumberTheoremAnd contributors for those analytic theorems,
@strantalis for the registered dyadic reduction, and @CodeWhale44 for this application.
The Apache 2.0 license for the incorporated source is reproduced below.
-/

section
/-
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

theorem Filter.EventuallyEq.iff_eventually {α : Type _} {β : Type _} {l : Filter α} {f g : α → β} : f =ᶠ[l] g ↔ ∀ᶠ (x : α) in l, f x = g x := by rfl


namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

theorem one_eq_o_log_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log (log x)) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)

end Real

namespace Mertens




open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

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
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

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
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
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

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩



theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩

theorem one_eq_o_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log x) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp tendsto_log_atTop

theorem sum_mangoldt_div_eq_log' :
    (fun x ↦ ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! E₁Λ.bounded using 1

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]


theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩

theorem sum_log_prime_div_eq_log' : E₁p =O[atTop] (fun _ ↦ (1:ℝ)) := by
    simp only [isBigO_iff, norm_eq_abs, one_mem, CStarRing.norm_of_mem_unitary, mul_one,
      eventually_atTop, E₁p]
    exact ⟨ log 4 + 4, 1, fun _ ↦ sum_log_prime_div_eq_log ⟩

theorem sum_log_prime_div_eq_log'' : (fun x ↦ ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! sum_log_prime_div_eq_log' using 1

noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)



private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · have hm : Measurable (fun n : ℕ => ∑ p ∈ Ioc 0 n with p.Prime, log p / p) := measurable_from_top
    have hf : Measurable E₁p := (hm.comp Nat.measurable_floor).sub Real.measurable_log
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem sum_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring

theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one

end Mertens


namespace CodeWhale44.Dyadic396
open Finset Nat

def obstructions (m : ℕ) : Finset ℕ := m.primeFactors.filter
  (fun p => 34<p ∧ 2*m<p^3 ∧ 2*((m/p)%p)<p)

theorem at_most_two (m : ℕ) : (obstructions m).card≤2 := by
  by_contra! large
  let F:=obstructions m
  have nonempty : F.Nonempty := card_pos.mp (by change 0<(obstructions m).card; omega)
  let q:=F.min' nonempty
  have mem : q∈F := min'_mem F nonempty
  have spec:=mem_filter.mp (show q∈obstructions m from mem)
  have pos : 0 < m := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp spec.1).2.2
  have prod_dvd : (∏p∈F,p)∣m :=
    (prod_dvd_prod_of_subset F m.primeFactors id (filter_subset _ _)).trans m.prod_primeFactors_dvd
  have lower : q^F.card ≤ ∏p∈F,p := by
    simpa using prod_le_prod (f:=fun _ : ℕ => q) (s:=F) (fun _ _=> Nat.zero_le _) (fun p hp=> min'_le F p hp)
  have qq : 0<q := by have := spec.2.1; omega
  have scale : q^3 ≤ q^F.card := Nat.pow_le_pow_right qq (show 3≤F.card by exact large)
  have infeas := (scale.trans lower).trans (Nat.le_of_dvd pos prod_dvd)
  have :=spec.2.2.1
  omega

def block (k : ℕ) : Finset ℕ := Ico (2^k-17) (2*2^k)

def first (k : ℕ) : ℕ := ∑m∈block k,(obstructions m).card

def pairs (k : ℕ) : ℕ := ∑m∈block k,Nat.choose (obstructions m).card 2

theorem exact_union (k : ℕ) :
    ((block k).filter (fun m=>(obstructions m).Nonempty)).card + pairs k = first k := by
  unfold first pairs
  rw [card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  have bound:=at_most_two m
  by_cases yes : (obstructions m).Nonempty
  · rw [if_pos yes]
    have pos:=card_pos.mpr yes
    interval_cases c : (obstructions m).card <;> decide
  · simp [Finset.not_nonempty_iff_eq_empty.mp yes]


end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

noncomputable def primeSum (x : ℝ) : ℝ := ∑ p∈Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ)/p

theorem prime_band {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Tendsto (fun x : ℝ => primeSum (x^b)-primeSum (x^a)) atTop (nhds (Real.log (b/a))) := by
  have err : Tendsto Mertens.E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 Mertens.E₂p.bound'
  have ea := err.comp (tendsto_rpow_atTop ha)
  have eb := err.comp (tendsto_rpow_atTop hb)
  have limit : Tendsto (fun x : ℝ => Real.log (b/a)+
      (Mertens.E₂p (x^b)-Mertens.E₂p (x^a))) atTop (nhds (Real.log (b/a))) := by
    simpa using (tendsto_const_nhds (x:=Real.log (b/a)) |>.add (eb.sub ea))
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have px : 0<x := by linarith
  have poslog := Real.log_pos hx
  simp only [primeSum,Mertens.sum_prime_div_eq,Real.log_rpow px,Real.log_mul ha.ne' poslog.ne',
    Real.log_mul hb.ne' poslog.ne',Real.log_div hb.ne' ha.ne']
  ring

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Nat Finset

def lowDigits (p Y : ℕ) := ((range Y).filter (fun u => 2*(u%p)<p)).card

theorem lowDigits_prefix {p h : ℕ} (shape : p=2*h+1) (Y : ℕ) :
    lowDigits p Y = (Y/p)*(h+1)+min (Y%p) (h+1) := by
  have pos : 0<p := by omega
  let f (i : ℕ) : ℕ := if 2*(i%p)<p then 1 else 0
  have cnt (r : ℕ) (hr : r≤p) : (∑i∈range r,f i)=min r (h+1) := by
    have sets : (range r).filter (fun i => 2*(i%p)<p) = range (min r (h+1)) := by
      ext i
      simp only [mem_filter,mem_range,lt_min_iff]
      by_cases small : i<r
      · rw [Nat.mod_eq_of_lt (small.trans_le hr)]
        omega
      · simp [small]
    have hh:=congrArg Finset.card sets
    simpa only [Finset.card_filter,card_range,f] using hh
  have addblock (q r : ℕ) :
      (∑i∈range r, f (p*q+i)) = ∑i∈range r,f i := by
    apply sum_congr rfl
    intro i _
    simp [f,Nat.mul_add_mod_self_left]
  have full (q : ℕ) : (∑i∈range (p*q),f i)=q*(h+1) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_succ,Finset.sum_range_add,ih,addblock,cnt p le_rfl,min_eq_right (by omega),succ_mul]
  unfold lowDigits
  rw [Finset.card_filter]
  change (∑i∈range Y,f i)=_
  conv_lhs => rw [←Nat.div_add_mod Y p]
  rw [sum_range_add,full,addblock,cnt _ (Nat.mod_lt _ pos).le]

def countLow (p X : ℕ) := lowDigits p (2*X/p+1) - lowDigits p (X/p+1)
def countAll (p X : ℕ) := (2*X)/p-X/p

theorem lowDigits_mono (p : ℕ) {Y Z : ℕ} (h : Y≤Z) : lowDigits p Y≤lowDigits p Z :=
  card_le_card (Finset.filter_subset_filter _ (range_mono h))

theorem prefix_error {p h : ℕ} (shape : p=2*h+1) (Y : ℕ) :
    |(lowDigits p Y:ℝ) - (Y:ℝ)*(h+1)/p| ≤ p := by
  rw [lowDigits_prefix shape]
  have pos : 0<p := by omega
  have rsmall:=Nat.mod_lt Y pos
  have dec : (p:ℝ)*(Y/p : ℕ)+(Y%p : ℕ)=(Y:ℝ) := by exact_mod_cast Nat.div_add_mod Y p
  have b : (h:ℝ)+1≤p := by exact_mod_cast (show h+1≤p by omega)
  have posR : 0<(p:ℝ) := by exact_mod_cast pos
  have rle : (Y%p:ℕ)≤p := by omega
  have mx : min (Y%p) (h+1)≤p := (min_le_left ..).trans rle
  have ru : 0≤(Y%p:ℕ) := Nat.zero_le _
  have mean : ((Y%p:ℕ):ℝ)*((h:ℝ)+1)/p≤p := by
    apply (div_le_iff₀ posR).2
    exact mul_le_mul (by exact_mod_cast rle) b (by positivity) posR.le
  push_cast
  have extract : (Y:ℝ)*((h:ℝ)+1)/p=(Y/p:ℕ)*((h:ℝ)+1)+(Y%p:ℕ)*((h:ℝ)+1)/p := by
    field_simp
    nlinarith only [congrArg (fun s : ℝ=>s*(h+1)) dec]
  rw [extract,abs_le]
  constructor
  · have nn : (0:ℝ) ≤ min ((Y%p:ℕ):ℝ) ((h:ℝ)+1) := by positivity
    linarith
  · have nn : (0:ℝ)≤(Y%p:ℕ)*((h:ℝ)+1)/p := by positivity
    have mm : min ((Y%p:ℕ):ℝ) ((h:ℝ)+1) ≤ (p:ℝ) := by exact_mod_cast mx
    linarith

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Nat Finset

private theorem quotient_bounds {p : ℕ} (hp : 0<p) (Y : ℕ) :
    (((Y/p:ℕ):ℝ) ≤ (Y:ℝ)/p) ∧ (Y:ℝ)/p≤(Y/p:ℕ)+1 := by
  have rem:=Nat.mod_lt Y hp
  have dec : (p:ℝ)*(Y/p:ℕ)+(Y%p:ℕ)=(Y:ℝ) := by exact_mod_cast Nat.div_add_mod Y p
  have pos : 0<(p:ℝ) := by exact_mod_cast hp
  have maxR : ((Y%p:ℕ):ℝ)≤p := by exact_mod_cast rem.le
  have minR : (0:ℝ)≤(Y%p:ℕ) := by positivity
  constructor
  · rw [le_div_iff₀ pos]
    linarith
  · rw [div_le_iff₀ pos]
    nlinarith only [dec,maxR]

private theorem prefix_approx {p h : ℕ} (shape : p=2*h+1) (Y : ℕ) :
    |(lowDigits p (Y/p+1):ℝ) - (Y:ℝ)*((h:ℝ)+1)/(p:ℝ)^2| ≤ (p:ℝ)+1 := by
  have hp : 0<p := by omega
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have weight : ((h:ℝ)+1)/p≤1 := by
    rw [div_le_one hp']
    exact_mod_cast (show h+1≤p by omega)
  have wp : 0≤((h:ℝ)+1)/p := by positivity
  obtain ⟨lo,hi⟩:=quotient_bounds hp Y
  have calc₁ : ((Y/p:ℕ)+1-(Y:ℝ)/p)*(((h:ℝ)+1)/p)≤1 :=
    (mul_le_mul (show (Y/p:ℕ)+1-(Y:ℝ)/p≤1 by linarith) weight wp (by norm_num)).trans_eq (one_mul 1)
  have calc₂ : 0≤((Y/p:ℕ)+1-(Y:ℝ)/p)*(((h:ℝ)+1)/p) := mul_nonneg (by linarith) wp
  have e:=abs_le.mp (prefix_error shape (Y/p+1))
  push_cast at e
  rw [abs_le]
  have id : ((Y/p:ℕ)+1-(Y:ℝ)/p)*(((h:ℝ)+1)/p) =
      ((Y/p:ℕ)+1)*((h:ℝ)+1)/p-(Y:ℝ)*((h:ℝ)+1)/(p:ℝ)^2 := by ring
  rw [id] at calc₁ calc₂
  constructor <;> linarith

theorem low_approx {p h X : ℕ} (shape : p=2*h+1) (cube : X<p^3) :
    |(countLow p X:ℝ)-(X:ℝ)/(2*p)| ≤ 5*p := by
  have hp : 0<p := by omega
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have low:=abs_le.mp (prefix_approx shape X)
  have high:=abs_le.mp (prefix_approx shape (2*X))
  have mono : lowDigits p (X/p+1)≤lowDigits p (2*X/p+1) :=
    lowDigits_mono p (Nat.add_le_add_right (Nat.div_le_div_right (show X≤2*X by omega)) 1)
  have ew : (X:ℝ)*((h:ℝ)+1)/(p:ℝ)^2-(X:ℝ)/(2*p)=(X:ℝ)/(2*p^2) := by
    have id : (p:ℝ)=2*h+1 := by exact_mod_cast shape
    field_simp
    nlinarith only [congrArg (fun t : ℝ=> t*X) id]
  have shift : (X:ℝ)/(2*p^2)≤p := by
    rw [div_le_iff₀ (by positivity)]
    have c : (X:ℝ)<(p:ℝ)^3 := by exact_mod_cast cube
    nlinarith [show 0≤(p:ℝ)^3 by positivity]
  have non : 0≤(X:ℝ)/(2*p^2) := by positivity
  have one : 1≤(p:ℝ) := by exact_mod_cast hp
  dsimp [countLow]
  rw [Nat.cast_sub mono,abs_le]
  push_cast at low high
  constructor <;> linarith [show (2*(X:ℝ))*((h:ℝ)+1)/(p:ℝ)^2=2*((X:ℝ)*((h:ℝ)+1)/(p:ℝ)^2) by ring]

theorem all_approx {p : ℕ} (hp : 0<p) (X : ℕ) :
    |(countAll p X:ℝ)-(X:ℝ)/p|≤2 := by
  have low:=quotient_bounds hp X
  have high:=quotient_bounds hp (2*X)
  unfold countAll
  rw [Nat.cast_sub (Nat.div_le_div_right (show X≤2*X by omega)),abs_le]
  push_cast at high
  constructor <;> linarith [show 2*(X:ℝ)/p=2*((X:ℝ)/p) by ring]

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Nat Finset

def between (X : ℕ) := Ioc X (2*X)
def primesThrough (Y : ℕ) := (Ioc 0 Y).filter Nat.Prime
def hits (p X : ℕ) := ((between X).filter fun m=>p∈obstructions m).card
def standardFirst (X : ℕ) := ∑m∈between X,(obstructions m).card

theorem standard_swap (X : ℕ) : standardFirst X = ∑p∈primesThrough (2*X), hits p X := by
  unfold standardFirst hits
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have box:=mem_Ioc.mp (show m∈Ioc X (2*X) from hm)
  have same : (primesThrough (2*X)).filter (·∈obstructions m) = obstructions m := by
    ext p
    simp only [mem_filter,and_iff_right_iff_imp]
    intro hit
    obtain ⟨prime,divides,nz⟩:=Nat.mem_primeFactors.mp (mem_filter.mp hit).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨prime.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) divides).trans box.2⟩,prime⟩
  rw [←card_filter,same]

theorem quot_count {p : ℕ} (hp : 0<p) (X : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((between X).filter (fun m=>p∣m ∧ f (m/p))).card =
      ((Ioc (X/p) (2*X/p)).filter f).card := by
  apply card_bij (fun n _ => n/p)
  · intro n hn
    obtain ⟨mem,hd,good⟩:=mem_filter.mp hn
    obtain ⟨q,rfl⟩:=hd
    have box:=mem_Ioc.mp (show _∈Ioc X (2*X) from mem)
    rw [Nat.mul_div_cancel_left _ hp] at good ⊢
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using box.1),
      (Nat.le_div_iff_mul_le hp).2 (by simpa [mul_comm] using box.2)⟩,good⟩
  · intro n hn m hm eq
    have nh:=Nat.mul_div_cancel' (mem_filter.mp hn).2.1
    have mh:=Nat.mul_div_cancel' (mem_filter.mp hm).2.1
    rw [eq] at nh
    exact nh.symm.trans mh
  · intro q hq
    obtain ⟨mem,good⟩:=mem_filter.mp hq
    obtain ⟨lo,hi⟩:=mem_Ioc.mp mem
    have eq:=Nat.mul_div_cancel_left q hp
    refine ⟨p*q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _,by simpa [eq] using good⟩,eq⟩
    · simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hp).1 lo
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).1 hi

theorem interval_low_digits (p X : ℕ) :
    ((Ioc (X/p) (2*X/p)).filter (fun u=>2*(u%p)<p)).card = countLow p X := by
  let lo:=X/p
  let hi:=2*X/p
  have le : lo≤hi := Nat.div_le_div_right (by omega)
  let f (u : ℕ):Prop := 2*(u%p)<p
  have cut : range (hi+1) = range (lo+1) ∪ Ioc lo hi := by ext n; simp; omega
  have dis : Disjoint (range (lo+1)) (Ioc lo hi) := by
    rw [Finset.disjoint_left]
    intro i h h'
    have := mem_range.mp h; have := (mem_Ioc.mp h').1
    omega
  have id : lowDigits p (hi+1)=lowDigits p (lo+1)+((Ioc lo hi).filter f).card := by
    unfold lowDigits
    rw [cut,filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]
  change ((Ioc lo hi).filter f).card = lowDigits p (hi+1) - lowDigits p (lo+1)
  omega

theorem hits_middle {p X : ℕ} (hp : p.Prime) (cut : 34<p) (cube : 4*X<p^3) :
    hits p X = countLow p X := by
  rw [←interval_low_digits,←quot_count hp.pos X]
  unfold hits
  congr 1
  apply filter_congr
  intro n mem
  have h:=mem_Ioc.mp (show n∈Ioc X (2*X) from mem)
  simp [obstructions,Nat.mem_primeFactors,hp,cut,show n≠0 by omega,show 2*n<p^3 by omega]

theorem hits_upper {p X : ℕ} (hp : p.Prime) (cut : 34<p) (square : 4*X<p^2) :
    hits p X = countAll p X := by
  have same : (between X).filter (fun m=>p∈obstructions m) =
      (between X).filter (fun m=>p∣m ∧ True) := by
    apply filter_congr
    intro n mem
    have h:=mem_Ioc.mp (show n∈Ioc X (2*X) from mem)
    have cube : 2*n<p^3 := by
      have := Nat.pow_le_pow_right hp.pos (show 2≤3 by decide)
      omega
    simp only [obstructions,mem_filter,Nat.mem_primeFactors,hp,cut,cube,and_true,true_and]
    constructor
    · exact fun h => h.1.1
    intro div
    refine ⟨⟨div, by omega⟩,?_⟩
    obtain ⟨q,rfl⟩:=div
    rw [Nat.mul_div_cancel_left _ hp.pos]
    have tiny : 2*q < p := by nlinarith [h.2]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact tiny
  unfold hits countAll
  rw [same,quot_count hp.pos X (fun _=>True)]
  simp

theorem hits_le_low {p : ℕ} (hp : p.Prime) (X : ℕ) : hits p X≤countLow p X := by
  rw [←interval_low_digits,←quot_count hp.pos X]
  apply card_le_card
  intro m hm
  obtain ⟨mem,hit⟩ := mem_filter.mp hm
  obtain ⟨prime,_,_,digit⟩:=mem_filter.mp hit
  exact mem_filter.mpr ⟨mem,(Nat.mem_primeFactors.mp prime).2.1,digit⟩

theorem hits_le_all {p : ℕ} (hp : p.Prime) (X : ℕ) : hits p X≤countAll p X := by
  calc
    _ ≤ ((between X).filter fun n=>p∣n ∧ True).card := by
      apply card_le_card
      intro n hn
      obtain ⟨mem,hit⟩:=mem_filter.mp hn
      have prime:=(mem_filter.mp hit).1
      exact mem_filter.mpr ⟨mem,(Nat.mem_primeFactors.mp prime).2.1,trivial⟩
    _ = _ := by rw [quot_count hp.pos X (fun _=>True)]; simp [countAll]

theorem hits_zero {p X : ℕ} (cube : p^3≤X) : hits p X=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨mem,hit⟩:=mem_filter.mp hn
  obtain ⟨_,_,large,_⟩:=mem_filter.mp hit
  have := (mem_Ioc.mp (show n∈Ioc X (2*X) from mem)).1
  omega

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

theorem varied_band {a b C D : ℝ} (ha : 0<a) (hb : 0<b) (hC : 0<C) (hD : 0<D) :
    Tendsto (fun x : ℝ => primeSum ((C*x)^b)-primeSum ((D*x)^a)) atTop (nhds (log (b/a))) := by
  have err : Tendsto Mertens.E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 Mertens.E₂p.bound'
  have tc : Tendsto (fun x : ℝ => C*x) atTop atTop := tendsto_id.const_mul_atTop hC
  have td : Tendsto (fun x : ℝ => D*x) atTop atTop := tendsto_id.const_mul_atTop hD
  have eb := err.comp ((tendsto_rpow_atTop hb).comp tc)
  have ea := err.comp ((tendsto_rpow_atTop ha).comp td)
  have factor (c : ℝ) : Tendsto (fun x : ℝ => 1+log c/log x) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds (x:=log c) |>.div_atTop tendsto_log_atTop)
  have ratio : Tendsto (fun x : ℝ => (b*(1+log C/log x))/(a*(1+log D/log x))) atTop (nhds (b/a)) := by
    simpa only [Pi.div_def,mul_one] using ((factor C).const_mul b).div ((factor D).const_mul a) (by simpa using ha.ne')
  have lim := (ratio.log (div_ne_zero hb.ne' ha.ne')).add (eb.sub ea)
  simp only [sub_zero,add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), tc.eventually (eventually_gt_atTop 1),
    td.eventually (eventually_gt_atTop 1)] with x hx cx dx
  have posx : 0<x := by linarith
  have xx := (Real.log_pos hx).ne'
  have cq : 0<log (C*x) := Real.log_pos cx
  have dq : 0<log (D*x) := Real.log_pos dx
  have id : (b*(1+log C/log x))/(a*(1+log D/log x))=(b*log (C*x))/(a*log (D*x)) := by
    rw [log_mul hC.ne' posx.ne',log_mul hD.ne' posx.ne']
    have id' (c : ℝ) : 1+log c/log x=(log c+log x)/log x := by field_simp; ring
    rw [id' C,id' D,←mul_div_assoc,←mul_div_assoc,div_div_div_cancel_right₀ xx]
  simp only [Function.comp_apply,primeSum,Mertens.sum_prime_div_eq,
    log_rpow (mul_pos hC posx),log_rpow (mul_pos hD posx)]
  rw [id,log_div (mul_pos hb cq).ne' (mul_pos ha dq).ne']
  ring

theorem root_floor (n X : ℕ) (hn : n≠0) :
    Nat.nthRoot n X=⌊(X:ℝ)^((n:ℝ)⁻¹)⌋₊ := by
  apply eq_of_forall_le_iff
  intro v
  rw [Nat.le_nthRoot_iff hn,Nat.le_floor_iff (by positivity),
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hn), Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem prime_count_small :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ)/x) atTop (nhds 0) := by
  have h := Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num)
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x big hx
    have posx : 0<x := by linarith
    calc _ ≤ ((log 4+1)*x/log x)/x := div_le_div_of_nonneg_right big posx.le
         _ = (log 4+1)/log x := by field_simp
  · exact tendsto_const_nhds.div_atTop tendsto_log_atTop

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Nat

def band (a b : ℕ) := (Ioc a b).filter Nat.Prime
noncomputable def harmonicThrough (n : ℕ) := ∑p∈band 0 n,(1:ℝ)/p
noncomputable def model (X a b c U : ℕ) : ℝ :=
    (X:ℝ)/2 * (harmonicThrough b-harmonicThrough a) + X*(harmonicThrough U-harmonicThrough c)
noncomputable def roundCost (B U : ℕ) : ℝ :=
    5*(B:ℝ)*(Nat.primeCounting B)+2*(Nat.primeCounting U)

private theorem sum_join (f : ℕ→ℝ) {a b c : ℕ} (ab : a≤b) (bc : b≤c) :
    (∑p∈band a b,f p) + (∑p∈band b c,f p) = ∑p∈band a c,f p := by
  simp only [band,sum_filter]
  exact sum_Ioc_consecutive _ ab bc

private theorem harm_band {a b : ℕ} (hab : a≤b) :
    (∑p∈band a b,(1:ℝ)/p) = harmonicThrough b-harmonicThrough a := by
  have h:=sum_join (fun p=>(1:ℝ)/p) (Nat.zero_le a) hab
  unfold harmonicThrough
  linarith

private theorem band_card (a b : ℕ) : (band a b).card≤Nat.primeCounting b := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p hp
  obtain ⟨iv,pp⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp iv).2,pp⟩

private theorem sum_half {a b X : ℕ} (ab : a≤b) :
    (∑p∈band a b, (X:ℝ)/(2*p))=(X:ℝ)/2*(harmonicThrough b-harmonicThrough a) := by
  rw [←harm_band ab,mul_sum]
  apply sum_congr rfl
  intro p _
  ring

private theorem sum_full {a b X : ℕ} (ab : a≤b) :
    (∑p∈band a b,(X:ℝ)/p)=(X:ℝ)*(harmonicThrough b-harmonicThrough a) := by
  rw [←harm_band ab,mul_sum]
  apply sum_congr rfl
  intro p _
  ring

private theorem low_sum {X a b : ℕ} {f : ℕ→ℝ} (ab : a≤b)
    (upper : ∀p∈band a b,f p≤(X:ℝ)/(2*p)+5*b) :
    (∑p∈band a b,f p) ≤ (X:ℝ)/2*(harmonicThrough b-harmonicThrough a)+5*b*(Nat.primeCounting b) := by
  have t:=sum_le_sum upper
  rw [sum_add_distrib,sum_half ab,sum_const,nsmul_eq_mul] at t
  have card : ((band a b).card:ℝ)≤Nat.primeCounting b := by exact_mod_cast band_card a b
  nlinarith only [t,mul_le_mul_of_nonneg_right card (show (0:ℝ)≤5*b by positivity)]

private theorem high_sum {X a b : ℕ} {f : ℕ→ℝ} (ab : a≤b)
    (upper : ∀p∈band a b,f p≤(X:ℝ)/p+2) :
    (∑p∈band a b,f p) ≤ (X:ℝ)*(harmonicThrough b-harmonicThrough a)+2*(Nat.primeCounting b) := by
  have t:=sum_le_sum upper
  rw [sum_add_distrib,sum_full ab,sum_const,nsmul_eq_mul] at t
  have card : ((band a b).card:ℝ)≤Nat.primeCounting b := by exact_mod_cast band_card a b
  linarith

private theorem sum_from_start (X : ℕ) :
    (standardFirst X:ℝ)=∑p∈band 0 (2*X),(hits p X:ℝ) := by
  rw [standard_swap,Nat.cast_sum]
  rfl

private theorem low_error {p X : ℕ} (hp : p.Prime) (big : 2<p) (cube : X<p^3) :
    |(countLow p X:ℝ)-(X:ℝ)/(2*p)|≤5*p := by
  obtain ⟨h,shape⟩:=hp.odd_of_ne_two big.ne'
  exact low_approx shape cube

/-- For arbitrary thresholds above which p³>X or p²>X, majorize each prime incidence. -/
theorem upper_model {X a b : ℕ} (ab : a≤b) (bU : b≤2*X) (two : 2≤a)
    (cut : ∀p≤a,p^3≤X) (cube : ∀p>a,X<p^3) :
    (standardFirst X:ℝ) ≤ model X a b b (2*X)+roundCost b (2*X) := by
  let f (p : ℕ) := (hits p X:ℝ)
  have first_half : (∑p∈band a b,f p) ≤ _ := low_sum (X:=X) ab (by
    intro p hp
    obtain ⟨hb,pp⟩:=mem_filter.mp hp
    obtain ⟨pa,pb⟩:=mem_Ioc.mp hb
    have one := (abs_le.mp (low_error pp (two.trans_lt pa) (cube p pa))).2
    have hit : (hits p X:ℝ)≤countLow p X := by exact_mod_cast hits_le_low pp X
    have sz : (p:ℝ)≤b := by exact_mod_cast pb
    dsimp [f]; linarith)
  have second : (∑p∈band b (2*X),f p) ≤ _ := high_sum (X:=X) bU (by
    intro p hp
    have pp:=(mem_filter.mp hp).2
    have bound:=(abs_le.mp (all_approx pp.pos X)).2
    have hit : (hits p X:ℝ)≤countAll p X := by exact_mod_cast hits_le_all pp X
    dsimp [f]; linarith)
  have empty : (∑p∈band 0 a,f p)=0 := sum_eq_zero fun p hp=>by
    dsimp [f]
    rw [hits_zero (cut p (mem_Ioc.mp (mem_filter.mp hp).1).2),Nat.cast_zero]
  rw [sum_from_start]
  change (∑p∈band 0 (2*X),f p)≤_
  rw [←sum_join f (Nat.zero_le b) bU,←sum_join f (Nat.zero_le a) ab,empty]
  unfold model roundCost
  linarith

/-- A lower bracket keeps the complete middle-prime periods and the guaranteed large-prime factors. -/
theorem lower_model {X a b c : ℕ} (ab : a≤b) (bc : b≤c) (cU : c≤2*X) (cut : 34≤a)
    (cube : ∀p>a,4*X<p^3) (square : ∀p>c,4*X<p^2) :
    model X a b c (2*X)-roundCost b (2*X) ≤ (standardFirst X:ℝ) := by
  let f (p : ℕ):ℝ:=hits p X
  have first_each (p) (hp : p∈band a b) : (X:ℝ)/(2*p)-5*b ≤ f p := by
    obtain ⟨mem,pp⟩:=mem_filter.mp hp
    obtain ⟨pa,pb⟩:=mem_Ioc.mp mem
    have cub:=cube p pa
    have big:=cut.trans_lt pa
    have er:=(abs_le.mp (low_error pp (by omega) (by omega : X<p^3))).1
    have sz : (p:ℝ)≤b := by exact_mod_cast pb
    dsimp [f]; rw [hits_middle pp big cub]; linarith
  have second_each (p) (hp : p∈band c (2*X)) : (X:ℝ)/p-2≤f p := by
    obtain ⟨mem,pp⟩:=mem_filter.mp hp
    have pc:=(mem_Ioc.mp mem).1
    have er:=(abs_le.mp (all_approx pp.pos X)).1
    dsimp [f]; rw [hits_upper pp ((cut.trans (ab.trans bc)).trans_lt pc) (square p pc)]; linarith
  have one:=sum_le_sum first_each
  have two:=sum_le_sum second_each
  rw [sum_sub_distrib,sum_half ab,sum_const,nsmul_eq_mul] at one
  rw [sum_sub_distrib,sum_full cU,sum_const,nsmul_eq_mul] at two
  have onecard : ((band a b).card:ℝ)≤Nat.primeCounting b := by exact_mod_cast band_card a b
  have twocard : ((band c (2*X)).card:ℝ)≤Nat.primeCounting (2*X) := by exact_mod_cast band_card c (2*X)
  have non (s t : ℕ) : 0≤∑p∈band s t,f p := sum_nonneg fun p _ => Nat.cast_nonneg _
  rw [sum_from_start]
  change _ ≤ ∑p∈band 0 (2*X),f p
  rw [←sum_join f (Nat.zero_le c) cU,←sum_join f (Nat.zero_le b) bc,←sum_join f (Nat.zero_le a) ab]
  unfold model roundCost
  nlinarith only [one,two,mul_le_mul_of_nonneg_right onecard (show (0:ℝ)≤5*b by positivity),
    twocard,non 0 a,non b c]

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

private theorem through_root (n A X : ℕ) (hn : n≠0) :
    harmonicThrough (Nat.nthRoot n (A*X))=primeSum (((A:ℝ)*(X:ℝ))^((n:ℝ)⁻¹)) := by
  unfold harmonicThrough band primeSum
  rw [root_floor n (A*X) hn]
  push_cast
  rfl

noncomputable def modelAt (A C X : ℕ) :=
  model X (Nat.nthRoot 3 (A*X)) (Nat.nthRoot 2 X) (Nat.nthRoot 2 (C*X)) (2*X)

theorem model_limit {A C : ℕ} (pa : 0<A) (pc : 0<C) :
    Tendsto (fun X : ℕ => modelAt A C X / X) atTop
      (nhds (log (3/2)/2+log 2)) := by
  have l:= (varied_band (a:=((3:ℝ)⁻¹)) (b:=((2:ℝ)⁻¹)) (C:=1) (D:=(A:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast pa)).comp tendsto_natCast_atTop_atTop
  have r:= (varied_band (a:=((2:ℝ)⁻¹)) (b:=1) (C:=2) (D:=(C:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast pc)).comp tendsto_natCast_atTop_atTop
  have comb:=(l.div_const 2).add r
  norm_num [Function.comp_def] at comb
  apply comb.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
  unfold modelAt model
  rw [through_root 3 A _ (by decide), through_root 2 C _ (by decide),
    show harmonicThrough (Nat.nthRoot 2 X)=primeSum ((X:ℝ)^((2:ℝ)⁻¹)) by simpa using through_root 2 1 X (by decide),
    show harmonicThrough (2*X)=primeSum (2*(X:ℝ)) by simpa using through_root 1 2 X (by decide)]
  field_simp
  norm_num

private theorem sqrt_floor (X : ℕ) : Nat.nthRoot 2 X=⌊√(X:ℝ)⌋₊ := by
  rw [root_floor 2 X (by decide),sqrt_eq_rpow]
  norm_num

theorem cost_limit :
    Tendsto (fun X : ℕ => roundCost (Nat.nthRoot 2 X) (2*X) / X) atTop (nhds 0) := by
  let z (X : ℕ) := (X:ℝ)
  have tz : Tendsto z atTop atTop := tendsto_natCast_atTop_atTop
  have small := prime_count_small.comp (Real.tendsto_sqrt_atTop.comp tz)
  have large := prime_count_small.comp (tz.const_mul_atTop (show (0:ℝ)<2 by norm_num))
  have lim:=(small.const_mul 5).add (large.const_mul 4)
  simp only [mul_zero,add_zero,Function.comp_def] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards with X
    unfold roundCost
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    have xp : 0 < (X:ℝ) := by exact_mod_cast hx
    have sp:=sqrt_pos.mpr xp
    have sq:=Real.sq_sqrt xp.le
    have floor : (⌊√(X:ℝ)⌋₊:ℝ)≤√(X:ℝ) := Nat.floor_le sp.le
    dsimp [z]
    rw [show ⌊2*(X:ℝ)⌋₊=2*X by exact_mod_cast Nat.floor_natCast (2*X)]
    unfold roundCost
    rw [sqrt_floor]
    apply (div_le_iff₀ xp).2
    calc _ ≤ 5*√(X:ℝ)*(Nat.primeCounting ⌊√(X:ℝ)⌋₊)+2*(Nat.primeCounting (2*X)) := by gcongr
         _ = _ := by field_simp; nlinarith

private theorem root_order (X : ℕ) (large : 34^3≤X) :
    34≤Nat.nthRoot 3 X ∧ 34≤Nat.nthRoot 3 (4*X) ∧ Nat.nthRoot 3 X≤Nat.nthRoot 2 X ∧
    Nat.nthRoot 3 (4*X)≤Nat.nthRoot 2 X ∧ Nat.nthRoot 2 X≤Nat.nthRoot 2 (4*X) ∧ Nat.nthRoot 2 (4*X)≤2*X := by
  have low : 34≤Nat.nthRoot 3 X := (Nat.le_nthRoot_iff (by decide)).2 large
  have low4 : 34≤Nat.nthRoot 3 (4*X) := (Nat.le_nthRoot_iff (by decide)).2 (by omega)
  have cmp : Nat.nthRoot 3 X≤Nat.nthRoot 3 (4*X) := (Nat.le_nthRoot_iff (by decide)).2
    ((Nat.pow_nthRoot_le (n:=3) (a:=X) (Or.inl (by decide))).trans (by omega))
  have mid : Nat.nthRoot 3 (4*X)≤Nat.nthRoot 2 X := by
    rw [Nat.le_nthRoot_iff (by decide)]
    let t:=Nat.nthRoot 3 (4*X)
    have cub : t^3≤4*X := Nat.pow_nthRoot_le (Or.inl (by decide))
    have tlo : 4≤t := by dsimp [t]; omega
    change t^2≤X
    nlinarith only [Nat.mul_le_mul_right (t^2) tlo,cub]
  have high : Nat.nthRoot 2 X≤Nat.nthRoot 2 (4*X) := (Nat.le_nthRoot_iff (by decide)).2
    ((Nat.pow_nthRoot_le (n:=2) (a:=X) (Or.inl (by decide))).trans (by omega))
  refine ⟨low,low4,cmp.trans mid,mid,high,?_⟩
  by_contra! too
  have sz : 4*X < (2*X+1)^2 := by nlinarith
  have sq:=Nat.pow_nthRoot_le (n:=2) (a:=4*X) (Or.inl (by decide))
  have := Nat.pow_le_pow_left (show 2*X+1≤Nat.nthRoot 2 (4*X) by omega) 2
  omega

theorem standard_first_limit :
    Tendsto (fun X : ℕ => (standardFirst X:ℝ)/X) atTop (nhds (log (3/2)/2+log 2)) := by
  have upper:=(model_limit (A:=1) (C:=1) (by decide) (by decide)).add cost_limit
  have lower:=(model_limit (A:=4) (C:=4) (by decide) (by decide)).sub cost_limit
  simp only [add_zero,sub_zero] at upper lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_ge_atTop (34^3:ℕ)] with X hx
    obtain ⟨_,cut,_,ab,bc,cU⟩:=root_order X hx
    have l:=lower_model ab bc cU cut (fun p hp => (Nat.nthRoot_lt_iff (by decide)).1 hp)
      (fun p hp => (Nat.nthRoot_lt_iff (by decide)).1 hp)
    dsimp [modelAt]
    rw [←sub_div]
    exact div_le_div_of_nonneg_right l (by positivity)
  · filter_upwards [eventually_ge_atTop (34^3:ℕ)] with X hx
    obtain ⟨cut,_,ab,_,bc,cU⟩:=root_order X hx
    have u:=upper_model ab (bc.trans cU) (by omega) (fun p hp => (Nat.le_nthRoot_iff (by decide)).1 hp)
      (fun p hp => (Nat.nthRoot_lt_iff (by decide)).1 hp)
    dsimp [modelAt]
    simp only [one_mul,←add_div]
    exact div_le_div_of_nonneg_right u (by positivity)

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

private theorem edge_bound (k : ℕ) :
    first k ≤ standardFirst (2^k)+36 ∧ standardFirst (2^k) ≤ first k+2 := by
  let X:ℕ:=2^k
  have xp : 0<X := by dsimp [X]; positivity
  let extra:=Icc (X-17) X
  have same : block k ∪ {2*X} = extra ∪ between X := by
    ext n
    simp only [block,extra,between,mem_union,mem_singleton,mem_Ico,mem_Icc,mem_Ioc]
    change ((X-17≤n ∧ n<2*X) ∨ n=2*X) ↔ _
    omega
  have left : Disjoint (block k) {2*X} := by
    rw [disjoint_singleton_right]
    simp [block,X]
  have right : Disjoint extra (between X) := by
    rw [disjoint_left]
    intro m em bm
    exact ((mem_Ioc.mp bm).1).not_ge (mem_Icc.mp em).2
  have identity:=congrArg (fun t : Finset ℕ=>∑m∈t,(obstructions m).card) same
  change (∑m∈block k∪{2*X},(obstructions m).card)=∑m∈extra∪between X,(obstructions m).card at identity
  rw [sum_union left,sum_union right,sum_singleton] at identity
  change first k+(obstructions (2*X)).card=(∑m∈extra,(obstructions m).card)+standardFirst X at identity
  have cap : (∑m∈extra,(obstructions m).card)≤36 := by
    calc _ ≤ ∑_m∈extra,2 := sum_le_sum fun m _=>at_most_two m
         _ ≤ 36 := by simp [extra]; omega
  have last:=at_most_two (2*X)
  change first k ≤ standardFirst X+36 ∧ standardFirst X ≤ first k+2
  omega

theorem registered_first_limit :
    Tendsto (fun k : ℕ => (first k:ℝ)/(2:ℝ)^k) atTop (nhds (log (3/2)/2+log 2)) := by
  have powNat : Tendsto (fun k : ℕ=>(2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have powReal : Tendsto (fun k : ℕ=>(2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have mid:=standard_first_limit.comp powNat
  simp only [Function.comp_def,Nat.cast_pow,Nat.cast_ofNat] at mid
  have low:=mid.sub (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop powReal)
  have hi:=mid.add (tendsto_const_nhds (x:=(36:ℝ)) |>.div_atTop powReal)
  simp only [add_zero,sub_zero] at low hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hi
  · filter_upwards with k
    have h : (standardFirst (2^k):ℝ) ≤ (first k:ℝ)+2 := by exact_mod_cast (edge_bound k).2
    simp only [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · filter_upwards with k
    have h : (first k:ℝ) ≤ (standardFirst (2^k):ℝ)+36 := by exact_mod_cast (edge_bound k).1
    simpa only [←add_div] using div_le_div_of_nonneg_right h (show 0≤(2:ℝ)^k by positivity)

end CodeWhale44.Dyadic396
end

section
namespace CodeWhale44.Dyadic396
open Finset Nat
/-- In an ordered prime pair n=pqr, the two conditions are linear rotations in the free cofactor r. -/
theorem pair_cofactor {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : 0 < r)
    (lp : 34 < p) (lq : 34 < q) (cp : 2*(p*q*r) < p^3) (cq : 2*(p*q*r) < q^3) :
    p∈obstructions (p*q*r) ∧ q∈obstructions (p*q*r) ↔
      2*((r*q)%p)<p ∧ 2*((r*p)%q)<q := by
  have nz : p*q*r ≠ 0 := (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr).ne'
  have pd : p∣p*q*r := (dvd_mul_right p q).trans (dvd_mul_right _ _)
  have qd : q∣p*q*r := (dvd_mul_left q p).trans (dvd_mul_right _ _)
  have v₁ : p*q*r/p=r*q := by rw [mul_assoc,Nat.mul_div_cancel_left _ hp.pos,mul_comm]
  have v₂ : p*q*r/q=r*p := by rw [mul_comm p q,mul_assoc,Nat.mul_div_cancel_left _ hq.pos,mul_comm]
  simp [obstructions, Nat.mem_primeFactors, hp, hq, nz, pd, qd, lp,lq,cp,cq,v₁,v₂]


end CodeWhale44.Dyadic396
end

section
/- Verified connection from the two marked density limits to the authentic #69988 H1. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1

private def baseCount (k : ℕ) := ((block k).filter fun m => (obstructions m).Nonempty).card

theorem of_moment_limits (a b : ℝ)
    (hfirst : Tendsto (fun k => (first k:ℝ)/(2:ℝ)^k) atTop (nhds a))
    (hpairs : Tendsto (fun k => (pairs k:ℝ)/(2:ℝ)^k) atTop (nhds b)) :
    H1 := by
  have diff (k : ℕ) : (baseCount k:ℝ)/(2:ℝ)^k=(first k:ℝ)/(2:ℝ)^k-(pairs k:ℝ)/(2:ℝ)^k := by
    have eq : (baseCount k:ℝ)+(pairs k:ℝ)=(first k:ℝ) := by exact_mod_cast exact_union k
    rw [←sub_div]
    congr 1
    linarith
  have converges : Tendsto (fun k => (baseCount k:ℝ)/(2:ℝ)^k) atTop (nhds (a-b)) := by
    simpa only [diff] using hfirst.sub hpairs
  change ∀ ε : ℚ, 0<ε → ∃K : ℕ, ∀ i≥K, ∀ j≥K, (baseCount i:ℚ)/(2:ℚ)^i ≤ (baseCount j:ℚ)/(2:ℚ)^j + ε
  intro ε he
  have eps : (0:ℝ)<(ε:ℝ)/2 := by exact div_pos (by exact_mod_cast he) (by norm_num)
  obtain ⟨K,far⟩:=Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp converges) _ eps)
  refine ⟨K,fun i hi j hj => ?_⟩
  have xi:=far i hi
  have xj:=far j hj
  rw [Real.dist_eq,abs_lt] at xi xj
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  linarith

end CodeWhale44.Dyadic396
end

section
/- Moving prime-pair rows in a dyadic interval. The finite floor errors are negligible
even on nonrectangular windows cut out by p*q ≤ 2X. -/
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

private theorem row_card {T : Finset ℕ} {Y : ℝ}
    (h : ∀q∈T, q.Prime ∧ (q:ℝ)≤Y) : T.card ≤ Nat.primeCounting ⌊Y⌋₊ := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro q hq
  obtain ⟨pp,ub⟩:=h q hq
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ub,pp⟩

theorem pair_rows_small (P : ℕ → Finset ℕ) (Q : ℕ → ℕ → Finset ℕ) (R : ℕ → ℝ) {A : ℝ}
    (hA : 0<A) (limR : Tendsto R atTop atTop)
    (mass : ∀ᶠ X in atTop, (∑p∈P X, (1:ℝ)/p) ≤ A)
    (scale : ∀ᶠ X in atTop, ∀p∈P X, 0<p ∧ R X≤2*(X:ℝ)/p)
    (prime : ∀ᶠ X in atTop, ∀p∈P X, ∀q∈Q X p, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p) :
    Tendsto (fun X : ℕ => (∑p∈P X, ((Q X p).card:ℝ))/(X:ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  have small := (Metric.tendsto_nhds.mp prime_count_small) (ε/(4*A)) (by positivity)
  obtain ⟨M,hM⟩:=eventually_atTop.1 small
  filter_upwards [mass,scale,prime,limR.eventually (eventually_ge_atTop M),eventually_gt_atTop (0:ℕ)]
    with X hmass hscale hprime hR hX
  have xp : 0<(X:ℝ) := by exact_mod_cast hX
  have each (p) (hp : p∈P X) : ((Q X p).card:ℝ) ≤ (ε/(4*A)*(2*(X:ℝ)))*(1/p) := by
    obtain ⟨pp,ub⟩:=hscale p hp
    have ppos : 0<(p:ℝ) := by exact_mod_cast pp
    let Y : ℝ := 2*(X:ℝ)/p
    have yp : 0<Y := by dsimp [Y]; positivity
    have h := hM Y (hR.trans ub)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) yp.le),div_lt_iff₀ yp] at h
    have c₀ : (Q X p).card ≤ Nat.primeCounting ⌊Y⌋₊ := row_card (Y:=Y) (hprime p hp)
    have c : ((Q X p).card:ℝ) ≤ Nat.primeCounting ⌊Y⌋₊ := by exact_mod_cast c₀
    calc _ ≤ (ε/(4*A))*Y := c.trans h.le
         _ = _ := by dsimp [Y]; ring
  have approx := sum_le_sum each
  rw [←mul_sum] at approx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sum_nonneg fun p _=>by positivity) xp.le),div_lt_iff₀ xp]
  calc _ ≤ _ := approx
       _ ≤ (ε/(4*A)*(2*(X:ℝ)))*A := by gcongr
       _ < _ := by field_simp; nlinarith [mul_pos pos xp, mul_pos (mul_pos pos xp) hA]

/-- For any window of prime divisors, every pair contributes one floor error at each endpoint. -/
theorem pair_floor_bound (X : ℕ) (P : Finset ℕ) (Q : ℕ → Finset ℕ)
    (hp : ∀p∈P, 0<p) (hq : ∀p∈P, ∀q∈Q p,0<q) :
    |(∑p∈P, ∑q∈Q p, (countAll (p*q) X:ℝ)) -
      (X:ℝ)*(∑p∈P, ∑q∈Q p, (1:ℝ)/(p*q))| ≤
      2*(∑p∈P, ((Q p).card:ℝ)) := by
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  calc _ ≤ ∑p∈P, |(∑q∈Q p, (countAll (p*q) X:ℝ)) - (X:ℝ)*(∑q∈Q p, (1:ℝ)/(p*q))| :=
          abs_sum_le_sum_abs _ _
       _ ≤ _ := sum_le_sum (fun p mp=>by
         rw [mul_sum,←sum_sub_distrib]
         calc _ ≤ ∑q∈Q p, |(countAll (p*q) X:ℝ)-(X:ℝ)*(1/(p*q))| := abs_sum_le_sum_abs _ _
              _ ≤ ∑_q∈Q p,2 := sum_le_sum (fun q mq=>by
                simpa only [Nat.cast_mul,mul_one_div] using all_approx (Nat.mul_pos (hp p mp) (hq p mp q mq)) X)
              _ = _ := by simp [mul_comm])

end CodeWhale44.Dyadic396
end

section
/- Macroscopic prime-exponent rectangles for the unmarked two-prime measure. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

noncomputable def powerBand (a b : ℝ) (X : ℕ) :=
  band ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊

noncomputable def bandMass (a b : ℝ) (X : ℕ) :=
  ∑p∈powerBand a b X,(1:ℝ)/p

theorem bandMass_limit {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    Tendsto (bandMass a b) atTop (nhds (log (b/a))) := by
  apply ((prime_band ha (ha.trans_le hab)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
  have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
  have le : ⌊(X:ℝ)^a⌋₊ ≤ ⌊(X:ℝ)^b⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le x1 hab)
  simp only [Function.comp_apply,primeSum,bandMass,powerBand,band,sum_filter]
  have id := sum_Ioc_consecutive (fun p:ℕ=>if p.Prime then (1:ℝ)/p else 0) (Nat.zero_le _) le
  linarith

theorem powerBand_floor_negligible {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1)
    (Q : ℕ→ℕ→Finset ℕ)
    (hQ : ∀ᶠ X in atTop, ∀p∈powerBand a b X, ∀q∈Q X p, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p) :
    Tendsto (fun X:ℕ => (∑p∈powerBand a b X, ∑q∈Q X p, (countAll (p*q) X:ℝ)) / X -
      (∑p∈powerBand a b X, ∑q∈Q X p, (1:ℝ)/(p*q))) atTop (nhds 0) := by
  let A:=max (log (b/a)+1) 1
  have bound := (bandMass_limit ha hab).eventually (eventually_lt_nhds (show log (b/a)<A by
    exact (lt_add_one _).trans_le (le_max_left _ _)))
  have scale : ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, 0<p ∧ (X:ℝ)^(1-b)≤2*(X:ℝ)/p := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
    have xp : 0<(X:ℝ) := by linarith
    intro p hp
    obtain ⟨iv,pp⟩:=mem_filter.mp hp
    have ub : (p:ℝ)≤(X:ℝ)^b := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp iv).2
    refine ⟨pp.pos,(le_div_iff₀ (by exact_mod_cast pp.pos)).2 ?_⟩
    calc (X:ℝ)^(1-b)*p ≤ (X:ℝ)^(1-b)*(X:ℝ)^b := by gcongr
         _ = X := by rw [←Real.rpow_add xp]; norm_num
         _ ≤ _ := by linarith
  have num := pair_rows_small (powerBand a b) Q (fun X=>(X:ℝ)^(1-b))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    ((tendsto_rpow_atTop (by linarith : 0<1-b)).comp tendsto_natCast_atTop_atTop)
    (bound.mono fun _ h=>h.le) scale hQ
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have two := num.const_mul 2
  rw [mul_zero] at two
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ two
  filter_upwards [hQ,scale,eventually_gt_atTop (0:ℕ)] with X qs ps hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have floor:=pair_floor_bound X _ (Q X) (fun p hp => (ps p hp).1) (fun p hp q hq => (qs p hp q hq).1.pos)
  have eq (U V : ℝ) : |U/X - V| = |U-X*V|/X := by
    rw [←show |(U-X*V)/(X:ℝ)|=|U-X*V|/X by rw [abs_div,abs_of_pos xp]]
    congr 1
    field_simp
  rw [eq]
  calc _ ≤ _ := div_le_div_of_nonneg_right floor xp.le
       _ = _ := by ring

noncomputable def rawRectangle (a b c d : ℝ) (X : ℕ) : ℝ :=
  ∑p∈powerBand a b X, ∑q∈powerBand c d X, (countAll (p*q) X:ℝ)

theorem rawRectangle_limit {a b c d : ℝ} (ha : 0<a) (ab : a≤b) (hc : 0<c) (cd : c≤d) (ceiling : b+d≤1) :
    Tendsto (fun X:ℕ=>rawRectangle a b c d X / X) atTop (nhds (log (b/a)*log (d/c))) := by
  have Q : ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
    have xp : 0<(X:ℝ) := by linarith
    intro p mp q mq
    obtain ⟨ipc,pc⟩:=mem_filter.mp mp
    obtain ⟨iqc,qc⟩:=mem_filter.mp mq
    have pu : (p:ℝ)≤(X:ℝ)^b := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp ipc).2
    have qu : (q:ℝ)≤(X:ℝ)^d := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp iqc).2
    refine ⟨qc,(le_div_iff₀ (by exact_mod_cast pc.pos)).2 ?_⟩
    calc (q:ℝ)*p ≤ (X:ℝ)^d*(X:ℝ)^b := by gcongr
         _ = (X:ℝ)^(b+d) := by rw [add_comm,Real.rpow_add xp]
         _ ≤ (X:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le x1 ceiling
         _ ≤ _ := by rw [Real.rpow_one]; linarith
  have err:=powerBand_floor_negligible ha ab (by linarith) (fun X _ => powerBand c d X) Q
  have harm:=(bandMass_limit ha ab).mul (bandMass_limit hc cd)
  have lim:=err.add harm
  rw [zero_add] at lim
  apply lim.congr
  intro X
  dsimp [rawRectangle,bandMass]
  rw [sum_mul]
  simp only [mul_sum,div_mul_div_comm,one_mul,sub_add_cancel]

end CodeWhale44.Dyadic396
end

section
/- Uniform control of harmonic prime mass in thin, moving exponent windows. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

private theorem bandMass_formula {X : ℕ} (hX : 1 < (X : ℝ)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    bandMass a b X = log (b / a) + Mertens.E₂p ((X : ℝ)^b) - Mertens.E₂p ((X : ℝ)^a) := by
  have pos := zero_lt_one.trans hX
  have hb := ha.trans_le hab
  have le : ⌊(X:ℝ)^a⌋₊ ≤ ⌊(X:ℝ)^b⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le hab)
  have j := sum_Ioc_consecutive (fun p:ℕ => if p.Prime then (1:ℝ)/p else 0) (Nat.zero_le _) le
  have eq : bandMass a b X = primeSum ((X:ℝ)^b) - primeSum ((X:ℝ)^a) := by
    simp only [primeSum,bandMass,powerBand,band,sum_filter]
    linarith
  rw [eq]
  simp only [primeSum, Mertens.sum_prime_div_eq, Real.log_rpow pos,
    Real.log_mul ha.ne' (Real.log_pos hX).ne', Real.log_mul hb.ne' (Real.log_pos hX).ne',
    Real.log_div hb.ne' ha.ne']
  ring

/-- The same threshold in X works for every pair of exponents above c. -/
theorem uniform_bandMass {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, c ≤ a → a ≤ b →
      |bandMass a b X - log (b/a)| ≤ ε := by
  have lim : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 Mertens.E₂p.bound'
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp lim (ε/2) (by positivity))
  have grow := ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop M)
  filter_upwards [grow,eventually_gt_atTop (1:ℕ)] with X big x1
  have hX : 1 < (X:ℝ) := by exact_mod_cast x1
  intro a b ca ab
  have small (t : ℝ) (ht : c ≤ t) : |Mertens.E₂p ((X:ℝ)^t)| < ε/2 := by
    have atScale := hM ((X:ℝ)^t) (big.trans (Real.rpow_le_rpow_of_exponent_le hX.le ht))
    simpa only [Real.dist_eq,sub_zero] using atScale
  rw [bandMass_formula hX (hc.trans_le ca) ab]
  have ua := abs_lt.mp (small a ca)
  have ub := abs_lt.mp (small b (ca.trans ab))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An exponent window of width at most w has mass at most w/c plus the
chosen error, uniformly even if its location depends on both X and p. -/
theorem moving_band_bound {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b w : ℝ, c ≤ a → a ≤ b → b-a ≤ w →
      bandMass a b X ≤ w/c + ε := by
  filter_upwards [uniform_bandMass hc he] with X h
  intro a b w ca ab width
  have ap := hc.trans_le ca
  have bp := ap.trans_le ab
  have rate : (b-a)/a ≤ w/c := by
    calc (b-a)/a ≤ w/a := by gcongr
         _ ≤ w/c := div_le_div_of_nonneg_left ((sub_nonneg.mpr ab).trans width) hc ca
  have ident : b/a-1 = (b-a)/a := by field_simp
  have logle := Real.log_le_sub_one_of_pos (div_pos bp ap)
  have err := (abs_le.mp (h a b ca ab)).2
  linarith

noncomputable def primeExponent (X q : ℕ) : ℝ := log q / log X

theorem mem_powerBand_exponents {X q : ℕ} {a b : ℝ} (hX : 1 < (X:ℝ))
    (qp : q.Prime) : q ∈ powerBand a b X ↔ a < primeExponent X q ∧ primeExponent X q ≤ b := by
  have px := zero_lt_one.trans hX
  have pq : 0 < (q:ℝ) := by exact_mod_cast qp.pos
  have lx := Real.log_pos hX
  simp only [powerBand, band, mem_filter, mem_Ioc, qp, and_true,
    Nat.floor_lt (Real.rpow_nonneg px.le _), Nat.le_floor_iff (Real.rpow_nonneg px.le _)]
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos px _) pq,
      ← Real.log_le_log_iff pq (Real.rpow_pos_of_pos px _)]
  simp only [Real.log_rpow px, primeExponent, lt_div_iff₀ lx, div_le_iff₀ lx]

/-- Uniform control for arbitrary prime rows near a moving exponent. In particular,
choose the center as u or 1-u to remove either boundary in the two-prime problem. -/
theorem harmonic_strip_bound {a b c η e : ℝ} (hc : 0 < c) (he : 0 < e) (hη : 0 < η)
    (center : ℕ → ℕ → ℝ) (Q : ℕ → ℕ → Finset ℕ)
    (contains : ∀ᶠ X in atTop, ∀p∈powerBand a b X, ∀q∈Q X p,
      q.Prime ∧ c < primeExponent X q ∧ |primeExponent X q - center X p| ≤ η) :
    ∀ᶠ X in atTop, (∑p∈powerBand a b X, ∑q∈Q X p, (1:ℝ)/(p*q)) ≤
      bandMass a b X * (3*η/c + e) := by
  filter_upwards [moving_band_bound hc he,contains,eventually_gt_atTop (1:ℕ)] with X bound qs x1
  have hX : 1 < (X:ℝ) := by exact_mod_cast x1
  unfold bandMass
  rw [sum_mul]
  apply sum_le_sum
  intro p mp
  let l := max c (center X p - 2*η)
  let u := max c (center X p + η)
  have lu : l ≤ u := max_le_max_left c (by linarith)
  have width : u-l ≤ 3*η := by
    change max c (center X p + η) - max c (center X p - 2*η) ≤ 3*η
    have left := le_max_left c (center X p - 2*η)
    have right := le_max_right c (center X p - 2*η)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  have sub : Q X p ⊆ powerBand l u X := by
    intro q hq
    obtain ⟨qp,low,near⟩ := qs p mp q hq
    obtain ⟨lo,hi⟩ := abs_le.mp near
    exact (mem_powerBand_exponents hX qp).2
      ⟨max_lt low (by linarith), (by linarith : primeExponent X q ≤ center X p + η).trans
        (le_max_right _ _)⟩
  have inner : (∑q∈Q X p, (1:ℝ)/q) ≤ bandMass l u X :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  calc (∑q∈Q X p, (1:ℝ)/(p*q)) = (1/(p:ℝ)) * ∑q∈Q X p, (1:ℝ)/q := by
         rw [mul_sum]
         simp only [div_mul_div_comm,one_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_left
         (inner.trans (bound l u (3*η) (le_max_left _ _) lu width)) (by positivity)

/-- Counts the actual multiples pq in (X,2X], normalized by X.
The estimate is uniform in the moving center, and the coefficient is independent of η. -/
theorem raw_strip_bound {a b c η : ℝ} (ha : 0<a) (ab : a≤b) (hb : b<1)
    (hc : 0<c) (hη : 0<η) (center : ℕ → ℕ → ℝ) (Q : ℕ → ℕ → Finset ℕ)
    (contains : ∀ᶠ X in atTop, ∀p∈powerBand a b X, ∀q∈Q X p,
      q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p ∧ c < primeExponent X q ∧ |primeExponent X q - center X p| ≤ η) :
    ∀ᶠ X in atTop, (∑p∈powerBand a b X, ∑q∈Q X p, (countAll (p*q) X:ℝ)) / X ≤
      η * (1 + (log (b/a)+1)*(3/c+1)) := by
  have raw := powerBand_floor_negligible ha ab hb Q
    (contains.mono fun X h p mp q mq => ⟨(h p mp q mq).1,(h p mp q mq).2.1⟩)
  have rows := harmonic_strip_bound hc hη hη center Q
    (contains.mono fun X h p mp q mq => ⟨(h p mp q mq).1,(h p mp q mq).2.2⟩)
  have total := (bandMass_limit ha ab).eventually (eventually_lt_nhds (lt_add_one (log (b/a))))
  filter_upwards [raw.eventually (eventually_lt_nhds hη),rows,total] with X err rc tc
  have factor : 0 ≤ 3*η/c+η := by positivity
  have bound := rc.trans (mul_le_mul_of_nonneg_right tc.le factor)
  calc _ ≤ η + (log (b/a)+1)*(3*η/c+η) := by linarith
       _ = _ := by ring

end CodeWhale44.Dyadic396
end

section
/- Finite rectangle approximations for convergence of the unordered pair count. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

/-- An exact partition of a prime power band. Endpoints belong to the lower cell. -/
theorem sum_powerBand_grid (X : ℕ) {h : ℝ} (hh : 0 ≤ h) (hx : 1 ≤ (X:ℝ))
    (s : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (∑p∈powerBand s (s + n*h) X, f p) =
      ∑i∈range n, ∑p∈powerBand (s+i*h) (s+(i+1)*h) X, f p := by
  induction n with
  | zero => simp [powerBand,band]
  | succ n ih =>
    rw [sum_range_succ, ←ih, Nat.cast_succ]
    simp only [powerBand,band,sum_filter]
    symm
    apply sum_Ioc_consecutive
    · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)))
    · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx (by linarith))

/-- A square of mesh h that contains an interior point has the margins needed
for the character estimates. The larger coordinate lies entirely on a single
side of the square-root transition. -/
theorem interior_box_parameters {a b c d u v h : ℝ}
    (hh : 0<h) (ua : a≤u) (ub : u≤b) (vc : c≤v) (vd : v≤d)
    (wx : b-a≤h) (wy : d-c≤h) (lower : 1/3 + 9*h < u)
    (diag : u+9*h < v) (slope : u+v+9*h < 1)
    (half : v+9*h < 1/2 ∨ 1/2+9*h < v) :
    1/3<a ∧ b<1/2 ∧ b<c ∧ b+d<1 ∧
    (∃ t : ℝ, (b-a)+(d-c)<t ∧ t<a ∧ t<c-b ∧ t<1-(b+d)) ∧
    ((d<1/2 ∧ 2*d+(b-a)<1) ∨ 1/2<c) := by
  refine ⟨by linarith,by linarith,by linarith,by linarith,
    ⟨3*h,by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  rcases half with low | high
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr (by linarith)

/-- Only convergence of the marked pair term is required for the registered
step. There is no requirement to evaluate the limiting triangle integral. -/
theorem limit_of_rectangular_approximations {ι : Type*} (f : ℕ → ℝ)
    (approx : ∀ δ : ℝ, 0<δ → ∃ (I : Finset ι) (g : ι → ℕ → ℝ) (L : ι → ℝ),
      (∀ i∈I, Tendsto (g i) atTop (𝓝 (L i))) ∧
      ∀ᶠ X : ℕ in atTop, |f X - ∑i∈I,g i X| ≤ δ) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨I,g,L,limits,small⟩ := approx (ε/5) (by positivity)
  have converges : Tendsto (fun X => ∑i∈I,g i X) atTop (𝓝 (∑i∈I,L i)) :=
    tendsto_finsetSum I limits
  have approach := Metric.tendsto_nhds.mp converges (ε/5) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small.and approach)
  refine ⟨N,fun i hi j hj => ?_⟩
  obtain ⟨ri,li⟩ := hN i hi
  obtain ⟨rj,lj⟩ := hN j hj
  simp only [Real.dist_eq,abs_lt] at li lj ⊢
  obtain ⟨ril,riu⟩ := abs_le.mp ri
  obtain ⟨rjl,rju⟩ := abs_le.mp rj
  constructor <;> linarith

end CodeWhale44.Dyadic396
end

section
/- Ordered pairs of distinct witness primes in the registered padding convention. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

def pairWeight (m : ℕ) := (obstructions m).card.choose 2
def standardPairs (X : ℕ) := ∑m∈between X,pairWeight m
def pairHits (p q X : ℕ) :=
  ((between X).filter fun m => p<q ∧ p∈obstructions m ∧ q∈obstructions m).card

theorem pairWeight_le (m : ℕ) : pairWeight m ≤ 1 := by
  have h := at_most_two m
  unfold pairWeight
  interval_cases e : (obstructions m).card <;> decide

private theorem choose_order (S : Finset ℕ) :
    (∑p∈S,∑q∈S, if p<q then 1 else 0) = S.card.choose 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S top ih =>
    have fresh : a∉S := fun ha => (lt_irrefl a) (top a ha)
    have none : (∑q∈S, if a<q then (1:ℕ) else 0) = 0 :=
      sum_eq_zero (fun q mq => if_neg (not_lt.mpr (top q mq).le))
    have addOne (p : ℕ) (hp : p∈S) :
        (∑q∈insert a S, if p<q then (1:ℕ) else 0) =
          1 + ∑q∈S, if p<q then 1 else 0 := by rw [sum_insert fresh,if_pos (top p hp)]
    rw [sum_insert fresh, sum_insert fresh, if_neg (lt_irrefl a), none, zero_add, zero_add,
      sum_congr rfl addOne, sum_add_distrib, ih, card_insert_of_notMem fresh]
    simp [Nat.choose_succ_succ]

theorem standard_pairs_sum (X : ℕ) :
    standardPairs X = ∑p∈primesThrough (2*X),∑q∈primesThrough (2*X),pairHits p q X := by
  classical
  let T := primesThrough (2*X)
  unfold standardPairs pairHits
  simp only [Finset.card_filter]
  rw [show (∑p∈T,∑q∈T,∑m∈between X,
      if p<q ∧ p∈obstructions m ∧ q∈obstructions m then (1:ℕ) else 0) =
      ∑m∈between X,∑p∈T,∑q∈T,if p<q ∧ p∈obstructions m ∧ q∈obstructions m then 1 else 0 by
    rw [sum_comm (s:=between X) (t:=T)]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]]
  apply sum_congr rfl
  intro m hm
  have sub : obstructions m ⊆ T := by
    intro p hp
    obtain ⟨prime,divides,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨prime.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) divides).trans
      (mem_Ioc.mp (show m∈Ioc X (2*X) from hm)).2⟩,prime⟩
  let S := obstructions m
  have same : T.filter (·∈S) = S := by ext p; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h=>sub h
  change S.card.choose 2 = ∑p∈T,∑q∈T,if p<q ∧ p∈S ∧ q∈S then 1 else 0
  rw [←choose_order S]
  calc (∑p∈S,∑q∈S, if p<q then (1:ℕ) else 0) =
       ∑p∈T.filter (·∈S),∑q∈T.filter (·∈S), if p<q then 1 else 0 := by rw [same]
       _ = _ := by
         simp only [sum_filter]
         apply sum_congr rfl
         intro p _
         by_cases hp : p∈S
         · simp only [hp,if_true,true_and]
           apply sum_congr rfl
           intro q _
           split_ifs <;> simp_all
         · simp [hp]

theorem edge_pair_bound (k : ℕ) :
    pairs k ≤ standardPairs (2^k)+18 ∧ standardPairs (2^k) ≤ pairs k+1 := by
  let X : ℕ := 2^k
  have xp : 0<X := by dsimp [X]; positivity
  let extra := Icc (X-17) X
  have same : block k ∪ {2*X} = extra ∪ between X := by
    ext n
    simp only [block,extra,between,mem_union,mem_singleton,mem_Ico,mem_Icc,mem_Ioc]
    change ((X-17≤n ∧ n<2*X) ∨ n=2*X) ↔ _
    omega
  have left : Disjoint (block k) {2*X} := by
    rw [disjoint_singleton_right]
    simp [block,X]
  have right : Disjoint extra (between X) := by
    rw [disjoint_left]
    intro m em bm
    exact ((mem_Ioc.mp bm).1).not_ge (mem_Icc.mp em).2
  have identity := congrArg (fun t : Finset ℕ=>∑m∈t,pairWeight m) same
  change (∑m∈block k∪{2*X},pairWeight m)=∑m∈extra∪between X,pairWeight m at identity
  rw [sum_union left,sum_union right,sum_singleton] at identity
  change pairs k+pairWeight (2*X)=(∑m∈extra,pairWeight m)+standardPairs X at identity
  have cap : (∑m∈extra,pairWeight m)≤18 := by
    calc _ ≤ ∑_m∈extra,1 := sum_le_sum fun m _=>pairWeight_le m
         _ ≤ 18 := by simp [extra]; omega
  have endTerm := pairWeight_le (2*X)
  change pairs k ≤ standardPairs X+18 ∧ standardPairs X ≤ pairs k+1
  omega

theorem registered_pairs_limit {b : ℝ}
    (rows : Tendsto (fun X:ℕ => (standardPairs X:ℝ)/X) atTop (𝓝 b)) :
    Tendsto (fun k:ℕ => (pairs k:ℝ)/(2:ℝ)^k) atTop (𝓝 b) := by
  have powNat : Tendsto (fun k : ℕ=>(2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have powReal : Tendsto (fun k : ℕ=>(2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have mid := rows.comp powNat
  simp only [Function.comp_def,Nat.cast_pow,Nat.cast_ofNat] at mid
  have low := mid.sub (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop powReal)
  have hi := mid.add (tendsto_const_nhds (x:=(18:ℝ)) |>.div_atTop powReal)
  simp only [add_zero,sub_zero] at low hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hi
  · filter_upwards with k
    have h : (standardPairs (2^k):ℝ) ≤ (pairs k:ℝ)+1 := by exact_mod_cast (edge_pair_bound k).2
    simp only [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · filter_upwards with k
    have h : (pairs k:ℝ) ≤ (standardPairs (2^k):ℝ)+18 := by exact_mod_cast (edge_pair_bound k).1
    simpa only [←add_div] using div_le_div_of_nonneg_right h (show 0≤(2:ℝ)^k by positivity)

end CodeWhale44.Dyadic396
end

section
/- Compact exponent support for the marked prime pairs and exact cofactor rows. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

private theorem product_dvd_of_hits {m p q : ℕ} (pq : p<q)
    (hp : p∈obstructions m) (hq : q∈obstructions m) : p*q ∣ m := by
  obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  obtain ⟨qp,dq,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact ((Nat.coprime_primes pp qp).2 pq.ne).mul_dvd_of_dvd_of_dvd dp dq

theorem pairHits_le_all (p q X : ℕ) : pairHits p q X ≤ countAll (p*q) X := by
  by_cases hpq : 0 < p*q
  · have sub : ((between X).filter fun m => p<q ∧ p∈obstructions m ∧ q∈obstructions m) ⊆
        (between X).filter (fun m => p*q∣m ∧ True) := by
      intro m hm
      obtain ⟨mem,pq,hp,hq⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem,product_dvd_of_hits pq hp hq,trivial⟩
    calc pairHits p q X ≤ _ := card_le_card sub
         _ = _ := by rw [quot_count hpq X (fun _=>True)]; simp [countAll]
  · have empty : ((between X).filter fun m => p<q ∧ p∈obstructions m ∧ q∈obstructions m) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨_,_,mp,mq⟩ := mem_filter.mp hm
      exact hpq (Nat.mul_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp mp).1).pos
        (Nat.prime_of_mem_primeFactors (mem_filter.mp mq).1).pos)
    simp [pairHits,empty]

theorem pairHits_support {X p q : ℕ} (hX : 1 < (X:ℝ)) (hit : 0 < pairHits p q X) :
    p.Prime ∧ q.Prime ∧ p<q ∧ p*q≤2*X ∧
    1/3 < primeExponent X p ∧ primeExponent X p < primeExponent X q ∧
      primeExponent X p + primeExponent X q ≤ 1 + log 2 / log X := by
  obtain ⟨m,hm⟩ := card_pos.mp hit
  obtain ⟨inBlock,pq,op,oq⟩ := mem_filter.mp hm
  obtain ⟨pp,_,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp op).1
  have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp oq).1
  obtain ⟨xm,mx⟩ := mem_Ioc.mp (show m∈between X from inBlock)
  have prod := (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (product_dvd_of_hits pq op oq)).trans mx
  have cube := (mem_filter.mp op).2.2.1
  have xp : 0 < (X:ℝ) := zero_lt_one.trans hX
  have pr : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  have qr : 0 < (q:ℝ) := by exact_mod_cast qp.pos
  have below : (X:ℝ) < (p:ℝ)^3 := by exact_mod_cast (show X<p^3 by omega)
  have lc := Real.log_lt_log xp below
  rw [Real.log_pow] at lc
  have ld := Real.log_lt_log pr (by exact_mod_cast pq : (p:ℝ)<q)
  have upper : (p:ℝ)*q ≤ 2*(X:ℝ) := by exact_mod_cast prod
  have lh := Real.log_le_log (mul_pos pr qr) upper
  rw [Real.log_mul pr.ne' qr.ne',Real.log_mul (by norm_num) xp.ne'] at lh
  have lx := Real.log_pos hX
  refine ⟨pp,qp,pq,prod,?_,?_,?_⟩
  · unfold primeExponent
    apply (lt_div_iff₀ lx).2
    norm_num at lc
    linarith
  · exact div_lt_div_of_pos_right ld lx
  · unfold primeExponent
    rw [←add_div, ←div_self lx.ne' (a:=log X), ←add_div]
    exact div_le_div_of_nonneg_right (by linarith) lx.le

theorem pairHits_compact :
    ∀ᶠ X : ℕ in atTop, ∀p q, 0<pairHits p q X →
      p∈powerBand (1/4) (3/4) X ∧ q∈powerBand (1/4) (3/4) X := by
  have lim := (tendsto_const_nhds (x:=log 2)).div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/12)),eventually_gt_atTop (1:ℕ)]
    with X small xx
  change log 2 / log (X:ℝ) < 1/12 at small
  intro p q hit
  have hX : 1<(X:ℝ) := by exact_mod_cast xx
  obtain ⟨pp,qp,_,_,lo,ord,hi⟩ := pairHits_support hX hit
  exact ⟨(mem_powerBand_exponents hX pp).2 ⟨by linarith,by linarith⟩,
    (mem_powerBand_exponents hX qp).2 ⟨by linarith,by linarith⟩⟩

theorem pairHits_cofactors {p q X : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (cut : 34<p) (cp : 4*X<p^3) (cq : 4*X<q^3) :
    pairHits p q X = ((Ioc (X/(p*q)) (2*X/(p*q))).filter
      fun r => 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q).card := by
  let f := fun r : ℕ => 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q
  have hpos := Nat.mul_pos hp.pos hq.pos
  have eq : ((between X).filter fun m=> p<q ∧ p∈obstructions m ∧ q∈obstructions m) =
      (between X).filter (fun m => p*q∣m ∧ f (m/(p*q))) := by
    apply filter_congr
    intro m mem
    have mbox := mem_Ioc.mp (show m∈between X from mem)
    by_cases hd : p*q∣m
    · obtain ⟨r,rfl⟩ := hd
      have rp : 0<r := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at mbox
      have rem := pair_cofactor (r:=r) hp hq rp cut (cut.trans pq) (by omega) (by omega)
      simp only [pq,true_and,dvd_mul_right,Nat.mul_div_cancel_left _ hpos]
      exact rem
    · simp only [hd,false_and,iff_false]
      rintro ⟨_,op,oq⟩
      exact hd (product_dvd_of_hits pq op oq)
  unfold pairHits
  rw [eq,quot_count hpos X f]

end CodeWhale44.Dyadic396
end

section
/- Positive marked rows can be trimmed to interior grid rectangles at cost O(mesh). -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

noncomputable def zoneWeight (center : ℕ → ℕ → ℝ) (δ : ℝ) (X p q : ℕ) : ℝ :=
  if (q:ℝ) ≤ 2*(X:ℝ)/p ∧ |primeExponent X q - center X p| ≤ δ then countAll (p*q) X else 0

private theorem zone_pos (center : ℕ → ℕ → ℝ) (δ : ℝ) (X p q : ℕ) :
    0 ≤ zoneWeight center δ X p q := by unfold zoneWeight; split <;> positivity

noncomputable def squareMass (f : ℕ → ℕ → ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑p∈powerBand (1/4) (3/4) X, ∑q∈powerBand (1/4) (3/4) X, f X p q) / X

noncomputable def stripConstant : ℝ := 1 + (log ((3/4)/(1/4):ℝ)+1)*(3/(1/4)+1)

theorem zone_mass_bound (center : ℕ → ℕ → ℝ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ X : ℕ in atTop, squareMass (zoneWeight center δ) X ≤ δ*stripConstant := by
  let Q : ℕ → ℕ → Finset ℕ := fun (X p:ℕ) => (powerBand (1/4) (3/4) X).filter fun (q : ℕ) =>
    (q:ℝ) ≤ 2*(X:ℝ)/p ∧ |primeExponent X q - center X p| ≤ δ
  have qs : ∀ᶠ X : ℕ in atTop, ∀p∈powerBand (1/4) (3/4) X, ∀q∈Q X p, q.Prime ∧
      (q:ℝ)≤2*(X:ℝ)/p ∧ 1/4 < primeExponent X q ∧ |primeExponent X q-center X p|≤δ := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with X xx
    intro p _ q hq
    obtain ⟨inBand,top,near⟩ := mem_filter.mp hq
    have qp := (mem_filter.mp inBand).2
    have exps := (mem_powerBand_exponents (by exact_mod_cast xx) qp).1 inBand
    exact ⟨qp,top,exps.1,near⟩
  have est := raw_strip_bound (a:=1/4) (b:=3/4) (c:=1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd center Q qs
  simpa only [squareMass,zoneWeight,Q,sum_filter,stripConstant] using est

noncomputable def boundaryWeight (δ : ℝ) (X p q : ℕ) : ℝ :=
  zoneWeight (fun _ _ => 1/3) δ X q p + zoneWeight primeExponent δ X p q +
  zoneWeight (fun Y r => 1-primeExponent Y r) δ X p q + zoneWeight (fun _ _ => 1/2) δ X p q

theorem boundaryWeight_nonneg (δ : ℝ) (X p q : ℕ) : 0 ≤ boundaryWeight δ X p q :=
  add_nonneg (add_nonneg (add_nonneg (zone_pos ..) (zone_pos ..)) (zone_pos ..)) (zone_pos ..)

theorem boundary_mass_bound {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ X : ℕ in atTop, squareMass (boundaryWeight δ) X ≤ 4*δ*stripConstant := by
  filter_upwards [zone_mass_bound (fun _ _=>1/3) hd,zone_mass_bound primeExponent hd,
    zone_mass_bound (fun Y r=>1-primeExponent Y r) hd,zone_mass_bound (fun _ _=>1/2) hd]
    with X low diag slope half
  unfold squareMass at *
  unfold boundaryWeight
  simp only [sum_add_distrib,add_div]
  rw [sum_comm (f:=fun p q => zoneWeight (fun _ _ => 1/3) δ X q p)]
  linarith

def GoodBox (a b c d : ℝ) : Prop :=
  1/3<a ∧ a<b ∧ b<c ∧ c<d ∧
  (∃ t:ℝ, (b-a)+(d-c)<t ∧ t<a ∧ t<1-(b+d)) ∧ (2*d+(b-a)<1 ∨ 1/2<c)

/-- Outside a good rectangle, every genuine pair is charged to a physical
boundary strip. The first term uses the other order of summation. -/
theorem bad_box_bound {X p q : ℕ} {a b c d h : ℝ} (hX : 1<(X:ℝ)) (hh : 0<h)
    (hx : log 2/log X ≤ 9*h) (ab : a<b) (cd : c<d) (wx : b-a≤h) (wy : d-c≤h)
    (pbox : p∈powerBand a b X) (qbox : q∈powerBand c d X) (bad : ¬ GoodBox a b c d) :
    (pairHits p q X:ℝ) ≤ boundaryWeight (9*h) X p q := by
  by_cases pos : 0<pairHits p q X
  swap
  · simpa only [Nat.eq_zero_of_not_pos pos, Nat.cast_zero] using boundaryWeight_nonneg (9*h) X p q
  obtain ⟨pp,qp,pq,prod,lo,ord,hi⟩ := pairHits_support hX pos
  have pb := (mem_powerBand_exponents hX pp).1 pbox
  have qb := (mem_powerBand_exponents hX qp).1 qbox
  have d1 : (q:ℝ) ≤ 2*(X:ℝ)/p :=
    (le_div_iff₀ (by exact_mod_cast pp.pos : 0<(p:ℝ))).2
      (by exact_mod_cast (show q*p≤2*X by simpa [mul_comm] using prod))
  have d2 : (p:ℝ) ≤ 2*(X:ℝ)/q :=
    (le_div_iff₀ (by exact_mod_cast qp.pos : 0<(q:ℝ))).2 (by exact_mod_cast prod)
  have count : (pairHits p q X:ℝ) ≤ countAll (p*q) X := by exact_mod_cast pairHits_le_all p q X
  have mask : |primeExponent X p-1/3|≤9*h ∨ |primeExponent X q-primeExponent X p|≤9*h ∨
      |primeExponent X q-(1-primeExponent X p)|≤9*h ∨ |primeExponent X q-1/2|≤9*h := by
    by_contra! allFar
    obtain ⟨z1,z2,z3,z4⟩ := allFar
    rw [lt_abs] at z1 z2 z3 z4
    have lower : 1/3+9*h<primeExponent X p := by rcases z1 with h'|h' <;> linarith
    have dg : primeExponent X p+9*h<primeExponent X q := by rcases z2 with h'|h' <;> linarith
    have sl : primeExponent X p+primeExponent X q+9*h<1 := by rcases z3 with h'|h' <;> linarith
    have hf : primeExponent X q+9*h<1/2 ∨ 1/2+9*h<primeExponent X q := by
      rcases z4 with h'|h'
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    obtain ⟨goodLo,_,goodGap,_,⟨t,tw,tl,_,tu⟩,goodMode⟩ :=
      interior_box_parameters hh pb.1.le pb.2 qb.1.le qb.2 wx wy lower dg sl hf
    exact bad ⟨goodLo,ab,goodGap,cd,⟨t,tw,tl,tu⟩,goodMode.imp And.right id⟩
  have A := zone_pos (fun _ _=>1/3) (9*h) X q p
  have B := zone_pos primeExponent (9*h) X p q
  have C := zone_pos (fun Y r=>1-primeExponent Y r) (9*h) X p q
  have D := zone_pos (fun _ _=>1/2) (9*h) X p q
  unfold boundaryWeight
  rcases mask with m|m|m|m
  · rw [show zoneWeight (fun _ _=>1/3) (9*h) X q p = (countAll (p*q) X:ℝ) by
          unfold zoneWeight
          rw [if_pos ⟨d2,m⟩, Nat.mul_comm q p]]
    linarith
  · rw [show zoneWeight primeExponent (9*h) X p q = (countAll (p*q) X:ℝ) by simp [zoneWeight,d1,m]]
    linarith
  · rw [show zoneWeight (fun Y r=>1-primeExponent Y r) (9*h) X p q = (countAll (p*q) X:ℝ) by
          simp [zoneWeight,d1,m]]
    linarith
  · rw [show zoneWeight (fun _ _=>1/2) (9*h) X p q = (countAll (p*q) X:ℝ) by
          unfold zoneWeight
          rw [if_pos ⟨d1,m⟩]]
    linarith

end CodeWhale44.Dyadic396
end

section
/- Passing from separated marked rectangles to the exact registered pair limit. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real
open scoped Classical

noncomputable def boxValue (a b c d : ℝ) (f : ℕ → ℕ → ℕ → ℝ) (X : ℕ) :=
  (∑p∈powerBand a b X,∑q∈powerBand c d X, f X p q)/(X:ℝ)

noncomputable def cellLeft (h : ℝ) (i : ℕ) : ℝ := 1/4+i*h
noncomputable def cellRight (h : ℝ) (i : ℕ) : ℝ := 1/4+(i+1)*h

private theorem axis_sum (f : ℕ → ℝ) {X n : ℕ} (hx : 1≤(X:ℝ)) {h : ℝ}
    (hh : 0≤h) (endpt : 1/4+(n:ℝ)*h=3/4) :
    (∑p∈powerBand (1/4) (3/4) X,f p) =
    ∑i∈range n,∑p∈powerBand (cellLeft h i) (cellRight h i) X,f p := by
  simpa only [endpt,cellLeft,cellRight] using sum_powerBand_grid X hh hx (1/4) f n

noncomputable def gridValue (h : ℝ) (f : ℕ → ℕ → ℕ → ℝ) (ij : ℕ × ℕ) :=
  boxValue (cellLeft h ij.1) (cellRight h ij.1) (cellLeft h ij.2) (cellRight h ij.2) f

private theorem grid_sum (f : ℕ → ℕ → ℕ → ℝ) {X n : ℕ} (hx : 1≤(X:ℝ))
    {h : ℝ} (hh : 0≤h) (endpt : 1/4+(n:ℝ)*h=3/4) :
    squareMass f X = ∑ij∈range n ×ˢ range n, gridValue h f ij X := by
  simp only [squareMass,gridValue,boxValue,sum_product,←sum_div]
  congr 1
  rw [axis_sum _ hx hh endpt]
  apply sum_congr rfl
  intro i _
  simp_rw [axis_sum (fun q=>f X _ q) hx hh endpt]
  rw [sum_comm]

private theorem compact_marked :
    ∀ᶠ X : ℕ in atTop, (standardPairs X:ℝ)/X = squareMass (fun X p q=>(pairHits p q X:ℝ)) X := by
  filter_upwards [pairHits_compact,eventually_gt_atTop (1:ℕ)] with X support large
  let B := powerBand (1/4) (3/4) X
  let T := primesThrough (2*X)
  have x1 : 1 ≤ (X:ℝ) := by exact_mod_cast large.le
  have sub : B ⊆ T := by
    intro p hp
    obtain ⟨box,pp⟩ := mem_filter.mp hp
    have ub := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity : 0≤(X:ℝ)) (3/4))).1 (mem_Ioc.mp box).2
    have last := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (3/4:ℝ)≤1)
    rw [Real.rpow_one] at last
    have pn : p≤X := by exact_mod_cast ub.trans last
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,by omega⟩,pp⟩
  have part : (∑p∈B,∑q∈B,pairHits p q X) = ∑p∈T,∑q∈T,pairHits p q X := by
    calc _ = ∑p∈B,∑q∈T,pairHits p q X := by
           apply sum_congr rfl
           intro p _
           apply sum_subset sub
           intro q _ out
           exact Nat.eq_zero_of_not_pos (fun hi=>out (support p q hi).2)
         _ = _ := by
           apply sum_subset sub
           intro p _ out
           exact sum_eq_zero (fun q _=>Nat.eq_zero_of_not_pos (fun hi=>out (support p q hi).1))
  rw [standard_pairs_sum]
  unfold squareMass
  congr 1
  have e := congrArg (fun z : ℕ => (z:ℝ)) part.symm
  simpa only [Nat.cast_sum,B,T] using e

def cellGood (h : ℝ) (ij : ℕ × ℕ) : Prop :=
  GoodBox (cellLeft h ij.1) (cellRight h ij.1) (cellLeft h ij.2) (cellRight h ij.2)

private theorem bad_cell {X : ℕ} {h : ℝ} (hX : 1<(X:ℝ)) (hh : 0<h)
    (hx : log 2/log X≤9*h) (ij : ℕ × ℕ) (bad : ¬cellGood h ij) :
    gridValue h (fun Y p q=>(pairHits p q Y:ℝ)) ij X ≤ gridValue h (boundaryWeight (9*h)) ij X := by
  unfold gridValue boxValue
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  have w (i : ℕ) : cellRight h i - cellLeft h i = h := by unfold cellLeft cellRight; ring
  exact bad_box_bound hX hh hx (by linarith [w ij.1]) (by linarith [w ij.2])
    (w ij.1).le (w ij.2).le hp hq bad

/-- Convergence of all good rectangles suffices. The proof sums the four strips
discarded along the cube, diagonal, product and square-root boundaries. -/
theorem standard_limit_of_good_boxes
    (rect : ∀ {a b c d : ℝ}, GoodBox a b c d →
      ∃ L : ℝ, Tendsto (boxValue a b c d (fun X p q=>(pairHits p q X:ℝ))) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto (fun X:ℕ=>(standardPairs X:ℝ)/X) atTop (𝓝 L) := by
  classical
  apply limit_of_rectangular_approximations (ι:=ℕ×ℕ)
  intro δ delta
  have cpos : 0<stripConstant := by
    unfold stripConstant
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤(3/4)/(1/4))
    positivity
  obtain ⟨n,nb⟩ := exists_nat_gt (18*stripConstant/δ)
  have nr : (0:ℝ)<n := (by positivity : (0:ℝ)<18*stripConstant/δ).trans nb
  let h : ℝ := 1/(2*(n:ℝ))
  have hh : 0<h := by dsimp [h]; positivity
  have endpt : 1/4+(n:ℝ)*h=3/4 := by dsimp [h]; field_simp; ring
  have eBound : 4*(9*h)*stripConstant≤δ := by
    have enough := (div_lt_iff₀ delta).1 nb
    dsimp [h]
    field_simp
    nlinarith
  let T := range n ×ˢ range n
  let I := T.filter (cellGood h)
  let f := fun (X p q:ℕ) => (pairHits p q X:ℝ)
  have lim (ij : ℕ × ℕ) (m : ij∈I) : ∃ L : ℝ, Tendsto (gridValue h f ij) atTop (𝓝 L) :=
    rect ((mem_filter.mp m).2)
  let L := fun ij => if m : ij∈I then (lim ij m).choose else 0
  refine ⟨I,gridValue h f,L,?_,?_⟩
  · intro ij m
    simpa only [L,dif_pos m] using (lim ij m).choose_spec
  have t0 := (tendsto_const_nhds (x:=log 2)).div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t0.eventually (eventually_lt_nhds (mul_pos (by norm_num : (0:ℝ)<9) hh)),
    boundary_mass_bound (mul_pos (by norm_num : (0:ℝ)<9) hh), compact_marked, eventually_gt_atTop (1:ℕ)]
    with X small total eq xx
  have hX : 1<(X:ℝ) := by exact_mod_cast xx
  have x0 : 0≤(X:ℝ) := Nat.cast_nonneg _
  have idf : (standardPairs X:ℝ)/X=∑ij∈T,gridValue h f ij X :=
    eq.trans (grid_sum f hX.le hh.le endpt)
  have idb := grid_sum (boundaryWeight (9*h)) hX.le hh.le endpt
  have nonneg (ij : ℕ × ℕ) : 0≤gridValue h f ij X :=
    div_nonneg (sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>Nat.cast_nonneg _))) x0
  have bpos (ij : ℕ × ℕ) : 0≤gridValue h (boundaryWeight (9*h)) ij X :=
    div_nonneg (sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>boundaryWeight_nonneg ..))) x0
  have lo : (∑ij∈I,gridValue h f ij X) ≤ ∑ij∈T,gridValue h f ij X :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ij _ _=>nonneg ij)
  have hi : (∑ij∈T,gridValue h f ij X) ≤ (∑ij∈I,gridValue h f ij X) +
      ∑ij∈T,gridValue h (boundaryWeight (9*h)) ij X := by
    change _ ≤ (∑ij∈T.filter (cellGood h),_) + _
    rw [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro ij _
    by_cases yes : cellGood h ij
    · rw [if_pos yes]
      exact le_add_of_nonneg_right (bpos ij)
    · rw [if_neg yes,zero_add]
      exact bad_cell hX hh small.le ij yes
  rw [idf,abs_of_nonneg (sub_nonneg.mpr lo)]
  change squareMass (boundaryWeight (9*h)) X = ∑ij∈T,gridValue h (boundaryWeight (9*h)) ij X at idb
  linarith [total.trans eBound]

end CodeWhale44.Dyadic396
end

section
/- Away from a coefficient-dependent bounded interval the cofactor phase has a uniform slope. -/
namespace CodeWhale44.Dyadic396
open Finset

theorem slope_gap {h k j a b δ : ℝ} (pa : 0<a) (ab : a≤b) (hh : 1≤|h|)
    (small : 2*|k|≤a*b) (ra : |h*a+k/a-j|≤δ) (rb : |h*b+k/b-j|≤δ) :
    b-a≤4*δ := by
  have pb:=pa.trans_le ab
  have m : |k/(a*b)|≤1/2 := by
    rw [abs_div, abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb)]
    linarith
  have slope : 1/2≤|h-k/(a*b)| := by
    have id : h=(h-k/(a*b)) + k/(a*b) := by ring
    have tr := abs_add_le (h-k/(a*b)) (k/(a*b))
    rw [←id] at tr
    linarith
  have ident : (b-a)*(h-k/(a*b))=(h*b+k/b-j)-(h*a+k/a-j) := by
    field_simp
    ring
  have upper : |(b-a)*(h-k/(a*b))|≤2*δ := by
    rw [ident]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ab)] at upper
  nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr slope)]

/-- For one integer level, a well-separated frequency puts the integer q in a single short interval. -/
theorem slope_count (S : Finset ℕ) {P Z h k j δ : ℝ} (pP : 0<P) (pZ : 0<Z) (L : ℕ)
    (hh : 1≤|h|) (far : 2*|k|≤Z^2) (threshold : 4*δ*P < (L:ℝ))
    (in_box : ∀ q∈S, Z≤(q:ℝ)/P ∧ |h*((q:ℝ)/P)+k/((q:ℝ)/P)-j|≤δ) :
    S.card≤L := by
  by_cases yes : S.Nonempty
  · let a:=S.min' yes
    have ma : a∈S:=min'_mem S yes
    obtain ⟨za,ra⟩:=in_box a ma
    suffices S ⊆ Ico a (a+L) by simpa using card_le_card this
    intro b mb
    obtain ⟨zb,rb⟩:=in_box b mb
    have ab:=min'_le S b mb
    have scale : (a:ℝ)/P≤(b:ℝ)/P := by gcongr
    have sm : 2*|k|≤((a:ℝ)/P)*((b:ℝ)/P) := by
      apply far.trans
      rw [pow_two]; gcongr
    have width:=slope_gap (pZ.trans_le za) scale hh sm ra rb
    rw [←sub_div,div_le_iff₀ pP] at width
    have endp : (b:ℝ)<(a:ℝ)+(L:ℝ) := by linarith
    exact mem_Ico.mpr ⟨ab,by exact_mod_cast endp⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp yes]

end CodeWhale44.Dyadic396
end

section
/- Cofactor character sums for a finite interval. Jordan's inequality gives an
explicit bound in terms of the distance to the closest integer. -/
namespace CodeWhale44.Dyadic396
open Finset Real

noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*(2*π*Complex.I))

theorem unitPhase_norm (t : ℝ) : ‖unitPhase t‖ = 1 := by
  simp [unitPhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem unitPhase_shift (t : ℝ) (j : ℤ) : unitPhase (t-j) = unitPhase t := by
  unfold unitPhase
  push_cast
  rw [sub_mul,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem unitPhase_chord (t : ℝ) : 4*|t-round t| ≤ ‖unitPhase t-1‖ := by
  let u : ℝ := t-round t
  have ua : |u|≤1/2 := abs_sub_round t
  have bound : |π*u|≤π/2 := by rw [abs_mul,abs_of_pos pi_pos]; nlinarith [mul_le_mul_of_nonneg_left ua pi_pos.le]
  have jordan:=Real.mul_abs_le_abs_sin bound
  rw [abs_mul,abs_of_pos pi_pos] at jordan
  have simpl : 2/π*(π*|u|)=2*|u| := by field_simp
  rw [simpl] at jordan
  have arg : (u:ℂ)*(2*π*Complex.I)=Complex.I*((2*π*u:ℝ):ℂ) := by push_cast; ring
  rw [←unitPhase_shift t (round t)]
  change 4*|u|≤‖unitPhase u-1‖
  rw [unitPhase,arg,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  rw [show (2*π*u)/2=π*u by ring]
  norm_num
  linarith

theorem cofactor_sum_bound {t δ : ℝ} (hδ : 0<δ) (apart : δ≤|t-round t|) {a b : ℕ} (ab : a≤b) :
    ‖∑r∈Ico a b,(unitPhase t)^r‖≤1/(2*δ) := by
  have chord:=unitPhase_chord t
  have nz : unitPhase t≠1 := by intro eq; rw [eq,sub_self,norm_zero] at chord; linarith
  have den : 0<‖unitPhase t-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr nz)
  rw [geom_sum_Ico nz ab,norm_div,div_le_div_iff₀ den (by positivity)]
  have num:=norm_sub_le ((unitPhase t)^b) ((unitPhase t)^a)
  simp only [norm_pow,unitPhase_norm,one_pow] at num
  calc _ ≤ (1+1)*(2*δ) := by gcongr
       _ ≤ _ := by linarith

end CodeWhale44.Dyadic396
end

section
/- All near-integer levels in a dyadic cofactor-frequency row.
The estimate holds on arbitrary subsets of the integers, so primality of the numerator
is unnecessary for bounding the exceptional pairs. -/
namespace CodeWhale44.Dyadic396
open Finset

theorem dyadic_resonance_row (S : Finset ℕ) {P Q Z h k H δ : ℝ}
    (pP : 0<P) (pq : P≤Q) (z : 1≤Z) (far : 2*|k|≤Z^2)
    (lh : 1≤|h|) (uh : |h|≤H) (uk : |k|≤H) (d : 0≤δ)
    (bounds : ∀q∈S, Z≤(q:ℝ)/P ∧ (q:ℝ)≤2*Q)
    (bad : ∀q∈S, let t:=h*((q:ℝ)/P)+k/((q:ℝ)/P); |t-round t|≤δ) :
    (S.card:ℝ) ≤ (6*H+5)*(4*δ*Q+Q/P) := by
  classical
  let U:=Q/P
  have u : 1≤U := (one_le_div pP).2 pq
  have posH : 0≤H := (abs_nonneg _).trans uh
  let w:=2*H*U+H+1
  have posw : 0≤w := by dsimp [w]; positivity
  let M:=⌈w⌉₊
  let L:=⌊4*δ*P⌋₊+1
  let J:=Icc (-(M:ℤ)) (M:ℤ)
  let t (q : ℕ) := h*((q:ℝ)/P)+k/((q:ℝ)/P)
  have maps : (S:Set ℕ).MapsTo (fun q=>round (t q)) J := by
    intro q hq
    obtain ⟨lo,hi⟩:=bounds q hq
    have ge1:=z.trans lo
    have ps : 0<(q:ℝ)/P := lt_of_lt_of_le zero_lt_one ge1
    have upper : (q:ℝ)/P≤2*U := by dsimp [U]; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hi pP.le
    have kk : |k|/((q:ℝ)/P)≤H := by
      apply (div_le_iff₀ ps).2
      exact uk.trans (le_mul_of_one_le_right posH ge1)
    have tt : |t q|≤2*H*U+H := by
      calc _ ≤ |h*((q:ℝ)/P)|+|k/((q:ℝ)/P)| := abs_add_le _ _
           _ ≤ H*(2*U)+H := by
             rw [abs_mul,abs_div k,abs_of_pos ps]
             exact add_le_add (mul_le_mul uh upper ps.le posH) kk
           _ = _ := by ring
    have near := abs_sub_round (t q)
    have rr : |((round (t q):ℤ):ℝ)|≤w := by
      have lower:=(abs_le.mp tt).1
      have higher:=(abs_le.mp tt).2
      obtain ⟨left,right⟩:=abs_le.mp near
      apply abs_le.mpr; dsimp [w]; constructor <;> linarith
    have cut: |((round (t q):ℤ):ℝ)|≤(M:ℝ) := rr.trans (Nat.le_ceil w)
    obtain ⟨lower,higher⟩:=abs_le.mp cut
    exact mem_Icc.mpr ⟨by exact_mod_cast lower,by exact_mod_cast higher⟩
  have each (j : ℤ) : (S.filter fun q=>round (t q)=j).card≤L := by
    apply slope_count (j:=(j:ℝ)) _ pP (by linarith : 0<Z) L lh far
    · simpa [L] using Nat.lt_floor_add_one (4*δ*P)
    · intro q mq
      obtain ⟨m,lvl⟩:=mem_filter.mp mq
      exact ⟨(bounds q m).1,by simpa only [←lvl,t] using bad q m⟩
  have nbound : S.card≤(2*M+1)*L := by
    calc _ = _ := card_eq_sum_card_fiberwise maps
         _ ≤ ∑_j∈J,L := sum_le_sum fun j _=>each j
         _ = _ := by simp [J,Int.card_Icc]; omega
  have rb : (S.card:ℝ)≤(2*(M:ℝ)+1)*(L:ℝ) := by exact_mod_cast nbound
  have maxM : (M:ℝ)≤w+1 := (Nat.ceil_lt_add_one posw).le
  have maxL : (L:ℝ)≤4*δ*P+1 := by
    dsimp [L]; push_cast; gcongr; exact Nat.floor_le (by positivity)
  have width : 2*(M:ℝ)+1≤(6*H+5)*U := by
    dsimp [w] at maxM
    nlinarith only [maxM,u,mul_nonneg posH (sub_nonneg.mpr u)]
  have prod : U*(4*δ*P+1)=4*δ*Q+Q/P := by dsimp [U]; field_simp
  calc _ ≤ _ := rb
       _ ≤ ((6*H+5)*U)*(4*δ*P+1) := by gcongr
       _ = _ := by rw [mul_assoc,prod]

end CodeWhale44.Dyadic396
end

section
/- Character sums over a fixed box of two prime divisors, averaging over the free cofactor. -/
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

noncomputable def pairPhase (h k : ℝ) (p q : ℕ) : ℝ :=
  h*((q:ℝ)/p)+k/((q:ℝ)/p)

noncomputable def cofactorChar (h k : ℝ) (X p q : ℕ) : ℂ :=
  ∑r∈Ico (X/(p*q)+1) (2*X/(p*q)+1),(unitPhase (pairPhase h k p q))^r

noncomputable def packet (h k : ℝ) (X : ℕ) (P Q : Finset ℕ) : ℂ :=
  ∑p∈P, ∑q∈Q, cofactorChar h k X p q

theorem cofactor_char_trivial (h k : ℝ) (X p q : ℕ) (pp : 0<p) (pq : 0<q) :
    ‖cofactorChar h k X p q‖≤2*(X:ℝ)/((p:ℝ)*q) := by
  unfold cofactorChar
  calc _ ≤ ∑r∈Ico (X/(p*q)+1) (2*X/(p*q)+1),‖(unitPhase (pairPhase h k p q))^r‖ := norm_sum_le _ _
       _ ≤ ((2*X/(p*q):ℕ):ℝ) := by
         simp only [norm_pow,unitPhase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
         have aux (u v : ℕ) : u+1-(v+1)≤u := by omega
         exact_mod_cast aux (2*X/(p*q)) (X/(p*q))
       _ ≤ _ := by
         apply (le_div_iff₀ (by positivity)).2
         exact_mod_cast Nat.div_mul_le_self (2*X) (p*q)

theorem cofactor_char_apart {h k δ : ℝ} {X p q : ℕ} (d : 0<δ)
    (apart : δ≤|pairPhase h k p q-round (pairPhase h k p q)|) :
    ‖cofactorChar h k X p q‖≤1/(2*δ) :=
  cofactor_sum_bound d apart (Nat.add_le_add_right (Nat.div_le_div_right (show X≤2*X by omega)) 1)

theorem packet_finite_bound (X : ℕ) (P Q : Finset ℕ) {A B F Z h k H δ : ℝ}
    (pa : 0<A) (pb : 0<B) (pz : 1≤Z) (far : 2*|k|≤Z^2)
    (lh : 1≤|h|) (uh : |h|≤H) (uk : |k|≤H) (d : 0<δ)
    (pRange : ∀p∈P,A≤(p:ℝ) ∧ (p:ℝ)≤F)
    (qRange : ∀q∈Q,B≤(q:ℝ) ∧ (q:ℝ)≤2*F)
    (separate : ∀p∈P,∀q∈Q,Z≤(q:ℝ)/p) :
    ‖packet h k X P Q‖ ≤ (P.card:ℝ)*((Q.card:ℝ)/(2*δ) +
        (6*H+5)*(4*δ*F+F/A)*(2*(X:ℝ)/(A*B))) := by
  classical
  have Hpos : 0≤H := (abs_nonneg _).trans uh
  have weight := div_nonneg (show 0≤2*(X:ℝ) by positivity) (mul_pos pa pb).le
  unfold packet
  calc _ ≤ ∑p∈P, ‖∑q∈Q, cofactorChar h k X p q‖ := norm_sum_le _ _
       _ ≤ ∑_p∈P, ((Q.card:ℝ)/(2*δ)+(6*H+5)*(4*δ*F+F/A)*(2*(X:ℝ)/(A*B))) := by
         apply sum_le_sum
         intro p pm
         obtain ⟨lower,upper⟩:=pRange p pm
         have pp:=pa.trans_le lower
         have ppN : 0<p := by exact_mod_cast pp
         let S:=Q.filter fun q => |pairPhase h k p q-round (pairPhase h k p q)|≤δ
         have sQ:S⊆Q:=filter_subset _ _
         have Sbound := dyadic_resonance_row S pp upper pz far lh uh uk d.le
           (fun q mq=>⟨separate p pm q (sQ mq),(qRange q (sQ mq)).2⟩)
           (fun q mq=>(mem_filter.mp mq).2)
         have Fpos:=pp.trans_le upper
         have sBound : (S.card:ℝ)≤(6*H+5)*(4*δ*F+F/A) := by
           apply Sbound.trans
           gcongr
         have eachGood (q) (mq : q∈Q\S) : ‖cofactorChar h k X p q‖≤1/(2*δ) := by
           apply cofactor_char_apart d
           obtain ⟨inQ,out⟩:=mem_sdiff.mp mq
           exact (lt_of_not_ge (fun bad=>out (mem_filter.mpr ⟨inQ,bad⟩))).le
         have eachBad (q) (mq : q∈S) : ‖cofactorChar h k X p q‖≤2*(X:ℝ)/(A*B) := by
           have qLow:=(qRange q (sQ mq)).1
           apply (cofactor_char_trivial h k X p q ppN (by exact_mod_cast pb.trans_le qLow)).trans
           gcongr
         have good := sum_le_sum eachGood
         have bad := sum_le_sum eachBad
         simp only [sum_const,nsmul_eq_mul] at good bad
         have size : ((Q\S).card:ℝ)≤Q.card := by exact_mod_cast card_le_card (show Q\S⊆Q from sdiff_subset)
         calc _ ≤ ∑q∈Q, ‖cofactorChar h k X p q‖ := norm_sum_le _ _
              _ = (∑q∈Q\S, ‖cofactorChar h k X p q‖)+(∑q∈S, ‖cofactorChar h k X p q‖) := (sum_sdiff sQ).symm
              _ ≤ _ := add_le_add (good.trans (by rw [mul_one_div]; gcongr)) (bad.trans (mul_le_mul_of_nonneg_right sBound weight))
       _ = _ := by simp only [sum_const,nsmul_eq_mul]

end CodeWhale44.Dyadic396
end

section
/- Fixed exponent rectangles with q separated from p and pq separated from X.
All exponents can be chosen on one fixed fine mesh before the limit X → ∞. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Real Topology

theorem packet_band_bounds {a b : ℝ} {X p : ℕ} (m : p∈powerBand a b X) :
    (X:ℝ)^a<(p:ℝ) ∧ (p:ℝ)≤(X:ℝ)^b :=
  ⟨Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp m).1).1,
   (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).1 (mem_Ioc.mp (mem_filter.mp m).1).2⟩

theorem packet_band_size (a b : ℝ) (X : ℕ) : ((powerBand a b X).card:ℝ)≤(X:ℝ)^b := by
  have cap := card_le_card (filter_subset Nat.Prime (Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊))
  rw [Nat.card_Ioc] at cap
  have := cap.trans (Nat.sub_le _ _)
  exact (show ((powerBand a b X).card:ℝ)≤(⌊(X:ℝ)^b⌋₊:ℝ) by exact_mod_cast this).trans
    (Nat.floor_le (Real.rpow_nonneg (by positivity) _))

theorem packet_separation {a b c d Z : ℝ} (bc : b<c) :
    ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X, Z≤(q:ℝ)/p := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr bc)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop Z),eventually_gt_atTop (0:ℕ)] with X hz hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  intro p mp q mq
  have pp:=packet_band_bounds mp
  have qq:=packet_band_bounds mq
  apply (show Z≤(X:ℝ)^(c-b) from hz).trans
  rw [Real.rpow_sub xp]
  gcongr
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos xp _) pp.1.le
  · exact qq.1.le
  · exact pp.2

private theorem neg_power_limit {e : ℝ} (he : e<0) :
    Tendsto (fun X:ℕ=>(X:ℝ)^e) atTop (nhds 0) := by
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem exponent_model {x : ℝ} (xp : 0<x) (a b c d t H : ℝ) :
    x^b*(x^d/(2*x^(-t))+(6*H+5)*(4*x^(-t)*x^d+x^d/x^a)*(2*x/(x^a*x^c)))/x =
    1/2*x^(b+d+t-1)+8*(6*H+5)*x^((b-a)+(d-c)-t)+2*(6*H+5)*x^((b-a)+(d-c)-a) := by
  simp only [Real.rpow_add xp,Real.rpow_sub xp,Real.rpow_neg xp.le,Real.rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos xp _)]
  ring

/-- Every joint character whose first frequency is nonzero averages to zero on a
sufficiently fine exponent rectangle in the interior of the product region. -/
theorem packet_limit_first_frequency {a b c d t h k : ℝ}
    (bc : b<c) (cd : c≤d) (lh : 1≤|h|)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a) :
    Tendsto (fun X:ℕ=> ‖packet h k X (powerBand a b X) (powerBand c d X)‖ / X) atTop (nhds 0) := by
  let H:=max |h| |k|
  let Z:=2*H+2
  have Hpos : 0≤H := (abs_nonneg _).trans (le_max_left _ _)
  have hk : |k|≤H := le_max_right _ _
  have z : 1≤Z := by dsimp [Z]; linarith
  have far : 2*|k|≤Z^2 := by dsimp [Z]; nlinarith [sq_nonneg H]
  have er := ((neg_power_limit (e:=b+d+t-1) (by linarith)).const_mul (1/2)).add
    ((neg_power_limit (e:=(b-a)+(d-c)-t) (by linarith)).const_mul (8*(6*H+5))) |>.add
    ((neg_power_limit (e:=(b-a)+(d-c)-a) (by linarith)).const_mul (2*(6*H+5)))
  simp only [mul_zero,add_zero] at er
  apply squeeze_zero' (Eventually.of_forall fun X=>div_nonneg (norm_nonneg _) (by positivity)) _ er
  filter_upwards [packet_separation (a:=a) (d:=d) (Z:=Z) bc,eventually_ge_atTop (1:ℕ)] with X sep hx
  have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
  have xp : 0<(X:ℝ) := by linarith
  have p (e:ℝ) := Real.rpow_pos_of_pos xp e
  have bd := bc.le.trans cd
  have f:=packet_finite_bound X _ _ (p a) (p c) z far lh (le_max_left _ _) hk (p (-t))
    (fun p' mp=>⟨(packet_band_bounds mp).1.le,(packet_band_bounds mp).2.trans (Real.rpow_le_rpow_of_exponent_le x1 bd)⟩)
    (fun q mq=>⟨(packet_band_bounds mq).1.le,(packet_band_bounds mq).2.trans (show (X:ℝ)^d≤2*(X:ℝ)^d by linarith [p d])⟩) sep
  rw [←exponent_model xp]
  apply div_le_div_of_nonneg_right _ xp.le
  apply f.trans
  gcongr
  · exact packet_band_size a b X
  · exact packet_band_size c d X

/-- The remaining character when only the large-prime coordinate appears. Its
rate is controlled by q²/X; this coordinate is used only below the square root. -/
theorem packet_limit_second_frequency {a b c d k : ℝ}
    (bc : b<c) (lk : 1≤|k|) (small : b+2*d-a<1) :
    Tendsto (fun X:ℕ=> ‖packet 0 k X (powerBand a b X) (powerBand c d X)‖ / X) atTop (nhds 0) := by
  have lim:=neg_power_limit (e:=b+2*d-a-1) (by linarith)
  apply squeeze_zero' (Eventually.of_forall fun _=>div_nonneg (norm_nonneg _) (by positivity)) _ lim
  filter_upwards [packet_separation (a:=a) (d:=d) (Z:=2*|k|+1) bc,eventually_gt_atTop (0:ℕ)] with X sep hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have pw (e : ℝ):=Real.rpow_pos_of_pos xp e
  have localBound (p) (pm : p∈powerBand a b X) (q) (qm : q∈powerBand c d X) :
      ‖cofactorChar 0 k X p q‖≤(X:ℝ)^d/(X:ℝ)^a := by
    have pp:=packet_band_bounds pm
    have qq:=packet_band_bounds qm
    have ppos:=(pw a).trans pp.1
    have qpos:=(pw c).trans qq.1
    let z:=(q:ℝ)/p
    have zp : 0<z:=div_pos qpos ppos
    have far:=sep p pm q qm
    change 2*|k|+1≤z at far
    have eq : pairPhase 0 k p q=k/z := by simp [pairPhase,z]
    have sm : |k/z|<1/2 := by rw [abs_div,abs_of_pos zp,div_lt_iff₀ zp]; linarith
    have rnd : round (k/z)=0 := round_eq_zero_iff.2 ⟨(abs_lt.mp sm).1.le,(abs_lt.mp sm).2⟩
    have ap : (1/z)≤|pairPhase 0 k p q-round (pairPhase 0 k p q)| := by
      rw [eq,rnd,Int.cast_zero,sub_zero,abs_div,abs_of_pos zp]
      exact div_le_div_of_nonneg_right lk zp.le
    have v:=cofactor_char_apart (X:=X) (one_div_pos.mpr zp) ap
    apply v.trans
    calc 1/(2*(1/z))=z/2 := by field_simp
         _ ≤ z := by linarith
         _ ≤ _ := by dsimp [z]; exact div_le_div₀ (pw d).le qq.2 (pw a) pp.1.le
  have count : ‖packet 0 k X (powerBand a b X) (powerBand c d X)‖ ≤
      ((X:ℝ)^b)*((X:ℝ)^d)*((X:ℝ)^d/(X:ℝ)^a) := by
    calc _ ≤ ∑p∈powerBand a b X, ‖∑q∈powerBand c d X,cofactorChar 0 k X p q‖ := norm_sum_le _ _
         _ ≤ ∑_p∈powerBand a b X, ∑_q∈powerBand c d X,(X:ℝ)^d/(X:ℝ)^a := by
           exact sum_le_sum fun p mp=>(norm_sum_le _ _).trans (sum_le_sum fun q mq=>localBound p mp q mq)
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           rw [←mul_assoc]
           gcongr <;> apply packet_band_size
  apply (div_le_div_of_nonneg_right count xp.le).trans_eq
  rw [show b+2*d-a-1=b+(d+d)-a-1 by ring]
  simp only [Real.rpow_sub xp,Real.rpow_add xp,Real.rpow_one]
  ring

end CodeWhale44.Dyadic396
end

section
/- A joint Fourier test for finite-sample probability laws on the unit torus. -/
namespace CodeWhale44.Dyadic396
open Filter Topology MeasureTheory Set

variable {D : Type*} [Fintype D]

private noncomputable def torusIntegral (μ : ProbabilityMeasure (UnitAddTorus D))
    (f : C(UnitAddTorus D, ℂ)) := ∫ t, f t ∂(μ:Measure _)

private theorem f_integrable (μ : ProbabilityMeasure (UnitAddTorus D)) (f : C(UnitAddTorus D, ℂ)) :
    Integrable f (μ:Measure _) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem torus_lipschitz (μ : ProbabilityMeasure (UnitAddTorus D)) :
    LipschitzWith 1 (torusIntegral μ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,torusIntegral,←integral_sub (f_integrable μ f) (f_integrable μ g)]
  simpa [Measure.real] using (norm_integral_le_of_norm_le_const
    (μ:=(μ:Measure _)) (C:=‖f-g‖) (f:=fun x=>f x-g x)
    (Eventually.of_forall fun x=>(f-g).norm_coe_le_norm x))

/-- Character convergence on all integer frequencies implies weak convergence of the
joint law. This includes empirical laws with repeated sample points. -/
theorem torus_weyl {I : Type*} {l : Filter I} (μ : I → ProbabilityMeasure (UnitAddTorus D))
    (ν : ProbabilityMeasure (UnitAddTorus D))
    (moments : ∀ h : D → ℤ, Tendsto (fun i => ∫x, UnitAddTorus.mFourier h x ∂(μ i:Measure _))
      l (nhds (∫x, UnitAddTorus.mFourier h x ∂(ν:Measure _)))) : Tendsto μ l (nhds ν) := by
  let W:=Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=D)))
  have spanLim : ∀ f∈W, Tendsto (fun i=>torusIntegral (μ i) f) l (nhds (torusIntegral ν f)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨h,rfl⟩:=hg; exact moments h
    | zero => simpa [torusIntegral] using (tendsto_const_nhds (f:=l) (x:=(0:ℂ)))
    | add g h _ _ ig ih =>
      simpa only [torusIntegral,ContinuousMap.add_apply,integral_add (f_integrable _ _) (f_integrable _ _)] using ig.add ih
    | smul c g _ ih =>
      simpa only [torusIntegral,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul] using ih.const_mul c
  have eqc := (LipschitzWith.uniformEquicontinuous (fun i=>torusIntegral (μ i)) 1 (fun _=>torus_lipschitz _)).equicontinuous
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have full : f.toContinuousMap ∈ closure (W:Set C(UnitAddTorus D,ℂ)) := by
    rw [←Submodule.topologicalClosure_coe]
    change f.toContinuousMap ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=D)))).topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  exact (eqc f.toContinuousMap).tendsto_of_mem_closure
    ((torus_lipschitz ν).continuous.continuousAt.mono_left nhdsWithin_le_nhds) spanLim full

end CodeWhale44.Dyadic396
end

section
/- Half-open carry arcs on the unit torus. The convention includes residue zero.
The probability and null boundary statements hold in every finite dimension. -/
namespace CodeWhale44.Dyadic396
open Set MeasureTheory Filter Topology

noncomputable def halfArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Ico 0 (1/2)

private def innerArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Ioo 0 (1/2)
private def outerArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Icc 0 (1/2)

private theorem inner_open : IsOpen innerArc := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
private theorem outer_closed : IsClosed outerArc := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
private theorem inner_half : innerArc⊆halfArc := image_mono Ioo_subset_Ico_self
private theorem half_outer : halfArc⊆outerArc := image_mono Ico_subset_Icc_self

theorem halfArc_measurable : MeasurableSet halfArc := by
  unfold halfArc
  rw [←Ioo_union_left (by norm_num : (0:ℝ)<1/2),image_union,image_singleton]
  exact inner_open.measurableSet.union (measurableSet_singleton _)

private theorem half_chart {x : ℝ} (hx : x∈Ioc (-1/4:ℝ) (-1/4+1)) :
    ((x:UnitAddCircle)∈halfArc) ↔ x∈Ico 0 (1/2) := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have hy' : y∈Ioc (-1/4:ℝ) (-1/4+1) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy' hx).1 eq ▸ hy
  · intro incl; exact ⟨x,incl,rfl⟩

theorem halfArc_volume : volume halfArc=ENNReal.ofReal (1/2) := by
  rw [AddCircle.add_projection_respects_measure 1 (-1/4) halfArc_measurable]
  have setEq : QuotientAddGroup.mk ⁻¹' halfArc ∩ Ioc (-1/4:ℝ) (-1/4+1) = Ico 0 (1/2) := by
    ext x
    constructor
    · rintro ⟨incl,chart⟩
      exact (half_chart chart).1 incl
    · intro incl
      have chart : x∈Ioc (-1/4:ℝ) (-1/4+1) := ⟨by linarith [incl.1],by linarith [incl.2]⟩
      exact ⟨(half_chart chart).2 incl,chart⟩
  rw [setEq,Real.volume_Ico,sub_zero]

theorem quotient_mem_half {n p : ℕ} (pp : 0<p) :
    (((n:ℝ)/p:ℝ):UnitAddCircle)∈halfArc ↔ 2*(n%p)<p := by
  have pp' : 0<(p:ℝ):=by exact_mod_cast pp
  let r:ℝ:=((n%p:ℕ):ℝ)/p
  have rem := Nat.mod_lt n pp
  have rpos : 0≤r:=by dsimp [r]; positivity
  have rlt : r<1 := (div_lt_one pp').2 (by exact_mod_cast rem)
  have id : (n:ℝ)/p=(n/p:ℕ)+r := by
    dsimp [r]
    have h : (p:ℝ)*(n/p:ℕ)+(n%p:ℕ)=n := by exact_mod_cast Nat.div_add_mod n p
    field_simp
    linarith
  have zn : (((n/p:ℕ):ℝ):UnitAddCircle)=0 := (AddCircle.coe_eq_zero_iff 1).2
    ⟨Int.ofNat (n/p),by rw [zsmul_eq_mul,mul_one]; exact Int.cast_natCast (n/p)⟩
  have basic : ((r:UnitAddCircle)∈halfArc) ↔ r<(1/2) := by
    constructor
    · rintro ⟨y,hy,eq⟩
      have hy' : y∈Ico (0:ℝ) (0+1) := ⟨hy.1,by linarith [hy.2]⟩
      have hr' : r∈Ico (0:ℝ) (0+1) := ⟨rpos,by linarith⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hr').1 eq ▸ hy.2
    · intro lt; exact ⟨r,⟨rpos,lt⟩,rfl⟩
  rw [id,AddCircle.coe_add,zn,zero_add,basic]
  dsimp [r]
  rw [div_lt_iff₀ pp']
  constructor <;> intro h
  · exact_mod_cast (show 2*((n%p:ℕ):ℝ)<(p:ℝ) by linarith)
  · have hh : 2*((n%p:ℕ):ℝ)<(p:ℝ) := by exact_mod_cast h
    linarith

private theorem arc_difference (x : UnitAddCircle) (hout : x∈outerArc) (hin : x∉innerArc) :
    x=0 ∨ x=((1/2:ℝ):UnitAddCircle) := by
  obtain ⟨y,hy,rfl⟩:=hout
  have gap : ¬(0<y ∧ y<1/2) := fun inO=>hin ⟨y,inO,rfl⟩
  rcases eq_or_lt_of_le hy.1 with yz|lz
  · simp [←yz]
  · right; rw [le_antisymm hy.2 (le_of_not_gt fun lt=>gap ⟨lz,lt⟩)]

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

local instance : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun x=>by
  rw [←Metric.closedBall_zero (x:=x),AddCircle.volume_closedBall]
  norm_num⟩

noncomputable def torusHaar (D : Type*) [Fintype D] : ProbabilityMeasure (UnitAddTorus D) :=
  ⟨Measure.pi fun _ : D=> (volume : Measure UnitAddCircle),inferInstance⟩

def halfBox (D : Type*) : Set (UnitAddTorus D) := univ.pi fun _=>halfArc

theorem halfBox_measurable (D : Type*) [Fintype D] : MeasurableSet (halfBox D) :=
  MeasurableSet.univ_pi fun _=>halfArc_measurable

theorem halfBox_mass (D : Type*) [Fintype D] :
    (torusHaar D:Measure _) (halfBox D) = ENNReal.ofReal (1/2)^Fintype.card D := by
  simp [torusHaar,halfBox,Measure.pi_pi,halfArc_volume]

theorem halfBox_null (D : Type*) [Fintype D] :
    (torusHaar D:Measure _) (frontier (halfBox D))=0 := by
  classical
  let low:=univ.pi (fun _ : D=>innerArc)
  let up:=univ.pi (fun _ : D=>outerArc)
  have lo : IsOpen low:=isOpen_set_pi finite_univ fun _ _=>inner_open
  have hi : IsClosed up:=isClosed_set_pi fun _ _=>outer_closed
  have lsub : low⊆halfBox D := fun _ h i hi=>inner_half (h i hi)
  have usub : halfBox D⊆up := fun _ h i hi=>half_outer (h i hi)
  have bound : frontier (halfBox D)⊆⋃i:D, {x : UnitAddTorus D | x i=0} ∪ {x : UnitAddTorus D | x i=((1/2:ℝ):UnitAddCircle)} := by
    intro x hx
    obtain ⟨inCl,outI⟩:=hx
    have inUp : x∈up:=closure_minimal usub hi inCl
    have outLow : x∉low:=fun hl=>outI ((interior_maximal lsub lo) hl)
    change ¬(∀i∈(univ:Set D),x i∈innerArc) at outLow
    push Not at outLow
    obtain ⟨i,ui,hl⟩:=outLow
    exact mem_iUnion.2 ⟨i,arc_difference _ (inUp i ui) hl⟩
  apply measure_mono_null bound (measure_iUnion_null fun i=>?_)
  apply measure_union_null
  · exact Measure.pi_hyperplane (fun _ : D=>(volume:Measure UnitAddCircle)) i (0:UnitAddCircle)
  · exact Measure.pi_hyperplane (fun _ : D=>(volume:Measure UnitAddCircle)) i ((1/2:ℝ):UnitAddCircle)

theorem torusHaar_nonzero {D : Type*} [Fintype D] {h : D→ℤ} (nz : h≠0) :
    ∫x, UnitAddTorus.mFourier h x ∂(torusHaar D:Measure _)=0 := by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp nz
  change (∫x:(D→UnitAddCircle), ∏j, fourier (h j) (x j) ∂(Measure.pi fun _=>(volume:Measure UnitAddCircle)))=0
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_eq_zero_of_add_right_eq_neg (μ:=volume)
    (fourier_add_half_inv_index (show h i≠0 from hi) (by norm_num : (0:ℝ)<1)))

end CodeWhale44.Dyadic396
end

section
/- Weyl's criterion for finite pools indexed by arbitrary repeated samples, with
an external normalization X. The limiting marked fraction factors per active digit. -/
namespace CodeWhale44.Dyadic396
open Filter Topology MeasureTheory Finset
open scoped ENNReal

noncomputable def empiricalMass {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D) :
    Measure (UnitAddTorus D) :=
  if S.Nonempty then ((S.card:ℝ≥0∞)⁻¹) • ∑i∈S, Measure.dirac (v i) else Measure.dirac 0

noncomputable def empirical {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D) :
    ProbabilityMeasure (UnitAddTorus D) := ⟨empiricalMass S v,⟨by
    unfold empiricalMass
    split_ifs with h
    ·
      rw [Measure.smul_apply,Measure.finsetSum_apply]
      simp
      exact ENNReal.inv_mul_cancel (by exact_mod_cast h.card_ne_zero) (by simp)
    · simp⟩⟩

theorem empirical_integral {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D)
    (s : S.Nonempty) (f : C(UnitAddTorus D, ℂ)) :
    (∫ x, f x ∂(empirical S v:Measure _))=(∑i∈S,f (v i))/(S.card:ℂ) := by
  change (∫x, f x ∂(empiricalMass S v))=_
  rw [empiricalMass,if_pos s]
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _=>integrable_dirac (by simp))]
  simp [integral_dirac,div_eq_inv_mul,Complex.real_smul]

theorem empirical_count {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D)
    (s : S.Nonempty) (E : Set (UnitAddTorus D)) [DecidablePred (fun i=>v i∈E)] :
    (empirical S v:Measure _).real E = ((S.filter fun i=>v i∈E).card:ℝ)/(S.card:ℝ) := by
  change ((empiricalMass S v) E).toReal=_
  rw [empiricalMass,if_pos s]
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply,Set.indicator_apply,Pi.one_apply,smul_eq_mul]
  rw [←Finset.sum_boole]
  simp [div_eq_inv_mul]

noncomputable def markedFraction {A D : Type*} [Fintype D] (X : ℕ) (S : Finset A) (v : A→UnitAddTorus D) : ℝ := by
  classical
  exact ((S.filter fun i=>v i∈halfBox D).card:ℝ)/X

theorem marked_fraction_limit {A D : Type*} [Fintype D] (S : ℕ→Finset A) (v : A→UnitAddTorus D)
    {M : ℝ} (pos : 0<M) (mass : Tendsto (fun X:ℕ=>((S X).card:ℝ)/X) atTop (nhds M))
    (chars : ∀h:D→ℤ, h≠0 → Tendsto (fun X:ℕ=>(∑i∈S X,UnitAddTorus.mFourier h (v i))/(X:ℂ))
      atTop (nhds 0)) :
    Tendsto (fun X:ℕ=>markedFraction X (S X) v) atTop (nhds ((1/2:ℝ)^Fintype.card D*M)) := by
  classical
  have nonempty : ∀ᶠ X in atTop,(S X).Nonempty := by
    filter_upwards [mass.eventually (eventually_gt_nhds pos)] with X h
    apply card_pos.1
    by_contra! zero
    have zero' : (S X).card=0:=by omega
    simp [zero'] at h
  have cm : Tendsto (fun X:ℕ=>((S X).card:ℂ)/X) atTop (nhds (M:ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto M).comp mass
  have weak : Tendsto (fun X=>empirical (S X) v) atTop (nhds (torusHaar D)) := by
    apply torus_weyl
    intro h
    by_cases zero : h=0
    · subst h
      simp only [UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,integral_const,probReal_univ,one_smul]
      exact tendsto_const_nhds
    · rw [torusHaar_nonzero zero]
      have q:=(chars h zero).div cm (by exact_mod_cast pos.ne')
      rw [zero_div] at q
      apply q.congr'
      filter_upwards [nonempty,eventually_gt_atTop (0:ℕ)] with X yes xp
      rw [empirical_integral _ _ yes,Pi.div_apply,div_div_div_cancel_right₀ (show (X:ℂ)≠0 by exact_mod_cast xp.ne')]
  have raw:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak (halfBox_null D)
  have realMass:=(ENNReal.tendsto_toReal (measure_ne_top _ _)).comp raw
  rw [halfBox_mass] at realMass
  simp only [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at realMass
  apply (realMass.mul mass).congr'
  filter_upwards [nonempty] with X yes
  change (empirical (S X) v:Measure _).real (halfBox D) * (((S X).card:ℝ)/X)=_
  rw [empirical_count _ _ yes]
  unfold markedFraction
  field_simp [yes.card_ne_zero]

end CodeWhale44.Dyadic396
end

section
/- Integer prime/cofactor triples realizing the empirical character sums. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real
noncomputable section

abbrev Triple := Σ _p:ℕ, Σ _q:ℕ, ℕ

def boxTriples (X : ℕ) (P Q : Finset ℕ) : Finset Triple :=
  P.sigma (fun p=>Q.sigma fun q=>Ico (X/(p*q)+1) (2*X/(p*q)+1))

theorem triples_card (a b c d : ℝ) (X : ℕ) :
    ((boxTriples X (powerBand a b X) (powerBand c d X)).card:ℝ)=rawRectangle a b c d X := by
  simp only [boxTriples,rawRectangle,card_sigma,Nat.card_Ico,Nat.add_sub_add_right,Nat.cast_sum,countAll]

def cofactorCoord (r q p : ℕ) : UnitAddCircle := (((r*q:ℕ):ℝ)/p:ℝ)
def observe1 (t : Triple) : UnitAddTorus (Fin 1) := fun _=>cofactorCoord t.2.2 t.2.1 t.1
def observe2 (t : Triple) : UnitAddTorus (Fin 2) := ![cofactorCoord t.2.2 t.2.1 t.1,cofactorCoord t.2.2 t.1 t.2.1]

theorem one_character (h : Fin 1→ℤ) (p q r : ℕ) :
    UnitAddTorus.mFourier h (observe1 ⟨p,q,r⟩)=(unitPhase (pairPhase (h 0) 0 p q))^r := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_one,observe1,cofactorCoord,
    fourier_coe_apply,unitPhase,pairPhase,zero_div,add_zero,Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem two_character (h : Fin 2→ℤ) (p q r : ℕ) :
    UnitAddTorus.mFourier h (observe2 ⟨p,q,r⟩)=(unitPhase (pairPhase (h 0) (h 1) p q))^r := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,observe2,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,cofactorCoord,fourier_coe_apply,unitPhase,pairPhase,Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  push_cast
  simp [div_eq_mul_inv]
  ring

private theorem norm_to_complex {z : ℕ→ℂ} (h : Tendsto (fun X:ℕ=>‖z X‖/X) atTop (nhds 0)) :
    Tendsto (fun X:ℕ=>z X/(X:ℂ)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_div] using h

theorem single_pool_chars {a b c d t : ℝ} (bc : b<c) (cd : c≤d)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a)
    (h : Fin 1→ℤ) (nz : h≠0) :
    Tendsto (fun X:ℕ=>(∑i∈boxTriples X (powerBand a b X) (powerBand c d X),
      UnitAddTorus.mFourier h (observe1 i))/(X:ℂ)) atTop (nhds 0) := by
  have hn : h 0≠0 := fun hz=>nz (by ext i; fin_cases i; exact hz)
  have lh : (1:ℝ)≤|(h 0:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simpa only [boxTriples,sum_sigma,one_character,packet,cofactorChar] using
    norm_to_complex (packet_limit_first_frequency (k:=0) bc cd lh gap fine large)

theorem joint_pool_chars {a b c d t : ℝ} (bc : b<c) (cd : c≤d)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a) (slow : b+2*d-a<1)
    (h : Fin 2→ℤ) (nz : h≠0) :
    Tendsto (fun X:ℕ=>(∑i∈boxTriples X (powerBand a b X) (powerBand c d X),
      UnitAddTorus.mFourier h (observe2 i))/(X:ℂ)) atTop (nhds 0) := by
  simp only [boxTriples,sum_sigma,two_character]
  by_cases hz : h 0=0
  · have hn : h 1≠0 := fun hw=>nz (by ext i; fin_cases i <;> assumption)
    have lk : (1:ℝ)≤|(h 1:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    simpa only [hz,Int.cast_zero,packet,cofactorChar] using
      norm_to_complex (packet_limit_second_frequency bc lk slow)
  · have lh : (1:ℝ)≤|(h 0:ℝ)| := by exact_mod_cast Int.one_le_abs hz
    exact norm_to_complex (packet_limit_first_frequency bc cd lh gap fine large)

end
end CodeWhale44.Dyadic396
end

section
/- Exact marked-cell convergence for the ordered pair term in the registered one-site reduction. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real
open scoped Classical

private theorem scaled_threshold (e : ℝ) (j : ℕ) (pe : 1<e*(j:ℝ)) :
    ∀ᶠ X : ℕ in atTop, 4*(X:ℝ)<((X:ℝ)^e)^j := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr pe)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually (eventually_gt_atTop 4),eventually_gt_atTop (0:ℕ)] with X h xp
  have p : 0<(X:ℝ) := by exact_mod_cast xp
  change 4<(X:ℝ)^(e*(j:ℝ)-1) at h
  rwa [Real.rpow_sub p,Real.rpow_one,lt_div_iff₀ p,Real.rpow_mul p.le,Real.rpow_natCast] at h

private theorem hit_parameters {a b c d : ℝ} (a3 : 1/3<a) (bc : b<c) :
    ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X,
      p<q ∧ 34<p ∧ 4*X<p^3 ∧ 4*X<q^3 := by
  have grows:=(tendsto_rpow_atTop (by linarith : 0<a)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grows.eventually (eventually_gt_atTop 34),scaled_threshold a 3 (by norm_num; linarith),
    packet_separation (a:=a) (d:=d) (Z:=2) bc] with X p34 pc sep
  intro p mp q mq
  have hp:=(mem_filter.mp mp).2.pos
  have hr : (0:ℝ)<p := by exact_mod_cast hp
  have pp:=packet_band_bounds mp
  have pq:=sep p mp q mq
  rw [le_div_iff₀ hr] at pq
  have lt : p<q := by exact_mod_cast (show (p:ℝ)<q by linarith)
  have h34 : 34<(p:ℝ) := (show (34:ℝ)<(X:ℝ)^a from p34).trans pp.1
  have cb : 4*X<p^3 := by
    exact_mod_cast (pc.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) pp.1.le 3))
  exact ⟨lt,by exact_mod_cast h34,cb,cb.trans_le (Nat.pow_le_pow_left lt.le 3)⟩

private theorem high_automatic {p q r X : ℕ} (qpos : 0<q) (qs : 4*X<q^2) (rhi : r≤2*X/(p*q))
    (pp : 0<p) : 2*((r*p)%q)<q := by
  have m := (Nat.le_div_iff_mul_le (Nat.mul_pos pp qpos)).1 rhi
  have lt : 2*(r*p)*q<q*q := by nlinarith only [m,qs]
  have h := Nat.lt_of_mul_lt_mul_right lt
  have sm : r*p<q := by omega
  rwa [Nat.mod_eq_of_lt sm]

private theorem observed_single {p q r : ℕ} (hp : 0<p) :
    observe1 ⟨p,q,r⟩∈halfBox (Fin 1) ↔ 2*((r*q)%p)<p := by
  simp only [observe1,halfBox,Set.mem_univ_pi]
  exact ⟨fun all=>(quotient_mem_half hp).1 (all 0), fun h _=>(quotient_mem_half hp).2 h⟩

private theorem observed_joint {p q r : ℕ} (hp : 0<p) (hq : 0<q) :
    observe2 ⟨p,q,r⟩∈halfBox (Fin 2) ↔ 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q := by
  simp only [observe2,halfBox,Set.mem_univ_pi,Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,cofactorCoord,quotient_mem_half hp,quotient_mem_half hq]

private theorem observe_count {D : Type*} [Fintype D] (v : Triple→UnitAddTorus D)
    {a b c d : ℝ} {X : ℕ} (localHit : ∀p∈powerBand a b X,∀q∈powerBand c d X,
      pairHits p q X = ((Ico (X/(p*q)+1) (2*X/(p*q)+1)).filter
          fun r=> v ⟨p,q,r⟩∈halfBox D).card) :
    markedFraction X (boxTriples X (powerBand a b X) (powerBand c d X)) v =
    (∑p∈powerBand a b X,∑q∈powerBand c d X,(pairHits p q X:ℝ))/(X:ℝ) := by
  classical
  unfold markedFraction boxTriples
  congr 1
  rw [card_filter,sum_sigma]
  simp only [sum_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro p mp
  apply sum_congr rfl
  intro q mq
  rw [localHit p mp q mq,card_filter,Nat.cast_sum]

private theorem rangeEq (u v : ℕ) : Ioc u v=Ico (u+1) (v+1) := by
  ext r; simp

/-- A separated exponent rectangle entirely inside one of the two active-digit
regions has a limit for the actual ordered prime-pair obstruction count. -/
theorem pairHits_rectangle_converges {a b c d : ℝ} (ha : 1/3<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (st : ∃t:ℝ, (b-a)+(d-c)<t ∧ t<a ∧ t<1-(b+d)) (mode : 2*d+(b-a)<1 ∨ 1/2<c) :
    ∃ L : ℝ, Tendsto (fun X:ℕ=>(∑p∈powerBand a b X,∑q∈powerBand c d X,(pairHits p q X:ℝ))/(X:ℝ))
      atTop (nhds L) := by
  classical
  obtain ⟨t,fine,part,gap⟩:=st
  have ap : 0<a:=by linarith
  have cp : 0<c:=by linarith
  have massP : 0<log (b/a)*log (d/c) := mul_pos (log_pos ((one_lt_div ap).2 ab)) (log_pos ((one_lt_div cp).2 cd))
  let S (X : ℕ):=boxTriples X (powerBand a b X) (powerBand c d X)
  have mass : Tendsto (fun X:ℕ=>((S X).card:ℝ)/X) atTop (nhds (log (b/a)*log (d/c))) := by
    simpa [S,triples_card] using (rawRectangle_limit ap ab.le cp cd.le (by linarith))
  rcases mode with small | big
  · have f:=marked_fraction_limit S observe2 massP mass
      (joint_pool_chars bc cd.le (by linarith) fine (by linarith) (by linarith))
    refine ⟨_,f.congr' ?_⟩
    filter_upwards [hit_parameters (d:=d) ha bc] with X ready
    apply observe_count
    intro p mp q mq
    obtain ⟨lt,cut,pc,qc⟩:=ready p mp q mq
    have hp:=(mem_filter.mp mp).2
    have hq:=(mem_filter.mp mq).2
    rw [pairHits_cofactors hp hq lt cut pc qc,rangeEq]
    congr 1
    apply filter_congr
    intro r _
    exact (observed_joint hp.pos hq.pos).symm
  · have f:=marked_fraction_limit S observe1 massP mass
      (single_pool_chars bc cd.le (by linarith) fine (by linarith))
    refine ⟨_,f.congr' ?_⟩
    filter_upwards [hit_parameters (d:=d) ha bc,scaled_threshold c 2 (by norm_num; linarith)] with X ready sq
    apply observe_count
    intro p mp q mq
    obtain ⟨lt,cut,pc,qc⟩:=ready p mp q mq
    have hp:=(mem_filter.mp mp).2
    have hq:=(mem_filter.mp mq).2
    have qq:=packet_band_bounds mq
    have qs : 4*X<q^2 := by
      exact_mod_cast (sq.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) qq.1.le 2))
    rw [pairHits_cofactors hp hq lt cut pc qc,rangeEq]
    congr 1
    apply filter_congr
    intro r mr
    have hi:= (mem_Ico.mp mr).2
    rw [observed_single hp.pos,and_iff_left (high_automatic hq.pos qs (by omega) hp.pos)]

end CodeWhale44.Dyadic396
end

section
/- The Cauchy density of the one-site obstruction in the original registered statement. -/
namespace CodeWhale44.Dyadic396
open Filter Topology

theorem standard_pair_limit :
    ∃b:ℝ, Tendsto (fun X:ℕ=>(standardPairs X:ℝ)/X) atTop (nhds b) := by
  apply standard_limit_of_good_boxes
  intro a b c d good
  obtain ⟨ha,ab,bc,cd,st,mode⟩:=good
  exact pairHits_rectangle_converges ha ab bc cd st mode

theorem canonical_one_site :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  obtain ⟨b,pairs⟩:=standard_pair_limit
  exact of_moment_limits _ b registered_first_limit (registered_pairs_limit pairs)

end CodeWhale44.Dyadic396
end

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := CodeWhale44.Dyadic396.canonical_one_site
