import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/- Selected portions of PrimeNumberTheoremAnd, commit 3853b4ba456ebf0d441e46c68df49231b5ec0d8a.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Authors: Stefan Kebekus, Matteo Cipollina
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
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem upper_cutoff_check : check (278/100) 10 (4935/1000) 10 = true := by
  decide +kernel
end A263979RadialGrid
end

/- HeckeModeBudget -/
section
namespace A263979HeckeBudget
private theorem scale_bound {Y : ℝ} (hY : 8000000000 ≤ Y) :
    10000000000 ≤ Real.sqrt 2 * Y := by
  have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  calc
    10000000000 = (5 / 4 : ℝ) * 8000000000 := by norm_num
    _ ≤ Real.sqrt 2 * Y := mul_le_mul hroot hY (by norm_num) (Real.sqrt_nonneg _)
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
theorem low_zero_budget {Y : ℝ} (hY : 8000000000 ≤ Y) :
    77 * Real.exp (Real.log 2 / 4) * (Real.sqrt 2 * Y) ^ (-(1 / 2) : ℝ) <
      11 / 10000 := by
  have heq : Real.exp (Real.log 2 / 4) = (2 : ℝ) ^ ((4 : ℝ)⁻¹) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
  have he : Real.exp (Real.log 2 / 4) ≤ 6 / 5 := by
    rw [heq, Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num [Real.rpow_natCast]
  have hp := negative_half (scale_bound hY)
  calc
    _ ≤ 77 * (6 / 5 : ℝ) * (1 / 100000) := by
      gcongr
    _ < _ := by norm_num
end A263979HeckeBudget
end

/- GaussianCharacter -/
section
namespace A263979Hecke
open scoped ComplexConjugate
noncomputable section
def elementCharacter (j : ℕ) : GaussianInt →*₀ ℂ where
  toFun z := if z=0 then 0 else ((z:ℂ) / conj (z:ℂ))^(2*j)
  map_zero' := by simp
  map_one' := by simp [GaussianInt.toComplex_one]
  map_mul' x y := by
    by_cases hx : x=0
    · simp [hx]
    by_cases hy : y=0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy),if_neg hx,if_neg hy,map_mul,mul_div_mul_comm,mul_pow]
theorem elementCharacter_unit (j : ℕ) (u : GaussianIntˣ) : elementCharacter j u = 1 := by
  have small := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rw [GaussianInt.natAbs_norm_eq] at small
  have axis : (u:GaussianInt).re = 0 ∨ (u:GaussianInt).im = 0 := by
    by_contra! hn
    have h₁ := Int.natAbs_pos.mpr hn.1
    have h₂ := Int.natAbs_pos.mpr hn.2
    nlinarith [Nat.mul_self_le_mul_self h₁,Nat.mul_self_le_mul_self h₂]
  let z : ℂ := ((u:GaussianInt):ℂ)
  have hz : z ≠ 0 := by
    exact fun he => u.ne_zero (GaussianInt.toComplex_eq_zero.mp he)
  have hu : conj z = z ∨ conj z = -z := by
    rcases axis with h | h
    · right
      have : z.re = 0 := by rw [← GaussianInt.intCast_re]; simp [h]
      apply Complex.ext <;> simp [this]
    · left
      have : z.im = 0 := by rw [← GaussianInt.intCast_im]; simp [h]
      apply Complex.ext <;> simp [this]
  change (if (u:GaussianInt)=0 then 0 else (z/conj z)^(2*j))=1
  rw [if_neg u.ne_zero]
  rcases hu with h | h
  · simp [h,div_self hz]
  · rw [h, div_neg, div_self hz,pow_mul]
    norm_num
theorem elementCharacter_associated (j : ℕ) {z w : GaussianInt} (h : Associated z w) :
    elementCharacter j z = elementCharacter j w := by
  obtain ⟨u,rfl⟩ := h
  rw [map_mul,elementCharacter_unit,mul_one]
theorem norm_elementCharacter (j : ℕ) {z : GaussianInt} (hz : z ≠ 0) :
    ‖elementCharacter j z‖ = 1 := by
  change ‖if z=0 then 0 else ((z:ℂ)/conj (z:ℂ))^(2*j)‖=1
  simp [hz,norm_pow]
def idealCharacter (j : ℕ) : Ideal GaussianInt →*₀ ℂ where
  toFun I := elementCharacter j (Submodule.IsPrincipal.generator I)
  map_zero' := by
    change elementCharacter j (Submodule.IsPrincipal.generator (⊥ : Ideal GaussianInt))=0
    simp
  map_one' := by
    refine (elementCharacter_associated j (w:=1) ?_).trans (map_one _)
    rw [← Ideal.span_singleton_eq_span_singleton, Ideal.span_singleton_generator,
      Ideal.span_singleton_one]
    exact Ideal.one_eq_top
  map_mul' I J := by
    rw [← map_mul]
    apply elementCharacter_associated
    rw [← Ideal.span_singleton_eq_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    simp
end
end A263979Hecke
end

/- GaussianLatticeSeries -/
section
namespace A263979Hecke
noncomputable section
def latticeEquiv : (ℤ × ℤ) ≃ GaussianInt where
  toFun v := ⟨v.1,v.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl
def latticeRadius (z : GaussianInt) : ℕ := max z.re.natAbs z.im.natAbs
def latticeNorm (z : GaussianInt) : ℕ := z.norm.natAbs
@[simp] theorem latticeNorm_zero : latticeNorm 0 = 0 := rfl
theorem latticeNorm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < latticeNorm z :=
  Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr hz).ne'
theorem latticeRadius_sq_le (z : GaussianInt) : latticeRadius z ^ 2 ≤ latticeNorm z := by
  rw [latticeNorm,GaussianInt.natAbs_norm_eq,latticeRadius,pow_two]
  rcases max_choice z.re.natAbs z.im.natAbs with h | h <;> rw [h] <;> omega
theorem latticeRadius_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < latticeRadius z := by
  by_contra! h
  have : z.re = 0 ∧ z.im = 0 := by simpa [latticeRadius,max_le_iff] using h
  exact hz (Zsqrtd.ext this.1 this.2)
theorem latticeShell_card (m : ℕ) (hm : 0 < m) :
    ((Finset.box m : Finset (ℤ × ℤ)).map latticeEquiv.toEmbedding).card = 8*m := by
  rw [Finset.card_map,Int.card_box hm.ne']
theorem latticeShell_mem (m : ℕ) (z : GaussianInt) :
    z ∈ (Finset.box m : Finset (ℤ × ℤ)).map latticeEquiv.toEmbedding ↔ latticeRadius z = m := by
  change _ ↔ max z.re.natAbs z.im.natAbs = m
  rw [← Int.mem_box (x := (z.re,z.im))]
  exact Finset.mem_map_equiv
theorem summable_latticeRadius {σ : ℝ} (hσ : 1 < σ) :
    Summable fun z : GaussianInt => (latticeRadius z : ℝ) ^ (-(2*σ)) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2*σ) (by linarith)
  let e := latticeEquiv.symm.trans (finTwoArrowEquiv ℤ).symm
  apply (e.summable_iff.mpr h).congr
  intro z
  simp [e,latticeEquiv,latticeRadius,EisensteinSeries.norm_eq_max_natAbs,Function.comp_def]
def latticeTerm (j : ℕ) (z : GaussianInt) (s : ℂ) : ℂ :=
  elementCharacter j z * (latticeNorm z : ℂ)^(-s)
@[simp] theorem latticeTerm_zero (j : ℕ) (s : ℂ) : latticeTerm j 0 s = 0 := by
  simp [latticeTerm]
theorem norm_latticeTerm {z : GaussianInt} (hz : z ≠ 0) (j : ℕ) (s : ℂ) :
    ‖latticeTerm j z s‖ = (latticeNorm z : ℝ)^(-s.re) := by
  rw [latticeTerm,norm_mul,norm_elementCharacter j hz,one_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast latticeNorm_pos hz),Complex.neg_re]
theorem latticeTerm_majorant (j : ℕ) {σ : ℝ} (hσ : 1<σ) (z : GaussianInt)
    (s : ℂ) (hs : σ ≤ s.re) :
    ‖latticeTerm j z s‖ ≤ (latticeRadius z : ℝ)^(-(2*σ)) := by
  by_cases hz : z=0
  · subst z
    simp only [latticeTerm_zero,norm_zero]
    positivity
  have hnorm : (1:ℝ) ≤ latticeNorm z := by exact_mod_cast latticeNorm_pos hz
  have hradius : 0 < (latticeRadius z : ℝ) := by exact_mod_cast latticeRadius_pos hz
  rw [norm_latticeTerm hz]
  calc
    _ ≤ (latticeNorm z : ℝ)^(-σ) := Real.rpow_le_rpow_of_exponent_le hnorm (by linarith)
    _ ≤ ((latticeRadius z:ℝ)^2)^(-σ) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      exact_mod_cast latticeRadius_sq_le z
    _ = (latticeRadius z:ℝ)^(-(2*σ)) := by
      rw [← Real.rpow_natCast_mul hradius.le]
      congr 1
      push_cast
      ring
theorem summable_norm_latticeTerm (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun z : GaussianInt => ‖latticeTerm j z s‖ :=
  (summable_latticeRadius hs).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => latticeTerm_majorant j hs z s le_rfl)
theorem summable_latticeTerm (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun z : GaussianInt => latticeTerm j z s :=
  (summable_norm_latticeTerm j hs).of_norm
def latticeL (j : ℕ) (s : ℂ) : ℂ := (1/4:ℂ) * ∑' z : GaussianInt, latticeTerm j z s
end
end A263979Hecke
end

/- GaussianIdealSeries -/
section
namespace A263979Hecke
noncomputable section
private def rotations : Fin 4 → GaussianInt :=
  ![⟨1,0⟩,⟨0,1⟩,⟨-1,0⟩,⟨0,-1⟩]
private theorem rotation_unit (i : Fin 4) : IsUnit (rotations i) := by
  apply Zsqrtd.norm_eq_one_iff.mp
  fin_cases i <;> decide
private theorem rotation_injective : Function.Injective rotations := by
  intro i k h
  fin_cases i <;> fin_cases k <;> first | rfl | contradiction
private theorem rotation_surjective_unit (z : GaussianInt) (hu : IsUnit z) :
    ∃ i, rotations i = z := by
  have he := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) z).mpr hu
  change z.re * z.re - -1 * z.im * z.im = 1 at he
  have hr : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> by_contra! hn <;> nlinarith [sq_nonneg z.im]
  have hi : -1 ≤ z.im ∧ z.im ≤ 1 := by
    constructor <;> by_contra! hn <;> nlinarith [sq_nonneg z.re]
  have casesRe : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
  have casesIm : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
  rcases casesRe with h | h | h <;> rcases casesIm with t | t | t <;>
    norm_num [h,t] at he <;>
    first | exact ⟨0,Zsqrtd.ext h.symm t.symm⟩ | exact ⟨1,Zsqrtd.ext h.symm t.symm⟩ |
      exact ⟨2,Zsqrtd.ext h.symm t.symm⟩ | exact ⟨3,Zsqrtd.ext h.symm t.symm⟩
private theorem generator_ne {I : Ideal GaussianInt} (hI : I ≠ 0) :
    Submodule.IsPrincipal.generator I ≠ 0 := by
  intro he
  exact hI (by rw [← Ideal.span_singleton_generator I,he,Ideal.span_singleton_zero,Ideal.zero_eq_bot])
abbrev NonzeroGaussianIdeal := {I : Ideal GaussianInt // I ≠ 0}
abbrev NonzeroGaussian := {z : GaussianInt // z ≠ 0}
private def asLattice (v : NonzeroGaussianIdeal × Fin 4) : NonzeroGaussian :=
  ⟨Submodule.IsPrincipal.generator v.1.1 * rotations v.2,
    mul_ne_zero (generator_ne v.1.2) (rotation_unit v.2).ne_zero⟩
private theorem span_asLattice (v : NonzeroGaussianIdeal × Fin 4) :
    Ideal.span {(asLattice v).1} = v.1.1 := by
  rw [← Ideal.span_singleton_generator v.1.1]
  apply Ideal.span_singleton_eq_span_singleton.mpr
  exact associated_mul_unit_left _ _ (rotation_unit _)
private theorem asLattice_bijective : Function.Bijective asLattice := by
  constructor
  · rintro ⟨I,i⟩ ⟨J,k⟩ h
    have hf := congrArg (fun z : NonzeroGaussian => Ideal.span {z.1}) h
    change Ideal.span {(asLattice (I,i)).1} = Ideal.span {(asLattice (J,k)).1} at hf
    rw [span_asLattice,span_asLattice] at hf
    obtain rfl : I=J := Subtype.ext hf
    have hrot : rotations i = rotations k :=
      mul_left_cancel₀ (generator_ne I.2) (congrArg Subtype.val h)
    rw [rotation_injective hrot]
  · rintro ⟨z,hz⟩
    let I : NonzeroGaussianIdeal := ⟨Ideal.span {z},by
      rw [Ideal.zero_eq_bot]
      simpa only [ne_eq,Ideal.span_singleton_eq_bot] using hz⟩
    have h : Associated (Submodule.IsPrincipal.generator I.1) z :=
      Submodule.IsPrincipal.associated_generator_span_self z
    obtain ⟨u,hu⟩ := h
    obtain ⟨i,hi⟩ := rotation_surjective_unit u u.isUnit
    exact ⟨(I,i), Subtype.ext (by change _ * rotations i = z; rw [hi]; exact hu)⟩
def idealLatticeEquiv : (NonzeroGaussianIdeal × Fin 4) ≃ NonzeroGaussian :=
  Equiv.ofBijective asLattice asLattice_bijective
def idealTerm (j : ℕ) (I : NonzeroGaussianIdeal) (s : ℂ) : ℂ :=
  idealCharacter j I.1 * (latticeNorm (Submodule.IsPrincipal.generator I.1):ℂ)^(-s)
theorem idealLatticeEquiv_term (j : ℕ) (s : ℂ) (v : NonzeroGaussianIdeal × Fin 4) :
    latticeTerm j (idealLatticeEquiv v).1 s = idealTerm j v.1 s := by
  have hr := rotation_unit v.2
  obtain ⟨u,hu⟩ := hr
  change elementCharacter j (_ * rotations v.2) * _ =
    elementCharacter j (Submodule.IsPrincipal.generator v.1.1) * _
  rw [map_mul,←hu,elementCharacter_unit,mul_one]
  congr 2
  have hN : latticeNorm ((Submodule.IsPrincipal.generator v.1.1) * rotations v.2) =
      latticeNorm (Submodule.IsPrincipal.generator v.1.1) := by
    rw [latticeNorm,latticeNorm,Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_eq_one_iff.mpr (rotation_unit v.2),mul_one]
  simp only [idealLatticeEquiv, Equiv.ofBijective_apply, asLattice, hN]
theorem latticeL_eq_ideal_tsum (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    latticeL j s = ∑' I : NonzeroGaussianIdeal, idealTerm j I s := by
  have hsum := (summable_latticeTerm j hs).subtype (fun z => z ≠ 0)
  have hprod := (idealLatticeEquiv.summable_iff.mpr hsum).congr (idealLatticeEquiv_term j s)
  have hp : (∑' z : NonzeroGaussian, latticeTerm j z.1 s) =
      ∑' v : NonzeroGaussianIdeal × Fin 4, idealTerm j v.1 s := by
    rw [← idealLatticeEquiv.tsum_eq (fun z => latticeTerm j z.1 s)]
    exact tsum_congr (idealLatticeEquiv_term j s)
  have hsub : (∑' z : NonzeroGaussian, latticeTerm j z.1 s) =
      ∑' z : GaussianInt, latticeTerm j z s := by
    apply tsum_subtype_eq_of_support_subset (f := fun z => latticeTerm j z s) (s := {z | z ≠ 0})
    intro z hz h
    subst z
    exact hz (latticeTerm_zero j s)
  rw [latticeL,← hsub,hp,hprod.tsum_prod]
  simp [tsum_fintype,tsum_mul_left,nsmul_eq_mul]
private def gaussianCoordinates : GaussianInt ≃+ (Fin 2 → ℤ) where
  toEquiv := latticeEquiv.symm.trans (finTwoArrowEquiv ℤ).symm
  map_add' z w := by ext i; fin_cases i <;> rfl
private def gaussianBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  (Pi.basisFun ℤ (Fin 2)).map gaussianCoordinates.toIntLinearEquiv.symm
private theorem gaussianBasis_repr (z : GaussianInt) (i : Fin 2) :
    gaussianBasis.repr z i = ![z.re,z.im] i := by
  rw [gaussianBasis,Module.Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr]
  rfl
private theorem gaussianBasis_zero : gaussianBasis 0 = (⟨1,0⟩ : GaussianInt) := by
  rw [gaussianBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  exact Zsqrtd.ext (by decide) (by decide)
private theorem gaussianBasis_one : gaussianBasis 1 = (⟨0,1⟩ : GaussianInt) := by
  rw [gaussianBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  exact Zsqrtd.ext (by decide) (by decide)
private theorem gaussian_algebra_norm (z : GaussianInt) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det gaussianBasis,Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,gaussianBasis_repr,gaussianBasis_zero,gaussianBasis_one]
  simp [Zsqrtd.norm,Zsqrtd.re_mul,Zsqrtd.im_mul]
theorem norm_generator_eq_card_quot (I : Ideal GaussianInt) :
    latticeNorm (Submodule.IsPrincipal.generator I) = Nat.card (GaussianInt ⧸ I) := by
  let : Module.Free ℤ GaussianInt := Module.Free.of_basis gaussianBasis
  let : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gaussianBasis
  calc
    _ = Ideal.absNorm (Ideal.span {Submodule.IsPrincipal.generator I}) := by
      rw [Ideal.absNorm_span_singleton,gaussian_algebra_norm,latticeNorm]
    _ = _ := by rw [Ideal.span_singleton_generator,Ideal.absNorm_apply,Submodule.cardQuot_apply]
theorem latticeL_eq_intrinsic_ideal_series (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    latticeL j s = ∑' I : NonzeroGaussianIdeal,
      idealCharacter j I.1 * (Nat.card (GaussianInt ⧸ I.1) : ℂ)^(-s) := by
  rw [latticeL_eq_ideal_tsum j hs]
  apply tsum_congr
  intro I
  rw [idealTerm,norm_generator_eq_card_quot]
theorem summable_norm_idealTerm (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : NonzeroGaussianIdeal => ‖idealTerm j I s‖ := by
  have h := (summable_norm_latticeTerm j hs).subtype (fun z => z ≠ 0)
  have h' := (idealLatticeEquiv.summable_iff.mpr h).congr
    (fun v => congrArg norm (idealLatticeEquiv_term j s v))
  exact h'.comp_injective (i := fun I : NonzeroGaussianIdeal => (I, (0:Fin 4)))
    (fun _ _ he => congrArg Prod.fst he)
theorem summable_norm_intrinsic_ideal_series (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : NonzeroGaussianIdeal =>
      ‖idealCharacter j I.1 * (Nat.card (GaussianInt ⧸ I.1) : ℂ)^(-s)‖ := by
  simpa only [idealTerm,norm_generator_eq_card_quot] using summable_norm_idealTerm j hs
end
end A263979Hecke
end

/- GaussianThetaGenerator -/
section
namespace A263979Hecke
open Complex
open scoped Real
noncomputable section
def thetaLine (t b : ℂ) : ℂ := jacobiTheta₂ (-I*b) (I*t)
def thetaGenerator (t b : ℂ) : ℂ := thetaLine t b * thetaLine t (I*b)
def thetaGeneratorTerm (t b : ℂ) (v : ℤ×ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*t*((v.1:ℂ)^2+(v.2:ℂ)^2) +
    2*(Real.pi:ℂ)*b*((v.1:ℂ)+I*(v.2:ℂ)))
private def lineTerm (t b : ℂ) (n : ℤ) : ℂ := jacobiTheta₂_term n (-I*b) (I*t)
private theorem term_factors (t b : ℂ) (v : ℤ×ℤ) :
    thetaGeneratorTerm t b v = lineTerm t b v.1 * lineTerm t (I*b) v.2 := by
  unfold thetaGeneratorTerm lineTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring
private theorem im_I_mul (t : ℂ) : (I*t).im = t.re := by simp [Complex.mul_im]
private theorem line_abs (t b : ℂ) (ht : 0 < t.re) :
    Summable fun n => ‖lineTerm t b n‖ :=
  ((summable_jacobiTheta₂_term_iff _ _).mpr (by rwa [im_I_mul])).norm
theorem thetaGenerator_tsum (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = ∑' v : ℤ×ℤ, thetaGeneratorTerm t b v := by
  simpa only [thetaGenerator,thetaLine,jacobiTheta₂,lineTerm,term_factors] using
    tsum_mul_tsum_of_summable_norm (line_abs t b ht) (line_abs t (I*b) ht)
theorem thetaLine_inversion (t b : ℂ) :
    thetaLine t b = 1/t^(1/2:ℂ)*Complex.exp ((Real.pi:ℂ)*b^2/t) *
      thetaLine t⁻¹ (-I*b/t) := by
  rw [thetaLine,jacobiTheta₂_functional_equation]
  unfold thetaLine
  have hden : -I*(I*t) = t := by rw [←mul_assoc]; simp
  have hquad : -(Real.pi:ℂ)*I*(-I*b)^2/(I*t) = (Real.pi:ℂ)*b^2/t := by
    simp [div_eq_mul_inv,mul_pow,Complex.I_sq,Complex.inv_I]
    ring_nf
    simp
  have hlin : -I*b/(I*t) = -I*(-I*b/t) := by
    simp [div_eq_mul_inv,Complex.inv_I]
    ring
  have htime : -1/(I*t) = I*t⁻¹ := by simp [div_eq_mul_inv,Complex.inv_I,mul_comm]
  rw [hden,hquad,hlin,htime]
theorem thetaGenerator_inversion (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = t⁻¹ * thetaGenerator t⁻¹ (-I*b/t) := by
  have h₀ : t ≠ 0 := by rintro rfl; simp at ht
  have hs : (t^(1/2:ℂ))^2=t := by rw [← Complex.cpow_mul_nat]; norm_num
  have hnorm : (1/t^(1/2:ℂ))*(1/t^(1/2:ℂ))=t⁻¹ := by
    rw [←sq,div_pow,hs,one_pow,one_div]
  have he : Complex.exp ((Real.pi:ℂ)*b^2/t)*Complex.exp ((Real.pi:ℂ)*(I*b)^2/t)=1 := by
    rw [← Complex.exp_add,mul_pow,Complex.I_sq]
    convert Complex.exp_zero using 2
    ring
  have harg : -I * (I*b) / t = I * (-I*b/t) := by ring
  calc thetaGenerator t b = _ := congrArg₂ (· * ·) (thetaLine_inversion t b) (thetaLine_inversion t (I*b))
       _ = ((1/t^(1/2:ℂ))*(1/t^(1/2:ℂ))) *
            (Complex.exp ((Real.pi:ℂ)*b^2/t)*Complex.exp ((Real.pi:ℂ)*(I*b)^2/t)) *
            thetaGenerator t⁻¹ (-I*b/t) := by rw [harg]; unfold thetaGenerator; ring
       _ = _ := by rw [hnorm,he,mul_one]
theorem differentiable_thetaGenerator (t : ℂ) (ht : 0 < t.re) :
    Differentiable ℂ (thetaGenerator t) := by
  have hd : Differentiable ℂ (fun b => jacobiTheta₂ b (I*t)) :=
    fun b => differentiableAt_jacobiTheta₂_fst _ (by rwa [im_I_mul])
  have hl : Differentiable ℂ (thetaLine t) := hd.comp (differentiable_id.const_mul (-I))
  exact hl.mul (hl.comp (differentiable_id.const_mul I))
theorem thetaGenerator_derivative_inversion (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 =
      t⁻¹ * (-I/t)^k * iteratedDeriv k (thetaGenerator t⁻¹) 0 := by
  have h₀ : t ≠ 0 := by rintro rfl; simp at ht
  have hti : 0 < t⁻¹.re := by rw [Complex.inv_re]; exact div_pos ht (Complex.normSq_pos.mpr h₀)
  have e : thetaGenerator t = fun b => t⁻¹ * thetaGenerator t⁻¹ ((-I/t)*b) :=
    funext fun b => by simpa only [div_mul_eq_mul_div] using thetaGenerator_inversion t b ht
  rw [e,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (differentiable_thetaGenerator _ hti).contDiff]
  simp [mul_assoc]
private theorem theta_uniform_on_ball (t : ℂ) (ht : 0<t.re) :
    HasSumUniformlyOn (fun v b => thetaGeneratorTerm t b v) (thetaGenerator t)
      (Metric.ball 0 1) := by
  let u (n : ℤ) := Real.exp (-Real.pi * (t.re * (n:ℝ)^2 - 2*1*|(n:ℝ)|))
  have hu : Summable u := by
    simpa [u] using summable_pow_mul_jacobiTheta₂_term_bound 1 ht 0
  have hsum := hu.mul_of_nonneg hu (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hline (b : ℂ) (hb : ‖b‖ ≤ 1) (n : ℤ) : ‖lineTerm t b n‖ ≤ u n := by
    have hh : |(-I*b).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by simpa using hb)
    simpa only [lineTerm,u,Int.cast_abs] using norm_jacobiTheta₂_term_le ht hh
      (show t.re ≤ (I*t).im by rw [im_I_mul]) n
  apply HasSumUniformlyOn.congr_right (g := fun b => ∑' v, thetaGeneratorTerm t b v)
  · apply HasSumUniformlyOn.of_norm_le_summable hsum
    intro v b hb
    have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_ball] using (le_of_lt hb : dist b 0 ≤ 1)
    rw [term_factors,norm_mul]
    exact mul_le_mul (hline b hb' v.1) (hline (I*b) (by simpa using hb') v.2) (norm_nonneg _)
      (Real.exp_pos _).le
  · exact fun b _ => (thetaGenerator_tsum t b ht).symm
private theorem locally_sum_derivatives {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (h : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    HasSumLocallyUniformlyOn (fun i => iteratedDeriv k (f i)) (iteratedDeriv k g) U := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hd (i : ι) : Differentiable ℂ (iteratedDeriv k (f i)) :=
      ContDiff.differentiable_iteratedDeriv k ((hf i).contDiff (n := ⊤)) (by simp)
    have hs := (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp ih).deriv
      (Filter.Eventually.of_forall fun S => (Differentiable.fun_sum (fun i _ => hd i)).differentiableOn) hU
    apply hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
    simp only [iteratedDeriv_succ]
    convert! hs using 1
    funext S w
    exact (deriv_fun_sum (fun i _ => hd i w)).symm
private def frequency (v : ℤ×ℤ) : ℂ := 2*(Real.pi:ℂ)*((v.1:ℂ)+I*(v.2:ℂ))
private theorem theta_term_exp (t : ℂ) (v : ℤ×ℤ) :
    (fun b => thetaGeneratorTerm t b v) =
      fun b => thetaGeneratorTerm t 0 v * Complex.exp (frequency v*b) := by
  funext b
  unfold thetaGeneratorTerm frequency
  rw [← Complex.exp_add]
  congr 1
  ring
theorem thetaGenerator_coefficient (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((2*(Real.pi:ℂ))*((v.1:ℂ)+I*(v.2:ℂ)))^k *
      thetaGeneratorTerm t 0 v) (iteratedDeriv k (thetaGenerator t) 0) := by
  have hhol (v : ℤ×ℤ) : Differentiable ℂ (fun b => thetaGeneratorTerm t b v) := by
    rw [theta_term_exp]
    fun_prop
  have h := (locally_sum_derivatives Metric.isOpen_ball
    (theta_uniform_on_ball t ht).hasSumLocallyUniformlyOn hhol k).hasSum
    (x := (0:ℂ)) (Metric.mem_ball_self (by norm_num))
  convert! h using 1
  funext v
  rw [theta_term_exp,iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp [frequency,mul_comm]
def harmonicTheta (k : ℕ) (t : ℂ) : ℂ :=
  ∑' v : ℤ×ℤ, ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v
theorem derivative_eq_harmonicTheta (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 = (2*(Real.pi:ℂ))^k * harmonicTheta k t := by
  rw [←(thetaGenerator_coefficient t ht k).tsum_eq,harmonicTheta,←tsum_mul_left]
  exact tsum_congr fun v => by rw [mul_pow,mul_assoc]
theorem harmonicTheta_hasSum (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v)
      (harmonicTheta k t) := by
  have hp : ((2*(Real.pi:ℂ))^k) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h := (thetaGenerator_coefficient t ht k).mul_left ((2*(Real.pi:ℂ))^k)⁻¹
  have hprod (w : ℂ) : (2*(Real.pi:ℂ)*w)^k = (2*(Real.pi:ℂ))^k*w^k := mul_pow _ _ _
  simpa only [derivative_eq_harmonicTheta t ht,hprod,←mul_assoc,inv_mul_cancel₀ hp,one_mul]
    using h
theorem harmonicTheta_abs (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    Summable fun v : ℤ×ℤ => ‖((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v‖ :=
  (harmonicTheta_hasSum t ht k).summable.norm
theorem harmonicTheta_inversion (j : ℕ) (t : ℂ) (ht : 0<t.re) :
    harmonicTheta (4*j) t = (t⁻¹)^(4*j+1) * harmonicTheta (4*j) t⁻¹ := by
  have hz : t ≠ 0 := by rintro rfl; simp at ht
  have hti : 0<t⁻¹.re := by rw [Complex.inv_re]; exact div_pos ht (Complex.normSq_pos.mpr hz)
  have hp : ((2*(Real.pi:ℂ))^(4*j)) ≠ 0 := by exact pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  apply mul_left_cancel₀ hp
  have h := thetaGenerator_derivative_inversion t ht (4*j)
  rw [derivative_eq_harmonicTheta t ht,derivative_eq_harmonicTheta t⁻¹ hti] at h
  have hfour : (-I)^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,neg_sq,Complex.I_sq]; norm_num
  have hi : (-I)^(4*j) = 1 := by rw [pow_mul,hfour,one_pow]
  rw [h,div_eq_mul_inv,mul_pow,hi,one_mul,pow_succ]
  ring
end
end A263979Hecke
end

/- GaussianThetaMellin -/
section
namespace A263979Hecke
open Complex
open scoped Real ComplexConjugate
noncomputable section
theorem latticeNorm_real (z : GaussianInt) :
    (latticeNorm z : ℝ) = (z.re:ℝ)^2 + (z.im:ℝ)^2 := by
  rw [latticeNorm,GaussianInt.natCast_natAbs_norm,Zsqrtd.norm]
  push_cast
  ring
theorem latticeNorm_complex (z : GaussianInt) :
    (latticeNorm z : ℂ) = (z:ℂ)*conj (z:ℂ) := by
  rw [Complex.mul_conj,latticeNorm,GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_complex_norm]
theorem gaussian_coordinate (z : GaussianInt) :
    (z:ℂ) = (z.re:ℂ) + I * (z.im:ℂ) := by
  rw [GaussianInt.toComplex_def']
  ring
theorem harmonic_power_eq (j : ℕ) {z : GaussianInt} (hz : z ≠ 0) :
    (z:ℂ)^(4*j) = elementCharacter j z * (latticeNorm z:ℂ)^(2*j) := by
  have hn : conj (z:ℂ) ≠ 0 := by simpa using hz
  change _ = (if z=0 then 0 else ((z:ℂ)/conj (z:ℂ))^(2*j)) * _
  rw [if_neg hz,← mul_pow,latticeNorm_complex,show 4*j=2*(2*j) by omega,pow_mul]
  congr 1
  field_simp
theorem weighted_term_eq_latticeTerm (j : ℕ) (hj : 0<j) (z : GaussianInt) (s : ℂ) :
    (z:ℂ)^(4*j) / (latticeNorm z:ℂ)^(s+(2*j:ℕ)) = latticeTerm j z s := by
  by_cases hz : z=0
  · subst z
    simp [show 4*j ≠ 0 by omega]
  have hn : (latticeNorm z:ℂ) ≠ 0 := by exact_mod_cast (latticeNorm_pos hz).ne'
  rw [harmonic_power_eq j hz,latticeTerm,Complex.cpow_add _ _ hn,Complex.cpow_natCast,
    Complex.cpow_neg]
  field_simp
private theorem theta_hasSum_gaussian (j : ℕ) (t : ℝ) (ht : 0<t) :
    HasSum (fun z : GaussianInt => (z:ℂ)^(4*j) *
      (Real.exp (-Real.pi*(latticeNorm z:ℝ)*t):ℂ)) (harmonicTheta (4*j) (t:ℂ)) := by
  apply latticeEquiv.hasSum_iff.mp
  apply (harmonicTheta_hasSum (t:ℂ) ht (4*j)).congr_fun
  intro v
  simp only [Function.comp_apply]
  rw [gaussian_coordinate,latticeNorm_real]
  simp only [latticeEquiv,Equiv.coe_fn_mk,thetaGeneratorTerm,mul_zero,zero_mul,
    add_zero,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add,
    Complex.ofReal_pow,Complex.ofReal_intCast]
  congr 2
  ring
theorem mellin_harmonicTheta (j : ℕ) (hj : 0<j) {s : ℂ} (hs : 1<s.re) :
    mellin (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) (s+(2*j:ℕ)) =
      4 * (Real.pi:ℂ)^(-(s+(2*j:ℕ))) * Gamma (s+(2*j:ℕ)) * latticeL j s := by
  let : Countable GaussianInt := Countable.of_equiv _ latticeEquiv
  let w : ℂ := s+(2*j:ℕ)
  have hw : 0 < w.re := by dsimp [w]; push_cast; linarith [show 0≤(j:ℝ) by positivity]
  have hq (z : GaussianInt) : (z:ℂ)^(4*j)=0 ∨ 0<(latticeNorm z:ℝ) := by
    by_cases hz : z=0
    · left; subst z; simp [show 4*j ≠ 0 by omega]
    · right; exact_mod_cast latticeNorm_pos hz
  have habs : Summable fun z : GaussianInt => ‖(z:ℂ)^(4*j)‖/(latticeNorm z:ℝ)^w.re := by
    apply (summable_norm_latticeTerm j hs).congr
    intro z
    by_cases hz : z=0
    · subst z
      simp [show 4*j ≠ 0 by omega]
    rw [←weighted_term_eq_latticeTerm j hj,norm_div,← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast latticeNorm_pos hz)]
  have h := hasSum_mellin_pi_mul hq hw (fun t ht => theta_hasSum_gaussian j t ht) habs
  rw [← h.tsum_eq,latticeL]
  have ee (z : GaussianInt) : (Real.pi:ℂ)^(-w) * Gamma w * (z:ℂ)^(4*j) /
      (latticeNorm z:ℂ)^w = ((Real.pi:ℂ)^(-w)*Gamma w)*latticeTerm j z s := by
    rw [← weighted_term_eq_latticeTerm j hj]
    change _ = _ * (_ / (latticeNorm z:ℂ)^w)
    ring
  simp only [← Complex.ofReal_natCast] at ee
  simp_rw [ee]
  rw [tsum_mul_left]
  dsimp only [w]
  ring
end
end A263979Hecke
end

/- GaussianThetaDecay -/
section
namespace A263979Hecke
open Complex MeasureTheory Filter Asymptotics
open scoped Topology
noncomputable section
private def weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) : ℂ :=
  ((v.1:ℂ) + I*(v.2:ℂ))^k * thetaGeneratorTerm (t:ℂ) 0 v
private def radiusSq (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2
private theorem norm_weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) :
    ‖weightedTerm k v t‖ = ‖((v.1:ℂ)+I*(v.2:ℂ))^k‖*Real.exp (-Real.pi*t*radiusSq v) := by
  have e : thetaGeneratorTerm (t:ℂ) 0 v = (Real.exp (-Real.pi*t*radiusSq v):ℂ) := by
    simp [thetaGeneratorTerm, radiusSq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_pow]
  rw [weightedTerm, norm_mul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
private theorem sum_weighted (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Summable fun v => ‖weightedTerm k v t‖ := harmonicTheta_abs (t:ℂ) ht k
def harmonicThetaMass (k : ℕ) : ℝ := ∑' v : ℤ×ℤ, ‖weightedTerm k v 1‖
theorem harmonicTheta_decay (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 1 ≤ t) :
    ‖harmonicTheta k (t:ℂ)‖ ≤ harmonicThetaMass k*Real.exp (-Real.pi*(t-1)) := by
  have hsum := sum_weighted k t (by linarith)
  have hbase := sum_weighted k 1 (by norm_num)
  have hmajor (v : ℤ×ℤ) :
      ‖weightedTerm k v t‖ ≤ ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) := by
    by_cases hv : v.1 = 0 ∧ v.2 = 0
    · simp [weightedTerm,hv.1,hv.2,zero_pow hk.ne']
    have hp : (0:ℤ) < v.1^2+v.2^2 := by
      by_contra! H
      have h1 := sq_nonneg v.1
      have h2 := sq_nonneg v.2
      exact hv ⟨by nlinarith,by nlinarith⟩
    have hr : 1 ≤ radiusSq v := by
      dsimp [radiusSq]
      exact_mod_cast (show (1:ℤ)≤v.1^2+v.2^2 by omega)
    rw [norm_weightedTerm,norm_weightedTerm,mul_one,mul_assoc (‖_‖:ℝ) (Real.exp _) (Real.exp _),←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hr)]
  calc
    ‖harmonicTheta k (t:ℂ)‖ ≤ ∑' v, ‖weightedTerm k v t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' v, ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) :=
      hsum.tsum_le_tsum hmajor (hbase.mul_right _)
    _ = _ := tsum_mul_right
theorem harmonicTheta_isBigO_rpow (k : ℕ) (hk : 0 < k) (r : ℝ) :
    (fun t : ℝ => harmonicTheta k (t:ℂ)) =O[atTop] (fun t : ℝ => t^r) := by
  apply IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO
  apply IsBigO.of_bound (harmonicThetaMass k * Real.exp Real.pi)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),mul_assoc,←Real.exp_add]
  convert harmonicTheta_decay k hk t ht using 2
  ring_nf
private theorem harmonicTheta_continuousOn_Ici (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ici a) := by
  change ContinuousOn (fun t : ℝ => ∑' v, weightedTerm k v t) _
  apply continuousOn_tsum (u := fun v => ‖weightedTerm k v a‖)
  · intro v
    unfold weightedTerm thetaGeneratorTerm
    fun_prop
  · exact sum_weighted k a ha
  · intro v t ht
    rw [norm_weightedTerm,norm_weightedTerm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hR : 0 ≤ radiusSq v := by unfold radiusSq; positivity
    have hta : 0 ≤ t-a := sub_nonneg.mpr ht
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hta) hR]
theorem harmonicTheta_continuousOn (k : ℕ) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ioi 0) := by
  intro t ht
  have hp : 0<t := ht
  have hnear : t/2 < t := by linarith
  exact (((harmonicTheta_continuousOn_Ici k (t/2) (by linarith)) t hnear.le).continuousAt
    (Ici_mem_nhds hnear)).continuousWithinAt
theorem harmonicTheta_locallyIntegrableOn (k : ℕ) :
    LocallyIntegrableOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ioi 0) :=
  (harmonicTheta_continuousOn k).locallyIntegrableOn measurableSet_Ioi
end
end A263979Hecke
end

/- GaussianCompleted -/
section
namespace A263979Hecke
open Complex MeasureTheory Asymptotics Filter
open scoped Real Topology ComplexConjugate
noncomputable section
def completedGaussian (j : ℕ) (s : ℂ) : ℂ :=
  ((Real.pi:ℂ)^(2*j)/4) *
    mellin (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) (s+(2*j:ℕ))
private def gaussianFEPair (j : ℕ) (hj : 0<j) : WeakFEPair ℂ where
  f t := harmonicTheta (4*j) (t:ℂ)
  g t := harmonicTheta (4*j) (t:ℂ)
  k := ((4*j+1:ℕ):ℝ)
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := harmonicTheta_locallyIntegrableOn _
  hg_int := harmonicTheta_locallyIntegrableOn _
  hk := by positivity
  hε := one_ne_zero
  h_feq x hx := by
    have hxi : 0 < ((x:ℂ)⁻¹).re := by rw [← Complex.ofReal_inv,Complex.ofReal_re]; exact inv_pos.mpr hx
    simpa only [one_div,Real.rpow_natCast,Complex.ofReal_pow,Complex.ofReal_inv,inv_inv,
      one_mul,smul_eq_mul] using harmonicTheta_inversion j ((x:ℂ)⁻¹) hxi
  hf_top r := by simpa using harmonicTheta_isBigO_rpow (4*j) (by omega) r
  hg_top r := by simpa using harmonicTheta_isBigO_rpow (4*j) (by omega) r
private theorem gaussianFEPair_strong (j : ℕ) (hj : 0<j) : IsStrongFEPair (gaussianFEPair j hj) :=
  ⟨rfl,rfl⟩
theorem completedGaussian_eq (j : ℕ) (hj : 0<j) {s : ℂ} (hs : 1<s.re) :
    completedGaussian j s = (Real.pi:ℂ)^(-s)*Gamma (s+(2*j:ℕ))*latticeL j s := by
  rw [completedGaussian,mellin_harmonicTheta j hj hs]
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [neg_add,Complex.cpow_add _ _ hp,Complex.cpow_neg _ ((2*j:ℕ):ℂ),Complex.cpow_natCast]
  field_simp
theorem differentiable_completedGaussian (j : ℕ) (hj : 0<j) :
    Differentiable ℂ (completedGaussian j) := by
  let P := gaussianFEPair j hj
  have h := (gaussianFEPair_strong j hj).differentiable_Λ
  rw [(gaussianFEPair_strong j hj).Λ_eq] at h
  exact (differentiable_const _).mul (h.comp (differentiable_id.add_const _))
theorem completedGaussian_reflection (j : ℕ) (hj : 0<j) (s : ℂ) :
    completedGaussian j (1-s) = completedGaussian j s := by
  let P := gaussianFEPair j hj
  have hstrong : IsStrongFEPair P := gaussianFEPair_strong j hj
  have h := P.functional_equation (s+(2*j:ℕ))
  rw [hstrong.Λ_eq,hstrong.symm_Λ_eq] at h
  change mellin _ (((((4*j+1:ℕ):ℝ):ℂ)) - (s+(2*j:ℕ))) = (1:ℂ) • mellin _ (s+(2*j:ℕ)) at h
  rw [one_smul] at h
  unfold completedGaussian
  congr 1
  have e : (1-s)+((2*j:ℕ):ℂ) = ((((4*j+1:ℕ):ℝ):ℂ))-(s+(2*j:ℕ)) := by
    push_cast
    ring
  rw [e]
  exact h
theorem harmonicTheta_conj (k : ℕ) (t : ℝ) :
    conj (harmonicTheta k (t:ℂ)) = harmonicTheta k (t:ℂ) := by
  let e : (ℤ×ℤ) ≃ (ℤ×ℤ) := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  rw [harmonicTheta,Complex.conj_tsum]
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro v
  simp [thetaGeneratorTerm,e,← Complex.exp_conj,Complex.conj_I]
theorem completedGaussian_conj (j : ℕ) (s : ℂ) :
    conj (completedGaussian j s) = completedGaussian j (conj s) := by
  unfold completedGaussian mellin
  simp only [map_mul,smul_eq_mul]
  congr 1
  · rw [map_div₀,map_pow,Complex.conj_ofReal,Complex.conj_ofNat]
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [map_mul,harmonicTheta_conj]
  congr 1
  have hc : conj ((x:ℂ)^((s+(2*j:ℕ))-1)) = (x:ℂ)^conj ((s+(2*j:ℕ))-1) := by
    simpa only [Complex.conj_ofReal] using
      (Complex.cpow_conj (x:ℂ) ((s+(2*j:ℕ))-1)
        (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne)).symm
  simpa only [map_sub,map_add,map_natCast,map_one] using hc
end
end A263979Hecke
end

/- GaussianCompletedGrowth -/
section
namespace A263979Hecke
open Complex MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
def thetaUpper (j : ℕ) : ℝ → ℂ :=
  (Ioi (1:ℝ)).indicator (fun t => harmonicTheta (4*j) (t:ℂ))
theorem mellin_thetaUpper_bound (j : ℕ) (hj : 0<j) (w : ℂ) (B : ℝ) (hB : 0 < B)
    (hw : w.re ≤ B) : MellinConvergent (thetaUpper j) w ∧
    ‖mellin (thetaUpper j) w‖ ≤ (harmonicThetaMass (4*j)*Real.exp 1)*Real.Gamma B := by
  let C := harmonicThetaMass (4*j)*Real.exp 1
  have hM : 0 ≤ harmonicThetaMass (4*j) := by unfold harmonicThetaMass; exact tsum_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg hM (Real.exp_pos _).le
  let F (t : ℝ) := (t:ℂ)^(w-1) • thetaUpper j t
  let G (t : ℝ) := C*(Real.exp (-t)*t^(B-1))
  have hg : IntegrableOn G (Ioi 0) := (Real.GammaIntegral_convergent hB).const_mul C
  have hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • thetaUpper j) _
    apply AEStronglyMeasurable.smul
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply continuousOn_of_forall_continuousAt
      intro t ht
      exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases h1 : 1<t
    · have ha := harmonicTheta_decay (4*j) (by omega) t h1.le
      have he : Real.exp (-Real.pi*(t-1)) ≤ Real.exp 1 * Real.exp (-t) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sub_nonneg.mpr h1.le)]
      have hpow := Real.rpow_le_rpow_of_exponent_le h1.le (show w.re-1 ≤ B-1 by linarith)
      simp only [F,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr h1),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,Complex.one_re,G]
      have bound := mul_le_mul hpow (ha.trans (mul_le_mul_of_nonneg_left he hM))
        (norm_nonneg _) (Real.rpow_nonneg ht.le _)
      dsimp only [C]
      linarith only [bound]
    · simp only [F,thetaUpper,Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt h1)),smul_zero,norm_zero,G]
      exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  constructor
  · exact hg.mono' hm hb
  · calc ‖mellin (thetaUpper j) w‖ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hg hb
         _ = _ := by rw [Real.Gamma_eq_integral hB,←integral_const_mul]
theorem mellin_theta_split (j : ℕ) (hj : 0<j) (w : ℂ) :
    mellin (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) w =
      mellin (thetaUpper j) w + mellin (thetaUpper j) (((4*j+1:ℕ):ℂ)-w) := by
  let K : ℂ := ((4*j+1:ℕ):ℂ)
  let U := thetaUpper j
  let V (t : ℝ) := (t:ℂ)^(-K) • U t⁻¹
  have hc (u : ℂ) : MellinConvergent U u :=
    (mellin_thetaUpper_bound j hj u (|u.re|+1) (by positivity) (by linarith [le_abs_self u.re])).1
  have hV : MellinConvergent V w := by
    apply MellinConvergent.cpow_smul.mpr
    have H := (MellinConvergent.comp_rpow (f := U) (s := w+ -K) (a := -1) (by norm_num)).mpr
      (hc ((w+ -K)/(-1:ℝ)))
    simpa only [Real.rpow_neg_one] using H
  have hl : mellin V w = mellin U (K-w) := by
    rw [show V = (fun t : ℝ => (t:ℂ)^(-K) • U t⁻¹) from rfl,mellin_cpow_smul,mellin_comp_inv]
    congr 1
    ring
  rw [←hl,←(hasMellin_add (hc w) hV).2]
  unfold mellin
  apply integral_congr_ae
  have he : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi,
    ae_restrict_of_ae he] with t (ht : 0<t) hne
  congr 1
  rcases lt_or_gt_of_ne hne with h1|h1
  · have hti : 1<t⁻¹ := (one_lt_inv₀ ht).mpr h1
    have h := harmonicTheta_inversion j (t:ℂ) ht
    simpa only [V,U,thetaUpper,Set.indicator_of_notMem (notMem_Ioi.mpr h1.le),
      Set.indicator_of_mem (mem_Ioi.mpr hti),zero_add,K,Complex.cpow_neg,Complex.cpow_natCast,
      inv_pow,Complex.ofReal_inv,smul_eq_mul] using h
  · have hti : t⁻¹<1 := (inv_lt_one₀ ht).mpr h1
    simp only [V,U,thetaUpper,Set.indicator_of_mem (mem_Ioi.mpr h1),
      Set.indicator_of_notMem (notMem_Ioi.mpr hti.le),smul_zero,add_zero]
theorem completedGaussian_gamma_bound (j : ℕ) (hj : 0<j) (s : ℂ) (B : ℝ) (hB : 0<B)
    (hs : s.re+(2*j:ℕ) ≤ B) (hr : 1-s.re+(2*j:ℕ) ≤ B) :
    ‖completedGaussian j s‖ ≤
      (Real.pi^(2*j)/2)*(harmonicThetaMass (4*j)*Real.exp 1)*Real.Gamma B := by
  let w : ℂ := s + (2*j:ℕ)
  let K : ℂ := ((4*j+1:ℕ):ℂ)
  have h1 := (mellin_thetaUpper_bound j hj w B hB (by simpa [w] using hs)).2
  have h2 := (mellin_thetaUpper_bound j hj (K-w) B hB (by
    dsimp [K,w]
    push_cast at hr ⊢
    linarith only [hr])).2
  unfold completedGaussian
  rw [mellin_theta_split j hj,norm_mul,norm_div,norm_pow,Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num only [Complex.norm_ofNat]
  have h := (norm_add_le (mellin (thetaUpper j) w) (mellin (thetaUpper j) (K-w))).trans
    (add_le_add h1 h2)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
theorem completedGaussian_factorial_bound (j : ℕ) (hj : 0<j) (s : ℂ) :
    ‖completedGaussian j s‖ ≤
      (Real.pi^(2*j)/2)*(harmonicThetaMass (4*j)*Real.exp 1)*
        ((⌈‖s‖⌉₊ + 2*j).factorial : ℝ) := by
  let N := ⌈‖s‖⌉₊ + 2*j
  have hσ : |s.re| ≤ (⌈‖s‖⌉₊:ℝ) := (Complex.abs_re_le_norm s).trans (Nat.le_ceil _)
  obtain ⟨hl,hu⟩ := abs_le.mp hσ
  have h := completedGaussian_gamma_bound j hj s ((N:ℝ)+1) (by positivity)
    (by dsimp [N]; push_cast; linarith) (by dsimp [N]; push_cast; linarith)
  rwa [Real.Gamma_nat_eq_factorial] at h
theorem completedGaussian_order_bound (j : ℕ) (hj : 0<j) (s : ℂ) (ε : ℝ) (hε : 0<ε) :
    ‖completedGaussian j s‖ ≤
      (Real.pi^(2*j)/2)*(harmonicThetaMass (4*j)*Real.exp 1)*
        Real.exp ((‖s‖+(2*j:ℕ)+1)^(1+ε)/ε) := by
  let N := ⌈‖s‖⌉₊+2*j
  let R := ‖s‖+(2*j:ℕ)+1
  have hN : 0 < N := by dsimp [N]; omega
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNR : (N:ℝ) ≤ R := by
    dsimp [N,R]
    push_cast
    linarith only [Nat.ceil_lt_add_one (norm_nonneg s)]
  have hR : 0<R := hN'.trans_le hNR
  have hM : 0 ≤ harmonicThetaMass (4*j) := by unfold harmonicThetaMass; exact tsum_nonneg fun _ => norm_nonneg _
  apply (completedGaussian_factorial_bound j hj s).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (N.factorial:ℝ) ≤ Real.exp (R^(1+ε)/ε)
  calc
    (N.factorial:ℝ) ≤ (N:ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
    _ = Real.exp (Real.log (N:ℝ)*(N:ℝ)) := by rw [←Real.rpow_def_of_pos hN',Real.rpow_natCast]
    _ ≤ Real.exp (R^(1+ε)/ε) := by
      apply Real.exp_le_exp.mpr
      have hlog := (Real.log_le_log hN' hNR).trans (Real.log_le_rpow_div hR.le hε)
      have hh := mul_le_mul hlog hNR hN'.le (div_nonneg (Real.rpow_nonneg hR.le _) hε.le)
      rw [Real.rpow_add hR, Real.rpow_one]
      exact hh.trans_eq (by ring)
end
end A263979Hecke
end

/- GaussianEulerProduct -/
section
namespace A263979Hecke
open Complex
noncomputable section
private theorem latticeNorm_associated {z w : GaussianInt} (h : Associated z w) :
    latticeNorm z = latticeNorm w := by
  obtain ⟨u,rfl⟩ := h
  rw [latticeNorm,latticeNorm,Zsqrtd.norm_mul,Int.natAbs_mul,Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one]
def intrinsicNorm : Ideal GaussianInt →*₀ ℕ where
  toFun I := Nat.card (GaussianInt ⧸ I)
  map_zero' := by
    rw [← norm_generator_eq_card_quot,Ideal.zero_eq_bot]
    simp
  map_one' := by
    rw [← norm_generator_eq_card_quot]
    have h : Associated (Submodule.IsPrincipal.generator (1 : Ideal GaussianInt)) 1 := by
      rw [←Ideal.span_singleton_eq_span_singleton,Ideal.span_singleton_generator,Ideal.span_singleton_one,
        Ideal.one_eq_top]
    exact (latticeNorm_associated h).trans (by decide)
  map_mul' I J := by
    simp only [← norm_generator_eq_card_quot]
    have h : Associated (Submodule.IsPrincipal.generator (I*J))
        (Submodule.IsPrincipal.generator I * Submodule.IsPrincipal.generator J) := by
      rw [←Ideal.span_singleton_eq_span_singleton,←Ideal.span_singleton_mul_span_singleton]
      simp
    rw [latticeNorm_associated h,latticeNorm,Zsqrtd.norm_mul,Int.natAbs_mul]
    rfl
def idealEulerWeight (j : ℕ) (s : ℂ) : Ideal GaussianInt →*₀ ℂ where
  toFun I := idealCharacter j I * (intrinsicNorm I : ℂ)^(-s)
  map_zero' := by rw [map_zero,zero_mul]
  map_one' := by rw [map_one,map_one,Nat.cast_one,Complex.one_cpow,one_mul]
  map_mul' I J := by
    simp only [map_mul,Nat.cast_mul]
    rw [show (intrinsicNorm I : ℂ) * (intrinsicNorm J : ℂ) =
      ((intrinsicNorm I:ℝ):ℂ) * ((intrinsicNorm J:ℝ):ℂ) by norm_cast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    push_cast
    ring
theorem latticeL_eq_eulerWeight_tsum (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    latticeL j s = ∑' I : NonzeroGaussianIdeal, idealEulerWeight j s I.1 :=
  latticeL_eq_intrinsic_ideal_series j hs
end
end A263979Hecke
end

/- GaussianGlobalEuler -/
section
namespace A263979Hecke
open Filter
open scoped Topology
noncomputable section
namespace EulerSieve
variable {M : Type*} [CommMonoidWithZero M]
abbrev Nonzero (M : Type*) [Zero M] := {x : M // x ≠ 0}
abbrev Primes (M : Type*) [CommMonoidWithZero M] := {p : M // Prime p}
private def coprimeTo (S : Finset (Primes M)) (x : Nonzero M) :=
  ∀ p∈S, ¬p.1 ∣ x.1
private def sieve (W : M →*₀ ℂ) (S : Finset (Primes M)) (x : Nonzero M) : ℂ :=
  (Set.indicator {x | coprimeTo S x} (fun x : Nonzero M => W x.1)) x
private theorem sieve_norm_le (W : M →*₀ ℂ) (S : Finset (Primes M)) (x : Nonzero M) :
    ‖sieve W S x‖ ≤ ‖W x.1‖ := by
  classical
  by_cases h : coprimeTo S x <;> simp [sieve,Set.indicator,h]
variable [UniqueFactorizationMonoid M] [Nontrivial M]
private def multiplesEquiv (p : Primes M) :
    Nonzero M ≃ {x : Nonzero M // p.1 ∣ x.1} :=
  Equiv.ofBijective (fun x => ⟨⟨p.1*x.1,mul_ne_zero p.2.ne_zero x.2⟩, dvd_mul_right _ _⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (mul_left_cancel₀ p.2.ne_zero (congrArg (fun a : {x : Nonzero M // p.1∣x.1} => a.1.1) h))
    · intro v
      obtain ⟨y,hy⟩ := v.2
      have hx : p.1*y ≠ 0 := hy ▸ v.1.2
      exact ⟨⟨y,right_ne_zero_of_mul hx⟩,Subtype.ext (Subtype.ext hy.symm)⟩)
variable [Subsingleton Mˣ]
omit [Nontrivial M] in
private theorem prime_sieve_mul (W : M →*₀ ℂ) (S : Finset (Primes M)) (p : Primes M)
    (hp : p ∉ S) (x : Nonzero M) :
    sieve W S ((multiplesEquiv p x).1) = W p.1 * sieve W S x := by
  classical
  have he : coprimeTo S (multiplesEquiv p x).1 ↔ coprimeTo S x := by
    constructor
    · intro h q hq hqx
      exact h q hq (dvd_mul_of_dvd_right hqx _)
    · intro h q hq hd
      rcases q.2.dvd_or_dvd hd with hqp | hqx
      · have heq : q=p := Subtype.ext ((prime_dvd_prime_iff_eq q.2 p.2).mp hqp)
        exact hp (heq ▸ hq)
      · exact h q hq hqx
  by_cases hx : coprimeTo S x
  · have hh := he.mpr hx
    simp only [sieve,Set.indicator,Set.mem_ofPred_eq,if_pos hx,if_pos hh]
    change W (p.1*x.1) = W p.1 * W x.1
    exact W.map_mul p.1 x.1
  · have hh := mt he.mp hx
    simp [sieve,Set.indicator,hx,hh]
omit [Nontrivial M] in
omit [Nontrivial M] in
private theorem finite_sieve (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖)
    (S : Finset (Primes M)) :
    (∏ p ∈ S, (1-W p.1)) * (∑' x : Nonzero M, W x.1) = ∑' x, sieve W S x := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [sieve,coprimeTo]
  | insert p S hp ih =>
    let D : Set (Nonzero M) := {x | p.1 ∣ x.1}
    have hs : Summable (sieve W S) := hW.of_norm_bounded (sieve_norm_le W S)
    have hdiv : (∑' x : D, sieve W S x.1) = W p.1 * ∑' x, sieve W S x := by
      calc _ = ∑' x, sieve W S ((multiplesEquiv p x).1) := ((multiplesEquiv p).tsum_eq _).symm
           _ = _ := by rw [←tsum_mul_left]; exact tsum_congr (prime_sieve_mul W S p hp)
    have hrest : (∑' x : ↥(Dᶜ), sieve W S x.1) = ∑' x, sieve W (insert p S) x := by
      rw [tsum_subtype]
      apply tsum_congr
      intro x
      have he : coprimeTo (insert p S) x ↔ ¬ p.1 ∣ x.1 ∧ coprimeTo S x := by
        simp [coprimeTo]
      by_cases hd : p.1 ∣ x.1 <;> by_cases hx : coprimeTo S x <;>
        simp [sieve,Set.indicator,D,he,hd,hx]
    have hparts := hs.tsum_subtype_add_tsum_subtype_compl D
    rw [hdiv,hrest] at hparts
    rw [Finset.prod_insert hp,mul_assoc,ih]
    linear_combination -hparts
private def oneIndex : Nonzero M := ⟨1,one_ne_zero⟩
private theorem coprime_sum_limit (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖) :
    Tendsto (fun S : Finset (Primes M) => ∑' x, sieve W S x) atTop (𝓝 1) := by
  classical
  let g (x : Nonzero M) : ℂ := if x = oneIndex then 1 else 0
  have hg : (∑' x, g x) = 1 := by simp [g]
  rw [←hg]
  apply tendsto_tsum_of_dominated_convergence hW _ (Eventually.of_forall (sieve_norm_le W))
  intro x
  apply tendsto_const_nhds.congr'
  by_cases h : x=oneIndex
  · subst x
    filter_upwards with S
    have hc : coprimeTo S (oneIndex : Nonzero M) := fun p _ hh => p.2.not_isUnit (isUnit_of_dvd_one hh)
    simp only [sieve,Set.indicator,Set.mem_ofPred_eq,if_pos hc,g,if_pos rfl]
    exact (map_one W).symm
  · have hnu : ¬IsUnit x.1 := by
      intro hu
      apply h
      apply Subtype.ext
      exact (isUnit_iff_eq_one.mp hu)
    obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu x.2
    let P : Primes M := ⟨p,UniqueFactorizationMonoid.irreducible_iff_prime.mp hp⟩
    filter_upwards [eventually_finset_mem_atTop P] with S hPS
    have hc : ¬coprimeTo S x := fun hh => hh P hPS hd
    simp [sieve,Set.indicator,hc,g,h]
theorem tsum_ne_zero (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖) :
    (∑' x : Nonzero M, W x.1) ≠ 0 := by
  classical
  have hpartial : Tendsto (fun S : Finset (Primes M) =>
      (∏ p ∈ S, (1-W p.1))*(∑' x : Nonzero M, W x.1)) atTop (𝓝 1) := by
    simpa only [finite_sieve W hW] using coprime_sum_limit W hW
  intro h
  simp only [h,mul_zero] at hpartial
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hpartial)
end EulerSieve
theorem latticeL_ne_zero (j : ℕ) {s : ℂ} (hs : 1 < s.re) : latticeL j s ≠ 0 := by
  rw [latticeL_eq_eulerWeight_tsum j hs]
  exact EulerSieve.tsum_ne_zero _ (summable_norm_intrinsic_ideal_series j hs)
theorem completedGaussian_ne_zero_right (j : ℕ) (hj : 0 < j) {s : ℂ} (hs : 1 < s.re) :
    completedGaussian j s ≠ 0 := by
  rw [completedGaussian_eq j hj hs]
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg : 0 < (s+((2*j:ℕ):ℂ)).re := by
    rw [Complex.add_re,Complex.natCast_re]
    exact add_pos_of_pos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  exact mul_ne_zero (mul_ne_zero (by simp [hp,Complex.cpow_eq_zero_iff])
    (Complex.Gamma_ne_zero_of_re_pos hg)) (latticeL_ne_zero j hs)
theorem completedGaussian_zero_strip (j : ℕ) (hj : 0 < j) {s : ℂ}
    (hs : completedGaussian j s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 := by
  constructor
  · by_contra! h
    have hr := completedGaussian_ne_zero_right j hj (s := 1-s)
      (by rw [Complex.sub_re,Complex.one_re]; linarith)
    exact hr ((completedGaussian_reflection j hj s).trans hs)
  · exact le_of_not_gt fun h => completedGaussian_ne_zero_right j hj h hs
end
end A263979Hecke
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
theorem cutoff_2 (z w : ℂ)
    (ht : 235498/10000 ≤ |z.re|) (hη : |z.im| ≤ 1/10)
    (ha : 0 ≤ w.re) (hw : w^2 = (((Real.log 2/2:ℝ):ℂ)*z)^2-((13/2:ℝ):ℂ)^2) :
    Bounds (4935/1000) z w :=
  at_cutoff (235498/10000) (4935/1000) (by norm_num) (by norm_num) (by norm_num) z w ht hη ha hw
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
theorem narrow_upper (z : ℂ) (ht : 235498/10000 ≤ |z.re|) (hη : |z.im| ≤ 1/10) :
    (z.re^2+4)*‖transform z‖ < 278/100 := by
  obtain ⟨w,hw,hre⟩ := A263979NarrowRoot.exists_root z
  have hroot := A263979NarrowRoot.cutoff_2 z w ht hη hre hw
  rw [transform_eq z w hw (by linarith [hroot.re_lower])]
  have hroot' : A263979NarrowRoot.Bounds (((4935/1000:ℚ):ℝ)) z w := by
    rw [show (((4935/1000:ℚ):ℝ)) = (4935/1000:ℝ) by norm_num]
    exact hroot
  have hbound := from_checked_cutoff (4935/1000) (278/100) 10
    (by norm_num) (by norm_num) upper_cutoff_check hroot'
  norm_num [D,b] at hbound ⊢
  exact hbound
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

/- GaussianNonzeroCenter -/
section
namespace A263979Hecke
open Finset Filter Complex
noncomputable section
private def shell (m : ℕ) := (Finset.box m : Finset (ℤ×ℤ)).map latticeEquiv.toEmbedding
private def axes : Finset GaussianInt := {⟨1,0⟩,⟨0,1⟩,⟨-1,0⟩,⟨0,-1⟩}
private def diagonal : Finset GaussianInt := {⟨1,1⟩,⟨1,-1⟩,⟨-1,1⟩,⟨-1,-1⟩}
private def shellSum (j m : ℕ) := ∑ z ∈ shell m, latticeTerm j z 2
private theorem shell_hasSum (j : ℕ) :
    HasSum (shellSum j) (∑' z : GaussianInt, latticeTerm j z 2) := by
  have h := (summable_latticeTerm j (s:=2) (by norm_num)).hasSum.tsum_fiberwise latticeRadius
  apply h.congr_fun
  intro m
  have he : ((shell m : Finset GaussianInt):Set GaussianInt) = {z | latticeRadius z = m} :=
    Set.ext fun z => latticeShell_mem m z
  change (∑ z ∈ shell m, latticeTerm j z 2) =
    ∑' z : ({v | latticeRadius v = m} : Set GaussianInt), latticeTerm j z.val 2
  rw [←he]
  exact ((shell m).tsum_subtype (fun z => latticeTerm j z 2)).symm
private theorem exactly_small_shells (j : ℕ) :
    shellSum j 0 = 0 ∧ ‖shellSum j 1-4‖ ≤ 1 := by
  have h0 : shell 0 = {0} := by decide +kernel
  have h1 : shell 1 = axes ∪ diagonal := by decide +kernel
  have hd : Disjoint axes diagonal := by decide +kernel
  have hau : ∀ z ∈ axes, z.norm = 1 := by decide +kernel
  have hd2 : ∀ z ∈ diagonal, latticeNorm z = 2 := by decide +kernel
  have ac : axes.card = 4 := by decide +kernel
  have dc : diagonal.card = 4 := by decide +kernel
  constructor
  · simp [shellSum,h0]
  · have hsum : ∑ z ∈ axes, latticeTerm j z 2 = 4 := by
      calc
        _ = ∑ _z ∈ axes, (1:ℂ) := by
          apply sum_congr rfl
          intro z hz
          obtain ⟨u,hu⟩ := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) z).mp (hau z hz)
          rw [latticeTerm,←hu,elementCharacter_unit,hu,latticeNorm,hau z hz]
          norm_num
        _ = _ := by simp [ac]
    rw [shellSum,h1,sum_union hd,hsum,add_sub_cancel_left]
    calc
      _ ≤ ∑ z ∈ diagonal, ‖latticeTerm j z 2‖ := norm_sum_le _ _
      _ = ∑ _z ∈ diagonal, (1/4:ℝ) := by
        apply sum_congr rfl
        intro z hz
        have hne : z ≠ 0 := by
          intro h
          simpa [h] using hd2 z hz
        rw [norm_latticeTerm hne,hd2 z hz]
        norm_num
      _ = _ := by norm_num [dc]
private theorem shell_bound (j n : ℕ) :
    ‖shellSum j (n+2)‖ ≤ 8/((n:ℝ)+2)^3 := by
  let m := n+2
  have hm : 0 < m := by omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h (z : GaussianInt) (hz : z ∈ shell m) : ‖latticeTerm j z 2‖ ≤ ((m:ℝ)^4)⁻¹ := by
    have hmaj := latticeTerm_majorant j (σ:=2) (by norm_num) z (2:ℂ) (by norm_num)
    rw [(latticeShell_mem m z).mp hz] at hmaj
    convert hmaj using 1
    norm_num [Real.rpow_neg hm'.le]
  change ‖∑ z ∈ shell m, latticeTerm j z 2‖ ≤ _
  calc
    _ ≤ ∑ z ∈ shell m, ‖latticeTerm j z 2‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ shell m, ((m:ℝ)^4)⁻¹ := sum_le_sum h
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show (shell m).card = 8*m from latticeShell_card m hm]
      push_cast
      dsimp [m]
      push_cast
      field_simp
theorem gaussian_shell_tail (N : ℕ) :
    (∑ n ∈ range N, 8/((n:ℝ)+2)^3) + 4/(((N:ℝ)+1)*(N+2)) ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    have hN : 0 ≤ (N:ℝ) := by positivity
    have ht : 8/((N:ℝ)+2)^3 ≤
        4/(((N:ℝ)+1)*(N+2)) - 4/(((N:ℝ)+2)*(N+3)) := by
      calc
        _ ≤ 8/(((N:ℝ)+1)*(N+2)*(N+3)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hN])
        _ = _ := by field_simp; ring
    rw [show (N:ℝ)+1+1 = N+2 by ring,show (N:ℝ)+1+2 = N+3 by ring]
    linarith only [ih,ht]
theorem latticeL_two_sub_one_norm (j : ℕ) : ‖latticeL j 2 - 1‖ ≤ 3/4 := by
  have h := shell_hasSum j
  have ht : Summable (fun n => shellSum j (n+2)) := (summable_nat_add_iff 2).mpr h.summable
  have htail : ‖∑' n, shellSum j (n+2)‖ ≤ 2 := by
    apply le_of_tendsto ht.tendsto_sum_tsum_nat.norm
    filter_upwards with N
    apply (norm_sum_le _ _).trans
    have hs := sum_le_sum (s := range N) (fun n _ => shell_bound j n)
    have hb := gaussian_shell_tail N
    have hn : 0 ≤ 4/(((N:ℝ)+1)*(N+2)) := by positivity
    linarith only [hs,hb,hn]
  have hb := h.summable.sum_add_tsum_nat_add 2
  rw [h.tsum_eq] at hb
  obtain ⟨h0,h1⟩ := exactly_small_shells j
  norm_num [sum_range_succ,h0] at hb
  rw [latticeL,←hb]
  rw [show (1/4:ℂ)*(shellSum j 1+∑' n, shellSum j (n+2))-1 =
    (1/4:ℂ)*((shellSum j 1-4)+∑' n, shellSum j (n+2)) by ring, norm_mul]
  have H := (norm_add_le (shellSum j 1-4) (∑' n, shellSum j (n+2))).trans (add_le_add h1 htail)
  norm_num
  linarith only [H]
theorem completedGaussian_two_ne_zero (j : ℕ) (hj : 0<j) : completedGaussian j 2 ≠ 0 := by
  have hL : latticeL j 2 ≠ 0 := by
    intro h
    have H := latticeL_two_sub_one_norm j
    norm_num [h] at H
  rw [completedGaussian_eq j hj (by norm_num)]
  apply mul_ne_zero _ hL
  apply mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  apply Complex.Gamma_ne_zero_of_re_pos
  change 0 < (2:ℝ) + ((2*j:ℕ):ℝ)
  positivity
end
end A263979Hecke
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Complex.LogBounds -/
section
open scoped BigOperators
namespace Real
lemma pow_div_one_sub_le_two_mul {r : ℝ} (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (m : ℕ) :
    r ^ (m + 1) / (1 - r) ≤ 2 * r ^ (m + 1) := by
  have hpow : 0 ≤ r ^ (m + 1) := pow_nonneg hr _
  have hhalf' : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  calc
    r ^ (m + 1) / (1 - r) ≤ r ^ (m + 1) / (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left hpow (by positivity) hhalf'
    _ = 2 * r ^ (m + 1) := by ring
end Real
namespace Complex
open scoped BigOperators in
lemma neg_log_one_sub_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    -log (1 - z) = ∑' n : ℕ, z ^ (n + 1) / (n + 1) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_add, Nat.cast_add, Nat.cast_one]
noncomputable
def partialLogSum (m : ℕ) (z : ℂ) : ℂ :=
  -logTaylor (m + 1) (-z)
@[simp]
lemma partialLogSum_zero (z : ℂ) : partialLogSum 0 z = 0 := by
  simp [partialLogSum, logTaylor_succ, logTaylor_zero]
@[simp]
lemma partialLogSum_at_zero (m : ℕ) : partialLogSum m 0 = 0 := by
  simp [partialLogSum, logTaylor_at_zero]
lemma logTaylor_succ_neg (n : ℕ) (z : ℂ) :
    logTaylor (n + 1) (-z) = logTaylor n (-z) - z ^ n / n := by
  rw [logTaylor_succ, Pi.add_apply]
  have hsign : (-1 : ℂ) ^ (n + 1) * (-z) ^ n = -z ^ n := by
    have hzpow : (-z) ^ n = (((-1 : ℂ) * z) ^ n) := by simp
    rw [hzpow, mul_pow, ← mul_assoc, ← pow_add]
    have hpow : (-1 : ℂ) ^ (n + 1 + n) = (-1 : ℂ) := by
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [show (-1 : ℂ) ^ (n + 1) * (-z) ^ n / n = -(z ^ n / n) by
    rw [hsign]
    ring]
  abel
lemma logTaylor_neg_eq_neg_sum (m : ℕ) (z : ℂ) :
    logTaylor (m + 1) (-z) = -∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  induction m with
  | zero =>
      simp [logTaylor_succ, logTaylor_zero]
  | succ m hm =>
      rw [logTaylor_succ_neg, hm, Finset.sum_range_succ]
      have hcast : ((m + 1 : ℕ) : ℂ) = (1 + (m : ℂ)) := by
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [hcast]
      ring_nf
lemma partialLogSum_eq_sum (m : ℕ) (z : ℂ) :
    partialLogSum m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  simpa [partialLogSum] using congrArg Neg.neg (logTaylor_neg_eq_neg_sum m z)
lemma hasDerivAt_partialLogSum (m : ℕ) (z : ℂ) :
    HasDerivAt (partialLogSum m) (∑ j ∈ Finset.range m, z ^ j) z := by
  cases m with
  | zero =>
      have hzero : partialLogSum 0 = fun _ : ℂ ↦ (0 : ℂ) := by
        funext w
        exact partialLogSum_zero w
      simpa [hzero] using (hasDerivAt_const z (c := (0 : ℂ)))
  | succ m =>
      have hsum :
          (∑ j ∈ Finset.range (m + 1), z ^ j) =
            ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (-z) ^ j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        symm
        calc
          (-1 : ℂ) ^ j * (-z) ^ j = (-1 : ℂ) ^ j * (((-1 : ℂ) * z) ^ j) := by simp
          _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * z ^ j := by rw [mul_pow]; ring
          _ = z ^ j := by
                rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
                norm_num
      rw [hsum]
      simpa [partialLogSum] using!
        (((hasDerivAt_logTaylor (m + 1) (-z)).comp z (hasDerivAt_neg z)).neg)
lemma differentiable_partialLogSum (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => partialLogSum m z) := by
  intro z
  exact (hasDerivAt_partialLogSum m z).differentiableAt
noncomputable
def logTail (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)
lemma summable_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (fun k => z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)) := by
  have h_geom : Summable (fun k : ℕ => ‖z‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_norm_bounded (g := fun k => ‖z‖ ^ k) h_geom ?_
  intro k
  rw [norm_div, norm_pow]
  have h1 : (1 : ℝ) ≤ (m + 1 + k : ℝ) := by
    have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
    nlinarith
  have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Complex.norm_natCast (m + 1 + k))
  rw [hnorm]
  calc
    ‖z‖ ^ (m + 1 + k) / (m + 1 + k : ℝ) ≤ ‖z‖ ^ (m + 1 + k) := by
      exact div_le_self (pow_nonneg (norm_nonneg z) _) h1
    _ = ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by rw [pow_add]
    _ ≤ 1 * ‖z‖ ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (le_of_lt hz)
    _ = ‖z‖ ^ k := one_mul _
lemma norm_logTail_le {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖logTail m z‖ ≤ ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
  dsimp only [logTail]
  have h_rhs_summable : Summable (fun k => ‖z‖ ^ (m + 1 + k)) := by
    simpa [pow_add] using
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ (m + 1))
  have h_norm_summable : Summable (fun k => ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h_rhs_summable
    intro k
    rw [norm_div, norm_pow]
    have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (m + 1 + k))
    rw [hnorm]
    have hm : 1 ≤ (m + 1 + k : ℝ) := by
      have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
      nlinarith
    exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
  calc
    ‖∑' k, z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖
        ≤ ∑' k, ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖ :=
          norm_tsum_le_tsum_norm h_norm_summable
    _ ≤ ∑' k, ‖z‖ ^ (m + 1 + k) := by
          refine h_norm_summable.tsum_le_tsum ?_ h_rhs_summable
          intro k
          rw [norm_div, norm_pow]
          have hm : 1 ≤ (m + 1 + k : ℝ) := by
            have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
            nlinarith
          have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
              (Complex.norm_natCast (m + 1 + k))
          rw [hnorm]
          exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
          have h_eq :
              (fun k => ‖z‖ ^ (m + 1 + k)) = fun k => ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by
            ext k
            rw [pow_add]
          rw [h_eq, tsum_mul_left]
          have h_geom := hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [h_geom.tsum_eq, div_eq_mul_inv]
lemma norm_logTail_le_two_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) (hzhalf : ‖z‖ ≤ 1 / 2) (m : ℕ) :
    ‖logTail m z‖ ≤ 2 * ‖z‖ ^ (m + 1) :=
  (norm_logTail_le hz m).trans (Real.pow_div_one_sub_le_two_mul (norm_nonneg z) hzhalf m)
lemma norm_partialLogSum_le_nat_mul_max_one_norm_pow (m : ℕ) (z : ℂ) :
    ‖partialLogSum m z‖ ≤ (m : ℝ) * max 1 (‖z‖ ^ m) := by
  have hsum :
      ‖partialLogSum m z‖ ≤ ∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ := by
    rw [partialLogSum_eq_sum]
    exact norm_sum_le _ _
  have hterm : ∀ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ ≤ max 1 (‖z‖ ^ m) := by
    intro k hk
    rw [norm_div, norm_pow]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have hk1_nat : (1 : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      exact_mod_cast hk1_nat
    have hdenom : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (k + 1))
    have hk_le : k + 1 ≤ m := Nat.succ_le_iff.2 (Finset.mem_range.1 hk)
    have hpow_le : ‖z‖ ^ (k + 1) ≤ max 1 (‖z‖ ^ m) := by
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      by_cases hz1 : ‖z‖ ≤ (1 : ℝ)
      · have : ‖z‖ ^ (k + 1) ≤ 1 := by exact pow_le_one₀ hz0 hz1
        exact this.trans (le_max_left _ _)
      · have hz1' : (1 : ℝ) ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz1)
        have : ‖z‖ ^ (k + 1) ≤ ‖z‖ ^ m := pow_le_pow_right₀ hz1' hk_le
        exact this.trans (le_max_right _ _)
    calc
      ‖z‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ = ‖z‖ ^ (k + 1) / ((k : ℝ) + 1) := by simp [hdenom]
      _ ≤ ‖z‖ ^ (k + 1) := by
            exact div_le_self (pow_nonneg (norm_nonneg z) _) hk1
      _ ≤ max 1 (‖z‖ ^ m) := hpow_le
  have hsum_le :
      (∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖) ≤
        ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) :=
    Finset.sum_le_sum (fun k hk => hterm k hk)
  have hcard : ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) = (m : ℝ) * max 1 (‖z‖ ^ m) := by
    simp [Finset.sum_const]
  exact hsum.trans (hsum_le.trans_eq hcard)
lemma neg_log_one_sub_eq_partialLogSum_add_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    -log (1 - z) = partialLogSum m z + logTail m z := by
  let f : ℕ → ℂ := fun k ↦ z ^ (k + 1) / ((k : ℂ) + 1)
  have h_summable : Summable f := by
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (summable_logTail hz 0)
  have h_decomp := h_summable.sum_add_tsum_nat_add m
  rw [neg_log_one_sub_eq_tsum hz, partialLogSum_eq_sum, ← h_decomp]
  congr 1
  dsimp only [logTail]
  refine tsum_congr fun k ↦ ?_
  simp only [f, Nat.cast_add]
  ring_nf
end Complex
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Norm -/
section
noncomputable section
namespace Complex
variable {z : ℂ}
theorem neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re :=
  neg_le_of_abs_le (abs_re_le_norm z)
lemma norm_inv_pow_le_one_of_one_le_norm (u : ℂ) (n : ℕ) (hu : (1 : ℝ) ≤ ‖u‖) :
    ‖(u ^ n)⁻¹‖ ≤ 1 := by
  have hge : (1 : ℝ) ≤ ‖u ^ n‖ := by
    rw [Complex.norm_pow]
    exact one_le_pow₀ hu
  calc ‖(u ^ n)⁻¹‖ = ‖(1 : ℂ) / u ^ n‖ := by rw [inv_eq_one_div]
    _ = 1 / ‖u ^ n‖ := by
        have hone : ‖(1 : ℂ)‖ = (1 : ℝ) := by simpa using Complex.norm_natCast 1
        rw [Complex.norm_div, hone]
    _ ≤ 1 := by simpa [one_div] using inv_le_one_of_one_le₀ hge
end Complex
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.WeierstrassFactor -/
section
noncomputable section
open scoped BigOperators
open Set
namespace Complex
def weierstrassFactor (m : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (partialLogSum m z)
lemma weierstrassFactor_def (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = (1 - z) * exp (partialLogSum m z) := by
  simp [weierstrassFactor]
@[simp]
lemma weierstrassFactor_at_zero (m : ℕ) : weierstrassFactor m 0 = 1 := by
  simp [weierstrassFactor, partialLogSum_at_zero]
lemma weierstrassFactor_eq_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = 0 ↔ z = 1 := by
  constructor
  · intro hz
    rw [weierstrassFactor] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h2 (exp_ne_zero _)
  · rintro rfl
    simp [weierstrassFactor]
lemma weierstrassFactor_ne_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z ≠ 0 ↔ z ≠ 1 := by
  simpa [ne_eq] using (not_congr (weierstrassFactor_eq_zero_iff (m := m) (z := z)))
lemma weierstrassFactor_ne_zero_of_ne_one (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    weierstrassFactor m z ≠ 0 :=
  (weierstrassFactor_ne_zero_iff (m := m) (z := z)).2 hz
lemma differentiable_weierstrassFactor (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m z) := by
  simpa [weierstrassFactor] using!
    ((differentiable_const (c := (1 : ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (differentiable_partialLogSum m))
theorem analyticOrderAt_weierstrassFactor_div_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (fun z : ℂ => weierstrassFactor m (z / a)) a = (1 : ℕ∞) := by
  set F : ℂ → ℂ := fun z => weierstrassFactor m (z / a)
  have hF : AnalyticAt ℂ F a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hdiff : Differentiable ℂ F := (differentiable_weierstrassFactor m).comp hdiv
    exact Differentiable.analyticAt (f := F) hdiff a
  let g : ℂ → ℂ := fun z => (-a⁻¹) * Complex.exp (partialLogSum m (z / a))
  have hg : AnalyticAt ℂ g a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hpls : Differentiable ℂ (fun z : ℂ => partialLogSum m (z / a)) :=
      (differentiable_partialLogSum m).comp hdiv
    have hexp : Differentiable ℂ (fun z : ℂ => Complex.exp (partialLogSum m (z / a))) :=
      (Complex.differentiable_exp).comp hpls
    have hdiffg : Differentiable ℂ g := by
      simpa [g] using hexp.const_mul (-a⁻¹ : ℂ)
    exact Differentiable.analyticAt (f := g) hdiffg a
  have hg0 : g a ≠ 0 := by
    have hconst : (-a⁻¹ : ℂ) ≠ 0 := by simp [ha]
    have hexp0 : Complex.exp (partialLogSum m (a / a)) ≠ 0 :=
      Complex.exp_ne_zero (partialLogSum m (a / a))
    simpa [g] using mul_ne_zero hconst hexp0
  refine (hF.analyticOrderAt_eq_natCast (n := 1)).2 ?_
  refine ⟨g, hg, hg0, ?_⟩
  refine Filter.Eventually.of_forall ?_
  intro z
  have hlin : (1 - z / a) = (z - a) * (-a⁻¹) := by
    have h1 : (1 : ℂ) = a * a⁻¹ := by simp [ha]
    simp [div_eq_mul_inv, h1]
    ring
  simp only [F, g, pow_one, smul_eq_mul]
  rw [weierstrassFactor_def]
  simp [hlin, mul_assoc]
lemma weierstrassFactor_eq_exp_neg_tail (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (hz1 : z ≠ 1) :
    weierstrassFactor m z = exp (-logTail m z) := by
  unfold weierstrassFactor
  have hz_ne_1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [← exp_log hz_ne_1, ← Complex.exp_add]
  have hsum : log (1 - z) + partialLogSum m z = -logTail m z := by
    have hdecomp := neg_log_one_sub_eq_partialLogSum_add_logTail hz m
    calc
      log (1 - z) + partialLogSum m z
          = log (1 - z) + (partialLogSum m z + logTail m z) - logTail m z := by ring
      _ = log (1 - z) + (-log (1 - z)) - logTail m z := by rw [hdecomp]
      _ = -logTail m z := by ring
  simp [hsum]
theorem weierstrassFactor_sub_one_pow_bound {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassFactor m z - 1‖ ≤ 4 * ‖z‖ ^ (m + 1) := by
  by_cases hm : m = 0
  · subst hm
    have hmain : ‖(1 - z) - 1‖ ≤ 4 * ‖z‖ ^ 1 := by
      have h : (1 - z) - 1 = -z := by ring
      calc
        ‖(1 - z) - 1‖ = ‖-z‖ := by simp [h]
        _ = ‖z‖ := norm_neg z
        _ = ‖z‖ ^ 1 := by simp
        _ ≤ 4 * ‖z‖ ^ 1 := by nlinarith [pow_nonneg (norm_nonneg z) 1]
    simpa [weierstrassFactor] using hmain
  · have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
    by_cases hz1 : z = 1
    · exfalso; rw [hz1] at hz; norm_num at hz
    have h_eq : weierstrassFactor m z = exp (-logTail m z) :=
      weierstrassFactor_eq_exp_neg_tail m hz_lt hz1
    rw [h_eq]
    have h_tail_bound := norm_logTail_le_two_mul_norm_pow hz_lt hz m
    have hw_le_one : ‖-logTail m z‖ ≤ 1 := by
      simp only [norm_neg]
      have : ‖logTail m z‖ ≤ 1 := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have h2 : 2 ≤ m + 1 := by
          exact Nat.succ_le_succ (Nat.succ_le_iff.2 hm_pos)
        have hpow : (‖z‖ ^ (m + 1)) ≤ (‖z‖ ^ 2) := by
          have hz1' : ‖z‖ ≤ 1 := by nlinarith [hz]
          have hz0' : 0 ≤ ‖z‖ := norm_nonneg z
          exact pow_le_pow_of_le_one hz0' hz1' h2
        have hmul : 2 * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ ^ 2 := by gcongr
        have hsq : 2 * ‖z‖ ^ 2 ≤ 1 := by
          have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
          have hz_sq : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz 2
          nlinarith
        exact (h_tail_bound.trans hmul).trans hsq
      linarith
    have h_exp_sub_one : ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖-logTail m z‖ :=
      Complex.norm_exp_sub_one_le hw_le_one
    simp only [norm_neg] at h_exp_sub_one
    calc
      ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖logTail m z‖ := h_exp_sub_one
      _ ≤ 2 * (2 * ‖z‖ ^ (m + 1)) := by gcongr
      _ = 4 * ‖z‖ ^ (m + 1) := by ring
lemma log_norm_weierstrassFactor_ge_log_norm_one_sub_sub (m : ℕ) (z : ℂ) :
    Real.log ‖1 - z‖ - ‖partialLogSum m z‖ ≤ Real.log ‖weierstrassFactor m z‖ := by
  by_cases hz1 : z = (1 : ℂ)
  · subst hz1
    simp [weierstrassFactor]
  set S : ℂ := partialLogSum m z
  have hS : weierstrassFactor m z = (1 - z) * Complex.exp S := by
    simp [weierstrassFactor, S]
  have hnorm_pos : 0 < ‖(1 : ℂ) - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  have hlog :
      Real.log ‖weierstrassFactor m z‖ = Real.log ‖1 - z‖ + S.re := by
    have hne : ‖(1 : ℂ) - z‖ ≠ 0 := ne_of_gt hnorm_pos
    calc
      Real.log ‖weierstrassFactor m z‖
          = Real.log (‖(1 : ℂ) - z‖ * ‖Complex.exp S‖) := by
              simp [hS]
      _ = Real.log ‖(1 : ℂ) - z‖ + Real.log ‖Complex.exp S‖ := by
            simpa using (Real.log_mul hne (ne_of_gt (by simp)))
      _ = Real.log ‖(1 : ℂ) - z‖ + S.re := by
            simp [Complex.norm_exp, Real.log_exp]
      _ = Real.log ‖1 - z‖ + S.re := by simp [sub_eq_add_neg, add_comm]
  have hre : S.re ≥ -‖S‖ := Complex.neg_norm_le_re S
  have : Real.log ‖weierstrassFactor m z‖ ≥ Real.log ‖1 - z‖ - ‖S‖ := by
    linarith [hlog, hre]
  simpa [S] using this
lemma log_norm_weierstrassFactor_ge_neg_two_pow {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (1 / 2 : ℝ)) :
    (-2 : ℝ) * ‖z‖ ^ (m + 1) ≤ Real.log ‖weierstrassFactor m z‖ := by
  have hz_lt : ‖z‖ < (1 : ℝ) := lt_of_le_of_lt hz (by norm_num)
  have hz1 : z ≠ (1 : ℂ) := by
    intro h
    have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by
      simpa [h] using hz
    norm_num at this
  have hEq : weierstrassFactor m z = Complex.exp (-logTail m z) :=
    weierstrassFactor_eq_exp_neg_tail m hz_lt hz1
  have hlog :
      Real.log ‖weierstrassFactor m z‖ = (-logTail m z).re := by
    simp [hEq, Complex.norm_exp, Real.log_exp]
  have hre : (-logTail m z).re ≥ -‖logTail m z‖ := by
    simpa [norm_neg] using Complex.neg_norm_le_re (-logTail m z)
  have htail := norm_logTail_le_two_mul_norm_pow hz_lt hz m
  have : (-logTail m z).re ≥ (-2 : ℝ) * ‖z‖ ^ (m + 1) := by
    calc
      (-logTail m z).re ≥ -‖logTail m z‖ := hre
      _ ≥ (-2 : ℝ) * ‖z‖ ^ (m + 1) := by
            nlinarith [htail]
  simpa [hlog, mul_assoc, mul_left_comm, mul_comm] using this
end Complex
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CanonicalProduct -/
section
noncomputable section
open Filter Topology
namespace Complex
theorem logDeriv_weierstrassFactor_one_div {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w : ℂ => weierstrassFactor 1 (w / a)) z =
      1 / (z - a) + 1 / a := by
  have hE :
      (fun w : ℂ => weierstrassFactor 1 (w / a)) =
        fun w : ℂ => (1 - w / a) * exp (w / a) := by
    ext w
    simp [weierstrassFactor_def, partialLogSum_eq_sum]
  have hf : (1 - z / a) ≠ 0 := by
    intro hzero
    have hdiv : z / a = 1 := by
      exact (sub_eq_zero.mp hzero).symm
    exact hz ((div_eq_one_iff_eq ha).1 hdiv)
  rw [hE, logDeriv_mul z hf (exp_ne_zero (z / a)) (by fun_prop) (by fun_prop)]
  have hleft : logDeriv (fun w : ℂ => 1 - w / a) z = 1 / (z - a) := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => 1 - w / a) z = -(1 / a) := by
      simp [one_div]
    rw [hderiv]
    have haz : -z + a ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr (Ne.symm hz)
    field_simp [ha, sub_ne_zero.mpr hz, haz]
    have haz' : a - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hza : z - a = -(a - z) := by ring
    rw [hza]
    field_simp [haz']
  have hright : logDeriv (fun w : ℂ => exp (w / a)) z = 1 / a := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => exp (w / a)) z =
        exp (z / a) * (1 / a) := by
      simp [one_div]
    rw [hderiv]
    field_simp [exp_ne_zero (z / a)]
  rw [hleft, hright]
end Complex
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorSupport -/
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
lemma divisor_support_inter_compact_finite (f : 𝕜 → E) {U K : Set 𝕜}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite := by
  classical
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hloc :
      ∀ x ∈ K, ∃ V : Set 𝕜, V ∈ 𝓝 x ∧ Set.Finite (V ∩ D.support) := by
    intro x hxK
    rcases D.supportLocallyFiniteWithinDomain x (hKU hxK) with ⟨V, hV, hfin⟩
    exact ⟨V, hV, hfin⟩
  choose V hVnhds hVfin using hloc
  rcases hK.elim_nhds_subcover' (U := fun x hx => V x hx) (hU := fun x hx => hVnhds x hx) with
    ⟨t, ht⟩
  have hsub :
      K ∩ D.support ⊆ ⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support) := by
    intro y hy
    rcases hy with ⟨hyK, hyS⟩
    have hycov : y ∈ ⋃ x ∈ t, V (x : 𝕜) x.2 := ht hyK
    rcases Set.mem_iUnion.1 hycov with ⟨x, hycov'⟩
    rcases Set.mem_iUnion.1 hycov' with ⟨hxT, hyV⟩
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ?_⟩
    exact ⟨hxT, ⟨hyV, hyS⟩⟩
  have hfinU : Set.Finite (⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support)) := by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (hVfin (x : 𝕜) x.2)
  exact hfinU.subset hsub
end MeromorphicOn
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorIndex -/
section
open Set
namespace Complex.Hadamard
def divisorZeroIndex (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f U z))
abbrev divisorZeroIndex₀ (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  {p : divisorZeroIndex f U // p.1 ≠ 0}
abbrev divisorZeroIndex₀_val {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) : ℂ :=
  p.1.1
@[simp]
lemma divisorZeroIndex₀_val_ne_zero {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) :
    divisorZeroIndex₀_val p ≠ 0 := p.2
@[simp]
lemma divisorZeroIndex₀_val_mem_divisor_support {f : ℂ → ℂ} {U : Set ℂ}
    (p : divisorZeroIndex₀ f U) :
    MeromorphicOn.divisor f U (divisorZeroIndex₀_val p) ≠ 0 := by
  have hn :
      Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) ≠ 0 := by
    intro h0
    have q0 : Fin 0 := by
      simpa [divisorZeroIndex₀_val, h0] using p.1.2
    exact Fin.elim0 q0
  intro hdiv
  have : Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) = 0 := by
    simp [hdiv]
  exact hn this
noncomputable def divisorCanonicalProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f U, weierstrassFactor m (z / divisorZeroIndex₀_val p)
@[simp]
lemma divisorCanonicalProduct_zero (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) :
    divisorCanonicalProduct m f U 0 = 1 := by
  simp [divisorCanonicalProduct]
end Complex.Hadamard
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.LocallyUniformLimit -/
section
namespace Complex
section UniformMul
theorem _root_.TendstoUniformlyOn.mul_left_bounded {ι : Type*} {p : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {h : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f p K) (hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C) :
    TendstoUniformlyOn (fun n z => h z * F n z) (fun z => h z * f z) p K := by
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨ε, hεpos, hεu⟩
  rcases hh with ⟨C, hC⟩
  set C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hC' : ∀ z ∈ K, ‖h z‖ ≤ C' := fun z hz => le_trans (hC z hz) (le_max_left _ _)
  have hv : {p : ℂ × ℂ | dist p.1 p.2 < ε / C'} ∈ uniformity ℂ :=
    Metric.mem_uniformity_dist.2 ⟨ε / C', div_pos hεpos hC'pos, fun _ _ hab => hab⟩
  have hF' : ∀ᶠ n in p, ∀ z : ℂ, z ∈ K → dist (f z) (F n z) < ε / C' := hF _ hv
  filter_upwards [hF'] with n hn z hzK
  have hn' : ‖f z - F n z‖ < ε / C' := by simpa [dist_eq_norm] using hn z hzK
  have hle : ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ :=
    mul_le_mul_of_nonneg_right (hC' z hzK) (norm_nonneg _)
  have hlt : C' * ‖f z - F n z‖ < C' * (ε / C') := mul_lt_mul_of_pos_left hn' hC'pos
  have hnorm :
      ‖h z * f z - h z * F n z‖ = ‖h z‖ * ‖f z - F n z‖ := by
    calc
      ‖h z * f z - h z * F n z‖ = ‖h z * (f z - F n z)‖ := by simp [mul_sub]
      _ = ‖h z‖ * ‖f z - F n z‖ := by simp
  have hdist : dist (h z * f z) (h z * F n z) < ε := by
    rw [dist_eq_norm, hnorm]
    have hlt' : ‖h z‖ * ‖f z - F n z‖ < ε := by
      calc
        ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ := hle
        _ < C' * (ε / C') := hlt
        _ = ε := by field_simp [hC'pos.ne']
    exact hlt'
  exact hεu hdist
end UniformMul
end Complex
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence -/
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
lemma finite_divisorZeroIndex₀_subtype_norm_le {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} := by
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hK : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall _ _
  have hpts0 : ((Metric.closedBall (0 : ℂ) B) ∩ D.support).Finite :=
    MeromorphicOn.divisor_support_inter_compact_finite (f := f) (U := U)
      (K := Metric.closedBall (0 : ℂ) B) hK hBU
  set pts : Set ℂ := ((Metric.closedBall (0 : ℂ) B) ∩ D.support) \ {0}
  have hpts : pts.Finite := hpts0.sdiff
  let : Fintype pts := hpts.fintype
  let T : Type := Σ z : pts, Fin (Int.toNat (D z.1))
  have : Finite T := by infer_instance
  let F :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} → T := fun p =>
    ⟨⟨divisorZeroIndex₀_val p.1, by
        have hball : divisorZeroIndex₀_val p.1 ∈ Metric.closedBall (0 : ℂ) B := by
          simpa [Metric.mem_closedBall, dist_zero_right] using p.2
        have hsupport : divisorZeroIndex₀_val p.1 ∈ D.support := by
          have hne_toNat :
              Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1)) ≠ 0 := by
            intro h0
            have hpfin :
                Fin (Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1))) := by
              simpa [D] using p.1.1.2
            have : Fin 0 := by simpa [h0] using hpfin
            exact Fin.elim0 this
          have hne_D : D (divisorZeroIndex₀_val p.1) ≠ 0 := by
            intro hD0
            apply hne_toNat
            simp [D, hD0]
          simp [D, Function.locallyFinsuppWithin.support, Function.support]
        have hne0 : divisorZeroIndex₀_val p.1 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
        exact ⟨⟨hball, hsupport⟩, by simp [Set.mem_singleton_iff]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  have h' := (Sigma.mk.inj_iff.1 hpq)
  have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2
lemma divisorZeroIndex₀_norm_le_finite {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    ({p : divisorZeroIndex₀ f U | ‖divisorZeroIndex₀_val p‖ ≤ B} : Set _).Finite := by
  let s : Set (divisorZeroIndex₀ f U) := {p | ‖divisorZeroIndex₀_val p‖ ≤ B}
  have : Finite (↥s) :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) B hBU
  exact Set.toFinite s
lemma norm_div_le_half_of_norm_le_of_two_mul_lt {z a : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (ha : (2 * R : ℝ) < ‖a‖) :
    ‖z / a‖ ≤ (1 / 2 : ℝ) := by
  have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hR]
  have hinv : ‖a‖⁻¹ < (2 * R)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt h2R_pos ha
  have hmul_le : ‖z‖ * ‖a‖⁻¹ ≤ R * ‖a‖⁻¹ :=
    mul_le_mul_of_nonneg_right hz (inv_nonneg.2 (norm_nonneg a))
  have hmul_lt : R * ‖a‖⁻¹ < R * (2 * R)⁻¹ :=
    mul_lt_mul_of_pos_left hinv hR
  have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
    have hRne : (R : ℝ) ≠ 0 := hR.ne'
    rw [show R * (2 * R)⁻¹ = R / (2 * R) by simp [div_eq_mul_inv]]
    field_simp [hRne]
  have hnorm : ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := by
    simp [div_eq_mul_inv]
  exact le_of_lt <| by
    calc
      ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := hnorm
      _ ≤ R * ‖a‖⁻¹ := hmul_le
      _ < R * (2 * R)⁻¹ := hmul_lt
      _ = (1 / 2 : ℝ) := hRhalf
theorem summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hzle : ‖z‖ ≤ R := le_max_left _ _
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (2 * R) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ))
  have hu : Summable u := h_sum.mul_left (2 * R)
  refine hu.of_norm_bounded_eventually ?_
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
          2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite
        (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  filter_upwards [h_big] with p hp
  let a : ℂ := divisorZeroIndex₀_val p
  have ha0 : a ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hza0 : z - a ≠ 0 := sub_ne_zero.mpr (hz p)
  have hterm : 1 / (z - a) + 1 / a = z / (a * (z - a)) := by
    field_simp [ha0, hza0]
    ring
  have htri : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have hraw : ‖a‖ ≤ ‖z‖ + ‖a - z‖ := by
      have h := norm_add_le z (a - z)
      simpa [a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    simpa [norm_sub_rev] using hraw
  have hza_lower : ‖a‖ / 2 ≤ ‖z - a‖ := by
    nlinarith [htri, hzle, hp]
  have hnorm : ‖1 / (z - a) + 1 / a‖ ≤ (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by
    rw [hterm, norm_div, norm_mul]
    have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hza_norm_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr hza0
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z - a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              field_simp [ha_norm_pos.ne', hza_norm_pos.ne']
      _ ≤ R * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              gcongr
      _ ≤ R * ‖a‖⁻¹ * (2 * ‖a‖⁻¹) := by
              gcongr
              have hhalf_pos : 0 < ‖a‖ / 2 := by positivity
              have hinv : ‖z - a‖⁻¹ ≤ (‖a‖ / 2)⁻¹ := by
                simpa [one_div] using one_div_le_one_div_of_le hhalf_pos hza_lower
              have hhalf_inv : (‖a‖ / 2)⁻¹ = 2 * ‖a‖⁻¹ := by field_simp [ha_norm_pos.ne']
              simpa [hhalf_inv] using hinv
      _ = (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by ring
  simpa [u, a] using hnorm
theorem hasProdUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ)) K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
            Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    have hzle : ‖z‖ ≤ R := hnormK z hzK
    have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      exact norm_div_le_half_of_norm_le_of_two_mul_lt hRpos hzle hp
    have hE :
        ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
      gcongr
    dsimp [g, u]
    nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
      (differentiable_weierstrassFactor m).continuous
    have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
      simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
    have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
      hcontE.comp hdiv
    simpa only [g] using hcont.continuousOn.fun_sub continuous_const.continuousOn
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  simpa [g, divisorCanonicalProduct, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using! hprod
theorem hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (g := divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (s := (Set.univ : Set ℂ)) isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) (K := K) hK h_sum)
theorem differentiableOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn] using
      (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum)
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    have hdiff :
        Differentiable ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
      let F : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
        fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      have hF' : ∀ p ∈ s, Differentiable ℂ (F p) := by
        intro p hp
        have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
          have : Differentiable ℂ (fun z : ℂ => z * ((divisorZeroIndex₀_val p)⁻¹)) :=
            (differentiable_id : Differentiable ℂ (fun z : ℂ => z)).mul_const
              ((divisorZeroIndex₀_val p)⁻¹)
          simp [div_eq_mul_inv]
        exact (differentiable_weierstrassFactor m).comp hdiv
      simpa [F] using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := F) (u := s) hF')
    simpa using hdiff.differentiableOn
  have : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p)
    (hprod_ne : divisorCanonicalProduct 1 f (Set.univ : Set ℂ) z ≠ 0) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p w => weierstrassFactor 1 (w / divisorZeroIndex₀_val p)
  have hf : ∀ p, Φ p z ≠ 0 := by
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    refine weierstrassFactor_ne_zero_of_ne_one 1 ?_
    intro h
    exact hz p ((div_eq_one_iff_eq hp0).1 h)
  have hd : ∀ p, DifferentiableOn ℂ (Φ p) (Set.univ : Set ℂ) := by
    intro p
    have hdiv : Differentiable ℂ (fun w : ℂ => w / divisorZeroIndex₀_val p) := by
      have : Differentiable ℂ (fun w : ℂ => w * ((divisorZeroIndex₀_val p)⁻¹)) :=
        (differentiable_id : Differentiable ℂ (fun w : ℂ => w)).mul_const
          ((divisorZeroIndex₀_val p)⁻¹)
      simp [div_eq_mul_inv]
    exact ((differentiable_weierstrassFactor 1).comp hdiv).differentiableOn
  have hm' : Summable fun p => logDeriv (Φ p) z := by
    have hm :
        Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
      summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq h_sum hz
    refine hm.congr ?_
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    simpa [Φ] using
      (Complex.logDeriv_weierstrassFactor_one_div
        (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)).symm
  have htend : MultipliableLocallyUniformlyOn Φ (Set.univ : Set ℂ) := by
    have hprod := hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
      (m := 1) (f := f) h_sum
    simpa [Φ, divisorCanonicalProduct] using hprod.multipliableLocallyUniformlyOn
  have hnez : (∏' p, Φ p z) ≠ 0 := by
    simpa [Φ, divisorCanonicalProduct] using hprod_ne
  have hlog : logDeriv (∏' p, Φ p ·) z = ∑' p, logDeriv (Φ p) z :=
    logDeriv_tprod_eq_tsum (s := (Set.univ : Set ℂ)) isOpen_univ (by simp)
      hf hd hm' htend hnez
  calc
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z
        = ∑' p, logDeriv (Φ p) z := by
          simpa [Φ, divisorCanonicalProduct] using! hlog
    _ = ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
          refine tsum_congr fun p => ?_
          have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
          simpa [Φ] using
            Complex.logDeriv_weierstrassFactor_one_div
              (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)
end Complex.Hadamard
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber -/
section
noncomputable section
open Set
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma divisor_univ_eq_analyticOrderNatAt_int {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    MeromorphicOn.divisor f (Set.univ : Set ℂ) z = (analyticOrderNatAt f z : ℤ) := by
  have hmero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro w hw
    exact (Differentiable.analyticAt (f := f) hf w).meromorphicAt
  simp only
    [MeromorphicOn.divisor_apply hmero (by simp : z ∈ (Set.univ : Set ℂ)), analyticOrderNatAt]
  have han : AnalyticAt ℂ f z := Differentiable.analyticAt (f := f) hf z
  cases h : analyticOrderAt f z with
  | top =>
      simp [han.meromorphicOrderAt_eq, h]
  | coe n =>
      simp [han.meromorphicOrderAt_eq, h]
theorem divisorZeroIndex₀_fiber_finite (f : ℂ → ℂ) (z₀ : ℂ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} :
      Set _).Finite := by
  have hsub :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} : Set _)
        ⊆ ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
          Set _) := by
    intro p hp
    have : divisorZeroIndex₀_val p = z₀ := hp
    simp [this]
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
        Set _).Finite := by
    have : Metric.closedBall (0 : ℂ) ‖z₀‖ ⊆ (Set.univ : Set ℂ) := by simp
    simpa using (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
      (B := ‖z₀‖) this)
  exact hfin.subset hsub
def divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ) :
    Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
  (divisorZeroIndex₀_fiber_finite (f := f) z₀).toFinset
@[simp]
lemma mem_divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p = z₀ := by
  simp [divisorZeroIndex₀_fiberFinset]
theorem eventually_atTop_subset_fiberFinset
    (f : ℂ → ℂ) (z₀ : ℂ) :
    ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s := by
  refine (Filter.eventually_atTop.2 ?_)
  refine ⟨divisorZeroIndex₀_fiberFinset (f := f) z₀, ?_⟩
  intro s hs
  exact hs
lemma divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
      Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) := by
  let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | divisorZeroIndex₀_val p = z₀}
  have hS : S.Finite := divisorZeroIndex₀_fiber_finite (f := f) z₀
  set n : ℕ := Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀)
  have hcard : Nat.card S = n := by
    classical
    have : Fintype S := hS.fintype
    let e : S ≃ Fin n :=
      { toFun := by
          intro x
          rcases x with ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          simpa [n] using q
        invFun := by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩, hz₀⟩, ?_⟩
          · simpa [n] using q
          · simp [S, divisorZeroIndex₀_val]
        left_inv := by
          rintro ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          (ext; rfl)
        right_inv := by
          intro q
          rfl }
    have h := Nat.card_congr (α := S) (β := Fin n) e
    simpa using (h.trans (by simp))
  have hSncard : S.ncard = n := by
    simpa [Nat.card_coe_set_eq] using hcard
  have hto : hS.toFinset = divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    rfl
  have htoFinset : S.ncard = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    have h' : S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
    simpa [hto] using h'
  exact htoFinset.symm.trans hSncard
lemma divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ := by
  have hdiv :
      MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀ = (analyticOrderNatAt f z₀ : ℤ) :=
    divisor_univ_eq_analyticOrderNatAt_int (f := f) hf z₀
  have htoNat : Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) =
    analyticOrderNatAt f z₀ := by
    simp [hdiv]
  exact (divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f := f) (z₀ := z₀) hz₀).trans htoNat
lemma not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne
    {f : ℂ → ℂ} (z₀ : ℂ) (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p ≠ z₀ := by
  simp [mem_divisorZeroIndex₀_fiberFinset]
end Complex.Hadamard
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorComplement -/
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
noncomputable def divisorComplementFactor
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ then (1 : ℂ)
    else weierstrassFactor m (z / divisorZeroIndex₀_val p)
@[simp]
theorem divisorComplementFactor_eq_one_of_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z = 1 := by
  classical
  simp [divisorComplementFactor, hp]
@[simp]
theorem divisorComplementFactor_eq_weierstrassFactor_of_not_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z =
      weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  simp [divisorComplementFactor, hp]
lemma divisorComplementFactor_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) :
    divisorComplementFactor m f z₀ p z =
      if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  by_cases h : divisorZeroIndex₀_val p = z₀
  · have hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      simpa [mem_divisorZeroIndex₀_fiberFinset] using h
    simp [divisorComplementFactor_eq_one_of_mem, hp, h]
  · have hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      intro hmem
      exact h ((mem_divisorZeroIndex₀_fiberFinset f z₀ p).1 hmem)
    simp [divisorComplementFactor_eq_weierstrassFactor_of_not_mem, hp, h]
noncomputable def divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)
theorem differentiable_weierstrassFactor_divisorZeroIndex₀ (m : ℕ) {f : ℂ → ℂ}
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
  have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
    simp [div_eq_mul_inv]
  exact (differentiable_weierstrassFactor m).comp hdiv
theorem differentiable_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorPartialProduct m f s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  simpa [divisorPartialProduct, Φ] using!
    (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
theorem analyticAt_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    AnalyticAt ℂ (divisorPartialProduct m f s) z₀ :=
  (differentiable_divisorPartialProduct m f s).analyticAt z₀
noncomputable def divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, divisorComplementFactor m f z₀ p z
@[simp]
lemma divisorComplementPartialProduct_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) :
    divisorComplementPartialProduct m f z₀ s z =
      ∏ p ∈ s, if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
        else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  simp [divisorComplementPartialProduct, divisorComplementFactor,
    mem_divisorZeroIndex₀_fiberFinset]
theorem differentiable_divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorComplementPartialProduct m f z₀ s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => divisorComplementFactor m f z₀ p z
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hΦp : Φ p = fun _ => (1 : ℂ) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_one_of_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_const (1 : ℂ)
    · have hΦp : Φ p = fun z => weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_weierstrassFactor_of_not_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  have hEq : (fun z : ℂ => ∏ p ∈ s, Φ p z) =
      divisorComplementPartialProduct m f z₀ s := by
    ext z
    simp [Φ, divisorComplementPartialProduct]
  have : Differentiable ℂ (fun z : ℂ => ∏ p ∈ s, Φ p z) := by
    simpa using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
  simpa [hEq] using this
noncomputable def divisorComplementCanonicalProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), divisorComplementFactor m f z₀ p z
theorem hasProdUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z) (divisorComplementCanonicalProduct m f z₀)
      K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z =>
    divisorComplementFactor m f z₀ p z
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z => term p z - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
          Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      have hu0 : 0 ≤ u p := by
        dsimp [u]
        refine mul_nonneg ?_ ?_
        · nlinarith [pow_nonneg (show 0 ≤ R from le_of_lt hRpos) (m + 1)]
        · exact pow_nonneg (inv_nonneg.2 (norm_nonneg _)) (m + 1)
      simp [g, term, divisorComplementFactor, hval, hu0, sub_eq_add_neg]
    · have hzle : ‖z‖ ≤ R := hnormK z hzK
      have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
        have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
        have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
          simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
        have hmul_le : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          refine mul_le_mul_of_nonneg_right hzle ?_
          exact inv_nonneg.2 (norm_nonneg _)
        have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          mul_lt_mul_of_pos_left hinv hRpos
        have hlt : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          lt_of_le_of_lt hmul_le hmul_lt
        have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
          have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
          have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
          rw [this]
          field_simp [hRne]
        have hnorm : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        have hzlt : ‖z / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
          calc
            ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
            _ < R * (2 * R)⁻¹ := hlt
            _ = (1 / 2 : ℝ) := hRhalf
        exact le_of_lt hzlt
      have hE : ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
            4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
        weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
      have hz_pow : ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
            (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        rw [this]
        have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
            ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
          simp [mul_pow]
        rw [this]
        have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
        gcongr
      dsimp [g, term, u]
      simp [divisorComplementFactor, hpF] at *
      nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      simpa [g, term, divisorComplementFactor, hval, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using
        (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) K)
    · have hvalne : divisorZeroIndex₀_val p ≠ z₀ :=
        (not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne (f := f) z₀ p).1 hpF
      have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
        (differentiable_weierstrassFactor m).continuous
      have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
        simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
      have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
        hcontE.comp hdiv
      have : ContinuousOn (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1) K :=
        (hcont.continuousOn.sub continuous_const.continuousOn)
      simpa [g, term, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset, hvalne] using this
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  have hterm :
      HasProdUniformlyOn (fun p z ↦ term p z) (fun z ↦ ∏' p, term p z) K := by
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hprod
  refine hterm.congr_right ?_
  intro z hz
  simp [term, divisorComplementCanonicalProduct, divisorComplementFactor]
theorem hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z)
      (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => divisorComplementFactor m f z₀ p z)
      (g := divisorComplementCanonicalProduct m f z₀) (s := (Set.univ : Set ℂ))
      isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀)
      (K := K) hK h_sum)
theorem tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
        divisorComplementPartialProduct m f z₀ s)
      (divisorComplementCanonicalProduct m f z₀)
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          divisorComplementFactor m f z₀ p z)
        (divisorComplementCanonicalProduct m f z₀)
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have h :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s,
            if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
            else weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset]
      using hprod
  refine h.congr (G := fun s z => divisorComplementPartialProduct m f z₀ s z) ?_
  intro s z hz
  simp [divisorComplementPartialProduct_def]
theorem differentiableOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ (divisorComplementPartialProduct m f z₀ s) (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    exact (differentiable_divisorComplementPartialProduct m f z₀ s).differentiableOn
  have : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ
lemma divisorPartialProduct_eq_fiber_mul_complement_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ z : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    divisorPartialProduct m f s z =
      divisorPartialProduct m f (divisorZeroIndex₀_fiberFinset (f := f) z₀) z *
        divisorComplementPartialProduct m f z₀ s z := by
  classical
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  let P : divisorZeroIndex₀ f (Set.univ : Set ℂ) → Prop := fun p => p ∈ fiber
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hfilter : s.filter P = fiber := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨hs hp, hp⟩
  have hsplit :
      (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) = ∏ p ∈ s, term p := by
    simpa [term] using
      (Finset.prod_filter_mul_prod_filter_not (s := s) (p := P) (f := term))
  have hP : (∏ p ∈ s with P p, term p) = divisorPartialProduct m f fiber z := by
    have hg : ∀ x ∈ s \ fiber, (if x ∈ fiber then term x else (1 : ℂ)) = 1 := by
      intro x hx
      have hxnot : x ∉ fiber := (Finset.mem_sdiff.mp hx).2
      simp [hxnot]
    have hfg :
        ∀ x ∈ fiber, term x = (if x ∈ fiber then term x else (1 : ℂ)) := by
      intro x hx
      simp [hx]
    have hsub := (Finset.prod_subset_one_on_sdiff (s₁ := fiber) (s₂ := s)
        (f := term) (g := fun x => if x ∈ fiber then term x else (1 : ℂ)) hs hg hfg)
    simpa [divisorPartialProduct, term, P, fiber, Finset.prod_filter] using hsub.symm
  have hnotP : (∏ p ∈ s with ¬ P p, term p) = divisorComplementPartialProduct m f z₀ s z := by
    simp [divisorComplementPartialProduct, divisorComplementFactor, term, P, fiber,
      Finset.prod_filter, mem_divisorZeroIndex₀_fiberFinset]
  have hsplit' : ∏ p ∈ s, term p = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) :=
    hsplit.symm
  calc
    divisorPartialProduct m f s z
        = ∏ p ∈ s, term p := by simp [divisorPartialProduct, term]
    _ = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) := hsplit'
    _ = divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simp [hP, hnotP, fiber]
end Complex.Hadamard
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorPartialProductFactor -/
section
noncomputable section
open Complex Filter Function Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
    (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    analyticOrderAt (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((s.filter (fun p => divisorZeroIndex₀_val p = z₀)).card : ℕ∞) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [analyticOrderAt_eq_zero]
  · intro p s hp hs
    by_cases hEq : divisorZeroIndex₀_val p = z₀
    · have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
      have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card + 1 := by
        simp [hEq, hp, Finset.filter_insert]
      have hfac : analyticOrderAt fac z₀ = (1 : ℕ∞) := by
        simpa [fac, hEq] using
          (analyticOrderAt_weierstrassFactor_div_self (m := m) (a := divisorZeroIndex₀_val p) hp0)
      have hrest : analyticOrderAt rest z₀ = ((s.filter
          (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
        simpa [rest] using hs
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
            (z / divisorZeroIndex₀_val q)) z₀ = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := hmul
        _ = (1 : ℕ∞) + ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hfac, hrest]
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hcard, Nat.add_comm]
    · have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have hfac0 : analyticOrderAt (fun z : ℂ => weierstrassFactor m
          (z / divisorZeroIndex₀_val p)) z₀ = 0 := by
        have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
        have hval : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
          have : (z₀ / divisorZeroIndex₀_val p) ≠ 1 := by
            intro h1
            have : z₀ = divisorZeroIndex₀_val p := by
              have : z₀ = (z₀ / divisorZeroIndex₀_val p) * (divisorZeroIndex₀_val p) := by
                simp [div_eq_mul_inv]
              simpa [h1, div_eq_mul_inv, hp0] using this
            exact hEq (this.symm)
          exact (weierstrassFactor_ne_zero_iff m (z₀ / divisorZeroIndex₀_val p)).2 this
        simpa using (han_fac.analyticOrderAt_eq_zero).2 (by simpa using hval)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card := by
        simp [hEq, Finset.filter_insert]
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
        (z / divisorZeroIndex₀_val q)) z₀
            = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt rest z₀ := by
              calc
                analyticOrderAt (fac * rest) z₀ = analyticOrderAt fac z₀ +
                    analyticOrderAt rest z₀ := hmul
                _ = analyticOrderAt rest z₀ := by
                      have hfac0' : analyticOrderAt fac z₀ = 0 := by
                        simpa [fac] using hfac0
                      simp [hfac0']
        _ = ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa [rest] using hs
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard.symm
theorem analyticOrderAt_partialProduct_eq_fiberCard_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    analyticOrderAt
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  have h :=
    analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
      (m := m) (f := f) (s := s) (z₀ := z₀)
  have hfilter :
      s.filter (fun p => divisorZeroIndex₀_val p = z₀) =
        divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    ext p
    constructor
    · intro hp'
      have hpv : divisorZeroIndex₀_val p = z₀ := (Finset.mem_filter.mp hp').2
      simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv
    · intro hp_fiber
      have hpv : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hp_fiber
      have hps : p ∈ s := hs (by simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv)
      exact Finset.mem_filter.2 ⟨hps, hpv⟩
  simpa [hfilter] using h
theorem exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          =ᶠ[𝓝 z₀]
          fun z : ℂ => (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card • g z := by
  let F : ℂ → ℂ := fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hF_ana : AnalyticAt ℂ F z₀ := by
    simpa [F, divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
  have hOrder :
      analyticOrderAt F z₀ =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simpa [F] using
      (analyticOrderAt_partialProduct_eq_fiberCard_of_subset (m := m)
      (f := f) (z₀ := z₀) (s := s) hs)
  refine (hF_ana.analyticOrderAt_eq_natCast (n := (divisorZeroIndex₀_fiberFinset
    (f := f) z₀).card)).1 ?_
  simp [hOrder]
end Complex.Hadamard
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientConvergence -/
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem tendstoLocallyUniformlyOn_divisorPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  simpa [HasProdLocallyUniformlyOn, divisorPartialProduct] using! hprod
theorem tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) {K : Set ℂ} (hK : IsCompact K) (hKz : ∀ z ∈ K, z ≠ z₀) :
    TendstoUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      K := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_divisorPartialProduct_univ (m := m) (f := f) h_sum).mono
      (by intro z hz; simp)
  have hunif :
      TendstoUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 hloc
  let h : ℂ → ℂ := fun z => ((z - z₀) ^ k)⁻¹
  have hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C := by
    have hcont : ContinuousOn h K := by
      have hpow : ContinuousOn (fun z : ℂ => (z - z₀) ^ k) K := by
        fun_prop
      refine hpow.inv₀ ?_
      intro z hz
      have hz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr (hKz z hz)
      exact pow_ne_zero k hz0
    have hKimg : IsCompact (h '' K) := hK.image_of_continuousOn hcont
    rcases (isBounded_iff_forall_norm_le.1 hKimg.isBounded) with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC (h z) ⟨z, hz, rfl⟩
  have hunif' :=
    (TendstoUniformlyOn.mul_left_bounded (p := (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f
    (Set.univ : Set ℂ)))))
        (K := K)
        (F := fun s z => divisorPartialProduct m f s z)
        (f := fun z => divisorCanonicalProduct m f (Set.univ : Set ℂ) z)
        (h := h)
        hunif hh)
  simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hunif'
theorem tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z
      simp
    simp [hset]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).2 ?_
  intro K hKsub hK
  have hKz : ∀ z ∈ K, z ≠ z₀ := by
    intro z hzK
    have : z ∈ (Set.univ : Set ℂ) \ {z₀} := hKsub hzK
    exact by simpa [Set.mem_sdiff, Set.mem_singleton_iff] using this.2
  exact tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m := m) (f := f) h_sum (z₀ := z₀) (k := k) (hK := hK) hKz
open Filter
theorem exists_ball_eq_divisorCanonicalProduct_div_pow_eq
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ ε > 0, ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧
      u z₀ ≠ 0 ∧
        ∀ z : ℂ, z ∈ Metric.ball z₀ ε → z ≠ z₀ →
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
            (divisorComplementCanonicalProduct m f z₀ z) * u z := by
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  have hfib : ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧
          (fun z : ℂ => divisorPartialProduct m f fiber z) =ᶠ[𝓝 z₀]
            fun z : ℂ => (z - z₀) ^ fiber.card • u z := by
    simpa [fiber, divisorPartialProduct] using
      (exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber (m := m) (f := f) (z₀ := z₀)
        (s := fiber) (by rfl : fiber ⊆ fiber))
  rcases hfib with ⟨u, huA, hu0, huEq⟩
  have hmem : {z : ℂ | divisorPartialProduct m f fiber z =
      (z - z₀) ^ fiber.card • u z} ∈ 𝓝 z₀ := huEq
  rcases Metric.mem_nhds_iff.1 hmem with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, u, huA, hu0, ?_⟩
  have hq :
      TendstoLocallyUniformlyOn (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
        ((Set.univ : Set ℂ) \ {z₀}) :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) (k := fiber.card)
  have hcomp :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
    (z₀ := z₀) h_sum
  intro z hz hzne
  have hz' : z ∈ ((Set.univ : Set ℂ) \ {z₀}) := by
    refine ⟨by simp, ?_⟩
    simpa [Set.mem_singleton_iff] using hzne
  have hF : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card) (Filter.atTop : Filter _)
        (𝓝 ((divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)) :=
    hq.tendsto_at hz'
  have hG0 : Tendsto  (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s z) (Filter.atTop : Filter _)
        (𝓝 (divisorComplementCanonicalProduct m f z₀ z)) :=
    hcomp.tendsto_at (by simp : z ∈ (Set.univ : Set ℂ))
  have hG : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorComplementPartialProduct m f z₀ s z) * u z) (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) :=
    (hG0.mul tendsto_const_nhds)
  have hsub : ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      fiber ⊆ s := eventually_atTop_subset_fiberFinset (f := f) z₀
  have heq_eventually :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
        (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card
          = (divisorComplementPartialProduct m f z₀ s z) * u z := by
    filter_upwards [hsub] with s hs
    have hsplit :
        divisorPartialProduct m f s z =
          divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simpa [fiber] using
        (divisorPartialProduct_eq_fiber_mul_complement_of_subset (m := m) (f := f) (z₀ := z₀)
          (z := z) (s := s) hs)
    have hfibz :
        divisorPartialProduct m f fiber z = (z - z₀) ^ fiber.card • u z := by
      exact hball hz
    have hzpow : (z - z₀) ^ fiber.card ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hzne)
    set a : ℂ := (z - z₀) ^ fiber.card
    have ha : a ≠ 0 := by simpa [a] using hzpow
    set c : ℂ := divisorComplementPartialProduct m f z₀ s z with hc
    rw [hsplit, hfibz, smul_eq_mul]
    calc
      ((a * u z) * c) / a
          = (a * (u z * c)) / a := by simp [mul_assoc]
      _ = u z * c := by
            simpa [mul_assoc] using (mul_div_cancel_left₀ (u z * c) ha)
      _ = c * u z := by ac_rfl
      _ = (divisorComplementPartialProduct m f z₀ s z) * u z := by
            simp [c]
  have hG' :
      Tendsto
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) := by
    have heq' :
        ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
          (divisorComplementPartialProduct m f z₀ s z) * u z
            = (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card := by
      filter_upwards [heq_eventually] with s hs
      exact hs.symm
    exact (hG.congr' heq')
  exact tendsto_nhds_unique hF hG'
theorem bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, BddAbove (norm ∘ (fun z : ℂ =>
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
      ((Metric.ball z₀ r) \ {z₀})) := by
  rcases exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
    (z₀ := z₀) with ⟨ε, hε, u, huA, hu0, hEq⟩
  have huC : ContinuousAt u z₀ := huA.continuousAt
  have hpre : {z : ℂ | ‖u z - u z₀‖ < 1} ∈ 𝓝 z₀ := by
    have : u ⁻¹' Metric.ball (u z₀) (1 : ℝ) ∈ 𝓝 z₀ :=
      huC.preimage_mem_nhds (Metric.ball_mem_nhds (u z₀) (by norm_num))
    simpa [Metric.ball, dist_eq_norm, Set.preimage] using this
  rcases Metric.mem_nhds_iff.1 hpre with ⟨r0, hr0pos, hr0sub⟩
  set r : ℝ := min (ε / 2) r0
  have hrpos : 0 < r := lt_min (by nlinarith [hε]) hr0pos
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by nlinarith [hε])
  have huBound : ∀ z ∈ Metric.ball z₀ r, ‖u z‖ ≤ ‖u z₀‖ + 1 := by
    intro z hz
    have hz0 : z ∈ Metric.ball z₀ r0 := by
      have : r ≤ r0 := min_le_right _ _
      exact Metric.ball_subset_ball this hz
    have hdiff : ‖u z - u z₀‖ < 1 := hr0sub hz0
    have htri : ‖u z‖ ≤ ‖u z - u z₀‖ + ‖u z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        (norm_add_le (u z - u z₀) (u z₀))
    have : ‖u z‖ ≤ 1 + ‖u z₀‖ := le_trans htri (by nlinarith [le_of_lt hdiff])
    nlinarith [this]
  have hdiffC :
      DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcontC : ContinuousOn (divisorComplementCanonicalProduct m f z₀) (Metric.closedBall z₀ r) :=
    (hdiffC.continuousOn).mono (by intro z hz; simp)
  have hK : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall _ _
  rcases (isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn hcontC).isBounded) with ⟨C, hC⟩
  refine ⟨r, hrpos, ⟨C * (‖u z₀‖ + 1), ?_⟩⟩
  rintro _ ⟨z, hzset, rfl⟩
  rcases hzset with ⟨hzr, hzne⟩
  have hz_in_ε : z ∈ Metric.ball z₀ ε := Metric.ball_subset_ball hr_lt_ε.le hzr
  have hz_ne : z ≠ z₀ := by simpa [Set.mem_singleton_iff] using hzne
  have hq :
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
        = divisorComplementCanonicalProduct m f z₀ z * u z :=
    hEq z hz_in_ε hz_ne
  have hCz : ‖divisorComplementCanonicalProduct m f z₀ z‖ ≤ C := by
    have hzK : z ∈ Metric.closedBall z₀ r := Metric.mem_closedBall.2 (le_of_lt hzr)
    exact hC _ ⟨z, hzK, rfl⟩
  have huZ : ‖u z‖ ≤ ‖u z₀‖ + 1 := huBound z hzr
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) hCz
  have hmul : ‖divisorComplementCanonicalProduct m f z₀ z * u z‖ ≤ C * (‖u z₀‖ + 1) := by
    calc
      ‖divisorComplementCanonicalProduct m f z₀ z * u z‖
          = ‖divisorComplementCanonicalProduct m f z₀ z‖ * ‖u z‖ := by simp
      _ ≤ C * (‖u z₀‖ + 1) := by
            exact mul_le_mul hCz huZ (norm_nonneg _) hCnonneg
  simpa [Function.comp, hq] using hmul
theorem divisorComplementCanonicalProduct_ne_zero_at
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z₀ / divisorZeroIndex₀_val p)
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ := fun p => Φ p - 1
  have hΦ_ne : ∀ p, Φ p ≠ 0 := by
    intro p
    by_cases hp : divisorZeroIndex₀_val p = z₀
    · simp [Φ, hp]
    · have hval : divisorZeroIndex₀_val p ≠ z₀ := hp
      have hz : z₀ / divisorZeroIndex₀_val p ≠ (1 : ℂ) := by
        intro h
        by_cases hp0 : divisorZeroIndex₀_val p = 0
        · have : z₀ / divisorZeroIndex₀_val p = (0 : ℂ) := by simp [hp0]
          have h01 := h
          rw [this] at h01
          exact (show False from (by simpa using (show (0 : ℂ) ≠ (1 : ℂ) from by simp) h01))
        · have : z₀ = divisorZeroIndex₀_val p := (div_eq_one_iff_eq hp0).1 h
          exact hval this.symm
      have hE : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
        intro h0
        have : z₀ / divisorZeroIndex₀_val p = (1 : ℂ) :=
          (weierstrassFactor_eq_zero_iff (m := m) (z := z₀ / divisorZeroIndex₀_val p)).1 h0
        exact hz this
      simp [Φ, hp, hE]
  have hz0_le : ‖z₀‖ ≤ max ‖z₀‖ 1 := le_max_left _ _
  set R : ℝ := max ‖z₀‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin : ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
        2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ‖a p‖ ≤ u p := by
    filter_upwards [h_big] with p hp
    have ha_pos : 0 < ‖divisorZeroIndex₀_val p‖ := lt_trans (by nlinarith [hRpos]) hp
    have hz_div : ‖z₀ / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
      have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
        simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
      have hmul_le : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (norm_nonneg _))
        exact hz0_le
      have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        mul_lt_mul_of_pos_left hinv hRpos
      have hlt : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        lt_of_le_of_lt hmul_le hmul_lt
      have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
        have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
        have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
        rw [this]
        field_simp [hRne]
      have hnorm : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      have hzlt : ‖z₀ / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
        calc
          ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
          _ < R * (2 * R)⁻¹ := hlt
          _ = (1 / 2 : ℝ) := hRhalf
      exact le_of_lt hzlt
    have hE :
        ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z₀ / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z₀‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z₀‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z₀) hz0_le (m + 1)
      gcongr
    have hp_ne : divisorZeroIndex₀_val p ≠ z₀ := by
      intro h
      have : ‖divisorZeroIndex₀_val p‖ ≤ R := by
        simp [h, R]
      exact (not_lt_of_ge this) (lt_trans (by nlinarith [hRpos]) hp)
    have ha : ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := by
      simp [a, Φ, hp_ne, sub_eq_add_neg]
    calc
      ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := ha
      _ ≤ 4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) := by
            simpa [sub_eq_add_neg, add_comm] using hE
      _ ≤ 4 * (R ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) := by
            gcongr
      _ = u p := by
            simp [u, mul_assoc, mul_comm]
  have hsum_norm : Summable (fun p => ‖a p‖) := by
    refine (Summable.of_norm_bounded_eventually (E := ℝ) (f := fun p => ‖a p‖) (g := u) hu ?_)
    filter_upwards [hBound] with p hp
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (a p))] using hp
  have htprod_ne :
      (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (R := ℂ) (f := a) (hf := fun p => by
      simpa [a, Φ, add_sub_cancel] using hΦ_ne p) hsum_norm
  have : (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) =
      divisorComplementCanonicalProduct m f z₀ z₀ := by
    simp [a, Φ, divisorComplementCanonicalProduct, divisorComplementFactor_def]
  exact by
    intro h0
    exact htprod_ne (by simpa [this] using h0)
end Complex.Hadamard
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientRemovable -/
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem differentiableOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (k : ℕ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    DifferentiableOn ℂ (fun z : ℂ => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hdiff_prod : DifferentiableOn ℂ (divisorPartialProduct m f s) (Set.univ : Set ℂ) := by
    exact (differentiable_divisorPartialProduct m f s).differentiableOn
  have hdiff_den : DifferentiableOn ℂ (fun z : ℂ => (z - z₀) ^ k) ((Set.univ : Set ℂ) \ {z₀}) := by
    have : Differentiable ℂ (fun z : ℂ => (z - z₀) ^ k) := by
      fun_prop
    exact this.differentiableOn
  by_cases hk : k = 0
  · subst hk
    simpa [pow_zero] using! (hdiff_prod.mono (by intro z hz; exact hz.1))
  · have hne : ∀ z ∈ ((Set.univ : Set ℂ) \ {z₀}), (fun z : ℂ => (z - z₀) ^ k) z ≠ 0 := by
      intro z hz
      have hz' : z ≠ z₀ := by
        simpa [Set.mem_sdiff, Set.mem_singleton_iff] using hz.2
      exact pow_ne_zero _ (sub_ne_zero.mpr hz')
    have hdiff_inv :
        DifferentiableOn ℂ (fun z : ℂ => ((z - z₀) ^ k)⁻¹) ((Set.univ : Set ℂ) \ {z₀}) :=
      hdiff_den.inv hne
    simpa [div_eq_mul_inv] using! (hdiff_prod.mono (by intro z hz; exact hz.1)).mul hdiff_inv
theorem differentiableOn_divisorCanonicalProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) : DifferentiableOn ℂ
      (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z; simp
    simp [hset]
  have hconv :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) h_sum (z₀ := z₀) (k := k)
  refine hconv.differentiableOn ?_ hopen
  refine Filter.Eventually.of_forall ?_
  intro s
  exact differentiableOn_divisorPartialProduct_div_pow_sub (m := m) (f := f) (z₀ := z₀) (k := k) s
theorem differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, DifferentiableOn ℂ (Function.update
          (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
            (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
          (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
                (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
        (Metric.ball z₀ r) := by
  rcases bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall (m := m) (f := f)
      (h_sum := h_sum) (z₀ := z₀) with ⟨r, hrpos, hbdd⟩
  refine ⟨r, hrpos, ?_⟩
  have hnhds : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hrpos
  have hdiff : DifferentiableOn ℂ (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      ((Metric.ball z₀ r) \ {z₀}) := by
    have hglob :=
      differentiableOn_divisorCanonicalProduct_div_pow_sub
        (m := m) (f := f) h_sum (z₀ := z₀)
        (k := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
    refine hglob.mono ?_
    intro z hz
    exact ⟨by simp, hz.2⟩
  have hb : BddAbove (norm ∘ (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
      (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
    ((Metric.ball z₀ r) \ {z₀})) := hbdd
  simpa using
    (Complex.differentiableOn_update_limUnder_of_bddAbove (f := fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      (s := Metric.ball z₀ r) (c := z₀) hnhds hdiff hb)
theorem analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : AnalyticAt ℂ (Function.update (fun z : ℂ =>
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
        (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
      z₀ := by
  rcases
      differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) h_sum (z₀ := z₀) with ⟨r, hrpos, hdiff⟩
  let g : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  have hcont : ContinuousAt g z₀ :=
    (hdiff.differentiableAt (Metric.ball_mem_nhds z₀ hrpos)).continuousAt
  have hd :
      ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ g z := by
    have hballWithin : Metric.ball z₀ r ∈ 𝓝[≠] z₀ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_
      refine ⟨Metric.ball z₀ r, Metric.ball_mem_nhds z₀ hrpos, ?_⟩
      intro z hz
      exact hz.1
    filter_upwards [hballWithin] with z hz
    exact (hdiff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  simpa [g] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hcont
theorem exists_analyticAt_divisorCanonicalProduct_quotient
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ q : ℂ → ℂ,
      AnalyticAt ℂ q z₀ ∧
        q z₀ =
          limUnder (𝓝[≠] z₀) (fun z : ℂ =>
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ∧
        ∀ z : ℂ, z ≠ z₀ →
          q z =
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  let q : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using
      analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀)
  · simp [q]
  · intro z hz
    simp [q, Function.update_of_ne hz]
theorem analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  set k : ℕ := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  let q0 : ℂ → ℂ := fun z => F z / (z - z₀) ^ k
  rcases exists_analyticAt_divisorCanonicalProduct_quotient
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) with
    ⟨q, hqA, hq_self, hq_ne⟩
  have hdiff_univ : DifferentiableOn ℂ F (Set.univ : Set ℂ) :=
    differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have han : AnalyticAt ℂ F z₀ := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro z
    have : DifferentiableWithinAt ℂ F (Set.univ : Set ℂ) z := hdiff_univ z (by simp)
    exact this.differentiableAt (by simp)
  rcases
      exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
    with ⟨ε, hε, u, huA, hu0, hEq⟩
  let g : ℂ → ℂ := fun z => (divisorComplementCanonicalProduct m f z₀ z) * u z
  have hcompDiff : DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcompCont : ContinuousAt (divisorComplementCanonicalProduct m f z₀) z₀ :=
    (hcompDiff z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hgCont : ContinuousAt g z₀ := (hcompCont.mul huA.continuousAt)
  have hg0 : g z₀ ≠ 0 := by
    have hcomp0 : divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 :=
      divisorComplementCanonicalProduct_ne_zero_at (m := m) (f := f) (z₀ := z₀) h_sum
    exact mul_ne_zero hcomp0 hu0
  have hne_mem : ∀ᶠ z in 𝓝[≠] z₀, z ∈ (({z₀} : Set ℂ)ᶜ) :=
    Filter.eventually_of_mem
      (self_mem_nhdsWithin : (({z₀} : Set ℂ)ᶜ) ∈ 𝓝[≠] z₀) (fun _ hz => hz)
  have hne : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := by
    filter_upwards [hne_mem] with z hz
    simpa [Set.mem_compl_singleton_iff] using hz
  have ht_q0 : Tendsto q0 (𝓝[≠] z₀) (𝓝 (g z₀)) := by
    have hball : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε :=
      Filter.eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hε)) (fun _ hz => hz)
    have heq : q0 =ᶠ[𝓝[≠] z₀] g := by
      filter_upwards [hball, hne] with z hz hzne
      have hq := hEq z hz hzne
      simpa [q0, F, k, g, smul_eq_mul] using hq
    exact (hgCont.continuousWithinAt.tendsto.congr' heq.symm)
  have hlim : limUnder (𝓝[≠] z₀) q0 = g z₀ := ht_q0.limUnder_eq
  have hq0 : q z₀ ≠ 0 := by
    have hq_self' : q z₀ = limUnder (𝓝[≠] z₀) q0 := by
      simpa [q0, F, k] using hq_self
    have : q z₀ = g z₀ := hq_self'.trans hlim
    exact this.symm ▸ hg0
  have heq_punct : (fun z : ℂ => F z) =ᶠ[𝓝[≠] z₀] fun z : ℂ => (z - z₀) ^ k • q z := by
    filter_upwards [hne] with z hz
    have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz
    have hmul : (z - z₀) ^ k * q0 z = F z := by
      calc
        (z - z₀) ^ k * q0 z
            = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                simp [q0, div_eq_mul_inv, mul_assoc]
        _ = F z := by
              simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
    have : F z = (z - z₀) ^ k * q z := by
      calc
        F z = (z - z₀) ^ k * q0 z := hmul.symm
        _ = (z - z₀) ^ k * q z := by simp [hq]
    simpa [smul_eq_mul] using this
  have hcontF : ContinuousAt F z₀ :=
    (hdiff_univ z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hcontq : ContinuousAt q z₀ := hqA.continuousAt
  have h_at_z0 : F z₀ = (z₀ - z₀) ^ k • q z₀ := by
    have ht1 : Tendsto F (𝓝[≠] z₀) (𝓝 (F z₀)) := hcontF.continuousWithinAt.tendsto
    have hpow :
        Tendsto (fun z : ℂ => (z - z₀) ^ k) (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k)) :=
      ((continuousAt_id.sub continuousAt_const).pow k).continuousWithinAt.tendsto
    have ht2 :
        Tendsto (fun z : ℂ => (z - z₀) ^ k • q z) (𝓝[≠] z₀)
          (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      hpow.mul (hcontq.continuousWithinAt.tendsto)
    have ht2' : Tendsto F (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      ht2.congr' heq_punct.symm
    exact tendsto_nhds_unique ht1 ht2'
  have hfac : ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ k • q z := by
    have hball1 : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by norm_num)
    have hball1' : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ 1 :=
      Filter.eventually_of_mem hball1 (fun _ hz => hz)
    filter_upwards [hball1'] with z _hz
    by_cases hz0 : z = z₀
    · subst hz0
      simpa using h_at_z0
    · have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz0)
      have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz0
      have hmul : (z - z₀) ^ k * q0 z = F z := by
        calc
          (z - z₀) ^ k * q0 z
              = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                  simp [q0, div_eq_mul_inv, mul_assoc]
          _ = F z := by
                simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
      have : F z = (z - z₀) ^ k * q z := by
        calc
          F z = (z - z₀) ^ k * q0 z := hmul.symm
          _ = (z - z₀) ^ k * q z := by simp [hq]
      simpa [smul_eq_mul] using this
  have hk' : analyticOrderAt F z₀ = k :=
    (han.analyticOrderAt_eq_natCast (n := k)).2 ⟨q, hqA, hq0, hfac⟩
  have hkNat : analyticOrderNatAt F z₀ = k := by
    simp [analyticOrderNatAt, hk']
  simpa [F, k] using hkNat
theorem analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      analyticOrderNatAt f z₀ := by
  have hcp :
      analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
        (divisorZeroIndex₀_fiberFinset (f := f) z₀).card :=
    analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
  have hfib :
      (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ :=
    divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt (hf := hf) (z₀ := z₀) hz₀
  simpa [hfib] using hcp
end Complex.Hadamard
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor -/
section
namespace Complex.Hadamard
open scoped Topology
open Set
lemma analyticOrderAt_ne_top_of_exists_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
  rcases hnot with ⟨z1, hz1⟩
  have hf_an : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := by
    intro z hz
    exact (Differentiable.analyticAt (f := f) hf z)
  have hz1_not_top : analyticOrderAt f z1 ≠ ⊤ := by
    have : analyticOrderAt f z1 = 0 :=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 hz1
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf := hf_an)
    (U := (Set.univ : Set ℂ)) (x := z1) (y := z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) hz1_not_top
lemma no_zero_on_sphere_of_forall_val_norm_ne
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    {B r : ℝ} (hrpos : 0 < r) (hBr : r ≤ B) (hr_not : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      ‖divisorZeroIndex₀_val p‖ ≤ B → r ≠ ‖divisorZeroIndex₀_val p‖) :
    ∀ u : ℂ, ‖u‖ = r → f u ≠ 0 := by
  intro u hur
  have hu0 : u ≠ 0 := by
    intro hu0
    subst hu0
    have : (0 : ℝ) = r := by simpa using hur
    exact (ne_of_gt hrpos) this.symm
  intro hfu0
  have hnotTop : analyticOrderAt f u ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (f := f) hf hnot u
  have hord_ne0 : analyticOrderNatAt f u ≠ 0 := by
    intro h0
    have hEN : (analyticOrderNatAt f u : ENat) = 0 := by simp [h0]
    have hAt0 : analyticOrderAt f u = 0 := by
      have hcast : (analyticOrderNatAt f u : ENat) = analyticOrderAt f u :=
        Nat.cast_analyticOrderNatAt (f := f) (z₀ := u) hnotTop
      simpa [hcast] using hEN
    have han : AnalyticAt ℂ f u := Differentiable.analyticAt (f := f) hf u
    exact ((han.analyticOrderAt_eq_zero).1 hAt0) hfu0
  have hcard_pos : 0 < (divisorZeroIndex₀_fiberFinset (f := f) u).card := by
    have hcard :=
      divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt (hf := hf) (z₀ := u) hu0
    have : 0 < analyticOrderNatAt f u := Nat.pos_of_ne_zero hord_ne0
    simpa [hcard] using this
  rcases Finset.card_pos.mp hcard_pos with ⟨p, hp⟩
  have hpval : divisorZeroIndex₀_val p = u :=
    (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := u) p).1 hp
  have hpB : ‖divisorZeroIndex₀_val p‖ ≤ B := by
    have : ‖divisorZeroIndex₀_val p‖ = r := by simp [hpval, hur]
    simpa [this] using hBr
  have : r ≠ ‖divisorZeroIndex₀_val p‖ := hr_not p hpB
  exact this (by simp [hpval, hur])
theorem analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hNat :
      analyticOrderNatAt F z₀ = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    simpa [F] using
      (analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀))
  have hdiffOn : DifferentiableOn ℂ F (Set.univ : Set ℂ) := by
    simpa [F] using differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hdiff : Differentiable ℂ F := by
    intro z
    exact (hdiffOn z (by simp)).differentiableAt (by simp)
  have hnotTop : analyticOrderAt F z₀ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hdiff)
      ⟨0, by simp [F, divisorCanonicalProduct_zero]⟩ z₀
  have hcast : (analyticOrderNatAt F z₀ : ℕ∞) = analyticOrderAt F z₀ :=
    Nat.cast_analyticOrderNatAt (f := F) (z₀ := z₀) hnotTop
  have hNatCast :
      (analyticOrderNatAt F z₀ : ℕ∞) =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simp [hNat]
  simpa [F, hcast] using hNatCast
theorem divisorCanonicalProduct_ne_zero_of_forall_ne
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    {z : ℂ} (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) z ≠ 0 := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hfiber_empty : divisorZeroIndex₀_fiberFinset (f := f) z = ∅ := by
    ext p
    constructor
    · intro hp
      exact False.elim (hz p ((mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z) p).1 hp).symm)
    · intro hp
      simp at hp
  have horder :
      analyticOrderAt F z = (0 : ℕ∞) := by
    have h :=
      analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z)
    simpa [F, hfiber_empty] using h
  have han : AnalyticAt ℂ F z := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro w
    exact (((differentiableOn_divisorCanonicalProduct_univ m f h_sum) w
      (by simp)).differentiableAt (by simp))
  exact (han.analyticOrderAt_eq_zero).1 horder
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
  logDeriv_divisorCanonicalProduct_one_eq_tsum h_sum hz
    (divisorCanonicalProduct_ne_zero_of_forall_ne 1 f h_sum hz)
end Hadamard
end Complex
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization -/
section
namespace Complex.Hadamard
open Filter Topology Set Complex
open scoped BigOperators Topology
noncomputable def hadamardDenom (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ (analyticOrderNatAt f 0) * divisorCanonicalProduct m f (Set.univ : Set ℂ) z
theorem differentiable_divisorCanonicalProduct_univ (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
  intro z
  have hdiffOn :
      DifferentiableOn ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) :=
    differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  exact (hdiffOn z (by simp)).differentiableAt (by simp)
theorem analyticAt_divisorCanonicalProduct_univ (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
  (differentiable_divisorCanonicalProduct_univ m f h_sum).analyticAt z
theorem differentiable_hadamardDenom (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (hadamardDenom m f) := by
  have hcprod : Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
    exact differentiable_divisorCanonicalProduct_univ m f h_sum
  simpa [hadamardDenom] using! (differentiable_id.pow (analyticOrderNatAt f 0)).mul hcprod
theorem hadamardDenom_ne_zero_at {m : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) {z : ℂ} (hz : f z ≠ 0) : hadamardDenom m f z ≠ 0 := by
  have hf_not_top : ∀ w : ℂ, analyticOrderAt f w ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hf) hnot
  have han_f : AnalyticAt ℂ f z := hf.analyticAt z
  have horder_f : analyticOrderNatAt f z = 0 := by
    have : analyticOrderAt f z = 0 := (han_f.analyticOrderAt_eq_zero).2 hz
    have hcast : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z :=
      Nat.cast_analyticOrderNatAt (f := f) (z₀ := z) (hf_not_top z)
    have : (analyticOrderNatAt f z : ℕ∞) = 0 := by simp [hcast, this]
    exact_mod_cast this
  have han_cprod : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
    exact analyticAt_divisorCanonicalProduct_univ m f h_sum z
  by_cases hz0 : z = 0
  · subst hz0
    have hord0 : analyticOrderNatAt f 0 = 0 := by simpa using horder_f
    simp [hadamardDenom, hord0, divisorCanonicalProduct_zero]
  · have hp : z ^ (analyticOrderNatAt f 0) ≠ 0 := pow_ne_zero _ hz0
    have hcprod_order :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z = 0 := by
      simpa [horder_f] using
        (analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt (m := m) (hf := hf)
          (h_sum := h_sum) (z₀ := z) hz0)
    have hcprod_ne : divisorCanonicalProduct m f (Set.univ : Set ℂ) z ≠ 0 := by
      have hcprod_entire :
          Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
        exact differentiable_divisorCanonicalProduct_univ m f h_sum
      have hcprod_not_top :
          analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (hf := hcprod_entire)
          ⟨0, by simp [divisorCanonicalProduct_zero]⟩ z
      have hcprod_cast :
          (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z : ℕ∞) =
            analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
        Nat.cast_analyticOrderNatAt
          (f := divisorCanonicalProduct m f (Set.univ : Set ℂ)) (z₀ := z) hcprod_not_top
      have : analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z = 0 := by
        have :
            (analyticOrderNatAt
              (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z : ℕ∞) = 0 := by
          exact_mod_cast hcprod_order
        simp [hcprod_cast] at this
        simpa using this
      exact (han_cprod.analyticOrderAt_eq_zero).1 this
    exact mul_ne_zero hp hcprod_ne
lemma analyticOrderNatAt_divisorCanonicalProduct_zero
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 := by
  have hcprod_entire :
      Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
    exact differentiable_divisorCanonicalProduct_univ m f h_sum
  have hcprod_not_top :
      analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hcprod_entire)
      ⟨0, by simp [divisorCanonicalProduct_zero]⟩ 0
  have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 :=
    hcprod_entire.analyticAt 0
  have hcprod0 : divisorCanonicalProduct m f (Set.univ : Set ℂ) 0 ≠ 0 := by
    simp [divisorCanonicalProduct_zero]
  have : analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 :=
    (hcprodA.analyticOrderAt_eq_zero).2 hcprod0
  have hcast :
      (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 :=
    Nat.cast_analyticOrderNatAt
      (f := divisorCanonicalProduct m f (Set.univ : Set ℂ)) (z₀ := (0 : ℂ)) hcprod_not_top
  have :
      (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        0 := by
    simp [hcast, this]
  exact_mod_cast this
theorem analyticOrderNatAt_hadamardDenom_eq
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    analyticOrderNatAt (hadamardDenom m f) z = analyticOrderNatAt f z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hpowA : AnalyticAt ℂ (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have hpow_not_top :
        analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := (differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ 0
    have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 := by
      exact analyticAt_divisorCanonicalProduct_univ m f h_sum 0
    have hcprod0 :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 :=
      analyticOrderNatAt_divisorCanonicalProduct_zero (m := m) (f := f) h_sum
    have hid0 : analyticOrderNatAt (fun z : ℂ => z) 0 = 1 := by
      have hid_entire : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
      have hdiv :
          (MeromorphicOn.divisor (fun z : ℂ => z) (Set.univ : Set ℂ)) 0 =
            (analyticOrderNatAt (fun z : ℂ => z) 0 : ℤ) := by
        simpa using
          (divisor_univ_eq_analyticOrderNatAt_int
            (f := fun z : ℂ => z) hid_entire 0)
      have hdiv1 : (MeromorphicOn.divisor (fun z : ℂ => z) (Set.univ : Set ℂ)) 0 = 1 := by
        simpa using
          (MeromorphicOn.divisor_sub_const_self (z₀ := (0 : ℂ))
            (U := (Set.univ : Set ℂ)) (by simp))
      have : (analyticOrderNatAt (fun z : ℂ => z) 0 : ℤ) = 1 := by
        simpa [hdiv] using hdiv1
      exact_mod_cast this
    have hpow0 :
        analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 =
          analyticOrderNatAt f 0 := by
      have hidA : AnalyticAt ℂ (fun z : ℂ => z) 0 := by
        simpa [id] using! (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0)
      simpa [hid0] using! (analyticOrderNatAt_pow (hf := hidA) (n := analyticOrderNatAt f 0))
    have hmul :
        analyticOrderNatAt (hadamardDenom m f) 0 =
          analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 +
            analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 := by
      have hcprod_not_top' :
          analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero
          (hf := differentiable_divisorCanonicalProduct_univ m f h_sum)
          ⟨0, by simp [divisorCanonicalProduct_zero]⟩ 0
      simpa [hadamardDenom] using!
        analyticOrderNatAt_mul (hf := hpowA) (hg := hcprodA)
          (hf' := hpow_not_top) (hg' := hcprod_not_top')
    simp [hmul, hpow0, hcprod0]
  · have hpowA : AnalyticAt ℂ (fun z : ℂ => z ^ analyticOrderNatAt f 0) z := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have hpow_not_top :
        analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := (differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ z
    have hpow0 : analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z = 0 := by
      have hz' : (fun z : ℂ => z ^ analyticOrderNatAt f 0) z ≠ 0 := by
        simp [hz0]
      have : analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z = 0 :=
        ((hpowA).analyticOrderAt_eq_zero).2 hz'
      have hcast : (analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z : ℕ∞) =
          analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z :=
        Nat.cast_analyticOrderNatAt
          (f := fun z : ℂ => z ^ analyticOrderNatAt f 0) (z₀ := z) hpow_not_top
      have : (analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z : ℕ∞) = 0 := by
        simp [hcast, this]
      exact_mod_cast this
    have hcprod_eq :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z =
          analyticOrderNatAt f z :=
      analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt
        (m := m) (hf := hf) (h_sum := h_sum) (z₀ := z) hz0
    have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
      exact analyticAt_divisorCanonicalProduct_univ m f h_sum z
    have hcprod_not_top :
        analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := differentiable_divisorCanonicalProduct_univ m f h_sum)
        ⟨0, by simp [divisorCanonicalProduct_zero]⟩ z
    have hmul :
        analyticOrderNatAt (hadamardDenom m f) z =
          analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z +
            analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
      simpa [hadamardDenom] using!
        analyticOrderNatAt_mul (hf := hpowA) (hg := hcprodA)
          (hf' := hpow_not_top) (hg' := hcprod_not_top)
    simp [hmul, hpow0, hcprod_eq]
theorem divisor_hadamardDenom_eq
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) := by
  ext z
  have hden_entire : Differentiable ℂ (hadamardDenom m f) :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hf_entire : Differentiable ℂ f := hf
  have hden :
      (MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt (hadamardDenom m f) z : ℤ) := by
    simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := hadamardDenom m f) hden_entire z)
  have hfz :
      (MeromorphicOn.divisor f (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt f z : ℤ) := by
    simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := f) hf_entire z)
  simp [hden, hfz, analyticOrderNatAt_hadamardDenom_eq (m := m) (hf := hf) (h_sum := h_sum) z]
theorem divisor_hadamardQuotient_eq_zero
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) (Set.univ : Set ℂ) = 0 := by
  have hf_mero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hden_entire : Differentiable ℂ (hadamardDenom m f) :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hden_mero : MeromorphicOn (hadamardDenom m f) (Set.univ : Set ℂ) := by
    intro z hz
    exact (hden_entire.analyticAt z).meromorphicAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : hadamardDenom m f z1 ≠ 0 :=
    hadamardDenom_ne_zero_at (m := m) (f := f) hf ⟨z1, hz1⟩ h_sum hz1
  have hf_order_ne_top : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt f z ≠ ⊤ := by
    intro z hzU
    have hz1_ne_top : meromorphicOrderAt f z1 ≠ ⊤ := by
      have hfAt : MeromorphicAt f z1 := hf_mero z1 (by simp)
      have hcont : ContinuousAt f z1 := (hf.differentiableAt).continuousAt
      have hne_nhds : ∀ᶠ w in 𝓝 z1, f w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hz1
      have hne_nhdsNE : ∀ᶠ w in 𝓝[≠] z1, f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hfAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hf_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hden_order_ne_top :
      ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt (hadamardDenom m f) z ≠ ⊤ := by
    intro z hzU
    have hz1_ne_top : meromorphicOrderAt (hadamardDenom m f) z1 ≠ ⊤ := by
      have hdenAt : MeromorphicAt (hadamardDenom m f) z1 := hden_mero z1 (by simp)
      have hcont : ContinuousAt (hadamardDenom m f) z1 :=
        (hden_entire.differentiableAt).continuousAt
      have hne_nhds : ∀ᶠ w in 𝓝 z1, hadamardDenom m f w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hden1
      have hne_nhdsNE : ∀ᶠ w in 𝓝[≠] z1, hadamardDenom m f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hdenAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hden_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hinv_order_ne_top :
      ∀ z ∈ (Set.univ : Set ℂ),
        meromorphicOrderAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z ≠ ⊤ := by
    intro z hzU
    have hinv_mero :
        MeromorphicOn (fun z : ℂ => (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) :=
      hden_mero.inv
    have hz1_ne_top :
        meromorphicOrderAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 ≠ ⊤ := by
      have hinvAt : MeromorphicAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 :=
        hinv_mero z1 (by simp)
      have hcont_denom : ContinuousAt (hadamardDenom m f) z1 :=
        (hden_entire.differentiableAt).continuousAt
      have hcont : ContinuousAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 :=
        hcont_denom.inv₀ hden1
      have hinv1 : (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 ≠ 0 := by
        simpa using inv_ne_zero hden1
      have hne_nhds :
          ∀ᶠ w in 𝓝 z1, (fun z : ℂ => (hadamardDenom m f z)⁻¹) w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hinv1
      have hne_nhdsNE :
          ∀ᶠ w in 𝓝[≠] z1, (fun z : ℂ => (hadamardDenom m f z)⁻¹) w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hinvAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hinv_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hdiv_denom : MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) :=
    divisor_hadamardDenom_eq (m := m) (hf := hf) (h_sum := h_sum)
  calc
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) (Set.univ : Set ℂ)
        = MeromorphicOn.divisor
            (fun z : ℂ => f z * (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) := by
            simp [div_eq_mul_inv]
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) +
          MeromorphicOn.divisor (fun z : ℂ => (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) := by
          simpa using (MeromorphicOn.divisor_fun_mul (U := (Set.univ : Set ℂ))
            (f₁ := f) (f₂ := fun z => (hadamardDenom m f z)⁻¹) hf_mero (hden_mero.inv)
            hf_order_ne_top hinv_order_ne_top)
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) -
          MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) := by
          simp [sub_eq_add_neg]
    _ = 0 := by
          simp [hdiv_denom]
theorem exists_entire_nonzero_hadamardQuotient
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z : ℂ, f z =
      H z * z ^ (analyticOrderNatAt f 0) * divisorCanonicalProduct m f (Set.univ : Set ℂ) z := by
  let denom : ℂ → ℂ := hadamardDenom m f
  let q : ℂ → ℂ := fun z => f z / denom z
  have hden_entire : Differentiable ℂ denom :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hq_mero : MeromorphicOn q (Set.univ : Set ℂ) := by
    intro z hzU
    have hf_m : MeromorphicAt f z := (hf.analyticAt z).meromorphicAt
    have hden_m : MeromorphicAt denom z := (hden_entire.analyticAt z).meromorphicAt
    simpa [q, denom, div_eq_mul_inv] using! (hf_m.mul hden_m.inv)
  let H : ℂ → ℂ := toMeromorphicNFOn q (Set.univ : Set ℂ)
  have hNF : MeromorphicNFOn H (Set.univ : Set ℂ) :=
    meromorphicNFOn_toMeromorphicNFOn q (Set.univ : Set ℂ)
  have hdivH : MeromorphicOn.divisor H (Set.univ : Set ℂ) = 0 := by
    have hdivq : MeromorphicOn.divisor q (Set.univ : Set ℂ) = 0 :=
      divisor_hadamardQuotient_eq_zero (m := m) (f := f) (hf := hf)
        (hnot := hnot) (h_sum := h_sum)
    simpa [H, hdivq] using
      (MeromorphicOn.divisor_of_toMeromorphicNFOn
        (f := q) (U := (Set.univ : Set ℂ)) hq_mero)
  have hA : AnalyticOnNhd ℂ H (Set.univ : Set ℂ) := by
    have :
        (0 : Function.locallyFinsuppWithin (Set.univ : Set ℂ) ℤ) ≤
          MeromorphicOn.divisor H (Set.univ : Set ℂ) := by
      simp [hdivH]
    exact (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd (h₁f := hNF)).1 (by simp [hdivH])
  have hH_entire : Differentiable ℂ H := by
    intro z
    exact (hA z (by simp)).differentiableAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : denom z1 ≠ 0 :=
    hadamardDenom_ne_zero_at (m := m) (f := f) hf ⟨z1, hz1⟩ h_sum hz1
  have hqA1 : AnalyticAt ℂ q z1 := by
    have hdenA1 : AnalyticAt ℂ denom z1 := hden_entire.analyticAt z1
    exact (hf.analyticAt z1).div hdenA1 hden1
  have hqNF1 : MeromorphicNFAt q z1 := hqA1.meromorphicNFAt
  have htoEq : toMeromorphicNFAt q z1 = q := (toMeromorphicNFAt_eq_self (f := q) (x := z1)).2 hqNF1
  have hH1 : H z1 = q z1 := by
    have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
    have : toMeromorphicNFOn q (Set.univ : Set ℂ) z1 = toMeromorphicNFAt q z1 z1 :=
      (toMeromorphicNFOn_eq_toMeromorphicNFAt (f := q) (U := (Set.univ : Set ℂ)) hq_mero hx)
    simpa [H, htoEq] using this
  have hH1_ne : H z1 ≠ 0 := by
    have : q z1 ≠ 0 := div_ne_zero hz1 hden1
    simpa [hH1] using this
  have hH_not_top : ∀ z : ℂ, analyticOrderAt H z ≠ ⊤ := by
    exact analyticOrderAt_ne_top_of_exists_ne_zero (hf := hH_entire) ⟨z1, hH1_ne⟩
  have hH_orderNat_zero : ∀ z : ℂ, analyticOrderNatAt H z = 0 := by
    intro z
    have hzdiv :
        (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = (analyticOrderNatAt H z : ℤ) := by
      simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := H) hH_entire z)
    have : (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = 0 := by
      simp [hdivH]
    have : (analyticOrderNatAt H z : ℤ) = 0 := by simpa [hzdiv] using this
    exact_mod_cast this
  have hH_ne : ∀ z : ℂ, H z ≠ 0 := by
    intro z
    have hcast : (analyticOrderNatAt H z : ℕ∞) = analyticOrderAt H z :=
      Nat.cast_analyticOrderNatAt (f := H) (z₀ := z) (hH_not_top z)
    have : analyticOrderAt H z = 0 := by
      have : (analyticOrderNatAt H z : ℕ∞) = 0 := by exact_mod_cast (hH_orderNat_zero z)
      simpa [hcast] using this
    exact ((hA z (by simp)).analyticOrderAt_eq_zero).1 this
  have hfA : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := fun z hzU => hf.analyticAt z
  have hdenA : AnalyticOnNhd ℂ denom (Set.univ : Set ℂ) := fun z hzU => hden_entire.analyticAt z
  have hprodA : AnalyticOnNhd ℂ (fun z => H z * denom z) (Set.univ : Set ℂ) :=
    (hA.mul hdenA)
  have hlocal : f =ᶠ[𝓝 z1] fun z => H z * denom z := by
    have hden_ne : ∀ᶠ z in 𝓝 z1, denom z ≠ 0 :=
      (hden_entire.differentiableAt.continuousAt.ne_iff_eventually_ne continuousAt_const).1 hden1
    have hH_eq_q : H =ᶠ[𝓝 z1] q := by
      have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
      have hloc :
          toMeromorphicNFOn q (Set.univ : Set ℂ) =ᶠ[𝓝 z1] toMeromorphicNFAt q z1 := by
        simpa [H] using (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (f := q)
          (U := (Set.univ : Set ℂ)) hq_mero hx)
      simpa [H, htoEq] using hloc
    filter_upwards [hden_ne, hH_eq_q] with z hzden hHz
    have hcancel : q z * denom z = f z := by
      dsimp [q]
      field_simp [hzden]
    calc
      f z = q z * denom z := hcancel.symm
      _ = H z * denom z := by simp [hHz]
  have hglob : f = fun z => H z * denom z :=
    AnalyticOnNhd.eq_of_eventuallyEq (hf := hfA) (hg := hprodA) hlocal
  refine ⟨H, hH_entire, hH_ne, ?_⟩
  intro z
  have hglobz : f z = H z * denom z := congrArg (fun g => g z) hglob
  simpa [denom, hadamardDenom, mul_assoc, mul_left_comm, mul_comm] using hglobz
end Complex.Hadamard
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic -/
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
variable {E : Type*} [NormedAddCommGroup E]
lemma norm_le_abs_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : ‖z‖ ≤ |r| := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := (toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall, dist_zero_right] using hz_ball
lemma toClosedBall_eval_eq_of_norm_le_abs {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : ‖z‖ ≤ |r|) : toClosedBall r D z = D z := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := by
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f := D) hz_ball
lemma mem_toClosedBall_support_of_mem_support_of_norm_le_abs
    {D : locallyFinsupp E ℤ} {r : ℝ} {z : E} (hzD : z ∈ D.support) (hzR : ‖z‖ ≤ |r|) :
    z ∈ (toClosedBall r D).support := by
  rw [Function.mem_support]
  rw [toClosedBall_eval_eq_of_norm_le_abs hzR]
  rwa [Function.mem_support] at hzD
lemma mem_support_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : z ∈ D.support := by
  have hnorm : ‖z‖ ≤ |r| := norm_le_abs_of_mem_toClosedBall_support hz
  rw [Function.mem_support] at hz ⊢
  rw [toClosedBall_eval_eq_of_norm_le_abs hnorm] at hz
  exact hz
noncomputable def massClosedBall₀ {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : locallyFinsupp E ℤ) (R : ℝ) : ℝ := by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset).filter
      (fun z => z ≠ (0 : E))).sum fun z => (D z : ℝ)
end Function.locallyFinsuppWithin
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_eq_circleAverage_sub_const_of_differentiable
    {R : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hR : R ≠ 0) :
    logCounting (divisor f ⊤) R =
      circleAverage (log ‖f ·‖) 0 R - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hmero : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f := f) hmero hR
end Function.locallyFinsuppWithin
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.PosLog -/
section
namespace Real
theorem log_one_add_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2 := by
  have hexp_one : (1 : ℝ) ≤ exp x := by
    simpa using (one_le_exp_iff.2 hx)
  have hadd : 1 + exp x ≤ 2 * exp x := by linarith
  have hlog : log (1 + exp x) ≤ log (2 * exp x) :=
    log_le_log (by positivity) hadd
  calc
    log (1 + exp x) ≤ log (2 * exp x) := hlog
    _ = log 2 + x := by simp [log_mul, add_comm]
    _ = x + log 2 := by ring
theorem log_one_add_le_add_log_two_of_le_exp {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : y ≤ exp x) :
    log (1 + y) ≤ x + log 2 := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hle : (1 : ℝ) + y ≤ 1 + exp x := by linarith
  exact (log_le_log hpos hle).trans (log_one_add_exp_le_add_log_two hx)
theorem le_exp_of_log_one_add_le {x y : ℝ} (hy : 0 ≤ y) (hxy : log (1 + y) ≤ x) :
    y ≤ exp x := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hone : 1 + y ≤ exp x := (log_le_iff_le_exp hpos).1 hxy
  linarith
theorem neg_posLog_inv_le_log (x : ℝ) : -log⁺ x⁻¹ ≤ log x := by
  linarith [posLog_sub_posLog_inv (x := x), posLog_nonneg (x := x)]
end Real
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth -/
section
namespace Real
variable {α E : Type*} [SeminormedAddCommGroup E]
theorem log_norm_le_log_one_add_norm (w : E) :
    Real.log ‖w‖ ≤ Real.log (1 + ‖w‖) := by
  by_cases h0 : ‖w‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
    exact Real.log_le_log hpos (by linarith [norm_nonneg w])
variable {F : Type*} [NormedAddCommGroup F]
theorem log_nonneg_mul_inv_norm_of_norm_le {z : F} {r : ℝ} (hz : ‖z‖ ≤ r) :
    0 ≤ Real.log (r * ‖z‖⁻¹) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : (1 : ℝ) ≤ r * ‖z‖⁻¹ := by
      have : (1 : ℝ) ≤ r / ‖z‖ := (one_le_div hzpos).2 hz
      simpa [div_eq_mul_inv] using this
    exact Real.log_nonneg this
theorem log_two_le_log_two_mul_mul_inv_norm_of_norm_le {z : F} {R : ℝ} (hz0 : z ≠ 0)
    (hz : ‖z‖ ≤ R) :
    Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hRdiv : (1 : ℝ) ≤ R / ‖z‖ := (one_le_div hzpos).2 hz
  have hle2 : (2 : ℝ) ≤ (2 * R) * ‖z‖⁻¹ := by
    have : (2 : ℝ) ≤ 2 * (R / ‖z‖) := by nlinarith
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact Real.log_le_log (by norm_num) hle2
theorem norm_le_exp_mul_rpow_of_exponent_le
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (hρτ : ρ ≤ τ)
    (hbound : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ ρ)) : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ) := by
  intro x
  refine (hbound x).trans (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hr x) hρτ) hC
theorem norm_le_exp_mul_rpow_of_log_growth
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (hρτ : ρ ≤ τ)
    (hlog : ∀ x, Real.log (1 + ‖f x‖) ≤ C * (r x) ^ ρ) : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ) := by
  intro x
  have hpow : (r x) ^ ρ ≤ (r x) ^ τ :=
    Real.rpow_le_rpow_of_exponent_le (hr x) hρτ
  have hlogτ : Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ :=
    (hlog x).trans (mul_le_mul_of_nonneg_left hpow hC)
  exact Real.le_exp_of_log_one_add_le (norm_nonneg (f x)) hlogτ
theorem log_growth_of_norm_le_exp_mul_rpow
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (hbound : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C' > 0, ∀ x, Real.log (1 + ‖f x‖) ≤ C' * (r x) ^ τ := by
  refine ⟨C + Real.log 2, by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith, ?_⟩
  intro x
  have hX : (1 : ℝ) ≤ (r x) ^ τ := Real.one_le_rpow (hr x) hτ
  have hB : 0 ≤ C * (r x) ^ τ :=
    mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (hr x)) _)
  have hlog :
      Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ + Real.log 2 :=
    Real.log_one_add_le_add_log_two_of_le_exp (norm_nonneg _) hB (hbound x)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [hlog, hX, hlog2_nonneg]
theorem exists_norm_le_exp_mul_pow_of_rpow_bound
    {f : α → E} {r : α → ℝ} {τ : ℝ} {n : ℕ} (hr : ∀ x, 1 ≤ r x) (hτn : τ < (n : ℝ))
    (hbound : ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ n) := by
  rcases hbound with ⟨C, hCpos, hC⟩
  have hweak :
      ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ (n : ℝ)) :=
    norm_le_exp_mul_rpow_of_exponent_le
      (f := f) (r := r) hCpos.le hr (le_of_lt hτn) hC
  refine ⟨C, hCpos, ?_⟩
  intro x
  have hpow : (r x) ^ (n : ℝ) = (r x) ^ n := Real.rpow_natCast (r x) n
  simpa [hpow] using hweak x
theorem one_add_le_three_mul_one_add_of_le_two_mul_max {x r : ℝ} (hx : 0 ≤ x)
    (hr : r ≤ 2 * max x 1) :  1 + r ≤ 3 * (1 + x) := by
  have hmax : max x 1 ≤ 1 + x := max_le_iff.2 ⟨by linarith, by linarith⟩
  nlinarith
theorem exp_mul_rpow_le_exp_mul_rpow_of_le_mul
    {A B x y τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ : 0 ≤ τ) (hxy : x ≤ B * y) : Real.exp (A * x ^ τ) ≤ Real.exp ((A * B ^ τ) * y ^ τ) := by
  refine Real.exp_le_exp.2 ?_
  have hpow : x ^ τ ≤ (B * y) ^ τ := Real.rpow_le_rpow hx hxy hτ
  have hsplit : (B * y) ^ τ = B ^ τ * y ^ τ := by
    simpa using (Real.mul_rpow (x := B) (y := y) (z := τ) hB hy)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hpow.trans_eq hsplit) hA
theorem exists_between_self_and_floor_add_one_same_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1 : ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set m : ℕ := Nat.floor ρ
  set τ : ℝ := (ρ + (m + 1 : ℝ)) / 2
  have hm : ρ < (m + 1 : ℝ) := by simpa [m] using Nat.lt_floor_add_one (a := ρ)
  have hτ : ρ < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < (m + 1 : ℝ) := by dsimp [τ]; linarith
  have hτ_nonneg : 0 ≤ τ := le_trans hρ (le_of_lt hτ)
  have hfloorτ : Nat.floor τ = m := by
    have hm_le_τ : (m : ℝ) ≤ τ := le_trans (Nat.floor_le hρ) (le_of_lt hτ)
    have hτ_lt_m1 : τ < (m : ℝ) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using hτ_lt
    exact (Nat.floor_eq_iff hτ_nonneg).2 ⟨hm_le_τ, hτ_lt_m1⟩
  exact ⟨τ, hτ, by simpa [m] using hτ_lt, hτ_nonneg, by simpa [m] using hfloorτ⟩
open Metric Complex
theorem log_norm_le_of_log_one_add_growth_on_sphere {f : ℂ → ℂ} {C ρ R : ℝ}
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) |R|) : log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
  have hz_norm : ‖z‖ = |R| := by
    simpa [mem_sphere, dist_zero_right] using hz
  simpa [hz_norm] using le_trans (log_norm_le_log_one_add_norm (f z)) (hC z)
end Real
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Growth -/
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ} (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR0 : 0 < R) :
    logCounting (divisor f (Set.univ : Set ℂ)) R
      ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR : R ≠ 0 := ne_of_gt hR0
  have hEq :=
    logCounting_divisor_eq_circleAverage_sub_const_of_differentiable (f := f) hf hR
  have hf_sphere : MeromorphicOn f (sphere (0 : ℂ) |R|) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hInt : CircleIntegrable (fun z : ℂ => log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm hf_sphere
  have hbound_circle : ∀ z ∈ sphere (0 : ℂ) |R|,
      log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
    intro z hz
    exact log_norm_le_of_log_one_add_growth_on_sphere hC hz
  have hCircleAvg_le :
      circleAverage (fun z : ℂ => log ‖f z‖) 0 R ≤ C * (1 + |R|) ^ ρ :=
    circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
      (f := fun z => log ‖f z‖) hInt hbound_circle
  calc
    logCounting (divisor f (Set.univ : Set ℂ)) R
        = circleAverage (fun z : ℂ => log ‖f z‖) 0 R
            - log ‖meromorphicTrailingCoeffAt f 0‖ := by
            simpa [top_eq_univ] using hEq
    _ ≤ circleAverage (fun z : ℂ => log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _ ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          nlinarith [hCircleAvg_le]
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
theorem log_two_mul_massClosedBall₀_le_logCounting {D : locallyFinsupp E ℤ} (hDnonneg : 0 ≤ D)
    {R : ℝ} (hR : 1 ≤ R) :
    (log 2) * massClosedBall₀ D R ≤ logCounting D (2 * R) := by
  classical
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  set r : ℝ := 2 * R
  have hrpos : 0 < r := by dsimp [r]; nlinarith
  let Dr := toClosedBall r D
  have hDr_fin : Set.Finite Dr.support := Dr.finiteSupport (isCompact_closedBall (0 : E) |r|)
  let F : Finset E := hDr_fin.toFinset
  let SR : Finset E :=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset
  let S : Finset E := SR.filter fun z => z ≠ (0 : E)
  have hS_sub : S ⊆ F := by
    intro z hzS
    have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
    have hzR : z ∈ (toClosedBall R D).support := by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
        hz_mem_SR
    have hz_norm_le_R : ‖z‖ ≤ R := by
      have := norm_le_abs_of_mem_toClosedBall_support hzR
      simpa [abs_of_pos hR0] using this
    have hz_norm_le_r : ‖z‖ ≤ |r| := by
      have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
      simpa [abs_of_pos hrpos] using this
    have hzD : z ∈ D.support := mem_support_of_mem_toClosedBall_support hzR
    have : z ∈ Dr.support := by
      simpa [Dr] using
        mem_toClosedBall_support_of_mem_support_of_norm_le_abs (D := D) (r := r) hzD hz_norm_le_r
    exact hDr_fin.mem_toFinset.2 this
  have hlogCounting :
      logCounting D r
        = (F.sum fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) + (D 0 : ℝ) * log r := by
    have hsupp : Function.support (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) ⊆ F := by
      intro z hz
      have : Dr z ≠ 0 := by
        by_contra h0
        simp [Function.mem_support, h0] at hz
      have : z ∈ Dr.support := by simpa [Function.mem_support] using this
      exact hDr_fin.mem_toFinset.2 this
    simp [logCounting, Dr, r,
      finsum_eq_sum_of_support_subset (f := fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) (s := F) hsupp]
  have hsum_le :
      (log 2) * (S.sum fun z => (D z : ℝ))
        ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := by
    have hterm_nonneg : ∀ z ∈ F, 0 ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzF
      have hz_sup : z ∈ Dr.support := hDr_fin.mem_toFinset.1 hzF
      have hDz : 0 ≤ Dr z := by
        have hDz' : 0 ≤ D z := hDnonneg z
        have hDrz : Dr z = D z :=
          toClosedBall_eval_eq_of_norm_le_abs (norm_le_abs_of_mem_toClosedBall_support hz_sup)
        simpa [hDrz] using hDz'
      have hlog : 0 ≤ log (r * ‖z‖⁻¹) := by
        have hzle : ‖z‖ ≤ r := by
          have hnorm := norm_le_abs_of_mem_toClosedBall_support hz_sup
          simpa [abs_of_pos hrpos] using hnorm
        exact log_nonneg_mul_inv_norm_of_norm_le hzle
      exact mul_nonneg (by exact_mod_cast hDz) hlog
    have hsumSF :
        S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹))
          ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (by
        intro z hzF _; exact hterm_nonneg z hzF)
    have hterm_ge : ∀ z ∈ S, (log 2) * (D z : ℝ) ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzS
      have hz0 : z ≠ (0 : E) := (Finset.mem_filter.1 hzS).2
      have hz_norm_le_R : ‖z‖ ≤ R := by
        have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
        have hzRsup : z ∈ (toClosedBall R D).support := by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
            hz_mem_SR
        have hnorm := norm_le_abs_of_mem_toClosedBall_support hzRsup
        simpa [abs_of_pos hR0] using hnorm
      have hlog_le : log 2 ≤ log (r * ‖z‖⁻¹) := by
        simpa [r] using log_two_le_log_two_mul_mul_inv_norm_of_norm_le hz0 hz_norm_le_R
      have hDz_nonneg : 0 ≤ D z := hDnonneg z
      have hz_in_ballr : z ∈ closedBall (0 : E) |r| := by
        have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
        simpa [mem_closedBall, dist_zero_right, abs_of_pos hrpos] using this
      have hDrz : Dr z = D z := by
        have hz_norm_le : ‖z‖ ≤ |r| := by
          simpa [mem_closedBall, dist_zero_right] using hz_in_ballr
        simpa [Dr] using toClosedBall_eval_eq_of_norm_le_abs (D := D) (r := r) (z := z) hz_norm_le
      have : (log 2) * (D z : ℝ) ≤ (log (r * ‖z‖⁻¹)) * (D z : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le (by exact_mod_cast hDz_nonneg)
      simpa [hDrz, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (log 2) * (S.sum fun z => (D z : ℝ))
          = S.sum (fun z => (log 2) * (D z : ℝ)) := by simp [Finset.mul_sum]
      _ ≤ S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
        Finset.sum_le_sum fun z hz => hterm_ge z hz
      _ ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := hsumSF
  have hcenter_nonneg : 0 ≤ (D 0 : ℝ) * log r := by
    have hD0 : 0 ≤ D 0 := hDnonneg 0
    have hlogr : 0 ≤ log r := log_nonneg (by nlinarith [hR])
    exact mul_nonneg (by exact_mod_cast hD0) hlogr
  have : (log 2) * (S.sum fun z => (D z : ℝ)) ≤ logCounting D r := by
    rw [hlogCounting]
    nlinarith [hsum_le, hcenter_nonneg]
  simpa [massClosedBall₀, r, S, SR] using this
theorem massClosedBall₀_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
      ≤ (C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  have hlog2pos : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlow :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ logCounting (divisor f (Set.univ : Set ℂ)) (2 * R) :=
    log_two_mul_massClosedBall₀_le_logCounting
      (D := divisor f (Set.univ : Set ℂ))
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have hupp :
      logCounting (divisor f (Set.univ : Set ℂ)) (2 * R)
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have h2R0 : 0 < 2 * R := by nlinarith [hR0]
    simpa using logCounting_divisor_le_of_log_growth (f := f) (ρ := ρ) (C := C) hf hC
      (R := 2 * R) h2R0
  have hmul :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    hlow.trans hupp
  have hmul' :
      massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R * log 2
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  exact (le_div_iff₀ hlog2pos).2 hmul'
end Function.locallyFinsuppWithin
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorHolomorphic -/
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem Differentiable.divisor_nonneg {f : ℂ → E} (hf : Differentiable ℂ f) :
    0 ≤ MeromorphicOn.divisor f (univ : Set ℂ) :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Dyadic -/
section
noncomputable section
open scoped BigOperators
open Filter
namespace Real
lemma two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have hfloor_le : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := by
    simpa using (Nat.floor_le hlog_nonneg)
  exact (Real.le_logb_iff_rpow_le (b := (2 : ℝ))
    (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hfloor_le
lemma lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 1 ≤ x) :
    x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlt : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
    simpa using (Nat.lt_floor_add_one (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
    (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hlt
lemma dyadicShell_lower_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hle : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := by
    have := Real.two_pow_floor_logb_le (x := x / r0) hx1
    simpa [hk] using this
  have := mul_le_mul_of_nonneg_left hle hr0.le
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  simpa [mul_assoc, hxEq] using this
lemma dyadicShell_upper_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hlt : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have := Real.lt_two_pow_floor_logb_add_one (x := x / r0) hx1
    simpa [hk] using this
  have := mul_lt_mul_of_pos_left hlt hr0
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  exact le_of_lt (by simpa [mul_assoc, hxEq] using this)
lemma exists_nat_le_two_pow (A : ℝ) :
    ∃ k0 : ℕ, ∀ n ≥ k0, A ≤ (2 : ℝ) ^ n := by
  have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
  exact eventually_atTop.1 ((tendsto_atTop.1 htend) A)
lemma one_le_dyadicRadius_succ_of_inv_le_two_pow
    {r0 : ℝ} {k0 kk : ℕ} (hr0 : 0 < r0)
    (hk0 : ∀ n ≥ k0, (1 / r0 : ℝ) ≤ (2 : ℝ) ^ n) (hkk : k0 ≤ kk + 1) :
    (1 : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hpow_nat : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ (kk + 1) := hk0 (kk + 1) hkk
  have hpow_rpow : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ ((kk : ℝ) + 1) := by
    have hcast : (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ (kk + 1) := by
      calc
        (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ ((kk + 1 : ℕ) : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
        _ = (2 : ℝ) ^ (kk + 1) := by
          simpa using (Real.rpow_natCast (2 : ℝ) (kk + 1))
    simpa [hcast] using hpow_nat
  have : (r0 * (1 / r0) : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hpow_rpow hr0.le
  simpa [one_div, hr0ne, mul_assoc] using this
lemma one_add_abs_two_mul_dyadicRadius_rpow_le {r0 ρ : ℝ} (k : ℕ)
    (hr0 : 0 < r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
      ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hRk' : |2 * Rk| = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
    have hnonneg : 0 ≤ (2 : ℝ) * Rk := by
      have : 0 ≤ Rk := by
        dsimp [Rk]
        exact mul_nonneg hr0.le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      nlinarith
    have hmul : (2 : ℝ) * Rk = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp [Rk]
      calc
        (2 : ℝ) * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))
            = (2 * r0) * (2 : ℝ) ^ ((k : ℝ) + 1) := by ring
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ)) := by
              simp [Real.rpow_add, mul_assoc]
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * 2) := by simp [Real.rpow_one]
        _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by ring
    calc
      |2 * Rk| = 2 * Rk := abs_of_nonneg hnonneg
      _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := hmul
  have hbase :
      (1 + |2 * Rk|) ≤ (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
        simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
      simpa [Real.rpow_natCast] using this
    have habs :
        1 + |2 * Rk| ≤ (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      rw [hRk']
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        (add_le_add_right h1 ((4 * r0) * (2 : ℝ) ^ (k : ℝ)))
    have hfac :
        (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ)
          = (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      ring
    exact habs.trans (le_of_eq hfac)
  have hRnonneg : 0 ≤ (1 + |2 * Rk|) := by linarith [abs_nonneg (2 * Rk)]
  have :
      (1 + |2 * Rk|) ^ ρ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ :=
    Real.rpow_le_rpow hRnonneg hbase hρ
  have hsplit :
      ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ
        = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := by
    have h1 : 0 ≤ (1 + 4 * r0) := by nlinarith [hr0.le]
    have h2 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    simpa using (Real.mul_rpow h1 h2 (z := ρ))
  have hpow : ((2 : ℝ) ^ (k : ℝ)) ^ ρ = ((2 : ℝ) ^ ρ) ^ k := by
    have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
    calc
      ((2 : ℝ) ^ (k : ℝ)) ^ ρ = (2 : ℝ) ^ ((k : ℝ) * ρ) := by
        simp [Real.rpow_mul]
      _ = ((2 : ℝ) ^ ρ) ^ (k : ℝ) := by
        simpa [mul_comm] using
          (Real.rpow_mul (x := (2 : ℝ)) (y := ρ) (z := (k : ℝ)) h2nonneg)
      _ = ((2 : ℝ) ^ ρ) ^ k := by
        simp [Real.rpow_natCast]
  calc
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
        = (1 + |2 * Rk|) ^ ρ := by rfl
    _ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ := this
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := hsplit
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      simpa [mul_assoc] using congrArg (fun t => (1 + 4 * r0) ^ ρ * t) hpow
lemma tsum_inv_rpow_le_card_mul_of_lower_bound {α : Type*} [Fintype α] {a : α → ℝ}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (ha_nonneg : ∀ x, 0 ≤ a x)
    (ha_lower : ∀ x, R ≤ a x) :
    (∑' x : α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ) := by
  have hsum_le :
      (∑ x : α, (a x)⁻¹ ^ τ) ≤ ∑ _x : α, R⁻¹ ^ τ := by
    refine Finset.sum_le_sum ?_
    intro x _hx
    have hinv : (a x)⁻¹ ≤ R⁻¹ := by
      simpa using (inv_anti₀ hR (ha_lower x))
    exact Real.rpow_le_rpow (inv_nonneg.2 (ha_nonneg x)) hinv hτ.le
  simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_le
lemma inv_dyadicRadius_rpow_eq (r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
      (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  calc
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0 * (2 : ℝ) ^ (k : ℝ)) ^ (-τ) := by
      simpa using (Real.rpow_neg_eq_inv_rpow (r0 * (2 : ℝ) ^ (k : ℝ)) τ).symm
    _ = r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
      simpa using (Real.mul_rpow hr0 h2k_nonneg (z := -τ))
    _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
      have hr0' : r0 ^ (-τ) = (r0⁻¹ : ℝ) ^ τ := by
        simp [Real.rpow_neg_eq_inv_rpow]
      have h2' : ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = ((2 : ℝ) ^ (-τ)) ^ k := by
        have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
        calc
          ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = (2 : ℝ) ^ ((k : ℝ) * (-τ)) := by
            exact (Real.rpow_mul (x := (2 : ℝ)) (y := (k : ℝ)) (z := -τ)
              h2nonneg).symm
          _ = (2 : ℝ) ^ ((-τ) * (k : ℝ)) := by ring_nf
          _ = ((2 : ℝ) ^ (-τ)) ^ (k : ℝ) := by
            exact Real.rpow_mul (x := (2 : ℝ)) (y := -τ) (z := (k : ℝ)) h2nonneg
          _ = ((2 : ℝ) ^ (-τ)) ^ k := by
            simp [Real.rpow_natCast]
      calc
        r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ))
            = (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
              rw [hr0']
        _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
              rw [h2']
lemma two_rpow_sub_eq_mul_neg (ρ τ : ℝ) :
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  calc
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ (ρ + (-τ)) := by ring_nf
    _ = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
      simp [Real.rpow_add h2pos]
lemma two_rpow_sub_pow_eq_mul_pow (ρ τ : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (ρ - τ)) ^ k =
      ((2 : ℝ) ^ ρ) ^ k * (((2 : ℝ) ^ (-τ)) ^ k) := by
  simp [two_rpow_sub_eq_mul_neg, mul_pow]
lemma dyadic_growth_inv_term_eq (C L M r0 ρ τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
        ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      = (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k := by
  have hrk_inv :
      (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (-τ)) ^ k) :=
    inv_dyadicRadius_rpow_eq r0 τ k hr0
  rw [hrk_inv, two_rpow_sub_pow_eq_mul_pow]
  ac_rfl
lemma dyadic_trailing_inv_term_le (C L r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (C / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      ≤ (((C / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [inv_dyadicRadius_rpow_eq r0 τ k hr0]
  have hcoeff : C / L ≤ C / L + 1 := by linarith
  have hr0Inv_nonneg : 0 ≤ (r0⁻¹ : ℝ) ^ τ :=
    Real.rpow_nonneg (inv_nonneg.2 hr0) _
  have hmul :
      (C / L) * ((r0⁻¹ : ℝ) ^ τ)
        ≤ ((C / L) + 1) * ((r0⁻¹ : ℝ) ^ τ) :=
    mul_le_mul_of_nonneg_right hcoeff hr0Inv_nonneg
  have hqpow_nonneg : 0 ≤ ((2 : ℝ) ^ (-τ)) ^ k :=
    pow_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) _
  have := mul_le_mul_of_nonneg_right hmul hqpow_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
lemma dyadic_growth_mass_mul_inv_le_geometric {C L M X T Ctrail r0 ρ τ : ℝ} {k : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hr0 : 0 ≤ r0)
    (hX : X ≤ M * ((2 : ℝ) ^ ρ) ^ k)
    (hT : T ≤ ((C * X + Ctrail) / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k
        + (((Ctrail / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  have hmul : C * X ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) :=
    mul_le_mul_of_nonneg_left hX hC
  have hnum : C * X + Ctrail ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail :=
    add_le_add hmul le_rfl
  have hdiv :
      (C * X + Ctrail) / L ≤ (C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L :=
    div_le_div_of_nonneg_right hnum hL.le
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (k : ℝ))
  have hrk_nonneg : 0 ≤ r0 * (2 : ℝ) ^ (k : ℝ) :=
    mul_nonneg hr0 h2k_nonneg
  have hfactor_nonneg : 0 ≤ ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ) :=
    Real.rpow_nonneg (inv_nonneg.2 hrk_nonneg) τ
  have hmul' :=
    mul_le_mul_of_nonneg_right hdiv hfactor_nonneg
  have hdecomp :
      ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) *
          ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
        =
        ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) := by
    let Y : ℝ := (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ
    have :
        ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) * Y
          = ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) * Y
            + ((Ctrail / L) * Y) := by
      ring
    simpa [Y]
  have hpre :
      T ≤ ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :=
    hT.trans (hmul'.trans_eq hdecomp)
  have hA := le_of_eq (dyadic_growth_inv_term_eq C L M r0 ρ τ k hr0)
  have hB := dyadic_trailing_inv_term_le Ctrail L r0 τ k hr0
  exact hpre.trans (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using add_le_add hA hB)
lemma two_geometric_shift_add (A B q qσ : ℝ) (k k0 : ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0)
      = (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k := by
  rw [pow_add, pow_add]
  ac_rfl
end Real
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability -/
section
noncomputable section
open Filter Topology Set Complex
open scoped BigOperators Topology
namespace Complex.Hadamard
open scoped Real
noncomputable def divisorMassClosedBall₀ (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Function.locallyFinsuppWithin.massClosedBall₀ (MeromorphicOn.divisor f (Set.univ : Set ℂ)) R
lemma divisorMassClosedBall₀_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    {R : ℝ} (hR : 1 ≤ R) :
    divisorMassClosedBall₀ f R
      ≤ (C * (1 + |2 * R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
          Real.log 2 := by
  simpa [divisorMassClosedBall₀] using
    (Function.locallyFinsuppWithin.massClosedBall₀_divisor_le_of_log_growth
      (f := f) (ρ := ρ) (C := C) hf hC hR)
lemma exists_r0_le_norm_divisorZeroIndex₀_val {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
  classical
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  have hzero : ∀ p : divisorZeroIndex₀ f U, f (divisorZeroIndex₀_val p) = 0 := by
    intro p
    set z : ℂ := divisorZeroIndex₀_val p
    have hneTop : meromorphicOrderAt f z ≠ ⊤ := by
      have hzAnal : AnalyticAt ℂ f z := hf.analyticAt z
      have hzA : analyticOrderAt f z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := z)
      intro htop
      have hm : meromorphicOrderAt f z = (analyticOrderAt f z).map (↑) :=
        hzAnal.meromorphicOrderAt_eq (𝕜 := ℂ)
      cases h : analyticOrderAt f z with
      | top =>
          exact hzA (by simp [h])
      | coe n =>
          have : (analyticOrderAt f z).map (↑) ≠ (⊤ : WithTop ℤ) := by
            simp [h]
          exact this (by simpa [hm] using htop)
    have hmon : MeromorphicOn f U := by
      intro w hw; exact (hf.analyticAt w).meromorphicAt
    have hdiv : MeromorphicOn.divisor f U z = (meromorphicOrderAt f z).untop₀ := by
      simpa [U] using (MeromorphicOn.divisor_apply (f := f) (U := U) (z := z) hmon (by aesop))
    have hDz : MeromorphicOn.divisor f U z ≠ 0 := by
      have hzsup : z ∈ (MeromorphicOn.divisor f U).support := by
        simp [z]
      simpa [Function.mem_support] using hzsup
    have hposZ : (0 : ℤ) < (meromorphicOrderAt f z).untop₀ := by
      have hge0 : 0 ≤ (meromorphicOrderAt f z).untop₀ := by
        have : 0 ≤ MeromorphicOn.divisor f U z := by
          simpa [D, U, z] using hDnonneg z
        simpa [hdiv] using this
      have hne0 : (meromorphicOrderAt f z).untop₀ ≠ 0 := by
        simpa [hdiv] using hDz
      exact lt_of_le_of_ne hge0 (by simpa [eq_comm] using hne0)
    have hpos : (0 : WithTop ℤ) < meromorphicOrderAt f z := by
      have : (0 : WithTop ℤ) < ((meromorphicOrderAt f z).untop₀ : WithTop ℤ) :=
        WithTop.coe_lt_coe.2 hposZ
      simpa [WithTop.coe_untop₀_of_ne_top hneTop] using this
    have htend0 : Tendsto f (𝓝[≠] z) (𝓝 (0 : ℂ)) :=
      tendsto_zero_of_meromorphicOrderAt_pos (f := f) (x := z) hpos
    have hcontz : ContinuousAt f z := (hf z).continuousAt
    have htendz : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
      (hcontz.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    exact tendsto_nhds_unique htendz htend0
  by_cases h0 : f 0 = 0
  · have hD0 : D 0 ≠ 0 := by
      have hmero0 : MeromorphicAt f (0 : ℂ) := (hf.analyticAt 0).meromorphicAt
      have hneTop0 : meromorphicOrderAt f (0 : ℂ) ≠ ⊤ := by
        have hA0 : analyticOrderAt f (0 : ℂ) ≠ ⊤ :=
          analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := 0)
        intro htop
        have hm : meromorphicOrderAt f (0 : ℂ) = (analyticOrderAt f (0 : ℂ)).map (↑) :=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜 := ℂ)
        cases h : analyticOrderAt f (0 : ℂ) with
        | top => exact absurd h hA0
        | coe n =>
            have : (analyticOrderAt f (0 : ℂ)).map (↑) ≠ (⊤ : WithTop ℤ) := by
              simp [h]
            exact this (by simpa [hm] using htop)
      have htend0 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
        have : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [h0] using hcont0.tendsto
        exact this.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))
      have hpos0 : (0 : WithTop ℤ) < meromorphicOrderAt f (0 : ℂ) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos hmero0).1 htend0
      have hpos0' : (0 : ℤ) < (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have : (0 : WithTop ℤ) < ((meromorphicOrderAt f (0 : ℂ)).untop₀ : WithTop ℤ) := by
          simpa [WithTop.coe_untop₀_of_ne_top hneTop0] using hpos0
        simpa using (WithTop.coe_lt_coe.1 this)
      have hdiv0 : D 0 = (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have hmon : MeromorphicOn f U := by
          intro w hw; exact (hf.analyticAt w).meromorphicAt
        simpa [D, U] using
          (MeromorphicOn.divisor_apply (f := f) (U := U) (z := (0 : ℂ))
            hmon (by aesop))
      exact by
        have : (meromorphicOrderAt f (0 : ℂ)).untop₀ ≠ 0 := ne_of_gt hpos0'
        simpa [hdiv0] using this
    have hmem0 : (0 : ℂ) ∈ D.support := by
      simp [Function.mem_support, hD0]
    have hdisc : IsDiscrete D.support := by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete hdisc hmem0 with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have hp : divisorZeroIndex₀_val p ∈ D.support := by
      simp [D, divisorZeroIndex₀_val_mem_divisor_support (f := f) (U := U) p]
    have hnotBall : divisorZeroIndex₀_val p ∉ Metric.ball (0 : ℂ) r0 := by
      intro hball
      have : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 ∩ D.support := ⟨hball, hp⟩
      have : divisorZeroIndex₀_val p ∈ ({(0 : ℂ)} : Set ℂ) := by simp [hr0] at this
      have : divisorZeroIndex₀_val p = 0 := by simp [Set.mem_singleton_iff] at this
      exact (divisorZeroIndex₀_val_ne_zero p) this
    have : r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
      have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
        intro hlt
        exact hnotBall (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      exact le_of_not_gt this
    exact this
  · have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := hcont0.eventually_ne h0
    rcases Metric.mem_nhds_iff.1 hne with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
      intro hlt
      have hzball : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have : f (divisorZeroIndex₀_val p) ≠ 0 := hr0 hzball
      exact this (hzero p)
    exact le_of_not_gt this
open scoped BigOperators
lemma card_ball_le_divisorMassClosedBall₀
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    (Nat.card {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
      ≤ divisorMassClosedBall₀ f R := by
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have :
      Fintype {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
    have : Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
      have : Metric.closedBall (0 : ℂ) R ⊆ U := by simp [U]
      simpa using (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) (B := R) this)
    exact Fintype.ofFinite _
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  let SR : Finset ℂ :=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0 : ℂ) |R|)).toFinset
  let S : Finset ℂ := SR.filter fun z : ℂ => z ≠ 0
  let T : Type :=
    Σ z : S, Fin (Int.toNat (D z.1))
  let φ :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} → T := fun p =>
    let z0 : ℂ := divisorZeroIndex₀_val p.1
    have hz0_memSR : z0 ∈ SR := by
      have hz0_norm : ‖z0‖ ≤ |R| := by
        have : ‖z0‖ ≤ R := p.2
        simpa [abs_of_pos hR] using this
      have hz0_support : z0 ∈ (Function.locallyFinsuppWithin.toClosedBall R D).support := by
        have hz0_suppD : z0 ∈ D.support := by
          simp [z0, D]
        exact Function.locallyFinsuppWithin.mem_toClosedBall_support_of_mem_support_of_norm_le_abs
          hz0_suppD hz0_norm
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0 : ℂ) |R|))).2 hz0_support
    have hz0_ne0 : z0 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
    have hz0_memS : z0 ∈ S := Finset.mem_filter.2 ⟨hz0_memSR, hz0_ne0⟩
    ⟨⟨z0, hz0_memS⟩, by
        simpa [z0, divisorZeroIndex₀_val, D] using p.1.1.2⟩
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hσ := (Sigma.mk.inj_iff).1 hpq
    have hzS : (φ p).1 = (φ q).1 := hσ.1
    have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := by
      simpa [φ] using congrArg Subtype.val hzS
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have hcard_le :
      Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} ≤ Fintype.card T :=
    Fintype.card_le_of_injective φ hφ_inj
  have hT_card :
      (Fintype.card T : ℝ) =
        (S.sum fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
    have hNat :
        Fintype.card T = ∑ z : S, Int.toNat (D z.1) := by
      have h1 :
          Fintype.card T = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1))) := by
        change Fintype.card (Sigma (fun z : S => Fin (Int.toNat (D z.1))))
            = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι := S) (α := fun z : S => Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR :
        (Fintype.card T : ℝ) = ∑ z : S, (Int.toNat (D z.1) : ℝ) := by
      exact_mod_cast hNat
    have hR' :
        (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := hR'
      _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
            simpa using (Finset.sum_attach (s := S) (f := fun z : ℂ => (Int.toNat (D z) : ℝ)))
  have htoNat_le : ∀ z ∈ S, (Int.toNat (D z) : ℝ) ≤ (D z : ℝ) := by
    intro z hz
    have hDz_nonneg : 0 ≤ D z := by simpa [D] using hDnonneg z
    have hEqZ : ((Int.toNat (D z) : ℕ) : ℤ) = D z := by
      simpa using (Int.toNat_of_nonneg hDz_nonneg)
    have hEqR : (Int.toNat (D z) : ℝ) = (D z : ℝ) := by
      exact_mod_cast hEqZ
    exact le_of_eq hEqR
  calc
    (Nat.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
        = (Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ) := by
          simp [Nat.card_eq_fintype_card]
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast hcard_le
    _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := hT_card
    _ ≤ S.sum (fun z : ℂ => (D z : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro z hz
      exact htoNat_le z hz
    _ = divisorMassClosedBall₀ f R := by
      rfl
lemma card_subtype_le_divisorMassClosedBall₀_of_norm_le
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ))} [Fintype s]
    {R : ℝ} (hR : 0 < R) (hs : ∀ p : s, ‖divisorZeroIndex₀_val p.1‖ ≤ R) :
    (Fintype.card s : ℝ) ≤ divisorMassClosedBall₀ f R := by
  let Aball : Type :=
    {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R}
  have : Fintype Aball := by
    have : Finite Aball := by
      have : Metric.closedBall (0 : ℂ) R ⊆ (Set.univ : Set ℂ) := by simp
      simpa [Aball] using
        (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := (Set.univ : Set ℂ))
          (B := R) this)
    exact Fintype.ofFinite _
  have hinj : Function.Injective (fun p : s => (⟨p.1, hs p⟩ : Aball)) := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun x : Aball => x.1) hpq
  have hcard_le : Fintype.card s ≤ Fintype.card Aball :=
    Fintype.card_le_of_injective _ hinj
  have hAball : (Nat.card Aball : ℝ) ≤ divisorMassClosedBall₀ f R := by
    simpa [Aball] using card_ball_le_divisorMassClosedBall₀ (f := f) hf hR
  calc
    (Fintype.card s : ℝ) ≤ (Fintype.card Aball : ℝ) := by exact_mod_cast hcard_le
    _ = (Nat.card Aball : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ divisorMassClosedBall₀ f R := hAball
lemma divisorZeroIndex₀_dyadicShell_upper_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  exact Real.dyadicShell_upper_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma divisorZeroIndex₀_dyadicShell_lower_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ ‖divisorZeroIndex₀_val p‖ := by
  exact Real.dyadicShell_lower_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma finite_divisorZeroIndex₀_dyadicShell
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
      ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} : Set _).Finite := by
  have hsub :
      {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} ⊆
        {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
          ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} := by
    intro p hp
    exact divisorZeroIndex₀_dyadicShell_upper_bound hr0pos hr0 hp
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} : Set _).Finite := by
    have :
        Metric.closedBall (0 : ℂ) (r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) ⊆
          (Set.univ : Set ℂ) := by
      simp
    simpa using
      (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
        (B := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) this)
  exact hfin.subset hsub
lemma tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
    {f : ℂ → ℂ} {ρ τ r0 Cgrow : ℝ}
    (hρ : 0 ≤ ρ) (hτpos : 0 < τ) (hf : Differentiable ℂ f)
    (hCgrow_pos : 0 < Cgrow)
    (hCgrow : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ Cgrow * (1 + ‖z‖) ^ ρ)
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) (hk_ge_one : 1 ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) :
    let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
      fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
    let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | kfun p = k}
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ k + B * qσ ^ k := by
  classical
  intro kfun S Ctrail A B q qσ
  let rk : ℝ := r0 * (2 : ℝ) ^ (k : ℝ)
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hrk_pos : 0 < rk := mul_pos hr0pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hrk0 : 0 ≤ rk := le_of_lt hrk_pos
  have : Finite S := by
    simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
      (f := f) hr0pos hr0 k).to_subtype
  have : Fintype S := Fintype.ofFinite S
  have hk_upper : ∀ p : S, ‖divisorZeroIndex₀_val p.1‖ ≤ Rk := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [Rk, kfun] using
      divisorZeroIndex₀_dyadicShell_upper_bound (f := f) hr0pos hr0 hk'
  have hk_lower : ∀ p : S, rk ≤ ‖divisorZeroIndex₀_val p.1‖ := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [rk, kfun] using
      divisorZeroIndex₀_dyadicShell_lower_bound (f := f) hr0pos hr0 hk'
  have htsum_le :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ (Fintype.card S : ℝ) * (rk⁻¹ ^ τ) := by
    exact Real.tsum_inv_rpow_le_card_mul_of_lower_bound
      (a := fun p : S => ‖divisorZeroIndex₀_val p.1‖)
      hrk_pos hτpos (fun _ => norm_nonneg _) hk_lower
  have hmass_le_growth :
      divisorMassClosedBall₀ f Rk
        ≤ (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) := by
    simpa [Ctrail, Rk] using
      (divisorMassClosedBall₀_le_of_growth (f := f) (ρ := ρ) (C := Cgrow) hf hCgrow
        (R := Rk) hk_ge_one)
  have hcard_le_mass :
      (Fintype.card S : ℝ) ≤ divisorMassClosedBall₀ f Rk := by
    have hRk_pos : 0 < Rk := lt_of_lt_of_le (by norm_num) hk_ge_one
    exact card_subtype_le_divisorMassClosedBall₀_of_norm_le (f := f) hf hRk_pos hk_upper
  have htsum' :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ ((Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2)) * (rk⁻¹ ^ τ) := by
    have hcard_le_growth :
        (Fintype.card S : ℝ) ≤
          (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) :=
      le_trans hcard_le_mass hmass_le_growth
    exact le_trans htsum_le <|
      mul_le_mul_of_nonneg_right hcard_le_growth (Real.rpow_nonneg (inv_nonneg.2 hrk0) τ)
  have hpow_bound :
      (1 + |2 * Rk|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
    simpa [Rk] using
      Real.one_add_abs_two_mul_dyadicRadius_rpow_le (r0 := r0) (ρ := ρ) k hr0pos hρ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simpa [A, B, q, qσ, rk, Ctrail, mul_assoc, mul_left_comm, mul_comm] using
    Real.dyadic_growth_mass_mul_inv_le_geometric
      (C := Cgrow) (L := Real.log 2) (M := (1 + 4 * r0) ^ ρ)
      (X := (1 + |2 * Rk|) ^ ρ)
      (T := ∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
      (Ctrail := Ctrail) (r0 := r0) (ρ := ρ) (τ := τ) (k := k)
      hlog2pos hCgrow_pos.le hr0pos.le hpow_bound
      (by simpa [rk] using htsum')
theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
  rcases hgrowth with ⟨Cgrow, hCgrow_pos, hCgrow⟩
  have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
  rcases exists_r0_le_norm_divisorZeroIndex₀_val (f := f) hf hnot with ⟨r0, hr0pos, hr0⟩
  have hr0ne : (r0 : ℝ) ≠ 0 := ne_of_gt hr0pos
  let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
    fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
  let S : ℕ → Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    fun k => {p | kfun p = k}
  have hS : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ∃! k : ℕ, p ∈ S k := by
    intro p
    refine ⟨kfun p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have hnonneg : 0 ≤ fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    intro p
    exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  have hSk_summable : ∀ k : ℕ, Summable fun p : S k => ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    intro k
    have : Finite (S k) := by
      simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
        (f := f) hr0pos hr0 k).to_subtype
    exact Summable.of_finite
  have hshell_summable :
      Summable fun k : ℕ => ∑' p : S k, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    have hq_nonneg : 0 ≤ q := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hq_lt_one : q < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (sub_neg.2 hτ)
    have hqσ_nonneg : 0 ≤ qσ := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hqσ_lt_one : qσ < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (by simpa using (neg_neg_of_pos hτpos))
    have hgeom_q : Summable (fun k : ℕ => q ^ k) :=
      summable_geometric_of_lt_one hq_nonneg hq_lt_one
    have hgeom_qσ : Summable (fun k : ℕ => qσ ^ k) :=
      summable_geometric_of_lt_one hqσ_nonneg hqσ_lt_one
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    rcases Real.exists_nat_le_two_pow (1 / r0) with ⟨k0, hk0⟩
    let A0 : ℝ := A * q ^ k0
    let B0 : ℝ := B * qσ ^ k0
    have hmajor : Summable (fun k : ℕ => A0 * q ^ k + B0 * qσ ^ k) :=
      (hgeom_q.mul_left A0).add (hgeom_qσ.mul_left B0)
    have hshell_summable_shift :
        Summable fun k : ℕ => ∑' p : S (k + k0), ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
      refine hmajor.of_nonneg_of_le
        (fun k => by
          have : ∀ p : S (k + k0), 0 ≤ ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
            intro p; exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
          exact tsum_nonneg this)
        (fun k => by
          let kk : ℕ := k + k0
          let Rk : ℝ := r0 * (2 : ℝ) ^ ((kk : ℝ) + 1)
          have hRk_ge_one : (1 : ℝ) ≤ Rk := by
            have hkk : k0 ≤ kk + 1 := by
              simp [kk, Nat.add_assoc, Nat.add_comm]
            simpa [Rk] using
              Real.one_le_dyadicRadius_succ_of_inv_le_two_pow hr0pos hk0 hkk
          have hmain :
              (∑' p : S kk, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ kk + B * qσ ^ kk := by
            simpa [S, kfun, Ctrail, A, B, q, qσ] using
              tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
                (f := f) (ρ := ρ) (τ := τ) hρ hτpos hf hCgrow_pos hCgrow hr0pos hr0 kk hRk_ge_one
          have : A * q ^ kk + B * qσ ^ kk = A0 * q ^ k + B0 * qσ ^ k := by
            simpa [A0, B0, kk] using Real.two_geometric_shift_add A B q qσ k k0
          simpa [kk] using (hmain.trans_eq this)
        )
    exact (summable_nat_add_iff k0).1 hshell_summable_shift
  have hpart :=
    (summable_partition (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) hnonneg (s := S) hS)
  exact (hpart.2 ⟨hSk_summable, hshell_summable⟩)
theorem summable_norm_inv_pow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  have hτ : ρ < (Nat.floor ρ + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (a := ρ))
  have hs :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
      (τ := (Nat.floor ρ + 1 : ℝ)) hρ hτ hf hnot hgrowth
  exact hs.congr fun p => by
    have hcast : ((Nat.floor ρ : ℝ) + 1) = ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      norm_num
    rw [hcast, Real.rpow_natCast]
end Complex.Hadamard
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.AbsMax -/
section
namespace Complex
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem norm_le_of_mem_ball_of_forall_sphere_norm_le {f : ℂ → F} {r C : ℝ} {z : ℂ}
    (hd : Differentiable ℂ f) (hrpos : 0 < r)
    (hz : z ∈ Metric.ball (0 : ℂ) r) (hsphere : ∀ u : ℂ, ‖u‖ = r → ‖f u‖ ≤ C) :
    ‖f z‖ ≤ C := by
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  have hfront : ∀ u ∈ frontier U, ‖f u‖ ≤ C := by
    intro u hu
    have hur : ‖u‖ = r := by
      have hfront' : frontier (Metric.ball (0 : ℂ) r) = Metric.sphere (0 : ℂ) r := by
        simpa using (frontier_ball (x := (0 : ℂ)) (r := r) (ne_of_gt hrpos))
      have : u ∈ Metric.sphere (0 : ℂ) r := by simpa [U, hfront'] using hu
      simpa [Metric.mem_sphere, dist_zero_right] using this
    exact hsphere u hur
  exact norm_le_of_forall_mem_frontier_norm_le (f := f) (U := U) Metric.isBounded_ball
    hd.diffContOnCl hfront (subset_closure hz)
end Complex
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanBound -/
section
namespace Complex
namespace CartanBound
open Real MeasureTheory intervalIntegral
open scoped Topology ENNReal
private lemma neg_log_le_sqrt_two_div {x : ℝ} (hx : 0 < x) (hxle : x ≤ 1) :
    -Real.log x ≤ Real.sqrt (2 / x) := by
  have hx0 : 0 ≤ x := le_of_lt hx
  have ht : 0 ≤ -Real.log x := by
    have : Real.log x ≤ 0 := Real.log_nonpos hx0 hxle
    linarith
  have hsq_div_two_le_exp : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.exp u - u ^ 2 / 2
    have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
      have : Continuous g := by fun_prop
      simpa using this.continuousOn
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
      intro u hu
      have : DifferentiableAt ℝ g u := by fun_prop
      exact this.differentiableWithinAt
    have hg'_nonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g u := by
      intro u hu
      have hu0 : 0 < u := by simpa [interior_Ici] using hu
      have hderiv : deriv g u = Real.exp u - u := by
        have hExp : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
        have hpow2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * u) u := by
          simpa using! ((hasDerivAt_id u).pow 2)
        have hpow2_div : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
          simpa using (hpow2.div_const (2 : ℝ))
        have hG : HasDerivAt g (Real.exp u - u) u := by
          simpa [g] using! hExp.sub hpow2_div
        exact hG.deriv
      have hu_le : u ≤ Real.exp u := by
        have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
        exact (le_trans (le_add_of_nonneg_right (by norm_num)) h1)
      have : 0 ≤ Real.exp u - u := sub_nonneg.2 hu_le
      simpa [hderiv] using this
    have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (D := Set.Ici (0 : ℝ)) (hD := convex_Ici 0)
        hg_cont hg_diff hg'_nonneg
    have hg0 : g 0 = 1 := by simp [g]
    have hle : g 0 ≤ g t := hg_mono (by simp) (by simpa [Set.mem_Ici] using ht) ht
    have : (1 : ℝ) ≤ Real.exp t - t ^ 2 / 2 := by simpa [g, hg0] using hle
    linarith
  have hmain : (-Real.log x) ^ 2 / 2 ≤ Real.exp (-Real.log x) := hsq_div_two_le_exp ht
  have hexp : Real.exp (-Real.log x) = x⁻¹ := by simp [Real.exp_neg, Real.exp_log hx]
  have hsq2 : (-Real.log x) ^ 2 ≤ 2 * Real.exp (-Real.log x) := by nlinarith [hmain]
  have hsq' : (-Real.log x) ^ 2 ≤ 2 / x := by simpa [hexp, div_eq_mul_inv, mul_assoc] using hsq2
  have hy : 0 ≤ 2 / x := div_nonneg (by norm_num) (le_of_lt hx)
  exact (Real.le_sqrt ht hy).2 hsq'
lemma posLog_log_one_div_abs_one_sub_le_sqrt {t : ℝ} :
    Real.posLog (1 / |1 - t|) ≤ Real.sqrt (2 / |1 - t|) := by
  by_cases ht : |1 - t| ≤ 1
  · by_cases h0 : |1 - t| = 0
    · have : t = 1 := by
        have : 1 - t = 0 := by simpa [abs_eq_zero] using h0
        linarith
      subst this
      simp
    · have hpos : 0 < |1 - t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hle : -Real.log |1 - t| ≤ Real.sqrt (2 / |1 - t|) :=
        neg_log_le_sqrt_two_div (x := |1 - t|) hpos ht
      have hlog : Real.log (1 / |1 - t|) = -Real.log |1 - t| := by simp [Real.log_inv]
      have hnonneg : 0 ≤ Real.log (1 / |1 - t|) := by
        exact Real.log_nonneg ((one_le_div hpos).2 ht)
      have hmax : Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|) :=
        max_eq_right hnonneg
      calc
        Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|) := hmax
        _ = -Real.log |1 - t| := hlog
        _ ≤ Real.sqrt (2 / |1 - t|) := hle
  · have hlt : 1 < |1 - t| := lt_of_not_ge ht
    have hle0 : Real.log (1 / |1 - t|) ≤ 0 := by
      have hpos : 0 < |1 - t| := lt_trans (by norm_num) hlt
      have : (1 / |1 - t| : ℝ) ≤ 1 := (div_le_one hpos).2 (le_of_lt hlt)
      exact le_trans (Real.log_le_log (by positivity) this) (by simp)
    have hmax : Real.posLog (1 / |1 - t|) = 0 := max_eq_left hle0
    have hrhs : 0 ≤ Real.sqrt (2 / |1 - t|) := by
      exact Real.sqrt_nonneg _
    rw [hmax]
    exact hrhs
noncomputable def φ (t : ℝ) : ℝ :=
  log⁺ (1 / |1 - t|)
lemma measurable_phi : Measurable φ := by
  unfold φ
  simpa [Real.posLog_def, Real.posLog] using
    (by fun_prop : Measurable fun t : ℝ => max 0 (Real.log (1 / |1 - t|)))
lemma phi_le_log_two_of_le_half {t : ℝ} (ht : t ≤ (1 / 2 : ℝ)) : φ t ≤ Real.log 2 := by
  have hnonneg : 0 ≤ (1 - t : ℝ) := by linarith
  have hden : (1 / 2 : ℝ) ≤ |1 - t| := by
    have : (1 / 2 : ℝ) ≤ (1 - t : ℝ) := by linarith
    simpa [abs_of_nonneg hnonneg] using this
  have hfrac : (1 / |1 - t| : ℝ) ≤ 2 := by
    have hhalfpos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have := one_div_le_one_div_of_le hhalfpos hden
    simpa [one_div, div_eq_mul_inv] using this
  have hposLog : log⁺ (1 / |1 - t|) ≤ log⁺ (2 : ℝ) :=
    Real.posLog_le_posLog (by positivity) hfrac
  have habs : (1 : ℝ) ≤ |(2 : ℝ)| := by
    simp
  have hposLog2 : (log⁺ (2 : ℝ)) = Real.log 2 := by
    simpa using (Real.posLog_eq_log habs)
  simpa [φ, hposLog2] using hposLog
lemma phi_eq_zero_of_one_le_abs_one_sub {t : ℝ} (ht : (1 : ℝ) ≤ |1 - t|) : φ t = 0 := by
  have hpos : 0 < |1 - t| := lt_of_lt_of_le (by norm_num) ht
  have hfrac : (1 / |1 - t| : ℝ) ≤ 1 := (div_le_one hpos).2 ht
  have habs : |(1 / |1 - t| : ℝ)| ≤ 1 := by
    have hnonneg : 0 ≤ (1 / |1 - t| : ℝ) := by positivity
    simpa [abs_of_nonneg hnonneg] using hfrac
  have : log⁺ (1 / |1 - t|) = 0 := (Real.posLog_eq_zero_iff _).2 habs
  simpa [φ] using this
lemma φ_nonneg (t : ℝ) : 0 ≤ φ t := by
  simpa [φ] using (Real.posLog_nonneg (x := (1 / |1 - t|)))
lemma φ_le_sqrt (t : ℝ) : φ t ≤ Real.sqrt (2 / |1 - t|) := by
  simpa [φ, Real.posLog] using
    posLog_log_one_div_abs_one_sub_le_sqrt (t := t)
lemma ae_restrict_norm_phi_le_of_forall_mem {A B : ℝ} (hAB : A ≤ B) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (h : ∀ t ∈ Set.Icc A B, φ t ≤ g t) :
    (fun t : ℝ => ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A B))] fun t => ‖g t‖ := by
  refine
    MeasureTheory.ae_restrict_of_forall_mem (μ := (volume : MeasureTheory.Measure ℝ))
    (s := Set.uIoc A B)
      (by simpa using (measurableSet_uIoc : MeasurableSet (Set.uIoc A B))) ?_
  intro t ht
  have htIoc : t ∈ Set.Ioc A B := by
    simpa [Set.uIoc_of_le hAB] using ht
  have htIcc : t ∈ Set.Icc A B := ⟨le_of_lt htIoc.1, htIoc.2⟩
  have hle : φ t ≤ g t := h t htIcc
  have hφ0 : 0 ≤ φ t := φ_nonneg t
  have hg0 : 0 ≤ g t := hg t
  simpa [Real.norm_eq_abs, abs_of_nonneg hφ0, abs_of_nonneg hg0] using hle
lemma log_norm_one_sub_div_ge_neg_phi {u a : ℂ} {r : ℝ}
    (hur : ‖u‖ = r) (ha : a ≠ 0) (hr : r ≠ ‖a‖) :
    Real.log ‖(1 : ℂ) - u / a‖ ≥ -φ (r / ‖a‖) := by
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnorm_eq : ‖(1 : ℂ) - u / a‖ = ‖a - u‖ / ‖a‖ := by
    have : (1 : ℂ) - u / a = (a - u) / a := by
      field_simp [ha]
    calc
      ‖(1 : ℂ) - u / a‖ = ‖(a - u) / a‖ := by simp [this]
      _ = ‖a - u‖ / ‖a‖ := by simp
  have hrev : |‖a‖ - ‖u‖| ≤ ‖a - u‖ := by
    simpa using (abs_norm_sub_norm_le a u)
  have hdiv : |‖a‖ - ‖u‖| / ‖a‖ ≤ ‖a - u‖ / ‖a‖ :=
    div_le_div_of_nonneg_right hrev (le_of_lt ha_norm)
  have habs : |1 - (r / ‖a‖)| = |‖a‖ - ‖u‖| / ‖a‖ := by
    have hu : ‖u‖ = r := hur
    have ha0 : (‖a‖ : ℝ) ≠ 0 := ha_norm.ne'
    have h1 : (1 : ℝ) - (r / ‖a‖) = (‖a‖ - r) / ‖a‖ := by
      field_simp [ha0]
    calc
      |1 - (r / ‖a‖)| = |(‖a‖ - r) / ‖a‖| := by simp [h1]
      _ = |‖a‖ - r| / ‖a‖ := by simp [abs_div, abs_of_pos ha_norm]
      _ = |‖a‖ - ‖u‖| / ‖a‖ := by simp [hu]
  have hnorm_ge : |1 - (r / ‖a‖)| ≤ ‖(1 : ℂ) - u / a‖ := by
    have : |1 - (r / ‖a‖)| ≤ ‖a - u‖ / ‖a‖ := by
      rw [habs]
      exact hdiv
    rwa [hnorm_eq]
  have hx0 : 0 < |1 - (r / ‖a‖)| := by
    have : (1 - (r / ‖a‖) : ℝ) ≠ 0 := by
      intro h0
      have : r = ‖a‖ := by
        have : r / ‖a‖ = (1 : ℝ) := by linarith
        simpa using (div_eq_iff ha_norm.ne').1 this
      exact hr this
    have : |1 - (r / ‖a‖)| ≠ 0 := by
      simpa [abs_eq_zero] using this
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm this)
  have hlogx :
      Real.log |1 - (r / ‖a‖)| ≥ -φ (r / ‖a‖) := by
    have := Real.neg_posLog_inv_le_log (x := |1 - (r / ‖a‖)|)
    simpa [φ, one_div, inv_inv, abs_sub_comm, sub_eq_add_neg] using this
  have hlog_mono :
      Real.log |1 - (r / ‖a‖)| ≤ Real.log ‖(1 : ℂ) - u / a‖ :=
    Real.log_le_log (by positivity) hnorm_ge
  linarith [hlog_mono, hlogx]
noncomputable def K : ℝ :=
  ∫ (t : ℝ) in (1 / 4 : ℝ)..(4 : ℝ), Real.sqrt (2 / |1 - t|) ∂volume
lemma K_nonneg : 0 ≤ K := by
  have hle : (1 / 4 : ℝ) ≤ (4 : ℝ) := by norm_num
  have hnn : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (4 : ℝ), 0 ≤ Real.sqrt (2 / |1 - t|) := by
    intro _t _ht
    exact Real.sqrt_nonneg _
  simpa [K] using (intervalIntegral.integral_nonneg
    (μ := (volume : MeasureTheory.Measure ℝ)) hle hnn)
noncomputable def Cφ : ℝ :=
  Real.log 2 + 4 * K + 1
lemma Cφ_pos : 0 < Cφ := by
  have hlog : 0 < Real.log 2 := by
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hK : 0 ≤ K := K_nonneg
  have : 0 < Real.log 2 + 4 * K := by nlinarith
  have : 0 < Real.log 2 + 4 * K + 1 := by linarith
  simpa [Cφ] using this
lemma intervalIntegrable_sqrt_two_div_abs_one_sub_Icc :
    IntervalIntegrable
      (fun t : ℝ => Real.sqrt (2 / |1 - t|))
      volume (1 / 4 : ℝ) (4 : ℝ) := by
  let f : ℝ → ℝ := fun u => Real.sqrt (2 / |u|)
  have hf0 : IntervalIntegrable f volume (0 : ℝ) (3 : ℝ) := by
    have hpow :
        IntervalIntegrable (fun u : ℝ => u ^ (- (2⁻¹ : ℝ))) volume (0 : ℝ) (3 : ℝ) := by
      simpa using
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (3 : ℝ))
          (r := (- (2⁻¹ : ℝ))) (by linarith : (-1 : ℝ) < - (2⁻¹ : ℝ)))
    have hpow2 :
        IntervalIntegrable (fun u : ℝ => Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) volume (0 : ℝ) (3 : ℝ) :=
      hpow.const_mul (Real.sqrt 2)
    have hEq :
        Set.EqOn f (fun u : ℝ => Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (Set.uIoc (0 : ℝ) (3 : ℝ)) := by
      intro u hu
      have hu' : u ∈ Set.Ioc (0 : ℝ) (3 : ℝ) := by
        simpa [Set.uIoc_of_le (show (0 : ℝ) ≤ 3 by norm_num)] using hu
      have hu0 : 0 < u := hu'.1
      have hu0' : 0 ≤ u := le_of_lt hu0
      have habs : |u| = u := abs_of_nonneg hu0'
      have : f u = Real.sqrt (2 / u) := by simp [f, habs]
      calc
        f u = Real.sqrt (2 / u) := this
        _ = Real.sqrt 2 / Real.sqrt u := by simp
        _ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by simp [div_eq_mul_inv]
        _ = Real.sqrt 2 * (u ^ (2⁻¹ : ℝ))⁻¹ := by simp [Real.sqrt_eq_rpow]
        _ = Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ)) := by
              have h : (u ^ (2⁻¹ : ℝ))⁻¹ = u ^ (- (2⁻¹ : ℝ)) := by
                simpa using (Real.rpow_neg hu0' (2⁻¹ : ℝ)).symm
              simp [h]
    exact
      (IntervalIntegrable.congr (a := (0 : ℝ)) (b := (3 : ℝ))
          (μ := (volume : MeasureTheory.Measure ℝ))
          (f := fun u : ℝ => Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (g := f) hEq.symm)
        hpow2
  have hf0' : IntervalIntegrable f volume (0 : ℝ) (3 / 4 : ℝ) :=
    hf0.mono_set (by
      intro u hu
      have hsub : Set.uIcc (0 : ℝ) (3 / 4 : ℝ) ⊆ Set.uIcc (0 : ℝ) (3 : ℝ) := by
        refine Set.uIcc_subset_uIcc ?_ ?_
        · simp
        · have h0 : (0 : ℝ) ≤ (3 / 4 : ℝ) := by nlinarith
          have h1 : (3 / 4 : ℝ) ≤ (3 : ℝ) := by nlinarith
          exact (Set.mem_uIcc).2 (Or.inl ⟨h0, h1⟩)
      exact hsub hu)
  have hleft :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume (1 / 4 : ℝ) (1 : ℝ) := by
    have htmp :
        IntervalIntegrable (fun t : ℝ => f (1 - t)) volume (1 : ℝ) ((1 : ℝ) - (3 / 4 : ℝ)) := by
      simpa using (hf0'.comp_sub_left (c := (1 : ℝ)))
    have htmp' :
        IntervalIntegrable (fun t : ℝ => f (1 - t)) volume ((1 : ℝ) - (3 / 4 : ℝ)) (1 : ℝ) :=
      htmp.symm
    have hsub : ((1 : ℝ) - (3 / 4 : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have htmp'' : IntervalIntegrable (fun t : ℝ => f (1 - t)) volume (1 / 4 : ℝ) (1 : ℝ) := by
      simpa [hsub] using htmp'
    simpa [f] using htmp''
  have hright :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume (1 : ℝ) (4 : ℝ) := by
    have htmp :
        IntervalIntegrable (fun t : ℝ => f (t - 1)) volume (1 : ℝ) ((3 : ℝ) + (1 : ℝ)) := by
      simpa using (hf0.comp_sub_right (c := (1 : ℝ)))
    have hsub : ((3 : ℝ) + (1 : ℝ)) = (4 : ℝ) := by norm_num
    have htmp' : IntervalIntegrable (fun t : ℝ => f (t - 1)) volume (1 : ℝ) (4 : ℝ) := by
      simpa [hsub] using htmp
    have hcongr :
        Set.EqOn (fun t : ℝ => f (t - 1)) (fun t : ℝ => Real.sqrt (2 / |1 - t|))
          (Set.uIoc (1 : ℝ) (4 : ℝ)) := by
      intro t _ht
      simp [f, abs_sub_comm]
    exact
      (IntervalIntegrable.congr (a := (1 : ℝ)) (b := (4 : ℝ))
          (μ := (volume : MeasureTheory.Measure ℝ))
          (f := fun t : ℝ => f (t - 1)) (g := fun t : ℝ => Real.sqrt (2 / |1 - t|)) hcongr)
        htmp'
  exact hleft.trans hright
lemma phi_le_log_two_on_dyadic_of_le_quarter {A t : ℝ} (hA : A ≤ (1 / 4 : ℝ))
    (ht : t ∈ Set.Icc A (2 * A)) :
    φ t ≤ Real.log 2 := by
  have ht_le : t ≤ (1 / 2 : ℝ) := by
    exact ht.2.trans (by nlinarith [hA])
  exact phi_le_log_two_of_le_half ht_le
lemma phi_eq_zero_of_two_le {t : ℝ} (ht : (2 : ℝ) ≤ t) : φ t = 0 := by
  have hden : (1 : ℝ) ≤ |1 - t| := by
    have : (1 : ℝ) ≤ t - 1 := by linarith
    have : (1 : ℝ) ≤ |t - 1| := by
      simpa [abs_of_nonneg (by linarith : 0 ≤ t - 1)] using this
    simpa [abs_sub_comm] using this
  exact phi_eq_zero_of_one_le_abs_one_sub hden
lemma intervalIntegrable_phi_dyadic_small {A : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ (1 / 4 : ℝ)) :
    IntervalIntegrable φ volume A (2 * A) := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hconst : IntervalIntegrable (fun _ : ℝ => (Real.log 2 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ => φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (measurable_phi.aestronglyMeasurable : _)
  have hdom :
      (fun t : ℝ => ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        fun _ => ‖(Real.log 2 : ℝ)‖ := by
    refine ae_restrict_norm_phi_le_of_forall_mem (A := A) (B := 2 * A) hA_le
      (g := fun _ => (Real.log 2 : ℝ)) (hg := fun _ => ?_) ?_
    · simpa using (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    · intro t ht
      exact phi_le_log_two_on_dyadic_of_le_quarter hA ht
  exact IntervalIntegrable.mono_fun hconst hmeas hdom
lemma intervalIntegrable_phi_dyadic_large {A : ℝ} (hA : (2 : ℝ) ≤ A) :
    IntervalIntegrable φ volume A (2 * A) := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hEq : Set.EqOn (fun t : ℝ => φ t) (fun _ => (0 : ℝ)) (Set.uIoc A (2 * A)) := by
    intro t ht
    have htIoc : t ∈ Set.Ioc A (2 * A) := by
      simpa [Set.uIoc_of_le hA_le] using ht
    exact phi_eq_zero_of_two_le (le_trans hA (le_of_lt htIoc.1))
  have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  exact (IntervalIntegrable.congr (a := A) (b := (2 * A))
    (μ := (volume : MeasureTheory.Measure ℝ))
    (f := fun _ => (0 : ℝ)) (g := fun t => φ t) (by
      intro t ht
      simpa using (hEq (x := t) ht).symm)) hz
lemma intervalIntegrable_sqrt_two_div_abs_one_sub_dyadic_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume A (2 * A) := by
  have hsqrt_big :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|))
        (volume : MeasureTheory.Measure ℝ) (1 / 4 : ℝ) (4 : ℝ) :=
    intervalIntegrable_sqrt_two_div_abs_one_sub_Icc
  refine hsqrt_big.mono_set ?_
  refine Set.uIcc_subset_uIcc ?_ ?_
  · exact (Set.mem_uIcc).2 (Or.inl ⟨hA_lower, by nlinarith [hA_upper]⟩)
  · exact (Set.mem_uIcc).2 (Or.inl ⟨by nlinarith [hA_lower], by nlinarith [hA_upper]⟩)
lemma intervalIntegrable_phi_dyadic_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    IntervalIntegrable φ volume A (2 * A) := by
  have hA_le : A ≤ 2 * A := by nlinarith [hA_lower]
  have hsqrt :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume A (2 * A) :=
    intervalIntegrable_sqrt_two_div_abs_one_sub_dyadic_middle hA_lower hA_upper
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ => φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (measurable_phi.aestronglyMeasurable : _)
  have hdom :
      (fun t : ℝ => ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        fun t => ‖Real.sqrt (2 / |1 - t|)‖ := by
    refine ae_restrict_norm_phi_le_of_forall_mem (A := A) (B := 2 * A) hA_le
      (g := fun t => Real.sqrt (2 / |1 - t|)) (hg := fun _ => Real.sqrt_nonneg _) ?_
    intro t _ht
    exact φ_le_sqrt t
  exact IntervalIntegrable.mono_fun hsqrt hmeas hdom
lemma intervalIntegrable_phi_dyadic {A : ℝ} (hA : 0 ≤ A) :
    IntervalIntegrable φ volume A (2 * A) := by
  by_cases hA0 : A = 0
  · subst hA0
    simp
  cases le_total A (1 / 4 : ℝ) with
  | inl hsmall =>
      exact intervalIntegrable_phi_dyadic_small hA hsmall
  | inr hge_quarter =>
      cases le_total (2 : ℝ) A with
      | inl hbig =>
          exact intervalIntegrable_phi_dyadic_large hbig
      | inr hA_le_two =>
          exact intervalIntegrable_phi_dyadic_middle hge_quarter hA_le_two
lemma intervalIntegrable_phi_div {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    IntervalIntegrable (fun r : ℝ => φ (r / a)) volume R (2 * R) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hRa_nonneg : 0 ≤ R / a := by
    exact div_nonneg hR (le_of_lt ha)
  have hφ : IntervalIntegrable φ volume (R / a) (2 * (R / a)) :=
    intervalIntegrable_phi_dyadic (A := (R / a)) hRa_nonneg
  have := (hφ.comp_mul_right (c := (a⁻¹ : ℝ)))
  have hupper : a * (R * (a⁻¹ * 2)) = (2 * R) := by
    field_simp [ha0]
  simpa [div_eq_mul_inv, ha0, hupper, mul_assoc, mul_left_comm, mul_comm] using this
lemma log_two_le_Cφ : Real.log 2 ≤ Cφ := by
  dsimp [Cφ]
  have hK : 0 ≤ K := K_nonneg
  linarith [hK]
lemma four_mul_K_add_one_le_Cφ : (4 * K + 1 : ℝ) ≤ Cφ := by
  dsimp [Cφ]
  have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith [hlog_nonneg]
lemma integral_phi_le_Cφ_mul_small {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ (1 / 4 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hφ_int : IntervalIntegrable φ volume A (2 * A) :=
    intervalIntegrable_phi_dyadic_small hA0 hA
  have hconst : IntervalIntegrable (fun _ : ℝ => (Real.log 2 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have hle_int :
      (∫ (t : ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t : ℝ) in A..(2 * A), (Real.log 2 : ℝ) ∂volume := by
    refine intervalIntegral.integral_mono_on (μ := (volume : MeasureTheory.Measure ℝ))
      hA_le hφ_int hconst ?_
    intro t ht
    exact phi_le_log_two_on_dyadic_of_le_quarter hA ht
  have hRHS :
      (∫ (t : ℝ) in A..(2 * A), (Real.log 2 : ℝ) ∂volume) = A * Real.log 2 := by
    simp [intervalIntegral.integral_const, sub_eq_add_neg, add_assoc, two_mul]
  have hcoef : A * Real.log 2 ≤ Cφ * A := by
    have := mul_le_mul_of_nonneg_left log_two_le_Cφ hA0
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  exact le_trans (by simpa [hRHS] using hle_int) hcoef
lemma integral_phi_le_Cφ_mul_large {A : ℝ} (hA : (2 : ℝ) ≤ A) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hφ0 : Set.EqOn (fun t : ℝ => φ t) (fun _ => (0 : ℝ)) (Set.uIcc A (2 * A)) := by
    intro t ht
    have ht' : t ∈ Set.Icc A (2 * A) := by
      simpa [Set.uIcc_of_le hA_le] using ht
    exact phi_eq_zero_of_two_le (le_trans hA ht'.1)
  have hzero : (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) = 0 := by
    simpa using intervalIntegral.integral_congr (μ := (volume : MeasureTheory.Measure ℝ)) hφ0
  have hnonneg : (0 : ℝ) ≤ Cφ * A := mul_nonneg (le_of_lt Cφ_pos) (by linarith)
  simpa [hzero] using hnonneg
lemma integral_sqrt_two_div_abs_one_sub_le_K_dyadic_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), Real.sqrt (2 / |1 - t|) ∂volume) ≤ K := by
  let s (t : ℝ) : ℝ := Real.sqrt (2 / |1 - t|)
  have hA_le : A ≤ 2 * A := by nlinarith [hA_lower]
  have hA_upper' : (2 * A : ℝ) ≤ 4 := by nlinarith [hA_upper]
  have hsqrt_big : IntervalIntegrable s volume (1 / 4 : ℝ) (4 : ℝ) := by
    simpa [s] using intervalIntegrable_sqrt_two_div_abs_one_sub_Icc
  have hle_K :
      (∫ (t : ℝ) in A..(2 * A), s t ∂volume)
        ≤ ∫ (t : ℝ) in (1 / 4 : ℝ)..(4 : ℝ), s t ∂volume := by
    refine intervalIntegral.integral_mono_interval (μ := (volume : MeasureTheory.Measure ℝ))
      (c := (1 / 4 : ℝ)) (d := (4 : ℝ)) (a := A) (b := (2 * A))
      hA_lower hA_le hA_upper' ?_ hsqrt_big
    exact Filter.Eventually.of_forall (fun _t => Real.sqrt_nonneg _)
  simpa [K, s] using hle_K
lemma K_le_four_mul_K_add_one_mul_of_quarter_le {A : ℝ} (hA : (1 / 4 : ℝ) ≤ A) :
    K ≤ (4 * K + 1) * A := by
  have hcoef : 1 ≤ 4 * A := by nlinarith [hA]
  have hK : 0 ≤ K := K_nonneg
  nlinarith [hK, hcoef]
lemma integral_phi_le_Cφ_mul_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  let s (t : ℝ) : ℝ := Real.sqrt (2 / |1 - t|)
  have hA_le : A ≤ 2 * A := by nlinarith [hA_lower]
  have hφ_int : IntervalIntegrable φ volume A (2 * A) :=
    intervalIntegrable_phi_dyadic_middle hA_lower hA_upper
  have hsqrt : IntervalIntegrable s volume A (2 * A) := by
    simpa [s] using
      intervalIntegrable_sqrt_two_div_abs_one_sub_dyadic_middle hA_lower hA_upper
  have hle_int :
      (∫ (t : ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t : ℝ) in A..(2 * A), s t ∂volume := by
    refine intervalIntegral.integral_mono_on
      (μ := (volume : MeasureTheory.Measure ℝ)) hA_le hφ_int hsqrt ?_
    intro t _ht
    exact φ_le_sqrt t
  have hsqrt_le : (∫ (t : ℝ) in A..(2 * A), s t ∂volume) ≤ (4 * K + 1) * A := by
    have hK : (∫ (t : ℝ) in A..(2 * A), s t ∂volume) ≤ K := by
      simpa [s] using integral_sqrt_two_div_abs_one_sub_le_K_dyadic_middle hA_lower hA_upper
    exact le_trans hK (K_le_four_mul_K_add_one_mul_of_quarter_le hA_lower)
  have hcoef : (4 * K + 1 : ℝ) * A ≤ Cφ * A :=
    mul_le_mul_of_nonneg_right four_mul_K_add_one_le_Cφ (by nlinarith [hA_lower])
  exact le_trans hle_int (le_trans hsqrt_le hcoef)
lemma integral_phi_le_Cφ_mul {A : ℝ} (hA : 0 ≤ A) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  by_cases hA0 : A = 0
  · subst hA0
    simp [Cφ, φ, K]
  cases le_total A (1 / 4 : ℝ) with
  | inl hsmall =>
      exact integral_phi_le_Cφ_mul_small hA hsmall
  | inr hge_quarter =>
      cases le_total (2 : ℝ) A with
      | inl hbig =>
          exact integral_phi_le_Cφ_mul_large hbig
      | inr hA_le_two =>
          exact integral_phi_le_Cφ_mul_middle hge_quarter hA_le_two
open scoped BigOperators
lemma volume_Ioc_two_mul_ne_zero {R : ℝ} (hR : 0 < R) :
    (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)) ≠ 0 := by
  have hpos : (0 : ℝ) < 2 * R - R := by nlinarith [hR]
  simp [Real.volume_Ioc, ENNReal.ofReal_eq_zero, not_le_of_gt hpos]
lemma volume_Ioc_two_mul_diff_finset_ne_zero (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
  have hbad_meas : (volume : MeasureTheory.Measure ℝ) (bad : Set ℝ) = 0 := by
    simpa using (bad.measure_zero (μ := (volume : MeasureTheory.Measure ℝ)))
  have hdiff :
      (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad : Set ℝ))
        = (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)) := by
    simpa [Set.sdiff_eq, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (MeasureTheory.measure_sdiff_null (s := Set.Ioc R (2 * R)) (t := (bad : Set ℝ))
        hbad_meas)
  simpa [hdiff] using volume_Ioc_two_mul_ne_zero hR
lemma restrict_volume_Ioc_two_mul_diff_finset_ne_zero (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
  have hsubset : Set.Ioc R (2 * R) \ (bad : Set ℝ) ⊆ Set.Ioc R (2 * R) := by
    intro r hr
    exact hr.1
  have hinter :
      (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ∩ Set.Ioc R (2 * R)
        = (Set.Ioc R (2 * R) \ (bad : Set ℝ)) := by
    exact Set.inter_eq_left.mpr hsubset
  simpa [MeasureTheory.Measure.restrict_apply, measurableSet_Ioc, hinter] using
    volume_Ioc_two_mul_diff_finset_ne_zero bad hR
lemma integral_phi_div_le_Cφ_mul {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (∫ (r : ℝ) in R..(2 * R), φ (r / a) ∂volume) ≤ Cφ * R := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hrew :
      (∫ (r : ℝ) in R..(2 * R), φ (r / a) ∂volume)
        = a * (∫ (t : ℝ) in (R / a)..(2 * R / a), φ t ∂volume) := by
    simp [smul_eq_mul, mul_left_comm, mul_comm, div_eq_mul_inv, ha0]
  rw [hrew]
  have hA : 0 ≤ R / a := by
    exact div_nonneg hR ha.le
  have hle : (∫ (t : ℝ) in (R / a)..(2 * (R / a)), φ t ∂volume) ≤ Cφ * (R / a) :=
    integral_phi_le_Cφ_mul (A := R / a) hA
  have hEq : (2 * R / a) = 2 * (R / a) := by ring
  have hle' :
      (∫ (t : ℝ) in (R / a)..(2 * R / a), φ t ∂volume) ≤ Cφ * (R / a) := by
    simpa [hEq] using hle
  have ha_nonneg : 0 ≤ a := ha.le
  have := mul_le_mul_of_nonneg_left hle' ha_nonneg
  have hRHS : a * (Cφ * (R / a)) = Cφ * R := by
    field_simp [ha0]
  simpa [hRHS, mul_assoc, mul_left_comm, mul_comm] using this
lemma intervalIntegrable_sum_mul_phi_div
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (∑ i ∈ s, fun r : ℝ => w i * φ (r / a i))
      volume R (2 * R) := by
  refine IntervalIntegrable.sum (μ := volume) (a := R) (b := 2 * R)
    (s := s) (f := fun i : ι => fun r : ℝ => w i * φ (r / a i)) ?_
  intro i hi
  have hφi : IntervalIntegrable (fun r : ℝ => φ (r / a i)) volume R (2 * R) :=
    intervalIntegrable_phi_div (a := a i) (R := R) (ha i hi) hR
  simpa [mul_assoc] using hφi.const_mul (w i)
lemma integral_sum_mul_phi_div_le_Cφ_mul_sum
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in R..(2 * R), (∑ i ∈ s, fun r : ℝ => w i * φ (r / a i)) r ∂volume)
      ≤ Cφ * (∑ i ∈ s, w i) * R := by
  have hint : ∀ i ∈ s, IntervalIntegrable (fun r : ℝ => w i * φ (r / a i))
      volume R (2 * R) := by
    intro i hi
    have hφi : IntervalIntegrable (fun r : ℝ => φ (r / a i)) volume R (2 * R) :=
      intervalIntegrable_phi_div (a := a i) (R := R) (ha i hi) hR
    simpa [mul_assoc] using hφi.const_mul (w i)
  have hsum_int :
      (∫ r in R..(2 * R), (∑ i ∈ s, fun r : ℝ => w i * φ (r / a i)) r ∂volume)
        = ∑ i ∈ s, ∫ r in R..(2 * R), (fun r : ℝ => w i * φ (r / a i)) r
            ∂volume := by
    simpa using
      (intervalIntegral.integral_finsetSum (μ := volume) (a := R) (b := 2 * R)
        (s := s) (f := fun i : ι => fun r : ℝ => w i * φ (r / a i)) hint)
  rw [hsum_int]
  have hsum_le :
      (∑ i ∈ s, ∫ r in R..(2 * R), (fun r : ℝ => w i * φ (r / a i)) r ∂volume)
        ≤ ∑ i ∈ s, w i * (Cφ * R) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hphi :
        (∫ r in R..(2 * R), φ (r / a i) ∂volume) ≤ Cφ * R :=
      integral_phi_div_le_Cφ_mul (a := a i) (R := R) (ha i hi) hR
    have := mul_le_mul_of_nonneg_left hphi (hw i hi)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  refine le_trans hsum_le ?_
  have : (∑ i ∈ s, w i * (Cφ * R)) = Cφ * (∑ i ∈ s, w i) * R := by
    calc
      (∑ i ∈ s, w i * (Cφ * R)) = (∑ i ∈ s, w i) * (Cφ * R) := by
        simp [Finset.sum_mul]
      _ = Cφ * (∑ i ∈ s, w i) * R := by
        ac_rfl
  exact le_of_eq this
lemma exists_radius_Ioc_sum_mul_phi_div_le_Cφ_mul_sum_avoid
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i)
    (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Set.Ioc R (2 * R), r ∉ bad ∧
      (∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i) := by
  by_contra hbad
  have hforall :
      ∀ r ∈ Set.Ioc R (2 * R), r ∉ bad →
        Cφ * (∑ i ∈ s, w i) < (∑ i ∈ s, w i * φ (r / a i)) := by
    intro r hr hrbad
    have : ¬(∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i) := by
      intro hle
      exact hbad ⟨r, hr, hrbad, hle⟩
    exact lt_of_not_ge this
  let g : ℝ → ℝ := ∑ i ∈ s, fun r : ℝ => w i * φ (r / a i)
  have hg_int : IntervalIntegrable g volume R (2 * R) := by
    simpa [g] using intervalIntegrable_sum_mul_phi_div s w a ha hR.le
  have hconst_int :
      IntervalIntegrable (fun _r : ℝ => Cφ * (∑ i ∈ s, w i)) volume R (2 * R) :=
    intervalIntegrable_const
  have hlt_meas :
      (volume.restrict (Set.Ioc R (2 * R)))
        {r | Cφ * (∑ i ∈ s, w i) < g r} ≠ 0 := by
    have hall : Set.Ioc R (2 * R) \ (bad : Set ℝ) ⊆ {r | Cφ * (∑ i ∈ s, w i) < g r} := by
      intro r hr
      have hrIoc : r ∈ Set.Ioc R (2 * R) := hr.1
      have hrbad : r ∉ bad := by simpa using hr.2
      simpa [g] using hforall r hrIoc hrbad
    have hle :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ))
          ≤ (volume.restrict (Set.Ioc R (2 * R))) {r | Cφ * (∑ i ∈ s, w i) < g r} :=
      MeasureTheory.measure_mono hall
    have hpos' :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
      exact restrict_volume_Ioc_two_mul_diff_finset_ne_zero bad hR
    intro hzero
    have : (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) = 0 :=
      le_antisymm (le_trans hle (le_of_eq hzero)) (by positivity)
    exact hpos' this
  have hlt_int :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume)
        < ∫ r in R..(2 * R), g r ∂volume := by
    have hab : R ≤ 2 * R := by nlinarith [hR.le]
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero (μ := volume)
      (a := R) (b := 2 * R) (f := fun _ => (Cφ * (∑ i ∈ s, w i))) (g := g)
      hab hconst_int hg_int ?_ hlt_meas
    have hmem : ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∈ Set.Ioc R (2 * R) :=
      MeasureTheory.ae_restrict_mem (by simp)
    have hnotBad :
        ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∉ (bad : Set ℝ) := by
      simpa using
        (bad.finite_toSet.countable.ae_notMem (μ := (volume.restrict (Set.Ioc R (2 * R)))))
    filter_upwards [hmem, hnotBad] with r hrIoc hrNotBad
    have hrNotBad' : r ∉ bad := by simpa using hrNotBad
    exact le_of_lt (by simpa [g] using hforall r hrIoc hrNotBad')
  have hconst_eval :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume) = Cφ * (∑ i ∈ s, w i) * R := by
    simp [intervalIntegral.integral_const, sub_eq_add_neg, mul_comm]
    ring
  have hg_le :
      (∫ r in R..(2 * R), g r ∂volume) ≤ Cφ * (∑ i ∈ s, w i) * R := by
    simpa [g] using integral_sum_mul_phi_div_le_Cφ_mul_sum s w a hw ha hR.le
  have : ¬(Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R) := lt_irrefl _
  have hcontra : Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R := by
    have := hlt_int
    simpa [hconst_eval] using (this.trans_le hg_le)
  exact this hcontra
end CartanBound
end Complex
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanInverseFactorBound -/
section
noncomputable section
namespace Complex.Hadamard
open Complex Real
lemma max_one_norm_div_pow_le_one_add_rpow
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r)
    (hmτ : (m : ℝ) ≤ τ) :
    max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ := by
  by_cases hx : ‖u / a‖ ≤ 1
  · have hpowm_le1 : ‖u / a‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg (u / a)) hx
    have hr0 : 0 ≤ r := by simpa [hur] using (norm_nonneg u)
    have hbase : 0 ≤ r / ‖a‖ := div_nonneg hr0 (norm_nonneg a)
    have hnonneg : 0 ≤ (r / ‖a‖) ^ τ := Real.rpow_nonneg hbase τ
    have hle1 : (1 : ℝ) ≤ 1 + (r / ‖a‖) ^ τ := le_add_of_nonneg_right hnonneg
    have hle2 : ‖u / a‖ ^ m ≤ 1 + (r / ‖a‖) ^ τ := hpowm_le1.trans hle1
    exact (max_le_iff).2 ⟨hle1, hle2⟩
  · have hx1 : 1 < ‖u / a‖ := lt_of_not_ge hx
    have hpow :
        (‖u / a‖ : ℝ) ^ (m : ℝ) ≤ (‖u / a‖ : ℝ) ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1) hmτ
    have hpow' : ‖u / a‖ ^ m ≤ (‖u / a‖ : ℝ) ^ τ := by
      simpa [Real.rpow_natCast] using hpow
    have hmax_add : max 1 (‖u / a‖ ^ m) ≤ 1 + ‖u / a‖ ^ m := by
      refine max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have : max 1 (‖u / a‖ ^ m) ≤ 1 + (‖u / a‖ : ℝ) ^ τ :=
      hmax_add.trans (by nlinarith [hpow'])
    simpa [norm_div, hur] using this
lemma norm_inv_weierstrassFactor_le_exp_near
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r) (ha : a ≠ 0) (hr : r ≠ ‖a‖)
    (hmτ : (m : ℝ) ≤ τ) :
    ‖(weierstrassFactor m (u / a))⁻¹‖
      ≤ Real.exp (CartanBound.φ (r / ‖a‖) + (m : ℝ) * (1 + (r / ‖a‖) ^ τ)) := by
  have hlog_one :
      Real.log ‖(1 : ℂ) - u / a‖ ≥ -CartanBound.φ (r / ‖a‖) :=
    CartanBound.log_norm_one_sub_div_ge_neg_phi (hur := hur) (ha := ha) (hr := hr)
  have hbase :=
    log_norm_weierstrassFactor_ge_log_norm_one_sub_sub (m := m) (z := (u / a))
  have hlogE :
      Real.log ‖weierstrassFactor m (u / a)‖
        ≥ -CartanBound.φ (r / ‖a‖) - (m : ℝ) * max 1 (‖u / a‖ ^ m) := by
    have hpls :=
      norm_partialLogSum_le_nat_mul_max_one_norm_pow m (u / a)
    linarith [hbase, hlog_one, hpls]
  have hmax :
      max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ :=
    max_one_norm_div_pow_le_one_add_rpow (m := m) (τ := τ) (r := r) (u := u) (a := a) hur hmτ
  have hneglog :
      -Real.log ‖weierstrassFactor m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m : ℝ) * (1 + (r / ‖a‖) ^ τ) := by
    have : -Real.log ‖weierstrassFactor m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m : ℝ) * max 1 (‖u / a‖ ^ m) := by
      linarith [hlogE]
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    exact this.trans (by nlinarith [mul_le_mul_of_nonneg_left hmax hm0])
  have hpos : 0 < ‖weierstrassFactor m (u / a)‖ := by
    have : weierstrassFactor m (u / a) ≠ 0 := by
      intro h0
      have : u / a = (1 : ℂ) := (weierstrassFactor_eq_zero_iff m (u / a)).1 h0
      have : u = a := (div_eq_one_iff_eq ha).1 this
      have : r = ‖a‖ := by simpa [this] using hur.symm
      exact (hr this).elim
    exact norm_pos_iff.2 this
  have hEq :
      ‖(weierstrassFactor m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖weierstrassFactor m (u / a)‖) := by
    simp [norm_inv, Real.exp_neg, Real.exp_log hpos]
  have := Real.exp_le_exp.2 hneglog
  simpa [hEq] using this
lemma norm_inv_weierstrassFactor_le_exp_far
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r) (ha : a ≠ 0)
    (hz : ‖u / a‖ ≤ (1 / 2 : ℝ)) (hτ_le : τ ≤ (m + 1 : ℝ)) :
    ‖(weierstrassFactor m (u / a))⁻¹‖ ≤ Real.exp ((2 : ℝ) * (r / ‖a‖) ^ τ) := by
  by_cases hu : u = 0
  · subst hu
    have hr0 : r = 0 := by simpa [hur] using (norm_zero : ‖(0 : ℂ)‖ = 0)
    subst hr0
    have h0 : 0 ≤ ((0 : ℝ) / ‖a‖) ^ τ := by
      exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 0 / ‖a‖) τ
    have h0' : 0 ≤ (2 : ℝ) * ((0 : ℝ) / ‖a‖) ^ τ := mul_nonneg (by norm_num) h0
    have hexp : (1 : ℝ) ≤ Real.exp ((2 : ℝ) * ((0 : ℝ) / ‖a‖) ^ τ) :=
      (Real.one_le_exp_iff).2 h0'
    simpa using hexp
  have hlogE :=
    log_norm_weierstrassFactor_ge_neg_two_pow (m := m) (z := (u / a)) hz
  have hneglog : -Real.log ‖weierstrassFactor m (u / a)‖ ≤ (2 : ℝ) * (r / ‖a‖) ^ τ := by
    have h1 : -Real.log ‖weierstrassFactor m (u / a)‖ ≤ (2 : ℝ) * ‖u / a‖ ^ (m + 1) := by
      linarith [hlogE]
    set x : ℝ := ‖u / a‖
    have hx1 : x ≤ 1 := le_trans (by simpa [x] using hz) (by norm_num)
    have hxpos : 0 < x := by
      simpa [x] using (norm_pos_iff.2 (div_ne_zero hu ha))
    have hτ_le' : τ ≤ ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hτ_le
    have hpow_rpow : x ^ ((m + 1 : ℕ) : ℝ) ≤ x ^ τ :=
      Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hτ_le'
    have hpow : x ^ (m + 1) ≤ x ^ τ := by
      simpa [← Real.rpow_natCast] using hpow_rpow
    have h2x : (2 : ℝ) * x ^ (m + 1) ≤ (2 : ℝ) * x ^ τ :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : (2 : ℝ) * ‖u / a‖ ^ (m + 1) ≤ (2 : ℝ) * (‖u / a‖ : ℝ) ^ τ := by
      simpa [x] using h2x
    have h3 : (‖u‖ / ‖a‖) ^ τ = (r / ‖a‖) ^ τ := by
      simp [hur]
    exact (h1.trans h2).trans_eq (by simp [h3])
  have hpos : 0 < ‖weierstrassFactor m (u / a)‖ := by
    have : weierstrassFactor m (u / a) ≠ 0 := by
      intro h0
      have : u / a = (1 : ℂ) := (weierstrassFactor_eq_zero_iff m (u / a)).1 h0
      have : u = a := (div_eq_one_iff_eq ha).1 this
      have : (‖u / a‖ : ℝ) = 1 := by simpa [this] using (by simp [ha])
      linarith [hz, this]
    exact norm_pos_iff.2 this
  have hEq :
      ‖(weierstrassFactor m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖weierstrassFactor m (u / a)‖) := by
    simp [norm_inv, Real.exp_neg, Real.exp_log hpos]
  have := Real.exp_le_exp.2 hneglog
  simpa [hEq] using this
end Complex.Hadamard
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanMajorantBound -/
section
noncomputable section
namespace Complex.Hadamard
open scoped BigOperators
open Filter Finset Real Topology
section CartanFiniteSum
variable {α : Type*}
private lemma summable_ite_mem_finset [DecidableEq α] (s : Finset α) (u : α → ℝ) :
    Summable (fun a => if a ∈ s then u a else 0) :=
  summable_of_ne_finset_zero (s := s) fun a ha => by simp [if_neg ha]
private lemma tsum_ite_mem_finset [DecidableEq α] (s : Finset α) (u : α → ℝ) :
    (∑' a, if a ∈ s then u a else 0) = ∑ a ∈ s, u a := by
  classical
  simpa [Finset.sum_ite] using
    (hasSum_sum_of_ne_finset_zero (s := s) (f := fun a => if a ∈ s then u a else 0)
      fun a ha => by simp [if_neg ha]).tsum_eq
private lemma tsum_add_four (u₁ u₂ u₃ u₄ : α → ℝ)
    (h₁ : Summable u₁) (h₂ : Summable u₂) (h₃ : Summable u₃) (h₄ : Summable u₄) :
    tsum (fun a => ((u₁ a + u₂ a) + u₃ a) + u₄ a)
      = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
  calc
    tsum (fun a => ((u₁ a + u₂ a) + u₃ a) + u₄ a)
        = tsum (fun a => (u₁ a + u₂ a) + (u₃ a + u₄ a)) := by
          simp [add_comm, add_left_comm]
    _ = tsum (fun a => u₁ a + u₂ a) + tsum (fun a => u₃ a + u₄ a) :=
        Summable.tsum_add (h₁.add h₂) (h₃.add h₄)
    _ = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
        rw [Summable.tsum_add h₁ h₂, Summable.tsum_add h₃ h₄]
        ring
end CartanFiniteSum
noncomputable def cartanProductConstant (m : ℕ) (τ Sτ : ℝ) : ℝ :=
  ((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 3) * (Sτ + 1)
lemma cartanProductConstant_nonneg {m : ℕ} {τ Sτ : ℝ} (hSτ : 0 ≤ Sτ) :
    0 ≤ cartanProductConstant m τ Sτ := by
  have hS : 0 ≤ Sτ + 1 := by linarith
  have hA : 0 ≤ (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 3 := by
    have hCφ : 0 ≤ CartanBound.Cφ := le_of_lt CartanBound.Cφ_pos
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have h4τ : 0 ≤ (4 : ℝ) ^ τ := by positivity
    nlinarith [hCφ, hm0, h4τ]
  simpa [cartanProductConstant] using mul_nonneg hA hS
lemma rpow_div_norm_divisorZeroIndex₀_eq
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    (r / ‖divisorZeroIndex₀_val p‖) ^ τ =
      (r ^ τ) * ((‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ) := by
  have hp : 0 ≤ (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) := by positivity
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (Real.mul_rpow (x := r) (y := (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ)) (z := τ) hr hp)
lemma tsum_rpow_div_norm_divisorZeroIndex₀_eq
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r) :
    (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
      = (r ^ τ) * ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
  calc
    (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
        = ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
            (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ := by
            refine tsum_congr ?_
            intro p
            exact rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p
    _ = (r ^ τ) * ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
        simp [tsum_mul_left]
lemma tsum_two_mul_rpow_div_norm_divisorZeroIndex₀_le
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r) (hτ_nonneg : 0 ≤ τ) :
    (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (2 : ℝ) * (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
      ≤ (2 : ℝ) * ((∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have htsum :
      (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (2 : ℝ) * (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
        = (2 : ℝ) * (r ^ τ) * Sτ := by
    calc
      (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (2 : ℝ) * (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
          = (2 : ℝ) * ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
              (r / ‖divisorZeroIndex₀_val p‖) ^ τ := by
              simp [tsum_mul_left]
      _ = (2 : ℝ) * ((r ^ τ) * Sτ) := by
              rw [tsum_rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr]
      _ = (2 : ℝ) * (r ^ τ) * Sτ := by ring
  have hSτ_nonneg : 0 ≤ Sτ :=
    tsum_nonneg (fun _ => Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)
  have h1r : r ^ τ ≤ (1 + r) ^ τ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hτ_nonneg
  have hS : Sτ ≤ Sτ + 1 := by linarith
  have hle : (r ^ τ) * Sτ ≤ (1 + r) ^ τ * (Sτ + 1) :=
    mul_le_mul h1r hS (by linarith) (by positivity)
  rw [htsum]
  have : (2 : ℝ) * (r ^ τ) * Sτ ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
    nlinarith [hle]
  simpa [Sτ, mul_assoc, mul_left_comm, mul_comm] using this
lemma sum_rpow_div_norm_divisorZeroIndex₀_le
    {f : ℂ → ℂ} {r τ : ℝ} (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hr : 0 ≤ r) (hτ_nonneg : 0 ≤ τ)
    (hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    (∑ p ∈ small, (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
      ≤ ((∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have hsum_inv :
      (∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ) ≤ Sτ := by
    have hnn : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        0 ≤ (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ := by
      intro p
      positivity
    simpa [Sτ] using
      (Summable.sum_le_tsum (s := small)
        (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ)
        (fun p _ => hnn p) hsumτ)
  have hsum_eq :
      ∑ p ∈ small, (r / ‖divisorZeroIndex₀_val p‖) ^ τ =
        (r ^ τ) * ∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ := by
    simp [rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr, Finset.mul_sum]
  have h1r : r ^ τ ≤ (1 + r) ^ τ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hτ_nonneg
  have hS : (∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ) ≤ Sτ + 1 := by
    linarith [hsum_inv]
  have hle :
      (r ^ τ) * (∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ)
        ≤ (1 + r) ^ τ * (Sτ + 1) :=
    mul_le_mul h1r hS (by positivity) (by positivity)
  simpa [Sτ, hsum_eq, mul_assoc, mul_left_comm, mul_comm] using hle
lemma add_four_le_add_two_mul_of_le {x₁ x₂ x₃ x₄ A B C : ℝ}
    (h₁ : x₁ ≤ A) (h₂ : x₂ ≤ B) (h₃ : x₃ ≤ B) (h₄ : x₄ ≤ C) :
    x₁ + x₂ + x₃ + x₄ ≤ A + 2 * B + C := by
  nlinarith
lemma cartan_majorant_four_term_bound
    {xφ x0 xm xt Cφ m q Y T : ℝ}
    (hφ : xφ ≤ Cφ * q * Y * T)
    (h0 : x0 ≤ m * q * Y * T)
    (hm : xm ≤ m * q * Y * T)
    (ht : xt ≤ (2 : ℝ) * Y * T) :
    xφ + x0 + xm + xt ≤ (Cφ + (2 : ℝ) * m) * q * Y * T + (2 : ℝ) * Y * T := by
  have h :=
    add_four_le_add_two_mul_of_le hφ h0 hm ht
  have hring :
      Cφ * (q * (Y * T)) + 2 * (m * (q * (Y * T))) + 2 * (Y * T)
        = (Cφ + (2 : ℝ) * m) * (q * (Y * T)) + (2 : ℝ) * (Y * T) := by
    ring
  simpa [mul_assoc, hring] using h
lemma cartan_majorant_add_two_factor (A Y T : ℝ) :
    A * Y * T + (2 : ℝ) * Y * T = ((A + 2) * Y) * T := by
  ring
lemma cartan_majorant_pad_two_to_three {A S T : ℝ} (hS : 0 ≤ S + 1) (hT : 0 ≤ T) :
    ((A + 2) * (S + 1)) * T ≤ ((A + 3) * (S + 1)) * T := by
  have h : (A + 2) * (S + 1) ≤ (A + 3) * (S + 1) := by
    nlinarith
  exact mul_le_mul_of_nonneg_right h hT
lemma cartan_majorant_nonneg
    {f : ℂ → ℂ} {m : ℕ} {τ r : ℝ} (hr : 0 ≤ r)
    (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    letI : DecidableEq (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
    let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    ∀ p, 0 ≤ b p := by
  classical
  dsimp
  intro p
  let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun q => ‖divisorZeroIndex₀_val q‖
  have hap : ap p = ‖divisorZeroIndex₀_val p‖ := rfl
  by_cases hp : p ∈ small
  · have hφ : 0 ≤ CartanBound.φ (r / ap p) := CartanBound.φ_nonneg (t := r / ap p)
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have h1 : 0 ≤ (1 + (r / ap p) ^ τ) := by positivity
    have : 0 ≤ CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ) := by
      nlinarith [hφ, hm0, h1]
    simpa [hap, hp, ap] using this
  · have hbase : 0 ≤ r / ap p := div_nonneg hr (by positivity)
    have hpow : 0 ≤ (r / ap p) ^ τ := Real.rpow_nonneg hbase τ
    have : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := mul_nonneg (by norm_num) hpow
    simpa [hap, hp, ap] using this
lemma cartan_majorant_summable
    {f : ℂ → ℂ} {m : ℕ} {τ r : ℝ} (hr : 0 ≤ r)
    (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    letI : DecidableEq (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
    let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    Summable b := by
  classical
  dsimp
  let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun q => ‖divisorZeroIndex₀_val q‖
  let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p =>
      if p ∈ small then
        CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2 : ℝ) * (r / ap p) ^ τ
  have hb : Summable b := by
    let b₁ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else 0
    let b₂ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then 0 else (2 : ℝ) * (r / ap p) ^ τ
    have hb_decomp : b = fun p => b₁ p + b₂ p := by
      funext p
      by_cases hp : p ∈ small <;> simp [b, b₁, b₂, hp]
    have hb₁ : Summable b₁ := by
      simpa [b₁] using
        summable_ite_mem_finset small
          (fun p => CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ))
    have hb₂ : Summable b₂ := by
      have hconst :
          Summable (fun p =>
            (2 : ℝ) * (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :=
        hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
      refine Summable.of_nonneg_of_le
        (fun p => by
          by_cases hp : p ∈ small
          · simp [b₂, hp]
          · have : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := by positivity
            simpa [b₂, hp] using this)
        (fun p => ?_) hconst
      by_cases hp : p ∈ small
      · have : 0 ≤ (2 : ℝ) * (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by positivity
        simpa [b₂, hp] using this
      · have hrpow : (r / ap p) ^ τ = (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
          simpa [ap] using rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p
        simp [b₂, hp, hrpow, mul_assoc, mul_left_comm, mul_comm]
    simpa [hb_decomp] using hb₁.add hb₂
  refine hb.congr ?_
  intro p
  by_cases hp : p ∈ small <;> simp [b, ap, hp]
lemma cartan_card_small_le
    {f : ℂ → ℂ} {τ R : ℝ} (hRpos : 0 < R) (hτ_nonneg : 0 ≤ τ)
    (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hsmall : ∀ p ∈ small, ‖divisorZeroIndex₀_val p‖ ≤ 4 * R)
    (hsumτ :
      Summable
        (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    (small.card : ℝ)
      ≤ (4 * R) ^ τ
          * ((∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
                ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) + 1) := by
  classical
  set Sτ : ℝ :=
    ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have hsum_le : (∑ p ∈ small, ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) ≤ Sτ := by
    have hnn :
        ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          0 ≤ ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
      intro p
      exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
    simpa [Sτ] using
      (Summable.sum_le_tsum (s := small)
        (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)
        (fun p _ => hnn p) hsumτ)
  have hgeom_sum :
      (small.card : ℝ) ≤ ∑ p ∈ small, (4 * R) ^ τ * ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    have hcard_eq : (small.card : ℝ) = ∑ p ∈ small, (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_le : ‖divisorZeroIndex₀_val p‖ ≤ 4 * R := hsmall p hp
    have hap : 0 < ‖divisorZeroIndex₀_val p‖ :=
      norm_pos_iff.2 (divisorZeroIndex₀_val_ne_zero p)
    have hbase : (1 : ℝ) ≤ (4 * R) / ‖divisorZeroIndex₀_val p‖ := by
      exact (le_div_iff₀ hap).2 (by simpa [mul_one] using hp_le)
    have : (1 : ℝ) ≤ ((4 * R) / ‖divisorZeroIndex₀_val p‖) ^ τ :=
      Real.one_le_rpow hbase hτ_nonneg
    have hdiv :
        ((4 * R) / ‖divisorZeroIndex₀_val p‖) ^ τ =
          (4 * R) ^ τ * (‖divisorZeroIndex₀_val p‖)⁻¹ ^ τ := by
      have h4 : 0 ≤ (4 * R : ℝ) := by nlinarith [le_of_lt hRpos]
      have ha : 0 ≤ (‖divisorZeroIndex₀_val p‖ : ℝ)⁻¹ := by positivity
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (Real.mul_rpow (x := (4 * R : ℝ))
          (y := (‖divisorZeroIndex₀_val p‖ : ℝ)⁻¹) (z := τ) h4 ha)
    have : (1 : ℝ) ≤ (4 * R) ^ τ * ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
      simpa [hdiv] using this
    exact this
  have hgeom :
      (small.card : ℝ) ≤ (4 * R) ^ τ * (∑ p ∈ small, ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
    simpa [Finset.mul_sum] using hgeom_sum
  have hsmall_le : (small.card : ℝ) ≤ (4 * R) ^ τ * Sτ := by
    exact hgeom.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hS_le : (4 * R) ^ τ * Sτ ≤ (4 * R) ^ τ * (Sτ + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have : (small.card : ℝ) ≤ (4 * R) ^ τ * (Sτ + 1) := hsmall_le.trans hS_le
  simpa [Sτ, add_comm, add_left_comm, add_assoc, mul_assoc] using this
lemma cartan_rpow_mul_le
    {τ R r : ℝ} (hRpos : 0 < R) (hrpos : 0 < r) (hR_le_r : R ≤ r) (hτ_nonneg : 0 ≤ τ) :
    (4 * R) ^ τ ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ := by
  have hR_le_1r : R ≤ 1 + r := by linarith [hR_le_r, le_of_lt hrpos]
  have hbase0 : 0 ≤ (4 * R : ℝ) := by nlinarith [le_of_lt hRpos]
  have : (4 * R) ^ τ ≤ (4 * (1 + r)) ^ τ := by
    refine Real.rpow_le_rpow hbase0 ?_ hτ_nonneg
    nlinarith [hR_le_1r]
  have hmul : (4 * (1 + r)) ^ τ = (4 : ℝ) ^ τ * (1 + r) ^ τ := by
    have h4 : 0 ≤ (4 : ℝ) := by norm_num
    have h1 : 0 ≤ (1 + r : ℝ) := by positivity
    simpa [mul_assoc] using
      (Real.mul_rpow (x := (4 : ℝ)) (y := (1 + r : ℝ)) (z := τ) h4 h1)
  simpa [hmul] using this
open Classical in
theorem cartan_sum_majorant_le
    {f : ℂ → ℂ} {m : ℕ} {τ R r : ℝ}
    (hRpos : 0 < R)
    (hrpos : 0 < r)
    (hR_le_r : R ≤ r)
    (hτ_nonneg : 0 ≤ τ)
    (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hsmall_fin : smallSet.Finite)
    (hsmallSet :
      smallSet = {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 4 * R})
    (hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) => ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ))
    (hr_phi :
      let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
      let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
      (∑ p ∈ small, CartanBound.φ (r / a p)) ≤ CartanBound.Cφ * (small.card : ℝ)) :
    let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
    letI : DecidableEq (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
    let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    let Sτ : ℝ := ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
    let Cprod : ℝ := cartanProductConstant m τ Sτ
    ∀ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)),
      (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
  classical
  intro small ap b Sτ Cprod s
  have hr : 0 ≤ r := le_of_lt hrpos
  have hSτ_nonneg : 0 ≤ Sτ :=
    tsum_nonneg (fun _ => Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)
  have hsmall_mem : ∀ p, p ∈ small ↔ p ∈ smallSet := by
    intro p
    simp [small, hsmall_fin.mem_toFinset]
  have hphi_sum :
      (∑ p ∈ small, CartanBound.φ (r / ap p)) ≤ CartanBound.Cφ * (small.card : ℝ) := by
    simpa [small, ap] using hr_phi
  have hb_nonneg : ∀ p, 0 ≤ b p := by
    simpa [ap, b] using (cartan_majorant_nonneg (f := f) (m := m) (τ := τ) (r := r) hr small)
  have hb_summable : Summable b := by
    simpa [ap, b] using
      (cartan_majorant_summable (f := f) (m := m) (τ := τ) (r := r) hr small hsumτ)
  have hsmall_norm : ∀ p ∈ small, ‖divisorZeroIndex₀_val p‖ ≤ 4 * R := by
    intro p hp
    have : p ∈ smallSet := (hsmall_mem p).1 hp
    simpa [hsmallSet] using this
  have hcard_le : (small.card : ℝ) ≤ (4 * R) ^ τ * (Sτ + 1) := by
    simpa [Sτ, mul_assoc, add_assoc, add_left_comm, add_comm] using
      (cartan_card_small_le (f := f) (τ := τ) (R := R) hRpos hτ_nonneg small hsmall_norm hsumτ)
  have hpowR : (4 * R) ^ τ ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ :=
    cartan_rpow_mul_le (τ := τ) (R := R) (r := r) hRpos hrpos hR_le_r hτ_nonneg
  have hcard_le' : (small.card : ℝ) ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1) := by
    have : (4 * R) ^ τ * (Sτ + 1) ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1) := by
      exact mul_le_mul_of_nonneg_right hpowR (by linarith [hSτ_nonneg])
    exact le_trans hcard_le this
  have hb_tsum_le :
      (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b p) ≤ Cprod * (1 + r) ^ τ := by
    let bφ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then CartanBound.φ (r / ap p) else 0
    let b0 : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then (m : ℝ) else 0
    let bmτ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then (m : ℝ) * (r / ap p) ^ τ else 0
    let bt : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => (2 : ℝ) * (r / ap p) ^ τ
    have hb_pointwise : ∀ p, b p ≤ bφ p + b0 p + bmτ p + bt p := by
      intro p
      by_cases hp : p ∈ small
      · have hbase : 0 ≤ r / ap p := div_nonneg hr (by positivity)
        have hx : 0 ≤ (r / ap p) ^ τ := Real.rpow_nonneg hbase τ
        have hpos : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := mul_nonneg (by norm_num) hx
        simp [b, bφ, b0, bmτ, bt, hp]
        nlinarith
      · simp [b, bφ, b0, bmτ, bt, hp]
    have hmaj_summ : Summable (fun p => bφ p + b0 p + bmτ p + bt p) := by
      have hbφ_summ : Summable bφ := by
        simpa [bφ] using summable_ite_mem_finset small (fun p => CartanBound.φ (r / ap p))
      have hb0_summ : Summable b0 := by
        simpa [b0] using summable_ite_mem_finset small (fun _ => (m : ℝ))
      have hbmτ_summ : Summable bmτ := by
        simpa [bmτ] using summable_ite_mem_finset small (fun p => (m : ℝ) * (r / ap p) ^ τ)
      have hbt_summ : Summable bt := by
        have hconst : Summable (fun p =>
            (2 : ℝ) * (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :=
          hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
        refine hconst.congr ?_
        intro p
        simp [bt, ap, rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p,
          mul_assoc, mul_left_comm, mul_comm]
      have h' : Summable (fun p => bφ p + b0 p + (bmτ p + bt p)) :=
        (hbφ_summ.add hb0_summ).add (hbmτ_summ.add hbt_summ)
      simpa [add_assoc] using h'
    have htsum_le :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b p)
          ≤ ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p) :=
      (hasSum_le hb_pointwise hb_summable.hasSum hmaj_summ.hasSum)
    have htsum_bφ :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p)
          = ∑ p ∈ small, CartanBound.φ (r / ap p) := by
      classical
      simpa [bφ] using tsum_ite_mem_finset small (fun p => CartanBound.φ (r / ap p))
    have htsum_b0 :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p)
          = (m : ℝ) * (small.card : ℝ) := by
      classical
      have : (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p) = ∑ p ∈ small, (m : ℝ) := by
        simpa [b0] using tsum_ite_mem_finset small (fun _ => (m : ℝ))
      simp [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have htsum_bmτ :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
          = (m : ℝ) * ∑ p ∈ small, (r / ap p) ^ τ := by
      classical
      have :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
            = ∑ p ∈ small, (m : ℝ) * (r / ap p) ^ τ := by
        simpa [bmτ] using tsum_ite_mem_finset small (fun p => (m : ℝ) * (r / ap p) ^ τ)
      simp [this, Finset.mul_sum]
    have htsum_bt :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bt p)
          ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
      simpa [bt, ap, Sτ] using
        tsum_two_mul_rpow_div_norm_divisorZeroIndex₀_le (f := f) (τ := τ) hr hτ_nonneg
    have hsum_small_rpow_le :
        (∑ p ∈ small, (r / ap p) ^ τ) ≤ (Sτ + 1) * (1 + r) ^ τ := by
      simpa [ap, Sτ] using
        sum_rpow_div_norm_divisorZeroIndex₀_le (f := f) (τ := τ) small hr hτ_nonneg hsumτ
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have hCφ : 0 ≤ CartanBound.Cφ := le_of_lt CartanBound.Cφ_pos
    have hS : 0 ≤ Sτ + 1 := by linarith [hSτ_nonneg]
    have htsum_majorant :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
          ≤ (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1))
              * (1 + r) ^ τ := by
      have hφ_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p)
            ≤ CartanBound.Cφ * (small.card : ℝ) := by
        simpa [htsum_bφ] using hphi_sum
      have hb0_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p)
            ≤ (m : ℝ) * (small.card : ℝ) := by
        simp [htsum_b0]
      have hbmτ_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p) ≤
            (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have h0 :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
              ≤ (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_small_rpow_le hm0
          simpa [htsum_bmτ, mul_assoc, mul_left_comm, mul_comm] using hmul
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ τ :=
          Real.one_le_rpow (by norm_num) hτ_nonneg
        have hscale :
            (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
          have hnonneg : 0 ≤ (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ) := by
            have : 0 ≤ (Sτ + 1) * (1 + r) ^ τ := by positivity
            exact mul_nonneg hm0 this
          simpa [mul_assoc, mul_left_comm, mul_comm] using (mul_le_mul_of_nonneg_right h1 hnonneg)
        exact h0.trans hscale
      have hbt_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bt p)
            ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using htsum_bt
      have hsplit :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            = (∑' p, bφ p) + (∑' p, b0 p) + (∑' p, bmτ p) + (∑' p, bt p) := by
        classical
        have hbφ_summ : Summable bφ := by
          simpa [bφ] using summable_ite_mem_finset small (fun p => CartanBound.φ (r / ap p))
        have hb0_summ : Summable b0 := by
          simpa [b0] using summable_ite_mem_finset small (fun _ => (m : ℝ))
        have hbmτ_summ : Summable bmτ := by
          simpa [bmτ] using summable_ite_mem_finset small (fun p => (m : ℝ) * (r / ap p) ^ τ)
        have hbt_summ : Summable bt := by
          have hconst :
              Summable
                (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
                  (2 : ℝ) * (r ^ τ) * ((‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ)) :=
            hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
          refine hconst.congr ?_
          intro p
          simp [bt, ap, rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p,
            mul_assoc, mul_left_comm, mul_comm]
        exact tsum_add_four bφ b0 bmτ bt hbφ_summ hb0_summ hbmτ_summ hbt_summ
      have hcard_le'' :
          (small.card : ℝ) ≤ (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hcard_le'
      have hφ_le' :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p) ≤
            CartanBound.Cφ * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have : CartanBound.Cφ * (small.card : ℝ) ≤
            CartanBound.Cφ * ((4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          mul_le_mul_of_nonneg_left hcard_le'' hCφ
        exact hφ_le.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have hb0_le' :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p) ≤
            (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have : (m : ℝ) * (small.card : ℝ) ≤ (m : ℝ) * ((4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          mul_le_mul_of_nonneg_left hcard_le'' hm0
        exact hb0_le.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have htsum_majorant' :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            ≤ (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        rw [hsplit]
        set Y : ℝ := Sτ + 1 with hY
        set T : ℝ := (1 + r) ^ τ with hT
        have hφ_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p)
              ≤ CartanBound.Cφ * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using hφ_le'
        have hb0_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using hb0_le'
        have hbmτ_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using hbmτ_le
        have hbt_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bt p) ≤ (2 : ℝ) * Y * T := by
          simpa [hY, hT, mul_assoc] using hbt_le
        have hmain :=
          cartan_majorant_four_term_bound
            (q := (4 : ℝ) ^ τ) hφ_leY hb0_leY hbmτ_leY hbt_leY
        simpa [Y, T, add_assoc] using hmain
      have hring :
          (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ
            = (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ := by
        exact cartan_majorant_add_two_factor
          ((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ) (Sτ + 1) ((1 + r) ^ τ)
      rw [← hring]
      exact htsum_majorant'
    have hCprod' :
        (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ
          ≤ Cprod * (1 + r) ^ τ := by
      simpa [Cprod, cartanProductConstant, mul_assoc, mul_left_comm, mul_comm] using
        cartan_majorant_pad_two_to_three
          (A := (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ)
          (S := Sτ) (T := (1 + r) ^ τ) hS (by positivity)
    exact (le_trans (le_trans htsum_le htsum_majorant) hCprod')
  have hsum_fin_le :
      (∑ p ∈ s, b p) ≤ (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b p) := by
    simpa using
      (Summable.sum_le_tsum (s := s) (f := b) (fun p _ => hb_nonneg p) hb_summable)
  exact hsum_fin_le.trans hb_tsum_le
end Complex.Hadamard
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanProductBound -/
section
noncomputable section
open scoped BigOperators
open Filter Finset Real Topology
lemma Finset.prod_le_exp_sum {α : Type} (s : Finset α) (a : α → ℝ) (b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hab : ∀ x ∈ s, a x ≤ Real.exp (b x)) :
    (∏ x ∈ s, a x) ≤ Real.exp (∑ x ∈ s, b x) := by
  calc
    (∏ x ∈ s, a x) ≤ ∏ x ∈ s, Real.exp (b x) := Finset.prod_le_prod ha hab
    _ = Real.exp (∑ x ∈ s, b x) := by
      simpa using (Real.exp_sum (s := s) (f := b)).symm
lemma hasProd_le_of_prod_le_exp {α : Type} {f : α → ℝ} {a : ℝ}
    (hf : HasProd f a (SummationFilter.unconditional α))
    {B : ℝ} (hB : ∀ s : Finset α, (∏ x ∈ s, f x) ≤ Real.exp B) :
    a ≤ Real.exp B :=
  hasProd_le_of_prod_le (L := (SummationFilter.unconditional α)) hf hB
lemma hasProd_inv_unconditional {α : Type} {fac : α → ℂ} {F : ℂ}
    (hfac : HasProd fac F (SummationFilter.unconditional α)) (hF : F ≠ 0) :
    HasProd (fun x => (fac x)⁻¹) (F⁻¹) (SummationFilter.unconditional α) := by
  change
    Tendsto (fun s : Finset α => ∏ x ∈ s, (fac x)⁻¹)
      (SummationFilter.unconditional α).filter (𝓝 (F⁻¹))
  have hprod :
      Tendsto (fun s : Finset α => ∏ x ∈ s, fac x)
        (SummationFilter.unconditional α).filter (𝓝 F) := by
    simpa [HasProd] using hfac
  have hinv :
      Tendsto (fun s : Finset α => (∏ x ∈ s, fac x)⁻¹)
        (SummationFilter.unconditional α).filter (𝓝 (F⁻¹)) :=
    hprod.inv₀ hF
  refine hinv.congr' (Filter.Eventually.of_forall ?_)
  intro s
  simp [Finset.prod_inv_distrib]
lemma hasProd_norm_inv_unconditional {α : Type} {fac : α → ℂ} {F : ℂ}
    (hfac : HasProd fac F (SummationFilter.unconditional α)) (hF : F ≠ 0) :
    HasProd (fun x => ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α) := by
  change
    Tendsto (fun s : Finset α => ∏ x ∈ s, ‖(fac x)⁻¹‖)
      (SummationFilter.unconditional α).filter (𝓝 ‖F⁻¹‖)
  have hnorm := (hasProd_inv_unconditional hfac hF).norm
  refine hnorm.congr' (Filter.Eventually.of_forall ?_)
  intro s
  simp [norm_inv, Finset.prod_inv_distrib]
lemma hasProd_norm_inv_le_exp_of_pointwise_le_exp {α : Type} {fac : α → ℂ} {F : ℂ}
    (hfac : HasProd fac F (SummationFilter.unconditional α))
    (b : α → ℝ) (B : ℝ)
    (hterm : ∀ x, ‖(fac x)⁻¹‖ ≤ Real.exp (b x))
    (hsum : ∀ s : Finset α, (∑ x ∈ s, b x) ≤ B) :
    ‖F⁻¹‖ ≤ Real.exp B := by
  by_cases hF : F = 0
  · subst hF
    simpa using exp_nonneg B
  have hnorm :
      HasProd (fun x => ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α) :=
    hasProd_norm_inv_unconditional hfac hF
  have hprod : ∀ s : Finset α, (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp B := by
    intro s
    have h0 : ∀ x ∈ s, 0 ≤ ‖(fac x)⁻¹‖ := by intro _ _; positivity
    have h1 : (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp (∑ x ∈ s, b x) := by
      refine Finset.prod_le_exp_sum s (a := fun x => ‖(fac x)⁻¹‖) (b := b) h0 ?_
      intro x hx
      simpa using hterm x
    have h2 : Real.exp (∑ x ∈ s, b x) ≤ Real.exp B :=
      Real.exp_le_exp.2 (hsum s)
    exact h1.trans h2
  exact hasProd_le_of_prod_le_exp hnorm hprod
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.BorelCaratheodory -/
section
open Metric
namespace Complex
public theorem borelCaratheodory_zero_closedBall {f : ℂ → ℂ} {M r R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    (hr : 0 < r) (hlt : r < R) (hM : 0 < M) (hf0 : f 0 = 0)
    (hf_re : ∀ w, ‖w‖ ≤ R → (f w).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := lt_trans hr hlt
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hlt
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    intro w hw
    have hw' : w ∈ Metric.closedBall (0 : ℂ) R := ball_subset_closedBall hw
    exact (hf w hw').differentiableAt.differentiableWithinAt
  have hf_map : Set.MapsTo f (Metric.ball (0 : ℂ) R) {w | w.re ≤ M} := by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact hf_re w hw'.le
  have hbc :=
    borelCaratheodory_zero hM hf_diff hf_map hR hz_ball hf0
  have hzR : ‖z‖ < R := by
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    exact hz_ball
  have hmono : ‖z‖ / (R - ‖z‖) ≤ r / (R - r) := by
    have hrden : 0 < R - r := sub_pos.mpr hlt
    have hden : 0 < R - ‖z‖ := sub_pos.mpr hzR
    rw [div_le_div_iff₀ hden hrden]
    nlinarith [hz, norm_nonneg z]
  have hM' : 0 ≤ 2 * M := mul_nonneg (by norm_num) (le_of_lt hM)
  calc ‖f z‖
      ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hbc
    _ ≤ 2 * M * (r / (R - r)) := by
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hmono hM'
    _ = 2 * M * r / (R - r) := by ring
end Complex
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly -/
section
noncomputable section
namespace Complex
namespace Hadamard
open Complex Real BigOperators Finset Set Filter Topology Metric
open scoped Topology
theorem zero_free_polynomial_growth_is_exp_poly {H : ℂ → ℂ} {n : ℕ}
    (hH : Differentiable ℂ H)
    (h_nonzero : ∀ z, H z ≠ 0)
    (h_bound : ∃ C > 0, ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, H z = Complex.exp (Polynomial.eval z P) := by
  classical
  rcases h_bound with ⟨C, hCpos, hC⟩
  let L : ℂ → ℂ := fun z => deriv H z / H z
  have hderivH : Differentiable ℂ (deriv H) := by
    intro z
    exact ((hH.analyticAt z).deriv).differentiableAt
  have hL : Differentiable ℂ L := by
    simpa [L] using! (hderivH.div hH h_nonzero)
  let h : ℂ → ℂ := fun z => Complex.wedgeIntegral (0 : ℂ) z L
  have hh_deriv : ∀ z, HasDerivAt h (L z) z := by
    intro z
    let r : ℝ := ‖z‖ + 1
    have hrpos : 0 < r := by
      dsimp [r]; linarith [norm_nonneg z]
    have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
      have : dist z (0 : ℂ) < r := by simp [r, dist_zero_right]
      simpa [Metric.mem_ball] using this
    have hconserv : Complex.IsConservativeOn L (Metric.ball (0 : ℂ) r) :=
      (hL.differentiableOn).isConservativeOn
    have hcont : ContinuousOn L (Metric.ball (0 : ℂ) r) :=
      hL.continuous.continuousOn
    simpa [h, r] using hconserv.hasDerivAt_wedgeIntegral (f_cont := hcont) (hz := hz_ball)
  have hh : Differentiable ℂ h := fun z => (hh_deriv z).differentiableAt
  have hderiv_h : ∀ z, deriv h z = L z := fun z => (hh_deriv z).deriv
  let k : ℂ → ℂ := fun z => h z + Complex.log (H 0)
  have hk : Differentiable ℂ k := hh.add_const (Complex.log (H 0))
  have hk_exp : ∀ z, H z = Complex.exp (k z) := by
    let F : ℂ → ℂ := fun z => Complex.exp (k z) / H z
    have hF_deriv : ∀ z, deriv F z = 0 := by
      intro z
      have hH_has : HasDerivAt H (deriv H z) z := (hH z).hasDerivAt
      have hk_has : HasDerivAt k (L z) z := by
        have hh_has : HasDerivAt h (L z) z := hh_deriv z
        simpa [k, L] using hh_has.add_const (Complex.log (H 0))
      have hExp : HasDerivAt (fun w => Complex.exp (k w)) (Complex.exp (k z) * L z) z :=
        (HasDerivAt.cexp hk_has)
      have hDiv := (HasDerivAt.div hExp hH_has (h_nonzero z))
      have :
          deriv F z =
            ((Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z) / (H z) ^ 2 := by
        simpa [F] using! hDiv.deriv
      rw [this]
      have hnum :
          (Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z = 0 := by
        dsimp [L]
        field_simp [h_nonzero z]
        ring
      simp [hnum]
    have hF_diff : Differentiable ℂ F := (hk.cexp).div hH h_nonzero
    have hF_const : ∀ z, F z = F 0 := by
      intro z
      exact is_const_of_deriv_eq_zero hF_diff hF_deriv z 0
    have hF0 : F 0 = 1 := by
      have hh0 : h 0 = 0 := by simp [h, Complex.wedgeIntegral]
      have hk0 : k 0 = Complex.log (H 0) := by simp [k, hh0]
      have hH0 : H 0 ≠ 0 := h_nonzero 0
      simp [F, hk0, Complex.exp_log hH0, hH0]
    intro z
    have : F z = 1 := by simpa [hF0] using (hF_const z)
    have hHz : H z ≠ 0 := h_nonzero z
    have : Complex.exp (k z) / H z = 1 := by simpa [F] using this
    have : Complex.exp (k z) = H z := by
      field_simp [hHz] at this
      simpa using this
    exact this.symm
  have hk_re_bound : ∀ z, (k z).re ≤ C * (1 + ‖z‖) ^ n := by
    intro z
    have hHz : H z ≠ 0 := h_nonzero z
    have hpos : 0 < ‖H z‖ := norm_pos_iff.mpr hHz
    have hlog_le : Real.log ‖H z‖ ≤ C * (1 + ‖z‖) ^ n := by
      have := Real.log_le_log hpos (hC z)
      simpa [Real.log_exp] using this
    have hlog_eq : Real.log ‖H z‖ = (k z).re := by
      have : ‖H z‖ = Real.exp (k z).re := by
        simpa [hk_exp z] using (Complex.norm_exp (k z))
      calc
        Real.log ‖H z‖ = Real.log (Real.exp (k z).re) := by simp [this]
        _ = (k z).re := by simp
    simpa [hlog_eq] using hlog_le
  have hk_iteratedDeriv_eq_zero : ∀ m : ℕ, n < m → iteratedDeriv m k 0 = 0 := by
    intro m hm
    have hm' : 0 < (m - n : ℕ) := Nat.sub_pos_of_lt hm
    have hmne : m - n ≠ 0 := (Nat.pos_iff_ne_zero.1 hm')
    let f : ℂ → ℂ := fun z => k z - k 0
    have hf : Differentiable ℂ f := hk.sub_const (k 0)
    have hf0 : f 0 = 0 := by simp [f]
    have hf_re_bound : ∀ R : ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R → (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
      intro R hRpos z hzR
      have hkz : (k z).re ≤ C * (1 + ‖z‖) ^ n := hk_re_bound z
      have hkz' : (k z).re ≤ C * (1 + R) ^ n := by
        have h1 : (1 + ‖z‖ : ℝ) ≤ 1 + R := by linarith
        have hpow : (1 + ‖z‖ : ℝ) ^ n ≤ (1 + R) ^ n :=
          pow_le_pow_left₀ (by linarith [norm_nonneg z]) h1 n
        exact hkz.trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hCpos))
      have hRe0 : -(k 0).re ≤ ‖k 0‖ := by
        have habs : |(k 0).re| ≤ ‖k 0‖ := Complex.abs_re_le_norm (k 0)
        have hneg : -(k 0).re ≤ |(k 0).re| := by simpa using (neg_le_abs (k 0).re)
        exact hneg.trans habs
      have : (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
        have : (f z).re = (k z).re - (k 0).re := by simp [f, sub_eq_add_neg]
        nlinarith [this, hkz', hRe0]
      exact this
    have hf_bound_on_ball : ∀ R : ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R / 2 → ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
      intro R hRpos z hz
      have hR2pos : 0 < R / 2 := by nlinarith
      have hlt : R / 2 < R := by nlinarith
      have hMpos : 0 < (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        have : 0 ≤ C * (1 + R) ^ n := by
          refine mul_nonneg (le_of_lt hCpos) ?_
          exact pow_nonneg (by linarith) _
        nlinarith [this, norm_nonneg (k 0)]
      have hf_anal : AnalyticOnNhd ℂ f (Metric.closedBall 0 R) := by
        intro w _hw
        exact (hf.analyticAt w)
      have hf_re : ∀ w, ‖w‖ ≤ R → (f w).re ≤ (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        intro w hw
        have := hf_re_bound R hRpos w hw
        linarith
      have hf_bc :=
        borelCaratheodory_zero_closedBall (f := f) (r := R / 2) (R := R)
          (M := (C * (1 + R) ^ n + ‖k 0‖ + 1))
          hf_anal hR2pos hlt hMpos hf0 hf_re (z := z) hz
      have hconst :
          2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) * (R / 2) / (R - R / 2)
            = 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        field_simp [hRpos.ne'] ; ring
      simpa [hconst] using hf_bc
    have hCauchy : ∀ R : ℝ, 0 < R →
        ‖iteratedDeriv m f 0‖ ≤
          (m.factorial : ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m := by
      intro R hRpos
      have hR2pos : 0 < R / 2 := by nlinarith
      have hf_diffCont : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) (R / 2)) := hf.diffContOnCl
      have hbound_sphere :
          ∀ z ∈ Metric.sphere (0 : ℂ) (R / 2),
            ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        intro z hz
        have hz' : ‖z‖ ≤ R / 2 := by
          simpa [Metric.mem_sphere, dist_zero_right] using (le_of_eq hz)
        exact hf_bound_on_ball R hRpos z hz'
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := m) (c := (0 : ℂ))
          (R := R / 2) (C := 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1))
          (hR := hR2pos) hf_diffCont hbound_sphere)
    have hf_iter_eq : iteratedDeriv m f 0 = 0 := by
      by_contra hne
      have ha : 0 < ‖iteratedDeriv m f 0‖ := norm_pos_iff.2 hne
      let RHS : ℝ → ℝ := fun R =>
        (m.factorial : ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m
      have hle_RHS : ∀ R : ℝ, 0 < R → ‖iteratedDeriv m f 0‖ ≤ RHS R := by
        intro R hRpos
        simpa [RHS] using hCauchy R hRpos
      have hRHS_tendsto : Tendsto RHS atTop (𝓝 0) := by
        let K : ℝ := ‖k 0‖ + 1
        have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le n) hm
        have hm0 : m ≠ 0 := ne_of_gt hmpos
        have hratio : Tendsto (fun R : ℝ => R ^ n / (R / 2) ^ m) atTop (𝓝 0) := by
          have hident :
              (fun R : ℝ => R ^ n / (R / 2) ^ m) = fun R : ℝ => (2 : ℝ) ^ m * (R ^ n / R ^ m) := by
            funext R
            simp [div_eq_mul_inv, mul_pow, mul_assoc, mul_comm]
          have hmain : Tendsto (fun R : ℝ => R ^ n / R ^ m) atTop (𝓝 0) := by
            have hp : m - n ≠ 0 := (Nat.pos_iff_ne_zero.1 (Nat.sub_pos_of_lt hm))
            have hmain' : Tendsto (fun R : ℝ => (R ^ (m - n))⁻¹) atTop (𝓝 0) := by
              simpa using (tendsto_pow_neg_atTop (𝕜 := ℝ) (n := m - n) hp)
            have hEq : (fun R : ℝ => (R ^ (m - n))⁻¹) =ᶠ[atTop] fun R : ℝ => R ^ n / R ^ m := by
              have hEq' : (fun R : ℝ => R ^ n / R ^ m) =ᶠ[atTop] fun R : ℝ => (R ^ (m - n))⁻¹ := by
                filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
                have hle : n ≤ m := le_of_lt hm
                have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hle
                have hn0 : R ^ n ≠ 0 := pow_ne_zero n hR
                calc
                  R ^ n / R ^ m = R ^ n / R ^ (n + (m - n)) := by simp [hm_eq]
                  _ = R ^ n * ((R ^ (m - n))⁻¹ * (R ^ n)⁻¹) := by
                        simp [pow_add, div_eq_mul_inv, mul_comm]
                  _ = (R ^ (m - n))⁻¹ := by
                        ring_nf
                        simp [hn0]
              exact hEq'.symm
            exact Filter.Tendsto.congr' hEq hmain'
          have : Tendsto (fun R : ℝ => (2 : ℝ) ^ m * (R ^ n / R ^ m)) atTop (𝓝 ((2 : ℝ) ^ m * 0)) :=
            tendsto_const_nhds.mul hmain
          simpa [hident] using this
        have hinv : Tendsto (fun R : ℝ => ((R / 2) ^ m)⁻¹) atTop (𝓝 0) := by
          have hdiv : Tendsto (fun R : ℝ => R / 2) atTop atTop :=
            (tendsto_id.atTop_div_const (r := (2 : ℝ)) (by norm_num : (0 : ℝ) < 2))
          have hpow : Tendsto (fun R : ℝ => (R / 2) ^ m) atTop atTop :=
            (Filter.tendsto_pow_atTop (α := ℝ) (n := m) hm0).comp hdiv
          simpa using! hpow.inv_tendsto_atTop
        have hdiv : Tendsto (fun R : ℝ => (1 + R) / R) atTop (𝓝 (1 : ℝ)) := by
          have hinv' : Tendsto (fun R : ℝ => (R : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
          have hadd : Tendsto (fun R : ℝ => (1 : ℝ) + (R : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
            simpa using (tendsto_const_nhds.add hinv')
          have hEq : (fun R : ℝ => (1 + R) / R) =ᶠ[atTop] fun R : ℝ => (1 : ℝ) + (R : ℝ)⁻¹ := by
            filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
            field_simp [hR]; ring
          exact Filter.Tendsto.congr' hEq.symm hadd
        have hdiv_pow : Tendsto (fun R : ℝ => ((1 + R) / R) ^ n) atTop (𝓝 (1 : ℝ)) := by
          simpa using (hdiv.pow n)
        have hone_add_ratio :
            Tendsto (fun R : ℝ => (1 + R) ^ n / (R / 2) ^ m) atTop (𝓝 (0 : ℝ)) := by
          have hEq :
              (fun R : ℝ => (1 + R) ^ n / (R / 2) ^ m)
                =ᶠ[atTop] fun R : ℝ => ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m) := by
            filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
            have hRpow : (R ^ n : ℝ) ≠ 0 := pow_ne_zero n hR
            have hident :
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m) = (1 + R) ^ n / (R / 2) ^ m := by
              calc
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m)
                    = ((1 + R) ^ n / R ^ n) * (R ^ n / (R / 2) ^ m) := by
                        simp [div_pow]
                _ = ((1 + R) ^ n * R ^ n) / (R ^ n * (R / 2) ^ m) := by
                        simp [div_mul_div_comm, mul_comm]
                _ = ((1 + R) ^ n * R ^ n) / ((R / 2) ^ m * R ^ n) := by
                        simp [mul_comm]
                _ = (1 + R) ^ n / (R / 2) ^ m := by
                        simpa [mul_assoc, mul_comm, mul_left_comm] using
                          (mul_div_mul_right (a := (1 + R) ^ n) (b := (R / 2) ^ m) hRpow)
            exact hident.symm
          have hmul :
              Tendsto
                (fun R : ℝ => ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m))
                atTop (𝓝 (0 : ℝ)) := by
            simpa [mul_zero] using (hdiv_pow.mul hratio)
          exact Filter.Tendsto.congr' hEq.symm hmul
        have h1 : Tendsto (fun R : ℝ => C * ((1 + R) ^ n / (R / 2) ^ m)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hone_add_ratio)
        have h2 : Tendsto (fun R : ℝ => K * ((R / 2) ^ m)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hinv)
        have hsum :
            Tendsto
              (fun R : ℝ => C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹)
              atTop (𝓝 0) := by
          simpa using (h1.add h2)
        have hrew :
            (fun R : ℝ => (C * (1 + R) ^ n + K) / (R / 2) ^ m)
              = fun R : ℝ => C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹ := by
          funext R
          simp [div_eq_mul_inv, mul_add, mul_assoc, mul_comm]
        have hbase : Tendsto (fun R : ℝ => (C * (1 + R) ^ n + K) / (R / 2) ^ m) atTop (𝓝 0) := by
          simpa [hrew] using hsum
        have hconst :
            Tendsto (fun _ : ℝ => (m.factorial : ℝ) * (2 : ℝ)) atTop
              (𝓝 ((m.factorial : ℝ) * (2 : ℝ))) := tendsto_const_nhds
        have hmul : Tendsto (fun R : ℝ => ((m.factorial : ℝ) * (2 : ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m)) atTop (𝓝 0) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using (hconst.mul hbase)
        have hRHS_rw : RHS = fun R : ℝ => ((m.factorial : ℝ) * (2 : ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m) := by
          funext R
          dsimp [RHS, K]
          ring_nf
        simpa [hRHS_rw] using hmul
      have hsmall : ∀ᶠ R in atTop, RHS R < ‖iteratedDeriv m f 0‖ / 2 :=
        (tendsto_order.1 hRHS_tendsto).2 _ (half_pos ha)
      have hle_eventually : ∀ᶠ R in atTop, ‖iteratedDeriv m f 0‖ ≤ RHS R := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hRpos
        exact hle_RHS R hRpos
      rcases (hle_eventually.and hsmall).exists with ⟨R, hle, hlt⟩
      have : ‖iteratedDeriv m f 0‖ < ‖iteratedDeriv m f 0‖ :=
        (lt_of_le_of_lt hle hlt).trans (half_lt_self ha)
      exact lt_irrefl _ this
    have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le n) hm
    have hm0 : m ≠ 0 := ne_of_gt hmpos
    have hkcd : ContDiffAt ℂ (↑m) k (0 : ℂ) := (hk.analyticAt 0).contDiffAt
    have hccd : ContDiffAt ℂ (↑m) (fun _ : ℂ => k 0) (0 : ℂ) := contDiffAt_const
    have hsub :
        iteratedDeriv m f 0 =
          iteratedDeriv m k 0 - iteratedDeriv m (fun _ : ℂ => k 0) 0 := by
      simpa [f] using! (iteratedDeriv_sub (n := m) (x := (0 : ℂ)) hkcd hccd)
    have hconst0 : iteratedDeriv m (fun _ : ℂ => k 0) 0 = 0 := by
      simp [iteratedDeriv_const, hm0]
    have hf_eq : iteratedDeriv m f 0 = iteratedDeriv m k 0 := by
      simp [hsub, hconst0]
    simpa [hf_eq] using hf_iter_eq
  let P : Polynomial ℂ :=
    ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)
  have hPdeg : P.natDegree ≤ n := by
    have hnat :
        P.natDegree ≤
          Finset.fold max 0
            (fun m : ℕ =>
              (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)) := by
      simpa [P, Function.comp] using
        (Polynomial.natDegree_sum_le (s := Finset.range (n + 1))
          (f := fun m : ℕ =>
            Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)))
    have hfold :
        Finset.fold max 0
            (fun m : ℕ =>
              (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)) ≤ n := by
      refine (Finset.fold_max_le (f := fun m : ℕ =>
        (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
        (b := 0) (s := Finset.range (n + 1)) (c := n)).2 ?_
      refine ⟨Nat.zero_le n, ?_⟩
      intro m hm
      have hmon :
          (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree ≤ m :=
        Polynomial.natDegree_monomial_le _
      have hm_le : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
      exact hmon.trans hm_le
    exact hnat.trans hfold
  have hk_poly : ∀ z, k z = Polynomial.eval z P := by
    intro z
    have htaylor := Complex.taylorSeries_eq_of_entire' (c := (0 : ℂ)) (z := z) hk
    have htail : ∀ m : ℕ, m ∉ Finset.range (n + 1) →
        ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m) = 0 := by
      intro m hm'
      have hmgt : n < m := by
        have : n + 1 ≤ m := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hm')
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) this
      have hz : iteratedDeriv m k 0 = 0 := hk_iteratedDeriv_eq_zero m hmgt
      simp [hz]
    have htsum :
        (∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m)
          = ∑ m ∈ Finset.range (n + 1), (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m := by
      simpa [sub_zero] using (tsum_eq_sum (s := Finset.range (n + 1)) htail)
    have hfinite :
        k z = ∑ m ∈ Finset.range (n + 1), (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m := by
      calc
        k z = ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m := by
          simpa using htaylor.symm
        _ = _ := htsum
    have hEval :
        Polynomial.eval z P =
          ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0) := by
      classical
      change Polynomial.eval₂ (RingHom.id ℂ) z P = _
      let φ : Polynomial ℂ →+* ℂ := Polynomial.eval₂RingHom (RingHom.id ℂ) z
      change φ P = _
      simp [P, φ, Polynomial.eval₂_monomial, mul_comm]
    have hfinite' :
        k z = ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hfinite
    simpa [hEval] using hfinite'
  refine ⟨P, hPdeg, ?_⟩
  intro z
  have : H z = Complex.exp (k z) := by simp [hk_exp z]
  simp [this, hk_poly z]
end Hadamard
end Complex
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly.Growth -/
section
noncomputable section
namespace Complex
namespace Hadamard
open Complex Real BigOperators Finset Set Filter Topology Metric
open scoped Topology
open Polynomial
private lemma exists_pow_eq_complex {n : ℕ} (hn : 0 < n) (w : ℂ) : ∃ z : ℂ, z ^ n = w := by
  classical
  by_cases hw : w = 0
  · subst hw
    refine ⟨0, ?_⟩
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp [hn0]
  · refine ⟨Complex.exp (Complex.log w / n), ?_⟩
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    calc
      (Complex.exp (Complex.log w / n)) ^ n
          = Complex.exp ((n : ℂ) * (Complex.log w / n)) := by
              simpa using (Complex.exp_nat_mul (Complex.log w / n) n).symm
      _ = Complex.exp (Complex.log w) := by
            have : (n : ℂ) * (Complex.log w / n) = Complex.log w := by
              field_simp [hn0]
            simp [this]
      _ = w := by simpa using (Complex.exp_log hw)
private lemma mul_conj_div_norm (a : ℂ) (ha : a ≠ 0) :
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ)) = (‖a‖ : ℂ) := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnorm_ne : (‖a‖ : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hnorm_pos)
  have hmul : a * (starRingEnd ℂ) a = (Complex.normSq a : ℂ) :=
    Complex.mul_conj a
  have hcast : (Complex.normSq a : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (Complex.normSq_eq_norm_sq a)
  have hdiv : ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) = (‖a‖ : ℂ) := by
    have : ((‖a‖ ^ 2 : ℝ) : ℂ) = (‖a‖ : ℂ) * (‖a‖ : ℂ) := by
      simp [pow_two]
    calc
      ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ)
          = ((‖a‖ : ℂ) * (‖a‖ : ℂ)) / (‖a‖ : ℂ) := by simp [this]
      _ = (‖a‖ : ℂ) := by
            field_simp [hnorm_ne]
  calc
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ))
        = (a * (starRingEnd ℂ) a) / (‖a‖ : ℂ) := by
            simp [div_eq_mul_inv, mul_assoc]
    _ = (Complex.normSq a : ℂ) / (‖a‖ : ℂ) := by simp [hmul]
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) := by simp [hcast]
    _ = (‖a‖ : ℂ) := hdiv
private lemma exists_z_norm_eq_re_eval_ge
    (P : Polynomial ℂ) (hn : 0 < P.natDegree) :
    ∃ R0 : ℝ, 0 < R0 ∧
      ∀ R : ℝ, R0 ≤ R →
        ∃ z : ℂ, ‖z‖ = R ∧
          (‖P.leadingCoeff‖ / 2) * R ^ P.natDegree ≤ (P.eval z).re := by
  classical
  set n : ℕ := P.natDegree
  have hn0 : 0 < n := hn
  have hP0 : P ≠ 0 := by
    intro h0
    simp [n, h0] at hn0
  have hLC : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  set a : ℂ := P.leadingCoeff
  have ha : a ≠ 0 := hLC
  have hnorm_a_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set wtarget : ℂ := (starRingEnd ℂ) a / (‖a‖ : ℂ)
  have hwtarget_norm : ‖wtarget‖ = (1 : ℝ) := by
    calc
      ‖wtarget‖ = ‖(starRingEnd ℂ) a‖ / ‖(‖a‖ : ℂ)‖ := by
        simp [wtarget]
      _ = ‖a‖ / ‖a‖ := by simp
      _ = (1 : ℝ) := by
        field_simp [hnorm_a_pos.ne']
  rcases exists_pow_eq_complex (n := n) hn0 (w := wtarget) with ⟨w, hw⟩
  have hw_norm : ‖w‖ = (1 : ℝ) := by
    have hpow : (‖w‖ : ℝ) ^ n = 1 := by
      have := congrArg (fun z : ℂ => ‖z‖) hw
      simpa [norm_pow, hwtarget_norm] using this
    have hn0' : n ≠ 0 := Nat.ne_of_gt hn0
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hn0').1 hpow
  set S : ℝ := ∑ i ∈ Finset.range n, ‖P.coeff i‖
  set R0 : ℝ := max 1 (2 * S / ‖a‖)
  refine ⟨R0, ?_, ?_⟩
  · have : (0 : ℝ) < (1 : ℝ) := by norm_num
    exact lt_of_lt_of_le this (le_max_left _ _)
  · intro R hR
    have hR_ge1 : (1 : ℝ) ≤ R := by
      exact le_trans (le_max_left _ _) hR
    have hR_nonneg : 0 ≤ R := le_trans (by norm_num) hR_ge1
    set z : ℂ := (R : ℂ) * w
    have hz_norm : ‖z‖ = R := by
      have : ‖z‖ = |R| * ‖w‖ := by
        simp [z]
      simp [this, hw_norm, abs_of_nonneg hR_nonneg]
    have h_eval : P.eval z =
        (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n := by
      have hsum : P.eval z = ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i := by
        have : P.natDegree + 1 = n + 1 := by simp [n]
        simpa [this] using (Polynomial.eval_eq_sum_range (p := P) z)
      have hsplit :
          (∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i)
            = (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n := by
        simpa using (Finset.sum_range_succ (f := fun i => P.coeff i * z ^ i) n)
      exact hsum.trans hsplit
    have h_lower_norm :
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ S * R ^ (n - 1) := by
      have h1 :
          ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := by
        simpa using (norm_sum_le (Finset.range n) (fun i => P.coeff i * z ^ i))
      have hterm : ∀ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ ≤ ‖P.coeff i‖ * R ^ (n - 1) := by
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hi_le : i ≤ n - 1 := Nat.le_pred_of_lt hi_lt
        have hzpow : ‖z‖ ^ i ≤ R ^ (n - 1) := by
          have hmono : ‖z‖ ^ i ≤ ‖z‖ ^ (n - 1) :=
            pow_le_pow_right₀ (by simpa [hz_norm] using hR_ge1) hi_le
          simpa [hz_norm] using hmono
        calc
          ‖P.coeff i * z ^ i‖ = ‖P.coeff i‖ * ‖z‖ ^ i := by
            simp [norm_pow]
          _ ≤ ‖P.coeff i‖ * R ^ (n - 1) := by
            exact mul_le_mul_of_nonneg_left hzpow (norm_nonneg _)
      have h2 :
          ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1) := by
        exact Finset.sum_le_sum (fun i hi => hterm i hi)
      have h3 :
          (∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1))
            = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1) := by
        simp [Finset.sum_mul]
      have hsum_le : (∑ i ∈ Finset.range n, ‖P.coeff i‖) ≤ S := by
        simp [S]
      calc
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := h1
        _ ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1) := h2
        _ = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1) := h3
        _ ≤ S * R ^ (n - 1) := by
              exact mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hR_nonneg _)
    have h_lead_re : (P.coeff n * z ^ n).re = ‖a‖ * R ^ n := by
      have hw_pow : w ^ n = wtarget := hw
      have ha_mul : a * w ^ n = (‖a‖ : ℂ) := by
        have : a * w ^ n = a * wtarget := by simp [hw_pow]
        simpa [wtarget, a] using (this.trans (mul_conj_div_norm a ha))
      have hz_pow : z ^ n = ((R : ℂ) ^ n) * (w ^ n) := by
        simp [z, mul_pow, mul_comm]
      have hcoeffn : P.coeff n = a := by simp [a, n, Polynomial.coeff_natDegree]
      have hreR : ∀ m : ℕ, (((R : ℂ) ^ m).re) = R ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            simp [pow_succ, ih, mul_re]
      calc
        (P.coeff n * z ^ n).re
            = (a * z ^ n).re := by simp [hcoeffn]
        _ = (a * (((R : ℂ) ^ n) * (w ^ n))).re := by simp [hz_pow]
        _ = (((R : ℂ) ^ n) * (a * (w ^ n))).re := by
              ring_nf
        _ = (((R : ℂ) ^ n) * (‖a‖ : ℂ)).re := by simp [ha_mul]
        _ = (((R : ℂ) ^ n).re) * ‖a‖ := by
              simp [mul_re]
        _ = (R ^ n) * ‖a‖ := by simp [hreR n]
        _ = ‖a‖ * R ^ n := by ring
    refine ⟨z, hz_norm, ?_⟩
    have hre_lower : (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re
        ≥ -‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have habs : |(∑ i ∈ Finset.range n, P.coeff i * z ^ i).re|
          ≤ ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        Complex.abs_re_le_norm _
      have := neg_le_of_abs_le habs
      simpa using this
    have hre_main :
        (P.eval z).re ≥ (P.coeff n * z ^ n).re - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have : (P.eval z).re =
          (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re + (P.coeff n * z ^ n).re := by
        simp [h_eval, add_comm]
      linarith [this, hre_lower]
    have hR_ge_R0 : R0 ≤ R := hR
    have hR_ge : 2 * S / ‖a‖ ≤ R := le_trans (le_max_right _ _) hR_ge_R0
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR_ge1
    have hR_nonneg' : 0 ≤ R := le_of_lt hRpos
    have hn_ge1 : 1 ≤ n := Nat.succ_le_of_lt hn0
    have hlower_le : S * R ^ (n - 1) ≤ (‖a‖ / 2) * R ^ n := by
      have ha_pos : 0 < ‖a‖ := hnorm_a_pos
      have hS_le : S ≤ (‖a‖ / 2) * R := by
        have : 2 * S ≤ ‖a‖ * R := by
          have := (mul_le_mul_of_nonneg_left hR_ge (by linarith [ha_pos.le] : (0 : ℝ) ≤ ‖a‖))
          have hne : (‖a‖ : ℝ) ≠ 0 := ne_of_gt ha_pos
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hne] using this
        have : S ≤ (‖a‖ * R) / 2 := by linarith
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have : S * R ^ (n - 1) ≤ (‖a‖ / 2) * R * R ^ (n - 1) := by
        have hpow_nonneg : 0 ≤ R ^ (n - 1) := pow_nonneg hR_nonneg' _
        exact mul_le_mul_of_nonneg_right hS_le hpow_nonneg
      have hRR : R * R ^ (n - 1) = R ^ n := by
        have : n = (n - 1) + 1 := by
          exact (Nat.sub_add_cancel hn_ge1).symm
        rw [this, pow_succ]
        ring_nf; grind
      simpa [mul_assoc, hRR] using this
    have hfinal_re :
        (‖a‖ / 2) * R ^ n ≤ (P.eval z).re := by
      have hlower' : ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (‖a‖ / 2) * R ^ n := by
        exact h_lower_norm.trans hlower_le
      have hlead : (P.coeff n * z ^ n).re = ‖a‖ * R ^ n := by simpa [a] using h_lead_re
      have hre_main' :
          (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (P.eval z).re := by
        simpa [hlead] using hre_main
      have hsub :
          (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤
            (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        sub_le_sub_left hlower' (‖a‖ * R ^ n)
      have hsim : (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n = (‖a‖ / 2) * R ^ n := by ring
      have : (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤ (P.eval z).re :=
        hsub.trans hre_main'
      simpa [hsim] using this
    simpa [a, n] using hfinal_re
theorem natDegree_le_floor_of_growth_exp_eval
    {ρ : ℝ} (hρ : 0 ≤ ρ) (P : Polynomial ℂ)
    (hgrowth :
      ∃ C > 0, ∀ z : ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    P.natDegree ≤ Nat.floor ρ := by
  classical
  by_cases hdeg : P.natDegree = 0
  · simp [hdeg]
  · have hnpos : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg
    rcases exists_z_norm_eq_re_eval_ge (P := P) hnpos with ⟨R0, hR0pos, hray⟩
    rcases hgrowth with ⟨C, hCpos, hC⟩
    have hLCpos : 0 < ‖P.leadingCoeff‖ := by
      have hP0 : P ≠ 0 := by
        intro h0
        simp [h0] at hdeg
      have : P.leadingCoeff ≠ 0 := (Polynomial.leadingCoeff_ne_zero).2 hP0
      exact norm_pos_iff.2 this
    let c : ℝ := ‖P.leadingCoeff‖ / 2
    have hcpos : 0 < c := by
      have : (0 : ℝ) < (2 : ℝ) := by norm_num
      exact (div_pos hLCpos this)
    have hn_le_real : (P.natDegree : ℝ) ≤ ρ := by
      by_contra hnlt
      have hnlt' : ρ < (P.natDegree : ℝ) := lt_of_not_ge hnlt
      let δ : ℝ := (P.natDegree : ℝ) - ρ
      have hδ : 0 < δ := sub_pos.2 hnlt'
      let K0 : ℝ := (C * (2 : ℝ) ^ ρ) / c
      have hK0 : ∃ R1, ∀ R ≥ R1, K0 + 1 ≤ R ^ δ := by
        have h : ∀ᶠ R in (atTop : Filter ℝ), K0 + 1 ≤ R ^ δ :=
          (tendsto_atTop.mp (tendsto_rpow_atTop hδ)) (K0 + 1)
        rcases (eventually_atTop.1 h) with ⟨R1, hR1⟩
        exact ⟨R1, hR1⟩
      rcases hK0 with ⟨R1, hR1⟩
      set R : ℝ := max (max R0 1) R1
      have hR_ge_R0 : R0 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      have hR_ge1 : (1 : ℝ) ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
      have hR_ge_R1 : R1 ≤ R := le_max_right _ _
      have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR_ge1
      have hRδ : K0 + 1 ≤ R ^ δ := hR1 R hR_ge_R1
      rcases hray R hR_ge_R0 with ⟨z, hz_norm, hz_re⟩
      have hlog_lower :
          (P.eval z).re ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) := by
        have hpos : 0 < ‖Complex.exp (Polynomial.eval z P)‖ := by
          simp
        have hle :
            ‖Complex.exp (Polynomial.eval z P)‖ ≤
              1 + ‖Complex.exp (Polynomial.eval z P)‖ := by
          linarith [norm_nonneg (Complex.exp (Polynomial.eval z P))]
        have hlog_le : Real.log ‖Complex.exp (Polynomial.eval z P)‖
            ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          Real.log_le_log hpos hle
        have hlog_eq : Real.log ‖Complex.exp (Polynomial.eval z P)‖ = (P.eval z).re := by
          simp [Complex.norm_exp]
        simpa [hlog_eq] using hlog_le
      have hlog_upper :
          Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ :=
        hC z
      have hmain : c * R ^ (P.natDegree : ℝ) ≤ C * (1 + R) ^ ρ := by
        have hz_re' : c * R ^ P.natDegree ≤ (P.eval z).re := by
          simpa [c] using hz_re
        have hz_re'' : c * R ^ (P.natDegree : ℝ) ≤ (P.eval z).re := by
          simpa [Real.rpow_natCast, c] using hz_re'
        have : c * R ^ (P.natDegree : ℝ) ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          hz_re''.trans hlog_lower
        have : c * R ^ (P.natDegree : ℝ) ≤ C * (1 + ‖z‖) ^ ρ :=
          this.trans hlog_upper
        simpa [hz_norm] using this
      have h1R_le : (1 + R : ℝ) ≤ R * 2 := by linarith
      have hpow1 : (1 + R : ℝ) ^ ρ ≤ (R * 2) ^ ρ :=
        Real.rpow_le_rpow (by linarith [hR_pos.le]) h1R_le hρ
      have hR2 : (R * 2) ^ ρ = R ^ ρ * (2 : ℝ) ^ ρ := by
        have hRnonneg : 0 ≤ R := le_of_lt hR_pos
        have h2nonneg : 0 ≤ (2 : ℝ) := by norm_num
        simpa [mul_assoc] using (Real.mul_rpow hRnonneg h2nonneg (z := ρ))
      have hmain' : c * R ^ (P.natDegree : ℝ) ≤ C * (R ^ ρ * (2 : ℝ) ^ ρ) := by
        have := le_trans hmain (mul_le_mul_of_nonneg_left hpow1 (le_of_lt hCpos))
        simpa [hR2, mul_assoc, mul_left_comm, mul_comm] using this
      have hRρ_pos : 0 < R ^ ρ := Real.rpow_pos_of_pos hR_pos _
      have hRρ_ne : (R ^ ρ : ℝ) ≠ 0 := ne_of_gt hRρ_pos
      have hdiv :
          (c * R ^ (P.natDegree : ℝ)) / (R ^ ρ) ≤ C * (2 : ℝ) ^ ρ := by
        have h :=
            div_le_div_of_nonneg_right hmain' (le_of_lt hRρ_pos)
        have hRhs : (C * (R ^ ρ * (2 : ℝ) ^ ρ)) / (R ^ ρ) = C * (2 : ℝ) ^ ρ := by
          field_simp [hRρ_ne]
        simpa [hRhs, mul_assoc, mul_left_comm, mul_comm] using h
      have hRsub : R ^ δ = R ^ (P.natDegree : ℝ) / R ^ ρ := by
        simpa [δ] using (Real.rpow_sub hR_pos (P.natDegree : ℝ) ρ)
      have hRδ_le : c * (R ^ δ) ≤ C * (2 : ℝ) ^ ρ := by
        have hLhs : c * (R ^ δ) = (c * R ^ (P.natDegree : ℝ)) / (R ^ ρ) := by
          simp [hRsub, div_eq_mul_inv, mul_left_comm, mul_comm]
        simpa [hLhs] using hdiv
      have hRδ_le' : R ^ δ ≤ K0 := by
        have : R ^ δ ≤ (C * (2 : ℝ) ^ ρ) / c := by
          refine (le_div_iff₀ hcpos).2 ?_
          simpa [mul_assoc, mul_left_comm, mul_comm] using hRδ_le
        simpa [K0] using this
      have : K0 + 1 ≤ K0 := le_trans hRδ (le_trans hRδ_le' (le_rfl))
      exact (not_lt_of_ge this) (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1))
    exact (Nat.le_floor_iff hρ).2 hn_le_real
theorem natDegree_le_floor_of_exp_eval_norm_bound {τ : ℝ} (hτ : 0 ≤ τ) (P : Polynomial ℂ)
    (hbound :
      ∃ C > 0, ∀ z : ℂ,
        ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) :
    P.natDegree ≤ Nat.floor τ := by
  rcases hbound with ⟨C, hCpos, hC⟩
  have hlog_growth :
      ∃ C > 0, ∀ z : ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ τ :=
    Real.log_growth_of_norm_le_exp_mul_rpow
      (f := fun z : ℂ => Complex.exp (Polynomial.eval z P))
      (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ
      (fun z => by linarith [norm_nonneg z]) hC
  exact natDegree_le_floor_of_growth_exp_eval (ρ := τ) hτ P hlog_growth
end Hadamard
end Complex
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Growth -/
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma no_zero_on_sphere_of_norm_image_avoid
    {f : ℂ → ℂ} (hentire : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    {B r : ℝ} (hrpos : 0 < r) (hr_le_B : r ≤ B)
    (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (hsmall_fin : smallSet.Finite)
    (hsmallSet :
      smallSet = {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ B})
    (hr_not_bad :
      let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
      let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
      r ∉ small.image a) :
    ∀ u : ℂ, ‖u‖ = r → f u ≠ 0 := by
  classical
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  let bad : Finset ℝ := small.image a
  have hr_not_bad' : r ∉ bad := by
    simpa [bad, small, a] using hr_not_bad
  have hr_not :
      ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        ‖divisorZeroIndex₀_val p‖ ≤ B → r ≠ ‖divisorZeroIndex₀_val p‖ := by
    intro p hpB hEq
    have hp_small : p ∈ small := by
      have hp_mem : p ∈ smallSet := by
        simpa [hsmallSet] using hpB
      simpa [small] using (hsmall_fin.mem_toFinset.2 hp_mem)
    have : r ∈ bad := Finset.mem_image.2 ⟨p, hp_small, by simpa [a] using hEq.symm⟩
    exact (hr_not_bad' this).elim
  exact no_zero_on_sphere_of_forall_val_norm_ne (f := f) hentire hnot
    (B := B) (r := r) hrpos hr_le_B hr_not
theorem norm_inv_hadamardDenominator_le_exp_on_cartan_circle
    {f : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ}
    (hmρ : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (hτ_lt : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    let Sτ : ℝ :=
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
    let Cprod : ℝ := cartanProductConstant m τ Sτ
    ∀ {R r : ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R →
      ∀ (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
        (hsmall_fin : smallSet.Finite),
        smallSet =
            {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
              ‖divisorZeroIndex₀_val p‖ ≤ 4 * R} →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         r ∉ small.image a) →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         (∑ p ∈ small, (1 : ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card : ℝ)) →
        ∀ u : ℂ, ‖u‖ = r →
          ‖(u ^ analyticOrderNatAt f 0 *
              divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
            ≤ Real.exp (Cprod * (1 + r) ^ τ) := by
  classical
  intro Sτ Cprod R r hRpos hRle hR_le_r hr_le_2R smallSet hsmall_fin
    hsmallSet hr_not_bad hr_phi u hur
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  let bad : Finset ℝ := small.image a
  have hr_not_bad' : r ∉ bad := by
    simpa [bad, small, a] using hr_not_bad
  have hr1 : (1 : ℝ) ≤ r := le_trans hRle hR_le_r
  have hpow_inv_le1 : ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ ≤ 1 :=
    Complex.norm_inv_pow_le_one_of_one_le_norm u (analyticOrderNatAt f 0) (by simpa [hur] using hr1)
  let fac : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => weierstrassFactor m (u / divisorZeroIndex₀_val p)
  have hloc :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (w : ℂ) =>
          weierstrassFactor m (w / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hprod :
      HasProd fac (divisorCanonicalProduct m f (Set.univ : Set ℂ) u) :=
    hloc.hasProd (by simp : u ∈ (Set.univ : Set ℂ))
  let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  have : DecidablePred (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) => p ∈ small) :=
    Classical.decPred _
  let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p =>
      if hp : p ∈ small then
        CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2 : ℝ) * (r / ap p) ^ τ
  have hterm : ∀ p, ‖(fac p)⁻¹‖ ≤ Real.exp (b p) := by
    intro p
    by_cases hp : p ∈ small
    · have hval_ne : r ≠ ap p := by
        intro hEq
        have : r ∈ bad := by
          refine Finset.mem_image.2 ⟨p, hp, ?_⟩
          simp [ap, a, hEq]
        exact (hr_not_bad' this).elim
      have hval0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
      have hmτ : (m : ℝ) ≤ τ := le_trans hmρ (le_of_lt hτ)
      have hnear :
          ‖(weierstrassFactor m (u / divisorZeroIndex₀_val p))⁻¹‖
            ≤ Real.exp (CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)) := by
        simpa [ap] using
          (norm_inv_weierstrassFactor_le_exp_near (m := m) (τ := τ) (r := r)
              (u := u) (a := divisorZeroIndex₀_val p)
              (hur := hur) (ha := hval0) (hr := by simpa [ap] using hval_ne) hmτ)
      simpa [fac, b, hp] using hnear
    · have hlarge : (4 * R : ℝ) < ap p := by
        have : ¬ap p ≤ 4 * R := by
          intro hle
          have : p ∈ small := by
            have hp_mem : p ∈ smallSet := by
              simpa [hsmallSet, ap] using hle
            simpa [small] using (hsmall_fin.mem_toFinset.2 hp_mem)
          exact hp this
        exact lt_of_not_ge this
      have hz' : ‖u / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) :=
        norm_div_le_half_of_norm_le_of_two_mul_lt (z := u) (a := divisorZeroIndex₀_val p)
          (R := 2 * R) (by nlinarith [hRpos]) (by rw [hur]; exact hr_le_2R)
          (by nlinarith [hlarge])
      have hτ_le : τ ≤ (m + 1 : ℝ) := le_of_lt hτ_lt
      have hfar :
          ‖(weierstrassFactor m (u / divisorZeroIndex₀_val p))⁻¹‖ ≤
            Real.exp ((2 : ℝ) * (r / ap p) ^ τ) := by
        simpa [ap] using
          (norm_inv_weierstrassFactor_le_exp_far (m := m) (τ := τ) (r := r)
              (u := u) (a := divisorZeroIndex₀_val p)
              (hur := hur) (ha := divisorZeroIndex₀_val_ne_zero p) (hz := hz') hτ_le)
      simpa [fac, b, hp] using hfar
  have hb_le :
      ∀ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)),
        (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
    intro s
    simpa [small, ap, b, Sτ, Cprod, a, hsmallSet] using
      (Complex.Hadamard.cartan_sum_majorant_le (f := f) (m := m) (τ := τ) (R := R) (r := r)
        (hRpos := hRpos) (hrpos := lt_of_lt_of_le hRpos hR_le_r)
        (hR_le_r := hR_le_r) (hτ_nonneg := hτ_nonneg)
        (smallSet := smallSet) (hsmall_fin := hsmall_fin) (hsmallSet := hsmallSet)
        (hsumτ := hsumτ)
        (hr_phi := by
          simpa [small, a, one_mul] using hr_phi)
        s)
  have hcprod_inv :
      ‖(divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖ ≤
        Real.exp (Cprod * (1 + r) ^ τ) := by
    refine hasProd_norm_inv_le_exp_of_pointwise_le_exp
      (α := divisorZeroIndex₀ f (Set.univ : Set ℂ)) (fac := fac)
      (F := divisorCanonicalProduct m f (Set.univ : Set ℂ) u)
      hprod (b := b) (B := Cprod * (1 + r) ^ τ) ?_ ?_
    · exact hterm
    · intro s
      exact hb_le s
  have hmul :
      ‖(u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        =
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
        ‖(divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖ := by
    simp [mul_inv_rev, mul_comm]
  rw [hmul]
  have :
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
          ‖(divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ 1 * Real.exp (Cprod * (1 + r) ^ τ) :=
    mul_le_mul hpow_inv_le1 hcprod_inv (by positivity) (by positivity)
  simpa using this
theorem hadamardQuotient_norm_le_exp_on_cartan_circle
    {f H : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ} {Cf : ℝ}
    (hmρ : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (hτ_lt : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ) (hentire : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ))
    (hf_boundτ : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ))
    (hfactor : ∀ z : ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) z) :
    let Sτ : ℝ :=
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
    let Cprod : ℝ := cartanProductConstant m τ Sτ
    ∀ {R r : ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R → 0 < r →
      ∀ (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
        (hsmall_fin : smallSet.Finite),
        smallSet =
            {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
              ‖divisorZeroIndex₀_val p‖ ≤ 4 * R} →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         r ∉ small.image a) →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         (∑ p ∈ small, (1 : ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card : ℝ)) →
        ∀ u : ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
  classical
  intro Sτ Cprod R r hRpos hRle hR_le_r hr_le_2R hrpos smallSet hsmall_fin
    hsmallSet hr_not_bad hr_phi u hur
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  let bad : Finset ℝ := small.image a
  have hr_not_bad' : r ∉ bad := by
    simpa [bad, small, a] using hr_not_bad
  have hden_eq :
      f u =
        H u * (u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hfactor u)
  have hfu_ne : f u ≠ 0 := by
    have hr_le_4R : r ≤ 4 * R := by nlinarith [hr_le_2R, hRpos]
    exact no_zero_on_sphere_of_norm_image_avoid (f := f) hentire hnot
      (B := 4 * R) (r := r) hrpos hr_le_4R smallSet hsmall_fin hsmallSet
      (by simpa [small, a] using hr_not_bad) u hur
  have hden_ne :
      (u ^ analyticOrderNatAt f 0 *
        divisorCanonicalProduct m f (Set.univ : Set ℂ) u) ≠ 0 := by
    intro hden0
    have : f u = 0 := by simpa [hden0] using hden_eq
    exact hfu_ne this
  have hHu :
      H u =
        f u / (u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u) := by
    exact eq_div_of_mul_eq hden_ne (Eq.symm hden_eq)
  have hf_u : ‖f u‖ ≤ Real.exp (Cf * (1 + r) ^ τ) := by
    simpa [hur] using hf_boundτ u
  have hden_inv :
      ‖(u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cprod * (1 + r) ^ τ) := by
    simpa [Sτ, Cprod] using
      (norm_inv_hadamardDenominator_le_exp_on_cartan_circle
        (f := f) (ρ := ρ) (τ := τ) (m := m)
        hmρ hτ hτ_lt hτ_nonneg h_sum hsumτ
        (R := R) (r := r) hRpos hRle hR_le_r hr_le_2R
        smallSet hsmall_fin hsmallSet
        (by simpa [small, a] using hr_not_bad)
        (by simpa [small, a, one_mul] using hr_phi)
        u hur)
  have :
      ‖H u‖ ≤
        ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖ := by
    have :
        ‖H u‖ =
          ‖f u /
            (u ^ analyticOrderNatAt f 0 *
              divisorCanonicalProduct m f (Set.univ : Set ℂ) u)‖ := by
      simp [hHu]
    simp [div_eq_mul_inv, norm_inv, this]
  have hmul :
      ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ) :=
    mul_le_mul hf_u hden_inv (by positivity) (by positivity)
  have hexp :
      Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ)
        = Real.exp ((Cf + Cprod) * (1 + r) ^ τ) := by
    simp [Real.exp_add, add_mul, add_comm]
  have : ‖H u‖ ≤ Real.exp ((Cf + Cprod) * (1 + r) ^ τ) :=
    (this.trans hmul).trans_eq hexp
  have hslack :
      Real.exp ((Cf + Cprod) * (1 + r) ^ τ) ≤
        Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    refine Real.exp_le_exp.2 ?_
    have hnn : 0 ≤ (1 + r) ^ τ := by positivity
    nlinarith
  exact this.trans hslack
theorem hadamardQuotient_norm_le_exp_rpow_of_growth {f H : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ}
    (hρ : 0 ≤ ρ) (hmρ : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (hτ_lt : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ) (hentire : Differentiable ℂ f) (hH_entire : Differentiable ℂ H)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    (hfactor : ∀ z : ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) z) :
    ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
  rcases hgrowth with ⟨Cf, hCfpos, hCf⟩
  have hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ) (τ := τ)
      hρ hτ hentire hnot ⟨Cf, hCfpos, hCf⟩
  let Sτ : ℝ := ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have hSτ_nonneg : 0 ≤ Sτ := tsum_nonneg fun _ =>
    Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  let Cprod : ℝ := cartanProductConstant m τ Sτ
  have hCprod_nonneg : 0 ≤ Cprod := by
    simpa [Cprod] using cartanProductConstant_nonneg (m := m) (τ := τ) hSτ_nonneg
  have hf_boundτ : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ) :=
    Real.norm_le_exp_mul_rpow_of_log_growth
      (f := f) (r := fun z : ℂ => 1 + ‖z‖) (C := Cf) (ρ := ρ) (τ := τ)
      hCfpos.le (fun z => by linarith [norm_nonneg z]) (le_of_lt hτ) hCf
  refine ⟨(Cf + Cprod + 10) * (3 : ℝ) ^ τ, by
    have h3τ : 0 < (3 : ℝ) ^ τ := by positivity
    nlinarith [hCfpos, hCprod_nonneg, h3τ], ?_⟩
  intro z
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hRle : (1 : ℝ) ≤ R := le_max_right _ _
  let smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    {p | ‖divisorZeroIndex₀_val p‖ ≤ 4 * R}
  have hsmall_fin : smallSet.Finite := by
    have : Metric.closedBall (0 : ℂ) (4 * R) ⊆ (Set.univ : Set ℂ) := by simp
    simpa [smallSet] using
      (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
        (B := 4 * R) this)
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  have ha_pos : ∀ p ∈ small, 0 < a p := by
    intro p hp
    exact norm_pos_iff.2 (divisorZeroIndex₀_val_ne_zero p)
  let bad : Finset ℝ := small.image a
  rcases CartanBound.exists_radius_Ioc_sum_mul_phi_div_le_Cφ_mul_sum_avoid
      (s := small) (w := fun _ => (1 : ℝ)) (a := a)
      (hw := by intro _ _; norm_num) (ha := ha_pos) (bad := bad) (R := R) hRpos with
    ⟨r, hr_mem, hr_not_bad, hr_phi⟩
  have hR_le_r : R ≤ r := le_of_lt hr_mem.1
  have hr_le_2R : r ≤ 2 * R := hr_mem.2
  have hrpos : 0 < r := lt_of_lt_of_le hRpos hR_le_r
  have hcircle :
      ∀ u : ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    simpa [Sτ, Cprod] using
      (hadamardQuotient_norm_le_exp_on_cartan_circle
        (f := f) (H := H) (ρ := ρ) (τ := τ) (m := m) (Cf := Cf)
        hmρ hτ hτ_lt hτ_nonneg hentire hnot h_sum hsumτ hf_boundτ hfactor
        (R := R) (r := r) hRpos hRle hR_le_r hr_le_2R hrpos
        smallSet hsmall_fin (by rfl)
        (by simpa [small, a, bad] using hr_not_bad)
        (by simpa [small, a, one_mul, Finset.sum_const, nsmul_eq_mul] using hr_phi))
  have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (le_max_left _ _) hr_mem.1
  have hball :
      ‖H z‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    exact Complex.norm_le_of_mem_ball_of_forall_sphere_norm_le hH_entire hrpos hz_ball hcircle
  have hr_le_3 : 1 + r ≤ 3 * (1 + ‖z‖) := by
    exact Real.one_add_le_three_mul_one_add_of_le_two_mul_max (norm_nonneg z)
      (by simpa [R] using hr_le_2R)
  have hmain :
      Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ)
        ≤ Real.exp (((Cf + Cprod + 10) * (3 : ℝ) ^ τ) * (1 + ‖z‖) ^ τ) := by
    have hnn : 0 ≤ (Cf + Cprod + 10) := by nlinarith [le_of_lt hCfpos, hCprod_nonneg]
    exact Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul hnn (by norm_num)
      (by linarith [le_of_lt hrpos]) (by positivity) hτ_nonneg hr_le_3
  simpa [mul_assoc] using hball.trans hmain
theorem hadamard_factorization_of_growth {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hentire : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z := by
  set m : ℕ := Nat.floor ρ
  have h_sum :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
    simpa [m] using
      (summable_norm_inv_pow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
        hρ hentire hnot hgrowth)
  rcases exists_entire_nonzero_hadamardQuotient (m := m) (f := f) hentire hnot h_sum with
    ⟨H, hH_entire, hH_ne, hfactor⟩
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, hτ_lt, hτ_nonneg, hfloorτ'⟩
  have hfloorτ : Nat.floor τ = m := by
    simpa [m] using hfloorτ'
  have hτ_lt_m : τ < (m + 1 : ℝ) := by
    simpa [m] using hτ_lt
  have hτ_lt_nat : τ < ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hτ_lt_m
  have hmρ : (m : ℝ) ≤ ρ := by
    have := Nat.floor_le hρ
    simpa [m] using this
  have hH_bound_rpow :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) :=
    hadamardQuotient_norm_le_exp_rpow_of_growth (f := f) (H := H) (ρ := ρ) (τ := τ)
      (m := m) hρ hmρ hτ hτ_lt hτ_nonneg hentire hH_entire hnot h_sum hgrowth hfactor
  have hH_growth_nat :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (m + 1)) := by
    exact Real.exists_norm_le_exp_mul_pow_of_rpow_bound
      (f := H) (r := fun z : ℂ => 1 + ‖z‖)
      (fun z => by linarith [norm_nonneg z]) hτ_lt_nat hH_bound_rpow
  rcases zero_free_polynomial_growth_is_exp_poly (H := H) (n := m + 1)
      hH_entire hH_ne hH_growth_nat with
    ⟨P, hPn, hHP⟩
  have hPnat : P.natDegree ≤ m := by
    have hbound :
        ∃ C > 0, ∀ z : ℂ,
          ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
      rcases hH_bound_rpow with ⟨C, hCpos, hC⟩
      exact ⟨C, hCpos, fun z => by simpa [hHP z] using (hC z)⟩
    have := natDegree_le_floor_of_exp_eval_norm_bound hτ_nonneg P hbound
    simpa [hfloorτ] using this
  refine ⟨P, ?_, ?_⟩
  · have : P.degree ≤ m := Polynomial.degree_le_of_natDegree_le hPnat
    simpa [m] using this
  · intro z
    have hH' : H z = Complex.exp (Polynomial.eval z P) := by simpa using (hHP z)
    simpa [hH', mul_assoc, mul_left_comm, mul_comm, m] using (hfactor z)
end Complex.Hadamard
end
end

/- PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order -/
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma analyticOrderNatAt_comp_add_const (f : ℂ → ℂ) (c : ℂ) :
    analyticOrderNatAt (fun w : ℂ => f (w + c)) 0 = analyticOrderNatAt f c := by
  let g : ℂ → ℂ := fun w => w + c
  have hg : AnalyticAt ℂ g 0 := by fun_prop
  have hg' : deriv g 0 ≠ 0 := by
    simp [g]
  have h :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := g) (z₀ := (0 : ℂ)) hg hg'
  have h' :
      analyticOrderAt ((fun x : ℂ => f x) ∘ g) 0 = analyticOrderAt f c := by
    simpa [g] using h
  simpa [analyticOrderNatAt, g] using! congrArg ENat.toNat h'
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))
namespace EntireOfOrderAtMost
theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1
theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε
theorem exists_log_growth {ρ τ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hτ : ρ < τ) (hτ_nonneg : 0 ≤ τ) :
    ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (sub_pos.2 hτ) with ⟨C, hCpos, hC⟩
  have hnorm : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    intro z
    simpa [sub_add_cancel] using (hC z)
  exact Real.log_growth_of_norm_le_exp_mul_rpow (f := f)
    (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ_nonneg
    (fun z => by linarith [norm_nonneg z]) hnorm
theorem comp_add_const {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hρ : 0 ≤ ρ) (c : ℂ) :
    EntireOfOrderAtMost ρ (fun z : ℂ => f (z + c)) := by
  refine ⟨h.differentiable.comp (differentiable_id.add (differentiable_const c)), ?_⟩
  intro ε hε
  rcases h.exists_bound hε with ⟨C, hC, hCbound⟩
  let A : ℝ := 1 + ‖c‖
  let C' : ℝ := C * A ^ (ρ + ε)
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hτnonneg : 0 ≤ ρ + ε := by linarith
  refine ⟨C', mul_pos hC (Real.rpow_pos_of_pos hApos _), ?_⟩
  intro z
  have hbase :
      1 + ‖z + c‖ ≤ A * (1 + ‖z‖) := by
    dsimp [A]
    have hnorm : ‖z + c‖ ≤ ‖z‖ + ‖c‖ := norm_add_le z c
    nlinarith [norm_nonneg z, norm_nonneg c]
  have hpow :
      (1 + ‖z + c‖) ^ (ρ + ε) ≤ (A * (1 + ‖z‖)) ^ (ρ + ε) := by
    exact Real.rpow_le_rpow (by positivity) hbase hτnonneg
  calc
    ‖f (z + c)‖ ≤ Real.exp (C * (1 + ‖z + c‖) ^ (ρ + ε)) := hCbound (z + c)
    _ ≤ Real.exp (C' * (1 + ‖z‖) ^ (ρ + ε)) := by
      refine Real.exp_le_exp.2 ?_
      calc
        C * (1 + ‖z + c‖) ^ (ρ + ε) ≤ C * (A * (1 + ‖z‖)) ^ (ρ + ε) := by
          exact mul_le_mul_of_nonneg_left hpow hC.le
        _ = C' * (1 + ‖z‖) ^ (ρ + ε) := by
          rw [Real.mul_rpow (le_of_lt hApos) (by positivity : 0 ≤ 1 + ‖z‖)]
          ring
theorem summable_norm_inv_pow_divisorZeroIndex₀ {ρ : ℝ} {f : ℂ → ℂ}
    (h : EntireOfOrderAtMost ρ f) (hρ : 0 ≤ ρ) (hnot : ∃ z : ℂ, f z ≠ 0) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, _hτ_lt, hτ_nonneg, hfloorτ⟩
  have hgrowthτ :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    h.exists_log_growth hτ hτ_nonneg
  have hsummable :=
    summable_norm_inv_pow_divisorZeroIndex₀_of_growth
      (f := f) (ρ := τ) hτ_nonneg h.differentiable hnot hgrowthτ
  simpa [hfloorτ] using hsummable
end EntireOfOrderAtMost
theorem hadamard_factorization_of_order {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (horder : EntireOfOrderAtMost ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z := by
  classical
  let hentire : Differentiable ℂ f := horder.differentiable
  set m : ℕ := Nat.floor ρ
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, hτ_lt, hτ_nonneg, hfloorτ'⟩
  have hfloorτ : Nat.floor τ = m := by
    simpa [m] using hfloorτ'
  have hgrowthτ :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    horder.exists_log_growth hτ hτ_nonneg
  rcases hadamard_factorization_of_growth (f := f) (ρ := τ) hτ_nonneg
      hentire hnot hgrowthτ with
    ⟨P, hdeg, hfac⟩
  refine ⟨P, ?_, ?_⟩
  · simpa [m, hfloorτ] using hdeg
  · intro z
    simpa [m, hfloorτ] using hfac z
theorem hadamard_factorization_of_order_centered {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : ℂ) (hnot : ∃ z : ℂ, f z ≠ 0)
    (horder : EntireOfOrderAtMost ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval (z - c) P) *
            (z - c) ^ (analyticOrderNatAt f c) *
            divisorCanonicalProduct (Nat.floor ρ) (fun w : ℂ => f (w + c))
              (Set.univ : Set ℂ) (z - c) := by
  classical
  let g : ℂ → ℂ := fun w : ℂ => f (w + c)
  have hnot_g : ∃ w : ℂ, g w ≠ 0 := by
    rcases hnot with ⟨z, hz⟩
    refine ⟨z - c, ?_⟩
    simpa [g] using hz
  have horder_g : EntireOfOrderAtMost ρ g :=
    horder.comp_add_const hρ c
  rcases hadamard_factorization_of_order (f := g) (ρ := ρ) hρ hnot_g horder_g with
    ⟨P, hdeg, hfac⟩
  refine ⟨P, hdeg, ?_⟩
  intro z
  have h := hfac (z - c)
  have horder0 : analyticOrderNatAt g 0 = analyticOrderNatAt f c := by
    simpa [g] using analyticOrderNatAt_comp_add_const f c
  simpa [g, horder0] using h
end Complex.Hadamard
end
end

/- GaussianHadamard -/
section
namespace A263979Hecke
open Complex.Hadamard
theorem completedGaussian_entireOrderAtMost (j : ℕ) (hj : 0 < j) :
    EntireOfOrderAtMost 1 (completedGaussian j) := by
  refine ⟨differentiable_completedGaussian j hj, ?_⟩
  intro ε hε
  let A : ℝ := (Real.pi^(2*j)/2)*(harmonicThetaMass (4*j)*Real.exp 1)
  let B : ℝ := ((2*j:ℕ)+1:ℝ)^(1+ε)/ε
  have hA : 0 ≤ A := by
    have hh : 0 ≤ harmonicThetaMass (4*j) := tsum_nonneg (fun _ => norm_nonneg _)
    dsimp only [A]
    positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨A+B, by linarith, ?_⟩
  intro s
  let q := (1+‖s‖)^(1+ε)
  have hq : 1 ≤ q := Real.one_le_rpow (by linarith [norm_nonneg s]) (by linarith)
  have hs : ‖s‖+((2*j:ℕ):ℝ)+1 ≤ (((2*j:ℕ):ℝ)+1)*(1+‖s‖) := by
    nlinarith only [mul_nonneg (show 0 ≤ ((2*j:ℕ):ℝ) by positivity) (norm_nonneg s)]
  have hp := Real.rpow_le_rpow (show 0 ≤ ‖s‖+((2*j:ℕ):ℝ)+1 by positivity) hs (by linarith : 0 ≤ 1+ε)
  rw [Real.mul_rpow (show 0 ≤ ((2*j:ℕ):ℝ)+1 by positivity)
    (show 0 ≤ 1+‖s‖ by positivity)] at hp
  have hp' : (‖s‖+((2*j:ℕ):ℝ)+1)^(1+ε)/ε ≤ B*q := by
    apply (div_le_div_of_nonneg_right hp hε.le).trans_eq
    dsimp only [B,q]
    ring
  calc
    _ ≤ A*Real.exp ((‖s‖+((2*j:ℕ):ℝ)+1)^(1+ε)/ε) := completedGaussian_order_bound j hj s ε hε
    _ ≤ Real.exp A * Real.exp (B*q) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr hp') (Real.exp_pos _).le (Real.exp_pos _).le
      linarith [Real.add_one_le_exp A]
    _ = Real.exp (A+B*q) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((A+B)*q) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hA (sub_nonneg.mpr hq)])
theorem completedGaussian_hadamard (j : ℕ) (hj : 0 < j) :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ s : ℂ,
      completedGaussian j s = Complex.exp (P.eval (s-2)) *
        divisorCanonicalProduct 1 (fun z => completedGaussian j (z+2)) Set.univ (s-2) := by
  have hn := completedGaussian_two_ne_zero j hj
  have ha : AnalyticAt ℂ (completedGaussian j) 2 :=
    (Complex.analyticAt_iff_eventually_differentiableAt).2
      (Filter.Eventually.of_forall fun _ => (differentiable_completedGaussian j hj).differentiableAt)
  have hord : analyticOrderNatAt (completedGaussian j) 2 = 0 := by
    have h := ha.analyticOrderAt_eq_zero.mpr hn
    simp only [analyticOrderNatAt,h,ENat.toNat_zero]
  obtain ⟨P,hP,he⟩ := hadamard_factorization_of_order_centered (by norm_num : (0:ℝ) ≤ 1)
    (2:ℂ) ⟨2,hn⟩ (completedGaussian_entireOrderAtMost j hj)
  norm_num at hP
  refine ⟨P,hP,?_⟩
  intro s
  simpa [hord] using he s
end A263979Hecke
end

/- GaussianDivisorReflection -/
section
namespace A263979Hecke
open Complex.Hadamard
noncomputable section
abbrev GaussianZeroIndex (j : ℕ) :=
  divisorZeroIndex₀ (fun z => completedGaussian j (z+2)) Set.univ
theorem gaussian_divisor_reflect (j : ℕ) (hj : 0 < j) (z : ℂ) :
    MeromorphicOn.divisor (fun w => completedGaussian j (w+2)) Set.univ (-3-z) =
      MeromorphicOn.divisor (fun w => completedGaussian j (w+2)) Set.univ z := by
  let f := fun w : ℂ => completedGaussian j (w+2)
  let R := fun w : ℂ => -3-w
  have hf : Differentiable ℂ f := (differentiable_completedGaussian j hj).comp (differentiable_id.add_const _)
  have he : f ∘ R = f := by
    funext w
    change completedGaussian j ((-3-w)+2) = completedGaussian j (w+2)
    rw [show (-3-w)+2 = 1-(w+2) by ring, completedGaussian_reflection j hj]
  have hr := (hasDerivAt_const z (-3:ℂ)).sub (hasDerivAt_id z)
  have hd : deriv R z ≠ 0 := by
    change deriv ((fun _ : ℂ => (-3:ℂ)) - id) z ≠ 0
    rw [hr.deriv]
    norm_num
  have ho := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := R) (by dsimp [R]; fun_prop) hd
  rw [he] at ho
  change MeromorphicOn.divisor f Set.univ (R z) = MeromorphicOn.divisor f Set.univ z
  rw [divisor_univ_eq_analyticOrderNatAt_int hf, divisor_univ_eq_analyticOrderNatAt_int hf]
  exact congrArg (fun k : ℕ∞ => (k.toNat : ℤ)) ho.symm
theorem gaussian_zeroIndex_eq_zero (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    completedGaussian j (divisorZeroIndex₀_val p+2) = 0 := by
  let f := fun w : ℂ => completedGaussian j (w+2)
  have hf : Differentiable ℂ f := (differentiable_completedGaussian j hj).comp (differentiable_id.add_const _)
  have hsupport := divisorZeroIndex₀_val_mem_divisor_support p
  change MeromorphicOn.divisor f Set.univ (divisorZeroIndex₀_val p) ≠ 0 at hsupport
  rw [divisor_univ_eq_analyticOrderNatAt_int hf] at hsupport
  by_contra hn
  have he : analyticOrderAt f (divisorZeroIndex₀_val p) = 0 := (hf.analyticAt (divisorZeroIndex₀_val p)).analyticOrderAt_eq_zero.mpr hn
  simp only [analyticOrderNatAt,he,ENat.toNat_zero,Int.natCast_zero,ne_self_iff_false] at hsupport
theorem gaussian_zeroIndex_strip (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    0 ≤ (divisorZeroIndex₀_val p+2).re ∧ (divisorZeroIndex₀_val p+2).re ≤ 1 :=
  completedGaussian_zero_strip j hj (gaussian_zeroIndex_eq_zero j hj p)
private def reflectedGaussianIndex (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    GaussianZeroIndex j := by
  let z := divisorZeroIndex₀_val p
  have hne : -3-z ≠ 0 := by
    intro he
    have hz : z+2 = -1 := by linear_combination -he
    have h := (gaussian_zeroIndex_strip j hj p).1
    change 0 ≤ (z+2).re at h
    rw [hz] at h
    norm_num at h
  refine ⟨⟨-3-z,⟨p.val.2.val,?_⟩⟩,hne⟩
  rw [gaussian_divisor_reflect j hj z]
  exact p.val.2.isLt
private theorem reflectedGaussianIndex_twice (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    reflectedGaussianIndex j hj (reflectedGaussianIndex j hj p) = p := by
  have he : -3-(-3-divisorZeroIndex₀_val p) = divisorZeroIndex₀_val p := by ring
  apply Subtype.ext
  apply Sigma.ext he
  apply (Fin.heq_ext_iff (congrArg (fun w : ℂ =>
    (MeromorphicOn.divisor (fun z => completedGaussian j (z+2)) Set.univ w).toNat) he)).mpr
  rfl
def gaussianDivisorReflection (j : ℕ) (hj : 0 < j) : GaussianZeroIndex j ≃ GaussianZeroIndex j where
  toFun := reflectedGaussianIndex j hj
  invFun := reflectedGaussianIndex j hj
  left_inv := reflectedGaussianIndex_twice j hj
  right_inv := reflectedGaussianIndex_twice j hj
theorem gaussianDivisorReflection_val (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    divisorZeroIndex₀_val (gaussianDivisorReflection j hj p)+2 = 1-(divisorZeroIndex₀_val p+2) := by
  change (-3-divisorZeroIndex₀_val p)+2 = _
  ring
end
end A263979Hecke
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

/- HadamardReflection -/
section
namespace A263979Hadamard
theorem logDeriv_reflection {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (reflect : ∀ s : ℂ, f (1-s) = f s) (s : ℂ) : logDeriv f (1-s) = -logDeriv f s := by
  have h := (hf (1-s)).hasDerivAt.comp s
    ((hasDerivAt_const s (1:ℂ)).sub (hasDerivAt_id s))
  have h' : HasDerivAt (fun z : ℂ => f (1-z)) (-(deriv f (1-s))) s := by
    simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using h
  rw [show (fun z : ℂ => f (1-z)) = f from funext reflect] at h'
  rw [logDeriv_apply, logDeriv_apply, reflect, h'.deriv]
  ring
theorem mass_of_reflected_expansions {ι : Type*} (rho : ι → ℂ) (e : ι ≃ ι)
    (he : ∀ i, rho (e i) = 1-rho i) (hstrip : ∀ i, (rho i).re ≤ 1)
    (t : ℝ) (L c a : ℂ)
    (h₁ : HasSum (fun i => (⟨2,t⟩-rho i)⁻¹+(rho i-a)⁻¹) (L-c))
    (h₂ : HasSum (fun i => (1-⟨2,t⟩-rho i)⁻¹+(rho i-a)⁻¹) (-L-c)) :
    let m := fun i => A263979HighZeros.mass (rho i).re (t-(rho i).im)
    Summable m ∧ L.re = ∑' i, m i := by
  let s : ℂ := ⟨2,t⟩
  let g : ι → ℝ := fun i => ((s-rho i)⁻¹).re
  have hg (i : ι) : g i = A263979HighZeros.mass (rho i).re (t-(rho i).im) := by
    unfold g A263979HighZeros.mass
    rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    simp [s,pow_two]
  have hgn (i : ι) : 0 ≤ g i := by
    rw [hg]
    unfold A263979HighZeros.mass
    exact div_nonneg (by linarith [hstrip i]) (by positivity)
  have hpair (i : ι) :
      (((s-rho i)⁻¹+(rho i-a)⁻¹)-((1-s-rho i)⁻¹+(rho i-a)⁻¹)).re = g i + g (e i) := by
    have hz : 1-s-rho i = -(s-rho (e i)) := by rw [he]; ring
    rw [hz, inv_neg]
    unfold g
    simp [Complex.sub_re, Complex.add_re]
  have hs := Complex.reCLM.hasSum (h₁.sub h₂)
  change HasSum (fun i => (((s-rho i)⁻¹+(rho i-a)⁻¹)-((1-s-rho i)⁻¹+(rho i-a)⁻¹)).re)
    ((L-c)-(-L-c)).re at hs
  simp_rw [hpair] at hs
  have hsum : Summable g := Summable.of_nonneg_of_le hgn (fun i => le_add_of_nonneg_right (hgn (e i))) hs.summable
  have hr : Summable (fun i => g (e i)) := (e.summable_iff).2 hsum
  have ht := hs.tsum_eq
  rw [hsum.tsum_add hr, e.tsum_eq g] at ht
  simp only [Complex.sub_re, Complex.neg_re] at ht
  have hm : g = fun i => A263979HighZeros.mass (rho i).re (t-(rho i).im) := funext hg
  change Summable (fun i => A263979HighZeros.mass (rho i).re (t-(rho i).im)) ∧
    L.re = ∑' i, A263979HighZeros.mass (rho i).re (t-(rho i).im)
  rw [← hm]
  exact ⟨hsum,by linarith⟩
end A263979Hadamard
end

/- GaussianHadamardMass -/
section
namespace A263979Hecke
open Complex.Hadamard
theorem completedGaussian_hadamard_expansion (j : ℕ) (hj : 0 < j) :
    ∃ c : ℂ, ∀ s : ℂ, completedGaussian j s ≠ 0 →
      HasSum (fun i : GaussianZeroIndex j => (s-(divisorZeroIndex₀_val i+2))⁻¹+
        (divisorZeroIndex₀_val i)⁻¹) (logDeriv (completedGaussian j) s-c) := by
  let f := completedGaussian j
  let F := fun z => f (z+2)
  let K := divisorCanonicalProduct 1 F Set.univ
  have hOf : EntireOfOrderAtMost 1 F :=
    (completedGaussian_entireOrderAtMost j hj).comp_add_const (by norm_num) 2
  have hN : ∃ z, F z ≠ 0 := ⟨0,by simpa [F,f] using completedGaussian_two_ne_zero j hj⟩
  have hS : Summable (fun p : GaussianZeroIndex j => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2:ℕ)) := by
    simpa using hOf.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hN
  obtain ⟨P,hP,hF⟩ := completedGaussian_hadamard j hj
  let c := P.coeff 1
  let b := P.coeff 0
  have hp (x : ℂ) : P.eval x = c*x+b := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hP]
    simp [c,b]
  refine ⟨c,?_⟩
  intro s hfs
  have hn (i : GaussianZeroIndex j) : s-2 ≠ divisorZeroIndex₀_val i := by
    intro he
    have hz := gaussian_zeroIndex_eq_zero j hj i
    rw [← he,sub_add_cancel] at hz
    exact hfs hz
  have hK : K (s-2) ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne 1 F hS hn
  have hdK : DifferentiableAt ℂ K (s-2) :=
    ((differentiableOn_divisorCanonicalProduct_univ 1 F hS) (s-2) (by simp)).differentiableAt (by simp)
  let E := fun z : ℂ => Complex.exp (c*(z-2)+b)
  let G := fun z : ℂ => K (z-2)
  have heq : f = fun z => E z*G z := by
    funext z
    exact (hF z).trans (by rw [hp])
  let shift (z : ℂ) := z-2
  have hshift : HasDerivAt shift 1 s := (hasDerivAt_id s).sub_const 2
  have hdG : DifferentiableAt ℂ G s := by
    have hc : DifferentiableAt ℂ (K ∘ shift) s := hdK.comp s hshift.differentiableAt
    exact hc
  have hdE : HasDerivAt E (Complex.exp (c*(s-2)+b)*c) s := by
    simpa only [E,id_eq,mul_one] using ((hshift.const_mul c).add_const b).cexp
  have hElog : logDeriv E s = c := by
    rw [logDeriv_apply,hdE.deriv]
    unfold E
    exact mul_div_cancel_left₀ c (Complex.exp_ne_zero _)
  have hGlog : logDeriv G s = logDeriv K (s-2) := by
    change logDeriv (K ∘ shift) s = logDeriv K (shift s)
    rw [logDeriv_comp (f:=K) (g:=shift) (x:=s) hdK hshift.differentiableAt, hshift.deriv, mul_one]
  have hval : logDeriv f s-c = logDeriv K (s-2) := by
    rw [heq,logDeriv_mul (f:=E) (g:=G) s (Complex.exp_ne_zero _) hK hdE.differentiableAt hdG,hElog,hGlog]
    ring
  change HasSum _ (logDeriv f s-c)
  rw [hval]
  have hsum := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hS hn
  have hsum' := hsum.hasSum
  rw [← logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hS hn] at hsum'
  have hterm (p : GaussianZeroIndex j) : s-2-divisorZeroIndex₀_val p =
      s-(divisorZeroIndex₀_val p+2) := by ring
  simp only [one_div,hterm] at hsum'
  exact hsum'
theorem completedGaussian_positive_mass (j : ℕ) (hj : 0 < j) (t : ℝ) :
    let m := fun i : GaussianZeroIndex j => A263979HighZeros.mass
      (divisorZeroIndex₀_val i+2).re (t-(divisorZeroIndex₀_val i+2).im)
    Summable m ∧ (logDeriv (completedGaussian j) ⟨2,t⟩).re = ∑' i, m i := by
  let s : ℂ := ⟨2,t⟩
  have hs : completedGaussian j s ≠ 0 := by
    intro hz
    have h := (completedGaussian_zero_strip j hj hz).2
    norm_num [s] at h
  have hs' : completedGaussian j (1-s) ≠ 0 := by rwa [completedGaussian_reflection j hj]
  obtain ⟨c,hc⟩ := completedGaussian_hadamard_expansion j hj
  have h₂ := hc (1-s) hs'
  rw [A263979Hadamard.logDeriv_reflection (differentiable_completedGaussian j hj)
    (completedGaussian_reflection j hj) s] at h₂
  have he (i : GaussianZeroIndex j) : (divisorZeroIndex₀_val i+2)-2 = divisorZeroIndex₀_val i := by ring
  have hanalytic := A263979Hadamard.mass_of_reflected_expansions
    (fun i : GaussianZeroIndex j => divisorZeroIndex₀_val i+2)
    (gaussianDivisorReflection j hj) (gaussianDivisorReflection_val j hj)
    (fun i => (gaussian_zeroIndex_strip j hj i).2) t (logDeriv (completedGaussian j) s) c 2
  simp only [he] at hanalytic
  exact hanalytic (hc s hs) h₂
end A263979Hecke
end

/- GaussianContourAssembly -/
section
namespace A263979ContourAssembly
open Complex Complex.Hadamard MeasureTheory Filter Set A263979Hecke
open scoped Real Topology
noncomputable section
def zeroPoint {j : ℕ} (i : GaussianZeroIndex j) : ℂ := divisorZeroIndex₀_val i+2
def zeroTerm (Y : ℝ) {j : ℕ} (i : GaussianZeroIndex j) : ℂ :=
  A263979HighZeros.term (Real.sqrt 2*Y) A263979NarrowStrip.transform (zeroPoint i).re (zeroPoint i).im
end
end A263979ContourAssembly
end

/- GaussianDivisorConjugation -/
section
namespace A263979Hecke
open Complex Complex.Hadamard
open scoped ComplexConjugate
noncomputable section
theorem analyticOrderAt_conjugate_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hconj : ∀ z, conj (f z) = f (conj z)) (z : ℂ) :
    analyticOrderAt f (conj z) = analyticOrderAt f z := by
  have co (n : ℕ) : conj ∘ iteratedDeriv n f ∘ conj = iteratedDeriv n f := by
    induction n with
    | zero =>
      funext x
      simpa [Function.comp_apply] using hconj (conj x)
    | succ n ih =>
      rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt _),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt _)]
  have e (k : ℕ) : iteratedDeriv k f (conj z) = conj (iteratedDeriv k f z) := by
    simpa only [Function.comp_apply,Complex.conj_conj] using (congrFun (co k) (conj z)).symm
  simp_rw [e]
  simp
theorem gaussian_divisor_conj (j : ℕ) (hj : 0 < j) (z : ℂ) :
    MeromorphicOn.divisor (fun w => completedGaussian j (w+2)) Set.univ (conj z) =
      MeromorphicOn.divisor (fun w => completedGaussian j (w+2)) Set.univ z := by
  let f := fun w : ℂ => completedGaussian j (w+2)
  have hf : Differentiable ℂ f := (differentiable_completedGaussian j hj).comp (differentiable_id.add_const _)
  have hconj (w : ℂ) : conj (f w) = f (conj w) := by
    simpa only [f,map_add,Complex.conj_ofNat] using completedGaussian_conj j (w+2)
  change MeromorphicOn.divisor f Set.univ (conj z) = MeromorphicOn.divisor f Set.univ z
  rw [divisor_univ_eq_analyticOrderNatAt_int hf,divisor_univ_eq_analyticOrderNatAt_int hf]
  exact congrArg (fun k : ℕ∞ => (k.toNat : ℤ)) (analyticOrderAt_conjugate_eq hf hconj z)
private def conjugateIndex (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    GaussianZeroIndex j := by
  let z := divisorZeroIndex₀_val p
  refine ⟨⟨conj z,⟨p.val.2.val,?_⟩⟩,(map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr p.property⟩
  rw [gaussian_divisor_conj j hj z]
  exact p.val.2.isLt
private theorem conjugateIndex_twice (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    conjugateIndex j hj (conjugateIndex j hj p) = p := by
  have he := Complex.conj_conj (divisorZeroIndex₀_val p)
  apply Subtype.ext
  apply Sigma.ext he
  apply (Fin.heq_ext_iff (congrArg (fun w : ℂ =>
    (MeromorphicOn.divisor (fun z => completedGaussian j (z+2)) Set.univ w).toNat) he)).mpr
  rfl
def gaussianDivisorConjugation (j : ℕ) (hj : 0 < j) : GaussianZeroIndex j ≃ GaussianZeroIndex j where
  toFun := conjugateIndex j hj
  invFun := conjugateIndex j hj
  left_inv := conjugateIndex_twice j hj
  right_inv := conjugateIndex_twice j hj
theorem gaussianDivisorConjugation_val (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    divisorZeroIndex₀_val (gaussianDivisorConjugation j hj p)+2 = conj (divisorZeroIndex₀_val p+2) := by
  change conj (divisorZeroIndex₀_val p)+2 = _
  rw [map_add,Complex.conj_ofNat]
def gaussianSameHeightReflection (j : ℕ) (hj : 0 < j) : GaussianZeroIndex j ≃ GaussianZeroIndex j :=
  (gaussianDivisorReflection j hj).trans (gaussianDivisorConjugation j hj)
theorem gaussianSameHeightReflection_val (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    divisorZeroIndex₀_val (gaussianSameHeightReflection j hj p)+2 = 1-conj (divisorZeroIndex₀_val p+2) := by
  change divisorZeroIndex₀_val (gaussianDivisorConjugation j hj (gaussianDivisorReflection j hj p))+2 = _
  rw [gaussianDivisorConjugation_val,gaussianDivisorReflection_val,map_sub,map_one]
theorem gaussianSameHeightReflection_re (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    (divisorZeroIndex₀_val (gaussianSameHeightReflection j hj p)+2).re = 1-(divisorZeroIndex₀_val p+2).re := by
  rw [gaussianSameHeightReflection_val,Complex.sub_re,Complex.one_re,Complex.conj_re]
theorem gaussianSameHeightReflection_im (j : ℕ) (hj : 0 < j) (p : GaussianZeroIndex j) :
    (divisorZeroIndex₀_val (gaussianSameHeightReflection j hj p)+2).im = (divisorZeroIndex₀_val p+2).im := by
  rw [gaussianSameHeightReflection_val,Complex.sub_im,Complex.one_im,Complex.conj_im]
  ring
end
end A263979Hecke
end

/- LowZeroMass -/
section
namespace A263979LowMass
open Finset A263979HighZeros
theorem mass_lower (γ : ℝ) (hγ : |γ| ≤ 26) : 6/2713 ≤ mass (1/2) γ := by
  obtain ⟨hl,hu⟩ := abs_le.mp hγ
  have hs : γ^2 ≤ 26^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  unfold mass
  norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  linarith
theorem residual_count {ι : Type*} (A : Set ι) (m : ι → ℝ) (hm : Summable m)
    (hm₀ : ∀ i, 0 ≤ m i) (hR : ∑' i,m i ≤ 126/1000)
    (hA : ∀ i ∈ A, 6/2713 ≤ m i) :
    ∃ T : Finset ι, (↑T : Set ι) = A ∧ T.card ≤ 56 := by
  classical
  have hc (S : Finset ι) (hS : (↑S : Set ι) ⊆ A) : S.card ≤ 56 := by
    have hlo := sum_le_sum (s := S) (f := fun _ => 6/2713) (g := m)
      (fun i hi => hA i (hS hi))
    have hhi := hm.sum_le_tsum S (fun i _ => hm₀ i)
    have h := hlo.trans (hhi.trans hR)
    simp only [sum_const,nsmul_eq_mul] at h
    by_contra! hb
    have hr : (57:ℝ) ≤ S.card := by exact_mod_cast hb
    linarith
  have hfin : A.Finite := by
    by_contra hi
    obtain ⟨T,hT,hcT⟩ := Set.Infinite.exists_subset_card_eq hi 57
    have := hc T hT
    omega
  exact ⟨hfin.toFinset,hfin.coe_toFinset,hc _ (by simp)⟩
theorem low_zero_contribution {ι : Type*} (A : Set ι) (K : Finset ι) (β γ m : ι → ℝ)
    (Y : ℝ) (H : ℂ → ℂ) (hY : 8000000000 ≤ Y) (hK : K.card ≤ 20)
    (hm : Summable m) (hm₀ : ∀ i, 0 ≤ m i) (hR : ∑' i,m i ≤ 126/1000)
    (hc : ∀ i ∈ A, β i = 1/2) (hγ : ∀ i ∈ A, i ∉ K → |γ i| ≤ 26)
    (hres : ∀ i ∈ A, i ∉ K → mass (β i) (γ i) ≤ m i)
    (hH : ∀ i ∈ A, ‖H ⟨γ i,1/2⟩‖ ≤ Real.exp (Real.log 2/4)) :
    ∃ L : Finset ι, (↑L : Set ι) = A ∧ L.card ≤ 76 ∧
      (∑ i ∈ L, ‖term (Real.sqrt 2*Y) H (β i) (γ i)‖) < 11/10000 ∧
      ‖∑ i ∈ L, term (Real.sqrt 2*Y) H (β i) (γ i)‖ < 11/10000 := by
  classical
  obtain ⟨T,hT,ht⟩ := residual_count (A \ (K : Set ι)) m hm hm₀ hR (by
    intro i hi
    obtain ⟨ha,hk⟩ := hi
    have hh := hres i ha hk
    rw [hc i ha] at hh
    exact (mass_lower _ (hγ i ha hk)).trans hh)
  let L := (K ∪ T).filter (fun i => i ∈ A)
  have hset : (↑L : Set ι) = A := by
    ext i
    simp only [L, mem_coe, mem_filter, mem_union]
    refine ⟨And.right,fun hi => ⟨?_,hi⟩⟩
    by_cases hk : i ∈ K
    · exact Or.inl hk
    · exact Or.inr (show i ∈ (T : Set ι) by rw [hT]; exact ⟨hi,hk⟩)
  have hcard : L.card ≤ 76 := by
    have h₁ : L.card ≤ (K ∪ T).card := card_le_card (filter_subset _ _)
    have h₂ := card_union_le K T
    omega
  let X := Real.sqrt 2*Y
  have hYpos : 0 < Y := by linarith
  have hX : 0 < X := by dsimp [X]; positivity
  let B := Real.exp (Real.log 2/4)*X^(-(1/2):ℝ)
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hX.le _)
  have hs : (∑ i ∈ L, ‖term X H (β i) (γ i)‖) < 11/10000 := calc
    _ ≤ ∑ _i ∈ L, B := by
      apply sum_le_sum
      intro i hi
      have ha : i ∈ A := hset ▸ (show i ∈ (L : Set ι) from hi)
      rw [hc i ha]
      simp only [term,Complex.norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX]
      norm_num only
      exact (mul_le_mul_of_nonneg_left (hH i ha) (Real.rpow_nonneg hX.le _)).trans_eq (mul_comm ..)
    _ = (L.card:ℝ)*B := by simp
    _ ≤ 77*B := mul_le_mul_of_nonneg_right (by exact_mod_cast (show L.card ≤ 77 by omega)) hB
    _ < _ := by simpa only [B,X,mul_assoc] using A263979HeckeBudget.low_zero_budget hY
  exact ⟨L,hset,hcard,hs,(norm_sum_le _ _).trans_lt hs⟩
end A263979LowMass
end

/- HeckeTransformInputs -/
section
namespace A263979HeckeTransforms
open A263979NarrowStrip
theorem low_transform {ι : Type*} (γ : ι → ℝ) (i : ι) :
    ‖transform ⟨γ i,1/2⟩‖ ≤ Real.exp (Real.log 2/4) := by
  have hb := A263979RadialFourier.r2_strip_bound (⟨γ i,1/2⟩ : ℂ)
  change ‖transform ⟨γ i,1/2⟩‖ ≤ Real.exp (Real.log 2/2*|(1/2:ℝ)|) at hb
  simpa only [abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    show Real.log 2/2*(1/2) = Real.log 2/4 by ring] using hb
theorem whole_transform {ι : Type*} (β γ : ι → ℝ) (hs : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (ht : ∀ i, 217417/10000 ≤ |γ i|) (i : ι) :
    ((γ i)^2+4)*‖transform ⟨γ i,1-β i⟩‖ ≤ 10 := by
  have hη : |1-β i| ≤ 1 := abs_le.mpr ⟨by linarith [(hs i).2],by linarith [(hs i).1]⟩
  exact (A263979WideStrip.r2_wide_strip ⟨γ i,1-β i⟩ (ht i) hη).le
theorem near_transform {ι : Type*} (j : ℕ) (β γ : ι → ℝ) (hs : ∀ i, β i ≤ 1)
    (ht : ∀ i, (if j=1 then 251056/10000 else if j=2 then 235498/10000 else 217417/10000) ≤ |γ i|)
    (i : ι) (hb : 9/10 ≤ β i) :
    ((γ i)^2+4)*‖transform ⟨γ i,1-β i⟩‖ ≤
      (if j=1 ∨ j=2 then 278/100 else 310/100) := by
  have hη : |1-β i| ≤ 1/10 := abs_le.mpr ⟨by linarith [hs i],by linarith only [hb]⟩
  have hγ := ht i
  by_cases hj : j=1 ∨ j=2
  · rw [if_pos hj]
    apply (A263979NarrowStrip.narrow_upper ⟨γ i,1-β i⟩ _ hη).le
    change 235498/10000 ≤ |γ i|
    rcases hj with rfl | rfl <;> norm_num at hγ ⊢ <;> linarith only [hγ]
  · rw [if_neg hj]
    obtain ⟨h₁,h₂⟩ := not_or.mp hj
    rw [if_neg h₁,if_neg h₂] at hγ
    exact (A263979NarrowStrip.narrow_lower ⟨γ i,1-β i⟩ hγ hη).le
end A263979HeckeTransforms
end

/- GaussianSpectralData -/
section
namespace A263979SpectralData
open Complex Complex.Hadamard A263979Hecke A263979ContourAssembly
open A263979HighZeros A263979NarrowStrip A263979HeckeTransforms
open Finset Set
noncomputable section
def lowZero {j : ℕ} (i : GaussianZeroIndex j) : Prop :=
  (zeroPoint i).re=1/2 ∧ |(zeroPoint i).im|≤26
abbrev Low (j : ℕ) := {i : GaussianZeroIndex j // lowZero i}
abbrev High (j : ℕ) := {i : GaussianZeroIndex j // ¬lowZero i}
def cutoff (j : ℕ) : ℝ :=
  if j=1 then 251056/10000 else if j=2 then 235498/10000 else 217417/10000
def upperTransform (j : ℕ) : ℝ := if j=1 ∨ j=2 then 278/100 else 310/100
structure Observations (j : ℕ) (R : ℝ) where
  known : Finset (Low j)
  known_card : known.card ≤ 20
  critical : ∀ i : GaussianZeroIndex j, |(zeroPoint i).im| < cutoff j → (zeroPoint i).re=1/2
  residual : (logDeriv (completedGaussian j) 2).re -
    ∑ i ∈ known, mass (1/2) (zeroPoint i.1).im ≤ R
end
end A263979SpectralData
end

/- GaussianKnownBrackets -/
section
namespace A263979Known
open Complex Complex.Hadamard Set A263979Hecke
open scoped ComplexConjugate
noncomputable section
abbrev physical {j : ℕ} (i : GaussianZeroIndex j) : ℂ := divisorZeroIndex₀_val i+2
theorem index_of_zero {j : ℕ} (hj : 0 < j) (s : ℂ) (hs : completedGaussian j s = 0) :
    ∃ i : GaussianZeroIndex j, physical i = s := by
  let f := fun z : ℂ => completedGaussian j (z+2)
  have hf : Differentiable ℂ f := (differentiable_completedGaussian j hj).comp (differentiable_id.add_const _)
  have hn : f 0 ≠ 0 := by simpa [f] using completedGaussian_two_ne_zero j hj
  have hz : f (s-2) = 0 := by simpa [f] using hs
  have hfin := analyticOrderAt_ne_top_of_exists_ne_zero hf ⟨0,hn⟩ (s-2)
  have hord : 0 < analyticOrderNatAt f (s-2) := by
    apply Nat.pos_of_ne_zero
    intro h0
    have he := Nat.cast_analyticOrderNatAt hfin
    rw [h0,Nat.cast_zero] at he
    exact ((hf.analyticAt _).analyticOrderAt_eq_zero.mp he.symm) hz
  have hmul : 0 < (MeromorphicOn.divisor f univ (s-2)).toNat := by
    rwa [divisor_univ_eq_analyticOrderNatAt_int hf,Int.toNat_natCast]
  have hs' : s-2 ≠ 0 := by intro he; rw [he] at hz; exact hn hz
  exact ⟨⟨⟨s-2,⟨0,hmul⟩⟩,hs'⟩,by change s-2+2=s; ring⟩
namespace Witnesses
end Witnesses
open A263979HighZeros
namespace Witnesses
end Witnesses
end
end A263979Known
end

/- SpectralBridge -/
section
namespace A263979SpectralBridge
open Complex Finset A263979Hecke A263979Known A263979SpectralData
open A263979ContourAssembly A263979HighZeros
noncomputable section
def concrete (j : ℕ) (T R : ℝ) : Prop :=
  (∀ z : ℂ, completedGaussian j z = 0 → |z.im| < T → z.re = 1/2) ∧
  ∃ K : Finset ℝ, K.card ≤ 20 ∧ (∀ t∈K, |t| ≤ 26 ∧ completedGaussian j ⟨1/2,t⟩ = 0) ∧
    (logDeriv (completedGaussian j) 2).re - ∑ t ∈ K, mass (1/2) t ≤ R
theorem observations_of_concrete {j : ℕ} (hj : 0<j) {R : ℝ}
    (h : concrete j (cutoff j) R) : Nonempty (Observations j R) := by
  classical
  obtain ⟨crit,K,hK,hz,hr⟩ := h
  choose p hp using fun t : K => index_of_zero hj (⟨1/2,t.val⟩:ℂ) (hz t.val t.property).2
  let f (t : K) : Low j := ⟨p t,by
    change (physical (p t)).re = 1/2 ∧ |(physical (p t)).im| ≤ 26
    rw [hp t]
    exact ⟨rfl,(hz t.val t.property).1⟩⟩
  let F : K ↪ Low j := ⟨f,by
    intro t u he
    have h' := congrArg (fun i : Low j => (physical i.val).im) he
    change (physical (p t)).im = (physical (p u)).im at h'
    rw [hp t,hp u] at h'
    exact Subtype.ext h'⟩
  refine ⟨⟨K.attach.map F,by simpa using hK,?_,?_⟩⟩
  · intro i h
    exact crit _ (gaussian_zeroIndex_eq_zero j hj i) h
  · rw [sum_map]
    have e (t : K) : (zeroPoint (F t).val).im = t.val := congrArg Complex.im (hp t)
    simp only [e]
    simpa only [sum_attach] using hr
end
end A263979SpectralBridge
end

/- ZeroSumBridge -/
section
namespace A263979ZeroSumBridge
open Complex Complex.Hadamard A263979Hecke A263979ContourAssembly
open A263979HighZeros A263979NarrowStrip A263979HeckeTransforms
open A263979SpectralBridge A263979SpectralData Finset Set
noncomputable section
private theorem theta_eq (j : ℕ) :
  (fun x : ℝ => harmonicTheta (4*j) (x:ℂ)) = (fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) := by
  simp [harmonicTheta,thetaGeneratorTerm]
private theorem completed_eqf (j : ℕ) : completedGaussian j = fun s : ℂ =>
    (Real.pi:ℂ)^(2*j)/4 * mellin (fun x : ℝ => ∑' z : ℤ×ℤ,
      ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2)))
       (s+(2*j:ℕ)) := by
  funext s
  simp only [completedGaussian,theta_eq]
private theorem cap_eq (m : Fin 3) :
    cutoff (m.val+1) = (![251056/10000,235498/10000,217417/10000] : Fin 3 → ℝ) m := by
  fin_cases m <;> norm_num [cutoff]
private abbrev Index (F : ℂ → ℂ) :=
  {v : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor (fun z => F (z+2)) Set.univ z))) // v.1≠0}
private def summand (F : ℂ → ℂ) (Y : ℝ) (i : Index F) : ℂ :=
  term (Real.sqrt 2*Y) transform (i.val.1+2).re (i.val.1+2).im
private def absolutelySummable (F : ℂ → ℂ) (Y : ℝ) : Prop := Summable (fun i => ‖summand F Y i‖)
private def total (F : ℂ → ℂ) (Y : ℝ) : ℂ := ∑' i, summand F Y i
private theorem high_ordinate {j : ℕ} {R : ℝ} (h : Observations j R) (i : High j) :
    cutoff j ≤ |(zeroPoint i.1).im| := by
  by_contra! he
  have hT : cutoff j ≤ 26 := by unfold cutoff; split_ifs <;> norm_num
  exact i.2 ⟨h.critical i.1 he,he.le.trans hT⟩
private theorem minimum_cutoff (j : ℕ) : 217417/10000 ≤ cutoff j := by
  unfold cutoff
  split_ifs <;> norm_num
private def highReflect (j : ℕ) (hj : 0<j) : High j ≃ High j :=
  (gaussianSameHeightReflection j hj).subtypeEquiv (fun i => by
    change (¬ ((zeroPoint i).re=1/2 ∧ |(zeroPoint i).im|≤26)) ↔ ¬ _
    apply not_congr
    unfold lowZero zeroPoint
    rw [gaussianSameHeightReflection_re,gaussianSameHeightReflection_im]
    exact and_congr_left fun _ => by constructor <;> intro H <;> linarith)
private def spectralMass {j : ℕ} (i : GaussianZeroIndex j) : ℝ :=
  mass (zeroPoint i).re (zeroPoint i).im
private theorem spectralMass_nonneg {j : ℕ} (hj : 0<j) (i : GaussianZeroIndex j) :
    0 ≤ spectralMass i := by
  have h : (zeroPoint i).re≤1 := (gaussian_zeroIndex_strip j hj i).2
  exact div_nonneg (by linarith) (by positivity)
private theorem spectralMass_sum {j : ℕ} (hj : 0<j) :
    Summable (spectralMass (j:=j)) ∧ ∑' i : GaussianZeroIndex j, spectralMass i =
      (logDeriv (completedGaussian j) 2).re := by
  have h := completedGaussian_positive_mass j hj 0
  dsimp only at h
  simp only [zero_sub,mass,even_two.neg_pow] at h
  exact ⟨h.1,h.2.symm⟩
private theorem zero_bound (Y : ℝ) (hY : 8000000000≤Y) (j : ℕ) (hj : 0<j) {R : ℝ}
    (h : Observations j R) (hM : 2 ≤ upperTransform j) (hR : R ≤ 126/1000)
    (hs : Summable fun i : GaussianZeroIndex j => ‖zeroTerm Y i‖) :
    ‖∑' i : GaussianZeroIndex j, zeroTerm Y i‖ < (upperTransform j+2/100)/3*R + 11/10000 := by
  classical
  let L := (lowZero (j:=j))
  let β (i : High j) := (zeroPoint i.1).re
  let γ (i : High j) := (zeroPoint i.1).im
  let ord (i : Low j) := (zeroPoint i.1).im
  let r (i : Low j) := spectralMass i.1
  let lowMass : Low j → ℝ := ((h.known:Set (Low j))ᶜ).indicator r
  have hp : ∀ i, 0 ≤ spectralMass (j:=j) i := spectralMass_nonneg hj
  have hp' (i : Low j) : 0≤lowMass i :=
    Set.indicator_nonneg (fun i _ => hp i.val) _
  have htotal := spectralMass_sum hj
  have hlow : Summable r := htotal.1.subtype L
  have hhigh : Summable (fun i : High j => mass (β i) (γ i)) := htotal.1.subtype (fun i => ¬L i)
  have sum_split := htotal.1.tsum_subtype_add_tsum_subtype_compl {i | L i}
  have sum_known := hlow.sum_add_tsum_subtype_compl h.known
  have hsubl : ∑' i : {i : Low j // i∉h.known}, r i.1 = ∑' i, lowMass i :=
    tsum_subtype ((h.known:Set (Low j))ᶜ) r
  have sumn : ∑ i ∈ h.known, r i = ∑ i ∈ h.known, mass (1/2) (ord i) := by
    apply sum_congr rfl
    intro i _
    change mass (zeroPoint i.1).re _ = _
    rw [i.property.1]
  rw [hsubl,sumn] at sum_known
  change (∑' i, r i) + (∑' i : High j, mass (β i) (γ i)) = _ at sum_split
  rw [htotal.2] at sum_split
  have hnonH : 0≤∑' i : High j, mass (β i) (γ i) := tsum_nonneg fun i => hp i.val
  have hnonL : 0 ≤ ∑' i, lowMass i := tsum_nonneg hp'
  have hr := h.residual
  change (logDeriv (completedGaussian j) 2).re - ∑ i ∈ h.known, mass (1/2) (ord i) ≤ R at hr
  have hst (i : High j) : 0≤β i ∧ β i≤1 := gaussian_zeroIndex_strip j hj i.1
  have hlow_value (i : Low j) (hi : i∉h.known) : lowMass i = mass (1/2) (ord i) := by
    rw [show lowMass i = r i from Set.indicator_of_mem hi _]
    exact congrArg (fun x => mass x (ord i)) i.property.1
  have hsqrt : (5/4:ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hX : 10000000000 ≤ Real.sqrt 2*Y := calc
    10000000000 = (5/4:ℝ)*8000000000 := by norm_num
    _ ≤ _ := mul_le_mul hsqrt hY (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨_,_,hHigh⟩ := high_zero_mass β γ (highReflect j hj) _ (upperTransform j) R transform hX hM hst
    (fun i => gaussianSameHeightReflection_re j hj i.val)
    (fun i => gaussianSameHeightReflection_im j hj i.val)
    (whole_transform β γ hst (fun i => (minimum_cutoff j).trans (high_ordinate h i)))
    (near_transform j β γ (fun i => (hst i).2) (high_ordinate h)) hhigh (by linarith)
  obtain ⟨K,hset,_,_,hl⟩ := A263979LowMass.low_zero_contribution (Set.univ : Set (Low j))
    h.known (fun _ => 1/2) ord lowMass Y transform hY h.known_card (hlow.indicator _) hp'
    (by linarith) (fun _ _ => rfl) (fun i _ _ => i.property.2)
    (fun i _ hi => (hlow_value i hi).ge) (fun i _ => low_transform ord i)
  have hlow' : ‖∑' i, term (Real.sqrt 2*Y) transform (1/2) (ord i)‖ < 11/10000 := by
    rwa [tsum_eq_sum (s := K) (fun i hi => by
      have hx : i ∈ (K : Set (Low j)) := hset.symm ▸ Set.mem_univ i
      exact (hi hx).elim)]
  have e : (∑' i : Low j, zeroTerm Y i.val) =
      ∑' i : Low j, term (Real.sqrt 2*Y) transform (1/2) (ord i) :=
    tsum_congr (fun i => by rw [zeroTerm,i.property.1])
  rw [←hs.of_norm.tsum_subtype_add_tsum_subtype_compl {i | L i}]
  change ‖(∑' i : Low j, zeroTerm Y i.val) + ∑' i : High j, term (Real.sqrt 2*Y) transform (β i) (γ i)‖ < _
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith only [hlow',hHigh])
theorem transform_mass_child : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro m
  dsimp only
  intro h Y hY hs
  let R : Fin 3 → ℝ := ![117/1000,122/1000,126/1000]
  have hc : concrete (m.val+1) (cutoff (m.val+1)) (R m) := by
    simpa only [concrete,completed_eqf,cap_eq,mass,show (2:ℝ)-1/2=3/2 by norm_num,R] using h
  obtain ⟨obs⟩ := observations_of_concrete (by omega) hc
  have hm : 2 ≤ upperTransform (m.val+1) := by fin_cases m <;> norm_num [upperTransform]
  have hr : R m ≤ 126/1000 := by fin_cases m <;> norm_num [R]
  have H : Summable (fun i : GaussianZeroIndex (m.val+1) => ‖zeroTerm Y i‖) := by
    change absolutelySummable (completedGaussian (m.val+1)) Y
    rw [completed_eqf]
    exact hs
  have hb := zero_bound Y hY (m.val+1) (by omega) obs hm hr H
  have he := hb.le.trans (show (upperTransform (m.val+1)+2/100)/3*R m + 11/10000 ≤
    (![1107/10000,1157/10000,1327/10000] : Fin 3 → ℝ) m - 1/1000000 by
      fin_cases m <;> norm_num [upperTransform,R])
  change ‖total (completedGaussian (m.val+1)) Y‖ ≤ _ at he
  rw [completed_eqf] at he
  exact he
end
end A263979ZeroSumBridge
end

theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := A263979ZeroSumBridge.transform_mass_child
