import OMAStatements.S_oeis_a292507
import Mathlib
open Finset Nat Real

/-
The section AnalyticCombinatorics.Ch8.Partitions is adapted from UpperBound.lean
by Formally Correct, Apache License 2.0. We changed two proofs for Lean 4.33.1.
https://github.com/xiangyazi24/AnalyticCombinatorics/blob/7a1157d76b30c95d646f2e908762702859fb83b8/AnalyticCombinatorics/Ch8/Partitions/UpperBound.lean
                                 Apache License
                           Version 2.0, January 2004
                        https://www.apache.org/licenses/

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

   Copyright 2026 Xiang Huang

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       https://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/


namespace AnalyticCombinatorics.Ch8.Partitions

open scoped BigOperators

noncomputable def part (n : ℕ) : ℝ :=
  (Fintype.card (Nat.Partition n) : ℝ)

noncomputable def A : ℝ :=
  Real.pi ^ 2 / 6

lemma part_pos (n : ℕ) : 0 < part n := by
  dsimp [part]
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete n⟩

lemma A_pos : 0 < A := by
  dsimp [A]
  positivity

lemma A_nonneg : 0 ≤ A := A_pos.le

lemma log_one_div_le_self {u : ℝ} (hu : 0 < u) :
    log (1 + 1 / u) ≤ 1 / u := by
  have hpos : 0 < 1 + 1 / u := by positivity
  have := log_le_sub_one_of_pos hpos
  linarith

lemma neg_log_one_sub_le_tsum {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    -log (1 - y) = ∑' j : ℕ, y ^ (j + 1) / ((j : ℝ) + 1) := by
  have habs : |y| < 1 := by simpa [abs_of_nonneg hy0] using hy1
  exact (hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq.symm

lemma hasSum_one_div_nat_succ_sq :
    HasSum (fun j : ℕ => (1 : ℝ) / (((j : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' (G := ℝ)
    (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simpa [pow_two, add_comm, add_left_comm, add_assoc] using h

lemma tsum_one_div_nat_succ_sq :
    (∑' j : ℕ, (1 : ℝ) / (((j : ℝ) + 1) ^ 2)) = A := by
  simpa [A] using hasSum_one_div_nat_succ_sq.tsum_eq

lemma geom_ratio_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {m : ℕ} (hm : 0 < m) :
    x ^ m / (1 - x ^ m) ≤ x / ((m : ℝ) * (1 - x)) := by
  have hx0' : 0 ≤ x := hx0.le
  have hx1' : x ≤ 1 := hx1.le
  have hpow_lt_one : x ^ m < 1 := pow_lt_one₀ hx0' hx1 hm.ne'
  have hden_pos : 0 < 1 - x ^ m := sub_pos.mpr hpow_lt_one
  have hsmall_pos : 0 < (m : ℝ) * x ^ (m - 1) * (1 - x) := by
    have hmR : 0 < (m : ℝ) := cast_pos.mpr hm
    have hxpow : 0 < x ^ (m - 1) := pow_pos hx0 _
    have hxden : 0 < 1 - x := sub_pos.mpr hx1
    positivity
  have hsum_lower :
      (m : ℝ) * x ^ (m - 1) ≤ ∑ i ∈ range m, x ^ i := by
    calc
      (m : ℝ) * x ^ (m - 1) = ∑ i ∈ range m, x ^ (m - 1) := by
        simp [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range m, x ^ i := by
        refine sum_le_sum ?_
        intro i hi
        have hi_le : i ≤ m - 1 := le_pred_of_lt (mem_range.mp hi)
        exact pow_le_pow_of_le_one hx0' hx1' hi_le
  have hden_lower : (m : ℝ) * x ^ (m - 1) * (1 - x) ≤ 1 - x ^ m := by
    have hmul := mul_le_mul_of_nonneg_right hsum_lower (sub_nonneg.mpr hx1')
    simpa [geom_sum_mul_of_le_one hx1' m, mul_assoc] using hmul
  calc
    x ^ m / (1 - x ^ m) ≤ x ^ m / ((m : ℝ) * x ^ (m - 1) * (1 - x)) := by
      exact div_le_div_of_nonneg_left (pow_nonneg hx0' m) hsmall_pos hden_lower
    _ = x / ((m : ℝ) * (1 - x)) := by
      rw [show x ^ m = x ^ (m - 1) * x by
        rw [← pow_succ, Nat.sub_add_cancel hm]]
      field_simp [hx0.ne', (cast_pos.mpr hm).ne', sub_ne_zero.mpr hx1.ne]

lemma finite_partition_log_product_bound {n : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∑ i ∈ range n, -log (1 - x ^ (i + 1))) ≤ A * x / (1 - x) := by
  classical
  let f : ℕ → ℕ → ℝ := fun i j =>
    (x ^ (i + 1)) ^ (j + 1) / ((j : ℝ) + 1)
  have hx0' : 0 ≤ x := hx0.le
  have hx1' : x ≤ 1 := hx1.le
  have hf_sum : ∀ i ∈ range n, Summable (f i) := by
    intro i hi
    have hpow_nonneg : 0 ≤ x ^ (i + 1) := pow_nonneg hx0' _
    have hpow_lt : x ^ (i + 1) < 1 := pow_lt_one₀ hx0' hx1 (succ_ne_zero i)
    exact (hasSum_pow_div_log_of_abs_lt_one
      (by simpa [abs_of_nonneg hpow_nonneg] using hpow_lt)).summable
  have hlog_eq :
      (∑ i ∈ range n, -log (1 - x ^ (i + 1)))
        = ∑' j : ℕ, ∑ i ∈ range n, f i j := by
    rw [Summable.tsum_finsetSum hf_sum]
    refine sum_congr rfl ?_
    intro i hi
    have hpow_nonneg : 0 ≤ x ^ (i + 1) := pow_nonneg hx0' _
    have hpow_lt : x ^ (i + 1) < 1 := pow_lt_one₀ hx0' hx1 (succ_ne_zero i)
    exact neg_log_one_sub_le_tsum hpow_nonneg hpow_lt
  have hmajor_hasSum :
      HasSum (fun j : ℕ => x / (((j : ℝ) + 1) ^ 2 * (1 - x)))
        (A * x / (1 - x)) := by
    have h := hasSum_one_div_nat_succ_sq.mul_left (x / (1 - x))
    have heq : (fun j : ℕ => x / (((j : ℝ) + 1) ^ 2 * (1 - x))) =
        (fun j : ℕ => x / (1 - x) * (1 / ((j : ℝ) + 1) ^ 2)) := by
      funext j
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [heq, show A * x / (1 - x) = x / (1 - x) * (Real.pi ^ 2 / 6) by unfold A; ring]
    exact h
  rw [hlog_eq]
  have hbound :
      ∀ j : ℕ, (∑ i ∈ range n, f i j)
        ≤ x / (((j : ℝ) + 1) ^ 2 * (1 - x)) := by
    intro j
    have hm_pos : 0 < j + 1 := succ_pos j
    have hpowm_lt : x ^ (j + 1) < 1 := pow_lt_one₀ hx0' hx1 hm_pos.ne'
    have hgeom :
        HasSum (fun i : ℕ => (x ^ (j + 1)) ^ (i + 1) / ((j : ℝ) + 1))
          (x ^ (j + 1) / (1 - x ^ (j + 1)) / ((j : ℝ) + 1)) := by
      have hbase :
          HasSum (fun i : ℕ => (x ^ (j + 1)) ^ (i + 1))
            (x ^ (j + 1) / (1 - x ^ (j + 1))) := by
        let r := x ^ (j + 1)
        have hr_nonneg : 0 ≤ r := pow_nonneg hx0' _
        have hr_lt : r < 1 := by simpa [r] using hpowm_lt
        have hgeo := (hasSum_nat_add_iff' (G := ℝ)
          (f := fun i : ℕ => r ^ i) 1).mpr
          (hasSum_geometric_of_lt_one hr_nonneg hr_lt)
        have hgeo' : HasSum (fun i : ℕ => r ^ (i + 1)) (r / (1 - r)) := by
          have hden : 1 - r ≠ 0 := by linarith
          simpa only [sum_range_one, pow_zero,
            show (1-r)⁻¹ - 1 = r/(1-r) by field_simp [hden]; ring] using hgeo
        simpa [r] using hgeo'
      simpa [div_eq_mul_inv, mul_assoc] using hbase.mul_right (((j : ℝ) + 1)⁻¹)
    have hgeom_f :
        HasSum (fun i : ℕ => f i j)
          (x ^ (j + 1) / (1 - x ^ (j + 1)) / ((j : ℝ) + 1)) := by
      convert hgeom using 1
      funext i
      dsimp [f]
      rw [← pow_mul, ← pow_mul, mul_comm]
    calc
      (∑ i ∈ range n, f i j)
          ≤ x ^ (j + 1) / (1 - x ^ (j + 1)) / ((j : ℝ) + 1) := by
        refine sum_le_hasSum (range n) ?_ hgeom_f
        intro i hi
        dsimp [f]
        positivity
      _ ≤ x / (((j : ℝ) + 1) ^ 2 * (1 - x)) := by
        have hratio := geom_ratio_le hx0 hx1 hm_pos
        have hratio' :
            x ^ (j + 1) / (1 - x ^ (j + 1))
              ≤ x / (((j : ℝ) + 1) * (1 - x)) := by
          simpa using hratio
        have hden_nonneg : 0 ≤ ((j : ℝ) + 1)⁻¹ := by positivity
        calc
          x ^ (j + 1) / (1 - x ^ (j + 1)) / ((j : ℝ) + 1)
              = (x ^ (j + 1) / (1 - x ^ (j + 1))) * (((j : ℝ) + 1)⁻¹) := by
                ring
          _ ≤ (x / (((j : ℝ) + 1) * (1 - x))) * (((j : ℝ) + 1)⁻¹) := by
                exact mul_le_mul_of_nonneg_right hratio' hden_nonneg
          _ = x / (((j : ℝ) + 1) ^ 2 * (1 - x)) := by
                field_simp [pow_two]
  have hsumm_left : Summable (fun j : ℕ => ∑ i ∈ range n, f i j) :=
    Summable.of_nonneg_of_le
      (fun j => by
        refine sum_nonneg ?_
        intro i hi
        dsimp [f]
        positivity)
      hbound
      hmajor_hasSum.summable
  exact hasSum_le hbound hsumm_left.hasSum hmajor_hasSum

lemma partition_range_count_sum (n : ℕ) (p : Nat.Partition n) :
    (∑ i ∈ range n, p.parts.count (i + 1) * (i + 1)) = n := by
  have hIcc :
      (∑ m ∈ Finset.Icc 1 n, p.parts.count m * m) = n := by
    have hmem := Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag (p := p)
    have hsum := (mem_finsuppAntidiag.mp hmem).1
    simpa [Nat.Partition.toFinsuppAntidiag, mul_comm] using hsum
  calc
    (∑ i ∈ range n, p.parts.count (i + 1) * (i + 1))
        = ∑ m ∈ Finset.Icc 1 n, p.parts.count m * m := by
      refine sum_bij (fun i hi => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_Icc]
        constructor
        · exact succ_pos i
        · exact mem_range.mp hi
      · intro a ha b hb h
        exact succ.inj h
      · intro b hb
        rw [mem_Icc] at hb
        refine ⟨b - 1, ?_, ?_⟩
        · rw [mem_range]
          omega
        · exact Nat.sub_add_cancel hb.1
      · intro i hi
        rfl
    _ = n := hIcc

lemma partition_count_le_n {n i : ℕ} (p : Nat.Partition n) (hi : i ∈ range n) :
    p.parts.count (i + 1) ≤ n := by
  have hterm :
      p.parts.count (i + 1) * (i + 1) ≤ n := by
    have hsingle :
        p.parts.count (i + 1) * (i + 1)
          ≤ ∑ k ∈ range n, p.parts.count (k + 1) * (k + 1) := by
      exact single_le_sum
        (s := range n)
        (f := fun k => p.parts.count (k + 1) * (k + 1))
        (fun k hk => zero_le _) hi
    simpa [partition_range_count_sum n p] using hsingle
  have hcount_le :
      p.parts.count (i + 1) ≤ p.parts.count (i + 1) * (i + 1) := by
    nth_rewrite 1 [← mul_one (p.parts.count (i + 1))]
    exact mul_le_mul_left _ (succ_pos i)
  exact hcount_le.trans hterm

lemma partition_product_term_eq {n : ℕ} (z : ℝ) (p : Nat.Partition n) :
    (∏ a ∈ (range n).attach,
        z ^ ((a.1 + 1) * p.parts.count (a.1 + 1))) = z ^ n := by
  calc
    (∏ a ∈ (range n).attach,
        z ^ ((a.1 + 1) * p.parts.count (a.1 + 1)))
        = ∏ i ∈ range n, z ^ ((i + 1) * p.parts.count (i + 1)) := by
      simpa using
        (prod_attach (range n)
          (fun i => z ^ ((i + 1) * p.parts.count (i + 1))))
    _ = z ^ (∑ i ∈ range n, (i + 1) * p.parts.count (i + 1)) := by
      exact prod_pow_eq_pow_sum (range n)
        (fun i => (i + 1) * p.parts.count (i + 1)) z
    _ = z ^ n := by
      congr 1
      simpa [mul_comm] using partition_range_count_sum n p

lemma partition_multiplicity_injective (n : ℕ) :
    Function.Injective
      (fun p : Nat.Partition n =>
        fun i : ℕ => fun _hi : i ∈ range n => p.parts.count (i + 1)) := by
  intro p q h
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro m
  by_cases hm0 : m = 0
  · subst hm0
    have hp0 : 0 ∉ p.parts := by
      intro hp
      exact (not_lt_zero _) (p.parts_pos hp)
    have hq0 : 0 ∉ q.parts := by
      intro hq
      exact (not_lt_zero _) (q.parts_pos hq)
    simp [Multiset.count_eq_zero_of_notMem hp0, Multiset.count_eq_zero_of_notMem hq0]
  · have hmpos : 0 < m := pos_of_ne_zero hm0
    by_cases hmn : m ≤ n
    · have hi : m - 1 ∈ range n := by
        rw [mem_range]
        omega
      have hval := congr_fun (congr_fun h (m - 1)) hi
      simpa [Nat.sub_add_cancel hmpos] using hval
    · have hpmn : m ∉ p.parts := by
        intro hp
        exact hmn (Nat.Partition.le_of_mem_parts hp)
      have hqmn : m ∉ q.parts := by
        intro hq
        exact hmn (Nat.Partition.le_of_mem_parts hq)
      simp [Multiset.count_eq_zero_of_notMem hpmn, Multiset.count_eq_zero_of_notMem hqmn]

lemma partition_le_truncated_product {n : ℕ} {z : ℝ} (hz0 : 0 ≤ z) :
    part n * z ^ n
      ≤ ∏ i ∈ range n, ∑ j ∈ range (n + 1), z ^ ((i + 1) * j) := by
  classical
  let enc : Nat.Partition n → (i : ℕ) → i ∈ range n → ℕ :=
    fun p i _hi => p.parts.count (i + 1)
  let term : ((i : ℕ) → i ∈ range n → ℕ) → ℝ :=
    fun q => ∏ a ∈ (range n).attach, z ^ ((a.1 + 1) * q a.1 a.2)
  have henc_mem :
      ∀ p : Nat.Partition n, enc p ∈ (range n).pi (fun _ => range (n + 1)) := by
    intro p
    rw [mem_pi]
    intro i hi
    rw [mem_range]
    exact Nat.lt_succ_iff.mpr (partition_count_le_n p hi)
  have henc_inj : Set.InjOn enc (univ : Finset (Nat.Partition n)) := by
    intro p _ q _ hpq
    exact partition_multiplicity_injective n hpq
  have hterm_enc : ∀ p : Nat.Partition n, term (enc p) = z ^ n := by
    intro p
    dsimp [term, enc]
    exact partition_product_term_eq z p
  have hleft :
      part n * z ^ n = ∑ p : Nat.Partition n, term (enc p) := by
    simp [part, hterm_enc, sum_const, nsmul_eq_mul, mul_comm]
  have himage_subset :
      image enc (univ : Finset (Nat.Partition n))
        ⊆ (range n).pi (fun _ => range (n + 1)) := by
    intro q hq
    rw [mem_image] at hq
    rcases hq with ⟨p, _hp, rfl⟩
    exact henc_mem p
  calc
    part n * z ^ n = ∑ p : Nat.Partition n, term (enc p) := hleft
    _ = ∑ q ∈ image enc (univ : Finset (Nat.Partition n)), term q := by
      exact (sum_image henc_inj).symm
    _ ≤ ∑ q ∈ (range n).pi (fun _ => range (n + 1)), term q := by
      exact sum_le_sum_of_subset_of_nonneg himage_subset
        (fun q _hq _hnot => by
          dsimp [term]
          exact prod_nonneg (fun a _ha => pow_nonneg hz0 _))
    _ = ∏ i ∈ range n, ∑ j ∈ range (n + 1), z ^ ((i + 1) * j) := by
      rw [prod_sum]

lemma partition_log_bound_x (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    log (part n) ≤ -((n : ℝ) * log z) + A * z / (1 - z) := by
  classical
  have hz0' : 0 ≤ z := hz0.le
  have hcomb := partition_le_truncated_product (n := n) (z := z) hz0'
  let trunc : ℝ := ∏ i ∈ range n,
    ∑ j ∈ range (n + 1), z ^ ((i + 1) * j)
  let euler : ℝ := ∏ i ∈ range n, (1 - z ^ (i + 1))⁻¹
  have hleft_pos : 0 < part n * z ^ n := mul_pos (part_pos n) (pow_pos hz0 n)
  have htrunc_pos : 0 < trunc := by
    dsimp [trunc]
    refine prod_pos ?_
    intro i hi
    refine sum_pos' ?_ ?_
    · intro j hj
      exact pow_nonneg hz0' _
    · refine ⟨0, by simp, ?_⟩
      simp
  have htrunc_le_euler : trunc ≤ euler := by
    dsimp [trunc, euler]
    refine prod_le_prod ?_ ?_
    · intro i hi
      refine sum_nonneg ?_
      intro j hj
      exact pow_nonneg hz0' _
    · intro i hi
      have hbase_lt : z ^ (i + 1) < 1 :=
        pow_lt_one₀ hz0' hz1 (succ_ne_zero i)
      have hgeom := hasSum_geometric_of_lt_one (pow_nonneg hz0' _) hbase_lt
      have hsumle :
          (∑ j ∈ range (n + 1), (z ^ (i + 1)) ^ j)
            ≤ (1 - z ^ (i + 1))⁻¹ := by
        exact sum_le_hasSum (range (n + 1))
          (fun j hj => pow_nonneg (pow_nonneg hz0' _) _) hgeom
      simpa [pow_mul] using hsumle
  have hlog_comb :
      log (part n * z ^ n) ≤ log trunc :=
    log_le_log hleft_pos (by simpa [trunc] using hcomb)
  have hlog_trunc_euler : log trunc ≤ log euler :=
    log_le_log htrunc_pos htrunc_le_euler
  have hlog_euler :
      log euler = ∑ i ∈ range n, -log (1 - z ^ (i + 1)) := by
    dsimp [euler]
    rw [log_prod]
    · refine sum_congr rfl ?_
      intro i hi
      rw [log_inv]
    · intro i hi
      have hbase_lt : z ^ (i + 1) < 1 :=
        pow_lt_one₀ hz0' hz1 (succ_ne_zero i)
      exact inv_ne_zero (by linarith)
  have hlog_left :
      log (part n * z ^ n) = log (part n) + (n : ℝ) * log z := by
    rw [log_mul (part_pos n).ne' (pow_pos hz0 n).ne']
    rw [Real.log_pow]
  have hmain :
      log (part n) + (n : ℝ) * log z ≤ A * z / (1 - z) := by
    calc
      log (part n) + (n : ℝ) * log z
          = log (part n * z ^ n) := hlog_left.symm
      _ ≤ log trunc := hlog_comb
      _ ≤ log euler := hlog_trunc_euler
      _ = ∑ i ∈ range n, -log (1 - z ^ (i + 1)) := hlog_euler
      _ ≤ A * z / (1 - z) := finite_partition_log_product_bound hz0 hz1
  linarith

theorem partition_log_upper (n : ℕ) (hn : 0 < n) :
    log (part n) ≤ 2 * sqrt (A * n) := by
  let s : ℝ := sqrt (A * (n : ℝ))
  let y : ℝ := (n : ℝ) / s
  let z : ℝ := y / (1 + y)
  have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnR_nonneg : 0 ≤ (n : ℝ) := hnR_pos.le
  have hs_arg_nonneg : 0 ≤ A * (n : ℝ) := mul_nonneg A_nonneg hnR_nonneg
  have hs_pos : 0 < s := by
    dsimp [s]
    exact sqrt_pos_of_pos (mul_pos A_pos hnR_pos)
  have hs_sq : s ^ 2 = A * (n : ℝ) := by
    dsimp [s]
    exact sq_sqrt hs_arg_nonneg
  have hy_pos : 0 < y := by
    dsimp [y]
    exact div_pos hnR_pos hs_pos
  have hz_pos : 0 < z := by
    dsimp [z]
    positivity
  have hz_lt_one : z < 1 := by
    dsimp [z]
    rw [div_lt_one (by positivity : 0 < 1 + y)]
    linarith
  have hz_ratio : z / (1 - z) = y := by
    dsimp [z]
    field_simp [show 1 + y ≠ 0 by positivity]
    ring
  have hzinv : z⁻¹ = 1 + 1 / y := by
    dsimp [z]
    field_simp [hy_pos.ne', show 1 + y ≠ 0 by positivity]
    ring
  have hneglog : -log z = log (1 + 1 / y) := by
    rw [← log_inv, hzinv]
  have hneglog_le : -log z ≤ 1 / y := by
    rw [hneglog]
    exact log_one_div_le_self hy_pos
  have hny : (n : ℝ) / y = s := by
    dsimp [y]
    field_simp [hnR_pos.ne', hs_pos.ne']
  have hAy : A * y = s := by
    dsimp [y]
    field_simp [hs_pos.ne']
    rw [← hs_sq]
  have hopt :
      -((n : ℝ) * log z) + A * z / (1 - z) ≤ 2 * s := by
    calc
      -((n : ℝ) * log z) + A * z / (1 - z)
          = (n : ℝ) * (-Real.log z) + A * (z / (1 - z)) := by ring
      _ ≤ (n : ℝ) * (1 / y) + A * y := by
        rw [hz_ratio]
        exact add_le_add (mul_le_mul_of_nonneg_left hneglog_le hnR_nonneg) le_rfl
      _ = (n : ℝ) / y + A * y := by ring
      _ = 2 * s := by
        rw [hny, hAy]
        ring
  exact (partition_log_bound_x n hz_pos hz_lt_one).trans (by simpa [s] using hopt)

theorem two_sqrt_A_eq (n : ℕ) :
    2 * Real.sqrt (A * n) = Real.pi * Real.sqrt (2 * n / 3) := by
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  have hleft_nonneg : 0 ≤ 2 * sqrt (A * n) := by positivity
  have hright_nonneg : 0 ≤ Real.pi * Real.sqrt (2 * n / 3) := by positivity
  have harg_right : 0 ≤ (2 : ℝ) * n / 3 := by positivity
  have hsq :
      (2 * Real.sqrt (A * n)) ^ 2
        = (Real.pi * Real.sqrt (2 * n / 3)) ^ 2 := by
    rw [mul_pow, sq_sqrt (mul_nonneg A_nonneg hn_nonneg)]
    rw [mul_pow, sq_sqrt harg_right]
    simp [A]
    ring
  have habs := (sq_eq_sq_iff_abs_eq_abs
    (2 * Real.sqrt (A * n)) (Real.pi * Real.sqrt (2 * n / 3))).mp hsq
  rw [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] at habs
  exact habs

theorem partition_upper_exp (n : ℕ) :
    part n ≤ Real.exp (Real.pi * Real.sqrt (2 * n / 3)) := by
  by_cases hn : 0 < n
  · have hlog := partition_log_upper n hn
    have hexp : part n ≤ exp (2 * sqrt (A * n)) :=
      (log_le_iff_le_exp (part_pos n)).mp hlog
    rw [two_sqrt_A_eq n] at hexp
    exact hexp
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [part]

end AnalyticCombinatorics.Ch8.Partitions



open Filter Topology Finset
open OMA.S_oeis_a292507

namespace ColoredProof

private theorem noOne_pos {k : ℕ} (hk : 2 ≤ k) : 0 < withoutOnes k := by
  classical
  apply card_pos.mpr
  refine ⟨Nat.Partition.indiscrete k, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp [Nat.Partition.indiscrete_parts (show k ≠ 0 by omega), show 1 ≠ k by omega]

private theorem central_le {n : ℕ} (hn : 4 ≤ n) :
    2^n ≤ (n+1)*colored n := by
  classical
  have kpos := noOne_pos (k:=n/2) (by omega)
  have hterm : n.choose (n/2) ≤ colored n := calc
    _ ≤ n.choose (n/2) * withoutOnes (n/2) := Nat.le_mul_of_pos_right _ kpos
    _ ≤ _ := single_le_sum (f:=fun k => n.choose k * withoutOnes k)
      (fun _ _ => zero_le _) (mem_range.mpr (by omega))
  calc
    2 ^ n = ∑ k ∈ range (n+1), n.choose k := (sum_range_choose n).symm
    _ ≤ ∑ _k ∈ range (n+1), colored n := by
      gcongr with k
      exact (choose_le_middle k n).trans hterm
    _ = _ := by simp

private theorem upper (partBound : ∀ n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2*n/3))) (n : ℕ) :
    (colored n : ℝ) ≤ (2:ℝ)^n*Real.exp (Real.pi * Real.sqrt (2*n/3)) := by
  classical
  have one (k : ℕ) (hk : k ∈ range (n+1)) :
      (withoutOnes k : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2*n/3)) := by
    have h : withoutOnes k ≤ Fintype.card (Nat.Partition k) := card_le_univ _
    calc
      (withoutOnes k : ℝ) ≤ Fintype.card (Nat.Partition k) := by exact_mod_cast h
      _ ≤ _ := (partBound k).trans (by
        have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by simpa using mem_range.mp hk)
        gcongr)
  unfold colored
  push_cast
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k : ℝ) * Real.exp (Real.pi * Real.sqrt (2*n/3)) := by
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (one k hk) (by positivity)
    _ = _ := by rw [←sum_mul]; congr 1; exact_mod_cast sum_range_choose n

theorem result (partBound : ∀ n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2*n/3))) :
    Tendsto (fun n : ℕ => Real.log (colored n) /
      (Real.log 2 * (n : ℝ) + Real.pi * Real.sqrt ((n : ℝ)/3) -
        3*Real.log n/2)) atTop (𝓝 1) := by
  have nh : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have invh : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp nh
  have logh : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp nh
  have sqh : Tendsto (fun n : ℕ => sqrt (n:ℝ) / n) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp nh)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hs := sq_sqrt h.le
    have hp := sqrt_pos.mpr h
    dsimp [Function.comp_def]
    field_simp
    nlinarith
  have low : Tendsto (fun n : ℕ => Real.log 2 - (Real.log 2*(n:ℝ)⁻¹+Real.log n/n))
      atTop (𝓝 (log 2)) := by
    simpa using (tendsto_const_nhds (x:=Real.log 2)).sub
      (((tendsto_const_nhds (x:=Real.log 2)).mul invh).add logh)
  have high : Tendsto (fun n : ℕ => Real.log 2 +
      (Real.pi*Real.sqrt (2/3))*(Real.sqrt (n:ℝ)/n)) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x:=Real.log 2)).add
      ((tendsto_const_nhds (x:=Real.pi*Real.sqrt (2/3))).mul sqh)
  have sandwich : Tendsto (fun n : ℕ => Real.log (colored n) / (n:ℝ)) atTop (𝓝 (Real.log 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have bound : (2:ℝ)^n ≤ ((n:ℝ)+1)*colored n := by exact_mod_cast central_le hn
      have posn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      have posa : (0:ℝ)<colored n := by
        have : 0 < colored n := by
          by_contra! h
          have := central_le hn
          simp [eq_zero_of_le_zero h] at this
        exact_mod_cast this
      have small := log_le_log (by positivity : 0<(2:ℝ)^n) bound
      rw [Real.log_pow,Real.log_mul (by positivity) posa.ne'] at small
      have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
      have big := log_le_log (by positivity : 0<(n:ℝ)+1)
        (show (n:ℝ)+1≤2*n by linarith)
      rw [log_mul (by norm_num) posn.ne'] at big
      field_simp [posn.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have posn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      have hp : 0 < colored n := by
        by_contra! h
        have := central_le hn
        simp [eq_zero_of_le_zero h] at this
      have bound := log_le_log (by exact_mod_cast hp : (0:ℝ)<colored n) (upper partBound n)
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp,
        show 2*(n:ℝ)/3=(2/3)*n by ring,sqrt_mul (by norm_num)] at bound
      field_simp [posn.ne']
      nlinarith
  have den : Tendsto (fun n : ℕ => (Real.log 2*n+Real.pi*Real.sqrt ((n:ℝ)/3)-
      3*Real.log n/2)/n) atTop (𝓝 (Real.log 2)) := by
    have alt := ((tendsto_const_nhds (x:=Real.log 2)).add
      ((tendsto_const_nhds (x:=Real.pi/Real.sqrt 3)).mul sqh)).sub
      ((tendsto_const_nhds (x:=(3/2:ℝ))).mul logh)
    apply (show Tendsto _ _ (𝓝 (Real.log 2)) from by simpa using alt).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [sqrt_div h.le]
    field_simp <;> ring
  have nz := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) from by simpa [nz] using sandwich.div den nz).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  simpa only [Pi.div_apply, sqrt_div (show 0 ≤ (n:ℝ) by positivity)] using
    div_div_div_cancel_right₀ h (log (colored n))
      (Real.log 2 * n + Real.pi * Real.sqrt ((n:ℝ)/3) - 3*Real.log n/2)

end ColoredProof

theorem OMA.solution : type_of% @OMA.S_oeis_a292507.main :=
  ColoredProof.result AnalyticCombinatorics.Ch8.Partitions.partition_upper_exp
