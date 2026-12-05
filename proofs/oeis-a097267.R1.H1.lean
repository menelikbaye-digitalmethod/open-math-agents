import OMAReductions.R_oeis_a097267_R1

/-!
The primitive representation formula, the comparison with positive cuboids,
and the Legendre-symbol recurrence are from bdolan02's merged
proofs/oeis-a097267.lean. Its ATLAS attribution and license follow.
This file specializes the comparison to the diagonal in this reduction.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

ATLAS source license follows.

Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a “NOTICE” text file as part of its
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
      Contributor provides its Contributions) on an “AS IS” BASIS,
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
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

noncomputable section

namespace Nat

/-- `threeSquareRepresentationCount n` counts ordered triples `(x, y, z)` with
    `x, y, z ∈ [-(n : ℤ), n]` and `x ^ 2 + y ^ 2 + z ^ 2 = n`. The interval
    `[-(n : ℤ), n]` contains every integer solution and handles `n = 0`, so
    this realizes the exact source count `r₃(n)`.
    Primary source: E. T. Mortenson, arXiv:1702.01627v2,
    `Mortenson-AC-Gauss-arxiv-v2.tex` lines 127-131 (span SHA-256
    `2f2704bfc2f61e5fc50b27df3e14542a0ef19ddd4c7580c7f589f23d38ccff12`,
    file SHA-256 `13bccb58b9397a2bf3fb713779f0d76623513aec5c0f313a3cf95cf8466b5cf3`)
    defining `rₛ` by `Rₛ(q) = ∑ₙ rₛ(n) (-q) ^ n = (∑_{m ∈ ℤ} (-1) ^ m q ^ (m ^ 2)) ^ s`
    (ordered signed integer tuples). Ranked source arXiv:2307.05244 `main.tex`
    lines 78-82 (span SHA-256 `08a4b80a1e84386e7dc97f8d87e1a4f84945d55022722618d59beca2382f9942`)
    identifies the equation `x ^ 2 + y ^ 2 + z ^ 2 = n`. -/
def threeSquareRepresentationCount (n : ℕ) : ℕ :=
  ((((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))) ×ˢ
      (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
      (fun p : (ℤ × ℤ) × ℤ => p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 = (n : ℤ))).card


end Nat

namespace MetaMathlibExt

/-! # Legendre-symbol recursion for sums of three squares

This file proves the prime-power recursion for `Nat.threeSquareRepresentationCount` in terms of a
Legendre symbol and a geometric sum.
-/

private abbrev c7 := (ℤ × ℤ) × ℤ

private abbrev c8 (p : ℕ) := (ZMod p × ZMod p) × ZMod p

private def cC {R : Type*} [Semiring R] (x : (R × R) × R) : R :=
  x.1.1 ^ 2 + x.1.2 ^ 2 + x.2 ^ 2

private def cD {R : Type*} [Semiring R] (x y : (R × R) × R) : R :=
  x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2 * y.2

private def cp (p : ℕ) (x : c7) : c8 p :=
  (((x.1.1 : ZMod p), (x.1.2 : ZMod p)), (x.2 : ZMod p))

private def cf (c : ℤ) (x : c7) : c7 :=
  ((c * x.1.1, c * x.1.2), c * x.2)

private def ct {R : Type*} [Add R] (x y : (R × R) × R) : (R × R) × R :=
  ((x.1.1 + y.1.1, x.1.2 + y.1.2), x.2 + y.2)

private def cu {R : Type*} [Sub R] (x y : (R × R) × R) : (R × R) × R :=
  ((x.1.1 - y.1.1, x.1.2 - y.1.2), x.2 - y.2)

private def cw (n : ℕ) : Finset c7 :=
  ((((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))) ×ˢ
      (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
      (fun x => cC x = (n : ℤ)))

private lemma bG (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ)) :
    a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rw [Finset.mem_Icc]
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  have ha : a ^ 2 ≤ (n : ℤ) := by omega
  have hpos := Int.le_self_sq a
  have hneg := Int.le_self_sq (-a)
  rw [show (-a) ^ 2 = a ^ 2 by ring] at hneg
  omega

private lemma bT {n : ℕ} {x : c7} :
    x ∈ cw n ↔ cC x = (n : ℤ) := by
  rw [cw, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_product, Finset.mem_product]
    have h₁ := bG n x.1.1 x.1.2 x.2 h
    have h₂ := bG n x.1.2 x.1.1 x.2 (by
      dsimp [cC] at h ⊢
      linear_combination h)
    have h₃ := bG n x.2 x.1.1 x.1.2 (by
      dsimp [cC] at h ⊢
      linear_combination h)
    exact ⟨⟨h₁, h₂⟩, h₃⟩

private lemma bN (n : ℕ) :
    (cw n).card = Nat.threeSquareRepresentationCount n := by
  rfl

private def cj (x : c7) : Quaternion ℤ :=
  { re := 0, imI := x.1.1, imJ := x.1.2, imK := x.2 }

private def cx (q : Quaternion ℤ) : c7 :=
  ((q.imI, q.imJ), q.imK)

private def cq (q : Quaternion ℤ) (x : c7) : c7 :=
  cx (q * cj x * star q)

private lemma aT : Function.Injective cj := by
  intro x y h
  have hI := congrArg (fun q : Quaternion ℤ => q.imI) h
  have hJ := congrArg (fun q : Quaternion ℤ => q.imJ) h
  have hK := congrArg (fun q : Quaternion ℤ => q.imK) h
  exact Prod.ext (Prod.ext hI hJ) hK

private lemma bq (x : c7) :
    Quaternion.normSq (cj x) = cC x := by
  rw [Quaternion.normSq_def']
  simp [cj, cC]

private lemma bu (q : Quaternion ℤ) (x : c7) :
    (q * cj x * star q).re = 0 := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  simp only [cj]
  ring

private lemma bJ (q : Quaternion ℤ) (x : c7) :
    cj (cq q x) = q * cj x * star q := by
  apply Quaternion.ext
  · exact (bu q x).symm
  · rfl
  · rfl
  · rfl

private lemma bL (q r : Quaternion ℤ) (x : c7) :
    cq q (cq r x) = cq (q * r) x := by
  apply aT
  calc
    cj (cq q (cq r x)) =
        q * cj (cq r x) * star q := bJ q _
    _ = q * (r * cj x * star r) * star q := by
      rw [bJ]
    _ = (q * r) * cj x * star (q * r) := by
      rw [star_mul]
      simp only [mul_assoc]
    _ = cj (cq (q * r) x) := (bJ _ _).symm

private lemma cc (q : Quaternion ℤ) (x : c7) :
    cC (cq q x) = Quaternion.normSq q ^ 2 * cC x := by
  calc
    cC (cq q x) =
        Quaternion.normSq (cj (cq q x)) :=
      (bq _).symm
    _ = Quaternion.normSq (q * cj x * star q) := by
      rw [bJ]
    _ = Quaternion.normSq q ^ 2 * cC x := by
      rw [map_mul, map_mul, Quaternion.normSq_star, bq]
      ring

private lemma bo (q : Quaternion ℤ) (x : c7) :
    (cq q x).1.1 =
      (q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2) * x.1.1 +
      2 * (q.imI * q.imJ - q.re * q.imK) * x.1.2 +
      2 * (q.imI * q.imK + q.re * q.imJ) * x.2 := by
  simp only [cq, cx, Quaternion.imI_mul,
    Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  simp only [cj]
  ring

private lemma bn (q : Quaternion ℤ) (x : c7) :
    (cq q x).1.2 =
      2 * (q.imI * q.imJ + q.re * q.imK) * x.1.1 +
      (q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2) * x.1.2 +
      2 * (q.imJ * q.imK - q.re * q.imI) * x.2 := by
  simp only [cq, cx, Quaternion.imJ_mul,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  simp only [cj]
  ring

private lemma bS (q : Quaternion ℤ) (x : c7) :
    (cq q x).2 =
      2 * (q.imI * q.imK - q.re * q.imJ) * x.1.1 +
      2 * (q.imJ * q.imK + q.re * q.imI) * x.1.2 +
      (q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2) * x.2 := by
  simp only [cq, cx, Quaternion.imK_mul,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  simp only [cj]
  ring

private lemma bQ (c : ℤ) (q : Quaternion ℤ) (x : c7) :
    cq (c • q) x = cf (c ^ 2) (cq q x) := by
  apply Prod.ext
  · apply Prod.ext
    · simp only [cf]
      rw [bo, bo]
      simp
      ring
    · simp only [cf]
      rw [bn, bn]
      simp
      ring
  · simp only [cf]
    rw [bS, bS]
    simp
    ring

private lemma bs (c : ℤ) (x : c7) :
    cq (c : Quaternion ℤ) x = cf (c ^ 2) x := by
  apply Prod.ext
  · apply Prod.ext
    · simp only [cf]
      rw [bo]
      simp
    · simp only [cf]
      rw [bn]
      simp
  · simp only [cf]
    rw [bS]
    simp

private lemma bh (q : Quaternion ℤ) (x : c7) :
    cq q (cq (star q) x) =
      cf (Quaternion.normSq q ^ 2) x := by
  rw [bL, Quaternion.self_mul_star]
  exact bs _ _

private lemma bd (q : Quaternion ℤ) (x : c7) :
    cq (star q) (cq q x) =
      cf (Quaternion.normSq q ^ 2) x := by
  rw [bL, Quaternion.star_mul_self]
  exact bs _ _

private lemma bp (q : Quaternion ℤ) (z u : c7) :
    cD (cq (star q) z) u = cD z (cq q u) := by
  simp only [cD]
  rw [bo, bn, bS,
    bo, bn, bS]
  simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

private def c1 (p : ℕ) (q : Quaternion ℤ) (w : c8 p) : Prop :=
  ∀ x, ∃ t : ZMod p, cp p (cq q x) = t • w

private lemma bF (p : ℕ) (c : ℤ) (x : c7) :
    cp p (cf c x) = (c : ZMod p) • cp p x := by
  apply Prod.ext
  · apply Prod.ext <;> simp [cp, cf]
  · simp [cp, cf]

private lemma aD {p : ℕ} [Fact (Nat.Prime p)]
    {q q' r : Quaternion ℤ}
    {w : c8 p} {c : ℤ} (hc : (c : ZMod p) ≠ 0)
    (hqr : c • q' = q * r) (hq : c1 p q w) :
    c1 p q' w := by
  intro x
  obtain ⟨t, ht⟩ := hq (cq r x)
  have hs : ((c : ZMod p) ^ 2) • cp p (cq q' x) = t • w := by
    calc
      ((c : ZMod p) ^ 2) • cp p (cq q' x) =
          cp p (cf (c ^ 2) (cq q' x)) := by
        rw [← Int.cast_pow]
        exact (bF p (c ^ 2) (cq q' x)).symm
      _ = cp p (cq (c • q') x) := by
        rw [bQ]
      _ = cp p (cq (q * r) x) := by rw [hqr]
      _ = cp p (cq q (cq r x)) := by
        rw [bL]
      _ = t • w := ht
  refine ⟨(((c : ZMod p) ^ 2)⁻¹ * t), ?_⟩
  have hi := congrArg (fun v : c8 p => ((c : ZMod p) ^ 2)⁻¹ • v) hs
  have hc2 : (c : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  simpa [smul_smul, hc2] using hi

private def co : Quaternion ℤ :=
  { re := 1, imI := -1, imJ := 0, imK := 0 }

private def cn : Quaternion ℤ :=
  { re := 1, imI := 0, imJ := -1, imK := 0 }

private def cm : Quaternion ℤ :=
  { re := 1, imI := 0, imJ := 0, imK := -1 }

private lemma aI :
    ∀ a b c d : ZMod 2, a + b + c + d = 0 →
      (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  decide

private lemma bt (a : ZMod 2) : a ^ 2 = a := by
  revert a
  decide

private lemma aq (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma bM (e : Quaternion ℤ)
    (h : e = co ∨ e = cn ∨ e = cm) :
    Quaternion.normSq e = 2 := by
  rcases h with rfl | rfl | rfl <;>
    rw [Quaternion.normSq_def'] <;> norm_num [co, cn, cm]

private lemma a9 (z : ℤ) (h : (z : ZMod 2) = 0) :
    (2 : ℤ) ∣ z := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp h

private lemma aA (q : Quaternion ℤ)
    (h2 : (2 : ℤ) ∣ Quaternion.normSq q) :
    ∃ e : Quaternion ℤ,
      Quaternion.normSq e = 2 ∧
      (2 : ℤ) ∣ (q * e).re ∧ (2 : ℤ) ∣ (q * e).imI ∧
      (2 : ℤ) ∣ (q * e).imJ ∧ (2 : ℤ) ∣ (q * e).imK := by
  have hn : ((Quaternion.normSq q : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
  have hsum : (q.re : ZMod 2) + q.imI + q.imJ + q.imK = 0 := by
    rw [Quaternion.normSq_def'] at hn
    push_cast at hn
    simpa only [bt] using hn
  rcases aI _ _ _ _ hsum with h | h | h
  · refine ⟨co, bM _ (Or.inl rfl), ?_⟩
    obtain ⟨h₁, h₂⟩ := h
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    dsimp only [co]
    constructor
    · apply a9
      push_cast
      rw [h₁]
      simp
    constructor
    · apply a9
      push_cast
      rw [h₁]
      simp [aq]
    constructor
    · apply a9
      push_cast
      rw [h₂]
      simp [aq]
    · apply a9
      push_cast
      rw [h₂]
      simp [aq]
  · refine ⟨cn, bM _ (Or.inr (Or.inl rfl)), ?_⟩
    obtain ⟨h₁, h₂⟩ := h
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    dsimp only [cn]
    constructor
    · apply a9
      push_cast
      rw [h₁]
      simp
    constructor
    · apply a9
      push_cast
      rw [h₂]
      simp
    constructor
    · apply a9
      push_cast
      rw [h₁]
      simp [aq]
    · apply a9
      push_cast
      rw [h₂]
      simp [aq]
  · refine ⟨cm, bM _ (Or.inr (Or.inr rfl)), ?_⟩
    obtain ⟨h₁, h₂⟩ := h
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    dsimp only [cm]
    constructor
    · apply a9
      push_cast
      rw [h₁]
      simp
    constructor
    · apply a9
      push_cast
      rw [h₂]
      simp [aq]
    constructor
    · apply a9
      push_cast
      rw [h₂]
      simp [aq]
    · apply a9
      push_cast
      rw [h₁]
      simp [aq]

private def c4 (q : Quaternion ℤ) (c : ℤ) : Quaternion ℤ :=
  { re := q.re / c, imI := q.imI / c, imJ := q.imJ / c, imK := q.imK / c }

private lemma bg (q : Quaternion ℤ) (c : ℤ)
    (hre : c ∣ q.re) (hI : c ∣ q.imI) (hJ : c ∣ q.imJ) (hK : c ∣ q.imK) :
    c • c4 q c = q := by
  apply Quaternion.ext
  · change c * (q.re / c) = q.re
    exact Int.mul_ediv_cancel' hre
  · change c * (q.imI / c) = q.imI
    exact Int.mul_ediv_cancel' hI
  · change c * (q.imJ / c) = q.imJ
    exact Int.mul_ediv_cancel' hJ
  · change c * (q.imK / c) = q.imK
    exact Int.mul_ediv_cancel' hK

private lemma bm {p m : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (q : Quaternion ℤ) (w : c8 p)
    (hm : 0 < m) (hm2 : 2 ∣ m)
    (hnorm : Quaternion.normSq q = (m : ℤ) * p)
    (halign : c1 p q w) :
    ∃ q' : Quaternion ℤ,
      Quaternion.normSq q' = ((m / 2 : ℕ) : ℤ) * p ∧
      0 < m / 2 ∧ m / 2 < m ∧ c1 p q' w := by
  have hnorm2 : (2 : ℤ) ∣ Quaternion.normSq q := by
    obtain ⟨k, hk⟩ := hm2
    refine ⟨(k : ℤ) * p, ?_⟩
    rw [hnorm, hk]
    push_cast
    ring
  obtain ⟨e, he, hre, hI, hJ, hK⟩ := aA q hnorm2
  let q' := c4 (q * e) 2
  have hscale : (2 : ℤ) • q' = q * e := by
    exact bg _ _ hre hI hJ hK
  have hnscale := congrArg Quaternion.normSq hscale
  rw [Quaternion.normSq_smul, map_mul, he, hnorm] at hnscale
  have hnorm' : Quaternion.normSq q' = ((m / 2 : ℕ) : ℤ) * p := by
    obtain ⟨k, hk⟩ := hm2
    subst m
    norm_num at hnscale ⊢
    nlinarith
  have hmdivpos : 0 < m / 2 := Nat.div_pos (by omega) (by decide)
  have hmdivlt : m / 2 < m := Nat.div_lt_self hm (by decide)
  have htwo : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hnat : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hnat
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  refine ⟨q', hnorm', hmdivpos, hmdivlt, ?_⟩
  exact aD htwo hscale halign

private lemma bB (z : ℤ) (k : ℕ) :
    (z.bmod (2 * k + 1)) ^ 2 ≤ (k : ℤ) ^ 2 := by
  have hlo := Int.le_bmod (x := z) (m := 2 * k + 1) (by omega)
  have hhi := Int.bmod_lt (x := z) (m := 2 * k + 1) (by omega)
  norm_num [Nat.cast_add, Nat.cast_mul] at hlo hhi
  have hdivlo : (2 * (k : ℤ) + 1) / 2 = k := by omega
  have hdivhi : (2 * (k : ℤ) + 1 + 1) / 2 = k + 1 := by omega
  rw [hdivlo] at hlo
  rw [hdivhi] at hhi
  nlinarith

private def bU (q : Quaternion ℤ) (m : ℕ) : Quaternion ℤ :=
  { re := q.re.bmod m, imI := q.imI.bmod m,
    imJ := q.imJ.bmod m, imK := q.imK.bmod m }

private lemma bD (z : ℤ) (m : ℕ) :
    ((z.bmod m : ℤ) : ZMod m) = (z : ZMod m) := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  exact Int.bmod_emod

private lemma b6 (q : Quaternion ℤ) (m p : ℕ)
    (hnorm : Quaternion.normSq q = (m : ℤ) * p) :
    (m : ℤ) ∣ Quaternion.normSq (bU q m) := by
  have hz : ((Quaternion.normSq q : ℤ) : ZMod m) = 0 := by
    rw [hnorm]
    push_cast
    simp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Quaternion.normSq_def']
  push_cast
  simp only [bU, bD]
  rw [Quaternion.normSq_def'] at hz
  push_cast at hz
  exact hz

private lemma ay {p m : ℕ} [Fact (Nat.Prime p)]
    (q : Quaternion ℤ) (hm3 : 3 ≤ m) (hmp : m < p)
    (hnorm : Quaternion.normSq q = (m : ℤ) * p) :
    Quaternion.normSq (bU q m) ≠ 0 := by
  intro hz
  have hqzero : bU q m = 0 := Quaternion.normSq_eq_zero.mp hz
  have hre0 : q.re.bmod m = 0 := congrArg (fun a : Quaternion ℤ => a.re) hqzero
  have hI0 : q.imI.bmod m = 0 := congrArg (fun a : Quaternion ℤ => a.imI) hqzero
  have hJ0 : q.imJ.bmod m = 0 := congrArg (fun a : Quaternion ℤ => a.imJ) hqzero
  have hK0 : q.imK.bmod m = 0 := congrArg (fun a : Quaternion ℤ => a.imK) hqzero
  have hre : (m : ℤ) ∣ q.re := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← bD q.re m, hre0]
    simp
  have hI : (m : ℤ) ∣ q.imI := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← bD q.imI m, hI0]
    simp
  have hJ : (m : ℤ) ∣ q.imJ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← bD q.imJ m, hJ0]
    simp
  have hK : (m : ℤ) ∣ q.imK := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← bD q.imK m, hK0]
    simp
  obtain ⟨a, ha⟩ := hre
  obtain ⟨b, hb⟩ := hI
  obtain ⟨c, hc⟩ := hJ
  obtain ⟨d, hd⟩ := hK
  have hsq : (m : ℤ) ^ 2 ∣ Quaternion.normSq q := by
    refine ⟨a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_⟩
    rw [Quaternion.normSq_def', ha, hb, hc, hd]
    ring
  rw [hnorm] at hsq
  have hmint : (m : ℤ) ∣ (p : ℤ) := by
    refine Int.dvd_of_mul_dvd_mul_left (a := (m : ℤ)) (m := (m : ℤ))
      (n := (p : ℤ)) ?_ ?_
    · exact_mod_cast (show m ≠ 0 by omega)
    · simpa [pow_two, mul_assoc] using hsq
  have hmnat : m ∣ p := by exact_mod_cast hmint
  rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd m hmnat with hm1 | hmp'
  · omega
  · omega

private lemma az (q : Quaternion ℤ) (m : ℕ)
    (hr : (m : ℤ) ∣ Quaternion.normSq (bU q m)) :
    (m : ℤ) ∣ (q * star (bU q m)).re ∧
      (m : ℤ) ∣ (q * star (bU q m)).imI ∧
      (m : ℤ) ∣ (q * star (bU q m)).imJ ∧
      (m : ℤ) ∣ (q * star (bU q m)).imK := by
  let r := bU q m
  have hre : (r.re : ZMod m) = q.re := bD q.re m
  have hI : (r.imI : ZMod m) = q.imI := bD q.imI m
  have hJ : (r.imJ : ZMod m) = q.imJ := bD q.imJ m
  have hK : (r.imK : ZMod m) = q.imK := bD q.imK m
  have hrzero : ((Quaternion.normSq r : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    push_cast
    rw [← hre, ← hI, ← hJ, ← hK]
    rw [Quaternion.normSq_def'] at hrzero
    push_cast at hrzero
    linear_combination hrzero
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    push_cast
    rw [← hre, ← hI, ← hJ, ← hK]
    ring
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    push_cast
    rw [← hre, ← hI, ← hJ, ← hK]
    ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    push_cast
    rw [← hre, ← hI, ← hJ, ← hK]
    ring

private lemma bw {p m : ℕ} [Fact (Nat.Prime p)]
    (q : Quaternion ℤ) (w : c8 p)
    (hm3 : 3 ≤ m) (hmp : m < p) (hodd : Odd m)
    (hnorm : Quaternion.normSq q = (m : ℤ) * p)
    (halign : c1 p q w) :
    ∃ m' : ℕ, ∃ q' : Quaternion ℤ,
      0 < m' ∧ m' < m ∧ Quaternion.normSq q' = (m' : ℤ) * p ∧
      c1 p q' w := by
  let r := bU q m
  have hrdiv : (m : ℤ) ∣ Quaternion.normSq r := by
    simpa [r] using b6 q m p hnorm
  have hrne : Quaternion.normSq r ≠ 0 := by
    simpa [r] using ay q hm3 hmp hnorm
  have hrpos : 0 < Quaternion.normSq r := by
    have hrnonneg : 0 ≤ Quaternion.normSq r := Quaternion.normSq_nonneg
    omega
  obtain ⟨k, hk⟩ := hodd.exists_bit1
  have hrlt : Quaternion.normSq r < (m : ℤ) ^ 2 := by
    have h₀ := bB q.re k
    have h₁ := bB q.imI k
    have h₂ := bB q.imJ k
    have h₃ := bB q.imK k
    rw [Quaternion.normSq_def']
    dsimp [r, bU]
    rw [hk]
    push_cast
    nlinarith
  have hcoords := az q m (by simpa [r] using hrdiv)
  obtain ⟨t, ht⟩ := hrdiv
  have htpos : 0 < t := by
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
    nlinarith
  let m' := t.natAbs
  have htcast : (m' : ℤ) = t := by
    exact Int.natAbs_of_nonneg (le_of_lt htpos)
  have hm'pos : 0 < m' := Int.natAbs_pos.mpr (ne_of_gt htpos)
  have htlt : t < (m : ℤ) := by
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
    nlinarith
  have hm'lt : m' < m := by
    have hm'lt' : (m' : ℤ) < (m : ℤ) := by rw [htcast]; exact htlt
    exact_mod_cast hm'lt'
  have hrnorm : Quaternion.normSq r = (m : ℤ) * m' := by
    rw [ht, htcast]
  obtain ⟨hre, hI, hJ, hK⟩ := hcoords
  let q' := c4 (q * star r) m
  have hscale : (m : ℤ) • q' = q * star r := by
    exact bg _ _ hre hI hJ hK
  have hnscale := congrArg Quaternion.normSq hscale
  rw [Quaternion.normSq_smul, map_mul, Quaternion.normSq_star, hnorm, hrnorm] at hnscale
  have hnorm' : Quaternion.normSq q' = (m' : ℤ) * p := by
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
    nlinarith
  have hmcast : ((m : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hnat : ((m : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hnat
    have hple : p ≤ m := Nat.le_of_dvd (by omega) hd
    omega
  refine ⟨m', q', hm'pos, hm'lt, hnorm', ?_⟩
  exact aD hmcast hscale halign

private def cl {p : ℕ} (w : c8 p) : c7 :=
  ((w.1.1.valMinAbs, w.1.2.valMinAbs), w.2.valMinAbs)

private lemma bP {p : ℕ} (w : c8 p) :
    cp p (cl w) = w := by
  apply Prod.ext
  · apply Prod.ext <;> simp [cp, cl, ZMod.coe_valMinAbs]
  · simp [cp, cl, ZMod.coe_valMinAbs]

private lemma bj {p : ℕ} (u : c7)
    (hu : cC (cp p u) = 0) :
    c1 p (cj u) (cp p u) := by
  intro x
  refine ⟨2 * cD (cp p x) (cp p u), ?_⟩
  apply Prod.ext
  · apply Prod.ext
    · change ((cq (cj u) x).1.1 : ZMod p) =
        (2 * cD (cp p x) (cp p u)) * (u.1.1 : ZMod p)
      rw [bo]
      simp only [cj]
      push_cast
      dsimp [cD, cp, cC] at hu ⊢
      linear_combination -(x.1.1 : ZMod p) * hu
    · change ((cq (cj u) x).1.2 : ZMod p) =
        (2 * cD (cp p x) (cp p u)) * (u.1.2 : ZMod p)
      rw [bn]
      simp only [cj]
      push_cast
      dsimp [cD, cp, cC] at hu ⊢
      linear_combination -(x.1.2 : ZMod p) * hu
  · change ((cq (cj u) x).2 : ZMod p) =
      (2 * cD (cp p x) (cp p u)) * (u.2 : ZMod p)
    rw [bS]
    simp only [cj]
    push_cast
    dsimp [cD, cp, cC] at hu ⊢
    linear_combination -(x.2 : ZMod p) * hu

private lemma aH {p : ℕ} [NeZero p] (a : ZMod p) :
    a.valMinAbs ^ 2 ≤ ((p / 2 : ℕ) : ℤ) ^ 2 := by
  have h := ZMod.natAbs_valMinAbs_le a
  have hsq := Nat.pow_le_pow_left h 2
  rw [← Int.natAbs_sq]
  exact_mod_cast hsq

private lemma ac {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : c8 p) (hwne : w ≠ 0) (hwq : cC w = 0) :
    ∃ m : ℕ, ∃ q : Quaternion ℤ,
      0 < m ∧ m < p ∧ Quaternion.normSq q = (m : ℤ) * p ∧
      c1 p q w := by
  let u := cl w
  let q := cj u
  have hred : cp p u = w := bP w
  have huq : cC (cp p u) = 0 := by rw [hred]; exact hwq
  have hune : u ≠ 0 := by
    intro hu
    apply hwne
    rw [← hred, hu]
    simp [cp]
  have hqne : q ≠ 0 := by
    intro hq
    apply hune
    have hI := congrArg (fun a : Quaternion ℤ => a.imI) hq
    have hJ := congrArg (fun a : Quaternion ℤ => a.imJ) hq
    have hK := congrArg (fun a : Quaternion ℤ => a.imK) hq
    exact Prod.ext (Prod.ext hI hJ) hK
  have hnormpos : 0 < Quaternion.normSq q := by
    have hnonneg : 0 ≤ Quaternion.normSq q := Quaternion.normSq_nonneg
    have hne : Quaternion.normSq q ≠ 0 := mt Quaternion.normSq_eq_zero.mp hqne
    omega
  have hpdvd : (p : ℤ) ∣ Quaternion.normSq q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [bq]
    dsimp [cC, cp] at huq ⊢
    push_cast
    exact huq
  have hnormlt : Quaternion.normSq q < (p : ℤ) ^ 2 := by
    have h₁ := aH w.1.1
    have h₂ := aH w.1.2
    have h₃ := aH w.2
    have hhalf : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
    rw [bq, cC]
    dsimp [q, u, cl]
    have hhalf' : (2 : ℤ) * (p / 2 : ℕ) ≤ p := by exact_mod_cast hhalf
    have hp' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    nlinarith
  obtain ⟨t, ht⟩ := hpdvd
  have htpos : 0 < t := by
    have hp : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
    nlinarith
  let m := t.natAbs
  have htcast : (m : ℤ) = t := Int.natAbs_of_nonneg (le_of_lt htpos)
  have hmpos : 0 < m := Int.natAbs_pos.mpr (ne_of_gt htpos)
  have htlt : t < (p : ℤ) := by
    have hp : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
    nlinarith
  have hmlt : m < p := by
    have : (m : ℤ) < (p : ℤ) := by rw [htcast]; exact htlt
    exact_mod_cast this
  refine ⟨m, q, hmpos, hmlt, ?_, ?_⟩
  · rw [ht, htcast]
    ring
  · rw [← hred]
    exact bj u huq

private lemma aV {p m : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : c8 p) (q : Quaternion ℤ)
    (hmpos : 0 < m) (hmp : m < p)
    (hnorm : Quaternion.normSq q = (m : ℤ) * p)
    (halign : c1 p q w) :
    ∃ π : Quaternion ℤ, Quaternion.normSq π = p ∧ c1 p π w := by
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
      by_cases hm1 : m = 1
      · subst m
        refine ⟨q, ?_, halign⟩
        simpa using hnorm
      rcases Nat.even_or_odd m with heven | hodd
      · have hm2 : 2 ∣ m := heven.two_dvd
        obtain ⟨q', hnorm', hmpos', hmlt, halign'⟩ :=
          bm hp3 q w hmpos hm2 hnorm halign
        exact ih (m / 2) hmlt q' hmpos' (lt_trans hmlt hmp) hnorm' halign'
      · have hm3 : 3 ≤ m := by
          obtain ⟨k, hk⟩ := hodd.exists_bit1
          omega
        obtain ⟨m', q', hmpos', hmlt, hnorm', halign'⟩ :=
          bw q w hm3 hmp hodd hnorm halign
        exact ih m' hmlt q' hmpos' (lt_trans hmlt hmp) hnorm' halign'

private lemma am {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : c8 p) (hwne : w ≠ 0) (hwq : cC w = 0) :
    ∃ π : Quaternion ℤ, Quaternion.normSq π = p ∧ c1 p π w := by
  obtain ⟨m, q, hmpos, hmp, hnorm, halign⟩ :=
    ac hp3 w hwne hwq
  exact aV hp3 w q hmpos hmp hnorm halign

private def cB : c7 := ((1, 0), 0)

private def cA : c7 := ((0, 1), 0)

private def cz : c7 := ((0, 0), 1)

private lemma br {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ((2 : ℤ) : ZMod p) ≠ 0 := by
  intro h
  have hnat : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hnat
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private lemma aQ {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (π : Quaternion ℤ) (hnorm : Quaternion.normSq π = p) :
    ∃ e : c7,
      (e = cB ∨ e = cA ∨ e = cz) ∧
      cC e = 1 ∧ cp p (cq π e) ≠ 0 := by
  by_cases h₁ : cp p (cq π cB) ≠ 0
  · exact ⟨cB, Or.inl rfl, by decide, h₁⟩
  by_cases h₂ : cp p (cq π cA) ≠ 0
  · exact ⟨cA, Or.inr (Or.inl rfl), by decide, h₂⟩
  by_cases h₃ : cp p (cq π cz) ≠ 0
  · exact ⟨cz, Or.inr (Or.inr rfl), by decide, h₃⟩
  have h₁' := not_ne_iff.mp h₁
  have h₂' := not_ne_iff.mp h₂
  have h₃' := not_ne_iff.mp h₃
  have hd₁ :
      ((π.re ^ 2 + π.imI ^ 2 - π.imJ ^ 2 - π.imK ^ 2 : ℤ) : ZMod p) = 0 := by
    have h := congrArg (fun v : c8 p => v.1.1) h₁'
    change ((cq π cB).1.1 : ZMod p) = 0 at h
    rw [bo] at h
    simpa [cB] using h
  have hd₂ :
      ((π.re ^ 2 - π.imI ^ 2 + π.imJ ^ 2 - π.imK ^ 2 : ℤ) : ZMod p) = 0 := by
    have h := congrArg (fun v : c8 p => v.1.2) h₂'
    change ((cq π cA).1.2 : ZMod p) = 0 at h
    rw [bn] at h
    simpa [cA] using h
  have hd₃ :
      ((π.re ^ 2 - π.imI ^ 2 - π.imJ ^ 2 + π.imK ^ 2 : ℤ) : ZMod p) = 0 := by
    have h := congrArg (fun v : c8 p => v.2) h₃'
    change ((cq π cz).2 : ZMod p) = 0 at h
    rw [bS] at h
    simpa [cz] using h
  have hn :
      (π.re : ZMod p) ^ 2 + π.imI ^ 2 + π.imJ ^ 2 + π.imK ^ 2 = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) hnorm
    rw [Quaternion.normSq_def'] at h
    push_cast at h
    simpa using h
  push_cast at hd₁ hd₂ hd₃
  have htwo := br hp3
  have hAB : (π.re : ZMod p) ^ 2 + π.imI ^ 2 = 0 := by
    have h : (2 : ZMod p) * ((π.re : ZMod p) ^ 2 + π.imI ^ 2) = 0 := by
      linear_combination hd₁ + hn
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast htwo)
  have hAC : (π.re : ZMod p) ^ 2 + π.imJ ^ 2 = 0 := by
    have h : (2 : ZMod p) * ((π.re : ZMod p) ^ 2 + π.imJ ^ 2) = 0 := by
      linear_combination hd₂ + hn
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast htwo)
  have hAD : (π.re : ZMod p) ^ 2 + π.imK ^ 2 = 0 := by
    have h : (2 : ZMod p) * ((π.re : ZMod p) ^ 2 + π.imK ^ 2) = 0 := by
      linear_combination hd₃ + hn
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast htwo)
  have hA : (π.re : ZMod p) ^ 2 = 0 := by
    have h : (2 : ZMod p) * (π.re : ZMod p) ^ 2 = 0 := by
      linear_combination hAB + hAC + hAD - hn
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast htwo)
  have hB : (π.imI : ZMod p) ^ 2 = 0 := by linear_combination hAB - hA
  have hC : (π.imJ : ZMod p) ^ 2 = 0 := by linear_combination hAC - hA
  have hD : (π.imK : ZMod p) ^ 2 = 0 := by linear_combination hAD - hA
  have ha0 : (π.re : ZMod p) = 0 := (sq_eq_zero_iff).mp hA
  have hb0 : (π.imI : ZMod p) = 0 := (sq_eq_zero_iff).mp hB
  have hc0 : (π.imJ : ZMod p) = 0 := (sq_eq_zero_iff).mp hC
  have hd0 : (π.imK : ZMod p) = 0 := (sq_eq_zero_iff).mp hD
  have ha : (p : ℤ) ∣ π.re := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha0
  have hb : (p : ℤ) ∣ π.imI := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb0
  have hc : (p : ℤ) ∣ π.imJ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc0
  have hd : (p : ℤ) ∣ π.imK := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd0
  obtain ⟨a, ha'⟩ := ha
  obtain ⟨b, hb'⟩ := hb
  obtain ⟨c, hc'⟩ := hc
  obtain ⟨d, hd'⟩ := hd
  have hsq : (p : ℤ) ^ 2 ∣ Quaternion.normSq π := by
    refine ⟨a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_⟩
    rw [Quaternion.normSq_def', ha', hb', hc', hd']
    ring
  rw [hnorm] at hsq
  have hpdiv : (p : ℤ) ∣ (1 : ℤ) := by
    refine Int.dvd_of_mul_dvd_mul_left (a := (p : ℤ)) (m := (p : ℤ))
      (n := 1) ?_ ?_
    · exact_mod_cast (show p ≠ 0 by omega)
    · simpa [pow_two] using hsq
  have hpdiv' : p ∣ 1 := by exact_mod_cast hpdiv
  have : p ≤ 1 := Nat.le_of_dvd (by decide) hpdiv'
  omega

private lemma bE (q : Quaternion ℤ) (c : ℤ) (x : c7) :
    cq q (cf c x) = cf c (cq q x) := by
  apply Prod.ext
  · apply Prod.ext
    · simp only [cf]
      rw [bo, bo]
      ring
    · simp only [cf]
      rw [bn, bn]
      ring
  · simp only [cf]
    rw [bS, bS]
    ring

private lemma bZ (q : Quaternion ℤ) (x y : c7) :
    cq q (ct x y) = ct (cq q x) (cq q y) := by
  apply Prod.ext
  · apply Prod.ext
    · simp only [ct]
      rw [bo, bo, bo]
      ring
    · simp only [ct]
      rw [bn, bn, bn]
      ring
  · simp only [ct]
    rw [bS, bS, bS]
    ring

private lemma bY (p : ℕ) (x y : c7) :
    cp p (cu x y) = cu (cp p x) (cp p y) := by
  apply Prod.ext
  · apply Prod.ext <;> simp [cp, cu]
  · simp [cp, cu]

private lemma bi (c d : ℤ) (x y : c7) :
    cC (ct (cf c x) (cf d y)) =
      c ^ 2 * cC x + 2 * c * d * cD x y + d ^ 2 * cC y := by
  simp only [cC, cD, ct, cf]
  ring

private lemma ar {c : ℤ} (hc : c ≠ 0) {x y : c7}
    (h : cf c x = cf c y) : x = y := by
  have h₁ := congrArg (fun z : c7 => z.1.1) h
  have h₂ := congrArg (fun z : c7 => z.1.2) h
  have h₃ := congrArg (fun z : c7 => z.2) h
  simp only [cf] at h₁ h₂ h₃
  exact Prod.ext (Prod.ext (mul_left_cancel₀ hc h₁) (mul_left_cancel₀ hc h₂))
    (mul_left_cancel₀ hc h₃)

private lemma b4 (q : Quaternion ℤ)
    (hnorm : Quaternion.normSq q ≠ 0) : Function.Injective (cq q) := by
  intro x y h
  have h' := congrArg (cq (star q)) h
  rw [bd, bd] at h'
  exact ar (pow_ne_zero 2 hnorm) h'

private def c9 (c : ℤ) (x : c7) : Prop :=
  c ∣ x.1.1 ∧ c ∣ x.1.2 ∧ c ∣ x.2

private def ca (x : c7) (c : ℤ) : c7 :=
  ((x.1.1 / c, x.1.2 / c), x.2 / c)

private lemma ba {c : ℤ} {x : c7}
    (h : c9 c x) : cf c (ca x c) = x := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  apply Prod.ext
  · apply Prod.ext
    · exact Int.mul_ediv_cancel' h₁
    · exact Int.mul_ediv_cancel' h₂
  · exact Int.mul_ediv_cancel' h₃

private noncomputable def bW (p n : ℕ) (π : Quaternion ℤ) :
    Finset c7 := by
  classical
  exact (cw (p ^ 2 * n)).filter
    (fun y => c9 ((p : ℤ) ^ 2) (cq (star π) y))

private lemma bb {p n : ℕ} {π : Quaternion ℤ} {y : c7} :
    y ∈ bW p n π ↔
      cC y = (p ^ 2 * n : ℕ) ∧
      c9 ((p : ℤ) ^ 2) (cq (star π) y) := by
  classical
  rw [bW, Finset.mem_filter, bT]

private lemma b9 {p n : ℕ} [Fact (Nat.Prime p)]
    (π : Quaternion ℤ) (hnorm : Quaternion.normSq π = p) :
    (bW p n π).card = Nat.threeSquareRepresentationCount n := by
  rw [← bN]
  symm
  refine Finset.card_bij (fun x _ => cq π x) ?_ ?_ ?_
  · intro x hx
    rw [bb]
    have hxq := bT.mp hx
    constructor
    · rw [cc, hnorm, hxq]
      push_cast
      ring
    · rw [bd, hnorm]
      simp [c9, cf]
  · intro x₁ _ x₂ _ h
    apply b4 π (by rw [hnorm]; exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
    exact h
  · intro y hy
    rw [bb] at hy
    let x := ca (cq (star π) y) ((p : ℤ) ^ 2)
    have hscale : cf ((p : ℤ) ^ 2) x = cq (star π) y := by
      exact ba hy.2
    have happly := congrArg (cq π) hscale
    rw [bE, bh, hnorm] at happly
    have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by
      exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
    have hphi : cq π x = y := ar hp2 happly
    have hxq : cC x = (n : ℤ) := by
      have hq := cc π x
      rw [hphi, hnorm, hy.1] at hq
      push_cast at hq
      have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
      nlinarith
    refine ⟨x, bT.mpr hxq, hphi⟩

private abbrev cr (p : ℕ) :=
  {w : c8 p // w ≠ 0 ∧ cC w = 0}

private noncomputable def cy {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) : Quaternion ℤ :=
  Classical.choose (am hp3 w w.property.1 w.property.2)

private lemma c3 {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) : Quaternion.normSq (cy hp3 w) = p :=
  (Classical.choose_spec (am hp3 w w.property.1 w.property.2)).1

private lemma bH {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) : c1 p (cy hp3 w) w :=
  (Classical.choose_spec (am hp3 w w.property.1 w.property.2)).2

private def cs {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (w : cr p) (y : c7) : Prop :=
  c9 ((p : ℤ) ^ 2) (cq (star (cy hp3 w)) y)

private lemma c2 (p : ℕ) (x y : c7) :
    ((cD x y : ℤ) : ZMod p) = cD (cp p x) (cp p y) := by
  simp [cD, cp]

private lemma ak {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) (x : c7) :
    cp p (cq (star (cy hp3 w)) x) = 0 ↔
      cD (cp p x) w = 0 := by
  let π := cy hp3 w
  have hnorm : Quaternion.normSq π = p := c3 hp3 w
  have halign : c1 p π w := bH hp3 w
  constructor
  · intro hpsi
    obtain ⟨e, _, _, he⟩ := aQ hp3 π hnorm
    obtain ⟨μ, hμ⟩ := halign e
    have hμne : μ ≠ 0 := by
      intro h
      apply he
      rw [hμ, h]
      simp
    have hzero : ((cD (cq (star π) x) e : ℤ) : ZMod p) = 0 := by
      rw [c2, hpsi]
      simp [cD]
    rw [bp] at hzero
    rw [c2, hμ] at hzero
    have hmul : μ * cD (cp p x) w = 0 := by
      dsimp [cD] at hzero ⊢
      linear_combination hzero
    exact (mul_eq_zero.mp hmul).resolve_left hμne
  · intro hb
    apply Prod.ext
    · apply Prod.ext
      · obtain ⟨μ, hμ⟩ := halign cB
        change ((cq (star π) x).1.1 : ZMod p) = 0
        calc
          ((cq (star π) x).1.1 : ZMod p) =
              ((cD (cq (star π) x) cB : ℤ) : ZMod p) := by
            simp [cD, cB]
          _ = ((cD x (cq π cB) : ℤ) : ZMod p) := by
            rw [bp]
          _ = cD (cp p x) (cp p (cq π cB)) :=
            c2 p _ _
          _ = 0 := by
            rw [hμ]
            dsimp [cD] at hb ⊢
            linear_combination μ * hb
      · obtain ⟨μ, hμ⟩ := halign cA
        change ((cq (star π) x).1.2 : ZMod p) = 0
        calc
          ((cq (star π) x).1.2 : ZMod p) =
              ((cD (cq (star π) x) cA : ℤ) : ZMod p) := by
            simp [cD, cA]
          _ = ((cD x (cq π cA) : ℤ) : ZMod p) := by
            rw [bp]
          _ = cD (cp p x) (cp p (cq π cA)) :=
            c2 p _ _
          _ = 0 := by
            rw [hμ]
            dsimp [cD] at hb ⊢
            linear_combination μ * hb
    · obtain ⟨μ, hμ⟩ := halign cz
      change ((cq (star π) x).2 : ZMod p) = 0
      calc
        ((cq (star π) x).2 : ZMod p) =
            ((cD (cq (star π) x) cz : ℤ) : ZMod p) := by
          simp [cD, cz]
        _ = ((cD x (cq π cz) : ℤ) : ZMod p) := by
          rw [bp]
        _ = cD (cp p x) (cp p (cq π cz)) :=
          c2 p _ _
        _ = 0 := by
          rw [hμ]
          dsimp [cD] at hb ⊢
          linear_combination μ * hb

private lemma ab (p : ℕ) (x : c7) :
    c9 (p : ℤ) x ↔ cp p x = 0 := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃⟩ := h
    apply Prod.ext
    · apply Prod.ext
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₂
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₃
  · intro h
    have h₁ := congrArg (fun z : c8 p => z.1.1) h
    have h₂ := congrArg (fun z : c8 p => z.1.2) h
    have h₃ := congrArg (fun z : c8 p => z.2) h
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₃⟩

private lemma aO {p : ℕ} (hp : 0 < p) (a : ℤ) :
    (p : ℤ) ^ 2 ∣ (p : ℤ) * a ↔ (p : ℤ) ∣ a := by
  constructor
  · intro h
    apply Int.dvd_of_mul_dvd_mul_left (a := (p : ℤ)) (m := (p : ℤ))
      (n := a) (by exact_mod_cast (show p ≠ 0 by omega))
    simpa [pow_two] using h
  · rintro ⟨k, rfl⟩
    refine ⟨k, by ring⟩

private lemma aZ {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) (x : c7) :
    cs hp3 w (cf p x) ↔ cD (cp p x) w = 0 := by
  rw [cs, bE]
  have hp : 0 < p := by omega
  have hdiv :
      c9 ((p : ℤ) ^ 2)
          (cf p (cq (star (cy hp3 w)) x)) ↔
        c9 (p : ℤ) (cq (star (cy hp3 w)) x) := by
    simp only [c9, cf]
    exact and_congr (aO hp _)
      (and_congr (aO hp _) (aO hp _))
  rw [hdiv, ab,
    ak hp3 w x]

private lemma ah {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) (y : c7)
    (hyne : cp p y ≠ 0) (hinc : cs hp3 w y) :
    ∃ κ : ZMod p, κ ≠ 0 ∧ cp p y = κ • (w : c8 p) := by
  let π := cy hp3 w
  have hnorm : Quaternion.normSq π = p := c3 hp3 w
  have halign : c1 p π w := bH hp3 w
  let x := ca (cq (star π) y) ((p : ℤ) ^ 2)
  have hscale : cf ((p : ℤ) ^ 2) x = cq (star π) y := by
    exact ba hinc
  have happly := congrArg (cq π) hscale
  rw [bE, bh, hnorm] at happly
  have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  have hphi : cq π x = y := ar hp2 happly
  obtain ⟨κ, hκ⟩ := halign x
  refine ⟨κ, ?_, ?_⟩
  · intro hκ0
    apply hyne
    rw [← hphi, hκ, hκ0]
    simp
  · rw [← hphi]
    exact hκ

private lemma al (p k : ℤ) (e v : c7)
    (hv : c9 p v) :
    c9 (p ^ 2)
      (ct (cf k (cf (p ^ 2) e)) (cf p v)) := by
  obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, v₃, hv₃⟩ := hv
  constructor
  · refine ⟨k * e.1.1 + v₁, ?_⟩
    simp only [ct, cf]
    rw [hv₁]
    ring
  constructor
  · refine ⟨k * e.1.2 + v₂, ?_⟩
    simp only [ct, cf]
    rw [hv₂]
    ring
  · refine ⟨k * e.2 + v₃, ?_⟩
    simp only [ct, cf]
    rw [hv₃]
    ring

private lemma ad {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) (y : c7)
    (hyq : cC y = (p ^ 2 * n : ℕ)) {κ : ZMod p} (hκne : κ ≠ 0)
    (hyred : cp p y = κ • (w : c8 p)) : cs hp3 w y := by
  let π := cy hp3 w
  have hnorm : Quaternion.normSq π = p := c3 hp3 w
  have halign : c1 p π w := bH hp3 w
  obtain ⟨e, _, heq, hecol⟩ := aQ hp3 π hnorm
  let a := cq π e
  obtain ⟨μ, hμ⟩ := halign e
  have hμne : μ ≠ 0 := by
    intro h
    apply hecol
    rw [hμ, h]
    simp
  let k : ℤ := (κ * μ⁻¹).valMinAbs
  have hkcast : (k : ZMod p) = κ * μ⁻¹ := ZMod.coe_valMinAbs _
  let d := cu y (cf k a)
  have hdred : cp p d = 0 := by
    dsimp [d]
    rw [bY, bF, hyred]
    change cu (κ • (w : c8 p))
      ((k : ZMod p) • cp p a) = 0
    rw [show cp p a = μ • (w : c8 p) by exact hμ, hkcast]
    apply Prod.ext
    · apply Prod.ext <;> simp [cu, smul_smul, hμne]
    · simp [cu, smul_smul, hμne]
  have hddiv : c9 (p : ℤ) d :=
    (ab p d).mpr hdred
  let z := ca d p
  have hzscale : cf p z = d := ba hddiv
  have hydecomp : y = ct (cf k a) (cf p z) := by
    apply Prod.ext
    · apply Prod.ext
      · have h := congrArg (fun v : c7 => v.1.1) hzscale
        dsimp [d, cf, cu, ct] at h ⊢
        linear_combination -h
      · have h := congrArg (fun v : c7 => v.1.2) hzscale
        dsimp [d, cf, cu, ct] at h ⊢
        linear_combination -h
    · have h := congrArg (fun v : c7 => v.2) hzscale
      dsimp [d, cf, cu, ct] at h ⊢
      linear_combination -h
  have haq : cC a = (p : ℤ) ^ 2 := by
    dsimp [a]
    rw [cc, hnorm, heq]
    ring
  have hq := congrArg cC hydecomp
  rw [bi, hyq, haq] at hq
  push_cast at hq
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hcancel :
      (p : ℤ) * (2 * k * cD a z) =
        (p : ℤ) * ((p : ℤ) * ((n : ℤ) - k ^ 2 - cC z)) := by
    linear_combination -hq
  have hmiddle : 2 * k * cD a z =
      (p : ℤ) * ((n : ℤ) - k ^ 2 - cC z) :=
    mul_left_cancel₀ hpne hcancel
  have hbdvd : (p : ℤ) ∣ 2 * k * cD a z :=
    ⟨(n : ℤ) - k ^ 2 - cC z, hmiddle⟩
  have hprod : (((2 * k * cD a z : ℤ) : ZMod p)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbdvd
  push_cast at hprod
  have hkne : (k : ZMod p) ≠ 0 := by
    rw [hkcast]
    exact mul_ne_zero hκne (inv_ne_zero hμne)
  have h2kne : (2 : ZMod p) * (k : ZMod p) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast br hp3) hkne
  have hbcast : ((cD a z : ℤ) : ZMod p) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left h2kne
  rw [c2, hμ] at hbcast
  have hmub : μ * cD (cp p z) w = 0 := by
    dsimp [cD] at hbcast ⊢
    linear_combination hbcast
  have hbzw : cD (cp p z) w = 0 :=
    (mul_eq_zero.mp hmub).resolve_left hμne
  have hpsiz : c9 (p : ℤ) (cq (star π) z) :=
    (ab p _).mpr
      ((ak hp3 w z).mpr hbzw)
  have hpsia : cq (star π) a = cf ((p : ℤ) ^ 2) e := by
    dsimp [a]
    rw [bd, hnorm]
  have hpsiy := congrArg (cq (star π)) hydecomp
  rw [bZ, bE, bE, hpsia] at hpsiy
  change c9 ((p : ℤ) ^ 2) (cq (star π) y)
  rw [hpsiy]
  exact al p k e (cq (star π) z) hpsiz

private lemma au {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) (y : c7)
    (hyq : cC y = (p ^ 2 * n : ℕ)) (hyne : cp p y ≠ 0) :
    cs hp3 w y ↔
      ∃ κ : ZMod p, κ ≠ 0 ∧ cp p y = κ • (w : c8 p) := by
  constructor
  · exact ah hp3 w y hyne
  · rintro ⟨κ, hκ, hy⟩
    exact ad hp3 w y hyq hκ hy

private abbrev bK (p : ℕ) (Δ : ZMod p) :=
  {z : ZMod p × ZMod p // z.1 ^ 2 = Δ * z.2 ^ 2}

private abbrev ch (p : ℕ) (Δ : ZMod p) :=
  {z : ZMod p // z ^ 2 = Δ}

private noncomputable def b3 {p : ℕ} [Fact (Nat.Prime p)]
    (Δ : ZMod p) :
    bK p Δ ≃ Option ((ZMod p)ˣ × ch p Δ) where
  toFun z := if ht : z.1.2 = 0 then none else
    some (Units.mk0 z.1.2 ht, ⟨z.1.1 / z.1.2, by
      field_simp [ht]
      simpa [mul_comm] using z.2⟩)
  invFun z := match z with
    | none => ⟨(0, 0), by simp⟩
    | some z => ⟨(z.2 * z.1, z.1), by
        rw [mul_pow, z.2.property]⟩
  left_inv z := by
    dsimp
    split_ifs with ht
    · apply Subtype.ext
      apply Prod.ext
      · have hz : z.1.1 = 0 := by
          apply sq_eq_zero_iff.mp
          simpa [ht] using z.2
        exact hz.symm
      · exact ht.symm
    · apply Subtype.ext
      apply Prod.ext
      · simp [ht]
      · rfl
  right_inv z := by
    cases z with
    | none => simp
    | some z =>
        have ht : (z.1 : ZMod p) ≠ 0 := Units.ne_zero z.1
        simp [ht]

private lemma aR {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (Δ : ZMod p) :
    (Fintype.card (bK p Δ) : ℤ) =
      1 + ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) Δ) := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hsqrt : (Fintype.card (ch p Δ) : ℤ) =
      quadraticChar (ZMod p) Δ + 1 := by
    let s := {x : ZMod p | x ^ 2 = Δ}.toFinset
    let e : ch p Δ ≃ ↥s := Equiv.subtypeEquiv (Equiv.refl _) (by
      intro x
      simp [s])
    have hc := Fintype.card_congr e
    rw [Fintype.card_coe] at hc
    rw [hc]
    simpa [s] using quadraticChar_card_sqrts hchar Δ
  have hu : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  have hcard := Fintype.card_congr (b3 Δ)
  rw [Fintype.card_option, Fintype.card_prod, hu] at hcard
  have hcard' : (Fintype.card (bK p Δ) : ℤ) =
      ((p - 1 : ℕ) : ℤ) * Fintype.card (ch p Δ) + 1 := by
    exact_mod_cast hcard
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hsub, hsqrt] at hcard'
  linear_combination hcard'

private abbrev bA (p : ℕ) (a b d : ZMod p) :=
  {z : ZMod p × ZMod p // a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2 = 0}

private noncomputable def aB {p : ℕ} [Fact (Nat.Prime p)]
    (a b : ZMod p) (ha : a ≠ 0) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun z := (a * z.1 + b * z.2, z.2)
  invFun z := ((z.1 - b * z.2) / a, z.2)
  left_inv z := by
    apply Prod.ext
    · dsimp
      field_simp [ha]
      ring
    · rfl
  right_inv z := by
    apply Prod.ext
    · dsimp
      field_simp [ha]
      ring
    · rfl

private noncomputable def aM {p : ℕ} [Fact (Nat.Prime p)]
    (a b d : ZMod p) (ha : a ≠ 0) :
    bA p a b d ≃ bK p (b ^ 2 - a * d) :=
  Equiv.subtypeEquiv (aB a b ha) (fun z => by
    change a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2 = 0 ↔
      (a * z.1 + b * z.2) ^ 2 = (b ^ 2 - a * d) * z.2 ^ 2
    constructor
    · intro h
      linear_combination a * h
    · intro h
      have h' : a * (a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left ha)

private lemma a3 {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (a b d : ZMod p) (ha : a ≠ 0) :
    (Fintype.card (bA p a b d) : ℤ) =
      1 + ((p : ℤ) - 1) *
        (1 + quadraticChar (ZMod p) (b ^ 2 - a * d)) := by
  rw [Fintype.card_congr (aM a b d ha)]
  exact aR hp3 _

private def aL {p : ℕ} (a b d : ZMod p) :
    bA p a b d ≃ bA p d b a :=
  Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun z => by
    change a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2 = 0 ↔
      d * z.2 ^ 2 + 2 * b * z.2 * z.1 + a * z.1 ^ 2 = 0
    constructor <;> intro h <;> linear_combination h)

private abbrev bV (p : ℕ) :=
  {z : ZMod p × ZMod p // z.1 * z.2 = 0}

private noncomputable def b1 {p : ℕ} [Fact (Nat.Prime p)] :
    bV p ≃ (ZMod p ⊕ (ZMod p)ˣ) where
  toFun z := if ht : z.1.2 = 0 then Sum.inl z.1.1 else Sum.inr (Units.mk0 z.1.2 ht)
  invFun z := match z with
    | Sum.inl s => ⟨(s, 0), by simp⟩
    | Sum.inr t => ⟨(0, t), by simp⟩
  left_inv z := by
    dsimp
    split_ifs with ht
    · apply Subtype.ext
      exact Prod.ext rfl ht.symm
    · apply Subtype.ext
      apply Prod.ext
      · have hs : z.1.1 = 0 :=
          (mul_eq_zero.mp z.2).resolve_right ht
        exact hs.symm
      · rfl
  right_inv z := by
    cases z with
    | inl s => simp
    | inr t =>
        have ht : (t : ZMod p) ≠ 0 := Units.ne_zero t
        simp [ht]

private lemma b0 {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    (Fintype.card (bV p) : ℤ) = 2 * (p : ℤ) - 1 := by
  have hcard := Fintype.card_congr (b1 (p := p))
  rw [Fintype.card_sum, ZMod.card, Fintype.card_units, ZMod.card] at hcard
  have hcard' : (Fintype.card (bV p) : ℤ) =
      (p : ℤ) + ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hcard
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hsub] at hcard'
  linear_combination hcard'

private lemma bx {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (a b d : ZMod p) (hcoeff : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    (Fintype.card (bA p a b d) : ℤ) =
      1 + ((p : ℤ) - 1) *
        (1 + quadraticChar (ZMod p) (b ^ 2 - a * d)) := by
  by_cases ha : a = 0
  · subst a
    by_cases hd : d = 0
    · subst d
      have hb : b ≠ 0 := by tauto
      have h2b : (2 : ZMod p) * b ≠ 0 :=
        mul_ne_zero (by exact_mod_cast br hp3) hb
      let e : bA p 0 b 0 ≃ bV p :=
        Equiv.subtypeEquiv (Equiv.refl _) (fun z => by
          change 0 * z.1 ^ 2 + 2 * b * z.1 * z.2 + 0 * z.2 ^ 2 = 0 ↔
            z.1 * z.2 = 0
          constructor
          · intro h
            have h' : ((2 : ZMod p) * b) * (z.1 * z.2) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp h').resolve_left h2b
          · intro h
            linear_combination ((2 : ZMod p) * b) * h)
      rw [Fintype.card_congr e, b0 hp3]
      simp only [zero_mul, sub_zero]
      rw [quadraticChar_sq_one' hb]
      ring
    · have hswap := a3 hp3 d b 0 hd
      rw [Fintype.card_congr (aL 0 b d)]
      simpa [mul_comm] using hswap
  · exact a3 hp3 a b d ha

private abbrev ci (p : ℕ) (x : c8 p) :=
  {w : c8 p // cD w x = 0}

private abbrev bR (p : ℕ) (x : c8 p) :=
  {w : c8 p // cC w = 0 ∧ cD w x = 0}

private noncomputable def bC {p : ℕ} [Fact (Nat.Prime p)]
    (x : c8 p) (hx : x.2 ≠ 0) :
    ZMod p × ZMod p ≃ ci p x where
  toFun z := ⟨((z.1, z.2), -(x.1.1 * z.1 + x.1.2 * z.2) / x.2), by
    dsimp [cD]
    field_simp [hx]
    ring⟩
  invFun w := (w.1.1.1, w.1.1.2)
  left_inv z := rfl
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply (div_eq_iff hx).mpr
      have hw := w.2
      dsimp [cD] at hw
      linear_combination -hw

private def aU {p : ℕ} (x : c8 p) :
    {w : ci p x // cC (w : c8 p) = 0} ≃
      bR p x where
  toFun w := ⟨w.1, w.2, w.1.2⟩
  invFun w := ⟨⟨w.1, w.2.2⟩, w.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def aN {p : ℕ} [Fact (Nat.Prime p)]
    (x : c8 p) (hx : x.2 ≠ 0) :
    bA p (x.1.1 ^ 2 + x.2 ^ 2) (x.1.1 * x.1.2)
        (x.1.2 ^ 2 + x.2 ^ 2) ≃ bR p x := by
  let e : bA p (x.1.1 ^ 2 + x.2 ^ 2) (x.1.1 * x.1.2)
      (x.1.2 ^ 2 + x.2 ^ 2) ≃
      {w : ci p x // cC (w : c8 p) = 0} :=
    Equiv.subtypeEquiv (bC x hx) (fun z => by
      let w : c8 p :=
        ((z.1, z.2), -(x.1.1 * z.1 + x.1.2 * z.2) / x.2)
      have hid : x.2 ^ 2 * cC w =
          (x.1.1 ^ 2 + x.2 ^ 2) * z.1 ^ 2 +
            2 * (x.1.1 * x.1.2) * z.1 * z.2 +
            (x.1.2 ^ 2 + x.2 ^ 2) * z.2 ^ 2 := by
        dsimp [w, cC]
        field_simp [hx]
        ring
      change (x.1.1 ^ 2 + x.2 ^ 2) * z.1 ^ 2 +
          2 * (x.1.1 * x.1.2) * z.1 * z.2 +
          (x.1.2 ^ 2 + x.2 ^ 2) * z.2 ^ 2 = 0 ↔ cC w = 0
      constructor
      · intro h
        have h' : x.2 ^ 2 * cC w = 0 := by rw [hid, h]
        exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hx)
      · intro h
        rw [← hid, h, mul_zero])
  exact e.trans (aU x)

private lemma a2 {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (x : c8 p) (hx : x.2 ≠ 0) :
    (Fintype.card (bR p x) : ℤ) =
      (p : ℤ) + ((p : ℤ) - 1) * quadraticChar (ZMod p) (-cC x) := by
  let a := x.1.1 ^ 2 + x.2 ^ 2
  let b := x.1.1 * x.1.2
  let d := x.1.2 ^ 2 + x.2 ^ 2
  have hcoeff : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
    by_cases h₁ : x.1.1 = 0
    · left
      simp [a, h₁, hx]
    · by_cases h₂ : x.1.2 = 0
      · right; right
        simp [d, h₂, hx]
      · right; left
        exact mul_ne_zero h₁ h₂
  have hcard := bx hp3 a b d hcoeff
  rw [Fintype.card_congr (aN x hx)] at hcard
  have hdisc : b ^ 2 - a * d = x.2 ^ 2 * (-cC x) := by
    dsimp [a, b, d, cC]
    ring
  have hchar : quadraticChar (ZMod p) (b ^ 2 - a * d) =
      quadraticChar (ZMod p) (-cC x) := by
    rw [hdisc, map_mul, quadraticChar_sq_one' hx, one_mul]
  rw [hchar] at hcard
  linear_combination hcard

private def cv {R : Type*} : ((R × R) × R) ≃ ((R × R) × R) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma cb {R : Type*} [CommSemiring R] (x : (R × R) × R) :
    cC (cv x) = cC x := by
  change x.1.2 ^ 2 + x.2 ^ 2 + x.1.1 ^ 2 =
    x.1.1 ^ 2 + x.1.2 ^ 2 + x.2 ^ 2
  ring

private lemma ce {R : Type*} [CommSemiring R] (x y : (R × R) × R) :
    cD (cv x) (cv y) = cD x y := by
  change x.1.2 * y.1.2 + x.2 * y.2 + x.1.1 * y.1.1 =
    x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2 * y.2
  ring

private def bf {p : ℕ} (x : c8 p) :
    bR p x ≃ bR p (cv x) :=
  Equiv.subtypeEquiv cv (fun w => by
    constructor
    · rintro ⟨hq, hb⟩
      exact ⟨by rw [cb, hq], by rw [ce, hb]⟩
    · rintro ⟨hq, hb⟩
      exact ⟨by rw [cb] at hq; exact hq,
        by rw [ce] at hb; exact hb⟩)

private lemma b5 {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (x : c8 p) (hx : x ≠ 0) :
    (Fintype.card (bR p x) : ℤ) =
      (p : ℤ) + ((p : ℤ) - 1) * quadraticChar (ZMod p) (-cC x) := by
  by_cases h₃ : x.2 = 0
  · by_cases h₁ : x.1.1 = 0
    · have h₂ : x.1.2 ≠ 0 := by
        intro h₂
        apply hx
        apply Prod.ext
        · exact Prod.ext h₁ h₂
        · exact h₃
      let x' := cv (cv x)
      have hx' : x'.2 ≠ 0 := by simpa [x', cv] using h₂
      have hcard := a2 hp3 x' hx'
      have hc₁ := Fintype.card_congr (bf x)
      have hc₂ := Fintype.card_congr (bf (cv x))
      have hq : cC x' = cC x := by
        dsimp [x']
        rw [cb, cb]
      rw [hq] at hcard
      have hc : Fintype.card (bR p x) =
          Fintype.card (bR p x') := hc₁.trans hc₂
      have hc' : (Fintype.card (bR p x) : ℤ) =
          Fintype.card (bR p x') := by exact_mod_cast hc
      rw [hc']
      exact hcard
    · let x' := cv x
      have hx' : x'.2 ≠ 0 := by simpa [x', cv] using h₁
      have hcard := a2 hp3 x' hx'
      have hc := Fintype.card_congr (bf x)
      have hq : cC x' = cC x := by
        dsimp [x']
        rw [cb]
      rw [hq] at hcard
      have hc' : (Fintype.card (bR p x) : ℤ) =
          Fintype.card (bR p x') := by exact_mod_cast hc
      rw [hc']
      exact hcard
  · exact a2 hp3 x h₃

private abbrev cg (p : ℕ) (c : ZMod p) :=
  {z : ZMod p × ZMod p // z.1 ^ 2 + z.2 ^ 2 = c}

private noncomputable def aF {p : ℕ} [Fact (Nat.Prime p)]
    (α β c : ZMod p) (hc : c ≠ 0) (hab : α ^ 2 + β ^ 2 = c) :
    ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun z := (α * z.1 - β * z.2, β * z.1 + α * z.2)
  invFun z := ((α * z.1 + β * z.2) / c, (-β * z.1 + α * z.2) / c)
  left_inv z := by
    apply Prod.ext
    · dsimp
      field_simp [hc]
      linear_combination z.1 * hab
    · dsimp
      field_simp [hc]
      linear_combination z.2 * hab
  right_inv z := by
    apply Prod.ext
    · dsimp
      field_simp [hc]
      linear_combination z.1 * hab
    · dsimp
      field_simp [hc]
      linear_combination z.2 * hab

private noncomputable def b2 {p : ℕ} [Fact (Nat.Prime p)]
    (c : ZMod p) (hc : c ≠ 0) : cg p 1 ≃ cg p c := by
  let h := ZMod.sq_add_sq p c
  let α := Classical.choose h
  let β := Classical.choose (Classical.choose_spec h)
  have hab : α ^ 2 + β ^ 2 = c := Classical.choose_spec (Classical.choose_spec h)
  exact Equiv.subtypeEquiv (aF α β c hc hab) (fun z => by
    change z.1 ^ 2 + z.2 ^ 2 = 1 ↔
      (α * z.1 - β * z.2) ^ 2 + (β * z.1 + α * z.2) ^ 2 = c
    constructor
    · intro hz
      calc
        (α * z.1 - β * z.2) ^ 2 + (β * z.1 + α * z.2) ^ 2 =
            (α ^ 2 + β ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by ring
        _ = c * (z.1 ^ 2 + z.2 ^ 2) := by rw [hab]
        _ = c := by rw [hz, mul_one]
    · intro hz
      have hmul : c * (z.1 ^ 2 + z.2 ^ 2) = c * 1 := by
        calc
          c * (z.1 ^ 2 + z.2 ^ 2) =
              (α * z.1 - β * z.2) ^ 2 + (β * z.1 + α * z.2) ^ 2 := by
            rw [← hab]
            ring
          _ = c := hz
          _ = c * 1 := by ring
      exact mul_left_cancel₀ hc hmul)

private lemma av {p : ℕ} [Fact (Nat.Prime p)]
    (c : ZMod p) (hc : c ≠ 0) :
    Fintype.card (cg p c) = Fintype.card (cg p 1) := by
  symm
  exact Fintype.card_congr (b2 c hc)

private noncomputable def aK {p : ℕ} [Fact (Nat.Prime p)] :
    (Σ c : ZMod p, cg p c) ≃ ZMod p × ZMod p where
  toFun z := z.2
  invFun z := ⟨z.1 ^ 2 + z.2 ^ 2, ⟨z, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨c, ⟨z, hz⟩⟩
    subst c
    rfl
  right_inv _ := rfl

private abbrev ck (p : ℕ) :=
  {w : c8 p // cC w = 0}

private noncomputable def aW {p : ℕ} [Fact (Nat.Prime p)] :
    ck p ≃ (Σ t : ZMod p, cg p (-t ^ 2)) where
  toFun w := ⟨w.1.2, ⟨w.1.1, by
    have hw := w.2
    dsimp [cC] at hw
    linear_combination hw⟩⟩
  invFun z := ⟨(z.2.1, z.1), by
    dsimp [cC]
    linear_combination z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma aP {p : ℕ} [Fact (Nat.Prime p)]
    (g : ZMod p → ZMod p) (hg : ∀ t, g t = 0 ↔ t = 0) :
    (∑ t : ZMod p, Fintype.card (cg p (g t))) =
      Fintype.card (cg p 0) +
        (p - 1) * Fintype.card (cg p 1) := by
  classical
  let f := fun t : ZMod p => Fintype.card (cg p (g t))
  have hzero : g 0 = 0 := (hg 0).mpr rfl
  have herase :
      (∑ t ∈ (Finset.univ.erase (0 : ZMod p)), f t) =
        (p - 1) * Fintype.card (cg p 1) := by
    calc
      (∑ t ∈ (Finset.univ.erase (0 : ZMod p)), f t) =
          ∑ _t ∈ (Finset.univ.erase (0 : ZMod p)),
            Fintype.card (cg p 1) := by
        apply Finset.sum_congr rfl
        intro t ht
        apply av
        intro hgt
        have ht0 := (hg t).mp hgt
        exact (Finset.mem_erase.mp ht).1 ht0
      _ = (Finset.univ.erase (0 : ZMod p)).card *
          Fintype.card (cg p 1) := by simp
      _ = (p - 1) * Fintype.card (cg p 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hsplit := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : ZMod p))
  rw [herase] at hsplit
  dsimp [f] at hsplit ⊢
  rw [hzero] at hsplit
  omega

private lemma bI {p : ℕ} [Fact (Nat.Prime p)] :
    Fintype.card (ck p) = p ^ 2 := by
  have hcone := Fintype.card_congr (aW (p := p))
  rw [Fintype.card_sigma,
    aP (fun t : ZMod p => -t ^ 2) (by
      intro t
      constructor
      · intro h
        have : t ^ 2 = 0 := by simpa using congrArg Neg.neg h
        exact sq_eq_zero_iff.mp this
      · rintro rfl
        simp)] at hcone
  have hpairs := Fintype.card_congr (aK (p := p))
  rw [Fintype.card_sigma,
    aP (fun t : ZMod p => t) (fun t => Iff.rfl),
    Fintype.card_prod, ZMod.card] at hpairs
  rw [pow_two]
  omega

private noncomputable def bk {p : ℕ} [Fact (Nat.Prime p)] :
    cr p ≃ {w : ck p // (w.1 : c8 p) ≠ 0} where
  toFun w := ⟨⟨w, w.2.2⟩, w.2.1⟩
  invFun w := ⟨w.1, w.2, w.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma bO {p : ℕ} [Fact (Nat.Prime p)] :
    Fintype.card (cr p) = p ^ 2 - 1 := by
  rw [Fintype.card_congr (bk (p := p)),
    Fintype.card_subtype_compl, bI]
  have hzero :
      Fintype.card {w : ck p // (w.1 : c8 p) = 0} = 1 := by
    let z : ck p := ⟨(0 : c8 p), by simp [cC]⟩
    calc
      Fintype.card {w : ck p // (w.1 : c8 p) = 0} =
          Fintype.card {w : ck p // w = z} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun w => by
          simp [z, Subtype.ext_iff])
      _ = 1 := Fintype.card_subtype_eq z
  rw [hzero]

private lemma cd (p : ℕ) (x : c7) :
    cC (cp p x) = ((cC x : ℤ) : ZMod p) := by
  simp [cC, cp]

private lemma c6 {R : Type*} [CommSemiring R] (c : R) (x : (R × R) × R) :
    cC (c • x) = c ^ 2 * cC x := by
  simp [cC]
  ring

private lemma ai {p : ℕ} [Fact (Nat.Prime p)]
    (v : c8 p) (hv : v ≠ 0) :
    Function.Injective (fun c : ZMod p => c • v) := by
  intro a b hab
  rcases v with ⟨⟨x, y⟩, z⟩
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := by
        intro hz
        apply hv
        simp [hx, hy, hz]
      have h := congrArg (fun w : c8 p => w.2) hab
      exact mul_right_cancel₀ hz (by simpa using h)
    · have h := congrArg (fun w : c8 p => w.1.2) hab
      exact mul_right_cancel₀ hy (by simpa using h)
  · have h := congrArg (fun w : c8 p => w.1.1) hab
    exact mul_right_cancel₀ hx (by simpa using h)

private def aC {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (y : c7) (hyq : cC y = (p ^ 2 * n : ℕ))
    (hyne : cp p y ≠ 0) :
    (ZMod p)ˣ → {w : cr p // cs hp3 w y} := by
  let v := cp p y
  have hvne : v ≠ 0 := hyne
  have hvq : cC v = 0 := by
    dsimp [v]
    rw [cd, hyq]
    push_cast
    simp
  intro u
  let w : cr p :=
    ⟨(u : ZMod p) • v, smul_ne_zero (Units.ne_zero u) hvne, by
      rw [c6, hvq, mul_zero]⟩
  refine ⟨w, (au hp3 w y hyq hyne).2 ?_⟩
  refine ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p), Units.ne_zero u⁻¹, ?_⟩
  change v = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) • ((u : ZMod p) • v)
  rw [smul_smul, Units.inv_mul, one_smul]

private noncomputable instance bz {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (y : c7) :
    DecidablePred (fun w : cr p => cs hp3 w y) :=
  Classical.decPred _

private lemma a7 {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (y : c7) (hyq : cC y = (p ^ 2 * n : ℕ))
    (hyne : cp p y ≠ 0) :
    Function.Injective (aC hp3 y hyq hyne) := by
  intro u v huv
  apply Units.ext
  apply ai (cp p y) hyne
  have h := congrArg
    (fun w : {w : cr p // cs hp3 w y} => (w.1.1 : c8 p)) huv
  exact h

private lemma a5 {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (y : c7) (hyq : cC y = (p ^ 2 * n : ℕ))
    (hyne : cp p y ≠ 0) :
    Function.Surjective (aC hp3 y hyq hyne) := by
  intro w
  obtain ⟨κ, hκ, hyred⟩ := (au hp3 w.1 y hyq hyne).mp w.2
  let u : (ZMod p)ˣ := Units.mk0 κ hκ
  refine ⟨u⁻¹, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) • cp p y = (w.1.1 : c8 p)
  change cp p y = (u : ZMod p) • (w.1.1 : c8 p) at hyred
  rw [hyred, smul_smul, Units.inv_mul, one_smul]

private lemma ap {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (y : c7) (hyq : cC y = (p ^ 2 * n : ℕ))
    (hyne : cp p y ≠ 0) :
    Fintype.card {w : cr p // cs hp3 w y} = p - 1 := by
  let e := Equiv.ofBijective (aC hp3 y hyq hyne)
    ⟨a7 hp3 y hyq hyne,
      a5 hp3 y hyq hyne⟩
  calc
    Fintype.card {w : cr p // cs hp3 w y} =
        Fintype.card (ZMod p)ˣ := (Fintype.card_congr e).symm
    _ = p - 1 := by rw [Fintype.card_units, ZMod.card]

private lemma c5 {R : Type*} [CommSemiring R] (x y : (R × R) × R) :
    cD x y = cD y x := by
  simp [cD]
  ring

private def ao {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (x : c7) :
    {w : cr p // cs hp3 w (cf p x)} ≃
      {w : bR p (cp p x) // (w.1 : c8 p) ≠ 0} where
  toFun w := ⟨⟨w.1.1, w.1.2.2, by
    rw [c5]
    exact (aZ hp3 w.1 x).mp w.2⟩, w.1.2.1⟩
  invFun w := ⟨⟨w.1.1, w.2, w.1.2.1⟩, by
    apply (aZ hp3 _ x).mpr
    rw [c5]
    exact w.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma af {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (x : c7) (hx : cp p x ≠ 0) :
    (Fintype.card {w : cr p // cs hp3 w (cf p x)} : ℤ) =
      ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) (-cC (cp p x))) := by
  let z : bR p (cp p x) :=
    ⟨(0 : c8 p), by simp [cC, cD]⟩
  have hzero :
      Fintype.card
          {w : bR p (cp p x) // (w.1 : c8 p) = 0} = 1 := by
    calc
      Fintype.card
          {w : bR p (cp p x) // (w.1 : c8 p) = 0} =
          Fintype.card {w : bR p (cp p x) // w = z} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun w => by
          simp [z, Subtype.ext_iff])
      _ = 1 := Fintype.card_subtype_eq z
  have hcard :
      Fintype.card {w : cr p // cs hp3 w (cf p x)} =
        Fintype.card (bR p (cp p x)) - 1 := by
    rw [Fintype.card_congr (ao hp3 x),
      Fintype.card_subtype_compl, hzero]
  have hpos : 0 < Fintype.card (bR p (cp p x)) :=
    Fintype.card_pos_iff.mpr ⟨z⟩
  have hcard' :
      Fintype.card {w : cr p // cs hp3 w (cf p x)} + 1 =
        Fintype.card (bR p (cp p x)) := by
    omega
  have hcardz :
      (Fintype.card {w : cr p // cs hp3 w (cf p x)} : ℤ) + 1 =
        Fintype.card (bR p (cp p x)) := by
    exact_mod_cast hcard'
  have horth := b5 hp3 (cp p x) hx
  calc
    (Fintype.card {w : cr p // cs hp3 w (cf p x)} : ℤ) =
        (Fintype.card (bR p (cp p x)) : ℤ) - 1 := by
      omega
    _ = (p : ℤ) + ((p : ℤ) - 1) *
          quadraticChar (ZMod p) (-cC (cp p x)) - 1 := by rw [horth]
    _ = ((p : ℤ) - 1) *
          (1 + quadraticChar (ZMod p) (-cC (cp p x))) := by ring

private lemma ag {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (x : c7) (hx : cp p x = 0) :
    Fintype.card {w : cr p // cs hp3 w (cf p x)} = p ^ 2 - 1 := by
  let e : {w : cr p // cs hp3 w (cf p x)} ≃ cr p :=
    { toFun := fun w => w.1
      invFun := fun w => ⟨w, (aZ hp3 w x).mpr (by
        rw [hx]
        simp [cD])⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, bO]

private abbrev c0 (n : ℕ) :=
  {x : c7 // x ∈ cw n}

private lemma bc (n : ℕ) :
    Fintype.card (c0 n) = Nat.threeSquareRepresentationCount n := by
  rw [Fintype.card_coe, bN]

private lemma bX (c : ℤ) (x : c7) :
    cC (cf c x) = c ^ 2 * cC x := by
  simp [cC, cf]
  ring

private noncomputable def aY {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ) :
    c0 n ≃
      {y : c0 (p ^ 2 * n) // cp p (y : c7) = 0} where
  toFun x := ⟨⟨cf p x, bT.mpr (by
    rw [bX, bT.mp x.2]
    push_cast
    ring)⟩, by
      rw [bF]
      change ((p : ℤ) : ZMod p) • cp p x = 0
      simp⟩
  invFun y := ⟨ca y p, bT.mpr (by
    have hdiv : c9 (p : ℤ) y :=
      (ab p y).mpr y.2
    have hscale : cf p (ca y p) = y := ba hdiv
    have hq := congrArg cC hscale
    rw [bX, bT.mp y.1.2] at hq
    push_cast at hq
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
    nlinarith)⟩
  left_inv x := by
    apply Subtype.ext
    have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
    apply ar hpne
    exact ba
      ⟨⟨(x : c7).1.1, rfl⟩, ⟨(x : c7).1.2, rfl⟩,
        (x : c7).2, rfl⟩
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact ba ((ab p y).mpr y.2)

private lemma ae {p n : ℕ} (x : c0 n)
    (hx : cp p (x : c7) = 0) : p ^ 2 ∣ n := by
  have hdiv := (ab p x).mpr hx
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := hdiv
  apply Int.natCast_dvd_natCast.mp
  change (p : ℤ) ^ 2 ∣ (n : ℤ)
  rw [← bT.mp x.2]
  refine ⟨a ^ 2 + b ^ 2 + c ^ 2, ?_⟩
  simp only [cC]
  rw [ha, hb, hc]
  ring

private lemma aa {p n : ℕ} [Fact (Nat.Prime p)]
    (hdiv : p ^ 2 ∣ n) :
    Fintype.card {x : c0 n // cp p (x : c7) = 0} =
      Nat.threeSquareRepresentationCount (n / p ^ 2) := by
  have hmul : p ^ 2 * (n / p ^ 2) = n := Nat.mul_div_cancel' hdiv
  have hcard := Fintype.card_congr (aY (p := p) (n / p ^ 2))
  rw [hmul, bc] at hcard
  exact hcard.symm

private lemma a4 {p n : ℕ} [Fact (Nat.Prime p)]
    (hdiv : ¬p ^ 2 ∣ n) :
    Fintype.card {x : c0 n // cp p (x : c7) = 0} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun x => hdiv (ae x.1 x.2)⟩

private lemma aE {p n : ℕ} [Fact (Nat.Prime p)] :
    Fintype.card {x : c0 n // cp p (x : c7) = 0} =
      if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0 := by
  split_ifs with h
  · exact aa h
  · exact a4 h

private noncomputable instance aX {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) :
    DecidablePred (fun y : c0 (p ^ 2 * n) => cs hp3 w y) :=
  Classical.decPred _

private def aG {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) :
    {y : c0 (p ^ 2 * n) // cs hp3 w y} ≃
      (bW p n (cy hp3 w) : Type) where
  toFun y := ⟨y.1, bb.mpr
    ⟨bT.mp y.1.2, y.2⟩⟩
  invFun y := ⟨⟨y, bT.mpr (bb.mp y.2).1⟩,
    (bb.mp y.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma bv {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : cr p) :
    Fintype.card {y : c0 (p ^ 2 * n) // cs hp3 w y} =
      Nat.threeSquareRepresentationCount n := by
  rw [Fintype.card_congr (aG hp3 w), Fintype.card_coe,
    b9 _ (c3 hp3 w)]

private def b8 {p n : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    (Σ w : cr p,
      {y : c0 (p ^ 2 * n) // cs hp3 w y}) ≃
    (Σ y : c0 (p ^ 2 * n),
      {w : cr p // cs hp3 w y}) where
  toFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  invFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma b7 {p n : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ∑ y : c0 (p ^ 2 * n),
        Fintype.card {w : cr p // cs hp3 w y} =
      (p ^ 2 - 1) * Nat.threeSquareRepresentationCount n := by
  have hswap := Fintype.card_congr (b8 (n := n) hp3)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hswap
  calc
    ∑ y : c0 (p ^ 2 * n),
        Fintype.card {w : cr p // cs hp3 w y} =
        ∑ w : cr p,
          Fintype.card {y : c0 (p ^ 2 * n) // cs hp3 w y} := hswap.symm
    _ = ∑ _w : cr p, Nat.threeSquareRepresentationCount n := by
      apply Finset.sum_congr rfl
      intro w _
      exact bv hp3 w
    _ = Fintype.card (cr p) * Nat.threeSquareRepresentationCount n := by simp
    _ = (p ^ 2 - 1) * Nat.threeSquareRepresentationCount n := by rw [bO]

private lemma aw {p n : ℕ} [Fact (Nat.Prime p)]
    (x : c0 n) :
    quadraticChar (ZMod p) (-cC (cp p x)) = legendreSym p (-(n : ℤ)) := by
  rw [cd, bT.mp x.2]
  simp [legendreSym]

private lemma aj {p n : ℕ} [Fact (Nat.Prime p)] :
    (Finset.univ.filter
      (fun x : c0 n => cp p (x : c7) = 0)).card =
      if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0 := by
  rw [← Fintype.card_subtype]
  exact aE

private lemma a8 {p n : ℕ} [Fact (Nat.Prime p)] :
    (Finset.univ.filter
        (fun x : c0 n => cp p (x : c7) ≠ 0)).card +
      (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0) =
      Nat.threeSquareRepresentationCount n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : c0 n => cp p (x : c7) = 0)
  rw [aj, Finset.card_univ, bc] at h
  simpa only [ne_eq, add_comm] using h

private lemma a6 {p n : ℕ} [Fact (Nat.Prime p)] :
    (Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
      cp p (y : c7) = 0)).card =
      Nat.threeSquareRepresentationCount n := by
  rw [← Fintype.card_subtype]
  calc
    Fintype.card
        {y : c0 (p ^ 2 * n) // cp p (y : c7) = 0} =
        Fintype.card (c0 n) :=
      (Fintype.card_congr (aY (p := p) n)).symm
    _ = Nat.threeSquareRepresentationCount n := bc n

private lemma a0 {p n : ℕ}
    [Fact (Nat.Prime p)] :
    (Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
        cp p (y : c7) ≠ 0)).card +
      Nat.threeSquareRepresentationCount n =
      Nat.threeSquareRepresentationCount (p ^ 2 * n) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun y : c0 (p ^ 2 * n) => cp p (y : c7) = 0)
  rw [a6, Finset.card_univ, bc] at h
  simpa only [ne_eq, add_comm] using h

private lemma ax {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) :
    (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
        cp p (y : c7) ≠ 0),
      (Fintype.card {w : cr p // cs hp3 w y} : ℤ)) =
      ((Nat.threeSquareRepresentationCount (p ^ 2 * n) : ℤ) -
        Nat.threeSquareRepresentationCount n) * ((p : ℤ) - 1) := by
  let s := Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
    cp p (y : c7) ≠ 0)
  have hcount := a0 (p := p) (n := n)
  have hcountz : (s.card : ℤ) + Nat.threeSquareRepresentationCount n =
      Nat.threeSquareRepresentationCount (p ^ 2 * n) := by
    exact_mod_cast hcount
  have hp1 : 1 ≤ p := by omega
  calc
    (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
        cp p (y : c7) ≠ 0),
      (Fintype.card {w : cr p // cs hp3 w y} : ℤ)) =
        ∑ _y ∈ s, ((p - 1 : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hyne : cp p (y : c7) ≠ 0 := (Finset.mem_filter.mp hy).2
      exact_mod_cast ap hp3 y (bT.mp y.2) hyne
    _ = (s.card : ℤ) * ((p - 1 : ℕ) : ℤ) := by simp
    _ = (s.card : ℤ) * ((p : ℤ) - 1) := by rw [Nat.cast_sub hp1]; norm_num
    _ = ((Nat.threeSquareRepresentationCount (p ^ 2 * n) : ℤ) -
        Nat.threeSquareRepresentationCount n) * ((p : ℤ) - 1) := by
      rw [show (s.card : ℤ) =
          (Nat.threeSquareRepresentationCount (p ^ 2 * n) : ℤ) -
            Nat.threeSquareRepresentationCount n by omega]

private lemma aJ {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) :
    (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
        cp p (y : c7) = 0),
      (Fintype.card {w : cr p // cs hp3 w y} : ℤ)) =
      ∑ x : c0 n,
        (Fintype.card
          {w : cr p // cs hp3 w (cf p (x : c7))} : ℤ) := by
  let e := aY (p := p) n
  calc
    (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
        cp p (y : c7) = 0),
      (Fintype.card {w : cr p // cs hp3 w y} : ℤ)) =
        ∑ y : {y : c0 (p ^ 2 * n) //
            cp p (y : c7) = 0},
          (Fintype.card {w : cr p // cs hp3 w y} : ℤ) := by
      apply Finset.sum_subtype
      intro y
      simp
    _ = ∑ x : c0 n,
        (Fintype.card
          {w : cr p // cs hp3 w (cf p (x : c7))} : ℤ) := by
      symm
      apply Fintype.sum_equiv e
      intro x
      rfl

private lemma aS {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) :
    (∑ x : c0 n,
      (Fintype.card
        {w : cr p // cs hp3 w (cf p (x : c7))} : ℤ)) =
      ((Nat.threeSquareRepresentationCount n : ℤ) -
          (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0)) *
          ((p : ℤ) - 1) * (1 + legendreSym p (-(n : ℤ))) +
        (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0) *
          ((p : ℤ) ^ 2 - 1) := by
  let f := fun x : c0 n =>
    (Fintype.card
      {w : cr p // cs hp3 w (cf p (x : c7))} : ℤ)
  let r' := if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0
  let s₀ := Finset.univ.filter
    (fun x : c0 n => cp p (x : c7) = 0)
  let s₁ := Finset.univ.filter
    (fun x : c0 n => cp p (x : c7) ≠ 0)
  have hzeroCard : s₀.card = r' := aj
  have hnonzeroCard := a8 (p := p) (n := n)
  have hnonzeroCardz : (s₁.card : ℤ) + (r' : ℤ) =
      Nat.threeSquareRepresentationCount n := by
    exact_mod_cast hnonzeroCard
  have hp2 : 1 ≤ p ^ 2 :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Fact.out : Nat.Prime p).ne_zero)
  have hzero : (∑ x ∈ s₀, f x) = (r' : ℤ) * ((p : ℤ) ^ 2 - 1) := by
    calc
      (∑ x ∈ s₀, f x) = ∑ _x ∈ s₀, ((p ^ 2 - 1 : ℕ) : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx0 : cp p (x : c7) = 0 := (Finset.mem_filter.mp hx).2
        dsimp [f]
        exact_mod_cast ag hp3 x hx0
      _ = (s₀.card : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) := by simp
      _ = (r' : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) := by rw [hzeroCard]
      _ = (r' : ℤ) * ((p : ℤ) ^ 2 - 1) := by
        rw [Nat.cast_sub hp2]
        push_cast
        rfl
  have hnonzero : (∑ x ∈ s₁, f x) =
      ((Nat.threeSquareRepresentationCount n : ℤ) - (r' : ℤ)) *
        ((p : ℤ) - 1) * (1 + legendreSym p (-(n : ℤ))) := by
    calc
      (∑ x ∈ s₁, f x) =
          ∑ _x ∈ s₁,
            (((p : ℤ) - 1) * (1 + legendreSym p (-(n : ℤ)))) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxne : cp p (x : c7) ≠ 0 := (Finset.mem_filter.mp hx).2
        dsimp [f]
        rw [af hp3 x hxne, aw]
      _ = (s₁.card : ℤ) *
          (((p : ℤ) - 1) * (1 + legendreSym p (-(n : ℤ)))) := by simp
      _ = ((Nat.threeSquareRepresentationCount n : ℤ) - (r' : ℤ)) *
          ((p : ℤ) - 1) * (1 + legendreSym p (-(n : ℤ))) := by
        rw [show (s₁.card : ℤ) =
            (Nat.threeSquareRepresentationCount n : ℤ) - (r' : ℤ) by omega]
        ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : c0 n => cp p (x : c7) = 0) f
  have hsplit' : (∑ x ∈ s₀, f x) + (∑ x ∈ s₁, f x) = ∑ x, f x := by
    simpa only [s₀, s₁, ne_eq] using hsplit
  change (∑ x, f x) = _
  rw [← hsplit', hzero, hnonzero]
  dsimp [r']
  ring

private lemma bl {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) :
    ((p : ℤ) ^ 2 - 1) * Nat.threeSquareRepresentationCount n =
      ((p : ℤ) - 1) *
          ((Nat.threeSquareRepresentationCount (p ^ 2 * n) : ℤ) -
            Nat.threeSquareRepresentationCount n) +
        ((p : ℤ) - 1) * (1 + legendreSym p (-(n : ℤ))) *
          ((Nat.threeSquareRepresentationCount n : ℤ) -
            (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0)) +
        ((p : ℤ) ^ 2 - 1) *
          (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0) := by
  let f := fun y : c0 (p ^ 2 * n) =>
    (Fintype.card {w : cr p // cs hp3 w y} : ℤ)
  have hp2 : 1 ≤ p ^ 2 :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Fact.out : Nat.Prime p).ne_zero)
  have htotalNat := b7 (n := n) hp3
  have htotalCast : (∑ y : c0 (p ^ 2 * n), f y) =
      ((((p ^ 2 - 1) * Nat.threeSquareRepresentationCount n : ℕ) : ℤ)) := by
    dsimp [f]
    exact_mod_cast htotalNat
  have htotal : (∑ y : c0 (p ^ 2 * n), f y) =
      ((p : ℤ) ^ 2 - 1) * Nat.threeSquareRepresentationCount n := by
    rw [htotalCast, Nat.cast_mul, Nat.cast_sub hp2]
    push_cast
    rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun y : c0 (p ^ 2 * n) => cp p (y : c7) = 0) f
  have hsplit' :
      (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
          cp p (y : c7) = 0), f y) +
        (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
          cp p (y : c7) ≠ 0), f y) = ∑ y, f y := by
    simpa only [ne_eq] using hsplit
  calc
    ((p : ℤ) ^ 2 - 1) * Nat.threeSquareRepresentationCount n = ∑ y, f y :=
      htotal.symm
    _ =
        (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
          cp p (y : c7) = 0), f y) +
        (∑ y ∈ Finset.univ.filter (fun y : c0 (p ^ 2 * n) =>
          cp p (y : c7) ≠ 0), f y) := hsplit'.symm
    _ =
        (((Nat.threeSquareRepresentationCount n : ℤ) -
            (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0)) *
            ((p : ℤ) - 1) * (1 + legendreSym p (-(n : ℤ))) +
          (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0) *
            ((p : ℤ) ^ 2 - 1)) +
        (((Nat.threeSquareRepresentationCount (p ^ 2 * n) : ℤ) -
            Nat.threeSquareRepresentationCount n) * ((p : ℤ) - 1)) := by
      rw [aJ hp3, aS hp3,
        ax hp3]
    _ = _ := by ring

private lemma a1 {p n : ℕ}
    [Fact (Nat.Prime p)] :
    legendreSym p (-(n : ℤ)) *
      (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0) = 0 := by
  split_ifs with hdiv
  · have hpdiv : p ∣ n := dvd_trans (⟨p, by simp [pow_two]⟩ : p ∣ p ^ 2) hdiv
    have hnzero : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpdiv
    have hleg : legendreSym p (-(n : ℤ)) = 0 := by
      apply (legendreSym.eq_zero_iff p (-(n : ℤ))).mpr
      push_cast
      rw [hnzero, neg_zero]
    rw [hleg, zero_mul]
  · simp

lemma r3leg_alpha_one {p n : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    (Nat.threeSquareRepresentationCount (p ^ 2 * n) : ℤ) =
      ((p : ℤ) + 1 - legendreSym p (-(n : ℤ))) *
          Nat.threeSquareRepresentationCount n -
        (p : ℤ) *
          (if p ^ 2 ∣ n then Nat.threeSquareRepresentationCount (n / p ^ 2) else 0) := by
  have hcount := bl (n := n) hp3
  have hleg := a1 (p := p) (n := n)
  have hpne : (p : ℤ) - 1 ≠ 0 := by
    have : (1 : ℤ) < p := by exact_mod_cast (show 1 < p by omega)
    omega
  apply mul_left_cancel₀ hpne
  nlinarith


end MetaMathlibExt

namespace PrimeCuboids

open Finset

/-- If four positive radii coordinates lie on the same circle, equality of the
cross products identifies the two points on the same ray. -/
theorem equal_of_equal_slope {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hs : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (he : a * d = b * c) :
    a = c ∧ b = d := by
  have h : a ^ 2 * (c ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + b ^ 2) := by
    linear_combination (a * d + b * c) * he
  rw [← hs] at h
  have ha' := (sq_eq_sq₀ ha.le hc.le).mp
    (mul_right_cancel₀ (show a ^ 2 + b ^ 2 ≠ 0 by positivity) h)
  subst c
  exact ⟨rfl, (sq_eq_sq₀ hb.le hd.le).mp (by linarith)⟩

def orders (a b c : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  {((a, b), c), ((a, c), b), ((b, a), c), ((b, c), a), ((c, a), b), ((c, b), a)}

theorem sorted_order (a b c : ℕ) :
    ∃ x y z, x ≤ y ∧ y ≤ z ∧ ((a, b), c) ∈ orders x y z := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨a, b, c, hab, hbc, by simp [orders]⟩
    · rcases le_total a c with hac | hca
      · exact ⟨a, c, b, hac, hcb, by simp [orders]⟩
      · exact ⟨c, a, b, hca, hab, by simp [orders]⟩
  · rcases le_total a c with hac | hca
    · exact ⟨b, a, c, hba, hac, by simp [orders]⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨b, c, a, hbc, hca, by simp [orders]⟩
      · exact ⟨c, b, a, hcb, hba, by simp [orders]⟩

theorem order_squares {t : (ℕ × ℕ) × ℕ} {x y z : ℕ} (h : t ∈ orders x y z) :
    t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp only [orders, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega

def signs (n : ℕ) : Finset ℤ := {(n : ℤ), -(n : ℤ)}

def signBox (t : (ℕ × ℕ) × ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  (signs t.1.1 ×ˢ signs t.1.2) ×ˢ signs t.2

def orbit (a b c : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  (orders a b c).biUnion signBox

theorem mem_signs (u : ℤ) : u ∈ signs u.natAbs := by
  simp only [signs, mem_insert, mem_singleton, Int.natCast_natAbs]
  rcases le_total 0 u with h | h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_nonpos h, neg_neg])

theorem mem_orbit {u v w : ℤ} {x y z : ℕ}
    (h : ((u.natAbs, v.natAbs), w.natAbs) ∈ orders x y z) : ((u, v), w) ∈ orbit x y z := by
  apply mem_biUnion.mpr
  refine ⟨_, h, ?_⟩
  exact mem_product.mpr ⟨mem_product.mpr ⟨mem_signs u, mem_signs v⟩, mem_signs w⟩

theorem card_cover_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (k : ℕ) (h : ∀ t ∈ s, (f t).card ≤ k) :
    (s.biUnion f).card ≤ s.card * k := by
  calc
    _ ≤ ∑ t ∈ s, (f t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ s, k := sum_le_sum h
    _ = _ := by simp

theorem orbit_card (a b c : ℕ) :
    (orbit a b c).card ≤ (orders a b c).card * ((signs a).card * (signs b).card * (signs c).card) := by
  apply card_cover_le
  intro t ht
  simp only [orders, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [signBox, mul_comm, mul_left_comm, mul_assoc]

theorem orbit_card_le_48 (a b c : ℕ) : (orbit a b c).card ≤ 48 := by
  exact (orbit_card a b c).trans (Nat.mul_le_mul (card_le_six (a := ((a, b), c)))
    (Nat.mul_le_mul (Nat.mul_le_mul card_le_two card_le_two) card_le_two))

open OMA.S_oeis_a097267

/-- A dependent triple of indices for the three sums in the catalogue definition. -/
def cuboids (p : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (Icc 1 (p - 1)).sigma fun z => (Icc 1 z).sigma fun y =>
    (Icc 1 y).filter fun x =>
      x ^ 2 + y ^ 2 + z ^ 2 = p ^ 2 ∧ Nat.gcd (Nat.gcd (Nat.gcd x y) z) p = 1

theorem cuboids_card (p : ℕ) : (cuboids p).card = primitiveQuadrupleCount p := by
  simp [cuboids, card_sigma, primitiveQuadrupleCount]

def solidCover (p : ℕ) := (cuboids p).biUnion fun t => orbit t.2.2 t.2.1 t.1

noncomputable def signedTriples (p : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  let m : ℤ := (p ^ 2 : ℕ)
  (((Icc (-m) m) ×ˢ (Icc (-m) m)) ×ˢ (Icc (-m) m)).filter
    (fun t => t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2 = m)

end PrimeCuboids

namespace CuboidModularRoots

private theorem cyclic_square_fiber (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (a : G) : Fintype.card {x : G // x ^ 2 = a} ≤ 2 := by
  classical
  by_cases h : ∃ b : G, b ^ 2 = a
  · obtain ⟨b, hb⟩ := h
    let f (x : {x : G // x ^ 2 = a}) : {x : G // x ^ 2 = 1} :=
      ⟨x.val / b, by simp [div_pow, x.property, hb]⟩
    have hinj : Function.Injective f := by
      intro x y he
      have hd := congrArg Subtype.val he
      change x.val / b = y.val / b at hd
      exact Subtype.ext (div_left_inj.mp hd)
    refine (Fintype.card_le_of_injective f hinj).trans ?_
    simpa only [Fintype.card_subtype] using
      (IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by decide))
  · let _ : IsEmpty {x : G // x ^ 2 = a} := ⟨fun x => h ⟨x.val, x.property⟩⟩
    simp

private def rootUnit {R : Type*} [CommRing R] (x : {u : R // u ^ 2 = -1}) : Rˣ :=
  ⟨x.val, -x.val, by rw [mul_neg, ← sq, x.property, neg_neg],
    by rw [neg_mul, ← sq, x.property, neg_neg]⟩

theorem prime_power_roots {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ)
    [NeZero (p ^ k)] : Fintype.card {x : ZMod (p ^ k) // x ^ 2 = -1} ≤ 2 := by
  classical
  let _ := ZMod.isCyclic_units_of_prime_pow p hp hodd k
  let f (x : {x : ZMod (p ^ k) // x ^ 2 = -1}) :
      {u : (ZMod (p ^ k))ˣ // u ^ 2 = -1} :=
    ⟨rootUnit x, by apply Units.ext; exact x.property⟩
  have hinj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun a : {u : (ZMod (p ^ k))ˣ // u ^ 2 = -1} =>
      ((a.val : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) he)
  exact (Fintype.card_le_of_injective f hinj).trans (cyclic_square_fiber _ _)

/-- There are at most two roots per distinct prime factor of an odd modulus. -/
theorem odd_modulus_roots (n : ℕ) [NeZero n] (hn : Odd n) :
    Fintype.card {x : ZMod n // x ^ 2 = -1} ≤ 2 ^ n.primeFactors.card := by
  classical
  let e := ZMod.equivPi (n := n) (NeZero.ne n)
  let component (p : n.primeFactors) := (p.val ^ n.factorization p.val)
  let _ (p : n.primeFactors) : NeZero (component p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let f (x : {x : ZMod n // x ^ 2 = -1}) (p : n.primeFactors) :
      {z : ZMod (component p) // z ^ 2 = -1} :=
    ⟨e x.val p, by
      have h := congrArg (fun z : ZMod n => e z p) x.property
      simpa [map_pow] using h⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    funext p
    exact congrArg Subtype.val (congrFun h p)
  refine (Fintype.card_le_of_injective f hinj).trans ?_
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _p : n.primeFactors, 2 := by
      apply Finset.prod_le_prod'
      intro p _
      have hp := Nat.prime_of_mem_primeFactors p.property
      have h2 : p.val ≠ 2 := by
        intro h
        have hdiv := Nat.dvd_of_mem_primeFactors p.property
        rw [h] at hdiv
        exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hdiv)
      exact prime_power_roots hp h2 _
    _ = _ := by simp

/-- The exponent in the bound uses the distinct prime factors of the diagonal. -/
theorem odd_square_roots (d : ℕ) [NeZero d] (hd : Odd d) :
    Fintype.card {x : ZMod (d ^ 2) // x ^ 2 = -1} ≤ 2 ^ d.primeFactors.card := by
  simpa only [Nat.primeFactors_pow d (by decide : 2 ≠ 0)] using
    odd_modulus_roots (d ^ 2) hd.pow

end CuboidModularRoots

namespace CompositeCuboids

open Finset PrimeCuboids

abbrev Triple := (ℤ × ℤ) × ℤ

def normSq (t : Triple) : ℤ := t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2

def content (d : ℕ) (t : Triple) : ℕ :=
  ((t.1.1.natAbs.gcd t.1.2.natAbs).gcd t.2.natAbs).gcd d

noncomputable def primitive (d : ℕ) : Finset Triple :=
  (signedTriples d).filter fun t => content d t = 1

private theorem coord_in_box {x y z m : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = m) :
    x ∈ Icc (-m) m := by
  apply mem_Icc.mpr
  constructor <;> nlinarith [Int.le_self_sq x, Int.le_self_sq (-x), sq_nonneg y, sq_nonneg z]

theorem mem_signed {d : ℕ} {t : Triple} :
    t ∈ signedTriples d ↔ normSq t = (d : ℤ) ^ 2 := by
  rcases t with ⟨⟨x, y⟩, z⟩
  simp only [signedTriples, mem_filter, mem_product, Nat.cast_pow, normSq]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨⟨coord_in_box h, coord_in_box (y := x) (z := z) (by linarith)⟩,
      coord_in_box (y := x) (z := y) (by linarith)⟩, h⟩

def dilate (k : ℕ) (t : Triple) : Triple :=
  (((k : ℤ) * t.1.1, (k : ℤ) * t.1.2), (k : ℤ) * t.2)

theorem norm_dilate (k : ℕ) (t : Triple) :
    normSq (dilate k t) = (k : ℤ) ^ 2 * normSq t := by
  dsimp [normSq, dilate]
  ring

theorem content_dilate (k e : ℕ) (t : Triple) :
    content (k * e) (dilate k t) = k * content e t := by
  simp [content, dilate, Int.natAbs_mul, Nat.gcd_mul_left]

private theorem dilate_inj {k : ℕ} (hk : k ≠ 0) : Function.Injective (dilate k) := by
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨x, y⟩, z⟩ he
  simpa [dilate, hk] using he

theorem content_divides (d : ℕ) (t : Triple) :
    content d t ∣ t.1.1.natAbs ∧ content d t ∣ t.1.2.natAbs ∧ content d t ∣ t.2.natAbs := by
  have h := Nat.gcd_dvd_left ((t.1.1.natAbs.gcd t.1.2.natAbs).gcd t.2.natAbs) d
  have hab := h.trans (Nat.gcd_dvd_left _ _)
  exact ⟨hab.trans (Nat.gcd_dvd_left _ _), hab.trans (Nat.gcd_dvd_right _ _),
    h.trans (Nat.gcd_dvd_right _ _)⟩

private theorem int_dvd_of_abs {k : ℕ} {x : ℤ} (h : k ∣ x.natAbs) : (k : ℤ) ∣ x :=
  Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)

theorem gcd_fiber {k e : ℕ} (hk : k ≠ 0) :
    ((signedTriples (k * e)).filter (fun t => content (k * e) t = k)).card =
      (primitive e).card := by
  have hki : (k : ℤ) ≠ 0 := by exact_mod_cast hk
  have hset : (signedTriples (k * e)).filter (fun t => content (k * e) t = k) =
      (primitive e).image (dilate k) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hs, hg⟩ := mem_filter.mp ht
      have hdiv := content_divides (k * e) t
      rw [hg] at hdiv
      obtain ⟨a, ha⟩ := int_dvd_of_abs hdiv.1
      obtain ⟨b, hb⟩ := int_dvd_of_abs hdiv.2.1
      obtain ⟨c, hc⟩ := int_dvd_of_abs hdiv.2.2
      let u : Triple := ((a, b), c)
      have heq : dilate k u = t := Prod.ext (Prod.ext ha.symm hb.symm) hc.symm
      have hq := mem_signed.mp hs
      rw [← heq, norm_dilate, Nat.cast_mul, mul_pow] at hq
      have huq := mul_left_cancel₀ (pow_ne_zero 2 hki) hq
      rw [← heq, content_dilate] at hg
      have hug : content e u = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk)
        (by simpa only [Nat.mul_one] using hg)
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_signed.mpr huq, hug⟩, heq⟩
    · intro ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      obtain ⟨hs, hg⟩ := mem_filter.mp hu
      apply mem_filter.mpr
      constructor
      · apply mem_signed.mpr
        rw [norm_dilate, mem_signed.mp hs, Nat.cast_mul, mul_pow]
      · rw [content_dilate, hg, Nat.mul_one]
  rw [hset, card_image_of_injective _ (dilate_inj hk)]

/-- Partition all signed triples by the common divisor of the three coordinates and the diagonal. -/
theorem divisor_partition {d : ℕ} (hd : d ≠ 0) :
    Nat.threeSquareRepresentationCount (d ^ 2) = ∑ e ∈ d.divisors, (primitive e).card := by
  change (signedTriples d).card = _
  calc
    _ = ∑ k ∈ d.divisors, ((signedTriples d).filter (fun t => content d t = k)).card := by
      apply card_eq_sum_card_fiberwise
      intro t _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hd⟩
    _ = ∑ k ∈ d.divisors, (primitive (d / k)).card := by
      apply sum_congr rfl
      intro k hk
      have hkd := (Nat.mem_divisors.mp hk).1
      have hk0 := Nat.pos_of_dvd_of_pos hkd (Nat.pos_of_ne_zero hd)
      have h := gcd_fiber (e := d / k) (Nat.ne_of_gt hk0)
      rwa [Nat.mul_div_cancel' hkd] at h
    _ = _ := Nat.sum_div_divisors d (fun e => (primitive e).card)

end CompositeCuboids

namespace CompositeCuboids

open Finset

def localFactor (p : ℕ) : ℕ := if p % 4 = 1 then p - 1 else p + 1

def twist (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, localFactor p

def divisorWeight (n : ℕ) : ℕ := ∑ e ∈ n.divisors, twist e

private def weightFunction : ArithmeticFunction ℕ := ⟨twist, by simp [twist]⟩

private theorem twist_multiplicative : weightFunction.IsMultiplicative := by
  constructor
  · change twist 1 = 1
    simp [twist]
  · intro m n h
    change twist (m * n) = twist m * twist n
    simp only [twist, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
    rw [← Nat.div_mul_div_comm (Nat.prod_primeFactors_dvd m) (Nat.prod_primeFactors_dvd n)]
    ring

theorem divisorWeight_mul {m n : ℕ} (hmn : m.Coprime n) :
    divisorWeight (m * n) = divisorWeight m * divisorWeight n := by
  have hw (k : ℕ) : divisorWeight k = (ArithmeticFunction.zeta * weightFunction) k := by
    rw [ArithmeticFunction.zeta_mul_apply]
    rfl
  rw [hw, hw, hw]
  exact (ArithmeticFunction.isMultiplicative_zeta.mul twist_multiplicative).map_mul_of_coprime hmn

theorem twist_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    twist (p ^ (k + 1)) = p ^ k * localFactor p := by
  unfold twist
  rw [Nat.primeFactors_pow_succ, hp.primeFactors]
  simp [pow_succ, hp.ne_zero]

theorem weight_prime_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorWeight (p ^ (k + 1)) = divisorWeight (p ^ k) + p ^ k * localFactor p := by
  rw [← twist_prime_power hp]
  simp [divisorWeight, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]

noncomputable def total (d : ℕ) : ℤ := Nat.threeSquareRepresentationCount (d ^ 2)

private theorem localFactor_int {p : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) :
    (localFactor p : ℤ) = (p : ℤ) - legendreSym p (-1) := by
  have hp := (Fact.out : p.Prime)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [legendreSym.at_neg_one (by omega : p ≠ 2), ZMod.χ₄_nat_eq_if_mod_four]
  unfold localFactor
  have ho := Nat.odd_iff.mp hodd
  split_ifs <;> push_cast [Nat.one_le_of_lt (show 1 < p by omega)] <;> omega

private theorem first_prime_step {p m : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) (hn : ¬ p ∣ m) :
    total (p * m) = (1 + (localFactor p : ℤ)) * total m := by
  have hp := (Fact.out : p.Prime)
  have hnd : ¬ p ^ 2 ∣ m ^ 2 := by
    intro h
    exact hn (hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h))
  have hnz : ((m : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff m p).not.mpr hn
  have hleg : legendreSym p (-((m : ℤ) ^ 2)) = legendreSym p (-1) := by
    rw [neg_eq_neg_one_mul, legendreSym.mul, legendreSym.sq_one' p hnz, mul_one]
  have h := MetaMathlibExt.r3leg_alpha_one (p := p) (n := m ^ 2) h3
  rw [if_neg hnd] at h
  simp only [Nat.cast_pow, hleg, Nat.cast_zero, mul_zero, sub_zero] at h
  unfold total
  rw [mul_pow, localFactor_int h3]
  linear_combination h

private theorem repeated_prime_step {p : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) (m : ℕ) :
    total (p * (p * m)) = ((p : ℤ) + 1) * total (p * m) - (p : ℤ) * total m := by
  have hp := (Fact.out : p.Prime)
  have hd : p ^ 2 ∣ (p * m) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
  have hq : (p * m) ^ 2 / p ^ 2 = m ^ 2 := by simp [mul_pow, hp.ne_zero]
  have hl : legendreSym p (-(((p * m) ^ 2 : ℕ) : ℤ)) = 0 := by
    apply (legendreSym.eq_zero_iff p _).mpr
    push_cast
    simp
  have h := MetaMathlibExt.r3leg_alpha_one (p := p) (n := (p * m) ^ 2) h3
  rw [if_pos hd, hq, hl, sub_zero] at h
  unfold total
  rwa [mul_pow p (p * m)]

theorem prime_difference {p m : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) (hn : ¬ p ∣ m) (k : ℕ) :
    total (p ^ (k + 1) * m) - total (p ^ k * m) =
      (p : ℤ) ^ k * (localFactor p : ℤ) * total m := by
  induction k with
  | zero =>
    simp only [zero_add, pow_zero, pow_one, one_mul]
    linear_combination first_prime_step h3 hn
  | succ k ih =>
    have h := repeated_prime_step h3 (p ^ k * m)
    have he : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
    have he' : p ^ (k + 1 + 1) * m = p * (p * (p ^ k * m)) := by ring
    rw [← he', ← he] at h
    rw [pow_succ (p : ℤ)]
    linear_combination h + (p : ℤ) * ih

theorem total_prime_power_mul {p m : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) (hn : ¬ p ∣ m) (a : ℕ) :
    total (p ^ a * m) = (divisorWeight (p ^ a) : ℤ) * total m := by
  induction a with
  | zero => simp [divisorWeight, twist]
  | succ a ih =>
    have h := prime_difference h3 hn a
    rw [ih] at h
    rw [weight_prime_succ (Fact.out : p.Prime)]
    push_cast
    linear_combination h

theorem total_formula (d : ℕ) : Odd d → total d = 6 * (divisorWeight d : ℤ) := by
  induction d using Nat.recOnPrimePow with
  | zero => simp
  | one =>
    intro _
    have hb : Nat.threeSquareRepresentationCount 1 = 6 := by decide
    simp [total, divisorWeight, twist, hb]
  | prime_pow_mul m p k hp hn hk ih =>
    intro ho
    have hm : Odd m := (Nat.odd_mul.mp ho).2
    have h3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne := ho.ne_two_of_dvd_nat (dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') m)
      omega
    let _ : Fact p.Prime := ⟨hp⟩
    rw [total_prime_power_mul h3 hn, divisorWeight_mul ((hp.coprime_iff_not_dvd.mpr hn).pow_left k), ih hm]
    push_cast
    ring

end CompositeCuboids

namespace CompositeCuboids

open Finset PrimeCuboids

def orderedPlane (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (d - 1)) ×ˢ (Icc 1 (d - 1))).filter fun q =>
    q.1 ^ 2 + q.2 ^ 2 = d ^ 2 ∧ q.2.Coprime d

private def denominator {d : ℕ} (q : ↥(orderedPlane d)) : (ZMod (d ^ 2))ˣ :=
  ZMod.unitOfCoprime q.val.2 ((mem_filter.mp q.property).2.2.pow_right 2)

private theorem denominator_val {d : ℕ} (q : ↥(orderedPlane d)) :
    (denominator q : ZMod (d ^ 2)) = q.val.2 := ZMod.coe_unitOfCoprime _ _

private def slope {d : ℕ} (q : ↥(orderedPlane d)) : ZMod (d ^ 2) :=
  (q.val.1 : ZMod (d ^ 2)) * ↑((denominator q)⁻¹)

private theorem slope_mul {d : ℕ} (q : ↥(orderedPlane d)) :
    slope q * (q.val.2 : ZMod (d ^ 2)) = q.val.1 := by
  rw [slope, ← denominator_val q, mul_assoc]
  simp

private theorem slope_sq {d : ℕ} (q : ↥(orderedPlane d)) : (slope q) ^ 2 = -1 := by
  have he := congrArg (fun k : ℕ => (k : ZMod (d ^ 2))) (mem_filter.mp q.property).2.1
  change ((q.val.1 ^ 2 + q.val.2 ^ 2 : ℕ) : ZMod (d ^ 2)) = ((d ^ 2 : ℕ) : ZMod (d ^ 2)) at he
  rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at he
  have ha : (q.val.1 : ZMod (d ^ 2)) ^ 2 = -(q.val.2 : ZMod (d ^ 2)) ^ 2 := by
    linear_combination he
  rw [slope, mul_pow, ha, ← denominator_val q, neg_mul, ← mul_pow]
  simp

private theorem slope_injective {d : ℕ} (hd : 0 < d) : Function.Injective (@slope d) := by
  rintro q r he
  let A := q.val.1
  let B := q.val.2
  let C := r.val.1
  let D := r.val.2
  have hq := mem_filter.mp q.property
  have hr := mem_filter.mp r.property
  have hab := mem_product.mp hq.1
  have hcd := mem_product.mp hr.1
  have ha : 0 < A ∧ A < d := by have h := mem_Icc.mp hab.1; dsimp [A]; omega
  have hb : 0 < B ∧ B < d := by have h := mem_Icc.mp hab.2; dsimp [B]; omega
  have hc : 0 < C ∧ C < d := by have h := mem_Icc.mp hcd.1; dsimp [C]; omega
  have hD : 0 < D ∧ D < d := by have h := mem_Icc.mp hcd.2; dsimp [D]; omega
  have cross : (A : ZMod (d ^ 2)) * D = (C : ZMod (d ^ 2)) * B := by
    change (q.val.1 : ZMod (d ^ 2)) * r.val.2 = (r.val.1 : ZMod (d ^ 2)) * q.val.2
    rw [← slope_mul q, ← slope_mul r, he]
    ring
  have residues := (ZMod.natCast_eq_natCast_iff' (A * D) (C * B) (d ^ 2)).mp
    (by simpa only [Nat.cast_mul] using cross)
  have small₁ : A * D < d ^ 2 := by
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_right ha.2 hD.1).trans (Nat.mul_lt_mul_of_pos_left hD.2 hd)
  have small₂ : C * B < d ^ 2 := by
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_right hc.2 hb.1).trans (Nat.mul_lt_mul_of_pos_left hb.2 hd)
  rw [Nat.mod_eq_of_lt small₁, Nat.mod_eq_of_lt small₂] at residues
  have heights : A ^ 2 + B ^ 2 = C ^ 2 + D ^ 2 := hq.2.1.trans hr.2.1.symm
  have same := equal_of_equal_slope (a := (A : ℤ)) (b := (B : ℤ)) (c := (C : ℤ))
    (d := (D : ℤ)) (by exact_mod_cast ha.1) (by exact_mod_cast hb.1)
    (by exact_mod_cast hc.1) (by exact_mod_cast hD.1) (by exact_mod_cast heights)
    (by rw [mul_comm (B : ℤ) C]; exact_mod_cast residues)
  apply Subtype.ext
  exact Prod.ext (by exact_mod_cast same.1) (by exact_mod_cast same.2)

/-- Bound the number of ordered positive primitive planar representations by modular slopes. -/
theorem orderedPlane_card {d : ℕ} (hd : Odd d) :
    (orderedPlane d).card ≤ 2 ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := by intro h; subst d; simp at hd
  let _ : NeZero d := ⟨hd0⟩
  let f (q : ↥(orderedPlane d)) : {u : ZMod (d ^ 2) // u ^ 2 = -1} := ⟨slope q, slope_sq q⟩
  have h : Function.Injective f := fun _ _ eq => slope_injective (Nat.pos_of_ne_zero hd0) (congrArg Subtype.val eq)
  exact (Fintype.card_coe (orderedPlane d)).symm.le.trans
    ((Fintype.card_le_of_injective f h).trans (CuboidModularRoots.odd_square_roots d hd))

end CompositeCuboids

namespace CompositeCuboids

open Finset PrimeCuboids OMA.S_oeis_a097267

private theorem nonzero_plane_leg {a b d : ℕ} (hd : 1 < d)
    (hs : a ^ 2 + b ^ 2 = d ^ 2) (hg : (a.gcd b).gcd d = 1) : a ≠ 0 := by
  rintro rfl
  have he : b = d := (sq_eq_sq₀ (Nat.zero_le b) (Nat.zero_le d)).mp (by simpa using hs)
  subst b
  simp at hg
  omega

private theorem primitive_pair_mem {a b d : ℕ} (hd : 1 < d)
    (hs : a ^ 2 + b ^ 2 = d ^ 2) (hg : (a.gcd b).gcd d = 1) :
    (a, b) ∈ orderedPlane d := by
  have ha := Nat.pos_of_ne_zero (nonzero_plane_leg hd hs hg)
  have hb := Nat.pos_of_ne_zero (nonzero_plane_leg (a := b) (b := a) hd
    (by rwa [add_comm]) (by rwa [Nat.gcd_comm b a]))
  have ha' : a < d := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    have hpos := pow_pos hb 2
    omega
  have hb' : b < d := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    have hpos := pow_pos ha 2
    omega
  have hc : b.Coprime d := by
    by_contra h
    obtain ⟨p, hp, hpb, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hb2 := hpb.trans (dvd_pow_self b (by decide : 2 ≠ 0))
    have hd2 := hpd.trans (dvd_pow_self d (by decide : 2 ≠ 0))
    have hm := congrArg (fun n : ℕ => n % p) hs
    change (a ^ 2 + b ^ 2) % p = d ^ 2 % p at hm
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hb2, Nat.mod_eq_zero_of_dvd hd2,
      Nat.add_zero, Nat.mod_mod] at hm
    have hpa := hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hm)
    have hh := Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpd
    rw [hg] at hh
    exact hp.not_dvd_one hh
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha, by omega⟩,
    mem_Icc.mpr ⟨hb, by omega⟩⟩, hs, hc⟩

def planeImages (q : ℕ × ℕ) : Finset Triple :=
  (signBox ((0, q.1), q.2) ∪ signBox ((q.1, 0), q.2)) ∪ signBox ((q.1, q.2), 0)

private theorem planeImages_card (q : ℕ × ℕ) : (planeImages q).card ≤ 12 := by
  have hz : (signs 0).card = 1 := by simp [signs]
  have hprod : (signs q.1).card * (signs q.2).card ≤ 4 := Nat.mul_le_mul card_le_two card_le_two
  have h₁ : (signBox ((0, q.1), q.2)).card ≤ 4 := by simpa [signBox, hz] using hprod
  have h₂ : (signBox ((q.1, 0), q.2)).card ≤ 4 := by simpa [signBox, hz] using hprod
  have h₃ : (signBox ((q.1, q.2), 0)).card ≤ 4 := by simpa [signBox, hz] using hprod
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h₃)

private theorem ordered_gcd {t : (ℕ × ℕ) × ℕ} {x y z : ℕ} (h : t ∈ orders x y z) :
    (t.1.1.gcd t.1.2).gcd t.2 = (x.gcd y).gcd z := by
  simp only [orders, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Nat.gcd_left_comm, Nat.gcd_comm]

private theorem ordered_positive {t : (ℕ × ℕ) × ℕ} {x y z : ℕ} (h : t ∈ orders x y z)
    (h₁ : 0 < t.1.1) (h₂ : 0 < t.1.2) (h₃ : 0 < t.2) : 0 < x ∧ 0 < y ∧ 0 < z := by
  simp only [orders, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩

theorem primitive_cover {d : ℕ} (hd : 1 < d) :
    primitive d ⊆ (orderedPlane d).biUnion planeImages ∪ solidCover d := by
  rintro ⟨⟨a, b⟩, c⟩ h
  obtain ⟨hs, hg⟩ := mem_filter.mp h
  have hq := mem_signed.mp hs
  change a ^ 2 + b ^ 2 + c ^ 2 = (d : ℤ) ^ 2 at hq
  change ((a.natAbs.gcd b.natAbs).gcd c.natAbs).gcd d = 1 at hg
  have hn : a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 = d ^ 2 := by
    exact_mod_cast (show (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 + (c.natAbs : ℤ) ^ 2 = (d : ℤ) ^ 2 by
      simpa only [Int.natCast_natAbs, sq_abs] using hq)
  have hz : (0 : ℤ) ∈ signs 0 := by simp [signs]
  by_cases ha : a = 0
  · subst a
    have hp := primitive_pair_mem (a := b.natAbs) (b := c.natAbs) hd (by simpa using hn) (by simpa using hg)
    have hb : ((0, b), c) ∈ signBox ((0, b.natAbs), c.natAbs) :=
      mem_product.mpr ⟨mem_product.mpr ⟨hz, mem_signs b⟩, mem_signs c⟩
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨_, hp, mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hb)))⟩))
  by_cases hb : b = 0
  · subst b
    have hp := primitive_pair_mem (a := a.natAbs) (b := c.natAbs) hd (by simpa using hn) (by simpa using hg)
    have he : ((a, 0), c) ∈ signBox ((a.natAbs, 0), c.natAbs) :=
      mem_product.mpr ⟨mem_product.mpr ⟨mem_signs a, hz⟩, mem_signs c⟩
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨_, hp, mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))⟩))
  by_cases hc : c = 0
  · subst c
    have hp := primitive_pair_mem (a := a.natAbs) (b := b.natAbs) hd (by simpa using hn) (by simpa using hg)
    have he : ((a, b), 0) ∈ signBox ((a.natAbs, b.natAbs), 0) :=
      mem_product.mpr ⟨mem_product.mpr ⟨mem_signs a, mem_signs b⟩, hz⟩
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨_, hp, mem_union.mpr (Or.inr he)⟩))
  obtain ⟨x, y, z, hxy, hyz, hord⟩ := sorted_order a.natAbs b.natAbs c.natAbs
  have hpos := ordered_positive hord (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb) (Int.natAbs_pos.mpr hc)
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 := (order_squares hord).symm.trans hn
  have hgc : ((x.gcd y).gcd z).gcd d = 1 := by
    rw [← ordered_gcd hord]
    exact hg
  have hzd : z < d := by
    by_contra! he
    have hs' := Nat.pow_le_pow_left he 2
    have hp' := pow_pos hpos.1 2
    omega
  have hcub : (⟨z, ⟨y, x⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ cuboids d :=
    mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos.2.2, (show z ≤ d - 1 by omega)⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos.2.1, hyz⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos.1, hxy⟩, hxyz, hgc⟩⟩⟩
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨_, hcub, mem_orbit hord⟩))

theorem primitive_upper {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    (primitive d).card ≤ 48 * primitiveQuadrupleCount d + 12 * 2 ^ d.primeFactors.card := by
  have hp := (card_cover_le (orderedPlane d) planeImages 12 (fun q _ => planeImages_card q)).trans
    (Nat.mul_le_mul_right 12 (orderedPlane_card ho))
  have hs : (solidCover d).card ≤ primitiveQuadrupleCount d * 48 := by
    rw [← cuboids_card]
    exact card_cover_le (cuboids d) _ 48 (fun _ _ => orbit_card_le_48 _ _ _)
  have hh := (card_le_card (primitive_cover hd)).trans (card_union_le _ _)
  omega

end CompositeCuboids

namespace CompositeCuboids

open Finset OMA.S_oeis_a097267

/-- Cooper and Hirschhorn's primitive three-square count at an odd square. -/
theorem primitive_formula (d : ℕ) (ho : Odd d) : (primitive d).card = 6 * twist d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd : d ≠ 0 := by intro h; subst d; simp at ho
    have htotal := total_formula d ho
    unfold total at htotal
    have hsum : Nat.threeSquareRepresentationCount (d ^ 2) = 6 * divisorWeight d := by
      exact_mod_cast htotal
    rw [divisor_partition hd] at hsum
    unfold divisorWeight at hsum
    rw [Finset.mul_sum] at hsum
    simp only [← Nat.cons_self_properDivisors hd, Finset.sum_cons] at hsum
    have hproper : ∑ e ∈ d.properDivisors, (primitive e).card = ∑ e ∈ d.properDivisors, 6 * twist e := by
      apply sum_congr rfl
      intro e he
      have h := Nat.mem_properDivisors.mp he
      exact ih e h.2 (ho.of_dvd_nat h.1)
    omega

/-- The bound on primitive cuboids works for every odd diagonal greater than one. -/
theorem odd_cuboid_bound {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    twist d ≤ 8 * primitiveQuadrupleCount d + 2 ^ (d.primeFactors.card + 1) := by
  have h := primitive_upper hd ho
  rw [primitive_formula d ho] at h
  rw [pow_succ]
  omega

theorem every_prime_bound {p : ℕ} (hp : p.Prime) : p ≤ 8 * primitiveQuadrupleCount p + 5 := by
  by_cases h2 : p = 2
  · omega
  have h := odd_cuboid_bound hp.one_lt (hp.odd_of_ne_two h2)
  have ht : twist p = localFactor p := by simpa using twist_prime_power hp 0
  rw [ht, hp.primeFactors, Finset.card_singleton] at h
  unfold localFactor at h
  split at h <;> omega

end CompositeCuboids

theorem OMA.solution : OMA.R_oeis_a097267_R1.H1 := by
  intro p _ hp
  exact CompositeCuboids.every_prime_bound hp
