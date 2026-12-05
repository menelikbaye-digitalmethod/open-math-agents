import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/- Licensed PrimeNumberTheoremAnd sources from commit 3853b4ba456ebf0d441e46c68df49231b5ec0d8a.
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
/- AngularBlocks -/
section

namespace A263979Uniform

def vectorNorm (v : ℕ × ℕ) : ℕ := v.1^2 + v.2^2

end A263979Uniform
end

/- GaussianPositive -/
section

namespace A263979Uniform

theorem gaussian_prime_of_prime_norm (z : GaussianInt) (hp : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · exact fun h => hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr h)
  · intro a b hab
    rw [hab,Zsqrtd.norm_mul,Int.natAbs_mul] at hp
    rcases Nat.prime_mul_iff.mp hp with h | h
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h.2)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h.2)

end A263979Uniform
end

/- PrimeRepresentation -/
section

namespace A263979Uniform

theorem coordinates_below_floor {a b : ℕ} {Y : ℝ}
    (h : ((a^2+b^2 : ℕ) : ℝ) < 2*Y) :
    a ≤ ⌊Real.sqrt (2*Y)⌋₊ ∧ b ≤ ⌊Real.sqrt (2*Y)⌋₊ := by
  push_cast at h
  constructor
  · exact Nat.le_floor (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (b:ℝ)]))
  · exact Nat.le_floor (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (a:ℝ)]))

end A263979Uniform
end

/- PrimeMassReindex -/
section

namespace A263979Uniform

open Finset
noncomputable section

def splitPrimes (Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*Y⌋₊).filter (fun p => p.Prime ∧ p%4=1 ∧ Y < (p:ℝ) ∧ (p:ℝ) < 2*Y)

def latticePairs (Y : ℝ) : Finset (ℕ × ℕ) :=
  let cap := ⌊Real.sqrt (2*Y)⌋₊
  ((Icc 1 cap) ×ˢ (Icc 1 cap)).filter
    (fun v => (vectorNorm v).Prime ∧ Y < (vectorNorm v : ℝ) ∧ (vectorNorm v : ℝ) < 2*Y)

theorem positive_representation_in_annulus {Y : ℝ} {p : ℕ} (hp : p ∈ splitPrimes Y) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a^2+b^2=p ∧ (a,b) ∈ latticePairs Y ∧ (b,a) ∈ latticePairs Y := by
  obtain ⟨prime,hm,hl,hu⟩ := (mem_filter.mp hp).2
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨a,b,hn⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have ha : 0<a := by
    by_contra! h
    have hh : a=0 := by omega
    have eq : b^2=p := by simpa [hh] using hn
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ prime)
  have hb : 0<b := by
    by_contra! h
    have hh : b=0 := by omega
    have eq : a^2=p := by simpa [hh] using hn
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ prime)
  have cap := coordinates_below_floor (a:=a) (b:=b) (Y:=Y) (hn ▸ hu)
  let I := Icc 1 ⌊Real.sqrt (2*Y)⌋₊
  have hbox : (a,b) ∈ I ×ˢ I :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨ha,cap.1⟩,mem_Icc.mpr ⟨hb,cap.2⟩⟩
  have hbox' : (b,a) ∈ I ×ˢ I :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hb,cap.2⟩,mem_Icc.mpr ⟨ha,cap.1⟩⟩
  have hnorm : vectorNorm (a,b)=p := hn
  have hnorm' : vectorNorm (b,a)=p := by simpa [vectorNorm,add_comm] using hn
  exact ⟨a,b,ha,hb,hn,mem_filter.mpr ⟨hbox,hnorm ▸ prime,hnorm ▸ hl,hnorm ▸ hu⟩,
    mem_filter.mpr ⟨hbox',hnorm' ▸ prime,hnorm' ▸ hl,hnorm' ▸ hu⟩⟩

end
end A263979Uniform
end

/- HeckePrimePowers -/
section

namespace A263979Hecke

open Finset
open scoped ComplexConjugate
noncomputable section

open A263979Uniform

/-- One positive representative for each split prime. The Fourier moment
does not depend on choosing either of the two possible coordinate orders. -/
def primePoint (p : ℕ) : ℕ×ℕ := by
  classical
  exact if h : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ vectorNorm v=p then Classical.choose h else (0,0)

end
end A263979Hecke
end

/- GaussianCharacter -/
section

namespace A263979Hecke

open scoped ComplexConjugate
noncomputable section

/-- The Gaussian infinity character of mode j, extended by zero at zero,
including for j=0. -/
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

theorem elementCharacter_star (j : ℕ) (z : GaussianInt) :
    elementCharacter j (star z) = conj (elementCharacter j z) := by
  by_cases hz : z=0
  · simp [hz]
  have hs : star z ≠ 0 := by simpa using hz
  change (if star z=0 then 0 else _) = conj (if z=0 then 0 else _)
  simp [hs,hz,GaussianInt.toComplex_star]

/-- The corresponding character on all integral ideals of the Gaussian PID. -/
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

@[simp] theorem idealCharacter_span (j : ℕ) (z : GaussianInt) :
    idealCharacter j (Ideal.span {z}) = elementCharacter j z :=
  elementCharacter_associated j (Submodule.IsPrincipal.associated_generator_span_self z)

theorem norm_idealCharacter (j : ℕ) {I : Ideal GaussianInt} (hI : I ≠ 0) :
    ‖idealCharacter j I‖ = 1 := by
  apply norm_elementCharacter
  intro h
  apply hI
  rw [← Ideal.span_singleton_generator I,h,Ideal.span_singleton_zero,Ideal.zero_eq_bot]

/-- The local parameter at any positive rational generator, in particular
the norm-p² Gaussian prime above p≡3 mod 4, is one. -/
theorem idealCharacter_nat (j p : ℕ) (hp : 0<p) :
    idealCharacter j (Ideal.span {(p:GaussianInt)}) = 1 := by
  rw [idealCharacter_span]
  have h : (p:GaussianInt)≠0 := by exact_mod_cast hp.ne'
  have hr : ((p:GaussianInt):ℂ) = (p:ℂ) := map_natCast GaussianInt.toComplex _
  change (if (p:GaussianInt)=0 then 0 else _) = 1
  rw [if_neg h,hr]
  simp [hp.ne']

/-- The local parameter of the ramified ideal (1+i) is (−1)^j. -/
theorem idealCharacter_ramified (j : ℕ) :
    idealCharacter j (Ideal.span {(⟨1,1⟩:GaussianInt)}) = (-1:ℂ)^j := by
  rw [idealCharacter_span]
  let z : GaussianInt := ⟨1,1⟩
  have hz : z ≠ 0 := by decide
  have ec : (z:ℂ) = 1+Complex.I := by simp [GaussianInt.toComplex_def',z]
  have q : (1+Complex.I)/conj (1+Complex.I) = Complex.I := by
    have hn : conj (1+Complex.I) ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      norm_num at hr
    apply (div_eq_iff hn).mpr
    simp [mul_add,add_comm]
  change (if z=0 then 0 else ((z:ℂ)/conj (z:ℂ))^(2*j)) = _
  rw [if_neg hz,ec,q,pow_mul,Complex.I_sq]

end
end A263979Hecke
end

/- GaussianLatticeSeries -/
section

namespace A263979Hecke

noncomputable section

/-- Coordinate indexing of the Gaussian lattice, including its origin. -/
def latticeEquiv : (ℤ × ℤ) ≃ GaussianInt where
  toFun v := ⟨v.1,v.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The square-shell radius in the integer lattice. -/
def latticeRadius (z : GaussianInt) : ℕ := max z.re.natAbs z.im.natAbs

/-- The Gaussian integer norm, regarded as a natural number. -/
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

theorem summable_latticeRadius {σ : ℝ} (hσ : 1 < σ) :
    Summable fun z : GaussianInt => (latticeRadius z : ℝ) ^ (-(2*σ)) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2*σ) (by linarith)
  let e := latticeEquiv.symm.trans (finTwoArrowEquiv ℤ).symm
  apply (e.summable_iff.mpr h).congr
  intro z
  simp [e,latticeEquiv,latticeRadius,EisensteinSeries.norm_eq_max_natAbs,Function.comp_def]

/-- The sum over the whole lattice agrees with the punctured convention,
since the angular character is zero at the origin, including in mode zero. -/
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

/-- One fourth of the lattice series gives one copy per associate class. -/
def latticeL (j : ℕ) (s : ℂ) : ℂ := (1/4:ℂ) * ∑' z : GaussianInt, latticeTerm j z s

theorem differentiableOn_latticeL (j : ℕ) :
    DifferentiableOn ℂ (latticeL j) {s : ℂ | 1 < s.re} := by
  intro s hs
  obtain ⟨σ,hσ,hσs⟩ := exists_between (show 1 < s.re from hs)
  let U : Set ℂ := {w | σ < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hterms (z : GaussianInt) : DifferentiableOn ℂ (latticeTerm j z) U := by
    by_cases hz : z=0
    · subst z
      change DifferentiableOn ℂ (fun w => latticeTerm j 0 w) U
      simp only [latticeTerm_zero]
      exact differentiableOn_const _
    have hn : (latticeNorm z : ℂ) ≠ 0 := by exact_mod_cast (latticeNorm_pos hz).ne'
    change DifferentiableOn ℂ (fun w => elementCharacter j z * (latticeNorm z:ℂ)^(-w)) U
    apply Differentiable.differentiableOn
    apply Differentiable.mul (differentiable_const _)
    exact differentiable_id.neg.const_cpow (Or.inl hn)
  have h := Complex.differentiableOn_tsum_of_summable_norm (summable_latticeRadius hσ)
    hterms hU (fun z w hw => latticeTerm_majorant j hσ z w (le_of_lt hw))
  exact ((differentiableAt_const (1/4:ℂ)).mul
    (h.differentiableAt (hU.mem_nhds hσs))).differentiableWithinAt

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

/-- Nonzero Gaussian integers form a four-element fibre over each nonzero ideal. -/
def idealLatticeEquiv : (NonzeroGaussianIdeal × Fin 4) ≃ NonzeroGaussian :=
  Equiv.ofBijective asLattice asLattice_bijective

/-- The integral ideal series term evaluated using any principal generator. -/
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

/-- The integral basis (1,i), used to identify the generator norm with the
intrinsic ideal norm, the index of the ideal as an additive subgroup. -/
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

/-- The one-coordinate Gaussian generating function with linear parameter b. -/
def thetaLine (t b : ℂ) : ℂ := jacobiTheta₂ (-I*b) (I*t)

/-- Coupling the two coordinates through b and ib generates harmonic powers of x+iy. -/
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

/-- Locally uniform convergence of holomorphic sums can be differentiated any
finite number of times. This needs only a bound on the original summands. -/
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

/-- The harmonic polynomial of degree k in the Gaussian theta series. -/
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

/-- The terms in the Mellin–Dirichlet interchange agree exactly with the
angular-character terms after the shift by half the harmonic degree. -/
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

/-- The completed Gaussian lattice L-series agrees with the Mellin transform
on Re(s)>1. For the positive modes the origin contributes zero. -/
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

/- GaussianCompleted -/
section

namespace A263979Hecke

open Complex MeasureTheory Asymptotics Filter
open scoped Real Topology ComplexConjugate
noncomputable section

/-- The completed function in the normalization π⁻ˢ Γ(s+2j) Lⱼ(s). -/
def completedGaussian (j : ℕ) (s : ℂ) : ℂ :=
  ((Real.pi:ℂ)^(2*j)/4) *
    mellin (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) (s+(2*j:ℕ))

theorem completedGaussian_eq (j : ℕ) (hj : 0<j) {s : ℂ} (hs : 1<s.re) :
    completedGaussian j s = (Real.pi:ℂ)^(-s)*Gamma (s+(2*j:ℕ))*latticeL j s := by
  rw [completedGaussian,mellin_harmonicTheta j hj hs]
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [neg_add,Complex.cpow_add _ _ hp,Complex.cpow_neg _ ((2*j:ℕ):ℂ),Complex.cpow_natCast]
  field_simp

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

/-- The actual additive index, bundled multiplicatively on Gaussian ideals, including zero. -/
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

/-- Multiplicative coefficient of the Gaussian ideal Dirichlet series. -/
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

theorem one_lt_intrinsicNorm {I : Ideal GaussianInt} (h₀ : I ≠ 0) (h₁ : I ≠ 1) :
    1 < intrinsicNorm I := by
  change 1 < Nat.card (GaussianInt ⧸ I)
  rw [←norm_generator_eq_card_quot]
  let z := Submodule.IsPrincipal.generator I
  have hz : z ≠ 0 := by
    intro e
    exact h₀ (by rw [←Ideal.span_singleton_generator I,show Submodule.IsPrincipal.generator I=0 from e,
      Ideal.span_singleton_zero,Ideal.zero_eq_bot])
  have hn := latticeNorm_pos hz
  have hnu : ¬IsUnit z := by
    intro h
    apply h₁
    rw [←Ideal.span_singleton_generator I,Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.mpr h
  change 1 < latticeNorm z
  have he : latticeNorm z ≠ 1 := fun he => hnu (Zsqrtd.norm_eq_one_iff.mp he)
  omega

theorem norm_idealEulerWeight_lt_one (j : ℕ) {s : ℂ} (hs : 0<s.re) {I : Ideal GaussianInt}
    (h₀ : I ≠ 0) (h₁ : I ≠ 1) : ‖idealEulerWeight j s I‖ < 1 := by
  have hN : (1:ℝ) < intrinsicNorm I := by exact_mod_cast one_lt_intrinsicNorm h₀ h₁
  change ‖idealCharacter j I * (intrinsicNorm I:ℂ)^(-s)‖ < 1
  rw [norm_mul,norm_idealCharacter j h₀,one_mul,←Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hN (neg_lt_zero.mpr hs)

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

/-- Multiplication by the reciprocal Euler factors for a finite set of primes
removes the terms divisible by any of those primes. -/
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

/-- Euler product for an absolutely summable multiplicative weight on a unique
factorization monoid with trivial units. -/
theorem hasProd (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖) :
    HasProd (fun p : Primes M => (1-W p.1)⁻¹) (∑' x : Nonzero M, W x.1) := by
  classical
  let L := ∑' x : Nonzero M, W x.1
  have hpartial : Tendsto (fun S : Finset (Primes M) => (∏ p ∈ S, (1-W p.1))*L) atTop (𝓝 1) := by
    simpa only [L,finite_sieve W hW] using coprime_sum_limit W hW
  have hL : L ≠ 0 := tsum_ne_zero W hW
  have hd := hpartial.div_const L
  have ht : Tendsto (fun S : Finset (Primes M) => ∏ p ∈ S, (1-W p.1)) atTop (𝓝 L⁻¹) := by
    simpa only [mul_div_cancel_right₀ _ hL,one_div] using hd
  have hInv := ht.inv₀ (inv_ne_zero hL)
  change Tendsto (fun S : Finset (Primes M) => ∏ p ∈ S, (1-W p.1)⁻¹) atTop (𝓝 L)
  simpa only [inv_inv,Finset.prod_inv_distrib] using hInv

end EulerSieve

theorem gaussianIdealEulerProduct (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasProd (fun P : EulerSieve.Primes (Ideal GaussianInt) => (1-idealEulerWeight j s P.1)⁻¹)
      (latticeL j s) := by
  rw [latticeL_eq_eulerWeight_tsum j hs]
  exact EulerSieve.hasProd _ (summable_norm_intrinsic_ideal_series j hs)

theorem latticeL_ne_zero (j : ℕ) {s : ℂ} (hs : 1 < s.re) : latticeL j s ≠ 0 := by
  rw [latticeL_eq_eulerWeight_tsum j hs]
  exact EulerSieve.tsum_ne_zero _ (summable_norm_intrinsic_ideal_series j hs)

end
end A263979Hecke
end

/- GaussianEulerDerivative -/
section

namespace A263979Hecke

open Complex Filter
open scoped Topology
noncomputable section

abbrev GaussianPrimeIdeal := EulerSieve.Primes (Ideal GaussianInt)

private theorem primeNorm_gt (P : GaussianPrimeIdeal) : 1 < intrinsicNorm P.1 :=
  one_lt_intrinsicNorm P.2.ne_zero P.2.ne_one

private def denFactor (j : ℕ) (P : GaussianPrimeIdeal) (s : ℂ) :=
  1-idealEulerWeight j s P.1

private theorem prime_weight_norm (j : ℕ) (P : GaussianPrimeIdeal) (s : ℂ) :
    ‖idealEulerWeight j s P.1‖ = (intrinsicNorm P.1:ℝ)^(-s.re) := by
  change ‖idealCharacter j P.1 * (intrinsicNorm P.1:ℂ)^(-s)‖=_
  rw [norm_mul,norm_idealCharacter j P.2.ne_zero,one_mul,←Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (lt_trans Nat.zero_lt_one (primeNorm_gt P))),
    Complex.neg_re]

private theorem prime_weight_differentiable (j : ℕ) (P : GaussianPrimeIdeal) :
    Differentiable ℂ (fun s => idealEulerWeight j s P.1) := by
  have hn : (intrinsicNorm P.1:ℂ) ≠ 0 := by exact_mod_cast (lt_trans Nat.zero_lt_one (primeNorm_gt P)).ne'
  exact (differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hn))

private theorem denFactor_ne_zero (j : ℕ) (P : GaussianPrimeIdeal) {s : ℂ} (hs : 0<s.re) :
    denFactor j P s ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have ht := norm_idealEulerWeight_lt_one j hs P.2.ne_zero P.2.ne_one
  rw [←h,norm_one] at ht
  exact lt_irrefl _ ht

/-- Locally uniform Euler product for the reciprocal ideal L-series. -/
theorem hasProdLocallyUniformlyOn_reciprocal (j : ℕ) {σ : ℝ} (hσ : 1<σ) :
    HasProdLocallyUniformlyOn (fun P : GaussianPrimeIdeal => denFactor j P) (fun s => (latticeL j s)⁻¹)
      {s : ℂ | σ < s.re} := by
  let U : Set ℂ := {s | σ < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let bound (P : GaussianPrimeIdeal) := ‖idealEulerWeight j (σ:ℂ) P.1‖
  have hum : Summable bound := by
    let i (P : GaussianPrimeIdeal) : NonzeroGaussianIdeal := ⟨P.1,P.2.ne_zero⟩
    exact (summable_norm_intrinsic_ideal_series j (show 1<(σ:ℂ).re from hσ)).comp_injective
      (i := i) (fun _ _ e => Subtype.ext (congrArg (fun I : NonzeroGaussianIdeal => I.1) e))
  have hbound (P : GaussianPrimeIdeal) (w : ℂ) (hw : w∈U) : ‖-(idealEulerWeight j w P.1)‖ ≤ bound P := by
    change ‖-(idealEulerWeight j w P.1)‖ ≤ ‖idealEulerWeight j (σ:ℂ) P.1‖
    rw [norm_neg,prime_weight_norm,prime_weight_norm,Complex.ofReal_re]
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (primeNorm_gt P).le
    · exact neg_le_neg (le_of_lt hw)
  have h := Summable.hasProdLocallyUniformlyOn_one_add (ι := GaussianPrimeIdeal) (f := fun (P : GaussianPrimeIdeal) (s : ℂ) => -(idealEulerWeight j s P.1))
    hU hum (Eventually.of_forall hbound)
    (fun P => (prime_weight_differentiable j P).neg.continuous.continuousOn)
  have h' : HasProdLocallyUniformlyOn (denFactor j)
      (fun s => ∏' P, denFactor j P s) U := by
    change HasProdLocallyUniformlyOn (fun (P : GaussianPrimeIdeal) w => 1-idealEulerWeight j w P.1)
      (fun w => ∏' P : GaussianPrimeIdeal, (1-idealEulerWeight j w P.1)) U
    simpa only [sub_eq_add_neg] using h
  apply hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
  apply (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h').congr_right
  intro w hw
  have hw' : 1 < w.re := hσ.trans hw
  have hprod := (gaussianIdealEulerProduct j hw').inv₀ (latticeL_ne_zero j hw')
  simpa only [inv_inv,denFactor] using hprod.tprod_eq

private theorem denFactor_logDeriv (j : ℕ) (P : GaussianPrimeIdeal) {s : ℂ} :
    logDeriv (denFactor j P) s = Complex.log (intrinsicNorm P.1) * idealEulerWeight j s P.1 /
      (1-idealEulerWeight j s P.1) := by
  have hn : (intrinsicNorm P.1:ℂ) ≠ 0 := by exact_mod_cast (lt_trans Nat.zero_lt_one (primeNorm_gt P)).ne'
  have h := (hasDerivAt_const s (1:ℂ)).sub
    (((hasDerivAt_id s).neg.const_cpow (Or.inl hn)).const_mul (idealCharacter j P.1))
  rw [logDeriv_apply]
  change HasDerivAt (denFactor j P) (0-idealCharacter j P.1*((intrinsicNorm P.1:ℂ)^(-s)*
    Complex.log (intrinsicNorm P.1)*(-1))) s at h
  rw [h.deriv]
  change _ = Complex.log _ * (idealCharacter j P.1*(intrinsicNorm P.1:ℂ)^(-s)) / _
  unfold denFactor
  ring

/-- The actual negative logarithmic derivative of the Gaussian L-series as an
unconditionally convergent sum over all prime ideals, throughout Re(s)>1. -/
theorem hasSum_primeIdeal_logDeriv (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun P : GaussianPrimeIdeal => Complex.log (intrinsicNorm P.1) *
      idealEulerWeight j s P.1 / (1-idealEulerWeight j s P.1)) (-logDeriv (latticeL j) s) := by
  obtain ⟨σ,hσ,hσs⟩ := exists_between hs
  let U : Set ℂ := {w | σ<w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd (P : GaussianPrimeIdeal) : Differentiable ℂ (denFactor j P) :=
    (differentiable_const _).sub (prime_weight_differentiable j P)
  have huv := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp <|
    hasProdLocallyUniformlyOn_reciprocal j hσ)
  have hF (S : Finset GaussianPrimeIdeal) : DifferentiableOn ℂ (fun w => ∏ P ∈ S, denFactor j P w) U :=
    (Differentiable.fun_finsetProd (fun P _ => hd P)).differentiableOn
  have h := Complex.logDeriv_tendsto hU hσs huv (Eventually.of_forall hF) (inv_ne_zero (latticeL_ne_zero j hs))
  have hdiff : DifferentiableAt ℂ (latticeL j) s := (differentiableOn_latticeL j).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hinv : logDeriv (fun w => (latticeL j w)⁻¹) s = -logDeriv (latticeL j) s := by
    simpa using logDeriv_fun_zpow hdiff (-1)
  rw [hinv] at h
  apply h.congr
  intro S
  rw [logDeriv_prod (fun P _ => denFactor_ne_zero j P (by linarith)) (fun P _ => hd P s)]
  exact Finset.sum_congr rfl fun P _ => denFactor_logDeriv j P

end
end A263979Hecke
end

/- GaussianRationalEuler -/
section

namespace A263979Hecke

open Finset Complex
open scoped ComplexConjugate
noncomputable section

def rationalSpan (n : ℕ) : Ideal GaussianInt := Ideal.span {(n:GaussianInt)}

theorem intrinsicNorm_span (z : GaussianInt) : intrinsicNorm (Ideal.span {z}) = latticeNorm z := by
  change Nat.card (GaussianInt ⧸ Ideal.span {z}) = latticeNorm z
  rw [← norm_generator_eq_card_quot]
  obtain ⟨u,hu⟩ := Submodule.IsPrincipal.associated_generator_span_self z
  conv_rhs => rw [← hu]
  simp only [latticeNorm,Zsqrtd.norm_mul,Int.natAbs_mul,Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one]

theorem intrinsicNorm_rationalSpan (n : ℕ) : intrinsicNorm (rationalSpan n) = n^2 := by
  rw [rationalSpan,intrinsicNorm_span,latticeNorm,Zsqrtd.norm_natCast,Int.natAbs_mul,Int.natAbs_natCast,sq]

private theorem cast_norm (z : GaussianInt) : (latticeNorm z : GaussianInt) = z * star z := by
  rw [latticeNorm,GaussianInt.natCast_natAbs_norm,Zsqrtd.norm_eq_mul_conj]

private theorem rationalSpan_mul (a b : ℕ) : rationalSpan (a*b) = rationalSpan a * rationalSpan b := by
  simp [rationalSpan,Ideal.span_singleton_mul_span_singleton]

theorem exists_rational_below (P : GaussianPrimeIdeal) :
    ∃ p : Nat.Primes, P.1 ∣ rationalSpan p := by
  have findp (n : ℕ) : n ≠ 0 → P.1 ∣ rationalSpan n → ∃ p : Nat.Primes, P.1 ∣ rationalSpan p := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one =>
      intro _ h
      have e : rationalSpan 1 = 1 := by simp [rationalSpan,Ideal.one_eq_top]
      exact (P.2.not_isUnit (isUnit_of_dvd_one (e ▸ h))).elim
    | prime p hp => exact fun _ h => ⟨⟨p,hp⟩,h⟩
    | mul a b ha hb =>
      intro hn hd
      rw [rationalSpan_mul] at hd
      rcases P.2.dvd_or_dvd hd with h | h
      · exact ha (left_ne_zero_of_mul hn) h
      · exact hb (right_ne_zero_of_mul hn) h
  let z := Submodule.IsPrincipal.generator P.1
  have hz : 1 < latticeNorm z := by
    rw [norm_generator_eq_card_quot]
    exact one_lt_intrinsicNorm P.2.ne_zero P.2.ne_one
  apply findp (latticeNorm z) (by omega)
  rw [rationalSpan,cast_norm,← Ideal.span_singleton_mul_span_singleton]
  change P.1 ∣ Ideal.span {Submodule.IsPrincipal.generator P.1} * _
  rw [Ideal.span_singleton_generator]
  exact dvd_mul_right _ _

theorem unique_rational_below (P : GaussianPrimeIdeal) {p q : Nat.Primes}
    (hp : P.1 ∣ rationalSpan p) (hq : P.1 ∣ rationalSpan q) : p = q := by
  have h := one_lt_intrinsicNorm P.2.ne_zero P.2.ne_one
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : intrinsicNorm P.1 ≠ 1)
  have one (t : Nat.Primes) (ht : P.1 ∣ rationalSpan t) : r = t.val := by
    have ht' := dvd_trans hd (map_dvd intrinsicNorm ht)
    rw [intrinsicNorm_rationalSpan] at ht'
    exact (Nat.prime_dvd_prime_iff_eq hr t.2).mp (hr.dvd_of_dvd_pow ht')
  exact Subtype.ext ((one p hp).symm.trans (one q hq))

def rationalBelow (P : GaussianPrimeIdeal) : Nat.Primes := (exists_rational_below P).choose

theorem rationalBelow_eq_iff (P : GaussianPrimeIdeal) (p : Nat.Primes) :
    rationalBelow P = p ↔ P.1 ∣ rationalSpan p := by
  have h := (exists_rational_below P).choose_spec
  exact ⟨fun e => e ▸ h,unique_rational_below P h⟩

private theorem in_annulus (p : Nat.Primes) (hm : p.val%4=1) :
    p.val ∈ A263979Uniform.splitPrimes (3*(p.val:ℝ)/4) := by
  have h : (0:ℝ)<p.val := by exact_mod_cast p.2.pos
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.2.one_le,Nat.le_floor (by linarith)⟩,p.2,hm,by linarith,by linarith⟩

def splitElement (p : ℕ) : GaussianInt := ⟨(primePoint p).1,(primePoint p).2⟩

private theorem splitPoint_spec (p : Nat.Primes) (hm : p.val%4=1) :
    0<(primePoint p).1 ∧ 0<(primePoint p).2 ∧ A263979Uniform.vectorNorm (primePoint p)=p.val := by
  obtain ⟨a,b,ha,hb,hab,_,_⟩ := A263979Uniform.positive_representation_in_annulus (in_annulus p hm)
  have hex : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ A263979Uniform.vectorNorm v=p.val :=
    ⟨(a,b),ha,hb,hab⟩
  simpa only [primePoint,dif_pos hex] using Classical.choose_spec hex

private theorem split_norm (p : Nat.Primes) (hm : p.val%4=1) :
    latticeNorm (splitElement p) = p := by
  simpa [splitElement,latticeNorm,A263979Uniform.vectorNorm,GaussianInt.natAbs_norm_eq,sq]
    using (splitPoint_spec p hm).2.2

def splitIdeal (p : Nat.Primes) (hm : p.val%4=1) (c : Bool) : GaussianPrimeIdeal :=
  ⟨Ideal.span {if c then star (splitElement p) else splitElement p},Ideal.prime_span_singleton_iff.mpr
    (A263979Uniform.gaussian_prime_of_prime_norm _ (by
      have h := split_norm p hm
      change (splitElement p).norm.natAbs = p.val at h
      cases c <;> simpa [h] using p.2))⟩

theorem split_factor (p : Nat.Primes) (hm : p.val%4=1) :
    rationalSpan p = (splitIdeal p hm false).1 * (splitIdeal p hm true).1 := by
  change Ideal.span {(p.val:GaussianInt)} = Ideal.span {splitElement p} * Ideal.span {star (splitElement p)}
  rw [Ideal.span_singleton_mul_span_singleton,← cast_norm,split_norm p hm]

theorem split_distinct (p : Nat.Primes) (hm : p.val%4=1) :
    splitIdeal p hm false ≠ splitIdeal p hm true := by
  intro e
  have he := congrArg Subtype.val e
  change Ideal.span {splitElement p} = Ideal.span {star (splitElement p)} at he
  have d : splitElement p ∣ star (splitElement p) :=
    Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp (dvd_of_eq he)
  have hd := dvd_add (dvd_refl (splitElement p)) d
  let a := (primePoint p).1
  let b := (primePoint p).2
  have heq : splitElement p + star (splitElement p) = ((2*a:ℕ):GaussianInt) := by
    ext <;> simp [splitElement,a]
    ring
  rw [heq] at hd
  have hd' := map_dvd intrinsicNorm (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr hd)
  change intrinsicNorm (Ideal.span {splitElement p}) ∣ intrinsicNorm (rationalSpan (2*a)) at hd'
  rw [intrinsicNorm_span,split_norm p hm,intrinsicNorm_rationalSpan] at hd'
  have hd'' := p.2.dvd_of_dvd_pow hd'
  have hna : ¬ p.val ∣ 2 := by
    intro h
    have ep := (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp h
    omega
  have da := (p.2.dvd_mul.mp hd'').resolve_left hna
  obtain ⟨ha,hb,h⟩ := splitPoint_spec p hm
  change a^2+b^2=p.val at h
  change 0<a at ha
  change 0<b at hb
  have pa := Nat.le_of_dvd ha da
  nlinarith [Nat.mul_self_le_mul_self pa, Nat.mul_self_le_mul_self hb, p.2.two_le]

def ramifiedIdeal : GaussianPrimeIdeal :=
  ⟨Ideal.span {(⟨1,1⟩:GaussianInt)},Ideal.prime_span_singleton_iff.mpr
    (A263979Uniform.gaussian_prime_of_prime_norm _ (by decide))⟩

theorem ramified_factor : rationalSpan 2 = ramifiedIdeal.1 ^ 2 := by
  change Ideal.span {(2:GaussianInt)} = Ideal.span {(⟨1,1⟩:GaussianInt)}^2
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton]
  let u : GaussianIntˣ := (Zsqrtd.norm_eq_one_iff.mp (by decide : (⟨0,1⟩:GaussianInt).norm.natAbs=1)).unit
  exact ⟨u,by change (2:GaussianInt)* (⟨0,1⟩:GaussianInt) = _; decide⟩

def inertIdeal (p : Nat.Primes) (hm : p.val%4=3) : GaussianPrimeIdeal :=
  ⟨rationalSpan p,Ideal.prime_span_singleton_iff.mpr (by
    let : Fact p.val.Prime := ⟨p.2⟩
    exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p.val hm)⟩

theorem rationalBelow_split (P : GaussianPrimeIdeal) (p : Nat.Primes) (hm : p.val%4=1) :
    rationalBelow P = p ↔ P = splitIdeal p hm false ∨ P = splitIdeal p hm true := by
  rw [rationalBelow_eq_iff,split_factor p hm]
  constructor
  · intro h
    exact (P.2.dvd_or_dvd h).imp
      (fun h => Subtype.ext ((prime_dvd_prime_iff_eq P.2 (splitIdeal p hm false).2).mp h))
      (fun h => Subtype.ext ((prime_dvd_prime_iff_eq P.2 (splitIdeal p hm true).2).mp h))
  · rintro (rfl|rfl)
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _

theorem rationalBelow_ramified (P : GaussianPrimeIdeal) (p : Nat.Primes) (h : p.val=2) :
    rationalBelow P = p ↔ P = ramifiedIdeal := by
  rw [rationalBelow_eq_iff,h,ramified_factor]
  constructor
  · intro hd
    exact Subtype.ext ((prime_dvd_prime_iff_eq P.2 ramifiedIdeal.2).mp (P.2.dvd_of_dvd_pow hd))
  · rintro rfl
    exact dvd_pow_self _ (by decide)

theorem rationalBelow_inert (P : GaussianPrimeIdeal) (p : Nat.Primes) (hm : p.val%4=3) :
    rationalBelow P = p ↔ P = inertIdeal p hm := by
  rw [rationalBelow_eq_iff]
  change P.1 ∣ (inertIdeal p hm).1 ↔ _
  rw [prime_dvd_prime_iff_eq P.2 (inertIdeal p hm).2,Subtype.ext_iff]

private theorem mod_four_cases (p : Nat.Primes) (h2 : p.val ≠ 2) (h1 : p.val%4≠1) : p.val%4=3 := by
  have h := p.2.mod_two_eq_one_iff_ne_two.mpr h2
  omega

private theorem splitIdeal_norm (p : Nat.Primes) (hm : p.val%4=1) (c : Bool) :
    intrinsicNorm (splitIdeal p hm c).1 = p.val := by
  have h := split_norm p hm
  change (splitElement p).norm.natAbs = p.val at h
  cases c <;> simp [splitIdeal,intrinsicNorm_span,latticeNorm,h]

/-- The Cartesian parameter used in the numerical Euler sum. -/
def splitDirection (p : ℕ) : ℂ := ((splitElement p : GaussianInt):ℂ)^4/(p:ℂ)^2

theorem splitIdeal_character (p : Nat.Primes) (hm : p.val%4=1) (j : ℕ) :
    idealCharacter j (splitIdeal p hm false).1 = splitDirection p ^ j := by
  have hz : splitElement p ≠ 0 := by
    intro h
    have H := split_norm p hm
    rw [h,latticeNorm_zero] at H
    exact p.2.ne_zero H.symm
  have h := harmonic_power_eq j hz
  rw [split_norm p hm] at h
  change idealCharacter j (Ideal.span {splitElement p}) = _
  rw [idealCharacter_span,splitDirection,div_pow,←pow_mul,←pow_mul]
  exact (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))).mpr h.symm

def localFraction (w : ℂ) := w/(1-w)

/-- Each rational prime is summed over every exponent before truncation in p. -/
def rationalEulerRow (j : ℕ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  let w := (p.val:ℂ)^(-s)
  let α := splitDirection p ^ j
  Complex.log (p.val:ℂ) * (if p.val=2 then localFraction (((-1:ℂ)^j)*w)
    else if p.val%4=1 then localFraction (α*w) + localFraction (conj α*w)
    else 2*localFraction (w^2))

private def idealRow (j : ℕ) (s : ℂ) (P : GaussianPrimeIdeal) : ℂ :=
  Complex.log (intrinsicNorm P.1) * localFraction
    (idealCharacter j P.1 * (intrinsicNorm P.1:ℂ)^(-s))

private theorem finite_fiber_sum {α β : Type*} (g : α → β) (b : β) (S : Finset α)
    (he : ∀ x, g x=b ↔ x∈S) (f : α → ℂ) :
    (∑' v : g ⁻¹' {b}, f v.1) = ∑ v ∈ S, f v := by
  let e : {v // g v = b} ≃ ↥S := Equiv.subtypeEquivRight he
  exact (e.tsum_eq (fun v => f v.1)).trans (Finset.tsum_subtype' _ _)

theorem hasSum_rationalEulerRow_logDeriv (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasSum (rationalEulerRow j s) (-logDeriv (latticeL j) s) := by
  classical
  have sums : HasSum (idealRow j s) (-logDeriv (latticeL j) s) := by
    apply (hasSum_primeIdeal_logDeriv j hs).congr_fun
    intro P
    change Complex.log (intrinsicNorm P.1) * (idealEulerWeight j s P.1 / (1-idealEulerWeight j s P.1)) = _
    ring
  apply (sums.tsum_fiberwise rationalBelow).congr_fun
  intro p
  symm
  by_cases h2 : p.val=2
  · rw [finite_fiber_sum _ p {ramifiedIdeal} (fun P => (rationalBelow_ramified P p h2).trans mem_singleton.symm)]
    have hn : intrinsicNorm ramifiedIdeal.1 = 2 := (intrinsicNorm_span _).trans (by decide)
    have hc : idealCharacter j ramifiedIdeal.1 = (-1:ℂ)^j := idealCharacter_ramified j
    simp [idealRow,rationalEulerRow,h2,hn,hc]
  by_cases h1 : p.val%4=1
  · let A := splitIdeal p h1 false
    let B := splitIdeal p h1 true
    rw [finite_fiber_sum _ p {A,B} (fun P => (rationalBelow_split P p h1).trans (by simp [A,B]))]
    have ha : idealCharacter j A.1 = splitDirection p ^ j := splitIdeal_character p h1 j
    have hb : idealCharacter j B.1 = conj (splitDirection p ^ j) := by
      rw [←ha]
      exact (idealCharacter_span j _).trans ((elementCharacter_star j _).trans (congrArg conj (idealCharacter_span j _).symm))
    have na : intrinsicNorm A.1=p.val := splitIdeal_norm p h1 false
    have nb : intrinsicNorm B.1=p.val := splitIdeal_norm p h1 true
    have ne : A ≠ B := split_distinct p h1
    simp [ne,idealRow,rationalEulerRow,h2,h1,na,nb,ha,hb,mul_add]
  have h3 := mod_four_cases p h2 h1
  let A := inertIdeal p h3
  rw [finite_fiber_sum _ p {A} (fun P => (rationalBelow_inert P p h3).trans mem_singleton.symm)]
  have hn : intrinsicNorm A.1 = p.val^2 := intrinsicNorm_rationalSpan _
  have hc : idealCharacter j A.1 = 1 := idealCharacter_nat j _ p.2.pos
  have logpow : Complex.log ((p.val^2:ℕ):ℂ) = 2*Complex.log (p.val:ℂ) := by
    rw [←Complex.natCast_log,←Complex.natCast_log,Nat.cast_pow,Real.log_pow]
    push_cast
    ring
  have cpow : (((p.val^2:ℕ):ℂ)^(-s)) = ((p.val:ℂ)^(-s))^2 := by
    rw [sq,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,sq]
  simp only [sum_singleton,idealRow,hn,hc,one_mul,logpow,cpow,rationalEulerRow, if_neg h2, if_neg h1]
  ring

end
end A263979Hecke
end

/- GaussianCompletedLogDeriv -/
section

namespace A263979Hecke

open Complex

/-- The completed logarithmic derivative splits into the gamma factor,
the normalization and the uncompleted ideal Dirichlet series. -/
theorem completedGaussian_logDeriv (j : ℕ) (hj : 0 < j) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (completedGaussian j) s =
      -(Real.log Real.pi:ℂ) + digamma (s+(2*j:ℕ)) + logDeriv (latticeL j) s := by
  let A := fun z : ℂ => (Real.pi:ℂ)^(-z)
  let shift := fun z : ℂ => z+((2*j:ℕ):ℂ)
  let B := fun z : ℂ => Gamma (shift z)
  let L := latticeL j
  have heq : completedGaussian j =ᶠ[nhds s] (fun z => A z*B z*L z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact completedGaussian_eq j hj hz
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA : A = fun z => exp (-((Real.log Real.pi:ℂ)*z)) := by
    funext z
    unfold A
    rw [cpow_def_of_ne_zero hp, ←ofReal_log Real.pi_nonneg, mul_neg]
  have hAne : A s ≠ 0 := by rw [hA]; exact exp_ne_zero _
  have hAd : HasDerivAt A
      (exp (-((Real.log Real.pi:ℂ)*s)) * -(Real.log Real.pi:ℂ)) s := by
    rw [hA]
    simpa using (((hasDerivAt_id s).const_mul (Real.log Real.pi:ℂ)).neg).cexp
  have hAl : logDeriv A s = -(Real.log Real.pi:ℂ) := by
    rw [logDeriv_apply,hAd.deriv,hA]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)
  have hShift : HasDerivAt shift 1 s := (hasDerivAt_id s).add_const _
  have hPos : 0 < (shift s).re := by
    unfold shift
    rw [Complex.add_re,Complex.natCast_re]
    linarith [Nat.cast_nonneg (α:=ℝ) (2*j)]
  have hBdAt : DifferentiableAt ℂ Gamma (shift s) :=
    differentiableAt_Gamma _ (fun n h => by
      rw [h,Complex.neg_re,Complex.natCast_re] at hPos
      linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hBd : DifferentiableAt ℂ B s := by
    change DifferentiableAt ℂ (Gamma ∘ shift) s
    exact hBdAt.comp s hShift.differentiableAt
  have hBl : logDeriv B s = digamma (shift s) := by
    change logDeriv (Gamma ∘ shift) s = logDeriv Gamma (shift s)
    rw [logDeriv_comp (f:=Gamma) (g:=shift) (x:=s) hBdAt hShift.differentiableAt,hShift.deriv,mul_one]
  have hBne : B s ≠ 0 := Gamma_ne_zero_of_re_pos hPos
  have hLd : DifferentiableAt ℂ L s :=
    ((differentiableOn_latticeL j) s hs).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hLne : L s ≠ 0 := latticeL_ne_zero j hs
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_mul (f:=fun z=>A z*B z) (g:=L) s (mul_ne_zero hAne hBne) hLne (hAd.differentiableAt.mul hBd) hLd,
    logDeriv_mul (f:=A) (g:=B) s hAne hBne hAd.differentiableAt hBd, hAl,hBl]

end A263979Hecke
end

/- GaussianFiniteObservations -/
section

namespace A263979SpectralData

open Complex A263979Hecke

open Finset Set
noncomputable section

def gridCount (j : ℕ) : ℕ := if j=1 then 101 else if j=2 then 95 else 87

end
end A263979SpectralData
end

/- GaussianKnownBrackets -/
section

namespace A263979Known

open Complex Set A263979Hecke
open scoped ComplexConjugate
noncomputable section

/-- Right endpoints in thousandths, one row for each of the three angular modes. -/
def upperMillis : Fin 3 → Fin 10 → ℕ := ![
  ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
  ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
  ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]



/-- The exact rational counterpart of the audit's signed-bracket sum. -/
def acknowledgedQ (m : Fin 3) (u : ℚ) : ℚ :=
  ∑ x : Bool × Fin 10,
    let g : ℚ := upperMillis m x.2
    let d := if x.1 then max |u - g/1000| |u - (g-1)/1000| else u + g/1000
    (3/2) / (9/4 + d^2)

/-- The audit quantity before accounting for uncertainty in the log derivative. -/
def auditResidual (m : Fin 3) (k : ℕ) : ℝ :=
  (logDeriv (completedGaussian (m.val+1)) ⟨2,(k:ℝ)/4⟩).re -
    (acknowledgedQ m ((k:ℚ)/4) : ℝ)

end
end A263979Known
end

/- GaussianGridCertDefs -/
section

namespace A263979GridArithmetic

open Finset A263979Hecke A263979Known A263979SpectralData

/-- Upper rounding to millionths of a positive Gauss summand at quarter ordinate k/4. -/
def roundedTerm (j k m : ℕ) : ℕ :=
  let a := 2+2*j
  let num := 16*(a+m)*(1+2*j)+k^2
  let den := (m+1)*(16*(a+m)^2+k^2)
  1000000*num/den+1

def roundedSum (j k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => roundedSum j k m + roundedTerm j k m

def digammaCeiling (j k : ℕ) : ℚ := (roundedSum j k 1024 : ℚ)/1000000

/-- The exact rational inequality that remains after all analytic bounds have been
applied. Each instance uses 1024 rounded nonnegative summands and twenty signed zero intervals. -/
def passes (m : Fin 3) (k : ℕ) : Prop :=
  let j := m.val+1
  let t := (k:ℚ)/4
  (-(17217/10000:ℚ)) + digammaCeiling j k + (2+2*(j:ℚ)+|t|+1)/1024 + 41/100 ≤
    13/10 + acknowledgedQ m t

end A263979GridArithmetic
end

/- GaussianGridCheck -/
section

namespace A263979GridArithmetic
open A263979SpectralData

private instance (m : Fin 3) (k : ℕ) : Decidable (passes m k) := by unfold passes; infer_instance

/-- A dyadic partition of the finite Gauss sum, with recursion depth ten for 1024 terms. -/
private def sumTree (j k : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => roundedTerm j k lo
  | d+1, lo => sumTree j k d lo + sumTree j k d (lo+2^d)

private theorem sumTree_correct (j k d lo : ℕ) :
    roundedSum j k (lo+2^d) = roundedSum j k lo + sumTree j k d lo := by
  induction d generalizing lo with
  | zero => simp [sumTree, roundedSum]
  | succ d ih =>
    rw [pow_succ, show lo+2^d*2=lo+2^d+2^d by omega, ih (lo+2^d), ih lo]
    simp only [sumTree, Nat.add_assoc]

private theorem rounded_eq_tree (j k : ℕ) : roundedSum j k 1024 = sumTree j k 10 0 := by
  have he := sumTree_correct j k 10 0
  change roundedSum j k 1024 = 0 + sumTree j k 10 0 at he
  exact he.trans (Nat.zero_add _)

private theorem floor_ratio_mono {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  apply (Nat.le_div_iff_mul_le hd).2
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    a / b * d * b = a / b * b * d := by ring
    _ ≤ a * d := Nat.mul_le_mul_right d (Nat.div_mul_le_self a b)
    _ ≤ c * b := h

private theorem roundedTerm_mono (j m : ℕ) {k l : ℕ} (hk : k ≤ l) :
    roundedTerm j k m ≤ roundedTerm j l m := by
  let a := 2 + 2*j + m
  let u := 16*a*(1+2*j)
  let v := 16*a^2
  have huv : u ≤ v := calc
    u ≤ 16*a*a := Nat.mul_le_mul_left _ (show 1+2*j ≤ a by dsimp [a]; omega)
    _ = v := by dsimp [v]; ring
  have hv : 0 < v := by dsimp [v,a]; positivity
  change 1000000*(u+k^2)/((m+1)*(v+k^2))+1 ≤ 1000000*(u+l^2)/((m+1)*(v+l^2))+1
  apply Nat.succ_le_succ
  apply floor_ratio_mono (by positivity) (by positivity)
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le huv
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left hk 2)
  rw [hc,hz]
  ring_nf
  omega

private theorem roundedSum_mono (j M : ℕ) {k l : ℕ} (hk : k ≤ l) :
    roundedSum j k M ≤ roundedSum j l M := by
  induction M with
  | zero => rfl
  | succ M ih => exact Nat.add_le_add ih (roundedTerm_mono j M hk)

private def ackTerm (m : Fin 3) (t : ℚ) (x : Bool × Fin 10) : ℚ :=
  let g : ℚ := A263979Known.upperMillis m x.2
  let d := if x.1 then max |t-g/1000| |t-(g-1)/1000| else t+g/1000
  (3/2) / (9/4+d^2)

private def credits (m : Fin 3) (k : ℕ) : ℤ :=
  ∑ x : Bool × Fin 10, ⌊1000000 * ackTerm m ((k:ℚ)/4) x⌋

private theorem credits_le (m : Fin 3) (k : ℕ) :
    ((credits m k : ℤ) : ℚ)/1000000 ≤ A263979Known.acknowledgedQ m ((k:ℚ)/4) := by
  apply (div_le_iff₀ (by norm_num)).2
  change (↑(∑ x : Bool × Fin 10, ⌊(1000000:ℚ)*ackTerm m ((k:ℚ)/4) x⌋) : ℚ) ≤
    (∑ x : Bool × Fin 10, ackTerm m ((k:ℚ)/4) x) * 1000000
  rw [Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_comm]
  exact Int.floor_le _

private def caps (m : Fin 3) (k : ℕ) : ℕ :=
  if m.val=0 then if k≤32 then 2741416 else if k≤84 then 3632727 else 3812771
  else if m.val=1 then if k≤34 then 2887591 else if k≤63 then 3387001 else 3766233
  else if k≤47 then 3205505 else 3706424

private def easyPass (m : Fin 3) (k : ℕ) : Prop :=
  4096 * (caps m k : ℤ) + (4*(3+2*((m.val:ℤ)+1))+(k:ℤ))*1000000 ≤
    4096*(2611700+credits m k)

private theorem passes_of_easy (m : Fin 3) (k : ℕ) (hcap : roundedSum (m.val+1) k 1024 ≤ caps m k)
    (he : easyPass m k) : passes m k := by
  have ha := credits_le m k
  have hb : (roundedSum (m.val+1) k 1024 : ℚ) ≤ (caps m k : ℚ) := by exact_mod_cast hcap
  change 4096 * (caps m k : ℤ) + (4*(3+2*((m.val:ℤ)+1))+(k:ℤ))*1000000 ≤
    4096*(2611700+credits m k) at he
  have he' : 4096 * (caps m k : ℚ) + (4*(3+2*((m.val:ℚ)+1))+(k:ℚ))*1000000 ≤
    4096*(2611700+(credits m k:ℚ)) := by exact_mod_cast he
  dsimp only [passes,digammaCeiling]
  rw [abs_of_nonneg (by positivity)]
  push_cast
  linarith

private def sub_1_32_0 : sumTree 1 32 6 0 = 2691454 := by decide +kernel

private def sub_1_32_1 : sumTree 1 32 6 64 = 27543 := by decide +kernel

private def sub_1_32_2 : sumTree 1 32 6 128 = 8654 := by decide +kernel

private def sub_1_32_3 : sumTree 1 32 6 192 = 4228 := by decide +kernel

private def sub_1_32_4 : sumTree 1 32 6 256 = 2513 := by decide +kernel

private def sub_1_32_5 : sumTree 1 32 6 320 = 1668 := by decide +kernel

private def sub_1_32_6 : sumTree 1 32 6 384 = 1192 := by decide +kernel

private def sub_1_32_7 : sumTree 1 32 6 448 = 899 := by decide +kernel

private def sub_1_32_8 : sumTree 1 32 6 512 = 703 := by decide +kernel

private def sub_1_32_9 : sumTree 1 32 6 576 = 567 := by decide +kernel

private def sub_1_32_10 : sumTree 1 32 6 640 = 471 := by decide +kernel

private def sub_1_32_11 : sumTree 1 32 6 704 = 395 := by decide +kernel

private def sub_1_32_12 : sumTree 1 32 6 768 = 335 := by decide +kernel

private def sub_1_32_13 : sumTree 1 32 6 832 = 298 := by decide +kernel

private def sub_1_32_14 : sumTree 1 32 6 896 = 256 := by decide +kernel

private def sub_1_32_15 : sumTree 1 32 6 960 = 240 := by decide +kernel

private def sum_1_32_7_0 : sumTree 1 32 7 0 = 2718997 := by
  exact congrArg₂ Nat.add (sub_1_32_0) (sub_1_32_1)

private def sum_1_32_7_1 : sumTree 1 32 7 128 = 12882 := by
  exact congrArg₂ Nat.add (sub_1_32_2) (sub_1_32_3)

private def sum_1_32_7_2 : sumTree 1 32 7 256 = 4181 := by
  exact congrArg₂ Nat.add (sub_1_32_4) (sub_1_32_5)

private def sum_1_32_7_3 : sumTree 1 32 7 384 = 2091 := by
  exact congrArg₂ Nat.add (sub_1_32_6) (sub_1_32_7)

private def sum_1_32_7_4 : sumTree 1 32 7 512 = 1270 := by
  exact congrArg₂ Nat.add (sub_1_32_8) (sub_1_32_9)

private def sum_1_32_7_5 : sumTree 1 32 7 640 = 866 := by
  exact congrArg₂ Nat.add (sub_1_32_10) (sub_1_32_11)

private def sum_1_32_7_6 : sumTree 1 32 7 768 = 633 := by
  exact congrArg₂ Nat.add (sub_1_32_12) (sub_1_32_13)

private def sum_1_32_7_7 : sumTree 1 32 7 896 = 496 := by
  exact congrArg₂ Nat.add (sub_1_32_14) (sub_1_32_15)

private def sum_1_32_8_0 : sumTree 1 32 8 0 = 2731879 := by
  exact congrArg₂ Nat.add (sum_1_32_7_0) (sum_1_32_7_1)

private def sum_1_32_8_1 : sumTree 1 32 8 256 = 6272 := by
  exact congrArg₂ Nat.add (sum_1_32_7_2) (sum_1_32_7_3)

private def sum_1_32_8_2 : sumTree 1 32 8 512 = 2136 := by
  exact congrArg₂ Nat.add (sum_1_32_7_4) (sum_1_32_7_5)

private def sum_1_32_8_3 : sumTree 1 32 8 768 = 1129 := by
  exact congrArg₂ Nat.add (sum_1_32_7_6) (sum_1_32_7_7)

private def sum_1_32_9_0 : sumTree 1 32 9 0 = 2738151 := by
  exact congrArg₂ Nat.add (sum_1_32_8_0) (sum_1_32_8_1)

private def sum_1_32_9_1 : sumTree 1 32 9 512 = 3265 := by
  exact congrArg₂ Nat.add (sum_1_32_8_2) (sum_1_32_8_3)

private def sum_1_32_10_0 : sumTree 1 32 10 0 = 2741416 := by
  exact congrArg₂ Nat.add (sum_1_32_9_0) (sum_1_32_9_1)

private theorem cap_1_32 : roundedSum 1 32 1024 = 2741416 :=
  (rounded_eq_tree 1 32).trans sum_1_32_10_0

private def sub_1_84_0 : sumTree 1 84 6 0 = 3543730 := by decide +kernel

private def sub_1_84_1 : sumTree 1 84 6 64 = 56018 := by decide +kernel

private def sub_1_84_2 : sumTree 1 84 6 128 = 14498 := by decide +kernel

private def sub_1_84_3 : sumTree 1 84 6 192 = 6342 := by decide +kernel

private def sub_1_84_4 : sumTree 1 84 6 256 = 3504 := by decide +kernel

private def sub_1_84_5 : sumTree 1 84 6 320 = 2212 := by decide +kernel

private def sub_1_84_6 : sumTree 1 84 6 384 = 1522 := by decide +kernel

private def sub_1_84_7 : sumTree 1 84 6 448 = 1113 := by decide +kernel

private def sub_1_84_8 : sumTree 1 84 6 512 = 851 := by decide +kernel

private def sub_1_84_9 : sumTree 1 84 6 576 = 676 := by decide +kernel

private def sub_1_84_10 : sumTree 1 84 6 640 = 545 := by decide +kernel

private def sub_1_84_11 : sumTree 1 84 6 704 = 460 := by decide +kernel

private def sub_1_84_12 : sumTree 1 84 6 768 = 385 := by decide +kernel

private def sub_1_84_13 : sumTree 1 84 6 832 = 325 := by decide +kernel

private def sub_1_84_14 : sumTree 1 84 6 896 = 290 := by decide +kernel

private def sub_1_84_15 : sumTree 1 84 6 960 = 256 := by decide +kernel

private def sum_1_84_7_0 : sumTree 1 84 7 0 = 3599748 := by
  exact congrArg₂ Nat.add (sub_1_84_0) (sub_1_84_1)

private def sum_1_84_7_1 : sumTree 1 84 7 128 = 20840 := by
  exact congrArg₂ Nat.add (sub_1_84_2) (sub_1_84_3)

private def sum_1_84_7_2 : sumTree 1 84 7 256 = 5716 := by
  exact congrArg₂ Nat.add (sub_1_84_4) (sub_1_84_5)

private def sum_1_84_7_3 : sumTree 1 84 7 384 = 2635 := by
  exact congrArg₂ Nat.add (sub_1_84_6) (sub_1_84_7)

private def sum_1_84_7_4 : sumTree 1 84 7 512 = 1527 := by
  exact congrArg₂ Nat.add (sub_1_84_8) (sub_1_84_9)

private def sum_1_84_7_5 : sumTree 1 84 7 640 = 1005 := by
  exact congrArg₂ Nat.add (sub_1_84_10) (sub_1_84_11)

private def sum_1_84_7_6 : sumTree 1 84 7 768 = 710 := by
  exact congrArg₂ Nat.add (sub_1_84_12) (sub_1_84_13)

private def sum_1_84_7_7 : sumTree 1 84 7 896 = 546 := by
  exact congrArg₂ Nat.add (sub_1_84_14) (sub_1_84_15)

private def sum_1_84_8_0 : sumTree 1 84 8 0 = 3620588 := by
  exact congrArg₂ Nat.add (sum_1_84_7_0) (sum_1_84_7_1)

private def sum_1_84_8_1 : sumTree 1 84 8 256 = 8351 := by
  exact congrArg₂ Nat.add (sum_1_84_7_2) (sum_1_84_7_3)

private def sum_1_84_8_2 : sumTree 1 84 8 512 = 2532 := by
  exact congrArg₂ Nat.add (sum_1_84_7_4) (sum_1_84_7_5)

private def sum_1_84_8_3 : sumTree 1 84 8 768 = 1256 := by
  exact congrArg₂ Nat.add (sum_1_84_7_6) (sum_1_84_7_7)

private def sum_1_84_9_0 : sumTree 1 84 9 0 = 3628939 := by
  exact congrArg₂ Nat.add (sum_1_84_8_0) (sum_1_84_8_1)

private def sum_1_84_9_1 : sumTree 1 84 9 512 = 3788 := by
  exact congrArg₂ Nat.add (sum_1_84_8_2) (sum_1_84_8_3)

private def sum_1_84_10_0 : sumTree 1 84 10 0 = 3632727 := by
  exact congrArg₂ Nat.add (sum_1_84_9_0) (sum_1_84_9_1)

private theorem cap_1_84 : roundedSum 1 84 1024 = 3632727 :=
  (rounded_eq_tree 1 84).trans sum_1_84_10_0

private def sub_1_101_0 : sumTree 1 101 6 0 = 3704583 := by decide +kernel

private def sub_1_101_1 : sumTree 1 101 6 64 = 69791 := by decide +kernel

private def sub_1_101_2 : sumTree 1 101 6 128 = 17478 := by decide +kernel

private def sub_1_101_3 : sumTree 1 101 6 192 = 7427 := by decide +kernel

private def sub_1_101_4 : sumTree 1 101 6 256 = 4018 := by decide +kernel

private def sub_1_101_5 : sumTree 1 101 6 320 = 2495 := by decide +kernel

private def sub_1_101_6 : sumTree 1 101 6 384 = 1694 := by decide +kernel

private def sub_1_101_7 : sumTree 1 101 6 448 = 1227 := by decide +kernel

private def sub_1_101_8 : sumTree 1 101 6 512 = 927 := by decide +kernel

private def sub_1_101_9 : sumTree 1 101 6 576 = 727 := by decide +kernel

private def sub_1_101_10 : sumTree 1 101 6 640 = 590 := by decide +kernel

private def sub_1_101_11 : sumTree 1 101 6 704 = 484 := by decide +kernel

private def sub_1_101_12 : sumTree 1 101 6 768 = 409 := by decide +kernel

private def sub_1_101_13 : sumTree 1 101 6 832 = 350 := by decide +kernel

private def sub_1_101_14 : sumTree 1 101 6 896 = 315 := by decide +kernel

private def sub_1_101_15 : sumTree 1 101 6 960 = 256 := by decide +kernel

private def sum_1_101_7_0 : sumTree 1 101 7 0 = 3774374 := by
  exact congrArg₂ Nat.add (sub_1_101_0) (sub_1_101_1)

private def sum_1_101_7_1 : sumTree 1 101 7 128 = 24905 := by
  exact congrArg₂ Nat.add (sub_1_101_2) (sub_1_101_3)

private def sum_1_101_7_2 : sumTree 1 101 7 256 = 6513 := by
  exact congrArg₂ Nat.add (sub_1_101_4) (sub_1_101_5)

private def sum_1_101_7_3 : sumTree 1 101 7 384 = 2921 := by
  exact congrArg₂ Nat.add (sub_1_101_6) (sub_1_101_7)

private def sum_1_101_7_4 : sumTree 1 101 7 512 = 1654 := by
  exact congrArg₂ Nat.add (sub_1_101_8) (sub_1_101_9)

private def sum_1_101_7_5 : sumTree 1 101 7 640 = 1074 := by
  exact congrArg₂ Nat.add (sub_1_101_10) (sub_1_101_11)

private def sum_1_101_7_6 : sumTree 1 101 7 768 = 759 := by
  exact congrArg₂ Nat.add (sub_1_101_12) (sub_1_101_13)

private def sum_1_101_7_7 : sumTree 1 101 7 896 = 571 := by
  exact congrArg₂ Nat.add (sub_1_101_14) (sub_1_101_15)

private def sum_1_101_8_0 : sumTree 1 101 8 0 = 3799279 := by
  exact congrArg₂ Nat.add (sum_1_101_7_0) (sum_1_101_7_1)

private def sum_1_101_8_1 : sumTree 1 101 8 256 = 9434 := by
  exact congrArg₂ Nat.add (sum_1_101_7_2) (sum_1_101_7_3)

private def sum_1_101_8_2 : sumTree 1 101 8 512 = 2728 := by
  exact congrArg₂ Nat.add (sum_1_101_7_4) (sum_1_101_7_5)

private def sum_1_101_8_3 : sumTree 1 101 8 768 = 1330 := by
  exact congrArg₂ Nat.add (sum_1_101_7_6) (sum_1_101_7_7)

private def sum_1_101_9_0 : sumTree 1 101 9 0 = 3808713 := by
  exact congrArg₂ Nat.add (sum_1_101_8_0) (sum_1_101_8_1)

private def sum_1_101_9_1 : sumTree 1 101 9 512 = 4058 := by
  exact congrArg₂ Nat.add (sum_1_101_8_2) (sum_1_101_8_3)

private def sum_1_101_10_0 : sumTree 1 101 10 0 = 3812771 := by
  exact congrArg₂ Nat.add (sum_1_101_9_0) (sum_1_101_9_1)

private theorem cap_1_101 : roundedSum 1 101 1024 = 3812771 :=
  (rounded_eq_tree 1 101).trans sum_1_101_10_0

private def sub_2_34_0 : sumTree 2 34 6 0 = 2809928 := by decide +kernel

private def sub_2_34_1 : sumTree 2 34 6 64 = 41920 := by decide +kernel

private def sub_2_34_2 : sumTree 2 34 6 128 = 13663 := by decide +kernel

private def sub_2_34_3 : sumTree 2 34 6 192 = 6767 := by decide +kernel

private def sub_2_34_4 : sumTree 2 34 6 256 = 4044 := by decide +kernel

private def sub_2_34_5 : sumTree 2 34 6 320 = 2695 := by decide +kernel

private def sub_2_34_6 : sumTree 2 34 6 384 = 1927 := by decide +kernel

private def sub_2_34_7 : sumTree 2 34 6 448 = 1450 := by decide +kernel

private def sub_2_34_8 : sumTree 2 34 6 512 = 1133 := by decide +kernel

private def sub_2_34_9 : sumTree 2 34 6 576 = 911 := by decide +kernel

private def sub_2_34_10 : sumTree 2 34 6 640 = 752 := by decide +kernel

private def sub_2_34_11 : sumTree 2 34 6 704 = 628 := by decide +kernel

private def sub_2_34_12 : sumTree 2 34 6 768 = 539 := by decide +kernel

private def sub_2_34_13 : sumTree 2 34 6 832 = 465 := by decide +kernel

private def sub_2_34_14 : sumTree 2 34 6 896 = 405 := by decide +kernel

private def sub_2_34_15 : sumTree 2 34 6 960 = 364 := by decide +kernel

private def sum_2_34_7_0 : sumTree 2 34 7 0 = 2851848 := by
  exact congrArg₂ Nat.add (sub_2_34_0) (sub_2_34_1)

private def sum_2_34_7_1 : sumTree 2 34 7 128 = 20430 := by
  exact congrArg₂ Nat.add (sub_2_34_2) (sub_2_34_3)

private def sum_2_34_7_2 : sumTree 2 34 7 256 = 6739 := by
  exact congrArg₂ Nat.add (sub_2_34_4) (sub_2_34_5)

private def sum_2_34_7_3 : sumTree 2 34 7 384 = 3377 := by
  exact congrArg₂ Nat.add (sub_2_34_6) (sub_2_34_7)

private def sum_2_34_7_4 : sumTree 2 34 7 512 = 2044 := by
  exact congrArg₂ Nat.add (sub_2_34_8) (sub_2_34_9)

private def sum_2_34_7_5 : sumTree 2 34 7 640 = 1380 := by
  exact congrArg₂ Nat.add (sub_2_34_10) (sub_2_34_11)

private def sum_2_34_7_6 : sumTree 2 34 7 768 = 1004 := by
  exact congrArg₂ Nat.add (sub_2_34_12) (sub_2_34_13)

private def sum_2_34_7_7 : sumTree 2 34 7 896 = 769 := by
  exact congrArg₂ Nat.add (sub_2_34_14) (sub_2_34_15)

private def sum_2_34_8_0 : sumTree 2 34 8 0 = 2872278 := by
  exact congrArg₂ Nat.add (sum_2_34_7_0) (sum_2_34_7_1)

private def sum_2_34_8_1 : sumTree 2 34 8 256 = 10116 := by
  exact congrArg₂ Nat.add (sum_2_34_7_2) (sum_2_34_7_3)

private def sum_2_34_8_2 : sumTree 2 34 8 512 = 3424 := by
  exact congrArg₂ Nat.add (sum_2_34_7_4) (sum_2_34_7_5)

private def sum_2_34_8_3 : sumTree 2 34 8 768 = 1773 := by
  exact congrArg₂ Nat.add (sum_2_34_7_6) (sum_2_34_7_7)

private def sum_2_34_9_0 : sumTree 2 34 9 0 = 2882394 := by
  exact congrArg₂ Nat.add (sum_2_34_8_0) (sum_2_34_8_1)

private def sum_2_34_9_1 : sumTree 2 34 9 512 = 5197 := by
  exact congrArg₂ Nat.add (sum_2_34_8_2) (sum_2_34_8_3)

private def sum_2_34_10_0 : sumTree 2 34 10 0 = 2887591 := by
  exact congrArg₂ Nat.add (sum_2_34_9_0) (sum_2_34_9_1)

private theorem cap_2_34 : roundedSum 2 34 1024 = 2887591 :=
  (rounded_eq_tree 2 34).trans sum_2_34_10_0

private def sub_2_63_0 : sumTree 2 63 6 0 = 3291803 := by decide +kernel

private def sub_2_63_1 : sumTree 2 63 6 64 = 54646 := by decide +kernel

private def sub_2_63_2 : sumTree 2 63 6 128 = 16304 := by decide +kernel

private def sub_2_63_3 : sumTree 2 63 6 192 = 7725 := by decide +kernel

private def sub_2_63_4 : sumTree 2 63 6 256 = 4500 := by decide +kernel

private def sub_2_63_5 : sumTree 2 63 6 320 = 2943 := by decide +kernel

private def sub_2_63_6 : sumTree 2 63 6 384 = 2081 := by decide +kernel

private def sub_2_63_7 : sumTree 2 63 6 448 = 1549 := by decide +kernel

private def sub_2_63_8 : sumTree 2 63 6 512 = 1202 := by decide +kernel

private def sub_2_63_9 : sumTree 2 63 6 576 = 962 := by decide +kernel

private def sub_2_63_10 : sumTree 2 63 6 640 = 785 := by decide +kernel

private def sub_2_63_11 : sumTree 2 63 6 704 = 661 := by decide +kernel

private def sub_2_63_12 : sumTree 2 63 6 768 = 555 := by decide +kernel

private def sub_2_63_13 : sumTree 2 63 6 832 = 482 := by decide +kernel

private def sub_2_63_14 : sumTree 2 63 6 896 = 422 := by decide +kernel

private def sub_2_63_15 : sumTree 2 63 6 960 = 381 := by decide +kernel

private def sum_2_63_7_0 : sumTree 2 63 7 0 = 3346449 := by
  exact congrArg₂ Nat.add (sub_2_63_0) (sub_2_63_1)

private def sum_2_63_7_1 : sumTree 2 63 7 128 = 24029 := by
  exact congrArg₂ Nat.add (sub_2_63_2) (sub_2_63_3)

private def sum_2_63_7_2 : sumTree 2 63 7 256 = 7443 := by
  exact congrArg₂ Nat.add (sub_2_63_4) (sub_2_63_5)

private def sum_2_63_7_3 : sumTree 2 63 7 384 = 3630 := by
  exact congrArg₂ Nat.add (sub_2_63_6) (sub_2_63_7)

private def sum_2_63_7_4 : sumTree 2 63 7 512 = 2164 := by
  exact congrArg₂ Nat.add (sub_2_63_8) (sub_2_63_9)

private def sum_2_63_7_5 : sumTree 2 63 7 640 = 1446 := by
  exact congrArg₂ Nat.add (sub_2_63_10) (sub_2_63_11)

private def sum_2_63_7_6 : sumTree 2 63 7 768 = 1037 := by
  exact congrArg₂ Nat.add (sub_2_63_12) (sub_2_63_13)

private def sum_2_63_7_7 : sumTree 2 63 7 896 = 803 := by
  exact congrArg₂ Nat.add (sub_2_63_14) (sub_2_63_15)

private def sum_2_63_8_0 : sumTree 2 63 8 0 = 3370478 := by
  exact congrArg₂ Nat.add (sum_2_63_7_0) (sum_2_63_7_1)

private def sum_2_63_8_1 : sumTree 2 63 8 256 = 11073 := by
  exact congrArg₂ Nat.add (sum_2_63_7_2) (sum_2_63_7_3)

private def sum_2_63_8_2 : sumTree 2 63 8 512 = 3610 := by
  exact congrArg₂ Nat.add (sum_2_63_7_4) (sum_2_63_7_5)

private def sum_2_63_8_3 : sumTree 2 63 8 768 = 1840 := by
  exact congrArg₂ Nat.add (sum_2_63_7_6) (sum_2_63_7_7)

private def sum_2_63_9_0 : sumTree 2 63 9 0 = 3381551 := by
  exact congrArg₂ Nat.add (sum_2_63_8_0) (sum_2_63_8_1)

private def sum_2_63_9_1 : sumTree 2 63 9 512 = 5450 := by
  exact congrArg₂ Nat.add (sum_2_63_8_2) (sum_2_63_8_3)

private def sum_2_63_10_0 : sumTree 2 63 10 0 = 3387001 := by
  exact congrArg₂ Nat.add (sum_2_63_9_0) (sum_2_63_9_1)

private theorem cap_2_63 : roundedSum 2 63 1024 = 3387001 :=
  (rounded_eq_tree 2 63).trans sum_2_63_10_0

private def sub_2_95_0 : sumTree 2 95 6 0 = 3641010 := by decide +kernel

private def sub_2_95_1 : sumTree 2 95 6 64 = 76160 := by decide +kernel

private def sub_2_95_2 : sumTree 2 95 6 128 = 20960 := by decide +kernel

private def sub_2_95_3 : sumTree 2 95 6 192 = 9444 := by decide +kernel

private def sub_2_95_4 : sumTree 2 95 6 256 = 5310 := by decide +kernel

private def sub_2_95_5 : sumTree 2 95 6 320 = 3391 := by decide +kernel

private def sub_2_95_6 : sumTree 2 95 6 384 = 2351 := by decide +kernel

private def sub_2_95_7 : sumTree 2 95 6 448 = 1728 := by decide +kernel

private def sub_2_95_8 : sumTree 2 95 6 512 = 1323 := by decide +kernel

private def sub_2_95_9 : sumTree 2 95 6 576 = 1049 := by decide +kernel

private def sub_2_95_10 : sumTree 2 95 6 640 = 851 := by decide +kernel

private def sub_2_95_11 : sumTree 2 95 6 704 = 707 := by decide +kernel

private def sub_2_95_12 : sumTree 2 95 6 768 = 601 := by decide +kernel

private def sub_2_95_13 : sumTree 2 95 6 832 = 515 := by decide +kernel

private def sub_2_95_14 : sumTree 2 95 6 896 = 448 := by decide +kernel

private def sub_2_95_15 : sumTree 2 95 6 960 = 385 := by decide +kernel

private def sum_2_95_7_0 : sumTree 2 95 7 0 = 3717170 := by
  exact congrArg₂ Nat.add (sub_2_95_0) (sub_2_95_1)

private def sum_2_95_7_1 : sumTree 2 95 7 128 = 30404 := by
  exact congrArg₂ Nat.add (sub_2_95_2) (sub_2_95_3)

private def sum_2_95_7_2 : sumTree 2 95 7 256 = 8701 := by
  exact congrArg₂ Nat.add (sub_2_95_4) (sub_2_95_5)

private def sum_2_95_7_3 : sumTree 2 95 7 384 = 4079 := by
  exact congrArg₂ Nat.add (sub_2_95_6) (sub_2_95_7)

private def sum_2_95_7_4 : sumTree 2 95 7 512 = 2372 := by
  exact congrArg₂ Nat.add (sub_2_95_8) (sub_2_95_9)

private def sum_2_95_7_5 : sumTree 2 95 7 640 = 1558 := by
  exact congrArg₂ Nat.add (sub_2_95_10) (sub_2_95_11)

private def sum_2_95_7_6 : sumTree 2 95 7 768 = 1116 := by
  exact congrArg₂ Nat.add (sub_2_95_12) (sub_2_95_13)

private def sum_2_95_7_7 : sumTree 2 95 7 896 = 833 := by
  exact congrArg₂ Nat.add (sub_2_95_14) (sub_2_95_15)

private def sum_2_95_8_0 : sumTree 2 95 8 0 = 3747574 := by
  exact congrArg₂ Nat.add (sum_2_95_7_0) (sum_2_95_7_1)

private def sum_2_95_8_1 : sumTree 2 95 8 256 = 12780 := by
  exact congrArg₂ Nat.add (sum_2_95_7_2) (sum_2_95_7_3)

private def sum_2_95_8_2 : sumTree 2 95 8 512 = 3930 := by
  exact congrArg₂ Nat.add (sum_2_95_7_4) (sum_2_95_7_5)

private def sum_2_95_8_3 : sumTree 2 95 8 768 = 1949 := by
  exact congrArg₂ Nat.add (sum_2_95_7_6) (sum_2_95_7_7)

private def sum_2_95_9_0 : sumTree 2 95 9 0 = 3760354 := by
  exact congrArg₂ Nat.add (sum_2_95_8_0) (sum_2_95_8_1)

private def sum_2_95_9_1 : sumTree 2 95 9 512 = 5879 := by
  exact congrArg₂ Nat.add (sum_2_95_8_2) (sum_2_95_8_3)

private def sum_2_95_10_0 : sumTree 2 95 10 0 = 3766233 := by
  exact congrArg₂ Nat.add (sum_2_95_9_0) (sum_2_95_9_1)

private theorem cap_2_95 : roundedSum 2 95 1024 = 3766233 :=
  (rounded_eq_tree 2 95).trans sum_2_95_10_0

private def sub_3_47_0 : sumTree 3 47 6 0 = 3095537 := by decide +kernel

private def sub_3_47_1 : sumTree 3 47 6 64 = 59600 := by decide +kernel

private def sub_3_47_2 : sumTree 3 47 6 128 = 19372 := by decide +kernel

private def sub_3_47_3 : sumTree 3 47 6 192 = 9566 := by decide +kernel

private def sub_3_47_4 : sumTree 3 47 6 256 = 5702 := by decide +kernel

private def sub_3_47_5 : sumTree 3 47 6 320 = 3790 := by decide +kernel

private def sub_3_47_6 : sumTree 3 47 6 384 = 2705 := by decide +kernel

private def sub_3_47_7 : sumTree 3 47 6 448 = 2030 := by decide +kernel

private def sub_3_47_8 : sumTree 3 47 6 512 = 1582 := by decide +kernel

private def sub_3_47_9 : sumTree 3 47 6 576 = 1269 := by decide +kernel

private def sub_3_47_10 : sumTree 3 47 6 640 = 1043 := by decide +kernel

private def sub_3_47_11 : sumTree 3 47 6 704 = 876 := by decide +kernel

private def sub_3_47_12 : sumTree 3 47 6 768 = 740 := by decide +kernel

private def sub_3_47_13 : sumTree 3 47 6 832 = 642 := by decide +kernel

private def sub_3_47_14 : sumTree 3 47 6 896 = 557 := by decide +kernel

private def sub_3_47_15 : sumTree 3 47 6 960 = 494 := by decide +kernel

private def sum_3_47_7_0 : sumTree 3 47 7 0 = 3155137 := by
  exact congrArg₂ Nat.add (sub_3_47_0) (sub_3_47_1)

private def sum_3_47_7_1 : sumTree 3 47 7 128 = 28938 := by
  exact congrArg₂ Nat.add (sub_3_47_2) (sub_3_47_3)

private def sum_3_47_7_2 : sumTree 3 47 7 256 = 9492 := by
  exact congrArg₂ Nat.add (sub_3_47_4) (sub_3_47_5)

private def sum_3_47_7_3 : sumTree 3 47 7 384 = 4735 := by
  exact congrArg₂ Nat.add (sub_3_47_6) (sub_3_47_7)

private def sum_3_47_7_4 : sumTree 3 47 7 512 = 2851 := by
  exact congrArg₂ Nat.add (sub_3_47_8) (sub_3_47_9)

private def sum_3_47_7_5 : sumTree 3 47 7 640 = 1919 := by
  exact congrArg₂ Nat.add (sub_3_47_10) (sub_3_47_11)

private def sum_3_47_7_6 : sumTree 3 47 7 768 = 1382 := by
  exact congrArg₂ Nat.add (sub_3_47_12) (sub_3_47_13)

private def sum_3_47_7_7 : sumTree 3 47 7 896 = 1051 := by
  exact congrArg₂ Nat.add (sub_3_47_14) (sub_3_47_15)

private def sum_3_47_8_0 : sumTree 3 47 8 0 = 3184075 := by
  exact congrArg₂ Nat.add (sum_3_47_7_0) (sum_3_47_7_1)

private def sum_3_47_8_1 : sumTree 3 47 8 256 = 14227 := by
  exact congrArg₂ Nat.add (sum_3_47_7_2) (sum_3_47_7_3)

private def sum_3_47_8_2 : sumTree 3 47 8 512 = 4770 := by
  exact congrArg₂ Nat.add (sum_3_47_7_4) (sum_3_47_7_5)

private def sum_3_47_8_3 : sumTree 3 47 8 768 = 2433 := by
  exact congrArg₂ Nat.add (sum_3_47_7_6) (sum_3_47_7_7)

private def sum_3_47_9_0 : sumTree 3 47 9 0 = 3198302 := by
  exact congrArg₂ Nat.add (sum_3_47_8_0) (sum_3_47_8_1)

private def sum_3_47_9_1 : sumTree 3 47 9 512 = 7203 := by
  exact congrArg₂ Nat.add (sum_3_47_8_2) (sum_3_47_8_3)

private def sum_3_47_10_0 : sumTree 3 47 10 0 = 3205505 := by
  exact congrArg₂ Nat.add (sum_3_47_9_0) (sum_3_47_9_1)

private theorem cap_3_47 : roundedSum 3 47 1024 = 3205505 :=
  (rounded_eq_tree 3 47).trans sum_3_47_10_0

private def sub_3_87_0 : sumTree 3 87 6 0 = 3565695 := by decide +kernel

private def sub_3_87_1 : sumTree 3 87 6 64 = 81546 := by decide +kernel

private def sub_3_87_2 : sumTree 3 87 6 128 = 24168 := by decide +kernel

private def sub_3_87_3 : sumTree 3 87 6 192 = 11339 := by decide +kernel

private def sub_3_87_4 : sumTree 3 87 6 256 = 6545 := by decide +kernel

private def sub_3_87_5 : sumTree 3 87 6 320 = 4256 := by decide +kernel

private def sub_3_87_6 : sumTree 3 87 6 384 = 2988 := by decide +kernel

private def sub_3_87_7 : sumTree 3 87 6 448 = 2216 := by decide +kernel

private def sub_3_87_8 : sumTree 3 87 6 512 = 1712 := by decide +kernel

private def sub_3_87_9 : sumTree 3 87 6 576 = 1361 := by decide +kernel

private def sub_3_87_10 : sumTree 3 87 6 640 = 1112 := by decide +kernel

private def sub_3_87_11 : sumTree 3 87 6 704 = 925 := by decide +kernel

private def sub_3_87_12 : sumTree 3 87 6 768 = 784 := by decide +kernel

private def sub_3_87_13 : sumTree 3 87 6 832 = 672 := by decide +kernel

private def sub_3_87_14 : sumTree 3 87 6 896 = 590 := by decide +kernel

private def sub_3_87_15 : sumTree 3 87 6 960 = 515 := by decide +kernel

private def sum_3_87_7_0 : sumTree 3 87 7 0 = 3647241 := by
  exact congrArg₂ Nat.add (sub_3_87_0) (sub_3_87_1)

private def sum_3_87_7_1 : sumTree 3 87 7 128 = 35507 := by
  exact congrArg₂ Nat.add (sub_3_87_2) (sub_3_87_3)

private def sum_3_87_7_2 : sumTree 3 87 7 256 = 10801 := by
  exact congrArg₂ Nat.add (sub_3_87_4) (sub_3_87_5)

private def sum_3_87_7_3 : sumTree 3 87 7 384 = 5204 := by
  exact congrArg₂ Nat.add (sub_3_87_6) (sub_3_87_7)

private def sum_3_87_7_4 : sumTree 3 87 7 512 = 3073 := by
  exact congrArg₂ Nat.add (sub_3_87_8) (sub_3_87_9)

private def sum_3_87_7_5 : sumTree 3 87 7 640 = 2037 := by
  exact congrArg₂ Nat.add (sub_3_87_10) (sub_3_87_11)

private def sum_3_87_7_6 : sumTree 3 87 7 768 = 1456 := by
  exact congrArg₂ Nat.add (sub_3_87_12) (sub_3_87_13)

private def sum_3_87_7_7 : sumTree 3 87 7 896 = 1105 := by
  exact congrArg₂ Nat.add (sub_3_87_14) (sub_3_87_15)

private def sum_3_87_8_0 : sumTree 3 87 8 0 = 3682748 := by
  exact congrArg₂ Nat.add (sum_3_87_7_0) (sum_3_87_7_1)

private def sum_3_87_8_1 : sumTree 3 87 8 256 = 16005 := by
  exact congrArg₂ Nat.add (sum_3_87_7_2) (sum_3_87_7_3)

private def sum_3_87_8_2 : sumTree 3 87 8 512 = 5110 := by
  exact congrArg₂ Nat.add (sum_3_87_7_4) (sum_3_87_7_5)

private def sum_3_87_8_3 : sumTree 3 87 8 768 = 2561 := by
  exact congrArg₂ Nat.add (sum_3_87_7_6) (sum_3_87_7_7)

private def sum_3_87_9_0 : sumTree 3 87 9 0 = 3698753 := by
  exact congrArg₂ Nat.add (sum_3_87_8_0) (sum_3_87_8_1)

private def sum_3_87_9_1 : sumTree 3 87 9 512 = 7671 := by
  exact congrArg₂ Nat.add (sum_3_87_8_2) (sum_3_87_8_3)

private def sum_3_87_10_0 : sumTree 3 87 10 0 = 3706424 := by
  exact congrArg₂ Nat.add (sum_3_87_9_0) (sum_3_87_9_1)

private theorem cap_3_87 : roundedSum 3 87 1024 = 3706424 :=
  (rounded_eq_tree 3 87).trans sum_3_87_10_0

private theorem caps_bound (m : Fin 3) (k : ℕ) (hk : k ≤ gridCount (m.val+1)) : roundedSum (m.val+1) k 1024 ≤ caps m k := by
  fin_cases m
  · norm_num [gridCount] at hk
    change roundedSum 1 k 1024 ≤ _
    by_cases h32 : k ≤ 32
    · simpa [caps, h32] using (roundedSum_mono 1 1024 h32).trans_eq cap_1_32
    ·
      by_cases h84 : k ≤ 84
      · simpa [caps, h32, h84] using (roundedSum_mono 1 1024 h84).trans_eq cap_1_84
      ·
        simpa [caps, h32, h84] using (roundedSum_mono 1 1024 hk).trans_eq cap_1_101
  · norm_num [gridCount] at hk
    change roundedSum 2 k 1024 ≤ _
    by_cases h34 : k ≤ 34
    · simpa [caps, h34] using (roundedSum_mono 2 1024 h34).trans_eq cap_2_34
    ·
      by_cases h63 : k ≤ 63
      · simpa [caps, h34, h63] using (roundedSum_mono 2 1024 h63).trans_eq cap_2_63
      ·
        simpa [caps, h34, h63] using (roundedSum_mono 2 1024 hk).trans_eq cap_2_95
  · norm_num [gridCount] at hk
    change roundedSum 3 k 1024 ≤ _
    by_cases h47 : k ≤ 47
    · simpa [caps, h47] using (roundedSum_mono 3 1024 h47).trans_eq cap_3_47
    ·
      simpa [caps, h47] using (roundedSum_mono 3 1024 hk).trans_eq cap_3_87

private instance (m : Fin 3) (k : ℕ) : Decidable (easyPass m k) := by unfold easyPass; infer_instance

private def checkEight (m : Fin 3) (b : ℕ) : Bool :=
  (List.range 8).all fun r =>
    if 8*b+r ≤ gridCount (m.val+1) then decide (easyPass m (8*b+r)) else true

private theorem getBlock {m : Fin 3} {k b : ℕ} (hk : k≤gridCount (m.val+1))
    (hb : b=k/8) (h : checkEight m b = true) : easyPass m k := by
  rw [checkEight,List.all_eq_true] at h
  have hh := h (k%8) (List.mem_range.mpr (Nat.mod_lt k (by decide)))
  have hform : 8*b+k%8=k := by omega
  rw [hform,if_pos hk] at hh
  exact of_decide_eq_true hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def checkMode0 (b : Fin 13) : checkEight 0 b.val = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def checkMode1 (b : Fin 12) : checkEight 1 b.val = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def checkMode2 (b : Fin 11) : checkEight 2 b.val = true := by
  fin_cases b <;> decide +kernel

private theorem checked_easy (m : Fin 3) (k : ℕ) (hk : k≤gridCount (m.val+1)) : easyPass m k := by
  fin_cases m
  · apply getBlock hk (b := k/8) rfl
    have hb : k / 8 < 13 := by norm_num [gridCount] at hk; omega
    exact checkMode0 ⟨k/8,hb⟩
  · apply getBlock hk (b := k/8) rfl
    have hb : k / 8 < 12 := by norm_num [gridCount] at hk; omega
    exact checkMode1 ⟨k/8,hb⟩
  · apply getBlock hk (b := k/8) rfl
    have hb : k / 8 < 11 := by norm_num [gridCount] at hk; omega
    exact checkMode2 ⟨k/8,hb⟩

theorem checked_grid (m : Fin 3) (k : ℕ) (hk : k≤gridCount (m.val+1)) : passes m k :=
  passes_of_easy m k (caps_bound m k hk) (checked_easy m k hk)

end A263979GridArithmetic
end

/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

/- PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries -/
section

section

open Filter Topology Finset Nat

namespace Complex

/-- The norm of `(n : ℂ) + 1` is `n + 1`. -/
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring

/-- The partial sums of the series `∑ 1 / (m + 1)` are the harmonic numbers. -/
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl

/-- The summand of the digamma series, in closed form. -/
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring

/-- The Weierstrass bound for the digamma series summand on a bounded substrip of the
right half-plane. -/
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf

/-- Summability of the comparison series `∑ 1 / (m + 1) ^ 2`. -/
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring

/-- A summable telescoping series whose terms tend to zero sums to its first term. -/
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    have he : ∀ n, ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
      fun n => Finset.sum_range_sub' a n
    simp only [he]
    simpa using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2

/-- The tail of the series `∑ 1 / (m + 1) ^ 2` past `N` is at most `1 / N`. -/
lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + N := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  set u : ℕ → ℝ := fun i => ((i : ℝ) + N)⁻¹ with hu_def
  have h0 : Tendsto u atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hdiff : ∀ i : ℕ, u i - u (i + 1) = (((i : ℝ) + N) * ((i : ℝ) + 1 + N))⁻¹ := by
    intro i
    simp only [hu_def]
    have h1 : ((i : ℝ) + N) ≠ 0 := (hpos i).ne'
    have h2 : ((i : ℝ) + 1 + N) ≠ 0 := by
      have := hpos i
      intro h
      linarith
    push_cast
    rw [inv_sub_inv h1 h2]
    have e1 : (i : ℝ) + 1 + N - ((i : ℝ) + N) = 1 := by ring
    rw [e1, one_div]
  have hsumu : Summable (fun i : ℕ => u i - u (i + 1)) := by
    apply Summable.of_nonneg_of_le (f := fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) ?_ ?_
      summable_one_div_natCast_add_one_sq
    · intro i
      rw [hdiff i]
      positivity
    · intro i
      rw [hdiff i, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  have htel := hasSum_sub_succ_of_tendsto_zero h0 hsumu
  have hu0 : u 0 = (N : ℝ)⁻¹ := by
    simp only [hu_def]
    norm_num
  have hsumL : Summable (fun i : ℕ => 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq
  have hcomp : ∀ i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ u i - u (i + 1) := by
    intro i
    rw [hdiff i, ← one_div]
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 : (0 : ℝ) < ((i : ℝ) + N) * ((i : ℝ) + 1 + N) := by
      have := hpos i
      nlinarith
    push_cast
    apply one_div_le_one_div_of_le h4
    nlinarith
  calc ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2
      ≤ ∑' i : ℕ, (u i - u (i + 1)) := hsumL.tsum_le_tsum hcomp htel.summable
    _ = u 0 := htel.tsum_eq
    _ = (N : ℝ)⁻¹ := hu0

/-- The sequence of approximations to a logarithm of `Gamma z`, the complex analogue of
`Real.BohrMollerup.logGammaSeq`. For `0 < z.re` it converges to a logarithm of `Gamma z`,
and its derivative sequence converges, uniformly on bounded substrips of the half-plane,
to `digamma z`. -/
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)

/-- The increment of `logGammaSeq` in closed form. -/
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring

/-- For `0 < z.re`, the sequence `logGammaSeq z` is Cauchy. -/
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring

/-- On the right half-plane, `exp (logGammaSeq z n) = GammaSeq z n` for `n ≠ 0`. -/
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)

/-- The digamma series on the right half-plane. -/
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  -- the Weierstrass majorant
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  -- uniform convergence of the partial sums of the packet series
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  -- the constant part tends to `-γ`
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  -- assemble: the derivative sequence converges uniformly on `s`
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  -- the derivatives of `logGammaSeq`
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  -- pointwise convergence to the limit function
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  -- differentiate the limit
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  -- identify the exponential of the limit with `Gamma`
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ := by
    have hexp := hkey.cexp
    rw [hEq z₀ hz₀s] at hexp
    exact hexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hz₀
    simp only [neg_re, natCast_re] at hz₀
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv, mul_div_cancel_left₀ _ (Gamma_ne_zero hne)]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  have ht : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      = digamma z₀ + Real.eulerMascheroniConstant := by
    rw [hdig]
    ring
  exact ht ▸ hsm.hasSum

end Complex
end

/- GaussianDigammaEstimate -/
section

namespace A263979Hecke

/-- The real summand can be evaluated in rational arithmetic on the zero grid. -/
noncomputable def digammaRealTerm (a t : ℝ) (m : ℕ) : ℝ :=
  1/((m:ℝ)+1) - (a+m)/((a+m)^2+t^2)

private theorem re_complexTerm (a t : ℝ) (m : ℕ) :
    (((m:ℂ)+1)⁻¹-((⟨a,t⟩:ℂ)+m)⁻¹).re = digammaRealTerm a t m := by
  have hm : ((m:ℂ)+1)⁻¹ = ((((m:ℝ)+1)⁻¹:ℝ):ℂ) := by simp
  rw [Complex.sub_re,hm,Complex.ofReal_re,Complex.inv_re,Complex.normSq_apply]
  simp [digammaRealTerm,Complex.add_re,Complex.add_im,pow_two,one_div]

theorem digamma_real_series (a t : ℝ) (ha : 0 < a) :
    HasSum (digammaRealTerm a t) ((Complex.digamma ⟨a,t⟩).re+Real.eulerMascheroniConstant) := by
  have h := Complex.reCLM.hasSum (Complex.hasSum_digamma_of_re_pos (z₀ := ⟨a,t⟩) ha)
  change HasSum (fun m : ℕ => (((m:ℂ)+1)⁻¹-((⟨a,t⟩:ℂ)+m)⁻¹).re) _ at h
  simpa only [re_complexTerm,Complex.reCLM_apply,Complex.add_re,Complex.ofReal_re] using h

/-- All omitted terms are nonnegative when a ≥ 1. -/
theorem digammaRealTerm_nonneg (a t : ℝ) (ha : 1 ≤ a) (m : ℕ) :
    0 ≤ digammaRealTerm a t m := by
  have h₁ : 0 < a+(m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h₂ : 0 < (a+(m:ℝ))^2+t^2 := by positivity
  unfold digammaRealTerm
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ h₂ (by positivity)]
  nlinarith only [mul_nonneg h₁.le (sub_nonneg.mpr ha),sq_nonneg t]

/-- Direction and size of the error after the first N rational terms.
The bound is uniform for negative and positive ordinates. -/
theorem digamma_real_truncate (a t : ℝ) (ha : 1 ≤ a) (N : ℕ) (hN : 1 ≤ N) :
    let error := (Complex.digamma ⟨a,t⟩).re -
      (-Real.eulerMascheroniConstant+∑ m ∈ Finset.range N, digammaRealTerm a t m)
    0 ≤ error ∧ error ≤ (a+|t|+1)/(N:ℝ) := by
  let g := digammaRealTerm a t
  let R := a+|t|
  have h := digamma_real_series a t (by linarith)
  have hsplit := h.summable.sum_add_tsum_nat_add N
  rw [h.tsum_eq] at hsplit
  have he : (Complex.digamma ⟨a,t⟩).re -
      (-Real.eulerMascheroniConstant+∑ m ∈ Finset.range N, g m) = ∑' i : ℕ, g (i+N) := by
    change (∑ m ∈ Finset.range N, g m) + (∑' i : ℕ, g (i+N)) = _ at hsplit
    linarith only [hsplit]
  dsimp only
  rw [he]
  refine ⟨tsum_nonneg (fun i => digammaRealTerm_nonneg a t ha (i+N)),?_⟩
  have hR : ‖(⟨a,t⟩:ℂ)‖ ≤ R := by
    simpa only [R,abs_of_nonneg (by linarith : 0 ≤ a)] using Complex.norm_le_abs_re_add_abs_im (⟨a,t⟩:ℂ)
  have hcmp (m : ℕ) : g m ≤ (R+1)*(1/((m:ℝ)+1)^2) := by
    dsimp only [g]
    rw [← re_complexTerm]
    apply (Complex.re_le_norm _).trans
    simpa only [one_mul,mul_one_div] using
      Complex.norm_inv_add_one_sub_inv_le (by norm_num : (0:ℝ)<1) le_rfl ha hR m
  have htail := (summable_nat_add_iff N).mpr Complex.summable_one_div_natCast_add_one_sq
  have hgtail := (summable_nat_add_iff N).mpr h.summable
  calc
    _ ≤ ∑' i : ℕ, (R+1)*(1/(((i+N:ℕ):ℝ)+1)^2) :=
      hgtail.tsum_le_tsum (fun i => hcmp (i+N)) (htail.mul_left _)
    _ = (R+1)*∑' i : ℕ, 1/(((i+N:ℕ):ℝ)+1)^2 := tsum_mul_left
    _ ≤ (R+1)*(N:ℝ)⁻¹ := mul_le_mul_of_nonneg_left
      (Complex.tsum_one_div_natCast_add_add_one_sq_le hN) (by dsimp [R]; linarith [abs_nonneg t])
    _ = _ := by rw [div_eq_mul_inv]

end A263979Hecke
end

/- GaussianEulerTruncation -/
section

namespace A263979Hecke

open Finset Complex
open scoped ComplexConjugate
noncomputable section

private def tailPrimitive (x : ℝ) := (Real.log x+1)/x
private def logOverSquare (x : ℝ) := Real.log x / x^2

/-- Discrete integral estimate, with the primitive retained explicitly to telescope. -/
private theorem primitive_step {x : ℝ} (hx : 3≤x) :
    logOverSquare (x+1) ≤ tailPrimitive x - tailPrimitive (x+1) := by
  have hxp : 0<x := by linarith
  have hyp : 0<x+1 := by linarith
  have hxlog : 1≤Real.log x := (Real.le_log_iff_exp_le hxp).mpr (Real.exp_one_lt_three.le.trans hx)
  have hinc := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [Real.log_div hyp.ne' hxp.ne'] at hinc
  have hi : x*(Real.log (x+1)-Real.log x) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hinc hxp.le
    field_simp at hh
    nlinarith
  unfold logOverSquare tailPrimitive
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hi (show 0≤x+2 by linarith)]

private theorem primitive_range (B L : ℕ) (hB : 3≤B) :
    (∑ k ∈ range L, logOverSquare (B+k+1)) ≤ tailPrimitive B - tailPrimitive (B+L) := by
  induction L with
  | zero => simp
  | succ k hk =>
    rw [sum_range_succ]
    have hh := primitive_step (x:=(B:ℝ)+k) (by exact_mod_cast (by omega : 3≤B+k))
    push_cast
    simpa only [←add_assoc] using (add_le_add hk hh).trans_eq (by ring)

private theorem tail_primitive_nonneg {x : ℝ} (hx : 1≤x) : 0≤tailPrimitive x := by
  exact div_nonneg (by linarith [Real.log_nonneg hx]) (by linarith)

private theorem tail_finite_bound (B : ℕ) (hB : 3≤B) (S : Finset ℕ) :
    (∑ k ∈ S, logOverSquare (B+k+1)) ≤ tailPrimitive B := by
  obtain ⟨L,hL⟩ := S.bddAbove
  have hs : S ⊆ range (L+1) := fun i hi => mem_range.mpr (by have := hL hi; omega)
  calc
    _ ≤ ∑ k ∈ range (L+1), logOverSquare (B+k+1) := sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1≤B+i+1))) (sq_nonneg _))
    _ ≤ tailPrimitive B - tailPrimitive (B+(L+1)) := by simpa only [Nat.cast_add,Nat.cast_one] using primitive_range B (L+1) hB
    _ ≤ _ := sub_le_self _ (tail_primitive_nonneg (by exact_mod_cast (by omega : 1≤B+(L+1))))

private theorem fraction_norm_le {w : ℂ} {r : ℝ} (h : ‖w‖ ≤ r) (hr : r<1) :
    ‖localFraction w‖ ≤ r / (1-r) := by
  have hd : 1-r ≤ ‖1-w‖ := by
    have := norm_sub_norm_le (1:ℂ) w
    simpa using (by linarith [norm_one (α:=ℂ)] : 1-r ≤ ‖1-w‖)
  unfold localFraction
  rw [norm_div]
  exact div_le_div₀ (le_trans (norm_nonneg _) h) h (by linarith) hd

/-- Uniform bound at the line of evaluation, valid for every ordinate and infinity type. -/
theorem norm_rationalEulerRow_two (j : ℕ) {s : ℂ} (hs : s.re=2) (p : Nat.Primes)
    (hp : 16≤p.val) : ‖rationalEulerRow j s p‖ ≤ (201/100:ℝ)*logOverSquare p.val := by
  let x : ℝ := p.val
  let w := (p.val:ℂ)^(-s)
  have hx : 16 ≤ x := by change (16:ℝ) ≤ p.val; exact_mod_cast hp
  have hxp : 0 < x := by linarith
  have hx2 : 256 ≤ x^2 := by nlinarith [sq_nonneg (x-16)]
  have hw : ‖w‖ = 1/x^2 := by
    rw [show w=(p.val:ℂ)^(-s) from rfl,Complex.norm_natCast_cpow_of_pos p.2.pos,Complex.neg_re,hs,
      Real.rpow_neg (by positivity)]
    norm_num [x,one_div]
  have hr : 1/x^2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlog : ‖Complex.log (p.val:ℂ)‖=Real.log x := by
    rw [←Complex.natCast_log,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith : 1≤x))]
  have hfrac {y : ℂ} (hy : ‖y‖ ≤ 1/x^2) : ‖localFraction y‖ ≤ (201/200:ℝ)/x^2 := by
    apply (fraction_norm_le hy hr).trans
    rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos hxp)]
    field_simp
    nlinarith
  have h2 : p.val ≠ 2 := by omega
  have hgap : ‖(if p.val=2 then localFraction (((-1:ℂ)^j)*w)
    else if p.val%4=1 then localFraction ((splitDirection p ^ j)*w) + localFraction (conj (splitDirection p ^ j)*w)
    else 2*localFraction (w^2))‖ ≤ 2*((201/200:ℝ)/x^2) := by
    rw [if_neg h2]
    by_cases h1 : p.val%4=1
    · have hα : ‖splitDirection p ^ j‖=1 := by
        rw [←splitIdeal_character p h1 j]
        exact norm_idealCharacter j (splitIdeal p h1 false).2.ne_zero
      rw [if_pos h1]
      apply (norm_add_le _ _).trans
      have hleft := hfrac (y:=splitDirection p ^ j *w) (by rw [norm_mul,hα,hw,one_mul])
      have hright := hfrac (y:=conj (splitDirection p ^ j) *w) (by rw [norm_mul,Complex.norm_conj,hα,hw,one_mul])
      linarith
    · rw [if_neg h1,norm_mul]
      norm_num
      apply hfrac
      rw [norm_pow,hw]
      nlinarith [mul_nonneg (show 0≤1/x^2 by positivity) (sub_nonneg.mpr hr.le)]
  change ‖Complex.log (p.val:ℂ) * _‖ ≤ _
  rw [norm_mul,hlog]
  apply (mul_le_mul_of_nonneg_left hgap (Real.log_nonneg (by linarith : 1≤x))).trans_eq
  change Real.log x * (2*(201/200 / x^2)) = (201/100)*(Real.log x / x^2)
  ring

def primesThrough (B : ℕ) : Finset Nat.Primes := (range (B+1)).subtype Nat.Prime

/-- Uniform error of the rational-prime truncation used in the zero-height audit.
All powers of primes p≤B are retained in their closed local factors. -/
theorem gaussianEulerTruncation (j B : ℕ) (hB : 16≤B) {s : ℂ} (hs : s.re=2) :
    ‖-logDeriv (latticeL j) s - ∑ p ∈ primesThrough B, rationalEulerRow j s p‖ ≤
      (201/100:ℝ)*(Real.log B+1)/B := by
  classical
  let F := rationalEulerRow j s
  let S := primesThrough B
  have hsum := hasSum_rationalEulerRow_logDeriv j (s:=s) (by linarith)
  change ‖-logDeriv (latticeL j) s - ∑ p ∈ S, F p‖ ≤ _
  rw [←hsum.tsum_eq,←hsum.summable.sum_add_tsum_subtype_compl S,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (hsum.summable.norm.subtype ((S:Set Nat.Primes)ᶜ))).trans
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro T
  let idx : ↥((S:Set Nat.Primes)ᶜ) → ℕ := fun p => p.val.val-B-1
  have hlarge (p : ↥((S:Set Nat.Primes)ᶜ)) : B < p.val.val := by
    have h := p.property
    change p.val ∉ primesThrough B at h
    by_contra! hn
    apply h
    exact Finset.mem_subtype.mpr (mem_range.mpr (by omega : p.val.val < B+1))
  have at_idx (p : ↥((S:Set Nat.Primes)ᶜ)) : B + idx p + 1 = p.val.val := by
    have := hlarge p
    dsimp [idx]
    omega
  have inject : Function.Injective idx := by
    intro a b hab
    exact Subtype.ext (Subtype.ext ((at_idx a).symm.trans ((congrArg (fun i => B+i+1) hab).trans (at_idx b))))
  let C : ℝ := 201/100
  calc
    _ ≤ ∑ p ∈ T, C * logOverSquare (B+(idx p)+1) := by
      apply sum_le_sum
      intro p _
      have he : (B:ℝ)+(idx p:ℝ)+1=p.val.val := by exact_mod_cast at_idx p
      rw [he]
      exact norm_rationalEulerRow_two j hs p.val (by have := hlarge p; omega)
    _ = C * ∑ k ∈ T.image idx, logOverSquare (B+k+1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => inject h),mul_sum]
      rfl
    _ ≤ C * tailPrimitive B := mul_le_mul_of_nonneg_left
      (tail_finite_bound B (by omega) _) (by norm_num [C])
    _ = _ := by unfold tailPrimitive C; ring

end
end A263979Hecke
end

/- GaussianZeroAuditBounds -/
section

namespace A263979Hecke

open Finset Complex
noncomputable section

/-- The finite Gauss sum for the real part of the digamma function, without its
constant term. At quarter-grid ordinates all arithmetic here is rational. -/
def gridDigammaSum (j N : ℕ) (t : ℚ) : ℚ :=
  ∑ m ∈ range N, (1/((m:ℚ)+1) -
    (2+2*(j:ℚ)+m)/((2+2*(j:ℚ)+m)^2+t^2))

private theorem gridDigammaSum_cast (j N : ℕ) (t : ℚ) :
    (gridDigammaSum j N t : ℝ) =
      ∑ m ∈ range N, digammaRealTerm (2+2*(j:ℝ)) t m := by
  simp [gridDigammaSum, digammaRealTerm]

/-- The sign is that of the positive logarithmic derivative -L'/L.
The numerical audit uses the negative of this sum. -/
def gridEulerSum (j B : ℕ) (t : ℝ) : ℝ :=
  (∑ p ∈ primesThrough B, rationalEulerRow j (⟨2,t⟩:ℂ) p).re

/-- A sum of individually rounded-down Euler rows gives a lower bound for
the finite prime sum; a verifier may instead enclose the whole sum at once. -/
theorem gridEulerSum_lower (j B : ℕ) (t : ℝ) (lower : Nat.Primes → ℚ)
    (h : ∀ p ∈ primesThrough B, (lower p : ℝ) ≤ (rationalEulerRow j ⟨2,t⟩ p).re) :
    ((∑ p ∈ primesThrough B, lower p : ℚ) : ℝ) ≤ gridEulerSum j B t := by
  simpa [gridEulerSum, Complex.re_sum] using Finset.sum_le_sum h

/-- Isolate the sign and error of the rational-prime truncation. -/
theorem audit_lattice_logDeriv_upper (j B : ℕ) (hB : 16 ≤ B) (t : ℝ) :
    (logDeriv (latticeL j) ⟨2,t⟩).re ≤
      -gridEulerSum j B t + (201/100:ℝ)*(Real.log B+1)/B := by
  have h := gaussianEulerTruncation j B hB (s := (⟨2,t⟩:ℂ)) rfl
  have hr := (Complex.re_le_norm
    (-(-logDeriv (latticeL j) ⟨2,t⟩ - ∑ p ∈ primesThrough B, rationalEulerRow j ⟨2,t⟩ p))).trans
    (by simpa only [norm_neg] using h)
  simp only [Complex.neg_re, Complex.sub_re, neg_sub] at hr
  unfold gridEulerSum
  linarith

private theorem audit_completed_re (j : ℕ) (hj : 0 < j) (t : ℝ) :
    (logDeriv (completedGaussian j) ⟨2,t⟩).re = -Real.log Real.pi +
        (digamma ⟨2+2*(j:ℝ),t⟩).re + (logDeriv (latticeL j) ⟨2,t⟩).re := by
  rw [completedGaussian_logDeriv j hj (by norm_num)]
  have he : (⟨2,t⟩:ℂ)+(2*j:ℕ) = ⟨2+2*(j:ℝ),t⟩ := by
    apply Complex.ext <;> simp
  rw [he]
  rfl

/-- A rational finite certificate for the upper bound on the completed
logarithmic derivative at any rational ordinate, including negative ordinates.
The constant and Euler-tail enclosures can be shared across a whole grid. -/
theorem audit_completed_upper (j N B : ℕ) (hj : 0 < j) (hN : 1 ≤ N) (hB : 16 ≤ B)
    (t normLower digammaUpper eulerLower tailUpper U : ℚ)
    (hn : (normLower:ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant)
    (hd : gridDigammaSum j N t ≤ digammaUpper)
    (he : (eulerLower:ℝ) ≤ gridEulerSum j B t)
    (ht : (201/100:ℝ)*(Real.log B+1)/B ≤ tailUpper)
    (hU : -normLower + digammaUpper + (2+2*(j:ℚ)+|t|+1)/N -
        eulerLower + tailUpper ≤ U) :
    (logDeriv (completedGaussian j) ⟨2,(t:ℝ)⟩).re ≤ (U:ℝ) := by
  rw [audit_completed_re j hj]
  have h := (digamma_real_truncate (2+2*(j:ℝ)) (t:ℝ) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) N hN).2
  have hd' : (gridDigammaSum j N t:ℝ) ≤ (digammaUpper:ℝ) := by exact_mod_cast hd
  rw [gridDigammaSum_cast] at hd'
  have hu' : -(normLower:ℝ) + digammaUpper + (2+2*(j:ℝ)+|(t:ℝ)|+1)/N -
      eulerLower + tailUpper ≤ U := by exact_mod_cast hU
  linarith only [hu',hn,hd',he,ht,h,audit_lattice_logDeriv_upper j B hB t]

/-- Integer lower Riemann sum for a harmonic number, rounded downwards
one summand at a time at a fixed scale. -/
private def harmonicFloor (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => harmonicFloor D n + D/(n+1)

private theorem harmonicFloor_le (D n : ℕ) :
    (harmonicFloor D n:ℝ) ≤ (D:ℝ)*(harmonic n:ℝ) := by
  induction n with
  | zero => simp [harmonicFloor]
  | succ n ih =>
    have hd : ((D/(n+1):ℕ):ℝ)*((n:ℝ)+1) ≤ D := by
      exact_mod_cast Nat.div_mul_le_self D (n+1)
    have hd' := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).2 hd
    simp only [harmonicFloor, Nat.cast_add, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_one, mul_add, ← div_eq_mul_inv]
    exact add_le_add ih (by simpa using hd')

private def harmonicRun (D lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => harmonicRun D lo n + D/(lo+n+1)

private theorem harmonic_append (D lo n : ℕ) :
    harmonicFloor D (lo+n) = harmonicFloor D lo + harmonicRun D lo n := by
  induction n with
  | zero => simp [harmonicRun]
  | succ n ih => rw [Nat.add_succ, harmonicFloor, ih, harmonicRun, Nat.add_assoc]

private theorem harmonic_extend (lo n old step : ℕ)
    (h : harmonicFloor 100000000 lo = old) (hh : harmonicRun 100000000 lo n = step) :
    harmonicFloor 100000000 (lo+n) = old+step :=
  (harmonic_append _ _ _).trans (congrArg₂ Nat.add h hh)

private def harm_0 : harmonicFloor 100000000 0 = 0 := rfl


private def harm_32 : harmonicFloor 100000000 32 = 405849508 :=
  harmonic_extend 0 32 0 405849508 harm_0 (by decide +kernel)

private def harm_64 : harmonicFloor 100000000 64 = 474389064 :=
  harmonic_extend 32 32 405849508 68539556 harm_32 (by decide +kernel)

private def harm_96 : harmonicFloor 100000000 96 = 514676274 :=
  harmonic_extend 64 32 474389064 40287210 harm_64 (by decide +kernel)

private def harm_128 : harmonicFloor 100000000 128 = 543314654 :=
  harmonic_extend 96 32 514676274 28638380 harm_96 (by decide +kernel)

private def harm_160 : harmonicFloor 100000000 160 = 565551049 :=
  harmonic_extend 128 32 543314654 22236395 harm_128 (by decide +kernel)

private def harm_192 : harmonicFloor 100000000 192 = 583731205 :=
  harmonic_extend 160 32 565551049 18180156 harm_160 (by decide +kernel)

private def harm_224 : harmonicFloor 100000000 224 = 599109114 :=
  harmonic_extend 192 32 583731205 15377909 harm_192 (by decide +kernel)

private def harm_256 : harmonicFloor 100000000 256 = 612434375 :=
  harmonic_extend 224 32 599109114 13325261 harm_224 (by decide +kernel)

private def harm_288 : harmonicFloor 100000000 288 = 624190987 :=
  harmonic_extend 256 32 612434375 11756612 harm_256 (by decide +kernel)

private def harm_320 : harmonicFloor 100000000 320 = 634709680 :=
  harmonic_extend 288 32 624190987 10518693 harm_288 (by decide +kernel)

private def harm_352 : harmonicFloor 100000000 352 = 644226493 :=
  harmonic_extend 320 32 634709680 9516813 harm_320 (by decide +kernel)

private def harm_384 : harmonicFloor 100000000 384 = 652915790 :=
  harmonic_extend 352 32 644226493 8689297 harm_352 (by decide +kernel)

private def harm_416 : harmonicFloor 100000000 416 = 660910038 :=
  harmonic_extend 384 32 652915790 7994248 harm_384 (by decide +kernel)

private def harm_448 : harmonicFloor 100000000 448 = 668312242 :=
  harmonic_extend 416 32 660910038 7402204 harm_416 (by decide +kernel)

private def harm_480 : harmonicFloor 100000000 480 = 675204080 :=
  harmonic_extend 448 32 668312242 6891838 harm_448 (by decide +kernel)

private def harm_512 : harmonicFloor 100000000 512 = 681651410 :=
  harmonic_extend 480 32 675204080 6447330 harm_480 (by decide +kernel)

private def harm_544 : harmonicFloor 100000000 544 = 687708113 :=
  harmonic_extend 512 32 681651410 6056703 harm_512 (by decide +kernel)

private def harm_576 : harmonicFloor 100000000 576 = 693418838 :=
  harmonic_extend 544 32 687708113 5710725 harm_544 (by decide +kernel)

private def harm_608 : harmonicFloor 100000000 608 = 698820979 :=
  harmonic_extend 576 32 693418838 5402141 harm_576 (by decide +kernel)

private def harm_640 : harmonicFloor 100000000 640 = 703946182 :=
  harmonic_extend 608 32 698820979 5125203 harm_608 (by decide +kernel)

private def harm_672 : harmonicFloor 100000000 672 = 708821465 :=
  harmonic_extend 640 32 703946182 4875283 harm_640 (by decide +kernel)

private def harm_704 : harmonicFloor 100000000 704 = 713470069 :=
  harmonic_extend 672 32 708821465 4648604 harm_672 (by decide +kernel)

private def harm_736 : harmonicFloor 100000000 736 = 717912144 :=
  harmonic_extend 704 32 713470069 4442075 harm_704 (by decide +kernel)

private def harm_768 : harmonicFloor 100000000 768 = 722165261 :=
  harmonic_extend 736 32 717912144 4253117 harm_736 (by decide +kernel)

private def harm_800 : harmonicFloor 100000000 800 = 726244843 :=
  harmonic_extend 768 32 722165261 4079582 harm_768 (by decide +kernel)

private def harm_832 : harmonicFloor 100000000 832 = 730164497 :=
  harmonic_extend 800 32 726244843 3919654 harm_800 (by decide +kernel)

private def harm_864 : harmonicFloor 100000000 864 = 733936292 :=
  harmonic_extend 832 32 730164497 3771795 harm_832 (by decide +kernel)

private def harm_896 : harmonicFloor 100000000 896 = 737570974 :=
  harmonic_extend 864 32 733936292 3634682 harm_864 (by decide +kernel)

private def harm_928 : harmonicFloor 100000000 928 = 741078168 :=
  harmonic_extend 896 32 737570974 3507194 harm_896 (by decide +kernel)

private def harm_960 : harmonicFloor 100000000 960 = 744466514 :=
  harmonic_extend 928 32 741078168 3388346 harm_928 (by decide +kernel)

private def harm_992 : harmonicFloor 100000000 992 = 747743802 :=
  harmonic_extend 960 32 744466514 3277288 harm_960 (by decide +kernel)

private def harm_1024 : harmonicFloor 100000000 1024 = 750917082 :=
  harmonic_extend 992 32 747743802 3173280 harm_992 (by decide +kernel)

private def harm_1056 : harmonicFloor 100000000 1056 = 753992752 :=
  harmonic_extend 1024 32 750917082 3075670 harm_1024 (by decide +kernel)

private def harm_1088 : harmonicFloor 100000000 1088 = 756976636 :=
  harmonic_extend 1056 32 753992752 2983884 harm_1056 (by decide +kernel)

private def harm_1120 : harmonicFloor 100000000 1120 = 759874063 :=
  harmonic_extend 1088 32 756976636 2897427 harm_1088 (by decide +kernel)

private def harm_1152 : harmonicFloor 100000000 1152 = 762689896 :=
  harmonic_extend 1120 32 759874063 2815833 harm_1120 (by decide +kernel)

private def harm_1184 : harmonicFloor 100000000 1184 = 765428606 :=
  harmonic_extend 1152 32 762689896 2738710 harm_1152 (by decide +kernel)

private def harm_1216 : harmonicFloor 100000000 1216 = 768094306 :=
  harmonic_extend 1184 32 765428606 2665700 harm_1184 (by decide +kernel)

private def harm_1248 : harmonicFloor 100000000 1248 = 770690787 :=
  harmonic_extend 1216 32 768094306 2596481 harm_1216 (by decide +kernel)

private def harm_1280 : harmonicFloor 100000000 1280 = 773221554 :=
  harmonic_extend 1248 32 770690787 2530767 harm_1248 (by decide +kernel)

private def harm_1312 : harmonicFloor 100000000 1312 = 775689849 :=
  harmonic_extend 1280 32 773221554 2468295 harm_1280 (by decide +kernel)

private def harm_1344 : harmonicFloor 100000000 1344 = 778098680 :=
  harmonic_extend 1312 32 775689849 2408831 harm_1312 (by decide +kernel)

private def harm_1376 : harmonicFloor 100000000 1376 = 780450850 :=
  harmonic_extend 1344 32 778098680 2352170 harm_1344 (by decide +kernel)

private def harm_1408 : harmonicFloor 100000000 1408 = 782748961 :=
  harmonic_extend 1376 32 780450850 2298111 harm_1376 (by decide +kernel)

private def harm_1440 : harmonicFloor 100000000 1440 = 784995444 :=
  harmonic_extend 1408 32 782748961 2246483 harm_1408 (by decide +kernel)

private def harm_1472 : harmonicFloor 100000000 1472 = 787192567 :=
  harmonic_extend 1440 32 784995444 2197123 harm_1440 (by decide +kernel)

private def harm_1504 : harmonicFloor 100000000 1504 = 789342449 :=
  harmonic_extend 1472 32 787192567 2149882 harm_1472 (by decide +kernel)

private def harm_1536 : harmonicFloor 100000000 1536 = 791447084 :=
  harmonic_extend 1504 32 789342449 2104635 harm_1504 (by decide +kernel)

private def harm_1568 : harmonicFloor 100000000 1568 = 793508331 :=
  harmonic_extend 1536 32 791447084 2061247 harm_1536 (by decide +kernel)

private def harm_1600 : harmonicFloor 100000000 1600 = 795527951 :=
  harmonic_extend 1568 32 793508331 2019620 harm_1568 (by decide +kernel)

private def harm_1632 : harmonicFloor 100000000 1632 = 797507586 :=
  harmonic_extend 1600 32 795527951 1979635 harm_1600 (by decide +kernel)

private def harm_1664 : harmonicFloor 100000000 1664 = 799448791 :=
  harmonic_extend 1632 32 797507586 1941205 harm_1632 (by decide +kernel)

private def harm_1696 : harmonicFloor 100000000 1696 = 801353029 :=
  harmonic_extend 1664 32 799448791 1904238 harm_1664 (by decide +kernel)

private def harm_1728 : harmonicFloor 100000000 1728 = 803221684 :=
  harmonic_extend 1696 32 801353029 1868655 harm_1696 (by decide +kernel)

private def harm_1760 : harmonicFloor 100000000 1760 = 805056057 :=
  harmonic_extend 1728 32 803221684 1834373 harm_1728 (by decide +kernel)

private def harm_1792 : harmonicFloor 100000000 1792 = 806857386 :=
  harmonic_extend 1760 32 805056057 1801329 harm_1760 (by decide +kernel)

private def harm_1824 : harmonicFloor 100000000 1824 = 808626839 :=
  harmonic_extend 1792 32 806857386 1769453 harm_1792 (by decide +kernel)

private def harm_1856 : harmonicFloor 100000000 1856 = 810365523 :=
  harmonic_extend 1824 32 808626839 1738684 harm_1824 (by decide +kernel)

private def harm_1888 : harmonicFloor 100000000 1888 = 812074494 :=
  harmonic_extend 1856 32 810365523 1708971 harm_1856 (by decide +kernel)

private def harm_1920 : harmonicFloor 100000000 1920 = 813754751 :=
  harmonic_extend 1888 32 812074494 1680257 harm_1888 (by decide +kernel)

private def harm_1952 : harmonicFloor 100000000 1952 = 815407241 :=
  harmonic_extend 1920 32 813754751 1652490 harm_1920 (by decide +kernel)

private def harm_1984 : harmonicFloor 100000000 1984 = 817032865 :=
  harmonic_extend 1952 32 815407241 1625624 harm_1952 (by decide +kernel)

private def harm_2016 : harmonicFloor 100000000 2016 = 818632488 :=
  harmonic_extend 1984 32 817032865 1599623 harm_1984 (by decide +kernel)

private def harm_2048 : harmonicFloor 100000000 2048 = 820206918 :=
  harmonic_extend 2016 32 818632488 1574430 harm_2016 (by decide +kernel)

private def harm_2080 : harmonicFloor 100000000 2080 = 821756946 :=
  harmonic_extend 2048 32 820206918 1550028 harm_2048 (by decide +kernel)

private def harm_2112 : harmonicFloor 100000000 2112 = 823283311 :=
  harmonic_extend 2080 32 821756946 1526365 harm_2080 (by decide +kernel)

private def harm_2144 : harmonicFloor 100000000 2144 = 824786729 :=
  harmonic_extend 2112 32 823283311 1503418 harm_2112 (by decide +kernel)

private def harm_2176 : harmonicFloor 100000000 2176 = 826267880 :=
  harmonic_extend 2144 32 824786729 1481151 harm_2144 (by decide +kernel)

private def harm_2208 : harmonicFloor 100000000 2208 = 827727409 :=
  harmonic_extend 2176 32 826267880 1459529 harm_2176 (by decide +kernel)

private def harm_2240 : harmonicFloor 100000000 2240 = 829165941 :=
  harmonic_extend 2208 32 827727409 1438532 harm_2208 (by decide +kernel)

private def harm_2272 : harmonicFloor 100000000 2272 = 830584074 :=
  harmonic_extend 2240 32 829165941 1418133 harm_2240 (by decide +kernel)

private def harm_2304 : harmonicFloor 100000000 2304 = 831982379 :=
  harmonic_extend 2272 32 830584074 1398305 harm_2272 (by decide +kernel)

private def harm_2336 : harmonicFloor 100000000 2336 = 833361398 :=
  harmonic_extend 2304 32 831982379 1379019 harm_2304 (by decide +kernel)

private def harm_2368 : harmonicFloor 100000000 2368 = 834721657 :=
  harmonic_extend 2336 32 833361398 1360259 harm_2336 (by decide +kernel)

private def harm_2400 : harmonicFloor 100000000 2400 = 836063663 :=
  harmonic_extend 2368 32 834721657 1342006 harm_2368 (by decide +kernel)

private def harm_2432 : harmonicFloor 100000000 2432 = 837387900 :=
  harmonic_extend 2400 32 836063663 1324237 harm_2400 (by decide +kernel)

private def harm_2464 : harmonicFloor 100000000 2464 = 838694825 :=
  harmonic_extend 2432 32 837387900 1306925 harm_2432 (by decide +kernel)

private def harm_2496 : harmonicFloor 100000000 2496 = 839984891 :=
  harmonic_extend 2464 32 838694825 1290066 harm_2464 (by decide +kernel)

private def harm_2528 : harmonicFloor 100000000 2528 = 841258528 :=
  harmonic_extend 2496 32 839984891 1273637 harm_2496 (by decide +kernel)

private def harm_2560 : harmonicFloor 100000000 2560 = 842516144 :=
  harmonic_extend 2528 32 841258528 1257616 harm_2528 (by decide +kernel)

private def harm_2592 : harmonicFloor 100000000 2592 = 843758137 :=
  harmonic_extend 2560 32 842516144 1241993 harm_2560 (by decide +kernel)

private def harm_2624 : harmonicFloor 100000000 2624 = 844984893 :=
  harmonic_extend 2592 32 843758137 1226756 harm_2592 (by decide +kernel)

private def harm_2656 : harmonicFloor 100000000 2656 = 846196783 :=
  harmonic_extend 2624 32 844984893 1211890 harm_2624 (by decide +kernel)

private def harm_2688 : harmonicFloor 100000000 2688 = 847394165 :=
  harmonic_extend 2656 32 846196783 1197382 harm_2656 (by decide +kernel)

private def harm_2720 : harmonicFloor 100000000 2720 = 848577374 :=
  harmonic_extend 2688 32 847394165 1183209 harm_2688 (by decide +kernel)

private def harm_2752 : harmonicFloor 100000000 2752 = 849746750 :=
  harmonic_extend 2720 32 848577374 1169376 harm_2720 (by decide +kernel)

private def harm_2784 : harmonicFloor 100000000 2784 = 850902614 :=
  harmonic_extend 2752 32 849746750 1155864 harm_2752 (by decide +kernel)

private def harm_2816 : harmonicFloor 100000000 2816 = 852045263 :=
  harmonic_extend 2784 32 850902614 1142649 harm_2784 (by decide +kernel)

private def harm_2848 : harmonicFloor 100000000 2848 = 853175003 :=
  harmonic_extend 2816 32 852045263 1129740 harm_2816 (by decide +kernel)

private def harm_2880 : harmonicFloor 100000000 2880 = 854292124 :=
  harmonic_extend 2848 32 853175003 1117121 harm_2848 (by decide +kernel)

private def harm_2912 : harmonicFloor 100000000 2912 = 855396906 :=
  harmonic_extend 2880 32 854292124 1104782 harm_2880 (by decide +kernel)

private def harm_2944 : harmonicFloor 100000000 2944 = 856489612 :=
  harmonic_extend 2912 32 855396906 1092706 harm_2912 (by decide +kernel)

private def harm_2976 : harmonicFloor 100000000 2976 = 857570505 :=
  harmonic_extend 2944 32 856489612 1080893 harm_2944 (by decide +kernel)

private def harm_3008 : harmonicFloor 100000000 3008 = 858639839 :=
  harmonic_extend 2976 32 857570505 1069334 harm_2976 (by decide +kernel)

private def harm_3040 : harmonicFloor 100000000 3040 = 859697858 :=
  harmonic_extend 3008 32 858639839 1058019 harm_3008 (by decide +kernel)

private def harm_3072 : harmonicFloor 100000000 3072 = 860744801 :=
  harmonic_extend 3040 32 859697858 1046943 harm_3040 (by decide +kernel)

private def harm_3104 : harmonicFloor 100000000 3104 = 861780894 :=
  harmonic_extend 3072 32 860744801 1036093 harm_3072 (by decide +kernel)

private def harm_3136 : harmonicFloor 100000000 3136 = 862806366 :=
  harmonic_extend 3104 32 861780894 1025472 harm_3104 (by decide +kernel)

private def harm_3168 : harmonicFloor 100000000 3168 = 863821424 :=
  harmonic_extend 3136 32 862806366 1015058 harm_3136 (by decide +kernel)

private def harm_3200 : harmonicFloor 100000000 3200 = 864826283 :=
  harmonic_extend 3168 32 863821424 1004859 harm_3168 (by decide +kernel)

private def harm_3232 : harmonicFloor 100000000 3232 = 865821144 :=
  harmonic_extend 3200 32 864826283 994861 harm_3200 (by decide +kernel)

private def harm_3264 : harmonicFloor 100000000 3264 = 866806207 :=
  harmonic_extend 3232 32 865821144 985063 harm_3232 (by decide +kernel)

private def harm_3296 : harmonicFloor 100000000 3296 = 867781661 :=
  harmonic_extend 3264 32 866806207 975454 harm_3264 (by decide +kernel)

private def harm_3328 : harmonicFloor 100000000 3328 = 868747693 :=
  harmonic_extend 3296 32 867781661 966032 harm_3296 (by decide +kernel)

private def harm_3360 : harmonicFloor 100000000 3360 = 869704485 :=
  harmonic_extend 3328 32 868747693 956792 harm_3328 (by decide +kernel)

private def harm_3392 : harmonicFloor 100000000 3392 = 870652204 :=
  harmonic_extend 3360 32 869704485 947719 harm_3360 (by decide +kernel)

private def harm_3424 : harmonicFloor 100000000 3424 = 871591025 :=
  harmonic_extend 3392 32 870652204 938821 harm_3392 (by decide +kernel)

private def harm_3444 : harmonicFloor 100000000 3444 = 872173346 :=
  harmonic_extend 3424 20 871591025 582321 harm_3424 (by decide +kernel)

private theorem harmonic_3444 : (872173346:ℕ) = harmonicFloor 100000000 3444 := harm_3444.symm


/-- A single certified normalization constant usable at every audit point. -/
theorem audit_norm_lower : (17217/10000:ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant := by
  have h := harmonicFloor_le 100000000 3444
  rw [← harmonic_3444] at h
  norm_num only [Nat.cast_ofNat] at h
  have hlog : Real.log 3445 - Real.log Real.pi ≤ 7 := by
    rw [← Real.log_div (by norm_num) Real.pi_ne_zero, Real.log_le_iff_le_exp (by positivity),
      div_le_iff₀ Real.pi_pos]
    rw [show (7:ℝ) = (7:ℕ)*1 by norm_num, Real.exp_nat_mul]
    calc
      (3445:ℝ) ≤ (2.7182818283:ℝ)^7*3.141592 := by norm_num
      _ ≤ _ := by gcongr
                  · exact Real.exp_one_gt_d9.le
                  · exact Real.pi_gt_d6.le
  have hγ := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 3444).le
  unfold Real.eulerMascheroniSeq at hγ
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, reduceCtorEq, OfNat.ofNat] at hγ
  linarith only [hγ,hlog,h]

end
end A263979Hecke
end

/- GaussianGridArithmetic -/
section

namespace A263979GridArithmetic
open Finset A263979Hecke A263979Known A263979SpectralData

private theorem term_le (j k m : ℕ) :
    (1/((m:ℚ)+1) - (2+2*(j:ℚ)+m)/((2+2*(j:ℚ)+m)^2+((k:ℚ)/4)^2)) ≤
      (roundedTerm j k m : ℚ)/1000000 := by
  let n := 16*(2+2*j+m)*(1+2*j)+k^2
  let d := (m+1)*(16*(2+2*j+m)^2+k^2)
  have hd : 0<d := by dsimp [d]; positivity
  have he : (1/((m:ℚ)+1) - (2+2*(j:ℚ)+m)/((2+2*(j:ℚ)+m)^2+((k:ℚ)/4)^2)) = (n:ℚ)/d := by
    dsimp only [n,d]
    push_cast
    field_simp
    ring
  rw [he,div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num)]
  change (n:ℚ)*1000000 ≤ ((1000000*n/d+1:ℕ):ℚ)*d
  exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ (1000000*n) hd).le :
    n*1000000≤(1000000*n/d+1)*d)

private theorem sum_le (j k L : ℕ) :
    gridDigammaSum j L ((k:ℚ)/4) ≤ (roundedSum j k L : ℚ)/1000000 := by
  induction L with
  | zero => simp [gridDigammaSum,roundedSum]
  | succ m ih =>
    unfold gridDigammaSum at ih ⊢
    rw [sum_range_succ,roundedSum,Nat.cast_add]
    conv_rhs => rw [add_div]
    exact add_le_add ih (term_le j k m)

theorem digamma_le (j k : ℕ) : gridDigammaSum j 1024 ((k:ℚ)/4) ≤ digammaCeiling j k :=
  sum_le j k 1024

end A263979GridArithmetic
end

/- GaussianUniformEulerBound -/
section

namespace A263979Hecke

open Finset Complex
open scoped ComplexConjugate
noncomputable section

/-- Sharp real-part lower bound for every geometric local Euler fraction on a circle. -/
theorem localFraction_re_lower (w : ℂ) (hw : ‖w‖<1) : -‖w‖/(1+‖w‖) ≤ (localFraction w).re := by
  have hn : 1-w≠0 := sub_ne_zero.mpr fun he => by rw [←he,norm_one] at hw; exact (lt_irrefl _ hw)
  have den := Complex.normSq_pos.mpr hn
  have d : 0<1+‖w‖ := by positivity
  rw [localFraction,Complex.div_re,←add_div,div_le_div_iff₀ d den]
  have hw2 := Complex.normSq_eq_norm_sq w
  simp only [Complex.normSq_apply,sub_re,one_re,sub_im,one_im,zero_sub] at hw2 ⊢
  have hre := (abs_le.mp (Complex.abs_re_le_norm w)).1
  nlinarith [mul_nonneg (sub_nonneg.mpr hw.le) (show 0≤‖w‖+w.re by linarith),
    congrArg (fun x : ℝ => x*‖w‖) hw2]

/-- Dyadic upper bound rounded at one quarter of a bit. -/
def primeLogUpper (n : ℕ) : ℚ := (694/1000)*(Nat.size (n^4))/4

private theorem log_upper (p : Nat.Primes) : Real.log p.val ≤ (primeLogUpper p.val:ℝ) := by
  have hb : (p.val:ℝ)^4 < (2:ℝ)^(Nat.size (p.val^4)) := by exact_mod_cast Nat.lt_size_self (p.val^4)
  have hp : 0<(p.val:ℝ) := Nat.cast_pos.mpr p.2.pos
  have h := Real.log_le_log (by positivity : 0<(p.val:ℝ)^4) hb.le
  rw [Real.log_pow,Real.log_pow] at h
  have h2 := Real.log_two_lt_d9
  have hh := mul_le_mul_of_nonneg_left (by linarith : Real.log 2 ≤ 694/1000) (Nat.cast_nonneg (α:=ℝ) (Nat.size (p.val^4)))
  unfold primeLogUpper
  push_cast
  norm_num at h
  linarith

/-- Positive, phase-free upper bound for the contribution of a single prime to Re L'/L. -/
def eulerAbsRow (p : ℕ) : ℚ :=
  if p=2 then (694/1000)/5 else
    2*primeLogUpper p / ((p:ℚ)^(if p%4=1 then 2 else 4)+1)

private theorem fraction_lower_at_power {p d : ℕ} (hp : 1<p) (hd : 0<d) {w : ℂ}
    (hw : ‖w‖=1/(p:ℝ)^d) : -1/((p:ℝ)^d+1) ≤ (localFraction w).re := by
  have hpos : 0<(p:ℝ)^d := by positivity
  have hgt : 1<(p:ℝ)^d := one_lt_pow₀ (by exact_mod_cast hp) hd.ne'
  have h := localFraction_re_lower w (hw ▸ (div_lt_one hpos).mpr hgt)
  rw [hw] at h
  apply le_trans _ h
  apply le_of_eq
  field_simp

theorem eulerAbsRow_bound (j : ℕ) (t : ℝ) (p : Nat.Primes) :
    -(eulerAbsRow p.val:ℝ) ≤ (rationalEulerRow j ⟨2,t⟩ p).re := by
  let w := (p.val:ℂ)^(-(⟨2,t⟩:ℂ))
  have hw : ‖w‖=1/(p.val:ℝ)^2 := by
    rw [show w=(p.val:ℂ)^(-(⟨2,t⟩:ℂ)) from rfl,Complex.norm_natCast_cpow_of_pos p.2.pos,
      neg_re,Real.rpow_neg (by positivity)]
    norm_num [one_div]
  have hl : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.2.one_le)
  have hlog := log_upper p
  have hre (z : ℂ) : (Complex.log (p.val:ℂ)*z).re = Real.log p.val*z.re := by
    rw [←Complex.natCast_log]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases h2 : p.val=2
  · have h := fraction_lower_at_power p.2.one_lt (by decide : 0<2) (w:=(-1:ℂ)^j*w)
      (by rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,hw])
    have k := mul_le_mul_of_nonneg_left h hl
    change _ ≤ (Complex.log (p.val:ℂ)*_).re
    rw [hre]
    simp only [if_pos h2,eulerAbsRow]
    change _ ≤ Real.log p.val*(localFraction ((-1:ℂ)^j*w)).re
    apply le_trans _ k
    rw [h2]
    norm_num
    linarith [Real.log_two_lt_d9]
  by_cases h1 : p.val%4=1
  · have ha : ‖splitDirection p ^ j‖=1 := by
      rw [←splitIdeal_character p h1 j]
      exact norm_idealCharacter j (splitIdeal p h1 false).2.ne_zero
    have l := fraction_lower_at_power p.2.one_lt (by decide : 0<2) (w:=splitDirection p ^ j*w)
      (by rw [norm_mul,ha,one_mul,hw])
    have r := fraction_lower_at_power p.2.one_lt (by decide : 0<2) (w:=conj (splitDirection p ^ j)*w)
      (by rw [norm_mul,Complex.norm_conj,ha,one_mul,hw])
    change _ ≤ (Complex.log (p.val:ℂ)*_).re
    rw [hre]
    simp only [if_neg h2,if_pos h1,Complex.add_re,eulerAbsRow,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast]
    calc
      _ ≤ (Real.log p.val)*((-1/(p.val^2+1:ℝ))+(-1/(p.val^2+1:ℝ))) := by
        have hu := mul_le_mul_of_nonneg_right hlog (show 0≤2/((p.val:ℝ)^2+1) by positivity)
        calc
          _ = -((primeLogUpper p.val:ℝ)*(2/((p.val:ℝ)^2+1))) := by ring
          _ ≤ -(Real.log p.val*(2/((p.val:ℝ)^2+1))) := neg_le_neg hu
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add l r) hl
  · have hw2 : ‖w^2‖=1/(p.val:ℝ)^4 := by rw [norm_pow,hw,div_pow,one_pow,←pow_mul]
    have l := fraction_lower_at_power p.2.one_lt (by decide : 0<4) hw2
    change _ ≤ (Complex.log (p.val:ℂ)*_).re
    rw [hre]
    simp only [if_neg h2,if_neg h1,eulerAbsRow,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast,Complex.mul_re]
    norm_num
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (show (0:ℝ)≤2 by norm_num)) hl
    have U := mul_le_mul_of_nonneg_right hlog (show 0≤2/((p.val:ℝ)^4+1) by positivity)
    dsimp only [w] at H
    apply le_trans _ H
    convert neg_le_neg U using 1 <;> ring

end
end A263979Hecke
end

/- GaussianEulerGridConstant -/
section

namespace A263979Hecke

open Finset Complex

private def primeEulerTerm (p : ℕ) : ℤ :=
  if p.Prime then ⌈(1000000:ℚ)*eulerAbsRow p⌉ else 0

private def primeEulerBlock (a l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, primeEulerTerm (a+i)

private theorem primeEulerStep {a l : ℕ} {prior next : ℤ}
    (hp : (∑ n ∈ Finset.range a, primeEulerTerm n)=prior)
    (hn : primeEulerBlock a l=next) :
    (∑ n ∈ Finset.range (a+l), primeEulerTerm n)=prior+next := by
  rw [Finset.sum_range_add,hp]
  exact congrArg (prior+·) hn

private def primeEuler0 : (∑ n ∈ Finset.range 0, primeEulerTerm n) = 0 := rfl

private def primeEuler20 : (∑ n ∈ Finset.range 20, primeEulerTerm n) = 354956 :=
  primeEulerStep (a:=0) (l:=20) primeEuler0 (show primeEulerBlock 0 20=354956 by decide +kernel)

private def primeEuler40 : (∑ n ∈ Finset.range 40, primeEulerTerm n) = 368550 :=
  primeEulerStep (a:=20) (l:=20) primeEuler20 (show primeEulerBlock 20 20=13594 by decide +kernel)

private def primeEuler60 : (∑ n ∈ Finset.range 60, primeEulerTerm n) = 375936 :=
  primeEulerStep (a:=40) (l:=20) primeEuler40 (show primeEulerBlock 40 20=7386 by decide +kernel)

private def primeEuler80 : (∑ n ∈ Finset.range 80, primeEulerTerm n) = 379805 :=
  primeEulerStep (a:=60) (l:=20) primeEuler60 (show primeEulerBlock 60 20=3869 by decide +kernel)

private def primeEuler100 : (∑ n ∈ Finset.range 100, primeEulerTerm n) = 381941 :=
  primeEulerStep (a:=80) (l:=20) primeEuler80 (show primeEulerBlock 80 20=2136 by decide +kernel)

private def primeEuler120 : (∑ n ∈ Finset.range 120, primeEulerTerm n) = 384441 :=
  primeEulerStep (a:=100) (l:=20) primeEuler100 (show primeEulerBlock 100 20=2500 by decide +kernel)

private def primeEuler140 : (∑ n ∈ Finset.range 140, primeEulerTerm n) = 384981 :=
  primeEulerStep (a:=120) (l:=20) primeEuler120 (show primeEulerBlock 120 20=540 by decide +kernel)

private def primeEuler160 : (∑ n ∈ Finset.range 160, primeEulerTerm n) = 385859 :=
  primeEulerStep (a:=140) (l:=20) primeEuler140 (show primeEulerBlock 140 20=878 by decide +kernel)

private def primeEuler180 : (∑ n ∈ Finset.range 180, primeEulerTerm n) = 386210 :=
  primeEulerStep (a:=160) (l:=20) primeEuler160 (show primeEulerBlock 160 20=351 by decide +kernel)

private def primeEuler200 : (∑ n ∈ Finset.range 200, primeEulerTerm n) = 387097 :=
  primeEulerStep (a:=180) (l:=20) primeEuler180 (show primeEulerBlock 180 20=887 by decide +kernel)

private def primeEuler220 : (∑ n ∈ Finset.range 220, primeEulerTerm n) = 387098 :=
  primeEulerStep (a:=200) (l:=20) primeEuler200 (show primeEulerBlock 200 20=1 by decide +kernel)

private def primeEuler240 : (∑ n ∈ Finset.range 240, primeEulerTerm n) = 387518 :=
  primeEulerStep (a:=220) (l:=20) primeEuler220 (show primeEulerBlock 220 20=420 by decide +kernel)

private def primeEuler260 : (∑ n ∈ Finset.range 260, primeEulerTerm n) = 387885 :=
  primeEulerStep (a:=240) (l:=20) primeEuler240 (show primeEulerBlock 240 20=367 by decide +kernel)

private def primeEuler280 : (∑ n ∈ Finset.range 280, primeEulerTerm n) = 388196 :=
  primeEulerStep (a:=260) (l:=20) primeEuler260 (show primeEulerBlock 260 20=311 by decide +kernel)

private def primeEuler300 : (∑ n ∈ Finset.range 300, primeEulerTerm n) = 388477 :=
  primeEulerStep (a:=280) (l:=20) primeEuler280 (show primeEulerBlock 280 20=281 by decide +kernel)

private def primeEuler320 : (∑ n ∈ Finset.range 320, primeEulerTerm n) = 388718 :=
  primeEulerStep (a:=300) (l:=20) primeEuler300 (show primeEulerBlock 300 20=241 by decide +kernel)

private def primeEuler340 : (∑ n ∈ Finset.range 340, primeEulerTerm n) = 388823 :=
  primeEulerStep (a:=320) (l:=20) primeEuler320 (show primeEulerBlock 320 20=105 by decide +kernel)

private def primeEuler360 : (∑ n ∈ Finset.range 360, primeEulerTerm n) = 389017 :=
  primeEulerStep (a:=340) (l:=20) primeEuler340 (show primeEulerBlock 340 20=194 by decide +kernel)

private def primeEuler380 : (∑ n ∈ Finset.range 380, primeEulerTerm n) = 389107 :=
  primeEulerStep (a:=360) (l:=20) primeEuler360 (show primeEulerBlock 360 20=90 by decide +kernel)

private def primeEuler400 : (∑ n ∈ Finset.range 400, primeEulerTerm n) = 389267 :=
  primeEulerStep (a:=380) (l:=20) primeEuler380 (show primeEulerBlock 380 20=160 by decide +kernel)

private def primeEuler420 : (∑ n ∈ Finset.range 420, primeEulerTerm n) = 389417 :=
  primeEulerStep (a:=400) (l:=20) primeEuler400 (show primeEulerBlock 400 20=150 by decide +kernel)

private def primeEuler440 : (∑ n ∈ Finset.range 440, primeEulerTerm n) = 389555 :=
  primeEulerStep (a:=420) (l:=20) primeEuler420 (show primeEulerBlock 420 20=138 by decide +kernel)

private def primeEuler460 : (∑ n ∈ Finset.range 460, primeEulerTerm n) = 389678 :=
  primeEulerStep (a:=440) (l:=20) primeEuler440 (show primeEulerBlock 440 20=123 by decide +kernel)

private def primeEuler480 : (∑ n ∈ Finset.range 480, primeEulerTerm n) = 389740 :=
  primeEulerStep (a:=460) (l:=20) primeEuler460 (show primeEulerBlock 460 20=62 by decide +kernel)

private def primeEuler500 : (∑ n ∈ Finset.range 500, primeEulerTerm n) = 389743 :=
  primeEulerStep (a:=480) (l:=20) primeEuler480 (show primeEulerBlock 480 20=3 by decide +kernel)

private def primeEuler520 : (∑ n ∈ Finset.range 520, primeEulerTerm n) = 389793 :=
  primeEulerStep (a:=500) (l:=20) primeEuler500 (show primeEulerBlock 500 20=50 by decide +kernel)

private def primeEuler540 : (∑ n ∈ Finset.range 540, primeEulerTerm n) = 389842 :=
  primeEulerStep (a:=520) (l:=20) primeEuler520 (show primeEulerBlock 520 20=49 by decide +kernel)

private def primeEuler560 : (∑ n ∈ Finset.range 560, primeEulerTerm n) = 389929 :=
  primeEulerStep (a:=540) (l:=20) primeEuler540 (show primeEulerBlock 540 20=87 by decide +kernel)

private def primeEuler580 : (∑ n ∈ Finset.range 580, primeEulerTerm n) = 390010 :=
  primeEulerStep (a:=560) (l:=20) primeEuler560 (show primeEulerBlock 560 20=81 by decide +kernel)

private def primeEuler600 : (∑ n ∈ Finset.range 600, primeEulerTerm n) = 390049 :=
  primeEulerStep (a:=580) (l:=20) primeEuler580 (show primeEulerBlock 580 20=39 by decide +kernel)

private def primeEuler620 : (∑ n ∈ Finset.range 620, primeEulerTerm n) = 390158 :=
  primeEulerStep (a:=600) (l:=20) primeEuler600 (show primeEulerBlock 600 20=109 by decide +kernel)

private def primeEuler640 : (∑ n ∈ Finset.range 640, primeEulerTerm n) = 390159 :=
  primeEulerStep (a:=620) (l:=20) primeEuler620 (show primeEulerBlock 620 20=1 by decide +kernel)

private def primeEuler660 : (∑ n ∈ Finset.range 660, primeEulerTerm n) = 390226 :=
  primeEulerStep (a:=640) (l:=20) primeEuler640 (show primeEulerBlock 640 20=67 by decide +kernel)

private def primeEuler680 : (∑ n ∈ Finset.range 680, primeEulerTerm n) = 390316 :=
  primeEulerStep (a:=660) (l:=20) primeEuler660 (show primeEulerBlock 660 20=90 by decide +kernel)

private def primeEuler700 : (∑ n ∈ Finset.range 700, primeEulerTerm n) = 390318 :=
  primeEulerStep (a:=680) (l:=20) primeEuler680 (show primeEulerBlock 680 20=2 by decide +kernel)

private def primeEuler720 : (∑ n ∈ Finset.range 720, primeEulerTerm n) = 390373 :=
  primeEulerStep (a:=700) (l:=20) primeEuler700 (show primeEulerBlock 700 20=55 by decide +kernel)

private def primeEuler740 : (∑ n ∈ Finset.range 740, primeEulerTerm n) = 390401 :=
  primeEulerStep (a:=720) (l:=20) primeEuler720 (show primeEulerBlock 720 20=28 by decide +kernel)

private def primeEuler760 : (∑ n ∈ Finset.range 760, primeEulerTerm n) = 390427 :=
  primeEulerStep (a:=740) (l:=20) primeEuler740 (show primeEulerBlock 740 20=26 by decide +kernel)

private def primeEuler780 : (∑ n ∈ Finset.range 780, primeEulerTerm n) = 390497 :=
  primeEulerStep (a:=760) (l:=20) primeEuler760 (show primeEulerBlock 760 20=70 by decide +kernel)

private def primeEuler800 : (∑ n ∈ Finset.range 800, primeEulerTerm n) = 390520 :=
  primeEulerStep (a:=780) (l:=20) primeEuler780 (show primeEulerBlock 780 20=23 by decide +kernel)

private def primeEuler820 : (∑ n ∈ Finset.range 820, primeEulerTerm n) = 390542 :=
  primeEulerStep (a:=800) (l:=20) primeEuler800 (show primeEulerBlock 800 20=22 by decide +kernel)

private def primeEuler840 : (∑ n ∈ Finset.range 840, primeEulerTerm n) = 390586 :=
  primeEulerStep (a:=820) (l:=20) primeEuler820 (show primeEulerBlock 820 20=44 by decide +kernel)

private def primeEuler860 : (∑ n ∈ Finset.range 860, primeEulerTerm n) = 390625 :=
  primeEulerStep (a:=840) (l:=20) primeEuler840 (show primeEulerBlock 840 20=39 by decide +kernel)

private def primeEuler880 : (∑ n ∈ Finset.range 880, primeEulerTerm n) = 390645 :=
  primeEulerStep (a:=860) (l:=20) primeEuler860 (show primeEulerBlock 860 20=20 by decide +kernel)

private def primeEuler900 : (∑ n ∈ Finset.range 900, primeEulerTerm n) = 390665 :=
  primeEulerStep (a:=880) (l:=20) primeEuler880 (show primeEulerBlock 880 20=20 by decide +kernel)

private def primeEuler920 : (∑ n ∈ Finset.range 920, primeEulerTerm n) = 390668 :=
  primeEulerStep (a:=900) (l:=20) primeEuler900 (show primeEulerBlock 900 20=3 by decide +kernel)

private def primeEuler940 : (∑ n ∈ Finset.range 940, primeEulerTerm n) = 390701 :=
  primeEulerStep (a:=920) (l:=20) primeEuler920 (show primeEulerBlock 920 20=33 by decide +kernel)

private def primeEuler960 : (∑ n ∈ Finset.range 960, primeEulerTerm n) = 390734 :=
  primeEulerStep (a:=940) (l:=20) primeEuler940 (show primeEulerBlock 940 20=33 by decide +kernel)

private def primeEuler980 : (∑ n ∈ Finset.range 980, primeEulerTerm n) = 390751 :=
  primeEulerStep (a:=960) (l:=20) primeEuler960 (show primeEulerBlock 960 20=17 by decide +kernel)

private def primeEuler1000 : (∑ n ∈ Finset.range 1000, primeEulerTerm n) = 390767 :=
  primeEulerStep (a:=980) (l:=20) primeEuler980 (show primeEulerBlock 980 20=16 by decide +kernel)

private def primeEuler1001 : (∑ n ∈ Finset.range 1001, primeEulerTerm n) = 390767 :=
  primeEulerStep (a:=1000) (l:=1) primeEuler1000 (show primeEulerBlock 1000 1=0 by decide +kernel)

theorem rounded_euler_sum_1000 :
    ∑ p ∈ primesThrough 1000, ⌈(1000000:ℚ)*eulerAbsRow p.val⌉ ≤ (391000:ℤ) := by
  change ((Finset.range (1000+1)).subtype Nat.Prime).sum
    (fun p : {n : ℕ // n.Prime} => ⌈(1000000:ℚ)*eulerAbsRow p.val⌉) ≤ (391000:ℤ)
  rw [Finset.sum_subtype_eq_sum_filter (fun p => ⌈(1000000:ℚ)*eulerAbsRow p⌉),
    Finset.sum_filter]
  exact primeEuler1001.le.trans (by decide)

theorem eulerAbsSum_1000 : ∑ p ∈ primesThrough 1000, eulerAbsRow p.val ≤ 391/1000 := by
  have h (p : Nat.Primes) : (1000000:ℚ)*eulerAbsRow p.val ≤
      (⌈(1000000:ℚ)*eulerAbsRow p.val⌉ : ℤ) := Int.le_ceil _
  have hsum := Finset.sum_le_sum (s:=primesThrough 1000) (fun p _ => h p)
  rw [← Finset.mul_sum, ← Int.cast_sum] at hsum
  have hnum : ((∑ p ∈ primesThrough 1000, ⌈(1000000:ℚ)*eulerAbsRow p.val⌉ : ℤ) : ℚ) ≤ 391000 := by
    exact_mod_cast rounded_euler_sum_1000
  linarith only [hsum,hnum]

theorem gridEulerSum_uniform_lower (j : ℕ) (t : ℝ) : -(391/1000:ℝ) ≤ gridEulerSum j 1000 t := by
  have h := gridEulerSum_lower j 1000 t (fun p => -eulerAbsRow p.val)
    (fun p _ => by simpa only [Rat.cast_neg] using eulerAbsRow_bound j t p)
  simp only [Finset.sum_neg_distrib,Rat.cast_neg] at h
  have u : ((∑ p ∈ primesThrough 1000, eulerAbsRow p.val : ℚ) : ℝ) ≤ 391/1000 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 eulerAbsSum_1000
  exact (neg_le_neg u).trans h

/-- A universal bound for all Euler rows and their unsummed tail eliminates the
angular Euler phases from the quarter-grid computation. -/
theorem uniform_audit_grid (j N : ℕ) (hj : 0 < j) (hN : 1 ≤ N)
    (t digammaUpper U : ℚ) (hd : gridDigammaSum j N t ≤ digammaUpper)
    (hU : -(17217/10000:ℚ) + digammaUpper + (2+2*(j:ℚ)+|t|+1)/N + 41/100 ≤ U) :
    (logDeriv (completedGaussian j) ⟨2,(t:ℝ)⟩).re ≤ (U:ℝ) := by
  have hlog : Real.log 1000 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (7:ℝ) = (7:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (1000:ℝ) ≤ 2.7182818283^7).trans (by gcongr; exact Real.exp_one_gt_d9.le)
  apply audit_completed_upper j N 1000 hj hN (by decide) t (17217/10000) digammaUpper
    (-(391/1000)) (201/12500) U (by push_cast; exact audit_norm_lower) hd
    (by push_cast; exact gridEulerSum_uniform_lower j t)
  · push_cast
    linarith only [hlog]
  · linarith only [hU]

end A263979Hecke
end

/- GaussianPositiveGrid -/
section

namespace A263979GridArithmetic

open A263979Hecke A263979Known A263979SpectralData

/-- Every quarter-grid residual ceiling, evaluated under the actual completed logarithmic
derivative with exact rational deductions for the twenty signed ordinate brackets. -/
theorem audit_grid (m : Fin 3) (k : ℕ) (hk : k ≤ gridCount (m.val+1)) :
    auditResidual m k ≤ 13/10 := by
  let j := m.val+1
  let t : ℚ := (k:ℚ)/4
  let U := 13/10 + acknowledgedQ m t
  have hp := uniform_audit_grid j 1024 (by omega) (by decide) t (digammaCeiling j k) U
    (digamma_le j k) (checked_grid m k hk)
  unfold auditResidual
  dsimp [j,t,U] at hp
  push_cast at hp
  linarith only [hp]

end A263979GridArithmetic
end

namespace A263979LocationPack
open Complex Finset A263979Hecke
noncomputable section
open A263979Known A263979GridArithmetic A263979SpectralData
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

theorem grid : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m
  dsimp only
  simpa only [gridCount,auditResidual,acknowledgedQ,upperMillis,completed_eqf] using audit_grid m

end
end A263979LocationPack
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := A263979LocationPack.grid
