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

/- Angular -/
section
namespace A263979Uniform
def point (v : ℕ × ℕ) : ℂ := ⟨v.1, v.2⟩
end A263979Uniform
end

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

/- HeckeModeBudget -/
section
namespace A263979HeckeBudget
theorem gamma_budget {Y : ℝ} (hY : 8000000000 ≤ Y) {j : ℕ} (hj : 1 ≤ j) :
    (Y ^ (2*j+1))⁻¹ / (1-Y⁻¹) < 1 / 1000000 := by
  have hsmall : 0 < (1000 : ℝ) := by norm_num
  have hYge : 1000 ≤ Y := by linarith
  have hpos := hsmall.trans_le hYge
  have hden := (inv_le_inv₀ hpos hsmall).2 hYge
  have hp : (1000 : ℝ)^3 ≤ Y ^ (2*j+1) :=
    (pow_le_pow_left₀ hsmall.le hYge 3).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hnum := (inv_le_inv₀ (by positivity) (by positivity)).2 hp
  calc
    _ ≤ ((1000 : ℝ)^3)⁻¹ / (1 - (1000 : ℝ)⁻¹) := by
      exact div_le_div₀ (by positivity) hnum (by norm_num) (by linarith)
    _ < _ := by norm_num
end A263979HeckeBudget
end

/- HeckePrimePowers -/
section
namespace A263979Hecke
open Finset
open scoped ComplexConjugate
noncomputable section
def localTrace (j : ℕ) (θ : ℕ → ℝ) (p k : ℕ) : ℝ :=
  if p = 2 then (-1:ℝ)^(j*k)
  else if p % 4 = 1 then 2*Real.cos ((4:ℝ)*j*k*θ p)
  else if Even k then 2 else 0
theorem split_parameter_trace (j k : ℕ) (θ : ℝ) :
    let z := Complex.exp (((4*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)
    (z^k + (conj z)^k).re = 2*Real.cos (4*(j:ℝ)*k*θ) := by
  dsimp only
  rw [← map_pow,Complex.add_re,Complex.conj_re,← Complex.exp_nat_mul]
  have eq : (k:ℂ)*(((4*(j:ℝ)*θ:ℝ):ℂ)*Complex.I) =
      ((4*(j:ℝ)*k*θ:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [eq]
  simp [Complex.exp_re,two_mul]
def annularPowers (Y : ℝ) : Finset (ℕ×ℕ) :=
  ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e =>
    e.1.Prime ∧ Y < (e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2 < 2*Y
theorem mem_annularPowers {Y : ℝ} {p k : ℕ} :
    (p,k) ∈ annularPowers Y ↔ p.Prime ∧ 0<k ∧ Y < (p:ℝ)^k ∧ (p:ℝ)^k < 2*Y := by
  constructor
  · intro h
    obtain ⟨hb,hp,hl,hu⟩ := mem_filter.mp h
    exact ⟨hp,(mem_Icc.mp (mem_product.mp hb).2).1,hl,hu⟩
  · rintro ⟨hp,hk,hl,hu⟩
    have hpn : p ≤ p^k := by
      simpa using (Nat.pow_le_pow_right hp.pos (show 1≤k from hk))
    have hkn : k ≤ p^k :=
      (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left hp.two_le k)
    have lim : p^k ≤ ⌊2*Y⌋₊ := Nat.le_floor (by exact_mod_cast hu.le)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpn.trans lim⟩,
      mem_Icc.mpr ⟨hk,hkn.trans lim⟩⟩,hp,hl,hu⟩
open A263979Uniform
def primePoint (p : ℕ) : ℕ×ℕ := by
  classical
  exact if h : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ vectorNorm v=p then Classical.choose h else (0,0)
def primeAngle (p : ℕ) : ℝ := (point (primePoint p)).arg
end
end A263979Hecke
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
theorem elementCharacter_star (j : ℕ) (z : GaussianInt) :
    elementCharacter j (star z) = conj (elementCharacter j z) := by
  by_cases hz : z=0
  · simp [hz]
  have hs : star z ≠ 0 := by simpa using hz
  change (if star z=0 then 0 else _) = conj (if z=0 then 0 else _)
  simp [hs,hz,GaussianInt.toComplex_star]
theorem elementCharacter_eq_exp (j : ℕ) {z : GaussianInt} (hz : z ≠ 0) :
    elementCharacter j z = Complex.exp (((4*(j:ℝ)*(z:ℂ).arg:ℝ):ℂ)*Complex.I) := by
  let u : ℂ := z
  have hu : u ≠ 0 := fun h => hz (GaussianInt.toComplex_eq_zero.mp h)
  have hc : conj u ≠ 0 := by simpa using hu
  have hn : (‖u‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hu)
  have hn₂ : (‖u‖:ℂ)^2 = u*conj u := by
    rw [Complex.mul_conj,← Complex.ofReal_pow,Complex.sq_norm]
  have ratio : u/conj u = (u/(‖u‖:ℂ))^2 := by
    rw [div_pow,hn₂]
    field_simp
  have phase : u/(‖u‖:ℂ) = Complex.exp ((u.arg:ℂ)*Complex.I) := by
    apply (div_eq_iff hn).mpr
    rw [mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I u).symm
  change (if z=0 then 0 else (u/conj u)^(2*j)) = _
  rw [if_neg hz,ratio,phase,← pow_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem split_prime_character (Y : ℝ) {p : ℕ} (hp : p ∈ A263979Uniform.splitPrimes Y) (j : ℕ) :
    let v := primePoint p
    let z : GaussianInt := ⟨v.1,v.2⟩
    elementCharacter j z = Complex.exp (((4*(j:ℝ)*primeAngle p:ℝ):ℂ)*Complex.I) := by
  obtain ⟨a,b,ha,hb,hab,_,_⟩ := A263979Uniform.positive_representation_in_annulus hp
  have hex : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ A263979Uniform.vectorNorm v=p :=
    ⟨(a,b),ha,hb,hab⟩
  have hx : 0<(primePoint p).1 := by
    simp only [primePoint,dif_pos hex]
    exact (Classical.choose_spec hex).1
  let z : GaussianInt := ⟨(primePoint p).1,(primePoint p).2⟩
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg Zsqrtd.re h
    change ((primePoint p).1:ℤ)=0 at he
    omega
  have coe : (z:ℂ) = A263979Uniform.point (primePoint p) := by
    rw [GaussianInt.toComplex_def₂]
    apply Complex.ext <;> simp [A263979Uniform.point,z]
  change elementCharacter j z = _
  rw [elementCharacter_eq_exp j hz,coe]
  rfl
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
theorem idealCharacter_nat (j p : ℕ) (hp : 0<p) :
    idealCharacter j (Ideal.span {(p:GaussianInt)}) = 1 := by
  rw [idealCharacter_span]
  have h : (p:GaussianInt)≠0 := by exact_mod_cast hp.ne'
  have hr : ((p:GaussianInt):ℂ) = (p:ℂ) := map_natCast GaussianInt.toComplex _
  change (if (p:GaussianInt)=0 then 0 else _) = 1
  rw [if_neg h,hr]
  simp [hp.ne']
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
theorem split_ideal_parameter_trace (Y : ℝ) {p : ℕ} (hp : p ∈ A263979Uniform.splitPrimes Y)
    (j k : ℕ) :
    let v := primePoint p
    let z : GaussianInt := ⟨v.1,v.2⟩
    ((idealCharacter j (Ideal.span {z}))^k +
      (idealCharacter j (Ideal.span {star z}))^k).re =
        2*Real.cos (4*(j:ℝ)*k*primeAngle p) := by
  dsimp only
  rw [idealCharacter_span,idealCharacter_span,elementCharacter_star,
    split_prime_character Y hp j]
  exact split_parameter_trace j k (primeAngle p)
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
end
end A263979Hecke
end

/- GaussianZeroCompletion -/
section
namespace A263979Hecke.ZeroMode
open A263979Hecke Complex Asymptotics Filter MeasureTheory
open scoped Topology
noncomputable section
def theta (x : ℝ) : ℂ := harmonicTheta 0 (x:ℂ)
def reducedTheta (x : ℝ) : ℂ := theta x-1
private def term (x : ℝ) (z : GaussianInt) : ℂ :=
  elementCharacter 0 z * (Real.exp (-Real.pi*(latticeNorm z:ℝ)*x):ℂ)
private theorem char_eq (z : GaussianInt) : elementCharacter 0 z = if z=0 then 0 else 1 := by
  by_cases h : z=0 <;> simp [elementCharacter,h]
theorem reducedTheta_hasSum (x : ℝ) (hx : 0<x) :
    HasSum (term x) (reducedTheta x) := by
  have h := (theta_hasSum_gaussian 0 x hx).sub (hasSum_ite_eq (0:GaussianInt) (1:ℂ))
  apply h.congr_fun
  intro z
  by_cases hz : z=0 <;> simp [term,char_eq,hz]
private theorem term_norm (x : ℝ) (z : GaussianInt) (hz : z≠0) :
    ‖term x z‖ = Real.exp (-Real.pi*(latticeNorm z:ℝ)*x) := by
  simp only [term,char_eq,if_neg hz,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
theorem reducedTheta_decay {t : ℝ} (ht : 1≤t) :
    ‖reducedTheta t‖ ≤ (∑' z, ‖term 1 z‖)*Real.exp (-Real.pi*(t-1)) := by
  have h := reducedTheta_hasSum t (by linarith)
  have hbase := (reducedTheta_hasSum 1 (by norm_num)).summable.norm
  rw [←h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  rw [←tsum_mul_right]
  apply h.summable.norm.tsum_le_tsum _ (hbase.mul_right _)
  intro z
  by_cases hz : z=0
  · simp [hz,term]
  rw [term_norm t z hz,term_norm 1 z hz,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn : 1 ≤ (latticeNorm z:ℝ) := by exact_mod_cast latticeNorm_pos hz
  nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hn)]
theorem reducedTheta_isBigO (r : ℝ) : reducedTheta =O[atTop] (fun t : ℝ => t^r) := by
  apply IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO
  apply IsBigO.of_bound ((∑' z, ‖term 1 z‖)*Real.exp Real.pi)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_assoc,←Real.exp_add]
  convert reducedTheta_decay ht using 2
  ring_nf
def thetaPair : WeakFEPair ℂ where
  f := theta
  g := theta
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := harmonicTheta_locallyIntegrableOn _
  hg_int := harmonicTheta_locallyIntegrableOn _
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hi : 0<((x:ℂ)⁻¹).re := by rw [←Complex.ofReal_inv,Complex.ofReal_re]; exact inv_pos.mpr hx
    simpa [theta,one_div] using harmonicTheta_inversion 0 ((x:ℂ)⁻¹) hi
  hf_top := reducedTheta_isBigO
  hg_top := reducedTheta_isBigO
def completed (s : ℂ) : ℂ := thetaPair.Λ s/4
def xi (s : ℂ) : ℂ := (s*(s-1)*thetaPair.Λ₀ s+1)/4
theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  have h := thetaPair.differentiable_Λ₀
  fun_prop
theorem xi_eq (s : ℂ) (h₀ : s≠0) (h₁ : s≠1) :
    xi s = s*(s-1)*completed s := by
  unfold xi completed
  rw [thetaPair.Λ₀_eq]
  change (s*(s-1)*(thetaPair.Λ s + (1/s)*(1:ℂ) + (1/((1:ℝ)-s))*(1:ℂ))+1)/4 = _
  norm_num only [Complex.ofReal_one]
  field_simp [h₀, sub_ne_zero.mpr h₁.symm]
  ring
theorem completed_eq {s : ℂ} (hs : 1 < s.re) :
    completed s = (Real.pi:ℂ)^(-s)*Gamma s*latticeL 0 s := by
  let : Countable GaussianInt := Countable.of_equiv _ latticeEquiv
  have hq (z : GaussianInt) : elementCharacter 0 z=0 ∨ 0<(latticeNorm z:ℝ) := by
    by_cases h : z=0
    · simp [h]
    · right; exact_mod_cast latticeNorm_pos h
  have hsum : Summable fun z : GaussianInt => ‖elementCharacter 0 z‖/(latticeNorm z:ℝ)^s.re := by
    apply (summable_norm_latticeTerm 0 hs).congr
    intro z
    by_cases h : z=0
    · simp [h]
    rw [norm_latticeTerm h,norm_elementCharacter 0 h,one_div,Real.rpow_neg (by positivity)]
  have hm := hasSum_mellin_pi_mul hq (show 0<s.re by linarith)
    (fun t ht => reducedTheta_hasSum t ht) hsum
  have hp := (thetaPair.hasMellin (s:=s) (by exact hs)).2
  change mellin reducedTheta s = thetaPair.Λ s at hp
  rw [completed,←hp,←hm.tsum_eq,latticeL]
  have e (z : GaussianInt) :
      (Real.pi:ℂ)^(-s)*Gamma s*elementCharacter 0 z/((latticeNorm z:ℝ):ℂ)^s =
      ((Real.pi:ℂ)^(-s)*Gamma s)*latticeTerm 0 z s := by
    simp only [Complex.ofReal_natCast,latticeTerm,Complex.cpow_neg,div_eq_mul_inv]
    ring
  simp_rw [e]
  rw [tsum_mul_left]
  ring
end
end A263979Hecke.ZeroMode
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

/- HighZeroMass -/
section
namespace A263979HighZeros
noncomputable def term (X : ℝ) (H : ℂ → ℂ) (β γ : ℝ) : ℂ :=
  (X : ℂ)^(⟨β-1,γ⟩ : ℂ) * H ⟨γ,1-β⟩
end A263979HighZeros
end

/- GaussianCompletedLogDeriv -/
section
namespace A263979Hecke
open Complex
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

/- GaussianZeroLogDeriv -/
section
namespace A263979Hecke.ZeroMode
open A263979Hecke Complex MeasureTheory Filter
open scoped Topology
noncomputable section
theorem xi_ne_zero {s : ℂ} (hs : 1<s.re) : xi s ≠ 0 := by
  have h₀ : s≠0 := by rintro rfl; norm_num at hs
  have h₁ : s≠1 := by rintro rfl; norm_num at hs
  rw [xi_eq s h₀ h₁,completed_eq hs]
  exact mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr h₁)) (mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Gamma_ne_zero_of_re_pos (by linarith))) (latticeL_ne_zero 0 hs))
private theorem common_factor (s : ℂ) (hs : 1<s.re) :
    (xi s * latticeL 1 s) * (s+1) = ((s-1)*completedGaussian 1 s)*latticeL 0 s := by
  have h₀ : s≠0 := by rintro rfl; norm_num at hs
  have h₁ : s≠1 := by rintro rfl; norm_num at hs
  have hr : s+1≠0 := by intro hh; have := congrArg Complex.re hh; simp at this; linarith
  rw [xi_eq s h₀ h₁,completed_eq hs,completedGaussian_eq 1 (by decide) hs]
  norm_num only [Nat.reduceMul,Nat.cast_ofNat]
  rw [show s+2=(s+1)+1 by ring,Gamma_add_one _ hr,Gamma_add_one _ h₀]
  ring
theorem xi_logDeriv_shifted (s : ℂ) (hs : 1<s.re) :
    logDeriv xi s = (s-1)⁻¹ - (s+1)⁻¹ - (Real.log Real.pi:ℂ) + digamma (s+2) +
      logDeriv (latticeL 0) s := by
  let L := latticeL 0
  let J := latticeL 1
  let U := fun z : ℂ => z-1
  let V := fun z : ℂ => z+1
  let G := completedGaussian 1
  have hx := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have eq : (fun z => (xi z*J z)*V z) =ᶠ[𝓝 s] (fun z => (U z*G z)*L z) := by
    filter_upwards [hx] with z hz using common_factor z hz
  have dL : DifferentiableAt ℂ L s := (differentiableOn_latticeL 0 s hs).differentiableAt hx
  have dJ : DifferentiableAt ℂ J s := (differentiableOn_latticeL 1 s hs).differentiableAt hx
  have dG : DifferentiableAt ℂ G s := differentiable_completedGaussian 1 (by decide) s
  have dU : HasDerivAt U 1 s := (hasDerivAt_id s).sub_const _
  have dV : HasDerivAt V 1 s := (hasDerivAt_id s).add_const _
  have nU : U s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have nV : V s ≠ 0 := by intro hh; have := congrArg Complex.re hh; dsimp [V] at this; linarith
  have nJ : J s ≠ 0 := latticeL_ne_zero 1 hs
  have nG : G s ≠ 0 := by
    rw [show G s = _ from completedGaussian_eq 1 (by decide) hs]
    refine mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Gamma_ne_zero_of_re_pos ?_)) nJ
    push_cast; simp; linarith
  have e := (logDeriv_congr_nhds eq).eq_of_nhds
  rw [logDeriv_mul (f:=fun z=>xi z*J z) (g:=V) s (mul_ne_zero (xi_ne_zero hs) nJ) nV
      ((xi_differentiable s).mul dJ) dV.differentiableAt,
    logDeriv_mul (f:=xi) (g:=J) s (xi_ne_zero hs) nJ (xi_differentiable s) dJ,
    logDeriv_mul (f:=fun z=>U z*G z) (g:=L) s (mul_ne_zero nU nG) (latticeL_ne_zero 0 hs)
      (dU.differentiableAt.mul dG) dL,
    logDeriv_mul (f:=U) (g:=G) s nU nG dU.differentiableAt dG] at e
  have lu : logDeriv U s = (s-1)⁻¹ := by rw [logDeriv_apply,dU.deriv,one_div]
  have lv : logDeriv V s = (s+1)⁻¹ := by rw [logDeriv_apply,dV.deriv,one_div]
  have lg := completedGaussian_logDeriv 1 (by decide) hs
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at lg
  change logDeriv G s = -_ + _ + logDeriv J s at lg
  change logDeriv xi s = _ + logDeriv L s
  linear_combination e + lu + lg - lv
end
end A263979Hecke.ZeroMode
end

/- GaussianZeroGrowth -/
section
namespace A263979Hecke.ZeroMode
open A263979Hecke Complex MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
def mass : ℝ := ∑' z, ‖term 1 z‖
def upper : ℝ → ℂ := (Ioi (1:ℝ)).indicator reducedTheta
theorem upper_bound (w : ℂ) (B : ℝ) (hB : 0 < B) (hw : w.re ≤ B) :
    MellinConvergent upper w ∧ ‖mellin upper w‖ ≤ (mass*Real.exp 1)*Real.Gamma B := by
  let C := mass*Real.exp 1
  have hM : 0 ≤ mass := by unfold mass; exact tsum_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg hM (Real.exp_pos _).le
  let F (t : ℝ) := (t:ℂ)^(w-1) • upper t
  let G (t : ℝ) := C*(Real.exp (-t)*t^(B-1))
  have hg : IntegrableOn G (Ioi 0) := (Real.GammaIntegral_convergent hB).const_mul C
  have hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • upper) _
    apply AEStronglyMeasurable.smul
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply continuousOn_of_forall_continuousAt
      intro t ht
      exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · exact (((harmonicTheta_continuousOn 0).sub continuousOn_const).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases h1 : 1<t
    · have ha := reducedTheta_decay h1.le
      change ‖reducedTheta t‖ ≤ mass * _ at ha
      have he : Real.exp (-Real.pi*(t-1)) ≤ Real.exp 1 * Real.exp (-t) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sub_nonneg.mpr h1.le)]
      have hpow := Real.rpow_le_rpow_of_exponent_le h1.le (show w.re-1 ≤ B-1 by linarith)
      simp only [F,upper,Set.indicator_of_mem (Set.mem_Ioi.mpr h1),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,Complex.one_re,G]
      have bound := mul_le_mul hpow (ha.trans (mul_le_mul_of_nonneg_left he hM))
        (norm_nonneg _) (Real.rpow_nonneg ht.le _)
      dsimp only [C]
      linarith only [bound]
    · simp only [F,upper,Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt h1)),smul_zero,norm_zero,G]
      exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  constructor
  · exact hg.mono' hm hb
  · calc ‖mellin (upper) w‖ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hg hb
         _ = _ := by rw [Real.Gamma_eq_integral hB,←integral_const_mul]
theorem mellin_split (w : ℂ) :
    thetaPair.Λ₀ w = mellin upper w + mellin upper (1-w) := by
  let K : ℂ := 1
  let U := upper
  let V (t : ℝ) := (t:ℂ)^(-K) • U t⁻¹
  have hc (u : ℂ) : MellinConvergent U u :=
    (upper_bound u (|u.re|+1) (by positivity) (by linarith [le_abs_self u.re])).1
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
  change mellin thetaPair.f_modif w = _
  unfold mellin
  apply integral_congr_ae
  have he : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi,
    ae_restrict_of_ae he] with t (ht : 0<t) hne
  congr 1
  rcases lt_or_gt_of_ne hne with h1|h1
  · have hti : 1<t⁻¹ := (one_lt_inv₀ ht).mpr h1
    have h := thetaPair.hf_modif_FE t⁻¹ (inv_pos.mpr ht)
    rw [one_div,inv_inv] at h
    change thetaPair.f_modif t = ((1:ℂ) * ↑((t⁻¹)^ (1:ℝ))) • thetaPair.g_modif t⁻¹ at h
    simpa only [V,U,upper,Set.indicator_of_notMem (notMem_Ioi.mpr h1.le),
      Set.indicator_of_mem (mem_Ioi.mpr hti),zero_add,K,Complex.cpow_neg_one,
      Real.rpow_one,one_mul,Complex.ofReal_inv,WeakFEPair.g_modif,Pi.add_apply,
      Set.indicator_of_notMem (notMem_Ioo_of_ge hti.le),add_zero,reducedTheta,thetaPair] using h
  · have hti : t⁻¹<1 := (inv_lt_one₀ ht).mpr h1
    simp only [V,U,upper,Set.indicator_of_mem (mem_Ioi.mpr h1),
      Set.indicator_of_notMem (notMem_Ioi.mpr hti.le),smul_zero,add_zero,
      WeakFEPair.f_modif,Pi.add_apply,Set.indicator_of_notMem (notMem_Ioo_of_ge h1.le)]
    rfl
end
end A263979Hecke.ZeroMode
end

/- RadialShape -/
section
namespace A263979RadialShape
noncomputable def disk (b r : ℝ) : ℝ :=
  r * ∑' k : ℕ, ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
noncomputable def profile (b x : ℝ) : ℝ := disk b (1-x^2)
private theorem sq_rad_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ 1-x^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1+x by linarith [hx.1]) (sub_nonneg.mpr hx.2)]
theorem profile_endpoints (b : ℝ) : profile b (-1) = 0 ∧ profile b 1 = 0 := by
  simp [profile,disk]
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

/- RadialNarrowStrip -/
section
namespace A263979NarrowStrip

private noncomputable def h : ℝ := Real.log 2 / 2
private noncomputable def b : ℝ := 13 / 2
private noncomputable def D : ℝ := (b*Real.cosh b-Real.sinh b)/b^3
noncomputable def transform (z : ℂ) : ℂ :=
  ∫ u in -h..h, ((A263979RadialShape.profile b (u/h)/(4*h*D) : ℝ):ℂ) *
      Complex.exp (Complex.I*z*(u:ℂ))
end A263979NarrowStrip
end

/- XiNotation -/
section
namespace A263979ConstantTransfer
open Complex A263979Hecke A263979Hecke.ZeroMode A263979HighZeros A263979NarrowStrip
noncomputable section
theorem xi_eq : A263979Hecke.ZeroMode.xi = fun s : ℂ =>
    let F (x : ℝ) := ((∑' z : ℤ×ℤ, Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) - 1)
    let U := (Set.Ioi (1:ℝ)).indicator F
    (s*(s-1)*(mellin U s + mellin U (1-s))+1)/4 := by
  have hu : A263979Hecke.ZeroMode.upper = (Set.Ioi (1:ℝ)).indicator
      (fun x : ℝ => ((∑' z : ℤ×ℤ, Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) - 1)) := by
    unfold A263979Hecke.ZeroMode.upper
    congr 1
    funext x
    simp [reducedTheta, theta, harmonicTheta, thetaGeneratorTerm]
  funext s
  simp only [A263979Hecke.ZeroMode.xi,mellin_split,hu]
end
end A263979ConstantTransfer
end

/- GaussianDigammaGauss -/
section
namespace A263979GammaContour
open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section
private def quotient (z : ℂ) (v : ℂ) : ℂ :=
  1-Complex.Gamma z*Complex.Gamma (v+1)/Complex.Gamma (v+z)
private theorem ratio_derivative (z : ℂ) (hz : 0<z.re) :
    HasDerivAt (quotient z) (digamma z-digamma 1) 0 := by
  have hz' := Gamma_ne_zero_of_re_pos hz
  have dg : DifferentiableAt ℂ Gamma z := differentiableAt_Gamma _ fun m he => by
    have hh : z.re = -(m:ℝ) := by simpa using congrArg Complex.re he
    linarith [m.cast_nonneg (α:=ℝ)]
  have h1 : HasDerivAt (fun v : ℂ => Gamma (v+1)) (deriv Gamma 1) 0 := by
    have h : HasDerivAt Gamma (deriv Gamma 1) ((0:ℂ)+1) := by simpa using differentiableAt_Gamma_one.hasDerivAt
    simpa [Function.comp_def] using! h.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).add_const (1:ℂ))
  have h2 : HasDerivAt (fun v : ℂ => Gamma (v+z)) (deriv Gamma z) 0 := by
    have h : HasDerivAt Gamma (deriv Gamma z) ((0:ℂ)+z) := by simpa using dg.hasDerivAt
    simpa [Function.comp_def] using! h.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).add_const z)
  apply ((h1.const_mul (Gamma z)).div h2 (by simpa using hz') |>.const_sub 1).congr_deriv
  simp [digamma,logDeriv_apply,field]
def unitKernel (z : ℂ) (x : ℝ) : ℂ := (1-(x:ℂ)^(z-1))/(1-(x:ℂ))
private theorem slope_kernel (z : ℂ) (x : ℝ) (hx : x≠1) :
    dslope (fun t : ℝ => (t:ℂ)^(z-1)) 1 x = unitKernel z x := by
  rw [dslope_of_ne _ hx,slope_def_module,Complex.real_smul,unitKernel]
  push_cast
  simp only [one_cpow]
  rw [show (x:ℂ)-1 = -(1-(x:ℂ)) by ring,inv_neg]
  ring
private theorem beta_difference (z : ℂ) (hz : 0<z.re) (h : ℝ) (hh : 0<h) :
    (∫ x in Ioo (0:ℝ) 1, unitKernel z x * ((1-x)^h:ℝ)) = quotient z h/(h:ℂ) := by
  have hhc : (0:ℝ)<(h:ℂ).re := hh
  have ez := Gamma_mul_Gamma_eq_betaIntegral hz hhc
  have eo : betaIntegral 1 (h:ℂ) = 1/(h:ℂ) :=
    (betaIntegral_symm (h:ℂ) 1).trans (betaIntegral_eval_one_right hhc)
  have hnon := Gamma_ne_zero_of_re_pos (show 0<(z+(h:ℂ)).re by simp; linarith)
  have hh0 : (h:ℂ)≠0 := ofReal_ne_zero.mpr hh.ne'
  have eval : betaIntegral 1 h-betaIntegral z h = quotient z h/h := by
    rw [eo,quotient,Gamma_add_one _ hh0,add_comm (h:ℂ) z,eq_div_iff hh0]
    field_simp [hh0,hnon] at *
    linear_combination h*ez
  rw [←eval, betaIntegral,betaIntegral,←intervalIntegral.integral_sub
    (betaIntegral_convergent (by norm_num) hhc) (betaIntegral_convergent hz hhc),
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hpos : 0 < 1-x := by linarith [hx.2]
  have hne : (1:ℂ)-(x:ℂ)≠0 := by exact_mod_cast hpos.ne'
  dsimp only
  rw [unitKernel,Complex.ofReal_cpow hpos.le, Complex.ofReal_sub,Complex.ofReal_one,
    Complex.cpow_sub _ _ hne,Complex.cpow_one]
  simp only [sub_self,cpow_zero,one_mul]
  ring
private theorem slope_kernel_cont (z : ℂ) (hz : 1<z.re) :
    Continuous (dslope (fun t : ℝ => (t:ℂ)^(z-1)) 1) := by
  have hq : 0 < (z-1).re := by simpa using sub_pos.mpr hz
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=1
  · subst x
    exact continuousAt_dslope_same.mpr (hasDerivAt_ofReal_cpow_const (by norm_num : (1:ℝ)≠0)
      (show z-1≠0 from fun h => (ne_of_gt hq) (by rw [h]; rfl))).differentiableAt
  · exact (continuousAt_dslope_of_ne hx).mpr ((continuous_ofReal_cpow_const hq).continuousAt)
theorem digamma_gauss_unit_gt_one (z : ℂ) (hz : 1<z.re) :
    digamma z-digamma 1 = ∫ x in Ioo (0:ℝ) 1, unitKernel z x := by
  let K := dslope (fun t : ℝ => (t:ℂ)^(z-1)) 1
  have hK : Continuous K := slope_kernel_cont z hz
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have hKi : Integrable (fun x => ‖K x‖) μ :=
    (hK.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hconv : Tendsto (fun h : ℝ => ∫ x, K x * (((1-x)^h:ℝ):ℂ) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, K x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖K x‖)
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
      exact hK.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.sub measurable_id).pow_const h)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (Real.rpow_nonneg (by linarith [hx.2] : 0≤1-x) _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) hh.le)
    · exact hKi
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
      have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuousAt_const_rpow (b:=0) (by linarith [hx.2] : (1-x:ℝ)≠0)).tendsto)
      simpa using (tendsto_const_nhds (x:=K x)).mul (ht.mono_left nhdsWithin_le_nhds)
  have hzero : quotient z 0=0 := by simp [quotient,(Gamma_ne_zero_of_re_pos (by linarith : 0<z.re))]
  have hquot := (ratio_derivative z (by linarith)).comp_ofReal.tendsto_slope_zero_right
  have hmatch : (fun h : ℝ => ∫ x, K x * (((1-x)^h:ℝ):ℂ) ∂μ) =ᶠ[𝓝[>] 0]
      (fun h : ℝ => h⁻¹ • (quotient z ((0+h:ℝ):ℂ) - quotient z (0:ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
    simp only [zero_add, Complex.ofReal_zero,hzero,sub_zero,Complex.real_smul,Complex.ofReal_inv]
    rw [mul_comm,←div_eq_mul_inv,←beta_difference z (by linarith) h hh]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => congrArg (· * _) (slope_kernel z x hx.2.ne)
  have he := tendsto_nhds_unique (hquot.congr' hmatch.symm) hconv
  apply he.trans
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => slope_kernel z x hx.2.ne
private theorem kernel_shift (z : ℂ) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    unitKernel z x = unitKernel (z+1) x - (x:ℂ)^(z-1) := by
  have hx0 : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.1.ne'
  have hx1 : (1:ℂ)-(x:ℂ)≠0 := by exact_mod_cast (sub_pos.mpr hx.2).ne'
  unfold unitKernel
  rw [add_sub_cancel_right,Complex.cpow_sub _ _ hx0,Complex.cpow_one]
  field_simp
  ring
theorem digamma_gauss_unit (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (unitKernel z) (Ioo 0 1) ∧
    digamma z - digamma 1 = ∫ x in Ioo (0:ℝ) 1, unitKernel z x := by
  have hz' : 1 < (z+1).re := by simpa using hz
  have hk : IntegrableOn (unitKernel (z+1)) (Ioo 0 1) := by
    apply ((slope_kernel_cont (z+1) hz').continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
    exact fun x hx => slope_kernel _ x hx.2.ne
  have hp : IntegrableOn (fun x : ℝ => (x:ℂ)^(z-1)) (Ioo 0 1) := by
    have H := (betaIntegral_convergent hz (show 0<(1:ℂ).re by norm_num)).1.mono_set Ioo_subset_Ioc_self
    simpa using H
  have eval : (∫ x in Ioo (0:ℝ) 1, (x:ℂ)^(z-1)) = 1/z := by
    simpa [betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] using betaIntegral_eval_one_right hz
  have hrec := digamma_apply_add_one z (fun n hh => by
    have he : z.re = -(n:ℝ) := by simpa using congrArg Complex.re hh
    linarith [n.cast_nonneg (α:=ℝ)])
  constructor
  · exact (hk.sub hp).congr_fun (fun x hx => (kernel_shift z x hx).symm) measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo (f := unitKernel z) (g := fun x => unitKernel (z+1) x-(x:ℂ)^(z-1))
      (fun x hx => kernel_shift z x hx), integral_sub hk hp,←digamma_gauss_unit_gt_one (z+1) hz',eval,hrec,one_div]
    ring
end
end A263979GammaContour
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
private theorem zero_weight_eq_norm (j : ℕ) (P : GaussianPrimeIdeal) (s : ℂ) :
    idealEulerWeight 0 (s.re:ℂ) P.1 = (‖idealEulerWeight j s P.1‖:ℂ) := by
  have hz : Submodule.IsPrincipal.generator P.1 ≠ 0 := by
    intro h
    apply P.2.ne_zero
    rw [← Ideal.span_singleton_generator P.1,h,Ideal.span_singleton_zero,Ideal.zero_eq_bot]
  have hu : idealCharacter 0 P.1 = 1 := by
    change (if Submodule.IsPrincipal.generator P.1=0 then 0 else _)=1
    simp [hz]
  change idealCharacter 0 P.1 * (intrinsicNorm P.1:ℂ)^(-(s.re:ℂ)) = _
  rw [hu,one_mul,prime_weight_norm,Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_neg,
    Complex.ofReal_natCast]
def primePowerTerm (j : ℕ) (s : ℂ) (v : GaussianPrimeIdeal × ℕ) : ℂ :=
  Complex.log (intrinsicNorm v.1.1) * (idealEulerWeight j s v.1.1)^(v.2+1)
private theorem primePower_row (j : ℕ) {s : ℂ} (hs : 0 < s.re) (P : GaussianPrimeIdeal) :
    HasSum (fun k => primePowerTerm j s (P,k))
      (Complex.log (intrinsicNorm P.1) * idealEulerWeight j s P.1 / (1-idealEulerWeight j s P.1)) := by
  let w := idealEulerWeight j s P.1
  have hw := norm_idealEulerWeight_lt_one j hs P.2.ne_zero P.2.ne_one
  have h := ((hasSum_geometric_of_norm_lt_one hw).mul_right w).mul_left (Complex.log (intrinsicNorm P.1))
  change HasSum _ (Complex.log (intrinsicNorm P.1) * w / (1-w))
  rw [show Complex.log (intrinsicNorm P.1)*w/(1-w) = Complex.log (intrinsicNorm P.1)*((1-w)⁻¹*w) by ring]
  apply h.congr_fun
  intro k
  exact congrArg (Complex.log (intrinsicNorm P.1)*·) (pow_succ w k)
private theorem absolute_primePower_row (j : ℕ) {s : ℂ} (hs : 0 < s.re) (P : GaussianPrimeIdeal) :
    HasSum (fun k => ‖primePowerTerm j s (P,k)‖)
      ‖Complex.log (intrinsicNorm P.1) * idealEulerWeight 0 (s.re:ℂ) P.1 /
        (1-idealEulerWeight 0 (s.re:ℂ) P.1)‖ := by
  let w := idealEulerWeight j s P.1
  let r := ‖w‖
  have hr : r<1 := norm_idealEulerWeight_lt_one j hs P.2.ne_zero P.2.ne_one
  have hr₀ : 0≤r := norm_nonneg _
  have h := ((hasSum_geometric_of_lt_one hr₀ hr).mul_right r).mul_left ‖Complex.log (intrinsicNorm P.1)‖
  rw [zero_weight_eq_norm j P s]
  change HasSum _ ‖Complex.log (intrinsicNorm P.1)*(r:ℂ)/(1-(r:ℂ))‖
  rw [norm_div,norm_mul,Complex.norm_of_nonneg hr₀,← Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hr.le)]
  rw [show ‖Complex.log (intrinsicNorm P.1)‖*r/(1-r) = ‖Complex.log (intrinsicNorm P.1)‖*((1-r)⁻¹*r) by ring]
  apply h.congr_fun
  intro k
  simp [primePowerTerm,r,w,norm_pow,pow_succ]
theorem summable_norm_primePowerTerm (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    Summable fun v => ‖primePowerTerm j s v‖ := by
  have hpos : 0<s.re := by linarith
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · exact fun P => (absolute_primePower_row j hpos P).summable
  · exact ((hasSum_primeIdeal_logDeriv 0 (s := (s.re:ℂ)) hs).summable.norm).congr
      (fun P => (absolute_primePower_row j hpos P).tsum_eq.symm)
theorem hasSum_primePower_logDeriv (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasSum (primePowerTerm j s) (-logDeriv (latticeL j) s) := by
  have hsum := (summable_norm_primePowerTerm j hs).of_norm
  apply hsum.hasSum_iff.mpr
  rw [hsum.tsum_prod,←(hasSum_primeIdeal_logDeriv j hs).tsum_eq]
  exact tsum_congr fun P => (primePower_row j (by linarith) P).tsum_eq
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
def rationalPowerIndex (v : GaussianPrimeIdeal × ℕ) : Nat.Primes × ℕ :=
  let p := rationalBelow v.1
  (p,if p.val%4=3 then 2*v.2+1 else v.2)
def rationalPowerFiber (p : Nat.Primes) (k : ℕ) : Finset (GaussianPrimeIdeal × ℕ) := by
  classical
  exact if h2 : p.val=2 then {(ramifiedIdeal,k)}
    else if h1 : p.val%4=1 then {(splitIdeal p h1 false,k),(splitIdeal p h1 true,k)}
    else if Even (k+1) then {(inertIdeal p (mod_four_cases p h2 h1),k/2)} else ∅
theorem mem_rationalPowerFiber (v : GaussianPrimeIdeal × ℕ) (p : Nat.Primes) (k : ℕ) :
    v ∈ rationalPowerFiber p k ↔ rationalPowerIndex v = (p,k) := by
  classical
  obtain ⟨P,e⟩ := v
  have splitEq : rationalPowerIndex (P,e) = (p,k) ↔
      rationalBelow P = p ∧ (if p.val%4=3 then 2*e+1 else e)=k := by
    change (rationalBelow P,_) = (p,k) ↔ _
    rw [Prod.mk.injEq]
    exact and_congr_right fun h => by rw [h]
  rw [splitEq]
  by_cases h2 : p.val=2
  · simp [rationalPowerFiber,h2,rationalBelow_ramified P p h2]
  by_cases h1 : p.val%4=1
  · simp [rationalPowerFiber,h2,h1,rationalBelow_split P p h1,or_and_right]
  have h3 := mod_four_cases p h2 h1
  simp only [rationalPowerFiber,dif_neg h2,dif_neg h1,if_pos h3,rationalBelow_inert P p h3]
  by_cases h : Even (k+1)
  · rw [if_pos h,mem_singleton,Prod.mk.injEq]
    rw [Nat.even_iff] at h
    exact and_congr_right fun _ => by omega
  · simp only [if_neg h,Finset.notMem_empty, false_iff]
    rw [Nat.even_iff] at h
    omega
def rationalPowerTerm (j : ℕ) (s : ℂ) (v : Nat.Primes × ℕ) : ℂ :=
  Complex.log (v.1.val:ℂ) * (localTrace j primeAngle v.1.val (v.2+1):ℂ) *
    ((v.1.val:ℂ)^(-s))^(v.2+1)
private theorem primePowerTerm_eq (j : ℕ) (s : ℂ) (P : GaussianPrimeIdeal) (k : ℕ) :
    primePowerTerm j s (P,k) = Complex.log (intrinsicNorm P.1) * (idealCharacter j P.1)^(k+1) *
        ((intrinsicNorm P.1 : ℂ)^(-s))^(k+1) := by
  change Complex.log (intrinsicNorm P.1) * (idealCharacter j P.1 * (intrinsicNorm P.1:ℂ)^(-s))^(k+1) = _
  rw [mul_pow,mul_assoc]
private theorem splitIdeal_norm (p : Nat.Primes) (hm : p.val%4=1) (c : Bool) :
    intrinsicNorm (splitIdeal p hm c).1 = p.val := by
  have h := split_norm p hm
  change (splitElement p).norm.natAbs = p.val at h
  cases c <;> simp [splitIdeal,intrinsicNorm_span,latticeNorm,h]
private theorem split_character_sum (p : Nat.Primes) (hm : p.val%4=1) (j e : ℕ) :
    idealCharacter j (splitIdeal p hm false).1 ^ e + idealCharacter j (splitIdeal p hm true).1 ^ e =
      ((2 * Real.cos (4 * (j:ℝ) * e * primeAngle p):ℝ):ℂ) := by
  apply Complex.ext
  · exact split_ideal_parameter_trace _ (in_annulus p hm) j e
  · change Complex.im (idealCharacter j (splitIdeal p hm false).1 ^ e +
        idealCharacter j (splitIdeal p hm true).1 ^ e) = 0
    simp [splitIdeal,elementCharacter_star,←map_pow]
theorem rationalPowerFiber_sum (j : ℕ) (s : ℂ) (p : Nat.Primes) (k : ℕ) :
    ∑ v ∈ rationalPowerFiber p k, primePowerTerm j s v = rationalPowerTerm j s (p,k) := by
  classical
  by_cases h2 : p.val=2
  · have hn : intrinsicNorm ramifiedIdeal.1 = 2 := (intrinsicNorm_span _).trans (by decide)
    have hc : idealCharacter j ramifiedIdeal.1 = (-1:ℂ)^j := idealCharacter_ramified j
    simp [rationalPowerFiber,h2,primePowerTerm_eq,hn,hc,rationalPowerTerm,localTrace,pow_mul]
  by_cases h1 : p.val%4=1
  · have hne : (splitIdeal p h1 false,k) ≠ (splitIdeal p h1 true,k) := fun h =>
      split_distinct p h1 (congrArg Prod.fst h)
    simp only [rationalPowerFiber,dif_neg h2,dif_pos h1,mem_singleton, hne,not_false_eq_true,
      sum_insert, sum_singleton,primePowerTerm_eq,splitIdeal_norm]
    unfold rationalPowerTerm
    simp only [localTrace, if_neg h2, if_pos h1]
    rw [←split_character_sum p h1 j (k+1)]
    ring
  have h3 := mod_four_cases p h2 h1
  have hn : intrinsicNorm (inertIdeal p h3).1 = p.val^2 := intrinsicNorm_rationalSpan _
  have hc : idealCharacter j (inertIdeal p h3).1 = 1 := idealCharacter_nat j _ p.2.pos
  simp only [rationalPowerFiber,dif_neg h2,dif_neg h1,rationalPowerTerm,localTrace,if_neg h2,if_neg h1]
  by_cases h : Even (k+1)
  · rw [if_pos h,if_pos h,sum_singleton,primePowerTerm_eq,hn,hc,one_pow,mul_one]
    have power : 2*(k/2+1)=k+1 := by
      rw [Nat.even_iff] at h
      omega
    have logpow : Complex.log ((p.val^2:ℕ):ℂ) = 2*Complex.log (p.val:ℂ) := by
      rw [←Complex.natCast_log,←Complex.natCast_log,Nat.cast_pow,Real.log_pow]
      push_cast
      ring
    have cpow : (((p.val^2:ℕ):ℂ)^(-s)) = ((p.val:ℂ)^(-s))^2 := by
      rw [sq,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,sq]
    rw [logpow,cpow,←pow_mul,power]
    push_cast
    ring
  · simp [h]
theorem hasSum_rationalPower_logDeriv (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasSum (rationalPowerTerm j s) (-logDeriv (latticeL j) s) := by
  classical
  apply ((hasSum_primePower_logDeriv j hs).tsum_fiberwise rationalPowerIndex).congr_fun
  rintro ⟨p,k⟩
  let e : {v // rationalPowerIndex v = (p,k)} ≃ ↥(rationalPowerFiber p k) :=
    Equiv.subtypeEquivRight fun v => (mem_rationalPowerFiber v p k).symm
  symm
  calc
    _ = ∑' v : ↥(rationalPowerFiber p k), primePowerTerm j s v.1 :=
      e.tsum_eq (fun v => primePowerTerm j s v.1)
    _ = _ := (Finset.tsum_subtype' _ _).trans (rationalPowerFiber_sum j s p k)
theorem summable_norm_rationalPowerTerm (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    Summable fun v => ‖rationalPowerTerm j s v‖ := (hasSum_rationalPower_logDeriv j hs).summable.norm
end
end A263979Hecke
end

/- RadialMellin -/
section
namespace A263979RadialMellin
open MeasureTheory Set
noncomputable def window (h : ℝ) (W : ℝ → ℝ) : ℝ → ℂ :=
  (Ioc (Real.exp (-h)) (Real.exp h)).indicator (fun x => (W (Real.log x) : ℂ)/x)
theorem mellin_window (h : ℝ) (hh : 0 ≤ h) (W : ℝ → ℝ) (s : ℂ) :
    mellin (window h W) s =
      ∫ u in -h..h, (W u : ℂ)*Complex.exp (Complex.I*(-Complex.I*(s-1))*(u:ℂ)) := by
  let S := Ioc (Real.exp (-h)) (Real.exp h)
  let f := fun x : ℝ => (x:ℂ)^(s-1) * ((W (Real.log x):ℂ)/x)
  have hS : MeasurableSet S := measurableSet_Ioc
  have hsub : S ⊆ Ioi 0 := fun _ hx => (Real.exp_pos _).trans hx.1
  have he (x : ℝ) : (x:ℂ)^(s-1) • window h W x = S.indicator f x := by
    unfold window
    by_cases hx : x ∈ S <;> simp [S,f,hx,smul_eq_mul] at *
  unfold mellin
  simp_rw [he]
  rw [setIntegral_indicator hS, inter_eq_right.mpr hsub]
  dsimp only [S]
  rw [← Real.image_exp_Ioc]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  dsimp only [f]
  rw [abs_of_pos (Real.exp_pos u), ← Complex.coe_smul, smul_eq_mul, Real.log_exp,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  have hei : Complex.I*(-Complex.I*(s-1))*(u:ℂ) = (u:ℂ)*(s-1) := by
    rw [show Complex.I*(-Complex.I*(s-1))*(u:ℂ) = -(Complex.I^2)*(u:ℂ)*(s-1) by ring,
      Complex.I_sq]
    ring
  rw [hei]
  field_simp
theorem r2_mellin (s : ℂ) :
    let h := Real.log 2 / 2
    let b : ℝ := 13 / 2
    let D := (b * Real.cosh b - Real.sinh b) / b^3
    mellin (window h (fun u => A263979RadialShape.profile b (u/h)/(4*h*D))) s =
      A263979NarrowStrip.transform ⟨s.im,1-s.re⟩ := by
  dsimp only
  rw [mellin_window _ (half_pos (Real.log_pos (by norm_num))).le]
  have hs : -Complex.I*(s-1) = ⟨s.im,1-s.re⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hs]
  rfl
end A263979RadialMellin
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

/- LogRadialChange -/
section
namespace A263979LogRadial
theorem log_left (Y : ℝ) (hY : 0 < Y) :
    Real.log (Y/(Real.sqrt 2*Y)) = -(Real.log 2/2) := by
  have hX : 0 < Real.sqrt 2*Y := by positivity
  rw [Real.log_div hY.ne' hX.ne', Real.log_mul (by positivity) hY.ne', Real.log_sqrt (by norm_num)]
  ring
theorem log_right (Y : ℝ) (hY : 0 < Y) :
    Real.log ((2*Y)/(Real.sqrt 2*Y)) = Real.log 2/2 := by
  have hX : 0 < Real.sqrt 2*Y := by positivity
  rw [Real.log_div (by positivity) hX.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hY.ne',
    Real.log_mul (by positivity) hY.ne', Real.log_sqrt (by norm_num)]
  ring
theorem log_monotone (Y : ℝ) (hY : 0 < Y) :
    StrictMonoOn (fun t : ℝ => Real.log (t/(Real.sqrt 2*Y))) (Set.Ioi 0) := by
  intro a ha c _ hac
  have hX : 0 < Real.sqrt 2*Y := by positivity
  exact Real.log_lt_log (div_pos ha hX) (div_lt_div_of_pos_right hac hX)
theorem log_radial_integral (Y : ℝ) (hY : 0 < Y) (w : ℝ → ℝ) :
    (∫ t in Y..2*Y, w (Real.log (t/(Real.sqrt 2*Y)))/t) =
      ∫ u in -(Real.log 2/2)..Real.log 2/2, w u := by
  have hX : 0 < Real.sqrt 2*Y := by positivity
  have hlo : Y ≤ 2*Y := by linarith
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x : ℝ => Real.log (x/(Real.sqrt 2*Y))) t⁻¹ t := by
    apply (((hasDerivAt_id t).div_const (Real.sqrt 2*Y)).log (div_ne_zero ht.ne' hX.ne')).congr_deriv
    change (1/(Real.sqrt 2*Y))/(t/(Real.sqrt 2*Y)) = t⁻¹
    field_simp
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := Y) (b := 2*Y)
    (g := w) (f := fun t : ℝ => Real.log (t/(Real.sqrt 2*Y))) (f' := fun t : ℝ => t⁻¹)
    (fun t ht => (hd t (hY.trans_le ((Set.uIcc_of_le hlo ▸ ht).1))).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hY.trans (lt_of_le_of_lt (min_eq_left hlo).ge ht.1)))
    (fun t ht => inv_nonneg.mpr (hY.trans (lt_of_le_of_lt (min_eq_left hlo).ge ht.1)).le)
  simpa only [Function.comp_apply, ← div_eq_mul_inv, log_left Y hY, log_right Y hY] using hs
end A263979LogRadial
end

/- ConstantModeExact -/
section
namespace A263979ConstantMode
open Set MeasureTheory
private noncomputable def halfWidth : ℝ := Real.log 2 / 2
private noncomputable def tilt : ℝ := 13 / 2
private noncomputable def normalizer : ℝ := (tilt * Real.cosh tilt - Real.sinh tilt) / tilt^3
private noncomputable def center (Y : ℝ) : ℝ := Real.sqrt 2 * Y
private noncomputable def logRadius (Y t : ℝ) : ℝ := Real.log (t / center Y)
private noncomputable def scaledProfile (u : ℝ) : ℝ :=
  A263979RadialShape.profile tilt (u / halfWidth) / (4 * halfWidth * normalizer)
noncomputable def radialWeight (Y t : ℝ) : ℝ := scaledProfile (logRadius Y t)
private theorem halfWidth_pos : 0 < halfWidth := by
  unfold halfWidth
  have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  positivity
private theorem tilt_ne_zero : tilt ≠ 0 := by norm_num [tilt]
private theorem scaledProfile_normalized : (∫ u in -halfWidth..halfWidth, scaledProfile u) = 1 :=
  A263979RadialNormalizer.logarithmic_radial_normalization tilt halfWidth tilt_ne_zero halfWidth_pos.ne'
end A263979ConstantMode
end

/- HeckeModeExact -/
section
namespace A263979Hecke
open Finset A263979Uniform A263979ConstantMode
noncomputable section
def eulerMoment (Y : ℝ) (j : ℕ) : ℝ :=
  ∑ e ∈ annularPowers Y, (radialWeight Y (e.1^e.2:ℕ) / (e.1:ℝ)^e.2) *
    Real.log e.1 * localTrace j primeAngle e.1 e.2
end
end A263979Hecke
end

/- GaussianEulerContour -/
section
namespace A263979EulerContour
open Complex MeasureTheory Set Filter Finset A263979Hecke
open scoped Real Topology
noncomputable section
def line (t : ℝ) : ℂ := 2+(t:ℂ)*I
@[simp] theorem line_re (t : ℝ) : (line t).re=2 := by simp [line]
@[simp] theorem line_im (t : ℝ) : (line t).im=t := by simp [line]
private abbrev Index := Nat.Primes × ℕ
private def power (v : Index) : ℕ := v.1.val^(v.2+1)
private def coeff (j : ℕ) (v : Index) : ℂ :=
  Complex.log (v.1.val:ℂ)*(localTrace j primeAngle v.1.val (v.2+1):ℂ)
private theorem power_pos (v : Index) : 0<power v := pow_pos v.1.2.pos _
private theorem arith_term (j : ℕ) (s : ℂ) (v : Index) :
    rationalPowerTerm j s v = coeff j v*(power v:ℂ)^(-s) := by
  rw [rationalPowerTerm,coeff,power,Nat.cast_pow,←Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
private theorem kernel_scale (X Q : ℝ) (hX : 0<X) (hQ : 0<Q) (s : ℂ) :
    (X:ℂ)^(s-1)*(Q:ℂ)^(-s) = ((Q/X:ℝ):ℂ)^(-s) / (X:ℂ) := by
  have hn : (X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hQ.le hX.le,Complex.cpow_neg (X:ℂ),
    Complex.cpow_sub _ _ hn,Complex.cpow_one,div_inv_eq_mul]
  ring
theorem right_edge_general (j : ℕ) (X : ℝ) (hX : 0<X) (f : ℝ → ℂ)
    (hf : MellinConvergent f 2) (hF : VerticalIntegrable (mellin f) 2)
    (hc : ∀ x : ℝ, 0<x → ContinuousAt f x) :
    HasSum (fun v : Index => coeff j v * f ((power v:ℝ)/X) / X)
      (((1/(2*Real.pi):ℝ):ℂ) * ∫ t : ℝ, (X:ℂ)^(line t-1) *
        mellin f (line t) * (-logDeriv (latticeL j) (line t))) := by
  let F (v : Index) (t : ℝ) :=
    (X:ℂ)^(line t-1) * mellin f (line t) * rationalPowerTerm j (line t) v
  have absF (v : Index) (t : ℝ) :
      ‖F v t‖ = X * ‖rationalPowerTerm j 2 v‖ * ‖mellin f (line t)‖ := by
    simp only [F,norm_mul,arith_term,Complex.norm_natCast_cpow_of_pos (power_pos v),Complex.neg_re,
      line_re,Complex.norm_cpow_eq_rpow_re_of_pos hX,sub_re,one_re]
    norm_num
    ring
  have hm (v : Index) : AEStronglyMeasurable (F v) := by
    have h1 : Continuous (fun t : ℝ => (X:ℂ)^(line t-1)) := by
      simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),line]
      fun_prop
    have h2 : Continuous (fun t : ℝ => rationalPowerTerm j (line t) v) := by
      simp only [arith_term,line,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (power_pos v).ne')]
      fun_prop
    exact (h1.aestronglyMeasurable.mul hF.1).mul h2.aestronglyMeasurable
  have hnormF (v : Index) : Integrable (fun t => ‖F v t‖) := by
    simp_rw [absF]
    exact hF.norm.const_mul _
  have hsumF : Summable (fun v => ∫ t : ℝ, ‖F v t‖) := by
    simp_rw [absF,integral_const_mul]
    exact ((summable_norm_rationalPowerTerm j (s:=2) (by norm_num)).mul_left X).mul_right _
  have swap := hasSum_integral_of_summable_integral_norm
    (fun v => (integrable_norm_iff (hm v)).mp (hnormF v)) hsumF
  have tval (t : ℝ) : ∑' v, F v t =
       (X:ℂ)^(line t-1) * mellin f (line t) * (-logDeriv (latticeL j) (line t)) :=
    ((hasSum_rationalPower_logDeriv j (s:=line t) (by simp)).mul_left _).tsum_eq
  simp_rw [tval] at swap
  apply (swap.mul_left (((1/(2*Real.pi):ℝ):ℂ))).congr_fun
  intro v
  have hQ : 0<(power v:ℝ) := by exact_mod_cast power_pos v
  have hpos := div_pos hQ hX
  have inv := mellinInv_mellin_eq 2 f hpos hf hF (hc _ hpos)
  change (1/(2*Real.pi):ℝ) • (∫ t : ℝ, (((power v:ℝ)/X : ℝ):ℂ)^(-(line t))*mellin f (line t)) = _ at inv
  rw [← inv,←Complex.coe_smul,smul_eq_mul]
  have per (t : ℝ) : F v t = (coeff j v/(X:ℂ)) *
      (((((power v:ℝ)/X:ℝ):ℂ)^(-(line t))) * mellin f (line t)) := by
    unfold F
    rw [arith_term]
    have eq := kernel_scale X (power v) hX hQ (line t)
    rw [Complex.ofReal_natCast] at eq
    linear_combination (norm := ring) coeff j v * mellin f (line t) * eq
  simp_rw [per,integral_const_mul]
  ring
def width := Real.log 2/2
def profile (u : ℝ) : ℝ :=
  let b : ℝ := 13/2
  let d := (b*Real.cosh b-Real.sinh b)/b^3
  A263979RadialShape.profile b (u/width)/(4*width*d)
def testWindow := A263979RadialMellin.window width profile
def multiplier (X : ℝ) (s : ℂ) := (X:ℂ)^(s-1)*mellin testWindow s
private theorem width_pos : 0<width := half_pos (Real.log_pos (by norm_num))
private theorem end_left : profile (-width)=0 := by
  simp [profile,neg_div,div_self width_pos.ne',(A263979RadialShape.profile_endpoints _).1]
private theorem end_right : profile width=0 := by
  simp [profile,div_self width_pos.ne',(A263979RadialShape.profile_endpoints _).2]
private theorem profile_continuous : Continuous profile := by
  unfold profile
  apply Continuous.div_const
  exact (A263979RadialShape.profile_contDiff_one _).continuous.comp (continuous_id.div_const _)
theorem testWindow_continuous : Continuous testWindow := by
  have ht : Real.exp (-width)<Real.exp width := Real.exp_lt_exp.mpr (by linarith [width_pos])
  apply continuous_indicator
  · intro x hx
    rw [frontier_Ioc ht] at hx
    rcases hx with (rfl|hx)
    · simp [end_left]
    · rw [mem_singleton_iff] at hx
      subst x
      simp [end_right]
  · rw [closure_Ioc ht.ne]
    intro x hx
    have hp : 0<x := (Real.exp_pos _).trans_le hx.1
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (profile_continuous.continuousAt.comp (Real.continuousAt_log hp.ne'))).div
        Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hp.ne')).continuousWithinAt
theorem testWindow_compact : HasCompactSupport testWindow := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=Real.exp (-width)) (b:=Real.exp width))
  intro x hx
  unfold testWindow A263979RadialMellin.window
  apply Set.indicator_of_notMem
  exact (show x ∉ Ioc (Real.exp (-width)) (Real.exp width) from
    fun hx' => hx ⟨hx'.1.le,hx'.2⟩)
theorem testWindow_mellinConvergent : MellinConvergent testWindow 2 := by
  have h : Integrable (fun x : ℝ => (x:ℂ)*testWindow x) :=
    (Complex.continuous_ofReal.mul testWindow_continuous).integrable_of_hasCompactSupport
      testWindow_compact.mul_left
  simpa [MellinConvergent,smul_eq_mul,show (2:ℂ)-1=1 by norm_num] using h.integrableOn (s:=Ioi 0)
theorem testWindow_transform (s : ℂ) : mellin testWindow s = A263979NarrowStrip.transform ⟨s.im,1-s.re⟩ :=
  A263979RadialMellin.r2_mellin s
private theorem mellin_vertical_measurable :
    AEStronglyMeasurable (fun t : ℝ => mellin testWindow (line t)) := by
  have hy : Measurable (fun p : ℝ×ℝ => (p.2:ℂ)^(line p.1-1) * testWindow p.2) := by
    have htest : Measurable (fun p : ℝ×ℝ => testWindow p.2) := testWindow_continuous.measurable.comp measurable_snd
    apply Measurable.mul _ htest
    unfold line
    fun_prop
  exact (hy.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi 0))).aestronglyMeasurable
theorem testWindow_quadratic (t : ℝ) : ‖mellin testWindow (line t)‖ ≤
    (1000*(1+Real.exp width))/(1+t^2) := by
  let C := (1000:ℝ)*(1+Real.exp width)
  change ‖mellin testWindow (line t)‖ ≤ C/(1+t^2)
  rw [testWindow_transform,line_re,line_im,le_div_iff₀ (by positivity)]
  have hm := norm_nonneg (A263979NarrowStrip.transform (⟨t,1-2⟩:ℂ))
  change ‖A263979NarrowStrip.transform (⟨t,1-2⟩:ℂ)‖*(1+t^2) ≤ C
  by_cases ht : 217417/10000 ≤ |t|
  · have h := A263979WideStrip.r2_wide_strip (⟨t,1-2⟩:ℂ) ht (by norm_num)
    change (t^2+4)*‖A263979NarrowStrip.transform (⟨t,1-2⟩:ℂ)‖ < 10 at h
    dsimp [C]
    nlinarith [Real.exp_pos width]
  · have habs := abs_lt.mp (lt_of_not_ge ht)
    have ht2 : t^2 ≤ 22^2 := by
      nlinarith [mul_nonneg (show 0≤22-t by linarith) (show 0≤22+t by linarith)]
    have h := A263979RadialFourier.r2_strip_bound (⟨t,1-2⟩:ℂ)
    change ‖A263979NarrowStrip.transform (⟨t,1-2⟩:ℂ)‖ ≤ Real.exp (width*|1-2|) at h
    rw [show |(1:ℝ)-2|=1 by norm_num,mul_one] at h
    exact (mul_le_mul h (by linarith : 1+t^2 ≤ 485) (by positivity) (Real.exp_pos width).le).trans
      (by change _ ≤ 1000*(1+Real.exp width); nlinarith [Real.exp_pos width])
theorem testWindow_vertical : VerticalIntegrable (mellin testWindow) 2 := by
  apply (integrable_inv_one_add_sq.const_mul (1000*(1+Real.exp width))).mono' mellin_vertical_measurable
  exact .of_forall fun t => by simpa only [div_eq_mul_inv] using testWindow_quadratic t
theorem multiplier_quadratic (X : ℝ) (hX : 0<X) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, ‖multiplier X (line t)‖ ≤ C/(1+t^2) := by
  refine ⟨X*(1000*(1+Real.exp width)),by positivity,fun t => ?_⟩
  rw [multiplier,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,sub_re,line_re,one_re,
    show (2:ℝ)-1=1 by norm_num,Real.rpow_one,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (testWindow_quadratic t) hX.le
theorem scaled_window (Y q : ℝ) (hY : 0<Y) :
    let X := Real.sqrt 2*Y
    testWindow (q/X) = if Y<q ∧ q<2*Y then
      (A263979ConstantMode.radialWeight Y q:ℂ)/((q/X:ℝ):ℂ) else 0 := by
  let X := Real.sqrt 2*Y
  have hX : 0<X := by dsimp [X]; positivity
  have hl : Real.exp (-width)=Y/X := by
    rw [←show Real.log (Y/X) = -width from A263979LogRadial.log_left Y hY,
      Real.exp_log (div_pos hY hX)]
  have hu : Real.exp width=(2*Y)/X := by
    rw [←show Real.log ((2*Y)/X) = width from A263979LogRadial.log_right Y hY,
      Real.exp_log (div_pos (by positivity) hX)]
  change (Ioc (Real.exp (-width)) (Real.exp width)).indicator (fun x : ℝ => (profile (Real.log x):ℂ)/(x:ℂ)) (q/X) = _
  rw [Set.indicator_apply,hl,hu]
  simp only [Set.mem_Ioc,div_lt_div_iff_of_pos_right hX,div_le_div_iff_of_pos_right hX]
  by_cases hi : Y<q ∧ q<2*Y
  · rw [if_pos ⟨hi.1,hi.2.le⟩,if_pos hi]
    rfl
  rw [if_neg hi]
  split_ifs with he
  · obtain rfl : q=2*Y := by grind
    rw [show Real.log ((2*Y)/X)=width from A263979LogRadial.log_right Y hY,end_right]
    simp
  · rfl
private def unshift (e : Index) : ℕ × ℕ := (e.1.val,e.2+1)
private theorem unshift_inj : Function.Injective unshift := by
  rintro ⟨p,k⟩ ⟨q,l⟩ h
  have hp : p.val=q.val := congrArg Prod.fst h
  have hk : k+1=l+1 := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext hp) (by omega)
private def inverseIndex {Y : ℝ} (v : ↥(annularPowers Y)) : Index :=
  (⟨v.val.1, (mem_annularPowers.mp v.property).1⟩,v.val.2-1)
private theorem unshift_inverse {Y : ℝ} (v : ↥(annularPowers Y)) : unshift (inverseIndex v) = v.val := by
  have h := (mem_annularPowers.mp v.property).2.1
  apply Prod.ext
  · rfl
  · exact Nat.sub_add_cancel h
private theorem finite_window_sum (Y : ℝ) (hY : 0<Y) (j : ℕ) :
    let X := Real.sqrt 2*Y
    ∑' v : Index, coeff j v * testWindow ((power v:ℝ)/X) / X = (A263979Hecke.eulerMoment Y j:ℂ) := by
  classical
  let X := Real.sqrt 2*Y
  have hX : 0 < X := by dsimp [X]; positivity
  let S := (annularPowers Y).attach.image inverseIndex
  have mem (v : Index) : v ∈ S ↔ unshift v ∈ annularPowers Y := by
    constructor
    · rintro h
      obtain ⟨e,_,he⟩ := mem_image.mp h
      rw [←he,unshift_inverse]
      exact e.property
    · intro h
      let e : ↥(annularPowers Y) := ⟨unshift v,h⟩
      exact mem_image.mpr ⟨e,mem_attach _ _,unshift_inj (unshift_inverse e)⟩
  let f (v : Index) := coeff j v * testWindow ((power v:ℝ)/X) / X
  change ∑' v, f v = _
  rw [tsum_eq_sum (s:=S) (by
    intro v hv
    have h : ¬(Y<(power v:ℝ) ∧ (power v:ℝ)<2*Y) := by
      intro he
      apply hv
      apply (mem v).mpr
      exact mem_annularPowers.mpr ⟨v.1.2,by omega,by simpa [power] using he⟩
    change coeff j v * testWindow ((power v:ℝ)/X) / X = 0
    rw [scaled_window _ _ hY,if_neg h,mul_zero,zero_div])]
  unfold A263979Hecke.eulerMoment
  push_cast
  apply Finset.sum_bij' (fun v _ => unshift v) (fun v h => inverseIndex ⟨v,h⟩)
    (fun v h => (mem v).mp h) (fun v h => (mem _).mpr (by rw [unshift_inverse]; exact h))
    (fun v h => unshift_inj (unshift_inverse ⟨_,(mem _).mp h⟩)) (fun v h => unshift_inverse ⟨v,h⟩)
  intro v hv
  have hi := (mem_annularPowers.mp ((mem v).mp hv)).2.2
  have hi' : Y<(power v:ℝ) ∧ (power v:ℝ)<2*Y := by simpa [power] using hi
  have hq : (power v:ℂ)≠0 := Nat.cast_ne_zero.mpr (power_pos v).ne'
  have hx : (X:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hX.ne'
  unfold f
  rw [scaled_window _ _ hY,if_pos hi',Complex.ofReal_div,Complex.ofReal_natCast]
  have hp : (v.1.val:ℝ)^(v.2+1) = (power v:ℝ) := by simp [power]
  have hp' : (v.1.val:ℂ)^(v.2+1) = (power v:ℂ) := by simp [power]
  simp only [coeff,unshift,hp,hp']
  change _ / (X:ℂ) = (A263979ConstantMode.radialWeight Y (power v):ℂ) / (power v:ℂ) *
    (Complex.log (v.1.val:ℂ)) * _
  change (coeff j v * ((A263979ConstantMode.radialWeight Y (power v):ℂ) / ((power v:ℂ)/(X:ℂ)))) / (X:ℂ) = _
  unfold coeff
  field_simp
theorem right_edge (Y : ℝ) (hY : 0<Y) (j : ℕ) :
    ((1/(2*Real.pi):ℝ):ℂ) * (∫ t : ℝ, multiplier (Real.sqrt 2*Y) (line t) *
      (-logDeriv (latticeL j) (line t))) = (A263979Hecke.eulerMoment Y j:ℂ) := by
  have hs := right_edge_general j (Real.sqrt 2*Y) (by positivity) testWindow
    testWindow_mellinConvergent testWindow_vertical (fun _ _ => testWindow_continuous.continuousAt)
  exact hs.tsum_eq.symm.trans (finite_window_sum Y hY j)
theorem multiplier_vertical (X : ℝ) (hX : 0<X) : VerticalIntegrable (multiplier X) 2 := by
  have m : Continuous (fun t : ℝ => (X:ℂ)^(line t-1)) := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),line]
    fun_prop
  apply (testWindow_vertical.norm.const_mul X).mono' (m.aestronglyMeasurable.mul testWindow_vertical.1)
  filter_upwards with t
  change ‖(X:ℂ)^(line t-1)*mellin testWindow (line t)‖ ≤ X*‖mellin testWindow (line t)‖
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,sub_re,line_re,one_re]
  norm_num
theorem right_integrable (j : ℕ) (X : ℝ) (hX : 0<X) :
    Integrable (fun t : ℝ => multiplier X (line t) * (-logDeriv (latticeL j) (line t))) := by
  let C := ∑' v, ‖rationalPowerTerm j 2 v‖
  have absT (v : Index) (t : ℝ) : ‖rationalPowerTerm j (line t) v‖ = ‖rationalPowerTerm j 2 v‖ := by
    simp only [arith_term,norm_mul,Complex.norm_natCast_cpow_of_pos (power_pos v),neg_re,line_re]
    norm_num
  have m (v : Index) : Measurable (fun t : ℝ => rationalPowerTerm j (line t) v) := by
    simp only [arith_term,line,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (power_pos v).ne')]
    fun_prop
  have he (t : ℝ) := (hasSum_rationalPower_logDeriv j (s:=line t) (by simp)).tsum_eq
  have hL : Measurable (fun t : ℝ => -logDeriv (latticeL j) (line t)) := by
    simp_rw [←he]
    exact Measurable.tsum m
  have hM : Integrable (fun t : ℝ => multiplier X (line t)) := multiplier_vertical X hX
  apply (hM.norm.mul_const C).mono' (hM.1.mul hL.aestronglyMeasurable)
  filter_upwards with t
  change ‖multiplier X (line t) * (-logDeriv (latticeL j) (line t))‖ ≤ _
  rw [norm_mul,←he t]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_tsum_le_tsum_norm (summable_norm_rationalPowerTerm j (s:=line t) (by simp))).trans_eq
    (tsum_congr (fun v => absT v t))
theorem inverse_at_radius (X q : ℝ) (hX : 0<X) (hq : 0<q) :
    ((1/(2*Real.pi):ℝ):ℂ) * (∫ t : ℝ, multiplier X (line t) * (q:ℂ)^(-line t)) =
      testWindow (q/X) / (X:ℂ) := by
  have inv := mellinInv_mellin_eq 2 testWindow (div_pos hq hX)
    testWindow_mellinConvergent testWindow_vertical testWindow_continuous.continuousAt
  change (1/(2*Real.pi):ℝ) • (∫ t : ℝ, ((q/X:ℝ):ℂ)^(-line t)*mellin testWindow (line t)) = _ at inv
  have term (t : ℝ) : multiplier X (line t) * (q:ℂ)^(-line t) =
      (X:ℂ)⁻¹*(((q/X:ℝ):ℂ)^(-line t)*mellin testWindow (line t)) := by
    unfold multiplier
    linear_combination (norm := ring) mellin testWindow (line t) * kernel_scale X q hX hq (line t)
  rw [←inv,←Complex.coe_smul,smul_eq_mul]
  simp_rw [term,integral_const_mul]
  ring
theorem integral_zero (Y : ℝ) (hY : 1≤Y) :
    ∫ t : ℝ, multiplier (Real.sqrt 2*Y) (line t) = 0 := by
  have hy : 0<Y := by linarith
  have h := inverse_at_radius (Real.sqrt 2*Y) 1 (by positivity) (by norm_num)
  rw [scaled_window Y 1 hy,if_neg (by grind),zero_div] at h
  have he : (((1/(2*Real.pi):ℝ):ℂ)≠0) := Complex.ofReal_ne_zero.mpr (by positivity)
  simpa using (mul_eq_zero.mp h).resolve_left he
end
end A263979EulerContour
end

/- HeckeGammaIntegral -/
section
namespace A263979HeckeGamma
open MeasureTheory Set
theorem annular_bound (Y : ℝ) (hY : 1 < Y) (n : ℕ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc Y (2*Y), 0 ≤ f x) (hmass : (∫ x in Y..2*Y, f x) = 1) :
    |∫ x in Y..2*Y, -f x*(x^n)⁻¹/(1-x⁻¹)| ≤ (Y^n)⁻¹/(1-Y⁻¹) := by
  have hpos : 0 < Y := zero_lt_one.trans hY
  have hden : 0 < 1-Y⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hY)
  have hi : IntervalIntegrable f volume Y (2*Y) :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (hmass ▸ one_ne_zero)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in Y..2*Y, f x*((Y^n)⁻¹/(1-Y⁻¹)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ (hi.mul_const _)
      apply Filter.Eventually.of_forall
      intro x hx
      have hxpos : 0 < x := hpos.trans hx.1
      have hxden : 1-Y⁻¹ ≤ 1-x⁻¹ := sub_le_sub_left (inv_anti₀ hpos hx.1.le) _
      have hpow := inv_anti₀ (pow_pos hpos n) (pow_le_pow_left₀ hpos.le hx.1.le n)
      have hker : (x^n)⁻¹/(1-x⁻¹) ≤ (Y^n)⁻¹/(1-Y⁻¹) := by
        apply le_trans (div_le_div_of_nonneg_right hpow (hden.le.trans hxden))
        exact div_le_div_of_nonneg_left (by positivity) hden hxden
      have hfx := hf x (Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_nonneg hfx,
        abs_of_pos (inv_pos.mpr (pow_pos hxpos n)),abs_of_pos (hden.trans_le hxden),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hker hfx
    _ = _ := by rw [intervalIntegral.integral_mul_const,hmass,one_mul]
noncomputable def annularDensity (Y t : ℝ) : ℝ :=
  let b : ℝ := 13/2
  let h := Real.log 2/2
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  A263979RadialShape.profile b (Real.log (t/(Real.sqrt 2*Y))/h)/(4*h*D)/t
theorem mass_one (Y : ℝ) (hY : 0 < Y) :
    (∫ x in Y..2*Y, annularDensity Y x) = 1 := by
  let b : ℝ := 13/2
  let h := Real.log 2/2
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  let w := fun u : ℝ => A263979RadialShape.profile b (u/h)/(4*h*D)
  have hh : 0 < h := half_pos (Real.log_pos (by norm_num))
  change (∫ x in Y..2*Y, w (Real.log (x/(Real.sqrt 2*Y)))/x) = 1
  rw [A263979LogRadial.log_radial_integral Y hY w]
  exact A263979RadialNormalizer.logarithmic_radial_normalization b h (by norm_num [b]) hh.ne'
theorem density_nonneg (Y t : ℝ) (hY : 0 < Y) (ht : t ∈ Icc Y (2*Y)) :
    0 ≤ annularDensity Y t := by
  let b : ℝ := 13/2
  let h := Real.log 2/2
  let X := Real.sqrt 2*Y
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  have hh : 0 < h := half_pos (Real.log_pos (by norm_num))
  have htpos : 0 < t := hY.trans_le ht.1
  have hD : 0 < D := A263979RadialNormalizer.normalizer_pos b (by norm_num [b])
  have hmono := (A263979LogRadial.log_monotone Y hY).monotoneOn
  have hlo : -h ≤ Real.log (t/X) := by
    change -(Real.log 2/2) ≤ _
    rw [← A263979LogRadial.log_left Y hY]
    exact hmono hY htpos ht.1
  have hhi : Real.log (t/X) ≤ h := by
    change _ ≤ Real.log 2/2
    rw [← A263979LogRadial.log_right Y hY]
    exact hmono htpos (show 0 < 2*Y by positivity) ht.2
  have hx : Real.log (t/X)/h ∈ Icc (-1:ℝ) 1 := by
    exact ⟨(le_div_iff₀ hh).mpr (by linarith only [hlo]),(div_le_iff₀ hh).mpr (by linarith only [hhi])⟩
  change 0 ≤ A263979RadialShape.profile b (Real.log (t/X)/h)/(4*h*D)/t
  exact div_nonneg (div_nonneg (A263979RadialShape.profile_nonneg b hx) (by positivity)) htpos.le
theorem r2_gamma_bound (Y : ℝ) (hY : 8000000000 ≤ Y) (j : ℕ) :
    |∫ t in Y..2*Y, -annularDensity Y t*(t^(2*j+1))⁻¹/(1-t⁻¹)| ≤
      (Y^(2*j+1))⁻¹/(1-Y⁻¹) :=
  annular_bound Y (by linarith) (2*j+1) _ (fun t ht => density_nonneg Y t (by linarith) ht)
    (mass_one Y (by linarith))
end A263979HeckeGamma
end

/- GaussianGammaContour -/
section
namespace A263979GammaContour
open Complex Set Filter MeasureTheory A263979EulerContour A263979HeckeGamma
open scoped Real Topology
noncomputable section
theorem unitKernel_bound (z : ℂ) (hz : 2 ≤ z.re) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    ‖unitKernel z x‖ ≤ Real.sqrt (2*‖z-1‖)/Real.sqrt (1-x) := by
  let q := z-1
  have hq : 1≤q.re := by change 1 ≤ z.re-1; linarith
  have hq' : q≠0 := by rintro he; norm_num [he] at hq
  have hxb := Real.norm_of_nonneg (sub_nonneg.mpr hx.2.le)
  have D := norm_image_sub_le_of_norm_deriv_le_segment' (a:=x) (b:=1)
    (fun y (hy : y∈Icc x 1) => (hasDerivAt_ofReal_cpow_const (hx.1.trans_le hy.1).ne' hq').hasDerivWithinAt)
    (C:=‖q‖) (fun y (hy : y∈Ico x 1) => by
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hx.1.trans_le hy.1)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (hx.1.trans_le hy.1).le hy.2.le (by simp; linarith)))
    1 (right_mem_Icc.mpr hx.2.le)
  simp only [Complex.ofReal_one,one_cpow] at D
  have D' : ‖1-(x:ℂ)^q‖ ≤ 2 := by
    have h := norm_sub_le (1:ℂ) ((x:ℂ)^q)
    rw [norm_one,norm_cpow_eq_rpow_re_of_pos hx.1] at h
    linarith only [h,Real.rpow_le_one hx.1.le hx.2.le (by linarith : 0≤q.re)]
  have hx' : 0<1-x := sub_pos.mpr hx.2
  have H := mul_le_mul D D' (norm_nonneg _) (mul_nonneg (norm_nonneg _) hx'.le)
  have base : ‖1-(x:ℂ)^q‖ ≤ Real.sqrt (2*‖q‖)*Real.sqrt (1-x) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hx'.le]
    linarith only [H]
  have h := (div_le_div_of_nonneg_right base hx'.le)
  rw [unitKernel,norm_div,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,hxb]
  refine h.trans_eq ?_
  field_simp [hx'.ne',(Real.sqrt_pos.mpr hx').ne']
  rw [Real.sq_sqrt hx'.le]
  simp [q,mul_comm]
private theorem multiplier_integral_zero (Y : ℝ) (hY : 1<Y) :
    ∫ t : ℝ, multiplier (Real.sqrt 2*Y) (line t) = 0 := by
  let X := Real.sqrt 2*Y
  have hpos : 0<Y := zero_lt_one.trans hY
  have hX : 0<X := by dsimp [X]; positivity
  have H := inverse_at_radius X 1 hX zero_lt_one
  rw [scaled_window Y 1 hpos,if_neg (fun hv => (not_lt.mpr hY.le) hv.1)] at H
  simpa [X, Real.pi_ne_zero] using H
private theorem inverse_power (t x : ℝ) (hx : 0<x) (j : ℕ) (hj : 0<j) :
    (x:ℂ)^(line t+(2*j:ℕ)-1) = ((x:ℂ)^(2*j-1)) * ((x⁻¹:ℝ):ℂ)^(-line t) := by
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : line t+(2*j:ℕ)-1 = ((2*j-1:ℕ):ℂ)+line t := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*j)]; push_cast; ring
  rw [he,Complex.cpow_add _ _ hn,Complex.cpow_natCast,Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hx.le,Complex.cpow_neg,inv_inv]
private theorem inner_contour (Y : ℝ) (hY : 1<Y) (j : ℕ) (hj : 0<j)
    (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    let X := Real.sqrt 2*Y
    ((1/(2*Real.pi):ℝ):ℂ)*(∫ t : ℝ, multiplier X (line t) * unitKernel (line t+(2*j:ℕ)) x) =
      -(x:ℂ)^(2*j-1)/(1-(x:ℂ))*(testWindow (x⁻¹/X)/(X:ℂ)) := by
  let X := Real.sqrt 2*Y
  have hX : 0<X := by dsimp [X]; positivity
  let M := fun t => multiplier X (line t)
  have hm : Integrable M := multiplier_vertical X hX
  let P (t : ℝ) := ((x⁻¹:ℝ):ℂ)^(-line t)
  have pc : Continuous P := by
    dsimp [P,line]
    rw [show (fun t : ℝ => ((x⁻¹:ℝ):ℂ)^(-(2+(t:ℂ)*I))) = fun t : ℝ =>
      Complex.exp (Complex.log ((x⁻¹:ℝ):ℂ)*(-(2+(t:ℂ)*I))) by
        funext; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hx.1).ne')]]
    fun_prop
  have hmp : Integrable (fun t => M t*P t) := by
    apply (hm.norm.mul_const ((x⁻¹:ℝ)^(-2:ℝ))).mono' (hm.1.mul pc.aestronglyMeasurable)
    filter_upwards with t
    change ‖M t*P t‖ ≤ _
    rw [norm_mul,show ‖P t‖ = (x⁻¹:ℝ)^(-2:ℝ) by
      unfold P; rw [Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hx.1),Complex.neg_re,line_re]]
  have hid (t : ℝ) : M t * unitKernel (line t+(2*j:ℕ)) x =
      M t /(1-(x:ℂ)) - ((x:ℂ)^(2*j-1)/(1-(x:ℂ)))*(M t*P t) := by
    rw [unitKernel,inverse_power t x hx.1 j hj]; dsimp [P]; ring
  change _ * (∫ t, M t*unitKernel _ x) = _
  simp_rw [hid]
  rw [integral_sub (hm.div_const _) (hmp.const_mul _),integral_div,integral_const_mul,
    show (∫ t, M t) = 0 from multiplier_integral_zero Y hY, zero_div,zero_sub]
  have H := inverse_at_radius X x⁻¹ hX (inv_pos.mpr hx.1)
  change _ * (∫ t, M t*P t) = _ at H
  rw [←H]
  ring
private theorem annular_kernel (Y : ℝ) (hY : 1<Y) (j : ℕ) (hj : 0<j) :
    let X := Real.sqrt 2*Y
    (∫ x : ℝ in Ioo 0 1, -(x:ℂ)^(2*j-1)/(1-(x:ℂ))*(testWindow (x⁻¹/X)/(X:ℂ))) =
      ((∫ y in Y..2*Y, -annularDensity Y y*(y^(2*j+1))⁻¹/(1-y⁻¹):ℝ):ℂ) := by
  let X := Real.sqrt 2*Y
  have hp : 0<Y := zero_lt_one.trans hY
  have hX : 0<X := by dsimp [X]; positivity
  let f (y : ℝ) : ℝ := -annularDensity Y y*(y^(2*j+1))⁻¹/(1-y⁻¹)
  have hi : Inv.inv '' Ioi (1:ℝ) = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hy),inv_lt_one_of_one_lt₀ hy⟩
    · intro hx
      exact ⟨x⁻¹,(one_lt_inv₀ hx.1).mpr hx.2,inv_inv _⟩
  dsimp only
  rw [←hi,integral_image_eq_integral_abs_deriv_smul (f:=Inv.inv) (s:=Ioi (1:ℝ)) measurableSet_Ioi
    (fun y hy => (hasDerivAt_inv (zero_lt_one.trans hy).ne').hasDerivWithinAt) inv_injective.injOn]
  have eq (y : ℝ) (hy : y∈Ioi (1:ℝ)) :
      |-(y^2)⁻¹| • (-((y⁻¹:ℝ):ℂ)^(2*j-1)/(1-(y⁻¹:ℝ))*(testWindow (y⁻¹⁻¹/X)/(X:ℂ))) =
        (Ioo Y (2*Y)).indicator (fun y => (f y:ℂ)) y := by
    have hy0 : 0<y := zero_lt_one.trans hy
    rw [inv_inv,scaled_window Y y hp,Set.indicator_apply]
    by_cases hmem : Y<y ∧ y<2*Y
    · rw [if_pos hmem,if_pos (show y∈ Ioo Y (2*Y) from hmem),abs_neg, abs_of_pos (by positivity),Complex.real_smul]
      change _ = (((-(A263979ConstantMode.radialWeight Y y / y))*(y^(2*j+1))⁻¹/(1-y⁻¹):ℝ):ℂ)
      push_cast
      have he : 2*j+1 = (2*j-1)+2 := by omega
      rw [he,pow_add]
      have hy' : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy0.ne'
      have hX' : (X:ℂ)≠0 := ofReal_ne_zero.mpr hX.ne'
      field_simp
      rw [one_div,inv_pow]
      simp [X,field]
    · simp [hmem,Set.mem_Ioo]
  change (∫ y in Ioi (1:ℝ), _)=_
  rw [setIntegral_congr_fun measurableSet_Ioi eq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (show Ioo Y (2*Y) ⊆ Ioi 1 from fun _ h => hY.trans h.1),
    intervalIntegral.integral_of_le (by linarith : Y≤2*Y),integral_Ioc_eq_integral_Ioo]
  exact integral_ofReal
private theorem weighted_multiplier (X : ℝ) (hX : 0<X) (j : ℕ) :
    Integrable (fun t : ℝ => ‖multiplier X (line t)‖*Real.sqrt (2*‖line t+(2*j:ℕ)-1‖)) := by
  let A : ℝ := (2*j:ℕ)+2
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨C,hC,hbound⟩ := multiplier_quadratic X hX
  have hg : Integrable (fun t : ℝ => (1+t^2)^(-(3/4):ℝ)) := by
    have := integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=3/2) (by norm_num)
    norm_num [Real.norm_eq_abs] at this
    exact this
  have hi : Integrable (fun t : ℝ => multiplier X (line t)) := multiplier_vertical X hX
  apply (hg.const_mul (C*Real.sqrt (2*A))).mono' (hi.norm.1.mul (by unfold line; fun_prop))
  filter_upwards with t
  let S : ℝ := 1+t^2
  have hS : 0<S := by dsimp [S]; positivity
  have hsn : 1 ≤ Real.sqrt S := (Real.le_sqrt (by norm_num) hS.le).mpr (by dsimp [S]; nlinarith [sq_nonneg t])
  have hst : |t| ≤ Real.sqrt S := (Real.le_sqrt (abs_nonneg _) hS.le).mpr (by rw [sq_abs]; dsimp [S]; linarith)
  have harg : ‖line t+(2*j:ℕ)-1‖ ≤ A*Real.sqrt S := by
    have he : line t+(2*j:ℕ)-1 = (((2*j:ℕ):ℂ)+1)+(t:ℂ)*I := by unfold line; ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,←ofReal_one,←ofReal_natCast,
      ←ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hsn (show 0 ≤ ((2*j:ℕ):ℝ)+1 by positivity)
    dsimp [A]; linarith only [hh,hst]
  have H : Real.sqrt (2*‖line t+(2*j:ℕ)-1‖) ≤ Real.sqrt (2*A)*S^(1/4:ℝ) := by
    calc
      _ ≤ Real.sqrt ((2*A)*Real.sqrt S) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (Real.sqrt S),Real.sqrt_eq_rpow S,←Real.rpow_mul hS.le]; norm_num
  have hh := mul_le_mul (hbound t) H (Real.sqrt_nonneg _) (div_nonneg hC.le hS.le)
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  apply hh.trans_eq
  change C/S*(Real.sqrt (2*A)*S^(1/4:ℝ)) = C*Real.sqrt (2*A)*S^(-(3/4):ℝ)
  rw [show -(3/4:ℝ) = 1/4-1 by norm_num,Real.rpow_sub hS,Real.rpow_one]
  ring
private theorem gamma_Fubini (X : ℝ) (hX : 0<X) (j : ℕ) :
    Integrable (fun p : ℝ×ℝ => multiplier X (line p.1)*unitKernel (line p.1+(2*j:ℕ)) p.2)
      (volume.prod (volume.restrict (Ioo 0 1))) := by
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  have hloc : Integrable (fun x : ℝ => (Real.sqrt (1-x))⁻¹) ν := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (r:=-(1/2:ℝ)) (by norm_num)).comp_sub_left 1
    have hh : IntervalIntegrable (fun x : ℝ => (1-x)^(-(1/2):ℝ)) volume 0 1 := by simpa using h.symm
    apply (hh.1.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo
    intro x hx
    dsimp only
    rw [Real.rpow_neg (by linarith [hx.2] : 0≤1-x),←Real.sqrt_eq_rpow]
  have hM : Integrable (fun t : ℝ => multiplier X (line t)) := multiplier_vertical X hX
  have hker : Measurable (fun p : ℝ×ℝ => unitKernel (line p.1+(2*j:ℕ)) p.2) := by
    unfold unitKernel line
    fun_prop
  apply ((weighted_multiplier X hX j).mul_prod hloc).mono' (hM.1.comp_fst.mul hker.aestronglyMeasurable)
  have hm : ∀ᵐ p : ℝ×ℝ ∂volume.prod ν, p.2∈Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=ν)).tendsto_ae (self_mem_ae_restrict measurableSet_Ioo)
  filter_upwards [hm] with p hp
  simp only [Pi.mul_apply]
  rw [norm_mul]
  have hb := unitKernel_bound (line p.1+(2*j:ℕ)) (by simp) p.2 hp
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)
private theorem gamma_decompose (X : ℝ) (j : ℕ) (t : ℝ) :
    multiplier X (line t)*digamma (line t+(2*j:ℕ)) =
      multiplier X (line t)*digamma 1 +
      ∫ x in Ioo (0:ℝ) 1, multiplier X (line t)*unitKernel (line t+(2*j:ℕ)) x := by
  rw [integral_const_mul,←(digamma_gauss_unit (line t+(2*j:ℕ)) (by simp; positivity)).2]
  ring
theorem right_gamma_integrable (X : ℝ) (hX : 0<X) (j : ℕ) :
    Integrable (fun t : ℝ => multiplier X (line t)*digamma (line t+(2*j:ℕ))) := by
  simp_rw [gamma_decompose]
  exact ((multiplier_vertical X hX).mul_const _).add (gamma_Fubini X hX j).integral_prod_left
theorem right_gamma (Y : ℝ) (hY : 1<Y) (j : ℕ) (hj : 0<j) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫ t : ℝ, multiplier (Real.sqrt 2*Y) (line t)*digamma (line t+(2*j:ℕ))) =
      ((∫ y in Y..2*Y, -annularDensity Y y*(y^(2*j+1))⁻¹/(1-y⁻¹):ℝ):ℂ) := by
  let X := Real.sqrt 2*Y
  have hX : 0<X := by dsimp [X]; positivity
  have hg := gamma_Fubini X hX j
  have hm : Integrable (fun t : ℝ => multiplier X (line t)) := multiplier_vertical X hX
  change _*(∫ t : ℝ, multiplier X (line t)*digamma (line t+(2*j:ℕ))) = _
  simp_rw [gamma_decompose]
  rw [integral_add (hm.mul_const _) hg.integral_prod_left, integral_mul_const,
    show (∫ t, multiplier X (line t)) = 0 from multiplier_integral_zero Y hY, zero_mul,zero_add,
    integral_integral_swap hg,←integral_const_mul]
  trans (∫ x in Ioo (0:ℝ) 1, -(x:ℂ)^(2*j-1)/(1-(x:ℂ))*(testWindow (x⁻¹/X)/(X:ℂ)))
  · apply setIntegral_congr_fun measurableSet_Ioo
    exact fun x hx => inner_contour Y hY j hj x hx
  · exact annular_kernel Y hY j hj
end
end A263979GammaContour
end

/- GaussianContourPole -/
section
namespace A263979Contour
open Complex Filter Topology Set Asymptotics MeasureTheory
noncomputable section
theorem laplace_pole_swap (A : ℝ → ℂ) (hA : Integrable A) (ρ : ℂ) (hρ : ρ.re < 2) :
    (∫ t : ℝ, A t/((2+(t:ℂ)*I)-ρ)) =
    ∫ v in Ioi (0:ℝ), ∫ t : ℝ, A t*Complex.exp ((ρ-(2+(t:ℂ)*I))*(v:ℂ)) := by
  let line := fun t : ℝ => 2+(t:ℂ)*I
  let K := fun t v : ℝ => A t*Complex.exp ((ρ-line t)*(v:ℂ))
  have hneg (t : ℝ) : (ρ-line t).re < 0 := by simpa [line,Complex.sub_re] using sub_neg.mpr hρ
  have hint : Integrable (Function.uncurry K) (volume.prod (volume.restrict (Ioi 0))) := by
    have he : IntegrableOn (fun v : ℝ => Real.exp ((ρ.re-2)*v)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (sub_neg.mpr hρ) _
    have hm : AEStronglyMeasurable (Function.uncurry K) (volume.prod (volume.restrict (Ioi 0))) := by
      apply hA.aestronglyMeasurable.comp_fst.mul
      apply Continuous.aestronglyMeasurable
      dsimp [line]
      fun_prop
    apply (integrable_norm_iff hm).mp
    convert hA.norm.mul_prod he using 1
    funext p
    dsimp [Function.uncurry,K,line]
    simp [Complex.norm_exp, Complex.mul_re,Complex.sub_re]
  calc
    _ = ∫ t : ℝ, ∫ v in Ioi (0:ℝ), K t v := by
      apply integral_congr_ae
      filter_upwards with t
      dsimp only [K]
      rw [integral_const_mul,integral_exp_mul_complex_Ioi (hneg t)]
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      change A t/(line t-ρ) = A t*(-1/(ρ-line t))
      rw [show ρ-line t = -(line t-ρ) by ring,neg_div_neg_eq,div_eq_mul_inv,one_div]
    _ = _ := integral_integral_swap hint
theorem mellin_positive_log (f : ℝ → ℂ) (ρ : ℂ)
    (hsupp : ∀ x : ℝ, 0 < x → x ≤ 1 → f x = 0) :
    mellin f ρ = ∫ v in Ioi (0:ℝ), Complex.exp (ρ*(v:ℂ))*f (Real.exp v) := by
  unfold mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
    (fun x hx => by rw [hsupp x hx.1 (le_of_not_gt hx.2),smul_zero])]
  rw [← show Real.exp '' Ioi (0:ℝ) = Ioi 1 by simp [Real.image_exp_Ioi]]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  dsimp only
  rw [abs_of_pos (Real.exp_pos _),← Complex.coe_smul,smul_eq_mul,smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp,Complex.ofReal_exp,
    ← mul_assoc,← Complex.exp_add]
  ring_nf
theorem one_pole_of_samples (A f : ℝ → ℂ) (hA : Integrable A) (ρ : ℂ) (hρ : ρ.re < 2)
    (hi : ∀ q : ℝ, 1 ≤ q →
      ((1/(2*Real.pi):ℝ):ℂ)*(∫ t : ℝ, A t*(q:ℂ)^(-(2+(t:ℂ)*I))) = f q)
    (hsupp : ∀ x : ℝ, 0 < x → x ≤ 1 → f x = 0) :
    (((1/(2*Real.pi):ℝ):ℂ)*∫ t : ℝ, A t/((2+(t:ℂ)*I)-ρ)) = mellin f ρ := by
  let C : ℂ := ((1/(2*Real.pi):ℝ):ℂ)
  let line := fun t : ℝ => 2+(t:ℂ)*I
  rw [laplace_pole_swap A hA ρ hρ,← integral_const_mul,mellin_positive_log f ρ hsupp]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  change C*(∫ t : ℝ, A t*Complex.exp ((ρ-line t)*(v:ℂ))) = Complex.exp (ρ*(v:ℂ))*f (Real.exp v)
  have hpow (t : ℝ) : ((Real.exp v:ℝ):ℂ)^(-line t) = Complex.exp (-(line t)*(v:ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
      ← Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp,mul_comm]
  have hinv := hi (Real.exp v) (Real.one_le_exp (le_of_lt hv))
  change C*(∫ t : ℝ, A t*((Real.exp v:ℝ):ℂ)^(-line t)) = _ at hinv
  simp_rw [hpow] at hinv
  have he (t : ℝ) : A t*Complex.exp ((ρ-line t)*(v:ℂ)) =
      Complex.exp (ρ*(v:ℂ))*(A t*Complex.exp (-(line t)*(v:ℂ))) := by
    rw [sub_mul,sub_eq_add_neg,Complex.exp_add,neg_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul,← hinv]
  ring
open A263979EulerContour in
theorem gaussian_one_pole (Y : ℝ) (hY : 1 ≤ Y) (ρ : ℂ) (hρ : ρ.re < 2) :
    let X := Real.sqrt 2*Y
    ((1/(2*Real.pi):ℝ):ℂ)*(∫ t : ℝ, multiplier X (line t)/(line t-ρ)) = multiplier X ρ := by
  let X := Real.sqrt 2*Y
  have hypos : 0 < Y := by linarith
  have hX : 0 < X := by dsimp [X]; positivity
  let f := fun q : ℝ => testWindow (q/X)/(X:ℂ)
  have hs (q : ℝ) (_ : 0 < q) (hle : q ≤ 1) : f q = 0 := by
    dsimp only [f,X]
    rw [scaled_window Y q hypos,if_neg (by intro h; linarith only [h.1,hle,hY]),zero_div]
  have h := one_pole_of_samples (fun t : ℝ => multiplier X (line t)) f
    (multiplier_vertical X hX) ρ hρ (fun q hq => inverse_at_radius X q hX (by linarith)) hs
  refine h.trans ?_
  dsimp only [f]
  rw [mellin_div_const, show (fun q : ℝ => testWindow (q/X)) = (fun q => testWindow (q*X⁻¹)) by
    funext q; rw [div_eq_mul_inv],mellin_comp_mul_right testWindow ρ (inv_pos.mpr hX)]
  rw [Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg hX.le,Complex.cpow_neg,inv_inv]
  unfold multiplier
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hX.ne'),Complex.cpow_one]
  simp only [smul_eq_mul]
  ring
end
end A263979Contour
end

/- GaussianContourAssembly -/
section
namespace A263979ContourAssembly
open Complex MeasureTheory Filter Set A263979Hecke A263979EulerContour
open scoped Real Topology
noncomputable section
def normalization : ℂ := ((1/(2*Real.pi):ℝ):ℂ)
def integralMoment (F : ℝ → ℂ) : ℂ := normalization * ∫ t : ℝ, F t
theorem multiplier_eq_term (X : ℝ) (z : ℂ) :
    multiplier X z = A263979HighZeros.term X A263979NarrowStrip.transform z.re z.im := by
  rw [multiplier,testWindow_transform,A263979HighZeros.term]
  congr 2
  apply Complex.ext <;> simp
def gammaResidue (Y : ℝ) (j : ℕ) : ℂ :=
  ((∫ t in Y..2*Y, -A263979HeckeGamma.annularDensity Y t*(t^(2*j+1))⁻¹/(1-t⁻¹):ℝ):ℂ)
theorem gammaResidue_norm_le (Y : ℝ) (hY : 8000000000≤Y) (j : ℕ) :
    ‖gammaResidue Y j‖ ≤ (Y^(2*j+1))⁻¹/(1-Y⁻¹) := by
  rw [gammaResidue,Complex.norm_real,Real.norm_eq_abs]
  exact A263979HeckeGamma.r2_gamma_bound Y hY j
end
end A263979ContourAssembly
end

/- GaussianZeroContour -/
section
namespace A263979Hecke.ZeroMode
open A263979Hecke A263979EulerContour A263979ContourAssembly Complex MeasureTheory Filter
open scoped Topology
noncomputable section
private theorem integralMoment_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    integralMoment (fun t => f t+g t) = integralMoment f+integralMoment g := by
  simp only [integralMoment,integral_add hf hg,mul_add]
private theorem integralMoment_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    integralMoment (fun t => f t-g t) = integralMoment f-integralMoment g := by
  simp only [integralMoment,integral_sub hf hg,mul_sub]
theorem multiplier_one (X : ℝ) : multiplier X 1 = 1 := by
  rw [multiplier,sub_self,Complex.cpow_zero,one_mul,testWindow_transform]
  simp only [Complex.one_im,Complex.one_re,sub_self]
  change (∫ u in -(Real.log 2/2)..Real.log 2/2, (profile u:ℂ)*
    Complex.exp (I*(0:ℂ)*(u:ℂ)))=1
  simp only [mul_zero,zero_mul,
    Complex.exp_zero,mul_one,intervalIntegral.integral_ofReal]
  exact_mod_cast A263979ConstantMode.scaledProfile_normalized
theorem multiplier_neg_one_bound (X : ℝ) (hX : 0<X) :
    ‖multiplier X (-1)‖ ≤ 2/X^2 := by
  have h := A263979RadialFourier.r2_strip_bound (⟨0,2⟩:ℂ)
  change ‖A263979NarrowStrip.transform ⟨0,2⟩‖ ≤ Real.exp (Real.log 2/2*|2|) at h
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),
    Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  rw [multiplier,testWindow_transform, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  norm_num only [Complex.neg_re,Complex.one_re,Complex.sub_re,Complex.neg_im,Complex.one_im,
    neg_zero,show (1:ℝ)- -1=2 by norm_num,show (-1:ℝ)-1= -2 by norm_num]
  rw [Real.rpow_neg hX.le, show (2:ℂ).re=(2:ℝ) by norm_num, Real.rpow_two]
  simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤(X^2)⁻¹)
private theorem pole_integrable (X : ℝ) (hX : 0<X) (p : ℝ) (hp : p≤1) :
    Integrable (fun t : ℝ => multiplier X (line t)/(line t-(p:ℂ))) := by
  have hM : Integrable (fun t : ℝ => multiplier X (line t)) := multiplier_vertical X hX
  have hle (t : ℝ) : 1≤‖line t-(p:ℂ)‖ := (by
    simp [line,Complex.sub_re]
    linarith : 1≤(line t-(p:ℂ)).re).trans (Complex.re_le_norm _)
  have hn (t : ℝ) : line t-(p:ℂ)≠0 := norm_ne_zero_iff.mp (by linarith [hle t])
  have hc : Continuous (fun t : ℝ => (line t-(p:ℂ))⁻¹) :=
    (show Continuous (fun t : ℝ => line t-(p:ℂ)) by unfold line; fun_prop).inv₀ hn
  apply hM.norm.mono' (f := fun t => multiplier X (line t)/(line t-(p:ℂ))) ?_ ?_
  · simp only [div_eq_mul_inv]
    exact hM.1.fun_mul hc.aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hle t)
theorem right_edge_xi (Y : ℝ) (hY : 1<Y) :
    integralMoment (fun t => multiplier (Real.sqrt 2*Y) (line t)*logDeriv xi (line t)) =
      1-multiplier (Real.sqrt 2*Y) (-1) + gammaResidue Y 1 - (eulerMoment Y 0:ℂ) := by
  let X := Real.sqrt 2*Y
  have hx : 0<X := by dsimp [X]; positivity
  let M := fun t : ℝ => multiplier X (line t)
  let A := fun t : ℝ => M t/(line t-1)
  let B := fun t : ℝ => M t/(line t-(-1))
  let C := fun t : ℝ => M t*digamma (line t+2)
  let E := fun t : ℝ => M t*(-logDeriv (latticeL 0) (line t))
  let P := fun t : ℝ => M t*(-(Real.log Real.pi:ℂ))
  have hA : Integrable A := by simpa only [A,M,Complex.ofReal_one] using pole_integrable X hx 1 le_rfl
  have hB : Integrable B := by
    simpa only [B,M,Complex.ofReal_neg,Complex.ofReal_one] using pole_integrable X hx (-1) (by norm_num)
  have hC : Integrable C := by
    simpa only [C,M,Nat.reduceMul,Nat.cast_ofNat] using A263979GammaContour.right_gamma_integrable X hx 1
  have hE : Integrable E := right_integrable 0 X hx
  have hM : Integrable M := multiplier_vertical X hx
  have hP : Integrable P := hM.mul_const _
  have pA : integralMoment A = 1 := (A263979Contour.gaussian_one_pole Y hY.le 1 (by norm_num)).trans
    (multiplier_one X)
  have pB : integralMoment B = multiplier X (-1) := A263979Contour.gaussian_one_pole Y hY.le (-1) (by norm_num)
  have pC : integralMoment C = gammaResidue Y 1 := by
    simpa only [integralMoment,normalization,C,M,X,gammaResidue,Nat.reduceMul,Nat.cast_ofNat] using
      A263979GammaContour.right_gamma Y hY 1 (by decide)
  have pE : integralMoment E = (eulerMoment Y 0:ℂ) := right_edge Y (by linarith) 0
  have pP : integralMoment P = 0 := by
    have h : ∫ t : ℝ, M t = 0 := integral_zero Y hY.le
    rw [integralMoment,integral_mul_const,h,zero_mul,mul_zero]
  have he : (fun t => M t*logDeriv xi (line t)) =
      (fun t => ((A t-B t)+C t-E t)+P t) := by
    funext t
    rw [xi_logDeriv_shifted _ (by simp)]
    dsimp only [A,B,C,E,P]
    rw [sub_neg_eq_add]
    ring
  change integralMoment _ = 1-multiplier X (-1)+gammaResidue Y 1-(eulerMoment Y 0:ℂ)
  rw [show (fun t => multiplier (Real.sqrt 2*Y) (line t)*logDeriv xi (line t)) = _ from he,
    show integralMoment (fun t => A t-B t+C t-E t+P t) = integralMoment (fun t => A t-B t+C t-E t) + integralMoment P from integralMoment_add (((hA.sub hB).add hC).sub hE) hP,
    show integralMoment (fun t => A t-B t+C t-E t) = integralMoment (fun t => A t-B t+C t) - integralMoment E from integralMoment_sub ((hA.sub hB).add hC) hE,
    show integralMoment (fun t => A t-B t+C t) = integralMoment (fun t => A t-B t) + integralMoment C from integralMoment_add (hA.sub hB) hC,integralMoment_sub hA hB,pA,pB,pC,pE,pP,add_zero]
end
end A263979Hecke.ZeroMode
end

/- ContourChildren -/
section
namespace A263979ConstantTransfer
open Complex A263979Hecke A263979ConstantMode A263979Hecke.ZeroMode
open A263979ContourAssembly A263979HighZeros A263979EulerContour Finset
noncomputable section
private theorem euler_mass_zero (Y : ℝ) :
    eulerMoment Y 0 = ∑ e ∈ annularPowers Y,
      (radialWeight Y (e.1^e.2:ℕ)/(e.1:ℝ)^e.2) * Real.log e.1 *
        (if e.1=2 then 1 else if e.1%4=1 then 2 else if Even e.2 then 2 else 0) := by
  unfold eulerMoment
  apply sum_congr rfl
  intro e _
  simp only [localTrace, pow_zero, Nat.cast_zero,
    mul_zero, zero_mul, Real.cos_zero, mul_one]
private theorem contour_remainder_bound (Y : ℝ) (hY : 8000000000 ≤ Y) :
    ‖gammaResidue Y 1 - multiplier (Real.sqrt 2*Y) (-1)‖ ≤ 1/10000 := by
  let X := Real.sqrt 2*Y
  have hroot : (1:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have hX : 2000 ≤ X := by
    calc
      _ ≤ Y := by linarith
      _ = 1*Y := (one_mul _).symm
      _ ≤ X := mul_le_mul_of_nonneg_right hroot (by linarith)
  have hΓ := (gammaResidue_norm_le Y hY 1).trans_lt
    (A263979HeckeBudget.gamma_budget hY (j:=1) (by decide))
  have hM := multiplier_neg_one_bound X (by linarith)
  have hsmall : (2:ℝ)/X^2 ≤ 1/1000000 := calc
    _ ≤ (2:ℝ)/2000^2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hX 2)
    _ ≤ _ := by norm_num
  exact (norm_sub_le _ _).trans (by linarith only [hΓ,hM,hsmall])
private def rightIntegral (F : ℂ → ℂ) (Y : ℝ) : ℂ :=
  integralMoment fun t => term (Real.sqrt 2*Y) A263979NarrowStrip.transform (line t).re (line t).im *
    logDeriv F (line t)
private theorem rightIntegral_eq (F : ℂ → ℂ) (Y : ℝ) : rightIntegral F Y =
    integralMoment (fun t => multiplier (Real.sqrt 2*Y) (line t) * logDeriv F (line t)) := by
  simp only [rightIntegral, multiplier_eq_term]
theorem contour_child : OMA.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro Y hY
  let R := gammaResidue Y 1 - multiplier (Real.sqrt 2*Y) (-1)
  have he : (eulerMoment Y 0:ℂ) = 1+R-rightIntegral xi Y := by
    have h := right_edge_xi Y (by linarith)
    rw [← rightIntegral_eq] at h
    dsimp only [R]
    linear_combination h
  refine ⟨R,contour_remainder_bound Y hY,?_⟩
  rw [euler_mass_zero,xi_eq] at he
  exact he
end
end A263979ConstantTransfer
end

theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R1.H1 := A263979ConstantTransfer.contour_child
