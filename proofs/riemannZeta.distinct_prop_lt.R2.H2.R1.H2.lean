import OMAReductions.R_riemannZeta_distinct_prop_lt_R2_H2_R1

/-!
# The zero-side Gram matrix of the Montgomery–Taylor window family is the prime-side matrix

Step `riemannZeta.distinct_prop_lt.R2.H2.R1.H2`: given Weil's explicit formula, each entry
`Σ_ρ m_ρ φ̂(γ_ρ − τ_k) φ̂(γ_ρ − τ_l)` of the Gram matrix of the window family `√(cos(√2 u/L))`, tapered at the ends of
`[-L/2, L/2]`, equals `∫ φ̂(τ − τ_k) φ̂(τ − τ_l) ν_X(τ) dτ`, for all large `T`.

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
* New in this file (namespace OMALeaf, and `ZetaS.FinalD.psiMT`): the window family and the Gram matrix written out
  over Mathlib only, and the bridge to them.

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

def q11 (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))

def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)

def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re

def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n) / Real.sqrt n * Real.cos (τ * Real.log n)

def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

def q81 (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

def q6 (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

structure ZeroConfig where

  carrier : Set ℂ

  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, q6 ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (q6 ρ) = mult ρ

  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * q11 f (q81 ρ) * (starRingEnd ℂ) (q11 g ((starRingEnd ℂ) (q81 ρ)))

def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier, Z.Wsummand f g ρ

end ZeroConfig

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

namespace Params

variable (P : Params) (T : ℝ)

def L : ℝ := P.lam * l T

def X : ℝ := Real.exp (P.L T)

def hgrid : ℝ := 2 * Real.pi / P.L T

def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊

def tau (k : ℤ) : ℝ := T + k * P.hgrid T

def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2

def phiHat (z : ℂ) : ℂ := q11 (fun u => (P.phi T u : ℂ)) z

def phiHatR (r : ℝ) : ℝ := (P.phiHat T (r : ℂ)).re

def fk (k : ℤ) (u : ℝ) : ℂ := (P.phi T u : ℂ) * Complex.exp (-(Complex.I * P.tau T k * u))

def Gentry (k l : ℤ) : ℝ :=
  ∫ τ : ℝ, P.phiHatR T (τ - P.tau T k) * P.phiHatR T (τ - P.tau T l) * nuX (P.X T) τ

def Gp : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => (P.Gentry T (k : ℤ) (l : ℤ) : ℂ)

end Params

namespace ZeroConfig

def Gsummand (Z : ZeroConfig) (P : Params) (T : ℝ) (k l : ℤ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * P.phiHat T (q81 ρ - P.tau T k) * P.phiHat T (q81 ρ - P.tau T l)

def Gz (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑' ρ : Z.carrier, Z.Gsummand P T k l ρ

end ZeroConfig

end Zeta23

end
end

section
noncomputable section

namespace Zeta23

theorem q26 : TaperProfile Real.smoothTransition where
  contDiff := Real.smoothTransition.contDiff
  monotone := Real.smoothTransition.monotone
  eq_zero := fun _ hx => Real.smoothTransition.zero_of_nonpos hx
  eq_one := fun _ hx => Real.smoothTransition.one_of_one_le hx

def q0 : ℝ → ℝ := Real.smoothTransition

theorem q19 : TaperProfile q0 := q26

end Zeta23

end
end

section
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

def q9 (Z : ZeroConfig) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => q11 f τ * conj (q11 g τ) * (nuX (Real.exp L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, q11 f τ * conj (q11 g τ) * (nuX (Real.exp L) τ : ℂ)

end Zeta23

end
end

section
open scoped ComplexConjugate
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

namespace GzGp

variable (P : Params) (T : ℝ)

lemma q47 (g : ℝ → ℂ) : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := by
  have h := Measure.integral_comp_mul_left g (-1)
  simp only [neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  exact h

lemma q107 (u : ℝ) : P.phi T (-u) = P.phi T u := by simp [Params.phi, abs_neg]

lemma q46 (k : ℤ) (z : ℂ) : q11 (P.fk T k) z = P.phiHat T (z - P.tau T k) := by
  unfold q11 Params.phiHat Params.fk q11
  congr 1
  ext u
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma q77 (z : ℂ) : P.phiHat T (conj z) = conj (P.phiHat T z) := by
  show (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = conj (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * z * (u : ℂ)))
  calc (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = ∫ u : ℝ, (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ)))) (-u) := by
        congr 1
        ext u
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
          q107, Complex.ofReal_neg, map_neg]
        congr 2
        ring
    _ = ∫ v : ℝ, conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) :=
        q47 (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))))
    _ = conj (∫ v : ℝ, (P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) := integral_conj

lemma q62 (r : ℝ) : P.phiHat T r = (P.phiHatR T r : ℂ) := by
  have h := q77 P T (r : ℂ)
  rw [Complex.conj_ofReal] at h
  have him : (P.phiHat T r).im = 0 := Complex.conj_eq_iff_im.mp h.symm
  apply Complex.ext
  · simp [Params.phiHatR]
  · simp [Params.phiHatR, him]

lemma fk_contDiff (hφC2 : ContDiff ℝ 2 (fun u => (P.phi T u : ℂ))) (k : ℤ) :
    ContDiff ℝ 2 (P.fk T k) := by
  unfold Params.fk
  apply hφC2.mul
  apply Complex.contDiff_exp.comp
  apply ContDiff.neg
  apply ContDiff.mul contDiff_const Complex.ofRealCLM.contDiff

lemma fk_tsupport (hφsupp : tsupport (P.phi T) ⊆ Icc (-(P.L T / 2)) (P.L T / 2)) (k : ℤ) :
    tsupport (P.fk T k) ⊆ Icc (-(P.L T / 2)) (P.L T / 2) := by
  refine (tsupport_mul_subset_left).trans (subset_trans (le_of_eq ?_) hφsupp)
  show tsupport (Complex.ofReal ∘ P.phi T) = tsupport (P.phi T)
  simp only [tsupport, Function.support_comp_eq Complex.ofReal (by simp) (P.phi T)]

lemma Gz_eq_W (Z : ZeroConfig) (k l : Fin (P.d T)) :
    Z.Gz P T k l = Z.W (P.fk T k) (P.fk T l) := by
  unfold ZeroConfig.Gz ZeroConfig.W ZeroConfig.Gsummand ZeroConfig.Wsummand
  congr 1
  ext ρ
  rw [q46, q46, ← Complex.conj_ofReal (P.tau T l), ← map_sub,
    q77, Complex.conj_conj, Complex.conj_ofReal]

lemma EFrhs_eq_Gp (k l : Fin (P.d T)) :
    (∫ τ : ℝ, q11 (P.fk T k) τ * conj (q11 (P.fk T l) τ) *
      (nuX (Real.exp (P.L T)) τ : ℂ)) = P.Gp T k l := by
  unfold Params.Gp Params.Gentry Params.X
  rw [← integral_complex_ofReal]
  congr 1
  ext τ
  rw [q46, q46, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    q62, q62, Complex.conj_ofReal]
  push_cast
  ring

end GzGp

theorem ZeroConfig.Gz_eq_Gp (Z : ZeroConfig) (P : Params) (T : ℝ)
    (hEF : q9 Z) (hL : 0 < P.L T)
    (hφC2 : ContDiff ℝ 2 (fun u => (P.phi T u : ℂ)))
    (hφsupp : tsupport (P.phi T) ⊆ Icc (-(P.L T / 2)) (P.L T / 2)) :
    Z.Gz P T = P.Gp T := by
  ext k l
  obtain ⟨-, -, hW⟩ := hEF (P.L T) hL (P.fk T k) (P.fk T l) (GzGp.fk_contDiff P T hφC2 k)
    (GzGp.fk_contDiff P T hφC2 l) (GzGp.fk_tsupport P T hφsupp k) (GzGp.fk_tsupport P T hφsupp l)
  rw [GzGp.Gz_eq_W, hW, GzGp.EFrhs_eq_Gp]

end Zeta23

end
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

noncomputable def q4 (ϱ : ℝ → ℝ) : ℝ := ⨆ x : ℝ, |deriv ϱ x|

noncomputable def l1Deriv2 (ϱ : ℝ → ℝ) : ℝ := ∫ x : ℝ, |deriv (deriv ϱ) x|

noncomputable def cRho (ϱ : ℝ → ℝ) : ℝ :=
  4 * (⨆ x : ℝ, |deriv ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv ϱ) x|

theorem q94 (ϱ : ℝ → ℝ) : cRho ϱ = 4 * q4 ϱ + 4 * l1Deriv2 ϱ := rfl

variable (ϱ : ℝ → ℝ) (L w : ℝ)

noncomputable def phi (u : ℝ) : ℝ := ϱ ((L / 2 - |u|) / w)

noncomputable def aConst : ℝ := L⁻¹ * ∫ u : ℝ, (phi ϱ L w u) ^ 2

section Basic
variable {ϱ L w}

theorem phi_even (u : ℝ) : phi ϱ L w (-u) = phi ϱ L w u := by
  simp [phi, abs_neg]

theorem phi_nonneg (hϱ : TaperProfile ϱ) (u : ℝ) : 0 ≤ phi ϱ L w u := hϱ.nonneg _

theorem phi_le_one (hϱ : TaperProfile ϱ) (u : ℝ) : phi ϱ L w u ≤ 1 := hϱ.le_one _

theorem phi_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phi ϱ L w u = 0 := by
  unfold phi
  apply hϱ.eq_zero
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

theorem q84 (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : |u| ≤ L / 2 - w) :
    phi ϱ L w u = 1 := by
  unfold phi
  apply hϱ.eq_one
  rw [ge_iff_le, le_div_iff₀ hw]
  linarith

theorem q64 (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    Function.support (phi ϱ L w) ⊆ Icc (-(L / 2)) (L / 2) := by
  intro u hu
  rw [Function.mem_support] at hu
  by_contra h
  apply hu (phi_eq_zero hϱ hw _)
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact le_trans (by linarith) (neg_le_abs u)
  · exact le_trans (by linarith) (le_abs_self u)

theorem phi_hasCompactSupport (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    HasCompactSupport (phi ϱ L w) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (q64 hϱ hw)

theorem q99 (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (u : ℝ) :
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
    funext (q99 hϱ hw hwL)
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
open scoped BigOperators ComplexConjugate
open Complex Set

noncomputable section

namespace Zeta23

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def q2 (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

structure ZetaSeam : Prop where

  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ q2 ρ

  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (q6 ρ)

  mult_reflect : ∀ ρ, IsNontrivialZero ρ → q2 (q6 ρ) = q2 ρ

  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

def q70 (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := q2
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

section seam_rfl
variable (hs : ZetaSeam) (T₁ T₂ : ℝ)

@[simp] lemma zetaZeros_carrier : (q70 hs).carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeros_mult : (q70 hs).mult = q2 := rfl

end seam_rfl

lemma IsNontrivialZero.not_trivial {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have := h.2.1
    simp at this
    linarith
  · rintro rfl
    simpa using h.2.2

end Zeta23

end
end

section
open Complex Set Filter Topology

noncomputable section

namespace Zeta23

lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1

lemma q18 {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top

theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ q2 ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := q18 hρ1
  unfold q2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega

lemma q22 (z : ℂ) :
    ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  by_cases hz : z = 1
  ·
    subst hz
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
      have : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
        hres.eventually_ne one_ne_zero
      exact this.mono fun s hs h => hs (by simp [h])
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨{s | s ∈ ({1}ᶜ : Set ℂ) → riemannZeta s ≠ 0}, hev, ?_⟩
    refine (Set.finite_empty).subset ?_
    rintro s ⟨hs, hs1, hz⟩
    exact hs hs1 hz
  · have hcod := (riemannZeta_analyticOnNhd_compl_one).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isConnected_compl_one.isPreconnected
    rcases hcod with hzero | hcod
    · exfalso
      have : riemannZeta 2 = 0 := hzero (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) this
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z hz
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs1, hs0⟩
      exact ⟨hst, hs1, by simpa using hs0⟩

theorem ZetaSeam.finite_window_holds (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using q22
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := by
    refine ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.not_trivial.2, hρ.1⟩

theorem ZetaSeam.of_reflect
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (q6 ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → q2 (q6 ρ) = q2 ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩

end Zeta23

end
end

section
open Complex
open scoped ComplexConjugate

namespace Zeta23

private lemma q45 {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  have hstar : star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star ((1 : ℂ) / (n : ℂ) ^ (conj s)) = 1 / (n : ℂ) ^ s
        rw [star_div₀, star_one, hpow]
        simp

theorem q43 {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have hd : DifferentiableAt ℂ riemannZeta (conj z) := differentiableAt_riemannZeta hz1
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact q45 hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]

private lemma q20 (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma q8 {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(q20 w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

theorem q36 (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(q20 w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(q8 hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), q8 hg, by simpa using hgne, ?_⟩
      filter_upwards [(q20 w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := q8 hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

theorem q35 {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [q43 (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := q36 _ _

private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

private lemma q50 : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

private lemma q95 {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero q50]
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      have h3 := mul_left_cancel₀ hπ h2
      rw [h3]
      push_cast
      ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsne
  unfold Efac
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hΓ) hcos

private lemma q79 {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl q50)
  have h2 : AnalyticAt ℂ Complex.Gamma s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    refine Complex.differentiableAt_Gamma z fun m => ?_
    intro h
    rw [h] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) s := by
      apply AnalyticAt.div_const
      exact analyticAt_const.mul analyticAt_id
    exact Complex.analyticAt_cos.comp hlin
  have h4 : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_const.mul h1
  exact (h4.mul h2).mul h3

theorem q28 {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w]
      (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := by
      intro n h
      rw [h] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp only [Complex.one_re] at hz
      exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
    unfold Efac
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]
      simp
    rw [this]
    simp
  have hEfac := q79 h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (q95 h0 h1)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := by
        by_cases hζw : AnalyticAt ℂ riemannZeta w
        · exact analyticOrderAt_mul hEfac hζw
        · exfalso
          exact hζw (by
            rw [analyticAt_iff_eventually_differentiableAt]
            have hne1 : w ≠ 1 := by
              intro h
              rw [h] at h1
              simp at h1
            filter_upwards [isOpen_compl_singleton.mem_nhds
              (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
            exact differentiableAt_riemannZeta (by simpa using hz))
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]

theorem q67 : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (q6 ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hρne : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [this] at h0
    simp at h0
  have hrefl_eq : q6 ρ = conj (1 - ρ) := by
    unfold q6
    rw [map_sub, map_one]
  constructor
  ·
    rw [hrefl_eq, q43 h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  ·
    unfold q6
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  ·
    unfold q6
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith

theorem q68 : ∀ ρ, IsNontrivialZero ρ → q2 (q6 ρ) = q2 ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : q6 ρ = conj (1 - ρ) := by
    unfold q6
    rw [map_sub, map_one]
  unfold q2
  rw [hrefl_eq, q35 h1subne, q28 h0 h1]

end Zeta23
end

section
noncomputable section

namespace Zeta23

theorem q106 : ZetaSeam := ZetaSeam.of_reflect q67 q68

def zetaZeroConfig : ZeroConfig := q70 q106

@[simp] lemma zetaZeroConfig_carrier : zetaZeroConfig.carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeroConfig_mult : zetaZeroConfig.mult = q2 := rfl

end Zeta23

end
end

section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

namespace Taper

section Norms
variable {ϱ : ℝ → ℝ} {L w : ℝ}

private lemma q16 {f : ℝ → ℝ} (hf : Monotone f) {y : ℝ}
    (hd : DifferentiableAt ℝ f y) : 0 ≤ deriv f y := by
  have h := hd.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases lt_or_gt_of_ne (hx : x ≠ y) with hlt | hgt
  · rw [slope_def_field]
    have h := div_nonneg (show (0 : ℝ) ≤ f y - f x by linarith [hf hlt.le])
      (show (0 : ℝ) ≤ y - x by linarith)
    rwa [show (f y - f x) / (y - x) = (f x - f y) / (x - y) by
      rw [← neg_sub (f x) (f y), ← neg_sub x y, neg_div_neg_eq]] at h
  · rw [slope_def_field]
    exact div_nonneg (by linarith [hf hgt.le]) (by linarith)

private lemma q3 (hϱ : TaperProfile ϱ) : Differentiable ℝ ϱ :=
  hϱ.contDiff.differentiable (by norm_num)

private lemma q25 (hϱ : TaperProfile ϱ) (_hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (phi ϱ L w) u = -(deriv ϱ ((L / 2 - u) / w) / w) := by
  have hev : phi ϱ L w =ᶠ[nhds u] (fun v => ϱ ((L / 2 - v) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    unfold phi
    rw [abs_of_pos hv]
  rw [hev.deriv_eq]
  have hg : HasDerivAt (fun v : ℝ => (L / 2 - v) / w) (-1 / w) u := by
    have h1 : HasDerivAt (fun v : ℝ => L / 2 - v) (-1) u := (hasDerivAt_id u).const_sub (L / 2)
    exact h1.div_const w
  have hϱd : HasDerivAt ϱ (deriv ϱ ((L / 2 - u) / w)) ((L / 2 - u) / w) :=
    (q3 hϱ _).hasDerivAt
  have hcomp : HasDerivAt (fun v : ℝ => ϱ ((L / 2 - v) / w))
      (deriv ϱ ((L / 2 - u) / w) * (-1 / w)) u := hϱd.comp u hg
  rw [hcomp.deriv]
  ring

private lemma q13 {F : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hF : ContDiff ℝ 1 F) (heven : ∀ u, F (-u) = F u)
    (hnonpos : ∀ u : ℝ, 0 < u → deriv F u ≤ 0)
    (hsupp : ∀ u : ℝ, L / 2 ≤ |u| → F u = 0) (hF0 : F 0 = 1) :
    ∫ u, |deriv F u| = 2 := by
  have hdcont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hodd : ∀ u : ℝ, deriv F (-u) = -(deriv F u) := by
    intro u
    have h1 : deriv (fun x : ℝ => F (-x)) u = -deriv F (-u) := deriv_comp_neg F u
    have h2 : (fun x : ℝ => F (-x)) = F := funext heven
    rw [h2] at h1
    linarith
  have hzero_out : ∀ u : ℝ, L / 2 < |u| → deriv F u = 0 := by
    intro u hu
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := isOpen_lt continuous_const continuous_abs
    have hev : F =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact hsupp v (le_of_lt hv)
    rw [hev.deriv_eq]
    simp
  have heqIcc : ∫ u, |deriv F u| = ∫ u in Icc (-(L / 2)) (L / 2), |deriv F u| := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have : L / 2 < |u| := by
      rcases hu with h | h
      · calc L / 2 < -u := by linarith
          _ ≤ |u| := neg_le_abs u
      · calc L / 2 < u := h
          _ ≤ |u| := le_abs_self u
    rw [hzero_out u this, abs_zero]
  have hIccIoc : ∫ u in Icc (-(L / 2)) (L / 2), |deriv F u|
      = ∫ u in (-(L / 2))..(L / 2), |deriv F u| := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u => |deriv F u|) MeasureTheory.volume a b :=
    fun a b => (hdcont.abs).intervalIntegrable a b
  have hsplit : ∫ u in (-(L / 2))..(L / 2), |deriv F u|
      = (∫ u in (-(L / 2))..(0 : ℝ), |deriv F u|) + ∫ u in (0 : ℝ)..(L / 2), |deriv F u| :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have hright : ∫ u in (0 : ℝ)..(L / 2), |deriv F u| = 1 := by
    have habs : ∫ u in (0 : ℝ)..(L / 2), |deriv F u|
        = ∫ u in (0 : ℝ)..(L / 2), -(deriv F u) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
        (by linarith)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      exact abs_of_nonpos (hnonpos u hu.1)
    rw [habs, intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hF.differentiable (by norm_num)).differentiableAt) (hdcont.intervalIntegrable _ _)]
    rw [hsupp (L / 2) (by rw [abs_of_pos (by linarith)]), hF0]
    ring
  have hleft : ∫ u in (-(L / 2))..(0 : ℝ), |deriv F u|
      = ∫ u in (0 : ℝ)..(L / 2), |deriv F u| := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
      (fun u => |deriv F u|)
    have h2 : (∫ x in (0 : ℝ)..(L / 2), |deriv F (-x)|)
        = ∫ x in (0 : ℝ)..(L / 2), |deriv F x| := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hodd, abs_neg]
    rw [← h2, h1]
    norm_num
  rw [heqIcc, hIccIoc, hsplit, hleft, hright]
  ring

theorem integral_abs_deriv_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (phi ϱ L w) u| = 2 := by
  refine q13 (by linarith) ((phi_contDiff hϱ hw hwL).of_le (by norm_num))
    phi_even (fun u hu => ?_) (fun u hu => phi_eq_zero hϱ hw hu) (q84 hϱ hw (by
      rw [abs_zero]; linarith))
  rw [q25 hϱ hw hu]
  have h1 : 0 ≤ deriv ϱ ((L / 2 - u) / w) :=
    q16 hϱ.monotone (q3 hϱ _)
  have h2 : 0 ≤ deriv ϱ ((L / 2 - u) / w) / w := div_nonneg h1 hw.le
  linarith

theorem integral_abs_deriv_phi_sq (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (fun u => phi ϱ L w u ^ 2) u| = 2 := by
  have hφ1 : ContDiff ℝ 1 (phi ϱ L w) := (phi_contDiff hϱ hw hwL).of_le (by norm_num)
  have hderiv_sq : ∀ u : ℝ, deriv (fun u => phi ϱ L w u ^ 2) u
      = 2 * phi ϱ L w u * deriv (phi ϱ L w) u := by
    intro u
    have hd : HasDerivAt (phi ϱ L w) (deriv (phi ϱ L w) u) u :=
      ((hφ1.differentiable (by norm_num)) u).hasDerivAt
    have hpow : HasDerivAt (fun v => phi ϱ L w v ^ 2)
        ((2 : ℕ) * phi ϱ L w u ^ (2 - 1) * deriv (phi ϱ L w) u) u := hd.pow 2
    rw [hpow.deriv]
    norm_num
  refine q13 (L := L) (by linarith) (hφ1.pow 2)
    (fun u => by rw [phi_even]) (fun u hu => ?_) (fun u hu => by
      rw [phi_eq_zero hϱ hw hu]; ring) (by
      rw [q84 hϱ hw (by rw [abs_zero]; linarith)]; ring)
  rw [hderiv_sq u]
  have h1 : 0 ≤ phi ϱ L w u := phi_nonneg hϱ u
  have h2 : deriv (phi ϱ L w) u ≤ 0 := by
    rw [q25 hϱ hw hu]
    have := q16 hϱ.monotone
      (q3 hϱ ((L / 2 - u) / w))
    have h3 : 0 ≤ deriv ϱ ((L / 2 - u) / w) / w := div_nonneg this hw.le
    linarith
  nlinarith

private lemma q34 (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact hϱ.eq_zero v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp

private lemma q30 (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact hϱ.eq_one v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp

private lemma q60 (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact q34 hϱ hv
  rw [hev.deriv_eq]
  simp

private lemma q58 (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact q30 hϱ hv
  rw [hev.deriv_eq]
  simp

private lemma q14 (hϱ : TaperProfile ϱ) : Continuous (deriv ϱ) :=
  hϱ.contDiff.continuous_deriv (by norm_num)

private lemma q55 (hϱ : TaperProfile ϱ) :
    BddAbove (Set.range fun x => |deriv ϱ x|) := by
  have hcs : HasCompactSupport (deriv ϱ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact hx (q34 hϱ h)
    · exact hx (q30 hϱ h)
  exact (q14 hϱ).abs.bddAbove_range_of_hasCompactSupport
    (hcs.comp_left (g := fun t => |t|) abs_zero)

private lemma q29 (hϱ : TaperProfile ϱ) (y : ℝ) : |deriv ϱ y| ≤ q4 ϱ :=
  le_ciSup (q55 hϱ) y

private lemma q51 (hϱ : TaperProfile ϱ) : 0 ≤ q4 ϱ :=
  le_trans (abs_nonneg _) (q29 hϱ 0)

private lemma q53 (ϱ : ℝ → ℝ) : 0 ≤ l1Deriv2 ϱ :=
  MeasureTheory.integral_nonneg fun _ => abs_nonneg _

private lemma q41 (_hϱ : TaperProfile ϱ) (v : ℝ) :
    deriv (phi ϱ L w) (-v) = -(deriv (phi ϱ L w) v) := by
  have h1 : deriv (fun x : ℝ => phi ϱ L w (-x)) v = -deriv (phi ϱ L w) (-v) :=
    deriv_comp_neg _ _
  have h2 : (fun x : ℝ => phi ϱ L w (-x)) = phi ϱ L w := funext fun x => phi_even x
  rw [h2] at h1
  linarith

theorem q74 (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) (u : ℝ) :
    |deriv (phi ϱ L w) u| ≤ q4 ϱ / w := by
  have key : ∀ v : ℝ, 0 < v → |deriv (phi ϱ L w) v| ≤ q4 ϱ / w := by
    intro v hv
    rw [q25 hϱ hw hv, abs_neg, abs_div, abs_of_pos hw]
    gcongr
    exact q29 hϱ _
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have heq : deriv (phi ϱ L w) u = -(deriv (phi ϱ L w) (-u)) := by
      have := q41 hϱ (L := L) (w := w) (-u)
      rwa [neg_neg] at this
    rw [heq, abs_neg]
    exact key (-u) (by linarith)
  · subst hu
    have h0 : deriv (phi ϱ L w) 0 = 0 := by
      have := q41 hϱ (L := L) (w := w) 0
      rw [neg_zero] at this
      linarith
    rw [h0, abs_zero]
    have := q51 hϱ
    positivity
  · exact key u hu

private lemma q87 (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (phi ϱ L w)) u = deriv (deriv ϱ) ((L / 2 - u) / w) / w ^ 2 := by
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun v => -(deriv ϱ ((L / 2 - v) / w) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact q25 hϱ hw hv
  rw [hev.deriv_eq]
  have hg : HasDerivAt (fun v : ℝ => (L / 2 - v) / w) (-1 / w) u := by
    have h1 : HasDerivAt (fun v : ℝ => L / 2 - v) (-1) u := (hasDerivAt_id u).const_sub (L / 2)
    exact h1.div_const w
  have hd2 : HasDerivAt (deriv ϱ) (deriv (deriv ϱ) ((L / 2 - u) / w)) ((L / 2 - u) / w) :=
    ((hϱ.contDiff.deriv' (n := 2)).differentiable (by norm_num) _).hasDerivAt
  have hcomp0 : HasDerivAt ((deriv ϱ) ∘ fun v : ℝ => (L / 2 - v) / w)
      (deriv (deriv ϱ) ((L / 2 - u) / w) * (-1 / w)) u := hd2.comp u hg
  have hcomp : HasDerivAt (fun v : ℝ => deriv ϱ ((L / 2 - v) / w))
      (deriv (deriv ϱ) ((L / 2 - u) / w) * (-1 / w)) u := hcomp0
  have hneg : HasDerivAt (fun v : ℝ => -(deriv ϱ ((L / 2 - v) / w) / w))
      (-(deriv (deriv ϱ) ((L / 2 - u) / w) * (-1 / w) / w)) u := (hcomp.div_const w).neg
  rw [hneg.deriv]
  field_simp

private lemma q44 {G : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hcont : Continuous G)
    (habs_even : ∀ u, |G (-u)| = |G u|) (hzero : ∀ u : ℝ, L / 2 < |u| → G u = 0) :
    ∫ u, |G u| = 2 * ∫ u in (0 : ℝ)..(L / 2), |G u| := by
  have heqIcc : ∫ u, |G u| = ∫ u in Icc (-(L / 2)) (L / 2), |G u| := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L / 2 < |u| := by
      rcases hu with h | h
      · calc L / 2 < -u := by linarith
          _ ≤ |u| := neg_le_abs u
      · calc L / 2 < u := h
          _ ≤ |u| := le_abs_self u
    rw [hzero u habs, abs_zero]
  have hIccIoc : ∫ u in Icc (-(L / 2)) (L / 2), |G u|
      = ∫ u in (-(L / 2))..(L / 2), |G u| := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u => |G u|) MeasureTheory.volume a b :=
    fun a b => (hcont.abs).intervalIntegrable a b
  have hsplit : ∫ u in (-(L / 2))..(L / 2), |G u|
      = (∫ u in (-(L / 2))..(0 : ℝ), |G u|) + ∫ u in (0 : ℝ)..(L / 2), |G u| :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have hleft : ∫ u in (-(L / 2))..(0 : ℝ), |G u| = ∫ u in (0 : ℝ)..(L / 2), |G u| := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
      (fun u => |G u|)
    have h2 : (∫ x in (0 : ℝ)..(L / 2), |G (-x)|) = ∫ x in (0 : ℝ)..(L / 2), |G x| :=
      intervalIntegral.integral_congr fun x _ => habs_even x
    rw [← h2, h1]
    norm_num
  rw [heqIcc, hIccIoc, hsplit, hleft]
  ring

private lemma q17 (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (deriv (phi ϱ L w)) :=
  (phi_contDiff hϱ hw hwL).deriv' (n := 2)

private lemma q78 (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (v : ℝ) :
    deriv (deriv (phi ϱ L w)) (-v) = deriv (deriv (phi ϱ L w)) v := by
  have h1 : deriv (fun x : ℝ => deriv (phi ϱ L w) (-x)) v
      = -deriv (deriv (phi ϱ L w)) (-v) := deriv_comp_neg _ _
  have h2 : (fun x : ℝ => deriv (phi ϱ L w) (-x)) = fun x => -(deriv (phi ϱ L w) x) :=
    funext (q41 hϱ)
  rw [h2] at h1
  have h3 : deriv (fun x : ℝ => -(deriv (phi ϱ L w) x)) v
      = -(deriv (deriv (phi ϱ L w)) v) :=
    ((((q17 hϱ hw hwL).differentiable (by norm_num)) v).hasDerivAt.neg).deriv
  rw [h3] at h1
  linarith

private lemma q61 (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ}
    (hu : L / 2 < |u|) : deriv (deriv (phi ϱ L w)) u = 0 := by
  have hopen : IsOpen {v : ℝ | L / 2 < |v|} := isOpen_lt continuous_const continuous_abs
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    have hφ0 : phi ϱ L w =ᶠ[nhds v] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hv] with x hx
      exact phi_eq_zero hϱ hw (le_of_lt hx)
    rw [hφ0.deriv_eq]
    simp
  rw [hev.deriv_eq]
  simp

theorem integral_abs_deriv2_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (deriv (phi ϱ L w)) u| = 2 * l1Deriv2 ϱ / w := by
  have hL : (0 : ℝ) < L := by linarith
  have hcont2 : Continuous (deriv (deriv (phi ϱ L w))) :=
    (q17 hϱ hw hwL).continuous_deriv (by norm_num)
  rw [q44 hL hcont2
    (fun u => by rw [q78 hϱ hw hwL]) (fun u hu => q61 hϱ hw hu)]
  have hcongr : ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv (phi ϱ L w)) u|
      = ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
      (by linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [q87 hϱ hw hu.1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]
  rw [hcongr]
  have hsub1 : ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2
      = ∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)| / w ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := L / 2)
      (fun y => |deriv (deriv ϱ) (y / w)| / w ^ 2) (L / 2)
    simpa using h
  rw [hsub1]
  have hdiv : ∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)| / w ^ 2
      = (∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)|) / w ^ 2 :=
    intervalIntegral.integral_div _ _
  rw [hdiv]
  have hsub2 : ∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)|
      = w * ∫ y in (0 : ℝ)..(L / (2 * w)), |deriv (deriv ϱ) y| := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := L / 2)
      (f := fun y => |deriv (deriv ϱ) y|) (ne_of_gt hw)
    rw [h, smul_eq_mul]
    norm_num [div_div]
  rw [hsub2]
  have hfull : ∫ y in (0 : ℝ)..(L / (2 * w)), |deriv (deriv ϱ) y| = l1Deriv2 ϱ := by
    have hone : (1 : ℝ) ≤ L / (2 * w) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    unfold l1Deriv2
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm.symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [q60 hϱ h, abs_zero]
    · rw [q58 hϱ (by linarith), abs_zero]
  rw [hfull]
  field_simp

theorem integral_abs_deriv2_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u| ≤ cRho ϱ / w := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hφ := phi_contDiff hϱ hw0 hwL
  have hφd : Differentiable ℝ (phi ϱ L w) := hφ.differentiable (by norm_num)
  have hφ'c : ContDiff ℝ 2 (deriv (phi ϱ L w)) := q17 hϱ hw0 hwL
  have hφ'd : Differentiable ℝ (deriv (phi ϱ L w)) := hφ'c.differentiable (by norm_num)
  have hφ'cont : Continuous (deriv (phi ϱ L w)) := hφ'c.continuous
  have hφ''cont : Continuous (deriv (deriv (phi ϱ L w))) := hφ'c.continuous_deriv (by norm_num)
  have hφcs := phi_hasCompactSupport hϱ (L := L) hw0
  have hφ'cs : HasCompactSupport (deriv (phi ϱ L w)) := hφcs.deriv
  have hφ''cs : HasCompactSupport (deriv (deriv (phi ϱ L w))) := hφ'cs.deriv
  have hsq1 : deriv (fun v => phi ϱ L w v ^ 2)
      = fun v => 2 * phi ϱ L w v * deriv (phi ϱ L w) v := by
    funext v
    have hd : HasDerivAt (phi ϱ L w) (deriv (phi ϱ L w) v) v := (hφd v).hasDerivAt
    have hpow : HasDerivAt (fun x => phi ϱ L w x ^ 2)
        ((2 : ℕ) * phi ϱ L w v ^ (2 - 1) * deriv (phi ϱ L w) v) v := hd.pow 2
    rw [hpow.deriv]
    norm_num
  have hid : ∀ u : ℝ, deriv (deriv (fun v => phi ϱ L w v ^ 2)) u
      = 2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u
        + 2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u := by
    intro u
    rw [hsq1]
    have h1 : HasDerivAt (fun v => 2 * phi ϱ L w v) (2 * deriv (phi ϱ L w) u) u :=
      (hφd u).hasDerivAt.const_mul 2
    have h2 : HasDerivAt (deriv (phi ϱ L w)) (deriv (deriv (phi ϱ L w)) u) u :=
      (hφ'd u).hasDerivAt
    have h3 : HasDerivAt (fun v => 2 * phi ϱ L w v * deriv (phi ϱ L w) v)
        (2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u
          + 2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u) u := by
      exact h1.mul h2
    rw [h3.deriv]
  have hint_absphi' : MeasureTheory.Integrable (fun u => |deriv (phi ϱ L w) u|) :=
    (hφ'cont.abs).integrable_of_hasCompactSupport
      (hφ'cs.comp_left (g := fun t => |t|) abs_zero)
  have hint_absphi'' : MeasureTheory.Integrable (fun u => |deriv (deriv (phi ϱ L w)) u|) :=
    (hφ''cont.abs).integrable_of_hasCompactSupport
      (hφ''cs.comp_left (g := fun t => |t|) abs_zero)
  have hφsqc : ContDiff ℝ 3 (fun v => phi ϱ L w v ^ 2) := hφ.pow 2
  have hφsq''cont : Continuous (deriv (deriv (fun v => phi ϱ L w v ^ 2))) :=
    (hφsqc.deriv' (n := 2)).continuous_deriv (by norm_num)
  have hφsqcs : HasCompactSupport (fun v => phi ϱ L w v ^ 2) :=
    hφcs.comp_left (g := fun t => t ^ 2) (by norm_num)
  have hφsq''cs : HasCompactSupport (deriv (deriv (fun v => phi ϱ L w v ^ 2))) :=
    hφsqcs.deriv.deriv
  have hint_lhs : MeasureTheory.Integrable
      (fun u => |deriv (deriv (fun v => phi ϱ L w v ^ 2)) u|) :=
    (hφsq''cont.abs).integrable_of_hasCompactSupport
      (hφsq''cs.comp_left (g := fun t => |t|) abs_zero)
  have hmaj : MeasureTheory.Integrable
      (fun u => 2 * (q4 ϱ / w) * |deriv (phi ϱ L w) u|
        + 2 * |deriv (deriv (phi ϱ L w)) u|) :=
    (hint_absphi'.const_mul _).add (hint_absphi''.const_mul 2)
  calc ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u|
      ≤ ∫ u, (2 * (q4 ϱ / w) * |deriv (phi ϱ L w) u|
          + 2 * |deriv (deriv (phi ϱ L w)) u|) := by
        refine MeasureTheory.integral_mono hint_lhs hmaj fun u => ?_
        rw [hid u]
        have hsup := q74 hϱ hw0 hwL u
        have h1 : |2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u|
            ≤ 2 * (q4 ϱ / w) * |deriv (phi ϱ L w) u| := by
          rw [abs_mul, abs_mul]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          have habs0 : (0 : ℝ) ≤ |deriv (phi ϱ L w) u| := abs_nonneg _
          have := mul_le_mul_of_nonneg_right hsup habs0
          nlinarith
        have h2 : |2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u|
            ≤ 2 * |deriv (deriv (phi ϱ L w)) u| := by
          rw [abs_mul, abs_mul]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          have hφ01 : |phi ϱ L w u| ≤ 1 := by
            rw [abs_of_nonneg (phi_nonneg hϱ u)]
            exact phi_le_one hϱ u
          have habs0 : (0 : ℝ) ≤ |deriv (deriv (phi ϱ L w)) u| := abs_nonneg _
          nlinarith
        exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    _ = 2 * (q4 ϱ / w) * (∫ u, |deriv (phi ϱ L w) u|)
        + 2 * ∫ u, |deriv (deriv (phi ϱ L w)) u| := by
        rw [MeasureTheory.integral_add (hint_absphi'.const_mul _) (hint_absphi''.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = 2 * (q4 ϱ / w) * 2 + 2 * (2 * l1Deriv2 ϱ / w) := by
        rw [integral_abs_deriv_phi hϱ hw0 hwL, integral_abs_deriv2_phi hϱ hw0 hwL]
    _ = cRho ϱ / w := by
        rw [q94]
        field_simp
        ring

theorem four_le_cRho (hϱ : TaperProfile ϱ) : 4 ≤ cRho ϱ := by
  have hl1 := q53 ϱ
  have hftc : ∫ y in (0 : ℝ)..1, deriv ϱ y = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => q3 hϱ x)
      ((q14 hϱ).intervalIntegrable _ _)]
    rw [hϱ.eq_one 1 le_rfl, hϱ.eq_zero 0 le_rfl]
    ring
  have hone : (1 : ℝ) ≤ q4 ϱ := by
    have hle : ∫ y in (0 : ℝ)..1, deriv ϱ y ≤ ∫ y in (0 : ℝ)..1, q4 ϱ := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((q14 hϱ).intervalIntegrable _ _) intervalIntegrable_const
        fun x _ => ?_
      exact le_trans (le_abs_self _) (q29 hϱ x)
    rw [hftc] at hle
    simpa using hle
  rw [q94]
  linarith

theorem two_mul_l1Deriv2_le_cRho (hϱ : TaperProfile ϱ) : 2 * l1Deriv2 ϱ ≤ cRho ϱ := by
  have hl1 := q53 ϱ
  have hsup := q51 hϱ
  rw [q94]
  linarith

end Norms

section AB
variable {ϱ : ℝ → ℝ} {L w : ℝ}

private lemma L_pos (hw : 0 < w) (hwL : 2 * w ≤ L) : (0 : ℝ) < L := by linarith

private lemma q66 (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun u => phi ϱ L w u ^ n) :=
  ((phi_continuous hϱ hw hwL).pow n).integrable_of_hasCompactSupport
    ((phi_hasCompactSupport hϱ hw).comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))

theorem aConst_le_one (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    aConst ϱ L w ≤ 1 := by
  have hL := L_pos hw hwL
  unfold aConst
  have hsupp : ∀ u ∉ Icc (-(L / 2)) (L / 2), phi ϱ L w u ^ 2 = 0 := by
    intro u hu
    have : phi ϱ L w u = 0 := by
      apply phi_eq_zero hϱ hw
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h | h
      · calc L / 2 ≤ -u := by linarith
          _ ≤ |u| := neg_le_abs u
      · calc L / 2 ≤ u := by linarith
          _ ≤ |u| := le_abs_self u
    rw [this]
    ring
  have heq : ∫ u : ℝ, phi ϱ L w u ^ 2 = ∫ u in Icc (-(L / 2)) (L / 2), phi ϱ L w u ^ 2 :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hle : ∫ u in Icc (-(L / 2)) (L / 2), phi ϱ L w u ^ 2
      ≤ ∫ u in Icc (-(L / 2)) (L / 2), (1 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on
      ((q66 hϱ hw hwL (by norm_num)).integrableOn)
      (MeasureTheory.integrableOn_const (by simp)) measurableSet_Icc fun u _ => ?_
    have h0 := phi_nonneg hϱ (L := L) (w := w) u
    have h1 := phi_le_one hϱ (L := L) (w := w) u
    nlinarith
  have hvol : ∫ u in Icc (-(L / 2)) (L / 2), (1 : ℝ) = L := by
    rw [MeasureTheory.setIntegral_const]
    rw [MeasureTheory.measureReal_def, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    rw [smul_eq_mul, mul_one]
    ring
  calc L⁻¹ * ∫ u : ℝ, phi ϱ L w u ^ 2 ≤ L⁻¹ * L := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (le_trans hle (le_of_eq hvol)) (by positivity)
    _ = 1 := inv_mul_cancel₀ hL.ne'

end AB

end Taper

end Zeta23
end

section
open Filter Topology

noncomputable section

namespace Zeta23


section M1


def q5 (ϱ : ℝ → ℝ) (lam : ℝ) : Params := ⟨ϱ, lam, 1⟩

lemma q57 {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (q5 ϱ lam).Valid := ⟨hϱ, h0, h1, le_rfl⟩

end M1




end Zeta23

end
end

section
noncomputable section

open Complex MeasureTheory Real Set Filter Topology

namespace Zeta23

structure q24 (v : ℝ → ℝ) (L w c : ℝ) : Prop where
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

namespace q24


variable {v : ℝ → ℝ} {L w c : ℝ}

section Basic
variable (hW : q24 v L w c)
include hW

lemma eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc (-(L / 2)) (L / 2)) : v u = 0 := by
  apply hW.support
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]

lemma support_subset : Function.support v ⊆ Icc (-(L / 2)) (L / 2) := fun u hu => by
  by_contra h
  exact hu (hW.eq_zero_of_not_mem h)

lemma vC_contDiff : ContDiff ℝ 2 (fun u => (v u : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp hW.contDiff
  simpa [Function.comp_def] using this

end Basic





end q24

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

def _root_.Zeta23.Params.phiV (P : Params) (v : ℝ → ℝ) (T : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt (max 0 (v (u / P.L T))) * P.phi T u

def _root_.Zeta23.Params.atV (P : Params) (v : ℝ → ℝ) (T : ℝ) : Params :=
  ⟨fun x => P.phiV v T (P.L T / 2 - P.w * x), P.lam, P.w⟩

end XiPrime
end Zeta23

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Zeta23
namespace XiPrime

structure ModFactor (f : ℝ → ℝ) (L A B : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  B_nonneg : 0 ≤ B
  even : ∀ u, f (-u) = f u
  nonneg : ∀ u, 0 ≤ f u
  le_one : ∀ u, |u| ≤ L / 2 → f u ≤ 1
  antitone : AntitoneOn f (Icc 0 (L / 2))
  smooth : ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ 2 f (Ioo (-(L / 2 + δ)) (L / 2 + δ))
  deriv_le : ∀ u, |u| ≤ L / 2 → |deriv f u| ≤ A / L
  deriv2_le : ∀ u, |u| ≤ L / 2 → |deriv (deriv f) u| ≤ B / L ^ 2

def phiM (f : ℝ → ℝ) (ϱ : ℝ → ℝ) (L w : ℝ) (u : ℝ) : ℝ := f u * Taper.phi ϱ L w u

def cMod (ϱ : ℝ → ℝ) (A B : ℝ) : ℝ := Taper.cRho ϱ + A + A ^ 2 + B

variable {f : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w A B : ℝ}

theorem q71 (hf : ModFactor f L A B) (u : ℝ) : phiM f ϱ L w (-u) = phiM f ϱ L w u := by
  simp only [phiM, hf.even, Taper.phi_even]

theorem q37 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (u : ℝ) : 0 ≤ phiM f ϱ L w u :=
  mul_nonneg (hf.nonneg u) (Taper.phi_nonneg hϱ u)

theorem q10 (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phiM f ϱ L w u = 0 := by
  simp only [phiM, Taper.phi_eq_zero hϱ hw hu, mul_zero]

theorem q56 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ) :
    phiM f ϱ L w u ≤ 1 := by
  rcases le_or_gt (L / 2) |u| with hu | hu
  · rw [q10 hϱ hw hu]; exact zero_le_one
  · calc phiM f ϱ L w u ≤ 1 * 1 :=
          mul_le_mul (hf.le_one u hu.le) (Taper.phi_le_one hϱ u) (Taper.phi_nonneg hϱ u) zero_le_one
      _ = 1 := mul_one 1

theorem q15 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (phiM f ϱ L w) := by
  obtain ⟨δ, hδ, hsm⟩ := hf.smooth
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge |u| (L / 2 + δ) with hu | hu
  · have hmem : u ∈ Ioo (-(L / 2 + δ)) (L / 2 + δ) := by
      constructor <;> linarith [neg_abs_le u, le_abs_self u]
    have hfu : ContDiffAt ℝ 2 f u := hsm.contDiffAt (isOpen_Ioo.mem_nhds hmem)
    exact hfu.mul ((Taper.phi_contDiff hϱ hw hwL).of_le (by norm_num)).contDiffAt
  · have hopen : IsOpen {v : ℝ | L / 2 < |v|} := continuous_abs.isOpen_preimage _ isOpen_Ioi
    have hmem : u ∈ {v : ℝ | L / 2 < |v|} := by
      simp only [mem_setOf_eq]; linarith
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := 0)) ?_
    filter_upwards [hopen.mem_nhds hmem] with v hv
    exact q10 hϱ hw hv.le

theorem q85 (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    AntitoneOn (Taper.phi ϱ L w) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold Taper.phi
  apply hϱ.monotone
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  gcongr

theorem q52 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    AntitoneOn (phiM f ϱ L w) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  rcases le_or_gt (L / 2) y with hyL | hyL
  · rw [q10 hϱ hw (by rwa [abs_of_nonneg hy])]
    exact q37 hf hϱ x
  · unfold phiM
    refine mul_le_mul (hf.antitone ⟨hx, by linarith⟩ ⟨hy, hyL.le⟩ hxy)
      (q85 hϱ hw hx hy hxy) (Taper.phi_nonneg hϱ y) (hf.nonneg x)

theorem q12 {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hg : ContDiff ℝ 1 g) (heven : ∀ x, g (-x) = g x) (hanti : AntitoneOn g (Set.Ici 0))
    (h1 : ∀ x, g x ≤ 1) (hsupp : ∀ x, M ≤ |x| → g x = 0) :
    ∫ u, |deriv g u| ≤ 2 := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hderiv0 : ∀ x : ℝ, M < |x| → deriv g x = 0 := by
    intro x hx
    have hopen : IsOpen {v : ℝ | M < |v|} := (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hEq : g =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with v hv
      exact hsupp v (le_of_lt hv)
    rw [hEq.deriv_eq, deriv_const]
  have hodd : ∀ x : ℝ, |deriv g (-x)| = |deriv g x| := by
    intro x
    have hfe : (fun y : ℝ => g (-y)) = g := funext heven
    have h := deriv_comp_neg (f := g) (x := x)
    rw [hfe] at h
    have h' : deriv g (-x) = -deriv g x := by linarith
    rw [h', abs_neg]
  have habs : (fun u : ℝ => |deriv g u|) = fun u => (fun t => |deriv g t|) |u| := by
    funext u
    show |deriv g u| = |deriv g (|u|)|
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hodd]
  have hhalf : ∫ u, |deriv g u| = 2 * ∫ u in Set.Ioi 0, |deriv g u| := by
    conv_lhs => rw [habs]
    exact integral_comp_abs (f := fun t => |deriv g t|)
  have hcs : HasCompactSupport (deriv g) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    apply hderiv0
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hint : Integrable (fun u => |deriv g u|) :=
    (hd'.integrable_of_hasCompactSupport hcs).abs
  have hsplit : ∫ u in Set.Ioi 0, |deriv g u|
      = (∫ u in Set.Ioc 0 M, |deriv g u|) + ∫ u in Set.Ioi M, |deriv g u| := by
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hM.le]
  have hfar : ∫ u in Set.Ioi M, |deriv g u| = 0 := by
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hderiv0 x (by rw [abs_of_pos (lt_trans hM hx)]; exact hx), abs_zero]
  have hneg : ∀ x ∈ Set.Ioc 0 M, |deriv g x| = -deriv g x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hle : deriv g x ≤ 0 := by
      have hmem : Set.Ici (0:ℝ) ∈ nhds x := Ici_mem_nhds hx0
      rw [← derivWithin_of_mem_nhds hmem]
      exact hanti.derivWithin_nonpos
    rw [abs_of_nonpos hle]
  have hFTC : ∫ u in (0:ℝ)..M, deriv g u = g M - g 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) ((hd'.intervalIntegrable) 0 M)
  have hnear : ∫ u in Set.Ioc 0 M, |deriv g u| = g 0 - g M := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hneg]
    rw [← intervalIntegral.integral_of_le hM.le] at *
    rw [intervalIntegral.integral_neg, hFTC]
    ring
  have hgM : g M = 0 := hsupp M (by rw [abs_of_pos hM])
  have hg0 : g 0 ≤ 1 := h1 0
  rw [hhalf, hsplit, hfar, hnear, hgM]
  linarith

theorem q32 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ∫ u, |deriv (phiM f ϱ L w) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  exact q12 (by positivity : (0:ℝ) < L / 2)
    ((q15 hf hϱ hw hwL).of_le (by norm_num)) (q71 hf)
    (q52 hf hϱ hw) (q56 hf hϱ hw) (fun x hx => q10 hϱ hw hx)

theorem q27 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ∫ u, |deriv (fun u => phiM f ϱ L w u ^ 2) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  refine q12 (by positivity : (0:ℝ) < L / 2)
    (((q15 hf hϱ hw hwL).pow 2).of_le (by norm_num)) ?_ ?_ ?_ ?_
  · intro x; rw [q71 hf]
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ (q37 hf hϱ y) (q52 hf hϱ hw hx hy hxy) 2
  · intro x
    calc phiM f ϱ L w x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (q37 hf hϱ x) (q56 hf hϱ hw x) 2
      _ = 1 := one_pow 2
  · intro x hx
    rw [q10 hϱ hw hx, zero_pow two_ne_zero]

theorem q42 {F G : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hG : ContDiffOn ℝ 2 G U) {u : ℝ} (hu : u ∈ U) :
    deriv (deriv (fun v => F v * G v)) u
      = deriv (deriv F) u * G u + 2 * (deriv F u * deriv G u) + F u * deriv (deriv G) u := by
  have hFd : ∀ v ∈ U, DifferentiableAt ℝ F v := fun v hv =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hv)
  have hGd : ∀ v ∈ U, DifferentiableAt ℝ G v := fun v hv =>
    (hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hv)
  have hF' : ContDiffOn ℝ 1 (deriv F) U := hF.deriv_of_isOpen hU (by norm_num)
  have hG' : ContDiffOn ℝ 1 (deriv G) U := hG.deriv_of_isOpen hU (by norm_num)
  have hF'd : DifferentiableAt ℝ (deriv F) u :=
    (hF'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu)
  have hG'd : DifferentiableAt ℝ (deriv G) u :=
    (hG'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu)
  have h1 : deriv (fun v => F v * G v) =ᶠ[nhds u] fun v => deriv F v * G v + F v * deriv G v := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact deriv_mul (hFd v hv) (hGd v hv)
  rw [h1.deriv_eq]
  have hA : HasDerivAt (fun v => deriv F v * G v) (deriv (deriv F) u * G u + deriv F u * deriv G u) u :=
    hF'd.hasDerivAt.mul (hGd u hu).hasDerivAt
  have hB : HasDerivAt (fun v => F v * deriv G v) (deriv F u * deriv G u + F u * deriv (deriv G) u) u :=
    (hFd u hu).hasDerivAt.mul hG'd.hasDerivAt
  have hAB : HasDerivAt (fun v => deriv F v * G v + F v * deriv G v)
      ((deriv (deriv F) u * G u + deriv F u * deriv G u)
        + (deriv F u * deriv G u + F u * deriv (deriv G) u)) u := hA.add hB
  rw [hAB.deriv]; ring

theorem q69 {F G : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hG : ContDiffOn ℝ 2 G U) {u : ℝ} (hu : u ∈ U) :
    deriv (fun v => F v * G v) u = deriv F u * G u + F u * deriv G u :=
  deriv_mul ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu))
    ((hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu))

theorem q49 {H : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hz : ∀ v ∈ V, H v = 0)
    {u : ℝ} (hu : u ∈ V) : deriv H u = 0 ∧ deriv (deriv H) u = 0 := by
  have hd : ∀ v ∈ V, deriv H v = 0 := by
    intro v hv
    have : H =ᶠ[nhds v] fun _ => (0:ℝ) := by
      filter_upwards [hV.mem_nhds hv] with x hx using hz x hx
    rw [this.deriv_eq, deriv_const]
  refine ⟨hd u hu, ?_⟩
  have : deriv H =ᶠ[nhds u] fun _ => (0:ℝ) := by
    filter_upwards [hV.mem_nhds hu] with x hx using hd x hx
  rw [this.deriv_eq, deriv_const]

theorem q1 {h : ℝ → ℝ} (hc : Continuous h) (hcs : HasCompactSupport h) :
    Integrable (fun u => |h u|) :=
  (hc.abs).integrable_of_hasCompactSupport (hcs.comp_left (g := fun t => |t|) abs_zero)

theorem q7 {F G : ℝ → ℝ} {L δ A' B' : ℝ} (hδ : 0 < δ)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (hF : ContDiffOn ℝ 2 F (Ioo (-(L / 2 + δ)) (L / 2 + δ)))
    (hF0 : ∀ u, |u| ≤ L / 2 → |F u| ≤ 1) (hF1 : ∀ u, |u| ≤ L / 2 → |deriv F u| ≤ A')
    (hF2 : ∀ u, |u| ≤ L / 2 → |deriv (deriv F) u| ≤ B')
    (hG : ContDiff ℝ 2 G) (hGcs : HasCompactSupport G) (hGzero : ∀ u, L / 2 < |u| → G u = 0)
    (hH : ContDiff ℝ 2 (fun u => F u * G u)) (hHcs : HasCompactSupport (fun u => F u * G u)) :
    ∫ u, |deriv (deriv (fun u => F u * G u)) u|
      ≤ B' * (∫ u, |G u|) + 2 * A' * (∫ u, |deriv G u|) + ∫ u, |deriv (deriv G) u| := by
  set U : Set ℝ := Ioo (-(L / 2 + δ)) (L / 2 + δ) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  set H : ℝ → ℝ := fun u => F u * G u with hHdef

  have hpt : ∀ u, |deriv (deriv H) u| ≤ B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u| := by
    intro u
    rcases le_or_gt |u| (L / 2) with hu | hu
    · have huU : u ∈ U := by
        simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
      rw [q42 hU hF hG.contDiffOn huU]
      have h0 := hF0 u hu; have h1 := hF1 u hu; have h2 := hF2 u hu
      calc |deriv (deriv F) u * G u + 2 * (deriv F u * deriv G u) + F u * deriv (deriv G) u|
          ≤ |deriv (deriv F) u * G u| + |2 * (deriv F u * deriv G u)| + |F u * deriv (deriv G) u| :=
            abs_add_three _ _ _
        _ ≤ B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
            have hg0 := abs_nonneg (G u); have hg1 := abs_nonneg (deriv G u)
            have hg2 := abs_nonneg (deriv (deriv G) u)
            have e1 : |deriv (deriv F) u| * |G u| ≤ B' * |G u| := mul_le_mul_of_nonneg_right h2 hg0
            have e2 : 2 * (|deriv F u| * |deriv G u|) ≤ 2 * A' * |deriv G u| := by
              nlinarith [mul_le_mul_of_nonneg_right h1 hg1]
            have e3 : |F u| * |deriv (deriv G) u| ≤ |deriv (deriv G) u| := by
              nlinarith [mul_le_mul_of_nonneg_right h0 hg2]
            linarith
    · have hV : IsOpen {v : ℝ | L / 2 < |v|} := continuous_abs.isOpen_preimage _ isOpen_Ioi
      have hz : ∀ v ∈ {v : ℝ | L / 2 < |v|}, H v = 0 := fun v hv => by
        simp only [hHdef, hGzero v hv, mul_zero]
      rw [(q49 hV hz hu).2, abs_zero]
      positivity

  have hH2c : Continuous (deriv (deriv H)) := (hH.deriv' (n := 1)).continuous_deriv le_rfl
  have hG1c : Continuous (deriv G) := (hG.deriv' (n := 1)).continuous
  have hG2c : Continuous (deriv (deriv G)) := (hG.deriv' (n := 1)).continuous_deriv le_rfl
  have iH : Integrable (fun u => |deriv (deriv H) u|) := q1 hH2c hHcs.deriv.deriv
  have iG : Integrable (fun u => |G u|) := q1 hG.continuous hGcs
  have iG1 : Integrable (fun u => |deriv G u|) := q1 hG1c hGcs.deriv
  have iG2 : Integrable (fun u => |deriv (deriv G) u|) := q1 hG2c hGcs.deriv.deriv
  have iR : Integrable (fun u => B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u|) :=
    ((iG.const_mul B').add (iG1.const_mul (2 * A'))).add iG2
  calc ∫ u, |deriv (deriv H) u|
      ≤ ∫ u, (B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u|) := integral_mono iH iR hpt
    _ = B' * (∫ u, |G u|) + 2 * A' * (∫ u, |deriv G u|) + ∫ u, |deriv (deriv G) u| := by
        have s1 : ∫ u, (B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u|)
            = (∫ u, (B' * |G u| + 2 * A' * |deriv G u|)) + ∫ u, |deriv (deriv G) u| :=
          integral_add ((iG.const_mul B').add (iG1.const_mul (2 * A'))) iG2
        have s2 : ∫ u, (B' * |G u| + 2 * A' * |deriv G u|)
            = (∫ u, B' * |G u|) + ∫ u, 2 * A' * |deriv G u| :=
          integral_add (iG.const_mul B') (iG1.const_mul (2 * A'))
        rw [s1, s2, integral_const_mul, integral_const_mul]

theorem q59 (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |Taper.phi ϱ L w u| ≤ L := by
  have hL : 0 < L := by linarith
  have heq : ∫ u, |Taper.phi ϱ L w u| = ∫ u in Icc (-(L / 2)) (L / 2), |Taper.phi ϱ L w u| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L / 2 ≤ |u| := by
      rcases hu with h | h
      · linarith [neg_le_abs u]
      · linarith [le_abs_self u]
    rw [Taper.phi_eq_zero hϱ hw habs, abs_zero]
  rw [heq]
  calc ∫ u in Icc (-(L / 2)) (L / 2), |Taper.phi ϱ L w u|
      ≤ ∫ u in Icc (-(L / 2)) (L / 2), (1:ℝ) := by
        refine setIntegral_mono_on ?_ (by simp) measurableSet_Icc fun u _ => ?_
        · exact ((Taper.phi_continuous hϱ hw hwL).abs.integrableOn_Icc)
        · rw [abs_of_nonneg (Taper.phi_nonneg hϱ u)]; exact Taper.phi_le_one hϱ u
    _ = L := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring

theorem q48 (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |Taper.phi ϱ L w u ^ 2| ≤ L := by
  have hL : 0 < L := by linarith
  have ha := Taper.aConst_le_one hϱ hw hwL
  unfold Taper.aConst at ha
  have habs : (fun u => |Taper.phi ϱ L w u ^ 2|) = fun u => Taper.phi ϱ L w u ^ 2 :=
    funext fun u => abs_of_nonneg (sq_nonneg _)
  rw [habs]
  rwa [inv_mul_le_iff₀ hL, mul_one] at ha

theorem q73 (ϱ : ℝ → ℝ) : 0 ≤ Taper.l1Deriv2 ϱ := integral_nonneg fun _ => abs_nonneg _

theorem q21 (hϱ : TaperProfile ϱ) (hw : 0 < w) : HasCompactSupport (phiM f ϱ L w) :=
  (Taper.phi_hasCompactSupport hϱ (L := L) hw).mul_left

theorem ModFactor.abs_le_one (hf : ModFactor f L A B) (u : ℝ) (hu : |u| ≤ L / 2) : |f u| ≤ 1 := by
  rw [abs_of_nonneg (hf.nonneg u)]; exact hf.le_one u hu

theorem q31 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) : ∫ u, |deriv (deriv (phiM f ϱ L w)) u| ≤ cMod ϱ A B / w := by
  have hw0 : 0 < w := by linarith
  have h2wL : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨δ, hδ, hsm⟩ := hf.smooth
  have hmain := q7 (F := f) (G := Taper.phi ϱ L w) (L := L) hδ
    (div_nonneg hf.A_nonneg hL.le) (div_nonneg hf.B_nonneg (sq_nonneg L)) hsm hf.abs_le_one hf.deriv_le
    hf.deriv2_le ((Taper.phi_contDiff hϱ hw0 h2wL).of_le (by norm_num)) (Taper.phi_hasCompactSupport hϱ hw0)
    (fun u hu => Taper.phi_eq_zero hϱ hw0 hu.le) (q15 hf hϱ hw0 h2wL)
    (q21 hϱ hw0)
  have hI0 := q59 hϱ hw0 h2wL
  have hI1 : ∫ u, |deriv (Taper.phi ϱ L w) u| = 2 := Taper.integral_abs_deriv_phi hϱ hw0 h2wL
  have hI2 : ∫ u, |deriv (deriv (Taper.phi ϱ L w)) u| = 2 * Taper.l1Deriv2 ϱ / w :=
    Taper.integral_abs_deriv2_phi hϱ hw0 h2wL
  rw [hI1, hI2] at hmain
  have hc := Taper.two_mul_l1Deriv2_le_cRho hϱ
  have hl1 := q73 ϱ
  have hA := hf.A_nonneg; have hB := hf.B_nonneg
  refine hmain.trans ?_

  have e1 : B / L ^ 2 * ∫ u, |Taper.phi ϱ L w u| ≤ B / w := by
    calc B / L ^ 2 * ∫ u, |Taper.phi ϱ L w u| ≤ B / L ^ 2 * L := by gcongr
      _ = B / L := by field_simp
      _ ≤ B / w := div_le_div_of_nonneg_left hB hw0 (by linarith)
  have e2 : 2 * (A / L) * 2 ≤ A / w := by
    rw [show 2 * (A / L) * 2 = 4 * A / L by ring, div_le_div_iff₀ hL hw0]; nlinarith
  have e3 : 2 * Taper.l1Deriv2 ϱ / w ≤ Taper.cRho ϱ / w := div_le_div_of_nonneg_right hc hw0.le
  have e4 : 0 ≤ A ^ 2 / w := by positivity
  calc B / L ^ 2 * (∫ u, |Taper.phi ϱ L w u|) + 2 * (A / L) * 2 + 2 * Taper.l1Deriv2 ϱ / w
      ≤ B / w + A / w + Taper.cRho ϱ / w + A ^ 2 / w := by linarith
    _ = cMod ϱ A B / w := by simp only [cMod]; ring

theorem q65 : (fun u => phiM f ϱ L w u ^ 2) = fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2) := by
  funext u; simp only [phiM]; ring

theorem q23 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) : ∫ u, |deriv (deriv (fun u => phiM f ϱ L w u ^ 2)) u| ≤ cMod ϱ A B / w := by
  have hw0 : 0 < w := by linarith
  have h2wL : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨δ, hδ, hsm⟩ := hf.smooth
  set U : Set ℝ := Ioo (-(L / 2 + δ)) (L / 2 + δ) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have hcore : ∀ u, |u| ≤ L / 2 → u ∈ U := fun u hu => by
    simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hsm2 : ContDiffOn ℝ 2 (fun u => f u * f u) U := hsm.mul hsm
  have hA := hf.A_nonneg; have hB := hf.B_nonneg

  have hF0 : ∀ u, |u| ≤ L / 2 → |f u * f u| ≤ 1 := fun u hu => by
    rw [abs_mul]; have := hf.abs_le_one u hu; nlinarith [abs_nonneg (f u)]
  have hF1 : ∀ u, |u| ≤ L / 2 → |deriv (fun u => f u * f u) u| ≤ 2 * A / L := fun u hu => by
    rw [q69 hU hsm hsm (hcore u hu)]
    have h0 := hf.abs_le_one u hu; have h1 := hf.deriv_le u hu
    calc |deriv f u * f u + f u * deriv f u| = 2 * (|f u| * |deriv f u|) := by
          rw [show deriv f u * f u + f u * deriv f u = 2 * (f u * deriv f u) by ring, abs_mul, abs_mul,
            abs_two]
      _ ≤ 2 * (1 * (A / L)) := by gcongr
      _ = 2 * A / L := by ring
  have hF2 : ∀ u, |u| ≤ L / 2 → |deriv (deriv (fun u => f u * f u)) u| ≤ (2 * B + 2 * A ^ 2) / L ^ 2 :=
    fun u hu => by
    rw [q42 hU hsm hsm (hcore u hu)]
    have h0 := hf.abs_le_one u hu; have h1 := hf.deriv_le u hu; have h2 := hf.deriv2_le u hu
    have hd0 := abs_nonneg (deriv f u)
    calc |deriv (deriv f) u * f u + 2 * (deriv f u * deriv f u) + f u * deriv (deriv f) u|
        ≤ |deriv (deriv f) u * f u| + |2 * (deriv f u * deriv f u)| + |f u * deriv (deriv f) u| :=
          abs_add_three _ _ _
      _ = 2 * (|deriv (deriv f) u| * |f u|) + 2 * (|deriv f u| * |deriv f u|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]; ring
      _ ≤ 2 * (B / L ^ 2 * 1) + 2 * (A / L * (A / L)) := by gcongr
      _ = (2 * B + 2 * A ^ 2) / L ^ 2 := by field_simp

  have hφ := Taper.phi_contDiff hϱ hw0 h2wL
  have hG : ContDiff ℝ 2 (fun u => Taper.phi ϱ L w u ^ 2) := (hφ.pow 2).of_le (by norm_num)
  have hGcs : HasCompactSupport (fun u => Taper.phi ϱ L w u ^ 2) :=
    (Taper.phi_hasCompactSupport hϱ (L := L) hw0).comp_left (g := fun t => t ^ 2) (by norm_num)
  have hGzero : ∀ u, L / 2 < |u| → Taper.phi ϱ L w u ^ 2 = 0 := fun u hu => by
    rw [Taper.phi_eq_zero hϱ hw0 hu.le, zero_pow two_ne_zero]
  have hH : ContDiff ℝ 2 (fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2)) := by
    rw [← q65]; exact (q15 hf hϱ hw0 h2wL).pow 2
  have hHcs : HasCompactSupport (fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2)) := by
    rw [← q65]; exact (q21 hϱ hw0).comp_left (g := fun t => t ^ 2) (by norm_num)
  have hmain := q7 (F := fun u => f u * f u) (G := fun u => Taper.phi ϱ L w u ^ 2)
    (L := L) hδ (by positivity : (0:ℝ) ≤ 2 * A / L) (by positivity : (0:ℝ) ≤ (2 * B + 2 * A ^ 2) / L ^ 2)
    hsm2 hF0 hF1 hF2 hG hGcs hGzero hH hHcs
  rw [q65]
  have hI0 := q48 hϱ hw0 h2wL
  have hI1 : ∫ u, |deriv (fun u => Taper.phi ϱ L w u ^ 2) u| = 2 := Taper.integral_abs_deriv_phi_sq hϱ hw0 h2wL
  have hI2 : ∫ u, |deriv (deriv (fun u => Taper.phi ϱ L w u ^ 2)) u| ≤ Taper.cRho ϱ / w :=
    Taper.integral_abs_deriv2_phi_sq_le hϱ hw h2wL
  rw [hI1] at hmain
  refine hmain.trans ?_
  have e1 : (2 * B + 2 * A ^ 2) / L ^ 2 * ∫ u, |Taper.phi ϱ L w u ^ 2| ≤ (B + A ^ 2) / w := by
    calc (2 * B + 2 * A ^ 2) / L ^ 2 * ∫ u, |Taper.phi ϱ L w u ^ 2|
        ≤ (2 * B + 2 * A ^ 2) / L ^ 2 * L := by gcongr
      _ = (2 * B + 2 * A ^ 2) / L := by field_simp
      _ ≤ (B + A ^ 2) / w := by rw [div_le_div_iff₀ hL hw0]; nlinarith
  have e2 : 2 * (2 * A / L) * 2 ≤ A / w := by
    rw [show 2 * (2 * A / L) * 2 = 8 * A / L by ring, div_le_div_iff₀ hL hw0]; nlinarith
  calc (2 * B + 2 * A ^ 2) / L ^ 2 * (∫ u, |Taper.phi ϱ L w u ^ 2|) + 2 * (2 * A / L) * 2
        + ∫ u, |deriv (deriv (fun u => Taper.phi ϱ L w u ^ 2)) u|
      ≤ (B + A ^ 2) / w + A / w + Taper.cRho ϱ / w := by linarith
    _ = cMod ϱ A B / w := by simp only [cMod]; ring

theorem q93 (hϱ : TaperProfile ϱ) (hA : 0 ≤ A) (hB : 0 ≤ B) : 4 ≤ cMod ϱ A B := by
  have := Taper.four_le_cRho hϱ
  simp only [cMod]; nlinarith [sq_nonneg A]

theorem q88 (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    q24 (phiM f ϱ L w) L w (cMod ϱ A B) where
  one_le_w := hw
  w8 := hwL
  four_le_c := q93 hϱ hf.A_nonneg hf.B_nonneg
  even := q71 hf
  nonneg := q37 hf hϱ
  le_one := q56 hf hϱ (by linarith)
  contDiff := q15 hf hϱ (by linarith) (by linarith)
  support := fun _ hu => q10 hϱ (by linarith) hu
  l1_deriv := q32 hf hϱ (by linarith) (by linarith)
  l1_deriv_sq := q27 hf hϱ (by linarith) (by linarith)
  l1_deriv2 := q31 hf hϱ hw hwL
  l1_deriv2_sq := q23 hf hϱ hw hwL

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

@[simp] theorem atV_lam : (P.atV v T).lam = P.lam := rfl
@[simp] theorem atV_w : (P.atV v T).w = P.w := rfl
@[simp] theorem atV_L : (P.atV v T).L = P.L := rfl
@[simp] theorem atV_X : (P.atV v T).X = P.X := rfl

@[simp] theorem atV_hgrid : (P.atV v T).hgrid = P.hgrid := rfl
@[simp] theorem atV_d : (P.atV v T).d = P.d := rfl
@[simp] theorem atV_tau : (P.atV v T).tau = P.tau := rfl

theorem phiV_eq (u : ℝ) :
    P.phiV v T u = Real.sqrt (max 0 (v (u / P.L T))) * Taper.phi P.ϱ (P.L T) P.w u := rfl

theorem q101 (hv : ∀ s, v (-s) = v s) (u : ℝ) : P.phiV v T (-u) = P.phiV v T u := by
  simp only [phiV_eq, neg_div, hv, Taper.phi_even]

variable {P v}

theorem q109 (hw : P.w ≠ 0) (hv : ∀ s, v (-s) = v s) : (P.atV v T).phi T = P.phiV v T := by
  funext u
  show P.phiV v T (P.L T / 2 - P.w * ((P.lam * l T / 2 - |u|) / P.w)) = P.phiV v T u
  have e : P.L T / 2 - P.w * ((P.lam * l T / 2 - |u|) / P.w) = |u| := by
    simp only [Params.L]; field_simp; ring
  rw [e]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu]
    exact q101 P v T hv u

theorem atV_phi_valid (hP : P.Valid) (hv : ∀ s, v (-s) = v s) : (P.atV v T).phi T = P.phiV v T :=
  q109 T (by linarith [hP.one_le_w]) hv

theorem q63 (hP : P.Valid) : Filter.Tendsto P.L Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const (by positivity))
  exact (h.const_mul_atTop hP.lam_pos).congr fun T => by simp [Params.L, l]

theorem eventually_w8 (hP : P.Valid) : ∀ᶠ T in Filter.atTop, 8 * P.w ≤ P.L T :=
  (q63 hP).eventually_ge_atTop _

end Params
end Zeta23

end
end

section
noncomputable section

open Filter Complex Real Set MeasureTheory

namespace Zeta23
namespace XiPrime

variable {P : Params}

section generic

variable {v : ℝ → ℝ} {cW : ℝ} (hP : P.Valid) (hv : ∀ s, v (-s) = v s)
  (hW : ∀ T : ℝ, 8 * P.w ≤ P.L T → q24 (P.phiV v T) (P.L T) P.w cW)
  (ha : ∀ᶠ T in atTop, 1 / 2 ≤ (P.atV v T).a T)
include hP hv hW

theorem GzGpV_of' (Z : ZeroConfig) (hEF : q9 Z) {T : ℝ} (h8 : 8 * P.w ≤ P.L T) :
    Z.Gz (P.atV v T) T = (P.atV v T).Gp T := by
  have hL : 0 < P.L T := by linarith [hP.one_le_w]
  refine Z.Gz_eq_Gp (P.atV v T) T hEF hL ?_ ?_
  · rw [Params.atV_phi_valid T hP hv]; exact (hW T h8).vC_contDiff
  · rw [Params.atV_phi_valid T hP hv]; exact closure_minimal (hW T h8).support_subset isClosed_Icc

end generic

end XiPrime
end Zeta23

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace ZetaS
namespace CosWindow

open Zeta23 Zeta23.XiPrime

def cosW (α s : ℝ) : ℝ := Real.cos (α * s)

theorem q105 (α s : ℝ) : cosW α (-s) = cosW α s := by
  unfold cosW; rw [mul_neg, Real.cos_neg]

def hC (α L u : ℝ) : ℝ := cosW α (u / L)

def fC (α L u : ℝ) : ℝ := Real.sqrt (max 0 (cosW α (u / L)))

variable {α L : ℝ}

lemma q108 (u : ℝ) : fC α L (-u) = fC α L u := by
  simp only [fC, neg_div, q105]

lemma q102 (u : ℝ) : 0 ≤ fC α L u := Real.sqrt_nonneg _

lemma q103 (u : ℝ) : fC α L u ≤ 1 := by
  unfold fC
  rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt (max_le zero_le_one (Real.cos_le_one _))

lemma q91 (hα0 : 0 < α) (hL : 0 < L) (u : ℝ) : |α * (u / L)| = α * (|u| / L) := by
  rw [abs_mul, abs_div, abs_of_pos hα0, abs_of_pos hL]

lemma q39 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) : 0 < hC α L u := by
  unfold hC cosW
  have hu' : |u| < L / 2 + L / 10 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have hq : |u| / L < 3 / 5 := by rw [div_lt_iff₀ hL]; linarith
  have hb : |α * (u / L)| < π / 2 := by
    rw [q91 hα0 hL]
    have : α * (|u| / L) ≤ 8 / 5 * (|u| / L) := by gcongr
    have hpi := Real.pi_gt_three
    nlinarith [div_nonneg (abs_nonneg u) hL.le]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [neg_abs_le (α * (u / L)), le_abs_self (α * (u / L))]

lemma q100 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    17 / 25 ≤ hC α L u := by
  unfold hC cosW
  have hq : |u| / L ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith
  have hb : |α * (u / L)| ≤ 4 / 5 := by
    rw [q91 hα0 hL]
    calc α * (|u| / L) ≤ 8 / 5 * (1 / 2) := by
          apply mul_le_mul hα1 hq (div_nonneg (abs_nonneg u) hL.le) (by norm_num)
      _ = 4 / 5 := by norm_num
  have h := Real.one_sub_sq_div_two_le_cos (x := α * (u / L))
  have hsq : (α * (u / L)) ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith

lemma q86 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    4 / 5 ≤ fC α L u := by
  have h := q100 hα0 hα1 hL hu
  unfold fC
  rw [max_eq_right (by unfold hC at h; linarith)]
  refine Real.le_sqrt_of_sq_le ?_
  unfold hC at h; nlinarith

lemma q38 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) : fC α L u = Real.sqrt (hC α L u) := by
  show Real.sqrt (max 0 (hC α L u)) = _
  rw [max_eq_right (q39 hα0 hα1 hL hu).le]

lemma q97 : ContDiff ℝ ⊤ (hC α L) := by
  have : hC α L = fun u => Real.cos (α * (u / L)) := rfl
  rw [this]; fun_prop

lemma q40 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) :
    ContDiffOn ℝ 2 (fC α L) (Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) := by
  have h1 : ContDiffOn ℝ 2 (fun u => Real.sqrt (hC α L u)) (Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) :=
    ((q97 (α := α) (L := L)).of_le le_top).contDiffOn.sqrt
      fun u hu => (q39 hα0 hα1 hL hu).ne'
  exact h1.congr fun u hu => q38 hα0 hα1 hL hu

lemma q33 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) : fC α L u * fC α L u = hC α L u := by
  rw [q38 hα0 hα1 hL hu, ← sq, Real.sq_sqrt (q39 hα0 hα1 hL hu).le]

lemma q89 (u : ℝ) : HasDerivAt (hC α L) (-Real.sin (α * (u / L)) * (α * (1 / L))) u := by
  have h := (Real.hasDerivAt_cos (α * (u / L))).comp u (((hasDerivAt_id u).div_const L).const_mul α)
  exact h

lemma q98 : deriv (hC α L) = fun u => -Real.sin (α * (u / L)) * (α * (1 / L)) :=
  funext fun u => (q89 u).deriv

lemma q104 (u : ℝ) :
    deriv (deriv (hC α L)) u = -(Real.cos (α * (u / L)) * (α * (1 / L))) * (α * (1 / L)) := by
  rw [q98]
  have h := (((Real.hasDerivAt_sin (α * (u / L))).comp u
    (((hasDerivAt_id u).div_const L).const_mul α)).neg).mul_const (α * (1 / L))
  exact h.deriv

lemma q80 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) (u : ℝ) :
    |deriv (hC α L) u| ≤ 8 / 5 / L := by
  rw [q98]
  simp only
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < α * (1 / L))]
  have := Real.abs_sin_le_one (α * (u / L))
  calc |Real.sin (α * (u / L))| * (α * (1 / L)) ≤ 1 * (8 / 5 * (1 / L)) := by
        gcongr
    _ = 8 / 5 / L := by ring

lemma q75 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) (u : ℝ) :
    |deriv (deriv (hC α L)) u| ≤ 64 / 25 / L ^ 2 := by
  rw [q104, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < α * (1 / L))]
  have := Real.abs_cos_le_one (α * (u / L))
  calc |Real.cos (α * (u / L))| * (α * (1 / L)) * (α * (1 / L))
      ≤ 1 * (8 / 5 * (1 / L)) * (8 / 5 * (1 / L)) := by gcongr
    _ = 64 / 25 / L ^ 2 := by ring

lemma q54 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    |deriv (fC α L) u| ≤ 1 / L := by
  set U : Set ℝ := Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have huU : u ∈ U := by
    simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hsm := q40 hα0 hα1 hL
  have hev : (fun v => fC α L v * fC α L v) =ᶠ[nhds u] hC α L := by
    filter_upwards [hU.mem_nhds huU] with v hv using q33 hα0 hα1 hL hv
  have hd : deriv (hC α L) u = deriv (fC α L) u * fC α L u + fC α L u * deriv (fC α L) u := by
    rw [← hev.deriv_eq]; exact q69 hU hsm hsm huU
  have hf := q86 hα0 hα1 hL hu
  have hh := q80 hα0 hα1 hL u
  have e : deriv (fC α L) u = deriv (hC α L) u / (2 * fC α L u) := by
    rw [hd]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * fC α L u)]
  rw [div_le_div_iff₀ (by linarith) hL]
  calc |deriv (hC α L) u| * L ≤ 8 / 5 / L * L := by gcongr
    _ = 8 / 5 := by field_simp
    _ ≤ 1 * (2 * (4 / 5)) := by norm_num
    _ ≤ 1 * (2 * fC α L u) := by gcongr

lemma q76 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    |deriv (deriv (fC α L)) u| ≤ 3 / L ^ 2 := by
  set U : Set ℝ := Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have hmemU : ∀ v, |v| < L / 2 + L / 10 → v ∈ U := fun v hv => by
    simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le v, le_abs_self v]
  have huU : u ∈ U := hmemU u (by linarith)
  have hsm := q40 hα0 hα1 hL
  have hd1 : ∀ v ∈ U, deriv (fun x => fC α L x * fC α L x) v = deriv (hC α L) v := by
    intro v hv
    have hev : (fun x => fC α L x * fC α L x) =ᶠ[nhds v] hC α L := by
      filter_upwards [hU.mem_nhds hv] with x hx using q33 hα0 hα1 hL hx
    exact hev.deriv_eq
  have hev2 : deriv (fun x => fC α L x * fC α L x) =ᶠ[nhds u] deriv (hC α L) := by
    filter_upwards [hU.mem_nhds huU] with v hv using hd1 v hv
  have hd2 : deriv (deriv (hC α L)) u
      = deriv (deriv (fC α L)) u * fC α L u + 2 * (deriv (fC α L) u * deriv (fC α L) u)
        + fC α L u * deriv (deriv (fC α L)) u := by
    rw [← hev2.deriv_eq]; exact q42 hU hsm hsm huU
  have hf := q86 hα0 hα1 hL hu
  have h1 := q54 hα0 hα1 hL hu
  have h2 := q75 hα0 hα1 hL u
  have e : deriv (deriv (fC α L)) u
      = (deriv (deriv (hC α L)) u - 2 * (deriv (fC α L) u * deriv (fC α L) u)) / (2 * fC α L u) := by
    rw [hd2]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * fC α L u), div_le_div_iff₀ (by linarith) (by positivity)]
  have hsq : |deriv (fC α L) u| ^ 2 ≤ (1 / L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc |deriv (deriv (hC α L)) u - 2 * (deriv (fC α L) u * deriv (fC α L) u)| * L ^ 2
      ≤ (|deriv (deriv (hC α L)) u| + 2 * |deriv (fC α L) u| ^ 2) * L ^ 2 := by
        gcongr
        calc |deriv (deriv (hC α L)) u - 2 * (deriv (fC α L) u * deriv (fC α L) u)|
            ≤ |deriv (deriv (hC α L)) u| + |2 * (deriv (fC α L) u * deriv (fC α L) u)| := abs_sub _ _
          _ = |deriv (deriv (hC α L)) u| + 2 * |deriv (fC α L) u| ^ 2 := by
              rw [abs_mul, abs_two, abs_mul, sq]
    _ ≤ (64 / 25 / L ^ 2 + 2 * (1 / L) ^ 2) * L ^ 2 := by gcongr
    _ = 64 / 25 + 2 := by field_simp
    _ ≤ 3 * (2 * (4 / 5)) := by norm_num
    _ ≤ 3 * (2 * fC α L u) := by gcongr

theorem q92 (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) : ModFactor (fC α L) L 1 3 where
  A_nonneg := by norm_num
  B_nonneg := by norm_num
  even := q108
  nonneg := q102
  le_one := fun u _ => q103 u
  antitone := by
    intro x hx y hy hxy
    unfold fC cosW
    apply Real.sqrt_le_sqrt
    apply max_le_max le_rfl
    have hy2 : y / L ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith [hy.2]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg hα0.le (div_nonneg hx.1 hL.le)
    · have := Real.pi_gt_three
      nlinarith [div_nonneg hy.1 hL.le]
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxy hL.le) hα0.le
  smooth := ⟨L / 10, by positivity, q40 hα0 hα1 hL⟩
  deriv_le := fun u hu => q54 hα0 hα1 hL hu
  deriv2_le := fun u hu => q76 hα0 hα1 hL hu

def cCos (ϱ : ℝ → ℝ) : ℝ := cMod ϱ 1 3

theorem q96 (P : Params) (T : ℝ) : P.phiV (cosW α) T = phiM (fC α (P.L T)) P.ϱ (P.L T) P.w := rfl

theorem q90 {ϱ : ℝ → ℝ} {w : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hϱ : TaperProfile ϱ)
    (hw : 1 ≤ w) (hwL : 8 * w ≤ L) : q24 (phiM (fC α L) ϱ L w) L w (cCos ϱ) := by
  have hL : 0 < L := by linarith
  exact q88 (q92 hα0 hα1 hL) hϱ hw hwL

theorem admWindow_phiV_cos {P : Params} (hP : P.Valid) {T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 8 / 5)
    (hwL : 8 * P.w ≤ P.L T) : q24 (P.phiV (cosW α) T) (P.L T) P.w (cCos P.ϱ) := by
  rw [q96]
  exact q90 hα0 hα1 hP.taper hP.one_le_w hwL

end CosWindow
end ZetaS

end
end

section
open Filter Asymptotics Topology

namespace ZetaS
namespace FinalD

noncomputable def psiMT (s : ℝ) : ℝ := Real.cos (Real.sqrt 2 * s)

lemma q82 : 0 < Real.sqrt 2 ∧ 1 < Real.sqrt 2 ∧ Real.sqrt 2 ≤ 8 / 5 := by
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

open Zeta23 ZetaS ZetaS.FinalD

noncomputable def Lw (lam T : ℝ) : ℝ := lam * Real.log (T / (2 * Real.pi))

noncomputable def Vw (lam T u : ℝ) : ℝ :=
  Real.sqrt (max 0 (Real.cos (Real.sqrt 2 * (u / Lw lam T)))) * Real.smoothTransition (Lw lam T / 2 - |u|)

noncomputable def Fw (lam T : ℝ) (z : ℂ) : ℂ := ∫ u : ℝ, (Vw lam T u : ℂ) * Complex.exp (Complex.I * z * u)

noncomputable def Gw (lam T : ℝ) (k l : ℕ) : ℂ :=
  ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
    (analyticOrderNatAt riemannZeta ρ : ℂ)
      * Fw lam T ((ρ - 1 / 2) / Complex.I - ((T + k * (2 * Real.pi / Lw lam T) : ℝ) : ℂ))
      * Fw lam T ((ρ - 1 / 2) / Complex.I - ((T + l * (2 * Real.pi / Lw lam T) : ℝ) : ℂ))

noncomputable def dw (lam T : ℝ) : ℕ := ⌊Lw lam T * T / (2 * Real.pi)⌋₊

variable {lam : ℝ}

lemma q83 (s : ℝ) : psiMT (-s) = psiMT s := by
  unfold psiMT; rw [mul_neg, Real.cos_neg]

lemma q110 (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T u : ℝ) :
    ((q5 q0 lam).atV psiMT T).phi T u = Vw lam T u := by
  have hP : (q5 q0 lam).Valid := q57 q19 hl0 hl1
  rw [Params.atV_phi_valid T hP q83, Params.phiV_eq]
  show Real.sqrt (max 0 (psiMT (u / (lam * Zeta23.l T)))) * q0 ((lam * Zeta23.l T / 2 - |u|) / 1) = _
  rw [div_one]
  rfl

lemma q72 (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T : ℝ) (z : ℂ) :
    ((q5 q0 lam).atV psiMT T).phiHat T z = Fw lam T z := by
  unfold Params.phiHat q11 Fw
  simp only [q110 hl0 hl1]

lemma Gz_eq (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T : ℝ) (k l : Fin (dw lam T)) :
    zetaZeroConfig.Gz ((q5 q0 lam).atV psiMT T) T k l = Gw lam T k l := by
  unfold ZeroConfig.Gz Gw
  refine tsum_congr fun ρ => ?_
  unfold ZeroConfig.Gsummand
  rw [q72 hl0 hl1, q72 hl0 hl1]
  have ht : ∀ j : Fin (dw lam T), (((q5 q0 lam).atV psiMT T).tau T ((j : ℕ) : ℤ))
      = T + (j : ℕ) * (2 * Real.pi / Lw lam T) := by
    intro j
    show T + (((j : ℕ) : ℤ) : ℝ) * (2 * Real.pi / (lam * Zeta23.l T)) = _
    push_cast
    rfl
  rw [ht k, ht l]
  rfl

end OMALeaf
end

section
open Filter Asymptotics Topology

namespace OMALeaf

open Zeta23 ZetaS ZetaS.FinalD

theorem leafE2 : OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1.H2 := by
  intro hEF' lam h0 h1
  show ∀ᶠ T in atTop, ∀ k l : ℕ, k < dw lam T → l < dw lam T →
    Gw lam T k l = ((∫ τ : ℝ, (Fw lam T ((τ - (T + k * (2 * Real.pi / Lw lam T)) : ℝ) : ℂ)).re
          * (Fw lam T ((τ - (T + l * (2 * Real.pi / Lw lam T)) : ℝ) : ℂ)).re
          * nuX (Real.exp (Lw lam T)) τ : ℝ) : ℂ)
  have hEF : q9 zetaZeroConfig := fun L hL f g hf hg hsf hsg => hEF' L hL f g hf hg hsf hsg
  obtain ⟨hs, hs1, hα1⟩ := q82
  have hP : (q5 q0 lam).Valid := q57 q19 h0 h1.le
  have h8 : ∀ᶠ T in atTop, 8 * (q5 q0 lam).w ≤ (q5 q0 lam).L T := Params.eventually_w8 hP
  filter_upwards [h8] with T hT k l hk hl
  have hGG := XiPrime.GzGpV_of' hP q83 (fun T hT => CosWindow.admWindow_phiV_cos hP hs hα1 hT)
    zetaZeroConfig hEF hT
  have hkl : Gw lam T k l = ((q5 q0 lam).atV psiMT T).Gp T ⟨k, hk⟩ ⟨l, hl⟩ :=
    (Gz_eq h0 h1.le T ⟨k, hk⟩ ⟨l, hl⟩).symm.trans (congrFun (congrFun hGG ⟨k, hk⟩) ⟨l, hl⟩)
  have ht : ∀ j : ℕ, (((q5 q0 lam).atV psiMT T).tau T ((j : ℕ) : ℤ))
      = T + (j : ℕ) * (2 * Real.pi / Lw lam T) := by
    intro j
    show T + (((j : ℕ) : ℤ) : ℝ) * (2 * Real.pi / (lam * Zeta23.l T)) = _
    push_cast
    rfl
  have hR : ((q5 q0 lam).atV psiMT T).Gp T ⟨k, hk⟩ ⟨l, hl⟩
      = ((∫ τ : ℝ, (Fw lam T ((τ - (T + k * (2 * Real.pi / Lw lam T)) : ℝ) : ℂ)).re
          * (Fw lam T ((τ - (T + l * (2 * Real.pi / Lw lam T)) : ℝ) : ℂ)).re
          * nuX (Real.exp (Lw lam T)) τ : ℝ) : ℂ) := by
    unfold Params.Gp Params.Gentry Params.phiHatR
    simp only [q72 h0 h1.le]
    rw [ht k, ht l]
    rfl
  exact hkl.trans hR

end OMALeaf
end

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1.H2 :=
  OMALeaf.leafE2
