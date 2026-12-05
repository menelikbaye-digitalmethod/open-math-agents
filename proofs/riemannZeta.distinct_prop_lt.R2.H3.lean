import OMAReductions.R_riemannZeta_distinct_prop_lt_R2

/-!
# The zero side: distinct zeros of ζ beyond the Montgomery–Taylor proportion

Step `riemannZeta.distinct_prop_lt.R2.H3`: the Riemann–von Mangoldt input and the Gram asymptotics of the
Montgomery–Taylor window family imply that the proportion of distinct zeros of `ζ` in `(T, 2T]` is eventually at
least some `c > (3 − c_MT⁻¹)/2`.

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
* The finite packing of the Montgomery–Taylor kernel is the merged proof of step
  riemannZeta.distinct_prop_lt.R1.H2 of this catalogue (@PastaPastaPasta), a formalization of ainta's argument,
  https://github.com/ainta/zeta-simple-zeros.
* New in this file (namespaces ZetaS.FinalD and OMALeaf): the stability rank–trace inequality applied to the zero
  frame for the distinct count, the energy of disjoint triples by pinching, the closed forms for the window
  cos(√2 s), the frame from the Gram asymptotics alone, and the bridges to the catalogue's definitions.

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

def D0 (T : ℝ) : ℝ := Real.sqrt T

def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

structure ZeroConfig where

  carrier : Set ℂ

  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ

  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

def onLine : Set ℂ := {ρ | ρ.re = 1 / 2}

def simple : Set ℂ := {ρ | Z.mult ρ = 1}

def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

def Nd (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂).ncard

def N0 (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂ ∩ onLine, Z.mult ρ

def N0s (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ onLine ∩ Z.simple).ncard

def Ns (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ Z.simple).ncard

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

structure Params.ValidQ (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  one_le_w : 1 ≤ P.w

theorem Params.Valid.validQ {P : Params} (hP : P.Valid) : P.ValidQ :=
  ⟨hP.taper, hP.lam_pos, hP.one_le_w⟩

namespace Params

variable (P : Params) (T : ℝ)

def L : ℝ := P.lam * l T

def hgrid : ℝ := 2 * Real.pi / P.L T

def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊

def tau (k : ℤ) : ℝ := T + k * P.hgrid T

def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2

def b : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 4

def phiHat (z : ℂ) : ℂ := paperFT (fun u => (P.phi T u : ℂ)) z

def phiHatR (r : ℝ) : ℝ := (P.phiHat T (r : ℂ)).re

def Phi (z : ℂ) : ℂ := paperFT (fun u => (((P.phi T u) ^ 2 : ℝ) : ℂ)) z

def PhiR (r : ℝ) : ℝ := (P.Phi T (r : ℂ)).re

def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)

def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y

def Aphi (y : ℝ) : ℝ := autocorr (P.phi T) y

def tilde {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.L T)⁻¹ : ℂ) • M

def hat {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.a T * P.L T ^ 2)⁻¹ : ℂ) • M

end Params

namespace ZeroConfig

def Gsummand (Z : ZeroConfig) (P : Params) (T : ℝ) (k l : ℤ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * P.phiHat T (gammaOf ρ - P.tau T k) * P.phiHat T (gammaOf ρ - P.tau T l)

def Gz (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑' ρ : Z.carrier, Z.Gsummand P T k l ρ

def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)

def Az (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ

def Ez (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  Z.Gz P T - Z.Az P T

def NIprime (Z : ZeroConfig) (T : ℝ) : ℕ := Z.N (T - D0 T) (2 * T + D0 T)

end ZeroConfig

end Zeta23

end
end

section
noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

def posIndex {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℕ :=
  #{i | 0 < hA.eigenvalues i}

def negIndex {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℕ :=
  #{i | hA.eigenvalues i < 0}

def posIndexAbove {A : Matrix n n 𝕜} (hA : A.IsHermitian) (θ : ℝ) : ℕ :=
  #{i | θ < hA.eigenvalues i}

lemma posIndex_le_card {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    posIndex hA ≤ Fintype.card n :=
  (card_filter_le _ _).trans_eq card_univ

lemma posIndex_eq_rank_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    posIndex hA.isHermitian = A.rank := by
  rw [hA.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  unfold posIndex
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq]
  exact ⟨fun h => h.ne', fun h => (hA.eigenvalues_nonneg i).lt_of_ne' h⟩

def rtrace (A : Matrix n n 𝕜) : ℝ := RCLike.re A.trace

def frobSq (A : Matrix n n 𝕜) : ℝ := RCLike.re (Aᴴ * A).trace

lemma rtrace_eq_sum_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    rtrace A = ∑ i, hA.eigenvalues i := by
  unfold rtrace
  rw [hA.trace_eq_sum_eigenvalues]
  simp

section Reindex

variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

def eigEquiv : Fin (Fintype.card n) ≃ n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

lemma eigenvalues_eigEquiv (k : Fin (Fintype.card n)) :
    hA.eigenvalues (eigEquiv (n := n) k) = hA.eigenvalues₀ k := by
  simp [Matrix.IsHermitian.eigenvalues, eigEquiv]

lemma sum_eigenvalues_reindex {α : Type*} [AddCommMonoid α] (g : ℝ → α) :
    ∑ i, g (hA.eigenvalues i) = ∑ k, g (hA.eigenvalues₀ k) := by
  rw [← (eigEquiv (n := n)).sum_comp]
  simp only [eigenvalues_eigEquiv]

lemma card_eigenvalues_reindex (p : ℝ → Prop) [DecidablePred p] :
    #{i | p (hA.eigenvalues i)} = #{k | p (hA.eigenvalues₀ k)} := by
  apply Finset.card_nbij' (eigEquiv (n := n)).symm (eigEquiv (n := n))
  · intro i hi
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
    rwa [← eigenvalues_eigEquiv hA, Equiv.apply_symm_apply]
  · intro k hk
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk ⊢
    rwa [eigenvalues_eigEquiv hA]
  · exact fun i _ => Equiv.apply_symm_apply _ i
  · exact fun k _ => Equiv.symm_apply_apply _ k

end Reindex

open Unitary in

lemma frobSq_hermitian_eq_sum_sq_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    frobSq A = ∑ i, (hA.eigenvalues i) ^ 2 := by

  unfold frobSq
  rw [hA.eq]
  conv_lhs => rw [hA.spectral_theorem, ← map_mul, conjStarAlgAut_apply,
    trace_mul_cycle, coe_star_mul_self, one_mul,
    diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

end RHLinalg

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

lemma specMap_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (specMap hA f).IsHermitian := by
  unfold specMap
  rw [conjStarAlgAut_apply]
  refine isHermitian_mul_mul_conjTranspose _ ?_
  exact isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp [RCLike.star_def])

lemma specMap_id {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    specMap hA id = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

lemma specMap_sub {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    specMap hA (f - g) = specMap hA f - specMap hA g := by
  unfold specMap
  rw [← map_sub]
  congr 1
  simp only [← diagonal_sub, Pi.sub_apply, RCLike.ofReal_sub]

lemma specMap_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    specMap hA (f * g) = specMap hA f * specMap hA g := by
  unfold specMap
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [Pi.mul_apply, RCLike.ofReal_mul]

lemma specMap_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    specMap hA 0 = 0 := by
  unfold specMap; simp

lemma hermForm_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (specMap hA f *ᵥ x))
      = ∑ i, f (hA.eigenvalues i) *
          ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2 := by
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def

  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  unfold specMap
  rw [conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec (star x) U, hsc, ← hc_def,
    show star c ⬝ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)) *ᵥ c)
      = ∑ i, (f (hA.eigenvalues i) : 𝕜) * (starRingEnd 𝕜 (c i) * c i) by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      exact sum_congr rfl fun i _ => by ring]
  simp only [RCLike.conj_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((f (hA.eigenvalues i) : 𝕜) * (‖c i‖ : 𝕜) ^ 2 : 𝕜)
      = ((f (hA.eigenvalues i) * ‖c i‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring,
    RCLike.ofReal_re]

lemma rtrace_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    rtrace (specMap hA f) = ∑ i, f (hA.eigenvalues i) := by
  unfold specMap rtrace
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul,
    trace_diagonal]
  simp

lemma frobSq_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    frobSq (specMap hA f) = ∑ i, (f (hA.eigenvalues i)) ^ 2 := by
  unfold frobSq
  rw [(specMap_isHermitian hA f).eq, ← specMap_mul,
    show (f * f : ℝ → ℝ) = fun x => (f x) ^ 2 from funext fun x => by
      simp only [Pi.mul_apply, sq]]
  exact rtrace_specMap hA _

lemma rank_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (specMap hA f).rank = #{i | f (hA.eigenvalues i) ≠ 0} := by
  have hdet : IsUnit (hA.eigenvectorUnitary : Matrix n n 𝕜).det :=
    Matrix.UnitaryGroup.det_isUnit hA.eigenvectorUnitary
  have hdet' : IsUnit (star (hA.eigenvectorUnitary : Matrix n n 𝕜)).det := by
    rw [show star (hA.eigenvectorUnitary : Matrix n n 𝕜)
        = (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ from rfl, det_conjTranspose]
    exact hdet.star
  unfold specMap
  rw [conjStarAlgAut_apply,
    rank_mul_eq_left_of_isUnit_det _ _ hdet',
    rank_mul_eq_right_of_isUnit_det _ _ hdet,
    rank_diagonal]
  simp only [ne_eq, RCLike.ofReal_eq_zero, Fintype.card_subtype]

lemma specMap_posSemidef {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (specMap hA f).PosSemidef := by
  unfold specMap
  rw [conjStarAlgAut_apply]
  refine (PosSemidef.diagonal ?_).mul_mul_conjTranspose_same _
  intro i
  exact RCLike.ofReal_nonneg (K := 𝕜) |>.mpr (hf i)

section PosNegPart

variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

def hermPosPart : Matrix n n 𝕜 := specMap hA (·⁺)

def hermNegPart : Matrix n n 𝕜 := specMap hA (·⁻)

lemma hermPosPart_sub_hermNegPart : hermPosPart hA - hermNegPart hA = A := by
  unfold hermPosPart hermNegPart
  rw [← specMap_sub, show ((·⁺) - (·⁻) : ℝ → ℝ) = id from
    funext fun x => posPart_sub_negPart x, specMap_id]

lemma hermPosPart_posSemidef : (hermPosPart hA).PosSemidef :=
  specMap_posSemidef hA fun _ => posPart_nonneg _

lemma hermNegPart_posSemidef : (hermNegPart hA).PosSemidef :=
  specMap_posSemidef hA fun _ => negPart_nonneg _

private lemma real_posPart_mul_negPart (x : ℝ) : x⁺ * x⁻ = 0 := by
  rcases le_total 0 x with h | h
  · simp [negPart_eq_zero.mpr h]
  · simp [posPart_eq_zero.mpr h]

lemma hermPosPart_mul_hermNegPart : hermPosPart hA * hermNegPart hA = 0 := by
  unfold hermPosPart hermNegPart
  rw [← specMap_mul, show ((·⁺) * (·⁻) : ℝ → ℝ) = 0 from
    funext fun x => real_posPart_mul_negPart x, specMap_zero]

lemma rank_hermPosPart : (hermPosPart hA).rank = posIndex hA := by
  unfold hermPosPart posIndex
  rw [rank_specMap]
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq, posPart_eq_zero, not_le]

lemma rtrace_hermPosPart : rtrace (hermPosPart hA) = ∑ i, (hA.eigenvalues i)⁺ :=
  rtrace_specMap hA _

lemma frobSq_hermPosPart : frobSq (hermPosPart hA) = ∑ i, ((hA.eigenvalues i)⁺) ^ 2 :=
  frobSq_specMap hA _

end PosNegPart

end RHLinalg

end
end

section
noncomputable section

open Matrix Finset Submodule
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

def hermForm (A : Matrix n n 𝕜) (x : n → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ (A *ᵥ x))

def PosDefOn (A : Matrix n n 𝕜) (W : Submodule 𝕜 (n → 𝕜)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < hermForm A x

omit [DecidableEq n] in
lemma hermForm_sub (A B : Matrix n n 𝕜) (x : n → 𝕜) :
    hermForm (A - B) x = hermForm A x - hermForm B x := by
  unfold hermForm
  simp [sub_mulVec, dotProduct_sub, map_sub]

omit [DecidableEq n] in

lemma hermForm_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (x : n → 𝕜) : 0 ≤ hermForm A x :=
  hA.re_dotProduct_nonneg x

theorem finrank_le_posIndex_of_posDefOn {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {W : Submodule 𝕜 (n → 𝕜)} (hW : PosDefOn A W) :
    Module.finrank 𝕜 W ≤ posIndex hA := by

  set L : (n → 𝕜) →ₗ[𝕜] (n → 𝕜) := (hermPosPart hA).mulVecLin
  have hinj : Function.Injective (L.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hxW⟩ hxL
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hxL

    have hxL' : hermPosPart hA *ᵥ x = 0 := hxL
    simp only [mem_bot]
    by_contra hne
    have hne' : x ≠ 0 := fun h => hne (Subtype.ext h)
    have hAx : hermForm A x ≤ 0 := by
      rw [← hermPosPart_sub_hermNegPart hA, hermForm_sub]
      have h1 : hermForm (hermPosPart hA) x = 0 := by
        unfold hermForm; rw [hxL']; simp
      have h2 : 0 ≤ hermForm (hermNegPart hA) x :=
        hermForm_nonneg_of_posSemidef (hermNegPart_posSemidef hA) x
      linarith
    exact absurd (hW x hxW hne') (not_lt.mpr hAx)

  calc Module.finrank 𝕜 W
      = Module.finrank 𝕜 (LinearMap.range (L.domRestrict W)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank 𝕜 (LinearMap.range L) := by
        apply Submodule.finrank_mono
        rintro y ⟨⟨x, hxW⟩, rfl⟩
        exact ⟨x, rfl⟩
    _ = (hermPosPart hA).rank := rfl
    _ = posIndex hA := rank_hermPosPart hA

open Unitary in

theorem posDefOn_range_hermPosPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    PosDefOn A (LinearMap.range (hermPosPart hA).mulVecLin) := by
  rintro _ ⟨y, rfl⟩ hne
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set z := (hermPosPart hA).mulVecLin y with hz_def
  change z ≠ 0 at hne
  change 0 < hermForm A z
  set d := star U *ᵥ y with hd_def

  have hc_eq : star U *ᵥ z = fun i => (((hA.eigenvalues i)⁺ : ℝ) : 𝕜) * d i := by
    have hz' : z = hermPosPart hA *ᵥ y := rfl
    rw [hz']; unfold hermPosPart specMap
    rw [conjStarAlgAut_apply, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul,
      ← Matrix.mulVec_mulVec, ← hd_def]
    funext i
    simp only [mulVec, diagonal_dotProduct]

  have hformA : hermForm A z
      = ∑ i, hA.eigenvalues i * ((hA.eigenvalues i)⁺) ^ 2 * ‖d i‖ ^ 2 := by
    have hAz : A *ᵥ z = specMap hA id *ᵥ z := by rw [specMap_id]
    unfold hermForm
    rw [hAz, hermForm_specMap hA id z, hc_eq]
    refine sum_congr rfl fun i _ => ?_
    simp only [id_eq, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
    ring
  rw [hformA]

  have hterm_nn : ∀ i, 0 ≤ hA.eigenvalues i * ((hA.eigenvalues i)⁺) ^ 2 * ‖d i‖ ^ 2 := by
    intro i
    rcases le_or_gt (hA.eigenvalues i) 0 with h | h
    · simp [posPart_eq_zero.mpr h]
    · exact mul_nonneg (mul_nonneg h.le (sq_nonneg _)) (sq_nonneg _)
  refine sum_pos' (fun i _ => hterm_nn i) ?_

  have hUinj : Function.Injective (star U *ᵥ ·) := by
    intro a b hab
    have hab' : star U *ᵥ a = star U *ᵥ b := hab
    have : (U * star U) *ᵥ a = (U * star U) *ᵥ b := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hab']
    rwa [Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2, one_mulVec,
      one_mulVec] at this
  have hc_ne : (fun i => (((hA.eigenvalues i)⁺ : ℝ) : 𝕜) * d i) ≠ 0 := by
    rw [← hc_eq]
    intro h
    exact hne (hUinj (h.trans (mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc_ne
  refine ⟨i, mem_univ i, ?_⟩
  simp only [Pi.zero_apply, mul_ne_zero_iff, RCLike.ofReal_ne_zero] at hi
  have hevi : 0 < hA.eigenvalues i := by
    by_contra h
    exact hi.1 (posPart_eq_zero.mpr (not_lt.mp h))
  have hdi' : (0 : ℝ) < ‖d i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi.2) 2
  have hpp : (0 : ℝ) < ((hA.eigenvalues i)⁺) ^ 2 := by
    rw [posPart_eq_self.mpr hevi.le]; exact pow_pos hevi 2
  exact mul_pos (mul_pos hevi hpp) hdi'

lemma hermForm_one (x : n → 𝕜) :
    hermForm (1 : Matrix n n 𝕜) x = ∑ i, ‖x i‖ ^ 2 := by
  unfold hermForm
  simp only [one_mulVec, dotProduct, Pi.star_apply, RCLike.star_def, map_sum,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

lemma sum_normSq_unitary_mulVec {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : n → 𝕜) :
    ∑ i, ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2
      = ∑ i, ‖x i‖ ^ 2 := by
  have h := hermForm_specMap hA 1 x
  simp only [Pi.one_apply, one_mul] at h
  rw [← h, ← hermForm_one x]
  unfold hermForm
  rw [show specMap hA 1 = (1 : Matrix n n 𝕜) by unfold specMap; simp]

open Unitary in

theorem hermForm_gt_on_range_truncPos {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (θ : ℝ) :
    ∀ x ∈ LinearMap.range (specMap hA (fun t => (t - θ)⁺)).mulVecLin, x ≠ 0 →
      θ * ∑ i, ‖x i‖ ^ 2 < hermForm A x := by
  rintro _ ⟨y, rfl⟩ hne
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set g : ℝ → ℝ := fun t => (t - θ)⁺
  set z := (specMap hA g).mulVecLin y with hz_def
  change z ≠ 0 at hne
  set d := star U *ᵥ y with hd_def

  have hc_eq : star U *ᵥ z = fun i => ((g (hA.eigenvalues i) : ℝ) : 𝕜) * d i := by
    have hz' : z = specMap hA g *ᵥ y := rfl
    rw [hz']; unfold specMap
    rw [conjStarAlgAut_apply, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul,
      ← Matrix.mulVec_mulVec, ← hd_def]
    funext i
    simp only [mulVec, diagonal_dotProduct]

  have hformA : hermForm A z
      = ∑ i, hA.eigenvalues i * (g (hA.eigenvalues i)) ^ 2 * ‖d i‖ ^ 2 := by
    have hAz : A *ᵥ z = specMap hA id *ᵥ z := by rw [specMap_id]
    unfold hermForm
    rw [hAz, hermForm_specMap hA id z, hc_eq]
    refine sum_congr rfl fun i _ => ?_
    simp only [id_eq, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
    ring
  have hnormz : ∑ i, ‖z i‖ ^ 2
      = ∑ i, (g (hA.eigenvalues i)) ^ 2 * ‖d i‖ ^ 2 := by
    rw [← sum_normSq_unitary_mulVec hA z, hc_eq]
    refine sum_congr rfl fun i _ => ?_
    simp only [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  rw [hformA, hnormz, mul_sum]

  rw [← sub_pos, ← sum_sub_distrib]
  have hterm_nn : ∀ i, 0 ≤ hA.eigenvalues i * (g (hA.eigenvalues i))^2 * ‖d i‖^2
      - θ * ((g (hA.eigenvalues i))^2 * ‖d i‖^2) := by
    intro i
    have heq : hA.eigenvalues i * (g (hA.eigenvalues i))^2 * ‖d i‖^2
        - θ * ((g (hA.eigenvalues i))^2 * ‖d i‖^2)
        = (hA.eigenvalues i - θ) * ((g (hA.eigenvalues i))^2 * ‖d i‖^2) := by ring
    rw [heq]
    rcases le_or_gt (hA.eigenvalues i) θ with h | h
    · simp [g, posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    · exact mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine sum_pos' (fun i _ => hterm_nn i) ?_

  have hUinj : Function.Injective (star U *ᵥ ·) := by
    intro a b hab
    have hab' : star U *ᵥ a = star U *ᵥ b := hab
    have : (U * star U) *ᵥ a = (U * star U) *ᵥ b := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hab']
    rwa [Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2, one_mulVec,
      one_mulVec] at this
  have hc_ne : (fun i => ((g (hA.eigenvalues i) : ℝ) : 𝕜) * d i) ≠ 0 := by
    rw [← hc_eq]
    exact fun h => hne (hUinj (h.trans (mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc_ne
  refine ⟨i, mem_univ i, ?_⟩
  simp only [Pi.zero_apply, mul_ne_zero_iff, RCLike.ofReal_ne_zero] at hi
  have hevi : θ < hA.eigenvalues i := by
    by_contra h
    exact hi.1 (posPart_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp h)))
  have hgi : 0 < (g (hA.eigenvalues i)) ^ 2 := by
    refine pow_pos ?_ 2
    simp only [g]; rw [posPart_eq_self.mpr (sub_nonneg.mpr hevi.le)]; linarith
  have hdi : 0 < ‖d i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi.2) 2
  have heq : hA.eigenvalues i * (g (hA.eigenvalues i))^2 * ‖d i‖^2
      - θ * ((g (hA.eigenvalues i))^2 * ‖d i‖^2)
      = (hA.eigenvalues i - θ) * ((g (hA.eigenvalues i))^2 * ‖d i‖^2) := by ring
  rw [heq]
  exact mul_pos (sub_pos.mpr hevi) (mul_pos hgi hdi)

lemma finrank_range_truncPos {A : Matrix n n 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    Module.finrank 𝕜 (LinearMap.range (specMap hA (fun t => (t - θ)⁺)).mulVecLin)
      = posIndexAbove hA θ := by
  show (specMap hA (fun t => (t - θ)⁺)).rank = _
  rw [rank_specMap]; unfold posIndexAbove
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq, posPart_eq_zero, not_le,
    sub_pos]

lemma finrank_range_hermPosPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Module.finrank 𝕜 (LinearMap.range (hermPosPart hA).mulVecLin) = posIndex hA := by
  rw [← rank_hermPosPart hA]; rfl

theorem posIndex_eq_max_finrank_posDefOn {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∃ W : Submodule 𝕜 (n → 𝕜), PosDefOn A W ∧
      Module.finrank 𝕜 W = posIndex hA :=
  ⟨_, posDefOn_range_hermPosPart hA, finrank_range_hermPosPart hA⟩

end RHLinalg

end
end

section
noncomputable section

open Matrix Finset Submodule
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m d : Type*} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]

theorem posIndex_add_le {Q₁ Q₂ : Matrix m m 𝕜}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) :
    posIndex (hQ₁.add hQ₂) ≤ posIndex hQ₁ + posIndex hQ₂ := by

  obtain ⟨Vp, hposV, hdimV⟩ := posIndex_eq_max_finrank_posDefOn (hQ₁.add hQ₂)
  rw [← hdimV]
  set P := hermPosPart hQ₁ + hermPosPart hQ₂
  set L : (m → 𝕜) →ₗ[𝕜] (m → 𝕜) := P.mulVecLin

  have hPsub : P - (Q₁ + Q₂) = hermNegPart hQ₁ + hermNegPart hQ₂ := by
    simp only [P, ← hermPosPart_sub_hermNegPart hQ₁, ← hermPosPart_sub_hermNegPart hQ₂]
    abel
  have hPsub_psd : (P - (Q₁ + Q₂)).PosSemidef := by
    rw [hPsub]; exact (hermNegPart_posSemidef hQ₁).add (hermNegPart_posSemidef hQ₂)
  have hinj : Function.Injective (L.domRestrict Vp) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hxV⟩ hxL
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hxL
    have hxL' : P *ᵥ x = 0 := hxL
    simp only [mem_bot]
    by_contra hne
    have hne' : x ≠ 0 := fun h => hne (Subtype.ext h)
    have hform_le : hermForm (Q₁ + Q₂) x ≤ 0 := by
      have : hermForm (Q₁ + Q₂) x = hermForm P x - hermForm (P - (Q₁ + Q₂)) x := by
        rw [hermForm_sub]; ring
      rw [this, show hermForm P x = 0 by unfold hermForm; rw [hxL']; simp]
      linarith [hermForm_nonneg_of_posSemidef hPsub_psd x]
    exact absurd (hposV x hxV hne') (not_lt.mpr hform_le)
  calc Module.finrank 𝕜 Vp
      = Module.finrank 𝕜 (LinearMap.range (L.domRestrict Vp)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank 𝕜 (LinearMap.range L) := by
        apply Submodule.finrank_mono
        rintro y ⟨⟨x, hxV⟩, rfl⟩; exact ⟨x, rfl⟩
    _ = P.rank := rfl
    _ ≤ (hermPosPart hQ₁).rank + (hermPosPart hQ₂).rank := by

        unfold Matrix.rank
        refine le_trans (Submodule.finrank_mono ?_)
          (Submodule.finrank_add_le_finrank_add_finrank _ _)
        rintro _ ⟨x, rfl⟩
        simp only [P, mulVecLin_apply, add_mulVec]
        exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    _ = posIndex hQ₁ + posIndex hQ₂ := by rw [rank_hermPosPart, rank_hermPosPart]

end RHLinalg

end
end

section
noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

def normSqMatrix (W : Matrix n n 𝕜) : Matrix n n ℝ :=
  Matrix.of fun i j => ‖W i j‖ ^ 2

section Bilinear

lemma normSqMatrix_mem_doublyStochastic_of_unitary
    {W : Matrix n n 𝕜} (hW : W ∈ Matrix.unitaryGroup n 𝕜) :
    normSqMatrix W ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
  ·
    have h : (W * star W) i i = 1 := by rw [Unitary.mul_star_self_of_mem hW]; simp
    have h2 : RCLike.re ((W * star W) i i) = (1 : ℝ) := by rw [h]; simp
    simpa [normSqMatrix, Matrix.mul_apply, star_apply, RCLike.star_def,
      RCLike.mul_conj, map_sum] using h2
  ·
    have h : (star W * W) j j = 1 := by rw [Unitary.star_mul_self_of_mem hW]; simp
    have h2 : RCLike.re ((star W * W) j j) = (1 : ℝ) := by rw [h]; simp
    simpa [normSqMatrix, Matrix.mul_apply, star_apply, RCLike.star_def,
      RCLike.conj_mul, map_sum] using h2

lemma re_trace_mul_eq_eigenvalue_bilinear {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace =
      ∑ k, ∑ l, hA.eigenvalues k *
        normSqMatrix (star (hA.eigenvectorUnitary : Matrix n n 𝕜) *
          (hB.eigenvectorUnitary : Matrix n n 𝕜)) k l * hB.eigenvalues l := by
  set Ua : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set Ub : Matrix n n 𝕜 := ↑hB.eigenvectorUnitary
  set Da : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  set Db : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ hB.eigenvalues)
  set W := star Ua * Ub
  have hUaUa : Ua * star Ua = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hUaUa' : star Ua * Ua = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2

  have hstarW : star Ub * Ua = star W := by
    show star Ub * Ua = star (star Ua * Ub); rw [StarMul.star_mul, star_star]
  have hAB : (A * B).trace = (Da * W * Db * star W).trace := by

    have key : Ua * (Da * W * Db * star W) * star Ua
        = Ua * Da * star Ua * (Ub * Db * star Ub) := by
      have step : Ua * (Da * W * Db * star W) * star Ua
          = Ua * Da * star Ua * (Ub * Db * star Ub) * (Ua * star Ua) := by
        rw [← hstarW]
        show Ua * (Da * (star Ua * Ub) * Db * (star Ub * Ua)) * star Ua = _
        noncomm_ring
      rw [step, hUaUa, mul_one]
    conv_lhs => rw [hA.spectral_theorem, hB.spectral_theorem,
      Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, ← key,
      trace_mul_comm, ← mul_assoc, hUaUa', one_mul]

  have hentry : (Da * W * Db * star W).trace
      = ∑ k, ∑ l, (hA.eigenvalues k : 𝕜) * (hB.eigenvalues l : 𝕜)
          * (W k l * starRingEnd 𝕜 (W k l)) := by
    unfold Matrix.trace
    simp only [diag_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_diagonal, diagonal_mul, star_apply, RCLike.star_def]
    simp only [Function.comp_apply]; ring
  rw [hAB, hentry]

  simp only [RCLike.mul_conj, map_sum, normSqMatrix, Matrix.of_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [show ((hA.eigenvalues k : 𝕜) * hB.eigenvalues l * (‖W k l‖ : 𝕜) ^ 2 : 𝕜)
        = ((hA.eigenvalues k * hB.eigenvalues l * ‖W k l‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring,
    RCLike.ofReal_re]
  ring

end Bilinear

section Rearrangement

lemma _root_.Antitone.monovary_antitone {ι α : Type*} [LinearOrder ι] [Preorder α]
    {f g : ι → α} (hf : Antitone f) (hg : Antitone g) : Monovary f g :=
  fun _ _ hgij => hf (not_lt.mp fun hij => hgij.not_ge (hg hij.le))

lemma bilinear_doublyStochastic_le_of_monovary {a b : n → ℝ}
    (hab : Monovary a b) {S : Matrix n n ℝ} (hS : S ∈ doublyStochastic ℝ n) :
    ∑ k, ∑ l, a k * S k l * b l ≤ ∑ k, a k * b k := by

  have hlhs : ∑ k, ∑ l, a k * S k l * b l = ∑ k, a k * (S *ᵥ b) k := by
    simp only [mulVec, dotProduct, mul_sum, mul_assoc]
  rw [hlhs]

  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic hS
  rw [← hw_eq]
  simp only [sum_mulVec, smul_mulVec, permMatrix_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_sum]
  rw [sum_comm]

  calc ∑ σ : Equiv.Perm n, ∑ k, a k * (w σ * b (σ k))
      = ∑ σ, w σ * ∑ k, a k * b (σ k) := by
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ ∑ σ, w σ * ∑ k, a k * b k := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg σ)
        exact hab.sum_mul_comp_perm_le_sum_mul (σ := σ)
    _ = ∑ k, a k * b k := by rw [← sum_mul, hw_sum, one_mul]

end Rearrangement

theorem vonNeumann_trace_ineq {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace
      ≤ ∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i := by

  rw [re_trace_mul_eq_eigenvalue_bilinear hA hB]
  set W := star (hA.eigenvectorUnitary : Matrix n n 𝕜) *
    (hB.eigenvectorUnitary : Matrix n n 𝕜)
  have hW : W ∈ Matrix.unitaryGroup n 𝕜 :=
    mul_mem (Unitary.star_mem hA.eigenvectorUnitary.2) hB.eigenvectorUnitary.2
  have hDS := normSqMatrix_mem_doublyStochastic_of_unitary hW

  set e : Fin (Fintype.card n) ≃ n :=
    Fintype.equivOfCardEq (Fintype.card_fin _) with he_def
  have hevA : ∀ k, hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
    intro k; simp [Matrix.IsHermitian.eigenvalues, he_def]
  have hevB : ∀ k, hB.eigenvalues (e k) = hB.eigenvalues₀ k := by
    intro k; simp [Matrix.IsHermitian.eigenvalues, he_def]

  have hre : ∑ k, ∑ l, hA.eigenvalues k * normSqMatrix W k l * hB.eigenvalues l
      = ∑ k, ∑ l, hA.eigenvalues₀ k * normSqMatrix W (e k) (e l) * hB.eigenvalues₀ l := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e.sum_comp]
    simp only [hevA, hevB]
  rw [hre]

  refine bilinear_doublyStochastic_le_of_monovary ?_ ?_
  · exact hA.eigenvalues₀_antitone.monovary_antitone hB.eigenvalues₀_antitone
  ·
    exact reindex_mem_doublyStochastic (e₁ := e.symm) (e₂ := e.symm) hDS

end RHLinalg

end
end

section
noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

section Elementary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sq_ge_linear' (x c : ℝ) : 2 * c * x - c ^ 2 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - c)]

lemma sum_sq_lower_of_card_pos_le {q : ι → ℝ}
    {b : ℕ} (hb : #{i | q i ≠ 0} ≤ b) (c : ℝ) :
    2 * c * (∑ i, q i) - c ^ 2 * b ≤ ∑ i, (q i) ^ 2 := by
  classical
  set s : Finset ι := {i | q i ≠ 0} with hs_def
  have hptwise : ∀ i ∈ (univ : Finset ι),
      2 * c * q i - (if i ∈ s then c ^ 2 else 0) ≤ (q i) ^ 2 := by
    intro i _
    rcases eq_or_ne (q i) 0 with hi | hi
    · have his : i ∉ s := by simp [hs_def, mem_filter, hi]
      rw [if_neg his, hi]; simp
    · have his : i ∈ s := by simp [hs_def, mem_filter, hi]
      rw [if_pos his]; exact sq_ge_linear' (q i) c
  have hsum := sum_le_sum hptwise
  simp only [sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul] at hsum
  have hcard : (#s : ℝ) * c ^ 2 ≤ b * c ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg c)
  linarith

end Elementary

lemma trace_mul_nonneg_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by

  rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, mul_assoc,
    trace_mul_comm, ← mul_assoc]
  set M := star (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) * B *
    (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) with hM_def

  have hM : M.PosSemidef := hB.conjTranspose_mul_mul_same _

  simp only [trace, diag_apply, mul_diagonal, Function.comp_apply, map_sum,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (RCLike.nonneg_iff.mp hM.diag_nonneg).1 (hA.eigenvalues_nonneg i)

omit [DecidableEq n] in

lemma re_trace_mul_comm (A B : Matrix n n 𝕜) :
    RCLike.re (B * A).trace = RCLike.re (A * B).trace := by
  rw [trace_mul_comm]

omit [DecidableEq n] in

lemma frobSq_add_hermitian {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobSq (A + B) = frobSq A + 2 * RCLike.re (A * B).trace + frobSq B := by
  unfold frobSq
  rw [(hA.add hB).eq, hA.eq, hB.eq, add_mul, mul_add, mul_add,
    trace_add, trace_add, trace_add, map_add, map_add, map_add,
    re_trace_mul_comm B A]
  ring

omit [DecidableEq n] in
lemma rtrace_sub (A B : Matrix n n 𝕜) : rtrace (A - B) = rtrace A - rtrace B := by
  simp [rtrace, trace_sub, map_sub]

end RHLinalg

end
end

section
noncomputable section

open Matrix RHLinalg
open scoped ComplexOrder

namespace Zeta23
namespace Assembly

variable (Z : ZeroConfig) (P : Params) (T : ℝ)

def NII : ℕ := Z.N (T - D0 T) T + Z.N (2 * T) (2 * T + D0 T)

structure TailInputs (θ₀ : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ₀

  tilde : ∃ hEt : (P.tilde T (Z.Ez P T)).IsHermitian, ∀ i, |hEt.eigenvalues i| ≤ θ₀

  hat : ∃ B : ℝ, 0 ≤ B ∧ |rtrace (P.hat T (Z.Ez P T))| ≤ B ∧
      frobSq (P.hat T (Z.Ez P T)) ≤ B ^ 2 ∧ B ≤ θ₀ / (P.a T * P.L T)

end Assembly
end Zeta23

end
end

section
open Set

noncomputable section

namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂

end Zeta23.ZeroConfig

end
end

section
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

structure RiemannVonMangoldt (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)

end Zeta23

end
end

section
noncomputable section

open Matrix Finset RHLinalg
open scoped ComplexOrder

namespace Zeta23
namespace Assembly


section Frob
open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n]

lemma frobSq_eq_sum_norm_sq (A : Matrix n n 𝕜) : frobSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  unfold frobSq
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, map_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

lemma frobSq_eq_norm_sq (A : Matrix n n 𝕜) : frobSq A = ‖A‖ ^ 2 := by
  rw [frobSq_eq_sum_norm_sq, frobenius_norm_def]
  simp_rw [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

lemma frobSq_nonneg (A : Matrix n n 𝕜) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum_norm_sq]; positivity

lemma norm_eq_sqrt_frobSq (A : Matrix n n 𝕜) : ‖A‖ = Real.sqrt (frobSq A) := by
  rw [frobSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma frobSq_sub_le (G E : Matrix n n 𝕜) :
    frobSq (G - E) ≤ (Real.sqrt (frobSq G) + Real.sqrt (frobSq E)) ^ 2 := by
  rw [frobSq_eq_norm_sq, ← norm_eq_sqrt_frobSq, ← norm_eq_sqrt_frobSq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le G E) 2

end Frob


section HF
open Real

def c₀ : ℝ := 2 * Real.log 2 - 1

lemma c₀_pos : 0 < c₀ := by
  have := Real.log_two_gt_d9; unfold c₀; linarith

lemma ell1_eq (T : ℝ) : ell1 T = l T + c₀ := by simp only [ell1, c₀]; ring

end HF


section Units
open Complex

variable {m : Type*} [Fintype m]

lemma rtrace_smul_ofReal (c : ℝ) (M : Matrix m m ℂ) : rtrace ((c : ℂ) • M) = c * rtrace M := by
  unfold rtrace
  rw [Matrix.trace_smul, smul_eq_mul]
  simp

lemma frobSq_smul_ofReal (c : ℝ) (M : Matrix m m ℂ) :
    frobSq ((c : ℂ) • M) = c ^ 2 * frobSq M := by
  rw [frobSq_eq_sum_norm_sq, frobSq_eq_sum_norm_sq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply, mul_pow, sq_abs]

variable (P : Params) (T : ℝ)

omit [Fintype m] in

lemma hat_eq (M : Matrix m m ℂ) : P.hat T M = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • M := by
  simp [Params.hat]

end Units



section Growth
open Filter Asymptotics Topology Real

lemma tendsto_l_atTop : Tendsto l atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))

lemma eventually_l_pos : ∀ᶠ T in atTop, 0 < l T := tendsto_l_atTop.eventually_gt_atTop 0

lemma eventually_one_le_l : ∀ᶠ T in atTop, 1 ≤ l T := tendsto_l_atTop.eventually_ge_atTop 1

lemma log_eq_l_add {T : ℝ} (hT : 0 < T) : Real.log T = l T + Real.log (2 * π) := by
  rw [l, Real.log_div hT.ne' (by positivity)]; ring

lemma eventually_log_le_two_l : ∀ᶠ T in atTop, Real.log T ≤ 2 * l T := by
  filter_upwards [tendsto_l_atTop.eventually_ge_atTop (Real.log (2 * π)), eventually_gt_atTop 0]
    with T h1 h2
  rw [log_eq_l_add h2]; linarith

lemma eventually_log_nonneg : ∀ᶠ T in atTop, 0 ≤ Real.log T :=
  Real.tendsto_log_atTop.eventually_ge_atTop 0

lemma tendsto_Tl_atTop : Tendsto (fun T => T * l T) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_l_atTop

lemma eventually_N_ge (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ (Z.N T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, h⟩ := hR.main
  filter_upwards [eventually_ge_atTop T₀, eventually_log_le_two_l, eventually_log_nonneg,
    eventually_l_pos, eventually_ge_atTop (16 * π * |C|), eventually_ge_atTop 0] with T hT hlog hlog0 hl hTC hT0
  have h1 := (abs_le.mp (h T hT)).1
  have hc := c₀_pos
  have hℓ : l T ≤ ell1 T := by rw [ell1_eq]; linarith
  have h2 : -(C * Real.log T) ≥ -(|C| * (2 * l T)) := by
    have : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    nlinarith [abs_nonneg C]
  have h3 : T / (2 * π) * l T ≤ T / (2 * π) * ell1 T :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)

  have h4 : 2 * |C| * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg C, Real.pi_pos]
  have : T / (2 * π) * l T = 2 * (T * l T / (4 * π)) := by ring
  linarith

lemma tendsto_N_atTop (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) :
    Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_N_ge Z hR) (tendsto_Tl_atTop.atTop_div_const (by positivity))

lemma isLittleO_N_of_isLittleO_Tl (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun T => T * l T) : f =o[atTop] fun T => (Z.N T (2 * T) : ℝ) := by
  refine hf.trans_isBigO (IsBigO.of_bound (4 * π) ?_)
  filter_upwards [eventually_N_ge Z hR, eventually_ge_atTop 0, eventually_l_pos] with T h hT hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4 * π)
  calc T * l T = 4 * π * (T * l T / (4 * π)) := by field_simp
    _ ≤ 4 * π * (Z.N T (2 * T) : ℝ) := this

lemma isLittleO_l_Tl : l =o[atTop] fun T => T * l T := by
  refine (isLittleO_iff).2 fun c hc => ?_
  filter_upwards [eventually_ge_atTop c⁻¹, eventually_l_pos, eventually_gt_atTop 0] with T hT hl hT0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos (by positivity)]
  have : 1 ≤ c * T := by
    have := mul_le_mul_of_nonneg_left hT hc.le; rwa [mul_inv_cancel₀ hc.ne'] at this
  nlinarith

lemma isLittleO_log_Tl : Real.log =o[atTop] fun T => T * l T := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 2 ?_) isLittleO_l_Tl
  filter_upwards [eventually_log_le_two_l, eventually_log_nonneg, eventually_l_pos] with T h h0 hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_pos hl]; exact h

lemma isLittleO_sqrt_mul_l_Tl : (fun T => Real.sqrt T * l T) =o[atTop] fun T => T * l T := by
  refine (isLittleO_iff).2 fun c hc => ?_
  filter_upwards [eventually_ge_atTop ((c⁻¹) ^ 2), eventually_l_pos, eventually_gt_atTop 0]
    with T hT hl hT0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  have hs : c⁻¹ ≤ Real.sqrt T := by
    rw [show c⁻¹ = Real.sqrt ((c⁻¹) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hT
  have h1 : 1 ≤ c * Real.sqrt T := by
    have := mul_le_mul_of_nonneg_left hs hc.le; rwa [mul_inv_cancel₀ hc.ne'] at this
  have h2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have h3 : Real.sqrt T ≤ c * T := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.sqrt_nonneg T)]
  calc Real.sqrt T * l T ≤ c * T * l T := mul_le_mul_of_nonneg_right h3 hl.le
    _ = c * (T * l T) := by ring

lemma tendsto_rpow_halflam_sub_one (P : Params) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
  have : Tendsto (fun T : ℝ => T ^ (-(1 - P.lam / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  simpa [neg_sub] using this

lemma tendsto_theta_over_L (P : Params) (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T => l T * T ^ (P.lam / 2 - 1) / P.L T) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_halflam_sub_one P hlam1
  have h2 : (fun T => l T * T ^ (P.lam / 2 - 1) / P.L T) =ᶠ[atTop]
      fun T => P.lam⁻¹ * T ^ (P.lam / 2 - 1) := by
    filter_upwards [eventually_l_pos] with T hl
    simp only [Params.L]; field_simp
  rw [tendsto_congr' h2]
  simpa using h1.const_mul P.lam⁻¹

end Growth

section Windows
open Set

variable (Z : ZeroConfig)

lemma window_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.window a c = Z.window a b ∪ Z.window b c := by
  ext ρ
  simp only [ZeroConfig.window, mem_inter_iff, mem_setOf_eq, mem_union]
  constructor
  · rintro ⟨h, h1, h2⟩
    by_cases hb : ρ.im ≤ b
    · exact Or.inl ⟨h, h1, hb⟩
    · exact Or.inr ⟨h, lt_of_not_ge hb, h2⟩
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact ⟨h, h1, h2.trans hbc⟩
    · exact ⟨h, lt_of_le_of_lt hab h1, h2⟩

lemma window_disjoint (a b c : ℝ) : Disjoint (Z.window a b) (Z.window b c) := by
  rw [Set.disjoint_left]
  rintro ρ ⟨_, _, h2⟩ ⟨_, h1, _⟩
  exact absurd h1 (not_lt.2 h2)

theorem N_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Z.N a c = Z.N a b + Z.N b c := by
  unfold ZeroConfig.N
  rw [window_union Z hab hbc, finsum_mem_union (window_disjoint Z a b c)
    (Z.window_finite a b) (Z.window_finite b c)]

variable (T : ℝ)

lemma D0_nonneg : 0 ≤ D0 T := Real.sqrt_nonneg _

variable {T}

theorem NIprime_eq (hT : 0 ≤ T) : Z.NIprime T = Z.N T (2 * T) + NII Z T := by
  unfold ZeroConfig.NIprime NII
  have h0 := D0_nonneg T
  rw [N_add Z (b := T) (by linarith) (by linarith), N_add Z (a := T) (b := 2 * T) (by linarith) (by linarith)]
  ring

end Windows





end Assembly
end Zeta23

end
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
open scoped ComplexConjugate
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

namespace GzGp

variable (P : Params) (T : ℝ)

lemma integral_comp_neg_real (g : ℝ → ℂ) : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := by
  have h := Measure.integral_comp_mul_left g (-1)
  simp only [neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  exact h

lemma phi_neg (u : ℝ) : P.phi T (-u) = P.phi T u := by simp [Params.phi, abs_neg]

lemma phiHat_conj (z : ℂ) : P.phiHat T (conj z) = conj (P.phiHat T z) := by
  show (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = conj (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * z * (u : ℂ)))
  calc (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = ∫ u : ℝ, (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ)))) (-u) := by
        congr 1
        ext u
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
          phi_neg, Complex.ofReal_neg, map_neg]
        congr 2
        ring
    _ = ∫ v : ℝ, conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) :=
        integral_comp_neg_real (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))))
    _ = conj (∫ v : ℝ, (P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) := integral_conj

end GzGp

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

noncomputable def supDeriv (ϱ : ℝ → ℝ) : ℝ := ⨆ x : ℝ, |deriv ϱ x|

noncomputable def l1Deriv2 (ϱ : ℝ → ℝ) : ℝ := ∫ x : ℝ, |deriv (deriv ϱ) x|

noncomputable def cRho (ϱ : ℝ → ℝ) : ℝ :=
  4 * (⨆ x : ℝ, |deriv ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv ϱ) x|

theorem cRho_eq (ϱ : ℝ → ℝ) : cRho ϱ = 4 * supDeriv ϱ + 4 * l1Deriv2 ϱ := rfl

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

theorem phi_eq_one (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : |u| ≤ L / 2 - w) :
    phi ϱ L w u = 1 := by
  unfold phi
  apply hϱ.eq_one
  rw [ge_iff_le, le_div_iff₀ hw]
  linarith

theorem phi_support_subset (hϱ : TaperProfile ϱ) (hw : 0 < w) :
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
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (phi_support_subset hϱ hw)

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
open scoped BigOperators ComplexConjugate
open Complex Set

noncomputable section

namespace Zeta23

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def zerosIn (T₁ T₂ : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

def Ncount (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂, zeroMult ρ

def Ndist (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂).ncard

structure ZetaSeam : Prop where

  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ

  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ)

  mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ

  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

def zetaZeros (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := zeroMult
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

section seam_rfl
variable (hs : ZetaSeam) (T₁ T₂ : ℝ)

@[simp] lemma zetaZeros_carrier : (zetaZeros hs).carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeros_mult : (zetaZeros hs).mult = zeroMult := rfl
@[simp] lemma zetaZeros_simple : (zetaZeros hs).simple = {ρ | zeroMult ρ = 1} := rfl

lemma zetaZeros_window : (zetaZeros hs).window T₁ T₂ = zerosIn T₁ T₂ := by
  ext ρ; simp [ZeroConfig.window, zerosIn]

@[simp] lemma zetaZeros_N : (zetaZeros hs).N T₁ T₂ = Ncount T₁ T₂ := by
  simp [ZeroConfig.N, Ncount, zetaZeros_window]
@[simp] lemma zetaZeros_Nd : (zetaZeros hs).Nd T₁ T₂ = Ndist T₁ T₂ := by
  simp [ZeroConfig.Nd, Ndist, zetaZeros_window]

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

lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top

theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := analyticOrderAt_riemannZeta_ne_top hρ1
  unfold zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega

lemma riemannZeta_zeros_locallyFinite (z : ℂ) :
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
  choose t ht hfin using riemannZeta_zeros_locallyFinite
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
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩

end Zeta23

end
end

section
open Complex
open scoped ComplexConjugate

namespace Zeta23

private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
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

theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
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
    exact zeta_conj_of_one_lt_re hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']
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

private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl two_pi_ne_zero')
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

theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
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
  have hEfac := analyticAt_Efac h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1)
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

theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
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
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  constructor
  ·
    rw [hrefl_eq, riemannZeta_conj h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith

theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  unfold zeroMult
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub h0 h1]

end Zeta23
end

section
noncomputable section

namespace Zeta23

theorem zetaSeam : ZetaSeam := ZetaSeam.of_reflect zeta_reflect_zero zeta_mult_reflect

def zetaZeroConfig : ZeroConfig := zetaZeros zetaSeam

@[simp] lemma zetaZeroConfig_carrier : zetaZeroConfig.carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeroConfig_mult : zetaZeroConfig.mult = zeroMult := rfl

@[simp] lemma zetaZeroConfig_N (T₁ T₂ : ℝ) : zetaZeroConfig.N T₁ T₂ = Ncount T₁ T₂ :=
  zetaZeros_N _ _ _

@[simp] lemma zetaZeroConfig_Nd (T₁ T₂ : ℝ) : zetaZeroConfig.Nd T₁ T₂ = Ndist T₁ T₂ :=
  zetaZeros_Nd _ _ _

end Zeta23

end
end

section
noncomputable section

namespace Zeta23
namespace Tail

def distI (T γ : ℝ) : ℝ := max 0 (max (T - γ) (γ - 2 * T))

lemma distI_of_le {T γ : ℝ} (hT : 0 ≤ T) (h : γ ≤ T) : distI T γ = T - γ := by
  unfold distI
  have h1 : max (T - γ) (γ - 2 * T) = T - γ := max_eq_left (by linarith)
  rw [h1, max_eq_right (by linarith)]

lemma distI_of_ge {T γ : ℝ} (hT : 0 ≤ T) (h : 2 * T ≤ γ) : distI T γ = γ - 2 * T := by
  unfold distI
  have h1 : max (T - γ) (γ - 2 * T) = γ - 2 * T := max_eq_right (by linarith)
  rw [h1, max_eq_right (by linarith)]

def InTail (T γ : ℝ) : Prop := γ ≤ T - Real.sqrt T ∨ 2 * T + Real.sqrt T < γ

lemma sqrt_le_distI_of_InTail {T γ : ℝ} (hT : 0 ≤ T) (h : InTail T γ) :
    Real.sqrt T ≤ distI T γ := by
  have hs := Real.sqrt_nonneg T
  rcases h with h | h
  · rw [distI_of_le hT (by linarith)]; linarith
  · rw [distI_of_ge hT (by linarith)]; linarith

def T₀ : ℝ := 300

structure LocalCount {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (A₀ : ℝ) : Prop where
  one_le : 1 ≤ A₀
  window : ∀ t : ℝ, ∀ s : Finset ι, (∀ ρ ∈ s, t < γ ρ ∧ γ ρ ≤ t + 1) →
    (∑ ρ ∈ s, (m ρ : ℝ)) ≤ A₀ * Real.log (|t| + 3)

lemma LocalCount.A₀_pos {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ : ℝ}
    (h : LocalCount γ m A₀) : 0 < A₀ := lt_of_lt_of_le one_pos h.one_le

end Tail
end Zeta23

end
end

section
noncomputable section

open Finset Real

namespace Zeta23
namespace Tail

lemma inv_pow_three_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 3)⁻¹ ≤ ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 := by
  rw [← sub_nonneg]
  have key : ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 - ((a + 1) ^ 3)⁻¹
      = (3 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 3) := by
    field_simp; ring
  rw [key]; positivity

lemma inv_pow_two_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 2)⁻¹ ≤ a⁻¹ - (a + 1)⁻¹ := by
  rw [← sub_nonneg]
  have key : a⁻¹ - (a + 1)⁻¹ - ((a + 1) ^ 2)⁻¹ = 1 / (a * (a + 1) ^ 2) := by
    field_simp; ring
  rw [key]; positivity

lemma sum_inv_pow_three_le_telescope {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + ((D ^ 2)⁻¹ - ((D + n) ^ 2)⁻¹) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_three_step (a := D + n) (by positivity)
    have e : (D + ((n + 1 : ℕ) : ℝ)) = D + n + 1 := by push_cast; ring
    rw [e]
    calc _ ≤ (D ^ 3)⁻¹ + ((D ^ 2)⁻¹ - ((D + n) ^ 2)⁻¹) / 2
          + (((D + n) ^ 2)⁻¹ - ((D + n + 1) ^ 2)⁻¹) / 2 := add_le_add ih hstep
      _ = _ := by ring

lemma sum_inv_pow_two_le_telescope {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + (D⁻¹ - (D + n)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_two_step (a := D + n) (by positivity)
    have e : (D + ((n + 1 : ℕ) : ℝ)) = D + n + 1 := by push_cast; ring
    rw [e]
    calc _ ≤ (D ^ 2)⁻¹ + (D⁻¹ - (D + n)⁻¹) + ((D + n)⁻¹ - (D + n + 1)⁻¹) :=
          add_le_add ih hstep
      _ = _ := by ring

lemma sum_inv_pow_three_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + (D ^ 2)⁻¹ / 2 := by
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    refine (sum_inv_pow_three_le_telescope hD n).trans ?_
    have : 0 ≤ ((D + n) ^ 2)⁻¹ := by positivity
    linarith

lemma sum_inv_pow_two_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + D⁻¹ := by
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    refine (sum_inv_pow_two_le_telescope hD n).trans ?_
    have : 0 ≤ (D + n)⁻¹ := by positivity
    linarith

lemma log_add_le_log_add_div {B j : ℝ} (hB : 0 < B) (hj : 0 ≤ j) :
    Real.log (B + j) ≤ Real.log B + j / B := by
  have e : B + j = B * (1 + j / B) := by field_simp
  rw [e, Real.log_mul hB.ne' (by positivity)]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + j / B by positivity)
  linarith

lemma sum_window_weights_le (F : Finset ℕ) {B D₀ : ℝ} (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hF : ∀ j ∈ F, D₀ ≤ (j : ℝ) + 1) :
    ∑ j ∈ F, ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)
      ≤ (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B := by
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D₀ := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  set g : ℕ → ℝ := fun j => ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j) with hg
  have hg_nn : ∀ j, 0 ≤ g j := fun j => by
    have : 1 ≤ B + j := by have := (Nat.cast_nonneg j : (0:ℝ) ≤ j); linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this)

  set J₀ : ℕ := ⌈D₀⌉₊ - 1 with hJ₀
  have hceil : 1 ≤ ⌈D₀⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hJ₀succ : J₀ + 1 = ⌈D₀⌉₊ := Nat.sub_add_cancel hceil
  have hJ₀le : (J₀ : ℝ) ≤ D₀ := by
    have h1 : ((J₀ + 1 : ℕ) : ℝ) = ⌈D₀⌉₊ := by rw [hJ₀succ]
    have h2 : (⌈D₀⌉₊ : ℝ) < D₀ + 1 := Nat.ceil_lt_add_one hD0.le
    push_cast at h1; linarith
  have hJ₀ge : ∀ i : ℕ, D₀ + i ≤ ((J₀ + 1 + i : ℕ) : ℝ) := fun i => by
    rw [hJ₀succ]; push_cast; linarith [Nat.le_ceil D₀]
  set N : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.Ico J₀ N := by
    intro j hj
    rw [Finset.mem_Ico]
    refine ⟨?_, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
    have : ⌈D₀⌉₊ ≤ j + 1 := Nat.ceil_le.mpr (by exact_mod_cast hF j hj)
    omega
  calc ∑ j ∈ F, g j
      ≤ ∑ j ∈ Finset.Ico J₀ N, g j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hg_nn j
    _ = ∑ i ∈ range (N - J₀), g (J₀ + i) := Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ _ := ?_
  rcases Nat.eq_zero_or_eq_succ_pred (N - J₀) with h0 | hsucc
  · rw [h0, sum_range_zero]; positivity
  set n := (N - J₀).pred
  rw [hsucc, sum_range_succ']

  have hfirst : g (J₀ + 0) ≤ (D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B := by
    simp only [hg, add_zero]
    have hmax : max D₀ (J₀ : ℝ) = D₀ := max_eq_left hJ₀le
    rw [hmax]
    have hl : Real.log (B + J₀) ≤ Real.log B + D₀ / B :=
      (log_add_le_log_add_div hB0 (Nat.cast_nonneg _)).trans
        (by gcongr)
    calc (D₀ ^ 3)⁻¹ * Real.log (B + J₀) ≤ (D₀ ^ 3)⁻¹ * (Real.log B + D₀ / B) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp

  have hrest : ∀ i ∈ range n, g (J₀ + (i + 1))
      ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := by
    intro i _
    simp only [hg]
    have hji : D₀ + i ≤ ((J₀ + (i + 1) : ℕ) : ℝ) := by
      have := hJ₀ge i; rw [show J₀ + 1 + i = J₀ + (i + 1) by ring] at this; exact this
    set j : ℝ := ((J₀ + (i + 1) : ℕ) : ℝ) with hj
    have hDi : 0 < D₀ + i := by positivity
    have hjpos : 0 < j := lt_of_lt_of_le hDi hji
    have hmax : max D₀ j = j := max_eq_right (by
      have := (Nat.cast_nonneg i : (0:ℝ) ≤ i); linarith)
    rw [hmax]
    have hl : Real.log (B + j) ≤ Real.log B + j / B :=
      log_add_le_log_add_div hB0 hjpos.le
    calc (j ^ 3)⁻¹ * Real.log (B + j) ≤ (j ^ 3)⁻¹ * (Real.log B + j / B) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (j ^ 3)⁻¹ * Real.log B + (j ^ 2)⁻¹ / B := by field_simp
      _ ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := by
          gcongr
  calc ∑ i ∈ range n, g (J₀ + (i + 1)) + g (J₀ + 0)
      ≤ ∑ i ∈ range n, (((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B)
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := add_le_add (sum_le_sum hrest) hfirst
    _ = (∑ i ∈ range n, ((D₀ + i) ^ 3)⁻¹) * Real.log B
        + (∑ i ∈ range n, ((D₀ + i) ^ 2)⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by
          rw [sum_add_distrib, sum_mul, sum_div]
    _ ≤ ((D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + ((D₀ ^ 2)⁻¹ + D₀⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by
          gcongr
          · exact sum_inv_pow_three_le hD0 n
          · exact sum_inv_pow_two_le hD0 n
    _ = _ := by ring

lemma one_side_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ι → ℕ) (key : ι → ℕ)
    {A₀ B D₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hx : ∀ ρ ∈ s, D₀ ≤ x ρ) (hkey_le : ∀ ρ ∈ s, (key ρ : ℝ) ≤ x ρ)
    (hkey_ge : ∀ ρ ∈ s, x ρ ≤ key ρ + 1)
    (hcount : ∀ j : ℕ, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ A₀ * Real.log (B + j)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
      ≤ A₀ * ((2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B
          + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B) := by
  have hD0 : 0 < D₀ := by linarith
  rw [← sum_fiberwise_of_maps_to (g := key) (t := s.image key)
    (fun ρ hρ => mem_image_of_mem key hρ)]
  have hfiber : ∀ j ∈ s.image key,
      ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ A₀ * (((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)) := by
    intro j _
    have hM : 0 < max D₀ (j : ℝ) := lt_max_of_lt_left hD0
    calc ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((max D₀ j) ^ 3)⁻¹ := by
          apply sum_le_sum
          intro ρ hρ
          simp only [mem_filter] at hρ
          obtain ⟨hρs, hρj⟩ := hρ
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply inv_anti₀ (pow_pos hM 3)
          apply pow_le_pow_left₀ hM.le
          refine max_le (hx ρ hρs) ?_
          have := hkey_le ρ hρs
          rw [hρj] at this
          exact this
      _ = ((max D₀ j) ^ 3)⁻¹ * ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ((max D₀ j) ^ 3)⁻¹ * (A₀ * Real.log (B + j)) :=
          mul_le_mul_of_nonneg_left (hcount j) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hfiber).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA₀
  apply sum_window_weights_le _ hB hD₀
  intro j hj
  obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hj
  exact (hx ρ hρ).trans (hkey_ge ρ hρ)

lemma one_le_log_four_mul {T : ℝ} (hT : T₀ ≤ T) : 1 ≤ Real.log (4 * T) := by
  have hT' : (300 : ℝ) ≤ T := hT
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma two_sides_numeric {T : ℝ} (hT : T₀ ≤ T) :
    2 * ((2 * (Real.sqrt T ^ 3)⁻¹ + (Real.sqrt T ^ 2)⁻¹ / 2) * Real.log (2 * T + 4)
          + (2 * (Real.sqrt T ^ 2)⁻¹ + (Real.sqrt T)⁻¹) / (2 * T + 4))
      ≤ 4 * Real.log (4 * T) / T := by
  have hT' : (300 : ℝ) ≤ T := hT
  set u := Real.sqrt T with hu
  have hu2 : u ^ 2 = T := Real.sq_sqrt (by linarith)
  have hu17 : 17 ≤ u := by
    rw [hu, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log (4 * T) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log_four_mul hT
  have hℓ' : Real.log (2 * T + 4) ≤ ℓ :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * T + 4) := Real.log_nonneg (by linarith)
  rw [← hu2] at hℓ' ⊢

  have step1 : (2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * Real.log (2 * u ^ 2 + 4)
      ≤ (2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ :=
    mul_le_mul_of_nonneg_left hℓ' (by positivity)
  have step2 : (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2 + 4) ≤ (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have step3 : 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2))
      ≤ 4 * ℓ / u ^ 2 := by
    rw [← sub_nonneg]
    have key : 4 * ℓ / u ^ 2
        - 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2))
        = (ℓ * (3 * u ^ 2 - 4 * u) - 2 - u) / u ^ 4 := by
      field_simp
      ring
    rw [key]
    apply div_nonneg _ (by positivity)
    have h34 : 0 ≤ 3 * u ^ 2 - 4 * u := by nlinarith
    have := mul_le_mul_of_nonneg_right hℓ1 h34
    nlinarith
  linarith

theorem tail_count_sum_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι) (hs : ∀ ρ ∈ s, InTail T (γ ρ)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ 4 * A₀ * Real.log (4 * T) / T := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T with hD₀def
  have hD₀ : 17 ≤ D₀ := by
    rw [hD₀def, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hD₀2 : (2 : ℝ) ≤ D₀ := by linarith
  have hD₀T : D₀ ≤ T := by
    have : D₀ ^ 2 = T := Real.sq_sqrt hT0
    nlinarith
  set B : ℝ := 2 * T + 4 with hBdef
  have hB : (1 : ℝ) ≤ B := by linarith

  set W : ℝ := (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B

  set slo := s.filter (fun ρ => γ ρ ≤ T - D₀) with hslo
  set shi := s.filter (fun ρ => ¬ γ ρ ≤ T - D₀) with hshi
  have hshi_mem : ∀ ρ ∈ shi, 2 * T + D₀ < γ ρ := by
    intro ρ hρ
    rw [hshi, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact absurd h hρ.2
    · exact h
  have hsplit : ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
      = ∑ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        + ∑ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ :=
    (sum_filter_add_sum_filter_not s _ _).symm

  have hlogmono : ∀ (t : ℝ) (j : ℕ), |t| + 3 ≤ B + j →
      A₀ * Real.log (|t| + 3) ≤ A₀ * Real.log (B + j) := fun t j h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀

  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    have hmem : ∀ ρ ∈ slo, γ ρ ≤ T - D₀ := fun ρ hρ => (mem_filter.mp hρ).2
    have e : ∀ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        = (m ρ : ℝ) * ((T - γ ρ) ^ 3)⁻¹ := fun ρ hρ => by
      rw [distI_of_le hT0 (by linarith [hmem ρ hρ])]
    rw [sum_congr rfl e]
    apply one_side_sum_le slo (fun ρ => T - γ ρ) m (fun ρ => ⌊T - γ ρ⌋₊) hA₀ hB hD₀2
    · intro ρ hρ; linarith [hmem ρ hρ]
    · intro ρ hρ; exact Nat.floor_le (by linarith [hmem ρ hρ])
    · intro ρ hρ; exact (Nat.lt_floor_add_one _).le
    · intro j
      refine (hN.window (T - j - 1) _ ?_).trans (hlogmono _ _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hnn : 0 ≤ T - γ ρ := by linarith [hmem ρ hρs]
        have := (Nat.floor_eq_iff hnn).mp hρj
        constructor <;> linarith [this.1, this.2]
      · have : |T - j - 1| ≤ T + j + 1 := by
          rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        rw [hBdef]; linarith

  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    have hmem := hshi_mem
    have e : ∀ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        = (m ρ : ℝ) * ((γ ρ - 2 * T) ^ 3)⁻¹ := fun ρ hρ => by
      rw [distI_of_ge hT0 (by linarith [hmem ρ hρ])]
    rw [sum_congr rfl e]
    have hceil1 : ∀ ρ ∈ shi, 1 ≤ ⌈γ ρ - 2 * T⌉₊ := fun ρ hρ =>
      Nat.one_le_ceil_iff.mpr (by linarith [hmem ρ hρ])
    have hcast : ∀ ρ ∈ shi, (((⌈γ ρ - 2 * T⌉₊ - 1 : ℕ) : ℝ)) = ⌈γ ρ - 2 * T⌉₊ - 1 :=
      fun ρ hρ => by rw [Nat.cast_sub (hceil1 ρ hρ)]; simp
    apply one_side_sum_le shi (fun ρ => γ ρ - 2 * T) m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1)
      hA₀ hB hD₀2
    · intro ρ hρ; linarith [hmem ρ hρ]
    · intro ρ hρ
      rw [hcast ρ hρ]
      have := Nat.ceil_lt_add_one (show 0 ≤ γ ρ - 2 * T by linarith [hmem ρ hρ])
      linarith
    · intro ρ hρ
      rw [hcast ρ hρ]
      have := Nat.le_ceil (γ ρ - 2 * T)
      linarith
    · intro j
      refine (hN.window (2 * T + j) _ ?_).trans (hlogmono _ _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hc : ⌈γ ρ - 2 * T⌉₊ = j + 1 := by have := hceil1 ρ hρs; omega
        have := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).mp hc
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      · rw [abs_of_nonneg (by positivity), hBdef]; linarith

  rw [hsplit]
  have hnum := two_sides_numeric hT
  calc _ ≤ A₀ * W + A₀ * W := add_le_add hlo hhi
    _ = A₀ * (2 * W) := by ring
    _ ≤ A₀ * (4 * Real.log (4 * T) / T) := mul_le_mul_of_nonneg_left hnum hA₀
    _ = _ := by ring

lemma sum_mult_le_of_windows {ι : Type*} (s : Finset ι) (m : ι → ℕ) (key : ι → ℕ) (K : ℕ)
    {C : ℝ} (hkey : ∀ ρ ∈ s, key ρ < K)
    (hcount : ∀ j < K, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ C) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ K * C := by
  rw [← sum_fiberwise_of_maps_to (g := key) (t := range K)
    (fun ρ hρ => mem_range.mpr (hkey ρ hρ))]
  calc ∑ j ∈ range K, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ)
      ≤ ∑ j ∈ range K, C := sum_le_sum fun j hj => hcount j (mem_range.mp hj)
    _ = K * C := by rw [sum_const, card_range, nsmul_eq_mul]

theorem boundary_count_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι)
    (hs : ∀ ρ ∈ s, (T - Real.sqrt T < γ ρ ∧ γ ρ ≤ T)
      ∨ (2 * T < γ ρ ∧ γ ρ ≤ 2 * T + Real.sqrt T)) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ 3 * A₀ * Real.sqrt T * Real.log (4 * T) := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T with hD₀def
  have hD₀ : 17 ≤ D₀ := by
    rw [hD₀def, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hD₀T : D₀ ^ 2 = T := Real.sq_sqrt hT0
  have hD₀leT : D₀ + 4 ≤ T := by nlinarith
  set K : ℕ := ⌈D₀⌉₊ with hK
  have hKlt : (K : ℝ) < D₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKge : D₀ ≤ K := Nat.le_ceil D₀
  set C : ℝ := A₀ * Real.log (4 * T) with hCdef
  have hlog1 : 1 ≤ Real.log (4 * T) := one_le_log_four_mul hT
  have hC : 0 ≤ C := by positivity
  have hlogmono : ∀ (t : ℝ), |t| + 3 ≤ 4 * T →
      A₀ * Real.log (|t| + 3) ≤ C := fun t h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀
  set slo := s.filter (fun ρ => γ ρ ≤ T) with hslo
  set shi := s.filter (fun ρ => ¬ γ ρ ≤ T) with hshi
  have hlo_mem : ∀ ρ ∈ slo, T - D₀ < γ ρ ∧ γ ρ ≤ T := by
    intro ρ hρ
    rw [hslo, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact h
    · exact absurd hρ.2 (by linarith [h.1])
  have hhi_mem : ∀ ρ ∈ shi, 2 * T < γ ρ ∧ γ ρ ≤ 2 * T + D₀ := by
    intro ρ hρ
    rw [hshi, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact absurd h.2 hρ.2
    · exact h

  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) ≤ K * C := by
    apply sum_mult_le_of_windows slo m (fun ρ => ⌊T - γ ρ⌋₊) K
    · intro ρ hρ
      have h := hlo_mem ρ hρ
      have : (⌊T - γ ρ⌋₊ : ℝ) < K :=
        lt_of_le_of_lt (Nat.floor_le (by linarith [h.2])) (by linarith [h.1])
      exact_mod_cast this
    · intro j hj
      refine (hN.window (T - j - 1) _ ?_).trans (hlogmono _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hnn : 0 ≤ T - γ ρ := by linarith [(hlo_mem ρ hρs).2]
        have := (Nat.floor_eq_iff hnn).mp hρj
        constructor <;> linarith [this.1, this.2]
      · have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
        rw [abs_of_nonneg (by linarith)]
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) ≤ K * C := by
    have hceil1 : ∀ ρ ∈ shi, 1 ≤ ⌈γ ρ - 2 * T⌉₊ := fun ρ hρ =>
      Nat.one_le_ceil_iff.mpr (by linarith [(hhi_mem ρ hρ).1])
    apply sum_mult_le_of_windows shi m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1) K
    · intro ρ hρ
      have h := hhi_mem ρ hρ
      have : ⌈γ ρ - 2 * T⌉₊ ≤ K := by rw [hK]; exact Nat.ceil_mono (by linarith [h.2])
      have := hceil1 ρ hρ
      omega
    · intro j hj
      refine (hN.window (2 * T + j) _ ?_).trans (hlogmono _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hc : ⌈γ ρ - 2 * T⌉₊ = j + 1 := by have := hceil1 ρ hρs; omega
        have := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).mp hc
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      · have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
        rw [abs_of_nonneg (by positivity)]
        linarith

  rw [← sum_filter_add_sum_filter_not s (fun ρ => γ ρ ≤ T)]
  have hK' : (K : ℝ) * C ≤ (D₀ + 1) * C := mul_le_mul_of_nonneg_right hKlt.le hC
  have : (2 : ℝ) * ((D₀ + 1) * C) ≤ 3 * A₀ * D₀ * Real.log (4 * T) := by
    rw [hCdef]
    have : 2 * (D₀ + 1) ≤ 3 * D₀ := by linarith
    have hAl : 0 ≤ A₀ * Real.log (4 * T) := hC
    nlinarith
  linarith

end Tail
end Zeta23

end
end

section
noncomputable section

open Finset Real

namespace Zeta23
namespace Tail

lemma inv_pow_four_step {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    h * ((a + h) ^ 4)⁻¹ ≤ ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 := by
  have hah : 0 < a + h := by linarith
  rw [← sub_nonneg]
  have key : ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 - h * ((a + h) ^ 4)⁻¹
      = (6 * a ^ 2 * h ^ 2 + 4 * a * h ^ 3 + h ^ 4) / (3 * a ^ 3 * (a + h) ^ 4) := by
    field_simp
    ring
  rw [key]
  positivity

lemma sum_inv_pow_four_le_telescope {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range (d + 1), ((D + k * h) ^ 4)⁻¹
      ≤ (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_four_step (a := D + d * h) (h := h) (by positivity) hh
    have hstep' : ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 4)⁻¹
        ≤ (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) := by
      have e : D + ((d + 1 : ℕ) : ℝ) * h = D + d * h + h := by push_cast; ring
      rw [e, le_div_iff₀ (by positivity)]
      calc ((D + d * h + h) ^ 4)⁻¹ * (3 * h) = 3 * (h * ((D + d * h + h) ^ 4)⁻¹) := by ring
        _ ≤ 3 * ((((D + d * h) ^ 3)⁻¹ - ((D + d * h + h) ^ 3)⁻¹) / 3) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = _ := by ring
    calc _ ≤ (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h)
            + (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) :=
          add_le_add ih hstep'
      _ = _ := by ring

lemma sum_inv_pow_four_le {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range d, ((D + k * h) ^ 4)⁻¹ ≤ (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) := by
  cases d with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ d =>
    refine (sum_inv_pow_four_le_telescope hD hh d).trans ?_
    have : 0 ≤ ((D + d * h) ^ 3)⁻¹ / (3 * h) := by positivity
    calc (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h)
        = (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) - ((D + d * h) ^ 3)⁻¹ / (3 * h) := by ring
      _ ≤ _ := by linarith

lemma grid_const_bound {D L : ℝ} (hD : 1 ≤ D) (hL : 2 ≤ L) :
    (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L)) ≤ L * (D ^ 3)⁻¹ := by
  have hD0 : 0 < D := by linarith
  have hπ : 2 ≤ π := Real.two_le_pi
  have h1 : (D ^ 4)⁻¹ ≤ (D ^ 3)⁻¹ := by
    apply inv_anti₀ (by positivity)
    calc D ^ 3 = D ^ 3 * 1 := by ring
      _ ≤ D ^ 3 * D := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = D ^ 4 := by ring
  have h2 : (D ^ 3)⁻¹ / (3 * (2 * π / L)) = (L / (6 * π)) * (D ^ 3)⁻¹ := by
    field_simp
    ring
  rw [h2]
  have h3 : L / (6 * π) ≤ L / 2 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hD3 : 0 ≤ (D ^ 3)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 hD3]

theorem grid_sum_le {T L γ : ℝ} {d : ℕ} (hL : 2 ≤ L) (hT : 0 < T)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (hD : 1 ≤ distI T γ) :
    ∑ k ∈ range d, (|γ - (T + k * (2 * π / L))| ^ 4)⁻¹ ≤ L * ((distI T γ) ^ 3)⁻¹ := by
  set h := 2 * π / L with hh_def
  have hLpos : 0 < L := by linarith
  have hh : 0 < h := by positivity

  have hside : 1 ≤ T - γ ∨ 1 ≤ γ - 2 * T := by
    unfold distI at hD
    rcases le_max_iff.mp hD with h0 | h1
    · exact absurd h0 (by norm_num)
    · exact le_max_iff.mp h1
  rcases hside with hlt | hgt
  ·
    have hDeq : distI T γ = T - γ := distI_of_le hT.le (by linarith)
    rw [hDeq] at hD ⊢
    have hterm : ∀ k ∈ range d,
        (|γ - (T + k * h)| ^ 4)⁻¹ = ((T - γ + k * h) ^ 4)⁻¹ := by
      intro k _
      have hk : 0 ≤ (k : ℝ) * h := by positivity
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [sum_congr rfl hterm]
    exact (sum_inv_pow_four_le (by linarith) hh d).trans (grid_const_bound hD hL)
  ·
    have hDeq : distI T γ = γ - 2 * T := distI_of_ge hT.le (by linarith)
    rw [hDeq] at hD ⊢
    have hD0 : 0 < γ - 2 * T := by linarith
    rw [← sum_range_reflect]
    have hterm : ∀ k ∈ range d,
        (|γ - (T + ((d - 1 - k : ℕ) : ℝ) * h)| ^ 4)⁻¹ ≤ ((γ - 2 * T + k * h) ^ 4)⁻¹ := by
      intro k hk
      have hkd : k < d := mem_range.mp hk
      have hcast : ((d - 1 - k : ℕ) : ℝ) = d - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hk0 : 0 ≤ (k : ℝ) * h := by positivity

      have hle : T + ((d : ℝ) - 1 - k) * h ≤ 2 * T - h - k * h := by nlinarith
      have hpos : γ - 2 * T + k * h ≤ γ - (T + ((d : ℝ) - 1 - k) * h) := by linarith
      have hpos' : 0 < γ - 2 * T + k * h := by linarith
      rw [abs_of_pos (by linarith)]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hpos'.le hpos 4
    exact (sum_le_sum hterm).trans
      ((sum_inv_pow_four_le hD0 hh d).trans (grid_const_bound hD hL))

end Tail
end Zeta23

end
end

section
noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace Zeta23
namespace Tail

open RHLinalg

variable {n : Type*} [Fintype n] [DecidableEq n]

def traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) : ℝ := ∑ i, |hE.eigenvalues i|

lemma traceNorm_nonneg {E : Matrix n n ℂ} (hE : E.IsHermitian) : 0 ≤ traceNorm hE :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma abs_rtrace_le_traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) :
    |rtrace E| ≤ traceNorm hE := by
  rw [rtrace_eq_sum_eigenvalues hE]
  exact abs_sum_le_sum_abs _ _

lemma frobSq_le_traceNorm_sq {E : Matrix n n ℂ} (hE : E.IsHermitian) :
    frobSq E ≤ (traceNorm hE) ^ 2 := by
  rw [frobSq_hermitian_eq_sum_sq_eigenvalues hE, traceNorm]
  calc ∑ i, hE.eigenvalues i ^ 2 = ∑ i, |hE.eigenvalues i| ^ 2 := by simp [sq_abs]
    _ ≤ (∑ i, |hE.eigenvalues i|) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)

lemma abs_eigenvalues_le_traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) (i : n) :
    |hE.eigenvalues i| ≤ traceNorm hE :=
  single_le_sum (f := fun i => |hE.eigenvalues i|) (fun _ _ => abs_nonneg _) (mem_univ i)

private lemma mul_le_half_sq_add_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem traceNorm_le_of_hasSum_vecMulVec {ι : Type*} {E : Matrix n n ℂ}
    (hE : E.IsHermitian) (c : ι → ℝ) (hc : ∀ ρ, 0 ≤ c ρ) (u : ι → n → ℂ) {S : ℝ}
    (hS : HasSum (fun ρ => c ρ * ∑ k, ‖u ρ k‖ ^ 2) S)
    (hEsum : HasSum (fun ρ => ((c ρ : ℝ) : ℂ) • vecMulVec (u ρ) (u ρ)) E) :
    traceNorm hE ≤ S := by
  set U : Matrix n n ℂ := (hE.eigenvectorUnitary : Matrix n n ℂ) with hU

  set α : n → ι → ℂ := fun i ρ => (star U *ᵥ u ρ) i with hα
  set β : n → ι → ℂ := fun i ρ => (star U *ᵥ star (u ρ)) i with hβ

  have hEkl : ∀ k l, HasSum (fun ρ => ((c ρ : ℝ) : ℂ) * (u ρ k * u ρ l)) (E k l) := by
    intro k l
    have := (Pi.hasSum.mp (Pi.hasSum.mp hEsum k)) l
    simpa only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] using this

  have hlam : ∀ i, HasSum (fun ρ => ((c ρ : ℝ) : ℂ) * (α i ρ * star (β i ρ)))
      ((hE.eigenvalues i : ℝ) : ℂ) := by
    intro i
    have hv : (fun k => U k i) = (hE.eigenvectorBasis i).ofLp := by
      funext k; exact hE.eigenvectorUnitary_apply k i
    have hEv : E *ᵥ (fun k => U k i) = ((hE.eigenvalues i : ℝ) : ℂ) • (fun k => U k i) := by
      have h := hE.mulVec_eigenvectorBasis i
      rw [← hv] at h
      rw [h]
      funext k
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    have hvv : star (fun k => U k i) ⬝ᵥ (fun k => U k i) = 1 := by
      have h1 := Matrix.UnitaryGroup.star_mul_self hE.eigenvectorUnitary
      have := congrFun (congrFun h1 i) i
      simpa [hU, Matrix.mul_apply, Matrix.star_apply, dotProduct] using this
    have hquad : star (fun k => U k i) ⬝ᵥ (E *ᵥ fun k => U k i)
        = ((hE.eigenvalues i : ℝ) : ℂ) := by
      rw [hEv, dotProduct_smul, hvv, smul_eq_mul, mul_one]
    have hexp : star (fun k => U k i) ⬝ᵥ (E *ᵥ fun k => U k i)
        = ∑ k, star (U k i) * ∑ l, E k l * U l i := by
      simp only [dotProduct, mulVec, Pi.star_apply]
    have h2 : HasSum (fun ρ => ∑ k, star (U k i) *
        ∑ l, (((c ρ : ℝ) : ℂ) * (u ρ k * u ρ l)) * U l i)
        (∑ k, star (U k i) * ∑ l, E k l * U l i) := by
      apply hasSum_sum; intro k _
      apply HasSum.mul_left
      apply hasSum_sum; intro l _
      exact (hEkl k l).mul_right _
    rw [← hexp, hquad] at h2
    convert h2 using 1
    funext ρ
    simp only [hα, hβ, mulVec, dotProduct, Matrix.star_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

  set F : n → ι → ℝ := fun i ρ => c ρ * ((‖α i ρ‖ ^ 2 + ‖β i ρ‖ ^ 2) / 2) with hF
  have hF_sum : ∀ ρ, ∑ i, F i ρ = c ρ * ∑ k, ‖u ρ k‖ ^ 2 := by
    intro ρ
    simp only [hF, hα, hβ]
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_normSq_unitary_mulVec hE (u ρ),
      sum_normSq_unitary_mulVec hE (star (u ρ))]
    congr 1
    simp only [Pi.star_apply, norm_star]
    ring
  have hF_nonneg : ∀ i ρ, 0 ≤ F i ρ := fun i ρ => by
    have := hc ρ; simp only [hF]; positivity
  have hF_summable : ∀ i, Summable (F i) := by
    intro i
    refine Summable.of_nonneg_of_le (hF_nonneg i) (fun ρ => ?_) hS.summable
    rw [← hF_sum ρ]
    exact single_le_sum (f := fun j => F j ρ) (fun j _ => hF_nonneg j ρ) (mem_univ i)

  have hbound : ∀ i, |hE.eigenvalues i| ≤ ∑' ρ, F i ρ := by
    intro i
    have h := HasSum.norm_le_of_bounded (hlam i) (hF_summable i).hasSum (fun ρ => ?_)
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using h
    · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc ρ)]
      simp only [hF]
      exact mul_le_mul_of_nonneg_left (mul_le_half_sq_add_sq _ _) (hc ρ)

  calc traceNorm hE = ∑ i, |hE.eigenvalues i| := rfl
    _ ≤ ∑ i, ∑' ρ, F i ρ := sum_le_sum fun i _ => hbound i
    _ = ∑' ρ, ∑ i, F i ρ := (Summable.tsum_finsetSum (fun i _ => hF_summable i)).symm
    _ = ∑' ρ, c ρ * ∑ k, ‖u ρ k‖ ^ 2 := tsum_congr hF_sum
    _ = S := hS.tsum_eq

end Tail
end Zeta23

end
end

section
noncomputable section

open Matrix Finset Complex
open scoped ComplexOrder

namespace Zeta23
namespace Tail

open RHLinalg

def theta0 (A₀ K T : ℝ) : ℝ := 4 * A₀ * K ^ 2 * Real.log (4 * T) / T

lemma theta0_nonneg {A₀ K T : ℝ} (hA₀ : 0 ≤ A₀) (hT : T₀ ≤ T) : 0 ≤ theta0 A₀ K T := by
  have hT' : (300:ℝ) ≤ T := hT
  have := one_le_log_four_mul hT
  unfold theta0; positivity

lemma log_four_mul_le_two_mul_l {T : ℝ} (hT : T₀ ≤ T) : Real.log (4 * T) ≤ 2 * l T := by
  have hT' : (300:ℝ) ≤ T := hT
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hπ0 : 0 < Real.pi := Real.pi_pos
  unfold l
  have h2π : 0 < T / (2 * Real.pi) := by positivity
  have hsq : (2 * Real.pi) * (2 * Real.pi) ≤ 64 := by nlinarith
  have h : Real.log (4 * T) ≤ Real.log ((T / (2 * Real.pi)) * (T / (2 * Real.pi))) := by
    apply Real.log_le_log (by positivity)
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  rw [Real.log_mul h2π.ne' h2π.ne'] at h
  linarith

theorem theta0_le (P : Params) (hP : P.ValidQ) {T A₀ C₁ R : ℝ} (hT : T₀ ≤ T) (hA₀ : 0 ≤ A₀)
    (hC₁ : 0 ≤ C₁) (hC₁R : C₁ ≤ 2 * R) :
    theta0 A₀ (Real.exp (P.L T / 4) * C₁) T ≤ 32 * A₀ * R ^ 2 * l T * T ^ (P.lam / 2 - 1) := by
  have hT' : (300:ℝ) ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hlam := hP.lam_pos

  have hexp : Real.exp (P.L T / 4) ^ 2 ≤ T ^ (P.lam / 2) := by
    rw [← Real.exp_nat_mul]; push_cast
    have : (2:ℝ) * (P.L T / 4) = (P.lam / 2) * Real.log (T / (2 * Real.pi)) := by
      unfold Params.L l; ring
    rw [this, ← Real.log_rpow (by positivity), Real.exp_log (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
  have hlog := log_four_mul_le_two_mul_l hT
  have hl0 : 0 ≤ l T := by
    have := one_le_log_four_mul hT; linarith
  have hK2 : (Real.exp (P.L T / 4) * C₁) ^ 2 ≤ T ^ (P.lam / 2) * (4 * R ^ 2) := by
    rw [mul_pow]
    apply mul_le_mul hexp _ (by positivity) (by positivity)
    nlinarith
  unfold theta0
  rw [div_le_iff₀ hT0]
  have hTpow : T ^ (P.lam / 2 - 1) * T = T ^ (P.lam / 2) := by
    rw [Real.rpow_sub hT0, Real.rpow_one, div_mul_cancel₀ _ hT0.ne']
  calc 4 * A₀ * (Real.exp (P.L T / 4) * C₁) ^ 2 * Real.log (4 * T)
      ≤ 4 * A₀ * (T ^ (P.lam / 2) * (4 * R ^ 2)) * (2 * l T) := by
        apply mul_le_mul _ hlog (by linarith [one_le_log_four_mul hT]) (by positivity)
        exact mul_le_mul_of_nonneg_left hK2 (by positivity)
    _ = 32 * A₀ * R ^ 2 * l T * T ^ (P.lam / 2 - 1) * T := by rw [mul_assoc _ _ T, hTpow]; ring

theorem LocalCount.ofWindowCount (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    LocalCount (fun ρ : Z.carrier => (ρ : ℂ).im) (fun ρ : Z.carrier => Z.mult ρ) A₀ where
  one_le := hA₀
  window t s hs := by
    classical
    refine le_trans ?_ (hloc t)
    have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      rw [Set.Finite.mem_toFinset]
      exact ⟨ρ.2, hs ρ hρ⟩
    have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
    rw [Finset.sum_map] at h
    exact_mod_cast h

section Concrete

variable (Z : ZeroConfig) (P : Params) (T : ℝ)

def uvec (ρ : ℂ) : Fin (P.d T) → ℂ := fun k => P.phiHat T (gammaOf ρ - P.tau T k)

lemma Gsummand_eq (k l : Fin (P.d T)) (ρ : ℂ) :
    Z.Gsummand P T k l ρ = (Z.mult ρ : ℂ) * (uvec P T ρ k * uvec P T ρ l) := by
  unfold ZeroConfig.Gsummand uvec; ring

lemma gammaOf_sub_ofReal (ρ : ℂ) (x : ℝ) :
    gammaOf ρ - x = ((ρ.im - x : ℝ) : ℂ) - I * ((ρ.re - 1 / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [gammaOf]

variable {P T}

lemma tau_fin (k : Fin (P.d T)) : P.tau T k = T + (k : ℕ) * (2 * Real.pi / P.L T) := by
  unfold Params.tau Params.hgrid; push_cast; ring

lemma d_mul_hgrid_le (hL : 0 < P.L T) (hT : 0 ≤ T) :
    (P.d T : ℝ) * (2 * Real.pi / P.L T) ≤ T := by
  have hπ := Real.pi_pos
  have hfl : (P.d T : ℝ) ≤ P.L T * T / (2 * Real.pi) := Nat.floor_le (by positivity)
  calc (P.d T : ℝ) * (2 * Real.pi / P.L T)
      ≤ (P.L T * T / (2 * Real.pi)) * (2 * Real.pi / P.L T) :=
        mul_le_mul_of_nonneg_right hfl (by positivity)
    _ = T := by field_simp

lemma tau_mem (hL : 0 < P.L T) (hT : 0 ≤ T) (k : Fin (P.d T)) :
    T ≤ P.tau T k ∧ P.tau T k < 2 * T := by
  rw [tau_fin]
  have hπ := Real.pi_pos
  have hh : 0 < 2 * Real.pi / P.L T := by positivity
  have hk : ((k : ℕ) : ℝ) + 1 ≤ P.d T := by exact_mod_cast k.2
  have hd := d_mul_hgrid_le hL hT
  constructor
  · have : 0 ≤ ((k : ℕ) : ℝ) * (2 * Real.pi / P.L T) := by positivity
    linarith
  · nlinarith

variable {Z}

lemma norm_uvec_le (hL : 0 < P.L T) (hT : 0 < T) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
        ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2)
    {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (htail : InTail T ρ.im) (k : Fin (P.d T)) :
    ‖uvec P T ρ k‖
      ≤ (Real.exp (P.L T / 4) * C₁) * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 2)⁻¹ := by
  set r : ℝ := ρ.im - P.tau T k with hr
  set y : ℝ := ρ.re - 1 / 2 with hy
  have hstrip := Z.strip ρ hρ
  have hyab : |y| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2]
  have hτ := tau_mem hL hT.le k
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hr0 : r ≠ 0 := by
    rcases htail with h | h
    · have : r < 0 := by rw [hr]; linarith
      exact this.ne
    · have : 0 < r := by rw [hr]; linarith
      exact this.ne'
  have hz : (r : ℂ) - I * y ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hr0 this
  have hnormz : r ^ 2 ≤ ‖(r : ℂ) - I * y‖ ^ 2 := by
    have h1 : |((r : ℂ) - I * y).re| ≤ ‖(r : ℂ) - I * y‖ := Complex.abs_re_le_norm _
    have h2 : ((r : ℂ) - I * y).re = r := by simp
    rw [h2] at h1
    calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg r) h1 2
  have hrsq : 0 < r ^ 2 := by positivity
  have heq : uvec P T ρ k = P.phiHat T (r - I * y) := by
    unfold uvec; rw [gammaOf_sub_ofReal]
  rw [heq, ← tau_fin, ← hr, sq_abs]
  calc ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2 :=
        hdecay r y hyab hz
    _ ≤ Real.exp (P.L T / 4) * C₁ / r ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hrsq hnormz
    _ = _ := by rw [div_eq_mul_inv]

lemma norm_sq_uvec_le (hT : T₀ ≤ T) (hL : 2 ≤ P.L T) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
        ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2)
    {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (htail : InTail T ρ.im) :
    ∑ k, ‖uvec P T ρ k‖ ^ 2
      ≤ (Real.exp (P.L T / 4) * C₁) ^ 2 * P.L T * ((distI T ρ.im) ^ 3)⁻¹ := by
  have hT' : (300 : ℝ) ≤ T := hT
  have hL0 : 0 < P.L T := by linarith
  set K := Real.exp (P.L T / 4) * C₁ with hK
  have hK0 : 0 ≤ K := by positivity
  have hD : 1 ≤ distI T ρ.im := by
    have h1 := sqrt_le_distI_of_InTail (by linarith) htail
    have h2 : (17 : ℝ) ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  calc ∑ k, ‖uvec P T ρ k‖ ^ 2
      ≤ ∑ k : Fin (P.d T),
          K ^ 2 * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹ := by
        refine sum_le_sum fun k _ => ?_
        have h := norm_uvec_le hL0 (by linarith) hC₁ hdecay hρ htail k
        calc ‖uvec P T ρ k‖ ^ 2
            ≤ (K * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 2)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = _ := by rw [mul_pow, inv_pow, ← pow_mul]
    _ = K ^ 2 * ∑ k ∈ range (P.d T),
          (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹ := by
        rw [mul_sum, Fin.sum_univ_eq_sum_range
          (fun k : ℕ => K ^ 2 * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹)]
    _ ≤ K ^ 2 * (P.L T * ((distI T ρ.im) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (grid_sum_le hL (by linarith) (d_mul_hgrid_le hL0 (by linarith)) hD) (sq_nonneg _)
    _ = _ := by ring

end Concrete

section Series

variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}

structure TailHyp (Z : ZeroConfig) (P : Params) (T A₀ C₁ : ℝ) : Prop where
  hT : T₀ ≤ T
  hL : 2 ≤ P.L T
  hA₀ : 1 ≤ A₀

  hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
  hC₁ : 0 ≤ C₁

  hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
    ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2

lemma finite_notTail (Z : ZeroConfig) (T : ℝ) :
    {ρ : Z.carrier | ¬ InTail T (ρ : ℂ).im}.Finite := by
  have hfin : (Z.ZIprime T).Finite := Z.finite_window _ _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  simp only [Set.mem_setOf_eq, InTail, not_or, not_le, not_lt] at hρ
  exact ⟨ρ.2, hρ.1, hρ.2⟩

namespace TailHyp

variable (H : TailHyp Z P T A₀ C₁)
include H

lemma L_pos : 0 < P.L T := by linarith [H.hL]
lemma A₀_nonneg : 0 ≤ A₀ := by linarith [H.hA₀]

def sA (_ : TailHyp Z P T A₀ C₁) : Finset Z.carrier := (finite_notTail Z T).toFinset

lemma not_mem_sA_iff (ρ : Z.carrier) : ρ ∉ H.sA ↔ InTail T (ρ : ℂ).im := by
  rw [sA, Set.Finite.mem_toFinset]; simp

def K (_ : TailHyp Z P T A₀ C₁) : ℝ := Real.exp (P.L T / 4) * C₁

lemma partial_sum_le (u : Finset {ρ : Z.carrier // ρ ∉ H.sA}) :
    ∑ x ∈ u, (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
      ≤ P.L T * theta0 A₀ H.K T := by
  classical
  have hLC := LocalCount.ofWindowCount Z H.hA₀ H.hloc

  set s : Finset Z.carrier := u.map (Function.Embedding.subtype _) with hs
  have hs_tail : ∀ ρ ∈ s, InTail T ((fun ρ : Z.carrier => (ρ : ℂ).im) ρ) := by
    intro ρ hρ
    rw [hs, Finset.mem_map] at hρ
    obtain ⟨x, _, rfl⟩ := hρ
    exact (H.not_mem_sA_iff _).mp x.2
  have hcount := tail_count_sum_le hLC H.hT s hs_tail
  have hterm : ∀ x ∈ u,
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
        ≤ H.K ^ 2 * P.L T *
          ((Z.mult (x : Z.carrier) : ℝ) * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) := by
    intro x _
    have hx : InTail T ((x : Z.carrier) : ℂ).im := (H.not_mem_sA_iff _).mp x.2
    have h := norm_sq_uvec_le H.hT H.hL H.hC₁ H.hdecay (x : Z.carrier).2 hx
    have hm : (0:ℝ) ≤ Z.mult (x : Z.carrier) := Nat.cast_nonneg _
    calc _ ≤ (Z.mult (x : Z.carrier) : ℝ) * (H.K ^ 2 * P.L T * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left h hm
      _ = _ := by ring
  calc _ ≤ ∑ x ∈ u, H.K ^ 2 * P.L T *
          ((Z.mult (x : Z.carrier) : ℝ) * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) :=
        sum_le_sum hterm
    _ = H.K ^ 2 * P.L T *
          ∑ ρ ∈ s, (Z.mult ρ : ℝ) * ((distI T (ρ : ℂ).im) ^ 3)⁻¹ := by
        rw [← mul_sum, hs, Finset.sum_map]; rfl
    _ ≤ H.K ^ 2 * P.L T * (4 * A₀ * Real.log (4 * T) / T) :=
        mul_le_mul_of_nonneg_left hcount (by have := H.L_pos; positivity)
    _ = P.L T * theta0 A₀ H.K T := by unfold theta0; ring

lemma summable_tail :
    Summable (fun x : {ρ : Z.carrier // ρ ∉ H.sA} =>
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2) :=
  summable_of_sum_le (fun x => by positivity) H.partial_sum_le

lemma tsum_tail_le :
    ∑' x : {ρ : Z.carrier // ρ ∉ H.sA},
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
      ≤ P.L T * theta0 A₀ H.K T :=
  Real.tsum_le_of_sum_le (fun x => by positivity) H.partial_sum_le

lemma summable_Gsummand (k l : Fin (P.d T)) :
    Summable (fun ρ : Z.carrier => Z.Gsummand P T k l ρ) := by
  apply (Finset.summable_compl_iff H.sA).mp
  refine Summable.of_norm_bounded H.summable_tail (fun x => ?_)
  rw [Gsummand_eq, norm_mul, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 : ‖uvec P T (x : Z.carrier) k‖ ^ 2 ≤ ∑ j, ‖uvec P T (x : Z.carrier) j‖ ^ 2 :=
    single_le_sum (f := fun j => ‖uvec P T (x : Z.carrier) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  have h2 : ‖uvec P T (x : Z.carrier) l‖ ^ 2 ≤ ∑ j, ‖uvec P T (x : Z.carrier) j‖ ^ 2 :=
    single_le_sum (f := fun j => ‖uvec P T (x : Z.carrier) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ l)
  nlinarith [sq_nonneg (‖uvec P T (x : Z.carrier) k‖ - ‖uvec P T (x : Z.carrier) l‖),
    norm_nonneg (uvec P T (x : Z.carrier) k), norm_nonneg (uvec P T (x : Z.carrier) l)]

lemma Az_eq_sum (k l : Fin (P.d T)) :
    Z.Az P T k l = ∑ x ∈ H.sA, Z.Gsummand P T k l (x : ℂ) := by
  classical
  have hfin : (Z.ZIprime T).Finite := Z.finite_window _ _
  show (∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hmap : H.sA.map (Function.Embedding.subtype _) = hfin.toFinset := by
    ext y
    rw [Finset.mem_map, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ¬ InTail T ((x : Z.carrier) : ℂ).im := by
        rw [sA, Set.Finite.mem_toFinset] at hx; exact hx
      simp only [InTail, not_or, not_le, not_lt] at hx'
      exact ⟨x.2, hx'.1, hx'.2⟩
    · rintro ⟨hy, h1, h2⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [sA, Set.Finite.mem_toFinset]
      simp only [Set.mem_setOf_eq, InTail, not_or, not_le, not_lt]
      exact ⟨h1, h2⟩
  rw [← hmap, Finset.sum_map]
  rfl

theorem hasSum_Ez :
    HasSum (fun x : {ρ : Z.carrier // ρ ∉ H.sA} =>
      ((Z.mult (x : Z.carrier) : ℝ) : ℂ) • vecMulVec (uvec P T (x : Z.carrier)) (uvec P T (x : Z.carrier)))
      (Z.Ez P T) := by
  refine Pi.hasSum.mpr fun k => Pi.hasSum.mpr fun l => ?_
  have hG : HasSum (fun ρ : Z.carrier => Z.Gsummand P T k l ρ) (Z.Gz P T k l) :=
    (H.summable_Gsummand k l).hasSum
  have hE : HasSum (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => Z.Gsummand P T k l (x : Z.carrier))
      (Z.Ez P T k l) := by
    apply (Finset.hasSum_compl_iff (f := fun ρ : Z.carrier => Z.Gsummand P T k l ρ) H.sA).mpr
    have : Z.Ez P T k l + ∑ x ∈ H.sA, Z.Gsummand P T k l (x : ℂ) = Z.Gz P T k l := by
      rw [← H.Az_eq_sum]; show (Z.Gz P T - Z.Az P T) k l + _ = _; simp
    rw [this]; exact hG
  simpa only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Complex.ofReal_natCast,
    Gsummand_eq] using hE

theorem traceNorm_smul_Ez_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hM : (((κ : ℝ) : ℂ) • Z.Ez P T).IsHermitian) :
    traceNorm hM ≤ κ * (P.L T * theta0 A₀ H.K T) := by
  have hsum := H.hasSum_Ez
  have hS := H.summable_tail.hasSum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H.tsum_tail_le hκ)
  apply traceNorm_le_of_hasSum_vecMulVec hM
    (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => κ * (Z.mult (x : Z.carrier) : ℝ))
    (fun x => by positivity)
    (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => uvec P T (x : Z.carrier))
  · have := hS.mul_left κ
    simpa only [mul_assoc] using this
  · have := hsum.const_smul ((κ : ℝ) : ℂ)
    simpa only [smul_smul, Complex.ofReal_mul] using this

end TailHyp

theorem prop_tail {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ} (H : TailHyp Z P T A₀ C₁)
    (ha : 0 < P.a T)
    (hEt : (P.tilde T (Z.Ez P T)).IsHermitian) (hEh : (P.hat T (Z.Ez P T)).IsHermitian) :
    (∀ i, |hEt.eigenvalues i| ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T) ∧
    traceNorm hEt ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T ∧
    traceNorm hEh ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T / (P.a T * P.L T) := by
  have hL := H.L_pos

  have htilde : P.tilde T (Z.Ez P T) = (((P.L T)⁻¹ : ℝ) : ℂ) • Z.Ez P T := by
    unfold Params.tilde; rw [Complex.ofReal_inv]
  have hEt' : ((((P.L T)⁻¹ : ℝ) : ℂ) • Z.Ez P T).IsHermitian := htilde ▸ hEt
  have h1 : traceNorm hEt ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T := by
    have h := H.traceNorm_smul_Ez_le (κ := (P.L T)⁻¹) (by positivity) hEt'
    have e : (P.L T)⁻¹ * (P.L T * theta0 A₀ H.K T) = theta0 A₀ H.K T := by
      field_simp
    rw [e] at h
    convert h using 2
    rfl

  have hhat : P.hat T (Z.Ez P T) = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • Z.Ez P T := by
    unfold Params.hat; push_cast; rfl
  have hEh' : ((((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • Z.Ez P T).IsHermitian := hhat ▸ hEh
  have h2 : traceNorm hEh ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T / (P.a T * P.L T) := by
    have h := H.traceNorm_smul_Ez_le (κ := (P.a T * P.L T ^ 2)⁻¹) (by positivity) hEh'
    have e : (P.a T * P.L T ^ 2)⁻¹ * (P.L T * theta0 A₀ H.K T)
        = theta0 A₀ H.K T / (P.a T * P.L T) := by
      field_simp
    rw [e] at h
    convert h using 2
    rfl
  exact ⟨fun i => (abs_eigenvalues_le_traceNorm hEt i).trans h1, h1, h2⟩

end Series

section Hermitian

lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]

lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by simp [reflect]

lemma gammaOf_reflect (ρ : ℂ) : gammaOf (reflect ρ) = (starRingEnd ℂ) (gammaOf ρ) := by
  apply Complex.ext <;> simp [gammaOf, reflect]; ring

variable {P : Params} {T : ℝ}

lemma uvec_reflect
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z))
    (ρ : ℂ) (k : Fin (P.d T)) :
    uvec P T (reflect ρ) k = (starRingEnd ℂ) (uvec P T ρ k) := by
  unfold uvec
  rw [gammaOf_reflect, ← hconj, map_sub, Complex.conj_ofReal]

variable {Z : ZeroConfig} {A₀ C₁ : ℝ}

theorem TailHyp.Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (Z.Ez P T).IsHermitian := by
  classical

  have hrefl : ∀ x : {ρ : Z.carrier // ρ ∉ H.sA},
      (⟨reflect ((x : Z.carrier) : ℂ), Z.reflect_mem _ (x : Z.carrier).2⟩ : Z.carrier) ∉ H.sA := by
    intro x
    rw [H.not_mem_sA_iff]
    simp only [reflect_im]
    exact (H.not_mem_sA_iff _).mp x.2
  set σ : {ρ : Z.carrier // ρ ∉ H.sA} → {ρ : Z.carrier // ρ ∉ H.sA} :=
    fun x => ⟨⟨reflect ((x : Z.carrier) : ℂ), Z.reflect_mem _ (x : Z.carrier).2⟩, hrefl x⟩ with hσdef
  have hσ : Function.Involutive σ := fun x => by
    apply Subtype.ext; apply Subtype.ext
    simp only [hσdef, reflect_reflect]
  set f : {ρ : Z.carrier // ρ ∉ H.sA} → Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
    fun x => ((Z.mult (x : Z.carrier) : ℝ) : ℂ) •
      vecMulVec (uvec P T (x : Z.carrier)) (uvec P T (x : Z.carrier)) with hfdef
  have hf : HasSum f (Z.Ez P T) := H.hasSum_Ez
  have hfH : HasSum (fun x => (f x)ᴴ) (Z.Ez P T)ᴴ := hf.matrix_conjTranspose
  have hfσ : ∀ x, (f x)ᴴ = f (σ x) := by
    intro x
    ext k l
    have hm : Z.mult (reflect ((x : Z.carrier) : ℂ)) = Z.mult ((x : Z.carrier) : ℂ) :=
      Z.mult_reflect _ (x : Z.carrier).2
    simp only [hfdef, hσdef, conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, uvec_reflect hconj, hm]
    ring
  have h2 : HasSum (f ∘ (hσ.toPerm σ)) (Z.Ez P T)ᴴ := by
    have : (f ∘ (hσ.toPerm σ)) = fun x => (f x)ᴴ := by
      funext x; simp [Function.comp, hfσ]
    rw [this]; exact hfH
  rw [Equiv.hasSum_iff] at h2
  exact h2.unique hf

lemma isHermitian_real_smul {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hM.eq]
  simp [Complex.conj_ofReal]

lemma TailHyp.tilde_Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (P.tilde T (Z.Ez P T)).IsHermitian := by
  have h := isHermitian_real_smul (H.Ez_isHermitian hconj) (P.L T)⁻¹
  unfold Params.tilde; rw [← Complex.ofReal_inv]; exact h

lemma TailHyp.hat_Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (P.hat T (Z.Ez P T)).IsHermitian := by
  have h := isHermitian_real_smul (H.Ez_isHermitian hconj) (P.a T * P.L T ^ 2)⁻¹
  unfold Params.hat
  have e : ((P.a T * P.L T ^ 2)⁻¹ : ℂ) = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]; exact h

end Hermitian

section Export

open Filter

variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}

theorem TailHyp.tailInputs (H : TailHyp Z P T A₀ C₁) (ha : 0 < P.a T)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    Assembly.TailInputs Z P T (theta0 A₀ (Real.exp (P.L T / 4) * C₁) T) := by
  have hEt := H.tilde_Ez_isHermitian hconj
  have hEh := H.hat_Ez_isHermitian hconj
  have hp := prop_tail H ha hEt hEh
  exact
    { theta_nonneg := theta0_nonneg H.A₀_nonneg H.hT
      tilde := ⟨hEt, hp.1⟩
      hat := ⟨traceNorm hEh, traceNorm_nonneg _, abs_rtrace_le_traceNorm _,
        frobSq_le_traceNorm_sq _, hp.2.2⟩ }

theorem NII_le (Z : ZeroConfig) {A₀ T : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) (hT : T₀ ≤ T) :
    (Assembly.NII Z T : ℝ) ≤ 3 * A₀ * Real.sqrt T * Real.log (4 * T) := by
  classical
  have hT' : (300:ℝ) ≤ T := hT
  have hLC := LocalCount.ofWindowCount Z hA₀ hloc
  have hfin1 : (Z.window (T - D0 T) T).Finite := Z.finite_window _ _
  have hfin2 : (Z.window (2 * T) (2 * T + D0 T)).Finite := Z.finite_window _ _
  set s1 : Finset Z.carrier := hfin1.toFinset.subtype (· ∈ Z.carrier) with hs1
  set s2 : Finset Z.carrier := hfin2.toFinset.subtype (· ∈ Z.carrier) with hs2
  have hN1 : (Z.N (T - D0 T) T : ℝ) = ∑ ρ ∈ s1, (Z.mult (ρ : ℂ) : ℝ) := by
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin1, hs1,
      Finset.sum_subtype_of_mem (f := fun ρ : ℂ => (Z.mult ρ : ℝ))]
    · push_cast; rfl
    · intro x hx; exact ((Set.Finite.mem_toFinset _).mp hx).1
  have hN2 : (Z.N (2 * T) (2 * T + D0 T) : ℝ) = ∑ ρ ∈ s2, (Z.mult (ρ : ℂ) : ℝ) := by
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin2, hs2,
      Finset.sum_subtype_of_mem (f := fun ρ : ℂ => (Z.mult ρ : ℝ))]
    · push_cast; rfl
    · intro x hx; exact ((Set.Finite.mem_toFinset _).mp hx).1
  have hmem1 : ∀ ρ ∈ s1, T - Real.sqrt T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T := by
    intro ρ hρ
    rw [hs1, Finset.mem_subtype, Set.Finite.mem_toFinset] at hρ
    exact hρ.2
  have hmem2 : ∀ ρ ∈ s2, 2 * T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 2 * T + Real.sqrt T := by
    intro ρ hρ
    rw [hs2, Finset.mem_subtype, Set.Finite.mem_toFinset] at hρ
    exact hρ.2
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have := (hmem1 ρ h1).2; have := (hmem2 ρ h2).1; linarith
  have hunion : ∀ ρ ∈ s1 ∪ s2, (T - Real.sqrt T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T)
      ∨ (2 * T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 2 * T + Real.sqrt T) := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · exact Or.inl (hmem1 ρ h)
    · exact Or.inr (hmem2 ρ h)
  have h := boundary_count_le hLC hT (s1 ∪ s2) hunion
  rw [Finset.sum_union hdisj] at h
  unfold Assembly.NII
  push_cast
  rw [hN1, hN2]
  exact h

theorem eventually_theta0_le (P : Params) (hP : P.ValidQ) {A₀ R : ℝ} (hA₀ : 1 ≤ A₀)
    (C₁ : ℝ → ℝ) (hC₁ : ∀ T, 0 ≤ C₁ T) (hC₁R : ∀ᶠ T in atTop, C₁ T ≤ 2 * R) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      theta0 A₀ (Real.exp (P.L T / 4) * C₁ T) T ≤ C * l T * T ^ (P.lam / 2 - 1) := by
  refine ⟨32 * A₀ * R ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, hC₁R] with T hT hR
  exact theta0_le P hP hT (by linarith) (hC₁ T) hR

theorem eventually_NII_le (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ C : ℝ, ∀ᶠ T in atTop, (Assembly.NII Z T : ℝ) ≤ C * Real.sqrt T * l T := by
  refine ⟨6 * A₀, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have h1 := NII_le Z hA₀ hloc hT
  have h2 := log_four_mul_le_two_mul_l hT
  have : 0 ≤ 3 * A₀ * Real.sqrt T := by
    have := Real.sqrt_nonneg T; nlinarith
  nlinarith

end Export

end Tail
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

private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {y : ℝ}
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

private lemma rho_differentiable (hϱ : TaperProfile ϱ) : Differentiable ℝ ϱ :=
  hϱ.contDiff.differentiable (by norm_num)

private lemma deriv_phi_pos (hϱ : TaperProfile ϱ) (_hw : 0 < w) {u : ℝ} (hu : 0 < u) :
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
    (rho_differentiable hϱ _).hasDerivAt
  have hcomp : HasDerivAt (fun v : ℝ => ϱ ((L / 2 - v) / w))
      (deriv ϱ ((L / 2 - u) / w) * (-1 / w)) u := hϱd.comp u hg
  rw [hcomp.deriv]
  ring

private lemma integral_abs_deriv_eq_two {F : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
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
  refine integral_abs_deriv_eq_two (by linarith) ((phi_contDiff hϱ hw hwL).of_le (by norm_num))
    phi_even (fun u hu => ?_) (fun u hu => phi_eq_zero hϱ hw hu) (phi_eq_one hϱ hw (by
      rw [abs_zero]; linarith))
  rw [deriv_phi_pos hϱ hw hu]
  have h1 : 0 ≤ deriv ϱ ((L / 2 - u) / w) :=
    deriv_nonneg_of_monotone hϱ.monotone (rho_differentiable hϱ _)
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
  refine integral_abs_deriv_eq_two (L := L) (by linarith) (hφ1.pow 2)
    (fun u => by rw [phi_even]) (fun u hu => ?_) (fun u hu => by
      rw [phi_eq_zero hϱ hw hu]; ring) (by
      rw [phi_eq_one hϱ hw (by rw [abs_zero]; linarith)]; ring)
  rw [hderiv_sq u]
  have h1 : 0 ≤ phi ϱ L w u := phi_nonneg hϱ u
  have h2 : deriv (phi ϱ L w) u ≤ 0 := by
    rw [deriv_phi_pos hϱ hw hu]
    have := deriv_nonneg_of_monotone hϱ.monotone
      (rho_differentiable hϱ ((L / 2 - u) / w))
    have h3 : 0 ≤ deriv ϱ ((L / 2 - u) / w) / w := div_nonneg this hw.le
    linarith
  nlinarith

private lemma derivRho_zero_left (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact hϱ.eq_zero v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp

private lemma derivRho_zero_right (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact hϱ.eq_one v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp

private lemma derivRho2_zero_left (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact derivRho_zero_left hϱ hv
  rw [hev.deriv_eq]
  simp

private lemma derivRho2_zero_right (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact derivRho_zero_right hϱ hv
  rw [hev.deriv_eq]
  simp

private lemma derivRho_continuous (hϱ : TaperProfile ϱ) : Continuous (deriv ϱ) :=
  hϱ.contDiff.continuous_deriv (by norm_num)

private lemma bddAbove_abs_derivRho (hϱ : TaperProfile ϱ) :
    BddAbove (Set.range fun x => |deriv ϱ x|) := by
  have hcs : HasCompactSupport (deriv ϱ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact hx (derivRho_zero_left hϱ h)
    · exact hx (derivRho_zero_right hϱ h)
  exact (derivRho_continuous hϱ).abs.bddAbove_range_of_hasCompactSupport
    (hcs.comp_left (g := fun t => |t|) abs_zero)

private lemma abs_derivRho_le (hϱ : TaperProfile ϱ) (y : ℝ) : |deriv ϱ y| ≤ supDeriv ϱ :=
  le_ciSup (bddAbove_abs_derivRho hϱ) y

private lemma supDeriv_nonneg (hϱ : TaperProfile ϱ) : 0 ≤ supDeriv ϱ :=
  le_trans (abs_nonneg _) (abs_derivRho_le hϱ 0)

private lemma l1Deriv2_nonneg (ϱ : ℝ → ℝ) : 0 ≤ l1Deriv2 ϱ :=
  MeasureTheory.integral_nonneg fun _ => abs_nonneg _

private lemma deriv_phi_odd (_hϱ : TaperProfile ϱ) (v : ℝ) :
    deriv (phi ϱ L w) (-v) = -(deriv (phi ϱ L w) v) := by
  have h1 : deriv (fun x : ℝ => phi ϱ L w (-x)) v = -deriv (phi ϱ L w) (-v) :=
    deriv_comp_neg _ _
  have h2 : (fun x : ℝ => phi ϱ L w (-x)) = phi ϱ L w := funext fun x => phi_even x
  rw [h2] at h1
  linarith

theorem abs_deriv_phi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) (u : ℝ) :
    |deriv (phi ϱ L w) u| ≤ supDeriv ϱ / w := by
  have key : ∀ v : ℝ, 0 < v → |deriv (phi ϱ L w) v| ≤ supDeriv ϱ / w := by
    intro v hv
    rw [deriv_phi_pos hϱ hw hv, abs_neg, abs_div, abs_of_pos hw]
    gcongr
    exact abs_derivRho_le hϱ _
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have heq : deriv (phi ϱ L w) u = -(deriv (phi ϱ L w) (-u)) := by
      have := deriv_phi_odd hϱ (L := L) (w := w) (-u)
      rwa [neg_neg] at this
    rw [heq, abs_neg]
    exact key (-u) (by linarith)
  · subst hu
    have h0 : deriv (phi ϱ L w) 0 = 0 := by
      have := deriv_phi_odd hϱ (L := L) (w := w) 0
      rw [neg_zero] at this
      linarith
    rw [h0, abs_zero]
    have := supDeriv_nonneg hϱ
    positivity
  · exact key u hu

private lemma deriv2_phi_pos (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (phi ϱ L w)) u = deriv (deriv ϱ) ((L / 2 - u) / w) / w ^ 2 := by
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun v => -(deriv ϱ ((L / 2 - v) / w) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact deriv_phi_pos hϱ hw hv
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

private lemma integral_abs_eq_two_mul {G : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hcont : Continuous G)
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

private lemma deriv_phi_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (deriv (phi ϱ L w)) :=
  (phi_contDiff hϱ hw hwL).deriv' (n := 2)

private lemma deriv2_phi_even (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (v : ℝ) :
    deriv (deriv (phi ϱ L w)) (-v) = deriv (deriv (phi ϱ L w)) v := by
  have h1 : deriv (fun x : ℝ => deriv (phi ϱ L w) (-x)) v
      = -deriv (deriv (phi ϱ L w)) (-v) := deriv_comp_neg _ _
  have h2 : (fun x : ℝ => deriv (phi ϱ L w) (-x)) = fun x => -(deriv (phi ϱ L w) x) :=
    funext (deriv_phi_odd hϱ)
  rw [h2] at h1
  have h3 : deriv (fun x : ℝ => -(deriv (phi ϱ L w) x)) v
      = -(deriv (deriv (phi ϱ L w)) v) :=
    ((((deriv_phi_contDiff hϱ hw hwL).differentiable (by norm_num)) v).hasDerivAt.neg).deriv
  rw [h3] at h1
  linarith

private lemma deriv2_phi_zero_out (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ}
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
    (deriv_phi_contDiff hϱ hw hwL).continuous_deriv (by norm_num)
  rw [integral_abs_eq_two_mul hL hcont2
    (fun u => by rw [deriv2_phi_even hϱ hw hwL]) (fun u hu => deriv2_phi_zero_out hϱ hw hu)]
  have hcongr : ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv (phi ϱ L w)) u|
      = ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
      (by linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [deriv2_phi_pos hϱ hw hu.1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]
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
    · rw [derivRho2_zero_left hϱ h, abs_zero]
    · rw [derivRho2_zero_right hϱ (by linarith), abs_zero]
  rw [hfull]
  field_simp

theorem integral_abs_deriv2_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u| ≤ cRho ϱ / w := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hφ := phi_contDiff hϱ hw0 hwL
  have hφd : Differentiable ℝ (phi ϱ L w) := hφ.differentiable (by norm_num)
  have hφ'c : ContDiff ℝ 2 (deriv (phi ϱ L w)) := deriv_phi_contDiff hϱ hw0 hwL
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
      (fun u => 2 * (supDeriv ϱ / w) * |deriv (phi ϱ L w) u|
        + 2 * |deriv (deriv (phi ϱ L w)) u|) :=
    (hint_absphi'.const_mul _).add (hint_absphi''.const_mul 2)
  calc ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u|
      ≤ ∫ u, (2 * (supDeriv ϱ / w) * |deriv (phi ϱ L w) u|
          + 2 * |deriv (deriv (phi ϱ L w)) u|) := by
        refine MeasureTheory.integral_mono hint_lhs hmaj fun u => ?_
        rw [hid u]
        have hsup := abs_deriv_phi_le hϱ hw0 hwL u
        have h1 : |2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u|
            ≤ 2 * (supDeriv ϱ / w) * |deriv (phi ϱ L w) u| := by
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
    _ = 2 * (supDeriv ϱ / w) * (∫ u, |deriv (phi ϱ L w) u|)
        + 2 * ∫ u, |deriv (deriv (phi ϱ L w)) u| := by
        rw [MeasureTheory.integral_add (hint_absphi'.const_mul _) (hint_absphi''.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = 2 * (supDeriv ϱ / w) * 2 + 2 * (2 * l1Deriv2 ϱ / w) := by
        rw [integral_abs_deriv_phi hϱ hw0 hwL, integral_abs_deriv2_phi hϱ hw0 hwL]
    _ = cRho ϱ / w := by
        rw [cRho_eq]
        field_simp
        ring

theorem four_le_cRho (hϱ : TaperProfile ϱ) : 4 ≤ cRho ϱ := by
  have hl1 := l1Deriv2_nonneg ϱ
  have hftc : ∫ y in (0 : ℝ)..1, deriv ϱ y = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => rho_differentiable hϱ x)
      ((derivRho_continuous hϱ).intervalIntegrable _ _)]
    rw [hϱ.eq_one 1 le_rfl, hϱ.eq_zero 0 le_rfl]
    ring
  have hone : (1 : ℝ) ≤ supDeriv ϱ := by
    have hle : ∫ y in (0 : ℝ)..1, deriv ϱ y ≤ ∫ y in (0 : ℝ)..1, supDeriv ϱ := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((derivRho_continuous hϱ).intervalIntegrable _ _) intervalIntegrable_const
        fun x _ => ?_
      exact le_trans (le_abs_self _) (abs_derivRho_le hϱ x)
    rw [hftc] at hle
    simpa using hle
  rw [cRho_eq]
  linarith

theorem two_mul_l1Deriv2_le_cRho (hϱ : TaperProfile ϱ) : 2 * l1Deriv2 ϱ ≤ cRho ϱ := by
  have hl1 := l1Deriv2_nonneg ϱ
  have hsup := supDeriv_nonneg hϱ
  rw [cRho_eq]
  linarith

end Norms

section AB
variable {ϱ : ℝ → ℝ} {L w : ℝ}

private lemma L_pos (hw : 0 < w) (hwL : 2 * w ≤ L) : (0 : ℝ) < L := by linarith

private lemma integrable_phi_pow (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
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
      ((integrable_phi_pow hϱ hw hwL (by norm_num)).integrableOn)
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
noncomputable section

open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators

namespace Zeta23.ZeroSide

section Generic

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma posIndex_le_rank {A : Matrix n n 𝕜} (hA : A.IsHermitian) : posIndex hA ≤ A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  unfold posIndex
  exact card_le_card (fun i => by
    simp only [mem_filter, mem_univ, true_and]
    exact fun h => h.ne')

end Generic


section Inst

open Zeta23 Classical

variable (Z : ZeroConfig) (T : ℝ)

lemma ZIprime_finite : (Z.ZIprime T).Finite := Z.finite_window _ _

def ZI : Finset ℂ := (ZIprime_finite Z T).toFinset

lemma mem_ZI {ρ : ℂ} : ρ ∈ ZI Z T ↔ ρ ∈ Z.ZIprime T := Set.Finite.mem_toFinset _

lemma coe_ZI : ((ZI Z T : Finset ℂ) : Set ℂ) = Z.ZIprime T := Set.Finite.coe_toFinset _

lemma mem_ZIprime_iff {ρ : ℂ} :
    ρ ∈ Z.ZIprime T ↔ ρ ∈ Z.carrier ∧ T - D0 T < ρ.im ∧ ρ.im ≤ 2 * T + D0 T := by
  simp [ZeroConfig.ZIprime, ZeroConfig.window]

omit Z T in
lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by simp [reflect]
omit Z T in
lemma reflect_re (ρ : ℂ) : (reflect ρ).re = 1 - ρ.re := by simp [reflect]
omit Z T in
lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]

omit Z T in

lemma gammaOf_reflect (ρ : ℂ) : gammaOf (reflect ρ) = starRingEnd ℂ (gammaOf ρ) := by
  simp only [gammaOf, reflect, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_I]
  field_simp
  ring

omit Z T in

lemma gammaOf_of_re_eq_half {ρ : ℂ} (h : ρ.re = 1 / 2) : gammaOf ρ = (ρ.im : ℂ) := by
  rw [gammaOf, Complex.div_I]
  apply Complex.ext
  · simp
  · simp [h]

lemma reflect_mem_ZI {ρ : ℂ} (h : ρ ∈ ZI Z T) : reflect ρ ∈ ZI Z T := by
  rw [mem_ZI, mem_ZIprime_iff] at h ⊢
  exact ⟨Z.reflect_mem ρ h.1, by rw [reflect_im]; exact h.2⟩

lemma mem_carrier_of_mem_ZI {ρ : ℂ} (h : ρ ∈ ZI Z T) : ρ ∈ Z.carrier :=
  ((mem_ZIprime_iff Z T).mp ((mem_ZI Z T).mp h)).1


variable (P : Params)

variable {Z T P}

variable (Z T P)

omit Z in
lemma hat_eq {n : Type*} (M : Matrix n n ℂ) :
    P.hat T M = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • M := by
  unfold Params.hat; push_cast; rfl

end Inst


end Zeta23.ZeroSide

end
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
noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide


structure LocalFun where

  phiHat : ℝ → ℝ

  Phi : ℝ → ℝ

  Aphi : ℝ → ℝ

  g : ℝ → ℝ

  a : ℝ

  b : ℝ

variable (p : Setting) (F : LocalFun)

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

def localFun : PrimeSide.LocalFun := ⟨P.phiHatR T, P.PhiR T, P.Aphi T, P.g T, P.a T, P.b T⟩

@[simp] lemma localFun_a : (P.localFun T).a = P.a T := rfl

end Params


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

lemma L_pos : 0 < L := by linarith [hW.one_le_w, hW.w8]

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

lemma abs_vHatR_mul_sq_le (r : ℝ) : |vHatR v r| * r ^ 2 ≤ c / w := by
  have h := hW.norm_vHat_mul_sq_le (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |vHatR v r| * r ^ 2 ≤ ‖vHat v r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (hW.abs_vHatR_le_norm r) (sq_nonneg r)
    _ ≤ ∫ u, |deriv (deriv v) u| := h
    _ ≤ c / w := hW.l1_deriv2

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

lemma VPhiR_even (r : ℝ) : VPhiR v (-r) = VPhiR v r := by
  simp only [VPhiR, VPhi, Complex.ofReal_neg]
  rw [Taper.paperFT_neg_of_even (v := fun u => v u ^ 2) hW.sq_even]

lemma VPhiR_zero : VPhiR v 0 = av v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [VPhiR, VPhi, Complex.ofReal_zero, Taper.paperFT_ofReal_zero, Complex.ofReal_re, av,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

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

end AB

end AdmWindow

end Zeta23

end
end

section
noncomputable section

open Real

namespace Zeta23

namespace Params

variable (P : Params) (T : ℝ)

variable {P}

theorem localFun_eq_admWindow (Q : Params) (T : ℝ) :
    Q.localFun T = AdmWindow.localFun (Q.phi T) (Q.L T) := rfl

end Params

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

theorem phiM_even (hf : ModFactor f L A B) (u : ℝ) : phiM f ϱ L w (-u) = phiM f ϱ L w u := by
  simp only [phiM, hf.even, Taper.phi_even]

theorem phiM_nonneg (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (u : ℝ) : 0 ≤ phiM f ϱ L w u :=
  mul_nonneg (hf.nonneg u) (Taper.phi_nonneg hϱ u)

theorem phiM_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phiM f ϱ L w u = 0 := by
  simp only [phiM, Taper.phi_eq_zero hϱ hw hu, mul_zero]

theorem phiM_le_one (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ) :
    phiM f ϱ L w u ≤ 1 := by
  rcases le_or_gt (L / 2) |u| with hu | hu
  · rw [phiM_eq_zero hϱ hw hu]; exact zero_le_one
  · calc phiM f ϱ L w u ≤ 1 * 1 :=
          mul_le_mul (hf.le_one u hu.le) (Taper.phi_le_one hϱ u) (Taper.phi_nonneg hϱ u) zero_le_one
      _ = 1 := mul_one 1

theorem phiM_contDiff (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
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
    exact phiM_eq_zero hϱ hw hv.le

theorem phi_antitoneOn (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    AntitoneOn (Taper.phi ϱ L w) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold Taper.phi
  apply hϱ.monotone
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  gcongr

theorem phiM_antitoneOn (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    AntitoneOn (phiM f ϱ L w) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  rcases le_or_gt (L / 2) y with hyL | hyL
  · rw [phiM_eq_zero hϱ hw (by rwa [abs_of_nonneg hy])]
    exact phiM_nonneg hf hϱ x
  · unfold phiM
    refine mul_le_mul (hf.antitone ⟨hx, by linarith⟩ ⟨hy, hyL.le⟩ hxy)
      (phi_antitoneOn hϱ hw hx hy hxy) (Taper.phi_nonneg hϱ y) (hf.nonneg x)

theorem integral_abs_deriv_le_two {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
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

theorem integral_abs_deriv_phiM_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ∫ u, |deriv (phiM f ϱ L w) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  exact integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    ((phiM_contDiff hf hϱ hw hwL).of_le (by norm_num)) (phiM_even hf)
    (phiM_antitoneOn hf hϱ hw) (phiM_le_one hf hϱ hw) (fun x hx => phiM_eq_zero hϱ hw hx)

theorem integral_abs_deriv_phiM_sq_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ∫ u, |deriv (fun u => phiM f ϱ L w u ^ 2) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  refine integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    (((phiM_contDiff hf hϱ hw hwL).pow 2).of_le (by norm_num)) ?_ ?_ ?_ ?_
  · intro x; rw [phiM_even hf]
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ (phiM_nonneg hf hϱ y) (phiM_antitoneOn hf hϱ hw hx hy hxy) 2
  · intro x
    calc phiM f ϱ L w x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (phiM_nonneg hf hϱ x) (phiM_le_one hf hϱ hw x) 2
      _ = 1 := one_pow 2
  · intro x hx
    rw [phiM_eq_zero hϱ hw hx, zero_pow two_ne_zero]

theorem deriv2_mul_eq {F G : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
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

theorem deriv_mul_eq {F G : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hG : ContDiffOn ℝ 2 G U) {u : ℝ} (hu : u ∈ U) :
    deriv (fun v => F v * G v) u = deriv F u * G u + F u * deriv G u :=
  deriv_mul ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu))
    ((hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu))

theorem deriv2_eq_zero_of_eqOn {H : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hz : ∀ v ∈ V, H v = 0)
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

theorem integrable_abs_of_cs {h : ℝ → ℝ} (hc : Continuous h) (hcs : HasCompactSupport h) :
    Integrable (fun u => |h u|) :=
  (hc.abs).integrable_of_hasCompactSupport (hcs.comp_left (g := fun t => |t|) abs_zero)

theorem integral_abs_deriv2_mul_le {F G : ℝ → ℝ} {L δ A' B' : ℝ} (hδ : 0 < δ)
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
      rw [deriv2_mul_eq hU hF hG.contDiffOn huU]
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
      rw [(deriv2_eq_zero_of_eqOn hV hz hu).2, abs_zero]
      positivity

  have hH2c : Continuous (deriv (deriv H)) := (hH.deriv' (n := 1)).continuous_deriv le_rfl
  have hG1c : Continuous (deriv G) := (hG.deriv' (n := 1)).continuous
  have hG2c : Continuous (deriv (deriv G)) := (hG.deriv' (n := 1)).continuous_deriv le_rfl
  have iH : Integrable (fun u => |deriv (deriv H) u|) := integrable_abs_of_cs hH2c hHcs.deriv.deriv
  have iG : Integrable (fun u => |G u|) := integrable_abs_of_cs hG.continuous hGcs
  have iG1 : Integrable (fun u => |deriv G u|) := integrable_abs_of_cs hG1c hGcs.deriv
  have iG2 : Integrable (fun u => |deriv (deriv G) u|) := integrable_abs_of_cs hG2c hGcs.deriv.deriv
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

theorem integral_abs_phi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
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

theorem integral_abs_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |Taper.phi ϱ L w u ^ 2| ≤ L := by
  have hL : 0 < L := by linarith
  have ha := Taper.aConst_le_one hϱ hw hwL
  unfold Taper.aConst at ha
  have habs : (fun u => |Taper.phi ϱ L w u ^ 2|) = fun u => Taper.phi ϱ L w u ^ 2 :=
    funext fun u => abs_of_nonneg (sq_nonneg _)
  rw [habs]
  rwa [inv_mul_le_iff₀ hL, mul_one] at ha

theorem l1Deriv2_nonneg' (ϱ : ℝ → ℝ) : 0 ≤ Taper.l1Deriv2 ϱ := integral_nonneg fun _ => abs_nonneg _

theorem phiM_hasCompactSupport (hϱ : TaperProfile ϱ) (hw : 0 < w) : HasCompactSupport (phiM f ϱ L w) :=
  (Taper.phi_hasCompactSupport hϱ (L := L) hw).mul_left

theorem ModFactor.abs_le_one (hf : ModFactor f L A B) (u : ℝ) (hu : |u| ≤ L / 2) : |f u| ≤ 1 := by
  rw [abs_of_nonneg (hf.nonneg u)]; exact hf.le_one u hu

theorem integral_abs_deriv2_phiM_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) : ∫ u, |deriv (deriv (phiM f ϱ L w)) u| ≤ cMod ϱ A B / w := by
  have hw0 : 0 < w := by linarith
  have h2wL : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨δ, hδ, hsm⟩ := hf.smooth
  have hmain := integral_abs_deriv2_mul_le (F := f) (G := Taper.phi ϱ L w) (L := L) hδ
    (div_nonneg hf.A_nonneg hL.le) (div_nonneg hf.B_nonneg (sq_nonneg L)) hsm hf.abs_le_one hf.deriv_le
    hf.deriv2_le ((Taper.phi_contDiff hϱ hw0 h2wL).of_le (by norm_num)) (Taper.phi_hasCompactSupport hϱ hw0)
    (fun u hu => Taper.phi_eq_zero hϱ hw0 hu.le) (phiM_contDiff hf hϱ hw0 h2wL)
    (phiM_hasCompactSupport hϱ hw0)
  have hI0 := integral_abs_phi_le hϱ hw0 h2wL
  have hI1 : ∫ u, |deriv (Taper.phi ϱ L w) u| = 2 := Taper.integral_abs_deriv_phi hϱ hw0 h2wL
  have hI2 : ∫ u, |deriv (deriv (Taper.phi ϱ L w)) u| = 2 * Taper.l1Deriv2 ϱ / w :=
    Taper.integral_abs_deriv2_phi hϱ hw0 h2wL
  rw [hI1, hI2] at hmain
  have hc := Taper.two_mul_l1Deriv2_le_cRho hϱ
  have hl1 := l1Deriv2_nonneg' ϱ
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

theorem phiM_sq_eq : (fun u => phiM f ϱ L w u ^ 2) = fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2) := by
  funext u; simp only [phiM]; ring

theorem integral_abs_deriv2_phiM_sq_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w)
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
    rw [deriv_mul_eq hU hsm hsm (hcore u hu)]
    have h0 := hf.abs_le_one u hu; have h1 := hf.deriv_le u hu
    calc |deriv f u * f u + f u * deriv f u| = 2 * (|f u| * |deriv f u|) := by
          rw [show deriv f u * f u + f u * deriv f u = 2 * (f u * deriv f u) by ring, abs_mul, abs_mul,
            abs_two]
      _ ≤ 2 * (1 * (A / L)) := by gcongr
      _ = 2 * A / L := by ring
  have hF2 : ∀ u, |u| ≤ L / 2 → |deriv (deriv (fun u => f u * f u)) u| ≤ (2 * B + 2 * A ^ 2) / L ^ 2 :=
    fun u hu => by
    rw [deriv2_mul_eq hU hsm hsm (hcore u hu)]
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
    rw [← phiM_sq_eq]; exact (phiM_contDiff hf hϱ hw0 h2wL).pow 2
  have hHcs : HasCompactSupport (fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2)) := by
    rw [← phiM_sq_eq]; exact (phiM_hasCompactSupport hϱ hw0).comp_left (g := fun t => t ^ 2) (by norm_num)
  have hmain := integral_abs_deriv2_mul_le (F := fun u => f u * f u) (G := fun u => Taper.phi ϱ L w u ^ 2)
    (L := L) hδ (by positivity : (0:ℝ) ≤ 2 * A / L) (by positivity : (0:ℝ) ≤ (2 * B + 2 * A ^ 2) / L ^ 2)
    hsm2 hF0 hF1 hF2 hG hGcs hGzero hH hHcs
  rw [phiM_sq_eq]
  have hI0 := integral_abs_phi_sq_le hϱ hw0 h2wL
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

theorem four_le_cMod (hϱ : TaperProfile ϱ) (hA : 0 ≤ A) (hB : 0 ≤ B) : 4 ≤ cMod ϱ A B := by
  have := Taper.four_le_cRho hϱ
  simp only [cMod]; nlinarith [sq_nonneg A]

theorem admWindow_phiM (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    AdmWindow (phiM f ϱ L w) L w (cMod ϱ A B) where
  one_le_w := hw
  w8 := hwL
  four_le_c := four_le_cMod hϱ hf.A_nonneg hf.B_nonneg
  even := phiM_even hf
  nonneg := phiM_nonneg hf hϱ
  le_one := phiM_le_one hf hϱ (by linarith)
  contDiff := phiM_contDiff hf hϱ (by linarith) (by linarith)
  support := fun _ hu => phiM_eq_zero hϱ (by linarith) hu
  l1_deriv := integral_abs_deriv_phiM_le hf hϱ (by linarith) (by linarith)
  l1_deriv_sq := integral_abs_deriv_phiM_sq_le hf hϱ (by linarith) (by linarith)
  l1_deriv2 := integral_abs_deriv2_phiM_le hf hϱ hw hwL
  l1_deriv2_sq := integral_abs_deriv2_phiM_sq_le hf hϱ hw hwL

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

@[simp] theorem atV_hgrid : (P.atV v T).hgrid = P.hgrid := rfl
@[simp] theorem atV_d : (P.atV v T).d = P.d := rfl
@[simp] theorem atV_tau : (P.atV v T).tau = P.tau := rfl

theorem phiV_eq (u : ℝ) :
    P.phiV v T u = Real.sqrt (max 0 (v (u / P.L T))) * Taper.phi P.ϱ (P.L T) P.w u := rfl

theorem phiV_even (hv : ∀ s, v (-s) = v s) (u : ℝ) : P.phiV v T (-u) = P.phiV v T u := by
  simp only [phiV_eq, neg_div, hv, Taper.phi_even]

variable {P v}

theorem atV_phi (hw : P.w ≠ 0) (hv : ∀ s, v (-s) = v s) : (P.atV v T).phi T = P.phiV v T := by
  funext u
  show P.phiV v T (P.L T / 2 - P.w * ((P.lam * l T / 2 - |u|) / P.w)) = P.phiV v T u
  have e : P.L T / 2 - P.w * ((P.lam * l T / 2 - |u|) / P.w) = |u| := by
    simp only [Params.L]; field_simp; ring
  rw [e]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu]
    exact phiV_even P v T hv u

theorem atV_phi_valid (hP : P.Valid) (hv : ∀ s, v (-s) = v s) : (P.atV v T).phi T = P.phiV v T :=
  atV_phi T (by linarith [hP.one_le_w]) hv

theorem atV_localFun (hP : P.Valid) (hv : ∀ s, v (-s) = v s) :
    (P.atV v T).localFun T = AdmWindow.localFun (P.phiV v T) (P.L T) := by
  rw [localFun_eq_admWindow, atV_phi_valid T hP hv]; rfl

theorem atV_a (hP : P.Valid) (hv : ∀ s, v (-s) = v s) :
    (P.atV v T).a T = AdmWindow.av (P.phiV v T) (P.L T) := by
  rw [show (P.atV v T).a T = ((P.atV v T).localFun T).a from rfl, atV_localFun T hP hv]; rfl

theorem atV_phiHat (hP : P.Valid) (hv : ∀ s, v (-s) = v s) :
    (P.atV v T).phiHat T = AdmWindow.vHat (P.phiV v T) := by
  show AdmWindow.vHat ((P.atV v T).phi T) = _
  rw [atV_phi_valid T hP hv]

theorem tendsto_L_of_valid (hP : P.Valid) : Filter.Tendsto P.L Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const (by positivity))
  exact (h.const_mul_atTop hP.lam_pos).congr fun T => by simp [Params.L, l]

theorem eventually_w8 (hP : P.Valid) : ∀ᶠ T in Filter.atTop, 8 * P.w ≤ P.L T :=
  (tendsto_L_of_valid hP).eventually_ge_atTop _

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
noncomputable section

open Filter Complex Real Set MeasureTheory

namespace Zeta23
namespace XiPrime

variable {P : Params}

theorem atV_tau_eq (P : Params) (v : ℝ → ℝ) (T : ℝ) (k : ℤ) :
    (P.atV v T).tau T k = T + k * (2 * π / P.L T) := rfl

section generic

variable {v : ℝ → ℝ} {cW : ℝ} (hP : P.Valid) (hv : ∀ s, v (-s) = v s)
  (hW : ∀ T : ℝ, 8 * P.w ≤ P.L T → AdmWindow (P.phiV v T) (P.L T) P.w cW)
  (ha : ∀ᶠ T in atTop, 1 / 2 ≤ (P.atV v T).a T)
include hP hv hW

omit hP hv hW in

lemma C1Vv_nonneg (P : Params) (v : ℝ → ℝ) (T : ℝ) : 0 ≤ ∫ u, |deriv (deriv (P.phiV v T)) u| :=
  integral_nonneg fun _ => abs_nonneg _

omit hv in
lemma C1Vv_le {T : ℝ} (h8 : 8 * P.w ≤ P.L T) : ∫ u, |deriv (deriv (P.phiV v T)) u| ≤ cW :=
  (hW T h8).l1_deriv2.trans (div_le_self (hW T h8).c_nonneg hP.one_le_w)

theorem hdecayV_of {T : ℝ} (h8 : 8 * P.w ≤ P.L T) (r y : ℝ) (hy : |y| ≤ 1 / 2) (hz : (r : ℂ) - I * y ≠ 0) :
    ‖(P.atV v T).phiHat T (r - I * y)‖
      ≤ Real.exp ((P.atV v T).L T / 4) * (∫ u, |deriv (deriv (P.phiV v T)) u|) / ‖(r : ℂ) - I * y‖ ^ 2 := by
  have hL : 0 ≤ P.L T := (hW T h8).L_pos.le
  rw [Params.atV_phiHat T hP hv, Params.atV_L, le_div_iff₀ (by positivity)]
  refine le_trans ((hW T h8).norm_vHat_mul_sq_le _) ?_
  gcongr
  have him : ((r : ℂ) - I * y).im = -y := by simp
  rw [him, abs_neg]
  nlinarith

include ha in
theorem eventually_tailPackageV_of (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ θ₀ : ℝ → ℝ, (∀ᶠ T in atTop, Assembly.TailInputs Z (P.atV v T) T (θ₀ T)) ∧
      ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1) := by
  refine ⟨fun T => Tail.theta0 A₀ (Real.exp (P.L T / 4) * ∫ u, |deriv (deriv (P.phiV v T)) u|) T, ?_, ?_⟩
  · have hL2 : ∀ᶠ T in atTop, 2 ≤ P.L T := (Params.tendsto_L_of_valid hP).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop Tail.T₀, hL2, Params.eventually_w8 hP, ha] with T hT hL h8 haT
    have HT : Tail.TailHyp Z (P.atV v T) T A₀ (∫ u, |deriv (deriv (P.phiV v T)) u|) :=
      { hT := hT, hL := hL, hA₀ := hA₀, hloc := hloc, hC₁ := C1Vv_nonneg P v T,
        hdecay := fun r y hy hz => hdecayV_of hP hv hW h8 r y hy hz }
    have ha' : 0 < (P.atV v T).a T := by linarith
    exact HT.tailInputs ha' (fun z => GzGp.phiHat_conj _ T z)
  · exact Tail.eventually_theta0_le P hP.validQ hA₀ (fun T => ∫ u, |deriv (deriv (P.phiV v T)) u|)
      (C1Vv_nonneg P v) (R := cW / 2) ((Params.eventually_w8 hP).mono fun T h8 => by linarith [C1Vv_le hP hW h8])

end generic

end XiPrime
end Zeta23

end
end

section
noncomputable section

open scoped BigOperators
open Finset

namespace ZetaS

def psiPoly8A (s : ℝ) : ℝ :=
  50000 / 50037 * (1 + 127 / 2500 * (2 * s) ^ 2 - 8997 / 10000 * ((2 * s) ^ 2) ^ 2
    + 6187 / 10000 * ((2 * s) ^ 2) ^ 3 + 3 / 1250 * ((2 * s) ^ 2) ^ 4)

def kPsi (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s * Real.cos (2 * Real.pi * x * s))
    / ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s

end ZetaS

end
end

section
noncomputable section

open scoped BigOperators
open Matrix Filter Topology Asymptotics Finset

namespace ZetaS

def kerMat (k : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => k (x i - x j)

def IsPosDefKernel (k : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), (kerMat k x).PosSemidef


structure ZeroFrame where
  d : ℕ

  n : ℕ
  m : Fin n → ℕ
  one_le_m : ∀ i, 1 ≤ m i
  x : Fin n → ℝ
  x_mono : StrictMono x
  U : Matrix (Fin d) (Fin n) ℝ
  k : ℝ → ℝ
  k_zero : k 0 = 1
  k_even : ∀ t, k (-t) = k t
  k_posDef : IsPosDefKernel k
  Etr : Matrix (Fin n) (Fin n) ℝ
  Etr_psd : Etr.PosSemidef
  gram_eq : Uᵀ * U = kerMat k x - Etr
  Qoff : Matrix (Fin d) (Fin d) ℝ
  Qoff_herm : Qoff.IsHermitian

  p : ℕ
  p1 : ℕ
  p1_le : p1 ≤ p
  nplus_off : RHLinalg.posIndex Qoff_herm ≤ p
  nminus_off : RHLinalg.negIndex Qoff_herm ≤ p

  Noff : ℕ
  Noff_ge : 2 * p1 + 4 * (p - p1) ≤ Noff
  Λ : ℝ
  Λ_nonneg : 0 ≤ Λ
  x_span : ∀ i j, x j - x i ≤ Λ

namespace ZeroFrame

variable (F : ZeroFrame)

def Gt : Matrix (Fin F.d) (Fin F.d) ℝ :=
  F.U * Matrix.diagonal (fun i => (F.m i : ℝ)) * F.Uᵀ + F.Qoff

def Nw : ℕ := (∑ i, F.m i) + F.Noff

def sEq (j : ℕ) : ℕ := #(univ.filter fun i => F.m i = j)

def delta (i : Fin F.n) : ℝ := F.Etr i i

def NsW : ℕ := F.sEq 1 + 2 * F.p1
def NdW : ℕ := F.n + 2 * F.p
def NscW : ℕ := (∑ i, F.m i) + 2 * F.p1

def slackOn (O : Finset (Fin F.n)) (X : ℝ) : ℝ :=
  X - 2 * RHLinalg.rtrace (F.U * Matrix.diagonal (fun i => if i ∈ O then (F.m i : ℝ) else 0) * F.Uᵀ)
    + RHLinalg.frobSq (F.U * Matrix.diagonal (fun i => if i ∈ O then (F.m i : ℝ) else 0) * F.Uᵀ)

end ZeroFrame

structure FrameFamily (N : ℝ → ℝ) (R : ℝ) (kψ : ℝ → ℝ) where
  F : ℝ → ZeroFrame
  N_nonneg : ∀ᶠ T in atTop, 0 ≤ N T
  N_tendsto : Tendsto N atTop atTop
  trace : (fun T => RHLinalg.rtrace (F T).Gt - N T) =o[atTop] N
  frob : (fun T => RHLinalg.frobSq (F T).Gt - R * N T) =o[atTop] N
  window : (fun T => ((F T).Nw : ℝ) - N T) =o[atTop] N
  span : ∃ r : ℝ → ℝ, r =o[atTop] N ∧ ∀ᶠ T in atTop, (F T).Λ ≤ N T + r T
  defect : (fun T => ∑ i, ((F T).m i : ℝ) * (F T).delta i) =o[atTop] N
  kernel : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T in atTop, ∀ t, |(F T).k t - kψ t| ≤ e T
  dominate : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ T in atTop, IsPosDefKernel (fun t => (1 + e T) * kψ t - (F T).k t)

def Psi (t : ℝ) : ℝ := if t ≤ 2 then (t - 1) ^ 2 else 2 * t - 3

def trFun {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  ∑ i, f (hA.eigenvalues i)

def PhiM (m : ℕ) (E : ℝ) : ℝ :=
  if E ≤ (m : ℝ) / ((m : ℝ) - 1) then E else E - (Real.sqrt (((m : ℝ) - 1) * E / m) - 1) ^ 2

def Rpsi (ψ : ℝ → ℝ) : ℝ :=
  ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2)
    + ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v)
    / (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2

end ZetaS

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

theorem Rlam_one (ψ : ℝ → ℝ) : Rlam 1 ψ = Rpsi ψ := by
  simp [Rlam, Rpsi, Jpsi]

structure FrameFamilyL (lam : ℝ) (N : ℝ → ℝ) (R : ℝ) (kψ : ℝ → ℝ) extends FrameFamily N R kψ where
  lam_pos : 0 < lam
  lam_le_one : lam ≤ 1
  span_lam : ∃ r : ℝ → ℝ, r =o[atTop] N ∧ ∀ᶠ T in atTop, (F T).Λ ≤ lam * N T + r T

def offGrid (d : ℕ) : Type := {k : ℤ // k < 0 ∨ (d : ℤ) ≤ k}

def uR (v : ℝ → ℝ) (L T γ : ℝ) (k : ℤ) : ℝ :=
  Zeta23.AdmWindow.vHatR v (γ - (T + k * (2 * Real.pi / L))) / Real.sqrt (L * ∫ u, v u ^ 2)

def uC (v : ℝ → ℝ) (L T : ℝ) (γ : ℂ) (k : ℤ) : ℂ :=
  Zeta23.AdmWindow.vHat v (γ - (T + k * (2 * Real.pi / L))) / (Real.sqrt (L * ∫ u, v u ^ 2) : ℂ)

def kWin (v : ℝ → ℝ) (L t : ℝ) : ℝ :=
  Zeta23.AdmWindow.VPhiR v (2 * Real.pi * t / L) / ∫ u, v u ^ 2

def deltaW (v : ℝ → ℝ) (L T : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  ∑' k : offGrid d, uR v L T γ k.1 ^ 2

def toC {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℂ := A.map (fun r => (r : ℂ))

end ZetaS

end
end

section
open Filter Topology

namespace ZetaS

theorem tendsto_Rlam_one (ψ : ℝ → ℝ) (ha : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ≠ 0) :
    Tendsto (fun lam => Rlam lam ψ) (𝓝[<] 1) (𝓝 (Rpsi ψ)) := by
  have hc : ContinuousAt (fun lam => Rlam lam ψ) 1 := by
    unfold Rlam
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using pow_ne_zero 2 ha
  rw [← Rlam_one ψ]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

open Polynomial in
lemma eigenvalues_map_eq_of_conj {A : Matrix n n 𝕜} (hA : A.IsHermitian) {U : Matrix n n 𝕜}
    (hU : star U * U = 1) (g : n → ℝ) (hAeq : A = U * diagonal (fun i => (g i : 𝕜)) * star U) :
    Multiset.map hA.eigenvalues univ.val = Multiset.map g univ.val := by
  have hchar : A.charpoly = (diagonal (fun i => (g i : 𝕜))).charpoly := by
    rw [hAeq, charpoly_mul_comm, ← mul_assoc, hU, one_mul]
  have h1 := hA.roots_charpoly_eq_eigenvalues
  rw [hchar, charpoly_diagonal, Polynomial.roots_prod _ _
    (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])] at h1
  simp only [roots_X_sub_C, Multiset.bind_singleton] at h1
  have h2 := congrArg (Multiset.map RCLike.re) h1
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at h2
  exact h2.symm

omit [DecidableEq n] in
lemma card_filter_eq_of_map_eq {f g : n → ℝ}
    (h : Multiset.map f univ.val = Multiset.map g univ.val) (q : ℝ → Prop) [DecidablePred q] :
    #{i | q (f i)} = #{i | q (g i)} := by
  have key : ∀ φ : n → ℝ, #{i | q (φ i)} = Multiset.card ((Multiset.map φ univ.val).filter q) := by
    intro φ; rw [Multiset.filter_map, Multiset.card_map]; rfl
  rw [key f, key g, h]

lemma posIndex_congr {A B : Matrix n n 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posIndex hA = posIndex hB := by
  subst h; rfl

lemma negIndex_eq_posIndex_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    negIndex hA = posIndex hA.neg := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜) with hUdef
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hD : diagonal (fun i => ((-hA.eigenvalues i : ℝ) : 𝕜))
      = -diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    rw [diagonal_neg]; congr 1; funext i; simp
  have hAeq : -A = U * diagonal (fun i => ((-hA.eigenvalues i : ℝ) : 𝕜)) * star U := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [hD, mul_neg, neg_mul]
  have hmap := eigenvalues_map_eq_of_conj hA.neg hU _ hAeq
  unfold negIndex posIndex
  rw [card_filter_eq_of_map_eq hmap (fun x => 0 < x)]
  congr 1; ext i; simp

end ZetaS
end

section
open RHLinalg

namespace ZetaS

theorem negIndex_add_le {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    {Q₁ Q₂ : Matrix n n 𝕜} (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) :
    negIndex (hQ₁.add hQ₂) ≤ negIndex hQ₁ + negIndex hQ₂ := by
  rw [negIndex_eq_posIndex_neg, negIndex_eq_posIndex_neg hQ₁, negIndex_eq_posIndex_neg hQ₂,
    posIndex_congr (neg_add Q₁ Q₂) _ (hQ₁.neg.add hQ₂.neg)]
  exact posIndex_add_le hQ₁.neg hQ₂.neg

end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS

section Basic

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma hermForm_real (A : Matrix n n ℝ) (x : n → ℝ) : hermForm A x = x ⬝ᵥ (A *ᵥ x) := by
  simp [hermForm]

end Basic


end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS

section Jensen

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma hermForm_eigen {X : Matrix n n ℝ} (hX : X.IsHermitian) (x : n → ℝ) :
    hermForm X x = ∑ k, hX.eigenvalues k * ((star (hX.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) k) ^ 2 := by
  have h := hermForm_specMap hX id x
  rw [specMap_id] at h
  unfold hermForm
  rw [h]
  simp [Real.norm_eq_abs, sq_abs]

private lemma parseval_U {X : Matrix n n ℝ} (hX : X.IsHermitian) (x : n → ℝ) :
    ∑ k, ((star (hX.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) k) ^ 2 = ∑ i, x i ^ 2 := by
  have h := sum_normSq_unitary_mulVec hX x
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma unitary_apply {X : Matrix n n ℝ} (hX : X.IsHermitian) (k j : n) :
    ∑ s, (hX.eigenvectorUnitary : Matrix n n ℝ) s k * (hX.eigenvectorUnitary : Matrix n n ℝ) s j
      = if k = j then 1 else 0 := by
  have hU : star (hX.eigenvectorUnitary : Matrix n n ℝ) * (hX.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2
  have := congrFun (congrFun hU k) j
  simpa [mul_apply, star_apply, one_apply] using this

private lemma col_sq_sum {X : Matrix n n ℝ} (hX : X.IsHermitian) (k : n) :
    ∑ i, ((hX.eigenvectorUnitary : Matrix n n ℝ) i k) ^ 2 = 1 := by
  have := unitary_apply hX k k
  simpa [sq] using this

private lemma coord_eq_dot {X : Matrix n n ℝ} (hX : X.IsHermitian) (x : n → ℝ) (k : n) :
    (star (hX.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) k
      = (fun i => (hX.eigenvectorUnitary : Matrix n n ℝ) i k) ⬝ᵥ x := by
  simp [mulVec, dotProduct, star_apply]

private lemma jensen_trace {P : Type*} [Fintype P] {X : Matrix n n ℝ} (hX : X.PosSemidef)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (w : P → n → ℝ)
    (hunit : ∀ p, ∑ i, w p i ^ 2 = 1)
    (hpars : ∀ y : n → ℝ, ∑ p, (y ⬝ᵥ w p) ^ 2 = ∑ i, y i ^ 2) :
    ∑ p, f (hermForm X (w p)) ≤ trFun hX.isHermitian f := by
  set hXh := hX.isHermitian
  set U : Matrix n n ℝ := (hXh.eigenvectorUnitary : Matrix n n ℝ) with hU
  set c : P → n → ℝ := fun p k => (star U *ᵥ w p) k with hc
  have hsum1 : ∀ p, ∑ k, c p k ^ 2 = 1 := fun p => by
    rw [← hunit p]; exact parseval_U hXh (w p)
  have hjen : ∀ p, f (hermForm X (w p)) ≤ ∑ k, c p k ^ 2 * f (hXh.eigenvalues k) := by
    intro p
    have := hf.map_sum_le (t := univ) (w := fun k => c p k ^ 2) (p := hXh.eigenvalues)
      (fun k _ => sq_nonneg _) (hsum1 p) (fun k _ => Set.mem_Ici.mpr (hX.eigenvalues_nonneg k))
    simp only [smul_eq_mul] at this
    rw [hermForm_eigen hXh]
    have e : ∑ k, hXh.eigenvalues k * c p k ^ 2 = ∑ k, c p k ^ 2 * hXh.eigenvalues k :=
      sum_congr rfl fun k _ => mul_comm _ _
    rw [e]; exact this
  have hcol : ∀ k, ∑ p, c p k ^ 2 = 1 := by
    intro k
    have h1 := hpars (fun i => U i k)
    have h2 : ∀ p, c p k = (fun i => U i k) ⬝ᵥ w p := fun p => coord_eq_dot hXh (w p) k
    simp only [h2]
    rw [h1]; exact col_sq_sum hXh k
  calc ∑ p, f (hermForm X (w p)) ≤ ∑ p, ∑ k, c p k ^ 2 * f (hXh.eigenvalues k) :=
        sum_le_sum fun p _ => hjen p
    _ = ∑ k, (∑ p, c p k ^ 2) * f (hXh.eigenvalues k) := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = trFun hXh f := by simp [hcol, trFun]

end Jensen

theorem trFun_pinch {n β : Type*} [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) (blk : n → β) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) :
    ∑ b, trFun ((hG.submatrix (fun i : {i // blk i = b} => (i : n))).isHermitian) f
      ≤ trFun hG.isHermitian f := by
  classical
  set hB := fun b : β => (hG.submatrix (fun i : {i // blk i = b} => (i : n))).isHermitian with hBdef
  set Ub : ∀ b : β, Matrix {i // blk i = b} {i // blk i = b} ℝ :=
    fun b => ((hB b).eigenvectorUnitary : Matrix _ _ ℝ) with hUb
  set w : (Σ b : β, {i // blk i = b}) → n → ℝ :=
    fun p i => if h : blk i = p.1 then Ub p.1 ⟨i, h⟩ p.2 else 0 with hw

  have hsumblk : ∀ (b : β) (g : {i // blk i = b} → ℝ),
      ∑ i, (if h : blk i = b then g ⟨i, h⟩ else 0) = ∑ s, g s := by
    intro b g
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => blk i = b)]
    have h2 : ∑ i : {i // ¬ blk i = b}, (if h : blk (i : n) = b then g ⟨i, h⟩ else 0) = 0 :=
      sum_eq_zero fun i _ => dif_neg i.2
    rw [h2, add_zero]
    exact sum_congr rfl fun s _ => by rw [dif_pos s.2]
  have hunit : ∀ p, ∑ i, w p i ^ 2 = 1 := by
    rintro ⟨b, j⟩
    have e : ∀ i, w ⟨b, j⟩ i ^ 2 = if h : blk i = b then (Ub b ⟨i, h⟩ j) ^ 2 else 0 := fun i => by
      simp only [hw]; split_ifs <;> simp
    rw [sum_congr rfl (fun i _ => e i), hsumblk b (fun s => (Ub b s j) ^ 2)]
    exact col_sq_sum (hB b) j
  have hdot : ∀ (y : n → ℝ) (b : β) (j : {i // blk i = b}),
      y ⬝ᵥ w ⟨b, j⟩ = (star (Ub b) *ᵥ (fun s : {i // blk i = b} => y s)) j := by
    intro y b j
    rw [coord_eq_dot (hB b)]
    simp only [dotProduct]
    have e : ∀ i, y i * w ⟨b, j⟩ i = if h : blk i = b then Ub b ⟨i, h⟩ j * y i else 0 := fun i => by
      simp only [hw]; split_ifs <;> simp [mul_comm]
    rw [sum_congr rfl (fun i _ => e i), hsumblk b (fun s => Ub b s j * y s)]
  have hpars : ∀ y : n → ℝ, ∑ p, (y ⬝ᵥ w p) ^ 2 = ∑ i, y i ^ 2 := by
    intro y
    rw [Fintype.sum_sigma]
    simp only [hdot]
    have e : ∀ b, ∑ j : {i // blk i = b}, ((star (Ub b) *ᵥ (fun s : {i // blk i = b} => y s)) j) ^ 2
        = ∑ s : {i // blk i = b}, y s ^ 2 := fun b => parseval_U (hB b) _
    simp only [e]
    exact Fintype.sum_fiberwise blk (fun i => y i ^ 2)
  have hform : ∀ (b : β) (j : {i // blk i = b}), hermForm G (w ⟨b, j⟩) = (hB b).eigenvalues j := by
    intro b j
    set v : {i // blk i = b} → ℝ := fun s => Ub b s j with hv
    have hGw : ∀ i, (G *ᵥ w ⟨b, j⟩) i = ∑ s : {i // blk i = b}, G i s * v s := by
      intro i
      simp only [mulVec, dotProduct]
      have e : ∀ i', G i i' * w ⟨b, j⟩ i' = if h : blk i' = b then G i i' * Ub b ⟨i', h⟩ j else 0 :=
        fun i' => by simp only [hw]; split_ifs <;> simp
      rw [sum_congr rfl (fun i' _ => e i'), hsumblk b (fun s => G i s * Ub b s j)]
    have h1 : hermForm G (w ⟨b, j⟩)
        = hermForm (G.submatrix (fun i : {i // blk i = b} => (i : n)) (fun i => (i : n))) v := by
      rw [hermForm_real, hermForm_real]
      simp only [dotProduct]
      have e : ∀ i, w ⟨b, j⟩ i * (G *ᵥ w ⟨b, j⟩) i
          = if h : blk i = b then Ub b ⟨i, h⟩ j * ∑ s : {i // blk i = b}, G i s * v s else 0 := fun i => by
        rw [hGw]; simp only [hw]; split_ifs <;> simp
      rw [sum_congr rfl (fun i _ => e i), hsumblk b (fun s => Ub b s j * ∑ s' : {i // blk i = b}, G s s' * v s')]
      simp [mulVec, dotProduct, hv]
    rw [h1, hermForm_eigen (hB b)]
    have h2 : ∀ k, (star ((hB b).eigenvectorUnitary : Matrix {i // blk i = b} {i // blk i = b} ℝ) *ᵥ v) k
        = if k = j then 1 else 0 := by
      intro k
      rw [← unitary_apply (hB b) k j]
      simp [mulVec, dotProduct, star_apply, hv, hUb]
    simp only [h2]
    simp
  have hlhs : ∑ b, trFun (hB b) f = ∑ p, f (hermForm G (w p)) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    unfold trFun
    exact sum_congr rfl fun j _ => by rw [hform]
  have := jensen_trace hG hf w hunit hpars
  rw [← hlhs] at this
  exact this

end ZetaS
end

section
open Filter Asymptotics Finset Matrix RHLinalg

noncomputable section

namespace ZetaS


namespace A8b

variable (F : ZeroFrame)

lemma psd_UDUt (w : Fin F.n → ℝ) (hw : ∀ i, 0 ≤ w i) : (F.U * diagonal w * F.Uᵀ).PosSemidef := by
  have h := (Matrix.PosSemidef.diagonal (d := w) (fun i => hw i)).mul_mul_conjTranspose_same F.U
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

end A8b

open A8b


end ZetaS

end
end

section
open Matrix RHLinalg Finset

namespace ZetaS

namespace K0aux

variable (F : ZeroFrame)

def Ssim : Finset (Fin F.n) := univ.filter fun i => F.m i = 1
def eS : Fin (Ssim F).card ↪o Fin F.n := (Ssim F).orderEmbOfFin rfl
def Vs : Matrix (Fin F.d) (Fin (Ssim F).card) ℝ := F.U.submatrix id (eS F)
def w1 (i : Fin F.n) : ℝ := if F.m i = 1 then 1 else 0
def wN (i : Fin F.n) : ℝ := if F.m i = 1 then 0 else (F.m i : ℝ)

lemma sum_eS (g : Fin F.n → ℝ) : ∑ j, g (eS F j) = ∑ i ∈ Ssim F, g i := by
  have hmap : (univ : Finset (Fin (Ssim F).card)).map (eS F).toEmbedding = Ssim F := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (Ssim F).orderEmbOfFin_mem rfl i
    · intro hx
      have : x ∈ Set.range (eS F) := by rw [eS, Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
  conv_rhs => rw [← hmap]
  rw [Finset.sum_map]
  rfl

lemma Vs_mul : Vs F * (Vs F)ᵀ = F.U * diagonal (w1 F) * F.Uᵀ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Vs, submatrix_apply, transpose_apply, id]
  rw [sum_eS F (fun i => F.U a i * F.U b i)]
  simp only [Ssim, Finset.sum_filter, w1]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma Gt_split : F.Gt = Vs F * (Vs F)ᵀ + (F.U * diagonal (wN F) * F.Uᵀ + F.Qoff) := by
  have : diagonal (fun i => (F.m i : ℝ)) = diagonal (w1 F) + diagonal (wN F) := by
    rw [Matrix.diagonal_add]; congr 1; ext i; unfold w1 wN; split_ifs with h <;> simp [h]
  rw [Vs_mul]
  unfold ZeroFrame.Gt
  rw [this, Matrix.mul_add, Matrix.add_mul, add_assoc]

lemma wN_nonneg (i : Fin F.n) : 0 ≤ wN F i := by unfold wN; split_ifs <;> positivity

lemma GN_psd : (F.U * diagonal (wN F) * F.Uᵀ).PosSemidef := A8b.psd_UDUt F _ (wN_nonneg F)

lemma rank_GN : (F.U * diagonal (wN F) * F.Uᵀ).rank ≤ #(univ.filter fun i => 2 ≤ F.m i) := by
  calc (F.U * diagonal (wN F) * F.Uᵀ).rank ≤ (F.U * diagonal (wN F)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (diagonal (wN F)).rank := Matrix.rank_mul_le_right _ _
    _ = Fintype.card {i // wN F i ≠ 0} := Matrix.rank_diagonal _
    _ = #(univ.filter fun i => wN F i ≠ 0) := Fintype.card_subtype _
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      unfold wN at hi
      split_ifs at hi with h
      · exact absurd rfl hi
      · have := F.one_le_m i; omega

lemma Cg_diag (i : Fin F.n) : (F.Uᵀ * F.U) i i = 1 - F.Etr i i := by
  rw [F.gram_eq]; simp [kerMat, F.k_zero]

end K0aux

end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS
namespace KHelp

lemma trFun_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) : trFun hA f = trFun hB f := by
  subst h; rfl

lemma trFun_reindex {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) {A : Matrix n n ℝ} (hA : A.IsHermitian) (hB : (reindex e e A).IsHermitian) (f : ℝ → ℝ) :
    trFun hB f = trFun hA f := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  have h2 := hB.roots_charpoly_eq_eigenvalues
  rw [charpoly_reindex] at h2
  have h3 : Multiset.map hB.eigenvalues univ.val = Multiset.map hA.eigenvalues univ.val := by
    have := congrArg (Multiset.map RCLike.re) (h2.symm.trans h1)
    simpa [Multiset.map_map, Function.comp_def] using this
  unfold trFun
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  change (Multiset.map (f ∘ hB.eigenvalues) univ.val).sum = (Multiset.map (f ∘ hA.eigenvalues) univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, h3]

lemma frobSq_eq_sum {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    frobSq X = ∑ i, ∑ j, X i j ^ 2 := by
  unfold frobSq
  simp only [RCLike.re_to_real, Matrix.trace, diag_apply, mul_apply, conjTranspose_apply, star_trivial]
  rw [Finset.sum_comm]
  simp [sq]

lemma psd_entry_sq_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosSemidef) (i j : n) :
    A i j ^ 2 ≤ A i i * A j j := by
  have hsub := hA.submatrix ![i, j]
  have hdet := hsub.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hsym : A j i = A i j := by
    have := hA.1.apply i j
    simpa using this
  rw [hsym] at hdet
  nlinarith

lemma kernel_abs_le_one {k : ℝ → ℝ} (hpd : IsPosDefKernel k) (hk0 : k 0 = 1) (t : ℝ) : |k t| ≤ 1 := by
  have h := psd_entry_sq_le (hpd 2 ![0, -t]) 0 1
  simp only [kerMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_neg_eq_add,
    zero_add, hk0, mul_one] at h
  exact (sq_le_one_iff_abs_le_one _).mp h

lemma psi_lipschitz (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |Psi x - Psi y| ≤ 2 * |x - y| := by
  unfold Psi
  rw [abs_le]
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (by linarith)]
    split_ifs with h1 h2 h2 <;> constructor <;> nlinarith
  · rw [abs_of_nonneg (by linarith)]
    split_ifs with h1 h2 h2 <;> constructor <;> nlinarith

lemma psi_nonneg (t : ℝ) : 0 ≤ Psi t := by
  unfold Psi; split_ifs with h
  · exact sq_nonneg _
  · linarith

lemma psi_tangent_le {s : ℝ} (hs : s ≤ 2) (t : ℝ) : (s - 1) ^ 2 + 2 * (s - 1) * (t - s) ≤ Psi t := by
  unfold Psi; split_ifs with h
  · nlinarith [sq_nonneg (t - s)]
  · push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 h.le), sq_nonneg (s - 2)]

lemma psi_eq_tangent (z : ℝ) :
    Psi z = (min z 2 - 1) ^ 2 + 2 * (min z 2 - 1) * (z - min z 2) := by
  unfold Psi; split_ifs with h
  · rw [min_eq_left h]; ring
  · push_neg at h; rw [min_eq_right h.le]; ring

lemma psi_convexOn : ConvexOn ℝ (Set.Ici 0) Psi := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set z := a * x + b * y
  set s := min z 2 with hs
  have hs2 : s ≤ 2 := min_le_right _ _
  rw [psi_eq_tangent z]
  have hx := psi_tangent_le hs2 x
  have hy := psi_tangent_le hs2 y
  have hlin : (s - 1) ^ 2 + 2 * (s - 1) * (z - s)
      = a * ((s - 1) ^ 2 + 2 * (s - 1) * (x - s)) + b * ((s - 1) ^ 2 + 2 * (s - 1) * (y - s)) := by
    have hb' : b = 1 - a := by linarith
    simp only [z, hb']; ring
  rw [← hs, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma trFun_nonneg {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ} (hX : X.PosSemidef)
    {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) : 0 ≤ trFun hX.isHermitian f := by
  unfold trFun
  exact Finset.sum_nonneg fun i _ => hf0 _ (hX.eigenvalues_nonneg i)

lemma pinch_blocks {S m : ℕ} {G : Matrix (Fin S) (Fin S) ℝ} (hG : G.PosSemidef) (J : Finset ℕ)
    (e : ℕ → Fin m → Fin S) (hinj : ∀ a ∈ J, Function.Injective (e a))
    (hdisj : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, e a i = e b j → a = b)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) :
    ∑ a ∈ J, trFun (hG.submatrix (e a)).isHermitian f ≤ trFun hG.isHermitian f := by
  classical
  let blk : Fin S → Option J := fun i =>
    if h : ∃ a ∈ J, ∃ j, e a j = i then some ⟨h.choose, h.choose_spec.1⟩ else none
  have hp := trFun_pinch hG blk hf
  rw [Fintype.sum_option] at hp
  have hnone := trFun_nonneg (hG.submatrix (fun i : {i // blk i = none} => (i : Fin S))) hf0
  have hsome : ∀ b : J, trFun ((hG.submatrix (fun i : {i // blk i = some b} => (i : Fin S)))).isHermitian f
      = trFun (hG.submatrix (e b)).isHermitian f := by
    intro b
    have hblk : ∀ j, blk (e b j) = some b := by
      intro j
      have hex : ∃ a ∈ J, ∃ j', e a j' = e b j := ⟨b, b.2, j, rfl⟩
      simp only [blk, dif_pos hex]
      congr 1; apply Subtype.ext
      obtain ⟨j', hj'⟩ := hex.choose_spec.2
      exact hdisj _ hex.choose_spec.1 _ b.2 _ _ hj'
    let σ : Fin m → {i // blk i = some b} := fun j => ⟨e b j, hblk j⟩
    have hσ : Function.Bijective σ := by
      constructor
      · intro j j' h; exact hinj b b.2 (congrArg Subtype.val h)
      · rintro ⟨i, hi⟩
        have hi' := hi
        simp only [blk] at hi'
        split_ifs at hi' with h
        · have hb : h.choose = (b : ℕ) := congrArg Subtype.val (Option.some_injective _ hi')
          obtain ⟨j, hj⟩ := h.choose_spec.2
          refine ⟨j, Subtype.ext ?_⟩
          show e b j = i
          rw [← hb]; exact hj
    let E := Equiv.ofBijective σ hσ
    have hre : reindex E.symm E.symm (G.submatrix (fun i : {i // blk i = some b} => (i : Fin S)) (fun i : {i // blk i = some b} => (i : Fin S)))
        = G.submatrix (e b) (e b) := by
      ext j j'; rfl
    have hB : (reindex E.symm E.symm (G.submatrix (fun i : {i // blk i = some b} => (i : Fin S)) (fun i : {i // blk i = some b} => (i : Fin S)))).IsHermitian := by
      rw [hre]; exact (hG.submatrix (e b)).isHermitian
    rw [← trFun_reindex E.symm _ hB f, trFun_congr hre hB (hG.submatrix (e b)).isHermitian f]
  have hsum : ∑ b : J, trFun ((hG.submatrix (fun i : {i // blk i = some b} => (i : Fin S)))).isHermitian f
      = ∑ a ∈ J, trFun (hG.submatrix (e a)).isHermitian f := by
    rw [Finset.sum_congr rfl fun b _ => hsome b]
    exact Finset.sum_coe_sort J (fun a => trFun (hG.submatrix (e a)).isHermitian f)
  linarith

end KHelp
end ZetaS
end

section
open Matrix RHLinalg Finset
open scoped ComplexOrder

namespace ZetaS

private lemma psi_le_min (p m : ℝ) (hm : 0 ≤ m) : Psi p ≤ (p - m - 1) ^ 2 + 2 * m := by
  unfold Psi
  split_ifs with h
  ·
    nlinarith [mul_nonneg hm (show 0 ≤ m - 2 * p + 4 by linarith)]
  ·
    nlinarith [sq_nonneg (p - m - 2)]

private lemma psi_step (p m : ℝ) (hm : 0 ≤ m) : (Psi p - 1) + 2 * p - 4 * m ≤ (p - m) ^ 2 := by
  have := psi_le_min p m hm
  nlinarith

section Transfer

variable {𝕜 : Type*} [RCLike 𝕜] {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

open Polynomial in

private lemma sum_eig_transfer (V : Matrix n r 𝕜) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f ((isHermitian_conjTranspose_mul_self V).eigenvalues i)
      = ∑ j, f ((isHermitian_mul_conjTranspose_self V).eigenvalues j) := by
  set hM := isHermitian_conjTranspose_mul_self V
  set hP := isHermitian_mul_conjTranspose_self V
  have key := charpoly_mul_comm' Vᴴ V

  have hne1 : (X ^ Fintype.card n * (Vᴴ * V).charpoly : 𝕜[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero
  have hne2 : (X ^ Fintype.card r * (V * Vᴴ).charpoly : 𝕜[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero
  have hroots := congrArg Polynomial.roots key
  rw [roots_mul hne1, roots_mul hne2, roots_X_pow, roots_X_pow,
    hM.roots_charpoly_eq_eigenvalues, hP.roots_charpoly_eq_eigenvalues] at hroots
  have hsum := congrArg (fun s : Multiset 𝕜 => (s.map (fun z => f (RCLike.re z))).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, map_zero, hf, smul_zero, zero_add,
    Multiset.map_map, Function.comp_apply, RCLike.ofReal_re] at hsum
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact hsum

end Transfer

section Core

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

private lemma stab_core {P Q : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.IsHermitian)
    {b : ℕ} (hb : posIndex hQ ≤ b) :
    2 * rtrace P + 4 * rtrace Q - 4 * (b : ℝ) - frobSq (P + Q)
      + ∑ j, (Psi (hP.isHermitian.eigenvalues j) - 1) ≤ 0 := by
  classical

  set Qp := hermPosPart hQ with hQp_def
  set Qm := hermNegPart hQ with hQm_def
  have hQdec : Q = Qp - Qm := (hermPosPart_sub_hermNegPart hQ).symm
  have hQp_psd : Qp.PosSemidef := hermPosPart_posSemidef hQ
  have hQm_psd : Qm.PosSemidef := hermNegPart_posSemidef hQ
  have hQpQm : Qp * Qm = 0 := hermPosPart_mul_hermNegPart hQ

  set p : Fin (Fintype.card n) → ℝ := hP.isHermitian.eigenvalues₀
  set m : Fin (Fintype.card n) → ℝ := hQm_psd.isHermitian.eigenvalues₀
  have hm_nn : ∀ k, 0 ≤ m k := fun k => by
    rw [show m k = hQm_psd.isHermitian.eigenvalues (eigEquiv k) from
      (eigenvalues_eigEquiv hQm_psd.isHermitian k).symm]
    exact hQm_psd.eigenvalues_nonneg _
  have htraceP : rtrace P = ∑ k, p k := by
    rw [rtrace_eq_sum_eigenvalues hP.isHermitian]
    exact sum_eigenvalues_reindex hP.isHermitian id
  have htraceQm : rtrace Qm = ∑ k, m k := by
    rw [rtrace_eq_sum_eigenvalues hQm_psd.isHermitian]
    exact sum_eigenvalues_reindex hQm_psd.isHermitian id
  have hfrobP : frobSq P = ∑ k, (p k) ^ 2 := by
    rw [frobSq_hermitian_eq_sum_sq_eigenvalues hP.isHermitian]
    exact sum_eigenvalues_reindex hP.isHermitian (· ^ 2)
  have hfrobQm : frobSq Qm = ∑ k, (m k) ^ 2 := by
    rw [frobSq_hermitian_eq_sum_sq_eigenvalues hQm_psd.isHermitian]
    exact sum_eigenvalues_reindex hQm_psd.isHermitian (· ^ 2)
  have hpsiP : ∑ j, (Psi (hP.isHermitian.eigenvalues j) - 1) = ∑ k, (Psi (p k) - 1) :=
    sum_eigenvalues_reindex hP.isHermitian (fun x => Psi x - 1)

  have hexpand : frobSq (P + Q)
      = frobSq P + 2 * RCLike.re (P * Qp).trace - 2 * RCLike.re (P * Qm).trace
        + frobSq Qp + frobSq Qm := by
    have h1 : frobSq (-Qm) = frobSq Qm := by
      unfold frobSq; rw [conjTranspose_neg, neg_mul_neg]
    have h2 : RCLike.re (Qp * -Qm).trace = 0 := by
      rw [mul_neg, hQpQm]; simp
    rw [hQdec, frobSq_add_hermitian hP.isHermitian
        (hQp_psd.isHermitian.sub hQm_psd.isHermitian),
      sub_eq_add_neg Qp Qm,
      frobSq_add_hermitian hQp_psd.isHermitian hQm_psd.isHermitian.neg,
      h1, h2, mul_add, mul_neg, trace_add, trace_neg, map_add, map_neg]
    ring

  have hPQp : 0 ≤ RCLike.re (P * Qp).trace := trace_mul_nonneg_of_posSemidef hP hQp_psd

  have hvN : RCLike.re (P * Qm).trace ≤ ∑ k, p k * m k :=
    vonNeumann_trace_ineq hP.isHermitian hQm_psd.isHermitian

  have hstep4 : ∑ k, (p k - m k) ^ 2
      ≤ frobSq P - 2 * RCLike.re (P * Qm).trace + frobSq Qm := by
    have hsplit : ∑ k, (p k - m k) ^ 2
        = ∑ k, (p k)^2 - 2 * ∑ k, p k * m k + ∑ k, (m k)^2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    rw [hsplit, hfrobP, hfrobQm]; linarith

  have hstep5 : ∑ k, (Psi (p k) - 1) + 2 * rtrace P - 4 * rtrace Qm ≤ ∑ k, (p k - m k) ^ 2 := by
    rw [htraceP, htraceQm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ => psi_step (p k) (m k) (hm_nn k)

  have hstep6 : 2 * 2 * rtrace Qp - 2 ^ 2 * (b : ℝ) ≤ frobSq Qp := by
    rw [hQp_def, rtrace_hermPosPart, frobSq_hermPosPart]
    refine sum_sq_lower_of_card_pos_le ?_ 2
    calc #{i | (hQ.eigenvalues i)⁺ ≠ 0}
        = #{i | 0 < hQ.eigenvalues i} := by
          congr 1; ext i; simp [posPart_eq_zero, not_le]
      _ ≤ b := hb

  have htraceQ : rtrace Q = rtrace Qp - rtrace Qm := by rw [hQdec, rtrace_sub]
  rw [hpsiP]
  linarith [hstep4, hstep5, hstep6, hPQp, hexpand, htraceQ]

end Core

theorem stab_rank_trace {𝕜 : Type*} [RCLike 𝕜] {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (V : Matrix n r 𝕜) {Q : Matrix n n 𝕜} (hQ : Q.IsHermitian) {b : ℕ} (hb : posIndex hQ ≤ b) :
    2 * rtrace (V * Vᴴ) + 4 * rtrace Q - 4 * (b : ℝ) - frobSq (V * Vᴴ + Q)
        + trFun (Matrix.isHermitian_conjTranspose_mul_self V) Psi
      ≤ (Fintype.card r : ℝ) := by
  have hP : (V * Vᴴ).PosSemidef := posSemidef_self_mul_conjTranspose V
  have hcore := stab_core hP hQ hb

  have htr := sum_eig_transfer V (fun x => Psi x - 1) (by norm_num [Psi])
  have hsplit : trFun (Matrix.isHermitian_conjTranspose_mul_self V) Psi
      = ∑ i, (Psi ((Matrix.isHermitian_conjTranspose_mul_self V).eigenvalues i) - 1)
        + (Fintype.card r : ℝ) := by
    unfold trFun
    rw [Finset.sum_sub_distrib]
    simp
  rw [hsplit, htr]
  linarith

end ZetaS
end

section
namespace ZetaS

lemma PhiM_eq {m : ℕ} (hm : 2 ≤ m) (E : ℝ) :
    PhiM m E = E - (max (Real.sqrt (((m : ℝ) - 1) * E / m) - 1) 0) ^ 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  unfold PhiM
  split_ifs with h
  · have h1 : E * ((m : ℝ) - 1) ≤ m := (le_div_iff₀ hm1).mp h
    have h2 : ((m : ℝ) - 1) * E / m ≤ 1 := by
      rw [div_le_one hm0]; linarith
    have h3 : Real.sqrt (((m : ℝ) - 1) * E / m) ≤ 1 :=
      (Real.sqrt_le_sqrt h2).trans_eq Real.sqrt_one
    rw [max_eq_right (by linarith)]; ring
  · rw [not_le] at h
    have h1 : (m : ℝ) < E * ((m : ℝ) - 1) := (div_lt_iff₀ hm1).mp h
    have h2 : 1 < ((m : ℝ) - 1) * E / m := by
      rw [lt_div_iff₀ hm0]; linarith
    have h3 : 1 < Real.sqrt (((m : ℝ) - 1) * E / m) := by
      have := Real.sqrt_lt_sqrt (x := 1) (by norm_num) h2
      rwa [Real.sqrt_one] at this
    rw [max_eq_left (by linarith)]

end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS

private lemma psi_eq_sq_sub (t : ℝ) : Psi t = (t - 1) ^ 2 - (max (t - 2) 0) ^ 2 := by
  unfold Psi
  split_ifs with h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

private lemma core_real {m : ℕ} (hm : 2 ≤ m) (lam : Fin m → ℝ) (hsum : ∑ i, lam i = m) :
    PhiM m (∑ i, (lam i - 1) ^ 2) ≤ ∑ i, Psi (lam i) := by
  classical
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set E := ∑ i, (lam i - 1) ^ 2 with hE
  set F := ∑ i, (max (lam i - 2) 0) ^ 2 with hF
  have hPsi : ∑ i, Psi (lam i) = E - F := by
    simp only [psi_eq_sq_sub, Finset.sum_sub_distrib, hE, hF]
  rw [hPsi, PhiM_eq hm]
  suffices h : F ≤ (max (Real.sqrt (((m : ℝ) - 1) * E / m) - 1) 0) ^ 2 by linarith
  have hF0 : 0 ≤ F := sum_nonneg fun i _ => sq_nonneg _
  rcases hF0.eq_or_lt with hF0 | hFpos
  · rw [← hF0]; positivity

  set J := univ.filter (fun i => 2 < lam i) with hJ
  set Jc := univ.filter (fun i => ¬ 2 < lam i) with hJc
  set σ := ∑ i ∈ J, (lam i - 2) with hσ
  set X := ∑ i ∈ Jc, (lam i - 1) ^ 2 with hX
  have hFJ : F = ∑ i ∈ J, (lam i - 2) ^ 2 := by
    rw [hF, hJ, Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]; ring
  have hJpos : ∀ i ∈ J, 0 ≤ lam i - 2 := fun i hi => by
    simp only [hJ, mem_filter, mem_univ, true_and] at hi; linarith
  have hJne : J.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hFJ, hne, sum_empty] at hFpos
    exact lt_irrefl _ hFpos
  have hj1 : (1 : ℝ) ≤ #J := by exact_mod_cast hJne.card_pos
  have hσ0 : 0 ≤ σ := sum_nonneg hJpos

  set w := Real.sqrt F with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = F := Real.sq_sqrt hF0
  have hFσ : F ≤ σ ^ 2 := by
    rw [hFJ]
    calc ∑ i ∈ J, (lam i - 2) ^ 2 ≤ ∑ i ∈ J, (lam i - 2) * σ := by
          refine sum_le_sum fun i hi => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun i => lam i - 2) hJpos hi) (hJpos i hi)
      _ = σ ^ 2 := by rw [← Finset.sum_mul, sq]
  have hwσ : w ≤ σ := (Real.sqrt_le_sqrt hFσ).trans_eq (Real.sqrt_sq hσ0)

  have hcard : (#J : ℝ) + #Jc = m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => 2 < lam i)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have htot : ∑ i, (lam i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]; simp
  have hsplit1 : ∑ i ∈ J, (lam i - 1) + ∑ i ∈ Jc, (lam i - 1) = 0 := by
    rw [hJ, hJc, sum_filter_add_sum_filter_not]; exact htot
  have hsumJ : ∑ i ∈ J, (lam i - 1) = σ + #J := by
    have e : ∀ i, lam i - 1 = (lam i - 2) + 1 := fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hσ]
  have hsqJ : ∑ i ∈ J, (lam i - 1) ^ 2 = F + 2 * σ + #J := by
    have e : ∀ i, (lam i - 1) ^ 2 = (lam i - 2) ^ 2 + 2 * (lam i - 2) + 1 := fun i => by ring
    rw [hFJ, hσ, Finset.mul_sum]
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hEsplit : E = ∑ i ∈ J, (lam i - 1) ^ 2 + X := by
    rw [hE, hX, hJ, hJc, sum_filter_add_sum_filter_not]
  have hCS : (∑ i ∈ Jc, (lam i - 1)) ^ 2 ≤ #Jc * X := sq_sum_le_card_mul_sum_sq
  have hX0 : 0 ≤ X := sum_nonneg fun i _ => sq_nonneg _

  have h2 : (σ + #J) ^ 2 ≤ #Jc * X := by
    have : ∑ i ∈ Jc, (lam i - 1) = -(σ + #J) := by linarith
    rw [this, neg_sq] at hCS; exact hCS
  have h3 : (w + 1) ^ 2 ≤ (σ + #J) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h1 : (#Jc : ℝ) * X ≤ ((m : ℝ) - 1) * X :=
    mul_le_mul_of_nonneg_right (by linarith) hX0
  have h4 : ((m : ℝ) - 1) * (w + 1) ^ 2 ≤ ((m : ℝ) - 1) * (F + 2 * σ + #J) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hmain : (1 + w) ^ 2 ≤ ((m : ℝ) - 1) * E / m := by
    rw [le_div_iff₀ hm0, hEsplit, hsqJ]
    nlinarith
  have hsq : 1 + w ≤ Real.sqrt (((m : ℝ) - 1) * E / m) :=
    (Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + w)).symm.trans_le (Real.sqrt_le_sqrt hmain)
  have hmax : w ≤ max (Real.sqrt (((m : ℝ) - 1) * E / m) - 1) 0 := le_max_of_le_left (by linarith)
  rw [← hw2]
  exact pow_le_pow_left₀ hw0 hmax 2

theorem trPsi_ge_PhiM {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) :
    PhiM m (frobSq (G - 1)) ≤ trFun hG.isHermitian Psi := by
  set lam := hG.isHermitian.eigenvalues with hlam

  have htr : ∑ i, lam i = m := by
    rw [hlam, ← rtrace_eq_sum_eigenvalues hG.isHermitian]
    simp [rtrace, Matrix.trace, hdiag]

  have hfrob : frobSq (G - 1) = ∑ i, (lam i - 1) ^ 2 := by
    have hneg : frobSq (-1 : Matrix (Fin m) (Fin m) ℝ) = m := by
      simp [frobSq]
    rw [sub_eq_add_neg, frobSq_add_hermitian hG.isHermitian (isHermitian_one.neg), hneg,
      frobSq_hermitian_eq_sum_sq_eigenvalues hG.isHermitian]
    have h1 : RCLike.re (G * -1).trace = -∑ i, lam i := by
      rw [mul_neg, mul_one, trace_neg, map_neg, hlam, ← rtrace_eq_sum_eigenvalues hG.isHermitian]
      rfl
    rw [h1]
    have h2 : ∑ i, (lam i - 1) ^ 2 = ∑ i, lam i ^ 2 - 2 * ∑ i, lam i + m := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      simp
    rw [h2]; ring
  rw [hfrob]
  unfold trFun
  rcases lt_or_ge m 2 with hm | hm
  ·
    interval_cases m
    · simp [PhiM]
    · have h0 : lam 0 = 1 := by simpa using htr
      show PhiM 1 (∑ i, (lam i - 1) ^ 2) ≤ ∑ i, Psi (lam i)
      rw [Fin.sum_univ_one, Fin.sum_univ_one, h0]
      norm_num [PhiM, Psi]
  · exact core_real hm lam htr

end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posIndexAbove_eq_posIndex_sub {A : Matrix n n ℝ} (hA : A.IsHermitian) (θ : ℝ)
    (hA' : (A - θ • (1 : Matrix n n ℝ)).IsHermitian) :
    posIndex hA' = posIndexAbove hA θ := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hUdef
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hD : diagonal (fun i => ((hA.eigenvalues i - θ : ℝ) : ℝ))
      = diagonal (RCLike.ofReal ∘ hA.eigenvalues) - θ • (1 : Matrix n n ℝ) := by
    rw [smul_one_eq_diagonal, diagonal_sub]; congr 1
  have hAeq : A - θ • (1 : Matrix n n ℝ)
      = U * diagonal (fun i => ((hA.eigenvalues i - θ : ℝ) : ℝ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [hD, mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hUU]
  have hmap := eigenvalues_map_eq_of_conj hA' hU _ hAeq
  unfold posIndex posIndexAbove
  rw [card_filter_eq_of_map_eq hmap (fun x => 0 < x)]
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; exact sub_pos

private lemma posIndexAbove_mono {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (A - B).PosSemidef) (θ : ℝ) :
    posIndexAbove hB θ ≤ posIndexAbove hA θ := by
  have h1 : (θ • (1 : Matrix n n ℝ)).IsHermitian := by
    simp [IsHermitian]
  have hA' : (A - θ • (1 : Matrix n n ℝ)).IsHermitian := hA.sub h1
  set W := LinearMap.range (specMap hB (fun t => (t - θ)⁺)).mulVecLin
  have hdimW : Module.finrank ℝ W = posIndexAbove hB θ := finrank_range_truncPos hB θ
  have hgt := hermForm_gt_on_range_truncPos hB θ
  have hform1 : ∀ x : n → ℝ, hermForm (θ • (1 : Matrix n n ℝ)) x = θ * ∑ i, ‖x i‖ ^ 2 := by
    intro x
    rw [← hermForm_one x]
    unfold hermForm
    simp [smul_mulVec, dotProduct_smul]
  have hpos : PosDefOn (A - θ • (1 : Matrix n n ℝ)) W := by
    intro x hxW hne
    have h2 := hgt x hxW hne
    have h3 := hermForm_nonneg_of_posSemidef hAB x
    rw [hermForm_sub] at h3 ⊢
    rw [hform1]
    linarith
  calc posIndexAbove hB θ = Module.finrank ℝ W := hdimW.symm
    _ ≤ posIndex hA' := finrank_le_posIndex_of_posDefOn hA' hpos
    _ = posIndexAbove hA θ := posIndexAbove_eq_posIndex_sub hA θ hA'

private lemma weyl_mono {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (A - B).PosSemidef) (k : Fin (Fintype.card n)) :
    hB.eigenvalues₀ k ≤ hA.eigenvalues₀ k := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set θ := hA.eigenvalues₀ k
  have hmono := posIndexAbove_mono hA hB hAB θ
  unfold posIndexAbove at hmono
  rw [card_eigenvalues_reindex hB (θ < ·), card_eigenvalues_reindex hA (θ < ·)] at hmono
  have hBbig : Finset.Iic k ⊆ ({l | θ < hB.eigenvalues₀ l} : Finset _) := by
    intro l hl
    rw [Finset.mem_Iic] at hl
    simp only [mem_filter, mem_univ, true_and]
    exact lt_of_lt_of_le hlt (hB.eigenvalues₀_antitone hl)
  have hAsmall : ({l | θ < hA.eigenvalues₀ l} : Finset _) ⊆ Finset.Iio k := by
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    rw [Finset.mem_Iio]
    by_contra hkl
    rw [not_lt] at hkl
    exact absurd (hA.eigenvalues₀_antitone hkl) (not_le.mpr hl)
  have c1 := card_le_card hBbig
  have c2 := card_le_card hAsmall
  rw [Fin.card_Iic] at c1
  rw [Fin.card_Iio] at c2
  omega

theorem trFun_sub_le_of_psd_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A - B).PosSemidef) {f : ℝ → ℝ} {Lf : ℝ}
    (hLf : 0 ≤ Lf) (hf : ∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ Lf * |x - y|) :
    |trFun hA.isHermitian f - trFun hB.isHermitian f| ≤ Lf * rtrace (A - B) := by
  set a := hA.isHermitian.eigenvalues₀
  set b := hB.isHermitian.eigenvalues₀
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    rw [show a k = hA.isHermitian.eigenvalues (eigEquiv k) from
      (eigenvalues_eigEquiv hA.isHermitian k).symm]
    exact hA.eigenvalues_nonneg _
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    rw [show b k = hB.isHermitian.eigenvalues (eigEquiv k) from
      (eigenvalues_eigEquiv hB.isHermitian k).symm]
    exact hB.eigenvalues_nonneg _
  have hba : ∀ k, b k ≤ a k := weyl_mono hA.isHermitian hB.isHermitian hAB
  have hfA : trFun hA.isHermitian f = ∑ k, f (a k) := sum_eigenvalues_reindex hA.isHermitian f
  have hfB : trFun hB.isHermitian f = ∑ k, f (b k) := sum_eigenvalues_reindex hB.isHermitian f
  have htr : rtrace (A - B) = ∑ k, a k - ∑ k, b k := by
    have hsa : ∑ i, hA.isHermitian.eigenvalues i = ∑ k, a k := sum_eigenvalues_reindex hA.isHermitian id
    have hsb : ∑ i, hB.isHermitian.eigenvalues i = ∑ k, b k := sum_eigenvalues_reindex hB.isHermitian id
    rw [rtrace_sub, rtrace_eq_sum_eigenvalues hA.isHermitian, rtrace_eq_sum_eigenvalues hB.isHermitian,
      hsa, hsb]
  rw [hfA, hfB, htr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have := hf (a k) (b k) (ha0 k) (hb0 k)
  rwa [abs_of_nonneg (sub_nonneg.mpr (hba k))] at this

end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS
namespace FinalD

open K0aux KHelp

variable (F : ZeroFrame)

def s2 : ℕ := #(univ.filter fun i => 2 ≤ F.m i)

def xs (j : Fin (Ssim F).card) : ℝ := F.x (eS F j)

lemma xs_strictMono : StrictMono (xs F) := F.x_mono.comp (eS F).strictMono

lemma gram_simple :
    (Vs F)ᴴ * Vs F = kerMat F.k (xs F) - F.Etr.submatrix (eS F) (eS F) := by
  rw [conjTranspose_eq_transpose_of_trivial]
  have : (Vs F)ᵀ * Vs F = (F.Uᵀ * F.U).submatrix (eS F) (eS F) := by
    ext a b; simp [Vs, mul_apply]
  rw [this, F.gram_eq]; ext a b; simp [kerMat, xs]

lemma tr_simple_le : rtrace (Vs F * (Vs F)ᴴ) ≤ (Ssim F).card := by
  rw [conjTranspose_eq_transpose_of_trivial]
  have hdelta : ∀ i, 0 ≤ F.Etr i i := fun i => F.Etr_psd.diag_nonneg
  unfold rtrace
  rw [RCLike.re_to_real, Matrix.trace_mul_comm]
  have : ((Vs F)ᵀ * Vs F).trace = ∑ j, (1 - F.Etr (eS F j) (eS F j)) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Cg_diag F]; simp [Vs, mul_apply]
  rw [this, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : 0 ≤ ∑ j, F.Etr (eS F j) (eS F j) := Finset.sum_nonneg fun j _ => hdelta _
  linarith

lemma Gt_herm : F.Gt.IsHermitian := by
  have h1 := (A8b.psd_UDUt F (fun i => (F.m i : ℝ)) (fun i => Nat.cast_nonneg _)).isHermitian
  exact h1.add F.Qoff_herm

lemma rest_herm : (F.Gt - Vs F * (Vs F)ᴴ).IsHermitian :=
  (Gt_herm F).sub (Matrix.posSemidef_self_mul_conjTranspose (Vs F)).isHermitian

lemma nplus_rest : posIndex (rest_herm F) ≤ s2 F + F.p := by
  have hQp_eq : F.Gt - Vs F * (Vs F)ᴴ = F.U * diagonal (wN F) * F.Uᵀ + F.Qoff := by
    rw [conjTranspose_eq_transpose_of_trivial, Gt_split F]; abel
  rw [posIndex_congr hQp_eq (rest_herm F) ((GN_psd F).isHermitian.add F.Qoff_herm)]
  refine (posIndex_add_le (GN_psd F).isHermitian F.Qoff_herm).trans (add_le_add ?_ F.nplus_off)
  rw [posIndex_eq_rank_of_posSemidef (GN_psd F)]; exact rank_GN F

lemma sum_ite_eq : ∑ i : Fin F.n, (if F.m i = 1 then 1 else 2) = (Ssim F).card + 2 * s2 F := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have : (univ.filter fun i => ¬ F.m i = 1) = univ.filter fun i => 2 ≤ F.m i := by
    apply Finset.filter_congr; intro i _; have := F.one_le_m i; omega
  rw [this]; unfold Ssim s2; ring

lemma count_le : (Ssim F).card + 2 * s2 F + 2 * F.p ≤ F.Nw := by
  have h1 : ∑ i, (if F.m i = 1 then 1 else 2) ≤ ∑ i, F.m i :=
    Finset.sum_le_sum fun i _ => by have := F.one_le_m i; split_ifs <;> omega
  have h2 := sum_ite_eq F
  have h3 := F.Noff_ge; have h4 := F.p1_le
  unfold ZeroFrame.Nw
  omega

lemma n_eq : F.n = (Ssim F).card + s2 F := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin F.n))) (fun i => F.m i = 1)
  have : (univ.filter fun i => ¬ F.m i = 1) = univ.filter fun i => 2 ≤ F.m i := by
    apply Finset.filter_congr; intro i _; have := F.one_le_m i; omega
  rw [this, Finset.card_univ, Fintype.card_fin] at h
  unfold Ssim s2; omega

noncomputable def trPsiS : ℝ := trFun (Matrix.isHermitian_conjTranspose_mul_self (Vs F)) Psi

theorem frame_stab :
    4 * rtrace F.Gt - frobSq F.Gt + trPsiS F ≤ 3 * ((Ssim F).card : ℝ) + 4 * ((s2 F : ℝ) + F.p) := by
  have h := stab_rank_trace (Vs F) (rest_herm F) (nplus_rest F)
  have hsum : Vs F * (Vs F)ᴴ + (F.Gt - Vs F * (Vs F)ᴴ) = F.Gt := by abel
  rw [hsum, Fintype.card_fin, rtrace_sub] at h
  have h1 := tr_simple_le F
  unfold trPsiS
  push_cast at h ⊢
  linarith

theorem frame_s1_ge :
    4 * rtrace F.Gt - frobSq F.Gt - 2 * (F.Nw : ℝ) + trPsiS F ≤ ((Ssim F).card : ℝ) := by
  have h := frame_stab F
  have hc : ((Ssim F).card : ℝ) + 2 * (s2 F : ℝ) + 2 * (F.p : ℝ) ≤ F.Nw := by
    exact_mod_cast count_le F
  linarith

theorem frame_two_Nd :
    4 * rtrace F.Gt - frobSq F.Gt - (F.Nw : ℝ) + trPsiS F ≤ 2 * (F.NdW : ℝ) := by
  have h := frame_stab F
  have hc : ((Ssim F).card : ℝ) + 2 * (s2 F : ℝ) + 2 * (F.p : ℝ) ≤ F.Nw := by
    exact_mod_cast count_le F
  have hn : (F.NdW : ℝ) = (Ssim F).card + s2 F + 2 * F.p := by
    have hn' : (F.n : ℝ) = (Ssim F).card + s2 F := by exact_mod_cast n_eq F
    unfold ZeroFrame.NdW; push_cast; rw [hn']
  have hp : (0 : ℝ) ≤ F.p := Nat.cast_nonneg _
  rw [hn]
  linarith

lemma kerS_psd : (kerMat F.k (xs F)).PosSemidef := F.k_posDef _ _

theorem trPsiS_ge :
    trFun (kerS_psd F).isHermitian Psi - 2 * rtrace F.Etr ≤ trPsiS F := by
  have hB : ((Vs F)ᴴ * Vs F).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (Vs F)
  have hE : (F.Etr.submatrix (eS F) (eS F)).PosSemidef := F.Etr_psd.submatrix _
  have hAB : (kerMat F.k (xs F) - (Vs F)ᴴ * Vs F).PosSemidef := by
    rw [gram_simple F, sub_sub_cancel]; exact hE
  have h := trFun_sub_le_of_psd_le (kerS_psd F) hB hAB (f := Psi) (Lf := 2) (by norm_num)
    (fun x y hx hy => psi_lipschitz x y hx hy)
  have htr : rtrace (kerMat F.k (xs F) - (Vs F)ᴴ * Vs F) ≤ rtrace F.Etr := by
    rw [gram_simple F, sub_sub_cancel]
    unfold rtrace
    simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag, submatrix_apply]
    rw [sum_eS F (fun i => F.Etr i i)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => F.Etr_psd.diag_nonneg
  have h2 := (abs_le.mp h).2
  unfold trPsiS
  have : trFun hB.isHermitian Psi = trFun (Matrix.isHermitian_conjTranspose_mul_self (Vs F)) Psi := rfl
  linarith

end FinalD
end ZetaS
end

section
open Matrix RHLinalg Finset

namespace ZetaS
namespace FinalD

open KHelp

lemma PhiM_three_ge {E : ℝ} (hE : 0 ≤ E) : E / 4 ≤ PhiM 3 E := by
  unfold PhiM
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3]
  split_ifs with h
  · linarith
  · have h' : (3 : ℝ) / 2 < E := by
      have h32 : (3 : ℝ) / (3 - 1) = 3 / 2 := by norm_num
      rw [h32] at h
      exact not_le.mp h
    set u := Real.sqrt ((3 - 1) * E / 3) with hu
    have hu2 : u ^ 2 = (3 - 1) * E / 3 := Real.sq_sqrt (by linarith)
    have hu1 : 1 ≤ u := by
      rw [hu, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith

lemma triple_block {k : ℝ → ℝ} (hpd : IsPosDefKernel k) (hk0 : k 0 = 1) (hke : ∀ t, k (-t) = k t)
    (y : Fin 3 → ℝ) :
    (k (y 0 - y 1) ^ 2 + k (y 1 - y 2) ^ 2 + k (y 0 - y 2) ^ 2) / 2
      ≤ trFun (hpd 3 y).isHermitian Psi := by
  have h := trPsi_ge_PhiM (hpd 3 y) (fun i => by simp [kerMat, hk0])
  have e10 : k (y 1 - y 0) = k (y 0 - y 1) := by rw [← hke]; congr 1; ring
  have e21 : k (y 2 - y 1) = k (y 1 - y 2) := by rw [← hke]; congr 1; ring
  have e20 : k (y 2 - y 0) = k (y 0 - y 2) := by rw [← hke]; congr 1; ring
  have hE : frobSq (kerMat k y - 1)
      = 2 * (k (y 0 - y 1) ^ 2 + k (y 1 - y 2) ^ 2 + k (y 0 - y 2) ^ 2) := by
    rw [frobSq_eq_sum]
    simp [Fin.sum_univ_three, kerMat, hk0, Matrix.one_apply, e10, e21, e20]
    ring
  have h2 := PhiM_three_ge (E := frobSq (kerMat k y - 1)) (by rw [hE]; positivity)
  rw [hE] at h h2
  linarith

theorem triples_energy {s : ℕ} {k : ℝ → ℝ} (hpd : IsPosDefKernel k) (hk0 : k 0 = 1)
    (hke : ∀ t, k (-t) = k t) (x : Fin s → ℝ) {n : ℕ} (t : Fin n → Fin 3 → Fin s)
    (hinj : Function.Injective (fun p : Fin n × Fin 3 => t p.1 p.2)) :
    ∑ i, (k (x (t i 0) - x (t i 1)) ^ 2 + k (x (t i 1) - x (t i 2)) ^ 2
        + k (x (t i 0) - x (t i 2)) ^ 2) / 2
      ≤ trFun (hpd s x).isHermitian Psi := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simpa using trFun_nonneg (hpd s x) (fun y _ => psi_nonneg y)
  · let e : ℕ → Fin 3 → Fin s := fun a => t ⟨a % n, Nat.mod_lt _ hn⟩
    have he : ∀ a (ha : a < n), e a = t ⟨a, ha⟩ := by
      intro a ha
      show t ⟨a % n, _⟩ = t ⟨a, ha⟩
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt ha)
    have hp := pinch_blocks (hpd s x) (Finset.range n) e
      (by
        intro a ha i j hij
        rw [he a (Finset.mem_range.mp ha)] at hij
        have := hinj (a₁ := (⟨a, Finset.mem_range.mp ha⟩, i)) (a₂ := (⟨a, Finset.mem_range.mp ha⟩, j)) hij
        exact (Prod.mk.inj this).2)
      (by
        intro a ha b hb i j hij
        rw [he a (Finset.mem_range.mp ha), he b (Finset.mem_range.mp hb)] at hij
        have := hinj (a₁ := (⟨a, Finset.mem_range.mp ha⟩, i)) (a₂ := (⟨b, Finset.mem_range.mp hb⟩, j)) hij
        exact Fin.mk.inj (Prod.mk.inj this).1)
      psi_convexOn (fun y _ => psi_nonneg y)
    refine le_trans ?_ hp
    rw [Finset.sum_range (fun a => trFun ((hpd s x).submatrix (e a)).isHermitian Psi)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := triple_block hpd hk0 hke (fun j => x (e i j))
    have hei : e i = t i := he i i.2
    have hsub : trFun ((hpd s x).submatrix (e (i : ℕ))).isHermitian Psi
        = trFun (hpd 3 (fun j => x (e i j))).isHermitian Psi := rfl
    rw [hsub]
    simpa [hei] using hb

end FinalD
end ZetaS
end

section
open Matrix RHLinalg Finset Filter Asymptotics Topology

namespace ZetaS
namespace FinalD

open K0aux KHelp

def TriplePacking (kψ : ℝ → ℝ) (b : ℝ) (M : ℕ) : Prop :=
  ∀ (Y : Finset ℝ) (a : ℝ), M ≤ Y.card → (∀ y ∈ Y, a ≤ y ∧ y ≤ a + 4 * Y.card) →
    ∃ (n : ℕ) (x : Fin n → Fin 3 → ℝ), (∀ i j, x i j ∈ Y) ∧
      Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) ∧
      b * Y.card ≤ (∑ i, (kψ (x i 0 - x i 1) ^ 2 + kψ (x i 1 - x i 2) ^ 2
        + kψ (x i 0 - x i 2) ^ 2)) / 4

lemma sq_ge_of_close {a c e : ℝ} (ha : |a| ≤ 1) (he : e ≤ 1) (h : |a - c| ≤ e) :
    c ^ 2 - 3 * e ≤ a ^ 2 := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp h
  have he0 : 0 ≤ e := (abs_nonneg _).trans h
  nlinarith [mul_nonneg he0 he0]

theorem energy_of_packing (F : ZeroFrame) {kψ : ℝ → ℝ} {b e : ℝ} {M : ℕ} (hp : TriplePacking kψ b M)
    (he1 : e ≤ 1) (hk : ∀ t, |F.k t - kψ t| ≤ e)
    (hM : M ≤ (Ssim F).card) (hΛ : F.Λ ≤ 4 * ((Ssim F).card : ℝ)) :
    (2 * b - 3 / 2 * e) * ((Ssim F).card : ℝ) ≤ trFun (kerS_psd F).isHermitian Psi := by
  classical
  set s := (Ssim F).card with hs
  let Y : Finset ℝ := (univ : Finset (Fin s)).image (xs F)
  have hY : Y.card = s := by
    rw [Finset.card_image_of_injective _ (xs_strictMono F).injective, Finset.card_univ, Fintype.card_fin]
  let a : ℝ := if h : 0 < s then xs F ⟨0, h⟩ else 0
  have hYa : ∀ y ∈ Y, a ≤ y ∧ y ≤ a + 4 * (Y.card : ℝ) := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hpos : 0 < s := j.pos
    have ha : a = xs F ⟨0, hpos⟩ := by simp [a, hpos]
    rw [ha, hY]
    constructor
    · exact (xs_strictMono F).monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
    · have := F.x_span (eS F ⟨0, hpos⟩) (eS F j)
      unfold xs
      linarith
  obtain ⟨n, x', hmem, hinj', hsum⟩ := hp Y a (by rw [hY]; exact hM) hYa
  rw [hY] at hsum
  choose t ht using fun i j => Finset.mem_image.mp (hmem i j)
  have hinj : Function.Injective (fun p : Fin n × Fin 3 => t p.1 p.2) := by
    intro p q hpq
    apply hinj'
    show x' p.1 p.2 = x' q.1 q.2
    rw [← (ht p.1 p.2).2, ← (ht q.1 q.2).2]
    exact congrArg (xs F) hpq
  have hE := triples_energy F.k_posDef F.k_zero F.k_even (xs F) t hinj
  have hn : 3 * (n : ℝ) ≤ s := by
    have h := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have : ((n * 3 : ℕ) : ℝ) ≤ s := by exact_mod_cast h
    push_cast at this
    linarith
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hk 0)
  have hterm : ∀ i : Fin n,
      (kψ (x' i 0 - x' i 1) ^ 2 + kψ (x' i 1 - x' i 2) ^ 2 + kψ (x' i 0 - x' i 2) ^ 2) / 2 - 9 / 2 * e
        ≤ (F.k (xs F (t i 0) - xs F (t i 1)) ^ 2 + F.k (xs F (t i 1) - xs F (t i 2)) ^ 2
            + F.k (xs F (t i 0) - xs F (t i 2)) ^ 2) / 2 := by
    intro i
    rw [(ht i 0).2, (ht i 1).2, (ht i 2).2]
    have h1 := sq_ge_of_close (kernel_abs_le_one F.k_posDef F.k_zero (x' i 0 - x' i 1)) he1 (hk _)
    have h2 := sq_ge_of_close (kernel_abs_le_one F.k_posDef F.k_zero (x' i 1 - x' i 2)) he1 (hk _)
    have h3 := sq_ge_of_close (kernel_abs_le_one F.k_posDef F.k_zero (x' i 0 - x' i 2)) he1 (hk _)
    linarith
  have hsumle := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div] at hsumle
  have hen : e * (3 * (n : ℝ)) ≤ e * s := mul_le_mul_of_nonneg_left hn he0
  have key : trFun (kerS_psd F).isHermitian Psi = trFun (F.k_posDef s (xs F)).isHermitian Psi := rfl
  rw [key]
  nlinarith [hsumle, hE, hsum, hen]

set_option maxHeartbeats 1000000 in

theorem frame_distinct {lam : ℝ} {N : ℝ → ℝ} {R : ℝ} {kψ : ℝ → ℝ} (Fm : FrameFamilyL lam N R kψ)
    (hR0 : 0 ≤ R) (hR : R ≤ 3 / 2) {b : ℝ} {M : ℕ} (hb : 0 < b) (hp : TriplePacking kψ b M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ((3 - R) / 2 + b * (2 - R) - ε) * N T ≤ ((Fm.F T).NdW : ℝ) := by
  classical
  set η : ℝ := min (1 / 100) (min b (2 * ε / (11 + 18 * b))) with hη
  have hη0 : 0 < η := by
    refine lt_min (by norm_num) (lt_min hb ?_)
    positivity
  have hη1 : η ≤ 1 / 100 := min_le_left _ _
  have hηb : η ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : (11 + 18 * b) * η ≤ 2 * ε := by
    have h : η ≤ 2 * ε / (11 + 18 * b) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : (0 : ℝ) < 11 + 18 * b := by positivity
    calc (11 + 18 * b) * η ≤ (11 + 18 * b) * (2 * ε / (11 + 18 * b)) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = 2 * ε := by field_simp
  obtain ⟨r, hr, hspan⟩ := Fm.span
  obtain ⟨e, he, hker⟩ := Fm.kernel
  have he' : ∀ᶠ T in atTop, e T ≤ η := by
    have := (tendsto_order.mp he).2 η hη0
    exact this.mono fun T h => h.le
  filter_upwards [Fm.N_nonneg, Fm.N_tendsto.eventually_ge_atTop (3 * (M : ℝ)), Fm.trace.def hη0,
    Fm.frob.def hη0, Fm.window.def hη0, Fm.defect.def hη0, hr.def hη0, hspan, hker, he']
    with T hN0 hNM htr hfr hw hdef hrT hΛ hk heT
  set F := Fm.F T with hF
  set s : ℝ := ((Ssim F).card : ℝ) with hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN0] at htr hfr hw hdef hrT
  have htr' := abs_le.mp htr
  have hfr' := abs_le.mp hfr
  have hw' := abs_le.mp hw
  have hdef' := abs_le.mp hdef
  have hr' := abs_le.mp hrT

  have hEtr : rtrace F.Etr ≤ η * N T := by
    have h1 : rtrace F.Etr = ∑ i, F.Etr i i := by simp [rtrace, Matrix.trace]
    have h2 : ∑ i, F.Etr i i ≤ ∑ i, (F.m i : ℝ) * F.delta i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hd : 0 ≤ F.Etr i i := F.Etr_psd.diag_nonneg
      have hm : (1 : ℝ) ≤ F.m i := by exact_mod_cast F.one_le_m i
      unfold ZeroFrame.delta
      nlinarith
    linarith [hdef'.2]
  have hK0 : 0 ≤ trFun (kerS_psd F).isHermitian Psi :=
    trFun_nonneg (kerS_psd F) (fun y _ => psi_nonneg y)
  have hPsi := trPsiS_ge F
  have hs1 := frame_s1_ge F
  have hNd := frame_two_Nd F
  have hηN : 0 ≤ η * N T := mul_nonneg hη0.le hN0

  have hsL : (2 - R) * N T - 9 * (η * N T) ≤ s := by
    linarith [hs1, htr'.1, hfr'.2, hw'.2, hPsi, hEtr, hK0]
  have hRN : 0 ≤ (3 / 2 - R) * N T := mul_nonneg (sub_nonneg.mpr hR) hN0
  have hη1N : 0 ≤ (1 / 100 - η) * N T := mul_nonneg (sub_nonneg.mpr hη1) hN0
  have hs3 : N T / 3 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith [div_nonneg hN0 (by norm_num : (0 : ℝ) ≤ 3)]
  have hM : M ≤ (Ssim F).card := by
    have hMr : (M : ℝ) ≤ s := by linarith
    rw [hs] at hMr
    exact_mod_cast hMr
  have hΛ4 : F.Λ ≤ 4 * s := by linarith [hr'.2]
  have he0 : 0 ≤ e T := (abs_nonneg _).trans (hk 0)
  have hen := energy_of_packing F hp (heT.trans (hη1.trans (by norm_num))) hk hM hΛ4
  have hA : (2 * b - 3 / 2 * η) * s ≤ (2 * b - 3 / 2 * e T) * s := by
    apply mul_le_mul_of_nonneg_right _ hs0
    linarith
  have hA0 : 0 ≤ 2 * b - 3 / 2 * η := by linarith
  have hAL : (2 * b - 3 / 2 * η) * ((2 - R) * N T - 9 * (η * N T)) ≤ (2 * b - 3 / 2 * η) * s :=
    mul_le_mul_of_nonneg_left hsL hA0
  have hprod : 2 * b * (2 - R) * N T - 18 * b * (η * N T) - 3 * (η * N T)
      ≤ (2 * b - 3 / 2 * η) * ((2 - R) * N T - 9 * (η * N T)) := by
    nlinarith [mul_nonneg hηN hR0, mul_nonneg hη0.le hηN]
  have hfin : (11 + 18 * b) * η * N T ≤ 2 * ε * N T := mul_le_mul_of_nonneg_right hηε hN0
  linarith [hNd, htr'.1, hfr'.2, hw'.2, hPsi, hEtr, hen, hA, hAL, hprod, hfin]

end FinalD
end ZetaS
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

end ProfileMoments
end ZetaS

end
end

section
noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped Matrix

namespace ZetaS
namespace KWinHelpers

open Zeta23 Zeta23.XiPrime ProfileMoments

lemma sum_sum_cos_sub {n : ℕ} (c a : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * Real.cos (a i - a j)
      = (∑ i, c i * Real.cos (a i)) ^ 2 + (∑ i, c i * Real.sin (a i)) ^ 2 := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]; ring

theorem isPosDefKernel_of_density {S : Set ℝ} (hS : MeasurableSet S) {g : ℝ → ℝ}
    (hg : IntegrableOn g S) (hg0 : ∀ u ∈ S, 0 ≤ g u) (κ : ℝ) :
    IsPosDefKernel (fun t => ∫ u in S, g u * Real.cos (κ * t * u)) := by
  intro n x
  have hint : ∀ s : ℝ, IntegrableOn (fun u => g u * Real.cos (s * u)) S := fun s =>
    Integrable.mono' hg.norm
      (hg.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun u : ℝ => Real.cos (s * u)).aestronglyMeasurable)
      (ae_of_all _ fun u => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [kerMat, Matrix.of_apply, star_trivial]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [show κ * (x j - x i) * u = -(κ * (x i - x j) * u) by ring, Real.cos_neg]
  · have e1 : ∀ u, g u * ((∑ i, c i * Real.cos (κ * x i * u)) ^ 2
          + (∑ i, c i * Real.sin (κ * x i * u)) ^ 2)
          = ∑ i, ∑ j, c i * c j * (g u * Real.cos (κ * (x i - x j) * u)) := by
      intro u
      rw [← sum_sum_cos_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show κ * (x i - x j) * u = κ * x i * u - κ * x j * u by ring]; ring
    have hq : star c ⬝ᵥ (kerMat (fun t => ∫ u in S, g u * Real.cos (κ * t * u)) x *ᵥ c)
        = ∫ u in S, g u * ((∑ i, c i * Real.cos (κ * x i * u)) ^ 2
          + (∑ i, c i * Real.sin (κ * x i * u)) ^ 2) := by
      simp_rw [e1]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint _).const_mul _))]
      simp only [dotProduct, Matrix.mulVec, kerMat, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => (hint _).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring
    rw [hq]
    exact setIntegral_nonneg hS fun u hu => mul_nonneg (hg0 u hu) (by positivity)

lemma VPhiR_eq_integral {v : ℝ → ℝ} (hc : Continuous v) (hv : Integrable (fun u => v u ^ 2)) (r : ℝ) :
    AdmWindow.VPhiR v r = ∫ u, v u ^ 2 * Real.cos (r * u) := by
  have hrot : ∀ u : ℝ, Complex.I * (r : ℂ) * (u : ℂ) = ((r * u : ℝ) : ℂ) * Complex.I := by
    intro u; push_cast; ring
  have hint : Integrable (fun u : ℝ =>
      (((v u) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) := by
    refine (hv.ofReal (𝕜 := ℂ)).norm.mono' ?_ (ae_of_all _ fun u => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, hrot u, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_rfl
  unfold AdmWindow.VPhiR AdmWindow.VPhi
  rw [paperFT_def, ← integral_re_C hint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [hrot u, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

def Nphi (v ϱ : ℝ → ℝ) (L w t : ℝ) : ℝ :=
  ∫ u, (mV v L u * Real.cos (2 * π / L * t * u)) * Taper.phi ϱ L w u ^ 2

def Npsi (v : ℝ → ℝ) (L t : ℝ) : ℝ :=
  ∫ u in Icc (-(L / 2)) (L / 2), mV v L u * Real.cos (2 * π / L * t * u)

variable {v ϱ : ℝ → ℝ} {L w : ℝ}

lemma abs_ge_of_not_mem {u : ℝ} (hu : u ∉ Icc (-(L / 2)) (L / 2)) : L / 2 ≤ |u| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hc | hc
  · have := neg_abs_le u; linarith
  · have := le_abs_self u; linarith

lemma phiM_continuous (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (phiM (fV v L) ϱ L w) := by
  unfold phiM fV
  exact (Real.continuous_sqrt.comp (continuous_const.max (hv.cont.comp (continuous_id.div_const L)))).mul
    (Taper.phi_continuous hϱ hw hwL)

lemma phiM_sq_integrable (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Integrable (fun u => phiM (fV v L) ϱ L w u ^ 2) := by
  refine ((phiM_continuous hv hϱ hw hwL).pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => ?_
  simp only [Pi.pow_apply, phiM, Taper.phi_eq_zero hϱ hw (abs_ge_of_not_mem hu), mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

lemma kWin_eq (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) (t : ℝ) :
    kWin (phiM (fV v L) ϱ L w) L t = Nphi v ϱ L w t / Nphi v ϱ L w 0 := by
  have hw0 : 0 < w := by linarith
  have hL : 0 < L := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  unfold kWin
  rw [VPhiR_eq_integral (phiM_continuous hv hϱ hw0 hwL') (phiM_sq_integrable hv hϱ hw0 hwL')]
  unfold Nphi
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [phiV_sq_eq hv hϱ hw0 hL u, show 2 * π * t / L * u = 2 * π / L * t * u by ring]; ring
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [phiV_sq_eq hv hϱ hw0 hL u]

lemma integral_psi_cos_eq (hv : CoreProfile v) (hL : 0 < L) (t : ℝ) :
    ∫ s in (-(1 / 2 : ℝ))..(1 / 2), v s * Real.cos (2 * π * t * s) = L⁻¹ * Npsi v L t := by
  have hs := integral_scale (g := fun s => v s * Real.cos (2 * π * t * s)) hL
  rw [show (-(1:ℝ) / 2) = -(1 / 2 : ℝ) by ring] at hs
  have h1 : Npsi v L t = L * ∫ s in (-(1 / 2 : ℝ))..(1 / 2), v s * Real.cos (2 * π * t * s) := by
    unfold Npsi
    rw [setIntegral_congr_fun measurableSet_Icc (fun u hu => by
        show mV v L u * Real.cos (2 * π / L * t * u) = v (u / L) * Real.cos (2 * π * t * (u / L))
        rw [mV_core hv hL hu, show 2 * π / L * t * u = 2 * π * t * (u / L) by ring]),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(L / 2) ≤ L / 2)]
    exact hs
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

lemma integral_psi_eq (hv : CoreProfile v) (hL : 0 < L) :
    ∫ s in (-(1 / 2 : ℝ))..(1 / 2), v s = L⁻¹ * Npsi v L 0 := by
  rw [← integral_psi_cos_eq hv hL 0]
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]

lemma kPsi_eq (hv : CoreProfile v) (hL : 0 < L) (t : ℝ) :
    kPsi v t = Npsi v L t / Npsi v L 0 := by
  unfold kPsi
  rw [integral_psi_cos_eq hv hL t, integral_psi_eq hv hL]
  exact mul_div_mul_left _ _ (inv_ne_zero hL.ne')

lemma Nphi_Npsi_close (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) (t : ℝ) :
    |Nphi v ϱ L w t - Npsi v L t| ≤ 2 * w := by
  have hw0 : 0 < w := by linarith
  have hL : 0 < L := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  exact edge_estimate (h := fun u => mV v L u * Real.cos (2 * π / L * t * u))
    (p := fun u => Taper.phi ϱ L w u ^ 2) hL hw0 hwL'
    (fun u => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_mV_le_one u) (abs_nonneg _) (abs_cos_le_one _))
    (fun u => sq_nonneg _)
    (fun u => by
      calc Taper.phi ϱ L w u ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 2
        _ = 1 := one_pow 2)
    (fun u hu => by show Taper.phi ϱ L w u ^ 2 = 1; rw [Taper.phi_eq_one hϱ hw0 hu, one_pow])
    (fun u hu => by show Taper.phi ϱ L w u ^ 2 = 0; rw [Taper.phi_eq_zero hϱ hw0 hu, zero_pow two_ne_zero])
    ((Taper.phi_continuous hϱ hw0 hwL').pow 2) ((mV_continuous hv).mul (by fun_prop))

lemma Npsi_abs_le (hv : CoreProfile v) (t : ℝ) : |Npsi v L t| ≤ Npsi v L 0 := by
  unfold Npsi
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((mV_continuous hv).integrableOn_Icc) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mV_nonneg u)]
  exact mul_le_of_le_one_right (mV_nonneg u) (abs_cos_le_one _)

lemma Nphi_eq_set (hϱ : TaperProfile ϱ) (hw : 0 < w) (t : ℝ) :
    Nphi v ϱ L w t = ∫ u in Icc (-(L / 2)) (L / 2),
      (mV v L u * Real.cos (2 * π / L * t * u)) * Taper.phi ϱ L w u ^ 2 := by
  unfold Nphi
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  rw [Taper.phi_eq_zero hϱ hw (abs_ge_of_not_mem hu)]; ring

lemma alg_close {x1 x2 D1 D2 L w : ℝ} (hL : 0 < L) (hD1 : L / 4 ≤ D1) (hD2 : 0 < D2)
    (h12 : |x1 - x2| ≤ 2 * w) (hD : |D1 - D2| ≤ 2 * w) (hx2 : |x2| ≤ D2) :
    |x1 / D1 - x2 / D2| ≤ 16 * w / L := by
  have hD1p : 0 < D1 := by linarith
  have hw0 : 0 ≤ w := by linarith [abs_nonneg (x1 - x2)]
  have hD' : |D2 - D1| ≤ 2 * w := by rwa [abs_sub_comm]
  have e : x1 / D1 - x2 / D2 = ((x1 - x2) * D2 + x2 * (D2 - D1)) / (D1 * D2) := by
    field_simp; ring
  have hDD : 0 < D1 * D2 := mul_pos hD1p hD2
  rw [e, abs_div, abs_of_pos hDD, div_le_iff₀ hDD]
  have h1 : |(x1 - x2) * D2 + x2 * (D2 - D1)| ≤ 4 * w * D2 := by
    calc |(x1 - x2) * D2 + x2 * (D2 - D1)| ≤ |(x1 - x2) * D2| + |x2 * (D2 - D1)| := abs_add_le _ _
      _ = |x1 - x2| * D2 + |x2| * |D2 - D1| := by rw [abs_mul, abs_mul, abs_of_pos hD2]
      _ ≤ 2 * w * D2 + D2 * (2 * w) := by gcongr
      _ = 4 * w * D2 := by ring
  have h2 : 4 * w ≤ 16 * w / L * D1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]; nlinarith
  calc |(x1 - x2) * D2 + x2 * (D2 - D1)| ≤ 4 * w * D2 := h1
    _ ≤ 16 * w / L * D1 * D2 := by gcongr
    _ = 16 * w / L * (D1 * D2) := by ring

lemma norms_bounds (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L)
    (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), v s) :
    L / 2 < Npsi v L 0 ∧ L / 4 ≤ Nphi v ϱ L w 0 := by
  have hL : 0 < L := by linarith
  have h0 := integral_psi_eq hv hL
  have hN : Npsi v L 0 = L * ∫ s in (-(1 / 2 : ℝ))..(1 / 2), v s := by
    rw [h0, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have h2 : L / 2 < Npsi v L 0 := by rw [hN]; nlinarith
  refine ⟨h2, ?_⟩
  have hc := Nphi_Npsi_close hv hϱ hw hwL 0
  linarith [(abs_le.mp hc).1]

theorem kWin_close_at (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L)
    (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), v s) (t : ℝ) :
    |kWin (phiM (fV v L) ϱ L w) L t - kPsi v t| ≤ 16 * w / L := by
  have hL : 0 < L := by linarith
  obtain ⟨h2, h4⟩ := norms_bounds hv hϱ hw hwL ha
  rw [kWin_eq hv hϱ hw hwL, kPsi_eq hv hL]
  exact alg_close hL h4 (by linarith) (Nphi_Npsi_close hv hϱ hw hwL t)
    (Nphi_Npsi_close hv hϱ hw hwL 0) (Npsi_abs_le hv t)

theorem kWin_dominated_at (hv : CoreProfile v) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L)
    (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), v s) :
    IsPosDefKernel (fun t => (1 + 8 * w / L) * kPsi v t - kWin (phiM (fV v L) ϱ L w) L t) := by
  have hw0 : 0 < w := by linarith
  have hL : 0 < L := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  obtain ⟨h2, h4⟩ := norms_bounds hv hϱ hw hwL ha
  set D1 := Nphi v ϱ L w 0 with hD1
  set D2 := Npsi v L 0 with hD2
  have hD1p : 0 < D1 := by linarith
  have hD2p : 0 < D2 := by linarith
  set e := 8 * w / L with he
  set g : ℝ → ℝ := fun u => mV v L u * ((1 + e) / D2 - Taper.phi ϱ L w u ^ 2 / D1) with hg

  have hdom : 1 / D1 ≤ (1 + e) / D2 := by
    have hc := Nphi_Npsi_close hv hϱ hw hwL 0
    have h8 : 2 * w ≤ e * D1 := by
      rw [he, div_mul_eq_mul_div, le_div_iff₀ hL]; nlinarith
    rw [← hD1, ← hD2] at hc
    rw [div_le_div_iff₀ hD1p hD2p]
    have hx : (1 + e) * D1 = D1 + e * D1 := by ring
    linarith [(abs_le.mp hc).1]
  have hg0 : ∀ u ∈ Icc (-(L / 2)) (L / 2), 0 ≤ g u := by
    intro u _
    refine mul_nonneg (mV_nonneg u) (sub_nonneg.mpr ?_)
    have hp1 : Taper.phi ϱ L w u ^ 2 ≤ 1 := by
      calc Taper.phi ϱ L w u ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 2
        _ = 1 := one_pow 2
    calc Taper.phi ϱ L w u ^ 2 / D1 ≤ 1 / D1 := div_le_div_of_nonneg_right hp1 hD1p.le
      _ ≤ (1 + e) / D2 := hdom
  have hgc : Continuous g := by
    rw [hg]
    exact (mV_continuous hv).mul (continuous_const.sub
      (((Taper.phi_continuous hϱ hw0 hwL').pow 2).div_const _))
  have hpd := isPosDefKernel_of_density measurableSet_Icc hgc.integrableOn_Icc hg0 (2 * π / L)
  have hfun : (fun t => (1 + e) * kPsi v t - kWin (phiM (fV v L) ϱ L w) L t)
      = fun t => ∫ u in Icc (-(L / 2)) (L / 2), g u * Real.cos (2 * π / L * t * u) := by
    funext t
    have hi1 : IntegrableOn (fun u => mV v L u * Real.cos (2 * π / L * t * u)) (Icc (-(L / 2)) (L / 2)) :=
      ((mV_continuous hv).mul (by fun_prop)).integrableOn_Icc
    have hi2 : IntegrableOn (fun u => (mV v L u * Real.cos (2 * π / L * t * u)) * Taper.phi ϱ L w u ^ 2)
        (Icc (-(L / 2)) (L / 2)) :=
      (((mV_continuous hv).mul (by fun_prop)).mul ((Taper.phi_continuous hϱ hw0 hwL').pow 2)).integrableOn_Icc
    have hsplit : (fun u => g u * Real.cos (2 * π / L * t * u))
        = fun u => (1 + e) / D2 * (mV v L u * Real.cos (2 * π / L * t * u))
          - D1⁻¹ * ((mV v L u * Real.cos (2 * π / L * t * u)) * Taper.phi ϱ L w u ^ 2) := by
      funext u; simp only [hg]; ring
    rw [hsplit, integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      kWin_eq hv hϱ hw hwL, kPsi_eq hv hL, ← hD1, ← hD2, Nphi_eq_set hϱ hw0 t]
    unfold Npsi
    ring
  rw [hfun]
  exact hpd

end KWinHelpers
end ZetaS

end
end

section
open Filter Topology

namespace ZetaS

theorem kWin_close {P : Zeta23.Params} (hP : P.Valid) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hcore : ∀ s, |s| ≤ 1 / 2 → 0 ≤ ψ s ∧ ψ s ≤ 1) (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ T in atTop, ∀ t, |kWin (P.phiV ψ T) (P.L T) t - kPsi ψ t| ≤ e T := by
  have hv : ProfileMoments.CoreProfile ψ := ⟨hcont, fun s hs => (hcore s hs).1, fun s hs => (hcore s hs).2⟩
  have hl : Tendsto Zeta23.l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hL : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
  refine ⟨fun T => 16 * P.w / P.L T, tendsto_const_nhds.div_atTop hL, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (8 * P.w)] with T hT t
  rw [ProfileMoments.phiV_eq_phiM]
  exact KWinHelpers.kWin_close_at hv hP.taper hP.one_le_w hT ha t

end ZetaS
end

section
open Filter Topology

namespace ZetaS

theorem kWin_dominated {P : Zeta23.Params} (hP : P.Valid) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hcore : ∀ s, |s| ≤ 1 / 2 → 0 ≤ ψ s ∧ ψ s ≤ 1) (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ T in atTop, IsPosDefKernel (fun t => (1 + e T) * kPsi ψ t - kWin (P.phiV ψ T) (P.L T) t) := by
  have hv : ProfileMoments.CoreProfile ψ := ⟨hcont, fun s hs => (hcore s hs).1, fun s hs => (hcore s hs).2⟩
  have hl : Tendsto Zeta23.l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hL : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
  refine ⟨fun T => 8 * P.w / P.L T, tendsto_const_nhds.div_atTop hL, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (8 * P.w)] with T hT
  rw [ProfileMoments.phiV_eq_phiM]
  exact KWinHelpers.kWin_dominated_at hv hP.taper hP.one_le_w hT ha

end ZetaS
end

section
noncomputable section

open Filter Asymptotics Real Set MeasureTheory Topology

namespace ZetaS
namespace Z6

open Zeta23 Zeta23.XiPrime ProfileMoments KWinHelpers

lemma sum_mult_le_N (Z : ZeroConfig) (t : ℝ) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, ρ ∈ Z.window t (t + 1)) :
    ∑ ρ ∈ s, (Z.mult ρ : ℝ) ≤ Z.N t (t + 1) := by
  classical
  have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
  unfold ZeroConfig.N
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : s ⊆ hfin.toFinset := fun x hx => (Set.Finite.mem_toFinset _).mpr (hs x hx)
  have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
  exact_mod_cast h

lemma count_le (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (a : ℝ) (K : ℕ) (s : Finset ℂ) (hs : ∀ ρ ∈ s, ρ ∈ Z.carrier ∧ a < ρ.im ∧ ρ.im ≤ a + K) :
    ∑ ρ ∈ s, (Z.mult ρ : ℝ) ≤ K * (A₀ * Real.log (|a| + K + 3)) := by
  classical
  apply Tail.sum_mult_le_of_windows s Z.mult (fun ρ => ⌈ρ.im - a⌉₊ - 1) K
  · intro ρ hρ
    obtain ⟨_, h1, h2⟩ := hs ρ hρ
    have hc : ⌈ρ.im - a⌉₊ ≤ K := Nat.ceil_le.mpr (by linarith)
    have hc1 : 1 ≤ ⌈ρ.im - a⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    show ⌈ρ.im - a⌉₊ - 1 < K
    omega
  · intro j hj
    refine (sum_mult_le_N Z (a + j) _ fun ρ hρ => ?_).trans ((hloc (a + j)).trans ?_)
    · simp only [Finset.mem_filter] at hρ
      obtain ⟨hρs, hρj⟩ := hρ
      obtain ⟨hc, h1, h2⟩ := hs ρ hρs
      have hc1 : 1 ≤ ⌈ρ.im - a⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
      have hceq : ⌈ρ.im - a⌉₊ = j + 1 := by omega
      have h3 := (Nat.ceil_eq_iff (by omega : j + 1 ≠ 0)).mp hceq
      have h4 : (j : ℝ) < ρ.im - a ∧ ρ.im - a ≤ (j : ℝ) + 1 := by
        simpa using h3
      exact ⟨hc, by linarith [h4.1], by linarith [h4.2]⟩
    · apply mul_le_mul_of_nonneg_left _ hA₀
      apply Real.log_le_log (by positivity)
      have hj' : |a + (j : ℝ)| ≤ |a| + j := by
        calc |a + (j : ℝ)| ≤ |a| + |(j : ℝ)| := abs_add_le _ _
          _ = |a| + j := by rw [Nat.abs_cast]
      have hjK : (j : ℝ) ≤ K := by exact_mod_cast hj.le
      linarith

lemma uR_sq_hasSum {v : ℝ → ℝ} {L w c : ℝ} (hW : AdmWindow v L w c) (hD : 0 < ∫ u, v u ^ 2)
    (T γ : ℝ) : HasSum (fun k : ℤ => uR v L T γ k ^ 2) 1 := by
  have h := hW.hasSum_vHatR_mul T γ γ
  rw [sub_self, hW.VPhiR_zero] at h
  have hLD : 0 < L * ∫ u, v u ^ 2 := mul_pos hW.L_pos hD
  have hav : AdmWindow.av v L * L = ∫ u, v u ^ 2 := by
    unfold AdmWindow.av; field_simp [hW.L_pos.ne']
  rw [hav] at h
  have h2 := h.div_const (L * ∫ u, v u ^ 2)
  rw [div_self hLD.ne'] at h2
  have hfun : (fun k : ℤ => uR v L T γ k ^ 2) = fun k : ℤ =>
      AdmWindow.vHatR v (γ - (T + k * (2 * π / L))) * AdmWindow.vHatR v (γ - (T + k * (2 * π / L)))
        / (L * ∫ u, v u ^ 2) := by
    funext k
    unfold uR
    rw [div_pow, Real.sq_sqrt hLD.le, sq]
  rw [hfun]
  exact h2

lemma deltaW_nonneg (v : ℝ → ℝ) (L T : ℝ) (d : ℕ) (γ : ℝ) : 0 ≤ deltaW v L T d γ :=
  tsum_nonneg fun _ => sq_nonneg _

lemma deltaW_le_one {v : ℝ → ℝ} {L w c : ℝ} (hW : AdmWindow v L w c) (hD : 0 < ∫ u, v u ^ 2)
    (T : ℝ) (d : ℕ) (γ : ℝ) : deltaW v L T d γ ≤ 1 := by
  unfold deltaW
  refine Real.tsum_le_of_sum_le (fun k => sq_nonneg _) fun s => ?_
  have h := uR_sq_hasSum hW hD T γ
  classical
  calc ∑ k ∈ s, uR v L T γ k.1 ^ 2
      = ∑ k ∈ s.image Subtype.val, uR v L T γ k ^ 2 :=
        (Finset.sum_image (f := fun k : ℤ => uR v L T γ k ^ 2) (fun x _ y _ hxy => Subtype.ext hxy)).symm
    _ ≤ 1 := sum_le_hasSum _ (fun k _ => sq_nonneg _) h

lemma uR_sq_le {v : ℝ → ℝ} {L w c κ : ℝ} (hW : AdmWindow v L w c) (hκ : 0 < κ)
    (hD : κ * L ≤ ∫ u, v u ^ 2)
    (T γ : ℝ) (k : ℤ) {ξ : ℝ} (hξ : 0 < ξ) (hk : ξ ≤ |γ - (T + k * (2 * π / L))|) :
    uR v L T γ k ^ 2 ≤ (c / w) ^ 2 / (κ * L ^ 2) * (ξ ^ 4)⁻¹ := by
  have hL := hW.L_pos
  have hκL : 0 < κ * L := mul_pos hκ hL
  have hLD : 0 < L * ∫ u, v u ^ 2 := mul_pos hL (by linarith)
  set r := γ - (T + k * (2 * π / L)) with hr
  unfold uR
  rw [← hr, div_pow, Real.sq_sqrt hLD.le]
  have h1 := hW.abs_vHatR_mul_sq_le r
  have hr2 : ξ ^ 2 ≤ r ^ 2 := by rw [← sq_abs r]; exact pow_le_pow_left₀ hξ.le hk 2
  have hv2 : AdmWindow.vHatR v r ^ 2 * ξ ^ 4 ≤ (c / w) ^ 2 := by
    have h3 : |AdmWindow.vHatR v r| * ξ ^ 2 ≤ c / w :=
      le_trans (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)) h1
    have h0 : 0 ≤ |AdmWindow.vHatR v r| * ξ ^ 2 := by positivity
    calc AdmWindow.vHatR v r ^ 2 * ξ ^ 4 = (|AdmWindow.vHatR v r| * ξ ^ 2) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
      _ ≤ (c / w) ^ 2 := pow_le_pow_left₀ h0 h3 2
  have hLI : κ * L ^ 2 ≤ L * ∫ u, v u ^ 2 := by nlinarith
  have hξ4 : 0 < ξ ^ 4 := by positivity
  rw [div_le_iff₀ hLD]
  have h5 : AdmWindow.vHatR v r ^ 2 ≤ (c / w) ^ 2 * (ξ ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hξ4]; exact hv2
  have h6 : 0 ≤ (c / w) ^ 2 / (κ * L ^ 2) * (ξ ^ 4)⁻¹ := by positivity
  calc AdmWindow.vHatR v r ^ 2 ≤ (c / w) ^ 2 * (ξ ^ 4)⁻¹ := h5
    _ = (c / w) ^ 2 / (κ * L ^ 2) * (ξ ^ 4)⁻¹ * (κ * L ^ 2) := by field_simp
    _ ≤ (c / w) ^ 2 / (κ * L ^ 2) * (ξ ^ 4)⁻¹ * (L * ∫ u, v u ^ 2) :=
        mul_le_mul_of_nonneg_left hLI h6

lemma side_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (j : ι → ℕ) (hj : Set.InjOn j s)
    {B D h : ℝ} (hB : 0 ≤ B) (hD : 0 < D) (hh : 0 < h)
    (hf : ∀ i ∈ s, f i ≤ B * ((D + j i * h) ^ 4)⁻¹) :
    ∑ i ∈ s, f i ≤ B * ((D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h)) := by
  classical
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, B * ((D + j i * h) ^ 4)⁻¹ := Finset.sum_le_sum hf
    _ = B * ∑ n ∈ s.image j, ((D + n * h) ^ 4)⁻¹ := by
        rw [Finset.sum_image hj, Finset.mul_sum]
    _ ≤ B * ∑ n ∈ Finset.range ((s.image j).sup id + 1), ((D + n * h) ^ 4)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hB
        · intro n hn
          rw [Finset.mem_range]
          have := Finset.le_sup (f := id) hn
          simp only [id] at this
          omega
        · intro n _ _; positivity
    _ ≤ B * ((D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h)) :=
        mul_le_mul_of_nonneg_left (Tail.sum_inv_pow_four_le hD hh _) hB

lemma deltaW_le_bulk {v : ℝ → ℝ} {L w c κ : ℝ} (hW : AdmWindow v L w c) (hκ : 0 < κ)
    (hDv : κ * L ≤ ∫ u, v u ^ 2)
    (T : ℝ) (d : ℕ) (γ D : ℝ) (hD : 0 < D)
    (hlo : ∀ k : ℤ, k < 0 → D + ((-k - 1).toNat : ℝ) * (2 * π / L) ≤ |γ - (T + k * (2 * π / L))|)
    (hhi : ∀ k : ℤ, (d : ℤ) ≤ k → D + ((k - d).toNat : ℝ) * (2 * π / L) ≤ |γ - (T + k * (2 * π / L))|) :
    deltaW v L T d γ ≤ 2 * ((c / w) ^ 2 / (κ * L ^ 2) * ((D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L)))) := by
  classical
  have hL := hW.L_pos
  have hh : 0 < 2 * π / L := by positivity
  set B := (c / w) ^ 2 / (κ * L ^ 2) with hBdef
  have hB : 0 ≤ B := by positivity
  unfold deltaW
  refine Real.tsum_le_of_sum_le (fun k => sq_nonneg _) fun s => ?_
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k : offGrid d => k.1 < 0)]
  have hpos : ∀ n : ℕ, 0 < D + n * (2 * π / L) := fun n => by positivity
  have hlo' : ∑ k ∈ s.filter (fun k : offGrid d => k.1 < 0), uR v L T γ k.1 ^ 2
      ≤ B * ((D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L))) := by
    refine side_sum_le _ _ (fun k : offGrid d => (-k.1 - 1).toNat) ?_ hB hD hh ?_
    · intro k hk k' hk' he
      simp only [Finset.mem_coe, Finset.mem_filter] at hk hk'
      have h1 : ((-k.1 - 1).toNat : ℤ) = -k.1 - 1 := Int.toNat_of_nonneg (by omega)
      have h2 : ((-k'.1 - 1).toNat : ℤ) = -k'.1 - 1 := Int.toNat_of_nonneg (by omega)
      simp only at he
      apply Subtype.ext
      omega
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact uR_sq_le hW hκ hDv T γ k.1 (hpos _) (hlo k.1 hk.2)
  have hhi' : ∑ k ∈ s.filter (fun k : offGrid d => ¬ k.1 < 0), uR v L T γ k.1 ^ 2
      ≤ B * ((D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L))) := by
    refine side_sum_le _ _ (fun k : offGrid d => (k.1 - d).toNat) ?_ hB hD hh ?_
    · intro k hk k' hk' he
      simp only [Finset.mem_coe, Finset.mem_filter] at hk hk'
      have hk1 : (d : ℤ) ≤ k.1 := by rcases k.2 with h | h <;> omega
      have hk1' : (d : ℤ) ≤ k'.1 := by rcases k'.2 with h | h <;> omega
      have h1 : ((k.1 - d).toNat : ℤ) = k.1 - d := Int.toNat_of_nonneg (by omega)
      have h2 : ((k'.1 - d).toNat : ℤ) = k'.1 - d := Int.toNat_of_nonneg (by omega)
      simp only at he
      apply Subtype.ext
      omega
    · intro k hk
      simp only [Finset.mem_filter] at hk
      have hk1 : (d : ℤ) ≤ k.1 := by rcases k.2 with h | h <;> omega
      exact uR_sq_le hW hκ hDv T γ k.1 (hpos _) (hhi k.1 hk1)
  linarith

lemma toNat_cast_real (n : ℤ) (hn : 0 ≤ n) : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
  have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
  rw [← this]; push_cast; rfl

lemma d_mul_h_gt {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    T - 2 * π / L < (⌊L * T / (2 * π)⌋₊ : ℝ) * (2 * π / L) := by
  have h1 := Nat.lt_floor_add_one (L * T / (2 * π))
  have hh : 0 < 2 * π / L := by positivity
  have : L * T / (2 * π) * (2 * π / L) = T := by field_simp
  nlinarith

end Z6
end ZetaS

end
end

section
open Filter Asymptotics

namespace ZetaS

namespace Z6

open Zeta23 MeasureTheory Real

lemma phiV_scaled_sq (P : Params) (ψ : ℝ → ℝ) (T : ℝ) (hL : 0 < P.L T) (s : ℝ) :
    P.phiV ψ T (P.L T * s) ^ 2 = max 0 (ψ s) * P.ϱ (P.L T * (1 / 2 - |s|) / P.w) ^ 2 := by
  unfold Params.phiV Params.phi
  rw [mul_pow, Real.sq_sqrt (le_max_left _ _), mul_div_cancel_left₀ s hL.ne', abs_mul, abs_of_pos hL,
    show (P.L T / 2 - P.L T * |s|) / P.w = P.L T * (1 / 2 - |s|) / P.w by ring]

lemma ramp_sq_mono {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) {L₀ L w : ℝ} (hw : 0 < w) (hL₀ : 0 ≤ L₀)
    (hLL : L₀ ≤ L) (s : ℝ) :
    ϱ (L₀ * (1 / 2 - |s|) / w) ^ 2 ≤ ϱ (L * (1 / 2 - |s|) / w) ^ 2 := by
  rcases le_or_gt 0 (1 / 2 - |s|) with h | h
  · have hmono : L₀ * (1 / 2 - |s|) / w ≤ L * (1 / 2 - |s|) / w :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLL h) hw.le
    exact pow_le_pow_left₀ (hϱ.nonneg _) (hϱ.monotone hmono) 2
  · have h0 : L₀ * (1 / 2 - |s|) / w ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hL₀ h.le) hw.le
    rw [hϱ.eq_zero _ h0, zero_pow two_ne_zero]
    exact sq_nonneg _

lemma a_eq (P : Params) (ψ : ℝ → ℝ) (T : ℝ) (hL : 0 < P.L T) :
    (P.L T)⁻¹ * ∫ u, P.phiV ψ T u ^ 2 = ∫ s, P.phiV ψ T (P.L T * s) ^ 2 := by
  have h := Measure.integral_comp_mul_left (fun u => P.phiV ψ T u ^ 2) (P.L T)
  rw [h, abs_of_pos (inv_pos.mpr hL), smul_eq_mul]

lemma L_mono {P : Params} (hP : P.Valid) {T₀ T : ℝ} (hT₀ : 0 < T₀) (h : T₀ ≤ T) : P.L T₀ ≤ P.L T := by
  unfold Params.L l
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h (by positivity))) hP.lam_pos.le

lemma a_mono {P : Params} (hP : P.Valid) {ψ : ℝ → ℝ} {c : ℝ}
    (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV ψ T) (P.L T) P.w c)
    {T₀ T : ℝ} (h8 : 8 * P.w ≤ P.L T₀) (hLL : P.L T₀ ≤ P.L T) :
    (P.L T₀)⁻¹ * ∫ u, P.phiV ψ T₀ u ^ 2 ≤ (P.L T)⁻¹ * ∫ u, P.phiV ψ T u ^ 2 := by
  have hw := hP.one_le_w
  have hL0 : 0 < P.L T₀ := by linarith
  have hL : 0 < P.L T := by linarith
  have h8' : 8 * P.w ≤ P.L T := h8.trans hLL
  rw [a_eq P ψ T₀ hL0, a_eq P ψ T hL]
  have hi : ∀ T', 8 * P.w ≤ P.L T' → Integrable (fun s => P.phiV ψ T' (P.L T' * s) ^ 2) := by
    intro T' h
    have hW := hadm T' h
    exact (hW.integrable_pow (n := 2) (by norm_num)).comp_mul_left' hW.L_pos.ne'
  refine integral_mono (hi T₀ h8) (hi T h8') fun s => ?_
  simp only
  rw [phiV_scaled_sq P ψ T₀ hL0, phiV_scaled_sq P ψ T hL]
  exact mul_le_mul_of_nonneg_left (ramp_sq_mono hP.taper (by linarith) hL0.le hLL s) (le_max_left _ _)

lemma deltaW_eq_zero_of {v : ℝ → ℝ} {L T : ℝ} {d : ℕ} (h : ∫ u, v u ^ 2 = 0) (γ : ℝ) :
    deltaW v L T d γ = 0 := by
  unfold deltaW uR
  simp [h]

end Z6

end ZetaS
end

section
noncomputable section

open scoped BigOperators
open Matrix

namespace ZetaS

namespace ZeroSide

variable {v : ℝ → ℝ} {L w c : ℝ}

theorem hasSum_uR_mul (hW : Zeta23.AdmWindow v L w c) (T γ γ' : ℝ) :
    HasSum (fun k : ℤ => uR v L T γ k * uR v L T γ' k) (kWin v L ((γ - γ') * L / (2 * Real.pi))) := by
  have hL : 0 < L := hW.L_pos
  have hL0 : L ≠ 0 := hL.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hI : 0 ≤ ∫ u, v u ^ 2 := MeasureTheory.integral_nonneg fun u => sq_nonneg _
  have hD : 0 ≤ L * ∫ u, v u ^ 2 := mul_nonneg hL.le hI
  have h := (hW.hasSum_vHatR_mul T γ γ').div_const (L * ∫ u, v u ^ 2)
  have hfun : (fun k : ℤ => uR v L T γ k * uR v L T γ' k) = fun k : ℤ =>
      Zeta23.AdmWindow.vHatR v (γ - (T + k * (2 * Real.pi / L))) *
        Zeta23.AdmWindow.vHatR v (γ' - (T + k * (2 * Real.pi / L))) / (L * ∫ u, v u ^ 2) := by
    funext k
    simp only [uR]
    rw [div_mul_div_comm, Real.mul_self_sqrt hD]
  have e : kWin v L ((γ - γ') * L / (2 * Real.pi))
      = L * Zeta23.AdmWindow.VPhiR v (γ - γ') / (L * ∫ u, v u ^ 2) := by
    unfold kWin
    rw [show 2 * Real.pi * ((γ - γ') * L / (2 * Real.pi)) / L = γ - γ' by field_simp]
    rw [mul_div_mul_left _ _ hL0]
  rw [hfun, e]
  exact h

theorem sum_fin_add_tsum_offGrid {f : ℤ → ℝ} (hf : Summable f) (d : ℕ) :
    ∑ k : Fin d, f ((k : ℕ) : ℤ) + ∑' k : offGrid d, f k.1 = ∑' k, f k := by
  set s : Finset ℤ := (Finset.range d).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩ with hs
  have h1 : ∑ k : Fin d, f ((k : ℕ) : ℤ) = ∑ x ∈ s, f x := by
    rw [hs, Finset.sum_map]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ => f (n : ℤ)) d
  have hmem : ∀ x : ℤ, (x < 0 ∨ (d : ℤ) ≤ x) ↔ x ∈ ((s : Set ℤ)ᶜ) := by
    intro x
    simp only [hs, Set.mem_compl_iff, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Function.Embedding.coeFn_mk, not_exists, not_and]
    constructor
    · rintro h n hn rfl
      omega
    · intro h
      by_contra h'
      exact h x.toNat (by omega) (by omega)
  have h2 : ∑' k : offGrid d, f k.1 = ∑' x : ↑((s : Set ℤ)ᶜ), f x :=
    (Equiv.subtypeEquivRight hmem).tsum_eq (fun x : ↑((s : Set ℤ)ᶜ) => f x)
  rw [h1, h2]
  exact hf.sum_add_tsum_compl

theorem posSemidef_of_hasSum {ι : Type*} {n : ℕ} (u : Fin n → ι → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, HasSum (fun k => u i k * u j k) (M i j)) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial]
    refine (hM j i).unique ?_
    simpa only [mul_comm] using hM i j
  · intro x
    simp only [star_trivial]
    have h : HasSum (fun k => ∑ i, ∑ j, x i * (u i k * u j k) * x j) (∑ i, ∑ j, x i * M i j * x j) := by
      refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
      exact ((hM i j).mul_left (x i)).mul_right (x j)
    have hs : HasSum (fun k => (∑ i, x i * u i k) ^ 2) (x ⬝ᵥ (M *ᵥ x)) := by
      convert h using 1
      · funext k
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    exact hs.nonneg fun k => sq_nonneg _

theorem vHat_conj (hW : Zeta23.AdmWindow v L w c) (z : ℂ) :
    Zeta23.AdmWindow.vHat v ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Zeta23.AdmWindow.vHat v z) := by
  unfold Zeta23.AdmWindow.vHat
  rw [Zeta23.Taper.conj_paperFT_ofReal, Zeta23.Taper.paperFT_neg_of_even hW.even]

theorem uC_ofReal (hW : Zeta23.AdmWindow v L w c) (T γ : ℝ) (k : ℤ) :
    uC v L T (γ : ℂ) k = (uR v L T γ k : ℂ) := by
  have h := hW.vHat_ofReal' (γ - (T + k * (2 * Real.pi / L)))
  push_cast at h
  rw [uC, uR, h, Complex.ofReal_div]

theorem kWin_zero (hW : Zeta23.AdmWindow v L w c) (hv : ∫ u, v u ^ 2 ≠ 0) : kWin v L 0 = 1 := by
  have hL0 : L ≠ 0 := hW.L_pos.ne'
  simp only [kWin, mul_zero, zero_div]
  rw [hW.VPhiR_zero, Zeta23.AdmWindow.av]
  field_simp

theorem kWin_even (hW : Zeta23.AdmWindow v L w c) (t : ℝ) : kWin v L (-t) = kWin v L t := by
  simp only [kWin]
  rw [show 2 * Real.pi * -t / L = -(2 * Real.pi * t / L) by ring, hW.VPhiR_even]

theorem gram_eq_matrix (hW : Zeta23.AdmWindow v L w c) (T : ℝ) (d : ℕ) {n : ℕ} (γ : Fin n → ℝ) :
    (Matrix.of fun (k : Fin d) (i : Fin n) => uR v L T (γ i) (k : ℕ))ᵀ *
        (Matrix.of fun (k : Fin d) (i : Fin n) => uR v L T (γ i) (k : ℕ))
      = kerMat (kWin v L) (fun i => γ i * L / (2 * Real.pi))
        - Matrix.of fun i j => ∑' k : offGrid d, uR v L T (γ i) k.1 * uR v L T (γ j) k.1 := by
  ext i j
  have h := hasSum_uR_mul hW T (γ i) (γ j)
  have hs := sum_fin_add_tsum_offGrid h.summable d
  rw [h.tsum_eq] at hs
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply, kerMat]
  rw [show γ i * L / (2 * Real.pi) - γ j * L / (2 * Real.pi) = (γ i - γ j) * L / (2 * Real.pi) by ring]
  linarith

theorem offGrid_diag (T : ℝ) (d : ℕ) (γ : ℝ) :
    ∑' k : offGrid d, uR v L T γ k.1 * uR v L T γ k.1 = deltaW v L T d γ := by
  simp only [deltaW, sq]

end ZeroSide

end ZetaS

end
end

section
namespace ZetaS

theorem kWin_isPosDefKernel {v : ℝ → ℝ} {L w c : ℝ} (hW : Zeta23.AdmWindow v L w c) :
    IsPosDefKernel (kWin v L) := by
  intro n x
  have hL0 : L ≠ 0 := hW.L_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ZeroSide.posSemidef_of_hasSum (fun i (k : ℤ) => uR v L 0 (2 * Real.pi * x i / L) k) _
    fun i j => ?_
  have h := ZeroSide.hasSum_uR_mul hW 0 (2 * Real.pi * x i / L) (2 * Real.pi * x j / L)
  have e : (2 * Real.pi * x i / L - 2 * Real.pi * x j / L) * L / (2 * Real.pi) = x i - x j := by
    field_simp
  rw [e] at h
  simpa only [kerMat, Matrix.of_apply] using h

theorem kWin_posDef_fix {v : ℝ → ℝ} {L w c : ℝ} (hW : Zeta23.AdmWindow v L w c)
    (hv : ∫ u, v u ^ 2 ≠ 0) :
    IsPosDefKernel (kWin v L) ∧ kWin v L 0 = 1 ∧ ∀ t, kWin v L (-t) = kWin v L t :=
  ⟨kWin_isPosDefKernel hW, ZeroSide.kWin_zero hW hv, ZeroSide.kWin_even hW⟩

end ZetaS
end

section
namespace ZetaS

theorem offGrid_psd {v : ℝ → ℝ} {L w c : ℝ} (hW : Zeta23.AdmWindow v L w c) (T : ℝ) (d : ℕ)
    {n : ℕ} (γ : Fin n → ℝ) :
    (Matrix.of fun i j => ∑' k : offGrid d, uR v L T (γ i) k.1 * uR v L T (γ j) k.1).PosSemidef := by
  refine ZeroSide.posSemidef_of_hasSum (fun i (k : offGrid d) => uR v L T (γ i) k.1) _ fun i j => ?_
  have h := ZeroSide.hasSum_uR_mul hW T (γ i) (γ j)
  have hsub : Summable (fun k : offGrid d => uR v L T (γ i) k.1 * uR v L T (γ j) k.1) :=
    h.summable.subtype (fun k : ℤ => k < 0 ∨ (d : ℤ) ≤ k)
  simpa only [Matrix.of_apply] using hsub.hasSum

end ZetaS
end

section
noncomputable section

namespace ZetaS
namespace Z9

theorem onLine_enum (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2) :
    ∃ γ : Fin S.card → ℝ, StrictMono γ ∧
      ∃ e : Fin S.card ≃ S, ∀ i, (e i : ℂ) = (1 / 2 : ℂ) + (γ i : ℂ) * Complex.I := by
  classical
  have hinj : Set.InjOn Complex.im S := by
    intro a ha b hb hab
    apply Complex.ext
    · rw [hS a ha, hS b hb]
    · exact hab
  have hcard : (S.image Complex.im).card = S.card := Finset.card_image_of_injOn hinj
  set γ : Fin S.card → ℝ := fun i => (S.image Complex.im).orderEmbOfFin hcard i with hγ
  have hmem : ∀ i, ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I) ∈ S := by
    intro i
    have h := (S.image Complex.im).orderEmbOfFin_mem hcard i
    obtain ⟨ρ, hρ, hρi⟩ := Finset.mem_image.mp h
    have : ρ = (1 / 2 : ℂ) + (γ i : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hS ρ hρ]
      · simp [hγ, hρi]
    rw [← this]; exact hρ
  have hsm : StrictMono γ := ((S.image Complex.im).orderEmbOfFin hcard).strictMono
  refine ⟨γ, hsm, ?_⟩
  let f : Fin S.card → S := fun i => ⟨_, hmem i⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => hsm.injective ?_, by simp⟩
    have := congrArg (fun z : S => (z : ℂ).im) hij
    simpa [f] using this
  exact ⟨Equiv.ofBijective f hf, fun i => rfl⟩

end Z9
end ZetaS

end
end

section
namespace ZetaS

theorem uC_conj {v : ℝ → ℝ} {L w c : ℝ} (hW : Zeta23.AdmWindow v L w c) (T : ℝ) (γ : ℂ) (k : ℤ) :
    uC v L T ((starRingEnd ℂ) γ) k = (starRingEnd ℂ) (uC v L T γ k) := by
  simp only [uC]
  rw [map_div₀, Complex.conj_ofReal, ← ZeroSide.vHat_conj hW]
  congr 2
  simp [map_sub, map_add, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]

end ZetaS
end

section
open RHLinalg

namespace ZetaS

private lemma negIndex_psd_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : negIndex hA.isHermitian = 0 := by
  unfold negIndex
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact not_lt.mpr (hA.eigenvalues_nonneg i)

theorem pairBlock_inertia {n : Type*} [Fintype n] [DecidableEq n] (x y : n → ℝ)
    (h : (Matrix.vecMulVec x x - Matrix.vecMulVec y y).IsHermitian) :
    posIndex h ≤ 1 ∧ negIndex h ≤ 1 := by
  have hx : (Matrix.vecMulVec x x).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star x
  have hy : (Matrix.vecMulVec y y).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star y
  have hsum : Matrix.vecMulVec x x - Matrix.vecMulVec y y
      = Matrix.vecMulVec x x + -Matrix.vecMulVec y y := sub_eq_add_neg _ _
  have hxy := hx.isHermitian.add hy.isHermitian.neg

  have hp : posIndex h ≤ 1 := by
    rw [posIndex_congr hsum h hxy]
    refine (posIndex_add_le hx.isHermitian hy.isHermitian.neg).trans ?_
    have h1 : posIndex hx.isHermitian ≤ 1 := by
      rw [posIndex_eq_rank_of_posSemidef hx]; exact Matrix.rank_vecMulVec_le _ _
    have h2 : posIndex hy.isHermitian.neg = 0 := by
      rw [← negIndex_eq_posIndex_neg hy.isHermitian]; exact negIndex_psd_eq_zero hy
    omega

  have hn : negIndex h ≤ 1 := by
    rw [negIndex_eq_posIndex_neg, posIndex_congr (congrArg Neg.neg hsum) h.neg hxy.neg,
      ← negIndex_eq_posIndex_neg hxy]
    refine (negIndex_add_le hx.isHermitian hy.isHermitian.neg).trans ?_
    have h1 : negIndex hx.isHermitian = 0 := negIndex_psd_eq_zero hx
    have h2 : negIndex hy.isHermitian.neg ≤ 1 := by
      rw [negIndex_eq_posIndex_neg, posIndex_congr (neg_neg _) _ hy.isHermitian,
        posIndex_eq_rank_of_posSemidef hy]
      exact Matrix.rank_vecMulVec_le _ _
    omega
  exact ⟨hp, hn⟩

end ZetaS
end

section
noncomputable section

open RHLinalg Matrix

namespace ZetaS
namespace Z9

def offBlock {d : ℕ} (A : Finset ℂ) (c : ℂ → ℝ) (x y : ℂ → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ ρ ∈ A, c ρ • (vecMulVec (x ρ) (x ρ) - vecMulVec (y ρ) (y ρ))

lemma term_eq {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (x y : Fin d → ℝ) :
    c • (vecMulVec x x - vecMulVec y y)
      = vecMulVec (Real.sqrt c • x) (Real.sqrt c • x) - vecMulVec (Real.sqrt c • y) (Real.sqrt c • y) := by
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  conv_lhs => rw [← hs]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma term_herm {d : ℕ} (x y : Fin d → ℝ) : (vecMulVec x x - vecMulVec y y).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp [vecMulVec_apply, mul_comm]

lemma offBlock_herm {d : ℕ} (A : Finset ℂ) (c : ℂ → ℝ) (x y : ℂ → Fin d → ℝ) :
    (offBlock A c x y).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp [offBlock, Matrix.sum_apply, vecMulVec_apply, mul_comm]

lemma idx_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : posIndex hA = posIndex hB ∧ negIndex hA = negIndex hB := by
  subst h; exact ⟨rfl, rfl⟩

lemma zero_index {d : ℕ} (h : (0 : Matrix (Fin d) (Fin d) ℝ).IsHermitian) :
    posIndex h = 0 ∧ negIndex h = 0 := by
  constructor
  · exact Nat.le_zero.mp ((Zeta23.ZeroSide.posIndex_le_rank h).trans (Matrix.rank_zero).le)
  · rw [negIndex_eq_posIndex_neg]
    have hr : (-(0 : Matrix (Fin d) (Fin d) ℝ)).rank = 0 := by rw [neg_zero, Matrix.rank_zero]
    exact Nat.le_zero.mp ((Zeta23.ZeroSide.posIndex_le_rank _).trans hr.le)

theorem offBlock_inertia {d : ℕ} (A : Finset ℂ) (c : ℂ → ℝ) (hc : ∀ ρ ∈ A, 0 ≤ c ρ) (x y : ℂ → Fin d → ℝ) :
    posIndex (offBlock_herm A c x y) ≤ A.card ∧ negIndex (offBlock_herm A c x y) ≤ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h0 : offBlock (∅ : Finset ℂ) c x y = 0 := by simp [offBlock]
    have := zero_index (h0 ▸ offBlock_herm ∅ c x y)
    rw [Finset.card_empty]
    constructor
    · rw [(idx_congr h0 (offBlock_herm ∅ c x y) (h0 ▸ offBlock_herm ∅ c x y)).1]; omega
    · rw [(idx_congr h0 (offBlock_herm ∅ c x y) (h0 ▸ offBlock_herm ∅ c x y)).2]; omega
  | insert ρ A hρ ih =>
    have hcA : ∀ σ ∈ A, 0 ≤ c σ := fun σ hσ => hc σ (Finset.mem_insert_of_mem hσ)
    obtain ⟨ih1, ih2⟩ := ih hcA
    have hsplit : offBlock (insert ρ A) c x y
        = c ρ • (vecMulVec (x ρ) (x ρ) - vecMulVec (y ρ) (y ρ)) + offBlock A c x y := by
      simp [offBlock, Finset.sum_insert hρ]
    have ht := term_herm (Real.sqrt (c ρ) • x ρ) (Real.sqrt (c ρ) • y ρ)
    have hte : c ρ • (vecMulVec (x ρ) (x ρ) - vecMulVec (y ρ) (y ρ))
        = vecMulVec (Real.sqrt (c ρ) • x ρ) (Real.sqrt (c ρ) • x ρ)
          - vecMulVec (Real.sqrt (c ρ) • y ρ) (Real.sqrt (c ρ) • y ρ) :=
      term_eq (hc ρ (Finset.mem_insert_self ρ A)) (x ρ) (y ρ)
    obtain ⟨p1, n1⟩ := pairBlock_inertia (Real.sqrt (c ρ) • x ρ) (Real.sqrt (c ρ) • y ρ) ht
    have hsum : offBlock (insert ρ A) c x y
        = (vecMulVec (Real.sqrt (c ρ) • x ρ) (Real.sqrt (c ρ) • x ρ)
          - vecMulVec (Real.sqrt (c ρ) • y ρ) (Real.sqrt (c ρ) • y ρ)) + offBlock A c x y := by
      rw [hsplit, hte]
    have hH := ht.add (offBlock_herm A c x y)
    rw [Finset.card_insert_of_notMem hρ]
    constructor
    · rw [(idx_congr hsum (offBlock_herm _ c x y) hH).1]
      have := posIndex_add_le ht (offBlock_herm A c x y)
      omega
    · rw [(idx_congr hsum (offBlock_herm _ c x y) hH).2]
      have := negIndex_add_le ht (offBlock_herm A c x y)
      omega

end Z9
end ZetaS

end
end

section
noncomputable section

open Filter Asymptotics

namespace ZetaS
namespace Z9

open Zeta23

abbrev lo (T : ℝ) : ℝ := T - Real.sqrt T
abbrev hi (T : ℝ) : ℝ := 2 * T + Real.sqrt T

structure FrameSpec (Z : ZeroConfig) (P : Params) (ψ : ℝ → ℝ) (T : ℝ) (F : ZeroFrame) : Prop where
  k_eq : F.k = kWin (P.phiV ψ T) (P.L T)
  tr_eq : RHLinalg.rtrace F.Gt = RHLinalg.rtrace ((P.atV ψ T).hat T (Z.Az (P.atV ψ T) T))
  frob_eq : RHLinalg.frobSq F.Gt = RHLinalg.frobSq ((P.atV ψ T).hat T (Z.Az (P.atV ψ T) T))
  Nw_eq : F.Nw = Z.NIprime T
  Λ_eq : F.Λ = (T + 2 * Real.sqrt T) * P.L T / (2 * Real.pi)
  defect_eq : ∑ i, (F.m i : ℝ) * F.delta i
      = ∑ᶠ ρ ∈ Z.window (lo T) (hi T) ∩ {ρ : ℂ | ρ.re = 1 / 2},
          (Z.mult ρ : ℝ) * deltaW (P.phiV ψ T) (P.L T) T (P.d T) ρ.im
  NsW_eq : F.NsW = Z.Ns (lo T) (hi T)

  sEq1_eq : F.sEq 1 = Z.N0s (lo T) (hi T)
  NdW_eq : F.NdW = Z.Nd (lo T) (hi T)
  NscW_eq : (F.NscW : ℝ) = (Z.N0 (lo T) (hi T) : ℝ) + Z.Ns (lo T) (hi T) - Z.N0s (lo T) (hi T)

end Z9
end ZetaS

end
end

section
noncomputable section

open Matrix

namespace ZetaS
namespace Z9

open Zeta23

def uvec (P : Params) (ψ : ℝ → ℝ) (T : ℝ) (ρ : ℂ) : Fin (P.d T) → ℂ :=
  fun k => uC (P.phiV ψ T) (P.L T) T (gammaOf ρ) ((k : ℕ) : ℤ)

theorem hatAz_decomp (Z : ZeroConfig) {P : Params} (hP : P.Valid) {ψ : ℝ → ℝ} (heven : ∀ s, ψ (-s) = ψ s)
    {c : ℝ} {T : ℝ} (hW : AdmWindow (P.phiV ψ T) (P.L T) P.w c) :
    (P.atV ψ T).hat T (Z.Az (P.atV ψ T) T)
      = ∑ ρ ∈ (ZeroSide.ZI Z T).filter (fun ρ => ρ.re = 1 / 2),
            (Z.mult ρ : ℂ) • vecMulVec (uvec P ψ T ρ) (uvec P ψ T ρ)
        + toC (offBlock ((ZeroSide.ZI Z T).filter (fun ρ => 1 / 2 < ρ.re)) (fun ρ => 2 * (Z.mult ρ : ℝ))
            (fun ρ k => (uvec P ψ T ρ k).re) (fun ρ k => (uvec P ψ T ρ k).im)) := by
  classical
  have hL0 : 0 < P.L T := hW.L_pos
  have hD0 : 0 ≤ P.L T * ∫ u, P.phiV ψ T u ^ 2 :=
    mul_nonneg hL0.le (MeasureTheory.integral_nonneg fun u => sq_nonneg _)
  have hc : (P.atV ψ T).a T * (P.atV ψ T).L T ^ 2 = P.L T * ∫ u, P.phiV ψ T u ^ 2 := by
    rw [Params.atV_a T hP heven]
    show AdmWindow.av (P.phiV ψ T) (P.L T) * P.L T ^ 2 = _
    simp only [AdmWindow.av]; field_simp
  have huu : ∀ z w : ℂ,
      (AdmWindow.vHat (P.phiV ψ T) z / ((Real.sqrt (P.L T * ∫ u, P.phiV ψ T u ^ 2) : ℝ) : ℂ)) *
        (AdmWindow.vHat (P.phiV ψ T) w / ((Real.sqrt (P.L T * ∫ u, P.phiV ψ T u ^ 2) : ℝ) : ℂ))
      = (((P.L T * ∫ u, P.phiV ψ T u ^ 2)⁻¹ : ℝ) : ℂ) *
          (AdmWindow.vHat (P.phiV ψ T) z * AdmWindow.vHat (P.phiV ψ T) w) := by
    intro z w
    rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hD0, div_eq_inv_mul, Complex.ofReal_inv]
  set S := (ZeroSide.ZI Z T).filter (fun ρ => ρ.re = 1 / 2) with hS
  set A := (ZeroSide.ZI Z T).filter (fun ρ => 1 / 2 < ρ.re) with hA
  set B := (ZeroSide.ZI Z T).filter (fun ρ => ρ.re < 1 / 2) with hB
  refine Matrix.ext fun (k : Fin (P.d T)) (l : Fin (P.d T)) => ?_
  set f : ℂ → ℂ := fun ρ => (Z.mult ρ : ℂ) * (uvec P ψ T ρ k * uvec P ψ T ρ l) with hf
  have hLHS : (P.atV ψ T).hat T (Z.Az (P.atV ψ T) T) k l = ∑ ρ ∈ ZeroSide.ZI Z T, f ρ := by
    rw [ZeroSide.hat_eq]
    show ((((P.atV ψ T).a T * (P.atV ψ T).L T ^ 2)⁻¹ : ℝ) : ℂ) * Z.Az (P.atV ψ T) T k l = _
    rw [hc]
    change _ * ∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand (P.atV ψ T) T k l ρ = _
    rw [finsum_mem_eq_finite_toFinset_sum _ (ZeroSide.ZIprime_finite Z T), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [hf, ZeroConfig.Gsummand, uvec, uC, Params.atV_phiHat T hP heven, XiPrime.atV_tau_eq]
    rw [huu]; push_cast; ring
  have hsplit : ∑ ρ ∈ ZeroSide.ZI Z T, f ρ = ∑ ρ ∈ S, f ρ + ∑ ρ ∈ A, f ρ + ∑ ρ ∈ B, f ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not (ZeroSide.ZI Z T) (fun ρ => ρ.re = 1 / 2),
      ← Finset.sum_filter_add_sum_filter_not ((ZeroSide.ZI Z T).filter (fun ρ => ¬ ρ.re = 1 / 2))
        (fun ρ => 1 / 2 < ρ.re), Finset.filter_filter, Finset.filter_filter, add_assoc]
    congr 2
    · refine Finset.sum_congr (Finset.filter_congr fun ρ _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by linarith, h⟩
    · refine Finset.sum_congr (Finset.filter_congr fun ρ _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨h1, h2⟩; push Not at h2; exact lt_of_le_of_ne h2 h1
      · intro h; exact ⟨by linarith, by linarith⟩
  have hrefl : ∑ ρ ∈ B, f ρ = ∑ ρ ∈ A, f (reflect ρ) := by
    refine Finset.sum_nbij' reflect reflect ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [hA, hB, Finset.mem_filter] at hρ ⊢
      exact ⟨ZeroSide.reflect_mem_ZI Z T hρ.1, by rw [ZeroSide.reflect_re]; linarith⟩
    · intro ρ hρ
      simp only [hA, hB, Finset.mem_filter] at hρ ⊢
      exact ⟨ZeroSide.reflect_mem_ZI Z T hρ.1, by rw [ZeroSide.reflect_re]; linarith⟩
    · intro ρ _; exact ZeroSide.reflect_reflect ρ
    · intro ρ _; exact ZeroSide.reflect_reflect ρ
    · intro ρ _; rw [ZeroSide.reflect_reflect]
  have hpair : ∀ ρ ∈ A, f ρ + f (reflect ρ) = (((2 * (Z.mult ρ : ℝ)) *
      ((uvec P ψ T ρ k).re * (uvec P ψ T ρ l).re - (uvec P ψ T ρ k).im * (uvec P ψ T ρ l).im) : ℝ) : ℂ) := by
    intro ρ hρ
    have hcar : ρ ∈ Z.carrier :=
      ZeroSide.mem_carrier_of_mem_ZI Z T (Finset.mem_filter.mp hρ).1
    have hm : Z.mult (reflect ρ) = Z.mult ρ := Z.mult_reflect ρ hcar
    have hu : ∀ j, uvec P ψ T (reflect ρ) j = (starRingEnd ℂ) (uvec P ψ T ρ j) := by
      intro j; simp only [uvec]; rw [ZeroSide.gammaOf_reflect, uC_conj hW]
    show (Z.mult ρ : ℂ) * (uvec P ψ T ρ k * uvec P ψ T ρ l)
        + (Z.mult (reflect ρ) : ℂ) * (uvec P ψ T (reflect ρ) k * uvec P ψ T (reflect ρ) l) = _
    rw [hm, hu k, hu l]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [hLHS, hsplit, hrefl, add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpair]
  rw [Matrix.add_apply]
  congr 1
  · simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hf]
  · simp only [toC, offBlock, Matrix.map_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, Complex.ofReal_sum]

end Z9
end ZetaS

end
end

section
noncomputable section

open Matrix RHLinalg

namespace ZetaS
namespace Z9

open Zeta23

def dummyFrame : ZeroFrame where
  d := 0
  n := 0
  m := Fin.elim0
  one_le_m := fun i => i.elim0
  x := Fin.elim0
  x_mono := fun i => i.elim0
  U := 0
  k := fun _ => 1
  k_zero := rfl
  k_even := fun _ => rfl
  k_posDef := fun n x => by
    refine ZeroSide.posSemidef_of_hasSum (fun (_ : Fin n) (_ : Unit) => (1 : ℝ)) _ fun i j => ?_
    simpa [kerMat] using hasSum_fintype (fun (_ : Unit) => (1 : ℝ) * 1)
  Etr := 0
  Etr_psd := PosSemidef.zero
  gram_eq := by ext i; exact i.elim0
  Qoff := 0
  Qoff_herm := isHermitian_zero
  p := 0
  p1 := 0
  p1_le := le_rfl
  nplus_off := (posIndex_le_card _).trans_eq (by simp)
  nminus_off := by
    rw [negIndex_eq_posIndex_neg]; exact (posIndex_le_card _).trans_eq (by simp)
  Noff := 0
  Noff_ge := le_rfl
  Λ := 0
  Λ_nonneg := le_rfl
  x_span := fun i => i.elim0

variable (Z : ZeroConfig) {P : Params} (ψ : ℝ → ℝ) (T : ℝ)

abbrev Son : Finset ℂ := (ZeroSide.ZI Z T).filter (fun ρ => ρ.re = 1 / 2)
abbrev Aoff : Finset ℂ := (ZeroSide.ZI Z T).filter (fun ρ => 1 / 2 < ρ.re)

lemma Son_re (ρ : ℂ) (h : ρ ∈ Son Z T) : ρ.re = 1 / 2 := (Finset.mem_filter.mp h).2

def gOn : Fin (Son Z T).card → ℝ := Classical.choose (onLine_enum (Son Z T) (Son_re Z T))
lemma gOn_mono : StrictMono (gOn Z T) := (Classical.choose_spec (onLine_enum (Son Z T) (Son_re Z T))).1
def eOn : Fin (Son Z T).card ≃ Son Z T :=
  Classical.choose (Classical.choose_spec (onLine_enum (Son Z T) (Son_re Z T))).2
lemma eOn_eq (i : Fin (Son Z T).card) : (eOn Z T i : ℂ) = (1 / 2 : ℂ) + (gOn Z T i : ℂ) * Complex.I :=
  Classical.choose_spec (Classical.choose_spec (onLine_enum (Son Z T) (Son_re Z T))).2 i

lemma eOn_mem_ZIprime (i : Fin (Son Z T).card) : (eOn Z T i : ℂ) ∈ Z.ZIprime T :=
  (ZeroSide.mem_ZI Z T).mp (Finset.mem_filter.mp (eOn Z T i).2).1

lemma eOn_im (i : Fin (Son Z T).card) : (eOn Z T i : ℂ).im = gOn Z T i := by
  rw [eOn_eq]; simp

lemma gOn_mem (i : Fin (Son Z T).card) :
    T - Real.sqrt T < gOn Z T i ∧ gOn Z T i ≤ 2 * T + Real.sqrt T := by
  have h := (ZeroSide.mem_ZIprime_iff Z T).mp (eOn_mem_ZIprime Z T i)
  rw [eOn_im] at h
  exact ⟨h.2.1, h.2.2⟩

def frameAt (hP : P.Valid) (heven : ∀ s, ψ (-s) = ψ s) {c : ℝ}
    (hW : AdmWindow (P.phiV ψ T) (P.L T) P.w c) (hv : (∫ u, P.phiV ψ T u ^ 2) ≠ 0) (hT : 0 < T) :
    ZeroFrame where
  d := P.d T
  n := (Son Z T).card
  m := fun i => Z.mult (eOn Z T i)
  one_le_m := fun i => Z.one_le_mult _ (ZeroSide.mem_carrier_of_mem_ZI Z T (Finset.mem_filter.mp (eOn Z T i).2).1)
  x := fun i => gOn Z T i * P.L T / (2 * Real.pi)
  x_mono := fun i j hij => by
    have := gOn_mono Z T hij
    have hL := hW.L_pos
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this hL) (by positivity)
  U := Matrix.of fun (k : Fin (P.d T)) (i : Fin (Son Z T).card) => uR (P.phiV ψ T) (P.L T) T (gOn Z T i) (k : ℕ)
  k := kWin (P.phiV ψ T) (P.L T)
  k_zero := (kWin_posDef_fix hW hv).2.1
  k_even := (kWin_posDef_fix hW hv).2.2
  k_posDef := (kWin_posDef_fix hW hv).1
  Etr := Matrix.of fun i j => ∑' k : offGrid (P.d T),
    uR (P.phiV ψ T) (P.L T) T (gOn Z T i) k.1 * uR (P.phiV ψ T) (P.L T) T (gOn Z T j) k.1
  Etr_psd := offGrid_psd hW T (P.d T) (gOn Z T)
  gram_eq := ZeroSide.gram_eq_matrix hW T (P.d T) (gOn Z T)
  Qoff := offBlock (Aoff Z T) (fun ρ => 2 * (Z.mult ρ : ℝ))
    (fun ρ k => (uvec P ψ T ρ k).re) (fun ρ k => (uvec P ψ T ρ k).im)
  Qoff_herm := offBlock_herm _ _ _ _
  p := (Aoff Z T).card
  p1 := ((Aoff Z T).filter (fun ρ => Z.mult ρ = 1)).card
  p1_le := Finset.card_filter_le _ _
  nplus_off := (offBlock_inertia _ _ (fun ρ _ => by positivity) _ _).1
  nminus_off := (offBlock_inertia _ _ (fun ρ _ => by positivity) _ _).2
  Noff := 2 * ∑ ρ ∈ Aoff Z T, Z.mult ρ
  Noff_ge := by
    classical
    have hsplit := Finset.sum_filter_add_sum_filter_not (Aoff Z T) (fun ρ => Z.mult ρ = 1) Z.mult
    have hcard := Finset.card_filter_add_card_filter_not (s := Aoff Z T) (fun ρ => Z.mult ρ = 1)
    have h1 : ((Aoff Z T).filter (fun ρ => Z.mult ρ = 1)).card
        ≤ ∑ ρ ∈ (Aoff Z T).filter (fun ρ => Z.mult ρ = 1), Z.mult ρ := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun ρ hρ => (Finset.mem_filter.mp hρ).2.ge
    have h2 : 2 * ((Aoff Z T).filter (fun ρ => ¬ Z.mult ρ = 1)).card
        ≤ ∑ ρ ∈ (Aoff Z T).filter (fun ρ => ¬ Z.mult ρ = 1), Z.mult ρ := by
      rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hne := (Finset.mem_filter.mp hρ).2
      have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
      have h1 := Z.one_le_mult ρ (ZeroSide.mem_carrier_of_mem_ZI Z T hA)
      omega
    omega
  Λ := (T + 2 * Real.sqrt T) * P.L T / (2 * Real.pi)
  Λ_nonneg := by have := hW.L_pos; have := Real.sqrt_nonneg T; positivity
  x_span := fun i j => by
    have hi := gOn_mem Z T i
    have hj := gOn_mem Z T j
    have hL := hW.L_pos
    rw [← sub_div, ← sub_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hL.le

end Z9
end ZetaS

end
end

section
noncomputable section

open Matrix RHLinalg

namespace ZetaS
namespace Z9

open Zeta23

variable (Z : ZeroConfig) {P : Params} (ψ : ℝ → ℝ) (T : ℝ) (hP : P.Valid) (heven : ∀ s, ψ (-s) = ψ s) {c : ℝ}
  (hW : AdmWindow (P.phiV ψ T) (P.L T) P.w c) (hv : (∫ u, P.phiV ψ T u ^ 2) ≠ 0) (hT : 0 < T)

omit hP heven in

lemma sum_ZI_split {M : Type*} [AddCommMonoid M] (g : ℂ → M) :
    ∑ ρ ∈ ZeroSide.ZI Z T, g ρ = ∑ ρ ∈ Son Z T, g ρ + ∑ ρ ∈ Aoff Z T, g ρ + ∑ ρ ∈ Aoff Z T, g (reflect ρ) := by
  classical
  have hrefl : ∑ ρ ∈ (ZeroSide.ZI Z T).filter (fun ρ => ρ.re < 1 / 2), g ρ
      = ∑ ρ ∈ Aoff Z T, g (reflect ρ) := by
    refine Finset.sum_nbij' reflect reflect ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [Finset.mem_filter] at hρ ⊢
      exact ⟨ZeroSide.reflect_mem_ZI Z T hρ.1, by rw [ZeroSide.reflect_re]; linarith⟩
    · intro ρ hρ
      simp only [Finset.mem_filter] at hρ ⊢
      exact ⟨ZeroSide.reflect_mem_ZI Z T hρ.1, by rw [ZeroSide.reflect_re]; linarith⟩
    · intro ρ _; exact ZeroSide.reflect_reflect ρ
    · intro ρ _; exact ZeroSide.reflect_reflect ρ
    · intro ρ _; rw [ZeroSide.reflect_reflect]
  rw [← hrefl, ← Finset.sum_filter_add_sum_filter_not (ZeroSide.ZI Z T) (fun ρ => ρ.re = 1 / 2),
    ← Finset.sum_filter_add_sum_filter_not ((ZeroSide.ZI Z T).filter (fun ρ => ¬ ρ.re = 1 / 2))
      (fun ρ => 1 / 2 < ρ.re), Finset.filter_filter, Finset.filter_filter, add_assoc]
  congr 2
  · refine Finset.sum_congr (Finset.filter_congr fun ρ _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by linarith, h⟩
  · refine Finset.sum_congr (Finset.filter_congr fun ρ _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨h1, h2⟩; push Not at h2; exact lt_of_le_of_ne h2 h1
    · intro h; exact ⟨by linarith, by linarith⟩

omit hP heven in
lemma window_eq_ZI : Z.window (lo T) (hi T) = ↑(ZeroSide.ZI Z T) := (ZeroSide.coe_ZI Z T).symm

omit hP heven in
lemma mult_reflect_of_mem {ρ : ℂ} (h : ρ ∈ Aoff Z T) : Z.mult (reflect ρ) = Z.mult ρ :=
  Z.mult_reflect ρ (ZeroSide.mem_carrier_of_mem_ZI Z T (Finset.mem_filter.mp h).1)

omit hP heven in

lemma sum_Son {M : Type*} [AddCommMonoid M] (g : ℂ → M) :
    ∑ ρ ∈ Son Z T, g ρ = ∑ i, g (eOn Z T i) := by
  rw [← Finset.sum_coe_sort (Son Z T), ← Equiv.sum_comp (eOn Z T)]

theorem frameAt_counts :
    (frameAt Z ψ T hP heven hW hv hT).Nw = Z.NIprime T ∧
    (frameAt Z ψ T hP heven hW hv hT).NsW = Z.Ns (lo T) (hi T) ∧
    (frameAt Z ψ T hP heven hW hv hT).sEq 1 = Z.N0s (lo T) (hi T) ∧
    (frameAt Z ψ T hP heven hW hv hT).NdW = Z.Nd (lo T) (hi T) ∧
    ((frameAt Z ψ T hP heven hW hv hT).NscW : ℝ)
      = (Z.N0 (lo T) (hi T) : ℝ) + Z.Ns (lo T) (hi T) - Z.N0s (lo T) (hi T) := by
  classical
  have hw := window_eq_ZI Z T

  have eN : Z.NIprime T = ∑ ρ ∈ ZeroSide.ZI Z T, Z.mult ρ := by
    show ∑ᶠ ρ ∈ Z.window (lo T) (hi T), Z.mult ρ = _
    rw [hw, finsum_mem_coe_finset]
  have ecard : ∀ p : ℂ → Prop, ∀ [DecidablePred p], (Z.window (lo T) (hi T) ∩ {ρ | p ρ}).ncard
      = ∑ ρ ∈ ZeroSide.ZI Z T, if p ρ then 1 else 0 := by
    intro p _
    rw [hw, show (↑(ZeroSide.ZI Z T) : Set ℂ) ∩ {ρ | p ρ} = ↑((ZeroSide.ZI Z T).filter p) by ext; simp,
      Set.ncard_coe_finset, Finset.card_filter]
  have eNs : Z.Ns (lo T) (hi T) = ∑ ρ ∈ ZeroSide.ZI Z T, if Z.mult ρ = 1 then 1 else 0 :=
    ecard (fun ρ => Z.mult ρ = 1)
  have eN0s : Z.N0s (lo T) (hi T) = ∑ ρ ∈ ZeroSide.ZI Z T, if ρ.re = 1 / 2 ∧ Z.mult ρ = 1 then 1 else 0 := by
    rw [← ecard (fun ρ => ρ.re = 1 / 2 ∧ Z.mult ρ = 1)]
    simp only [ZeroConfig.N0s, ZeroConfig.onLine, ZeroConfig.simple, Set.inter_assoc, Set.setOf_and]
  have eNd : Z.Nd (lo T) (hi T) = ∑ ρ ∈ ZeroSide.ZI Z T, 1 := by
    simp only [ZeroConfig.Nd]; rw [hw, Set.ncard_coe_finset, Finset.card_eq_sum_ones]
  have eN0 : Z.N0 (lo T) (hi T) = ∑ ρ ∈ ZeroSide.ZI Z T, if ρ.re = 1 / 2 then Z.mult ρ else 0 := by
    simp only [ZeroConfig.N0, ZeroConfig.onLine]
    rw [hw, show (↑(ZeroSide.ZI Z T) : Set ℂ) ∩ {ρ | ρ.re = 1 / 2}
        = ↑((ZeroSide.ZI Z T).filter (fun ρ => ρ.re = 1 / 2)) by ext; simp,
      finsum_mem_coe_finset, Finset.sum_filter]

  have fS : ∀ q : ℂ → ℕ, ∑ ρ ∈ Son Z T, q ρ = ∑ i, q (eOn Z T i) := fun q => sum_Son Z T q
  have hA1 : ∀ q : ℂ → ℕ, (∀ ρ, q (reflect ρ) = q ρ ∨ ρ ∉ Aoff Z T) →
      ∑ ρ ∈ Aoff Z T, q (reflect ρ) = ∑ ρ ∈ Aoff Z T, q ρ := by
    intro q hq
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rcases hq ρ with h | h
    · exact h
    · exact absurd hρ h
  have hmA : ∀ ρ ∈ Aoff Z T, Z.mult (reflect ρ) = Z.mult ρ := fun ρ h => mult_reflect_of_mem Z T h
  have hS_on : ∀ ρ ∈ Son Z T, ρ.re = 1 / 2 := Son_re Z T
  have hA_off : ∀ ρ ∈ Aoff Z T, ¬ ρ.re = 1 / 2 := fun ρ h => by
    have := (Finset.mem_filter.mp h).2; linarith
  have hAr_off : ∀ ρ ∈ Aoff Z T, ¬ (reflect ρ).re = 1 / 2 := fun ρ h => by
    have := (Finset.mem_filter.mp h).2; rw [ZeroSide.reflect_re]; linarith
  have sM := sum_ZI_split Z T Z.mult
  have s1 := sum_ZI_split Z T (fun ρ => if Z.mult ρ = 1 then 1 else 0)
  have s2 := sum_ZI_split Z T (fun ρ => if ρ.re = 1 / 2 ∧ Z.mult ρ = 1 then 1 else 0)
  have s3 := sum_ZI_split Z T (fun _ => (1 : ℕ))
  have s4 := sum_ZI_split Z T (fun ρ => if ρ.re = 1 / 2 then Z.mult ρ else 0)
  have a1 : ∑ ρ ∈ Aoff Z T, Z.mult (reflect ρ) = ∑ ρ ∈ Aoff Z T, Z.mult ρ := Finset.sum_congr rfl hmA
  have a2 : ∑ ρ ∈ Aoff Z T, (if Z.mult (reflect ρ) = 1 then 1 else 0)
      = ∑ ρ ∈ Aoff Z T, (if Z.mult ρ = 1 then 1 else 0) :=
    Finset.sum_congr rfl fun ρ h => by rw [hmA ρ h]
  have a3 : ∑ ρ ∈ Aoff Z T, (if ρ.re = 1 / 2 ∧ Z.mult ρ = 1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun ρ h => if_neg fun h' => hA_off ρ h h'.1
  have a3' : ∑ ρ ∈ Aoff Z T, (if (reflect ρ).re = 1 / 2 ∧ Z.mult (reflect ρ) = 1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun ρ h => if_neg fun h' => hAr_off ρ h h'.1
  have a4 : ∑ ρ ∈ Aoff Z T, (if ρ.re = 1 / 2 then Z.mult ρ else 0) = 0 :=
    Finset.sum_eq_zero fun ρ h => if_neg (hA_off ρ h)
  have a4' : ∑ ρ ∈ Aoff Z T, (if (reflect ρ).re = 1 / 2 then Z.mult (reflect ρ) else 0) = 0 :=
    Finset.sum_eq_zero fun ρ h => if_neg (hAr_off ρ h)
  have b2 : ∑ ρ ∈ Son Z T, (if ρ.re = 1 / 2 ∧ Z.mult ρ = 1 then 1 else 0)
      = ∑ ρ ∈ Son Z T, (if Z.mult ρ = 1 then 1 else 0) :=
    Finset.sum_congr rfl fun ρ h => by simp [hS_on ρ h]
  have b4 : ∑ ρ ∈ Son Z T, (if ρ.re = 1 / 2 then Z.mult ρ else 0) = ∑ ρ ∈ Son Z T, Z.mult ρ :=
    Finset.sum_congr rfl fun ρ h => by simp [hS_on ρ h]
  have fsEq : (frameAt Z ψ T hP heven hW hv hT).sEq 1 = ∑ ρ ∈ Son Z T, (if Z.mult ρ = 1 then 1 else 0) := by
    show (Finset.univ.filter fun i => Z.mult (eOn Z T i) = 1).card = _
    rw [Finset.card_filter, fS]
  have fp1 : ((Aoff Z T).filter (fun ρ => Z.mult ρ = 1)).card
      = ∑ ρ ∈ Aoff Z T, (if Z.mult ρ = 1 then 1 else 0) := Finset.card_filter _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (∑ i, Z.mult (eOn Z T i)) + 2 * ∑ ρ ∈ Aoff Z T, Z.mult ρ = Z.NIprime T
    rw [eN, sM, a1, ← fS]; ring
  · show (frameAt Z ψ T hP heven hW hv hT).sEq 1 + 2 * ((Aoff Z T).filter (fun ρ => Z.mult ρ = 1)).card
      = Z.Ns (lo T) (hi T)
    rw [fsEq, fp1, eNs, s1, a2]; ring
  · rw [fsEq, eN0s, s2, a3, a3', b2]; ring
  · show (Son Z T).card + 2 * (Aoff Z T).card = Z.Nd (lo T) (hi T)
    rw [eNd, s3, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]; ring
  · show (((∑ i, Z.mult (eOn Z T i)) + 2 * ((Aoff Z T).filter (fun ρ => Z.mult ρ = 1)).card : ℕ) : ℝ) = _
    rw [eN0, eNs, eN0s, s4, s1, s2, a4, a4', a2, a3, a3', b2, b4, fp1, ← fS]
    push_cast; ring

end Z9
end ZetaS

end
end

section
noncomputable section

open Matrix RHLinalg

namespace ZetaS
namespace Z9

open Zeta23

variable (Z : ZeroConfig) {P : Params} (ψ : ℝ → ℝ) (T : ℝ) (hP : P.Valid) (heven : ∀ s, ψ (-s) = ψ s) {c : ℝ}
  (hW : AdmWindow (P.phiV ψ T) (P.L T) P.w c) (hv : (∫ u, P.phiV ψ T u ^ 2) ≠ 0) (hT : 0 < T)

omit hP heven in
lemma rtrace_toC {n : Type*} [Fintype n] (A : Matrix n n ℝ) : rtrace (toC A) = rtrace A := by
  simp [RHLinalg.rtrace, toC, Matrix.trace, Complex.re_sum]

omit hP heven in
lemma frobSq_toC {n : Type*} [Fintype n] (A : Matrix n n ℝ) : frobSq (toC A) = frobSq A := by
  rw [Assembly.frobSq_eq_sum_norm_sq, Assembly.frobSq_eq_sum_norm_sq]; simp [toC, Complex.norm_real]

theorem frameAt_toC : toC (frameAt Z ψ T hP heven hW hv hT).Gt = (P.atV ψ T).hat T (Z.Az (P.atV ψ T) T) := by
  have hu : ∀ (i : Fin (Son Z T).card) (j : Fin (P.d T)), uvec P ψ T (eOn Z T i) j
      = (uR (P.phiV ψ T) (P.L T) T (gOn Z T i) ((j : ℕ) : ℤ) : ℂ) := by
    intro i j
    simp only [uvec]
    rw [ZeroSide.gammaOf_of_re_eq_half (Son_re Z T _ (eOn Z T i).2), eOn_im, ZeroSide.uC_ofReal hW]
  refine Matrix.ext fun (k : Fin (P.d T)) (l : Fin (P.d T)) => ?_
  have hR := congrFun (congrFun (hatAz_decomp Z hP heven hW) k) l
  refine Eq.trans ?_ hR.symm
  show ((((Matrix.of fun (k : Fin (P.d T)) (i : Fin (Son Z T).card) =>
          uR (P.phiV ψ T) (P.L T) T (gOn Z T i) (k : ℕ)) * diagonal (fun i => (Z.mult (eOn Z T i) : ℝ))
        * (Matrix.of fun (k : Fin (P.d T)) (i : Fin (Son Z T).card) =>
          uR (P.phiV ψ T) (P.L T) T (gOn Z T i) (k : ℕ))ᵀ
        + offBlock (Aoff Z T) (fun ρ => 2 * (Z.mult ρ : ℝ))
            (fun ρ k => (uvec P ψ T ρ k).re) (fun ρ k => (uvec P ψ T ρ k).im)) k l : ℝ) : ℂ) = _
  rw [Matrix.add_apply, Complex.ofReal_add, Matrix.add_apply]
  congr 1
  · rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Complex.ofReal_sum]
    rw [← Finset.sum_coe_sort (Son Z T), ← Equiv.sum_comp (eOn Z T)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu, hu]
    push_cast; ring

theorem frameAt_trfrob :
    rtrace (frameAt Z ψ T hP heven hW hv hT).Gt = rtrace ((P.atV ψ T).hat T (Z.Az (P.atV ψ T) T)) ∧
    frobSq (frameAt Z ψ T hP heven hW hv hT).Gt = frobSq ((P.atV ψ T).hat T (Z.Az (P.atV ψ T) T)) := by
  have h := frameAt_toC Z ψ T hP heven hW hv hT
  exact ⟨(rtrace_toC _).symm.trans (congrArg rtrace h), (frobSq_toC _).symm.trans (congrArg frobSq h)⟩

theorem frameAt_defect :
    ∑ i, ((frameAt Z ψ T hP heven hW hv hT).m i : ℝ) * (frameAt Z ψ T hP heven hW hv hT).delta i
      = ∑ᶠ ρ ∈ Z.window (lo T) (hi T) ∩ {ρ : ℂ | ρ.re = 1 / 2},
          (Z.mult ρ : ℝ) * deltaW (P.phiV ψ T) (P.L T) T (P.d T) ρ.im := by
  have hset : Z.window (lo T) (hi T) ∩ {ρ : ℂ | ρ.re = 1 / 2} = ↑(Son Z T) := by
    rw [window_eq_ZI]; ext ρ; simp
  rw [hset, finsum_mem_coe_finset, sum_Son]
  refine Finset.sum_congr rfl fun (i : Fin (Son Z T).card) _ => ?_
  show (Z.mult (eOn Z T i) : ℝ) * (∑' k : offGrid (P.d T),
      uR (P.phiV ψ T) (P.L T) T (gOn Z T i) k.1 * uR (P.phiV ψ T) (P.L T) T (gOn Z T i) k.1)
    = (Z.mult (eOn Z T i) : ℝ) * deltaW (P.phiV ψ T) (P.L T) T (P.d T) (eOn Z T i : ℂ).im
  rw [ZeroSide.offGrid_diag]
  exact congrArg (fun t => (Z.mult (eOn Z T i) : ℝ) * deltaW (P.phiV ψ T) (P.L T) T (P.d T) t)
    (eOn_im Z T i).symm

theorem frameAt_spec : FrameSpec Z P ψ T (frameAt Z ψ T hP heven hW hv hT) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := frameAt_counts Z ψ T hP heven hW hv hT
  exact { k_eq := rfl
          tr_eq := (frameAt_trfrob Z ψ T hP heven hW hv hT).1
          frob_eq := (frameAt_trfrob Z ψ T hP heven hW hv hT).2
          Nw_eq := h1
          Λ_eq := rfl
          defect_eq := frameAt_defect Z ψ T hP heven hW hv hT
          NsW_eq := h2
          sEq1_eq := h3
          NdW_eq := h4
          NscW_eq := h5 }

end Z9
end ZetaS

end
end

section
noncomputable section

namespace ZetaS
namespace Z9

open Zeta23

theorem frameAt_exists (Z : ZeroConfig) {P : Params} (hP : P.Valid) {ψ : ℝ → ℝ}
    (heven : ∀ s, ψ (-s) = ψ s) {c : ℝ}
    (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV ψ T) (P.L T) P.w c) (T : ℝ) :
    ∃ F : ZeroFrame, 8 * P.w ≤ P.L T → 0 < T → (∫ u, P.phiV ψ T u ^ 2) ≠ 0 → FrameSpec Z P ψ T F := by
  by_cases hg : 8 * P.w ≤ P.L T ∧ 0 < T ∧ (∫ u, P.phiV ψ T u ^ 2) ≠ 0
  · obtain ⟨h8, hT, hv⟩ := hg
    exact ⟨frameAt Z ψ T hP heven (hadm T h8) hv hT, fun _ _ _ => frameAt_spec Z ψ T hP heven (hadm T h8) hv hT⟩
  · exact ⟨dummyFrame, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hg⟩

end Z9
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

theorem cosW_even (α s : ℝ) : cosW α (-s) = cosW α s := by
  unfold cosW; rw [mul_neg, Real.cos_neg]

def aC (α : ℝ) : ℝ := 2 * Real.sin (α / 2) / α

def bC (α : ℝ) : ℝ := 1 / 2 + Real.sin α / (2 * α)

def jC (α : ℝ) : ℝ := (aC α / 2 + 2 * Real.cos (α / 2) / α ^ 2) * aC α - 2 * bC α / α ^ 2

def HC (α : ℝ) : ℝ := 2 - (bC α + jC α) / aC α ^ 2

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

theorem hasDerivAt_left' (ω s : ℝ) (hω : ω ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => (s - x) * Real.sin (ω * x) / ω - Real.cos (ω * x) / ω ^ 2)
      ((s - x) * Real.cos (ω * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => s - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub s
  have hlin : HasDerivAt (fun x : ℝ => ω * x) (ω * 1) x := (hasDerivAt_id x).const_mul ω
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * x) * (ω * 1)) x :=
    (Real.hasDerivAt_sin (ω * x)).comp x hlin
  have h3 : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * x) * (ω * 1)) x :=
    (Real.hasDerivAt_cos (ω * x)).comp x hlin
  have h4 := ((h1.mul h2).div_const ω).sub (h3.div_const (ω ^ 2))
  exact h4.congr_deriv (by field_simp; ring)

theorem hasDerivAt_right' (ω s : ℝ) (hω : ω ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => (x - s) * Real.sin (ω * x) / ω + Real.cos (ω * x) / ω ^ 2)
      ((x - s) * Real.cos (ω * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x - s) 1 x := by
    simpa using (hasDerivAt_id x).sub_const s
  have hlin : HasDerivAt (fun x : ℝ => ω * x) (ω * 1) x := (hasDerivAt_id x).const_mul ω
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * x) * (ω * 1)) x :=
    (Real.hasDerivAt_sin (ω * x)).comp x hlin
  have h3 : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * x) * (ω * 1)) x :=
    (Real.hasDerivAt_cos (ω * x)).comp x hlin
  have h4 := ((h1.mul h2).div_const ω).add (h3.div_const (ω ^ 2))
  exact h4.congr_deriv (by field_simp; ring)

theorem kernel_cos {α : ℝ} (hα : α ≠ 0) {s : ℝ} (hs1 : -(1 / 2 : ℝ) ≤ s) (hs2 : s ≤ 1 / 2) :
    ∫ s' in (-(1 / 2 : ℝ))..(1 / 2), |s - s'| * Real.cos (α * s')
      = aC α / 2 + 2 * Real.cos (α / 2) / α ^ 2 - 2 * Real.cos (α * s) / α ^ 2 := by
  have hcont : ∀ a b : ℝ, IntervalIntegrable
      (fun s' => |s - s'| * Real.cos (α * s')) MeasureTheory.volume a b := fun a b =>
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hsplit : ∫ s' in (-(1 / 2 : ℝ))..(1 / 2), |s - s'| * Real.cos (α * s')
      = (∫ s' in (-(1 / 2 : ℝ))..s, |s - s'| * Real.cos (α * s'))
        + ∫ s' in s..(1 / 2), |s - s'| * Real.cos (α * s') :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont _ _) (hcont _ _)).symm
  have hleft : ∫ s' in (-(1 / 2 : ℝ))..s, |s - s'| * Real.cos (α * s')
      = ∫ s' in (-(1 / 2 : ℝ))..s, (s - s') * Real.cos (α * s') := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hs1] at hx
    show |s - x| * Real.cos (α * x) = (s - x) * Real.cos (α * x)
    rw [abs_of_nonneg (by linarith [hx.2] : (0:ℝ) ≤ s - x)]
  have hleft2 : ∫ s' in (-(1 / 2 : ℝ))..s, (s - s') * Real.cos (α * s')
      = ((s - s) * Real.sin (α * s) / α - Real.cos (α * s) / α ^ 2)
        - ((s - (-(1 / 2 : ℝ))) * Real.sin (α * (-(1 / 2 : ℝ))) / α
            - Real.cos (α * (-(1 / 2 : ℝ))) / α ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_left' α s hα x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hright : ∫ s' in s..(1 / 2), |s - s'| * Real.cos (α * s')
      = ∫ s' in s..(1 / 2), (s' - s) * Real.cos (α * s') := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hs2] at hx
    show |s - x| * Real.cos (α * x) = (x - s) * Real.cos (α * x)
    rw [abs_of_nonpos (by linarith [hx.1] : s - x ≤ 0), neg_sub]
  have hright2 : ∫ s' in s..(1 / 2), (s' - s) * Real.cos (α * s')
      = (((1:ℝ) / 2 - s) * Real.sin (α * (1 / 2)) / α + Real.cos (α * (1 / 2)) / α ^ 2)
        - ((s - s) * Real.sin (α * s) / α + Real.cos (α * s) / α ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_right' α s hα x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hsplit, hleft, hleft2, hright, hright2,
    show α * (-(1 / 2 : ℝ)) = -(α / 2) by ring, show α * (1 / 2 : ℝ) = α / 2 by ring,
    Real.sin_neg, Real.cos_neg]
  unfold aC
  field_simp
  ring

theorem jInt_cosW {α : ℝ} (hα : α ≠ 0) :
    ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * cosW α u * cosW α v
      = jC α := by
  set K0 := aC α / 2 + 2 * Real.cos (α / 2) / α ^ 2 with hK0
  have hstep : ∀ u ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2),
      (∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * cosW α u * cosW α v)
        = K0 * cosW α u - 2 / α ^ 2 * cosW α u ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have e1 : ∀ v : ℝ, |u - v| * cosW α u * cosW α v = cosW α u * (|u - v| * Real.cos (α * v)) := by
      intro v; unfold cosW; ring
    rw [intervalIntegral.integral_congr (fun v _ => e1 v), intervalIntegral.integral_const_mul,
      kernel_cos hα hu.1 hu.2, hK0]
    unfold cosW
    ring
  rw [intervalIntegral.integral_congr hstep]
  have hc : Continuous (cosW α) := by unfold cosW; fun_prop
  have i1 : IntervalIntegrable (fun u => K0 * cosW α u) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (hc.const_mul K0).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => 2 / α ^ 2 * cosW α u ^ 2) volume (-(1 / 2 : ℝ)) (1 / 2) := by
    apply Continuous.intervalIntegrable; unfold cosW; fun_prop
  rw [intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cosW hα, integral_cosW_sq hα, hK0]
  unfold jC
  ring

theorem Rquot_cosW {α : ℝ} (hα : α ≠ 0) :
    ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), cosW α u ^ 2)
      + ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * cosW α u * cosW α v)
      / (∫ u in (-(1 / 2 : ℝ))..(1 / 2), cosW α u) ^ 2 = (bC α + jC α) / aC α ^ 2 := by
  rw [integral_cosW_sq hα, jInt_cosW hα, integral_cosW hα]

theorem HC_eq {α : ℝ} (hα : α ≠ 0) (hs : Real.sin (α / 2) ≠ 0) :
    HC α = 3 / 2 - (1 / (2 * α) + α / 4) * (Real.cos (α / 2) / Real.sin (α / 2))
      - (α ^ 2 / 2 - 1) / (4 * Real.sin (α / 2) ^ 2) := by
  unfold HC jC aC bC
  rw [show Real.sin α = Real.sin (2 * (α / 2)) by ring_nf, Real.sin_two_mul]
  field_simp
  ring

def hC (α L u : ℝ) : ℝ := cosW α (u / L)

def fC (α L u : ℝ) : ℝ := Real.sqrt (max 0 (cosW α (u / L)))

variable {α L : ℝ}

lemma fC_even (u : ℝ) : fC α L (-u) = fC α L u := by
  simp only [fC, neg_div, cosW_even]

lemma fC_nonneg (u : ℝ) : 0 ≤ fC α L u := Real.sqrt_nonneg _

lemma fC_le_one (u : ℝ) : fC α L u ≤ 1 := by
  unfold fC
  rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt (max_le zero_le_one (Real.cos_le_one _))

lemma arg_bound (hα0 : 0 < α) (hL : 0 < L) (u : ℝ) : |α * (u / L)| = α * (|u| / L) := by
  rw [abs_mul, abs_div, abs_of_pos hα0, abs_of_pos hL]

lemma hC_pos_of_mem (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) : 0 < hC α L u := by
  unfold hC cosW
  have hu' : |u| < L / 2 + L / 10 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have hq : |u| / L < 3 / 5 := by rw [div_lt_iff₀ hL]; linarith
  have hb : |α * (u / L)| < π / 2 := by
    rw [arg_bound hα0 hL]
    have : α * (|u| / L) ≤ 8 / 5 * (|u| / L) := by gcongr
    have hpi := Real.pi_gt_three
    nlinarith [div_nonneg (abs_nonneg u) hL.le]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [neg_abs_le (α * (u / L)), le_abs_self (α * (u / L))]

lemma hC_core_ge (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    17 / 25 ≤ hC α L u := by
  unfold hC cosW
  have hq : |u| / L ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith
  have hb : |α * (u / L)| ≤ 4 / 5 := by
    rw [arg_bound hα0 hL]
    calc α * (|u| / L) ≤ 8 / 5 * (1 / 2) := by
          apply mul_le_mul hα1 hq (div_nonneg (abs_nonneg u) hL.le) (by norm_num)
      _ = 4 / 5 := by norm_num
  have h := Real.one_sub_sq_div_two_le_cos (x := α * (u / L))
  have hsq : (α * (u / L)) ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith

lemma fC_core_ge (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    4 / 5 ≤ fC α L u := by
  have h := hC_core_ge hα0 hα1 hL hu
  unfold fC
  rw [max_eq_right (by unfold hC at h; linarith)]
  refine Real.le_sqrt_of_sq_le ?_
  unfold hC at h; nlinarith

lemma fC_eq_sqrt_of_mem (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) : fC α L u = Real.sqrt (hC α L u) := by
  show Real.sqrt (max 0 (hC α L u)) = _
  rw [max_eq_right (hC_pos_of_mem hα0 hα1 hL hu).le]

lemma hC_contDiff : ContDiff ℝ ⊤ (hC α L) := by
  have : hC α L = fun u => Real.cos (α * (u / L)) := rfl
  rw [this]; fun_prop

lemma fC_contDiffOn (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) :
    ContDiffOn ℝ 2 (fC α L) (Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) := by
  have h1 : ContDiffOn ℝ 2 (fun u => Real.sqrt (hC α L u)) (Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) :=
    ((hC_contDiff (α := α) (L := L)).of_le le_top).contDiffOn.sqrt
      fun u hu => (hC_pos_of_mem hα0 hα1 hL hu).ne'
  exact h1.congr fun u hu => fC_eq_sqrt_of_mem hα0 hα1 hL hu

lemma fC_mul_self_of_mem (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10)) : fC α L u * fC α L u = hC α L u := by
  rw [fC_eq_sqrt_of_mem hα0 hα1 hL hu, ← sq, Real.sq_sqrt (hC_pos_of_mem hα0 hα1 hL hu).le]

lemma hasDerivAt_hC (u : ℝ) : HasDerivAt (hC α L) (-Real.sin (α * (u / L)) * (α * (1 / L))) u := by
  have h := (Real.hasDerivAt_cos (α * (u / L))).comp u (((hasDerivAt_id u).div_const L).const_mul α)
  exact h

lemma deriv_hC : deriv (hC α L) = fun u => -Real.sin (α * (u / L)) * (α * (1 / L)) :=
  funext fun u => (hasDerivAt_hC u).deriv

lemma deriv2_hC (u : ℝ) :
    deriv (deriv (hC α L)) u = -(Real.cos (α * (u / L)) * (α * (1 / L))) * (α * (1 / L)) := by
  rw [deriv_hC]
  have h := (((Real.hasDerivAt_sin (α * (u / L))).comp u
    (((hasDerivAt_id u).div_const L).const_mul α)).neg).mul_const (α * (1 / L))
  exact h.deriv

lemma abs_deriv_hC_le (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) (u : ℝ) :
    |deriv (hC α L) u| ≤ 8 / 5 / L := by
  rw [deriv_hC]
  simp only
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < α * (1 / L))]
  have := Real.abs_sin_le_one (α * (u / L))
  calc |Real.sin (α * (u / L))| * (α * (1 / L)) ≤ 1 * (8 / 5 * (1 / L)) := by
        gcongr
    _ = 8 / 5 / L := by ring

lemma abs_deriv2_hC_le (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) (u : ℝ) :
    |deriv (deriv (hC α L)) u| ≤ 64 / 25 / L ^ 2 := by
  rw [deriv2_hC, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < α * (1 / L))]
  have := Real.abs_cos_le_one (α * (u / L))
  calc |Real.cos (α * (u / L))| * (α * (1 / L)) * (α * (1 / L))
      ≤ 1 * (8 / 5 * (1 / L)) * (8 / 5 * (1 / L)) := by gcongr
    _ = 64 / 25 / L ^ 2 := by ring

lemma abs_deriv_fC_le (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    |deriv (fC α L) u| ≤ 1 / L := by
  set U : Set ℝ := Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have huU : u ∈ U := by
    simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hsm := fC_contDiffOn hα0 hα1 hL
  have hev : (fun v => fC α L v * fC α L v) =ᶠ[nhds u] hC α L := by
    filter_upwards [hU.mem_nhds huU] with v hv using fC_mul_self_of_mem hα0 hα1 hL hv
  have hd : deriv (hC α L) u = deriv (fC α L) u * fC α L u + fC α L u * deriv (fC α L) u := by
    rw [← hev.deriv_eq]; exact deriv_mul_eq hU hsm hsm huU
  have hf := fC_core_ge hα0 hα1 hL hu
  have hh := abs_deriv_hC_le hα0 hα1 hL u
  have e : deriv (fC α L) u = deriv (hC α L) u / (2 * fC α L u) := by
    rw [hd]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * fC α L u)]
  rw [div_le_div_iff₀ (by linarith) hL]
  calc |deriv (hC α L) u| * L ≤ 8 / 5 / L * L := by gcongr
    _ = 8 / 5 := by field_simp
    _ ≤ 1 * (2 * (4 / 5)) := by norm_num
    _ ≤ 1 * (2 * fC α L u) := by gcongr

lemma abs_deriv2_fC_le (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) {u : ℝ} (hu : |u| ≤ L / 2) :
    |deriv (deriv (fC α L)) u| ≤ 3 / L ^ 2 := by
  set U : Set ℝ := Ioo (-(L / 2 + L / 10)) (L / 2 + L / 10) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have hmemU : ∀ v, |v| < L / 2 + L / 10 → v ∈ U := fun v hv => by
    simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le v, le_abs_self v]
  have huU : u ∈ U := hmemU u (by linarith)
  have hsm := fC_contDiffOn hα0 hα1 hL
  have hd1 : ∀ v ∈ U, deriv (fun x => fC α L x * fC α L x) v = deriv (hC α L) v := by
    intro v hv
    have hev : (fun x => fC α L x * fC α L x) =ᶠ[nhds v] hC α L := by
      filter_upwards [hU.mem_nhds hv] with x hx using fC_mul_self_of_mem hα0 hα1 hL hx
    exact hev.deriv_eq
  have hev2 : deriv (fun x => fC α L x * fC α L x) =ᶠ[nhds u] deriv (hC α L) := by
    filter_upwards [hU.mem_nhds huU] with v hv using hd1 v hv
  have hd2 : deriv (deriv (hC α L)) u
      = deriv (deriv (fC α L)) u * fC α L u + 2 * (deriv (fC α L) u * deriv (fC α L) u)
        + fC α L u * deriv (deriv (fC α L)) u := by
    rw [← hev2.deriv_eq]; exact deriv2_mul_eq hU hsm hsm huU
  have hf := fC_core_ge hα0 hα1 hL hu
  have h1 := abs_deriv_fC_le hα0 hα1 hL hu
  have h2 := abs_deriv2_hC_le hα0 hα1 hL u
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

theorem modFactor_fC (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hL : 0 < L) : ModFactor (fC α L) L 1 3 where
  A_nonneg := by norm_num
  B_nonneg := by norm_num
  even := fC_even
  nonneg := fC_nonneg
  le_one := fun u _ => fC_le_one u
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
  smooth := ⟨L / 10, by positivity, fC_contDiffOn hα0 hα1 hL⟩
  deriv_le := fun u hu => abs_deriv_fC_le hα0 hα1 hL hu
  deriv2_le := fun u hu => abs_deriv2_fC_le hα0 hα1 hL hu

def cCos (ϱ : ℝ → ℝ) : ℝ := cMod ϱ 1 3

theorem phiV_cos_eq (P : Params) (T : ℝ) : P.phiV (cosW α) T = phiM (fC α (P.L T)) P.ϱ (P.L T) P.w := rfl

theorem admWindow_cos {ϱ : ℝ → ℝ} {w : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 8 / 5) (hϱ : TaperProfile ϱ)
    (hw : 1 ≤ w) (hwL : 8 * w ≤ L) : AdmWindow (phiM (fC α L) ϱ L w) L w (cCos ϱ) := by
  have hL : 0 < L := by linarith
  exact admWindow_phiM (modFactor_fC hα0 hα1 hL) hϱ hw hwL

theorem admWindow_phiV_cos {P : Params} (hP : P.Valid) {T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 8 / 5)
    (hwL : 8 * P.w ≤ P.L T) : AdmWindow (P.phiV (cosW α) T) (P.L T) P.w (cCos P.ϱ) := by
  rw [phiV_cos_eq]
  exact admWindow_cos hα0 hα1 hP.taper hP.one_le_w hwL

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

open Zeta23 Zeta23.Assembly ZetaS.ProfileMoments

def Ghat (Z : ZeroConfig) (P : Params) (v : ℝ → ℝ) (T : ℝ) :=
  (P.atV v T).hat T (Z.Gz (P.atV v T) T)

end GramV
end ZetaS

end
end

section
noncomputable section

open Filter Asymptotics Topology RHLinalg

namespace ZetaS
namespace Z9

open Zeta23

lemma sqrt_isLittleO {N : ℝ → ℝ} (hN : Tendsto N atTop atTop) :
    (fun T => Real.sqrt (N T)) =o[atTop] N := by
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hN.eventually_ge_atTop (1 / ε ^ 2), hN.eventually_ge_atTop 0] with T h h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h0]
  have hs := Real.sqrt_nonneg (N T)
  have hsq := Real.mul_self_sqrt h0
  have h2 : 1 / ε ≤ Real.sqrt (N T) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ε)]
    exact Real.sqrt_le_sqrt (by rw [div_pow, one_pow]; exact h)
  have h1 : 1 ≤ ε * Real.sqrt (N T) := by
    rw [div_le_iff₀ hε] at h2; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hs]

lemma frobSq_close {n : Type*} [Fintype n] (G E : Matrix n n ℂ) (hE : frobSq E ≤ 1) :
    |frobSq (G - E) - frobSq G| ≤ 2 * Real.sqrt (frobSq G) + 1 := by
  have h1 := Assembly.frobSq_sub_le G E
  have h2 := Assembly.frobSq_sub_le (G - E) (-E)
  rw [sub_neg_eq_add, sub_add_cancel] at h2
  have hnE : frobSq (-E) = frobSq E := by simp [Assembly.frobSq_eq_sum_norm_sq]
  rw [hnE] at h2
  have hsE : Real.sqrt (frobSq E) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hE
  set a := Real.sqrt (frobSq (G - E)) with hadef
  set g := Real.sqrt (frobSq G) with hgdef
  set e := Real.sqrt (frobSq E) with hedef
  have ha : frobSq (G - E) = a ^ 2 := (Real.sq_sqrt (Assembly.frobSq_nonneg _)).symm
  have hg : frobSq G = g ^ 2 := (Real.sq_sqrt (Assembly.frobSq_nonneg _)).symm
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hag : a ≤ g + e := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ g + e)]; exact Real.sqrt_le_sqrt h1
  have hga : g ≤ a + e := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a + e)]; exact Real.sqrt_le_sqrt h2
  rw [ha, hg, abs_le]
  have hu : a - g ≤ 1 := by linarith
  have hl : g - a ≤ 1 := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hl (add_nonneg ha0 hg0)]
  · nlinarith [mul_le_mul_of_nonneg_right hu (add_nonneg ha0 hg0)]

end Z9
end ZetaS

end
end

section
noncomputable section

open Filter Asymptotics Topology RHLinalg

namespace ZetaS
namespace Z9

open Zeta23

variable (Z : ZeroConfig) {P : Params} (hP : P.Valid) (hlam : P.lam < 1) {ψ : ℝ → ℝ}
  (heven : ∀ s, ψ (-s) = ψ s) (hcont : Continuous ψ) (hcore : ∀ s, |s| ≤ 1 / 2 → 0 ≤ ψ s ∧ ψ s ≤ 1) {c : ℝ}
  (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV ψ T) (P.L T) P.w c)
  (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s) (hb : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s ^ 2)
include hP heven hcont hcore hadm hb

theorem eventually_a_ge_half : ∀ᶠ T in atTop, 1 / 2 ≤ (P.atV ψ T).a T := by
  have hv : ProfileMoments.CoreProfile ψ := ⟨hcont, fun s hs => (hcore s hs).1, fun s hs => (hcore s hs).2⟩
  have hb' : 1 / 2 < ∫ s in (-(1 : ℝ) / 2)..(1 / 2), ψ s ^ 2 := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num]; exact hb
  filter_upwards [Params.eventually_w8 hP, (Params.tendsto_L_of_valid hP).eventually_ge_atTop
    (2 * P.w / ((∫ s in (-(1 : ℝ) / 2)..(1 / 2), ψ s ^ 2) - 1 / 2))] with T h8 hLb
  have hW := hadm T h8
  have hb2 : 1 / 2 ≤ AdmWindow.bv (P.phiV ψ T) (P.L T) :=
    ProfileMoments.bv_ge_half hv hP.taper hP.one_le_w h8 hb' hLb
  rw [Params.atV_a T hP heven]
  linarith [hW.bv_le_av]

theorem eventually_int_sq_ne_zero : ∀ᶠ T in atTop, (∫ u, P.phiV ψ T u ^ 2) ≠ 0 := by
  filter_upwards [eventually_a_ge_half hP heven hcont hcore hadm hb, Params.eventually_w8 hP] with T ha h8
  rw [Params.atV_a T hP heven] at ha
  have hL0 := (hadm T h8).L_pos
  intro h0
  have : AdmWindow.av (P.phiV ψ T) (P.L T) = 0 := by simp [AdmWindow.av, h0]
  linarith

end Z9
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

namespace ZetaS
namespace Z9

open Zeta23

lemma window_subset (Z : ZeroConfig) (T : ℝ) : Z.window T (2 * T) ⊆ Z.window (lo T) (hi T) := by
  rintro ρ ⟨hc, h1, h2⟩
  have := Real.sqrt_nonneg T
  exact ⟨hc, by simp only [lo]; linarith, by simp only [hi]; linarith⟩

lemma ncard_inter_eq_sum {W : Set ℂ} (hW : W.Finite) (p : ℂ → Prop) [DecidablePred p] :
    ((W ∩ {ρ | p ρ}).ncard : ℝ) = ∑ ρ ∈ hW.toFinset, if p ρ then (1 : ℝ) else 0 := by
  have : W ∩ {ρ | p ρ} = ↑(hW.toFinset.filter p) := by ext ρ; simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl

lemma finsum_inter_eq_sum {W : Set ℂ} (hW : W.Finite) (p : ℂ → Prop) [DecidablePred p] (f : ℂ → ℕ) :
    ((∑ᶠ ρ ∈ W ∩ {ρ | p ρ}, f ρ : ℕ) : ℝ) = ∑ ρ ∈ hW.toFinset, if p ρ then (f ρ : ℝ) else 0 := by
  have : W ∩ {ρ | p ρ} = ↑(hW.toFinset.filter p) := by ext ρ; simp
  rw [this, finsum_mem_coe_finset, Finset.sum_filter]; push_cast; rfl

lemma finsum_eq_sum {W : Set ℂ} (hW : W.Finite) (f : ℂ → ℕ) :
    ((∑ᶠ ρ ∈ W, f ρ : ℕ) : ℝ) = ∑ ρ ∈ hW.toFinset, (f ρ : ℝ) := by
  rw [finsum_mem_eq_finite_toFinset_sum f hW]; push_cast; rfl

lemma ncard_eq_sum {W : Set ℂ} (hW : W.Finite) : (W.ncard : ℝ) = ∑ ρ ∈ hW.toFinset, (1 : ℝ) := by
  rw [Set.ncard_eq_toFinset_card W hW, Finset.card_eq_sum_ones]; push_cast; rfl

lemma sum_le_sum_add_diff {s₀ s : Finset ℂ} (h : s₀ ⊆ s) (g m : ℂ → ℝ) (hg : ∀ ρ ∈ s \ s₀, g ρ ≤ m ρ) :
    ∑ ρ ∈ s, g ρ ≤ ∑ ρ ∈ s₀, g ρ + (∑ ρ ∈ s, m ρ - ∑ ρ ∈ s₀, m ρ) := by
  classical
  rw [← Finset.sum_sdiff h (f := g), ← Finset.sum_sdiff h (f := m)]
  have := Finset.sum_le_sum hg
  linarith

theorem count_seams (Z : ZeroConfig) (T : ℝ) :
    (Z.Ns (lo T) (hi T) : ℝ) ≤ Z.Ns T (2 * T) + ((Z.NIprime T : ℝ) - Z.N T (2 * T)) ∧
    (Z.Nd (lo T) (hi T) : ℝ) ≤ Z.Nd T (2 * T) + ((Z.NIprime T : ℝ) - Z.N T (2 * T)) ∧
    (Z.N0 (lo T) (hi T) : ℝ) + Z.Ns (lo T) (hi T) - Z.N0s (lo T) (hi T)
      ≤ (Z.N0 T (2 * T) : ℝ) + Z.Ns T (2 * T) - Z.N0s T (2 * T) + ((Z.NIprime T : ℝ) - Z.N T (2 * T)) ∧
    (Z.N0s (lo T) (hi T) : ℝ) ≤ Z.N0s T (2 * T) + ((Z.NIprime T : ℝ) - Z.N T (2 * T)) := by
  classical
  have hW : (Z.window (lo T) (hi T)).Finite := Z.finite_window (lo T) (hi T)
  have hW₀ : (Z.window T (2 * T)).Finite := Z.finite_window T (2 * T)
  have hsub : hW₀.toFinset ⊆ hW.toFinset := Set.Finite.toFinset_subset_toFinset.mpr (window_subset Z T)
  have hm : ∀ ρ ∈ hW.toFinset \ hW₀.toFinset, (1 : ℝ) ≤ Z.mult ρ := by
    intro ρ hρ
    have : ρ ∈ Z.carrier := ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp hρ).1).1
    exact_mod_cast Z.one_le_mult ρ this
  have hN : (Z.NIprime T : ℝ) - Z.N T (2 * T)
      = ∑ ρ ∈ hW.toFinset, (Z.mult ρ : ℝ) - ∑ ρ ∈ hW₀.toFinset, (Z.mult ρ : ℝ) := by
    rw [← finsum_eq_sum hW, ← finsum_eq_sum hW₀]; rfl
  rw [hN]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 := ncard_inter_eq_sum hW (fun ρ => Z.mult ρ = 1)
    have e2 := ncard_inter_eq_sum hW₀ (fun ρ => Z.mult ρ = 1)
    simp only [ZeroConfig.Ns, ZeroConfig.simple] at e1 e2 ⊢
    rw [e1, e2]
    refine sum_le_sum_add_diff hsub _ _ fun ρ hρ => ?_
    have := hm ρ hρ
    split_ifs <;> linarith
  · simp only [ZeroConfig.Nd]
    rw [ncard_eq_sum hW, ncard_eq_sum hW₀]
    exact sum_le_sum_add_diff hsub _ _ fun ρ hρ => hm ρ hρ
  · have a1 := finsum_inter_eq_sum hW (fun ρ => ρ.re = 1 / 2) Z.mult
    have a2 := finsum_inter_eq_sum hW₀ (fun ρ => ρ.re = 1 / 2) Z.mult
    have b1 := ncard_inter_eq_sum hW (fun ρ => Z.mult ρ = 1)
    have b2 := ncard_inter_eq_sum hW₀ (fun ρ => Z.mult ρ = 1)
    have c1 := ncard_inter_eq_sum hW (fun ρ => ρ.re = 1 / 2 ∧ Z.mult ρ = 1)
    have c2 := ncard_inter_eq_sum hW₀ (fun ρ => ρ.re = 1 / 2 ∧ Z.mult ρ = 1)
    simp only [ZeroConfig.N0, ZeroConfig.Ns, ZeroConfig.N0s, ZeroConfig.simple, ZeroConfig.onLine] at a1 a2 b1 b2 ⊢
    rw [Set.inter_assoc (Z.window (lo T) (hi T)), Set.inter_assoc (Z.window T (2 * T)), ← Set.setOf_and,
      a1, a2, b1, b2, c1, c2]
    have key := sum_le_sum_add_diff hsub
      (fun ρ => (if ρ.re = 1 / 2 then (Z.mult ρ : ℝ) else 0) + (if Z.mult ρ = 1 then (1 : ℝ) else 0)
        - (if ρ.re = 1 / 2 ∧ Z.mult ρ = 1 then (1 : ℝ) else 0)) (fun ρ => (Z.mult ρ : ℝ))
      (fun ρ hρ => by
        have := hm ρ hρ
        split_ifs <;> first | linarith | (exfalso; tauto))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
    linarith
  · have c1 := ncard_inter_eq_sum hW (fun ρ => ρ.re = 1 / 2 ∧ Z.mult ρ = 1)
    have c2 := ncard_inter_eq_sum hW₀ (fun ρ => ρ.re = 1 / 2 ∧ Z.mult ρ = 1)
    simp only [ZeroConfig.N0s, ZeroConfig.simple, ZeroConfig.onLine]
    rw [Set.inter_assoc (Z.window (lo T) (hi T)), Set.inter_assoc (Z.window T (2 * T)), ← Set.setOf_and,
      c1, c2]
    refine sum_le_sum_add_diff hsub _ _ fun ρ hρ => ?_
    have := hm ρ hρ
    split_ifs <;> linarith

end Z9
end ZetaS

end
end

section
noncomputable section

namespace ZetaS
namespace Z6
section
open Filter Asymptotics Real Set MeasureTheory Topology
open Zeta23 Zeta23.XiPrime ProfileMoments KWinHelpers

set_option maxHeartbeats 1600000 in

theorem defect_coreR (Z : Zeta23.ZeroConfig) (H : Zeta23.RiemannVonMangoldt Z) {P : Zeta23.Params}
    (hP : P.Valid) {ψ : ℝ → ℝ} {c κ : ℝ} (hκ : 0 < κ)
    (hadm : ∀ T, 8 * P.w ≤ P.L T → Zeta23.AdmWindow (P.phiV ψ T) (P.L T) P.w c)
    (hlow : ∀ᶠ T in atTop, κ * P.L T ≤ ∫ u, P.phiV ψ T u ^ 2) :
    (fun T => ∑ᶠ ρ ∈ Z.window (T - Real.sqrt T) (2 * T + Real.sqrt T) ∩ {ρ : ℂ | ρ.re = 1 / 2},
        (Z.mult ρ : ℝ) * deltaW (P.phiV ψ T) (P.L T) T (P.d T) ρ.im)
      =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
  classical
  obtain ⟨A₀, hA₀, hloc⟩ := H.local_count
  have hA₀0 : 0 ≤ A₀ := by linarith
  have hl : Tendsto l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hLt : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
  have hw := hP.one_le_w
  have hw0 : 0 < P.w := by linarith
  refine Assembly.isLittleO_N_of_isLittleO_Tl Z H ?_
  refine IsBigO.trans_isLittleO ?_ Assembly.isLittleO_sqrt_mul_l_Tl
  set C₂ := (c / P.w) ^ 2 / κ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set K := A₀ * (7 + 8 * C₂) with hK
  refine IsBigO.of_bound (2 * K) ?_
  filter_upwards [hLt.eventually_ge_atTop (8 * P.w), hLt.eventually_ge_atTop (2 * π),
    eventually_ge_atTop Tail.T₀, hlow] with T h8 h2π hT hlowT
  have hT300 : (300 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set L := P.L T with hLdef
  have hL : 0 < L := by linarith [Real.pi_pos]
  set h := 2 * π / L with hhdef
  have hh : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [hhdef, div_le_one hL]; linarith
  have hW := hadm T h8
  have hc0 : 0 ≤ c := hW.c_nonneg
  set φ := P.phiV ψ T with hφ

  have hDv : κ * L ≤ ∫ u, φ u ^ 2 := hlowT
  have hDv0 : 0 < ∫ u, φ u ^ 2 := lt_of_lt_of_le (mul_pos hκ hL) hDv

  set D := Real.sqrt T with hDdef
  have hD2 : D ^ 2 = T := Real.sq_sqrt hT0
  have hD17 : 17 ≤ D := by
    rw [hDdef, Real.le_sqrt (by norm_num) hT0]; linarith
  have hDT : D ≤ T := by nlinarith
  have hlog4 : 1 ≤ Real.log (4 * T) := Tail.one_le_log_four_mul hT
  have hlogl : Real.log (4 * T) ≤ 2 * l T := Tail.log_four_mul_le_two_mul_l hT

  set F := Z.window (T - D) (2 * T + D) ∩ {ρ : ℂ | ρ.re = 1 / 2} with hF
  have hfin : F.Finite := (Z.finite_window (T - D) (2 * T + D)).subset Set.inter_subset_left
  set s := hfin.toFinset with hs
  have hmem : ∀ ρ ∈ s, ρ ∈ Z.carrier ∧ T - D < ρ.im ∧ ρ.im ≤ 2 * T + D := by
    intro ρ hρ
    rw [hs, Set.Finite.mem_toFinset] at hρ
    exact hρ.1
  set δ : ℂ → ℝ := fun ρ => deltaW φ L T (P.d T) ρ.im with hδ
  have hδ0 : ∀ ρ, 0 ≤ δ ρ := fun ρ => deltaW_nonneg _ _ _ _ _
  have hδ1 : ∀ ρ, δ ρ ≤ 1 := fun ρ => deltaW_le_one hW hDv0 T _ _

  have hδbulk : ∀ ρ, T + D < ρ.im → ρ.im ≤ 2 * T - D - 1 → δ ρ ≤ 4 * C₂ / T := by
    intro ρ h1 h2
    have hdh := d_mul_h_gt hL hT0
    have hb := deltaW_le_bulk hW hκ hDv T (P.d T) ρ.im D (by linarith)
      (fun k hk => by
        have hk' : ((-k - 1).toNat : ℝ) = -(k : ℝ) - 1 := by
          rw [toNat_cast_real _ (by omega)]; push_cast; ring
        rw [hk']
        have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith)
      (fun k hk => by
        have hk' : ((k - (P.d T : ℤ)).toNat : ℝ) = (k : ℝ) - (P.d T : ℝ) := by
          rw [toNat_cast_real _ (by omega)]; push_cast; ring
        rw [hk']
        have hkr : (P.d T : ℝ) ≤ k := by exact_mod_cast hk
        have hdT : (P.d T : ℝ) * h > T - h := by
          simpa [Params.d, hLdef, hhdef] using hdh
        rw [abs_of_nonpos (by nlinarith)]
        nlinarith)
    refine hb.trans ?_

    have hD4 : (D ^ 4)⁻¹ ≤ T⁻¹ := by
      rw [show D ^ 4 = T ^ 2 by rw [← hD2]; ring]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hD3 : (D ^ 3)⁻¹ / (3 * h) ≤ L * T⁻¹ := by
      rw [hhdef, div_le_iff₀ (by positivity)]
      have h3 : T ≤ D ^ 3 := by nlinarith
      have hTinv : (D ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ (by positivity) h3
      have : L * T⁻¹ * (3 * (2 * π / L)) = 6 * π * T⁻¹ := by field_simp; ring
      rw [this]
      have hTi : 0 ≤ T⁻¹ := by positivity
      calc (D ^ 3)⁻¹ ≤ T⁻¹ := hTinv
        _ ≤ 6 * π * T⁻¹ := le_mul_of_one_le_left hTi (by linarith [Real.pi_gt_three])
    have hL1 : 1 ≤ L := by linarith [Real.pi_gt_three]
    have hC : 0 ≤ (c / P.w) ^ 2 := sq_nonneg _
    have hTi : 0 < T⁻¹ := by positivity
    calc 2 * ((c / P.w) ^ 2 / (κ * L ^ 2) * ((D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h)))
        ≤ 2 * ((c / P.w) ^ 2 / (κ * L ^ 2) * (T⁻¹ + L * T⁻¹)) := by gcongr
      _ = 2 * C₂ * T⁻¹ * (1 / L ^ 2 + 1 / L) := by rw [hC₂]; field_simp
      _ ≤ 2 * C₂ * T⁻¹ * (1 + 1) := by
          gcongr
          · rw [div_le_one (by positivity)]; nlinarith
          · rw [div_le_one hL]; exact hL1
      _ = 4 * C₂ / T := by ring

  have hl0 : 0 ≤ l T := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg T) hl0)]
  have hsum_eq : (∑ᶠ ρ ∈ F, (Z.mult ρ : ℝ) * δ ρ) = ∑ ρ ∈ s, (Z.mult ρ : ℝ) * δ ρ :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  have hS0 : 0 ≤ ∑ ρ ∈ s, (Z.mult ρ : ℝ) * δ ρ :=
    Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (hδ0 ρ)
  show |∑ᶠ ρ ∈ F, (Z.mult ρ : ℝ) * δ ρ| ≤ 2 * K * (Real.sqrt T * l T)
  rw [hsum_eq, abs_of_nonneg hS0]
  set edge := s.filter (fun ρ => ρ.im ≤ T + D ∨ 2 * T - D - 1 < ρ.im) with hedge
  set bulk := s.filter (fun ρ => ¬ (ρ.im ≤ T + D ∨ 2 * T - D - 1 < ρ.im)) with hbulk
  have hsplit : ∑ ρ ∈ s, (Z.mult ρ : ℝ) * δ ρ
      = ∑ ρ ∈ edge, (Z.mult ρ : ℝ) * δ ρ + ∑ ρ ∈ bulk, (Z.mult ρ : ℝ) * δ ρ :=
    (Finset.sum_filter_add_sum_filter_not s _ _).symm

  have hE : ∑ ρ ∈ edge, (Z.mult ρ : ℝ) * δ ρ ≤ (4 * D + 3) * (A₀ * Real.log (4 * T)) := by
    have h1 : ∑ ρ ∈ edge, (Z.mult ρ : ℝ) * δ ρ ≤ ∑ ρ ∈ edge, (Z.mult ρ : ℝ) :=
      Finset.sum_le_sum fun ρ _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (hδ1 ρ)
    refine h1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not edge (fun ρ => ρ.im ≤ T + D)]
    have hK1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * D by positivity)
    have hK2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * D + 1 by positivity)
    have hc1 := count_le Z hA₀0 hloc (T - D) ⌈2 * D⌉₊ (edge.filter (fun ρ => ρ.im ≤ T + D)) (by
      intro ρ hρ
      simp only [hedge, Finset.mem_filter] at hρ
      obtain ⟨hc, h1, h2⟩ := hmem ρ hρ.1.1
      exact ⟨hc, h1, by linarith [Nat.le_ceil (2 * D), hρ.2]⟩)
    have hc2 := count_le Z hA₀0 hloc (2 * T - D - 1) ⌈2 * D + 1⌉₊
      (edge.filter (fun ρ => ¬ ρ.im ≤ T + D)) (by
      intro ρ hρ
      simp only [hedge, Finset.mem_filter] at hρ
      obtain ⟨hc, h1, h2⟩ := hmem ρ hρ.1.1
      have h3 : 2 * T - D - 1 < ρ.im := by
        rcases hρ.1.2 with h | h
        · exact absurd h hρ.2
        · exact h
      exact ⟨hc, h3, by linarith [Nat.le_ceil (2 * D + 1)]⟩)
    have hlog1 : Real.log (|T - D| + ⌈2 * D⌉₊ + 3) ≤ Real.log (4 * T) := by
      apply Real.log_le_log (by positivity)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hlog2 : Real.log (|2 * T - D - 1| + ⌈2 * D + 1⌉₊ + 3) ≤ Real.log (4 * T) := by
      apply Real.log_le_log (by positivity)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hlp : 0 ≤ Real.log (4 * T) := by linarith
    calc _ ≤ ⌈2 * D⌉₊ * (A₀ * Real.log (|T - D| + ⌈2 * D⌉₊ + 3))
          + ⌈2 * D + 1⌉₊ * (A₀ * Real.log (|2 * T - D - 1| + ⌈2 * D + 1⌉₊ + 3)) := add_le_add hc1 hc2
      _ ≤ (2 * D + 1) * (A₀ * Real.log (4 * T)) + (2 * D + 2) * (A₀ * Real.log (4 * T)) := by
          have a1 := abs_nonneg (T - D)
          have a2 := abs_nonneg (2 * T - D - 1)
          have n1 := Nat.cast_nonneg (α := ℝ) ⌈2 * D⌉₊
          have n2 := Nat.cast_nonneg (α := ℝ) ⌈2 * D + 1⌉₊
          refine add_le_add (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlog1 hA₀0)
            (mul_nonneg hA₀0 (Real.log_nonneg (by linarith))) (by positivity))
            (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlog2 hA₀0)
            (mul_nonneg hA₀0 (Real.log_nonneg (by linarith))) (by positivity))
      _ = (4 * D + 3) * (A₀ * Real.log (4 * T)) := by ring

  have hB : ∑ ρ ∈ bulk, (Z.mult ρ : ℝ) * δ ρ ≤ 8 * C₂ * (A₀ * Real.log (4 * T)) := by
    have hβ0 : 0 ≤ 4 * C₂ / T := by positivity
    have h1 : ∑ ρ ∈ bulk, (Z.mult ρ : ℝ) * δ ρ ≤ ∑ ρ ∈ s, (Z.mult ρ : ℝ) * (4 * C₂ / T) := by
      refine (Finset.sum_le_sum fun ρ hρ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) fun ρ _ _ =>
          mul_nonneg (Nat.cast_nonneg _) hβ0)
      simp only [hbulk, Finset.mem_filter, not_or, not_le, not_lt] at hρ
      exact mul_le_mul_of_nonneg_left (hδbulk ρ hρ.2.1 hρ.2.2) (Nat.cast_nonneg _)
    refine h1.trans ?_
    rw [← Finset.sum_mul]
    have hK3 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ T + 2 * D by positivity)
    have hc3 := count_le Z hA₀0 hloc (T - D) ⌈T + 2 * D⌉₊ s (by
      intro ρ hρ
      obtain ⟨hc, h1, h2⟩ := hmem ρ hρ
      exact ⟨hc, h1, by linarith [Nat.le_ceil (T + 2 * D)]⟩)
    have hlog3 : Real.log (|T - D| + ⌈T + 2 * D⌉₊ + 3) ≤ Real.log (4 * T) := by
      apply Real.log_le_log (by positivity)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hcount : ∑ ρ ∈ s, (Z.mult ρ : ℝ) ≤ 2 * T * (A₀ * Real.log (4 * T)) := by
      refine hc3.trans ?_
      have e0 : 2 * D + 1 ≤ T := by nlinarith
      have e1 : (⌈T + 2 * D⌉₊ : ℝ) ≤ 2 * T := by linarith
      have e2 : A₀ * Real.log (|T - D| + ⌈T + 2 * D⌉₊ + 3) ≤ A₀ * Real.log (4 * T) :=
        mul_le_mul_of_nonneg_left hlog3 hA₀0
      have e3 : 0 ≤ A₀ * Real.log (|T - D| + ⌈T + 2 * D⌉₊ + 3) :=
        mul_nonneg hA₀0 (Real.log_nonneg (by
          have := abs_nonneg (T - D); have := Nat.cast_nonneg (α := ℝ) ⌈T + 2 * D⌉₊; linarith))
      exact mul_le_mul e1 e2 e3 (by positivity)
    have hfin2 : 2 * T * (A₀ * Real.log (4 * T)) * (4 * C₂ / T)
        = 8 * C₂ * (A₀ * Real.log (4 * T)) := by
      field_simp; ring
    rw [← hfin2]
    exact mul_le_mul_of_nonneg_right hcount hβ0

  have hlp : 0 ≤ A₀ * Real.log (4 * T) := by positivity
  have hD1 : 1 ≤ D := by linarith
  rw [hsplit]
  calc _ ≤ (4 * D + 3) * (A₀ * Real.log (4 * T)) + 8 * C₂ * (A₀ * Real.log (4 * T)) :=
        add_le_add hE hB
    _ ≤ K * D * Real.log (4 * T) := by
        rw [hK]
        have hlg : 0 ≤ Real.log (4 * T) := by linarith
        have e1 : (4 * D + 3) ≤ 7 * D := by linarith
        have e2 : 8 * C₂ ≤ 8 * C₂ * D := by nlinarith
        have := mul_le_mul_of_nonneg_right (add_le_add e1 e2) hlp
        nlinarith
    _ ≤ K * D * (2 * l T) := by
        have hK0 : 0 ≤ K := by rw [hK]; positivity
        gcongr
    _ = 2 * K * (Real.sqrt T * l T) := by rw [hDdef]; ring

end
end Z6

section
open Filter Asymptotics

theorem defect_littleOR (Z : Zeta23.ZeroConfig) (H : Zeta23.RiemannVonMangoldt Z) {P : Zeta23.Params}
    (hP : P.Valid) (hlam : P.lam < 1) {ψ : ℝ → ℝ} {c : ℝ}
    (hadm : ∀ T, 8 * P.w ≤ P.L T → Zeta23.AdmWindow (P.phiV ψ T) (P.L T) P.w c) :
    (fun T => ∑ᶠ ρ ∈ Z.window (T - Real.sqrt T) (2 * T + Real.sqrt T) ∩ {ρ : ℂ | ρ.re = 1 / 2},
        (Z.mult ρ : ℝ) * deltaW (P.phiV ψ T) (P.L T) T (P.d T) ρ.im)
      =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
  have hw := hP.one_le_w
  by_cases hex : ∃ T₀, 0 < T₀ ∧ 8 * P.w ≤ P.L T₀ ∧ 0 < ∫ u, P.phiV ψ T₀ u ^ 2
  · obtain ⟨T₀, hT₀, h8, hpos⟩ := hex
    have hL0 : 0 < P.L T₀ := by linarith
    refine Z6.defect_coreR Z H hP (κ := (P.L T₀)⁻¹ * ∫ u, P.phiV ψ T₀ u ^ 2) (by positivity) hadm ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hLL := Z6.L_mono hP hT₀ hT
    have hL : 0 < P.L T := by linarith
    have hm := Z6.a_mono hP hadm h8 hLL
    calc (P.L T₀)⁻¹ * (∫ u, P.phiV ψ T₀ u ^ 2) * P.L T
        ≤ (P.L T)⁻¹ * (∫ u, P.phiV ψ T u ^ 2) * P.L T := mul_le_mul_of_nonneg_right hm hL.le
      _ = ∫ u, P.phiV ψ T u ^ 2 := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  · push_neg at hex
    have hl : Tendsto Zeta23.l atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
    have hLt : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hLt.eventually_ge_atTop (8 * P.w), eventually_gt_atTop 0] with T h8 hT
    have h0 : ∫ u, P.phiV ψ T u ^ 2 = 0 :=
      le_antisymm (hex T hT h8) (MeasureTheory.integral_nonneg fun u => sq_nonneg _)
    symm
    refine finsum_mem_eq_zero_of_forall_eq_zero fun ρ _ => ?_
    rw [Z6.deltaW_eq_zero_of h0, mul_zero]

end

namespace Z9
section
open Filter Asymptotics
open Zeta23

theorem span_boundR (Z : ZeroConfig) (H : RiemannVonMangoldt Z) {P : Params} (hP : P.Valid) :
    ∃ r : ℝ → ℝ, r =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧ ∀ᶠ T in atTop,
      (T + 2 * Real.sqrt T) * P.L T / (2 * Real.pi) ≤ P.lam * (Z.N T (2 * T) : ℝ) + r T := by
  obtain ⟨C, T₀, hC⟩ := H.main
  refine ⟨fun T => P.lam * (|C| * Real.log T + (1 / Real.pi) * (Real.sqrt T * l T)), ?_, ?_⟩
  · have h1 : (fun T => |C| * Real.log T + (1 / Real.pi) * (Real.sqrt T * l T)) =o[atTop]
        fun T => T * l T :=
      (Assembly.isLittleO_log_Tl.const_mul_left |C|).add
        (Assembly.isLittleO_sqrt_mul_l_Tl.const_mul_left (1 / Real.pi))
    exact (Assembly.isLittleO_N_of_isLittleO_Tl Z H h1).const_mul_left P.lam
  · filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 0, Assembly.eventually_l_pos,
      Assembly.eventually_log_nonneg] with T hT hT0 hl hlog
    have h1 := (abs_le.mp (hC T hT)).1
    have hc := Assembly.c₀_pos
    have hℓ : l T ≤ ell1 T := by rw [Assembly.ell1_eq]; linarith
    have hpi := Real.pi_pos
    have h3 : T / (2 * Real.pi) * l T ≤ T / (2 * Real.pi) * ell1 T :=
      mul_le_mul_of_nonneg_left hℓ (by positivity)
    have h2 : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hlog
    have key : T * l T / (2 * Real.pi) ≤ (Z.N T (2 * T) : ℝ) + |C| * Real.log T := by
      have : T / (2 * Real.pi) * l T = T * l T / (2 * Real.pi) := by ring
      linarith
    have hlam := hP.lam_pos
    have hL : P.L T = P.lam * l T := rfl
    rw [hL]
    have e : (T + 2 * Real.sqrt T) * (P.lam * l T) / (2 * Real.pi)
        = P.lam * (T * l T / (2 * Real.pi)) + P.lam * ((1 / Real.pi) * (Real.sqrt T * l T)) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left key hlam.le
    nlinarith

end

section
open Filter Asymptotics Topology Real RHLinalg
open Zeta23 Zeta23.Assembly ZetaS.ProfileMoments

theorem window_littleOR (Z : ZeroConfig) (H : RiemannVonMangoldt Z) :
    (fun T => (Z.NIprime T : ℝ) - (Z.N T (2 * T) : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
  obtain ⟨A₀, hA₀, hloc⟩ := H.local_count
  obtain ⟨CII, hII⟩ := Tail.eventually_NII_le Z hA₀ hloc
  have o3 : (fun T => (NII Z T : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
    have hO : (fun T => (NII Z T : ℝ)) =O[atTop] (fun T => Real.sqrt T * l T) := by
      refine IsBigO.of_bound CII ?_
      filter_upwards [hII, Assembly.eventually_l_pos] with T h hl
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity)]
      simpa [mul_assoc] using h
    exact hO.trans_isLittleO (Assembly.isLittleO_N_of_isLittleO_Tl Z H Assembly.isLittleO_sqrt_mul_l_Tl)
  refine o3.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [NIprime_eq Z hT]
  push_cast
  ring

end

section
open Filter Asymptotics Topology RHLinalg
open Zeta23

variable (Z : ZeroConfig) (H : RiemannVonMangoldt Z) {P : Params} (hP : P.Valid) (hlam : P.lam < 1) {ψ : ℝ → ℝ}
  (heven : ∀ s, ψ (-s) = ψ s) (hcont : Continuous ψ) (hcore : ∀ s, |s| ≤ 1 / 2 → 0 ≤ ψ s ∧ ψ s ≤ 1) {c : ℝ}
  (hadm : ∀ T, 8 * P.w ≤ P.L T → AdmWindow (P.phiV ψ T) (P.L T) P.w c)
  (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s) (hb : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s ^ 2)
include hP heven hcont hcore hadm hb

include H hlam ha in

theorem hatAz_asymptoticsR (hJ : 0 ≤ XiPrime.jWin id P.lam ψ)
    (hG : (fun T => rtrace (GramV.Ghat Z P ψ T) - (Z.N T (2 * T) : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
      (fun T => frobSq (GramV.Ghat Z P ψ T) - (XiPrime.cWin id P.lam ψ)⁻¹ * (Z.N T (2 * T) : ℝ))
        =o[atTop] (fun T => (Z.N T (2 * T) : ℝ))) :
    (fun T => rtrace ((P.atV ψ T).hat T (Z.Az (P.atV ψ T) T)) - (Z.N T (2 * T) : ℝ))
      =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
    (fun T => frobSq ((P.atV ψ T).hat T (Z.Az (P.atV ψ T) T))
        - (XiPrime.cWin id P.lam ψ)⁻¹ * (Z.N T (2 * T) : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
    (fun T => (Z.NIprime T : ℝ) - (Z.N T (2 * T) : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
  have hv : ProfileMoments.CoreProfile ψ := ⟨hcont, fun s hs => (hcore s hs).1, fun s hs => (hcore s hs).2⟩
  have ha' : 1 / 2 < ∫ s in (-(1 : ℝ) / 2)..(1 / 2), ψ s := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num]; exact ha
  have hb' : 1 / 2 < ∫ s in (-(1 : ℝ) / 2)..(1 / 2), ψ s ^ 2 := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num]; exact hb
  obtain ⟨hG1, hG2⟩ := hG
  have hG3 := window_littleOR Z H
  have haV := eventually_a_ge_half hP heven hcont hcore hadm hb
  obtain ⟨A₀, hA₀, hloc⟩ := H.local_count
  obtain ⟨θ₀, hTail, Cθ, hθ⟩ := XiPrime.eventually_tailPackageV_of hP heven hadm haV Z hA₀ hloc
  have hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop := Assembly.tendsto_N_atTop Z H
  have hAGE : ∀ T, (P.atV ψ T).hat T (Z.Az (P.atV ψ T) T)
      = GramV.Ghat Z P ψ T - (P.atV ψ T).hat T (Z.Ez (P.atV ψ T) T) := by
    intro T
    simp only [GramV.Ghat, Params.hat, ZeroConfig.Ez, ← smul_sub, sub_sub_cancel]
  have hsmall : ∀ᶠ T in atTop, 2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) ≤ 1 := by
    have := (Assembly.tendsto_theta_over_L P hP.lam_pos hlam.le).const_mul (2 * |Cθ|)
    rw [mul_zero] at this
    exact this.eventually (Iic_mem_nhds one_pos)
  have hEb : ∀ᶠ T in atTop, |rtrace ((P.atV ψ T).hat T (Z.Ez (P.atV ψ T) T))| ≤ 1 ∧
      frobSq ((P.atV ψ T).hat T (Z.Ez (P.atV ψ T) T)) ≤ 1 := by
    filter_upwards [hTail, haV, hθ, hsmall, Assembly.eventually_l_pos, eventually_gt_atTop 0]
      with T hTl ha2 hθT hs hl hT0
    obtain ⟨B, hB0, htr, hfr, hBle⟩ := hTl.hat
    have hLpos : 0 < P.L T := mul_pos hP.lam_pos hl
    have hx : 0 ≤ l T * T ^ (P.lam / 2 - 1) := mul_nonneg hl.le (Real.rpow_nonneg hT0.le _)
    have hB1 : B ≤ 1 := by
      calc B ≤ θ₀ T / ((P.atV ψ T).a T * (P.atV ψ T).L T) := hBle
        _ ≤ (|Cθ| * (l T * T ^ (P.lam / 2 - 1))) / ((1 / 2) * P.L T) := by
            apply div_le_div₀ (by positivity) ?_ (by positivity) ?_
            · calc θ₀ T ≤ Cθ * l T * T ^ (P.lam / 2 - 1) := hθT
                _ = Cθ * (l T * T ^ (P.lam / 2 - 1)) := by ring
                _ ≤ |Cθ| * (l T * T ^ (P.lam / 2 - 1)) := mul_le_mul_of_nonneg_right (le_abs_self _) hx
            · exact mul_le_mul_of_nonneg_right ha2 hLpos.le
        _ = 2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) := by field_simp
        _ ≤ 1 := hs
    exact ⟨htr.trans hB1, hfr.trans (by nlinarith)⟩
  have hone : (fun _ => (1 : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
    refine IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [hNtop.eventually_ge_atTop (1 / ε), hNtop.eventually_ge_atTop 0] with T h h0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg h0]
    rw [div_le_iff₀ hε] at h; linarith
  refine ⟨?_, ?_, hG3⟩
  · have hE : (fun T => rtrace ((P.atV ψ T).hat T (Z.Ez (P.atV ψ T) T))) =o[atTop]
        (fun T => (Z.N T (2 * T) : ℝ)) :=
      (IsBigO.of_bound 1 (hEb.mono fun T h => by simpa using h.1)).trans_isLittleO hone
    refine (hG1.sub hE).congr' (Eventually.of_forall fun T => ?_) EventuallyEq.rfl
    simp only [hAGE, rtrace_sub]; ring
  · have hGb : ∀ᶠ T in atTop, frobSq (GramV.Ghat Z P ψ T)
        ≤ (|(XiPrime.cWin id P.lam ψ)⁻¹| + 1) * (Z.N T (2 * T) : ℝ) := by
      filter_upwards [hG2.bound one_pos, hNtop.eventually_ge_atTop 0] with T h h0
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, one_mul] at h
      have := (abs_le.mp h).2
      nlinarith [le_abs_self (XiPrime.cWin id P.lam ψ)⁻¹]
    have hsq : (fun T => 2 * Real.sqrt (frobSq (GramV.Ghat Z P ψ T)) + 1) =o[atTop]
        (fun T => (Z.N T (2 * T) : ℝ)) := by
      have h1 : (fun T => Real.sqrt (frobSq (GramV.Ghat Z P ψ T))) =O[atTop]
          (fun T => Real.sqrt (Z.N T (2 * T) : ℝ)) := by
        refine IsBigO.of_bound (Real.sqrt (|(XiPrime.cWin id P.lam ψ)⁻¹| + 1)) ?_
        filter_upwards [hGb, hNtop.eventually_ge_atTop 0] with T h h0
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt h
      exact ((h1.trans_isLittleO (sqrt_isLittleO hNtop)).const_mul_left 2).add hone
    have hD : (fun T => frobSq ((P.atV ψ T).hat T (Z.Az (P.atV ψ T) T)) - frobSq (GramV.Ghat Z P ψ T))
        =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
      refine IsBigO.trans_isLittleO ?_ hsq
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hEb] with T h
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, hAGE]
      exact (frobSq_close _ _ h.2).trans (le_abs_self _)
    refine (hG2.add hD).congr' (Eventually.of_forall fun T => ?_) EventuallyEq.rfl
    ring

end
end Z9

section
open Filter Asymptotics

theorem frameFamily_of_gram (Z : Zeta23.ZeroConfig) (H : Zeta23.RiemannVonMangoldt Z) {P : Zeta23.Params}
    (hP : P.Valid) (hlam : P.lam < 1) {ψ : ℝ → ℝ} (heven : ∀ s, ψ (-s) = ψ s) (hcont : Continuous ψ)
    (hcore : ∀ s, |s| ≤ 1 / 2 → 0 ≤ ψ s ∧ ψ s ≤ 1) {c : ℝ}
    (hadm : ∀ T, 8 * P.w ≤ P.L T → Zeta23.AdmWindow (P.phiV ψ T) (P.L T) P.w c)
    (ha : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s) (hb : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s ^ 2)
    (hG : (fun T => RHLinalg.rtrace (GramV.Ghat Z P ψ T) - (Z.N T (2 * T) : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
      (fun T => RHLinalg.frobSq (GramV.Ghat Z P ψ T) - (Zeta23.XiPrime.cWin id P.lam ψ)⁻¹ * (Z.N T (2 * T) : ℝ))
        =o[atTop] (fun T => (Z.N T (2 * T) : ℝ))) :
    ∃ Fm : FrameFamilyL P.lam (fun T => (Z.N T (2 * T) : ℝ)) (Rlam P.lam ψ) (kPsi ψ),
      ∃ r : ℝ → ℝ, r =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧ ∀ᶠ T in atTop,
        ((Fm.F T).NsW : ℝ) ≤ Z.Ns T (2 * T) + r T ∧
        ((Fm.F T).NdW : ℝ) ≤ Z.Nd T (2 * T) + r T ∧
        ((Fm.F T).NscW : ℝ) ≤ (Z.N0 T (2 * T) : ℝ) + Z.Ns T (2 * T) - Z.N0s T (2 * T) + r T ∧
        ((Fm.F T).sEq 1 : ℝ) ≤ Z.N0s T (2 * T) + r T := by
  classical
  choose F hF using fun T => Z9.frameAt_exists Z hP heven hadm T
  have h8 : ∀ᶠ T in atTop, 8 * P.w ≤ P.L T := Zeta23.Params.eventually_w8 hP
  have hI := Z9.eventually_int_sq_ne_zero hP heven hcont hcore hadm hb
  have hspec : ∀ᶠ T in atTop, Z9.FrameSpec Z P ψ T (F T) := by
    filter_upwards [h8, eventually_gt_atTop 0, hI] with T h1 h2 h3
    exact hF T h1 h2 h3
  have hJ := Z9.jWin_nonneg hcore hP.lam_pos.le
  obtain ⟨htr, hfr, hwin⟩ := Z9.hatAz_asymptoticsR Z H hP hlam heven hcont hcore hadm ha hb hJ hG
  rw [Z9.cWin_inv_eq_Rlam hcont] at hfr
  obtain ⟨rs, hrs, hspan⟩ := Z9.span_boundR Z H hP
  obtain ⟨e4, he4, hk4⟩ := kWin_close hP hcont hcore ha
  obtain ⟨e5, he5, hk5⟩ := kWin_dominated hP hcont hcore ha
  have hdef := defect_littleOR Z H hP hlam hadm
  have hN0 : ∀ᶠ T in atTop, (0 : ℝ) ≤ (Z.N T (2 * T) : ℝ) := Eventually.of_forall fun T => Nat.cast_nonneg _
  have hspanL : ∀ᶠ T in atTop, (F T).Λ ≤ P.lam * (Z.N T (2 * T) : ℝ) + rs T := by
    filter_upwards [hspec, hspan] with T hs h
    rw [hs.Λ_eq]; exact h
  refine ⟨{ F := F
            N_nonneg := hN0
            N_tendsto := Zeta23.Assembly.tendsto_N_atTop Z H
            trace := htr.congr' (hspec.mono fun T hs => by simp only [hs.tr_eq]) EventuallyEq.rfl
            frob := hfr.congr' (hspec.mono fun T hs => by simp only [hs.frob_eq]) EventuallyEq.rfl
            window := hwin.congr' (hspec.mono fun T hs => by simp only [hs.Nw_eq]) EventuallyEq.rfl
            span := ⟨rs, hrs, by
              filter_upwards [hspanL] with T h
              have h1 : P.lam * (Z.N T (2 * T) : ℝ) ≤ (Z.N T (2 * T) : ℝ) :=
                mul_le_of_le_one_left (Nat.cast_nonneg _) hlam.le
              linarith⟩
            defect := hdef.congr' (hspec.mono fun T hs => hs.defect_eq.symm) EventuallyEq.rfl
            kernel := ⟨e4, he4, by
              filter_upwards [hk4, hspec] with T h hs t
              rw [hs.k_eq]; exact h t⟩
            dominate := ⟨e5, he5, by
              filter_upwards [hk5, hspec] with T h hs
              rw [hs.k_eq]; exact h⟩
            lam_pos := hP.lam_pos
            lam_le_one := hlam.le
            span_lam := ⟨rs, hrs, hspanL⟩ },
    fun T => (Z.NIprime T : ℝ) - Z.N T (2 * T), hwin, ?_⟩
  filter_upwards [hspec] with T hs
  obtain ⟨h1, h2, h3, h4⟩ := Z9.count_seams Z T
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs.NsW_eq]; exact h1
  · rw [hs.NdW_eq]; exact h2
  · rw [hs.NscW_eq]; exact h3
  · rw [hs.sEq1_eq]; exact h4

end
end ZetaS

end
end

section
open Real Filter Topology

namespace ZetaS
namespace FinalD

open CosWindow

lemma integral_cos_mul (c : ℝ) : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), Real.cos (c * s) = Real.sinc (c / 2) := by
  by_cases hc : c = 0
  · subst hc; simp; norm_num
  · have h2 : c / 2 ≠ 0 := div_ne_zero hc (by norm_num)
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos, smul_eq_mul,
      show c * -(1 / 2) = -(c / 2) by ring, show c * (1 / 2) = c / 2 by ring, Real.sin_neg,
      Real.sinc_of_ne_zero h2]
    field_simp
    ring

theorem kPsi_cos (α x : ℝ) :
    kPsi (fun s => Real.cos (α * s)) x
      = (Real.sinc (Real.pi * x - α / 2) + Real.sinc (Real.pi * x + α / 2)) / (2 * Real.sinc (α / 2)) := by
  unfold kPsi
  have hprod : ∀ s : ℝ, Real.cos (α * s) * Real.cos (2 * Real.pi * x * s)
      = (Real.cos ((2 * Real.pi * x - α) * s) + Real.cos ((2 * Real.pi * x + α) * s)) / 2 := by
    intro s
    rw [show (2 * Real.pi * x - α) * s = 2 * Real.pi * x * s - α * s by ring,
      show (2 * Real.pi * x + α) * s = 2 * Real.pi * x * s + α * s by ring, Real.cos_sub, Real.cos_add]
    ring
  have hnum : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), Real.cos (α * s) * Real.cos (2 * Real.pi * x * s)
      = (Real.sinc (Real.pi * x - α / 2) + Real.sinc (Real.pi * x + α / 2)) / 2 := by
    rw [intervalIntegral.integral_congr (fun s _ => hprod s), intervalIntegral.integral_div,
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      integral_cos_mul, integral_cos_mul]
    congr 2
    · congr 1; ring
    · congr 1; ring
  rw [hnum, integral_cos_mul]
  rw [div_div]

lemma sqrt_two_half : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp
  linarith

theorem kPsi_MT (x : ℝ) :
    kPsi (fun s => Real.cos (Real.sqrt 2 * s)) x
      = (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2))
          / (2 * Real.sinc (1 / Real.sqrt 2)) := by
  rw [kPsi_cos, sqrt_two_half]

theorem Rpsi_MT :
    Rpsi (fun s => Real.cos (Real.sqrt 2 * s))
      = 1 / 2 + Real.cos (1 / Real.sqrt 2) / Real.sin (1 / Real.sqrt 2) / Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hα : Real.sqrt 2 ≠ 0 := hs.ne'
  have h1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one hs).2 h1
  have hsin : Real.sin (Real.sqrt 2 / 2) ≠ 0 := by
    rw [sqrt_two_half]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])).ne'
  have hR : Rpsi (fun s => Real.cos (Real.sqrt 2 * s)) = 2 - HC (Real.sqrt 2) := by
    have := Rquot_cosW hα
    unfold Rpsi
    unfold cosW at this
    rw [this]
    unfold HC
    ring
  rw [hR, HC_eq hα hsin, sqrt_two_half]
  have hz : Real.sqrt 2 ^ 2 / 2 - 1 = 0 := by rw [h2]; norm_num
  rw [hz, zero_div, sub_zero]
  have hc : 1 / (2 * Real.sqrt 2) + Real.sqrt 2 / 4 = 1 / Real.sqrt 2 := by
    field_simp
    linarith
  rw [hc]
  field_simp
  ring

end FinalD
end ZetaS
end

section
open scoped BigOperators
open Set

namespace OMA.ZetaPacking

noncomputable def c : ℝ := 1 / Real.sqrt 2

noncomputable def K (x : ℝ) : ℝ :=
  (Real.sinc (Real.pi * x - c) + Real.sinc (Real.pi * x + c)) /
    (2 * Real.sinc c)

set_option maxHeartbeats 800000 in
lemma c_pos : 0 < c := by unfold c; positivity

set_option maxHeartbeats 800000 in
lemma c_lt_one : c < 1 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  exact (div_lt_one hs).2 hs1

set_option maxHeartbeats 800000 in
lemma c_lt_pi_half : c < Real.pi / 2 := by
  linarith [c_lt_one, Real.pi_gt_three]

set_option maxHeartbeats 800000 in
lemma cos_c_pos : 0 < Real.cos c :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [c_pos, Real.pi_pos], c_lt_pi_half⟩

set_option maxHeartbeats 800000 in
lemma sinc_c_pos : 0 < Real.sinc c := by
  rw [Real.sinc_of_ne_zero c_pos.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi c_pos
    (by linarith [c_lt_pi_half, Real.pi_pos])) c_pos

set_option maxHeartbeats 800000 in
lemma sinc_mul (t : ℝ) : Real.sinc t * t = Real.sin t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero ht, div_mul_cancel₀ _ ht]

noncomputable def beta : ℝ := c * Real.tan c

set_option maxHeartbeats 800000 in
lemma beta_pos : 0 < beta :=
  mul_pos c_pos (Real.tan_pos_of_pos_of_lt_pi_div_two c_pos c_lt_pi_half)

set_option maxHeartbeats 800000 in
lemma zero_equation {x : ℝ} (hx : K x = 0) :
    (Real.pi * x) * Real.sin (Real.pi * x) = beta * Real.cos (Real.pi * x) := by
  have hden : 2 * Real.sinc c ≠ 0 := ne_of_gt (mul_pos (by norm_num) sinc_c_pos)
  have hsum : Real.sinc (Real.pi * x - c) + Real.sinc (Real.pi * x + c) = 0 := by
    exact (div_eq_zero_iff.mp hx).resolve_right hden
  have hp : Real.sin (Real.pi*x-c)*(Real.pi*x+c) +
      Real.sin (Real.pi*x+c)*(Real.pi*x-c) = 0 := by
    calc
      _ = (Real.sinc (Real.pi*x-c) + Real.sinc (Real.pi*x+c)) *
          (Real.pi*x-c)*(Real.pi*x+c) := by
        rw [← sinc_mul (Real.pi*x-c), ← sinc_mul (Real.pi*x+c)]
        ring
      _ = 0 := by rw [hsum]; ring
  have he : (Real.pi * x) * Real.sin (Real.pi * x) * Real.cos c =
      c * Real.cos (Real.pi * x) * Real.sin c := by
    rw [Real.sin_sub, Real.sin_add] at hp
    nlinarith [hp]
  unfold beta
  rw [Real.tan_eq_sin_div_cos]
  field_simp [cos_c_pos.ne']
  nlinarith [he]

set_option maxHeartbeats 800000 in
lemma zero_tan {x : ℝ} (hx : K x = 0) :
    Real.pi * x ≠ 0 ∧ Real.cos (Real.pi * x) ≠ 0 ∧
      Real.tan (Real.pi * x) = beta / (Real.pi * x) := by
  have he := zero_equation hx
  have ht : Real.pi * x ≠ 0 := by
    intro h
    rw [h, Real.sin_zero, Real.cos_zero] at he
    nlinarith [beta_pos]
  have hc : Real.cos (Real.pi * x) ≠ 0 := by
    intro h
    have hs : Real.sin (Real.pi * x) = 0 := by
      have : (Real.pi * x) * Real.sin (Real.pi * x) = 0 := by simpa [h] using he
      exact (mul_eq_zero.mp this).resolve_left ht
    have := Real.sin_sq_add_cos_sq (Real.pi * x)
    simp [h, hs] at this
  refine ⟨ht, hc, ?_⟩
  rw [Real.tan_eq_sin_div_cos]
  apply (div_eq_div_iff hc ht).2
  nlinarith [he]

set_option maxHeartbeats 800000 in
lemma tangent_add_cross (t s : ℝ) (hct : Real.cos t ≠ 0)
    (hcs : Real.cos s ≠ 0) (hcu : Real.cos (t+s) ≠ 0) :
    Real.tan t + Real.tan s = Real.tan (t+s)*(1-Real.tan t*Real.tan s) := by
  simp only [Real.tan_eq_sin_div_cos]
  field_simp [hct, hcs, hcu]
  rw [Real.sin_add, Real.cos_add]

set_option maxHeartbeats 800000 in
lemma ratio_obstruction (t s b : ℝ) (hb : 0 < b)
    (ht : t ≠ 0) (hs : s ≠ 0) (hu : t+s ≠ 0)
    (he : b/t+b/s = b/(t+s)*(1-b/t*(b/s))) : False := by
  have hpoly : b*(t^2+t*s+s^2+b^2) = 0 := by
    field_simp [ht, hs, hu] at he
    nlinarith [he]
  have hzq := (mul_eq_zero.mp hpoly).resolve_left hb.ne'
  nlinarith [sq_nonneg (t+s), sq_nonneg t, sq_nonneg s, sq_pos_of_pos hb]

set_option maxHeartbeats 800000 in
lemma no_three_zeros (x y : ℝ) : ¬ (K x = 0 ∧ K y = 0 ∧ K (x + y) = 0) := by
  rintro ⟨hx, hy, hz⟩
  obtain ⟨ht, hct, htan⟩ := zero_tan hx
  obtain ⟨hs, hcs, hsan⟩ := zero_tan hy
  obtain ⟨hu, hcu, huan⟩ := zero_tan hz
  rw [mul_add] at hu hcu huan
  have hadd := tangent_add_cross (Real.pi*x) (Real.pi*y) hct hcs hcu
  rw [htan, hsan, huan] at hadd
  exact ratio_obstruction _ _ _ beta_pos ht hs hu hadd

set_option maxHeartbeats 800000 in
lemma continuous_K : Continuous K := by
  unfold K
  exact ((Real.continuous_sinc.comp ((continuous_const.mul continuous_id).sub continuous_const)).add
    (Real.continuous_sinc.comp ((continuous_const.mul continuous_id).add continuous_const))).div_const _

set_option maxHeartbeats 800000 in
lemma energy_pos (x y : ℝ) : 0 < (K x)^2 + (K y)^2 + (K (x+y))^2 := by
  have hx := sq_nonneg (K x)
  have hy := sq_nonneg (K y)
  have hz := sq_nonneg (K (x+y))
  by_contra h
  have hle : (K x)^2 + (K y)^2 + (K (x+y))^2 ≤ 0 := le_of_not_gt h
  have hx0 : K x = 0 := by nlinarith
  have hy0 : K y = 0 := by nlinarith
  have hz0 : K (x+y) = 0 := by nlinarith
  exact no_three_zeros x y ⟨hx0, hy0, hz0⟩

set_option maxHeartbeats 800000 in
lemma uniform_energy : ∃ η : ℝ, 0 < η ∧ ∀ u v w : ℝ,
    |u-v| ≤ 100 → |v-w| ≤ 100 →
      η ≤ (K (u-v))^2 + (K (v-w))^2 + (K (u-w))^2 := by
  let E : ℝ × ℝ → ℝ := fun p => (K p.1)^2 + (K p.2)^2 + (K (p.1+p.2))^2
  have hE : Continuous E := by
    exact (((continuous_K.comp continuous_fst).pow 2).add
      ((continuous_K.comp continuous_snd).pow 2)).add
        ((continuous_K.comp (continuous_fst.add continuous_snd)).pow 2)
  obtain ⟨η, hη, hbound⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
      (f := E) (s := Set.Icc (-100 : ℝ) 100 ×ˢ Set.Icc (-100 : ℝ) 100)
      hE.continuousOn (fun p _ => energy_pos p.1 p.2)
  refine ⟨η, hη, ?_⟩
  intro u v w huv hvw
  have hb := hbound (u-v, v-w) ⟨abs_le.mp huv, abs_le.mp hvw⟩
  dsimp [E] at hb
  have he : u-v+(v-w) = u-w := by ring
  simpa only [he] using hb

set_option maxHeartbeats 800000 in
lemma group_fibers {X B : Type*} [Fintype X] [Fintype B] (f : X → B) :
    ∃ (n : ℕ) (q : Fin n → Fin 3 → X),
      Function.Injective (fun p : Fin n × Fin 3 => q p.1 p.2) ∧
      (∀ i j k, f (q i j) = f (q i k)) ∧
      Fintype.card X ≤ 3*n + 2*Fintype.card B := by
  classical
  let C : B → Type _ := fun b => {x : X // f x = b}
  let I := (b : B) × Fin (Fintype.card (C b) / 3)
  let pick (i : I) (j : Fin 3) : C i.1 :=
    (Fintype.equivFin (C i.1)).symm ⟨3*i.2.val+j.val, by
      have hi := i.2.isLt
      have hj := j.isLt
      omega⟩
  let q (i : I) (j : Fin 3) : X := (pick i j).val
  have hf (i : I) (j : Fin 3) : f (q i j) = i.1 := (pick i j).property
  have hq : Function.Injective (fun p : I × Fin 3 => q p.1 p.2) := by
    rintro ⟨⟨b,i⟩,j⟩ ⟨⟨b',i'⟩,j'⟩ h
    have hb : b = b' := (hf ⟨b,i⟩ j).symm.trans ((congrArg f h).trans (hf ⟨b',i'⟩ j'))
    subst b'
    have he : pick ⟨b,i⟩ j = pick ⟨b,i'⟩ j' := Subtype.ext h
    have hv := congrArg (fun z => ((Fintype.equivFin (C b)) z).val) he
    simp only [pick, Equiv.apply_symm_apply] at hv
    have hi : i = i' := Fin.ext (by omega)
    have hj : j = j' := Fin.ext (by omega)
    subst i'
    subst j'
    rfl
  have hcard : Fintype.card X = ∑ b, Fintype.card (C b) := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  have hI : Fintype.card I = ∑ b, Fintype.card (C b) / 3 := by
    simp [I]
  have hcount : Fintype.card X ≤ 3*Fintype.card I + 2*Fintype.card B := by
    rw [hcard, hI, Finset.mul_sum]
    calc
      ∑ b, Fintype.card (C b) ≤ ∑ b, (3*(Fintype.card (C b)/3)+2) := by
        apply Finset.sum_le_sum
        intro b _
        omega
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  refine ⟨Fintype.card I, fun i j => q ((Fintype.equivFin I).symm i) j, ?_, ?_, hcount⟩
  · intro p p' he
    have he' : ((Fintype.equivFin I).symm p.1, p.2) =
        ((Fintype.equivFin I).symm p'.1, p'.2) := hq he
    have hi := congrArg (fun z : I × Fin 3 => (Fintype.equivFin I) z.1) he'
    have hj := congrArg Prod.snd he'
    exact Prod.ext (by simpa using hi) hj
  · intro i j k
    exact (hf _ _).trans (hf _ _).symm

set_option maxHeartbeats 800000 in
lemma pack_interval (Y : Finset ℝ) (a : ℝ) (hm : 100 ≤ Y.card)
    (hY : ∀ y ∈ Y, a ≤ y ∧ y ≤ a+4*Y.card) :
    ∃ (n : ℕ) (x : Fin n → Fin 3 → ℝ),
      (∀ i j, x i j ∈ Y) ∧
      Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) ∧
      (∀ i j k, |x i j-x i k| ≤ 100) ∧ Y.card ≤ 4*n := by
  classical
  let B := Y.card/25+1
  have htop : (4 : ℝ)*Y.card < 100*(B : ℝ) := by
    exact_mod_cast (show 4*Y.card < 100*B by dsimp [B]; omega)
  let bucket (y : Y) : Fin B := ⟨⌊((y:ℝ)-a)/100⌋₊, by
    apply (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hY y y.property).1)
      (by norm_num : (0:ℝ) ≤ 100))).2
    have hy := (hY y y.property).2
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<100)).2
    nlinarith⟩
  obtain ⟨n,q,hq,hb,hcount⟩ := group_fibers bucket
  refine ⟨n, fun i j => (q i j).val, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (q i j).property
  · intro p p' he
    exact hq (Subtype.ext he)
  · intro i j k
    have he : ⌊((q i j : ℝ)-a)/100⌋₊ = ⌊((q i k : ℝ)-a)/100⌋₊ :=
      congrArg Fin.val (hb i j k)
    have hj0 := (hY (q i j) (q i j).property).1
    have hk0 := (hY (q i k) (q i k).property).1
    have hjlo := Nat.floor_le (div_nonneg (sub_nonneg.mpr hj0)
      (by norm_num : (0:ℝ) ≤ 100))
    have hklo := Nat.floor_le (div_nonneg (sub_nonneg.mpr hk0)
      (by norm_num : (0:ℝ) ≤ 100))
    have hjhi := Nat.lt_floor_add_one (((q i j : ℝ)-a)/100)
    have hkhi := Nat.lt_floor_add_one (((q i k : ℝ)-a)/100)
    rw [he] at hjlo hjhi
    apply abs_le.mpr
    constructor <;> linarith
  · simp only [Fintype.card_coe, Fintype.card_fin] at hcount
    dsimp [B] at hcount
    omega

set_option maxHeartbeats 800000 in
theorem packing :
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℕ, ∀ (Y : Finset ℝ) (a : ℝ), M ≤ Y.card →
      (∀ y ∈ Y, a ≤ y ∧ y ≤ a+4*Y.card) →
      ∃ (n : ℕ) (x : Fin n → Fin 3 → ℝ),
        (∀ i j, x i j ∈ Y) ∧
        Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) ∧
        (∀ i j k, |x i j-x i k| ≤ 100) ∧
        b*Y.card ≤ (∑ i, ((K (x i 0-x i 1))^2 +
          (K (x i 1-x i 2))^2 + (K (x i 0-x i 2))^2))/4 := by
  classical
  obtain ⟨η,hη,henergy⟩ := uniform_energy
  refine ⟨η/16, by positivity, 100, ?_⟩
  intro Y a hm hY
  obtain ⟨n,x,hx,hi,hd,hn⟩ := pack_interval Y a hm hY
  refine ⟨n,x,hx,hi,hd,?_⟩
  have hs : (n:ℝ)*η ≤ ∑ i, ((K (x i 0-x i 1))^2 +
      (K (x i 1-x i 2))^2 + (K (x i 0-x i 2))^2) := by
    calc
      (n:ℝ)*η = ∑ _i : Fin n, η := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => henergy _ _ _ (hd i 0 1) (hd i 1 2))
  have hn' : (Y.card:ℝ) ≤ 4*n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hn' hη.le
  nlinarith

end OMA.ZetaPacking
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

noncomputable def RMT : ℝ := 1 / 2 + Real.cos (1 / Real.sqrt 2) / Real.sin (1 / Real.sqrt 2) / Real.sqrt 2

lemma sqrt_two_facts : 0 < Real.sqrt 2 ∧ 1 < Real.sqrt 2 ∧ Real.sqrt 2 ≤ 8 / 5 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨hs, by nlinarith, ?_⟩
  by_contra h
  push_neg at h
  nlinarith

lemma RMT_bounds : 1 / 2 < RMT ∧ RMT < 3 / 2 := by
  obtain ⟨hs, hs1, -⟩ := sqrt_two_facts
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hx0 : 0 < 1 / Real.sqrt 2 := by positivity
  have hx1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hs).2 hs1
  have hxpi : 1 / Real.sqrt 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin (1 / Real.sqrt 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_gt_three])
  have hcos : 0 < Real.cos (1 / Real.sqrt 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have htan := Real.lt_tan hx0 hxpi
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
  unfold RMT
  constructor
  · have : 0 < Real.cos (1 / Real.sqrt 2) / Real.sin (1 / Real.sqrt 2) / Real.sqrt 2 := by positivity
    linarith
  · have hlt : Real.cos (1 / Real.sqrt 2) / Real.sin (1 / Real.sqrt 2) / Real.sqrt 2 < 1 := by
      rw [div_div, div_lt_one (by positivity)]
      have e : 1 / Real.sqrt 2 * Real.cos (1 / Real.sqrt 2) * Real.sqrt 2 = Real.cos (1 / Real.sqrt 2) := by
        field_simp
      nlinarith
    linarith

lemma packing_psiMT : ∃ b : ℝ, 0 < b ∧ ∃ M : ℕ, TriplePacking (kPsi psiMT) b M := by
  obtain ⟨b, hb, M, h⟩ := OMA.ZetaPacking.packing
  refine ⟨b, hb, M, ?_⟩
  have hk : kPsi psiMT = OMA.ZetaPacking.K := by
    funext x
    unfold psiMT OMA.ZetaPacking.K OMA.ZetaPacking.c
    exact kPsi_MT x
  rw [hk]
  intro Y a hM hY
  obtain ⟨n, x, hx, hi, -, hsum⟩ := h Y a hM hY
  exact ⟨n, x, hx, hi, hsum⟩

theorem distinct_of_gram (Z : Zeta23.ZeroConfig) (H : Zeta23.RiemannVonMangoldt Z)
    (hG : ∀ lam : ℝ, 0 < lam → lam < 1 →
      (fun T => RHLinalg.rtrace (GramV.Ghat Z (Zeta23.paramsOf Zeta23.stdProfile lam) psiMT T) - (Z.N T (2 * T) : ℝ))
          =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
      (fun T => RHLinalg.frobSq (GramV.Ghat Z (Zeta23.paramsOf Zeta23.stdProfile lam) psiMT T)
          - Rlam lam psiMT * (Z.N T (2 * T) : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ))) :
    ∃ c : ℝ, (3 - RMT) / 2 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T in atTop, (c - ε) * (Z.N T (2 * T) : ℝ) ≤ (Z.Nd T (2 * T) : ℝ) := by
  obtain ⟨hs, hs1, hα1⟩ := sqrt_two_facts
  obtain ⟨hR1, hR2⟩ := RMT_bounds
  obtain ⟨b, hb, M, hp⟩ := packing_psiMT
  have hRpsi : Rpsi psiMT = RMT := Rpsi_MT
  have ha : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), psiMT u) ≠ 0 := by
    have := CosWindow.integral_cosW hs.ne'
    have h2 := ZSeam.half_lt_aC hs hα1
    unfold CosWindow.cosW at this
    unfold psiMT
    rw [this]
    linarith
  have hlim := tendsto_Rlam_one psiMT ha
  rw [hRpsi] at hlim

  set δ : ℝ := min (min (1 / 2) (3 / 2 - RMT)) (b / (4 * (1 + 2 * b))) with hδ
  have hδ0 : 0 < δ := by
    refine lt_min (lt_min (by norm_num) (by linarith)) ?_
    positivity
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 3 / 2 - RMT := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ * (1 + 2 * b) ≤ b / 4 := by
    have h : δ ≤ b / (4 * (1 + 2 * b)) := min_le_right _ _
    have hpos : (0 : ℝ) < 1 + 2 * b := by positivity
    calc δ * (1 + 2 * b) ≤ b / (4 * (1 + 2 * b)) * (1 + 2 * b) := mul_le_mul_of_nonneg_right h hpos.le
      _ = b / 4 := by field_simp
  have hev : ∀ᶠ lam in 𝓝[<] (1 : ℝ), |Rlam lam psiMT - RMT| < δ ∧ 0 < lam ∧ lam < 1 := by
    have h1 : ∀ᶠ lam in 𝓝[<] (1 : ℝ), |Rlam lam psiMT - RMT| < δ := by
      have := (Metric.tendsto_nhds.mp hlim) δ hδ0
      simpa [Real.dist_eq] using this
    have h2 : ∀ᶠ lam in 𝓝[<] (1 : ℝ), 0 < lam :=
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1)) (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have h3 : ∀ᶠ lam in 𝓝[<] (1 : ℝ), lam < 1 := eventually_mem_nhdsWithin
    filter_upwards [h1, h2, h3] with lam a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨lam, hRl, hl0, hl1⟩ := hev.exists
  have hRl' := abs_lt.mp hRl
  have hR0 : 0 ≤ Rlam lam psiMT := by linarith
  have hR32 : Rlam lam psiMT ≤ 3 / 2 := by linarith

  have hP : (Zeta23.paramsOf Zeta23.stdProfile lam).Valid :=
    Zeta23.paramsOf_valid Zeta23.taperProfile_stdProfile hl0 hl1.le
  have hcp := WindowInstances.coreProfile_cosW hs hα1
  obtain ⟨hG1, hG2⟩ := hG lam hl0 hl1
  have hG2' : (fun T => RHLinalg.frobSq (GramV.Ghat Z (Zeta23.paramsOf Zeta23.stdProfile lam) psiMT T)
      - (Zeta23.XiPrime.cWin id (Zeta23.paramsOf Zeta23.stdProfile lam).lam psiMT)⁻¹ * (Z.N T (2 * T) : ℝ))
        =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
    have hcont : Continuous psiMT := hcp.cont
    rw [Z9.cWin_inv_eq_Rlam hcont]
    exact hG2
  obtain ⟨Fm, r, hr, hseam⟩ := frameFamily_of_gram Z H hP hl1
    (ψ := psiMT) (CosWindow.cosW_even (Real.sqrt 2)) hcp.cont (fun s hs' => ⟨hcp.nonneg s hs', hcp.le_one s hs'⟩)
    (fun T hT => CosWindow.admWindow_phiV_cos hP hs hα1 hT)
    (by
      have := CosWindow.integral_cosW hs.ne'
      unfold CosWindow.cosW at this
      unfold psiMT
      rw [this]; exact ZSeam.half_lt_aC hs hα1)
    (by
      have := CosWindow.integral_cosW_sq hs.ne'
      unfold CosWindow.cosW at this
      unfold psiMT
      rw [this]; exact WindowInstances.half_lt_bC hs hα1)
    ⟨hG1, hG2'⟩
  have h2R : (1 / 2 : ℝ) < 2 - RMT := by linarith
  have hbR : b * (1 / 2) < b * (2 - RMT) := mul_lt_mul_of_pos_left h2R hb
  refine ⟨(3 - RMT) / 2 + b * (2 - RMT) / 2, by linarith, fun ε hε => ?_⟩
  have hfd := frame_distinct Fm hR0 hR32 hb hp (half_pos hε)
  filter_upwards [hfd, hseam, hr.def (half_pos hε), Fm.N_nonneg] with T h1 h2 h3 hN0
  have hN0' : (0 : ℝ) ≤ (Z.N T (2 * T) : ℝ) := hN0
  have hNd : ((Fm.F T).NdW : ℝ) ≤ (Z.Nd T (2 * T) : ℝ) + r T := h2.2.1
  have h1' : ((3 - Rlam lam psiMT) / 2 + b * (2 - Rlam lam psiMT) - ε / 2) * (Z.N T (2 * T) : ℝ)
      ≤ ((Fm.F T).NdW : ℝ) := h1
  have h3a : |r T| ≤ ε / 2 * (Z.N T (2 * T) : ℝ) := by
    have := h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    rwa [abs_of_nonneg hN0'] at this
  have h3' := (abs_le.mp h3a).2
  have hprod : (Rlam lam psiMT - RMT) * (1 / 2 + b) < δ * (1 / 2 + b) :=
    mul_lt_mul_of_pos_right hRl'.2 (by positivity)
  have hc : (3 - RMT) / 2 + b * (2 - RMT) / 2 ≤ (3 - Rlam lam psiMT) / 2 + b * (2 - Rlam lam psiMT) := by
    nlinarith
  have hcN := mul_le_mul_of_nonneg_right hc hN0'
  linarith

end FinalD
end ZetaS
end

section
open Filter Asymptotics Topology

namespace OMALeaf

open Zeta23 ZetaS ZetaS.FinalD RHLinalg

lemma zerosIn_eq (a b : ℝ) : Zeta23.zerosIn a b = ZetaZeros.nontrivialZeros riemannZeta a b := by
  ext ρ
  simp only [Zeta23.zerosIn, Zeta23.IsNontrivialZero, ZetaZeros.nontrivialZeros, Set.mem_setOf_eq]
  tauto

lemma N_eq (a b : ℝ) : zetaZeroConfig.N a b = ZetaZeros.N riemannZeta a b := by
  rw [zetaZeroConfig_N]
  unfold Zeta23.Ncount ZetaZeros.N Complex.zeroCountOn
  rw [zerosIn_eq]
  rfl

lemma Nd_eq (a b : ℝ) : zetaZeroConfig.Nd a b = ZetaZeros.Nd riemannZeta a b := by
  rw [zetaZeroConfig_Nd]
  unfold Zeta23.Ndist ZetaZeros.Nd
  rw [zerosIn_eq]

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

noncomputable def cw (lam T : ℝ) : ℝ := Lw lam T * ∫ u : ℝ, Vw lam T u ^ 2

variable {lam : ℝ}

lemma psiMT_even (s : ℝ) : psiMT (-s) = psiMT s := by
  unfold psiMT; rw [mul_neg, Real.cos_neg]

lemma phi_eq (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T u : ℝ) :
    ((paramsOf stdProfile lam).atV psiMT T).phi T u = Vw lam T u := by
  have hP : (paramsOf stdProfile lam).Valid := paramsOf_valid taperProfile_stdProfile hl0 hl1
  rw [Params.atV_phi_valid T hP psiMT_even, Params.phiV_eq]
  show Real.sqrt (max 0 (psiMT (u / (lam * Zeta23.l T)))) * stdProfile ((lam * Zeta23.l T / 2 - |u|) / 1) = _
  rw [div_one]
  rfl

lemma phiHat_eq (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T : ℝ) (z : ℂ) :
    ((paramsOf stdProfile lam).atV psiMT T).phiHat T z = Fw lam T z := by
  unfold Params.phiHat paperFT Fw
  simp only [phi_eq hl0 hl1]

lemma Gz_eq (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T : ℝ) (k l : Fin (dw lam T)) :
    zetaZeroConfig.Gz ((paramsOf stdProfile lam).atV psiMT T) T k l = Gw lam T k l := by
  unfold ZeroConfig.Gz Gw
  refine tsum_congr fun ρ => ?_
  unfold ZeroConfig.Gsummand
  rw [phiHat_eq hl0 hl1, phiHat_eq hl0 hl1]
  have ht : ∀ j : Fin (dw lam T), (((paramsOf stdProfile lam).atV psiMT T).tau T ((j : ℕ) : ℤ))
      = T + (j : ℕ) * (2 * Real.pi / Lw lam T) := by
    intro j
    show T + (((j : ℕ) : ℤ) : ℝ) * (2 * Real.pi / (lam * Zeta23.l T)) = _
    push_cast
    rfl
  rw [ht k, ht l]
  rfl

lemma norm_const_eq (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T : ℝ) :
    ((paramsOf stdProfile lam).atV psiMT T).a T * ((paramsOf stdProfile lam).atV psiMT T).L T ^ 2 = cw lam T := by
  have hL : ((paramsOf stdProfile lam).atV psiMT T).L T = Lw lam T := rfl
  unfold Params.a cw
  rw [hL]
  simp only [phi_eq hl0 hl1]
  by_cases h : Lw lam T = 0
  · rw [h]; simp
  · field_simp

theorem rtrace_Ghat (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T : ℝ) :
    rtrace (GramV.Ghat zetaZeroConfig (paramsOf stdProfile lam) psiMT T)
      = (∑ k ∈ Finset.range (dw lam T), Gw lam T k k).re / cw lam T := by
  unfold GramV.Ghat
  rw [Assembly.hat_eq, Assembly.rtrace_smul_ofReal, norm_const_eq hl0 hl1]
  unfold rtrace
  rw [Matrix.trace]
  have : ∑ i : Fin (dw lam T),
      (zetaZeroConfig.Gz ((paramsOf stdProfile lam).atV psiMT T) T).diag i
        = ∑ k ∈ Finset.range (dw lam T), Gw lam T k k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => Gw lam T k k)]
    exact Finset.sum_congr rfl fun i _ => Gz_eq hl0 hl1 T i i
  show (cw lam T)⁻¹ * RCLike.re (∑ i : Fin (dw lam T),
      (zetaZeroConfig.Gz ((paramsOf stdProfile lam).atV psiMT T) T).diag i) = _
  rw [this]
  simp [div_eq_inv_mul]

theorem frobSq_Ghat (hl0 : 0 < lam) (hl1 : lam ≤ 1) (T : ℝ) :
    frobSq (GramV.Ghat zetaZeroConfig (paramsOf stdProfile lam) psiMT T)
      = (∑ k ∈ Finset.range (dw lam T), ∑ l ∈ Finset.range (dw lam T), ‖Gw lam T k l‖ ^ 2) / cw lam T ^ 2 := by
  unfold GramV.Ghat
  rw [Assembly.hat_eq, Assembly.frobSq_smul_ofReal, norm_const_eq hl0 hl1, Assembly.frobSq_eq_sum_norm_sq]
  have : ∑ i : Fin (dw lam T), ∑ j : Fin (dw lam T),
      ‖zetaZeroConfig.Gz ((paramsOf stdProfile lam).atV psiMT T) T i j‖ ^ 2
        = ∑ k ∈ Finset.range (dw lam T), ∑ l ∈ Finset.range (dw lam T), ‖Gw lam T k l‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range (dw lam T), ‖Gw lam T k l‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun l => ‖Gw lam T i l‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by rw [Gz_eq hl0 hl1 T i j]
  show ((cw lam T)⁻¹) ^ 2 * (∑ i : Fin (dw lam T), ∑ j : Fin (dw lam T),
      ‖zetaZeroConfig.Gz ((paramsOf stdProfile lam).atV psiMT T) T i j‖ ^ 2) = _
  rw [this]
  field_simp

end OMALeaf
end

section
open Filter Asymptotics Topology

namespace OMALeaf

open Zeta23 ZetaS ZetaS.FinalD RHLinalg

noncomputable def Mw (T : ℝ) : ℝ := T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) + 2 * Real.log 2 - 1)

def StmtRvM : Prop :=
  (∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(ZetaZeros.N riemannZeta T (2 * T) : ℝ)
        - T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) + 2 * Real.log 2 - 1)| ≤ C * Real.log T) ∧
  ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (ZetaZeros.N riemannZeta t (t + 1) : ℝ) ≤ A * Real.log (|t| + 3)

def StmtU : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    (fun T => (∑ k ∈ Finset.range (dw lam T), Gw lam T k k).re / cw lam T - Mw T) =o[atTop] Mw ∧
    (fun T => (∑ k ∈ Finset.range (dw lam T), ∑ l ∈ Finset.range (dw lam T), ‖Gw lam T k l‖ ^ 2) / cw lam T ^ 2
        - Rlam lam psiMT * Mw T) =o[atTop] Mw

lemma Mw_eq (T : ℝ) : Mw T = T / (2 * Real.pi) * ell1 T := rfl

lemma Mw_isBigO : Mw =O[atTop] fun T => T * Zeta23.l T := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Assembly.eventually_one_le_l, eventually_ge_atTop (0 : ℝ)] with T hl hT
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he0 : 0 ≤ ell1 T := by unfold ell1; linarith
  have he1 : ell1 T ≤ 3 * Zeta23.l T := by unfold ell1; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Mw_eq, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    one_mul]
  have h1 : T / (2 * Real.pi) ≤ T / 6 := by
    apply div_le_div_of_nonneg_left hT (by norm_num) (by linarith)
  calc T / (2 * Real.pi) * ell1 T ≤ T / 6 * (3 * Zeta23.l T) :=
        mul_le_mul h1 he1 he0 (by positivity)
    _ ≤ T * Zeta23.l T := by nlinarith [mul_nonneg hT (by linarith : (0 : ℝ) ≤ Zeta23.l T)]

lemma littleO_M_to_N (HR : RiemannVonMangoldt zetaZeroConfig) :
    (∀ f : ℝ → ℝ, f =o[atTop] Mw → f =o[atTop] fun T => (zetaZeroConfig.N T (2 * T) : ℝ)) ∧
    (fun T => (zetaZeroConfig.N T (2 * T) : ℝ) - Mw T) =o[atTop] fun T => (zetaZeroConfig.N T (2 * T) : ℝ) := by
  have h1 : ∀ f : ℝ → ℝ, f =o[atTop] Mw → f =o[atTop] fun T => (zetaZeroConfig.N T (2 * T) : ℝ) :=
    fun f hf => Assembly.isLittleO_N_of_isLittleO_Tl zetaZeroConfig HR (hf.trans_isBigO Mw_isBigO)
  refine ⟨h1, ?_⟩
  obtain ⟨C, T₀, hC⟩ := HR.main
  have hO : (fun T => (zetaZeroConfig.N T (2 * T) : ℝ) - Mw T) =O[atTop] Real.log := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop T₀, Assembly.eventually_log_nonneg] with T hT hlog
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog]
    exact (hC T hT).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hlog)
  exact Assembly.isLittleO_N_of_isLittleO_Tl zetaZeroConfig HR (hO.trans_isLittleO Assembly.isLittleO_log_Tl)

lemma mt_inv_eq : ZetaZeros.montgomeryTaylorConst⁻¹ = RMT := by
  obtain ⟨hs, hs1, -⟩ := sqrt_two_facts
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hx0 : 0 < 1 / Real.sqrt 2 := by positivity
  have hx1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hs).2 hs1
  have hsin : 0 < Real.sin (1 / Real.sqrt 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_gt_three])
  have hcos : 0 < Real.cos (1 / Real.sqrt 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  unfold ZetaZeros.montgomeryTaylorConst RMT
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [h2]

theorem leafD2 (hR : StmtRvM) (hU : StmtU) :
    ∃ c > (3 - ZetaZeros.montgomeryTaylorConst⁻¹) / 2, ∃ o : ℝ → ℝ,
      o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * ZetaZeros.N riemannZeta T (2 * T) ≤ ZetaZeros.Nd riemannZeta T (2 * T) := by
  classical
  have HR : RiemannVonMangoldt zetaZeroConfig := by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, T₀, h⟩ := hR.1
      exact ⟨C, T₀, fun T hT => by rw [N_eq]; exact h T hT⟩
    · obtain ⟨A, hA, h⟩ := hR.2
      exact ⟨A, hA, fun t => by rw [N_eq]; exact h t⟩
  obtain ⟨hMN, hNM⟩ := littleO_M_to_N HR
  have hG : ∀ lam : ℝ, 0 < lam → lam < 1 →
      (fun T => rtrace (GramV.Ghat zetaZeroConfig (paramsOf stdProfile lam) psiMT T)
          - (zetaZeroConfig.N T (2 * T) : ℝ)) =o[atTop] (fun T => (zetaZeroConfig.N T (2 * T) : ℝ)) ∧
      (fun T => frobSq (GramV.Ghat zetaZeroConfig (paramsOf stdProfile lam) psiMT T)
          - Rlam lam psiMT * (zetaZeroConfig.N T (2 * T) : ℝ))
        =o[atTop] (fun T => (zetaZeroConfig.N T (2 * T) : ℝ)) := by
    intro lam h0 h1
    obtain ⟨hU1, hU2⟩ := hU lam h0 h1
    constructor
    · have := (hMN _ hU1).sub hNM
      refine this.congr_left fun T => ?_
      rw [rtrace_Ghat h0 h1.le]
      ring
    · have := (hMN _ hU2).sub (hNM.const_mul_left (Rlam lam psiMT))
      refine this.congr_left fun T => ?_
      rw [frobSq_Ghat h0 h1.le]
      ring
  obtain ⟨c, hc, h⟩ := distinct_of_gram zetaZeroConfig HR hG
  rw [← mt_inv_eq] at hc
  set ε : ℝ := (c - (3 - ZetaZeros.montgomeryTaylorConst⁻¹) / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set c' : ℝ := c - ε with hc'
  have hev : ∀ᶠ T : ℝ in atTop,
      c' * ZetaZeros.N riemannZeta T (2 * T) ≤ ZetaZeros.Nd riemannZeta T (2 * T) := by
    filter_upwards [h ε hε0] with T hT
    rw [← N_eq, ← Nd_eq]
    exact hT
  refine ⟨c', by rw [hc', hε]; linarith, fun T => if c' * ZetaZeros.N riemannZeta T (2 * T) ≤
      ZetaZeros.Nd riemannZeta T (2 * T) then 0 else c', ?_, ?_⟩
  · apply (Asymptotics.isLittleO_one_iff ℝ).2
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with T hT using (if_pos hT).symm
  · intro T _
    dsimp only
    split_ifs with hT
    · simpa using hT
    · simp

end OMALeaf
end

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R2.H3 :=
  fun h1 h2 => OMALeaf.leafD2 h1 h2
