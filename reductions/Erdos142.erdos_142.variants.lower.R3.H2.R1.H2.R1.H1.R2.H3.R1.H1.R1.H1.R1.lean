import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1
import Mathlib

/-! The two estimates use the manuscript dimension (s+1)(s+3). A fixed maximizing set is selected before the density threshold, and its indicator supplies the final score. OpenAI supplied the mathematics and original source. Thomas Fredrickson with Codex supplied the registry port. -/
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
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1
open Real Filter MvPolynomial Erdos142 Set
open scoped BigOperators NNReal Topology Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R3
def H1 : Prop :=
∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∃ (C : ℕ) (H : ℝ), 2 ≤ C ∧ 1 < H ∧ ∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    P ((p+2)^(C+1)) a (H*a) ⌊(p+2)^C⌋₊

/-- Relative power supplies both the gain update and the final interval slice. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∀ H > (1:ℝ), ∃ (κ : ℝ) (E : ℕ), 0 < κ ∧ κ < 1 ∧ 1 ≤ κ^2*H ∧ 2 ≤ E ∧
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → (n:ℝ) ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 → P x a b D →
    (∀ (N : ℕ) (V : Finset ℕ), 1 < N → V.Nonempty → V ⊆ Finset.range N →
      (¬ ∃ u q : ℕ, 0 < q ∧ ∀ i < k, u+i*q ∈ V) → (V.card:ℝ)/N = 2*a → exp ((2+x)^E) ≤ N →
      Q Unit ((2+x)^E) (κ*b) (fun _ => N) (fun t => if (t ()).toNat ∈ V then 1 else 0) D) ∧
    (∀ G : ℝ, b = G*a → 1 ≤ G → G*b ≤ 1 → P x b (G*b) D →
      P ((2+x)^(E+1)) a (κ*G*b) ((s+1)*D))


lemma level_from_boxes (seed : H1) (relative : H2) :
∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n₀ := (s+1)*(s+3)
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ (C E : ℕ) (κ H : ℝ), 1 ≤ C ∧ 2 ≤ E ∧ 0 < κ ∧ κ < 1 ∧ 1 < H ∧ 1 ≤ κ^2*H ∧
  ∀ (p : ℝ) (j N : ℕ) (V : Finset ℕ), 2 ≤ p → (n₀ : ℝ) ≤ p → 1 < N →
    V.Nonempty → V ⊆ Finset.range N → V.card = r k N →
    (¬ ∃ a q : ℕ, 0 < q ∧ ∀ i < k, a+i*q ∈ V) →
    let α := (V.card : ℝ)/N
    let G := κ⁻¹*(κ*H)^(2^j)
    let x := Nat.rec ((2+p)^(C+1)) (fun _ y => (2+y)^(E+1)) j
    let U := (2+x)^E
    exp (-p) = α/2 → G^2*exp (-p) ≤ 1 → exp U ≤ N →
    ∃ (d M a q : ℕ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧ (∀ i < M, a+q*i < N) ∧
      d ≤ (s+1)^j*⌊(p+2)^C⌋₊ ∧ log N-U ≤ log M ∧
      exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val ∈ V then 1 else 0) - (κ*H)^(2^j)/2*α)*g i.val := by
  classical
  intro k hk s n patch
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D

  obtain ⟨C,H,hC,hH,initial⟩ := seed k hk
  obtain ⟨κ,E,hκ,hκ1,hκH,hE,power⟩ := relative k hk H hH
  refine ⟨C,E,κ,H,by omega,hE,hκ,hκ1,hH,hκH,?_⟩
  intro p j N V hp hn hN hne hsub hmax hfree α G x U hα hlow hsize
  let X : ℕ → ℝ := Nat.rec ((2+p)^(C+1)) (fun _ y => (2+y)^(E+1))
  let g : ℕ → ℝ := Nat.rec H (fun _ y => κ*y^2)
  let D := fun i : ℕ => (s+1)^i * ⌊(p+2)^C⌋₊
  have hX (i : ℕ) : p ≤ X i := by
    induction i with
    | zero =>
      change p ≤ (2+p)^(C+1)
      have h := pow_le_pow_right₀ (by linarith : 1 ≤ 2+p) (by omega : 1 ≤ C+1)
      rw [pow_one] at h; linarith
    | succ i ih =>
      change p ≤ (2+X i)^(E+1)
      have h := pow_le_pow_right₀ (by linarith : 1 ≤ 2+X i) (by omega : 1 ≤ E+1)
      rw [pow_one] at h; linarith
  have hg (i : ℕ) : 1 < g i ∧ 1 ≤ κ^2*g i := by
    induction i with
    | zero => exact ⟨hH,hκH⟩
    | succ i ih =>
      have hpos : 0 < g i := by linarith [ih.1]
      have hkk : κ^2 < κ := by nlinarith
      have hh := (ih.2.trans_lt (mul_lt_mul_of_pos_right hkk hpos))
      have hl := mul_lt_mul_of_pos_right hh hpos
      have hinc : g i ≤ g (i+1) := by change g i ≤ κ*(g i)^2; nlinarith
      exact ⟨ih.1.trans_le hinc,ih.2.trans (mul_le_mul_of_nonneg_left hinc (sq_nonneg κ))⟩
  have hclosed (i : ℕ) : g i = κ⁻¹*(κ*H)^(2^i) := by
    induction i with
    | zero => change H = _; simp [hκ.ne']
    | succ i ih =>
      change κ*(g i)^2 = _
      rw [ih,show 2^(i+1) = 2^i*2 by rw [pow_succ],pow_mul]
      field_simp
  have family (i : ℕ) : ∀ a : ℝ, exp (-p) ≤ a → (g i)^2*a ≤ 1 → P (X i) a (g i*a) (D i) := by
    induction i with
    | zero =>
      intro a ha _
      change P ((2+p)^(C+1)) a (H*a) (D 0)
      have hD : D 0 = ⌊(p+2)^C⌋₊ := by simp [D]
      rw [add_comm (2:ℝ) p,hD]
      exact initial p hp a ha
    | succ i ih =>
      intro a ha hlow
      have ha0 : 0 ≤ a := (exp_pos _).le.trans ha
      have hG := (hg i).1.le
      have hG0 : 0 ≤ g i := le_trans zero_le_one hG
      have hr : 1 ≤ κ^2*g i := (hg i).2
      have hsucc : g (i+1) = κ*(g i)^2 := rfl
      have hh : (g i)^3 ≤ (g (i+1))^2 := by
        rw [hsucc]
        nlinarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hG0 3)]
      have hh₂ : (g i)^2 ≤ (g i)^3 := by
        calc
          _ = (g i)^2*1 := (mul_one _).symm
          _ ≤ (g i)^2*g i := mul_le_mul_of_nonneg_left hG (sq_nonneg (g i))
          _ = _ := (pow_succ _ 2).symm
      have hlow₂ := (mul_le_mul_of_nonneg_right (hh₂.trans hh) ha0).trans hlow
      have hlow₃ := (mul_le_mul_of_nonneg_right hh ha0).trans hlow
      have hmean : a ≤ g i*a := le_mul_of_one_le_left ha0 hG
      have hraw : g i*a ≤ (g i)^2*a := by gcongr; nlinarith [mul_le_mul_of_nonneg_right hG hG0]
      have hfirst := ih a ha hlow₂
      have hsecond := ih (g i*a) (ha.trans hmean) (by nlinarith only [hlow₃])
      have pass := (power (X i) a (g i*a) (D i) (hp.trans (hX i)) (hn.trans (hX i))
        ((exp_le_exp.mpr (neg_le_neg (hX i))).trans ha) hmean (hraw.trans hlow₂) hfirst).2
        (g i) rfl hG (by nlinarith only [hlow₂]) hsecond
      change P ((2+X i)^(E+1)) a (κ*(g i)^2*a) (D (i+1))
      have hD : D (i+1) = (s+1)*D i := by dsimp [D]; ring
      have ht : κ*g i*(g i*a) = κ*(g i)^2*a := by ring
      simpa only [hD,ht] using pass
  have hGj : g j = G := hclosed j
  have ha0 : 0 ≤ exp (-p) := (exp_pos _).le
  have hLa : exp (-p) ≤ g j*exp (-p) := le_mul_of_one_le_left ha0 (hg j).1.le
  have hLb : g j*exp (-p) ≤ 1 := by
    apply le_trans _ (hGj ▸ hlow : (g j)^2*exp (-p) ≤ 1)
    apply mul_le_mul_of_nonneg_right _ ha0
    nlinarith [(hg j).1]
  have ha := family j (exp (-p)) le_rfl (hGj ▸ hlow)
  have final := (power (X j) (exp (-p)) (g j*exp (-p)) (D j) (hp.trans (hX j))
    (hn.trans (hX j)) (exp_le_exp.mpr (neg_le_neg (hX j))) hLa hLb ha).1
    N V hN hne hsub hfree (by rw [hα]; dsimp [α]; ring) hsize
  obtain ⟨q,d,M,u,w,F,φ,L,hq,hin,hM,hd,hw,hwi,hdeg,hφ,hsupp,hlip,hcx,hscore⟩ := final
  let T := M ()
  let a := u ()
  let val := fun n : ℕ => ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
    (Sum.elim (fun _ : Unit => (n:ℝ)) (fun t : Fin i.val => (z (t.castLE i.isLt.le):ℝ))) (F i))
  have hcost : (L:ℝ)+1 ≤ exp U := by
    have hl : log (1+(L:ℝ)) ≤ U := by change (d:ℝ)+log (1+(L:ℝ)) ≤ U at hcx; linarith [Nat.cast_nonneg (α:=ℝ) d]
    calc
      _ = 1+(L:ℝ) := by ring
      _ = exp (log (1+(L:ℝ))) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.mpr hl
  have hlen : log N-U ≤ log T := by
    have h := log_le_log (mul_pos (exp_pos (-U)) (by exact_mod_cast (show 0<N by omega))) (hM ())
    rw [log_mul (exp_pos _).ne' (by positivity : (N:ℝ) ≠ 0),log_exp] at h
    linarith only [h]
  refine ⟨d,T,a,q,val,⟨w,F,φ,L,hw,hwi,hdeg,hφ,hsupp,hlip,hcost,fun _ => rfl⟩,hq,hin (),hd,hlen,?_⟩
  have hval : κ*(g j*exp (-p)) = (κ*H)^(2^j)/2*α := by
    rw [hGj,hα]; dsimp only [G]
    calc
      _ = (κ*κ⁻¹)*((κ*H)^(2^j)/2*α) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hκ.ne',one_mul]
  rw [hval] at hscore
  apply hscore.trans_eq
  let : DecidableEq Unit := Classical.decEq _
  apply Fintype.expect_equiv (Equiv.piUnique (fun i => Fin (M i)))
  intro i
  simp only [Int.toNat_natCast,Equiv.piUnique_apply]
  congr 2


lemma numerical_budget :
∀ (b C E : ℕ) (κ H : ℝ), 1 ≤ b → 1 ≤ C → 2 ≤ E → 0 < κ → κ < 1 → 1 < H → 1 ≤ κ^2*H →
  let K : ℝ := (E+1 : ℕ)
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  ∃ B D T : ℝ, 0 < B ∧ 0 < D ∧ ∀ p > T,
    let j := ⌊t*log p⌋₊
    let G := κ⁻¹*(κ*H)^(2^j)
    let x := Nat.rec ((2+p)^(C+1)) (fun _ y => (2+y)^(E+1)) j
    let U := (2+x)^E
    G^2*exp (-p) ≤ 1 ∧ 1 ≤ U ∧ log U ≤ D*p^(1/4:ℝ)*log (2+p) ∧
    (∀ d ≤ b^j*⌊(p+2)^C⌋₊, log ((d:ℝ)+1) ≤ B*log (2+p)) ∧
    ∀ N : ℕ, 1 < N → p^β+log 2 ≤ log (log N) → exp U ≤ N := by
  let amplificationGain (κ H : ℝ) (j : ℕ) : ℝ :=
    Nat.rec H (fun _ y => κ*y^2) j
  have gain_succ (κ H : ℝ) (j : ℕ) : amplificationGain κ H (j+1) = κ*(amplificationGain κ H j)^2 := rfl
  have amplificationGain_closed {κ : ℝ} (hκ : κ ≠ 0) (H₀ : ℝ) (j : ℕ) :
      amplificationGain κ H₀ j = κ⁻¹ * (κ * H₀) ^ (2 ^ j) := by
    induction j with
    | zero => simp [amplificationGain, hκ]
    | succ j ih =>
      rw [gain_succ, ih, show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j,
        pow_mul]
      field_simp
  have amplificationGain_pos {κ H₀ : ℝ} (hκ : 0 < κ) (hH : 0 < H₀) (j : ℕ) :
      0 < amplificationGain κ H₀ j := by
    rw [amplificationGain_closed hκ.ne']
    positivity
  let amplificationResource (p : ℝ) (D K j : ℕ) : ℝ :=
    Nat.rec ((2+p)^D) (fun _ y => (2+y)^K) j
  have resource_succ (p : ℝ) (D K j : ℕ) :
      amplificationResource p D K (j+1) = (2+amplificationResource p D K j)^K := rfl
  have amplificationResource_ge_two {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      2 ≤ amplificationResource p D K j := by
    induction j with
    | zero =>
      change 2 ≤ (2 + p) ^ D
      have h := pow_le_pow_right₀ (show 1 ≤ 2 + p by linarith) hD
      simp only [pow_one] at h
      linarith
    | succ j ih =>
      change 2 ≤ (2 + amplificationResource p D K j) ^ K
      have h := pow_le_pow_right₀ (show 1 ≤ 2 + amplificationResource p D K j by linarith) hK
      simp only [pow_one] at h
      linarith
  have log_amplificationResource_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (j : ℕ) :
      Real.log (amplificationResource p D K j) ≤
        (K : ℝ) ^ j * (D * Real.log (2 + p) + 2 * Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hmain : ∀ j : ℕ, Real.log (amplificationResource p D K j) + 2 * Real.log 2 ≤
        (K : ℝ) ^ j * (D * Real.log (2 + p) + 2 * Real.log 2) := by
      intro j
      induction j with
      | zero => simp [amplificationResource, Real.log_pow]
      | succ j ih =>
        have hx := amplificationResource_ge_two hp hD (by omega : 1 ≤ K) j
        have hlog : Real.log (2 + amplificationResource p D K j) ≤
            Real.log (amplificationResource p D K j) + Real.log 2 := by
          calc
            _ ≤ Real.log (amplificationResource p D K j * 2) :=
              Real.log_le_log (by linarith) (by linarith)
            _ = _ := Real.log_mul (by linarith) (by norm_num)
        have hstep : Real.log (amplificationResource p D K (j + 1)) =
            K * Real.log (2 + amplificationResource p D K j) := by
          rw [resource_succ, Real.log_pow]
        rw [hstep, pow_succ]
        have hlogK := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ K by positivity)
        have hihK := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ K by positivity)
        nlinarith
    exact (by linarith [hmain j])
  have pow_log_exchange {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (t : ℝ) :
      b ^ (t * Real.log p) = p ^ (t * Real.log b) := by
    rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hp]
    congr 1
    ring
  have pow_floor_log_le {b p t : ℝ} (hb : 1 < b) (hp : 1 ≤ p) (ht : 0 ≤ t) :
      b ^ ⌊t * Real.log p⌋₊ ≤ p ^ (t * Real.log b) := by
    rw [← pow_log_exchange (by linarith : 0 < b) (by linarith : 0 < p) t,
      ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hb.le
    exact Nat.floor_le (mul_nonneg ht (Real.log_nonneg hp))
  have div_le_pow_floor_log {b p t : ℝ} (hb : 1 < b) (hp : 0 < p) :
      p ^ (t * Real.log b) / b ≤ b ^ ⌊t * Real.log p⌋₊ := by
    have hb0 : 0 < b := by linarith
    apply (div_le_iff₀ hb0).mpr
    calc
      p ^ (t * Real.log b) = b ^ (t * Real.log p) := (pow_log_exchange hb0 hp t).symm
      _ ≤ b ^ ((⌊t * Real.log p⌋₊ : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (Nat.lt_floor_add_one _).le
      _ = b ^ ⌊t * Real.log p⌋₊ * b := by
        rw [Real.rpow_add hb0, Real.rpow_one, Real.rpow_natCast]
  let levelCoefficient (K : ℝ) : ℝ := 1 / (4 * Real.log K)
  let gainExponent (K : ℝ) : ℝ := levelCoefficient K * Real.log 2
  let potentialExponent (K : ℝ) : ℝ := 1 - gainExponent K / 2
  have levelCoefficient_pos {K : ℝ} (hK : 1 < K) : 0 < levelCoefficient K := by
    unfold levelCoefficient
    exact one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hK))
  have levelCoefficient_mul_log {K : ℝ} (hK : 1 < K) :
      levelCoefficient K * Real.log K = 1 / 4 := by
    unfold levelCoefficient
    have hlog : Real.log K ≠ 0 := (Real.log_pos hK).ne'
    field_simp
  have gainExponent_pos_le_quarter {K : ℝ} (hK : 2 ≤ K) :
      0 < gainExponent K ∧ gainExponent K ≤ 1 / 4 := by
    have hK1 : 1 < K := by linarith
    have ht := levelCoefficient_pos hK1
    constructor
    · exact mul_pos ht (Real.log_pos (by norm_num))
    · have hlog : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hK
      have h := mul_le_mul_of_nonneg_left hlog ht.le
      rwa [levelCoefficient_mul_log hK1] at h
  have potentialExponent_bounds {K : ℝ} (hK : 2 ≤ K) :
      1 / 4 < potentialExponent K ∧ potentialExponent K < 1 ∧
        potentialExponent K + gainExponent K - 1 = gainExponent K / 2 := by
    obtain ⟨hν0, hν1⟩ := gainExponent_pos_le_quarter hK
    unfold potentialExponent
    constructor
    · linarith
    constructor
    · linarith
    · ring
  have resource_base_at_selected_level {K p : ℝ} (hK : 1 < K) (hp : 1 ≤ p) :
      K ^ ⌊levelCoefficient K * Real.log p⌋₊ ≤ p ^ (1 / 4 : ℝ) := by
    have h := pow_floor_log_le hK hp (levelCoefficient_pos hK).le
    rwa [levelCoefficient_mul_log hK] at h
  have gain_base_at_selected_level {K p : ℝ} (hK : 1 < K) (hp : 1 ≤ p) :
      p ^ gainExponent K / 2 ≤ (2 : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ ∧
        (2 : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ ≤ p ^ gainExponent K := by
    constructor
    · exact div_le_pow_floor_log (by norm_num) (by linarith)
    · exact pow_floor_log_le (by norm_num) hp (levelCoefficient_pos hK).le
  have amplificationResource_add_two_le_succ {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      amplificationResource p D K j + 2 ≤ amplificationResource p D K (j + 1) := by
    have hj := amplificationResource_ge_two hp hD hK j
    have hpow := pow_le_pow_right₀
      (show 1 ≤ 2 + amplificationResource p D K j by linarith) hK
    simpa only [pow_one, amplificationResource, add_comm] using hpow
  have amplificationResource_strictMono {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) :
      StrictMono (amplificationResource p D K) := by
    apply strictMono_nat_of_lt_succ
    intro j
    have h := amplificationResource_add_two_le_succ hp hD hK j
    linarith
  have amplificationResource_monotone {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) :
      Monotone (amplificationResource p D K) :=
    (amplificationResource_strictMono hp hD hK).monotone
  have amplificationResource_zero_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      amplificationResource p D K 0 ≤ amplificationResource p D K j :=
    amplificationResource_monotone hp hD hK (Nat.zero_le j)
  have amplificationResource_parameter_le_zero {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) : p ≤ amplificationResource p D K 0 := by
    have hpow := pow_le_pow_right₀ (show 1 ≤ 2 + p by linarith) hD
    simp only [pow_one] at hpow
    change p ≤ (2 + p) ^ D
    linarith
  have amplificationResource_parameter_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      p ≤ amplificationResource p D K j :=
    (amplificationResource_parameter_le_zero (K:=K) hp hD).trans
      (amplificationResource_zero_le hp hD hK j)
  have amplificationFinalCost_one_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (E j : ℕ) :
      1 ≤ (2 + amplificationResource p D K j) ^ E := by
    apply one_le_pow₀
    have h := amplificationResource_ge_two hp hD hK j
    linarith
  have amplificationFinalCost_add_two_le {p : ℝ} {D K E : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (hE : 1 ≤ E) (j : ℕ) :
      amplificationResource p D K j + 2 ≤ (2 + amplificationResource p D K j) ^ E := by
    have h := amplificationResource_ge_two hp hD hK j
    have hpow := pow_le_pow_right₀
      (show 1 ≤ 2 + amplificationResource p D K j by linarith) hE
    simpa only [pow_one, add_comm] using hpow
  have amplificationFinalCost_resource_le {p : ℝ} {D K E : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (hE : 1 ≤ E) (j : ℕ) :
      amplificationResource p D K j ≤ (2 + amplificationResource p D K j) ^ E := by
    have h := amplificationFinalCost_add_two_le hp hD hK hE j
    linarith
  have amplificationFinalCost_pos {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (E j : ℕ) :
      0 < (2 + amplificationResource p D K j) ^ E :=
    zero_lt_one.trans_le (amplificationFinalCost_one_le hp hD hK E j)
  have eventually_rpow_log_le {μ δ A B : ℝ}
      (hgap : μ < δ) (hA : 0 < A) (hB : 0 < B) :
      ∀ᶠ p : ℝ in atTop, B * p ^ μ * Real.log (2 + p) ≤ A * p ^ δ := by
    have heps : 0 < A / (2 * B) := div_pos hA (by positivity)
    have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).bound heps
    filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with p hsmall hp
    have hp0 : 0 < p := by linarith
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hpow0 : 0 ≤ p ^ (δ - μ) := Real.rpow_nonneg hp0.le _
    simp only [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hpow0] at hsmall
    have hlog : Real.log (2 + p) ≤ 2 * Real.log p := by
      rw [show 2 * Real.log p = Real.log (p * p) by rw [Real.log_mul hp0.ne' hp0.ne']; ring]
      apply Real.log_le_log (by linarith)
      nlinarith
    have hco : 0 ≤ B * p ^ μ := mul_nonneg hB.le (Real.rpow_nonneg hp0.le _)
    calc
      B * p ^ μ * Real.log (2 + p) ≤ B * p ^ μ * (2 * Real.log p) :=
        mul_le_mul_of_nonneg_left hlog hco
      _ = (2 * B * p ^ μ) * Real.log p := by ring
      _ ≤ (2 * B * p ^ μ) * (A / (2 * B) * p ^ (δ - μ)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = A * p ^ δ := by
        have hpow : p ^ μ * p ^ (δ - μ) = p ^ δ := by
          rw [← Real.rpow_add hp0]
          congr 1
          ring
        calc
          _ = A * (p ^ μ * p ^ (δ - μ)) := by field_simp
          _ = _ := by rw [hpow]
  let LowDensityThreshold (H a : ℝ) : Prop := 0 < a ∧ H ^ 2 * a ≤ 1
  have amplificationGain_low_density_parameters {κ H₀ : ℝ}
      (hκ : 0 < κ) (hκ1 : κ < 1) (hH : 1 < H₀) (hκH : 1 ≤ κ ^ 2 * H₀) (j : ℕ) :
      1 < amplificationGain κ H₀ j ∧ 1 ≤ κ ^ 2 * amplificationGain κ H₀ j := by
    induction j with
    | zero => exact ⟨hH, hκH⟩
    | succ j ih =>
      let H := amplificationGain κ H₀ j
      have hH0 : 0 < H := by dsimp only [H]; linarith [ih.1]
      have hkk : κ ^ 2 < κ := by nlinarith
      have hκH' : 1 < κ * H :=
        ih.2.trans_lt (mul_lt_mul_of_pos_right hkk hH0)
      have hgrow : H < κ * H ^ 2 := by
        have h := mul_lt_mul_of_pos_right hκH' hH0
        nlinarith
      constructor
      · exact ih.1.trans hgrow
      · exact ih.2.trans (mul_le_mul_of_nonneg_left hgrow.le (sq_nonneg κ))
  have log_amplificationGain_le {κ H₀ : ℝ}
      (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 0 < H₀) (j : ℕ) :
      Real.log (amplificationGain κ H₀ j) ≤ (2 : ℝ) ^ j * Real.log H₀ := by
    induction j with
    | zero => simp [amplificationGain]
    | succ j ih =>
      have hpos := amplificationGain_pos hκ hH j
      have hlogκ : Real.log κ ≤ 0 := Real.log_nonpos hκ.le hκ1
      rw [gain_succ, Real.log_mul hκ.ne' (pow_ne_zero _ hpos.ne'),
        Real.log_pow, pow_succ]
      push_cast
      linarith
  have log_gain_at_selected_level_le {κ H₀ K p : ℝ}
      (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 1 ≤ H₀) (hK : 1 < K) (hp : 1 ≤ p) :
      Real.log (amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊) ≤
        p ^ gainExponent K * Real.log H₀ := by
    exact (log_amplificationGain_le hκ hκ1 (by linarith) _).trans
      (mul_le_mul_of_nonneg_right (gain_base_at_selected_level hK hp).2 (Real.log_nonneg hH))
  have eventually_low_density_at_selected_level {κ H₀ K : ℝ}
      (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 1 ≤ H₀) (hK : 2 ≤ K) :
      ∀ᶠ p : ℝ in atTop,
        LowDensityThreshold (amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊)
          (Real.exp (-p)) := by
    obtain ⟨hν, hνq⟩ := gainExponent_pos_le_quarter hK
    have hν1 : gainExponent K < 1 := by linarith
    have hpow := (tendsto_rpow_atTop (sub_pos.mpr hν1)).eventually_ge_atTop (2 * Real.log H₀)
    filter_upwards [hpow, eventually_ge_atTop (1 : ℝ)] with p hpow hp
    have hp0 : 0 < p := by linarith
    have hlog := log_gain_at_selected_level_le (K := K) hκ hκ1 hH (by linarith) hp
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hp0.le (gainExponent K))
    have hid : p ^ (1 - gainExponent K) * p ^ gainExponent K = p := by
      rw [← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
    rw [hid] at hmul
    let H := amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊
    have hH0 : 0 < H := amplificationGain_pos hκ (by linarith) _
    have hlogbound : 2 * Real.log H - p ≤ 0 := by dsimp only [H]; linarith
    refine ⟨Real.exp_pos _, ?_⟩
    change H ^ 2 * Real.exp (-p) ≤ 1
    calc
      H ^ 2 * Real.exp (-p) = Real.exp (2 * Real.log H - p) := by
        rw [Real.exp_sub, show 2 * Real.log H = Real.log H + Real.log H by ring,
          Real.exp_add, Real.exp_log hH0, Real.exp_neg]
        ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr hlogbound
  have amplificationResource_log_at_selected_level {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) :
      Real.log (amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ≤
        ((D : ℝ) + 2) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    have hp1 : 1 ≤ p := by linarith
    have hK1 : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
    have hlog : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2p : Real.log 2 ≤ Real.log (2 + p) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hinner : (D : ℝ) * Real.log (2 + p) + 2 * Real.log 2 ≤
        ((D : ℝ) + 2) * Real.log (2 + p) := by nlinarith
    calc
      _ ≤ (K : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ *
          (D * Real.log (2 + p) + 2 * Real.log 2) :=
        log_amplificationResource_le hp hD hK _
      _ ≤ p ^ (1 / 4 : ℝ) * (D * Real.log (2 + p) + 2 * Real.log 2) :=
        mul_le_mul_of_nonneg_right (resource_base_at_selected_level hK1 hp1) (by positivity)
      _ ≤ p ^ (1 / 4 : ℝ) * (((D : ℝ) + 2) * Real.log (2 + p)) :=
        mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by linarith) _)
      _ = _ := by ring
  have amplificationResource_log_add_two_at_selected_level {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) :
      Real.log (2 + amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ≤
        ((D : ℝ) + 3) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    let j := ⌊levelCoefficient (K : ℝ) * Real.log p⌋₊
    have hr := amplificationResource_ge_two hp hD (by omega : 1 ≤ K) j
    have hlog : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
    have hq : 1 ≤ p ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hc : Real.log 2 ≤ p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
      (Real.log_le_log (by norm_num) (by linarith : 2 ≤ 2 + p)).trans
        (le_mul_of_one_le_left hlog hq)
    have hlift : Real.log (2 + amplificationResource p D K j) ≤
        Real.log (amplificationResource p D K j) + Real.log 2 := by
      calc
        _ ≤ Real.log (amplificationResource p D K j * 2) :=
          Real.log_le_log (by linarith) (by linarith)
        _ = _ := Real.log_mul (by linarith) (by norm_num)
    calc
      _ ≤ Real.log (amplificationResource p D K j) + Real.log 2 := hlift
      _ ≤ ((D : ℝ) + 2) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) +
          p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
        add_le_add (amplificationResource_log_at_selected_level hp hD hK) hc
      _ = _ := by ring
  let amplificationSourceLogCoefficient (D E : ℕ) : ℝ :=
    (E : ℝ) * ((D : ℝ) + 3)
  have amplificationSourceLogCoefficient_pos (D : ℕ) {E : ℕ} (hE : 1 ≤ E) :
      0 < amplificationSourceLogCoefficient D E := by
    dsimp only [amplificationSourceLogCoefficient]
    have hE0 : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
    positivity
  have amplificationSource_final_cost_log_bound {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (E : ℕ) :
      Real.log ((2 + amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ^ E) ≤
        amplificationSourceLogCoefficient D E * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    rw [Real.log_pow]
    calc
      _ ≤ (E : ℝ) * (((D : ℝ) + 3) * p ^ (1 / 4 : ℝ) * Real.log (2 + p)) :=
        mul_le_mul_of_nonneg_left (amplificationResource_log_add_two_at_selected_level hp hD hK)
          (Nat.cast_nonneg E)
      _ = _ := by dsimp only [amplificationSourceLogCoefficient]; ring
  have amplificationSource_final_cost_spec {p : ℝ} {D K E : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (hE : 1 ≤ E) :
      let j := ⌊levelCoefficient (K : ℝ) * Real.log p⌋₊
      let Pj := amplificationResource p D K j
      let U := (2 + Pj) ^ E
      1 ≤ U ∧ Pj ≤ U ∧ 0 < U ∧
        Real.log U ≤ amplificationSourceLogCoefficient D E *
          p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    dsimp only
    refine ⟨amplificationFinalCost_one_le hp hD (by omega) E _,
      amplificationFinalCost_resource_le hp hD (by omega) hE _,
      amplificationFinalCost_pos hp hD (by omega) E _,
      amplificationSource_final_cost_log_bound hp hD hK E⟩
  let amplificationSourceRankLogConstant (b C : ℕ) (K : ℝ) : ℝ :=
    1 + levelCoefficient K * Real.log b + C
  have amplificationSourceRankLogConstant_pos {b C : ℕ} {K : ℝ}
      (hb : 1 ≤ b) (hK : 1 < K) :
      0 < amplificationSourceRankLogConstant b C K := by
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hprod := mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg hb')
    dsimp only [amplificationSourceRankLogConstant]
    have := Nat.cast_nonneg (α := ℝ) C
    linarith
  have log_linear_amplification_rank_le {b C d : ℕ} {K p : ℝ}
      (hb : 1 ≤ b) (hK : 1 < K) (hp : 2 ≤ p)
      (hd : d ≤ b ^ ⌊levelCoefficient K * Real.log p⌋₊ * ⌊(2 + p) ^ C⌋₊) :
      Real.log ((d : ℝ) + 1) ≤
        amplificationSourceRankLogConstant b C K * Real.log (2 + p) := by
    let j := ⌊levelCoefficient K * Real.log p⌋₊
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hb0 : (0 : ℝ) < b := by linarith
    have hbase : 1 ≤ (2 : ℝ) + p := by linarith
    have hbase0 : 0 < (2 : ℝ) + p := by linarith
    have hj : (j : ℝ) ≤ levelCoefficient K * Real.log p :=
      Nat.floor_le (mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg (by linarith)))
    have hfloor := Nat.floor_le (pow_nonneg hbase0.le C)
    have hd' : (d : ℝ) ≤ (b : ℝ) ^ j * (2 + p) ^ C := by
      have hcast : (d : ℝ) ≤ (b : ℝ) ^ j * (⌊(2 + p) ^ C⌋₊ : ℝ) := by
        exact_mod_cast hd
      exact hcast.trans (mul_le_mul_of_nonneg_left hfloor (pow_nonneg hb0.le _))
    have hone : 1 ≤ (b : ℝ) ^ j * (2 + p) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb') (one_le_pow₀ hbase)
    have hlog := Real.log_le_log (by positivity : 0 < (d : ℝ) + 1)
      (show (d : ℝ) + 1 ≤ 2 * ((b : ℝ) ^ j * (2 + p) ^ C) by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hjlog : (j : ℝ) * Real.log b ≤
        (levelCoefficient K * Real.log b) * Real.log (2 + p) := by
      calc
        (j : ℝ) * Real.log b ≤ (levelCoefficient K * Real.log p) * Real.log b :=
          mul_le_mul_of_nonneg_right hj (Real.log_nonneg hb')
        _ = (levelCoefficient K * Real.log b) * Real.log p := by ring
        _ ≤ (levelCoefficient K * Real.log b) * Real.log (2 + p) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_log (by linarith : 0 < p) (by linarith))
            (mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg hb'))
    have htwo : Real.log 2 ≤ Real.log (2 + p) :=
      Real.log_le_log (by norm_num) (by linarith)
    dsimp only [amplificationSourceRankLogConstant]
    nlinarith
  have eventually_quarter_resource_paid {β A D : ℝ}
      (hβ : (1 / 4 : ℝ) < β) (hA : 0 < A) (hD : 0 ≤ D) :
      ∀ᶠ p : ℝ in atTop, D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ≤ A * p ^ β := by
    rcases eq_or_lt_of_le hD with hD | hD
    · have hD0 : D = 0 := hD.symm
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      rw [hD0, zero_mul, zero_mul]
      exact mul_nonneg hA.le (Real.rpow_nonneg hp β)
    · exact eventually_rpow_log_le hβ hA hD
  have source_scaled_exponential_room {U N L C factor : ℝ}
      (hU : 0 < U) (hN : 1 < N) (hfactor : 0 < factor)
      (hlogU : Real.log U ≤ L) (hroom : L + C ≤ Real.log (Real.log N))
      (hreserve : Real.log factor ≤ C) :
      factor * U ≤ Real.log N ∧ Real.exp (factor * U) ≤ N := by
    have hlogN : 0 < Real.log N := Real.log_pos hN
    have hbound : factor * U ≤ Real.log N := by
      apply (Real.log_le_log_iff (mul_pos hfactor hU) hlogN).mp
      rw [Real.log_mul hfactor.ne' hU.ne']
      linarith
    exact ⟨hbound, (Real.exp_le_exp.mpr hbound).trans_eq (Real.exp_log (by linarith))⟩
  have source_half_log_room {U N L C : ℝ}
      (hU : 0 < U) (hN : 1 < N) (hlogU : Real.log U ≤ L)
      (hroom : L + C ≤ Real.log (Real.log N)) (hreserve : Real.log 2 ≤ C) :
      2 * U ≤ Real.log N ∧ Real.exp U ≤ N ∧ Real.log N / 2 ≤ Real.log N - U := by
    obtain ⟨hbound, _hexp⟩ := source_scaled_exponential_room hU hN (by norm_num : (0 : ℝ) < 2)
      hlogU hroom hreserve
    refine ⟨hbound, ?_, by linarith⟩
    exact (Real.exp_le_exp.mpr (show U ≤ Real.log N by linarith)).trans_eq
      (Real.exp_log (by linarith))
  have eventually_source_exponential_room {β A D : ℝ}
      (hβ : (1 / 4 : ℝ) < β) (hA : 0 < A) (hD : 0 ≤ D) :
      ∀ᶠ p : ℝ in atTop, ∀ U N C : ℝ,
        0 < U → 1 < N → Real.log 2 ≤ C →
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) →
        A * p ^ β + C ≤ Real.log (Real.log N) →
        2 * U ≤ Real.log N ∧ Real.exp U ≤ N ∧ Real.log N / 2 ≤ Real.log N - U := by
    filter_upwards [eventually_quarter_resource_paid hβ hA hD] with p hpaid
    intro U N C hU hN hreserve hlogU hinvariant
    exact source_half_log_room hU hN (hlogU.trans hpaid) hinvariant hreserve
  intro b C E κ H hb hC hE hκ hκ1 hH hκH K t β
  have hK : 2 ≤ K := by dsimp [K]; exact_mod_cast (show 2 ≤ E+1 by omega)
  let B := amplificationSourceRankLogConstant b C K
  let D := amplificationSourceLogCoefficient (C+1) E
  have hB : 0 < B := amplificationSourceRankLogConstant_pos hb (by linarith)
  have hD : 0 < D := amplificationSourceLogCoefficient_pos _ (by omega)
  have hlow := eventually_low_density_at_selected_level hκ hκ1.le hH.le hK
  have hroom := eventually_source_exponential_room (potentialExponent_bounds hK).1
    (by norm_num : (0:ℝ)<1) hD.le
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (hlow.and hroom)
  refine ⟨B,D,max 2 T,hB,hD,?_⟩
  intro p hp j G x U
  have hp2 := (le_max_left 2 T).trans hp.le
  obtain ⟨hl,hr⟩ := hT p ((le_max_right 2 T).trans hp.le)
  have hrec (i : ℕ) : Nat.rec (motive := fun _ => ℝ) ((2+p)^(C+1))
      (fun _ y => (2+y)^(E+1)) i = amplificationResource p (C+1) (E+1) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun y : ℝ => (2+y)^(E+1)) ih
  have hx : x = amplificationResource p (C+1) (E+1) j := hrec j
  have hG : G = amplificationGain κ H j := (amplificationGain_closed hκ.ne' H j).symm
  obtain ⟨hU,_,hUpos,hlog⟩ :=
    amplificationSource_final_cost_spec (D:=C+1) (K:=E+1) (E:=E) hp2 (by omega) (by omega) (by omega)
  have he : U = (2+amplificationResource p (C+1) (E+1) j)^E := rfl
  refine ⟨hG ▸ hl.2, he ▸ hU, he ▸ hlog, ?_,?_⟩
  · intro d hd
    apply log_linear_amplification_rank_le hb (by linarith : 1<K) hp2
    simpa only [j,t,levelCoefficient,add_comm p 2] using hd
  · intro N hN hbudget
    apply (hr U N (log 2) (he ▸ hUpos) (by exact_mod_cast hN) le_rfl (he ▸ hlog) ?_).2.1
    simpa only [one_mul,potentialExponent,gainExponent,levelCoefficient,β,t] using hbudget



theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.H1 := by
  classical
  intro seed relative k hk patch
  have raw := level_from_boxes seed relative
  have schedule := numerical_budget
  let s := k-2
  let n₀ := (s+1)*(s+3)
  obtain ⟨C,E,κ,H,hC,hE,hκ,hκ1,hH,hκH,raw⟩ := raw k hk
  let K : ℝ := (E+1 : ℕ)
  have hK : 2 ≤ K := by dsimp [K]; exact_mod_cast (show 2 ≤ E+1 by omega)
  have hA : 1 < κ*H := by
    have hh := mul_lt_mul_of_pos_right hκ1 (mul_pos hκ (by linarith : 0 < H))
    nlinarith
  obtain ⟨B,D,T,hB,hD,hsched⟩ := schedule (s+1) C E κ H (by omega) hC hE hκ hκ1 hH hκH
  refine ⟨κ*H,K,B,D,max (max 2 n₀) T,hA,hK,hB,hD,?_⟩
  intro N hN hr
  obtain ⟨S,hS,hfree,he⟩ := exists_maximizer (show 1 < k by omega) N
  have hf := (apFree_iff (show 1 < k by omega)).mp hfree
  refine ⟨S,hS,he.symm,hf,?_⟩
  intro α p t β hlarge hbudget
  have hp : 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlarge
  have hn : (n₀ : ℝ) ≤ p := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hlarge.le
  obtain ⟨hl,hU,hcost,hrank,hsize⟩ := hsched p (lt_of_le_of_lt (le_max_right _ _) hlarge)
  let V := (Finset.range N).filter fun i => i+1 ∈ S
  have hc : V.card = S.card := by
    apply Finset.card_bij (fun i _ => i+1)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij; omega
    · intro y hy
      obtain ⟨hy₁,hyN⟩ := Finset.mem_Icc.mp (hS hy)
      exact ⟨y-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [Nat.sub_add_cancel hy₁] using hy⟩, by omega⟩
  have hcard := hc.trans he.symm
  have hV : ¬ ∃ a q : ℕ, 0 < q ∧ ∀ i < k, a+i*q ∈ V := by
    rintro ⟨a,q,hq,hw⟩
    exact hf ⟨a+1,q,hq,fun i hi => by
      change a+1+i*q ∈ S
      simpa only [Nat.add_right_comm] using (Finset.mem_filter.mp (hw i hi)).2⟩
  have hα : exp (-p) = ((V.card : ℝ)/N)/2 := by
    have hh : p = log (2*N/(S.card : ℝ)) := by
      apply max_eq_right
      by_contra! h
      have heq : p = 2 := max_eq_left h.le
      linarith
    have hrS : 0 < (S.card:ℝ) := by exact_mod_cast (he ▸ hr : 0<S.card)
    rw [hh,exp_neg,exp_log (by positivity),hc]
    field_simp
  obtain ⟨d,M,a,q,g,cert,hq,hin,hd,hlen,hscore⟩ := raw p ⌊t*log p⌋₊ N V
    hp.le hn hN (Finset.card_pos.mp (hcard ▸ hr)) (Finset.filter_subset _ _) hcard hV
    hα hl (hsize N hN hbudget)
  refine ⟨d,M,a,q,_,g,cert,hq,hin,hU,hlen,hrank d hd,hcost,?_⟩
  apply hscore.trans_eq
  apply Finset.expect_congr rfl
  intro i _
  have hmem : a+q*i.val ∈ V ↔ a+q*i.val+1 ∈ S := by
    simp only [V,Finset.mem_filter,Finset.mem_range,hin i.val i.isLt,true_and]
  simp only [hmem,hc,α]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1
