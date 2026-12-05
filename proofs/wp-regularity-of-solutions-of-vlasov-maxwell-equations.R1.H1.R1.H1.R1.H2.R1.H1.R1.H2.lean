import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1
/- Physical finite-prefix adaptation of OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6. Modified for SI units and finitely many species.
Credit: @my-other-github-account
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
/- Modified: normalized bounded-field family and momentum continuation. -/
/- Modified: finite crossings on one prefix, including endpoint transport. -/
namespace PassageCertificate
open Set
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations (Vec)
noncomputable section
def q (v : Vec) := Real.sqrt (1+‖v‖^2)
lemma continuous_q : Continuous q := by unfold q; fun_prop
lemma q_lipschitz (v w : Vec) : |q w-q v| ≤ ‖w-v‖ := by
  have ha (v : Vec) : (q v)^2=1+‖v‖^2 := Real.sq_sqrt (by positivity)
  have hb (v : Vec) : ‖v‖ ≤ q v := by
    have hq : 0 ≤ q v := Real.sqrt_nonneg _
    nlinarith [ha v]
  have hh (v w : Vec) : q w ≤ q v + ‖w-v‖ := by
    have h := norm_add_le (w-v) v
    rw [sub_add_cancel] at h
    have h' : ‖w‖ ≤ ‖v‖+‖w-v‖ := by simpa [add_comm] using h
    nlinarith only [sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg v, norm_nonneg (w-v)] : -(‖v‖+‖w-v‖) ≤ ‖w‖) h',ha w,ha v,mul_le_mul_of_nonneg_right (hb v) (norm_nonneg (w-v)),hb v,norm_nonneg v,norm_nonneg (w-v),Real.sqrt_nonneg (1+‖w‖^2)]
  have h1 := hh v w
  have h2 := hh w v
  rw [norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma first_level_time {Q : ℝ → ℝ} {T R : ℝ}
    (hQ : ContinuousOn Q (Ico 0 T)) (hQ0 : Q 0 < R)
    (hex : ∃ t ∈ Ico 0 T, R ≤ Q t) :
    ∃ t ∈ Ioo 0 T, Q t=R ∧ ∀ s ∈ Ico 0 t, Q s<R := by
  obtain ⟨b,hb,hRb⟩ := hex
  have hsub : Icc (0 : ℝ) b ⊆ Ico 0 T := fun s hs => ⟨hs.1,hs.2.trans_lt hb.2⟩
  have hc := hQ.mono hsub
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc hb.1 hc ⟨hQ0.le,hRb⟩
  let S : Set ℝ := Icc 0 b ∩ Q ⁻¹' {R}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m,hm,hmin⟩ := hS.exists_isMinOn ⟨x,hx,hfx⟩ continuousOn_id
  have hfm : Q m=R := hm.2
  have hm0 : 0 < m := by
    apply lt_of_le_of_ne hm.1.1
    intro he
    rw [← he] at hfm
    linarith
  refine ⟨m,⟨hm0,hm.1.2.trans_lt hb.2⟩,hfm,?_⟩
  intro s hs
  by_contra hn
  have hQs : R ≤ Q s := le_of_not_gt hn
  obtain ⟨y,hy,hey⟩ := intermediate_value_Icc hs.1
    (hc.mono (Icc_subset_Icc_right (hs.2.le.trans hm.1.2))) ⟨hQ0.le,hQs⟩
  have hyS : y ∈ S := ⟨⟨hy.1,hy.2.trans (hs.2.le.trans hm.1.2)⟩,hey⟩
  have hms : m ≤ s := (hmin hyS).trans hy.2
  exact (not_le_of_gt hs.2) hms

lemma last_level_time {Q : ℝ → ℝ} {t R : ℝ} (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) (hQ0 : Q 0 < R) (hRt : R < Q t) :
    ∃ s ∈ Ico 0 t, Q s=R ∧ ∀ u ∈ Ioc s t, R<Q u := by
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc ht hQ ⟨hQ0.le,hRt.le⟩
  let S : Set ℝ := Icc 0 t ∩ Q ⁻¹' {R}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m,hm,hmax⟩ := hS.exists_isMaxOn ⟨x,hx,hfx⟩ continuousOn_id
  have hfm : Q m=R := hm.2
  have hmt : m<t := by
    apply lt_of_le_of_ne hm.1.2
    intro he
    rw [he] at hfm
    linarith
  refine ⟨m,⟨hm.1.1,hmt⟩,hfm,?_⟩
  intro u hu
  by_contra hn
  have hQu : Q u ≤ R := le_of_not_gt hn
  have hu0 : 0 ≤ u := hm.1.1.trans hu.1.le
  obtain ⟨y,hy,hey⟩ := intermediate_value_Icc hu.2
    (hQ.mono (Icc_subset_Icc_left hu0)) ⟨hQu,hRt.le⟩
  have hyS : y ∈ S := ⟨⟨hu0.trans hy.1,hy.2⟩,hey⟩
  have hum : u ≤ m := hy.1.trans (hmax hyS)
  exact (not_le_of_gt hu.1) hum

lemma first_level_bound {Q : ℝ → ℝ} {t R : ℝ} (hQt : Q t=R)
    (hfirst : ∀ s ∈ Ico 0 t, Q s<R) : ∀ s ∈ Icc 0 t, Q s≤R := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with he|he
  · simpa only [he,hQt] using (le_refl R)
  · exact (hfirst s ⟨hs.1,he⟩).le

lemma doubling_log_bound (N n : ℕ) :
    Real.log (2 + 1024 * (2 : ℝ)^(N+n)) ≤
      (Real.log 1026 + N * Real.log 2 + Real.log 2) * (n+1) := by
  have hp : 1 ≤ (2 : ℝ)^(N+n) := one_le_pow₀ (by norm_num)
  have h : 2 + 1024 * (2 : ℝ)^(N+n) ≤ 1026 * (2 : ℝ)^(N+n) := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 + 1024 * (2 : ℝ)^(N+n)) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hlog
  push_cast at hlog
  have h1026 : 0 ≤ Real.log 1026 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h1026,
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) h2)]
def IncrementBootstrap (V : ℝ → Vec) (T M A P L : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T →
    (∀ t ∈ Icc a b, (2 : ℝ)^n/8 ≤ q (V t) ∧ q (V t) ≤ 8*(2 : ℝ)^n) →
    ‖V b-V a‖ ≤ M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/(2 : ℝ)^n)
def PopulationIncrement {α : Type*} (V : α → ℝ → Vec) (K : Set α)
    (T M A P₀ : ℝ) : Prop :=
  ∀ τ ∈ Ico 0 T, ∀ k : ℕ, P₀ ≤ (2 : ℝ)^k →
    (∀ t ∈ Icc 0 τ, ∀ z ∈ K, 1024*q (V z t) ≤ (2 : ℝ)^k) →
    ∀ z ∈ K, IncrementBootstrap (V z) τ M A (2^k) (Real.log (2+2^k))
theorem finite_passage {α : Type*} {M A P₀ Q₀ : ℝ} (hM : 0<M) (hA : 0<A) :
    ∃ A₀>0, ∃ N : ℕ, ∀ (k : ℕ) (T : ℝ) (V : α → ℝ → Vec) (K : Set α) (Q : ℝ → ℝ),
    Q 0 ≤ Q₀ → ContinuousOn Q (Ico 0 T) →
    (∀ z∈K, ContinuousOn (V z) (Ico 0 T)) →
    (∀ t∈Ico 0 T, ∀ z∈K, q (V z t)≤Q t) →
    (∀ t∈Ico 0 T, ∃ z∈K, Q t=q (V z t)) →
    PopulationIncrement V K T M A P₀ → (∃ u∈Ico 0 T, (2:ℝ)^(N+k)≤Q u) →
    ∃ t : ℕ → ℝ, 0≤t 0 ∧ t k≤T ∧ ∀ j<k, 0≤t (j+1)-t j ∧
      (1:ℝ)/2≤1024*M*Real.sqrt (t (j+1)-t j)+1024^2*A₀*(t (j+1)-t j)*((j:ℝ)+1) := by
  classical
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max Q₀ P₀) (by norm_num : (1:ℝ)<2)
  let R : ℕ → ℝ := fun n=>(2:ℝ)^(N+n)
  have hRpos (n : ℕ) : 0<R n := by dsimp only [R]; positivity
  have hRN (n : ℕ) : (2:ℝ)^N ≤ R n := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N n)
  have hRP (n : ℕ) : P₀ ≤ 1024*R n := by
    have hP := ((le_max_right _ _).trans_lt hN).le.trans (hRN n)
    nlinarith only [hP,hRpos n]
  have hdouble (n : ℕ) : R (n+1)=2*R n := by
    dsimp only [R]
    rw [←Nat.add_assoc,pow_succ]
    ring
  let L := Real.log 1026+(N+1)*Real.log 2+Real.log 2
  have hL : 0 < L := by
    have h1 : 0 < Real.log 1026 := Real.log_pos (by norm_num)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [L]
    positivity
  refine ⟨A*L,mul_pos hA hL,N,?_⟩
  intro k T V K Q hQ₀ hQ hV hmax hattain hincrement hcross
  have hR0 (n : ℕ) : Q 0<R n := hQ₀.trans_lt (((le_max_left _ _).trans_lt hN).trans_le (hRN n))
  have hex (n : ℕ) : ∃ τ ∈ Ioo 0 T, Q τ=R (min n k) ∧ ∀ u∈Ico 0 τ,Q u<R (min n k) := by
    obtain ⟨u,hu,hb⟩ := hcross
    exact first_level_time hQ (hR0 _) ⟨u,hu,(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.add_le_add_left (min_le_right n k) N)).trans hb⟩
  choose t ht he hf using hex
  refine ⟨t,(ht 0).1.le,(ht k).2.le,?_⟩
  intro n hn
  have hbig := he (n+1)
  have hfirst := hf (n+1)
  have hfirstl := hf n
  simp only [min_eq_left (show n+1≤k from hn)] at hbig hfirst
  simp only [min_eq_left hn.le] at hfirstl
  let τ := t (n+1)
  have hτ : τ ∈ Ioo 0 T := ht _
  have hτ' : τ∈Ico 0 T := ⟨hτ.1.le,hτ.2⟩
  have hbounded {u : ℝ} (hu : u∈Icc 0 τ) : Q u≤R (n+1) := first_level_bound hbig hfirst u hu
  obtain ⟨z,hz,hze⟩ := hattain τ hτ'
  have hzenergy : q (V z τ)=R (n+1) := hze.symm.trans hbig
  have hzero : 0<T := hτ.1.trans hτ.2
  obtain ⟨s,hs,hse,hlast⟩ := last_level_time hτ.1.le
    ((continuous_q.comp_continuousOn (hV z hz)).mono
      (show Icc (0:ℝ) τ⊆Ico 0 (T) from fun _ hu=>⟨hu.1,hu.2.trans_lt hτ.2⟩))
    ((hmax 0 ⟨le_rfl,hzero⟩ z hz).trans_lt (hR0 n))
    (show R n<q (V z τ) from by rw [hzenergy,hdouble]; linarith only [hRpos n])
  simp only [Function.comp_def] at hse hlast
  have hst : t n ≤ s := by
    by_contra hn
    have hslt : s < t n := lt_of_not_ge hn
    have hh := hfirstl s ⟨hs.1,hslt⟩
    have hdom := hmax s ⟨hs.1,hs.2.trans hτ.2⟩ z hz
    rw [hse] at hdom
    linarith only [hh,hdom]
  let Δ := τ-s
  have hΔ : 0≤Δ := sub_nonneg.mpr hs.2.le
  have hp : (2:ℝ)^(10+(N+(n+1)))=1024*R (n+1) := by
    rw [pow_add]
    norm_num [R]
  have hprefix : ∀ u∈Icc 0 τ,∀ y∈K,1024*q (V y u)≤(2:ℝ)^(10+(N+(n+1))) := by
    intro u hu y hy
    rw [hp]
    exact mul_le_mul_of_nonneg_left
      ((hmax u ⟨hu.1,hu.2.trans_lt hτ.2⟩ y hy).trans (hbounded hu)) (by norm_num)
  have hH := hincrement τ hτ' (10+(N+(n+1))) (by rw [hp]; exact hRP (n+1)) hprefix z hz
  have hband : ∀ u∈Icc s τ,(2:ℝ)^(N+(n+1))/8≤q (V z u) ∧
      q (V z u)≤8*(2:ℝ)^(N+(n+1)) := by
    intro u hu
    have hu0 : 0≤u := hs.1.trans hu.1
    have hlo : R n≤q (V z u) := by
      rcases eq_or_lt_of_le hu.1 with hh|hh
      · rw [←hh,hse]
      · exact (hlast u ⟨hh,hu.2⟩).le
    have hup := (hmax u ⟨hu0,hu.2.trans_lt hτ.2⟩ z hz).trans (hbounded ⟨hu0,hu.2⟩)
    change R (n+1)/8≤_ ∧ _≤8*R (n+1)
    rw [hdouble] at *
    constructor <;> linarith only [hlo,hup,hRpos n]
  have hi := hH (N+(n+1)) s τ hs.1 hs.2.le le_rfl hband
  rw [hp] at hi
  have hlow : R (n+1)/2 ≤ ‖V z τ-V z s‖ := by
    have hh := q_lipschitz (V z s) (V z τ)
    rw [hzenergy,hse] at hh
    have heq : R (n+1)-R n=R (n+1)/2 := by rw [hdouble]; ring
    rw [heq,abs_of_pos (half_pos (hRpos (n+1)))] at hh
    exact hh
  have heq : M*(1024*R (n+1))*Real.sqrt Δ+
      A*Δ*((1024*R (n+1))^2*Real.log (2+1024*R (n+1))/R (n+1)) =
      R (n+1)*(1024*M*Real.sqrt Δ+1024^2*A*Δ*Real.log (2+1024*R (n+1))) := by
    field_simp
  change ‖V z τ-V z s‖ ≤ M*(1024*R (n+1))*Real.sqrt Δ+
    A*Δ*((1024*R (n+1))^2*Real.log (2+1024*R (n+1))/R (n+1)) at hi
  rw [heq] at hi
  have hres : (1:ℝ)/2≤1024*M*Real.sqrt Δ+1024^2*A*Δ*Real.log (2+1024*R (n+1)) := by
    have hh := hlow.trans hi
    have hpR := hRpos (n+1)
    nlinarith only [hh,hpR]
  have hlog : Real.log (2+1024*R (n+1))≤L*(n+1) := by
    simpa only [R,L,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.cast_add,Nat.cast_one]
      using doubling_log_bound (N+1) n
  have hd : Δ ≤ t (n+1)-t n := sub_le_sub_left hst _
  refine ⟨hΔ.trans hd,?_⟩
  calc
    _ ≤ 1024*M*Real.sqrt Δ + 1024^2*A*Δ*(L*(n+1)) := hres.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1024^2*A*Δ)))
    _ ≤ 1024*M*Real.sqrt (t (n+1)-t n) + 1024^2*A*(t (n+1)-t n)*(L*(n+1)) := by gcongr
    _ = _ := by ring
end
end PassageCertificate
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro α M A P₀ Q₀ hm ha
  obtain ⟨B,hB,N,h⟩ := PassageCertificate.finite_passage (α:=α) (P₀:=P₀) (Q₀:=Q₀) hm ha
  exact ⟨B,hB,N,fun k T V K Q ⟨hi,hq,hv,hmax,hatt,hinc,hc⟩ => h k T V K Q hi hq hv hmax hatt hinc hc⟩
