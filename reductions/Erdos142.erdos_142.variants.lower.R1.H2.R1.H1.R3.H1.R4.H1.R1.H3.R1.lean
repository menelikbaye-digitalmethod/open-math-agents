import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1
import Mathlib

/-! A reduction through polynomial charts on cyclic groups. Adapted from OpenAI,
openai/math (Apache-2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6.
Paths below are relative to lean/OAI/Combinatorics/Progressions.

H1 detects a large third Gowers norm by a degree-two chart. It is the chart version of
Estimates/HigherResidualRowDifferences.lean:284, exists_cyclicNativeInverse_two.
H2 raises the degree of this inverse theorem by one, as in
Estimates/AxisCompression.lean:243, exists_cyclicNativeInverse_step.
The recurrence in both statements averages successive multiplicative derivatives.
A is membership in the family of triangular polynomial charts at the indicated cost.

H3 uses the inverse estimates in the translated shift comparison of
Estimates/AxisCompression.lean:695, exists_cyclicShiftComparison_translated.
Its detector at line 373 uses the positive-degree inverse theorem. Degree one is
available separately in cyclicNativeInverse_one. H4 localizes the product of a chart
and a character mask. Apply Polynomial/ScoredCyclicPolynomialPatch.lean:71,
exists_scored_cyclic_patch, to Fourier/CharacterCenteredCounting.lean:13,
positiveCyclicNiltest_characterMask, using the original weight times the input chart.
Multiply the resulting chart by that input chart using product_lip and product_value,
Polynomial/PolynomialPatchProductBudget.lean:589 and 592. The ranks add and the log
of the new Lipschitz cost is at most the sum of the two log costs.

The change of tests uses Polynomial/PolynomialPatchConversion.lean:11,
polynomial_patch_to_niltest, on integer representatives. In the other direction,
exists_scored_cyclic_patch transfers a positive score for an arbitrary signed weight.
For a complex correlation one expands the bounded observable into its four positive
real masks and rotates the weight before taking its real part. All these transfers
cost fixed powers at each degree. In H3 a translated lower chart can be realized
directly as a niltest before translating its argument. An upper native test violating
comparison gives an upper chart violation by scored extraction, with slack in the
power budget: if the native budget is R and extraction costs (R+2)^B, choose the
upper chart budget strictly above (R+2)^B. The same two transfers let H2 use its induction assumption in the
native inverse step. Main inducts from degree two, takes charts themselves for the
test family, and extends the chart returned on residues to natural inputs. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

/-- The degree-two inverse estimate. -/
def H1 : Prop :=
 let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
  ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
    d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
      (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
 let I := fun s : ℕ => ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
  ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
  let M := Nat.rec (motive := fun _ => (ZMod N → ℂ) → ℂ) (fun g => 𝔼 x, g x)
    (fun _ m g => 𝔼 h, m fun x => g x * star (g (x+h))) (s+1) f
  exp (-p) ≤ M.re ^ ((2^(s+1) : ℝ)⁻¹) →
  let r := (p+C)^C
  ∃ v, A s N r v ∧ exp (-r) ≤ ‖𝔼 x, f x * (v x : ℂ)‖
 I 2

/-- One step of degree induction for the inverse estimate. -/
def H2 : Prop :=
 let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
  ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
    d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
      (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
 let I := fun s : ℕ => ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
  ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
  let M := Nat.rec (motive := fun _ => (ZMod N → ℂ) → ℂ) (fun g => 𝔼 x, g x)
    (fun _ m g => 𝔼 h, m fun x => g x * star (g (x+h))) (s+1) f
  exp (-p) ≤ M.re ^ ((2^(s+1) : ℝ)⁻¹) →
  let r := (p+C)^C
  ∃ v, A s N r v ∧ exp (-r) ≤ ‖𝔼 x, f x * (v x : ℂ)‖
 ∀ s ≥ 2, I s → I (s+1)

/-- Translated shift comparison from the cyclic inverse estimates. -/
def H3 : Prop :=
 let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
  ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
    d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
      (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
 let I := fun s : ℕ => ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
  ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
  let M := Nat.rec (motive := fun _ => (ZMod N → ℂ) → ℂ) (fun g => 𝔼 x, g x)
    (fun _ m g => 𝔼 h, m fun x => g x * star (g (x+h))) (s+1) f
  exp (-p) ≤ M.re ^ ((2^(s+1) : ℝ)⁻¹) →
  let r := (p+C)^C
  ∃ v, A s N r v ∧ exp (-r) ≤ ‖𝔼 x, f x * (v x : ℂ)‖
 (∀ s ≥ 2, I s) → ∀ s ≥ 1, ∀ e ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧
 ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) →
 (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
 (∀ v, A s N ((p+2)^C) v → (𝔼 x, (f x-g)*v x) ≤ exp (-((p+2)^C))) →
 ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 A (s-1) N p v → (𝔼 x, (f x-(1+e)*g)*J (x+h)*v (h+x)) ≤ exp (-p)

/-- Positive score extraction for a character-masked chart. -/
def H4 : Prop :=
 let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
  ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
    d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
      (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
 ∀ s ≥ 1, ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) [NeZero N] (q : ℝ), 13 ≤ q →
 ∀ v, A s N q v → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) (F : ZMod N → ℝ),
 let m := fun u => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2
 exp (-q) ≤ (𝔼 u, F u*m u*v u) →
 ∃ g, A s N ((q+2)^K) g ∧ exp (-((q+2)^K)) ≤ 𝔼 u, F u*g u

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1.H3 := by
  intro base step shift masked
  let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
      d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
        (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
  let I := fun s : ℕ => ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
    ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    let M := Nat.rec (motive := fun _ => (ZMod N → ℂ) → ℂ) (fun g => 𝔼 x, g x)
      (fun _ m g => 𝔼 h, m fun x => g x * star (g (x+h))) (s+1) f
    exp (-p) ≤ M.re ^ ((2^(s+1) : ℝ)⁻¹) →
    let r := (p+C)^C
    ∃ v, A s N r v ∧ exp (-r) ≤ ‖𝔼 x, f x * (v x : ℂ)‖
  have inverse (s : ℕ) (hs : 2 ≤ s) : I s := by
    induction s, hs using Nat.le_induction with
    | base => exact base
    | succ n hn ih => exact step n hn ih
  refine ⟨fun N _ s => A s N, ⟨?_, ?_, shift inverse⟩, ?_, ?_⟩
  · intro N _ s r hr
    refine ⟨0, Fin.elim0, (fun i => Fin.elim0 i), fun _ => 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
    · intro z
      exact ⟨zero_le_one, le_rfl⟩
    · intro z hz
      exact fun i => Fin.elim0 i
    · exact LipschitzWith.const 1
    · simpa using (log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)).trans (by linarith : 2-1 ≤ r)
    · intro u
      simp
  · intro N _ s p q v hpq hv
    obtain ⟨d,w,P,b,L,hw,hi,hP,hb,hs,hl,hc,he⟩ := hv
    exact ⟨d,w,P,b,L,hw,hi,hP,hb,hs,hl,hc.trans hpq,he⟩
  · intro N _ s q v hv u
    obtain ⟨d,w,P,b,L,_,_,_,hb,_,_,_,he⟩ := hv
    rw [he u]
    exact tsum_nonneg fun z => (hb _).1
  · intro s hs
    obtain ⟨K,hK,hmask⟩ := masked s hs
    refine ⟨K,hK,?_⟩
    intro N _ q hq v hv c t m F hscore
    obtain ⟨g,⟨d,w,P,b,L,hw,hi,hP,hb,hsupp,hl,hcost,he⟩,hg⟩ := hmask N q hq v hv c t F hscore
    let G (x : Unit → ℕ) := ∑' z : Fin d → ℤ, b fun i => z i - aeval
      (Sum.elim (fun j => (x j : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
    refine ⟨d,G,⟨w,P,b,L,hw,hi,hP,hb,hsupp,hl,hcost,fun _ => rfl⟩,?_⟩
    exact hg.trans_eq (Finset.expect_congr rfl fun u _ => congrArg (F u * ·) (he u))

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1
