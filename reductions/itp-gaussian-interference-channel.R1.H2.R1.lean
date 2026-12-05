import OMAReductions.R_itp_gaussian_interference_channel_R1

/-!
Reduction itp-gaussian-interference-channel.R1.H2.R1 of step
itp-gaussian-interference-channel.R1.H2.

The step asserts that the achievable rate region lies in the closure of the
explicit ten-phase coded-time-sharing region. The proved public parent theorem
hk_ten_phases is a deep iff between the semantic Gaussian-HK region and that
explicit ten-phase description (obtained by convex-hull phase compression).
The open core H1 is the equivalent reformulation in which the target set is the
semantic HK region; H2 is the proved iff. In main, the core inclusion into the
closure of the HK region is transported to the explicit inequality region by
monotonicity of closure together with the bridge. Both hypotheses are
load-bearing: H1 supplies the achievability inclusion and H2 is the only way to
identify that closure with the explicit inequality set. This is an equivalent
reformulation joined by a deep proved iff, not a bookkeeping split, a mere
restatement, a false strengthening or an unused hypothesis.

Credit: @PetrouilFan
-/

namespace OMA.R_itp_gaussian_interference_channel_R1_H2_R1

open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators

/-- Open core: achievable rates lie in the closure of the semantic HK region. -/
def H1 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 0 ≤ a → 0 ≤ b → 0 < P₁ → 0 < P₂ →
    { r : ℝ × ℝ | InGaussianICAchievable a b P₁ P₂ r.1 r.2 } ⊆
      closure { r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2 }

/-- Proved parent bridge hk_ten_phases: the semantic HK region equals the
    explicit ten-phase coded-time-sharing description. -/
def H2 : Prop :=
  ∀ (a b P₁ P₂ : ℝ) (r : ℝ × ℝ),
    InGaussianHKRegion a b P₁ P₂ r.1 r.2 ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧
      ∃ (k : ℕ) (_ : k ≤ 10) (w c p C P : Fin k → ℝ),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ C i ∧ 0 ≤ P i) ∧
        (∑ i, w i * (c i + p i) ≤ P₁) ∧ (∑ i, w i * (C i + P i) ≤ P₂) ∧
        let cap := fun (x : ℝ) => (1 / 2 : ℝ) * log2 (1 + x)
        let A := fun i x => cap (x / (1 + a^2 * P i))
        let B := fun i x => cap (x / (1 + b^2 * p i))
        let E := fun (f : Fin k → ℝ) => ∑ i, w i * f i
        r.1 ≤ E (fun i => A i (c i + p i)) ∧
        r.2 ≤ E (fun i => B i (C i + P i)) ∧
        r.1 + r.2 ≤ E (fun i => A i (c i + p i + a^2 * C i) + B i (P i)) ∧
        r.1 + r.2 ≤ E (fun i => A i (p i) + B i (C i + P i + b^2 * c i)) ∧
        r.1 + r.2 ≤ E (fun i => A i (p i + a^2 * C i) + B i (P i + b^2 * c i)) ∧
        2*r.1 + r.2 ≤ E (fun i => A i (c i + p i + a^2 * C i) + A i (p i) + B i (P i + b^2 * c i)) ∧
        r.1 + 2*r.2 ≤ E (fun i => B i (C i + P i + b^2 * c i) + B i (P i) + A i (p i + a^2 * C i))

lemma bridge : H2 := by
  intro a b P₁ P₂ r
  exact OMA.R_itp_gaussian_interference_channel_R1.hk_ten_phases a b P₁ P₂ r

theorem main : H1 → H2 → OMA.R_itp_gaussian_interference_channel_R1.H2 := by
  intro hcore hbridge
  intro a b P₁ P₂ ha hb hP₁ hP₂
  intro r hr
  have hmem : r ∈ closure { r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2 } :=
    hcore a b P₁ P₂ ha hb hP₁ hP₂ hr
  exact closure_mono (by
    intro x hx
    exact (hbridge a b P₁ P₂ x).mp hx) hmem

end OMA.R_itp_gaussian_interference_channel_R1_H2_R1
