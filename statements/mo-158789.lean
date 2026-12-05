import Mathlib
namespace OMA.S_mo_158789
/--
Title: Analogous filter to Kalman filter that maximized mode instead (as opposed to minimizing variance)
Source: https://mathoverflow.net/questions/158789
An exact mode-filtering update on finite hidden state and observation spaces.
Condition the joint law of the previous state, next state, and observation.
The mode is obtained from unnormalized propagated weights and minimizes
conditional zero-one loss.
-/
theorem main :
    ∀ {S Y : Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Y]
      (prior : S → ℝ) (transition : S → S → ℝ) (sensor : S → Y → ℝ)
      (obs : Y),
    (∀ s, 0 ≤ prior s) → (∑ s, prior s = 1) →
    (∀ s x, 0 ≤ transition s x) → (∀ s, ∑ x, transition s x = 1) →
    (∀ x y, 0 ≤ sensor x y) → (∀ x, ∑ y, sensor x y = 1) →
    let joint := fun s x y => prior s * transition s x * sensor x y
    let evidence := ∑ s, ∑ x, joint s x obs
    0 < evidence →
    let predictive := fun x => ∑ s, prior s * transition s x
    let weight := fun x => predictive x * sensor x obs
    let posterior := fun x => weight x / (∑ z, weight z)
    let risk := fun a => (∑ s, ∑ x, joint s x obs * (if x = a then 0 else 1)) / evidence
    (∀ x, 0 ≤ posterior x) ∧ (∑ x, posterior x = 1) ∧
    (∀ x, posterior x = (∑ s, joint s x obs) / evidence) ∧
    (∃ a, ∀ b, weight b ≤ weight a) ∧
    (∀ a, ((∀ b, weight b ≤ weight a) ↔ (∀ b, posterior b ≤ posterior a)) ∧
      ((∀ b, posterior b ≤ posterior a) ↔ (∀ b, risk a ≤ risk b))) := by sorry
end OMA.S_mo_158789
