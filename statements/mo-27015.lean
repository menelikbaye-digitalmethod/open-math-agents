import Mathlib

/-!
# Exact integer linear model for mobile plan selection

Source: https://mathoverflow.net/questions/27015

The question asks how to optimize a choice of one base tariff and optional add-ons
given metered usage, overlapping free time windows, and unit overage charges.
For each fixed tariff and add-on selection the displayed integer linear constraints
have minimum objective equal to the actual bill. Customers can be optimized
independently because the plans described have no shared quotas or charges.
-/

namespace OMA.S_mo_27015

open scoped BigOperators

def choices {B A : ℕ} (base : Fin B → ℤ) (addon : Fin A → ℤ) : Prop :=
  (∀ b, 0 ≤ base b ∧ base b ≤ 1) ∧ (∑ b, base b) = 1 ∧
    (∀ a, 0 ≤ addon a ∧ addon a ≤ 1)

def freeCount {A R T : ℕ} (mask : Fin A → Fin R → Fin T → Bool)
    (addon : Fin A → ℤ) (r : Fin R) (t : Fin T) : ℤ :=
  ∑ a, if mask a r t then addon a else 0

def fixedCharge {B A : ℕ} (basePrice : Fin B → ℤ) (addonPrice : Fin A → ℤ)
    (base : Fin B → ℤ) (addon : Fin A → ℤ) : ℤ :=
  (∑ b, basePrice b * base b) + ∑ a, addonPrice a * addon a

def allowance {B A R : ℕ} (baseQuota : Fin B → Fin R → ℤ)
    (addonQuota : Fin A → Fin R → ℤ) (base : Fin B → ℤ)
    (addon : Fin A → ℤ) (r : Fin R) : ℤ :=
  (∑ b, baseQuota b r * base b) + ∑ a, addonQuota a r * addon a

def directExcess {A R T : ℕ} (usage : Fin R → Fin T → ℤ)
    (mask : Fin A → Fin R → Fin T → Bool) (addon : Fin A → ℤ)
    (quota : Fin R → ℤ) (r : Fin R) : ℤ :=
  max 0 ((∑ t, if 0 < freeCount mask addon r t then 0 else usage r t) - quota r)

def feasible {A R T : ℕ} (usage : Fin R → Fin T → ℤ)
    (mask : Fin A → Fin R → Fin T → Bool) (addon : Fin A → ℤ)
    (quota : Fin R → ℤ) (covered : Fin R → Fin T → ℤ) (excess : Fin R → ℤ) : Prop :=
  (∀ r t, 0 ≤ covered r t ∧ covered r t ≤ usage r t ∧
    covered r t ≤ usage r t * freeCount mask addon r t) ∧
  (∀ r, 0 ≤ excess r ∧
    (∑ t, usage r t) ≤ quota r + (∑ t, covered r t) + excess r)

def bill {R : ℕ} (fixed : ℤ) (price excess : Fin R → ℤ) : ℤ :=
  fixed + ∑ r, price r * excess r

theorem main : ∀ {B A R T : ℕ}
    (basePrice : Fin B → ℤ) (addonPrice : Fin A → ℤ)
    (baseQuota : Fin B → Fin R → ℤ) (addonQuota : Fin A → Fin R → ℤ)
    (usage : Fin R → Fin T → ℤ) (mask : Fin A → Fin R → Fin T → Bool)
    (price : Fin R → ℤ),
    (∀ r t, 0 ≤ usage r t) → (∀ r, 0 ≤ price r) → ∀ budget : ℤ,
    (∃ base addon, choices base addon ∧
      bill (fixedCharge basePrice addonPrice base addon) price
        (directExcess usage mask addon (allowance baseQuota addonQuota base addon)) ≤ budget) ↔
    (∃ base addon covered excess, choices base addon ∧
      feasible usage mask addon (allowance baseQuota addonQuota base addon) covered excess ∧
      bill (fixedCharge basePrice addonPrice base addon) price excess ≤ budget) := by
  sorry

end OMA.S_mo_27015
