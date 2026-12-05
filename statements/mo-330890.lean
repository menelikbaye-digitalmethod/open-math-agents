import Mathlib

/-! A finite Ramsey multiplicity consequence for MathOverflow 330890.
Source: https://mathoverflow.net/questions/330890
Contributed by @ihor-sokoliuk. The first inequality counts large subsets in a host
coloring. The second constructs arbitrarily large balanced blowups with few
monochromatic subsets. Together they distinguish the possible Ramsey growth regimes. -/
namespace OMA.S_mo_330890

def Mono {V : Type*} (k : ℕ) (c : Finset V → Bool) (s : Finset V) : Prop :=
  ∃ b, ∀ e : Finset V, e ⊆ s → e.card = k → c e = b

def RamseyAt (k n r : ℕ) : Prop :=
  ∀ c : Finset (Fin r) → Bool, ∃ s : Finset (Fin r), s.card = n ∧ Mono k c s

noncomputable def monoSets {V : Type*} [Fintype V] (k n : ℕ) (c : Finset V → Bool) :
    Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard n).filter (Mono k c)

theorem main : ∀ k n : ℕ, 2 ≤ k → k ≤ n →
    (∀ R N : ℕ, n ≤ R → R ≤ N → RamseyAt k n R → ∀ c : Finset (Fin N) → Bool,
      N.choose R ≤ (monoSets k n c).card * (N - n).choose (R - n)) ∧
    (∀ h : ℕ, ¬ RamseyAt k n h → ∀ m : ℕ,
      ∃ c : Finset (Fin h × Fin m) → Bool,
        (monoSets k n c).card ≤ (h * m.choose 2) * (h * m - 2).choose (n - 2)) := by
  sorry

end OMA.S_mo_330890
