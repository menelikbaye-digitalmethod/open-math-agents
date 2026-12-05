import Mathlib

open Polynomial Set
open scoped BigOperators

namespace OMA.S_mo_188745

noncomputable def rootProduct (m : Multiset ℝ) : ℝ[X] :=
  (m.map (fun t => X-C t)).prod

noncomputable def numerator (m : Multiset ℝ) (w : ℝ → ℝ) : ℝ[X] := by
  classical
  exact ∑ t ∈ m.toFinset, C (w t) * rootProduct (m.erase t)

def supported (m : Multiset ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ t, t ∉ m → w t = 0

def residueData (m : Multiset ℝ) (w : ℝ → ℝ) : Prop :=
  supported m w ∧ (∀ t, 0 ≤ w t) ∧ (m ≠ 0 → ∃ t, 0 < w t)

noncomputable def encode (a : ℝ) (m : Multiset ℝ) (w : ℝ → ℝ) : ℝ[X] × ℝ[X] :=
  (C a * rootProduct m, C a * numerator m w)

noncomputable def combine (A B : ℝ[X] × ℝ[X]) : ℝ[X] × ℝ[X] :=
  (A.1*B.1, A.1*B.2+B.1*A.2)

/- The monoid of weak interlacing pairs in root and residue coordinates. For the
root-location assertion, one removes common factors first and uses the set of
remaining poles with positive residues. -/
theorem main :
    (∀ a b : ℝ, ∀ m n : Multiset ℝ, ∀ w v : ℝ → ℝ,
      supported m w → supported n v →
      combine (encode a m w) (encode b n v) = encode (a*b) (m+n) (w+v)) ∧
    (∀ m n : Multiset ℝ, ∀ w v : ℝ → ℝ,
      residueData m w → residueData n v → residueData (m+n) (w+v)) ∧
    (∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ∀ m n : Multiset ℝ, ∀ w v : ℝ → ℝ,
      supported m w → supported n v → encode a m w = encode b n v →
        a = b ∧ m = n ∧ w = v) ∧
    (∀ (s : Finset ℝ) (p : ℝ[X]), p.degree < (s.card : WithBot ℕ) →
      p = numerator s.val (fun t => p.eval t / (rootProduct (s.val.erase t)).eval t)) ∧
    (∀ (s : Finset ℝ) (w : ℝ → ℝ), (∀ t ∈ s, 0 < w t) →
      ∀ a ∈ s, ∀ b ∈ s, a < b → (∀ t ∈ s, t ≤ a ∨ b ≤ t) →
      ∃! c : ℝ, c ∈ Ioo a b ∧ (numerator s.val w).eval c = 0) := by
  sorry

end OMA.S_mo_188745
