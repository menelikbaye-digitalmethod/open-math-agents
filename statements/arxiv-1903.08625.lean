import Mathlib

/-!
# Quasi-Solovay reducibility is a preorder

Masahiro Kumabe, Kenshi Miyabe, Yuki Mizusawa, and Toshio Suzuki,
*Solovay reduction and continuity*, Section 3, Lemma 2(1).
https://arxiv.org/abs/1903.08625

On left-c.e. reals the quasi-Solovay reduction of Definition 6(2) is
reflexive and transitive. A rational is presented by an integer numerator
and a positive denominator, coded by its predecessor. A left-c.e. real
has a computably enumerable strict rational lower cut.
-/

namespace OMA.S_arxiv_1903_08625

abbrev RationalCode := ℤ × ℕ

noncomputable def value (q : RationalCode) : ℝ := (q.1 : ℝ) / ((q.2 : ℝ) + 1)

def LeftCE (x : ℝ) : Prop :=
  ∃ f : RationalCode → Part ℕ, Partrec f ∧
    ∀ q, (f q).Dom ↔ value q < x

def QuasiSolovay (x y : ℝ) : Prop :=
  ∃ (d k : ℕ) (f : RationalCode → Part RationalCode),
    0 < d ∧ 0 < k ∧ Partrec f ∧ ∀ q, value q < y →
      ∃ r ∈ f q, value r < x ∧ (x - value r) ^ k < (d : ℝ) * (y - value q)

theorem main :
    (∀ x : {x : ℝ // LeftCE x}, QuasiSolovay x x) ∧
    (∀ x y z : {x : ℝ // LeftCE x},
      QuasiSolovay x y → QuasiSolovay y z → QuasiSolovay x z) := by
  sorry

end OMA.S_arxiv_1903_08625
