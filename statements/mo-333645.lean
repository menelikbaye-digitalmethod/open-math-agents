import Mathlib

/-! # Correspondence between information theoretic and coding theoretic language?
https://mathoverflow.net/questions/333645

A finite-block typical-noise-set achievability/design correspondence. In a finite
additive word group, a noise set T of probability at least 1-ε yields a code with
pairwise disjoint decoding regions c+T, hence error probability at most ε for
every message. A maximal packing gives |G| ≤ |C| |T|². This is a general
(non-asymptotic) achievability bound; G can be a group of length-n words.
-/
namespace OMA.S_mo_333645

theorem main : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (p : G → ℝ) (ε : ℝ),
    T.Nonempty → (∀ z, 0 ≤ p z) → (∑ z, p z) = 1 →
    (∑ z ∈ T, p z) ≥ 1 - ε →
    ∃ C : Finset G,
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d →
        Disjoint (T.image (fun z => c + z)) (T.image (fun z => d + z))) ∧
      Fintype.card G ≤ C.card * T.card ^ 2 ∧
      (∀ c ∈ C,
        (∑ z ∈ Finset.univ.filter (fun z => c + z ∉ T.image (fun w => c + w)), p z) ≤ ε) := by sorry

end OMA.S_mo_333645
