import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1

-- Reduction Kaplansky.idempotent_conjecture.R1.H2.R1.H2.R1 of step Kaplansky.idempotent_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Finitely-Generated Subgroup, Prime-Characteristic, Support-3, and Frobenius–Zalesskii Trace Reduction

Reduces `OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1.H2` (vanishing of augmentation-zero
idempotents in `K[G]` for fields `K` with `¬ CharZero K` and torsion-free non-unique-product
groups `G`) to finitely generated torsion-free non-unique-product groups `H` over explicit prime
characteristic `CharP K p`, equipped with Passman's support lower bound `3 ≤ b.coeff.support.card`
and the Frobenius–Zalesskii trace identity `(b.coeff 1) ^ p = b.coeff 1`:

* `H1`: **Structural Descent & Frobenius–Zalesskii Trace Theorem** — given any field `K` with
  `¬ CharZero K`, any torsion-free group `G`, and any nonzero augmentation-zero idempotent
  `a : MonoidAlgebra K G`, there exist:
  1. a prime `p` with `CharP K p`,
  2. a finitely generated (`Group.FG H`), torsion-free, non-unique-product group `H` (realized as
     `Subgroup.closure (a.coeff.support : Set G)`), and
  3. a nonzero augmentation-zero idempotent `b : MonoidAlgebra K H` satisfying
     `3 ≤ b.coeff.support.card` and `(b.coeff 1) ^ p = b.coeff 1` (proved by cyclic-shift
     orbit cancellation modulo `p` on tuples in `(Fin p → b.coeff.support)` with product `1`).
* `H2`: **Finitely-Generated Prime-Char Equipped Core** — no prime `p`, field `K` with `CharP K p`,
  finitely generated torsion-free non-unique-product group `H`, and nonzero augmentation-zero
  idempotent `b : MonoidAlgebra K H` with `3 ≤ b.coeff.support.card` and `(b.coeff 1) ^ p = b.coeff 1`
  exists.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1

/-- Structural descent to finitely generated torsion-free non-unique-product subgroups in explicit
prime characteristic `p`, with support bound `3 ≤ b.coeff.support.card` and the
Frobenius–Zalesskii trace identity `(b.coeff 1) ^ p = b.coeff 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K], ¬ CharZero K →
  ∀ (G : Type) [Group G], Monoid.IsTorsionFree G →
  ∀ a : MonoidAlgebra K G, IsIdempotentElem a →
    (MonoidAlgebra.lift K K G (1 : G →* K) : MonoidAlgebra K G →+* K) a = 0 →
    a ≠ 0 →
    ∃ (p : ℕ), p.Prime ∧ CharP K p ∧
    ∃ (H : Type) (_ : Group H), Group.FG H ∧ Monoid.IsTorsionFree H ∧ ¬ UniqueProds H ∧
    ∃ b : MonoidAlgebra K H, IsIdempotentElem b ∧
      (MonoidAlgebra.lift K K H (1 : H →* K) : MonoidAlgebra K H →+* K) b = 0 ∧
      b ≠ 0 ∧ 3 ≤ b.coeff.support.card ∧ (b.coeff 1) ^ p = b.coeff 1

/-- Finitely-generated prime-characteristic core equipped with support `≥ 3` and the
Frobenius–Zalesskii trace identity `(b.coeff 1) ^ p = b.coeff 1`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (K : Type) [Field K], CharP K p →
  ∀ (H : Type) [Group H], Group.FG H → Monoid.IsTorsionFree H → ¬ UniqueProds H →
  ∀ b : MonoidAlgebra K H, IsIdempotentElem b →
    (MonoidAlgebra.lift K K H (1 : H →* K) : MonoidAlgebra K H →+* K) b = 0 →
    3 ≤ b.coeff.support.card → (b.coeff 1) ^ p = b.coeff 1 → b = 0

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 K _ hchar G _ htf _ a ha haug
  by_contra ha0
  obtain ⟨p, hp, hch, H, hgrp, hfg, htfH, hnuH, b, hb, haugb, hb0, hcard, htr⟩ :=
    h1 K hchar G htf a ha haug ha0
  exact hb0 (@h2 p hp K _ hch H hgrp hfg htfH hnuH b hb haugb hcard htr)

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1
