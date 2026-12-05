import OMAStatements.S_mo_199635
import Mathlib

/-!
# A finite abelian counterexample in six dimensions

Let C₄ × C₄ act by independent quarter turns on two coordinate planes. On a third plane
use the sum of their angles. At least one of the three angles is a multiple of a half turn,
so each element has a sign eigenvector. The squares of the three elements
with angle pairs (1, 0), (0, 1), and (1, 1) sum to minus the identity. A common
sign eigenvector would be fixed by all three squares and must therefore vanish.

Proof credits

The question is due to curious on MathOverflow (question 199635). Noam D.
Elkies gave an orthogonal-group example there. Cyril contributed the Lean
statement and prior disproof (PRs 20244 and 25882), shortened by rodolfoquint
(PR 33083). For @follperson, OpenAI Codex (gpt-6.2-astra) constructed the
finite abelian example and wrote this Lean proof. A second Codex agent
(gpt-6.1-sol) independently reviewed the construction and the square identity.
-/

namespace QuarterTurns
open Matrix
private abbrev Index := Fin 2 × Fin 3
private abbrev Angles := Fin 4 × Fin 4
private def turn (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ k.val
private def blocks (k : Angles) : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![turn k.1, turn k.2, turn (k.1 + k.2)]
private def integral (k : Angles) := blockDiagonal (blocks k)
private noncomputable abbrev extend : Matrix Index Index ℤ →+* Matrix Index Index ℂ :=
  (Int.castRingHom ℂ).mapMatrix
private noncomputable def action (k : Angles) := extend (integral k)

private lemma action_add (k l : Angles) : action (k + l) = action k * action l := by
  rw [action, action, action, ← map_mul]
  congr 1
  unfold integral
  rw [← blockDiagonal_mul]
  congr 1
  have law : ∀ a b : Fin 4, turn (a + b) = turn a * turn b := by decide
  funext i
  fin_cases i
  · exact law _ _
  · exact law _ _
  · change turn ((k.1 + l.1) + (k.2 + l.2)) = turn (k.1 + k.2) * turn (l.1 + l.2)
    rw [add_add_add_comm, law]

private lemma action_zero : action 0 = 1 := by
  have h : integral 0 = 1 := by decide
  simp [action, h]

private noncomputable def representation : Multiplicative Angles →* GL Index ℂ :=
  MonoidHom.toHomUnits
    { toFun := fun k => action k.toAdd
      map_one' := action_zero
      map_mul' := fun k l => action_add k.toAdd l.toAdd }

private lemma special (k : Angles) : (action k)ᵀ * action k = 1 ∧ (action k).det = 1 := by
  have ortho : ∀ a : Angles, (integral a)ᵀ * integral a = 1 := by decide
  have det1 : ∀ a : Fin 4, (turn a).det = 1 := by
    intro a; fin_cases a <;> norm_num [turn, det_pow, det_fin_two]
  constructor
  · change extend ((integral k)ᵀ) * extend (integral k) = 1
    rw [← map_mul, ortho, map_one]
  · change ((Int.castRingHom ℂ).mapMatrix (integral k)).det = 1
    rw [← RingHom.map_det, integral, det_blockDiagonal, Fin.prod_univ_three]
    simp [blocks, det1]

private lemma has_sign (k : Angles) : ∃ v : Index → ℂ, v ≠ 0 ∧
    (action k *ᵥ v = v ∨ action k *ᵥ v = -v) := by
  let e (i : Index) (j : Index) : ℤ := if j = i then 1 else 0
  have witness : ∀ a : Angles, ∃ i : Index,
      integral a *ᵥ e i = e i ∨ integral a *ᵥ e i = -e i := by decide
  obtain ⟨i, hi⟩ := witness k
  let f := Int.castRingHom ℂ
  refine ⟨f ∘ e i, ?_, ?_⟩
  · intro h; simpa [f, e] using congrFun h i
  · rcases hi with h | h
    · left; funext j; exact ((f.map_mulVec _ _ j).symm.trans (congrArg (fun x => f (x j)) h))
    · right; funext j
      change ((integral k).map f *ᵥ (f ∘ e i)) j = -f (e i j)
      rw [← f.map_mulVec, h]
      simp

end QuarterTurns
open QuarterTurns Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199635.main) := by
  intro claim
  obtain ⟨v, hv, he⟩ := claim Index (by decide) representation.range
    (fun g ⟨a, ha⟩ => ha ▸ special a.toAdd) (fun g ⟨a, ha⟩ => ha ▸ has_sign a.toAdd)
  have fixed (a : Angles) : action (a + a) *ᵥ v = v := by
    have hg := he (representation (Multiplicative.ofAdd a)) ⟨_, rfl⟩
    change action a *ᵥ v = v ∨ action a *ᵥ v = -v at hg
    rw [action_add, ← mulVec_mulVec]
    rcases hg with h | h
    · rw [h, h]
    · rw [h, mulVec_neg, h, neg_neg]
  have integral_sum : integral ((1, 0) + (1, 0)) + integral ((0, 1) + (0, 1)) +
      integral ((1, 1) + (1, 1)) = -1 := by decide
  have hc := congrArg (fun M => extend M *ᵥ v) integral_sum
  simp only [map_add, map_neg, map_one, add_mulVec, neg_mulVec, one_mulVec] at hc
  change action _ *ᵥ v + action _ *ᵥ v + action _ *ᵥ v = -v at hc
  rw [fixed (1, 0), fixed (0, 1), fixed (1, 1)] at hc
  apply hv
  funext i
  have eqn := congrFun hc i
  change v i + v i + v i = - v i at eqn
  change v i = 0
  linear_combination eqn / 4
