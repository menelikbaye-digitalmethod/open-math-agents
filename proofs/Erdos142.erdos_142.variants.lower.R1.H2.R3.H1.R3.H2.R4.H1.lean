import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4
import Mathlib

/-!
# A popular nonzero difference in ZMod p

Step H1 of reduction R1.H2.R3.H1.R3.H2.R4 of Erdős 142 (reduction by @drdedge): for a prime p
and A ⊆ ZMod p with |A| ≥ 2 there is d₁ ≠ 0 with |A| (|A| - 1) ≤ p · #{x ∈ A : x + d₁ ∈ A} and
(|A| (|A| - 1))^2 ≤ p |A| Σ_h #{x ∈ A : x + d₁ ∈ A and x + h ∈ A}. A pigeonhole argument (the
hypothesis p ≥ 5 is not needed).

Proof. For any B, Σ_h #{x ∈ B : x + h ∈ A} = |B| |A| (`total`). With B = A the term h = 0 is
|A|, so the p - 1 nonzero differences share |A| (|A| - 1) pairs and one of them, d₁, has
p · #{x ∈ A : x + d₁ ∈ A} ≥ |A| (|A| - 1). With B = {x ∈ A : x + d₁ ∈ A} the sum in the second
inequality is |B| |A|, and (|A| (|A| - 1))^2 ≤ |A|^2 · p |B|.
-/

namespace OMAPopDiff

/-- Σ_h #{x ∈ B : x + h ∈ A} = |B| |A| in ZMod p. -/
theorem total (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) :
    ∑ h : ZMod p, (B.filter (fun x => x + h ∈ A)).card = B.card * A.card := by
  have hfib : ∀ x : ZMod p,
      (Finset.univ.filter (fun d : ZMod p => x + d ∈ A)).card = A.card := by
    intro x
    apply Finset.card_bij (fun d _ => x + d)
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d _ d' _ h
      exact add_left_cancel h
    · intro a ha
      refine ⟨a - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      have e : x + (a - x) = a := by ring
      rw [e]
      exact ha
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ x ∈ B, ∑ d : ZMod p, (if x + d ∈ A then 1 else 0) = A.card := by
    intro x _
    rw [← Finset.card_filter]
    exact hfib x
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

/-- A nonzero difference d₁ that is at least as popular as the average, with its
second-moment consequence. -/
theorem pop (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : 2 ≤ A.card) :
    ∃ d₁ : ZMod p, d₁ ≠ 0 ∧
      A.card * (A.card - 1) ≤ p * (A.filter (fun x => x + d₁ ∈ A)).card ∧
      (A.card * (A.card - 1)) ^ 2 ≤
        p * A.card * ∑ h : ZMod p, (A.filter (fun x => x + d₁ ∈ A ∧ x + h ∈ A)).card := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : A.card * (A.card - 1) + A.card = A.card * A.card := by
    obtain ⟨k, hk⟩ : ∃ k, A.card = k + 1 := ⟨A.card - 1, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel]
    ring
  have key : ∃ d₁ : ZMod p, d₁ ≠ 0 ∧
      A.card * (A.card - 1) ≤ p * (A.filter (fun x => x + d₁ ∈ A)).card := by
    by_contra hcon
    push Not at hcon
    have htot := total p A A
    have h0 : (A.filter (fun x => x + (0 : ZMod p) ∈ A)).card = A.card := by
      congr 1
      ext x
      simp
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun d : ZMod p => (A.filter (fun x => x + d ∈ A)).card) (Finset.mem_univ (0 : ZMod p))
    have hS : A.card + ∑ d ∈ Finset.univ.erase (0 : ZMod p),
        (A.filter (fun x => x + d ∈ A)).card = A.card * A.card := by
      rw [← htot]
      rw [h0] at hsplit
      exact hsplit
    have hUcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hUne : (Finset.univ.erase (0 : ZMod p)).Nonempty := by
      apply Finset.card_pos.mp
      rw [hUcard]
      omega
    have hlt : ∑ d ∈ Finset.univ.erase (0 : ZMod p),
        p * (A.filter (fun x => x + d ∈ A)).card
        < ∑ _d ∈ Finset.univ.erase (0 : ZMod p), A.card * (A.card - 1) :=
      Finset.sum_lt_sum_of_nonempty hUne
        (fun d hd => hcon d (Finset.ne_of_mem_erase hd))
    rw [← Finset.mul_sum, Finset.sum_const, hUcard, smul_eq_mul] at hlt
    have hSq : ∑ d ∈ Finset.univ.erase (0 : ZMod p),
        (A.filter (fun x => x + d ∈ A)).card = A.card * (A.card - 1) := by omega
    rw [hSq] at hlt
    have hle : (p - 1) * (A.card * (A.card - 1)) ≤ p * (A.card * (A.card - 1)) :=
      Nat.mul_le_mul_right _ (Nat.sub_le p 1)
    omega
  obtain ⟨d₁, hd₁, hi⟩ := key
  refine ⟨d₁, hd₁, hi, ?_⟩
  have e : ∀ h : ZMod p, A.filter (fun x => x + d₁ ∈ A ∧ x + h ∈ A)
      = (A.filter (fun x => x + d₁ ∈ A)).filter (fun x => x + h ∈ A) :=
    fun h => (Finset.filter_filter _ _ _).symm
  rw [Finset.sum_congr rfl (fun h _ => congrArg Finset.card (e h)),
    total p A (A.filter (fun x => x + d₁ ∈ A))]
  have hqm : A.card * (A.card - 1) ≤ A.card * A.card :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc (A.card * (A.card - 1)) ^ 2
      = (A.card * (A.card - 1)) * (A.card * (A.card - 1)) := sq _
    _ ≤ (A.card * A.card) * (p * (A.filter (fun x => x + d₁ ∈ A)).card) :=
        Nat.mul_le_mul hqm hi
    _ = p * A.card * ((A.filter (fun x => x + d₁ ∈ A)).card * A.card) := by ring

end OMAPopDiff

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4.H1 :=
  fun p _ _ A hA => OMAPopDiff.pop p A hA
