import OMAStatements.S_oeis_a213904
import Mathlib

/-!
# Counting eight prime endpoints and sieving a ninth prime

An intervening quadruple must start at an aligned offset. Its first prime
adds a ninth distinct shift to the eight endpoints. Upper bounds for those
nine-prime counts leave consecutive pairs whenever the eight-prime count
exceeds all constant multiples of the nine-prime scale. The argument also
removes locally obstructed ninth shifts and verifies the first period.

The upper-bound input is a fixed-pattern specialization of Theorem 1 of
Thomas Dubbe, Explicit bounds for prime k-tuplets, arXiv:2409.04261.
The eight-prime lower bound is open. The small starting primes come from
Jud McCranie's table for Ray G. Opao's OEIS A213904.
-/

namespace OMA.R_oeis_a213904_R1

open OMA.S_oeis_a213904
open scoped Classical

theorem quad_residue {q : ℕ} (hlarge : 5 < q) (hq : IsQuad q) : q % 30 = 11 := by
  obtain ⟨h0,h2,h6,h8⟩ := hq
  have avoid {m x : ℕ} (hx : x.Prime) (hm : 2 ≤ m) (hlt : m < x) : ¬ m ∣ x :=
    fun hd ↦ Nat.not_prime_of_dvd_of_lt hd hm hlt hx
  have a := avoid h0 (by decide : 2 ≤ 2) (by omega)
  have b := avoid h0 (by decide : 2 ≤ 3) (by omega)
  have c := avoid h2 (by decide : 2 ≤ 3) (by omega)
  have d := avoid h0 (by decide : 2 ≤ 5) hlarge
  have e := avoid h2 (by decide : 2 ≤ 5) (by omega)
  have f := avoid h6 (by decide : 2 ≤ 5) (by omega)
  have g := avoid h8 (by decide : 2 ≤ 5) (by omega)
  let r := q%30
  have le : r < 30 := Nat.mod_lt _ (by decide)
  have cert : ∀ t : Fin 30,
      ¬2∣t.val → ¬3∣t.val → ¬3∣(t.val+2) → ¬5∣t.val →
      ¬5∣(t.val+2) → ¬5∣(t.val+6) → ¬5∣(t.val+8) → t.val=11 := by
    intro t h₁ h₂ h₃ h₄ h₅ h₆ h₇
    fin_cases t <;> norm_num at *
  apply cert ⟨r,le⟩ <;> dsimp [r] <;> omega

theorem adjacency_iff (p n : ℕ) (hp : 5 < p) (hclass : p%30=11) :
    (∀ q, p<q → q<p+30*n → ¬IsQuad q) ↔
      ∀ j, 0<j → j<n → ¬IsQuad (p+30*j) := by
  constructor
  · intro h j hj hn
    exact h _ (by omega) (by omega)
  · intro h q hl hu hq
    have hc := quad_residue (lt_trans hp hl) hq
    let j := q/30 - p/30
    have eq : q=p+30*j := by dsimp [j]; omega
    exact h j (by omega) (by omega) (eq ▸ hq)

/-- For each allowed distance beyond the first period, the eight endpoint
primes occur more often than any constant multiple of the nine-prime scale. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n % 7 ≠ 2 → n % 7 ≠ 5 → ∀ C : ℕ, ∃ X : ℕ, 3 ≤ X ∧
    (C : ℝ) * (1 + (X : ℝ) / Real.log (X : ℝ) ^ 9) <
      (((Finset.range X).filter fun p =>
        5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n)).card : ℝ)

/-- For a fixed interior offset the eight endpoint primes together with
this ninth prime satisfy a sieve upper bound whenever the nine shifts are
locally admissible. The constant may depend on the distance and the offset. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n % 7 ≠ 2 → n % 7 ≠ 5 → ∀ j : ℕ, 0 < j → j < n →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ∀ d ∈ ({0, 2, 6, 8, 30 * n, 30 * n + 2, 30 * n + 6, 30 * n + 8, 30 * j} : Finset ℕ), ¬ ℓ ∣ t + d) →
    ∃ C : ℕ, ∀ X : ℕ, 3 ≤ X →
      (((Finset.range X).filter fun p =>
        5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n) ∧ (p + 30 * j).Prime).card : ℝ) ≤
        (C : ℝ) * (1 + (X : ℝ) / Real.log (X : ℝ) ^ 9)

/-- A local obstruction leaves only finitely many possible simultaneous
prime translates. The obstructing prime is itself a bound for their starts. -/
lemma locally_obstructed (S : Finset ℕ)
    (bad : ¬ (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ∀ d ∈ S, ¬ ℓ ∣ t + d)) :
    ∃ q : ℕ, ∀ p : ℕ, (∀ d ∈ S, (p + d).Prime) → p ≤ q := by
  push Not at bad
  obtain ⟨q,hq,obstruction⟩ := bad
  refine ⟨q, fun p primes => ?_⟩
  obtain ⟨d,hd,divides⟩ := obstruction p
  have eq := (Nat.prime_dvd_prime_iff_eq hq (primes d hd)).mp divides
  omega

lemma one_le_weight {X : ℕ} (hX : 3 ≤ X) :
    1 ≤ 1 + (X : ℝ) / Real.log (X : ℝ) ^ 9 := by
  have hnlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (pow_nonneg hnlog _))

/-- The estimates even give a consecutive pair beyond every starting bound. -/
theorem gaps_beyond (lower : H1) (upper : H2) (n : ℕ) (hn : 7 ≤ n)
    (h2 : n % 7 ≠ 2) (h5 : n % 7 ≠ 5) (P : ℕ) :
    ∃ p : ℕ, P < p ∧ IsQuad p ∧ IsQuad (p + 30 * n) ∧
      ∀ q : ℕ, p < q → q < p + 30 * n → ¬ IsQuad q := by
  classical
  let J := Finset.Ioo 0 n
  let E (X : ℕ) := (Finset.range X).filter fun p =>
    5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n)
  let B (j X : ℕ) := (Finset.range X).filter fun p =>
    5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n) ∧ (p + 30 * j).Prime
  let W (X : ℕ) := 1 + (X : ℝ) / Real.log (X : ℝ) ^ 9
  have estimates : ∀ j ∈ J, ∃ C : ℕ, ∀ X : ℕ, 3 ≤ X → ((B j X).card : ℝ) ≤ C * W X := by
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ioo.mp hj
    let S : Finset ℕ := {0, 2, 6, 8, 30 * n, 30 * n + 2, 30 * n + 6, 30 * n + 8, 30 * j}
    by_cases ad : ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ∀ d ∈ S, ¬ ℓ ∣ t + d
    · exact upper n hn h2 h5 j hj₁ hj₂ ad
    · obtain ⟨q,limit⟩ := locally_obstructed S ad
      refine ⟨q + 1, fun X hX => ?_⟩
      have incl : B j X ⊆ Finset.range (q + 1) := by
        intro p hp
        obtain ⟨_,_,⟨p₀,p₂,p₆,p₈⟩,⟨r₀,r₂,r₆,r₈⟩,pj⟩ := Finset.mem_filter.mp hp
        apply Finset.mem_range.mpr
        apply Nat.lt_succ_of_le
        apply limit p
        intro d hd
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp_all only [Nat.add_zero, Nat.add_assoc]
      have card : (B j X).card ≤ q + 1 := (Finset.card_le_card incl).trans_eq (Finset.card_range _)
      calc
        ((B j X).card : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast card
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_weight hX)
  choose! bound hbound using estimates
  obtain ⟨X,hX,hcross⟩ := lower n hn h2 h5 (P + 1 + ∑ j ∈ J, bound j)
  change ((P + 1 + ∑ j ∈ J, bound j : ℕ) : ℝ) * W X < ((E X).card : ℝ) at hcross
  by_contra none
  have cover : E X ⊆ Finset.range (P + 1) ∪ J.biUnion (fun j => B j X) := by
    intro p hp
    obtain ⟨hx, hp5, hp₁, hp₂⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
    by_cases hsmall : p ≤ P
    · exact Or.inl (by omega)
    · right
      by_contra! miss
      apply none
      refine ⟨p, by omega, hp₁, hp₂, (adjacency_iff p n hp5 (quad_residue hp5 hp₁)).mpr ?_⟩
      intro j hj₁ hj₂ hquad
      exact miss j (Finset.mem_Ioo.mpr ⟨hj₁,hj₂⟩)
        (Finset.mem_filter.mpr ⟨hx,hp5,hp₁,hp₂,hquad.1⟩)
  have sized : (E X).card ≤ P + 1 + ∑ j ∈ J, (B j X).card := by
    calc
      _ ≤ (Finset.range (P + 1) ∪ J.biUnion (fun j => B j X)).card :=
        Finset.card_le_card cover
      _ ≤ (Finset.range (P + 1)).card + (J.biUnion (fun j => B j X)).card :=
        Finset.card_union_le _ _
      _ ≤ _ := by rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
  have one_le : 1 ≤ W X := one_le_weight hX
  have small_le : ((P + 1 : ℕ) : ℝ) ≤ ((P + 1 : ℕ) : ℝ) * W X :=
    le_mul_of_one_le_right (by positivity) one_le
  have sum_le := Finset.sum_le_sum (fun j hj => hbound j hj X hX)
  have estimate : ((E X).card : ℝ) ≤ ((P + 1 + ∑ j ∈ J, bound j : ℕ) : ℝ) * W X := by
    calc
      _ ≤ ((P + 1 : ℕ) : ℝ) + ∑ j ∈ J, ((B j X).card : ℝ) := by exact_mod_cast sized
      _ ≤ ((P + 1 : ℕ) : ℝ) * W X + ∑ j ∈ J, (bound j : ℝ) * W X := add_le_add small_le sum_le
      _ = _ := by rw [← Finset.sum_mul, ← add_mul]; norm_cast
  exact (not_lt_of_ge estimate) hcross

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in

/-- The least positive period contributes four allowed indices. The witnesses
are recorded in Jud McCranie's table for Ray G. Opao's OEIS A213904. -/
theorem first_period {n : ℕ} (hn : 1 ≤ n) (hs : n < 7)
    (h2 : n % 7 ≠ 2) (h5 : n % 7 ≠ 5) :
    ∃ p : ℕ, IsQuad p ∧ IsQuad (p + 30*n) ∧
      ∀ q : ℕ, p < q → q < p + 30*n → ¬ IsQuad q := by
  have cases : n=1 ∨ n=3 ∨ n=4 ∨ n=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · refine ⟨1006301, ?_, ?_, (adjacency_iff 1006301 1 (by decide) (by decide)).mpr ?_⟩
    · norm_num [IsQuad]
    · norm_num [IsQuad]
    · intro j hj hu
      interval_cases j
  · refine ⟨11, ?_, ?_, (adjacency_iff 11 3 (by decide) (by decide)).mpr ?_⟩
    · norm_num [IsQuad]
    · norm_num [IsQuad]
    · intro j hj hu
      interval_cases j <;> norm_num [IsQuad]
  · refine ⟨1022381, ?_, ?_, (adjacency_iff 1022381 4 (by decide) (by decide)).mpr ?_⟩
    · norm_num [IsQuad]
    · norm_num [IsQuad]
    · intro j hj hu
      interval_cases j <;> norm_num [IsQuad]
  · refine ⟨3512051, ?_, ?_, (adjacency_iff 3512051 6 (by decide) (by decide)).mpr ?_⟩
    · norm_num [IsQuad]
    · norm_num [IsQuad]
    · intro j hj hu
      interval_cases j <;> norm_num [IsQuad]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213904.main := by
  intro lower upper n hn h2 h5
  by_cases first : n < 7
  · exact first_period hn first h2 h5
  · obtain ⟨p, _, hp, hq, clear⟩ := gaps_beyond lower upper n (by omega) h2 h5 0
    exact ⟨p, hp, hq, clear⟩

end OMA.R_oeis_a213904_R1

