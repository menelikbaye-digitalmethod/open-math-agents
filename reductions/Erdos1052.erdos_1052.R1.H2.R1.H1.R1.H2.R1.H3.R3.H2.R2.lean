import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- SPDX-License-Identifier: Apache-2.0 -/
-- Credit: @miracleyacchi-lab (ChatGPT)
/-!
# Reduce the original H2 to bounds on actual leaves and internal exceptions

Let P be the ordinary prime support of n (all prime factors except 2 and 5),
C(p) the ordinary prime factors of p+1, and M(p) its complete 2,5-smooth part.
H1 asks for a uniform bound on |{p in P : C(p) is empty}|.
H2 asks, for each fixed leaf bound, for a uniform bound on
|{p in P : C(p) is nonempty and M(p) is not 2}|.
Both hypotheses keep every premise of the original parent H2, including
both parities of the exponent of 5. Both hypotheses remain open.

The proved core supplies max(a,e) <= A(L,K) from exact balance and those
actual counts. Its witness is the following finite recurrence:
  N = 2*L+K, C(H) = H*2^H, D(x) = x^x,
  H_0 = 2, H_(i+1) = 64*(L+1)*D(C(H_i))^2,
  A(L,K) = 2*C(H_N)^2+4.
There are at most N critical vertices (leaves, branches, and internal
exceptions). An interval without a critical vertex contains only pure
multiplier-two prime segments, bounded by finite Cunningham arithmetic.
Finite reciprocal tails and both moving-source rational gaps then force
a critical vertex in each of N+1 disjoint intervals if an exponent exceeds A.
The contradiction is finite and elementary; no limiting operation or
S-unit finiteness theorem is assumed or invoked.

The n-level normalization uses the merged kernel_balance_one theorem of
Adam M. Carter (@adammcarter). The ordinary-prime cancellation argument
also appears in the merged parent FiveSupport.simple_prime (@jacklarmer).
This theorem-only presentation is adapted from the checked research
development at commit 1cce877913a7feb6de4df15d19a2cc4767dd21ae in
miracleyacchi-lab/open-math-agents, diagnostics/erdos1052-explicit-forest-bound-20261130/.
Later paper-only ESS refinements are not premises of this reduction.
-/

/-!
Theorem-only finite forest counting and finite prime-ray geometry.
Every set and child map is an explicit argument; no new structure or
non-proof definition is introduced. Intended for insertion after the
official parent import in a single-file reduction.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

variable {P : Finset ℕ} {C : ℕ → Finset ℕ}

theorem children_pairwise_disjoint
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r) :
    (P : Set ℕ).PairwiseDisjoint C := by
  intro p hp r hr hpr
  apply Finset.disjoint_left.mpr
  intro q hqp hqr
  exact hpr (huniq hp hr hqp hqr)

theorem biUnion_children
    (hC : ∀ {p}, p ∈ P → C p ⊆ P) :
    P.biUnion C = P \ P.filter (fun q => ∀ p ∈ P, q ∉ C p) := by
  classical
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hqp⟩
    exact ⟨hC hp hqp, fun h => h.2 p hp hqp⟩
  · rintro ⟨hq, hn⟩
    by_contra! h
    exact hn ⟨hq, h⟩

theorem sum_card_children_add_card_roots
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r) :
    (∑ p ∈ P, (C p).card) +
      (P.filter (fun q => ∀ p ∈ P, q ∉ C p)).card = P.card := by
  classical
  rw [← Finset.card_biUnion (children_pairwise_disjoint huniq), biUnion_children hC]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

theorem card_nonLeaves_add_card_leaves (P : Finset ℕ) (C : ℕ → Finset ℕ) :
    (P.filter (fun p => C p ≠ ∅)).card +
      (P.filter (fun p => C p = ∅)).card = P.card := by
  classical
  simpa only [not_not] using
    (Finset.card_filter_add_card_filter_not (s := P) (fun p => C p ≠ ∅))

theorem sum_card_children_nonLeaves (P : Finset ℕ) (C : ℕ → Finset ℕ) :
    (∑ p ∈ P.filter (fun p => C p ≠ ∅), (C p).card) =
      ∑ p ∈ P, (C p).card := by
  classical
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hn
  have hzero : C p = ∅ := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hp, h⟩)
  simp [hzero]

theorem sum_extra_children_add_card_roots
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r) :
    (∑ p ∈ P.filter (fun p => C p ≠ ∅), ((C p).card-1)) +
      (P.filter (fun q => ∀ p ∈ P, q ∉ C p)).card =
      (P.filter (fun p => C p = ∅)).card := by
  classical
  have hs : (∑ p ∈ P.filter (fun p => C p ≠ ∅), ((C p).card-1)) +
      (P.filter (fun p => C p ≠ ∅)).card = ∑ p ∈ P, (C p).card := by
    rw [← sum_card_children_nonLeaves P C]
    calc
      _ = ∑ p ∈ P.filter (fun p => C p ≠ ∅), ((C p).card-1+1) := by
        simp [Finset.sum_add_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpos := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hp).2)
        omega
  have he := sum_card_children_add_card_roots hC huniq
  have hn := card_nonLeaves_add_card_leaves P C
  omega

theorem branches_card_le_leaves
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r) :
    (P.filter (fun p => 2 ≤ (C p).card)).card ≤
      (P.filter (fun p => C p = ∅)).card := by
  classical
  have hsub : P.filter (fun p => 2 ≤ (C p).card) ⊆
      P.filter (fun p => C p ≠ ∅) := by
    intro p hp
    obtain ⟨hpP, hcard⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
    intro hc
    simp [hc] at hcard
  have hcount : (P.filter (fun p => 2 ≤ (C p).card)).card ≤
      ∑ p ∈ P.filter (fun p => C p ≠ ∅), ((C p).card-1) := by
    calc
      _ = ∑ _ ∈ P.filter (fun p => 2 ≤ (C p).card), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ P.filter (fun p => 2 ≤ (C p).card), ((C p).card-1) := by
        apply Finset.sum_le_sum
        intro p hp
        have := (Finset.mem_filter.mp hp).2
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have he := sum_extra_children_add_card_roots hC huniq
  omega

theorem critical_card_le
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r)
    (J : Finset ℕ) :
    ((P.filter (fun p => C p = ∅)) ∪
      (P.filter (fun p => 2 ≤ (C p).card)) ∪ J).card ≤
      2*(P.filter (fun p => C p = ∅)).card+J.card := by
  have hbranch := branches_card_le_leaves hC huniq
  have h1 := Finset.card_union_le
    ((P.filter (fun p => C p = ∅)) ∪ (P.filter (fun p => 2 ≤ (C p).card))) J
  have h2 := Finset.card_union_le
    (P.filter (fun p => C p = ∅)) (P.filter (fun p => 2 ≤ (C p).card))
  omega

theorem upper_roots_subset
    (hlt : ∀ {p q}, p ∈ P → q ∈ C p → q < p) (T : ℕ) :
    (P.filter (fun p => T < p)).filter
        (fun q => ∀ p ∈ P.filter (fun p => T < p),
          q ∉ (C p).filter (fun q => T < q)) ⊆
      P.filter (fun q => ∀ p ∈ P, q ∉ C p) := by
  intro q hq
  obtain ⟨hqn, hroot⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqP, hqT⟩ := Finset.mem_filter.mp hqn
  apply Finset.mem_filter.mpr
  refine ⟨hqP, ?_⟩
  intro p hp hqp
  have hpT := hqT.trans (hlt hp hqp)
  exact hroot p (Finset.mem_filter.mpr ⟨hp, hpT⟩)
    (Finset.mem_filter.mpr ⟨hqp, hqT⟩)

theorem upper_nonLeaves_subset (P : Finset ℕ) (C : ℕ → Finset ℕ) (T : ℕ) :
    (P.filter (fun p => T < p)).filter
        (fun p => (C p).filter (fun q => T < q) ≠ ∅) ⊆
      P.filter (fun p => C p ≠ ∅) := by
  intro p hp
  obtain ⟨hpn, hne⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpn).1, ?_⟩
  intro hc
  apply hne
  simp [hc]

theorem upper_leaves_card_le
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (hlt : ∀ {p q}, p ∈ P → q ∈ C p → q < p)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r)
    (T : ℕ) :
    ((P.filter (fun p => T < p)).filter
      (fun p => (C p).filter (fun q => T < q) = ∅)).card ≤
      (P.filter (fun p => C p = ∅)).card := by
  classical
  let Q := P.filter (fun p => T < p)
  let D := fun p => (C p).filter (fun q => T < q)
  have hD : ∀ {p}, p ∈ Q → D p ⊆ Q := by
    intro p hp q hq
    obtain ⟨hqp, hqT⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hC (Finset.mem_filter.mp hp).1 hqp, hqT⟩
  have hDuniq : ∀ {p r q}, p ∈ Q → r ∈ Q → q ∈ D p → q ∈ D r → p = r := by
    intro p r q hp hr hqp hqr
    exact huniq (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hqp).1 (Finset.mem_filter.mp hqr).1
  have hroots := Finset.card_le_card (upper_roots_subset hlt T)
  have hsum : (∑ p ∈ Q.filter (fun p => D p ≠ ∅), ((D p).card-1)) ≤
      ∑ p ∈ P.filter (fun p => C p ≠ ∅), ((C p).card-1) := by
    calc
      _ ≤ ∑ p ∈ Q.filter (fun p => D p ≠ ∅), ((C p).card-1) := by
        apply Finset.sum_le_sum
        intro p _
        exact Nat.sub_le_sub_right (Finset.card_filter_le _ _) 1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (upper_nonLeaves_subset P C T) (fun _ _ _ => Nat.zero_le _)
  have hF := sum_extra_children_add_card_roots hC huniq
  have hG := sum_extra_children_add_card_roots hD hDuniq
  change (Q.filter (fun p => D p = ∅)).card ≤ _
  change (Q.filter (fun q => ∀ p ∈ Q, q ∉ D p)).card ≤ _ at hroots
  omega

theorem prime_dvd_later_ray_term {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q ∣ 2^(q-1)*(q-1)+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hferm : (2 : ZMod q)^(q-1) = 1 := ZMod.pow_card_sub_one_eq_one htwo
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one, hferm]
  simp

theorem lt_later_ray_term {q : ℕ} (hq : 2 ≤ q) :
    q < 2^(q-1)*(q-1)+1 := by
  have he : 1 ≤ q-1 := by omega
  have hpow : 2 ≤ 2^(q-1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he
  have hmul := Nat.mul_le_mul_right (q-1) hpow
  omega

theorem later_ray_term_not_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ Nat.Prime (2^(q-1)*(q-1)+1) := by
  intro hp
  have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (prime_dvd_later_ray_term hq hq2)
  exact (ne_of_lt (lt_later_ray_term hq.two_le)) heq

theorem finite_multiplier_two_closed_form {f : ℕ → ℕ} {m : ℕ}
    (hzero : 1 ≤ f 0) (hstep : ∀ i < m, f (i+1)+1 = 2*f i) :
    ∀ i ≤ m, f i = 2^i*(f 0-1)+1 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [pow_zero, one_mul]
    exact (Nat.sub_add_cancel hzero).symm
  | succ i ih =>
    intro him
    have hprev := ih (by omega)
    have hs := hstep i (by omega)
    rw [hprev] at hs
    rw [pow_succ]
    nlinarith

theorem finite_prime_segment_length_lt {f : ℕ → ℕ} {m : ℕ}
    (hprime : ∀ i ≤ m, (f i).Prime) (hodd : f 0 ≠ 2)
    (hstep : ∀ i < m, f (i+1)+1 = 2*f i) : m < f 0-1 := by
  by_contra h
  have hind : f 0-1 ≤ m := by omega
  have hform := finite_multiplier_two_closed_form
    (hprime 0 (Nat.zero_le m)).one_lt.le hstep (f 0-1) hind
  apply later_ray_term_not_prime (hprime 0 (Nat.zero_le m)) hodd
  rw [← hform]
  exact hprime _ hind

theorem finite_prime_segment_length_le {f : ℕ → ℕ} {m : ℕ}
    (hprime : ∀ i ≤ m, (f i).Prime) (hodd : f 0 ≠ 2)
    (hstep : ∀ i < m, f (i+1)+1 = 2*f i) : m ≤ f 0-2 := by
  have hlt := finite_prime_segment_length_lt hprime hodd hstep
  omega

theorem finite_prime_segment_endpoint_le {f : ℕ → ℕ} {m H : ℕ}
    (hprime : ∀ i ≤ m, (f i).Prime) (hodd : f 0 ≠ 2)
    (hstep : ∀ i < m, f (i+1)+1 = 2*f i) (hstart : f 0 ≤ H) :
    f m ≤ H*2^H := by
  have hq : 1 ≤ f 0 := (hprime 0 (Nat.zero_le m)).one_lt.le
  have hH : 1 ≤ H := hq.trans hstart
  have hlen := finite_prime_segment_length_le hprime hodd hstep
  have hmH : m ≤ H := by omega
  have hform := finite_multiplier_two_closed_form hq hstep m le_rfl
  have hpow : 2^m ≤ 2^H := Nat.pow_le_pow_right (by decide) hmH
  have hsub : f 0-1 ≤ H-1 := Nat.sub_le_sub_right hstart 1
  have hmul := Nat.mul_le_mul hpow hsub
  have hone : 1 ≤ 2^H := Nat.one_le_pow _ _ (by decide)
  have hcap : 2^H*(H-1)+1 ≤ H*2^H := by
    calc
      2^H*(H-1)+1 ≤ 2^H*(H-1)+2^H := Nat.add_le_add_left hone _
      _ = 2^H*((H-1)+1) := by ring
      _ = H*2^H := by rw [Nat.sub_add_cancel hH, Nat.mul_comm]
  rw [hform]
  exact (Nat.add_le_add_right hmul 1).trans hcap

theorem pure_ray_zero {q : ℕ} (hq : 1 ≤ q) : 2^0*(q-1)+1 = q := by
  simp [Nat.sub_add_cancel hq]

theorem pure_ray_step (q i : ℕ) :
    (2^(i+1)*(q-1)+1)+1 = 2*(2^i*(q-1)+1) := by
  rw [pow_succ]
  ring

theorem exists_marked_pure_segment {P marked : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hstep : ∀ p ∈ P, p ∉ marked → ∃ q ∈ P, p+1 = 2*q)
    {p : ℕ} (hp : p ∈ P) :
    ∃ q ∈ marked, ∃ m : ℕ,
      q ≤ p ∧ p = 2^m*(q-1)+1 ∧ ∀ i ≤ m, 2^i*(q-1)+1 ∈ P := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hpm : p ∈ marked
    · refine ⟨p, hpm, 0, le_rfl, ?_, ?_⟩
      · exact (pure_ray_zero (hprime p hp).one_lt.le).symm
      · intro i hi
        have : i = 0 := by omega
        rw [this, pure_ray_zero (hprime p hp).one_lt.le]
        exact hp
    · obtain ⟨q, hq, heq⟩ := hstep p hp hpm
      have hqlt : q < p := by have := (hprime q hq).two_le; omega
      obtain ⟨r, hr, m, hrq, hqr, hpath⟩ := ih q hqlt hq
      have hlast : p = 2^(m+1)*(r-1)+1 := by
        have hs := pure_ray_step r m
        rw [← hqr] at hs
        omega
      refine ⟨r, hr, m+1, hrq.trans hqlt.le, hlast, ?_⟩
      intro i hi
      by_cases him : i ≤ m
      · exact hpath i him
      · have : i = m+1 := by omega
        simpa [this, ← hlast] using hp

theorem empty_marked_interval_bounds_nodes {P marked : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2)
    (hmarked : marked ⊆ P)
    (hstep : ∀ p ∈ P, p ∉ marked → ∃ q ∈ P, p+1 = 2*q)
    {H U : ℕ} (hempty : ∀ q ∈ marked, H < q → U < q)
    {p : ℕ} (hp : p ∈ P) (hpU : p ≤ U) : p ≤ H*2^H := by
  obtain ⟨q, hq, m, hqp, heq, hpath⟩ := exists_marked_pure_segment hprime hstep hp
  have hqP : q ∈ P := hmarked hq
  have hqH : q ≤ H := by
    by_contra h
    have := hempty q hq (by omega)
    omega
  have hzero : 2^0*(q-1)+1 = q := pure_ray_zero (hprime q hqP).one_lt.le
  have hbound := finite_prime_segment_endpoint_le
    (f := fun i => 2^i*(q-1)+1) (m := m) (H := H)
    (fun i hi => hprime _ (hpath i hi))
    (by simpa only [hzero] using hodd q hqP)
    (fun i _ => pure_ray_step q i)
    (by simpa only [hzero] using hqH)
  simpa only [← heq] using hbound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

theorem numerator_lt_twice_denominator {N D m : ℕ}
    (hD : 0 < D) (hgap : N*(m+1) < 2*m*D) : N < 2*D := by
  by_contra h
  have hle : 2*D ≤ N := Nat.le_of_not_gt h
  have hmul := Nat.mul_le_mul_right (m+1) hle
  nlinarith

/-- A uniform bound for every positive rational gap to the moving
integer-source target. No bound on m is assumed. -/
theorem uniform_positive_gap {N D m : ℕ}
    (hD : 0 < D) (hgap : N*(m+1) < 2*m*D) :
    (1:ℚ)/(4*(D:ℚ)^2) ≤
      2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) := by
  have hd : 0 < (D:ℚ) := by exact_mod_cast hD
  have hd1 : 1 ≤ (D:ℚ) := by exact_mod_cast hD
  have hm : 0 ≤ (m:ℚ) := by exact_mod_cast Nat.zero_le m
  have hm1 : 0 < (m:ℚ)+1 := by linarith
  have hnd : N+1 ≤ 2*D := numerator_lt_twice_denominator hD hgap
  have hn : (N:ℚ)+1 ≤ 2*(D:ℚ) := by exact_mod_cast hnd
  have hnum_nat : N*(m+1)+1 ≤ 2*m*D := hgap
  have hnum' : (N:ℚ)*((m:ℚ)+1)+1 ≤ 2*(m:ℚ)*(D:ℚ) := by
    exact_mod_cast hnum_nat
  have hnum : (1:ℚ) ≤ 2*(m:ℚ)*(D:ℚ)-(N:ℚ)*((m:ℚ)+1) := by linarith
  have hden : 0 < (D:ℚ)*((m:ℚ)+1) := mul_pos hd hm1
  have hden4 : 0 < 4*(D:ℚ)^2 := by nlinarith [sq_pos_of_pos hd]
  have heq : 2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) =
      (2*(m:ℚ)*(D:ℚ)-(N:ℚ)*((m:ℚ)+1))/((D:ℚ)*((m:ℚ)+1)) := by
    field_simp
  by_cases hsmall : (m:ℚ)+1 ≤ 4*(D:ℚ)
  · have hden_le : (D:ℚ)*((m:ℚ)+1) ≤ 4*(D:ℚ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsmall hd.le]
    calc
      (1:ℚ)/(4*(D:ℚ)^2) ≤ 1/((D:ℚ)*((m:ℚ)+1)) :=
        (div_le_div_iff₀ hden4 hden).mpr (by simpa using hden_le)
      _ ≤ (2*(m:ℚ)*(D:ℚ)-(N:ℚ)*((m:ℚ)+1))/((D:ℚ)*((m:ℚ)+1)) :=
        (div_le_div_iff_of_pos_right hden).mpr hnum
      _ = _ := heq.symm
  · have htwo : 0 < 2*(D:ℚ) := by linarith
    have hleft : (1:ℚ)/(D:ℚ) ≤ 2-(N:ℚ)/(D:ℚ) := by
      calc
        (1:ℚ)/(D:ℚ) ≤ (2*(D:ℚ)-(N:ℚ))/(D:ℚ) :=
          (div_le_div_iff_of_pos_right hd).mpr (by linarith)
        _ = _ := by field_simp
    have hright : (2:ℚ)/((m:ℚ)+1) ≤ 1/(2*(D:ℚ)) :=
      (div_le_div_iff₀ hm1 htwo).mpr (by linarith)
    have htarget : 2*(m:ℚ)/((m:ℚ)+1) = 2-2/((m:ℚ)+1) := by
      field_simp
      ring
    have hsplit : (1:ℚ)/(D:ℚ)-1/(2*(D:ℚ)) = 1/(2*(D:ℚ)) := by
      field_simp
      ring
    have hhalf : (1:ℚ)/(2*(D:ℚ)) ≤
        2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) := by
      rw [htarget]
      linarith
    calc
      (1:ℚ)/(4*(D:ℚ)^2) ≤ 1/(2*(D:ℚ)) :=
        (div_le_div_iff₀ hden4 htwo).mpr (by nlinarith)
      _ ≤ _ := hhalf

/-- Convenient version with the strict rational inequality as input. -/
theorem uniform_positive_gap_of_div_lt {N D m : ℕ} (hD : 0 < D)
    (hgap : (N:ℚ)/(D:ℚ) < 2*(m:ℚ)/((m:ℚ)+1)) :
    (1:ℚ)/(4*(D:ℚ)^2) ≤
      2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) := by
  have hd : 0 < (D:ℚ) := by exact_mod_cast hD
  have hm1 : 0 < (m:ℚ)+1 := by
    have : 0 ≤ (m:ℚ) := by exact_mod_cast Nat.zero_le m
    linarith
  apply uniform_positive_gap hD
  have hcross := (div_lt_div_iff₀ hd hm1).mp hgap
  exact_mod_cast hcross


theorem one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h0 : 0 ≤ f i := hf0 i (by simp)
    have h1 : f i ≤ 1 := hf1 i (by simp)
    have hs0 : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf0 j (by simp [hj])
    have hs1 : ∀ j ∈ s, f j ≤ 1 := fun j hj => hf1 j (by simp [hj])
    have hp0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg hs0
    have hp1 : (∏ j ∈ s, f j) ≤ 1 := Finset.prod_le_one hs0 hs1
    have hh := ih hs0 hs1
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hp1)]


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

theorem ratio_eq_fraction (S : Finset ℕ) :
    (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) =
      ((∏ p ∈ S, (p+1) : ℕ):ℚ)/((∏ p ∈ S, p : ℕ):ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Finset.prod_div_distrib]

theorem denominator_pos {P S : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p) (hS : S ⊆ P) :
    0 < ∏ p ∈ S, p := by
  exact Finset.prod_pos (fun p hp => hlabel p (hS hp))

theorem ratio_pos {P S : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p) (hS : S ⊆ P) :
    0 < ∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ) := by
  apply Finset.prod_pos
  intro p hp
  have h : 0 < (p:ℚ) := by exact_mod_cast hlabel p (hS hp)
  positivity

theorem ratio_subset_le {P S : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p) (hS : S ⊆ P) :
    (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) ≤ ∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ) := by
  apply Finset.prod_le_prod_of_subset_of_one_le hS
  · intro p hp
    have hpos : 0 < (p:ℚ) := by exact_mod_cast hlabel p (hS hp)
    exact (div_pos (by linarith) hpos).le
  · intro p hp _
    have hpos : 0 < (p:ℚ) := by exact_mod_cast hlabel p hp
    apply (le_div_iff₀ hpos).mpr
    linarith

theorem source_target_lt_two (b j : ℕ) :
    2*(b:ℚ)^j/((b:ℚ)^j+1) < 2 := by
  have hb : 0 ≤ (b:ℚ)^j := pow_nonneg (Nat.cast_nonneg b) j
  apply (div_lt_iff₀ (by positivity : 0 < (b:ℚ)^j+1)).mpr
  linarith

theorem binary_normalized_source_identity {a e : ℕ} {P : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (1+1/(2:ℚ)^a)*(∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) =
      2*(5:ℚ)^e/((5:ℚ)^e+1) := by
  have hx : (2:ℚ)^a ≠ 0 := ne_of_gt (pow_pos (by norm_num) a)
  have hy : (5:ℚ)^e+1 ≠ 0 := by positivity
  have hd : ((∏ p ∈ P, p : ℕ):ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (denominator_pos hlabel (fun _ h => h))
  have hc : ((2:ℚ)^a+1)*((5:ℚ)^e+1)*((∏ p ∈ P, (p+1) : ℕ):ℚ) =
      (2:ℚ)^(a+1)*(5:ℚ)^e*((∏ p ∈ P, p : ℕ):ℚ) := by
    exact_mod_cast hbal
  rw [pow_succ] at hc
  rw [ratio_eq_fraction]
  field_simp
  nlinarith [hc]

theorem five_normalized_source_identity {a e : ℕ} {P : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (1+1/(5:ℚ)^e)*(∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) =
      2*(2:ℚ)^a/((2:ℚ)^a+1) := by
  have hy : (5:ℚ)^e ≠ 0 := ne_of_gt (pow_pos (by norm_num) e)
  have hx : (2:ℚ)^a+1 ≠ 0 := by positivity
  have hd : ((∏ p ∈ P, p : ℕ):ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (denominator_pos hlabel (fun _ h => h))
  have hc : ((2:ℚ)^a+1)*((5:ℚ)^e+1)*((∏ p ∈ P, (p+1) : ℕ):ℚ) =
      (2:ℚ)^(a+1)*(5:ℚ)^e*((∏ p ∈ P, p : ℕ):ℚ) := by
    exact_mod_cast hbal
  rw [pow_succ] at hc
  rw [ratio_eq_fraction]
  field_simp
  nlinarith [hc]

theorem ratio_lt_five_target {a e : ℕ} {P : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) < 2*(5:ℚ)^e/((5:ℚ)^e+1) := by
  rw [← binary_normalized_source_identity hlabel hbal]
  have hr := ratio_pos hlabel (S := P) (fun _ h => h)
  have hx : 0 < 1/(2:ℚ)^a := by positivity
  nlinarith [mul_pos hr hx]

theorem ratio_lt_two_target {a e : ℕ} {P : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) < 2*(2:ℚ)^a/((2:ℚ)^a+1) := by
  rw [← five_normalized_source_identity hlabel hbal]
  have hr := ratio_pos hlabel (S := P) (fun _ h => h)
  have hx : 0 < 1/(5:ℚ)^e := by positivity
  nlinarith [mul_pos hr hx]

theorem ratio_lt_two {a e : ℕ} {P : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) < 2 :=
  (ratio_lt_five_target hlabel hbal).trans (source_target_lt_two 5 e)

theorem subset_uniform_five_gap {a e : ℕ} {P S : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) (hS : S ⊆ P) :
    (1:ℚ)/(4*((∏ p ∈ S, p : ℕ):ℚ)^2) ≤
      2*(5:ℚ)^e/((5:ℚ)^e+1)-(∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) := by
  have h := (ratio_subset_le hlabel hS).trans_lt (ratio_lt_five_target hlabel hbal)
  rw [ratio_eq_fraction] at h ⊢
  have result := uniform_positive_gap_of_div_lt
    (N := ∏ p ∈ S, (p+1)) (m := 5^e) (denominator_pos hlabel hS)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using result

theorem subset_uniform_two_gap {a e : ℕ} {P S : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) (hS : S ⊆ P) :
    (1:ℚ)/(4*((∏ p ∈ S, p : ℕ):ℚ)^2) ≤
      2*(2:ℚ)^a/((2:ℚ)^a+1)-(∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) := by
  have h := (ratio_subset_le hlabel hS).trans_lt (ratio_lt_two_target hlabel hbal)
  rw [ratio_eq_fraction] at h ⊢
  have result := uniform_positive_gap_of_div_lt
    (N := ∏ p ∈ S, (p+1)) (m := 2^a) (denominator_pos hlabel hS)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using result

theorem subset_denominator_le {S : Finset ℕ} {B : ℕ}
    (hlabel : ∀ p ∈ S, 0 < p) (hB : 1 ≤ B) (hcut : ∀ p ∈ S, p ≤ B) :
    (∏ p ∈ S, p) ≤ B^B := by
  have hsub : S ⊆ Finset.Icc 1 B := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨hlabel p hp, hcut p hp⟩
  have hcard : S.card ≤ B := by
    have := Finset.card_le_card hsub
    simpa using this
  calc
    (∏ p ∈ S, p) ≤ B^S.card := Finset.prod_le_pow_card S (fun p => p) B hcut
    _ ≤ B^B := Nat.pow_le_pow_right (by omega) hcard

theorem bounded_subset_uniform_five_gap {a e : ℕ} {P S : Finset ℕ} {B : ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (hS : S ⊆ P) (hB : 1 ≤ B) (hcut : ∀ p ∈ S, p ≤ B) :
    (1:ℚ)/(4*((B^B:ℕ):ℚ)^2) ≤
      2*(5:ℚ)^e/((5:ℚ)^e+1)-(∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) := by
  have hd : 0 < ((∏ p ∈ S, p : ℕ):ℚ) := by
    exact_mod_cast denominator_pos hlabel hS
  have hD : 0 < ((B^B:ℕ):ℚ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < B)
  have hle : ((∏ p ∈ S, p : ℕ):ℚ) ≤ ((B^B:ℕ):ℚ) := by
    exact_mod_cast subset_denominator_le (fun p hp => hlabel p (hS hp)) hB hcut
  have hgap := subset_uniform_five_gap hlabel hbal hS
  apply le_trans _ hgap
  apply (div_le_div_iff₀ (by positivity : 0 < 4*((B^B:ℕ):ℚ)^2)
    (by positivity : 0 < 4*((∏ p ∈ S, p : ℕ):ℚ)^2)).mpr
  nlinarith [sq_nonneg (((B^B:ℕ):ℚ)-((∏ p ∈ S, p : ℕ):ℚ))]

theorem bounded_subset_uniform_two_gap {a e : ℕ} {P S : Finset ℕ} {B : ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (hS : S ⊆ P) (hB : 1 ≤ B) (hcut : ∀ p ∈ S, p ≤ B) :
    (1:ℚ)/(4*((B^B:ℕ):ℚ)^2) ≤
      2*(2:ℚ)^a/((2:ℚ)^a+1)-(∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) := by
  have hd : 0 < ((∏ p ∈ S, p : ℕ):ℚ) := by
    exact_mod_cast denominator_pos hlabel hS
  have hD : 0 < ((B^B:ℕ):ℚ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < B)
  have hle : ((∏ p ∈ S, p : ℕ):ℚ) ≤ ((B^B:ℕ):ℚ) := by
    exact_mod_cast subset_denominator_le (fun p hp => hlabel p (hS hp)) hB hcut
  have hgap := subset_uniform_two_gap hlabel hbal hS
  apply le_trans _ hgap
  apply (div_le_div_iff₀ (by positivity : 0 < 4*((B^B:ℕ):ℚ)^2)
    (by positivity : 0 < 4*((∏ p ∈ S, p : ℕ):ℚ)^2)).mpr
  nlinarith [sq_nonneg (((B^B:ℕ):ℚ)-((∏ p ∈ S, p : ℕ):ℚ))]

theorem subset_ratio_eq_full_mul_inverse_tail {P S : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p) (hS : S ⊆ P) :
    (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) =
      (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) * ∏ p ∈ P \ S, (p:ℚ)/((p:ℚ)+1) := by
  have hsplit : (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) =
      (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) *
      ∏ p ∈ P \ S, ((p:ℚ)+1)/(p:ℚ) := by
    simpa [mul_comm] using (Finset.prod_sdiff
      (f := fun p : ℕ => ((p:ℚ)+1)/(p:ℚ)) hS).symm
  have hcancel : (∏ p ∈ P \ S, ((p:ℚ)+1)/(p:ℚ)) *
      (∏ p ∈ P \ S, (p:ℚ)/((p:ℚ)+1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hpos : 0 < (p:ℚ) := by
      exact_mod_cast hlabel p (Finset.mem_sdiff.mp hp).1
    field_simp
  rw [hsplit, mul_assoc, hcancel, mul_one]

theorem ratio_difference_le_twice_reciprocal_tail {P S : Finset ℕ}
    (hlabel : ∀ p ∈ P, 0 < p) (hfull : (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) ≤ 2)
    (hS : S ⊆ P) :
    (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) ≤
      2*∑ p ∈ P \ S, (1:ℚ)/(p:ℚ) := by
  let f : ℕ → ℚ := fun p => (p:ℚ)/((p:ℚ)+1)
  have hf0 : ∀ p ∈ P \ S, 0 ≤ f p := by
    intro p _
    dsimp [f]
    positivity
  have hf1 : ∀ p ∈ P \ S, f p ≤ 1 := by
    intro p _
    dsimp [f]
    apply (div_le_one (by positivity : 0 < (p:ℚ)+1)).mpr
    linarith
  have hunion := one_sub_prod_le_sum_one_sub (P \ S) f hf0 hf1
  have hsum : (∑ p ∈ P \ S, (1-f p)) ≤ ∑ p ∈ P \ S, (1:ℚ)/(p:ℚ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpos : 0 < (p:ℚ) := by
      exact_mod_cast hlabel p (Finset.mem_sdiff.mp hp).1
    have hid : 1-f p = 1/((p:ℚ)+1) := by
      dsimp [f]
      field_simp
      ring
    rw [hid]
    exact (div_le_div_iff₀ (by positivity : 0 < (p:ℚ)+1) hpos).mpr (by linarith)
  have hnon : 0 ≤ ∑ p ∈ P \ S, (1:ℚ)/(p:ℚ) := by positivity
  have hr := (ratio_pos hlabel (S := P) (fun _ h => h)).le
  have hmul := mul_le_mul_of_nonneg_left (hunion.trans hsum) hr
  have hfinal := mul_le_mul_of_nonneg_right hfull hnon
  have hid : (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) =
      (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ))*(1-∏ p ∈ P \ S, f p) := by
    rw [subset_ratio_eq_full_mul_inverse_tail hlabel hS]
    dsimp [f]
    ring
  rw [hid]
  exact hmul.trans hfinal

theorem ratio_difference_le_cutoff {a e : ℕ} {P S : Finset ℕ} {L T : ℕ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p)) (hS : S ⊆ P)
    (htail : (∑ p ∈ P \ S, (1:ℚ)/(p:ℚ)) ≤ 2*(L:ℚ)/(T:ℚ)) :
    (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) ≤
      4*(L:ℚ)/(T:ℚ) := by
  have h := ratio_difference_le_twice_reciprocal_tail hlabel
    (ratio_lt_two hlabel hbal).le hS
  have hm := mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℚ) ≤ 2)
  calc
    _ ≤ 2*(2*(L:ℚ)/(T:ℚ)) := h.trans hm
    _ = 4*(L:ℚ)/(T:ℚ) := by ring

theorem five_target_gap_le_tail_plus_source {a e : ℕ} {P S : Finset ℕ} {t : ℚ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (ht : (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) ≤ t) :
    2*(5:ℚ)^e/((5:ℚ)^e+1) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) ≤
      t+2/(2:ℚ)^a := by
  have hp : 0 < (2:ℚ)^a := by positivity
  have hr := (div_le_div_iff_of_pos_right hp).mpr (ratio_lt_two hlabel hbal).le
  have hid : 2*(5:ℚ)^e/((5:ℚ)^e+1) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) =
      ((∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ))-(∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ))) +
        (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ))/(2:ℚ)^a := by
    rw [← binary_normalized_source_identity hlabel hbal]
    ring
  rw [hid]
  exact add_le_add ht hr

theorem two_target_gap_le_tail_plus_source {a e : ℕ} {P S : Finset ℕ} {t : ℚ}
    (hlabel : ∀ p ∈ P, 0 < p)
    (hbal : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (ht : (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) ≤ t) :
    2*(2:ℚ)^a/((2:ℚ)^a+1) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) ≤
      t+2/(2:ℚ)^e := by
  have hp : 0 < (5:ℚ)^e := by positivity
  have hq : 0 < (2:ℚ)^e := by positivity
  have hr := (div_le_div_iff_of_pos_right hp).mpr (ratio_lt_two hlabel hbal).le
  have hpow : (2:ℚ)^e ≤ (5:ℚ)^e := by
    exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 5) e
  have hdiv : (2:ℚ)/(5:ℚ)^e ≤ 2/(2:ℚ)^e :=
    (div_le_div_iff₀ hp hq).mpr (by linarith)
  have hid : 2*(2:ℚ)^a/((2:ℚ)^a+1) - (∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ)) =
      ((∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ))-(∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ))) +
        (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ))/(5:ℚ)^e := by
    rw [← five_normalized_source_identity hlabel hbal]
    ring
  rw [hid]
  exact add_le_add ht (hr.trans hdiv)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

theorem child_doubling_scale {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqd : q ∣ p+1) : 2*(q-1) ≤ p-1 := by
  have ho := hp.odd_of_ne_two hp2
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ho.add_one
  have hboth : q*2 ∣ p+1 :=
    Nat.Prime.dvd_mul_of_dvd_ne hq2 hq Nat.prime_two hqd h2
  have hle := Nat.le_of_dvd (by omega : 0 < p+1) hboth
  omega

theorem sum_weight_le_twice_leaf_sum (P : Finset ℕ) (C : ℕ → Finset ℕ)
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r)
    (w : ℕ → ℚ) (hpos : ∀ p ∈ P, 0 ≤ w p)
    (hdouble : ∀ p ∈ P, ∀ q ∈ C p, 2*w p ≤ w q) :
    (∑ p ∈ P, w p) ≤ 2*∑ p ∈ P.filter (fun p => C p = ∅), w p := by
  classical
  let I := P.filter (fun p => C p ≠ ∅)
  have hne (p : ℕ) (hp : p ∈ I) : (C p).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hp).2
  let select (p : ℕ) : ℕ := if hp : p ∈ I then (hne p hp).choose else 0
  have hselect (p : ℕ) (hp : p ∈ I) : select p ∈ C p := by
    simp only [select, dif_pos hp]
    exact (hne p hp).choose_spec
  have hinj : Set.InjOn select (I : Set ℕ) := by
    intro p hp q hq heq
    apply huniq (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 (hselect p hp)
    rw [heq]
    exact hselect q hq
  have hsub : I.image select ⊆ P := by
    intro q hq
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hq
    rw [← heq]
    exact hC (Finset.mem_filter.mp hp).1 (hselect p hp)
  have hsum : 2*(∑ p ∈ I, w p) ≤ ∑ p ∈ P, w p := by
    calc
      2*(∑ p ∈ I, w p) = ∑ p ∈ I, 2*w p := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ I, w (select p) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hdouble p (Finset.mem_filter.mp hp).1 _ (hselect p hp)
      _ = ∑ q ∈ I.image select, w q := (Finset.sum_image hinj).symm
      _ ≤ ∑ p ∈ P, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => hpos p hp)
  have hpartition : (∑ p ∈ I, w p)+(∑ p ∈ P.filter (fun p => C p = ∅), w p) =
      ∑ p ∈ P, w p := by
    simpa only [I, not_not] using
      (Finset.sum_filter_add_sum_filter_not P (fun p => C p ≠ ∅) w)
  linarith

theorem reciprocal_tail_le_of_upper_leaves (P : Finset ℕ) (C : ℕ → Finset ℕ)
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r)
    {T L : ℕ} (hT : 0 < T)
    (hlabel : ∀ p ∈ P, 1 < p)
    (hscale : ∀ p ∈ P, ∀ q ∈ C p, 2*(q-1) ≤ p-1)
    (hL : ((P.filter (fun p => T < p)).filter
      (fun p => (C p).filter (fun q => T < q) = ∅)).card ≤ L) :
    (∑ p ∈ P.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤ 2*(L:ℚ)/(T:ℚ) := by
  let Q := P.filter (fun p => T < p)
  let D := fun p => (C p).filter (fun q => T < q)
  let w : ℕ → ℚ := fun p => 1/((p:ℚ)-1)
  have hQ (p : ℕ) (hp : p ∈ Q) : p ∈ P ∧ T < p := Finset.mem_filter.mp hp
  have hD : ∀ {p}, p ∈ Q → D p ⊆ Q := by
    intro p hp q hq
    obtain ⟨hqc, hqT⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hC (hQ p hp).1 hqc, hqT⟩
  have hDuniq : ∀ {p r q}, p ∈ Q → r ∈ Q → q ∈ D p → q ∈ D r → p = r := by
    intro p r q hp hr hqp hqr
    exact huniq (hQ p hp).1 (hQ r hr).1
      (Finset.mem_filter.mp hqp).1 (Finset.mem_filter.mp hqr).1
  have hpos (p : ℕ) (hp : p ∈ Q) : 0 < (p:ℚ)-1 := by
    have := hlabel p (hQ p hp).1
    exact_mod_cast (show 0 < (p:ℤ)-1 by omega)
  have hdouble : ∀ p ∈ Q, ∀ q ∈ D p, 2*w p ≤ w q := by
    intro p hp q hq
    have hqQ := hD hp hq
    have hscaleN := hscale p (hQ p hp).1 q (Finset.mem_filter.mp hq).1
    have hpp := hlabel p (hQ p hp).1
    have hqp := hlabel q (hQ q hqQ).1
    have hscaleQ : 2*((q:ℚ)-1) ≤ (p:ℚ)-1 := by
      have hc : (2:ℚ)*((q-1:ℕ):ℚ) ≤ ((p-1:ℕ):ℚ) := by exact_mod_cast hscaleN
      simpa only [Nat.cast_sub hpp.le, Nat.cast_sub hqp.le, Nat.cast_one] using hc
    dsimp [w]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (hpos p hp) (hpos q hqQ)).mpr
    simpa using hscaleQ
  have htotal := sum_weight_le_twice_leaf_sum Q D hD hDuniq w
    (fun p hp => (div_pos (by norm_num) (hpos p hp)).le) hdouble
  have hleafsum : (∑ p ∈ Q.filter (fun p => D p = ∅), w p) ≤
      ((Q.filter (fun p => D p = ∅)).card:ℚ)/(T:ℚ) := by
    calc
      _ ≤ ∑ _p ∈ Q.filter (fun p => D p = ∅), (1:ℚ)/(T:ℚ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpQ := (Finset.mem_filter.mp hp).1
        have hTp : (T:ℚ) ≤ (p:ℚ)-1 := by
          have := (hQ p hpQ).2
          exact_mod_cast (show (T:ℤ) ≤ (p:ℤ)-1 by omega)
        apply (div_le_div_iff₀ (hpos p hpQ) (by exact_mod_cast hT)).mpr
        simpa using hTp
      _ = _ := by simp [div_eq_mul_inv]
  have hLQ : ((Q.filter (fun p => D p = ∅)).card:ℚ) ≤ (L:ℚ) := by
    exact_mod_cast hL
  calc
    _ ≤ ∑ p ∈ Q, w p := by
      apply Finset.sum_le_sum
      intro p hp
      have hpQ : p ∈ Q := hp
      have hpp : 0 < (p:ℚ) := by have := hpos p hpQ; linarith
      apply (div_le_div_iff₀ hpp (hpos p hpQ)).mpr
      linarith
    _ ≤ 2*∑ p ∈ Q.filter (fun p => D p = ∅), w p := htotal
    _ ≤ 2*(((Q.filter (fun p => D p = ∅)).card:ℚ)/(T:ℚ)) :=
      mul_le_mul_of_nonneg_left hleafsum (by norm_num)
    _ ≤ 2*((L:ℚ)/(T:ℚ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_iff_of_pos_right (by exact_mod_cast hT)).mpr hLQ
    _ = _ := by ring

theorem reciprocal_tail_le (P : Finset ℕ) (C : ℕ → Finset ℕ)
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (hlt : ∀ {p q}, p ∈ P → q ∈ C p → q < p)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r)
    {T : ℕ} (hT : 0 < T) (hlabel : ∀ p ∈ P, 1 < p)
    (hscale : ∀ p ∈ P, ∀ q ∈ C p, 2*(q-1) ≤ p-1) :
    (∑ p ∈ P.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤
      2*((P.filter (fun p => C p = ∅)).card:ℚ)/(T:ℚ) :=
  reciprocal_tail_le_of_upper_leaves P C hC huniq hT hlabel hscale
    (upper_leaves_card_le hC hlt huniq T)

theorem reciprocal_tail_le_of_leaves_le (P : Finset ℕ) (C : ℕ → Finset ℕ)
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (hlt : ∀ {p q}, p ∈ P → q ∈ C p → q < p)
    (huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r)
    {T L : ℕ} (hT : 0 < T) (hlabel : ∀ p ∈ P, 1 < p)
    (hscale : ∀ p ∈ P, ∀ q ∈ C p, 2*(q-1) ≤ p-1)
    (hL : (P.filter (fun p => C p = ∅)).card ≤ L) :
    (∑ p ∈ P.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤ 2*(L:ℚ)/(T:ℚ) :=
  reciprocal_tail_le_of_upper_leaves P C hC huniq hT hlabel hscale
    ((upper_leaves_card_le hC hlt huniq T).trans hL)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

theorem mem_ordinary_factors {n q : ℕ} :
    q ∈ (n.primeFactors.erase 2).erase 5 ↔
      (q.Prime ∧ q ≠ 2 ∧ q ≠ 5) ∧ q ∣ n ∧ n ≠ 0 := by
  simp only [Finset.mem_erase, Nat.mem_primeFactors]
  tauto

theorem ordinary_prime_product_not_dvd {q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p, hmem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp ▸ hmem)

/-- Each ordinary prime has exactly one supplying factor in the balance. -/
theorem ordinary_simple_prime {a e F G q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (E : F * G = 2^(a+1)*5^e*∏ p ∈ P, p) (hd : q ∣ F) :
    q ∈ P ∧ ¬ q^2 ∣ F := by
  have hblock : ¬ q ∣ 2^(a+1)*5^e := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h))
  have hmem : q ∈ P := by
    by_contra hn
    have hr : q ∣ F * G := hd.mul_right _
    rw [E] at hr
    exact (hq.dvd_mul.mp hr).elim hblock (ordinary_prime_product_not_dvd hq hP hn)
  refine ⟨hmem, ?_⟩
  intro hsq
  have hr := hsq.mul_right G
  rw [E, pow_two, ← Finset.mul_prod_erase P (fun t => t) hmem, mul_left_comm] at hr
  have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hr
  exact (hq.dvd_mul.mp hd').elim hblock (ordinary_prime_product_not_dvd hq
    (fun p ht => hP p (Finset.mem_of_mem_erase ht)) (Finset.notMem_erase _ _))

theorem prime_factors_power_split {n : ℕ} (hn : n ≠ 0) :
    n = 2^(n.factorization 2)*5^(n.factorization 5)*
      ∏ q ∈ (n.primeFactors.erase 2).erase 5, q^(n.factorization q) := by
  classical
  let f : ℕ → ℕ := fun q => q^(n.factorization q)
  have peel (S : Finset ℕ) (r : ℕ) (h : r ∉ S → f r = 1) :
      ∏ q ∈ S, f q = f r * ∏ q ∈ S.erase r, f q := by
    by_cases hr : r ∈ S
    · exact (Finset.mul_prod_erase S f hr).symm
    · simp [Finset.erase_eq_of_notMem hr, h hr]
  have h2 : 2 ∉ n.primeFactors → f 2 = 1 := by
    intro h
    have hd : ¬ 2 ∣ n := fun hdiv => h (Nat.prime_two.mem_primeFactors hdiv hn)
    simp [f, Nat.factorization_eq_zero_of_not_dvd hd]
  have h5 : 5 ∉ n.primeFactors.erase 2 → f 5 = 1 := by
    intro h
    have hd : ¬ 5 ∣ n := by
      intro hdiv
      exact h (Finset.mem_erase.mpr ⟨by decide,
        (show Nat.Prime 5 by decide).mem_primeFactors hdiv hn⟩)
    simp [f, Nat.factorization_eq_zero_of_not_dvd hd]
  calc
    n = ∏ q ∈ n.primeFactors, f q := Nat.prod_primeFactors_pow_factorization hn
    _ = f 2 * ∏ q ∈ n.primeFactors.erase 2, f q := peel _ 2 h2
    _ = f 2 * (f 5 * ∏ q ∈ (n.primeFactors.erase 2).erase 5, f q) := by
      rw [peel _ 5 h5]
    _ = _ := by dsimp [f]; ring

theorem ordinary_factorization_split {n : ℕ} (hn : n ≠ 0)
    (hsq : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 → ¬ q^2 ∣ n) :
    n = 2^(n.factorization 2)*5^(n.factorization 5)*
      ∏ q ∈ (n.primeFactors.erase 2).erase 5, q := by
  calc
    n = 2^(n.factorization 2)*5^(n.factorization 5)*
      ∏ q ∈ (n.primeFactors.erase 2).erase 5, q^(n.factorization q) :=
        prime_factors_power_split hn
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      obtain ⟨ho, hd, _⟩ := mem_ordinary_factors.mp hq
      have hl := (ho.1.dvd_iff_one_le_factorization hn).mp hd
      have hu : n.factorization q < 2 := by
        by_contra h
        exact hsq q ho ((ho.1.pow_dvd_iff_le_factorization hn).mpr (by omega))
      have hone : n.factorization q = 1 := by omega
      rw [hone, pow_one]

theorem balance_successor_simple {a e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*∏ r ∈ P, r)
    (hp : p ∈ P) (hq : q.Prime ∧ q ≠ 2 ∧ q ≠ 5) (hd : q ∣ p+1) :
    q ∈ P ∧ ¬ q^2 ∣ p+1 := by
  have hdiv : p+1 ∣ (2^a+1)*(5^e+1)*(∏ r ∈ P, (r+1)) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hp) _
  have h := ordinary_simple_prime (fun r hr => (hP r hr).1) hq.1 hq.2.1 hq.2.2
    (G := 1) (by simpa only [mul_one] using E) (hd.trans hdiv)
  exact ⟨h.1, fun hs => h.2 (hs.trans hdiv)⟩

theorem balance_children_mem {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*∏ r ∈ P, r)
    {p : ℕ} (hp : p ∈ P) : ((p+1).primeFactors.erase 2).erase 5 ⊆ P := by
  intro q hq
  obtain ⟨hqo, hqd, _⟩ := mem_ordinary_factors.mp hq
  exact (balance_successor_simple hP E hp hqo hqd).1

theorem balance_child_lt {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ ((p+1).primeFactors.erase 2).erase 5) : q < p := by
  obtain ⟨ho, hd, _⟩ := mem_ordinary_factors.mp hq
  have hpodd := (hP p hp).1.odd_of_ne_two (hP p hp).2.1
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp hpodd.add_one
  have hboth : q*2 ∣ p+1 :=
    Nat.Prime.dvd_mul_of_dvd_ne ho.2.1 ho.1 Nat.prime_two hd h2
  have hle := Nat.le_of_dvd (by omega : 0 < p+1) hboth
  have hqge := ho.1.two_le
  omega

theorem balance_unique_parent {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*∏ r ∈ P, r)
    {p r q : ℕ} (hp : p ∈ P) (hr : r ∈ P)
    (hqp : q ∈ ((p+1).primeFactors.erase 2).erase 5)
    (hqr : q ∈ ((r+1).primeFactors.erase 2).erase 5) : p = r := by
  classical
  obtain ⟨hqo, hqpd, _⟩ := mem_ordinary_factors.mp hqp
  obtain ⟨_, hqrd, _⟩ := mem_ordinary_factors.mp hqr
  by_contra hne
  have hr' : r ∈ P.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hr⟩
  have hd := hqrd.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hr')
  have hs : q^2 ∣ ∏ t ∈ P, (t+1) := by
    rw [← Finset.mul_prod_erase P (fun t : ℕ => t+1) hp, pow_two]
    exact mul_dvd_mul hqpd hd
  have h := ordinary_simple_prime (fun r hr => (hP r hr).1) hqo.1 hqo.2.1 hqo.2.2
    (G := 1) (by simpa only [mul_one] using E)
    (dvd_mul_of_dvd_right (hqpd.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hp)) _)
  exact h.2 (dvd_mul_of_dvd_right hs _)

theorem balance_successor_factorization {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*∏ r ∈ P, r)
    {p : ℕ} (hp : p ∈ P) :
    p+1 = 2^((p+1).factorization 2)*5^((p+1).factorization 5)*
      ∏ q ∈ ((p+1).primeFactors.erase 2).erase 5, q := by
  apply ordinary_factorization_split (by omega)
  intro q hqo hs
  have hd := (show q ∣ q^2 from ⟨q, by ring⟩).trans hs
  exact (balance_successor_simple hP E hp hqo hd).2 hs

/-- Outside leaves, branches and internal non-two multipliers, the actual
successor is exactly twice its unique ordinary child. -/
theorem noncritical_pure_step {P : Finset ℕ} {C : ℕ → Finset ℕ} {M : ℕ → ℕ}
    (hC : ∀ {p}, p ∈ P → C p ⊆ P)
    (hfac : ∀ p ∈ P, p+1 = M p * ∏ q ∈ C p, q)
    {p : ℕ} (hp : p ∈ P)
    (hn : p ∉ P.filter (fun p => C p = ∅) ∪ P.filter (fun p => 2 ≤ (C p).card) ∪
      P.filter (fun p => C p ≠ ∅ ∧ M p ≠ 2)) : ∃ q ∈ P, p+1 = 2*q := by
  classical
  have hnone : C p ≠ ∅ ∧ ¬ 2 ≤ (C p).card ∧ M p = 2 := by
    simp only [Finset.mem_union, Finset.mem_filter, hp, true_and, not_or,
      not_and, not_not] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2 hn.1.1⟩
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hnone.1)
  have hcard : (C p).card = 1 := by omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hqmem : q ∈ C p := by rw [hq]; exact Finset.mem_singleton_self q
  refine ⟨q, hC hp hqmem, ?_⟩
  simpa only [hnone.2.2, hq, Finset.prod_singleton] using hfac p hp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

theorem chain_cap_monotone : Monotone (fun H : ℕ => H * 2^H) := by
  intro H J hHJ
  exact Nat.mul_le_mul hHJ (Nat.pow_le_pow_right (by decide) hHJ)

theorem self_le_chain_cap (H : ℕ) : H ≤ H * 2^H := by
  have hpow : 1 ≤ 2^H := Nat.one_le_pow H 2 (by decide)
  simpa using Nat.mul_le_mul_left H hpow

theorem next_cutoff_gt_chain_cap (L : ℕ) {H : ℕ} (hH : 2 ≤ H) :
    H * 2^H < 64*(L+1)*((H*2^H)^(H*2^H))^2 := by
  have hc : 2 ≤ H*2^H := hH.trans (self_le_chain_cap H)
  have hd : H*2^H ≤ (H*2^H)^(H*2^H) := by
    exact le_self_pow (by omega) (by omega)
  have hds : (H*2^H)^(H*2^H) ≤ ((H*2^H)^(H*2^H))^2 := by
    exact le_self_pow (by omega) (by decide)
  have hpositive : 0 < ((H*2^H)^(H*2^H))^2 := by omega
  nlinarith

/-- A finite set cannot meet more consecutive disjoint intervals than its cardinality. -/
theorem card_ge_of_interval_witnesses (S : Finset ℕ) (H : ℕ → ℕ)
    (N : ℕ) (hH : Monotone H)
    (hit : ∀ i ≤ N, ∃ q ∈ S, H i < q ∧ q ≤ H (i+1)) :
    N+1 ≤ S.card := by
  classical
  have hex (i : Fin (N+1)) : ∃ q ∈ S, H i < q ∧ q ≤ H (i+1) :=
    hit i (by omega)
  let f : Fin (N+1) → S := fun i =>
    ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).1⟩
  have hf (i : Fin (N+1)) : H i < (f i : ℕ) ∧ (f i : ℕ) ≤ H (i+1) :=
    (Classical.choose_spec (hex i)).2
  have hinj : Function.Injective f := by
    intro i j heq
    apply Fin.ext
    have hvalue : (f i : ℕ) = (f j : ℕ) := congrArg Subtype.val heq
    have hi := hf i
    have hj := hf j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hm := hH (show (i:ℕ)+1 ≤ j by omega)
      omega
    · have hm := hH (show (j:ℕ)+1 ≤ i by omega)
      omega
  simpa using Fintype.card_le_of_injective f hinj

/-- The witness is the explicit finite recurrence stated in the file header.
No compactness or limiting argument is used. -/
theorem cutoff_count_bound (L K : ℕ) : ∃ A : ℕ,
    ∀ (S : Finset ℕ) (x : ℕ), S.card ≤ 2*L+K →
    (∀ H : ℕ, 2 ≤ H → 2*(H*2^H)^2+5 ≤ x →
      ∃ q ∈ S, H < q ∧ q ≤ 64*(L+1)*((H*2^H)^(H*2^H))^2) → x ≤ A := by
  let U : ℕ → ℕ := fun H => 64*(L+1)*((H*2^H)^(H*2^H))^2
  let H : ℕ → ℕ := Nat.rec 2 (fun _ h => U h)
  have hrec (i : ℕ) : H (i+1) = U (H i) := rfl
  have htwo (i : ℕ) : 2 ≤ H i := by
    induction i with
    | zero => simp [H]
    | succ i ih =>
      have hs := next_cutoff_gt_chain_cap L ih
      have hc := self_le_chain_cap (H i)
      change 2 ≤ U (H i)
      dsimp [U]
      omega
  have hmono : StrictMono H := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hs := next_cutoff_gt_chain_cap L (htwo i)
    have hc := self_le_chain_cap (H i)
    change H i < U (H i)
    exact lt_of_le_of_lt hc hs
  refine ⟨2*(H (2*L+K)*2^(H (2*L+K)))^2+4, ?_⟩
  intro S x hcard hforce
  by_contra hx
  have hx' : 2*(H (2*L+K)*2^(H (2*L+K)))^2+5 ≤ x := by omega
  have hcount : 2*L+K+1 ≤ S.card := by
    apply card_ge_of_interval_witnesses S H (2*L+K) hmono.monotone
    intro i hi
    have hHi := hmono.monotone hi
    have hCi := chain_cap_monotone hHi
    have hCi2 := Nat.pow_le_pow_left hCi 2
    dsimp only at hCi2
    have hlarge : 2*(H i*2^(H i))^2+5 ≤ x := by omega
    simpa only [hrec, U] using hforce (H i) (htwo i) hlarge
  omega

theorem denominator_le_power_two (C : ℕ) : C^C ≤ 2^(C^2) := by
  have hc : C ≤ 2^C := (show C < 2^C from Nat.lt_two_pow_self).le
  calc
    C^C ≤ (2^C)^C := Nat.pow_le_pow_left hc C
    _ = 2^(C^2) := by rw [← pow_mul]; simp [pow_two]

theorem source_denominator_large {C x : ℕ} (hx : 2*C^2+5 ≤ x) :
    32*(C^C)^2 ≤ 2^x := by
  have hd := Nat.pow_le_pow_left (denominator_le_power_two C) 2
  have heq : 32*(2^(C^2))^2 = 2^(2*C^2+5) := by
    rw [← pow_mul, show C^2*2 = 2*C^2 by omega, pow_add]
    norm_num
    exact Nat.mul_comm _ _
  calc
    32*(C^C)^2 ≤ 32*(2^(C^2))^2 := Nat.mul_le_mul_left 32 hd
    _ = 2^(2*C^2+5) := heq
    _ ≤ 2^x := Nat.pow_le_pow_right (by decide) hx

theorem source_error_le_gap_fraction {C x : ℕ} (hC : 0 < C)
    (hx : 2*C^2+5 ≤ x) :
    (2:ℚ)/(2:ℚ)^x ≤ 1/(16*((C^C:ℕ):ℚ)^2) := by
  have hd : 0 < ((C^C:ℕ):ℚ) := by exact_mod_cast Nat.pow_pos hC
  have hden : 0 < 16*((C^C:ℕ):ℚ)^2 := by positivity
  have hp : 0 < (2:ℚ)^x := by positivity
  apply (div_le_div_iff₀ hp hden).mpr
  have hn := source_denominator_large hx
  have hq : (32:ℚ)*((C^C:ℕ):ℚ)^2 ≤ (2:ℚ)^x := by exact_mod_cast hn
  nlinarith

theorem tail_error_lt_gap_fraction (L : ℕ) {H : ℕ} (hH : 2 ≤ H) :
    (4:ℚ)*L/((64*(L+1)*((H*2^H)^(H*2^H))^2:ℕ):ℚ) <
      1/(16*(((H*2^H)^(H*2^H):ℕ):ℚ)^2) := by
  have hC : 0 < H*2^H := by have := self_le_chain_cap H; omega
  have hd : 0 < (((H*2^H)^(H*2^H):ℕ):ℚ) := by
    exact_mod_cast Nat.pow_pos hC
  have hL : 0 ≤ (L:ℚ) := by exact_mod_cast Nat.zero_le L
  have heq : ((64*(L+1)*((H*2^H)^(H*2^H))^2:ℕ):ℚ) =
      64*((L:ℚ)+1)*(((H*2^H)^(H*2^H):ℕ):ℚ)^2 := by
    push_cast
    rfl
  have hu : 0 < ((64*(L+1)*((H*2^H)^(H*2^H))^2:ℕ):ℚ) := by
    rw [heq]; positivity
  have hden : 0 < 16*(((H*2^H)^(H*2^H):ℕ):ℚ)^2 := by positivity
  apply (div_lt_div_iff₀ hu hden).mpr
  rw [heq]
  nlinarith [sq_pos_of_pos hd]

/-- A nonzero rational prefix gap cannot be filled by the finite tail. -/
theorem no_large_gap_with_small_tail {L H x : ℕ} {g : ℚ}
    (hH : 2 ≤ H) (hx : 2*(H*2^H)^2+5 ≤ x)
    (hgap : 1/(4*(((H*2^H)^(H*2^H):ℕ):ℚ)^2) ≤ g)
    (hupper : g ≤ (4:ℚ)*L/((64*(L+1)*((H*2^H)^(H*2^H))^2:ℕ):ℚ)
      +(2:ℚ)/(2:ℚ)^x) : False := by
  have hC : 0 < H*2^H := by have := self_le_chain_cap H; omega
  have hd : 0 < (((H*2^H)^(H*2^H):ℕ):ℚ) := by exact_mod_cast Nat.pow_pos hC
  have he := source_error_le_gap_fraction hC hx
  have ht := tail_error_lt_gap_fraction L hH
  have hpos : (0:ℚ) < 1/(16*(((H*2^H)^(H*2^H):ℕ):ℚ)^2) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos hd))
  have hratio : (1:ℚ)/(4*(((H*2^H)^(H*2^H):ℕ):ℚ)^2) =
      4*(1/(16*(((H*2^H)^(H*2^H):ℕ):ℚ)^2)) := by ring
  rw [hratio] at hgap
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

/-- Both source exponents have a uniform explicit bound once the actual
number of leaves and internal non-two multipliers are bounded. -/
theorem bounded_complexity (L0 K0 : ℕ) : ∃ A : ℕ,
    ∀ (a e : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) →
    (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p) →
    (P.filter (fun p => ((p+1).primeFactors.erase 2).erase 5 = ∅)).card ≤ L0 →
    (P.filter (fun p => ((p+1).primeFactors.erase 2).erase 5 ≠ ∅ ∧
      2^((p+1).factorization 2)*5^((p+1).factorization 5) ≠ 2)).card ≤ K0 →
    max a e ≤ A := by
  classical
  obtain ⟨A, hA⟩ := cutoff_count_bound L0 K0
  refine ⟨A, ?_⟩
  intro a e P hP E hL hK
  let C : ℕ → Finset ℕ := fun p => ((p+1).primeFactors.erase 2).erase 5
  let M : ℕ → ℕ := fun p => 2^((p+1).factorization 2)*5^((p+1).factorization 5)
  let marked : Finset ℕ := P.filter (fun p => C p = ∅) ∪
    P.filter (fun p => 2 ≤ (C p).card) ∪ P.filter (fun p => C p ≠ ∅ ∧ M p ≠ 2)
  change (P.filter (fun p => C p = ∅)).card ≤ L0 at hL
  change (P.filter (fun p => C p ≠ ∅ ∧ M p ≠ 2)).card ≤ K0 at hK
  have hC : ∀ {p}, p ∈ P → C p ⊆ P := fun hp => balance_children_mem hP E hp
  have hlt : ∀ {p q}, p ∈ P → q ∈ C p → q < p := fun hp hq => balance_child_lt hP hp hq
  have huniq : ∀ {p r q}, p ∈ P → r ∈ P → q ∈ C p → q ∈ C r → p = r :=
    fun hp hr hqp hqr => balance_unique_parent hP E hp hr hqp hqr
  have hfac : ∀ p ∈ P, p+1 = M p * ∏ q ∈ C p, q :=
    fun _ hp => balance_successor_factorization hP E hp
  have hmarked : marked ⊆ P := by
    apply Finset.union_subset
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · exact Finset.filter_subset _ _
  have hcard : marked.card ≤ 2*L0+K0 := by
    have hc := critical_card_le hC huniq (P.filter (fun p => C p ≠ ∅ ∧ M p ≠ 2))
    change marked.card ≤ 2*(P.filter (fun p => C p = ∅)).card +
      (P.filter (fun p => C p ≠ ∅ ∧ M p ≠ 2)).card at hc
    omega
  have hstep : ∀ p ∈ P, p ∉ marked → ∃ q ∈ P, p+1 = 2*q :=
    fun _ hp hn => noncritical_pure_step hC hfac hp hn
  have hlabel : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hscale : ∀ p ∈ P, ∀ q ∈ C p, 2*(q-1) ≤ p-1 := by
    intro p hp q hq
    obtain ⟨hqo, hqd, _⟩ := mem_ordinary_factors.mp hq
    exact child_doubling_scale (hP p hp).1 (hP p hp).2.1 hqo.1 hqo.2.1 hqd
  apply hA marked (max a e) hcard
  intro H hH hx
  let U : ℕ := 64*(L0+1)*((H*2^H)^(H*2^H))^2
  by_contra hnone
  have hempty : ∀ q ∈ marked, H < q → U < q := by
    intro q hq hqH
    by_contra hnq
    exact hnone ⟨q, hq, hqH, Nat.le_of_not_gt hnq⟩
  let S := P.filter (fun p => p ≤ U)
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hB : 1 ≤ H*2^H := by have := self_le_chain_cap H; omega
  have hcut : ∀ p ∈ S, p ≤ H*2^H := by
    intro p hp
    obtain ⟨hpP, hpU⟩ := Finset.mem_filter.mp hp
    exact empty_marked_interval_bounds_nodes (fun r hr => (hP r hr).1)
      (fun r hr => (hP r hr).2.1) hmarked hstep hempty hpP hpU
  have hU : 0 < U := by
    have := next_cutoff_gt_chain_cap L0 hH
    omega
  have hdiff : P \ S = P.filter (fun p => U < p) := by
    ext p
    by_cases hp : p ∈ P <;> simp [S, hp, not_le]
  have htail : (∑ p ∈ P \ S, (1:ℚ)/(p:ℚ)) ≤ 2*(L0:ℚ)/(U:ℚ) := by
    rw [hdiff]
    exact reciprocal_tail_le_of_leaves_le P C hC hlt huniq hU
      (fun p hp => (hP p hp).1.one_lt) hscale hL
  have hproduct := ratio_difference_le_cutoff hlabel E hSP htail
  by_cases ha : 2*(H*2^H)^2+5 ≤ a
  · have hgap := bounded_subset_uniform_five_gap hlabel E hSP hB hcut
    have hupper := five_target_gap_le_tail_plus_source hlabel E hproduct
    exact no_large_gap_with_small_tail hH ha hgap hupper
  · have he : 2*(H*2^H)^2+5 ≤ e := by omega
    have hgap := bounded_subset_uniform_two_gap hlabel E hSP hB hcut
    have hupper := two_target_gap_le_tail_plus_source hlabel E hproduct
    exact no_large_gap_with_small_tail hH he hgap hupper

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

/-- Extract the complete ordinary support and both sources from the
literal upstream hypotheses.  The support is the specified finite set,
not an existentially selected subset of ordinary factors. -/
theorem exact_balance_of_unitaryPerfect {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    (∀ p ∈ (n.primeFactors.erase 2).erase 5,
      p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
    (2^(padicValNat 2 n)+1)*(5^(n.factorization 5)+1)*
        (Finset.prod ((n.primeFactors.erase 2).erase 5) (fun p : ℕ => p + 1)) =
      2^(padicValNat 2 n+1)*5^(n.factorization 5)*
        (∏ p ∈ (n.primeFactors.erase 2).erase 5, p) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hr5 ((hu r).mp ⟨hp, hr2,
        (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h5sq := ((hu 5).mpr rfl).2.2
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans h5sq, hn0⟩
  obtain ⟨hP, hbalance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
      hn h5 (by decide) hs
  have hsupport :
      (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) =
        (n.primeFactors.erase 2).erase 5 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_erase]
    tauto
  rw [hsupport] at hP hbalance
  refine ⟨?_, ?_⟩
  · intro p hp
    exact ⟨(hP p hp).1, (hP p hp).2, (Finset.mem_erase.mp hp).1⟩
  · simpa only [Nat.factorization_def n Nat.prime_two,
      Nat.add_comm 1 (5 ^ n.factorization 5)] using hbalance

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2

/-- Uniformly bound the total number of actual ordinary leaves in the
full two-source forest, on precisely the original H2 domain. -/
def H1 : Prop :=
  ∃ L0 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 8 ∣ n.factorization 5) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    (((n.primeFactors.erase 2).erase 5).filter (fun p =>
      ((p+1).primeFactors.erase 2).erase 5 = ∅)).card ≤ L0

/-- For each fixed leaf bound, uniformly bound the actual internal
vertices whose full 2,5-smooth multiplier differs from 2.  Leaves are
excluded, and a branching vertex with multiplier 2 is not counted. -/
def H2 : Prop :=
  ∀ L0 : ℕ, ∃ K0 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 8 ∣ n.factorization 5) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    (((n.primeFactors.erase 2).erase 5).filter (fun p =>
      ((p+1).primeFactors.erase 2).erase 5 = ∅)).card ≤ L0 →
    (((n.primeFactors.erase 2).erase 5).filter (fun p =>
      ((p+1).primeFactors.erase 2).erase 5 ≠ ∅ ∧
      2^((p+1).factorization 2)*5^((p+1).factorization 5) ≠ 2)).card ≤ K0

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.H2 := by
  rintro ⟨L0, hL⟩ hK
  obtain ⟨K0, hK⟩ := hK L0
  obtain ⟨A, hA⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore.bounded_complexity L0 K0
  refine ⟨A, ?_⟩
  intro n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 hbad
  obtain ⟨hP, hbalance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.ForestCore.exact_balance_of_unitaryPerfect hn hu
  have hLeaves := hL n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 hbad
  have hExceptions := hK n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 hbad hLeaves
  exact (le_max_left _ _).trans
    (hA (padicValNat 2 n) (n.factorization 5) ((n.primeFactors.erase 2).erase 5)
      hP hbalance hLeaves hExceptions)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2
