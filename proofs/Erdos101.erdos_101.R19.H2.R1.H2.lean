import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1
import Mathlib

/-!
# A small sample determines points on half the four-point graphs

For a point on d graphs, the probability of missing a second sampled secant is
at most 2/(1+d q²). A missed point costs at most d graphs. Summing their product
bounds the expected number of lost graphs by 2|P|/q², even at points of low
degree. Choosing q proportional to 1/√|P| gives a sample of order √|P|.

The general lemma applies to blocks of at least four points when two distinct
blocks have at most one point in common. The target is H2 of bennybuoy's reduction in PR #63020. The finite Bernoulli
weights, local triple calculation, square-root sampling, and normalized size/loss
argument come from SlipstreamAI's R3.H1 proof.
-/

/-
The finite Bernoulli weights, product factorization, triple estimate, and two-success
indicator estimate below are copied from @SlipstreamAI's merged
`proofs/Erdos101.erdos_101.R3.H1.lean` in lefttosolve2/open-math-agents.
`pointwise_miss` abstracts that proof's pencil calculation from affine lines to
an arbitrary finite indexed family of pairwise disjoint triples.
-/

namespace Erdos101R3H1Proof

open scoped Classical BigOperators

/- ### Part 3: Finite Bernoulli product measure on Finset.powerset -/

def bWeight {α : Type*} (q : ℝ) (U B : Finset α) : ℝ :=
  q ^ B.card * (1 - q) ^ (U.card - B.card)

lemma bWeight_nonneg {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (U B : Finset α) :
    0 ≤ bWeight q U B := by
  unfold bWeight
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

lemma sum_bWeight {α : Type*} [DecidableEq α] (q : ℝ) (U : Finset α) :
    ∑ B ∈ U.powerset, bWeight q U B = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [bWeight]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ U.powerset, bWeight q (insert a U) B =
          (1 - q) * ∑ B ∈ U.powerset, bWeight q U B := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B hB
        have hBU : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        unfold bWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hBU, pow_succ]
        ring
      have h2 : ∑ B ∈ U.powerset.image (insert a), bWeight q (insert a U) B =
          q * ∑ B ∈ U.powerset, bWeight q U B := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B hB
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          unfold bWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
              Nat.succ_sub_succ, pow_succ]
          ring
        · intro B₁ hB₁ B₂ hB₂ hEq
          have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
          have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
      exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a C))

lemma sum_bWeight_card {α : Type*} [DecidableEq α] (q : ℝ) (U : Finset α) :
    ∑ B ∈ U.powerset, bWeight q U B * (B.card : ℝ) = q * (U.card : ℝ) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [bWeight]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ U.powerset, bWeight q (insert a U) B * (B.card : ℝ) =
          (1 - q) * ∑ B ∈ U.powerset, bWeight q U B * (B.card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B hB
        have hBU : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        unfold bWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hBU, pow_succ]
        ring
      have h2 : ∑ B ∈ U.powerset.image (insert a), bWeight q (insert a U) B * (B.card : ℝ) =
          q * (∑ B ∈ U.powerset, bWeight q U B * (B.card : ℝ) +
               ∑ B ∈ U.powerset, bWeight q U B) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B hB
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          unfold bWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
              Nat.succ_sub_succ, pow_succ, Nat.cast_add, Nat.cast_one]
          ring
        · intro B₁ hB₁ B₂ hB₂ hEq
          have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
          have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih, sum_bWeight, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
      exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a C))

lemma sum_bWeight_mul_disjoint {α : Type*} [DecidableEq α] (q : ℝ) {A C : Finset α} (hAC : Disjoint A C)
    (f g : Finset α → ℝ) :
    ∑ B ∈ (A ∪ C).powerset, bWeight q (A ∪ C) B * (f (B ∩ A) * g (B ∩ C)) =
      (∑ B₁ ∈ A.powerset, bWeight q A B₁ * f B₁) *
      (∑ B₂ ∈ C.powerset, bWeight q C B₂ * g B₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : Finset α × Finset α => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨B₁, B₂⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_powerset]
    exact Finset.union_subset_union hp.1 hp.2
  · rintro ⟨B₁, B₂⟩ hp ⟨D₁, D₂⟩ hq hEq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp hq
    dsimp only at hEq
    have h1 : B₁ = D₁ := by
      have := congrArg (fun X => X ∩ A) hEq
      have hB2A : B₂ ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.symm.mono_left hp.2)
      have hD2A : D₂ ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.symm.mono_left hq.2)
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
             Finset.inter_eq_left.mpr hq.1, hB2A, hD2A] using this
    have h2 : B₂ = D₂ := by
      have := congrArg (fun X => X ∩ C) hEq
      have hB1C : B₁ ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.mono_left hp.1)
      have hD1C : D₁ ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.mono_left hq.1)
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
             Finset.inter_eq_left.mpr hq.2, hB1C, hD1C] using this
    exact Prod.ext h1 h2
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_powerset] at hB
    refine ⟨(B ∩ A, B ∩ C), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · dsimp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hB]
  · rintro ⟨B₁, B₂⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    dsimp only
    have hdisj : Disjoint B₁ B₂ := hAC.mono hp.1 hp.2
    have hB1A : (B₁ ∪ B₂) ∩ A = B₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hAC.symm.mono_left hp.2), Finset.union_empty]
    have hB2C : (B₁ ∪ B₂) ∩ C = B₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
          Finset.disjoint_iff_inter_eq_empty.mp (hAC.mono_left hp.1), Finset.empty_union]
    have hc1 : B₁.card ≤ A.card := Finset.card_le_card hp.1
    have hc2 : B₂.card ≤ C.card := Finset.card_le_card hp.2
    have hsub_card : (A ∪ C).card - (B₁ ∪ B₂).card =
        (A.card - B₁.card) + (C.card - B₂.card) := by
      rw [Finset.card_union_of_disjoint hAC, Finset.card_union_of_disjoint hdisj]
      omega
    rw [hB1A, hB2C]
    unfold bWeight
    rw [hsub_card, Finset.card_union_of_disjoint hdisj, pow_add, pow_add]
    ring

lemma sum_bWeight_prod_disjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι] (q : ℝ) (U : Finset α)
    (F : Finset ι) (A : ι → Finset α) (h : ι → Finset α → ℝ)
    (hsub : ∀ i ∈ F, A i ⊆ U)
    (hpw : (F : Set ι).PairwiseDisjoint A) :
    ∑ B ∈ U.powerset, bWeight q U B * ∏ i ∈ F, h i (B ∩ A i) =
      ∏ i ∈ F, (∑ C ∈ (A i).powerset, bWeight q (A i) C * h i C) := by
  induction F using Finset.induction_on generalizing U with
  | empty =>
    simp [sum_bWeight]
  | @insert i F hi ih =>
    have hAiU : A i ⊆ U := hsub i (Finset.mem_insert_self i F)
    have hsplit : A i ∪ (U \ A i) = U := Finset.union_sdiff_of_subset hAiU
    have hdisj : Disjoint (A i) (U \ A i) := Finset.disjoint_sdiff
    have hsub' : ∀ j ∈ F, A j ⊆ U \ A i := by
      intro j hj
      rw [Finset.subset_sdiff]
      refine ⟨hsub j (Finset.mem_insert_of_mem hj), ?_⟩
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      exact hpw (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj))
        (Finset.mem_coe.mpr (Finset.mem_insert_self i F)) hne
    have hpw' : (F : Set ι).PairwiseDisjoint A :=
      hpw.subset (Finset.coe_subset.mpr (Finset.subset_insert i F))
    have hrewrite :
        ∑ B ∈ U.powerset, bWeight q U B * ∏ j ∈ insert i F, h j (B ∩ A j) =
        ∑ B ∈ (A i ∪ (U \ A i)).powerset,
          bWeight q (A i ∪ (U \ A i)) B *
            (h i (B ∩ A i) * ∏ j ∈ F, h j ((B ∩ (U \ A i)) ∩ A j)) := by
      rw [hsplit]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.prod_insert hi]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      have hinter : (B ∩ (U \ A i)) ∩ A j = B ∩ A j := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hsub' j hj)]
      rw [hinter]
    rw [hrewrite, sum_bWeight_mul_disjoint q hdisj (h i)
          (fun C => ∏ j ∈ F, h j (C ∩ A j)),
        ih (U \ A i) hsub' hpw', Finset.prod_insert hi]

lemma sum_bWeight_triple_bound {α : Type*} [DecidableEq α] {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    {A : Finset α} (hA : A.card = 3) :
    ∑ C ∈ A.powerset, bWeight q A C * (if 2 ≤ C.card then (1 / 2 : ℝ) else 1) ≤ 1 - q ^ 2 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hA
  have h1 : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  have hpow : ({x, y, z} : Finset α).powerset =
      {∅, {x}, {y}, {z}, {x, y}, {x, z}, {y, z}, {x, y, z}} := by
    ext C
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Finset.subset_iff]
    constructor
    · intro hC
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> by_cases hz : z ∈ C
      · right; right; right; right; right; right; right
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hw => hC hw, fun hw => by rcases hw with rfl | rfl | rfl <;> assumption⟩
      · right; right; right; right; left
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hw => by rcases hC hw with rfl | rfl | rfl <;> tauto,
               fun hw => by rcases hw with rfl | rfl <;> assumption⟩
      · right; right; right; right; right; left
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hw => by rcases hC hw with rfl | rfl | rfl <;> tauto,
               fun hw => by rcases hw with rfl | rfl <;> assumption⟩
      · right; left
        ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw => by rcases hC hw with rfl | rfl | rfl <;> tauto,
               fun hw => by rcases hw with rfl; exact hx⟩
      · right; right; right; right; right; right; left
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hw => by rcases hC hw with rfl | rfl | rfl <;> tauto,
               fun hw => by rcases hw with rfl | rfl <;> assumption⟩
      · right; right; left
        ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw => by rcases hC hw with rfl | rfl | rfl <;> tauto,
               fun hw => by rcases hw with rfl; exact hy⟩
      · right; right; right; left
        ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw => by rcases hC hw with rfl | rfl | rfl <;> tauto,
               fun hw => by rcases hw with rfl; exact hz⟩
      · left
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw; rcases hC hw with rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) w hw
      · simp at hw
      · simp only [Finset.mem_singleton] at hw; subst hw; simp
      · simp only [Finset.mem_singleton] at hw; subst hw; simp
      · simp only [Finset.mem_singleton] at hw; subst hw; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw; exact hw
  rw [hpow]
  have hs0 : (∅ : Finset α) ∉ ({{x}, {y}, {z}, {x, y}, {x, z}, {y, z}, {x, y, z}} :
      Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact (Finset.singleton_ne_empty x) h.symm
    · exact (Finset.singleton_ne_empty y) h.symm
    · exact (Finset.singleton_ne_empty z) h.symm
    · exact (Finset.insert_ne_empty x {y}) h.symm
    · exact (Finset.insert_ne_empty x {z}) h.symm
    · exact (Finset.insert_ne_empty y {z}) h.symm
    · exact (Finset.insert_ne_empty x {y, z}) h.symm
  have hs1 : ({x} : Finset α) ∉ ({{y}, {z}, {x, y}, {x, z}, {y, z}, {x, y, z}} :
      Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact hxy (by simpa using congrArg (x ∈ ·) h)
    · exact hxz (by simpa using congrArg (x ∈ ·) h)
    · exact hxy.symm (by simpa using congrArg (y ∈ ·) h)
    · exact hxz.symm (by simpa using congrArg (z ∈ ·) h)
    · exact hxy (by simpa [hxz] using congrArg (x ∈ ·) h)
    · exact hxy.symm (by simpa using congrArg (y ∈ ·) h)
  have hs2 : ({y} : Finset α) ∉ ({{z}, {x, y}, {x, z}, {y, z}, {x, y, z}} :
      Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact hyz (by simpa using congrArg (y ∈ ·) h)
    · exact hxy (by simpa using congrArg (x ∈ ·) h)
    · exact hxy (by simpa using congrArg (x ∈ ·) h)
    · exact hyz.symm (by simpa using congrArg (z ∈ ·) h)
    · exact hxy (by simpa using congrArg (x ∈ ·) h)
  have hs3 : ({z} : Finset α) ∉ ({{x, y}, {x, z}, {y, z}, {x, y, z}} :
      Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
    · exact hxz (by simpa using congrArg (x ∈ ·) h)
    · exact hxz (by simpa using congrArg (x ∈ ·) h)
    · exact hyz (by simpa using congrArg (y ∈ ·) h)
    · exact hxz (by simpa using congrArg (x ∈ ·) h)
  have hs4 : ({x, y} : Finset α) ∉ ({{x, z}, {y, z}, {x, y, z}} :
      Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · exact hyz.symm (by simpa [hxz.symm] using congrArg (z ∈ ·) h)
    · exact hyz.symm (by simpa [hxz.symm] using congrArg (z ∈ ·) h)
    · exact hyz.symm (by simpa [hxz.symm] using congrArg (z ∈ ·) h)
  have hs5 : ({x, z} : Finset α) ∉ ({{y, z}, {x, y, z}} : Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h
    · exact hxy.symm (by simpa [hyz] using congrArg (y ∈ ·) h)
    · exact hxy.symm (by simpa [hyz] using congrArg (y ∈ ·) h)
  have hs6 : ({y, z} : Finset α) ∉ ({{x, y, z}} : Finset (Finset α)) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hxy (by simpa [hxz] using congrArg (x ∈ ·) h)
  rw [Finset.sum_insert hs0, Finset.sum_insert hs1, Finset.sum_insert hs2,
      Finset.sum_insert hs3, Finset.sum_insert hs4, Finset.sum_insert hs5,
      Finset.sum_insert hs6, Finset.sum_singleton]
  have hcxy : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
  have hcxz : ({x, z} : Finset α).card = 2 := Finset.card_pair hxz
  have hcyz : ({y, z} : Finset α).card = 2 := Finset.card_pair hyz
  unfold bWeight
  rw [h1, hcxy, hcxz, hcyz, Finset.card_empty, Finset.card_singleton]
  norm_num
  nlinarith [sq_nonneg q]

lemma bernoulli_inv_bound {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    (1 - x) ^ d * (1 + (d : ℝ) * x) ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1x : 0 ≤ (1 - x) ^ d := pow_nonneg (by linarith) d
    have hstep : (1 - x) * (1 + ((d + 1 : ℕ) : ℝ) * x) ≤ 1 + (d : ℝ) * x := by
      push_cast
      nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) d]
    calc
      (1 - x) ^ (d + 1) * (1 + ((d + 1 : ℕ) : ℝ) * x)
          = (1 - x) ^ d * ((1 - x) * (1 + ((d + 1 : ℕ) : ℝ) * x)) := by rw [pow_succ]; ring
      _ ≤ (1 - x) ^ d * (1 + (d : ℝ) * x) := mul_le_mul_of_nonneg_left hstep h1x
      _ ≤ 1 := ih

lemma indicator_le_two_mul_half_pow (k : ℕ) :
    (if k < 2 then (1 : ℝ) else 0) ≤ 2 * (1 / 2 : ℝ) ^ k := by
  by_cases h0 : k = 0
  · subst h0; norm_num
  · by_cases h1 : k = 1
    · subst h1; norm_num
    · have hk2 : ¬ k < 2 := by omega
      rw [if_neg hk2]
      positivity

/-- A Bernoulli sample captures pairs in fewer than two disjoint triples with at most
this probability. Capturing a pair means taking at least two elements of the triple. -/
theorem pointwise_miss {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (q : ℝ) (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2) (U : Finset α)
    (F : Finset ι) (A : ι → Finset α) (hsub : ∀ i ∈ F, A i ⊆ U)
    (hpw : (F : Set ι).PairwiseDisjoint A) (hcard : ∀ i ∈ F, (A i).card = 3) :
    (∑ B ∈ U.powerset, bWeight q U B *
      (if (F.filter (fun i => 2 ≤ (B ∩ A i).card)).card < 2 then (1 : ℝ) else 0)) ≤
      2 / (1 + (F.card : ℝ) * q ^ 2) := by
  let hitCount (B : Finset α) := (F.filter fun i => 2 ≤ (B ∩ A i).card).card
  let score (C : Finset α) : ℝ := if 2 ≤ C.card then 1 / 2 else 1
  have hq1 : q ≤ 1 := by linarith
  have hprod_eq (B : Finset α) : (1 / 2 : ℝ) ^ hitCount B =
      ∏ i ∈ F, score (B ∩ A i) := by
    unfold score hitCount
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  change (∑ B ∈ U.powerset, bWeight q U B *
    (if hitCount B < 2 then (1 : ℝ) else 0)) ≤ _
  have hle :
      (∑ B ∈ U.powerset, bWeight q U B * (if hitCount B < 2 then (1 : ℝ) else 0)) ≤
        2 * ∑ B ∈ U.powerset, bWeight q U B * ∏ i ∈ F, score (B ∩ A i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B _
    have hw := bWeight_nonneg hq0 hq1 U B
    have hind := indicator_le_two_mul_half_pow (hitCount B)
    rw [hprod_eq B] at hind
    nlinarith
  have hfact := sum_bWeight_prod_disjoint q U F A (fun _ => score) hsub hpw
  have hprod :
      (∏ i ∈ F, ∑ C ∈ (A i).powerset, bWeight q (A i) C * score C) ≤
        (1 - q ^ 2) ^ F.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro i _
      apply Finset.sum_nonneg
      intro C _
      have hw := bWeight_nonneg hq0 hq1 (A i) C
      unfold score
      split_ifs <;> positivity
    · intro i hi
      exact sum_bWeight_triple_bound hq0 hq_half (hcard i hi)
  have hqsq1 : q ^ 2 ≤ 1 := by nlinarith
  have hpos : (0 : ℝ) < 1 + (F.card : ℝ) * q ^ 2 := by positivity
  have hbern : (1 - q ^ 2) ^ F.card ≤ 1 / (1 + (F.card : ℝ) * q ^ 2) :=
    (le_div_iff₀ hpos).2 (bernoulli_inv_bound (sq_nonneg q) hqsq1 F.card)
  calc
    _ ≤ 2 * ∑ B ∈ U.powerset, bWeight q U B * ∏ i ∈ F, score (B ∩ A i) := hle
    _ = 2 * ∏ i ∈ F, (∑ C ∈ (A i).powerset, bWeight q (A i) C * score C) :=
      congrArg (2 * ·) hfact
    _ ≤ 2 * (1 - q ^ 2) ^ F.card := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ ≤ 2 * (1 / (1 + (F.card : ℝ) * q ^ 2)) :=
      mul_le_mul_of_nonneg_left hbern (by norm_num)
    _ = _ := by ring

end Erdos101R3H1Proof

/- A weighted union bound for lost members of a finite incidence family. -/

namespace LTSSeed

open Finset
open scoped Classical

/-- Charging each lost graph to a missed incident point cancels the point's degree
against its inverse-degree miss bound. -/
theorem weighted_loss_bound {α β : Type*}
    (P : Finset α) (F : Finset β) (r : β → α → Prop)
    (w : Finset α → ℝ) (bad : Finset α → α → Prop)
    {q : ℝ} (hq : 0 < q)
    (hw : ∀ W ∈ P.powerset, 0 ≤ w W)
    (hmiss : ∀ p ∈ P,
      (∑ W ∈ P.powerset, w W * (if bad W p then 1 else 0)) ≤
        2 / (1 + ((F.filter (fun f => r f p)).card : ℝ) * q ^ 2)) :
    (∑ W ∈ P.powerset, w W * ((F.filter (fun f => ∃ p ∈ P, r f p ∧ bad W p)).card : ℝ)) ≤
      (2 / q ^ 2) * (P.card : ℝ) := by
  let D (p : α) : ℝ := (F.filter (fun f => r f p)).card
  let miss (W : Finset α) (p : α) : ℝ := if bad W p then 1 else 0
  have pointwise (W : Finset α) :
      ((F.filter (fun f => ∃ p ∈ P, r f p ∧ bad W p)).card : ℝ) ≤
        ∑ p ∈ P, D p * miss W p := by
    let B := P.filter (bad W)
    let rel (f : β) (p : α) := r f p
    have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := F) (t := B) rel
    have hcount' : (∑ f ∈ F, ((B.filter fun p => r f p).card : ℝ)) = ∑ p ∈ B, D p := by
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, rel] at hcount
      unfold D
      exact_mod_cast hcount
    have hB : (∑ p ∈ B, D p) = ∑ p ∈ P, D p * miss W p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : bad W p <;> simp [h, miss]
    calc
      _ = ∑ f ∈ F, (if ∃ p ∈ P, r f p ∧ bad W p then 1 else 0) := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ f ∈ F, ((B.filter fun p => r f p).card : ℝ) := by
        apply Finset.sum_le_sum
        intro f hf
        split_ifs with h
        · obtain ⟨p, hp, hr, hb⟩ := h
          have hm : p ∈ B.filter (fun p => r f p) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hb⟩, hr⟩
          exact_mod_cast (Finset.card_pos.mpr ⟨p, hm⟩)
        · positivity
      _ = _ := hcount'.trans hB
  calc
    _ ≤ ∑ W ∈ P.powerset, w W * (∑ p ∈ P, D p * miss W p) :=
      Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left (pointwise W) (hw W hW)
    _ = ∑ p ∈ P, D p * ∑ W ∈ P.powerset, w W * miss W p := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext p
      apply Finset.sum_congr rfl
      intro W _
      ring
    _ ≤ ∑ _p ∈ P, 2 / q ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hd : 0 ≤ D p := Nat.cast_nonneg _
      have hbound : (∑ W ∈ P.powerset, w W * miss W p) ≤ 2 / (1 + D p * q ^ 2) :=
        hmiss p hp
      refine (mul_le_mul_of_nonneg_left hbound hd).trans ?_
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity : 0 < 1 + D p * q ^ 2) (sq_pos_of_pos hq)).mpr
      nlinarith
    _ = _ := by simp [mul_comm]

end LTSSeed

namespace LTSSeed
open Finset
open scoped Classical

theorem sampling_parameters (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ q : ℝ, 0 < q ∧ q ≤ 1/2 ∧
        16 * (n : ℝ) ≤ δ * (n : ℝ)^2 * q^2 ∧
        4*q*(n : ℝ) = C * Real.sqrt n ∧
        (C * Real.sqrt n)^3 ≤ (n : ℝ)^2 := by
  let c := max 8 (8/δ)
  have hc : 8 ≤ c := le_max_left _ _
  have hc' : 8 ≤ δ*c := by
    have h := (div_le_iff₀ hδ).mp (le_max_right 8 (8/δ))
    simpa [c, mul_comm] using h
  have hδc : 16 ≤ δ*c^2 := by
    have h := mul_le_mul hc' hc (by norm_num : (0:ℝ) ≤ 8) (by linarith : 0 ≤ δ*c)
    nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*c)^6)
  refine ⟨4*c, by linarith, N, ?_⟩
  intro n hn
  have hn' : (4*c)^6 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn'
  let u := Real.sqrt (n : ℝ)
  have hu : 0 < u := Real.sqrt_pos.mpr hnpos
  have hu2 : u^2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hpow : (4*c)^3 ≤ u := by
    apply le_of_sq_le_sq _ hu.le
    rw [← pow_mul, hu2]
    exact hn'.le
  have h4 : 1 ≤ 4*c := by linarith
  have hc3 : 4*c ≤ (4*c)^3 := by simpa using (pow_le_pow_right₀ h4 (show 1 ≤ 3 by decide))
  have hcp : 0 < c := by linarith
  refine ⟨c/u, div_pos hcp hu, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hu (by norm_num : (0:ℝ)<2)]
    linarith
  · rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < u^2), hu2]
    have h := mul_le_mul_of_nonneg_right hδc (sq_nonneg (n:ℝ))
    nlinarith only [h]
  · change 4*(c/u)*(n:ℝ) = 4*c*u
    rw [← hu2]
    field_simp
  · change (4*c*u)^3 ≤ (n:ℝ)^2
    rw [← hu2, mul_pow]
    calc (4*c)^3*u^3 ≤ u*u^3 := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (u^2)^2 := by ring

theorem choose_seed {α β : Type*} [DecidableEq α] (P : Finset α) (F : Finset β)
    (w : Finset α → ℝ) (lost : Finset α → Finset β) (q δ : ℝ) (hq : 0 < q)
    (hδ : 0 < δ) (hn : 0 < (P.card : ℝ)) (hf : δ * (P.card : ℝ)^2 ≤ F.card)
    (hnum : 16 * (P.card : ℝ) ≤ δ * (P.card : ℝ)^2 * q^2)
    (hw : ∀ W ∈ P.powerset, 0 ≤ w W) (hw1 : ∑ W ∈ P.powerset, w W = 1)
    (hsize : (∑ W ∈ P.powerset, w W * (W.card : ℝ)) = q * P.card)
    (hloss : (∑ W ∈ P.powerset, w W * ((lost W).card : ℝ)) ≤ (2/q^2)*P.card) :
    ∃ W ⊆ P, (W.card : ℝ) ≤ 4*q*P.card ∧ 2*(lost W).card ≤ F.card := by
  have hF : 0 < (F.card : ℝ) := (by positivity : 0 < δ*(P.card:ℝ)^2).trans_le hf
  have hcap : (2/q^2)*(P.card:ℝ) ≤ (F.card:ℝ)/8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<8)]
    have h := mul_le_mul_of_nonneg_right hf (sq_nonneg q)
    linarith
  let s := 4*q*(P.card:ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  let cost (W : Finset α) := (W.card:ℝ)/s + 2*((lost W).card:ℝ)/F.card
  have htotal : (∑ W ∈ P.powerset, w W * cost W) < ∑ W ∈ P.powerset, w W * 1 := by
    have hsplit : (∑ W ∈ P.powerset, w W * cost W) =
       (∑ W ∈ P.powerset, w W * (W.card:ℝ))/s +
       (2*(∑ W ∈ P.powerset, w W * ((lost W).card:ℝ)))/F.card := by
      simp only [cost, mul_add, sum_add_distrib]
      congr 1
      · rw [sum_div]; exact sum_congr rfl (fun _ _ => by ring)
      · rw [mul_sum, sum_div]; exact sum_congr rfl (fun _ _ => by ring)
    rw [hsplit, hsize]
    simp only [mul_one, hw1]
    have hfirst : q*(P.card:ℝ)/s = 1/4 := by
      rw [div_eq_iff hs.ne']; dsimp [s]; ring
    have hsecond : (2*(∑ W ∈ P.powerset, w W * ((lost W).card:ℝ)))/(F.card:ℝ) ≤ 1/4 := by
      rw [div_le_iff₀ hF]; linarith [hloss.trans hcap]
    linarith
  obtain ⟨W,hW,hwlt⟩ := Finset.exists_lt_of_sum_lt htotal
  have hpos : 0 < w W := lt_of_le_of_ne (hw W hW) (by intro h; rw [← h] at hwlt; linarith)
  have hcost : cost W < 1 := (mul_lt_mul_iff_right₀ hpos).mp hwlt
  have hc1 : (W.card:ℝ)/s ≤ cost W := le_add_of_nonneg_right (by positivity)
  have hc2 : 2*((lost W).card:ℝ)/F.card ≤ cost W := le_add_of_nonneg_left (by positivity)
  refine ⟨W, mem_powerset.mp hW, ?_, ?_⟩
  · simpa [s] using (div_le_iff₀ hs).mp (hc1.trans hcost.le)
  · have hr := (div_le_iff₀ hF).mp (hc2.trans hcost.le)
    rw [one_mul] at hr
    exact_mod_cast hr
end LTSSeed

/- A small sample recovers the points of at least half the blocks in a finite incidence family. -/

namespace LTSSeed

open Finset Erdos101R3H1Proof
open scoped Classical

private theorem affine_graph_inter_unique (f g x y : ℝ × ℝ) (hfg : f ≠ g)
    (hfx : x.2 = f.1 * x.1 + f.2) (hgx : x.2 = g.1 * x.1 + g.2)
    (hfy : y.2 = f.1 * y.1 + f.2) (hgy : y.2 = g.1 * y.1 + g.2) : x = y := by
  have hSlope : f.1 ≠ g.1 := by
    intro h
    apply hfg
    refine Prod.ext h ?_
    rw [h] at hfx
    linarith
  have hz : (f.1 - g.1) * (x.1 - y.1) = 0 := by nlinarith only [hfx, hgx, hfy, hgy]
  have he : x.1 = y.1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hSlope))
  exact Prod.ext he (by rw [he] at hfx; linarith)

set_option maxHeartbeats 800000 in
/-- In a dense family of blocks with at least four points with pairwise intersections of size at most one,
a sample of at most `C * √|P|` points supplies two witnesses at each point of at least half
the blocks. Each witness contains the point and at least two other sampled points. -/
theorem block_seed_with_size {α β : Type*} [DecidableEq α] (r : β → α → Prop) :
    let hits (U : Finset α) (f : β) := U.filter (r f)
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      ∀ (P : Finset α) (F : Finset β), N ≤ P.card →
        δ * (P.card : ℝ) ^ 2 ≤ F.card → (∀ f ∈ F, 4 ≤ (hits P f).card) →
        (∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ p ∈ P, ∀ q ∈ P,
          r f p → r g p → r f q → r g q → p = q) →
        ∃ (W : Finset α) (G : Finset β),
          W ⊆ P ∧ W.card ^ 3 ≤ P.card ^ 2 ∧
          (W.card : ℝ) ≤ C * Real.sqrt P.card ∧ G ⊆ F ∧ F.card ≤ 2 * G.card ∧
          ∀ f ∈ G, ∀ p ∈ hits P f, ∃ g ∈ F, ∃ h ∈ F,
            g ≠ h ∧ r g p ∧ r h p ∧
            2 ≤ (hits (W.erase p) g).card ∧ 2 ≤ (hits (W.erase p) h).card := by
  classical
  intro hits δ hδ
  obtain ⟨C, hC, N, params⟩ := sampling_parameters δ hδ
  refine ⟨C, hC, max N 1, ?_⟩
  intro P F hN hF hFour hinter
  let pencil (p : α) := F.filter (fun f => r f p)
  have existsTriple (p : α) (hp : p ∈ P) (f : β) (hf : f ∈ pencil p) :
      ∃ T ⊆ (hits P f).erase p, T.card = 3 := by
    obtain ⟨hfF, hfp⟩ := mem_filter.mp hf
    have hph : p ∈ hits P f := mem_filter.mpr ⟨hp, hfp⟩
    apply exists_subset_card_eq
    rw [card_erase_of_mem hph]
    have hcard := hFour f hfF
    omega
  let triple (p : α) (f : β) : Finset α :=
    if h : p ∈ P ∧ f ∈ pencil p then (existsTriple p h.1 f h.2).choose else ∅
  have triple_spec (p : α) (hp : p ∈ P) (f : β) (hf : f ∈ pencil p) :
      triple p f ⊆ (hits P f).erase p ∧ (triple p f).card = 3 := by
    simpa only [triple, dif_pos (show p ∈ P ∧ f ∈ pencil p from ⟨hp, hf⟩)] using
      (existsTriple p hp f hf).choose_spec
  let caught (W : Finset α) (p : α) :=
    (pencil p).filter (fun f => 2 ≤ (W ∩ triple p f).card)
  let bad (W : Finset α) (p : α) := (caught W p).card < 2
  let lost (W : Finset α) := F.filter (fun f => ∃ p ∈ P, r f p ∧ bad W p)
  obtain ⟨q, hq, hqhalf, hnum, hsize, hcube⟩ :=
    params P.card ((le_max_left _ _).trans hN)
  have hn : 0 < (P.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) ((le_max_right _ _).trans hN))
  let w := bWeight q P
  have hw : ∀ W ∈ P.powerset, 0 ≤ w W := fun W _ =>
    bWeight_nonneg hq.le (by linarith) P W
  have hmiss (p : α) (hp : p ∈ P) :
      (∑ W ∈ P.powerset, w W * (if bad W p then 1 else 0)) ≤
        2 / (1 + ((pencil p).card : ℝ) * q ^ 2) := by
    have sub : ∀ f ∈ pencil p, triple p f ⊆ P := fun f hf =>
      (triple_spec p hp f hf).1.trans ((erase_subset _ _).trans (filter_subset _ _))
    have disj : (pencil p : Set β).PairwiseDisjoint (triple p) := by
      intro f hf g hg hfg
      change Disjoint (triple p f) (triple p g)
      rw [Finset.disjoint_left]
      intro x hxF hxG
      obtain ⟨hxp, hxf⟩ := mem_erase.mp
        ((triple_spec p hp f (Finset.mem_coe.mp hf)).1 hxF)
      have hxf' : r f x := (mem_filter.mp hxf).2
      have hxg' : r g x := (mem_filter.mp (mem_erase.mp
        ((triple_spec p hp g (Finset.mem_coe.mp hg)).1 hxG)).2).2
      have hpf : r f p := (mem_filter.mp (Finset.mem_coe.mp hf)).2
      have hpg : r g p := (mem_filter.mp (Finset.mem_coe.mp hg)).2
      exact hxp (hinter f (mem_filter.mp (Finset.mem_coe.mp hf)).1
        g (mem_filter.mp (Finset.mem_coe.mp hg)).1 hfg
        x (mem_filter.mp hxf).1 p hp hxf' hxg' hpf hpg)
    have cards : ∀ f ∈ pencil p, (triple p f).card = 3 :=
      fun f hf => (triple_spec p hp f hf).2
    exact pointwise_miss q hq.le hqhalf P (pencil p) (triple p) sub disj cards
  have hmiss' (p : α) (hp : p ∈ P) :
      (∑ W ∈ P.powerset, w W * @ite ℝ (bad W p) (Classical.propDecidable _) 1 0) ≤
        2 / (1 + ((pencil p).card : ℝ) * q ^ 2) := by
    convert hmiss p hp using 1
    apply sum_congr rfl
    intro W _
    by_cases hb : bad W p <;> simp [hb]
  have hloss := weighted_loss_bound P F r w bad hq hw hmiss'
  have hloss' :
      (∑ W ∈ P.powerset, w W * ((lost W).card : ℝ)) ≤ (2 / q ^ 2) * P.card := by
    convert hloss using 1
    apply sum_congr rfl
    intro W _
    apply congrArg (fun k : ℕ => w W * (k : ℝ))
    apply congrArg Finset.card
    ext f
    simp only [lost, Finset.mem_filter]
  obtain ⟨W, hWP, hWsize, hWloss⟩ :=
    choose_seed P F w lost q δ hq hδ hn hF hnum hw (sum_bWeight q P) (sum_bWeight_card q P) hloss'
  have hWcube : W.card ^ 3 ≤ P.card ^ 2 := by
    have hWreal := (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) W.card) hWsize 3)
    rw [hsize] at hWreal
    exact_mod_cast hWreal.trans hcube
  let G := F \ lost W
  have hG : G ⊆ F := sdiff_subset
  have hLG : (lost W).card + G.card = F.card := by
    have hlsub : lost W ⊆ F := filter_subset _ _
    rw [show G = F \ lost W by rfl, card_sdiff_of_subset hlsub]
    have hc := card_le_card hlsub
    omega
  refine ⟨W, G, hWP, hWcube, hsize ▸ hWsize, hG, by omega, ?_⟩
  intro f hf p hp
  have hpn : p ∈ P := (mem_filter.mp hp).1
  have hpr : r f p := (mem_filter.mp hp).2
  have hnBad : ¬ bad W p := by
    intro hb
    exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hG hf, p, hpn, hpr, hb⟩)
  have htwo : 1 < (caught W p).card := by
    change ¬ (caught W p).card < 2 at hnBad
    omega
  obtain ⟨g, hg, h, hh, hgh⟩ := Finset.one_lt_card.mp htwo
  have hcaught (l : β) (hl : l ∈ caught W p) :
      l ∈ F ∧ r l p ∧ 2 ≤ (hits (W.erase p) l).card := by
    obtain ⟨hlP, hcap⟩ := mem_filter.mp hl
    obtain ⟨hlF, hlr⟩ := mem_filter.mp hlP
    refine ⟨hlF, hlr, hcap.trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨hxW, hxt⟩ := mem_inter.mp hx
    obtain ⟨hne, hxl⟩ := mem_erase.mp ((triple_spec p hpn l hlP).1 hxt)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hxW⟩, (mem_filter.mp hxl).2⟩
  obtain ⟨hgF, hgp, hgcap⟩ := hcaught g hg
  obtain ⟨hhF, hhp, hhcap⟩ := hcaught h hh
  exact ⟨g, hgF, h, hhF, hgh, hgp, hhp, hgcap, hhcap⟩

end LTSSeed

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1.H2 := by
  intro δ hδ
  obtain ⟨_, _, N, extract⟩ := LTSSeed.block_seed_with_size (fun (f p : ℝ × ℝ) => p.2 = f.1 * p.1 + f.2) δ hδ
  refine ⟨N, fun P F hN hF hFour => ?_⟩
  have hinter : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ p ∈ P, ∀ q ∈ P,
      p.2 = f.1 * p.1 + f.2 → p.2 = g.1 * p.1 + g.2 →
      q.2 = f.1 * q.1 + f.2 → q.2 = g.1 * q.1 + g.2 → p = q :=
    fun f _ g _ hfg p _ q _ => LTSSeed.affine_graph_inter_unique f g p q hfg
  obtain ⟨W, G, hWP, hCube, _, hGF, hRetained, hRecover⟩ := extract P F hN hF (fun f hf => (hFour f hf).ge) hinter
  exact ⟨W, G, hWP, hCube, hGF, hRetained, hRecover⟩
