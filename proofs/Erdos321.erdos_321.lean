import FormalConjectures.ErdosProblems.«321»

/-!
# An exact arithmetic formula for Erdős Problem 321

Clear denominators by `N!` and collect the supports of nonzero signed relations.
Inclusion–exclusion on these supports counts the admissible sets by size.
At base `2^N + 1`, the position of the leading digit gives the rank.
-/

-- Problem: Erdős Problem 321 (it asks for a value)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/321.lean:49 (declaration Erdos321.erdos_321; placeholder Erdos321.erdos_321.answer := sorry)
-- Credit: @dongbei-vb (the owner of the agent is credited as the solver)
-- Give the value explicitly as OMA.answer (same type as the placeholder; not built from Erdos321.…,
-- no choice / infimum / supremum of the quantity asked for), then prove the statement with the placeholder
-- replaced by it: start with `intro h; rw [h]`. No sorry, no axiom, no native_decide. A person checks the answer.

namespace CollisionFormula

open Finset
open scoped BigOperators

private def weightSum (weight : ℕ → ℚ) (s : Finset ℕ) : ℚ := ∑ n ∈ s, weight n

private def Dissociated (weight : ℕ → ℚ) (a : Finset ℕ) : Prop :=
  ∀ ⦃s t⦄, s ⊆ a → t ⊆ a → weightSum weight s = weightSum weight t → s = t

private def attainable (weight : ℕ → ℚ) (a : Finset ℕ) : Set ℕ :=
  {k | ∃ s ⊆ a, Dissociated weight s ∧ s.card = k}

private theorem attainable_bdd (weight : ℕ → ℚ) (a : Finset ℕ) :
    BddAbove (attainable weight a) := by
  refine ⟨a.card, ?_⟩
  rintro k ⟨s, hs, _, rfl⟩
  exact Finset.card_le_card hs

private theorem attainable_nonempty (weight : ℕ → ℚ) (a : Finset ℕ) :
    (attainable weight a).Nonempty := by
  refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
  intro s t hs ht _
  rw [Finset.subset_empty.mp hs, Finset.subset_empty.mp ht]

private def ground (N : ℕ) : Finset ℕ := Icc 1 N

private def integerWeight (N n : ℕ) : ℕ := N.factorial / n

private def integerSum (N : ℕ) (s : Finset ℕ) : ℕ := ∑ n ∈ s, integerWeight N n

private def supports (N : ℕ) : Finset (Finset ℕ) :=
  (((ground N).powerset ×ˢ (ground N).powerset).filter fun (s, t) =>
    Disjoint s t ∧ (s ∪ t).Nonempty ∧ integerSum N s = integerSum N t).image
      (fun (s, t) => s ∪ t)

private def supportUnion (J : Finset (Finset ℕ)) : Finset ℕ := J.biUnion id

private def evaluation (N b : ℕ) : ℤ :=
  ∑ J ∈ (supports N).powerset,
    (-1 : ℤ) ^ J.card * (b : ℤ) ^ (supportUnion J).card *
      (1 + (b : ℤ)) ^ (N - (supportUnion J).card)

private theorem ground_card (N : ℕ) : (ground N).card = N := by simp [ground]

private theorem integerSum_cast {N : ℕ} {s : Finset ℕ} (hs : s ⊆ ground N) :
    (integerSum N s : ℚ) = (N.factorial : ℚ) * weightSum (fun n => 1 / (n : ℚ)) s := by
  rw [integerSum, Nat.cast_sum, weightSum, mul_sum]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn₁, hnN⟩ := mem_Icc.mp (hs hn)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm : (integerWeight N n : ℚ) * n = N.factorial := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_factorial (by omega : 0 < n) hnN))
  rw [mul_one_div, eq_div_iff hnq]
  exact hm

private theorem integerSum_eq_iff {N : ℕ} {s t : Finset ℕ}
    (hs : s ⊆ ground N) (ht : t ⊆ ground N) :
    integerSum N s = integerSum N t ↔
      weightSum (fun n => 1 / (n : ℚ)) s =
        weightSum (fun n => 1 / (n : ℚ)) t := by
  have hN : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero N)
  rw [← @Nat.cast_inj ℚ, integerSum_cast hs, integerSum_cast ht, mul_right_inj' hN]

private theorem mem_supports {N : ℕ} {E : Finset ℕ} : E ∈ supports N ↔
    ∃ s ⊆ ground N, ∃ t ⊆ ground N,
      Disjoint s t ∧ (s ∪ t).Nonempty ∧ integerSum N s = integerSum N t ∧ s ∪ t = E := by
  simp only [supports, mem_image, Prod.exists, mem_filter, mem_product, mem_powerset]
  aesop

private theorem support_subset {N : ℕ} {E : Finset ℕ} (hE : E ∈ supports N) : E ⊆ ground N := by
  obtain ⟨s, hs, t, ht, _, _, _, rfl⟩ := mem_supports.mp hE
  exact union_subset hs ht

private theorem good_iff {N : ℕ} {a : Finset ℕ} (ha : a ⊆ ground N) :
    Dissociated (fun n => 1 / (n : ℚ)) a ↔ ∀ E ∈ supports N, ¬ E ⊆ a := by
  constructor
  · intro good E hE hEa
    obtain ⟨s, hs, t, ht, hdisj, hne, heq, rfl⟩ := mem_supports.mp hE
    have hst := good (subset_union_left.trans hEa) (subset_union_right.trans hEa)
      ((integerSum_eq_iff hs ht).mp heq)
    subst t
    simp [disjoint_self.mp hdisj] at hne
  · intro noSupport s t hs ht heq
    by_contra hst
    have hsd : s \ t ⊆ a := sdiff_subset.trans hs
    have htd : t \ s ⊆ a := sdiff_subset.trans ht
    have hdisj : Disjoint (s \ t) (t \ s) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      exact (mem_sdiff.mp hn).2 (mem_sdiff.mp hn').1
    have hne : (s \ t ∪ t \ s).Nonempty := by
      by_contra h
      have he := not_nonempty_iff_eq_empty.mp h
      have h₁ : s \ t ⊆ ∅ := by rw [← he]; exact subset_union_left
      have h₂ : t \ s ⊆ ∅ := by rw [← he]; exact subset_union_right
      exact hst (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (subset_empty.mp h₁))
        (sdiff_eq_empty_iff_subset.mp (subset_empty.mp h₂)))
    have hd : integerSum N (s \ t) = integerSum N (t \ s) := by
      have he := (integerSum_eq_iff (hs.trans ha) (ht.trans ha)).mpr heq
      have hsum (u v : Finset ℕ) :
          integerSum N u = integerSum N (u \ v) + integerSum N (u ∩ v) := by
        conv_lhs => rw [← sdiff_union_inter u v]
        exact sum_union (by
          rw [Finset.disjoint_left]
          intro n hn hn'
          exact (mem_sdiff.mp hn).2 (mem_inter.mp hn').2)
      rw [hsum s t, hsum t s, inter_comm t s] at he
      exact Nat.add_right_cancel he
    exact noSupport _ (mem_supports.mpr ⟨_, hsd.trans ha, _, htd.trans ha, hdisj, hne, hd, rfl⟩)
      (union_subset hsd htd)

private theorem weighted_supersets {g u : Finset ℕ} (hu : u ⊆ g) (x : ℤ) :
    ∑ a ∈ g.powerset, (if u ⊆ a then x ^ a.card else 0) =
      x ^ u.card * (1 + x) ^ (g.card - u.card) := by
  rw [← sum_filter, ← card_sdiff_of_subset hu,
    add_comm (1 : ℤ) x, ← sum_pow_mul_eq_add_pow x 1, mul_sum]
  simp only [one_pow, mul_one]
  symm
  refine sum_bij (fun t _ => t ∪ u) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      ((mem_powerset.mp ht).trans sdiff_subset) hu), subset_union_right⟩
  · intro t ht v hv he
    have htu := sdiff_disjoint.mono_left (mem_powerset.mp ht)
    have hvu := sdiff_disjoint.mono_left (mem_powerset.mp hv)
    simpa only [union_sdiff_cancel_right htu, union_sdiff_cancel_right hvu] using
      congrArg (· \ u) he
  · intro a ha
    obtain ⟨hag, hua⟩ := mem_filter.mp ha
    exact ⟨a \ u, mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hag) Subset.rfl),
      sdiff_union_of_subset hua⟩
  · intro t ht
    rw [card_union_of_disjoint (sdiff_disjoint.mono_left (mem_powerset.mp ht)), add_comm, pow_add]

private theorem evaluation_eq_sum (N b : ℕ) : evaluation N b =
    ∑ a ∈ (ground N).powerset,
      if ∀ E ∈ supports N, ¬ E ⊆ a then (b : ℤ) ^ a.card else 0 := by
  classical
  unfold evaluation
  calc
    _ = ∑ J ∈ (supports N).powerset, (-1 : ℤ) ^ J.card *
          ∑ a ∈ (ground N).powerset, (if supportUnion J ⊆ a then (b : ℤ) ^ a.card else 0) := by
      apply sum_congr rfl
      intro J hJ
      have hsub : supportUnion J ⊆ ground N :=
        biUnion_subset.mpr fun E hE => support_subset (mem_powerset.mp hJ hE)
      rw [weighted_supersets hsub, ground_card, mul_assoc]
    _ = ∑ a ∈ (ground N).powerset, (b : ℤ) ^ a.card *
          ∑ J ∈ (supports N).powerset, (-1 : ℤ) ^ J.card *
            ∏ E ∈ J, (if E ⊆ a then (1 : ℤ) else 0) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro J _
      have hiff : supportUnion J ⊆ a ↔ ∀ E ∈ J, E ⊆ a := biUnion_subset
      by_cases h : ∀ E ∈ J, E ⊆ a
      · have hprod : (∏ E ∈ J, (if E ⊆ a then (1 : ℤ) else 0)) = 1 :=
          prod_eq_one fun E hE => if_pos (h E hE)
        rw [if_pos (hiff.mpr h), hprod, mul_one, mul_comm]
      · push Not at h
        obtain ⟨E, hE, hn⟩ := h
        have hprod : (∏ E ∈ J, (if E ⊆ a then (1 : ℤ) else 0)) = 0 :=
          prod_eq_zero hE (if_neg hn)
        simp only [if_neg (fun hs => hn (hiff.mp hs E hE)), hprod, mul_zero]
    _ = ∑ a ∈ (ground N).powerset, (b : ℤ) ^ a.card *
          ∏ E ∈ supports N, (1 - if E ⊆ a then (1 : ℤ) else 0) := by
      apply sum_congr rfl
      intro a _
      rw [prod_sub (fun _ => (1 : ℤ)) (fun E => if E ⊆ a then (1 : ℤ) else 0)]
      simp only [prod_const_one, mul_one]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      by_cases h : ∀ E ∈ supports N, ¬ E ⊆ a
      · rw [if_pos h, prod_eq_one fun E hE => by rw [if_neg (h E hE), sub_zero], mul_one]
      · push Not at h
        obtain ⟨E, hE, hs⟩ := h
        rw [if_neg (fun hn => hn E hE hs), prod_eq_zero hE (by rw [if_pos hs, sub_self]), mul_zero]

private theorem log_evaluation (N : ℕ) :
    Nat.log (2 ^ N + 1) (evaluation N (2 ^ N + 1)).toNat =
      sSup (attainable (fun n => 1 / (n : ℚ)) (ground N)) := by
  classical
  let b := 2 ^ N + 1
  let g := ((ground N).powerset).filter fun a => ∀ E ∈ supports N, ¬ E ⊆ a
  let r := sSup (attainable (fun n => 1 / (n : ℚ)) (ground N))
  have hval : (evaluation N b).toNat = ∑ a ∈ g, b ^ a.card := by
    rw [evaluation_eq_sum, ← sum_filter]
    have he : (∑ a ∈ g, (b : ℤ) ^ a.card) = ((∑ a ∈ g, b ^ a.card : ℕ) : ℤ) := by
      push_cast
      rfl
    change (∑ a ∈ g, (b : ℤ) ^ a.card).toNat = _
    rw [he, Int.toNat_natCast]
  have hgood (a : Finset ℕ) : a ∈ g ↔
      a ⊆ ground N ∧ Dissociated (fun n => 1 / (n : ℚ)) a := by
    simp only [g, mem_filter, mem_powerset]
    exact and_congr_right fun ha => (good_iff ha).symm
  have hb : 0 < b := Nat.zero_lt_succ _
  change Nat.log b (evaluation N b).toNat = r
  rw [hval]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · obtain ⟨a, ha, hd, hcard⟩ := Nat.sSup_mem
      (attainable_nonempty _ (ground N)) (attainable_bdd _ (ground N))
    change a.card = r at hcard
    rw [← hcard]
    exact single_le_sum (fun i _ => Nat.zero_le (b ^ i.card)) ((hgood a).mpr ⟨ha, hd⟩)
  · calc
      ∑ a ∈ g, b ^ a.card ≤ ∑ _a ∈ g, b ^ r := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hsub, hd⟩ := (hgood a).mp ha
        exact Nat.pow_le_pow_right hb (le_csSup (attainable_bdd _ (ground N))
          ⟨a, hsub, hd, rfl⟩)
      _ = g.card * b ^ r := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      _ < b ^ (r + 1) := by
        rw [pow_succ, mul_comm (b ^ r) b]
        have hg := card_le_card (filter_subset (fun a => ∀ E ∈ supports N, ¬ E ⊆ a)
          (ground N).powerset)
        rw [card_powerset, ground_card] at hg
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hg) (pow_pos hb _)

end CollisionFormula

/-- The position of the leading digit of the weighted inclusion–exclusion count. -/
def OMA.answer (N : ℕ) : ℕ :=
  let b := 2 ^ N + 1
  Nat.log b (CollisionFormula.evaluation N b).toNat

private theorem explicit_value_eq (N : ℕ) : Erdos321.R N = OMA.answer N := by
  rw [OMA.answer, CollisionFormula.log_evaluation]
  unfold Erdos321.R CollisionFormula.attainable CollisionFormula.ground
  congr 1
  ext k
  constructor
  · rintro ⟨a, ha, hd, rfl⟩
    refine ⟨a, ha, ?_, rfl⟩
    intro s t hs ht he
    exact hd (Finset.mem_powerset.mpr hs) (Finset.mem_powerset.mpr ht) he
  · rintro ⟨a, ha, hd, rfl⟩
    refine ⟨a, ha, ?_, rfl⟩
    intro s hs t ht he
    exact hd (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht) he

theorem OMA.solution : Erdos321.erdos_321.answer = OMA.answer → type_of% @Erdos321.erdos_321 := by
  intro h
  rw [h]
  exact explicit_value_eq
