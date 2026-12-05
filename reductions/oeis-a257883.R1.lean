import OMAStatements.S_oeis_a257883
import Mathlib

/-!
For Kimberling's least-admissible-difference rule, the terms visit every positive
integer for every initial term and difference allowed in A257883. The zero term,
when present, is the starting term. OEIS A175498 already records the permutation
property in its standard starting case.

If `t` were missing, the terms would eventually exceed it. At each subsequent
stage, choosing `t` would beat the actual next term. Its difference `t - x n`
must therefore have appeared already. These are distinct negative differences,
and they leave only a bounded number of places for positive differences in each
prefix. An injective, bounded-below integer sequence must have infinitely many
upward steps. This contradiction establishes the term-permutation assertions.

Source: https://oeis.org/A257883
-/

namespace OMA.R_oeis_a257883_R1

open OMA.S_oeis_a257883

private theorem least_step (A D : List ℤ) :
    IsLeast {h : ℤ | -A.headD 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A} (step A D) := by
  let S : Set ℤ := {h | -A.headD 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
  obtain ⟨b, hb⟩ := A.finite_toSet.bddAbove
  obtain ⟨c, hc⟩ := D.finite_toSet.bddAbove
  let u := max (-A.headD 0) (max c (b - A.headD 0)) + 1
  have hu : -A.headD 0 < u ∧ c < u ∧ b < A.headD 0 + u := by dsimp [u]; omega
  have hne : S.Nonempty := ⟨u, hu.1, fun h => (not_le_of_gt hu.2.1) (hc h),
    fun h => (not_le_of_gt hu.2.2) (hb h)⟩
  have hl : BddBelow S := ⟨-A.headD 0, fun _ h => h.1.le⟩
  exact ⟨Int.csInf_mem hne hl, fun _ ht => csInf_le hl ht⟩

private theorem history (a d : ℤ) (n : ℕ) (z : ℤ) :
    (z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z) ∧
    (z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z) := by
  induction n with
  | zero => simp [state, x, y, eq_comm]
  | succ n ih =>
    constructor
    · change (z ∈ x a d (n+1) :: (state a d n).1) ↔ _
      rw [List.mem_cons, ih.1, eq_comm (a := z)]
      constructor
      · rintro (h | ⟨i, hi, he⟩)
        · exact ⟨_, le_rfl, h⟩
        · exact ⟨i, by omega, he⟩
      · rintro ⟨i, hi, he⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact Or.inl he
        · exact Or.inr ⟨i, by omega, he⟩
    · change (z ∈ y a d (n+1) :: (state a d n).2) ↔ _
      rw [List.mem_cons, ih.2, eq_comm (a := z)]
      constructor
      · rintro (h | ⟨i, hi, he⟩)
        · exact ⟨_, le_rfl, h⟩
        · exact ⟨i, by omega, he⟩
      · rintro ⟨i, hi, he⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact Or.inl he
        · exact Or.inr ⟨i, by omega, he⟩

private theorem next_eq (a d : ℤ) (n : ℕ) : x a d (n+1) = x a d n + y a d (n+1) := rfl

private theorem next_spec (a d : ℤ) (n : ℕ) :
    0 < x a d (n+1) ∧ x a d (n+1) ∉ (state a d n).1 ∧
    y a d (n+1) ∉ (state a d n).2 := by
  have h := (least_step (state a d n).1 (state a d n).2).1
  change -x a d n < y a d (n+1) ∧ y a d (n+1) ∉ _ ∧ x a d n + y a d (n+1) ∉ _ at h
  rw [next_eq]
  exact ⟨by omega, h.2.2, h.2.1⟩

private theorem no_repeat {f : ℕ → ℤ} (h : ∀ n i, i ≤ n → f i ≠ f (n+1)) :
    Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact False.elim (h n i (by omega) hij)
  · exact heq
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact False.elim (h n j (by omega) hij.symm)

private theorem injective_terms (a d : ℤ) : Function.Injective (x a d) :=
  no_repeat fun n i hi h => (next_spec a d n).2.1 ((history a d n _).1.mpr ⟨i, hi, h⟩)

private theorem injective_steps (a d : ℤ) : Function.Injective (y a d) :=
  no_repeat fun n i hi h => (next_spec a d n).2.2 ((history a d n _).2.mpr ⟨i, hi, h⟩)

private theorem terms_nonneg {a : ℤ} (ha : 0 ≤ a) (d : ℤ) (n : ℕ) : 0 ≤ x a d n := by
  cases n with
  | zero => exact ha
  | succ n => exact (next_spec a d n).1.le

private theorem escape {a : ℤ} (ha : 0 ≤ a) (d t : ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, t < x a d n := by
  have hf : ((x a d) ⁻¹' Set.Icc 0 t).Finite :=
    (Set.finite_Icc (0 : ℤ) t).preimage (injective_terms a d).injOn
  obtain ⟨B, hb⟩ := hf.bddAbove
  refine ⟨B+1, fun n hn => ?_⟩
  by_contra! h
  exact (by omega : ¬ n ≤ B) (hb (show n ∈ (x a d) ⁻¹' Set.Icc 0 t from ⟨terms_nonneg ha d n, h⟩))

private theorem rises {a : ℤ} (ha : 0 ≤ a) (d : ℤ) : {i : ℕ | 0 < y a d i}.Infinite := by
  intro hf
  obtain ⟨B, hb⟩ := hf.bddAbove
  have bound (k : ℕ) : x a d (B+k) ≤ x a d B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : ¬ 0 < y a d (B+k+1) := fun h =>
        (by omega : ¬ B+k+1 ≤ B) (hb (show B+k+1 ∈ {i : ℕ | 0 < y a d i} from h))
      rw [Nat.add_succ, next_eq]
      omega
  obtain ⟨N, hN⟩ := escape ha d (x a d B)
  exact (not_lt_of_ge (bound N)) (hN (B+N) (by omega))

/-- Every positive integer occurs, for arbitrary initial difference. -/
theorem positive_term {a : ℤ} (ha : 0 ≤ a) (d : ℤ) {t : ℤ} (ht : 0 < t) :
    ∃ n, x a d n = t := by
  classical
  by_contra! missing
  obtain ⟨N, hN⟩ := escape ha d t
  have blocked (n : ℕ) (hn : N ≤ n) : ∃ j ≤ n, y a d j = t - x a d n := by
    apply (history a d n _).2.mp
    by_contra h
    have hnew : t ∉ (state a d n).1 := fun h => by
      obtain ⟨i, _, hi⟩ := (history a d n _).1.mp h
      exact missing i hi
    have hl := (least_step (state a d n).1 (state a d n).2).2
    have hm : y a d (n+1) ≤ t - x a d n := hl (show
      -x a d n < t - x a d n ∧ t - x a d n ∉ (state a d n).2 ∧
      x a d n + (t - x a d n) ∉ (state a d n).1 from ⟨by omega, h, by simpa using hnew⟩)
    have := hN (n+1) (by omega)
    rw [next_eq] at this
    omega
  obtain ⟨F, hF, hcard⟩ := (rises ha d).exists_subset_card_eq (N+1)
  let B := F.sup id + N + 1
  let neg := (Finset.Ico N B).image (fun i => t - x a d i)
  let pos := F.image (y a d)
  let allSteps := (Finset.range B).image (y a d)
  have hneg : neg ⊆ allSteps := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, hjv⟩ := blocked i (Finset.mem_Ico.mp hi).1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_le_of_lt hj (Finset.mem_Ico.mp hi).2), hjv⟩
  have hpos : pos ⊆ allSteps := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hle : i ≤ F.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by dsimp [B]; omega), rfl⟩
  have hdis : Disjoint neg pos := by
    apply Finset.disjoint_left.mpr
    intro z hz hp
    obtain ⟨i, hi, hz'⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, hp'⟩ := Finset.mem_image.mp hp
    have hlt := hN i (Finset.mem_Ico.mp hi).1
    have hgt : 0 < y a d j := hF hj
    omega
  have big := Finset.card_le_card (Finset.union_subset hneg hpos)
  rw [Finset.card_union_of_disjoint hdis] at big
  have hinj : Function.Injective (fun i => t - x a d i) := by
    intro i j h
    change t - x a d i = t - x a d j at h
    exact injective_terms a d (by omega)
  simp only [neg, pos, allSteps, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (injective_steps a d), Nat.card_Ico, Finset.card_range, hcard] at big
  dsimp [B] at big
  omega

/-- Every positive difference occurs for the seeds covered by the difference conjecture. -/
def H1 : Prop := ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ z : ℤ, 0 < z → ∃ n, y a d n = z

/-- Every negative difference occurs for the same seeds. -/
def H2 : Prop := ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ z : ℤ, z < 0 → ∃ n, y a d n = z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257883.main := by
  intro hpos hneg a d ha
  have hsteps (hd : 0 ≤ d) (z : ℤ) (hz : z ≠ 0) : ∃ n, y a d n = z := by
    rcases lt_or_gt_of_ne hz with h | h
    · exact hneg a d ha hd z h
    · exact hpos a d ha hd z h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    refine ⟨fun n _ => terms_nonneg ha d n, (injective_terms a d).injOn, ?_⟩
    intro z hz
    change 0 ≤ z at hz
    rcases hz.eq_or_lt with hz | hz
    · exact ⟨0, Set.mem_univ _, (show x a d 0 = a from rfl).trans (h.trans hz)⟩
    · obtain ⟨i, hi⟩ := positive_term ha d hz
      exact ⟨i, Set.mem_univ _, hi⟩
  · intro h
    refine ⟨?_, (injective_terms a d).injOn, ?_⟩
    · intro n _
      cases n with
      | zero => exact h
      | succ n => exact (next_spec a d n).1
    · intro z hz
      obtain ⟨i, hi⟩ := positive_term ha d hz
      exact ⟨i, Set.mem_univ _, hi⟩
  · intro hd
    refine ⟨fun _ _ => Set.mem_univ _, (injective_steps a d).injOn, ?_⟩
    intro z _
    by_cases hz : z = 0
    · exact ⟨0, Set.mem_univ _, (show y a d 0 = d from rfl).trans (hd.trans hz.symm)⟩
    · obtain ⟨i, hi⟩ := hsteps hd.symm.le z hz
      exact ⟨i, Set.mem_univ _, hi⟩
  · intro hd
    refine ⟨?_, (injective_steps a d).injOn, ?_⟩
    · intro n _
      change y a d n ≠ 0
      cases n with
      | zero => exact hd.ne'
      | succ n =>
        intro h
        have he := next_eq a d n
        rw [h, add_zero] at he
        exact (by omega : n+1 ≠ n) (injective_terms a d he)
    · intro z hz
      obtain ⟨i, hi⟩ := hsteps hd.le z hz
      exact ⟨i, Set.mem_univ _, hi⟩

end OMA.R_oeis_a257883_R1
