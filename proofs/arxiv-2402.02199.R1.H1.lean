import OMAReductions.R_arxiv_2402_02199_R1

-- Step arxiv-2402.02199.R1.H1: hypothesis H1 of reduction arxiv-2402.02199.R1
-- Credit: @apullin
-- Construction adapted from Grytczuk, Kisielewicz and Przesławski,
-- Neighborly boxes and bipartite coverings; constructions and conjectures,
-- arXiv:2402.02199, Theorem 4 and Section 2.

namespace NeighborlyAttainment

open OMA.S_arxiv_2402_02199

private theorem start_two : proposedMaximum 2 = 4 := by
  simp [proposedMaximum]

private theorem entry_zero : entry 0 = 2 := by
  have h : 2 ∈ {m : ℕ | 2 ≤ m ∧ 0 + 1 ≤ termsThrough m} := by decide
  exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem ⟨2, h⟩).1

private theorem entry_one : entry 1 = 3 := by
  have h : 3 ∈ {m : ℕ | 2 ≤ m ∧ 1 + 1 ≤ termsThrough m} := by decide
  apply le_antisymm (Nat.sInf_le h)
  obtain ⟨hlo, hcount⟩ := Nat.sInf_mem ⟨3, h⟩
  change 2 ≤ entry 1 at hlo
  change 2 ≤ termsThrough (entry 1) at hcount
  change 3 ≤ entry 1
  by_contra! hlt
  have he : entry 1 = 2 := by omega
  rw [he] at hcount
  have ht : termsThrough 2 = 1 := by decide
  omega

private theorem maximum_succ {d : ℕ} (hd : 2 ≤ d) :
    proposedMaximum (d + 1) = proposedMaximum d + entry (d - 2) := by
  unfold proposedMaximum
  rw [show d + 1 - 2 = d - 2 + 1 by omega, Finset.sum_range_succ, Nat.add_assoc]

private theorem start_three : proposedMaximum 3 = 6 := by
  calc
    proposedMaximum 3 = proposedMaximum 2 + entry 0 := maximum_succ (by decide)
    _ = 6 := by rw [start_two, entry_zero]

private theorem start_four : proposedMaximum 4 = 9 := by
  calc
    proposedMaximum 4 = proposedMaximum 3 + entry 1 := maximum_succ (by decide)
    _ = 9 := by rw [start_three, entry_one]

-- The dimension bands have successive endpoints 3 * 2 ^ k.
private def lower (k : ℕ) : ℕ := 3 * 2 ^ k

private theorem lower_mono {k l : ℕ} (h : k ≤ l) : lower k ≤ lower l :=
  Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) h)

private theorem lower_three (k : ℕ) : 3 ≤ lower k :=
  lower_mono (Nat.zero_le k)

private theorem lower_succ (k : ℕ) : lower (k + 1) = lower k + lower k := by
  simp only [lower, pow_succ]
  ring

private def repeats (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun r => lower r ≤ m

private theorem terms_mono : Monotone termsThrough := by
  intro n m h
  have hsub : repeats n ⊆ repeats m := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr1).trans_le (by omega)), hr2.trans h⟩
  exact Nat.add_le_add (Nat.sub_le_sub_right h 1) (Finset.card_le_card hsub)

private theorem repeats_from {k g : ℕ} (hg : lower k ≤ g) :
    k + 1 ≤ (repeats g).card := by
  have hsub : Finset.range (k + 1) ⊆ repeats g := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrg := (lower_mono hrk).trans hg
    have hp := Nat.lt_two_pow_self (n := r)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hrg⟩
    unfold lower at hrg
    omega
  simpa using Finset.card_le_card hsub

private theorem repeats_before {k m : ℕ} (hm : m < lower (k + 1)) :
    (repeats m).card ≤ k + 1 := by
  have hsub : repeats m ⊆ Finset.range (k + 1) := by
    intro r hr
    have hrm : lower r ≤ m := (Finset.mem_filter.mp hr).2
    apply Finset.mem_range.mpr
    by_contra! hn
    exact (not_le_of_gt hm) ((lower_mono hn).trans hrm)
  simpa using Finset.card_le_card hsub

-- At the endpoint the same increment is used in two successive bands.
private theorem entry_band {k g : ℕ} (hg : lower k ≤ g) (hG : g ≤ lower (k + 1)) :
    entry (g + k + 1 - 2) = g := by
  have h3 := (lower_three k).trans hg
  have hp := repeats_from hg
  have hm : (repeats (g - 1)).card ≤ k + 1 := repeats_before (by omega)
  have hw : g ∈ {m : ℕ | 2 ≤ m ∧ (g + k + 1 - 2) + 1 ≤ termsThrough m} := by
    change 2 ≤ g ∧ (g + k + 1 - 2) + 1 ≤ g - 1 + (repeats g).card
    omega
  apply le_antisymm (Nat.sInf_le hw)
  have hs := (Nat.sInf_mem ⟨g, hw⟩).2
  change (g + k + 1 - 2) + 1 ≤ termsThrough (entry (g + k + 1 - 2)) at hs
  change g ≤ entry (g + k + 1 - 2)
  by_contra! hn
  have ht := terms_mono (show entry (g + k + 1 - 2) ≤ g - 1 by omega)
  change _ ≤ g - 1 - 1 + (repeats (g - 1)).card at ht
  omega

private theorem choose_two_succ (g : ℕ) : (g + 1).choose 2 = g.choose 2 + g := by
  simpa only [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ g 1

private theorem choose_two_add (p q : ℕ) :
    (p + q).choose 2 = p.choose 2 + q.choose 2 + p * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      (p + q.succ).choose 2 = (p + q).choose 2 + (p + q) := choose_two_succ _
      _ = p.choose 2 + q.succ.choose 2 + p * q.succ := by
        rw [ih, choose_two_succ q, Nat.mul_succ]
        omega

private theorem extend_band (k : ℕ)
    (hstart : proposedMaximum (lower k + k + 1) = (lower k).choose 2 + 2 * lower k) :
    ∀ g, lower k ≤ g → g ≤ lower (k + 1) →
      proposedMaximum (g + k + 1) = g.choose 2 + 2 * lower k := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => exact fun _ => hstart
  | succ g hg ih =>
    intro hG
    have hG' : g ≤ lower (k + 1) := by omega
    have h3 := (lower_three k).trans hg
    have he := maximum_succ (d := g + k + 1) (by omega)
    rw [entry_band hg hG', ih hG'] at he
    rw [show (g + 1) + k + 1 = (g + k + 1) + 1 by omega, he, choose_two_succ]
    omega

private theorem maximum_band (k : ℕ) :
    ∀ g, lower k ≤ g → g ≤ lower (k + 1) →
      proposedMaximum (g + k + 1) = g.choose 2 + 2 * lower k := by
  induction k with
  | zero =>
    apply extend_band
    change proposedMaximum 4 = (3 : ℕ).choose 2 + 2 * 3
    rw [start_four]
    decide
  | succ k ih =>
    apply extend_band
    have hk := lower_mono (Nat.le_succ k)
    have h3 := lower_three (k + 1)
    have he := maximum_succ (d := lower (k + 1) + k + 1) (by omega)
    rw [entry_band hk le_rfl, ih _ hk le_rfl] at he
    change proposedMaximum (lower (k + 1) + (k + 1) + 1) =
      (lower (k + 1)).choose 2 + 2 * lower (k + 1)
    have he' : proposedMaximum ((lower (k + 1) + k + 1) + 1) =
        (lower (k + 1)).choose 2 + 2 * lower k + lower (k + 1) := he
    rw [show lower (k + 1) + (k + 1) + 1 = (lower (k + 1) + k + 1) + 1 by omega,
      he', lower_succ k]
    omega

private theorem bands {d : ℕ} (hd : 4 ≤ d) :
    ∃ k g, lower k ≤ g ∧ g ≤ lower (k + 1) ∧ d = g + k + 1 := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨0, 3, by decide, by decide, rfl⟩
  | succ d _ ih =>
    obtain ⟨k, g, hg, hG, rfl⟩ := ih
    by_cases h : g = lower (k + 1)
    · refine ⟨k + 1, g, by omega, ?_, by omega⟩
      rw [h]
      exact lower_mono (Nat.le_succ (k + 1))
    · exact ⟨k, g + 1, by omega, by omega, by omega⟩

-- Conflict counts for disjoint coordinate blocks.
private def clash (x y : Option Bool) : ℕ :=
  if (x = some false ∧ y = some true) ∨ (x = some true ∧ y = some false) then 1 else 0

private theorem distance_sum {d : ℕ} (u v : Word d) :
    distance u v = ∑ i : Fin d, clash (u i) (v i) := by
  unfold distance clash
  rw [Finset.card_filter]

private theorem distance_swap {d : ℕ} (u v : Word d) : distance u v = distance v u := by
  simp only [distance_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : ∀ x y : Option Bool, clash x y = clash y x := by decide
  exact h _ _

private theorem distance_same {d : ℕ} (u : Word d) : distance u u = 0 := by
  have h : ∀ x : Option Bool, clash x x = 0 := by decide
  simp [distance_sum, h]

private def stars (d : ℕ) : Word d := fun _ => none

@[simp] private theorem distance_stars_left {d : ℕ} (u : Word d) :
    distance (stars d) u = 0 := by
  simp [distance_sum, stars, clash]

@[simp] private theorem distance_stars_right {d : ℕ} (u : Word d) :
    distance u (stars d) = 0 := by
  rw [distance_swap, distance_stars_left]

private def join {a b : ℕ} (u : Word a) (v : Word b) : Word (a + b) := Fin.addCases u v

@[simp] private theorem distance_join {a b : ℕ} (u u' : Word a) (v v' : Word b) :
    distance (join u v) (join u' v') = distance u u' + distance v v' := by
  rw [distance_sum, Fin.sum_univ_add, distance_sum u u', distance_sum v v']
  simp [join]

private def pref {d : ℕ} (x : Option Bool) (u : Word d) : Word (d + 1) := Fin.cons x u

@[simp] private theorem distance_pref {d : ℕ} (x y : Option Bool) (u v : Word d) :
    distance (pref x u) (pref y v) = clash x y + distance u v := by
  rw [distance_sum, Fin.sum_univ_succ, distance_sum u v]
  simp [pref]

-- A binary comb is a list of words with exactly one conflict between any two leaves.
private def comb : (d : ℕ) → Fin (d + 1) → Word d
  | 0, _ => Fin.elim0
  | d + 1, i => Fin.cases (pref (some true) (stars d))
      (fun j => pref (some false) (comb d j)) i

@[simp] private theorem comb_zero (d : ℕ) :
    comb (d + 1) 0 = pref (some true) (stars d) := rfl

@[simp] private theorem comb_succ (d : ℕ) (i : Fin (d + 1)) :
    comb (d + 1) i.succ = pref (some false) (comb d i) := rfl

private theorem distance_comb (d : ℕ) (i j : Fin (d + 1)) :
    distance (comb d i) (comb d j) = if i = j then 0 else 1 := by
  induction d with
  | zero =>
    have h : i = j := Fin.ext (by
      have hi := i.isLt
      have hj := j.isLt
      omega)
    simp [h, distance_same]
  | succ d ih =>
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [ih, clash]
    exact (Fin.succ_ne_zero _).symm

private theorem distance_comb_le (d : ℕ) (i j : Fin (d + 1)) :
    distance (comb d i) (comb d j) ≤ 1 := by
  rw [distance_comb]
  split <;> omega

private def good (t : ℕ) : Prop := 1 ≤ t ∧ t ≤ 2

private theorem good_add_one {t : ℕ} (h : t ≤ 1) : good (t + 1) := by
  unfold good
  omega

private theorem good_one_add {t : ℕ} (h : t ≤ 1) : good (1 + t) := by
  simpa [Nat.add_comm] using good_add_one h

-- The left function picks leaves of the common comb. The marks are a
-- one-conflict right code compatible with all the right words.
private structure Family (a b : ℕ) (I J : Type) where
  left : I → Fin (a + 1)
  right : I → Word b
  mark : J → Word b
  pair : ∀ i j, i ≠ j →
    good (distance (comb a (left i)) (comb a (left j)) + distance (right i) (right j))
  marked : ∀ i j, i ≠ j → distance (mark i) (mark j) = 1
  compat : ∀ i j, distance (right i) (mark j) ≤ 1

private def Family.reindex {a b : ℕ} {I J K L : Type}
    (P : Family a b I J) (e : K ≃ I) (f : L ≃ J) : Family a b K L where
  left := P.left ∘ e
  right := P.right ∘ e
  mark := P.mark ∘ f
  pair i j h := P.pair (e i) (e j) (e.injective.ne h)
  marked i j h := P.marked (f i) (f j) (f.injective.ne h)
  compat i j := P.compat (e i) (f j)

private theorem Family.encloses {a b : ℕ} {I J : Type} [Fintype I]
    (P : Family a b I J) : Fintype.card I ∈ codeSizes (a + b) := by
  classical
  let w (i : I) := join (comb a (P.left i)) (P.right i)
  have hp (i j : I) (h : i ≠ j) : good (distance (w i) (w j)) := by
    simpa [w] using P.pair i j h
  have hinj : Function.Injective w := by
    intro i j he
    by_contra hn
    have hh := hp i j hn
    rw [he, distance_same] at hh
    simp [good] at hh
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hp i j (fun he => huv (congrArg w he))

private theorem good_two_scores {I J : Type} [DecidableEq I] [DecidableEq J]
    {i i' : I} {j j' : J} (h : (i, j) ≠ (i', j')) :
    good ((if i = i' then 0 else 1) + (if j = j' then 0 else 1)) := by
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp_all [good]

private def prodFamily (a b : ℕ) : Family a b (Fin (a + 1) × Fin (b + 1)) (Fin (b + 1)) where
  left := Prod.fst
  right := fun i => comb b i.2
  mark := comb b
  pair := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simpa only [distance_comb] using good_two_scores h
  marked i j h := by simp [distance_comb, h]
  compat i j := distance_comb_le _ _ _

private theorem Family.mark_score {a b : ℕ} {I J : Type} [DecidableEq J]
    (P : Family a b I J) (i j : J) :
    distance (P.mark i) (P.mark j) = if i = j then 0 else 1 := by
  by_cases h : i = j
  · subst j
    simp [distance_same]
  · simp [h, P.marked _ _ h]

private theorem Family.mark_le {a b : ℕ} {I J : Type} (P : Family a b I J) (i j : J) :
    distance (P.mark i) (P.mark j) ≤ 1 := by
  classical
  rw [P.mark_score]
  split <;> omega

private def arm0 {b c : ℕ} (u : Word b) : Word (b + c + 1) :=
  pref (some false) (join u (stars c))

private def arm1 {b c : ℕ} (v : Word c) : Word (b + c + 1) :=
  pref (some true) (join (stars b) v)

private def armStar {b c : ℕ} (u : Word b) (v : Word c) : Word (b + c + 1) :=
  pref none (join u v)

private def mergeLeft {a b c : ℕ} {I J K L : Type}
    (P : Family a b I J) (Q : Family a c K L) : ((I ⊕ K) ⊕ (J × L)) → Fin (a + 1 + 1)
  | .inl (.inl i) => (P.left i).succ
  | .inl (.inr j) => (Q.left j).succ
  | .inr _ => 0

private def mergeRight {a b c : ℕ} {I J K L : Type}
    (P : Family a b I J) (Q : Family a c K L) : ((I ⊕ K) ⊕ (J × L)) → Word (b + c + 1)
  | .inl (.inl i) => arm0 (P.right i)
  | .inl (.inr j) => arm1 (Q.right j)
  | .inr (i, j) => armStar (P.mark i) (Q.mark j)

private def mergeMark {a b c : ℕ} {I J K L : Type}
    (P : Family a b I J) (Q : Family a c K L) : (J ⊕ L) → Word (b + c + 1)
  | .inl i => arm0 (P.mark i)
  | .inr j => arm1 (Q.mark j)

-- The compound of Section 2.2 has the two old families and a product of their marks.
private def mergeFamily {a b c : ℕ} {I J K L : Type}
    (P : Family a b I J) (Q : Family a c K L) :
    Family (a + 1) (b + c + 1) ((I ⊕ K) ⊕ (J × L)) (J ⊕ L) where
  left := mergeLeft P Q
  right := mergeRight P Q
  mark := mergeMark P Q
  pair := by
    intro x y h
    rcases x with (i | j) | ⟨i, j⟩ <;> rcases y with (i' | j') | ⟨i', j'⟩
    · have hi : i ≠ i' := fun e => h (by rw [e])
      simpa [mergeLeft, mergeRight, arm0, clash] using P.pair i i' hi
    · simpa [mergeLeft, mergeRight, arm0, arm1, clash] using
        good_add_one (distance_comb_le a (P.left i) (Q.left j'))
    · simpa [mergeLeft, mergeRight, arm0, armStar, clash] using good_one_add (P.compat i i')
    · simpa [mergeLeft, mergeRight, arm0, arm1, clash] using
        good_add_one (distance_comb_le a (Q.left j) (P.left i'))
    · have hj : j ≠ j' := fun e => h (by rw [e])
      simpa [mergeLeft, mergeRight, arm1, clash] using Q.pair j j' hj
    · simpa [mergeLeft, mergeRight, arm1, armStar, clash] using good_one_add (Q.compat j j')
    · simpa [mergeLeft, mergeRight, arm0, armStar, clash, distance_swap (P.mark i) (P.right i')] using
        good_one_add (P.compat i' i)
    · simpa [mergeLeft, mergeRight, arm1, armStar, clash, distance_swap (Q.mark j) (Q.right j')] using
        good_one_add (Q.compat j' j)
    · classical
      have hp : (i, j) ≠ (i', j') := fun e => h (congrArg Sum.inr e)
      simpa [mergeLeft, mergeRight, armStar, clash, P.mark_score, Q.mark_score] using
        good_two_scores hp
  marked := by
    intro x y h
    rcases x with i | j <;> rcases y with i' | j'
    · have hi : i ≠ i' := fun e => h (congrArg Sum.inl e)
      simpa [mergeMark, arm0, clash] using P.marked i i' hi
    · simp [mergeMark, arm0, arm1, clash]
    · simp [mergeMark, arm0, arm1, clash]
    · have hj : j ≠ j' := fun e => h (congrArg Sum.inr e)
      simpa [mergeMark, arm1, clash] using Q.marked j j' hj
  compat := by
    intro x y
    rcases x with (i | j) | ⟨i, j⟩ <;> rcases y with i' | j'
    · simpa [mergeRight, mergeMark, arm0, clash] using P.compat i i'
    · simp [mergeRight, mergeMark, arm0, arm1, clash]
    · simp [mergeRight, mergeMark, arm0, arm1, clash]
    · simpa [mergeRight, mergeMark, arm1, clash] using Q.compat j j'
    · simpa [mergeRight, mergeMark, arm0, armStar, clash] using P.mark_le i i'
    · simpa [mergeRight, mergeMark, arm1, armStar, clash] using Q.mark_le j j'

private abbrev Sized (a g n : ℕ) := Family a (g - 1) (Fin n) (Fin g)

private def sizeProduct (a b : ℕ) : Sized a (b + 1) ((a + 1) * (b + 1)) :=
  (prodFamily a b).reindex finProdFinEquiv.symm (Equiv.refl _)

private def sizeMerge {a g h n m : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h)
    (P : Sized a g n) (Q : Sized a h m) : Sized (a + 1) (g + h) (n + m + g * h) := by
  let e : ((Fin n ⊕ Fin m) ⊕ (Fin g × Fin h)) ≃ Fin (n + m + g * h) :=
    (Equiv.sumCongr finSumFinEquiv finProdFinEquiv).trans finSumFinEquiv
  have hdim : (g - 1) + (h - 1) + 1 = (g + h) - 1 := by omega
  unfold Sized
  rw [← hdim]
  exact (mergeFamily P Q).reindex e.symm finSumFinEquiv.symm

private theorem realize {a g n : ℕ} (P : Sized a g n) : n ∈ codeSizes (a + (g - 1)) := by
  simpa using P.encloses

private theorem base_family {g : ℕ} (hg : 3 ≤ g) (hG : g ≤ 6) :
    Nonempty (Sized 2 g (g.choose 2 + 6)) := by
  have h : g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨sizeProduct 2 2⟩
  · exact ⟨sizeProduct 2 3⟩
  · exact ⟨sizeMerge (by decide) (by decide) (sizeProduct 1 1) (sizeProduct 1 2)⟩
  · exact ⟨sizeMerge (by decide) (by decide) (sizeProduct 1 2) (sizeProduct 1 2)⟩

-- Every value in the next band splits as a sum of two in the current band.
private theorem band_family (k : ℕ) :
    ∀ g, lower k ≤ g → g ≤ lower (k + 1) →
      Nonempty (Sized (k + 2) g (g.choose 2 + 2 * lower k)) := by
  induction k with
  | zero =>
    intro g hg hG
    exact base_family hg hG
  | succ k ih =>
    intro g hg hG
    have hL := lower_succ k
    have hU := lower_succ (k + 1)
    have hm := lower_mono (Nat.le_succ k)
    let p := min (lower (k + 1)) (g - lower k)
    let q := g - p
    have hp : lower k ≤ p ∧ p ≤ lower (k + 1) := by dsimp [p]; omega
    have hq : lower k ≤ q ∧ q ≤ lower (k + 1) := by dsimp [q, p]; omega
    have he : p + q = g := by dsimp [q, p]; omega
    have hposp := (lower_three k).trans hp.1
    have hposq := (lower_three k).trans hq.1
    obtain ⟨P⟩ := ih p hp.1 hp.2
    obtain ⟨Q⟩ := ih q hq.1 hq.2
    have hcount : (p.choose 2 + 2 * lower k) + (q.choose 2 + 2 * lower k) + p * q =
        (p + q).choose 2 + 2 * lower (k + 1) := by
      rw [choose_two_add]
      omega
    change Nonempty (Sized (k + 1 + 2) g (g.choose 2 + 2 * lower (k + 1)))
    rw [← he, ← hcount]
    exact ⟨sizeMerge (by omega) (by omega) P Q⟩

end NeighborlyAttainment

open NeighborlyAttainment OMA.S_arxiv_2402_02199 in
theorem OMA.solution : OMA.R_arxiv_2402_02199_R1.H1 := by
  intro d hd
  by_cases h4 : 4 ≤ d
  · obtain ⟨k, g, hg, hG, rfl⟩ := bands h4
    rw [maximum_band k g hg hG]
    obtain ⟨P⟩ := band_family k g hg hG
    have hdim : k + 2 + (g - 1) = g + k + 1 := by
      have h3 := (lower_three k).trans hg
      omega
    rw [← hdim]
    exact realize P
  · have h : d = 2 ∨ d = 3 := by omega
    rcases h with rfl | rfl
    · rw [start_two]
      exact realize (sizeProduct 1 1)
    · rw [start_three]
      exact realize (sizeProduct 1 2)
