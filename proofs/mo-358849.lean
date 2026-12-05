import OMAStatements.S_mo_358849
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_358849

open OMA.S_mo_358849

/-! ### Part 1: Swaps as permutations and exact minimum -/

def permOfSwaps {I : Type*} [DecidableEq I] : List (I × I) → Equiv.Perm I
  | [] => 1
  | (a, b) :: xs => Equiv.swap a b * permOfSwaps xs

lemma permOfSwaps_append {I : Type*} [DecidableEq I] (p q : List (I × I)) :
    permOfSwaps (p ++ q) = permOfSwaps p * permOfSwaps q := by
  induction p with
  | nil => simp [permOfSwaps]
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp [permOfSwaps, ih, mul_assoc]

lemma exec_eq_comp_permOfSwaps {I C : Type*} [DecidableEq I]
    (p : List (I × I)) (s : I → C) :
    Exec s p = s ∘ permOfSwaps p := by
  induction p generalizing s with
  | nil =>
    rfl
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    rw [Exec, ih, permOfSwaps]
    ext x
    simp

lemma search_eq_true_iff {n m : ℕ} (k : ℕ) (w : Fin n → Fin m) :
    search w k = true ↔ ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p) := by
  induction k generalizing w with
  | zero =>
    simp only [search, decide_eq_true_eq]
    constructor
    · intro hw
      exact ⟨[], by simp, hw⟩
    · rintro ⟨p, hp, hg⟩
      have hnil : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hp)
      subst hnil
      exact hg
  | succ k ih =>
    simp only [search, decide_eq_true_eq]
    constructor
    · rintro (hw | ⟨a, b, h⟩)
      · exact ⟨[], Nat.zero_le _, hw⟩
      · obtain ⟨q, hq, hg⟩ := (ih (w ∘ Equiv.swap a b)).mp h
        exact ⟨(a, b) :: q, Nat.succ_le_succ hq, hg⟩
    · rintro ⟨p, hp, hg⟩
      cases p with
      | nil =>
        exact Or.inl hg
      | cons ab q =>
        rcases ab with ⟨a, b⟩
        right
        refine ⟨a, b, (ih (w ∘ Equiv.swap a b)).mpr ⟨q, ?_, hg⟩⟩
        exact Nat.le_of_succ_le_succ hp

lemma perm_eq_permOfSwaps_aux {I : Type*} [Fintype I] [DecidableEq I] :
    ∀ (c : ℕ) (σ : Equiv.Perm I),
      (Finset.univ.filter fun i => σ i ≠ i).card ≤ c →
      ∃ p : List (I × I), p.length ≤ c ∧ permOfSwaps p = σ
  | 0, σ, hc => by
    refine ⟨[], le_rfl, ?_⟩
    ext i
    simp only [permOfSwaps, Equiv.Perm.one_apply]
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j => σ j ≠ j) := by
      simp [Ne.symm hne]
    have hpos : 0 < (Finset.univ.filter fun j => σ j ≠ j).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | c + 1, σ, hc => by
    by_cases h1 : σ = 1
    · exact ⟨[], Nat.zero_le _, h1.symm⟩
    · have hex : ∃ i : I, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact h1 (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      let τ : Equiv.Perm I := Equiv.swap i (σ i) * σ
      have hsub : (Finset.univ.filter fun j => τ j ≠ j) ⊂
          (Finset.univ.filter fun j => σ j ≠ j) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hfix
          apply hj
          have hji : j ≠ i := fun h => hi (h ▸ hfix)
          have hjsi : j ≠ σ i := fun h => hi (σ.injective (h ▸ hfix))
          simp [τ, hfix, Equiv.swap_apply_of_ne_of_ne hji hjsi]
        · intro heq
          have hmem : i ∈ Finset.univ.filter (fun j => σ j ≠ j) := by simp [hi]
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2 (by simp [τ])
      have hlt : (Finset.univ.filter fun j => τ j ≠ j).card <
          (Finset.univ.filter fun j => σ j ≠ j).card := Finset.card_lt_card hsub
      have hle : (Finset.univ.filter fun j => τ j ≠ j).card ≤ c := by omega
      obtain ⟨q, hq, hperm⟩ := perm_eq_permOfSwaps_aux c τ hle
      refine ⟨(i, σ i) :: q, Nat.succ_le_succ hq, ?_⟩
      simp only [permOfSwaps, hperm, τ, ← mul_assoc, Equiv.swap_mul_self, one_mul]

lemma perm_eq_permOfSwaps {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) :
    ∃ p : List (I × I), p.length ≤ Fintype.card I ∧ permOfSwaps p = σ := by
  apply perm_eq_permOfSwaps_aux (Fintype.card I) σ
  calc
    (Finset.univ.filter fun i => σ i ≠ i).card ≤ (Finset.univ : Finset I).card :=
      Finset.card_filter_le _ _
    _ = Fintype.card I := Finset.card_univ

lemma grouped_of_monotone {n m : ℕ} {f : Fin n → Fin m} (hf : Monotone f) : Grouped f := by
  intro i j l hij hjl hil
  exact le_antisymm (hil ▸ hf hjl) (hf hij)

lemma exists_grouped_le_n {n m : ℕ} (w : Fin n → Fin m) :
    ∃ p : List (Fin n × Fin n), p.length ≤ n ∧ Grouped (Exec w p) := by
  obtain ⟨p, hp, hperm⟩ := perm_eq_permOfSwaps (Tuple.sort w)
  refine ⟨p, by simpa using hp, ?_⟩
  rw [exec_eq_comp_permOfSwaps, hperm]
  exact grouped_of_monotone (Tuple.monotone_sort w)

lemma minimum_isLeast {n m : ℕ} (w : Fin n → Fin m) :
    IsLeast {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)}
      (minimum w) := by
  let good := (Finset.range n).filter fun k => search w k = true
  have hmem_ins : minimum w ∈ insert n good := Finset.min'_mem _ _
  constructor
  · rcases Finset.mem_insert.mp hmem_ins with hEq | hgood
    · rw [hEq]
      exact exists_grouped_le_n w
    · have hs : search w (minimum w) = true := (Finset.mem_filter.mp hgood).2
      exact (search_eq_true_iff (minimum w) w).mp hs
  · intro k hk
    by_cases hkn : k < n
    · have hgood : k ∈ good := by
        simp only [good, Finset.mem_filter, Finset.mem_range]
        exact ⟨hkn, (search_eq_true_iff k w).mpr hk⟩
      exact Finset.min'_le _ _ (Finset.mem_insert_of_mem hgood)
    · have hmin_le_n : minimum w ≤ n :=
        Finset.min'_le _ _ (Finset.mem_insert_self n good)
      omega

/-! ### Part 2: Reduction from prescribed-target token swapping -/

def liftCell {n m : ℕ} (t : Fin n → Fin m) (i : Fin n) : Cell n m :=
  (t i, Sum.inl i)

lemma liftCell_injective {n m : ℕ} (t : Fin n → Fin m) : Function.Injective (liftCell t) := by
  intro i j h
  have h2 := congrArg Prod.snd h
  exact Sum.inl.inj h2

lemma padded_comp_swap_lift {n m : ℕ} (s t : Fin n → Fin m) (a b : Fin n) :
    padded s t ∘ Equiv.swap (liftCell t a) (liftCell t b) =
      padded (s ∘ Equiv.swap a b) t := by
  funext x
  rcases x with ⟨c, i | j⟩
  · by_cases hti : t i = c
    · subst hti
      change padded s t (Equiv.swap (liftCell t a) (liftCell t b) (liftCell t i)) =
        padded (s ∘ Equiv.swap a b) t (t i, Sum.inl i)
      simp only [Equiv.swap_apply_def, (liftCell_injective t).eq_iff]
      split_ifs <;> simp [padded, liftCell, Equiv.swap_apply_def, *]
    · have hne_a : (c, Sum.inl i) ≠ liftCell t a := by
        intro h
        have h1 := congrArg Prod.fst h
        have h2 := Sum.inl.inj (congrArg Prod.snd h)
        exact hti (h2 ▸ h1.symm)
      have hne_b : (c, Sum.inl i) ≠ liftCell t b := by
        intro h
        have h1 := congrArg Prod.fst h
        have h2 := Sum.inl.inj (congrArg Prod.snd h)
        exact hti (h2 ▸ h1.symm)
      simp [padded, hti, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  · have hne_a : (c, Sum.inr j) ≠ liftCell t a := by simp [liftCell]
    have hne_b : (c, Sum.inr j) ≠ liftCell t b := by simp [liftCell]
    simp [padded, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

lemma exec_padded_map_lift {n m : ℕ} (t : Fin n → Fin m) (p : List (Fin n × Fin n))
    (s : Fin n → Fin m) :
    Exec (padded s t) (p.map fun ab => (liftCell t ab.1, liftCell t ab.2)) =
      padded (Exec s p) t := by
  induction p generalizing s with
  | nil => rfl
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.map_cons, Exec]
    rw [padded_comp_swap_lift, ih]

lemma rowGrouped_padded_self {n m : ℕ} (t : Fin n → Fin m) :
    RowGrouped (cellRank n) (padded t t) := by
  have hp : ∀ x : Cell n m, padded t t x = x.1 := by
    rintro ⟨c, i | j⟩
    · simp only [padded]
      split_ifs with h
      · exact h
      · rfl
    · rfl
  intro x y z hxy hyz hxz
  rw [hp x, hp z] at hxz
  rw [hp x, hp y]
  have h1 : x.1 ≤ y.1 := by
    rcases hxy with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  have h2 : y.1 ≤ z.1 := by
    rcases hyz with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  exact le_antisymm (hxz ▸ h2) h1

/-! #### Color counts and touched guard cells -/

lemma card_filter_padded {n m : ℕ} (s t : Fin n → Fin m)
    (π : Equiv.Perm (Fin n)) (hπ : s = t ∘ π) (c : Fin m) :
    (Finset.univ.filter fun x : Cell n m => padded s t x = c).card = 3 * n + 1 := by
  have hcard :
      (Finset.univ.filter fun x : Cell n m => padded s t x = c).card =
        ∑ x : Cell n m, if padded s t x = c then 1 else 0 := by
    simp [Finset.card_filter]
  rw [hcard, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hguard : (∑ r : Fin m, ∑ _j : Fin (2 * n + 1), if padded s t (r, Sum.inr _j) = c then 1 else 0) =
      2 * n + 1 := by
    rw [Finset.sum_eq_single c]
    · simp [padded]
    · intro r _ hrc
      simp [padded, hrc]
    · simp
  have hcand :
      (∑ r : Fin m, ∑ i : Fin n, if padded s t (r, Sum.inl i) = c then 1 else 0) = n := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ r : Fin m, if padded s t (r, Sum.inl i) = c then 1 else 0) +
          (if t i = c then 1 else 0) =
        1 + (if s i = c then 1 else 0) := by
      intro i
      by_cases htc : t i = c
      · have hsplit :
            (∑ r : Fin m, if padded s t (r, Sum.inl i) = c then 1 else 0) =
              if s i = c then 1 else 0 := by
          rw [Finset.sum_eq_single (t i)]
          · simp [padded]
          · intro r _ hrt
            have hne : t i ≠ r := Ne.symm hrt
            have hrc : r ≠ c := fun h => hrt (h.trans htc.symm)
            simp [padded, hne, hrc]
          · simp
        rw [hsplit, if_pos htc, Nat.add_comm]
      · have hsplit :
            (∑ r : Fin m, if padded s t (r, Sum.inl i) = c then 1 else 0) =
              1 + (if s i = c then 1 else 0) := by
          have hmem : c ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ c
          rw [← Finset.add_sum_erase _ _ hmem]
          have hc_term : (if padded s t (c, Sum.inl i) = c then 1 else 0) = 1 := by
            simp [padded, htc]
          rw [hc_term]
          congr 1
          rw [Finset.sum_eq_single (t i)]
          · simp [padded]
          · intro r hr hrt
            have hne : t i ≠ r := Ne.symm hrt
            have hrc : r ≠ c := (Finset.mem_erase.mp hr).1
            simp [padded, hne, hrc]
          · intro hnot
            exact False.elim (hnot (Finset.mem_erase.mpr ⟨htc, Finset.mem_univ _⟩))
        rw [hsplit, if_neg htc, Nat.add_zero]
    have hsum :
        (∑ i : Fin n, ∑ r : Fin m, if padded s t (r, Sum.inl i) = c then 1 else 0) +
          (∑ i : Fin n, if t i = c then 1 else 0) =
        n + (∑ i : Fin n, if s i = c then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      trans (∑ i : Fin n, (1 + if s i = c then 1 else 0))
      · exact Finset.sum_congr rfl fun i _ => hinner i
      · rw [Finset.sum_add_distrib]
        simp
    have hperm_eq :
        (∑ i : Fin n, if s i = c then 1 else 0) =
          (∑ i : Fin n, if t i = c then 1 else 0) := by
      rw [hπ]
      exact Equiv.sum_comp π (fun i => if t i = c then 1 else 0)
    omega
  rw [hcand, hguard]
  omega

lemma card_filter_exec_padded {n m : ℕ} (s t : Fin n → Fin m)
    (π : Equiv.Perm (Fin n)) (hπ : s = t ∘ π) (p : List (Cell n m × Cell n m)) (c : Fin m) :
    (Finset.univ.filter fun x : Cell n m => Exec (padded s t) p x = c).card = 3 * n + 1 := by
  rw [exec_eq_comp_permOfSwaps]
  have h1 :
      (Finset.univ.filter fun x : Cell n m => (padded s t ∘ permOfSwaps p) x = c).card =
        ∑ x : Cell n m, if padded s t (permOfSwaps p x) = c then 1 else 0 := by
    simp [Finset.card_filter]
  rw [h1, Equiv.sum_comp (permOfSwaps p) (fun x => if padded s t x = c then 1 else 0)]
  simpa [Finset.card_filter] using card_filter_padded s t π hπ c

def touched {I : Type*} [DecidableEq I] : List (I × I) → Finset I
  | [] => ∅
  | (a, b) :: xs => insert a (insert b (touched xs))

lemma card_touched_le {I : Type*} [DecidableEq I] (p : List (I × I)) :
    (touched p).card ≤ 2 * p.length := by
  induction p with
  | nil => simp [touched]
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [touched, List.length_cons]
    have h1 := Finset.card_insert_le a (insert b (touched xs))
    have h2 := Finset.card_insert_le b (touched xs)
    omega

lemma permOfSwaps_eq_self_of_not_mem_touched {I : Type*} [DecidableEq I]
    (p : List (I × I)) {x : I} (hx : x ∉ touched p) :
    permOfSwaps p x = x := by
  induction p with
  | nil => rfl
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [touched, Finset.mem_insert, not_or] at hx
    rcases hx with ⟨hxa, hxb, hxs⟩
    simp only [permOfSwaps, Equiv.Perm.mul_apply, ih hxs]
    exact Equiv.swap_apply_of_ne_of_ne hxa hxb

lemma exists_untouched_guard {n m : ℕ} (p : List (Cell n m × Cell n m))
    (hp : p.length ≤ n) (c : Fin m) :
    ∃ j : Fin (2 * n + 1), (c, Sum.inr j) ∉ touched p := by
  let S : Finset (Cell n m) := Finset.univ.image (fun j : Fin (2 * n + 1) => (c, Sum.inr j))
  have hinj : Function.Injective (fun j : Fin (2 * n + 1) => ((c, Sum.inr j) : Cell n m)) := by
    intro j₁ j₂ h
    exact Sum.inr.inj (congrArg Prod.snd h)
  have hScard : S.card = 2 * n + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hlt : (touched p).card < S.card := by
    have := card_touched_le p
    omega
  have hnot : ¬ S ⊆ touched p := fun hsub =>
    not_le_of_gt hlt (Finset.card_le_card hsub)
  rw [Finset.not_subset] at hnot
  obtain ⟨x, hxS, hxnot⟩ := hnot
  rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
  exact ⟨j, hxnot⟩

lemma rowLE_total {m : ℕ} {B : Type*} (rank : B → ℕ) (x y : Fin m × B) :
    RowLE rank x y ∨ RowLE rank y x := by
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (rank x.2) (rank y.2) with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

lemma card_row_cells {n m : ℕ} (c : Fin m) :
    (Finset.univ.filter fun x : Cell n m => x.1 = c).card = 3 * n + 1 := by
  have h : (Finset.univ.filter fun x : Cell n m => x.1 = c) =
      Finset.univ.image (fun b : Fin n ⊕ Fin (2 * n + 1) => (c, b)) := by
    ext ⟨r, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hr; exact ⟨b, hr.symm, rfl⟩
    · rintro ⟨_, hr, _⟩; exact hr.symm
  rw [h, Finset.card_image_of_injective]
  · simp [Fintype.card_sum]; omega
  · intro b₁ b₂ hb
    exact congrArg Prod.snd hb

lemma exec_padded_eq_fst_of_rowGrouped {n m : ℕ} (s t : Fin n → Fin m)
    (π : Equiv.Perm (Fin n)) (hπ : s = t ∘ π)
    (p : List (Cell n m × Cell n m)) (hp : p.length ≤ n)
    (hgrp : RowGrouped (cellRank n) (Exec (padded s t) p)) :
    Exec (padded s t) p = fun x : Cell n m => x.1 := by
  let w' := Exec (padded s t) p
  have hcnt : ∀ c : Fin m, (Finset.univ.filter fun x : Cell n m => w' x = c).card = 3 * n + 1 :=
    card_filter_exec_padded s t π hπ p
  have hguard : ∀ c : Fin m, ∃ j : Fin (2 * n + 1), w' (c, Sum.inr j) = c := by
    intro c
    obtain ⟨j, hj⟩ := exists_untouched_guard p hp c
    refine ⟨j, ?_⟩
    simp only [w', exec_eq_comp_permOfSwaps, Function.comp_apply,
      permOfSwaps_eq_self_of_not_mem_touched p hj, padded]
  have hrow : ∀ (r : ℕ) (hr : r < m) (b : Fin n ⊕ Fin (2 * n + 1)),
      w' (⟨r, hr⟩, b) = ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr b
      let c₀ : Fin m := ⟨r, hr⟩
      have hbelow : ∀ c' : Fin m, c' < c₀ → ∀ y : Cell n m, w' y = c' ↔ y.1 = c' := by
        intro c' hc'
        have hsub : (Finset.univ.filter fun y : Cell n m => y.1 = c') ⊆
            (Finset.univ.filter fun y : Cell n m => w' y = c') := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rcases y with ⟨yr, yb⟩
          dsimp only at hy
          subst hy
          exact ih yr.val hc' yr.isLt yb
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcnt c', card_row_cells c'])
        intro y
        have := Finset.ext_iff.mp heq y
        simpa using this.symm
      let x : Cell n m := (c₀, b)
      by_contra hne
      let c' : Fin m := w' x
      have hnotlt : ¬ c' < c₀ := by
        intro hlt
        have hx1 : x.1 = c' := (hbelow c' hlt x).mp rfl
        exact hne hx1.symm
      have hlt : c₀ < c' := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne)
      obtain ⟨g₀, hg₀⟩ := hguard c₀
      obtain ⟨g', hg'⟩ := hguard c'
      let G₀ : Cell n m := (c₀, Sum.inr g₀)
      let G' : Cell n m := (c', Sum.inr g')
      rcases rowLE_total (cellRank n) x G₀ with hle | hge
      · have hG₀G' : RowLE (cellRank n) G₀ G' := Or.inl hlt
        have heq : w' G₀ = w' x := hgrp x G₀ G' hle hG₀G' hg'.symm
        exact hne (hg₀.symm.trans heq).symm
      · have hsub : (Finset.univ.filter fun y : Cell n m => w' y = c₀) ⊆
            (Finset.univ.filter fun y : Cell n m => y.1 = c₀).erase x := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [Finset.mem_erase]
          refine ⟨fun hyx => hne (by simpa [x, c₀, hyx] using hy), ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases lt_trichotomy y.1 c₀ with hylt | hyeq | hygt
          · have hwy : w' y = y.1 := ih y.1.val hylt y.1.isLt y.2
            exact False.elim (ne_of_lt hylt (hwy.symm.trans hy))
          · exact hyeq
          · have hxy : RowLE (cellRank n) x y := Or.inl hygt
            have hwx : w' x = w' G₀ := hgrp G₀ x y hge hxy (hg₀.trans hy.symm)
            exact False.elim (hne (hwx.trans hg₀))
        have hcard_le := Finset.card_le_card hsub
        have hxmem : x ∈ Finset.univ.filter (fun y : Cell n m => y.1 = c₀) := by simp [x]
        rw [hcnt c₀, Finset.card_erase_of_mem hxmem, card_row_cells c₀] at hcard_le
        omega
  funext x
  exact hrow x.1.val x.1.isLt x.2

/-! #### First-return permutation and swap-length contraction -/

section FirstReturn

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma exists_return (G : Equiv.Perm α) (P : α → Prop) (x : {a // P a}) :
    ∃ r : ℕ, P ((G ^ (r + 1)) x.1) := by
  have hpos : 0 < orderOf G := orderOf_pos G
  refine ⟨orderOf G - 1, ?_⟩
  rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  exact x.2

omit [Fintype α] [DecidableEq α] in
lemma perm_apply_inv_self (H : Equiv.Perm α) (x : α) : H (H⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

noncomputable def retSteps' (G : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x : {a // P a}) : ℕ :=
  Nat.find (exists_return G P x)

omit [DecidableEq α] in
lemma retSteps'_spec (G : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (x : {a // P a}) :
    P ((G ^ (retSteps' G P x + 1)) x.1) :=
  Nat.find_spec (exists_return G P x)

omit [DecidableEq α] in
lemma retSteps'_min (G : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (x : {a // P a})
    {j : ℕ} (hj : j < retSteps' G P x) :
    ¬ P ((G ^ (j + 1)) x.1) :=
  Nat.find_min (exists_return G P x) hj

noncomputable def firstReturnFun (G : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x : {a // P a}) : {a // P a} :=
  ⟨(G ^ (retSteps' G P x + 1)) x.1, retSteps'_spec G P x⟩

omit [DecidableEq α] in
lemma firstReturnFun_inv_left (G : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x : {a // P a}) :
    firstReturnFun G⁻¹ P (firstReturnFun G P x) = x := by
  let r := retSteps' G P x
  let y := firstReturnFun G P x
  have hy_eq : y.1 = (G ^ (r + 1)) x.1 := rfl
  have hret : P ((G⁻¹ ^ (r + 1)) y.1) := by
    rw [hy_eq, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
    exact x.2
  have hle : retSteps' G⁻¹ P y ≤ r := Nat.find_min' (exists_return G⁻¹ P y) hret
  have hge : r ≤ retSteps' G⁻¹ P y := by
    by_contra hlt
    push Not at hlt
    let j := retSteps' G⁻¹ P y
    have hjP : P ((G⁻¹ ^ (j + 1)) y.1) := retSteps'_spec G⁻¹ P y
    have hpow : (G⁻¹ ^ (j + 1)) y.1 = (G ^ (r - j)) x.1 := by
      rw [hy_eq, ← Equiv.Perm.mul_apply, inv_pow]
      have hsub : r + 1 = (j + 1) + (r - j) := by omega
      rw [hsub, pow_add G (j + 1) (r - j), ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hpow] at hjP
    have hpos : 1 ≤ r - j := by omega
    have hlt' : r - j - 1 < r := by omega
    have hnotP := retSteps'_min G P x hlt'
    rw [Nat.sub_add_cancel hpos] at hnotP
    exact hnotP hjP
  have heq : retSteps' G⁻¹ P y = r := le_antisymm hle hge
  apply Subtype.ext
  change (G⁻¹ ^ (retSteps' G⁻¹ P y + 1)) y.1 = x.1
  rw [heq, hy_eq, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]

noncomputable def firstReturn (G : Equiv.Perm α) (P : α → Prop) [DecidablePred P] :
    Equiv.Perm {a // P a} where
  toFun := firstReturnFun G P
  invFun := firstReturnFun G⁻¹ P
  left_inv := firstReturnFun_inv_left G P
  right_inv := by
    intro y
    simpa using firstReturnFun_inv_left G⁻¹ P y

omit [DecidableEq α] in
lemma firstReturn_eq_iff (G : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x y : {a // P a}) :
    firstReturn G P x = y ↔
      ∃ r : ℕ, (G ^ (r + 1)) x.1 = y.1 ∧ ∀ j < r, ¬ P ((G ^ (j + 1)) x.1) := by
  constructor
  · intro h
    refine ⟨retSteps' G P x, ?_, fun j hj => retSteps'_min G P x hj⟩
    exact congrArg Subtype.val h
  · rintro ⟨r, hret, hmin⟩
    have hP : P ((G ^ (r + 1)) x.1) := hret.symm ▸ y.2
    have hle : retSteps' G P x ≤ r := Nat.find_min' (exists_return G P x) hP
    have hge : r ≤ retSteps' G P x := by
      by_contra hlt
      exact hmin (retSteps' G P x) (not_le.mp hlt) (retSteps'_spec G P x)
    have heq : retSteps' G P x = r := le_antisymm hle hge
    apply Subtype.ext
    change (G ^ (retSteps' G P x + 1)) x.1 = y.1
    rw [heq, hret]

omit [DecidableEq α] in
lemma firstReturn_one (P : α → Prop) [DecidablePred P] :
    firstReturn (1 : Equiv.Perm α) P = 1 := by
  ext x
  have h := (firstReturn_eq_iff (1 : Equiv.Perm α) P x x).mpr ⟨0, by simp, by simp⟩
  exact congrArg Subtype.val h

omit [Fintype α] [DecidableEq α] in
lemma pow_succ_apply (G : Equiv.Perm α) (n : ℕ) (z : α) :
    (G ^ (n + 1)) z = G ((G ^ n) z) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

omit [Fintype α] [DecidableEq α] in
lemma pow_eq_of_step_agree (H G : Equiv.Perm α) (z : α) (k : ℕ)
    (hagree : ∀ j < k, G ((H ^ j) z) = H ((H ^ j) z)) :
    ∀ j ≤ k, (G ^ j) z = (H ^ j) z := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ_apply, pow_succ_apply, ih (Nat.le_of_succ_le hj)]
    exact hagree j (Nat.lt_of_succ_le hj)

def inSeg (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (x : {a // P a}) (z : α) : Prop :=
  ∃ i ≤ retSteps' H P x, (H ^ i) x.1 = z

omit [DecidableEq α] in
lemma inSeg_unique (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    {x₁ x₂ : {a // P a}} {i₁ i₂ : ℕ}
    (h₁ : i₁ ≤ retSteps' H P x₁) (h₂ : i₂ ≤ retSteps' H P x₂)
    (heq : (H ^ i₁) x₁.1 = (H ^ i₂) x₂.1) :
    x₁ = x₂ ∧ i₁ = i₂ := by
  have haux : ∀ (u v : {a // P a}) (a b : ℕ),
      a ≤ retSteps' H P u → b ≤ retSteps' H P v → a ≤ b →
      (H ^ a) u.1 = (H ^ b) v.1 → u = v ∧ a = b := by
    intro u v a b _ hb hab h
    have hshift : u.1 = (H ^ (b - a)) v.1 := by
      have h1 : (H⁻¹ ^ a) ((H ^ a) u.1) = (H⁻¹ ^ a) ((H ^ b) v.1) := congrArg _ h
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel,
        Equiv.Perm.one_apply] at h1
      have hsplit : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      rw [hsplit, pow_add, ← mul_assoc, inv_mul_cancel, one_mul] at h1
      exact h1
    by_cases hlt : a < b
    · have hpos : 1 ≤ b - a := by omega
      have hlt' : b - a - 1 < retSteps' H P v := by omega
      have hnotP := retSteps'_min H P v hlt'
      rw [Nat.sub_add_cancel hpos, ← hshift] at hnotP
      exact False.elim (hnotP u.2)
    · have hab_eq : a = b := le_antisymm hab (not_lt.mp hlt)
      subst hab_eq
      rw [Nat.sub_self, pow_zero, Equiv.Perm.one_apply] at hshift
      exact ⟨Subtype.ext hshift, rfl⟩
  rcases le_total i₁ i₂ with hle | hge
  · exact haux x₁ x₂ i₁ i₂ h₁ h₂ hle heq
  · obtain ⟨hx, hi⟩ := haux x₂ x₁ i₂ i₁ h₂ h₁ hge heq.symm
    exact ⟨hx.symm, hi.symm⟩

lemma inSeg_of_orbit_hits (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    {z : α} (h : ∃ k : ℕ, P ((H ^ k) z)) :
    ∃ x : {a // P a}, inSeg H P x z := by
  classical
  have hex : ∃ m : ℕ, ∃ x : {a // P a}, (H ^ m) x.1 = z := by
    obtain ⟨k, hk⟩ := h
    let d := orderOf H
    have hd : 0 < d := orderOf_pos H
    let q := k / d + 1
    have hkq : k ≤ q * d := by
      have hlt : k < (k / d + 1) * d := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add hd
      exact le_of_lt hlt
    refine ⟨q * d - k, ⟨(H ^ k) z, hk⟩, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkq, pow_mul',
      pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
  let m := Nat.find hex
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hle : m ≤ retSteps' H P x := by
    by_contra hgt
    push Not at hgt
    let y : {a // P a} := firstReturn H P x
    have hm' : m - (retSteps' H P x + 1) < m := by omega
    have hnot := Nat.find_min hex hm'
    apply hnot
    refine ⟨y, ?_⟩
    change (H ^ (m - (retSteps' H P x + 1))) ((H ^ (retSteps' H P x + 1)) x.1) = z
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hgt, hx]
  exact ⟨x, m, hle, hx⟩

lemma not_P_of_not_inSeg (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    {z : α} (hz : ¬ ∃ x : {a // P a}, inSeg H P x z) (k : ℕ) :
    ¬ P ((H ^ k) z) :=
  fun hP => hz (inSeg_of_orbit_hits H P ⟨k, hP⟩)

lemma not_inSeg_pow_of_not_inSeg (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    {z : α} (hz : ¬ ∃ x : {a // P a}, inSeg H P x z) (k : ℕ) :
    ¬ ∃ x : {a // P a}, inSeg H P x ((H ^ k) z) := by
  rintro ⟨x, i, hi, hix⟩
  apply hz
  apply inSeg_of_orbit_hits H P
  refine ⟨retSteps' H P x + 1 - i + k, ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply, ← hix, ← Equiv.Perm.mul_apply, ← pow_add,
    Nat.sub_add_cancel (Nat.le_succ_of_le hi)]
  exact retSteps'_spec H P x

lemma firstReturn_swap_untouched (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (a b : α) (x : {a // P a})
    (ha : ¬ inSeg H P x (H⁻¹ a)) (hb : ¬ inSeg H P x (H⁻¹ b)) :
    firstReturn (Equiv.swap a b * H) P x = firstReturn H P x := by
  let G := Equiv.swap a b * H
  rw [firstReturn_eq_iff]
  have hagree : ∀ j < retSteps' H P x + 1, G ((H ^ j) x.1) = H ((H ^ j) x.1) := by
    intro j hj
    have hjle : j ≤ retSteps' H P x := Nat.le_of_lt_succ hj
    have hnea : H ((H ^ j) x.1) ≠ a := by
      intro h
      apply ha
      refine ⟨j, hjle, ?_⟩
      simpa using congrArg (⇑H⁻¹) h
    have hneb : H ((H ^ j) x.1) ≠ b := by
      intro h
      apply hb
      refine ⟨j, hjle, ?_⟩
      simpa using congrArg (⇑H⁻¹) h
    simp only [G, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hnea hneb
  have hpow := pow_eq_of_step_agree H G x.1 (retSteps' H P x + 1) hagree
  refine ⟨retSteps' H P x, hpow _ le_rfl, ?_⟩
  intro j hj
  rw [hpow (j + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hj))]
  exact retSteps'_min H P x hj

lemma firstReturn_swap_bridge (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (a b : α) {u v : {a // P a}} {i j : ℕ}
    (hi : i ≤ retSteps' H P u) (hj : j ≤ retSteps' H P v)
    (ha : (H ^ i) u.1 = H⁻¹ a) (hb : (H ^ j) v.1 = H⁻¹ b)
    (hord : u ≠ v ∨ i < j) :
    firstReturn (Equiv.swap a b * H) P u = firstReturn H P v := by
  let G := Equiv.swap a b * H
  rw [firstReturn_eq_iff]
  have hagree1 : ∀ m < i, G ((H ^ m) u.1) = H ((H ^ m) u.1) := by
    intro m hm
    have hmle : m ≤ retSteps' H P u := le_trans (le_of_lt hm) hi
    have hnea : H ((H ^ m) u.1) ≠ a := by
      intro h
      have heq : (H ^ m) u.1 = (H ^ i) u.1 := by
        rw [ha]; simpa using congrArg (⇑H⁻¹) h
      exact ne_of_lt hm (inSeg_unique H P hmle hi heq).2
    have hneb : H ((H ^ m) u.1) ≠ b := by
      intro h
      have heq : (H ^ m) u.1 = (H ^ j) v.1 := by
        rw [hb]; simpa using congrArg (⇑H⁻¹) h
      obtain ⟨huv, hmj⟩ := inSeg_unique H P hmle hj heq
      rcases hord with hne | hlt
      · exact hne huv
      · omega
    simp only [G, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hnea hneb
  have hpow1 := pow_eq_of_step_agree H G u.1 i hagree1
  have hbridge : (G ^ (i + 1)) u.1 = (H ^ (j + 1)) v.1 := by
    rw [pow_succ_apply, hpow1 i le_rfl, ha]
    simp only [G, Equiv.Perm.mul_apply, perm_apply_inv_self, Equiv.swap_apply_left]
    rw [pow_succ_apply, hb, perm_apply_inv_self]
  have hagree2 : ∀ t < retSteps' H P v - j,
      G ((H ^ t) ((H ^ (j + 1)) v.1)) = H ((H ^ t) ((H ^ (j + 1)) v.1)) := by
    intro t ht
    have hcomb : (H ^ t) ((H ^ (j + 1)) v.1) = (H ^ (t + (j + 1))) v.1 := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
    rw [hcomb]
    have hle : t + (j + 1) ≤ retSteps' H P v := by omega
    have hnea : H ((H ^ (t + (j + 1))) v.1) ≠ a := by
      intro h
      have heq : (H ^ (t + (j + 1))) v.1 = (H ^ i) u.1 := by
        rw [ha]; simpa using congrArg (⇑H⁻¹) h
      obtain ⟨hvu, hti⟩ := inSeg_unique H P hle hi heq
      rcases hord with hne | hlt
      · exact hne hvu.symm
      · omega
    have hneb : H ((H ^ (t + (j + 1))) v.1) ≠ b := by
      intro h
      have heq : (H ^ (t + (j + 1))) v.1 = (H ^ j) v.1 := by
        rw [hb]; simpa using congrArg (⇑H⁻¹) h
      have htj := (inSeg_unique H P hle hj heq).2
      omega
    simp only [G, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hnea hneb
  have hpow2 := pow_eq_of_step_agree H G ((H ^ (j + 1)) v.1) (retSteps' H P v - j) hagree2
  refine ⟨i + (retSteps' H P v - j), ?_, ?_⟩
  · have hstep : i + (retSteps' H P v - j) + 1 = (retSteps' H P v - j) + (i + 1) := by omega
    rw [hstep, pow_add, Equiv.Perm.mul_apply, hbridge, hpow2 _ le_rfl,
      ← Equiv.Perm.mul_apply, ← pow_add]
    have hsum : retSteps' H P v - j + (j + 1) = retSteps' H P v + 1 := by omega
    rw [hsum]
    rfl
  · intro m hm
    by_cases hmi : m < i
    · rw [hpow1 (m + 1) (Nat.succ_le_of_lt hmi)]
      exact retSteps'_min H P u (lt_of_lt_of_le hmi hi)
    · have hge : i ≤ m := not_lt.mp hmi
      let t := m - i
      have ht : t < retSteps' H P v - j := by omega
      have hmeq : m + 1 = t + (i + 1) := by omega
      rw [hmeq, pow_add, Equiv.Perm.mul_apply, hbridge, hpow2 t (le_of_lt ht),
        ← Equiv.Perm.mul_apply, ← pow_add]
      have hteq : t + (j + 1) = (t + j) + 1 := by omega
      rw [hteq]
      exact retSteps'_min H P v (by omega)

lemma firstReturn_swap_detour (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (a b : α) {u : {a // P a}} {i : ℕ}
    (hi : i ≤ retSteps' H P u) (ha : (H ^ i) u.1 = H⁻¹ a)
    (hb : ¬ ∃ x : {a // P a}, inSeg H P x (H⁻¹ b)) :
    firstReturn (Equiv.swap a b * H) P u = firstReturn H P u := by
  let G := Equiv.swap a b * H
  rw [firstReturn_eq_iff]
  have hagree1 : ∀ m < i, G ((H ^ m) u.1) = H ((H ^ m) u.1) := by
    intro m hm
    have hmle : m ≤ retSteps' H P u := le_trans (le_of_lt hm) hi
    have hnea : H ((H ^ m) u.1) ≠ a := by
      intro h
      have heq : (H ^ m) u.1 = (H ^ i) u.1 := by
        rw [ha]; simpa using congrArg (⇑H⁻¹) h
      exact ne_of_lt hm (inSeg_unique H P hmle hi heq).2
    have hneb : H ((H ^ m) u.1) ≠ b := by
      intro h
      apply hb
      refine ⟨u, m, hmle, ?_⟩
      simpa using congrArg (⇑H⁻¹) h
    simp only [G, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hnea hneb
  have hpow1 := pow_eq_of_step_agree H G u.1 i hagree1
  have hstep1 : (G ^ (i + 1)) u.1 = b := by
    rw [pow_succ_apply, hpow1 i le_rfl, ha]
    simp [G]
  have hret_b : ∃ s : ℕ, (H ^ s) b = H⁻¹ b := by
    have hpos : 0 < orderOf H := orderOf_pos H
    refine ⟨orderOf H - 1, ?_⟩
    have h1 : (H ^ (orderOf H - 1)) b = (H ^ orderOf H) (H⁻¹ b) := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_add, pow_one, Equiv.Perm.mul_apply]
      rw [perm_apply_inv_self]
    rw [h1, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  let s := Nat.find hret_b
  have hs_spec : (H ^ s) b = H⁻¹ b := Nat.find_spec hret_b
  have hs_min : ∀ k < s, (H ^ k) b ≠ H⁻¹ b := fun k hk => Nat.find_min hret_b hk
  have hb_no_seg : ¬ ∃ x : {a // P a}, inSeg H P x b := by
    have hb1 : b = (H ^ 1) (H⁻¹ b) := by simp
    rw [hb1]
    exact not_inSeg_pow_of_not_inSeg H P hb 1
  have hagree2 : ∀ k < s, G ((H ^ k) b) = H ((H ^ k) b) := by
    intro k hk
    have hnea : H ((H ^ k) b) ≠ a := by
      intro h
      have heq : (H ^ k) b = H⁻¹ a := by simpa using congrArg (⇑H⁻¹) h
      exact not_inSeg_pow_of_not_inSeg H P hb_no_seg k ⟨u, i, hi, ha.trans heq.symm⟩
    have hneb : H ((H ^ k) b) ≠ b := by
      intro h
      exact hs_min k hk (by simpa using congrArg (⇑H⁻¹) h)
    simp only [G, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hnea hneb
  have hpow2 := pow_eq_of_step_agree H G b s hagree2
  have hstep2 : (G ^ (s + 1)) b = (H ^ (i + 1)) u.1 := by
    rw [pow_succ_apply, hpow2 s le_rfl, hs_spec]
    simp only [G, Equiv.Perm.mul_apply, perm_apply_inv_self, Equiv.swap_apply_right]
    rw [pow_succ_apply, ha, perm_apply_inv_self]
  have hagree3 : ∀ t < retSteps' H P u - i,
      G ((H ^ t) ((H ^ (i + 1)) u.1)) = H ((H ^ t) ((H ^ (i + 1)) u.1)) := by
    intro t ht
    have hcomb : (H ^ t) ((H ^ (i + 1)) u.1) = (H ^ (t + (i + 1))) u.1 := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
    rw [hcomb]
    have hle : t + (i + 1) ≤ retSteps' H P u := by omega
    have hnea : H ((H ^ (t + (i + 1))) u.1) ≠ a := by
      intro h
      have heq : (H ^ (t + (i + 1))) u.1 = (H ^ i) u.1 := by
        rw [ha]; simpa using congrArg (⇑H⁻¹) h
      have hti := (inSeg_unique H P hle hi heq).2
      omega
    have hneb : H ((H ^ (t + (i + 1))) u.1) ≠ b := by
      intro h
      apply hb
      refine ⟨u, t + (i + 1), hle, ?_⟩
      simpa using congrArg (⇑H⁻¹) h
    simp only [G, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hnea hneb
  have hpow3 := pow_eq_of_step_agree H G ((H ^ (i + 1)) u.1) (retSteps' H P u - i) hagree3
  refine ⟨retSteps' H P u + s + 1, ?_, ?_⟩
  · have htot : retSteps' H P u + s + 1 + 1 =
        (retSteps' H P u - i) + ((s + 1) + (i + 1)) := by omega
    rw [htot, pow_add, Equiv.Perm.mul_apply, pow_add, Equiv.Perm.mul_apply,
      hstep1, hstep2, hpow3 _ le_rfl, ← Equiv.Perm.mul_apply, ← pow_add]
    have hsum : retSteps' H P u - i + (i + 1) = retSteps' H P u + 1 := by omega
    rw [hsum]
    rfl
  · intro m hm
    by_cases h1 : m < i
    · rw [hpow1 (m + 1) (Nat.succ_le_of_lt h1)]
      exact retSteps'_min H P u (lt_of_lt_of_le h1 hi)
    · by_cases h2 : m ≤ i + s
      · let k := m - i
        have hks : k ≤ s := by omega
        have hmeq : m + 1 = k + (i + 1) := by omega
        rw [hmeq, pow_add, Equiv.Perm.mul_apply, hstep1, hpow2 k hks]
        exact not_P_of_not_inSeg H P hb_no_seg k
      · let t := m - (i + s + 1)
        have ht : t < retSteps' H P u - i := by omega
        have hmeq : m + 1 = t + ((s + 1) + (i + 1)) := by omega
        rw [hmeq, pow_add, Equiv.Perm.mul_apply, pow_add, Equiv.Perm.mul_apply,
          hstep1, hstep2, hpow3 t (le_of_lt ht), ← Equiv.Perm.mul_apply, ← pow_add]
        have hteq : t + (i + 1) = (t + i) + 1 := by omega
        rw [hteq]
        exact retSteps'_min H P u (by omega)

lemma firstReturn_swap_mul (H : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (a b : α) :
    firstReturn (Equiv.swap a b * H) P = firstReturn H P ∨
      ∃ u v : {a // P a}, firstReturn (Equiv.swap a b * H) P = firstReturn H P * Equiv.swap u v := by
  by_cases hab : a = b
  · subst hab
    left
    rw [Equiv.swap_self]
    rfl
  · by_cases ha : ∃ u : {a // P a}, inSeg H P u (H⁻¹ a)
    · by_cases hb : ∃ v : {a // P a}, inSeg H P v (H⁻¹ b)
      · obtain ⟨u, i, hi, hui⟩ := ha
        obtain ⟨v, j, hj, hvj⟩ := hb
        by_cases huv : u = v
        · subst huv
          left
          have hij : i ≠ j := fun h =>
            hab (H⁻¹.injective (hui.symm.trans (h ▸ hvj)))
          ext x
          by_cases hxu : x = u
          · subst hxu
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact congrArg Subtype.val
                (firstReturn_swap_bridge H P a b hi hj hui hvj (Or.inr hlt))
            · rw [Equiv.swap_comm]
              exact congrArg Subtype.val
                (firstReturn_swap_bridge H P b a hj hi hvj hui (Or.inr hgt))
          · have hna : ¬ inSeg H P x (H⁻¹ a) := by
              rintro ⟨m, hm, hmx⟩
              exact hxu (inSeg_unique H P hm hi (hmx.trans hui.symm)).1
            have hnb : ¬ inSeg H P x (H⁻¹ b) := by
              rintro ⟨m, hm, hmx⟩
              exact hxu (inSeg_unique H P hm hj (hmx.trans hvj.symm)).1
            exact congrArg Subtype.val (firstReturn_swap_untouched H P a b x hna hnb)
        · right
          refine ⟨u, v, ?_⟩
          ext x
          by_cases hxu : x = u
          · subst hxu
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
            exact congrArg Subtype.val
              (firstReturn_swap_bridge H P a b hi hj hui hvj (Or.inl huv))
          · by_cases hxv : x = v
            · subst hxv
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
              rw [Equiv.swap_comm]
              exact congrArg Subtype.val
                (firstReturn_swap_bridge H P b a hj hi hvj hui (Or.inl (Ne.symm huv)))
            · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv]
              have hna : ¬ inSeg H P x (H⁻¹ a) := by
                rintro ⟨m, hm, hmx⟩
                exact hxu (inSeg_unique H P hm hi (hmx.trans hui.symm)).1
              have hnb : ¬ inSeg H P x (H⁻¹ b) := by
                rintro ⟨m, hm, hmx⟩
                exact hxv (inSeg_unique H P hm hj (hmx.trans hvj.symm)).1
              exact congrArg Subtype.val (firstReturn_swap_untouched H P a b x hna hnb)
      · obtain ⟨u, i, hi, hui⟩ := ha
        left
        ext x
        by_cases hxu : x = u
        · subst hxu
          exact congrArg Subtype.val (firstReturn_swap_detour H P a b hi hui hb)
        · have hna : ¬ inSeg H P x (H⁻¹ a) := by
            rintro ⟨m, hm, hmx⟩
            exact hxu (inSeg_unique H P hm hi (hmx.trans hui.symm)).1
          have hnb : ¬ inSeg H P x (H⁻¹ b) := fun h => hb ⟨x, h⟩
          exact congrArg Subtype.val (firstReturn_swap_untouched H P a b x hna hnb)
    · by_cases hb : ∃ v : {a // P a}, inSeg H P v (H⁻¹ b)
      · obtain ⟨v, j, hj, hvj⟩ := hb
        left
        rw [Equiv.swap_comm]
        ext x
        by_cases hxv : x = v
        · subst hxv
          exact congrArg Subtype.val (firstReturn_swap_detour H P b a hj hvj ha)
        · have hnb : ¬ inSeg H P x (H⁻¹ b) := by
            rintro ⟨m, hm, hmx⟩
            exact hxv (inSeg_unique H P hm hj (hmx.trans hvj.symm)).1
          have hna : ¬ inSeg H P x (H⁻¹ a) := fun h => ha ⟨x, h⟩
          exact congrArg Subtype.val (firstReturn_swap_untouched H P b a x hnb hna)
      · left
        ext x
        exact congrArg Subtype.val
          (firstReturn_swap_untouched H P a b x (fun h => ha ⟨x, h⟩) (fun h => hb ⟨x, h⟩))

lemma exists_swaps_firstReturn (P : α → Prop) [DecidablePred P] (p : List (α × α)) :
    ∃ q : List ({a // P a} × {a // P a}),
      q.length ≤ p.length ∧ permOfSwaps q = firstReturn (permOfSwaps p) P := by
  induction p with
  | nil =>
    exact ⟨[], le_rfl, (firstReturn_one P).symm⟩
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨q, hq, hperm⟩ := ih
    rcases firstReturn_swap_mul (permOfSwaps xs) P a b with heq | ⟨u, v, heq⟩
    · refine ⟨q, Nat.le_succ_of_le hq, ?_⟩
      simpa [permOfSwaps, heq] using hperm
    · refine ⟨q ++ [(u, v)], by simpa using Nat.succ_le_succ hq, ?_⟩
      rw [permOfSwaps_append, hperm]
      simp [permOfSwaps, heq]

end FirstReturn

/-! #### Extracting a swap sequence on `Fin n` from `Exec (padded s t) p = Prod.fst` -/

def isActive {n m : ℕ} (t : Fin n → Fin m) : Cell n m → Prop
  | (c, Sum.inl i) => t i = c
  | (_, Sum.inr _) => False

instance instDecidablePredIsActive {n m : ℕ} (t : Fin n → Fin m) :
    DecidablePred (isActive t)
  | (c, Sum.inl i) => inferInstanceAs (Decidable (t i = c))
  | (_, Sum.inr _) => isFalse id

def activeEquiv {n m : ℕ} (t : Fin n → Fin m) : Fin n ≃ {x : Cell n m // isActive t x} where
  toFun i := ⟨(t i, Sum.inl i), rfl⟩
  invFun x := match x with
    | ⟨(_, Sum.inl i), _⟩ => i
    | ⟨(_, Sum.inr _), h⟩ => False.elim h
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨c, i | j⟩, h⟩
    · apply Subtype.ext
      dsimp only [isActive] at h
      simp [h]
    · exact False.elim h

lemma padded_eq_fst_of_not_isActive {n m : ℕ} (s t : Fin n → Fin m)
    {x : Cell n m} (hx : ¬ isActive t x) :
    padded s t x = x.1 := by
  rcases x with ⟨c, i | j⟩
  · simp [isActive] at hx
    simp [padded, hx]
  · rfl

lemma permOfSwaps_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (q : List (β × β)) :
    permOfSwaps (q.map fun xy => (e.symm xy.1, e.symm xy.2)) =
      e.symm.permCongr (permOfSwaps q) := by
  induction q with
  | nil =>
    ext a
    simp [permOfSwaps]
  | cons xy qs ih =>
    rcases xy with ⟨x, y⟩
    ext a
    simp only [List.map_cons, permOfSwaps, ih, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.swap_apply_def]
    split_ifs <;> simp_all

lemma within_of_exec_padded_eq_fst {n m : ℕ} (s t : Fin n → Fin m)
    (p : List (Cell n m × Cell n m)) (k : ℕ) (hpk : p.length ≤ k)
    (he : Exec (padded s t) p = fun x : Cell n m => x.1) :
    Within s t k := by
  let G : Equiv.Perm (Cell n m) := permOfSwaps p
  have hG : ∀ x : Cell n m, padded s t (G x) = x.1 := by
    intro x
    have := congrFun he x
    simpa [G, exec_eq_comp_permOfSwaps] using this
  obtain ⟨q, hq, hperm⟩ := exists_swaps_firstReturn (isActive t) p
  let e := activeEquiv t
  let q' : List (Fin n × Fin n) := q.map fun xy => (e.symm xy.1, e.symm xy.2)
  refine ⟨q', by simpa [q'] using le_trans hq hpk, ?_⟩
  rw [exec_eq_comp_permOfSwaps, permOfSwaps_map_equiv, hperm]
  funext i
  let x₀ : {x : Cell n m // isActive t x} := e i
  let r := retSteps' G (isActive t) x₀
  have hrow_stay : ∀ j ≤ r, ((G ^ j) x₀.1).1 = t i := by
    intro j hj
    induction j with
    | zero =>
      simp [x₀, e, activeEquiv]
    | succ j ih =>
      have hnot : ¬ isActive t ((G ^ (j + 1)) x₀.1) :=
        retSteps'_min G (isActive t) x₀ (Nat.lt_of_succ_le hj)
      rw [← padded_eq_fst_of_not_isActive s t hnot, pow_succ_apply, hG, ih (Nat.le_of_succ_le hj)]
  have hfinal : padded s t ((G ^ (r + 1)) x₀.1) = t i := by
    rw [pow_succ_apply, hG, hrow_stay r le_rfl]
  let y : {x : Cell n m // isActive t x} := firstReturn G (isActive t) x₀
  have hy_val : y.1 = (G ^ (r + 1)) x₀.1 := rfl
  have hsy : padded s t y.1 = s (e.symm y) := by
    rcases y with ⟨⟨c, l | j⟩, hy⟩
    · dsimp only [isActive] at hy
      simp [e, activeEquiv, padded, hy]
    · exact False.elim hy
  change s (e.symm (firstReturn G (isActive t) (e i))) = t i
  rw [← hsy, hy_val, hfinal]

lemma part2 {n m : ℕ} (s t : Fin n → Fin m) (hπ : ∃ π : Equiv.Perm (Fin n), s = t ∘ π)
    (k : ℕ) (hk : k ≤ n) :
    Fintype.card (Cell n m) = m * (3 * n + 1) ∧
      ((∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
          RowGrouped (cellRank n) (Exec (padded s t) p)) ↔ Within s t k) := by
  refine ⟨?_, ?_⟩
  · simp only [Cell, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  · constructor
    · rintro ⟨p, hpk, hgrp⟩
      obtain ⟨π, hπ⟩ := hπ
      have hfst := exec_padded_eq_fst_of_rowGrouped s t π hπ p (le_trans hpk hk) hgrp
      exact within_of_exec_padded_eq_fst s t p k hpk hfst
    · rintro ⟨p, hpk, he⟩
      refine ⟨p.map fun ab => (liftCell t ab.1, liftCell t ab.2), by simpa using hpk, ?_⟩
      rw [exec_padded_map_lift, he]
      exact rowGrouped_padded_self t

end OMA.P_mo_358849

theorem OMA.solution : type_of% @OMA.S_mo_358849.main :=
  ⟨fun w => OMA.P_mo_358849.minimum_isLeast w,
    fun s t hπ k hk => OMA.P_mo_358849.part2 s t hπ k hk⟩
