import OMAStatements.S_oeis_a233165
import Mathlib

/-!
# Proof of OEIS A233165

Credit: @VestigeClub
-/

namespace OMA.P_oeis_a233165

open OMA.S_oeis_a233165 PowerSeries Finset

/-- Pair index `min(v, 7 - v) ∈ Fin 4` of a color `v ∈ Fin 8`. -/
def pairOf (v : Fin 8) : Fin 4 :=
  ⟨min v.val (7 - v.val), by omega⟩

/-- Sign bit of `v ∈ Fin 8`: `false` for `0..3`, `true` for `4..7`. -/
def signOf (v : Fin 8) : Bool :=
  decide (4 ≤ v.val)

/-- Inverse of `(pairOf, signOf)`. -/
def ofPairSign (p : Fin 4) (s : Bool) : Fin 8 :=
  if s then ⟨7 - p.val, by omega⟩ else ⟨p.val, by omega⟩

lemma pairOf_ofPairSign (p : Fin 4) (s : Bool) : pairOf (ofPairSign p s) = p := by
  fin_cases p <;> cases s <;> decide

lemma signOf_ofPairSign (p : Fin 4) (s : Bool) : signOf (ofPairSign p s) = s := by
  fin_cases p <;> cases s <;> decide

lemma ofPairSign_pairOf_signOf (v : Fin 8) : ofPairSign (pairOf v) (signOf v) = v := by
  fin_cases v <;> decide

lemma clash_iff_pairOf (u v : Fin 8) : clash u v ↔ pairOf u = pairOf v := by
  unfold clash pairOf
  fin_cases u <;> fin_cases v <;> decide

/-! ### Part 1: 1D count for `n = 1` (`1 × k` arrays) -/

def valid1D {m : ℕ} (w : Fin m → Fin 8) : Prop :=
  (∀ i₁ i₂ : Fin m, i₂.val = i₁.val + 1 → ¬ clash (w i₁) (w i₂)) ∧
  (∀ i : Fin m, i.val = 0 → w i = 0) ∧
  (∀ i : Fin m, (w i = 2 ∨ w i = 3 ∨ w i = 4 ∨ w i = 5 ∨ w i = 6) →
    ∃ i' : Fin m, i'.val < i.val ∧ w i' = 1) ∧
  (∀ i : Fin m, (w i = 3 ∨ w i = 4 ∨ w i = 5) →
    ∃ i' : Fin m, i'.val < i.val ∧ w i' = 2) ∧
  (∀ i : Fin m, w i = 4 →
    ∃ i' : Fin m, i'.val < i.val ∧ w i' = 3)

instance {m : ℕ} (w : Fin m → Fin 8) : Decidable (valid1D w) := by
  unfold valid1D; infer_instance

lemma card_1xk_eq_valid1D (k : ℕ) :
    ((Finset.univ : Finset (Fin 1 → Fin k → Fin 8)).filter
      (fun x => noClash x ∧ topLeftZero x ∧ oneBefore x ∧ twoBefore x ∧ threeBefore x)).card =
      ((Finset.univ : Finset (Fin k → Fin 8)).filter valid1D).card := by
  refine Finset.card_bij (fun x _ j => x 0 j) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨⟨hh, _, _, _⟩, h0, h1, h2, h3⟩
    refine ⟨fun j₁ j₂ h => hh 0 j₁ j₂ h, fun j hj => h0 0 j rfl hj, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i', j', hlt, hx1⟩ := h1 0 j hj
      have hi' : i' = 0 := Subsingleton.elim i' 0
      subst hi'
      rcases hlt with hlt | ⟨_, hlt⟩
      · omega
      · exact ⟨j', hlt, hx1⟩
    · intro j hj
      obtain ⟨i', j', hlt, hx2⟩ := h2 0 j hj
      have hi' : i' = 0 := Subsingleton.elim i' 0
      subst hi'
      rcases hlt with hlt | ⟨_, hlt⟩
      · omega
      · exact ⟨j', hlt, hx2⟩
    · intro j hj
      obtain ⟨i', j', hlt, hx3⟩ := h3 0 j hj
      have hi' : i' = 0 := Subsingleton.elim i' 0
      subst hi'
      rcases hlt with hlt | ⟨_, hlt⟩
      · omega
      · exact ⟨j', hlt, hx3⟩
  · intro x₁ _ x₂ _ h
    funext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact congrFun h j
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨fun _ j => w j, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    rcases hw with ⟨hh, h0, h1, h2, h3⟩
    refine ⟨⟨fun _ j₁ j₂ h => hh j₁ j₂ h, ?_, ?_, ?_⟩,
      fun _ j _ hj => h0 j hj, ?_, ?_, ?_⟩
    · intro i₁ i₂ _ h; omega
    · intro i₁ i₂ _ _ h _; omega
    · intro i₁ i₂ _ _ h _; omega
    · intro i j hj
      obtain ⟨j', hlt, hw1⟩ := h1 j hj
      exact ⟨i, j', Or.inr ⟨rfl, hlt⟩, hw1⟩
    · intro i j hj
      obtain ⟨j', hlt, hw2⟩ := h2 j hj
      exact ⟨i, j', Or.inr ⟨rfl, hlt⟩, hw2⟩
    · intro i j hj
      obtain ⟨j', hlt, hw3⟩ := h3 j hj
      exact ⟨i, j', Or.inr ⟨rfl, hlt⟩, hw3⟩

lemma a_one_eq_card_valid1D :
    a 1 = ((Finset.univ : Finset (Fin 5 → Fin 8)).filter valid1D).card :=
  card_1xk_eq_valid1D 5

def stateOf {m : ℕ} (w : Fin m → Fin 8) : Fin 4 :=
  if ∃ i, w i = 3 then 3
  else if ∃ i, w i = 2 then 2
  else if ∃ i, w i = 1 then 1
  else 0

def okNext (s : Fin 4) (v : Fin 8) : Prop :=
  (s.val = 0 ∧ (v = 0 ∨ v = 1 ∨ v = 7)) ∨
  (s.val = 1 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 6 ∨ v = 7)) ∨
  (s.val = 2 ∧ v ≠ 4) ∨
  s.val = 3

instance (s : Fin 4) (v : Fin 8) : Decidable (okNext s v) := by
  unfold okNext; infer_instance

def nextState (s : Fin 4) (v : Fin 8) : Fin 4 :=
  match s with
  | ⟨0, _⟩ => if v = 1 then 1 else 0
  | ⟨1, _⟩ => if v = 2 then 2 else 1
  | ⟨2, _⟩ => if v = 3 then 3 else 2
  | ⟨3, _⟩ => 3

def S1D (m : ℕ) (s : Fin 4) : Finset (Fin m → Fin 8) :=
  Finset.univ.filter (fun w => valid1D w ∧ stateOf w = s)

lemma card_valid1D_eq_sum (m : ℕ) :
    ((Finset.univ : Finset (Fin m → Fin 8)).filter valid1D).card =
      (S1D m 0).card + (S1D m 1).card + (S1D m 2).card + (S1D m 3).card := by
  have hpart : (Finset.univ : Finset (Fin m → Fin 8)).filter valid1D =
      (Finset.univ : Finset (Fin 4)).biUnion (S1D m) := by
    ext w; simp [S1D, mem_biUnion]
  rw [hpart, Finset.card_biUnion]
  · simp [Fin.sum_univ_four, add_assoc]
  · intro s₁ _ s₂ _ hne
    change Disjoint (S1D m s₁) (S1D m s₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [S1D, mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)

lemma pairOf_le_stateOf {m : ℕ} {w : Fin m → Fin 8} (hw : valid1D w) (i : Fin m) :
    (pairOf (w i)).val ≤ (stateOf w).val := by
  unfold stateOf
  split_ifs with h3 h2 h1
  · exact Nat.le_of_lt_succ (pairOf (w i)).isLt
  · by_contra hgt
    have h4 : w i = 3 ∨ w i = 4 := by
      have hp : (pairOf (w i)).val = 3 := by omega
      generalize hwi : w i = c at hp ⊢
      unfold pairOf at hp
      fin_cases c <;> simp_all
    rcases h4 with hwi | hwi
    · exact h3 ⟨i, hwi⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.2.2 i hwi
      exact h3 ⟨i', hi'⟩
  · by_contra hgt
    have h4 : w i = 2 ∨ w i = 3 ∨ w i = 4 ∨ w i = 5 := by
      have hp : (pairOf (w i)).val ≥ 2 := by omega
      generalize hwi : w i = c at hp ⊢
      unfold pairOf at hp
      fin_cases c <;> simp_all
    rcases h4 with hwi | hwi | hwi | hwi
    · exact h2 ⟨i, hwi⟩
    · exact h3 ⟨i, hwi⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.2.2 i hwi
      exact h3 ⟨i', hi'⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.2.1 i (Or.inr (Or.inr hwi))
      exact h2 ⟨i', hi'⟩
  · by_contra hgt
    have h4 : w i = 1 ∨ w i = 2 ∨ w i = 3 ∨ w i = 4 ∨ w i = 5 ∨ w i = 6 := by
      have hp : (pairOf (w i)).val ≥ 1 := by omega
      generalize hwi : w i = c at hp ⊢
      unfold pairOf at hp
      fin_cases c <;> simp_all
    rcases h4 with hwi | hwi
    · exact h1 ⟨i, hwi⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.1 i hwi
      exact h1 ⟨i', hi'⟩

lemma valid1D_snoc_iff {m : ℕ} (u : Fin (m + 1) → Fin 8) (v : Fin 8) :
    valid1D (Fin.snoc u v) ↔ valid1D u ∧ ¬ clash (u (Fin.last m)) v ∧ okNext (stateOf u) v := by
  have hcast : ∀ j : Fin (m + 1), Fin.snoc (α := fun _ => Fin 8) u v j.castSucc = u j :=
    fun j => by simp [Fin.snoc_castSucc]
  have hlast : Fin.snoc (α := fun _ => Fin 8) u v (Fin.last (m + 1)) = v := by
    simp [Fin.snoc_last]
  constructor
  · intro h
    rcases h with ⟨hv, h0, h1, h2, h3⟩
    have hu : valid1D u := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i₁ i₂ hstep
        simpa [hcast] using hv i₁.castSucc i₂.castSucc (by simpa using hstep)
      · intro i hi
        simpa [hcast] using h0 i.castSucc (by simpa using hi)
      · intro i hi
        obtain ⟨i', hlt, hi'⟩ := h1 i.castSucc (by simpa [hcast] using hi)
        have hi'lt : i'.val < m + 1 := lt_trans hlt i.isLt
        refine ⟨⟨i'.val, hi'lt⟩, hlt, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]; exact hi'
      · intro i hi
        obtain ⟨i', hlt, hi'⟩ := h2 i.castSucc (by simpa [hcast] using hi)
        have hi'lt : i'.val < m + 1 := lt_trans hlt i.isLt
        refine ⟨⟨i'.val, hi'lt⟩, hlt, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]; exact hi'
      · intro i hi
        obtain ⟨i', hlt, hi'⟩ := h3 i.castSucc (by simpa [hcast] using hi)
        have hi'lt : i'.val < m + 1 := lt_trans hlt i.isLt
        refine ⟨⟨i'.val, hi'lt⟩, hlt, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]; exact hi'
    refine ⟨hu, ?_, ?_⟩
    · have := hv (Fin.last m).castSucc (Fin.last (m + 1)) (by simp [Fin.last])
      simpa [hcast, hlast] using this
    · have h1last : (v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → ∃ i : Fin (m + 1), u i = 1 := by
        intro hvv
        obtain ⟨i', hlt, hi'⟩ := h1 (Fin.last (m + 1)) (by simpa [hlast] using hvv)
        have hi'lt : i'.val < m + 1 := by simpa [Fin.last] using hlt
        refine ⟨⟨i'.val, hi'lt⟩, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]; exact hi'
      have h2last : (v = 3 ∨ v = 4 ∨ v = 5) → ∃ i : Fin (m + 1), u i = 2 := by
        intro hvv
        obtain ⟨i', hlt, hi'⟩ := h2 (Fin.last (m + 1)) (by simpa [hlast] using hvv)
        have hi'lt : i'.val < m + 1 := by simpa [Fin.last] using hlt
        refine ⟨⟨i'.val, hi'lt⟩, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]; exact hi'
      have h3last : v = 4 → ∃ i : Fin (m + 1), u i = 3 := by
        intro hvv
        obtain ⟨i', hlt, hi'⟩ := h3 (Fin.last (m + 1)) (by simpa [hlast] using hvv)
        have hi'lt : i'.val < m + 1 := by simpa [Fin.last] using hlt
        refine ⟨⟨i'.val, hi'lt⟩, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]; exact hi'
      unfold stateOf
      split_ifs with hs3 hs2 hs1
      · simp [okNext]
      · simp only [okNext, Fin.val_two, OfNat.ofNat_ne_zero, false_and, Nat.reduceEqDiff, or_false,
          true_and, false_or]
        intro hv4; exact hs3 (h3last hv4)
      · simp only [okNext, Fin.val_one, one_ne_zero, false_and, true_and, Nat.reduceEqDiff,
          or_false, false_or]
        fin_cases v <;> simp_all
      · simp only [okNext, Fin.val_zero, true_and, Nat.zero_ne_one, false_and, Nat.reduceEqDiff,
          or_false]
        fin_cases v <;> simp_all
  · rintro ⟨hu, hnc, hok⟩
    rcases hu with ⟨hv, h0, h1, h2, h3⟩
    have has2 : (∃ i, u i = 3) → ∃ i, u i = 2 := fun ⟨i, hi⟩ =>
      let ⟨i', _, hi'⟩ := h2 i (Or.inl hi); ⟨i', hi'⟩
    have has1 : (∃ i, u i = 2) → ∃ i, u i = 1 := fun ⟨i, hi⟩ =>
      let ⟨i', _, hi'⟩ := h1 i (Or.inl hi); ⟨i', hi'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hstep
      induction i₂ using Fin.lastCases with
      | last =>
        have hi₁ : i₁ = (Fin.last m).castSucc := by ext; simp [Fin.last] at hstep ⊢; omega
        subst hi₁; simpa [hcast, hlast] using hnc
      | cast j₂ =>
        induction i₁ using Fin.lastCases with
        | last => simp [Fin.last] at hstep; omega
        | cast j₁ => simpa [hcast] using hv j₁ j₂ (by simpa using hstep)
    · intro i hi
      induction i using Fin.lastCases with
      | last => simp [Fin.last] at hi
      | cast j => simpa [hcast] using h0 j (by simpa using hi)
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        rw [hlast] at hi
        have hex1 : ∃ k : Fin (m + 1), u k = 1 := by
          unfold stateOf at hok
          split_ifs at hok with hs3 hs2 hs1
          · exact has1 (has2 hs3)
          · exact has1 hs2
          · exact hs1
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
        obtain ⟨k, hk⟩ := hex1
        exact ⟨k.castSucc, by simp [Fin.last]; omega, by simpa [hcast] using hk⟩
      | cast j =>
        rw [hcast] at hi
        obtain ⟨k, hlt, hk⟩ := h1 j hi
        exact ⟨k.castSucc, by simpa using hlt, by simpa [hcast] using hk⟩
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        rw [hlast] at hi
        have hex2 : ∃ k : Fin (m + 1), u k = 2 := by
          unfold stateOf at hok
          split_ifs at hok with hs3 hs2 hs1
          · exact has2 hs3
          · exact hs2
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
        obtain ⟨k, hk⟩ := hex2
        exact ⟨k.castSucc, by simp [Fin.last]; omega, by simpa [hcast] using hk⟩
      | cast j =>
        rw [hcast] at hi
        obtain ⟨k, hlt, hk⟩ := h2 j hi
        exact ⟨k.castSucc, by simpa using hlt, by simpa [hcast] using hk⟩
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        rw [hlast] at hi
        have hex3 : ∃ k : Fin (m + 1), u k = 3 := by
          unfold stateOf at hok
          split_ifs at hok with hs3 hs2 hs1
          · exact hs3
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
        obtain ⟨k, hk⟩ := hex3
        exact ⟨k.castSucc, by simp [Fin.last]; omega, by simpa [hcast] using hk⟩
      | cast j =>
        rw [hcast] at hi
        obtain ⟨k, hlt, hk⟩ := h3 j hi
        exact ⟨k.castSucc, by simpa using hlt, by simpa [hcast] using hk⟩

lemma stateOf_snoc {m : ℕ} {u : Fin (m + 1) → Fin 8} {v : Fin 8}
    (hok : okNext (stateOf u) v) :
    stateOf (Fin.snoc u v) = nextState (stateOf u) v := by
  have hcast : ∀ j : Fin (m + 1), Fin.snoc (α := fun _ => Fin 8) u v j.castSucc = u j :=
    fun j => by simp [Fin.snoc_castSucc]
  have hlast : Fin.snoc (α := fun _ => Fin 8) u v (Fin.last (m + 1)) = v := by
    simp [Fin.snoc_last]
  have hex_snoc : ∀ c : Fin 8, (∃ i : Fin (m + 2), Fin.snoc (α := fun _ => Fin 8) u v i = c) ↔
      (∃ i : Fin (m + 1), u i = c) ∨ v = c := by
    intro c
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact Or.inr (by simpa [hlast] using hi)
      | cast j => exact Or.inl ⟨j, by simpa [hcast] using hi⟩
    · rintro (⟨i, hi⟩ | rfl)
      · exact ⟨i.castSucc, by simpa [hcast] using hi⟩
      · exact ⟨Fin.last (m + 1), hlast⟩
  unfold stateOf at hok ⊢
  simp only [hex_snoc]
  split_ifs at hok ⊢ with hs3 hs2 hs1 <;> unfold nextState <;> simp_all [okNext]

def transCount (s t : Fin 4) : ℕ :=
  if s.val = 0 ∧ t.val = 1 then 1
  else if s.val = 1 ∧ t.val = 1 then 2
  else if s.val = 1 ∧ t.val = 2 then 1
  else if s.val = 2 ∧ t.val = 2 then 4
  else if s.val = 2 ∧ t.val = 3 then 1
  else if s.val = 3 ∧ t.val = 3 then 6
  else 0

lemma fiber_card (s t : Fin 4) (x : Fin 8) (hx : (pairOf x).val ≤ s.val) :
    ((Finset.univ : Finset (Fin 8)).filter
      (fun v => ¬ clash x v ∧ okNext s v ∧ nextState s v = t)).card = transCount s t := by
  have hcl : ∀ v : Fin 8, ¬ clash x v ↔ pairOf v ≠ pairOf x := fun v => by
    rw [clash_iff_pairOf, ne_comm]
  have hpx : pairOf x = 0 ∨ pairOf x = 1 ∨ pairOf x = 2 ∨ pairOf x = 3 := by
    have := (pairOf x).isLt; omega
  have hfin8 : ∀ (P : Fin 8 → Prop) [DecidablePred P] (S : Finset (Fin 8)),
      (∀ v : Fin 8, P v ↔ v ∈ S) → ((Finset.univ : Finset (Fin 8)).filter P).card = S.card := by
    intro P _ S hS
    congr 1; ext v; simp [hS]
  have hval : ∀ v : Fin 8, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
    intro v; fin_cases v <;> simp
  match s with
  | ⟨0, _⟩ =>
    have hpx0 : pairOf x = 0 := by ext; simp at hx ⊢; omega
    match t with
    | ⟨1, _⟩ =>
      rw [hfin8 _ {1} (fun v => by
        rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [pairOf, okNext, nextState])]
      rfl
    | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      rw [hfin8 _ ∅ (fun v => by
        rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [pairOf, okNext, nextState])]
      rfl
  | ⟨1, _⟩ =>
    have hpx01 : pairOf x = 0 ∨ pairOf x = 1 := by
      rcases hpx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hx; simp at hx
      · rw [h] at hx; simp at hx
    match t with
    | ⟨1, _⟩ =>
      rcases hpx01 with hpx0 | hpx1
      · rw [hfin8 _ {1, 6} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 7} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
    | ⟨2, _⟩ =>
      rcases hpx01 with hpx0 | hpx1
      · rw [hfin8 _ {2} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ {2} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
    | ⟨0, _⟩ | ⟨3, _⟩ =>
      rcases hpx01 with hpx0 | hpx1
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
  | ⟨2, _⟩ =>
    have hpx012 : pairOf x = 0 ∨ pairOf x = 1 ∨ pairOf x = 2 := by
      rcases hpx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hx; simp at hx
    match t with
    | ⟨2, _⟩ =>
      rcases hpx012 with hpx0 | hpx1 | hpx2
      · rw [hfin8 _ {1, 2, 5, 6} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 2, 5, 7} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 1, 6, 7} (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
    | ⟨3, _⟩ =>
      rcases hpx012 with hpx0 | hpx1 | hpx2
      · rw [hfin8 _ {3} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ {3} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ {3} (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      rcases hpx012 with hpx0 | hpx1 | hpx2
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
  | ⟨3, _⟩ =>
    match t with
    | ⟨3, _⟩ =>
      rcases hpx with hpx0 | hpx1 | hpx2 | hpx3
      · rw [hfin8 _ {1, 2, 3, 4, 5, 6} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 2, 3, 4, 5, 7} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 1, 3, 4, 6, 7} (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 1, 2, 5, 6, 7} (fun v => by
          rw [hcl, hpx3]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      rw [hfin8 _ ∅ (fun v => by
        rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [okNext, nextState])]
      rfl

lemma card_S1D_succ (m : ℕ) (t : Fin 4) :
    (S1D (m + 2) t).card =
      ∑ s : Fin 4, (S1D (m + 1) s).card * transCount s t := by
  let P := (Finset.univ : Finset (Fin 4)).sigma (fun s =>
    (S1D (m + 1) s).sigma (fun u =>
      (Finset.univ : Finset (Fin 8)).filter
        (fun v => ¬ clash (u (Fin.last m)) v ∧ okNext s v ∧ nextState s v = t)))
  have hcard : (S1D (m + 2) t).card = P.card := by
    refine Finset.card_bij
      (fun w _ => ⟨stateOf (Fin.init w), ⟨Fin.init w, w (Fin.last (m + 1))⟩⟩)
      ?_ ?_ ?_
    · intro w hw
      simp only [S1D, mem_filter, mem_univ, true_and] at hw
      have hsnoc : Fin.snoc (Fin.init w) (w (Fin.last (m + 1))) = w := Fin.snoc_init_self w
      have hval : valid1D (Fin.snoc (Fin.init w) (w (Fin.last (m + 1)))) := by rw [hsnoc]; exact hw.1
      obtain ⟨hu, hnc, hok⟩ := (valid1D_snoc_iff _ _).mp hval
      have hst : nextState (stateOf (Fin.init w)) (w (Fin.last (m + 1))) = t := by
        rw [← stateOf_snoc hok, hsnoc, hw.2]
      simp [P, S1D, hu, hnc, hok, hst]
    · intro w₁ _ w₂ _ h
      have h1 : Fin.init w₁ = Fin.init w₂ := congrArg (fun p => p.2.1) h
      have h2 : w₁ (Fin.last (m + 1)) = w₂ (Fin.last (m + 1)) := congrArg (fun p => p.2.2) h
      rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, h1, h2]
    · intro p hp
      rcases p with ⟨s, u, v⟩
      simp only [P, mem_sigma, mem_univ, S1D, mem_filter, true_and] at hp
      rcases hp with ⟨⟨hu, rfl⟩, hnc, hok, hst⟩
      refine ⟨Fin.snoc u v, ?_, ?_⟩
      · simp only [S1D, mem_filter, mem_univ, true_and]
        exact ⟨(valid1D_snoc_iff u v).mpr ⟨hu, hnc, hok⟩, by rw [stateOf_snoc hok, hst]⟩
      · simp [Fin.init_snoc, Fin.snoc_last]
  rw [hcard]
  simp only [P, Finset.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro s _
  have hsum : ∑ u ∈ S1D (m + 1) s,
      ((Finset.univ : Finset (Fin 8)).filter
        (fun v => ¬ clash (u (Fin.last m)) v ∧ okNext s v ∧ nextState s v = t)).card =
      ∑ _u ∈ S1D (m + 1) s, transCount s t := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    simp only [S1D, mem_filter, mem_univ, true_and] at hu
    have hle : (pairOf (u (Fin.last m))).val ≤ s.val := by
      rw [← hu.2]; exact pairOf_le_stateOf hu.1 (Fin.last m)
    exact fiber_card s t (u (Fin.last m)) hle
  rw [hsum, Finset.sum_const, smul_eq_mul]

lemma S1D_one_cards :
    (S1D 1 0).card = 1 ∧ (S1D 1 1).card = 0 ∧ (S1D 1 2).card = 0 ∧ (S1D 1 3).card = 0 := by
  have hvalid : ∀ w : Fin 1 → Fin 8, valid1D w ↔ w = fun _ => 0 := by
    intro w
    constructor
    · intro hw
      funext i
      exact hw.2.1 i (by omega)
    · rintro rfl
      refine ⟨?_, fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro i₁ i₂ h; omega
      · intro _ h; simp at h
      · intro _ h; simp at h
      · intro _ h; simp at h
  have hst0 : stateOf (fun _ : Fin 1 => (0 : Fin 8)) = 0 := by unfold stateOf; simp
  have hs0 : S1D 1 0 = {fun _ => 0} := by
    ext w; simp only [S1D, mem_filter, mem_univ, true_and, mem_singleton, hvalid]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact hst0⟩⟩
  have hs1 : S1D 1 1 = ∅ := by ext w; simp [S1D, hvalid]; rintro rfl; simp [hst0]
  have hs2 : S1D 1 2 = ∅ := by ext w; simp [S1D, hvalid]; rintro rfl; simp [hst0]
  have hs3 : S1D 1 3 = ∅ := by ext w; simp [S1D, hvalid]; rintro rfl; simp [hst0]
  simp [hs0, hs1, hs2, hs3]

lemma S1D_step (m : ℕ) :
    (S1D (m + 2) 0).card = 0 ∧
    (S1D (m + 2) 1).card = (S1D (m + 1) 0).card + 2 * (S1D (m + 1) 1).card ∧
    (S1D (m + 2) 2).card = (S1D (m + 1) 1).card + 4 * (S1D (m + 1) 2).card ∧
    (S1D (m + 2) 3).card = (S1D (m + 1) 2).card + 6 * (S1D (m + 1) 3).card := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [card_S1D_succ, Fin.sum_univ_four]
    simp [transCount]
    try ring

lemma a_one : a 1 = 48 := by
  rw [a_one_eq_card_valid1D, card_valid1D_eq_sum]
  have h1 := S1D_one_cards
  have h2 := S1D_step 0
  have h3 := S1D_step 1
  have h4 := S1D_step 2
  have h5 := S1D_step 3
  dsimp only [Nat.reduceAdd] at h2 h3 h4 h5
  omega

/-! ### Part 2: General `n × k` count for `n ≥ 2, k ≥ 2` -/

/-- No-clash condition on pair grids `p : Fin n → Fin k → Fin 4`. -/
def pairNoClash {n k : ℕ} (p : Fin n → Fin k → Fin 4) : Prop :=
  (∀ i : Fin n, ∀ j₁ j₂ : Fin k, j₂.val = j₁.val + 1 → p i j₁ ≠ p i j₂) ∧
  (∀ i₁ i₂ : Fin n, ∀ j : Fin k, i₂.val = i₁.val + 1 → p i₁ j ≠ p i₂ j) ∧
  (∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin k, i₂.val = i₁.val + 1 → j₂.val = j₁.val + 1 →
    p i₁ j₁ ≠ p i₂ j₂) ∧
  (∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin k, i₂.val = i₁.val + 1 → j₁.val = j₂.val + 1 →
    p i₁ j₁ ≠ p i₂ j₂)

instance {n k : ℕ} (p : Fin n → Fin k → Fin 4) : Decidable (pairNoClash p) := by
  unfold pairNoClash; infer_instance

lemma noClash_iff_pairNoClash {n k : ℕ} (x : Fin n → Fin k → Fin 8) :
    noClash x ↔ pairNoClash (fun i j => pairOf (x i j)) := by
  unfold noClash pairNoClash
  simp only [clash_iff_pairOf]

/-- Key `Fin 4` pigeonhole lemma: if `(a,b,c,d)` and `(b,e,d,f)` are both 4 distinct elements of
`Fin 4`, then `(e, f) = (a, c)` or `(e, f) = (c, a)`. -/
lemma fin4_mem_four {a b c d x : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  have hlt : a.val < 4 ∧ b.val < 4 ∧ c.val < 4 ∧ d.val < 4 ∧ x.val < 4 :=
    ⟨a.isLt, b.isLt, c.isLt, d.isLt, x.isLt⟩
  simp only [Fin.ext_iff, ne_eq] at hab hac had hbc hbd hcd ⊢
  omega

lemma fin4_block_step {a b c d e f : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hbe : b ≠ e) (hbf : b ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    (e = a ∧ f = c) ∨ (e = c ∧ f = a) := by
  have he : e = a ∨ e = c := by
    rcases fin4_mem_four hab hac had hbc hbd hcd (x := e) with h | h | h | h
    · exact Or.inl h
    · exact absurd h.symm hbe
    · exact Or.inr h
    · exact absurd h.symm hde
  have hf : f = a ∨ f = c := by
    rcases fin4_mem_four hab hac had hbc hbd hcd (x := f) with h | h | h | h
    · exact Or.inl h
    · exact absurd h.symm hbf
    · exact Or.inr h
    · exact absurd h.symm hdf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · exact absurd rfl hef
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hef

lemma pairNoClash_horiz_step {n k : ℕ} {p : Fin n → Fin k → Fin 4} (hp : pairNoClash p)
    (i₁ i₂ : Fin n) (hi : i₂.val = i₁.val + 1)
    (j₀ j₁ j₂ : Fin k) (hj1 : j₁.val = j₀.val + 1) (hj2 : j₂.val = j₁.val + 1) :
    (p i₁ j₂ = p i₁ j₀ ∧ p i₂ j₂ = p i₂ j₀) ∨ (p i₁ j₂ = p i₂ j₀ ∧ p i₂ j₂ = p i₁ j₀) := by
  rcases hp with ⟨hh, hv, hd, ha⟩
  exact fin4_block_step
    (hh i₁ j₀ j₁ hj1) (hv i₁ i₂ j₀ hi) (hd i₁ i₂ j₀ j₁ hi hj1)
    (ha i₁ i₂ j₁ j₀ hi hj1) (hv i₁ i₂ j₁ hi) (hh i₂ j₀ j₁ hj1)
    (hh i₁ j₁ j₂ hj2) (hd i₁ i₂ j₁ j₂ hi hj2) (ha i₁ i₂ j₂ j₁ hi hj2).symm
    (hh i₂ j₁ j₂ hj2) (hv i₁ i₂ j₂ hi)

lemma pairNoClash_vert_step {n k : ℕ} {p : Fin n → Fin k → Fin 4} (hp : pairNoClash p)
    (i₀ i₁ i₂ : Fin n) (hi1 : i₁.val = i₀.val + 1) (hi2 : i₂.val = i₁.val + 1)
    (j₁ j₂ : Fin k) (hj : j₂.val = j₁.val + 1) :
    (p i₂ j₁ = p i₀ j₁ ∧ p i₂ j₂ = p i₀ j₂) ∨ (p i₂ j₁ = p i₀ j₂ ∧ p i₂ j₂ = p i₀ j₁) := by
  rcases hp with ⟨hh, hv, hd, ha⟩
  exact fin4_block_step
    (hv i₀ i₁ j₁ hi1) (hh i₀ j₁ j₂ hj) (hd i₀ i₁ j₁ j₂ hi1 hj)
    (ha i₀ i₁ j₂ j₁ hi1 hj).symm (hh i₁ j₁ j₂ hj) (hv i₀ i₁ j₂ hi1)
    (hv i₁ i₂ j₁ hi2) (hd i₁ i₂ j₁ j₂ hi2 hj) (ha i₁ i₂ j₂ j₁ hi2 hj)
    (hv i₁ i₂ j₂ hi2) (hh i₂ j₁ j₂ hj)

/-- Every row has period 2. -/
def RowPer {n k : ℕ} (p : Fin n → Fin k → Fin 4) : Prop :=
  ∀ (i : Fin n) (j : Fin k) (hj : j.val + 2 < k), p i ⟨j.val + 2, hj⟩ = p i j

instance {n k : ℕ} (p : Fin n → Fin k → Fin 4) : Decidable (RowPer p) := by
  unfold RowPer; infer_instance

/-- Every column has period 2. -/
def ColPer {n k : ℕ} (p : Fin n → Fin k → Fin 4) : Prop :=
  ∀ (i : Fin n) (j : Fin k) (hi : i.val + 2 < n), p ⟨i.val + 2, hi⟩ j = p i j

instance {n k : ℕ} (p : Fin n → Fin k → Fin 4) : Decidable (ColPer p) := by
  unfold ColPer; infer_instance

/-- Dichotomy: every valid pair grid is either row-periodic or column-periodic of period 2. -/
lemma pairNoClash_rowPer_or_colPer {n k : ℕ} {p : Fin n → Fin k → Fin 4}
    (hp : pairNoClash p) : RowPer p ∨ ColPer p := by
  by_cases hr : RowPer p
  · exact Or.inl hr
  · right
    unfold RowPer at hr
    push Not at hr
    obtain ⟨i₀, j₀, hj₀, hne₀⟩ := hr
    -- First show `p i (j₀ + 2) ≠ p i j₀` for ALL rows `i : Fin n`.
    have hstep_row : ∀ (i₁ i₂ : Fin n), i₂.val = i₁.val + 1 →
        (p i₁ ⟨j₀.val + 2, hj₀⟩ ≠ p i₁ j₀ ↔ p i₂ ⟨j₀.val + 2, hj₀⟩ ≠ p i₂ j₀) := by
      intro i₁ i₂ hi
      have hsub := pairNoClash_horiz_step hp i₁ i₂ hi j₀ ⟨j₀.val + 1, by omega⟩
        ⟨j₀.val + 2, hj₀⟩ rfl rfl
      have hv := hp.2.1 i₁ i₂ j₀ hi
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · rw [h1, h2]; constructor <;> intro _ <;> [exact hv; exact hv.symm]
    have hall_row : ∀ i : Fin n, p i ⟨j₀.val + 2, hj₀⟩ ≠ p i j₀ := by
      -- Prove for all `m < n` by distance from `i₀.val`
      have hup : ∀ d (hd : i₀.val + d < n),
          p ⟨i₀.val + d, hd⟩ ⟨j₀.val + 2, hj₀⟩ ≠ p ⟨i₀.val + d, hd⟩ j₀ := by
        intro d
        induction d with
        | zero => intro hd; simpa using hne₀
        | succ d ih =>
          intro hd
          exact (hstep_row ⟨i₀.val + d, by omega⟩ ⟨i₀.val + d + 1, hd⟩ rfl).mp (ih (by omega))
      have hdn : ∀ d (hd : d ≤ i₀.val),
          p ⟨i₀.val - d, by omega⟩ ⟨j₀.val + 2, hj₀⟩ ≠ p ⟨i₀.val - d, by omega⟩ j₀ := by
        intro d
        induction d with
        | zero => intro _; simpa using hne₀
        | succ d ih =>
          intro hd
          exact (hstep_row ⟨i₀.val - (d + 1), by omega⟩ ⟨i₀.val - d, by omega⟩
            (by dsimp; omega)).mpr (ih (by omega))
      intro i
      by_cases hle : i₀.val ≤ i.val
      · have := hup (i.val - i₀.val) (by omega)
        have heq : (⟨i₀.val + (i.val - i₀.val), by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rwa [heq] at this
      · have := hdn (i₀.val - i.val) (by omega)
        have heq : (⟨i₀.val - (i₀.val - i.val), by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rwa [heq] at this
    -- Next show `p (i + 2) j₀ = p i j₀` for all `i` with `i + 2 < n`.
    have hcol_j0 : ∀ (i : Fin n) (hi : i.val + 2 < n), p ⟨i.val + 2, hi⟩ j₀ = p i j₀ := by
      intro i hi
      let i1 : Fin n := ⟨i.val + 1, by omega⟩
      let i2 : Fin n := ⟨i.val + 2, hi⟩
      have hs1 := pairNoClash_horiz_step hp i i1 rfl j₀ ⟨j₀.val + 1, by omega⟩
        ⟨j₀.val + 2, hj₀⟩ rfl rfl
      have hs2 := pairNoClash_horiz_step hp i1 i2 rfl j₀ ⟨j₀.val + 1, by omega⟩
        ⟨j₀.val + 2, hj₀⟩ rfl rfl
      have hne_i := hall_row i
      have hne_i1 := hall_row i1
      have h1 : p i1 ⟨j₀.val + 2, hj₀⟩ = p i j₀ := by
        rcases hs1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h hne_i
        · exact h
      have h2 : p i1 ⟨j₀.val + 2, hj₀⟩ = p i2 j₀ := by
        rcases hs2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hne_i1
        · exact h
      exact h2.symm.trans h1
    -- Finally propagate `p (i + 2) j = p i j` horizontally to all `j : Fin k`.
    intro i j hi
    have hstep_col : ∀ (j₁ j₂ : Fin k), j₂.val = j₁.val + 1 →
        (p ⟨i.val + 2, hi⟩ j₁ = p i j₁ ↔ p ⟨i.val + 2, hi⟩ j₂ = p i j₂) := by
      intro j₁ j₂ hj
      have hsub := pairNoClash_vert_step hp i ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩
        rfl rfl j₁ j₂ hj
      have hh := hp.1 i j₁ j₂ hj
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · rw [h1, h2]
        constructor <;> intro h
        · exact absurd h hh.symm
        · exact absurd h hh
    have hright : ∀ d (hd : j₀.val + d < k),
        p ⟨i.val + 2, hi⟩ ⟨j₀.val + d, hd⟩ = p i ⟨j₀.val + d, hd⟩ := by
      intro d
      induction d with
      | zero => intro hd; simpa using hcol_j0 i hi
      | succ d ih =>
        intro hd
        exact (hstep_col ⟨j₀.val + d, by omega⟩ ⟨j₀.val + d + 1, hd⟩ rfl).mp (ih (by omega))
    have hleft : ∀ d (hd : d ≤ j₀.val),
        p ⟨i.val + 2, hi⟩ ⟨j₀.val - d, by omega⟩ = p i ⟨j₀.val - d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; simpa using hcol_j0 i hi
      | succ d ih =>
        intro hd
        exact (hstep_col ⟨j₀.val - (d + 1), by omega⟩ ⟨j₀.val - d, by omega⟩
          (by dsimp; omega)).mpr (ih (by omega))
    by_cases hle : j₀.val ≤ j.val
    · have := hright (j.val - j₀.val) (by omega)
      have heq : (⟨j₀.val + (j.val - j₀.val), by omega⟩ : Fin k) = j := by ext; dsimp; omega
      rwa [heq] at this
    · have := hleft (j₀.val - j.val) (by omega)
      have heq : (⟨j₀.val - (j₀.val - j.val), by omega⟩ : Fin k) = j := by ext; dsimp; omega
      rwa [heq] at this

lemma rowPer_mod2 {n k : ℕ} (hk : 2 ≤ k) {p : Fin n → Fin k → Fin 4} (hr : RowPer p)
    (i : Fin n) (j : Fin k) :
    p i j = p i ⟨j.val % 2, by omega⟩ := by
  have h : ∀ m (hm : m < k), p i ⟨m, hm⟩ = p i ⟨m % 2, by omega⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases h2 : m < 2
      · congr 1; ext; dsimp; omega
      · have hstep := hr i ⟨m - 2, by omega⟩ (by dsimp; omega)
        have heq : (⟨(m - 2) + 2, by omega⟩ : Fin k) = ⟨m, hm⟩ := by ext; dsimp; omega
        rw [heq] at hstep
        rw [hstep, ih (m - 2) (by omega) (by omega)]
        congr 1; ext; dsimp; omega
  exact h j.val j.isLt

lemma colPer_mod2 {n k : ℕ} (hn : 2 ≤ n) {p : Fin n → Fin k → Fin 4} (hc : ColPer p)
    (i : Fin n) (j : Fin k) :
    p i j = p ⟨i.val % 2, by omega⟩ j := by
  have h : ∀ m (hm : m < n), p ⟨m, hm⟩ j = p ⟨m % 2, by omega⟩ j := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases h2 : m < 2
      · congr 1; ext; dsimp; omega
      · have hstep := hc ⟨m - 2, by omega⟩ j (by dsimp; omega)
        have heq : (⟨(m - 2) + 2, by omega⟩ : Fin n) = ⟨m, hm⟩ := by ext; dsimp; omega
        rw [heq] at hstep
        rw [hstep, ih (m - 2) (by omega) (by omega)]
        congr 1; ext; dsimp; omega
  exact h i.val i.isLt

/-- Extract the permutation of `Fin 4` from the top-left `2 × 2` block of a valid pair grid. -/
noncomputable def topLeftPerm {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (p : Fin n → Fin k → Fin 4)
    (hp : pairNoClash p) : Equiv.Perm (Fin 4) := by
  let f : Fin 4 → Fin 4 := fun c =>
    match c with
    | ⟨0, _⟩ => p ⟨0, by omega⟩ ⟨0, by omega⟩
    | ⟨1, _⟩ => p ⟨0, by omega⟩ ⟨1, by omega⟩
    | ⟨2, _⟩ => p ⟨1, by omega⟩ ⟨0, by omega⟩
    | ⟨3, _⟩ => p ⟨1, by omega⟩ ⟨1, by omega⟩
  have hinj : Function.Injective f := by
    rcases hp with ⟨hh, hv, hd, ha⟩
    intro x y hxy
    have h01 := hh ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    have h02 := hv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ rfl
    have h03 := hd ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    have h12 := ha ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ rfl rfl
    have h13 := hv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ rfl
    have h23 := hh ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    fin_cases x <;> fin_cases y <;> dsimp [f] at hxy ⊢
    all_goals first | rfl | exact absurd hxy h01 | exact absurd hxy h02 | exact absurd hxy h03 |
      exact absurd hxy h12 | exact absurd hxy h13 | exact absurd hxy h23 |
      exact absurd hxy.symm h01 | exact absurd hxy.symm h02 | exact absurd hxy.symm h03 |
      exact absurd hxy.symm h12 | exact absurd hxy.symm h13 | exact absurd hxy.symm h23
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

lemma card_pairNoClash_rowPer (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
      (fun p => pairNoClash p ∧ RowPer p)).card = 24 * 2 ^ (n - 2) := by
  let build : Equiv.Perm (Fin 4) × (Fin (n - 2) → Bool) → (Fin n → Fin k → Fin 4) :=
    fun ⟨π, sw⟩ i j =>
      let swapped : Bool := if h : 2 ≤ i.val then sw ⟨i.val - 2, by omega⟩ else false
      let colBit : Bool := xor (decide (j.val % 2 = 1)) swapped
      if i.val % 2 = 0 then
        if colBit then π 1 else π 0
      else
        if colBit then π 3 else π 2
  have hbuild_ok : ∀ q, pairNoClash (build q) ∧ RowPer (build q) := by
    rintro ⟨π, sw⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j₁ j₂ hj
      dsimp [build]
      have hmod : j₂.val % 2 ≠ j₁.val % 2 := by omega
      by_cases he : i.val % 2 = 0 <;> simp only [he, ↓reduceIte]
      · cases h1 : (xor (decide (j₁.val % 2 = 1))
          (if h : 2 ≤ i.val then sw ⟨i.val - 2, by omega⟩ else false)) <;>
        cases h2 : (xor (decide (j₂.val % 2 = 1))
          (if h : 2 ≤ i.val then sw ⟨i.val - 2, by omega⟩ else false))
        all_goals simp_all [π.injective.ne_iff]
        all_goals (by_cases hs : (if h : 2 ≤ i.val then sw ⟨i.val - 2, by omega⟩ else false) = true <;>
          simp_all <;> omega)
      · cases h1 : (xor (decide (j₁.val % 2 = 1))
          (if h : 2 ≤ i.val then sw ⟨i.val - 2, by omega⟩ else false)) <;>
        cases h2 : (xor (decide (j₂.val % 2 = 1))
          (if h : 2 ≤ i.val then sw ⟨i.val - 2, by omega⟩ else false))
        all_goals simp_all [π.injective.ne_iff]
        all_goals (by_cases hs : (if h : 2 ≤ i.val then sw ⟨i.val - 2, by omega⟩ else false) = true <;>
          simp_all <;> omega)
    · intro i₁ i₂ j hi
      dsimp [build]
      have hmod : (i₁.val % 2 = 0 ∧ i₂.val % 2 ≠ 0) ∨ (i₁.val % 2 ≠ 0 ∧ i₂.val % 2 = 0) := by omega
      rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> exact π.injective.ne (by decide)
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> exact π.injective.ne (by decide)
    · intro i₁ i₂ j₁ j₂ hi _
      dsimp [build]
      have hmod : (i₁.val % 2 = 0 ∧ i₂.val % 2 ≠ 0) ∨ (i₁.val % 2 ≠ 0 ∧ i₂.val % 2 = 0) := by omega
      rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> exact π.injective.ne (by decide)
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> exact π.injective.ne (by decide)
    · intro i₁ i₂ j₁ j₂ hi _
      dsimp [build]
      have hmod : (i₁.val % 2 = 0 ∧ i₂.val % 2 ≠ 0) ∨ (i₁.val % 2 ≠ 0 ∧ i₂.val % 2 = 0) := by omega
      rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> exact π.injective.ne (by decide)
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> exact π.injective.ne (by decide)
    · intro i j hj
      dsimp [build]
      have : (j.val + 2) % 2 = j.val % 2 := by omega
      simp [this]
  have hcard : ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
      (fun p => pairNoClash p ∧ RowPer p)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin 4) × (Fin (n - 2) → Bool))).card := by
    symm
    refine Finset.card_bij (fun q _ => build q) ?_ ?_ ?_
    · intro q _; simp [hbuild_ok q]
    · intro ⟨π₁, sw₁⟩ _ ⟨π₂, sw₂⟩ _ h
      have hπ : π₁ = π₂ := by
        apply Equiv.ext; intro c
        fin_cases c
        · have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩; simpa [build] using this
        · have := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩; simpa [build] using this
        · have := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩; simpa [build] using this
        · have := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩; simpa [build] using this
      subst hπ
      congr 1
      funext m
      have hm := congrFun (congrFun h ⟨m.val + 2, by omega⟩) ⟨0, by omega⟩
      dsimp [build] at hm
      simp only [show 2 ≤ m.val + 2 by omega, ↓reduceDIte,
        show m.val + 2 - 2 = m.val by omega, show (0 : ℕ) % 2 = 1 ↔ False by decide,
        decide_false, Bool.false_xor] at hm
      by_cases he : (m.val + 2) % 2 = 0
      · simp only [he, ↓reduceIte] at hm
        cases h1 : sw₁ m <;> cases h2 : sw₂ m <;> simp_all [π₁.injective.eq_iff]
      · simp only [he, ↓reduceIte] at hm
        cases h1 : sw₁ m <;> cases h2 : sw₂ m <;> simp_all [π₁.injective.eq_iff]
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨hnc, hr⟩
      let π := topLeftPerm hn hk p hnc
      have hπ0 : π 0 = p ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
      have hπ1 : π 1 = p ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl
      have hπ2 : π 2 = p ⟨1, by omega⟩ ⟨0, by omega⟩ := rfl
      have hπ3 : π 3 = p ⟨1, by omega⟩ ⟨1, by omega⟩ := rfl
      -- By induction on `i.val`, each row `(p i 0, p i 1)` is either `(π 0, π 1)` / `(π 1, π 0)` (even)
      -- or `(π 2, π 3)` / `(π 3, π 2)` (odd).
      have hrow_pair : ∀ m (hm : m < n),
          if m % 2 = 0 then
            (p ⟨m, hm⟩ ⟨0, by omega⟩ = π 0 ∧ p ⟨m, hm⟩ ⟨1, by omega⟩ = π 1) ∨
            (p ⟨m, hm⟩ ⟨0, by omega⟩ = π 1 ∧ p ⟨m, hm⟩ ⟨1, by omega⟩ = π 0)
          else
            (p ⟨m, hm⟩ ⟨0, by omega⟩ = π 2 ∧ p ⟨m, hm⟩ ⟨1, by omega⟩ = π 3) ∨
            (p ⟨m, hm⟩ ⟨0, by omega⟩ = π 3 ∧ p ⟨m, hm⟩ ⟨1, by omega⟩ = π 2) := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hm
          match m with
          | 0 => simp [hπ0, hπ1]
          | 1 => simp [hπ2, hπ3]
          | m' + 2 =>
            have hprev := ih m' (by omega) (by omega)
            have hstep := pairNoClash_vert_step hnc ⟨m', by omega⟩ ⟨m' + 1, by omega⟩
              ⟨m' + 2, hm⟩ rfl rfl ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
            have hmod : (m' + 2) % 2 = m' % 2 := by omega
            simp only [hmod]
            by_cases he : m' % 2 = 0 <;> simp only [he, ↓reduceIte] at hprev ⊢
            · rcases hprev with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1.trans ha, h2.trans hb⟩
              · exact Or.inr ⟨h1.trans hb, h2.trans ha⟩
              · exact Or.inr ⟨h1.trans ha, h2.trans hb⟩
              · exact Or.inl ⟨h1.trans hb, h2.trans ha⟩
            · rcases hprev with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1.trans ha, h2.trans hb⟩
              · exact Or.inr ⟨h1.trans hb, h2.trans ha⟩
              · exact Or.inr ⟨h1.trans ha, h2.trans hb⟩
              · exact Or.inl ⟨h1.trans hb, h2.trans ha⟩
      let sw : Fin (n - 2) → Bool := fun m =>
        if (m.val + 2) % 2 = 0 then
          decide (p ⟨m.val + 2, by omega⟩ ⟨0, by omega⟩ = π 1)
        else
          decide (p ⟨m.val + 2, by omega⟩ ⟨0, by omega⟩ = π 3)
      refine ⟨(π, sw), mem_univ _, ?_⟩
      funext i j
      rw [rowPer_mod2 hk hr i j]
      dsimp [build]
      have hp_i := hrow_pair i.val i.isLt
      have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
      have h23 : π 2 ≠ π 3 := π.injective.ne (by decide)
      by_cases hi2 : 2 ≤ i.val
      · simp only [hi2, ↓reduceDIte]
        have hidx : (⟨i.val - 2 + 2, by omega⟩ : Fin n) = i := by ext; dsimp; omega
        dsimp [sw]
        simp only [show i.val - 2 + 2 = i.val by omega, hidx]
        by_cases he : i.val % 2 = 0
        · simp only [he, ↓reduceIte] at hp_i ⊢
          rcases hp_i with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hne : p i ⟨0, by omega⟩ ≠ π 1 := by rw [ha]; exact h01
            simp only [hne, decide_false, Bool.xor_false]
            by_cases hj : j.val % 2 = 1
            · simp [hj, hb]
            · have hj0 : j.val % 2 = 0 := by omega
              simp [hj, hj0, ha]
          · simp only [ha, decide_true, Bool.xor_true]
            by_cases hj : j.val % 2 = 1
            · simp [hj, hb]
            · have hj0 : j.val % 2 = 0 := by omega
              simp [hj, hj0, ha]
        · simp only [he, ↓reduceIte] at hp_i ⊢
          rcases hp_i with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hne : p i ⟨0, by omega⟩ ≠ π 3 := by rw [ha]; exact h23
            simp only [hne, decide_false, Bool.xor_false]
            by_cases hj : j.val % 2 = 1
            · simp [hj, hb]
            · have hj0 : j.val % 2 = 0 := by omega
              simp [hj, hj0, ha]
          · simp only [ha, decide_true, Bool.xor_true]
            by_cases hj : j.val % 2 = 1
            · simp [hj, hb]
            · have hj0 : j.val % 2 = 0 := by omega
              simp [hj, hj0, ha]
      · simp only [hi2, ↓reduceDIte, Bool.xor_false]
        have hi01 : i.val = 0 ∨ i.val = 1 := by omega
        rcases hi01 with hi0 | hi1
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [heq]
          by_cases hj : j.val % 2 = 1
          · simp [hj, hπ1]
          · have hj0 : j.val % 2 = 0 := by omega
            simp [hj0, hπ0]
        · have heq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [heq]
          by_cases hj : j.val % 2 = 1
          · simp [hj, hπ3]
          · have hj0 : j.val % 2 = 0 := by omega
            simp [hj0, hπ2]
  rw [hcard]
  simp [Fintype.card_perm]
  decide

lemma card_pairNoClash_colPer (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
      (fun p => pairNoClash p ∧ ColPer p)).card = 24 * 2 ^ (k - 2) := by
  have htr : ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
      (fun p => pairNoClash p ∧ ColPer p)).card =
      ((Finset.univ : Finset (Fin k → Fin n → Fin 4)).filter
      (fun q => pairNoClash q ∧ RowPer q)).card := by
    refine Finset.card_bij (fun p _ j i => p i j) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hh, hv, hd, ha⟩, hc⟩
      refine ⟨⟨fun j i₁ i₂ hi => hv i₁ i₂ j hi,
        fun j₁ j₂ i hj => hh i j₁ j₂ hj,
        fun j₁ j₂ i₁ i₂ hj hi => hd i₁ i₂ j₁ j₂ hi hj,
        fun j₁ j₂ i₁ i₂ hj hi => (ha i₂ i₁ j₂ j₁ hi hj).symm⟩,
        fun j i hi => hc i j hi⟩
    · intro p₁ _ p₂ _ h
      funext i j; exact congrFun (congrFun h j) i
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      refine ⟨fun i j => q j i, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rcases hq with ⟨⟨hh, hv, hd, ha⟩, hr⟩
      refine ⟨⟨fun i j₁ j₂ hj => hv j₁ j₂ i hj,
        fun i₁ i₂ j hi => hh j i₁ i₂ hi,
        fun i₁ i₂ j₁ j₂ hi hj => hd j₁ j₂ i₁ i₂ hj hi,
        fun i₁ i₂ j₁ j₂ hi hj => (ha j₂ j₁ i₂ i₁ hj hi).symm⟩,
        fun i j hi => hr j i hi⟩
  rw [htr, card_pairNoClash_rowPer k n hk hn]

lemma card_pairNoClash_bothPer (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
      (fun p => pairNoClash p ∧ RowPer p ∧ ColPer p)).card = 24 := by
  let build : Equiv.Perm (Fin 4) → (Fin n → Fin k → Fin 4) := fun π i j =>
    if i.val % 2 = 0 then
      if j.val % 2 = 0 then π 0 else π 1
    else
      if j.val % 2 = 0 then π 2 else π 3
  have hbuild_ok : ∀ π, pairNoClash (build π) ∧ RowPer (build π) ∧ ColPer (build π) := by
    intro π
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j₁ j₂ hj
      dsimp [build]
      have hmod : (j₁.val % 2 = 0 ∧ j₂.val % 2 ≠ 0) ∨ (j₁.val % 2 ≠ 0 ∧ j₂.val % 2 = 0) := by omega
      by_cases he : i.val % 2 = 0 <;> rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [he, h1, h2, π.injective.ne_iff]
    · intro i₁ i₂ j hi
      dsimp [build]
      have hmod : (i₁.val % 2 = 0 ∧ i₂.val % 2 ≠ 0) ∨ (i₁.val % 2 ≠ 0 ∧ i₂.val % 2 = 0) := by omega
      by_cases he : j.val % 2 = 0 <;> rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [he, h1, h2, π.injective.ne_iff]
    · intro i₁ i₂ j₁ j₂ hi _
      dsimp [build]
      have hmod : (i₁.val % 2 = 0 ∧ i₂.val % 2 ≠ 0) ∨ (i₁.val % 2 ≠ 0 ∧ i₂.val % 2 = 0) := by omega
      rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ↓reduceIte] <;>
        split_ifs <;> exact π.injective.ne (by decide)
    · intro i₁ i₂ j₁ j₂ hi _
      dsimp [build]
      have hmod : (i₁.val % 2 = 0 ∧ i₂.val % 2 ≠ 0) ∨ (i₁.val % 2 ≠ 0 ∧ i₂.val % 2 = 0) := by omega
      rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ↓reduceIte] <;>
        split_ifs <;> exact π.injective.ne (by decide)
    · intro i j hj; dsimp [build]; simp [show (j.val + 2) % 2 = j.val % 2 by omega]
    · intro i j hi; dsimp [build]; simp [show (i.val + 2) % 2 = i.val % 2 by omega]
  have hcard : ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
      (fun p => pairNoClash p ∧ RowPer p ∧ ColPer p)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).card := by
    symm
    refine Finset.card_bij (fun π _ => build π) ?_ ?_ ?_
    · intro π _; simp [hbuild_ok π]
    · intro π₁ _ π₂ _ h
      apply Equiv.ext; intro c
      fin_cases c
      · have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩; simpa [build] using this
      · have := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩; simpa [build] using this
      · have := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩; simpa [build] using this
      · have := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩; simpa [build] using this
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨hnc, hr, hc⟩
      let π := topLeftPerm hn hk p hnc
      refine ⟨π, mem_univ _, ?_⟩
      funext i j
      rw [colPer_mod2 hn hc i j, rowPer_mod2 hk hr ⟨i.val % 2, by omega⟩ j]
      dsimp [build]
      have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
      have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj, π, topLeftPerm]
  rw [hcard]
  simp [Fintype.card_perm]
  decide

lemma card_pairNoClash (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter pairNoClash).card =
      24 * (2 ^ (n - 2) + 2 ^ (k - 2) - 1) := by
  let A := (Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
    (fun p => pairNoClash p ∧ RowPer p)
  let B := (Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
    (fun p => pairNoClash p ∧ ColPer p)
  have hunion : (Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter pairNoClash = A ∪ B := by
    ext p
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hp
      rcases pairNoClash_rowPer_or_colPer hp with hr | hc
      · exact Or.inl ⟨hp, hr⟩
      · exact Or.inr ⟨hp, hc⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hinter : A ∩ B = (Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter
      (fun p => pairNoClash p ∧ RowPer p ∧ ColPer p) := by
    ext p
    simp only [A, B, mem_inter, mem_filter, mem_univ, true_and]
    tauto
  have hinc := Finset.card_union_add_card_inter A B
  rw [← hunion, hinter, card_pairNoClash_rowPer n k hn hk, card_pairNoClash_colPer n k hn hk,
    card_pairNoClash_bothPer n k hn hk] at hinc
  have hge1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
  omega

/-! ### Part 3: Hyperoctahedral `B_4` bijection between valid grids and all `noClash` grids -/

/-- Action of `(σ, flip) ∈ B_4` on colors `Fin 8`. -/
def actB4 (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) (v : Fin 8) : Fin 8 :=
  ofPairSign (σ (pairOf v)) (xor (flip (pairOf v)) (signOf v))

lemma pairOf_actB4 (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) (v : Fin 8) :
    pairOf (actB4 σ flip v) = σ (pairOf v) := by
  unfold actB4; exact pairOf_ofPairSign _ _

lemma signOf_actB4 (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) (v : Fin 8) :
    signOf (actB4 σ flip v) = xor (flip (pairOf v)) (signOf v) := by
  unfold actB4; exact signOf_ofPairSign _ _

lemma actB4_inj (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) :
    Function.Injective (actB4 σ flip) := by
  intro u v h
  have hp : pairOf u = pairOf v := σ.injective (by
    rw [← pairOf_actB4 σ flip u, ← pairOf_actB4 σ flip v, h])
  have hs : signOf u = signOf v := by
    have h1 := congrArg signOf h
    rw [signOf_actB4, signOf_actB4, hp] at h1
    generalize flip (pairOf v) = b at h1
    generalize signOf u = su at h1 ⊢
    generalize signOf v = sv at h1 ⊢
    cases b <;> cases su <;> cases sv <;> simp_all
  rw [← ofPairSign_pairOf_signOf u, ← ofPairSign_pairOf_signOf v, hp, hs]

lemma noClash_actB4 {n k : ℕ} (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool)
    (x : Fin n → Fin k → Fin 8) :
    noClash (fun i j => actB4 σ flip (x i j)) ↔ noClash x := by
  simp only [noClash_iff_pairNoClash, pairOf_actB4, pairNoClash, σ.injective.ne_iff]

/-- Row-major linear index `i * k + j`. -/
def rmIdx {n k : ℕ} (i : Fin n) (j : Fin k) : ℕ := i.val * k + j.val

lemma before_iff_rmIdx {n k : ℕ} (i' : Fin n) (j' : Fin k) (i : Fin n) (j : Fin k) :
    before i' j' i j ↔ rmIdx i' j' < rmIdx i j := by
  unfold before rmIdx
  constructor
  · rintro (hlt | ⟨rfl, hlt⟩)
    · have : i'.val + 1 ≤ i.val := hlt
      have hj' := j'.isLt
      nlinarith
    · omega
  · intro hlt
    by_cases h : i'.val < i.val
    · exact Or.inl h
    · have heq : i'.val = i.val := by
        by_contra hne
        have : i.val + 1 ≤ i'.val := by omega
        have hj := j.isLt
        nlinarith
      exact Or.inr ⟨Fin.ext heq, by nlinarith⟩

lemma rmIdx_inj {n k : ℕ} {i₁ i₂ : Fin n} {j₁ j₂ : Fin k}
    (h : rmIdx i₁ j₁ = rmIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 : ¬ before i₁ j₁ i₂ j₂ := by rw [before_iff_rmIdx]; omega
  have h2 : ¬ before i₂ j₂ i₁ j₁ := by rw [before_iff_rmIdx]; omega
  unfold before at h1 h2
  have hi : i₁ = i₂ := Fin.ext (by omega)
  subst hi
  exact ⟨rfl, Fin.ext (by unfold rmIdx at h; omega)⟩

/-- Every pair `c : Fin 4` occurs in a `noClash` grid with `n ≥ 2, k ≥ 2`. -/
lemma pair_occurs {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {y : Fin n → Fin k → Fin 8}
    (hy : noClash y) (c : Fin 4) : ∃ p : Fin n × Fin k, pairOf (y p.1 p.2) = c := by
  let π := topLeftPerm hn hk (fun i j => pairOf (y i j)) ((noClash_iff_pairNoClash y).mp hy)
  obtain ⟨d, hd⟩ := π.surjective c
  fin_cases d
  · exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), hd⟩
  · exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), hd⟩
  · exact ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), hd⟩
  · exact ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), hd⟩

/-- Set of row-major indices where pair `c` occurs in `y`. -/
def occSet {n k : ℕ} (y : Fin n → Fin k → Fin 8) (c : Fin 4) : Finset ℕ :=
  ((Finset.univ : Finset (Fin n × Fin k)).filter (fun p => pairOf (y p.1 p.2) = c)).image
    (fun p => rmIdx p.1 p.2)

/-- First row-major index where pair `c` occurs in `y` (or `n * k` if absent). -/
def firstPos {n k : ℕ} (y : Fin n → Fin k → Fin 8) (c : Fin 4) : ℕ :=
  if h : (occSet y c).Nonempty then (occSet y c).min' h else n * k

lemma occSet_nonempty {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {y : Fin n → Fin k → Fin 8}
    (hy : noClash y) (c : Fin 4) : (occSet y c).Nonempty := by
  obtain ⟨p, hp⟩ := pair_occurs hn hk hy c
  exact ⟨rmIdx p.1 p.2, mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩⟩

lemma firstPos_mem {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {y : Fin n → Fin k → Fin 8}
    (hy : noClash y) (c : Fin 4) :
    ∃ p : Fin n × Fin k, pairOf (y p.1 p.2) = c ∧ rmIdx p.1 p.2 = firstPos y c := by
  have hne := occSet_nonempty hn hk hy c
  have hmem : firstPos y c ∈ occSet y c := by
    unfold firstPos; simp only [hne, ↓reduceDIte]; exact Finset.min'_mem _ hne
  obtain ⟨p, hp, hidx⟩ := mem_image.mp hmem
  exact ⟨p, (mem_filter.mp hp).2, hidx⟩

lemma firstPos_le {n k : ℕ} {y : Fin n → Fin k → Fin 8}
    (i : Fin n) (j : Fin k) : firstPos y (pairOf (y i j)) ≤ rmIdx i j := by
  have hmem : rmIdx i j ∈ occSet y (pairOf (y i j)) :=
    mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hne : (occSet y (pairOf (y i j))).Nonempty := ⟨_, hmem⟩
  unfold firstPos
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ hmem

lemma firstPos_inj {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {y : Fin n → Fin k → Fin 8}
    (hy : noClash y) : Function.Injective (firstPos y) := by
  intro c₁ c₂ h
  obtain ⟨p₁, hp₁, hi₁⟩ := firstPos_mem hn hk hy c₁
  obtain ⟨p₂, hp₂, hi₂⟩ := firstPos_mem hn hk hy c₂
  obtain ⟨h1, h2⟩ := rmIdx_inj (hi₁.trans (h.trans hi₂.symm))
  have hp : p₁ = p₂ := Prod.ext h1 h2
  rw [← hp₁, hp, hp₂]

lemma firstPos_actB4 {n k : ℕ} (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool)
    (x : Fin n → Fin k → Fin 8) (c : Fin 4) :
    firstPos (fun i j => actB4 σ flip (x i j)) (σ c) = firstPos x c := by
  have hocc : occSet (fun i j => actB4 σ flip (x i j)) (σ c) = occSet x c := by
    ext m
    simp [occSet, pairOf_actB4, σ.injective.eq_iff]
  unfold firstPos
  simp only [hocc]

/-- Inverse of `actB4 σ flip`. -/
def invActB4 (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) (v : Fin 8) : Fin 8 :=
  ofPairSign (σ.symm (pairOf v)) (xor (flip (σ.symm (pairOf v))) (signOf v))

lemma actB4_invActB4 (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) (v : Fin 8) :
    actB4 σ flip (invActB4 σ flip v) = v := by
  unfold actB4 invActB4
  rw [pairOf_ofPairSign, signOf_ofPairSign, Equiv.apply_symm_apply]
  have hxor : xor (flip (σ.symm (pairOf v))) (xor (flip (σ.symm (pairOf v))) (signOf v)) =
      signOf v := by
    cases flip (σ.symm (pairOf v)) <;> cases signOf v <;> decide
  rw [hxor, ofPairSign_pairOf_signOf]

lemma invActB4_actB4 (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) (v : Fin 8) :
    invActB4 σ flip (actB4 σ flip v) = v := by
  apply actB4_inj σ flip
  rw [actB4_invActB4]

/-- Rank of `f c` among `{f 0, f 1, f 2, f 3}` for an injective `f : Fin 4 → ℕ`. -/
def rankFin4 (f : Fin 4 → ℕ) (c : Fin 4) : Fin 4 :=
  ⟨((Finset.univ : Finset (Fin 4)).filter (fun d => f d < f c)).card, by
    have hss : (Finset.univ : Finset (Fin 4)).filter (fun d => f d < f c) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hmem : c ∈ (Finset.univ : Finset (Fin 4)).filter (fun d => f d < f c) := by
        rw [heq]; exact mem_univ c
      exact lt_irrefl _ (mem_filter.mp hmem).2
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (by decide)⟩

lemma rankFin4_strictMono {f : Fin 4 → ℕ} {c d : Fin 4} (h : f c < f d) :
    (rankFin4 f c).val < (rankFin4 f d).val := by
  unfold rankFin4
  dsimp
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact lt_trans he h
  · intro heq
    have hc : c ∈ (Finset.univ : Finset (Fin 4)).filter (fun e => f e < f d) :=
      mem_filter.mpr ⟨mem_univ c, h⟩
    rw [← heq] at hc
    exact lt_irrefl _ (mem_filter.mp hc).2

lemma rankFin4_inj {f : Fin 4 → ℕ} (hf : Function.Injective f) :
    Function.Injective (rankFin4 f) := by
  intro c d h
  by_contra hne
  rcases lt_or_gt_of_ne (fun heq => hne (hf heq)) with hlt | hgt
  · have := rankFin4_strictMono hlt; rw [h] at this; exact lt_irrefl _ this
  · have := rankFin4_strictMono hgt; rw [h] at this; exact lt_irrefl _ this

/-- Valid grid predicate combining all 5 conditions. -/
def isValid {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Prop :=
  noClash x ∧ topLeftZero x ∧ oneBefore x ∧ twoBefore x ∧ threeBefore x

instance {n k : ℕ} (x : Fin n → Fin k → Fin 8) : Decidable (isValid x) := by
  unfold isValid; infer_instance

lemma valid_firstPos_props {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {x : Fin n → Fin k → Fin 8}
    (hx : isValid x) :
    (∀ c d : Fin 4, c < d → firstPos x c < firstPos x d) ∧
    (∀ c : Fin 4, ∀ p : Fin n × Fin k,
      pairOf (x p.1 p.2) = c → rmIdx p.1 p.2 = firstPos x c → signOf (x p.1 p.2) = false) := by
  rcases hx with ⟨hnc, h0, h1, h2, h3⟩
  -- For each `c`, characterize the first cell of pair `c`
  have hf0 : firstPos x 0 = 0 := by
    have h00 : x ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := h0 _ _ rfl rfl
    have hle := firstPos_le (y := x) ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [h00] at hle
    have hp0 : pairOf (0 : Fin 8) = 0 := by decide
    rw [hp0] at hle
    unfold rmIdx at hle
    simp at hle
    omega
  have hs_at : ∀ c : Fin 4, ∀ p : Fin n × Fin k,
      pairOf (x p.1 p.2) = c → rmIdx p.1 p.2 = firstPos x c → x p.1 p.2 = ofPairSign c false := by
    intro c p hpc hidx
    have hv : x p.1 p.2 = ofPairSign c false ∨ x p.1 p.2 = ofPairSign c true := by
      rw [← ofPairSign_pairOf_signOf (x p.1 p.2), hpc]
      cases signOf (x p.1 p.2) <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hv with h | h
    · exact h
    · exfalso
      match c with
      | ⟨0, _⟩ =>
        change rmIdx p.1 p.2 = firstPos x 0 at hidx
        have hidx0 : rmIdx p.1 p.2 = rmIdx (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin k) := by
          rw [hidx, hf0]; simp [rmIdx]
        obtain ⟨hi, hj⟩ := rmIdx_inj hidx0
        have hx00 : x p.1 p.2 = 0 := h0 p.1 p.2 (by rw [hi]) (by rw [hj])
        rw [hx00] at h; simp [ofPairSign] at h
      | ⟨1, _⟩ =>
        have h6 : x p.1 p.2 = 6 := by simpa [ofPairSign] using h
        obtain ⟨i', j', hbef, hx1⟩ := h1 p.1 p.2 (Or.inr (Or.inr (Or.inr (Or.inr h6))))
        have hle := firstPos_le (y := x) i' j'
        rw [hx1, show pairOf (1 : Fin 8) = 1 by decide] at hle
        rw [before_iff_rmIdx] at hbef
        change rmIdx p.1 p.2 = firstPos x 1 at hidx
        omega
      | ⟨2, _⟩ =>
        have h5 : x p.1 p.2 = 5 := by simpa [ofPairSign] using h
        obtain ⟨i', j', hbef, hx2⟩ := h2 p.1 p.2 (Or.inr (Or.inr h5))
        have hle := firstPos_le (y := x) i' j'
        rw [hx2, show pairOf (2 : Fin 8) = 2 by decide] at hle
        rw [before_iff_rmIdx] at hbef
        change rmIdx p.1 p.2 = firstPos x 2 at hidx
        omega
      | ⟨3, _⟩ =>
        have h4 : x p.1 p.2 = 4 := by simpa [ofPairSign] using h
        obtain ⟨i', j', hbef, hx3⟩ := h3 p.1 p.2 h4
        have hle := firstPos_le (y := x) i' j'
        rw [hx3, show pairOf (3 : Fin 8) = 3 by decide] at hle
        rw [before_iff_rmIdx] at hbef
        change rmIdx p.1 p.2 = firstPos x 3 at hidx
        omega
  have h01 : firstPos x 0 < firstPos x 1 := by
    have hne : firstPos x 0 ≠ firstPos x 1 := (firstPos_inj hn hk hnc).ne (by decide)
    omega
  have h12 : firstPos x 1 < firstPos x 2 := by
    obtain ⟨p, hpc, hidx⟩ := firstPos_mem hn hk hnc 2
    have hval := hs_at 2 p hpc hidx
    have h2v : x p.1 p.2 = 2 := by simpa [ofPairSign] using hval
    obtain ⟨i', j', hbef, hx1⟩ := h1 p.1 p.2 (Or.inl h2v)
    have hle := firstPos_le (y := x) i' j'
    rw [hx1, show pairOf (1 : Fin 8) = 1 by decide] at hle
    rw [before_iff_rmIdx] at hbef
    omega
  have h23 : firstPos x 2 < firstPos x 3 := by
    obtain ⟨p, hpc, hidx⟩ := firstPos_mem hn hk hnc 3
    have hval := hs_at 3 p hpc hidx
    have h3v : x p.1 p.2 = 3 := by simpa [ofPairSign] using hval
    obtain ⟨i', j', hbef, hx2⟩ := h2 p.1 p.2 (Or.inl h3v)
    have hle := firstPos_le (y := x) i' j'
    rw [hx2, show pairOf (2 : Fin 8) = 2 by decide] at hle
    rw [before_iff_rmIdx] at hbef
    omega
  refine ⟨?_, ?_⟩
  · intro c d hcd
    fin_cases c <;> fin_cases d <;> simp_all <;> omega
  · intro c p hpc hidx
    rw [hs_at c p hpc hidx, signOf_ofPairSign]

lemma card_valid_mul_384 (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin n → Fin k → Fin 8)).filter isValid).card * 384 =
      ((Finset.univ : Finset (Fin n → Fin k → Fin 8)).filter noClash).card := by
  have h384 : (Finset.univ : Finset (Equiv.Perm (Fin 4) × (Fin 4 → Bool))).card = 384 := by
    simp [Fintype.card_perm]; decide
  rw [← h384, ← Finset.card_product]
  refine Finset.card_bij
    (fun q _ i j => actB4 q.2.1 q.2.2 (q.1 i j)) ?_ ?_ ?_
  · rintro ⟨x, σ, flip⟩ hq
    simp only [mem_product, mem_filter, mem_univ, true_and] at hq ⊢
    exact (noClash_actB4 σ flip x).mpr hq.1.1
  · rintro ⟨x₁, σ₁, flip₁⟩ hq₁ ⟨x₂, σ₂, flip₂⟩ hq₂ heq
    simp only [mem_product, mem_filter, mem_univ, true_and] at hq₁ hq₂
    have hy : noClash (fun i j => actB4 σ₁ flip₁ (x₁ i j)) := (noClash_actB4 σ₁ flip₁ x₁).mpr hq₁.1.1
    obtain ⟨hmono₁, hsign₁⟩ := valid_firstPos_props hn hk hq₁.1
    obtain ⟨hmono₂, hsign₂⟩ := valid_firstPos_props hn hk hq₂.1
    have hσ : σ₁ = σ₂ := by
      -- Both σ₁ and σ₂ sort `firstPos y` in strictly increasing order!
      have hf : ∀ c, firstPos (fun i j => actB4 σ₁ flip₁ (x₁ i j)) (σ₁ c) = firstPos x₁ c :=
        fun c => firstPos_actB4 σ₁ flip₁ x₁ c
      have hf₂ : ∀ c, firstPos (fun i j => actB4 σ₁ flip₁ (x₁ i j)) (σ₂ c) = firstPos x₂ c := by
        intro c; rw [heq]; exact firstPos_actB4 σ₂ flip₂ x₂ c
      -- Strict monotonicity on `Fin 4` implies `σ₁⁻¹ ∘ σ₂` is strictly monotone, hence id
      have hsm : ∀ c d : Fin 4, c < d → σ₁.symm (σ₂ c) < σ₁.symm (σ₂ d) := by
        intro c d hcd
        have hlt : firstPos x₂ c < firstPos x₂ d := hmono₂ c d hcd
        rw [← hf₂ c, ← hf₂ d] at hlt
        have hc : firstPos (fun i j => actB4 σ₁ flip₁ (x₁ i j)) (σ₁ (σ₁.symm (σ₂ c))) =
            firstPos x₁ (σ₁.symm (σ₂ c)) := hf _
        have hd : firstPos (fun i j => actB4 σ₁ flip₁ (x₁ i j)) (σ₁ (σ₁.symm (σ₂ d))) =
            firstPos x₁ (σ₁.symm (σ₂ d)) := hf _
        simp only [Equiv.apply_symm_apply] at hc hd
        rw [hc, hd] at hlt
        by_contra hge
        have hle : σ₁.symm (σ₂ d) ≤ σ₁.symm (σ₂ c) := le_of_not_gt hge
        rcases eq_or_lt_of_le hle with hEq | hGt
        · rw [hEq] at hlt; exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hmono₁ _ _ hGt)
      have hid : ∀ c : Fin 4, σ₁.symm (σ₂ c) = c := by
        have h01 := hsm 0 1 (by decide)
        have h12 := hsm 1 2 (by decide)
        have h23 := hsm 2 3 (by decide)
        intro c
        have h0 : (σ₁.symm (σ₂ 0)).val = 0 := by omega
        have h1 : (σ₁.symm (σ₂ 1)).val = 1 := by omega
        have h2 : (σ₁.symm (σ₂ 2)).val = 2 := by omega
        have h3 : (σ₁.symm (σ₂ 3)).val = 3 := by omega
        fin_cases c <;> ext <;> assumption
      apply Equiv.ext; intro c
      have hc := congrArg σ₁ (hid c)
      simpa using hc.symm
    subst hσ
    have hflip : flip₁ = flip₂ := by
      funext c
      obtain ⟨p, hpc, hidx⟩ := firstPos_mem hn hk hq₁.1.1 c
      have hidx₂ : rmIdx p.1 p.2 = firstPos x₂ c := by
        rw [hidx, ← firstPos_actB4 σ₁ flip₁ x₁ c, heq, firstPos_actB4 σ₁ flip₂ x₂ c]
      have hpc₂ : pairOf (x₂ p.1 p.2) = c := by
        have hp1 := congrArg (fun f => pairOf (f p.1 p.2)) heq
        simp only [pairOf_actB4] at hp1
        exact (σ₁.injective hp1).symm.trans hpc
      have hs1 := hsign₁ c p hpc hidx
      have hs2 := hsign₂ c p hpc₂ hidx₂
      have hsy := congrArg (fun f => signOf (f p.1 p.2)) heq
      simp only [signOf_actB4, hpc, hpc₂, hs1, hs2, Bool.xor_false] at hsy
      exact hsy
    subst hflip
    have hx : x₁ = x₂ := by
      funext i j
      exact actB4_inj σ₁ flip₁ (congrFun (congrFun heq i) j)
    subst hx
    rfl
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    have hfinj : Function.Injective (firstPos y) := firstPos_inj hn hk hy
    let rankEquiv : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (rankFin4 (firstPos y)) (Finite.injective_iff_bijective.mp (rankFin4_inj hfinj))
    let σ : Equiv.Perm (Fin 4) := rankEquiv.symm
    have hσ_mono : ∀ c d : Fin 4, c < d → firstPos y (σ c) < firstPos y (σ d) := by
      intro c d hcd
      by_contra hge
      have hle : firstPos y (σ d) ≤ firstPos y (σ c) := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with hEq | hGt
      · exact (ne_of_lt hcd) (σ.injective (hfinj hEq)).symm
      · have hlt := rankFin4_strictMono hGt
        have hc : rankFin4 (firstPos y) (σ c) = c := rankEquiv.apply_symm_apply c
        have hd : rankFin4 (firstPos y) (σ d) = d := rankEquiv.apply_symm_apply d
        rw [hc, hd] at hlt
        exact lt_asymm hcd hlt
    -- For each `c`, pick the unique cell achieving `firstPos y (σ c)` using division by `k`.
    have hcell : ∀ c : Fin 4, ∃ p : Fin n × Fin k,
        pairOf (y p.1 p.2) = σ c ∧ rmIdx p.1 p.2 = firstPos y (σ c) :=
      fun c => firstPos_mem hn hk hy (σ c)
    let posCell : Fin 4 → Fin n × Fin k := fun c =>
      let m := firstPos y (σ c)
      if hm : m < n * k then
        (⟨m / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)⟩, ⟨m % k, Nat.mod_lt m (by omega)⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hposCell : ∀ c : Fin 4,
        pairOf (y (posCell c).1 (posCell c).2) = σ c ∧ rmIdx (posCell c).1 (posCell c).2 = firstPos y (σ c) := by
      intro c
      obtain ⟨p, hpc, hidx⟩ := hcell c
      have hlt : firstPos y (σ c) < n * k := by
        rw [← hidx]; unfold rmIdx
        have hp1 := p.1.isLt; have hp2 := p.2.isLt
        nlinarith
      have hrm : rmIdx (posCell c).1 (posCell c).2 = firstPos y (σ c) := by
        unfold posCell rmIdx
        simp only [hlt, ↓reduceDIte]
        exact Nat.div_add_mod' (firstPos y (σ c)) k
      obtain ⟨h1, h2⟩ := rmIdx_inj (hrm.trans hidx.symm)
      have hp : posCell c = p := Prod.ext h1 h2
      rw [hp]
      exact ⟨hpc, hidx⟩
    let flip : Fin 4 → Bool := fun c => signOf (y (posCell c).1 (posCell c).2)
    let x : Fin n → Fin k → Fin 8 := fun i j => invActB4 σ flip (y i j)
    have hact : (fun i j => actB4 σ flip (x i j)) = y := by
      funext i j; exact actB4_invActB4 σ flip (y i j)
    have hx_nc : noClash x := (noClash_actB4 σ flip x).mp (by rwa [hact])
    have hx_fp : ∀ c : Fin 4, firstPos x c = firstPos y (σ c) := by
      intro c; rw [← firstPos_actB4 σ flip x c, hact]
    have hx_at_pos : ∀ c : Fin 4, x (posCell c).1 (posCell c).2 = ofPairSign c false := by
      intro c
      obtain ⟨hpc, _⟩ := hposCell c
      dsimp [x, invActB4, flip]
      rw [hpc, Equiv.symm_apply_apply]
      have hxx : xor (signOf (y (posCell c).1 (posCell c).2))
          (signOf (y (posCell c).1 (posCell c).2)) = false := by
        cases signOf (y (posCell c).1 (posCell c).2) <;> decide
      rw [hxx]
    have hfp0 : firstPos x 0 = 0 := by
      have h0le := firstPos_le (y := x) ⟨0, by omega⟩ ⟨0, by omega⟩
      have hmin : firstPos x 0 ≤ firstPos x (pairOf (x ⟨0, by omega⟩ ⟨0, by omega⟩)) := by
        rcases eq_or_lt_of_le (Fin.zero_le (pairOf (x ⟨0, by omega⟩ ⟨0, by omega⟩))) with hEq | hLt
        · rw [← hEq]
        · rw [hx_fp, hx_fp]; exact le_of_lt (hσ_mono _ _ hLt)
      unfold rmIdx at h0le
      simp at h0le
      omega
    have hx_valid : isValid x := by
      refine ⟨hx_nc, ?_, ?_, ?_, ?_⟩
      · intro i j hi hj
        have hrm0 : rmIdx i j = 0 := by unfold rmIdx; simp [hi, hj]
        have hrmp : rmIdx (posCell 0).1 (posCell 0).2 = 0 := (hposCell 0).2.trans ((hx_fp 0).symm.trans hfp0)
        obtain ⟨h1, h2⟩ := rmIdx_inj (hrm0.trans hrmp.symm)
        rw [h1, h2, hx_at_pos 0]; decide
      · intro i j hij
        refine ⟨(posCell 1).1, (posCell 1).2, ?_, by rw [hx_at_pos 1]; decide⟩
        rw [before_iff_rmIdx, (hposCell 1).2, ← hx_fp 1]
        have hle := firstPos_le (y := x) i j
        have hcase : (pairOf (x i j) = 1 ∧ rmIdx i j ≠ firstPos x 1) ∨
            pairOf (x i j) = 2 ∨ pairOf (x i j) = 3 := by
          rcases hij with h | h | h | h | h
          · exact Or.inr (Or.inl (by rw [h]; decide))
          · exact Or.inr (Or.inr (by rw [h]; decide))
          · exact Or.inr (Or.inr (by rw [h]; decide))
          · exact Or.inr (Or.inl (by rw [h]; decide))
          · refine Or.inl ⟨by rw [h]; decide, ?_⟩
            intro heq
            obtain ⟨h1, h2⟩ := rmIdx_inj (heq.trans ((hx_fp 1).trans (hposCell 1).2.symm))
            rw [h1, h2, hx_at_pos 1] at h; revert h; decide
        rcases hcase with ⟨hp1, hne⟩ | hp2 | hp3
        · rw [hp1] at hle; omega
        · rw [hp2] at hle
          have h12 : firstPos x 1 < firstPos x 2 := by rw [hx_fp, hx_fp]; exact hσ_mono 1 2 (by decide)
          omega
        · rw [hp3] at hle
          have h13 : firstPos x 1 < firstPos x 3 := by rw [hx_fp, hx_fp]; exact hσ_mono 1 3 (by decide)
          omega
      · intro i j hij
        refine ⟨(posCell 2).1, (posCell 2).2, ?_, by rw [hx_at_pos 2]; decide⟩
        rw [before_iff_rmIdx, (hposCell 2).2, ← hx_fp 2]
        have hle := firstPos_le (y := x) i j
        have hcase : (pairOf (x i j) = 2 ∧ rmIdx i j ≠ firstPos x 2) ∨ pairOf (x i j) = 3 := by
          rcases hij with h | h | h
          · exact Or.inr (by rw [h]; decide)
          · exact Or.inr (by rw [h]; decide)
          · refine Or.inl ⟨by rw [h]; decide, ?_⟩
            intro heq
            obtain ⟨h1, h2⟩ := rmIdx_inj (heq.trans ((hx_fp 2).trans (hposCell 2).2.symm))
            rw [h1, h2, hx_at_pos 2] at h; revert h; decide
        rcases hcase with ⟨hp2, hne⟩ | hp3
        · rw [hp2] at hle; omega
        · rw [hp3] at hle
          have h23 : firstPos x 2 < firstPos x 3 := by rw [hx_fp, hx_fp]; exact hσ_mono 2 3 (by decide)
          omega
      · intro i j hij
        refine ⟨(posCell 3).1, (posCell 3).2, ?_, by rw [hx_at_pos 3]; decide⟩
        rw [before_iff_rmIdx, (hposCell 3).2, ← hx_fp 3]
        have hle := firstPos_le (y := x) i j
        have hp3 : pairOf (x i j) = 3 := by rw [hij]; decide
        rw [hp3] at hle
        have hne : rmIdx i j ≠ firstPos x 3 := by
          intro heq
          obtain ⟨h1, h2⟩ := rmIdx_inj (heq.trans ((hx_fp 3).trans (hposCell 3).2.symm))
          rw [h1, h2, hx_at_pos 3] at hij; revert hij; decide
        omega
    exact ⟨(x, (σ, flip)), by simp [hx_valid], hact⟩

lemma card_noClash_eq (n k : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin k → Fin 8)).filter noClash).card =
      ((Finset.univ : Finset (Fin n → Fin k → Fin 4)).filter pairNoClash).card * 2 ^ (n * k) := by
  have h2 : (Finset.univ : Finset (Fin n → Fin k → Bool)).card = 2 ^ (n * k) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  rw [← h2, ← Finset.card_product]
  refine Finset.card_bij
    (fun x _ => (fun i j => pairOf (x i j), fun i j => signOf (x i j))) ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx ⊢
    exact (noClash_iff_pairNoClash x).mp hx
  · intro x₁ _ x₂ _ h
    have hp : (fun i j => pairOf (x₁ i j)) = (fun i j => pairOf (x₂ i j)) := congrArg Prod.fst h
    have hs : (fun i j => signOf (x₁ i j)) = (fun i j => signOf (x₂ i j)) := congrArg Prod.snd h
    funext i j
    rw [← ofPairSign_pairOf_signOf (x₁ i j), ← ofPairSign_pairOf_signOf (x₂ i j)]
    rw [congrFun (congrFun hp i) j, congrFun (congrFun hs i) j]
  · rintro ⟨p, s⟩ hps
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hps
    refine ⟨fun i j => ofPairSign (p i j) (s i j), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [noClash_iff_pairNoClash]
      convert hps using 1
      funext i j; exact pairOf_ofPairSign _ _
    · exact Prod.ext (by funext i j; exact pairOf_ofPairSign _ _)
        (by funext i j; exact signOf_ofPairSign _ _)

/-! ### Part 4: Specializing to `k = 5` (A233165) -/

lemma a_closed_form (n : ℕ) (hn : 1 < n) :
    a n = 2 ^ (5 * n - 6) * (2 ^ n + 28) := by
  have h384 := card_valid_mul_384 n 5 (by omega) (by omega)
  have hnc := card_noClash_eq n 5
  have hp := card_pairNoClash n 5 (by omega) (by omega)
  have ha_eq : a n = ((Finset.univ : Finset (Fin n → Fin 5 → Fin 8)).filter isValid).card := rfl
  rw [← ha_eq, hnc, hp] at h384
  have hpow2 : 2 ^ (n * 5) = 2 ^ (5 * n - 6) * 64 := by
    have : n * 5 = (5 * n - 6) + 6 := by omega
    rw [this, pow_add]; norm_num
  have hpow3 : 2 ^ n = 2 ^ (n - 2) * 4 := by
    have : n = (n - 2) + 2 := by omega
    rw [this, pow_add]; norm_num
  rw [hpow3]
  rw [hpow2] at h384
  have hge1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
  have hsub : 2 ^ (n - 2) + 2 ^ (5 - 2) - 1 = 2 ^ (n - 2) + 7 := by omega
  rw [hsub] at h384
  nlinarith

-- Control lemmas matching OEIS A233165 data: 48, 512, 18432, 720896, 31457280, 1543503872
lemma a_two : a 2 = 512 := by rw [a_closed_form 2 (by omega)]; norm_num
lemma a_three : a 3 = 18432 := by rw [a_closed_form 3 (by omega)]; norm_num
lemma a_four : a 4 = 720896 := by rw [a_closed_form 4 (by omega)]; norm_num
lemma a_five : a 5 = 31457280 := by rw [a_closed_form 5 (by omega)]; norm_num
lemma a_six : a 6 = 1543503872 := by rw [a_closed_form 6 (by omega)]; norm_num

lemma a_recurrence (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 96 * a (n - 1) - 2048 * a (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h0 := a_closed_form (m + 4) (by omega)
  have h1 := a_closed_form (m + 3) (by omega)
  have h2 := a_closed_form (m + 2) (by omega)
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
  rw [h0, h1, h2]
  have e0 : 5 * (m + 4) - 6 = (5 * (m + 2) - 6) + 10 := by omega
  have e1 : 5 * (m + 3) - 6 = (5 * (m + 2) - 6) + 5 := by omega
  rw [e0, e1, pow_add, pow_add]
  push_cast
  ring

lemma a_gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - 32 * X) * (1 - 64 * X)) =
      16 * X * (3 - 256 * X + 4224 * X ^ 2) := by
  set f : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have hf_coeff : ∀ k, PowerSeries.coeff k f = if k = 0 then (0 : ℚ) else (a k : ℚ) := fun k =>
    PowerSeries.coeff_mk k _
  have hX1 : ∀ (g : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff m (X * g) = if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
    intro g m; cases m with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul]
  have hC : ∀ (c : ℚ) (g : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff m (C c * g) = c * PowerSeries.coeff m g := fun c g m =>
    PowerSeries.coeff_C_mul m g c
  have hlhs_eq : f * ((1 - 32 * X) * (1 - 64 * X)) =
      f - C 96 * (X * f) + C 2048 * (X * (X * f)) := by
    simp only [map_ofNat]; ring
  have hrhs_eq : 16 * (X : PowerSeries ℚ) * (3 - 256 * X + 4224 * X ^ 2) =
      C 48 * X - C 4096 * (X ^ 2) + C 67584 * (X ^ 3) := by
    simp only [map_ofNat]; ring
  rw [hlhs_eq, hrhs_eq]
  ext k
  simp only [map_sub, map_add, hC, hX1, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | _ | k
  · simp [hf_coeff]
  · simp [hf_coeff, a_one]
  · simp [hf_coeff, a_one, a_two]; norm_num
  · simp [hf_coeff, a_one, a_two, a_three]; norm_num
  · have h4 : k + 1 + 1 + 1 + 1 = k + 4 := by omega
    have hrec : (a (k + 4) : ℚ) = 96 * a (k + 3) - 2048 * a (k + 2) := by
      have := a_recurrence (k + 4) (by omega)
      simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega] at this
      exact_mod_cast this
    simp only [h4, show k + 4 - 1 = k + 3 by omega, show k + 3 - 1 = k + 2 by omega]
    simp only [hf_coeff, show k + 4 ≠ 0 by omega, show k + 3 ≠ 0 by omega,
      show k + 2 ≠ 0 by omega,
      show k + 4 ≠ 1 by omega, show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega, ↓reduceIte]
    linarith

end OMA.P_oeis_a233165

theorem OMA.solution : type_of% @OMA.S_oeis_a233165.main :=
  ⟨OMA.P_oeis_a233165.a_recurrence, OMA.P_oeis_a233165.a_gf, OMA.P_oeis_a233165.a_closed_form⟩
