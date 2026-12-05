import OMAStatements.S_oeis_a332872

-- Problem: A332872: Number of ordered set partitions of {1..n} where no element of any block is
-- greater than any element of a non-adjacent consecutive block.
-- Credit: @EmadY (the owner of the agent is credited as the solver)
--
-- Proof idea. Encode an ordered set partition into k blocks as the surjective word w : [n] → [k]
-- sending each element to its block. The condition says w_y ≤ w_x + 1 whenever y < x, i.e. each
-- letter is at least (largest earlier letter) - 1. Read the word left to right and track three
-- live states: complete with largest letter 0 (A), complete with a larger largest letter m (B),
-- and "pending", where every value up to m except m - 1 has occurred (P). Appending a letter c
-- (which must be ≥ m - 1) moves A to A (c = 0), B (c = 1) or P (c = 2); B to B (c ∈ {m-1, m,
-- m+1}) or P (c = m+2); P to B (c = m - 1) or P (c = m); everything else is dead. So
--   A' = A,  B' = A + 3B + P,  P' = A + B + P,  with (A, B, P) = (1, 0, 1) at length 1,
-- and a(n) = A + B. Eliminating P gives a(n+2) = 4a(n+1) - 2a(n) with a(1) = 1, a(2) = 3,
-- which is the recurrence of A007052.

namespace OMA.S_oeis_a332872

/-! ## Words with letters below `R` -/

section words
variable {n R : ℕ}

/-- Each letter is at least every earlier letter minus one. -/
def Val (w : Fin n → Fin R) : Prop := ∀ x y : Fin n, y < x → (w y).val ≤ (w x).val + 1

/-- The largest letter. -/
def mx (w : Fin n → Fin R) : ℕ := Finset.univ.sup fun x => (w x).val

/-- Every value up to the largest letter occurs. -/
def Comp (w : Fin n → Fin R) : Prop := ∀ v < mx w + 1, ∃ x, (w x).val = v

/-- Every value up to the largest letter occurs except the one just below it. -/
def Pend (w : Fin n → Fin R) : Prop :=
  1 ≤ mx w ∧ (∀ v < mx w + 1, v ≠ mx w - 1 → ∃ x, (w x).val = v) ∧ ∀ x, (w x).val ≠ mx w - 1

instance (w : Fin n → Fin R) : Decidable (Val w) := by unfold Val; infer_instance
instance (w : Fin n → Fin R) : Decidable (Comp w) := by unfold Comp; infer_instance
instance (w : Fin n → Fin R) : Decidable (Pend w) := by unfold Pend; infer_instance

lemma le_mx (w : Fin n → Fin R) (x : Fin n) : (w x).val ≤ mx w :=
  Finset.le_sup (f := fun x => (w x).val) (Finset.mem_univ x)

lemma mx_le (w : Fin n → Fin R) (b : ℕ) (h : ∀ x, (w x).val ≤ b) : mx w ≤ b :=
  Finset.sup_le (fun x _ => h x)

lemma mx_mem (w : Fin (n + 1) → Fin R) : ∃ x, (w x).val = mx w := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n + 1)))
    Finset.univ_nonempty (fun x => (w x).val)
  exact ⟨x, hx.symm⟩

lemma mx_snoc (w : Fin (n + 1) → Fin R) (c : Fin R) :
    mx (Fin.snoc w c : Fin (n + 2) → Fin R) = max (mx w) c.val := by
  apply le_antisymm
  · apply mx_le
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp
    · simp only [Fin.snoc_castSucc]; exact le_max_of_le_left (le_mx w i)
  · apply max_le
    · apply mx_le; intro i
      have := le_mx (Fin.snoc w c : Fin (n + 2) → Fin R) (Fin.castSucc i)
      simpa using this
    · have := le_mx (Fin.snoc w c : Fin (n + 2) → Fin R) (Fin.last _)
      simpa using this

lemma val_snoc (w : Fin (n + 1) → Fin R) (c : Fin R) :
    Val (Fin.snoc w c : Fin (n + 2) → Fin R) ↔ Val w ∧ mx w ≤ c.val + 1 := by
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, mx_le _ _ (fun y => ?_)⟩
    · have := h (Fin.castSucc x) (Fin.castSucc y) (Fin.castSucc_lt_castSucc_iff.2 hxy)
      simpa using this
    · have := h (Fin.last _) (Fin.castSucc y) (Fin.castSucc_lt_last y)
      simpa using this
  · rintro ⟨h1, h2⟩ x y hxy
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => exact absurd hxy (lt_irrefl _)
      | cast j => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact (le_mx w j).trans h2
    | cast i =>
      induction y using Fin.lastCases with
      | last => exact absurd hxy (not_lt.2 (Fin.castSucc_lt_last i).le)
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact h1 i j (Fin.castSucc_lt_castSucc_iff.1 hxy)

lemma occ_snoc (w : Fin (n + 1) → Fin R) (c : Fin R) (v : ℕ) :
    (∃ x, ((Fin.snoc w c : Fin (n + 2) → Fin R) x).val = v) ↔ (∃ x, (w x).val = v) ∨ c.val = v := by
  constructor
  · rintro ⟨x, hx⟩
    induction x using Fin.lastCases with
    | last => right; simpa using hx
    | cast i => left; exact ⟨i, by simpa using hx⟩
  · rintro (⟨x, hx⟩ | hc)
    · exact ⟨Fin.castSucc x, by simpa using hx⟩
    · exact ⟨Fin.last _, by simpa using hc⟩

/-- How the state changes when a letter is appended. -/
lemma trans_comp (w : Fin (n + 1) → Fin R) (c : Fin R) (hw : Comp w) (hc : mx w ≤ c.val + 1) :
    (Comp (Fin.snoc w c : Fin (n + 2) → Fin R) ↔ c.val ≤ mx w + 1) ∧
    (Pend (Fin.snoc w c : Fin (n + 2) → Fin R) ↔ c.val = mx w + 2) := by
  have hm := mx_snoc w c
  obtain ⟨x0, hx0⟩ := mx_mem w
  constructor
  · constructor
    · intro h
      by_contra hn
      obtain ⟨x, hx⟩ := h (mx w + 1) (by rw [hm]; omega)
      rcases (occ_snoc w c _).1 ⟨x, hx⟩ with ⟨y, hy⟩ | hy
      · have := le_mx w y; omega
      · omega
    · intro h v hv
      rw [hm] at hv
      rw [occ_snoc]
      by_cases hvm : v ≤ mx w
      · left; exact hw v (by omega)
      · right; omega
  · constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hm] at h1 h2 h3
      by_contra hn
      by_cases hcm : c.val ≤ mx w
      · rw [max_eq_left hcm] at h2 h3
        have : mx w - 1 < mx w + 1 := by omega
        obtain ⟨x, hx⟩ := hw (mx w - 1) this
        exact h3 (Fin.castSucc x) (by simpa using hx)
      · rw [max_eq_right (by omega)] at h2 h3
        rcases (show c.val = mx w + 1 ∨ mx w + 3 ≤ c.val by omega) with h | h
        · exact h3 (Fin.castSucc x0) (by simp [hx0]; omega)
        · obtain ⟨x, hx⟩ := h2 (mx w + 1) (by omega) (by omega)
          rcases (occ_snoc w c _).1 ⟨x, hx⟩ with ⟨y, hy⟩ | hy
          · have := le_mx w y; omega
          · omega
    · intro h
      unfold Pend
      rw [hm, max_eq_right (by omega)]
      refine ⟨by omega, fun v hv hv' => ?_, fun x => ?_⟩
      · rw [occ_snoc]
        by_cases hvm : v ≤ mx w
        · left; exact hw v (by omega)
        · right; omega
      · induction x using Fin.lastCases with
        | last => simp; omega
        | cast i => simp only [Fin.snoc_castSucc]; have := le_mx w i; omega

lemma trans_pend (w : Fin (n + 1) → Fin R) (c : Fin R) (hw : Pend w) (hc : mx w ≤ c.val + 1) :
    (Comp (Fin.snoc w c : Fin (n + 2) → Fin R) ↔ c.val = mx w - 1) ∧
    (Pend (Fin.snoc w c : Fin (n + 2) → Fin R) ↔ c.val = mx w) := by
  obtain ⟨p1, p2, p3⟩ := hw
  have hm := mx_snoc w c
  obtain ⟨x0, hx0⟩ := mx_mem w
  constructor
  · constructor
    · intro h
      by_contra hn
      obtain ⟨x, hx⟩ := h (mx w - 1) (by rw [hm]; omega)
      rcases (occ_snoc w c _).1 ⟨x, hx⟩ with ⟨y, hy⟩ | hy
      · exact p3 y hy
      · exact hn hy
    · intro h v hv
      rw [hm, max_eq_left (by omega)] at hv
      rw [occ_snoc]
      by_cases hv1 : v = mx w - 1
      · right; omega
      · left; exact p2 v hv hv1
  · constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hm] at h1 h2 h3
      by_contra hn
      rcases (show c.val = mx w - 1 ∨ mx w < c.val by omega) with h | h
      · rw [max_eq_left (by omega)] at h3
        exact h3 (Fin.last _) (by simpa using h)
      · rw [max_eq_right h.le] at h2 h3
        obtain ⟨x, hx⟩ := h2 (mx w - 1) (by omega) (by omega)
        rcases (occ_snoc w c _).1 ⟨x, hx⟩ with ⟨y, hy⟩ | hy
        · exact p3 y hy
        · omega
    · intro h
      unfold Pend
      rw [hm, max_eq_left (by omega)]
      refine ⟨p1, fun v hv hv' => ?_, fun x => ?_⟩
      · rw [occ_snoc]; left; exact p2 v hv hv'
      · induction x using Fin.lastCases with
        | last => simp; omega
        | cast i => simp only [Fin.snoc_castSucc]; exact p3 i

lemma trans_dead (w : Fin (n + 1) → Fin R) (c : Fin R) (hc : mx w ≤ c.val + 1)
    (h1 : ¬ Comp w) (h2 : ¬ Pend w) :
    ¬ Comp (Fin.snoc w c : Fin (n + 2) → Fin R) ∧ ¬ Pend (Fin.snoc w c : Fin (n + 2) → Fin R) := by
  have hm := mx_snoc w c
  obtain ⟨x0, hx0⟩ := mx_mem w
  -- a value below `mx w - 1` is missing from `w`
  have key : ∃ v, v + 1 < mx w ∧ ∀ x, (w x).val ≠ v := by
    by_contra hk
    push Not at hk
    by_cases hm1 : ∃ x, (w x).val = mx w - 1
    · apply h1
      intro v hv
      by_cases hvm : v + 1 < mx w
      · obtain ⟨x, hx⟩ := hk v hvm; exact ⟨x, hx⟩
      · rcases (show v = mx w - 1 ∨ v = mx w by omega) with rfl | rfl
        · exact hm1
        · exact ⟨x0, hx0⟩
    · apply h2
      push Not at hm1
      refine ⟨?_, fun v hv hv' => ?_, hm1⟩
      · by_contra h0
        exact hm1 x0 (by omega)
      · by_cases hvm : v + 1 < mx w
        · exact hk v hvm
        · exact ⟨x0, by omega⟩
  obtain ⟨v, hv, hvx⟩ := key
  have hmiss : ∀ x, ((Fin.snoc w c : Fin (n + 2) → Fin R) x).val ≠ v := by
    intro x
    induction x using Fin.lastCases with
    | last => simp; omega
    | cast i => simp only [Fin.snoc_castSucc]; exact hvx i
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h v (by rw [hm]; omega)
    exact hmiss x hx
  · rintro ⟨-, h, -⟩
    obtain ⟨x, hx⟩ := h v (by rw [hm]; omega) (by rw [hm]; omega)
    exact hmiss x hx

end words

/-! ## Counting words by state -/

section count
variable {R : ℕ}

/-- The three live states: complete with largest letter 0, complete with a larger largest
letter, and pending. -/
def SA {n : ℕ} (w : Fin n → Fin R) : Prop := Val w ∧ Comp w ∧ mx w = 0
def SB {n : ℕ} (w : Fin n → Fin R) : Prop := Val w ∧ Comp w ∧ 1 ≤ mx w
def SP {n : ℕ} (w : Fin n → Fin R) : Prop := Val w ∧ Pend w

instance {n : ℕ} (w : Fin n → Fin R) : Decidable (SA w) := by unfold SA; infer_instance
instance {n : ℕ} (w : Fin n → Fin R) : Decidable (SB w) := by unfold SB; infer_instance
instance {n : ℕ} (w : Fin n → Fin R) : Decidable (SP w) := by unfold SP; infer_instance

/-- The numbers of words of length `n` in each state. -/
def cA (R n : ℕ) : ℕ := (Finset.univ.filter (fun w : Fin n → Fin R => SA w)).card
def cB (R n : ℕ) : ℕ := (Finset.univ.filter (fun w : Fin n → Fin R => SB w)).card
def cP (R n : ℕ) : ℕ := (Finset.univ.filter (fun w : Fin n → Fin R => SP w)).card

lemma mx_bound_comp {n : ℕ} (w : Fin n → Fin R) (h : Comp w) : mx w + 1 ≤ n := by
  have hsub : Finset.range (mx w + 1) ⊆ Finset.univ.image (fun x => (w x).val) := by
    intro v hv
    obtain ⟨x, hx⟩ := h v (Finset.mem_range.1 hv)
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  exact this.trans (Finset.card_image_le.trans (by simp))

lemma mx_bound_pend {n : ℕ} (w : Fin n → Fin R) (h : Pend w) : mx w ≤ n := by
  obtain ⟨h1, h2, -⟩ := h
  have hsub : (Finset.range (mx w + 1)).erase (mx w - 1) ⊆
      Finset.univ.image (fun x => (w x).val) := by
    intro v hv
    rw [Finset.mem_erase, Finset.mem_range] at hv
    obtain ⟨x, hx⟩ := h2 v hv.2 hv.1
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at this
  have h3 : (Finset.univ.image (fun x => (w x).val)).card ≤ n :=
    Finset.card_image_le.trans (by simp)
  omega

lemma card_fin (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun c : Fin R => P c.val)).card = ((Finset.range R).filter P).card := by
  apply Finset.card_bij (fun c _ => c.val)
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [hc]
  · intro a _ b _ h; exact Fin.ext h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    exact ⟨⟨v, hv.1⟩, by simp [hv.2], rfl⟩

lemma card_eq_one (t : ℕ) (ht : t < R) : ((Finset.range R).filter (fun c => c = t)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨t, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by omega, h⟩

lemma card_eq_three (m : ℕ) (hm : 1 ≤ m) (ht : m + 1 < R) :
    ((Finset.range R).filter (fun c => m - 1 ≤ c ∧ c ≤ m + 1)).card = 3 := by
  have : (Finset.range R).filter (fun c => m - 1 ≤ c ∧ c ≤ m + 1) = Finset.Icc (m - 1) (m + 1) := by
    ext c; simp; omega
  rw [this, Nat.card_Icc]; omega

/-- The number of letters that lead from a word to each state. -/
lemma per_word {n : ℕ} (w : Fin (n + 1) → Fin R) (hR : n + 4 ≤ R) :
    (Finset.univ.filter (fun c => SA (Fin.snoc w c : Fin (n + 2) → Fin R))).card =
      (if SA w then 1 else 0) ∧
    (Finset.univ.filter (fun c => SB (Fin.snoc w c : Fin (n + 2) → Fin R))).card =
      (if SA w then 1 else 0) + (if SB w then 3 else 0) + (if SP w then 1 else 0) ∧
    (Finset.univ.filter (fun c => SP (Fin.snoc w c : Fin (n + 2) → Fin R))).card =
      (if SA w then 1 else 0) + (if SB w then 1 else 0) + (if SP w then 1 else 0) := by
  -- the three filters, as conditions on the letter
  have key : ∀ (Q : ℕ → Prop) [DecidablePred Q] (T : (Fin (n + 2) → Fin R) → Prop)
      [DecidablePred T], (∀ c : Fin R, T (Fin.snoc w c) ↔ Q c.val) →
      (Finset.univ.filter (fun c => T (Fin.snoc w c : Fin (n + 2) → Fin R))).card =
        ((Finset.range R).filter Q).card := by
    intro Q _ T _ h
    rw [← card_fin Q]
    congr 1; ext c; simp [h c]
  by_cases hV : Val w
  swap
  · have hn : ∀ T : (Fin (n + 2) → Fin R) → Prop, (∀ u, T u → Val u) →
        ∀ c : Fin R, T (Fin.snoc w c) ↔ False := fun T hT c =>
      ⟨fun h => hV ((val_snoc w c).1 (hT _ h)).1, False.elim⟩
    have e : ¬ SA w ∧ ¬ SB w ∧ ¬ SP w := ⟨fun h => hV h.1, fun h => hV h.1, fun h => hV h.1⟩
    simp only [e.1, e.2.1, e.2.2, if_false, add_zero]
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [key (fun _ => False) _ (hn _ (fun u h => h.1))]; simp
  by_cases hC : Comp w
  · have hb := mx_bound_comp w hC
    rcases Nat.eq_zero_or_pos (mx w) with h0 | h0
    · -- state A
      have e : SA w ∧ ¬ SB w ∧ ¬ SP w :=
        ⟨⟨hV, hC, h0⟩, fun h => by have := h.2.2; omega, fun h => by have := h.2.1; omega⟩
      simp only [e.1, e.2.1, e.2.2, if_true, if_false, add_zero]
      have tc := fun c => trans_comp w c hC (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [key (fun c => c = 0) _ (fun c => by
          rw [SA, val_snoc, mx_snoc, (tc c).1, h0]; constructor
          · rintro ⟨-, -, h⟩; omega
          · intro h; refine ⟨⟨hV, by omega⟩, by omega, by omega⟩)]
        exact card_eq_one 0 (by omega)
      · rw [key (fun c => c = 1) _ (fun c => by
          rw [SB, val_snoc, mx_snoc, (tc c).1, h0]; constructor
          · rintro ⟨-, h1, h2⟩; omega
          · intro h; refine ⟨⟨hV, by omega⟩, by omega, by omega⟩)]
        exact card_eq_one 1 (by omega)
      · rw [key (fun c => c = 2) _ (fun c => by
          rw [SP, val_snoc, (tc c).2, h0]; constructor
          · rintro ⟨-, h1⟩; omega
          · intro h; refine ⟨⟨hV, by omega⟩, by omega⟩)]
        exact card_eq_one 2 (by omega)
    · -- state B
      have e : ¬ SA w ∧ SB w ∧ ¬ SP w :=
        ⟨fun h => by have := h.2.2; omega, ⟨hV, hC, h0⟩, fun h => by
          obtain ⟨x, hx⟩ := hC (mx w - 1) (by omega); exact h.2.2.2 x hx⟩
      simp only [e.1, e.2.1, e.2.2, if_true, if_false, zero_add, add_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [key (fun _ => False) _ (fun c => by
          rw [SA, mx_snoc]; constructor
          · rintro ⟨-, -, h⟩; omega
          · intro h; exact h.elim)]
        simp
      · rw [key (fun c => mx w - 1 ≤ c ∧ c ≤ mx w + 1) _ (fun c => by
          rw [SB, val_snoc, mx_snoc]; constructor
          · rintro ⟨⟨-, h1⟩, h2, -⟩
            exact ⟨by omega, ((trans_comp w c hC h1).1).1 h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨hV, by omega⟩, ((trans_comp w c hC (by omega)).1).2 h2, by omega⟩)]
        exact card_eq_three (mx w) h0 (by omega)
      · rw [key (fun c => c = mx w + 2) _ (fun c => by
          rw [SP, val_snoc]; constructor
          · rintro ⟨⟨-, h1⟩, h2⟩; exact ((trans_comp w c hC h1).2).1 h2
          · intro h; exact ⟨⟨hV, by omega⟩, ((trans_comp w c hC (by omega)).2).2 h⟩)]
        exact card_eq_one _ (by omega)
  · by_cases hPd : Pend w
    · -- state P
      have hb := mx_bound_pend w hPd
      have h1m := hPd.1
      have e : ¬ SA w ∧ ¬ SB w ∧ SP w := ⟨fun h => hC h.2.1, fun h => hC h.2.1, ⟨hV, hPd⟩⟩
      simp only [e.1, e.2.1, e.2.2, if_true, if_false, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · rw [key (fun _ => False) _ (fun c => by
          rw [SA, mx_snoc]; constructor
          · rintro ⟨-, -, h⟩; omega
          · intro h; exact h.elim)]
        simp
      · rw [key (fun c => c = mx w - 1) _ (fun c => by
          rw [SB, val_snoc, mx_snoc]; constructor
          · rintro ⟨⟨-, h1⟩, h2, -⟩; exact ((trans_pend w c hPd h1).1).1 h2
          · intro h; exact ⟨⟨hV, by omega⟩, ((trans_pend w c hPd (by omega)).1).2 h, by omega⟩)]
        exact card_eq_one _ (by omega)
      · rw [key (fun c => c = mx w) _ (fun c => by
          rw [SP, val_snoc]; constructor
          · rintro ⟨⟨-, h1⟩, h2⟩; exact ((trans_pend w c hPd h1).2).1 h2
          · intro h; exact ⟨⟨hV, by omega⟩, ((trans_pend w c hPd (by omega)).2).2 h⟩)]
        exact card_eq_one _ (by omega)
    · -- a dead word
      have e : ¬ SA w ∧ ¬ SB w ∧ ¬ SP w := ⟨fun h => hC h.2.1, fun h => hC h.2.1, fun h => hPd h.2⟩
      simp only [e.1, e.2.1, e.2.2, if_false, add_zero]
      have hd := fun c (h : mx w ≤ (c : Fin R).val + 1) => trans_dead w c h hC hPd
      refine ⟨?_, ?_, ?_⟩
      · rw [key (fun _ => False) _ (fun c => ⟨fun h => ((hd c ((val_snoc w c).1 h.1).2).1 h.2.1).elim,
          False.elim⟩)]; simp
      · rw [key (fun _ => False) _ (fun c => ⟨fun h => ((hd c ((val_snoc w c).1 h.1).2).1 h.2.1).elim,
          False.elim⟩)]; simp
      · rw [key (fun _ => False) _ (fun c => ⟨fun h => ((hd c ((val_snoc w c).1 h.1).2).2 h.2).elim,
          False.elim⟩)]; simp

lemma sum_snoc {n : ℕ} (g : (Fin (n + 1) → Fin R) → ℕ) :
    ∑ f : Fin (n + 1) → Fin R, g f = ∑ w : Fin n → Fin R, ∑ c : Fin R, g (Fin.snoc w c) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ => Fin R)) _ _ (fun _ => rfl)).symm

lemma card_snoc {n : ℕ} (T : (Fin (n + 1) → Fin R) → Prop) [DecidablePred T] :
    (Finset.univ.filter T).card =
      ∑ w : Fin n → Fin R, (Finset.univ.filter (fun c => T (Fin.snoc w c))).card := by
  rw [Finset.card_filter, sum_snoc]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.card_filter]

lemma recs (n : ℕ) (hR : n + 4 ≤ R) :
    cA R (n + 2) = cA R (n + 1) ∧ cB R (n + 2) = cA R (n + 1) + 3 * cB R (n + 1) + cP R (n + 1) ∧
    cP R (n + 2) = cA R (n + 1) + cB R (n + 1) + cP R (n + 1) := by
  have h := fun w => per_word (R := R) (n := n) w hR
  simp only [cA, cB, cP]
  refine ⟨?_, ?_, ?_⟩
  · rw [card_snoc, Finset.sum_congr rfl (fun w _ => (h w).1), ← Finset.card_filter]
  · rw [card_snoc, Finset.sum_congr rfl (fun w _ => (h w).2.1), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    ring
  · rw [card_snoc, Finset.sum_congr rfl (fun w _ => (h w).2.2), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]

lemma base (hR : 3 ≤ R) : cA R 1 = 1 ∧ cB R 1 = 0 ∧ cP R 1 = 1 := by
  have e : ∀ T : (Fin 1 → Fin R) → Prop, ∀ [DecidablePred T],
      (Finset.univ.filter T).card = (Finset.univ.filter (fun c : Fin R => T (fun _ => c))).card := by
    intro T _
    apply Finset.card_bij (fun w _ => w 0)
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      convert hw using 1; funext x; rw [Subsingleton.elim x 0]
    · intro a _ b _ h; funext x; rw [Subsingleton.elim x 0]; exact h
    · intro c hc
      refine ⟨fun _ => c, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc
  have hmx : ∀ c : Fin R, mx (fun _ : Fin 1 => c) = c.val := fun c => by
    simp [mx]
  have hval : ∀ c : Fin R, Val (fun _ : Fin 1 => c) := fun c x y h => by
    rw [Subsingleton.elim x y] at h; exact absurd h (lt_irrefl _)
  have hcomp : ∀ c : Fin R, Comp (fun _ : Fin 1 => c) ↔ c.val = 0 := fun c => by
    unfold Comp; rw [hmx]; constructor
    · intro h; obtain ⟨x, hx⟩ := h 0 (by omega); simpa using hx
    · intro h v hv; exact ⟨0, by simp; omega⟩
  have hpend : ∀ c : Fin R, Pend (fun _ : Fin 1 => c) ↔ c.val = 1 := fun c => by
    unfold Pend; rw [hmx]; constructor
    · rintro ⟨h1, h2, h3⟩
      by_contra hn
      obtain ⟨x, hx⟩ := h2 0 (by omega) (by omega)
      simp at hx; omega
    · intro h; refine ⟨by omega, fun v hv hv' => ⟨0, by simp; omega⟩, fun x => by simp; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [cA, e]
    have : Finset.univ.filter (fun c : Fin R => SA (fun _ : Fin 1 => c)) =
        Finset.univ.filter (fun c : Fin R => c.val = 0) := by
      apply Finset.filter_congr
      intro c _
      simp only [SA, hcomp, hmx]
      exact ⟨fun h => h.2.2, fun h => ⟨hval c, h, h⟩⟩
    rw [this, card_fin (fun v => v = 0), card_eq_one 0 (by omega)]
  · rw [cB, e, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ h
    simp only [SB, hmx] at h
    have := (hcomp c).1 h.2.1; omega
  · rw [cP, e]
    have : Finset.univ.filter (fun c : Fin R => SP (fun _ : Fin 1 => c)) =
        Finset.univ.filter (fun c : Fin R => c.val = 1) := by
      apply Finset.filter_congr
      intro c _
      simp only [SP, hpend]
      exact ⟨fun h => h.2, fun h => ⟨hval c, h⟩⟩
    rw [this, card_fin (fun v => v = 1), card_eq_one 1 (by omega)]

end count

/-! ## Back to ordered set partitions -/

lemma a_eq_words (N R : ℕ) (hN : 1 ≤ N) (hR : N + 1 ≤ R) :
    a N = (Finset.univ.filter (fun w : Fin N → Fin R => Val w ∧ Comp w)).card := by
  rw [a, ← Finset.card_sigma]
  refine Finset.card_bij (fun (p : Σ k : ℕ, (Fin N → Fin k)) hp => fun x => Fin.castLE (by
      have := Finset.mem_range.1 (Finset.mem_sigma.1 hp).1; omega) (p.2 x)) ?_ ?_ ?_
  · rintro ⟨k, f⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    obtain ⟨hk, hs, hg⟩ := hp
    have x0 : Fin N := ⟨0, hN⟩
    have hk1 := (f x0).isLt
    have hmx : mx (fun x => Fin.castLE (show k ≤ R by omega) (f x)) = k - 1 := by
      apply le_antisymm
      · apply mx_le; intro x; simp only [Fin.val_castLE]; have := (f x).isLt; omega
      · obtain ⟨x, hx⟩ := hs ⟨k - 1, by omega⟩
        have := le_mx (fun x => Fin.castLE (show k ≤ R by omega) (f x)) x
        simp only [Fin.val_castLE, hx] at this
        exact this
    refine ⟨fun x y hxy => ?_, fun v hv => ?_⟩
    · simp only [Fin.val_castLE]
      by_contra h
      exact hg x y (by omega) hxy
    · rw [hmx] at hv
      obtain ⟨x, hx⟩ := hs ⟨v, by omega⟩
      exact ⟨x, by simp [hx]⟩
  · rintro ⟨k, f⟩ hp ⟨k', f'⟩ hp' h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hp'
    have x0 : Fin N := ⟨0, hN⟩
    have hk1 := (f x0).isLt
    have hk1' := (f' x0).isLt
    have hval : ∀ x, (f x).val = (f' x).val := fun x => by
      have := congrFun h x
      simpa using congrArg Fin.val this
    have hk : k = k' := by
      apply le_antisymm
      · obtain ⟨x, hx⟩ := hp.2.1 ⟨k - 1, by omega⟩
        have := (f' x).isLt
        rw [← hval x, hx] at this
        simp only at this
        omega
      · obtain ⟨x, hx⟩ := hp'.2.1 ⟨k' - 1, by omega⟩
        have := (f x).isLt
        rw [hval x, hx] at this
        simp only at this
        omega
    subst hk
    have : f = f' := funext fun x => Fin.ext (hval x)
    subst this
    rfl
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hv, hc⟩ := hw
    have hb := mx_bound_comp w hc
    refine ⟨⟨mx w + 1, fun x => ⟨(w x).val, Nat.lt_succ_of_le (le_mx w x)⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨by omega, fun v => ?_, fun x y hxy hyx => ?_⟩
      · obtain ⟨x, hx⟩ := hc v.val v.isLt
        exact ⟨x, Fin.ext hx⟩
      · have := hv x y hyx
        simp only at hxy
        omega
    · funext x
      exact Fin.ext (by simp)

lemma comp_split (N R : ℕ) :
    (Finset.univ.filter (fun w : Fin N → Fin R => Val w ∧ Comp w)).card = cA R N + cB R N := by
  rw [cA, cB, ← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    unfold SA SB
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos (mx w) with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    unfold SA SB at *
    obtain ⟨-, -, h1⟩ := h1
    obtain ⟨-, -, h2⟩ := h2
    omega

theorem main_proof : ∀ n : ℕ, (a (n + 1) : ℤ) = A007052 n := by
  intro n
  have hrec := fun m (hm : m + 4 ≤ n + 5) => recs (R := n + 5) m hm
  obtain ⟨b1, b2, b3⟩ := base (R := n + 5) (by omega)
  have hA : ∀ L, 1 ≤ L → L ≤ n + 3 → cA (n + 5) L = 1 := by
    intro L h1 h2
    induction L with
    | zero => omega
    | succ L ih =>
      rcases L with _ | L
      · exact b1
      · rw [(hrec L (by omega)).1]; exact ih (by omega) (by omega)
  have ha : ∀ L, 1 ≤ L → L ≤ n + 3 → a L = cA (n + 5) L + cB (n + 5) L := fun L h1 h2 => by
    rw [a_eq_words L (n + 5) h1 (by omega), comp_split]
  have key : ∀ k, k ≤ n → (a (k + 1) : ℤ) = A007052 k ∧
      (k + 1 ≤ n → (a (k + 2) : ℤ) = A007052 (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun _ => ?_⟩
      · rw [ha 1 le_rfl (by omega), b1, b2]; rfl
      · have r0 := (hrec 0 (by omega)).2.1
        simp only [Nat.zero_add] at r0
        have a2 := hA 2 (by omega) (by omega)
        rw [ha 2 (by omega) (by omega), show A007052 1 = 3 from rfl]
        push_cast
        omega
    | succ k ih =>
      intro hk
      obtain ⟨e0, e1⟩ := ih (by omega)
      have e1 := e1 (by omega)
      refine ⟨e1, fun h => ?_⟩
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega]
      have r2 := hrec (k + 1) (by omega)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at r2
      have r1 := hrec k (by omega)
      have hA2 : A007052 (k + 2) = 4 * A007052 (k + 1) - 2 * A007052 k := rfl
      rw [ha (k + 3) (by omega) (by omega)]
      rw [ha (k + 2) (by omega) (by omega)] at e1
      rw [ha (k + 1) (by omega) (by omega)] at e0
      have a1 := hA (k + 1) (by omega) (by omega)
      have a2 := hA (k + 2) (by omega) (by omega)
      have a3 := hA (k + 3) (by omega) (by omega)
      obtain ⟨-, r2b, -⟩ := r2
      obtain ⟨-, r1b, r1p⟩ := r1
      push_cast at e0 e1 ⊢
      omega
  exact (key n le_rfl).1

end OMA.S_oeis_a332872

theorem OMA.solution : type_of% @OMA.S_oeis_a332872.main :=
  OMA.S_oeis_a332872.main_proof
