import OMAStatements.S_oeis_a300789
import Mathlib

/-! Proof of OEIS A300789 (Wiseman conjecture): a Young diagram has a domino tiling iff the
signed count of its odd rows vanishes. Necessity: checkerboard sum over the cells is zero for
a tiling. Sufficiency: induction on the number of cells, removing a horizontal or vertical
domino at a row end; a diagram without removable domino is a staircase, whose signed count is
nonzero. -/

namespace OMA.P_oeis_a300789

open OMA.S_oeis_a300789 Finset

/-- cells of a row-length function, restricted to the first k rows. -/
def cellsF (k : ℕ) (r : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion (fun i => (range (r i)).image (fun j => (i, j)))

lemma mem_cellsF {k : ℕ} {r : ℕ → ℕ} {c : ℕ × ℕ} : c ∈ cellsF k r ↔ c.1 < k ∧ c.2 < r c.1 := by
  obtain ⟨a, b⟩ := c
  simp only [cellsF, mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; exact ⟨hi, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨a, h1, b, h2, rfl, rfl⟩

def w (c : ℕ × ℕ) : ℤ := (-1) ^ (c.1 + c.2)

def sgn (k : ℕ) (r : ℕ → ℕ) : ℤ := ∑ i ∈ range k, (-1) ^ i * (if Odd (r i) then 1 else 0)

lemma alt_sum (n : ℕ) : ∑ j ∈ range n, ((-1 : ℤ) ^ j) = if Odd n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd n with h | h
    · have h1 : Odd (n + 1) := h.add_one
      have h2 : ¬ Odd n := Nat.not_odd_iff_even.mpr h
      rw [if_neg h2, if_pos h1, h.neg_one_pow]; ring
    · have h1 : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr h.add_one
      rw [if_pos h, if_neg h1, h.neg_one_pow]; ring

lemma sum_w (k : ℕ) (r : ℕ → ℕ) : ∑ c ∈ cellsF k r, w c = sgn k r := by
  unfold cellsF sgn
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image (by intro x _ y _ h; simpa using h)]
    simp only [w, pow_add]
    rw [← mul_sum, alt_sum]
  · intro i _ i' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨j, _, rfl⟩ := h1
    obtain ⟨j', _, h⟩ := h2
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm

lemma adj_ne {c d : ℕ × ℕ} (h : Adjacent c d) : c ≠ d := by
  obtain ⟨a, b⟩ := c; obtain ⟨a', b'⟩ := d
  simp only [Adjacent] at h
  intro e; simp only [Prod.mk.injEq] at e; omega

lemma adj_w {c d : ℕ × ℕ} (h : Adjacent c d) : w c + w d = 0 := by
  obtain ⟨a, b⟩ := c; obtain ⟨a', b'⟩ := d
  simp only [Adjacent] at h
  simp only [w]
  rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
  · subst h; rw [show a + (b + 1) = a + b + 1 by ring, pow_succ]; ring
  · subst h; rw [show a + (b' + 1) = a + b' + 1 by ring, pow_succ]; ring
  · subst h; rw [show a + 1 + b = a + b + 1 by ring, pow_succ]; ring
  · subst h; rw [show a' + 1 + b = a' + b + 1 by ring, pow_succ]; ring

/-- Necessity: a tileable diagram has zero signed sum. -/
lemma sgn_zero_of_tileable (k : ℕ) (r : ℕ → ℕ) (f : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ c ∈ cellsF k r, f c ∈ cellsF k r ∧ f (f c) = c ∧ Adjacent c (f c)) :
    sgn k r = 0 := by
  rw [← sum_w]
  exact sum_involution (fun c _ => f c) (fun c hc => adj_w (hf c hc).2.2)
    (fun c hc _ => (adj_ne (hf c hc).2.2).symm) (fun c hc => (hf c hc).1)
    (fun c hc => (hf c hc).2.1)

/-- Generic extension step. -/
lemma step (k : ℕ) (r r' : ℕ → ℕ) (p q : ℕ × ℕ) (hpq : Adjacent p q)
    (mem : ∀ c, c ∈ cellsF k r ↔ (c ∈ cellsF k r' ∨ c = p ∨ c = q))
    (hp : p ∉ cellsF k r') (hq : q ∉ cellsF k r') :
    (cellsF k r).card = (cellsF k r').card + 2 ∧ sgn k r = sgn k r' ∧
    ((∃ f : ℕ × ℕ → ℕ × ℕ, ∀ c ∈ cellsF k r', f c ∈ cellsF k r' ∧ f (f c) = c ∧ Adjacent c (f c))
     → ∃ f : ℕ × ℕ → ℕ × ℕ, ∀ c ∈ cellsF k r, f c ∈ cellsF k r ∧ f (f c) = c ∧
        Adjacent c (f c)) := by
  have hne : p ≠ q := adj_ne hpq
  have hset : cellsF k r = insert p (insert q (cellsF k r')) := by
    ext c; rw [mem, mem_insert, mem_insert]; tauto
  have hq' : q ∉ insert q (cellsF k r') → False := fun h => h (mem_insert_self _ _)
  have hp' : p ∉ insert q (cellsF k r') := by
    rw [mem_insert]; push Not; exact ⟨hne, hp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hset, card_insert_of_notMem hp', card_insert_of_notMem hq]
  · rw [← sum_w, ← sum_w, hset, sum_insert hp', sum_insert hq, ← add_assoc, adj_w hpq, zero_add]
  · rintro ⟨f, hf⟩
    have hqp : Adjacent q p := by
      obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
      simp only [Adjacent] at hpq ⊢; omega
    refine ⟨fun c => if c = p then q else if c = q then p else f c, ?_⟩
    intro c hc
    rw [mem] at hc
    by_cases h1 : c = p
    · subst h1; simp [mem, hpq]
    by_cases h2 : c = q
    · subst h2; simp [mem, Ne.symm hne, hqp]
    have hc' : c ∈ cellsF k r' := by tauto
    obtain ⟨m1, m2, m3⟩ := hf c hc'
    have n1 : f c ≠ p := fun e => hp (e ▸ m1)
    have n2 : f c ≠ q := fun e => hq (e ▸ m1)
    simp only [h1, h2, n1, n2, if_false, m2]
    exact ⟨(mem _).2 (Or.inl m1), trivial, m3⟩

lemma const_of_eq (r : ℕ → ℕ) (hanti : Antitone r)
    (h2 : ∀ i, r i = r (i + 1) → r (i + 1) ≤ r (i + 2)) (j : ℕ) (hj : r j = r (j + 1)) :
    ∀ t, r (j + t) = r j := by
  have key : ∀ t, r (j + t) = r (j + t + 1) := by
    intro t
    induction t with
    | zero => simpa using hj
    | succ t ih =>
      have a := h2 (j + t) ih
      have b := hanti (show j + t + 1 ≤ j + t + 2 by omega)
      rw [show j + (t + 1) = j + t + 1 by ring, show j + t + 1 + 1 = j + t + 2 by ring]
      omega
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [← ih, key t]; rfl

lemma staircase_sgn (m : ℕ) (hm : 0 < m) :
    sgn m (fun i => m - i) ≠ 0 := by
  unfold sgn
  intro h
  have h' : (-1 : ℤ) ^ (m - 1) * ∑ i ∈ range m, (-1) ^ i * (if Odd (m - i) then 1 else 0) = 0 := by
    rw [h, mul_zero]
  rw [mul_sum] at h'
  have hterm : ∀ i ∈ range m, (-1 : ℤ) ^ (m - 1) * ((-1) ^ i * (if Odd (m - i) then 1 else 0)) =
      if Odd (m - i) then 1 else 0 := by
    intro i hi
    rw [mem_range] at hi
    split_ifs with ho
    · obtain ⟨t, ht⟩ := ho
      have : m - 1 = 2 * t + i := by omega
      rw [this, pow_add, pow_mul]; simp only [neg_one_sq, one_pow, one_mul, mul_one]
      rw [← pow_add, ← two_mul, pow_mul]; simp
    · simp
  rw [sum_congr rfl hterm] at h'
  have hnn : ∀ i ∈ range m, (0 : ℤ) ≤ if Odd (m - i) then 1 else 0 := by
    intro i _; split_ifs <;> norm_num
  have := (sum_eq_zero_iff_of_nonneg hnn).1 h' (m - 1) (by rw [mem_range]; omega)
  rw [if_pos (by rw [show m - (m - 1) = 1 by omega]; exact odd_one)] at this
  exact one_ne_zero this

lemma exists_removable (k : ℕ) (r : ℕ → ℕ) (hanti : Antitone r) (hk : ∀ i, k ≤ i → r i = 0)
    (hS : sgn k r = 0) (hpos : 0 < r 0) :
    (∃ i, r (i + 1) + 2 ≤ r i) ∨ (∃ i, r i = r (i + 1) ∧ r (i + 2) < r (i + 1)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hstair : ∀ i, r i = r 0 - i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have a := h1 i
      have b := hanti (show i ≤ i + 1 by omega)
      by_cases hz : r i = 0
      · omega
      by_cases he : r i = r (i + 1)
      · exfalso
        have := const_of_eq r hanti h2 i he k
        rw [hk (i + k) (by omega)] at this
        omega
      · omega
  set m := r 0 with hm
  have hmk : m ≤ k := by
    by_contra hc
    have := hk k le_rfl
    rw [hstair k] at this
    omega
  have hsplit : sgn k r = sgn m (fun i => m - i) := by
    unfold sgn
    rw [show k = m + (k - m) by omega, sum_range_add]
    have h0 : ∑ x ∈ range (k - m), (-1 : ℤ) ^ (m + x) * (if Odd (r (m + x)) then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro x _
      rw [hstair (m + x), show m - (m + x) = 0 by omega]
      simp
    rw [h0, add_zero]
    apply sum_congr rfl
    intro i _
    rw [hstair i]
  exact staircase_sgn m hpos (hsplit ▸ hS)

/-- Sufficiency for row-length functions. -/
lemma tileable_of_sgn (k : ℕ) : ∀ N : ℕ, ∀ r : ℕ → ℕ, (cellsF k r).card ≤ N → Antitone r →
    (∀ i, k ≤ i → r i = 0) → sgn k r = 0 →
    ∃ f : ℕ × ℕ → ℕ × ℕ, ∀ c ∈ cellsF k r, f c ∈ cellsF k r ∧ f (f c) = c ∧ Adjacent c (f c) := by
  intro N
  induction N with
  | zero =>
    intro r hN _ _ _
    refine ⟨id, ?_⟩
    intro c hc
    have := card_eq_zero.1 (Nat.le_zero.1 hN)
    rw [this] at hc; simp at hc
  | succ N ih =>
    intro r hN hanti hk hS
    by_cases hpos : r 0 = 0
    · refine ⟨id, ?_⟩
      intro c hc
      rw [mem_cellsF] at hc
      have := hanti (Nat.zero_le c.1)
      omega
    rcases exists_removable k r hanti hk hS (Nat.pos_of_ne_zero hpos) with ⟨i, hi⟩ | ⟨i, hi1, hi2⟩
    · -- horizontal domino at the end of row i
      have hik : i < k := by
        by_contra hc; have := hk i (by omega); omega
      set r' : ℕ → ℕ := fun j => if j = i then r i - 2 else r j with hr'
      have hanti' : Antitone r' := by
        apply antitone_nat_of_succ_le
        intro n
        have := hanti (show n ≤ n + 1 by omega)
        simp only [hr']
        split_ifs with a b b <;> subst_vars <;> omega
      have hk' : ∀ j, k ≤ j → r' j = 0 := by
        intro j hj
        simp only [hr']
        split_ifs with a
        · omega
        · exact hk j hj
      obtain ⟨hcard, hsgn, hext⟩ := step k r r' (i, r i - 2) (i, r i - 1)
        (by left; exact ⟨rfl, Or.inl (by dsimp only; omega)⟩)
        (by
          intro c
          obtain ⟨a, b⟩ := c
          simp only [mem_cellsF, hr', Prod.mk.injEq]
          split_ifs with h <;> subst_vars <;> omega)
        (by simp [mem_cellsF, hr'] <;> intros <;> omega)
        (by simp [mem_cellsF, hr'] <;> intros <;> omega)
      exact hext (ih r' (by omega) hanti' hk' (hsgn ▸ hS))
    · -- vertical domino at the end of rows i, i+1
      have hik : i + 1 < k := by
        by_contra hc; have := hk (i + 1) (by omega); omega
      set r' : ℕ → ℕ := fun j => if j = i ∨ j = i + 1 then r j - 1 else r j with hr'
      have hanti' : Antitone r' := by
        apply antitone_nat_of_succ_le
        intro n
        have := hanti (show n ≤ n + 1 by omega)
        by_cases h0 : n + 1 = i
        · subst h0
          have e : ¬ n = n + 1 + 1 := by omega
          simp [hr', e]; omega
        by_cases h1 : n = i
        · subst h1; simp [hr']; omega
        by_cases h2 : n = i + 1
        · subst h2
          have e : ¬ i + 1 + 1 = i := by omega
          have h4 : r (i + 1 + 1) = r (i + 2) := rfl
          simp [hr', e]; omega
        have e1 : ¬ n + 1 = i + 1 := by omega
        simp only [hr', h0, h1, h2, e1, or_false, false_or, if_false]
        exact this
      have hk' : ∀ j, k ≤ j → r' j = 0 := by
        intro j hj
        simp only [hr']
        split_ifs with a
        · omega
        · exact hk j hj
      obtain ⟨hcard, hsgn, hext⟩ := step k r r' (i, r i - 1) (i + 1, r i - 1)
        (by right; exact ⟨rfl, Or.inl rfl⟩)
        (by
          intro c
          obtain ⟨a, b⟩ := c
          simp only [mem_cellsF, hr', Prod.mk.injEq]
          split_ifs with h
          · rcases h with h | h <;> subst_vars <;> omega
          · omega)
        (by simp [mem_cellsF, hr'] <;> intros <;> omega)
        (by simp [mem_cellsF, hr'] <;> intros <;> omega)
      exact hext (ih r' (by omega) hanti' hk' (hsgn ▸ hS))

/-- Bridging lists to row-length functions. -/
lemma young_eq (y : List ℕ) (c : ℕ × ℕ) :
    c ∈ youngDiagram y ↔ c ∈ cellsF y.length (fun i => y.getD i 0) := by
  rw [mem_cellsF]; rfl

lemma anti_of_part (y : List ℕ) (hy : y.Pairwise (· ≥ ·)) : Antitone (fun i => y.getD i 0) := by
  intro a b hab
  simp only
  by_cases hb : b < y.length
  · have ha : a < y.length := by omega
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    rcases Nat.lt_or_eq_of_le hab with h | h
    · exact List.pairwise_iff_getElem.1 hy a b ha hb h
    · subst h; rfl
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

lemma sgn_balanced (y : List ℕ) :
    sgn y.length (fun i => y.getD i 0) = 0 ↔ OddPartsBalanced y := by
  unfold sgn OddPartsBalanced
  have key : ∀ s : Finset ℕ, ∑ i ∈ s, (-1 : ℤ) ^ i * (if Odd (y.getD i 0) then 1 else 0) =
      ((s.filter (fun i => Odd (y.getD i 0) ∧ Odd (i + 1))).card : ℤ) -
      ((s.filter (fun i => Odd (y.getD i 0) ∧ Even (i + 1))).card : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, ih, filter_insert, filter_insert]
      by_cases ho : Odd (y.getD a 0)
      · rcases Nat.even_or_odd a with he | he
        · have e1 : ¬ Even (a + 1) := Nat.not_even_iff_odd.mpr he.add_one
          have e2 : Odd (a + 1) := he.add_one
          simp only [ho, e1, e2, and_false, and_true, if_false, if_true, he.neg_one_pow]
          rw [card_insert_of_notMem (by simp [ha])]; push_cast; ring
        · have e1 : Even (a + 1) := he.add_one
          have e2 : ¬ Odd (a + 1) := Nat.not_odd_iff_even.mpr he.add_one
          simp only [ho, e1, e2, and_false, and_true, if_false, if_true, he.neg_one_pow]
          rw [card_insert_of_notMem (by simp [ha])]; push_cast; ring
      · simp only [ho, false_and, if_false, mul_zero, zero_add]
  rw [key]
  constructor
  · intro h; exact_mod_cast (sub_eq_zero.1 h).symm
  · intro h; rw [h]; ring

theorem tileable_iff (y : List ℕ) (hy : IsPartition y) :
    DominoTileable (youngDiagram y) ↔ OddPartsBalanced y := by
  rw [← sgn_balanced]
  constructor
  · rintro ⟨f, hf⟩
    apply sgn_zero_of_tileable _ _ f
    intro c hc
    rw [← young_eq] at hc
    obtain ⟨a, b, d⟩ := hf c hc
    exact ⟨(young_eq y _).1 a, b, d⟩
  · intro h
    obtain ⟨f, hf⟩ := tileable_of_sgn y.length _ _ le_rfl (anti_of_part y hy.1)
      (fun i hi => List.getD_eq_default _ _ hi) h
    refine ⟨f, fun c hc => ?_⟩
    rw [young_eq] at hc
    obtain ⟨a, b, d⟩ := hf c hc
    exact ⟨(young_eq y _).2 a, b, d⟩

end OMA.P_oeis_a300789

theorem OMA.solution : type_of% @OMA.S_oeis_a300789.main := by
  ext n
  simp only [OMA.S_oeis_a300789.A300789, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hn, ht⟩
    exact ⟨y, hy, hn, (OMA.P_oeis_a300789.tileable_iff y hy).1 ht⟩
  · rintro ⟨y, hy, hn, ht⟩
    exact ⟨y, hy, hn, (OMA.P_oeis_a300789.tileable_iff y hy).2 ht⟩
