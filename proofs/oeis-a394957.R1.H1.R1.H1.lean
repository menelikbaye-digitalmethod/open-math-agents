import OMAReductions.R_oeis_a394957_R1_H1_R1

namespace A394957H1

open OMA.S_oeis_a394957

-- Step 1: Build Pascal row n in descending order [C(n, n/2), ..., C(n, 0)]

def buildRow (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, cur, acc =>
    let next := cur * (n - k) / (k + 1)
    buildRow n steps (k + 1) next (next :: acc)

def pascalRowDesc (n : ℕ) : List ℕ :=
  buildRow n (n / 2) 0 1 [1]

lemma buildRow_eq (n steps k : ℕ) :
    buildRow n steps k (n.choose k) ((List.range (k + 1)).reverse.map n.choose) =
      (List.range (k + steps + 1)).reverse.map n.choose := by
  induction steps generalizing k with
  | zero => simp [buildRow]
  | succ steps ih =>
    simp only [buildRow]
    have hstep : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
      rw [← Nat.choose_succ_right_eq n k]
      exact Nat.mul_div_cancel _ (Nat.succ_pos k)
    rw [hstep]
    have hlist :
        n.choose (k + 1) :: (List.range (k + 1)).reverse.map n.choose =
          (List.range (k + 1 + 1)).reverse.map n.choose := by
      conv_rhs =>
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons]
    rw [hlist, ih (k + 1), show k + 1 + steps + 1 = k + (steps + 1) + 1 by omega]

lemma pascalRowDesc_eq (n : ℕ) :
    pascalRowDesc n = (List.range (n / 2 + 1)).reverse.map n.choose := by
  have h0 : pascalRowDesc n =
      buildRow n (n / 2) 0 (n.choose 0) ((List.range (0 + 1)).reverse.map n.choose) := by
    simp [pascalRowDesc]
  rw [h0, buildRow_eq n (n / 2) 0]
  simp

-- Step 2: Strict monotonicity and positivity of Pascal row entries on 0 .. n/2

lemma choose_lt_choose_succ (n k : ℕ) (hk : k < n / 2) : n.choose k < n.choose (k + 1) := by
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hmul := Nat.choose_succ_right_eq n k
  have hlt : k + 1 < n - k := by omega
  have h1 : n.choose k * (k + 1) < n.choose (k + 1) * (k + 1) := by
    rw [hmul]
    exact Nat.mul_lt_mul_of_pos_left hlt hpos
  exact Nat.lt_of_mul_lt_mul_right h1

lemma choose_lt_choose_of_lt (n i j : ℕ) (hij : i < j) (hj : j ≤ n / 2) :
    n.choose i < n.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hlt (by omega)) (choose_lt_choose_succ n j (by omega))
    · exact choose_lt_choose_succ n i (by omega)

lemma choose_le_choose_of_le (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  rcases Nat.lt_or_eq_of_le hij with hlt | rfl
  · exact le_of_lt (choose_lt_choose_of_lt n i j hlt hj)
  · exact le_rfl

lemma choose_injOn (n i j : ℕ) (hi : i ≤ n / 2) (hj : j ≤ n / 2)
    (heq : n.choose i = n.choose j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (choose_lt_choose_of_lt n i j hlt hj))
  · rfl
  · exact absurd heq.symm (ne_of_lt (choose_lt_choose_of_lt n j i hgt hi))

lemma range_reverse_map_pairwise (n m : ℕ) (hm : m ≤ n / 2) :
    ((List.range (m + 1)).reverse.map n.choose).Pairwise (· > ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih (by omega)⟩
    intro x hx
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    exact choose_lt_choose_of_lt n k (m + 1) hk hm

lemma pascalRowDesc_pairwise (n : ℕ) : (pascalRowDesc n).Pairwise (· > ·) := by
  rw [pascalRowDesc_eq]
  exact range_reverse_map_pairwise n (n / 2) le_rfl

lemma pascalRowDesc_pos (n : ℕ) : ∀ x ∈ pascalRowDesc n, 0 < x := by
  rw [pascalRowDesc_eq]
  intro x hx
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
  rcases hx with ⟨k, hk, rfl⟩
  exact Nat.choose_pos (by omega)

-- Pairwise helpers

lemma mem_le_of_pairwise_gt {x y : ℕ} {l : List ℕ} (hp : (x :: l).Pairwise (· > ·))
    (hy : y ∈ x :: l) : y ≤ x := by
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact le_rfl
  · exact Nat.le_of_lt ((List.pairwise_cons.mp hp).1 y hy')

lemma mem_tail_of_lt_pairwise {x y : ℕ} {l : List ℕ} (hp : (x :: l).Pairwise (· > ·))
    (hy : y ∈ x :: l) (hlt : y < x) : y ∈ l := by
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact absurd hlt (lt_irrefl _)
  · exact hy'

-- Step 3: Descending two-pointer difference checker (pure structural recursion)

def noDiffStep (D y : ℕ) (cont : List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    if y ≤ D then true
    else if x + D == y then false
    else if y < x + D then noDiffStep D y cont xs
    else cont (x :: xs)

def noDiff (D : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | y :: ys, xs => noDiffStep D y (noDiff D ys) xs

lemma noDiffStep_sound (D y : ℕ) (ys : List ℕ) (cont : List ℕ → Bool)
    (hy : ∀ y' ∈ ys, y' < y)
    (hcont : ∀ xs', xs'.Pairwise (· > ·) → (∀ x ∈ xs', 0 < x) → cont xs' = true →
      ∀ y' ∈ ys, ∀ x' ∈ xs', x' + D ≠ y')
    (xs : List ℕ) (hxs : xs.Pairwise (· > ·)) (hpos : ∀ x ∈ xs, 0 < x)
    (h : noDiffStep D y cont xs = true) :
    ∀ y' ∈ y :: ys, ∀ x' ∈ xs, x' + D ≠ y' := by
  induction xs with
  | nil =>
    intro y' _ x' hx'
    simp at hx'
  | cons x xs ih =>
    intro y' hy' x' hx'
    simp only [noDiffStep] at h
    by_cases h1 : y ≤ D
    · have hy_le : y' ≤ y := by
        rcases List.mem_cons.mp hy' with rfl | hy_tail
        · exact le_rfl
        · exact le_of_lt (hy y' hy_tail)
      have hx_pos : 0 < x' := hpos x' hx'
      omega
    · rw [if_neg h1] at h
      by_cases h2 : x + D = y
      · simp [h2] at h
      · have h2b : (x + D == y) = false := beq_false_of_ne h2
        rw [h2b] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : y < x + D
        · rw [if_pos h3] at h
          rcases List.mem_cons.mp hx' with rfl | hx_tail
          · have hy_le : y' ≤ y := by
              rcases List.mem_cons.mp hy' with rfl | hy_tail
              · exact le_rfl
              · exact le_of_lt (hy y' hy_tail)
            omega
          · exact ih hxs.tail (fun z hz => hpos z (List.mem_cons_of_mem x hz)) h y' hy' x' hx_tail
        · rw [if_neg h3] at h
          rcases List.mem_cons.mp hy' with rfl | hy_tail
          · have hx_le : x' ≤ x := mem_le_of_pairwise_gt hxs hx'
            omega
          · exact hcont (x :: xs) hxs hpos h y' hy_tail x' hx'

lemma noDiff_sound (D : ℕ) (ys xs : List ℕ)
    (hys : ys.Pairwise (· > ·)) (hxs : xs.Pairwise (· > ·))
    (hpos : ∀ x ∈ xs, 0 < x) (h : noDiff D ys xs = true) :
    ∀ y ∈ ys, ∀ x ∈ xs, x + D ≠ y := by
  induction ys generalizing xs with
  | nil =>
    intro y hy
    simp at hy
  | cons y ys ihy =>
    simp only [noDiff] at h
    exact noDiffStep_sound D y ys (noDiff D ys)
      (List.pairwise_cons.mp hys).1
      (fun xs' hxs' hpos' hc' => ihy xs' hys.tail hxs' hpos' hc')
      xs hxs hpos h

-- Step 4: Row checker

def checkInner (y₁ : ℕ) : List ℕ → Bool
  | [] => true
  | y₂ :: sub =>
    if 2 * y₂ ≤ y₁ then true
    else noDiff (y₁ - y₂) (y₂ :: sub) sub && checkInner y₁ sub

def checkRow : List ℕ → Bool
  | [] => true
  | y₁ :: rest => checkInner y₁ rest && checkRow rest

def checkN (n : ℕ) : Bool := checkRow (pascalRowDesc n)

lemma checkInner_sound (y₁ : ℕ) (rest : List ℕ)
    (hp : (y₁ :: rest).Pairwise (· > ·)) (hpos : ∀ z ∈ y₁ :: rest, 0 < z)
    (h : checkInner y₁ rest = true) :
    ∀ c ∈ rest, ∀ d ∈ rest, ∀ b ∈ rest, d ≤ c → b < d → y₁ + b ≠ c + d := by
  induction rest with
  | nil =>
    intro c hc
    simp at hc
  | cons y₂ sub ih =>
    intro c hc d hd b hb hdc hbd
    simp only [checkInner] at h
    split_ifs at h with h2
    · have hc_le : c ≤ y₂ := mem_le_of_pairwise_gt hp.tail hc
      have hd_le : d ≤ y₂ := mem_le_of_pairwise_gt hp.tail hd
      have hb_pos : 0 < b := hpos b (List.mem_cons_of_mem y₁ hb)
      omega
    · simp only [Bool.and_eq_true] at h
      rcases h with ⟨hnd, hci⟩
      rcases List.mem_cons.mp hc with hcy₂ | hc_sub
      · subst c
        have hb_sub : b ∈ sub := mem_tail_of_lt_pairwise hp.tail hb (by omega)
        have hno := noDiff_sound (y₁ - y₂) (y₂ :: sub) sub hp.tail hp.tail.tail
          (fun z hz => hpos z (List.mem_cons_of_mem y₁ (List.mem_cons_of_mem y₂ hz)))
          hnd d hd b hb_sub
        have hy₂_lt : y₂ < y₁ := (List.pairwise_cons.mp hp).1 y₂ List.mem_cons_self
        omega
      · have hcy₂ : c < y₂ := (List.pairwise_cons.mp hp.tail).1 c hc_sub
        have hd_sub : d ∈ sub := mem_tail_of_lt_pairwise hp.tail hd (by omega)
        have hb_sub : b ∈ sub := mem_tail_of_lt_pairwise hp.tail hb (by omega)
        have hp' : (y₁ :: sub).Pairwise (· > ·) := by
          rw [List.pairwise_cons] at hp ⊢
          refine ⟨fun z hz => hp.1 z (List.mem_cons_of_mem y₂ hz), hp.2.tail⟩
        have hpos' : ∀ z ∈ y₁ :: sub, 0 < z := by
          intro z hz
          rcases List.mem_cons.mp hz with hzy₁ | hz'
          · subst z
            exact hpos y₁ List.mem_cons_self
          · exact hpos z (List.mem_cons_of_mem y₁ (List.mem_cons_of_mem y₂ hz'))
        exact ih hp' hpos' hci c hc_sub d hd_sub b hb_sub hdc hbd

lemma checkRow_sound_aux (L : List ℕ) (hp : L.Pairwise (· > ·)) (hpos : ∀ z ∈ L, 0 < z)
    (h : checkRow L = true) :
    ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, b ≤ a → d ≤ c → a + b = c + d → c < a → False := by
  induction L with
  | nil =>
    intro a ha
    simp at ha
  | cons y₁ rest ih =>
    intro a ha b hb c hc d hd hba hdc heq hca
    simp only [checkRow, Bool.and_eq_true] at h
    rcases h with ⟨hci, hcr⟩
    rcases List.mem_cons.mp ha with hay₁ | ha_rest
    · subst a
      have hc_rest : c ∈ rest := mem_tail_of_lt_pairwise hp hc hca
      have hc_lt : c < y₁ := (List.pairwise_cons.mp hp).1 c hc_rest
      have hd_rest : d ∈ rest := mem_tail_of_lt_pairwise hp hd (by omega)
      have hb_rest : b ∈ rest := mem_tail_of_lt_pairwise hp hb (by omega)
      exact checkInner_sound y₁ rest hp hpos hci c hc_rest d hd_rest b hb_rest hdc (by omega) heq
    · have ha_lt : a < y₁ := (List.pairwise_cons.mp hp).1 a ha_rest
      have hb_rest : b ∈ rest := mem_tail_of_lt_pairwise hp hb (by omega)
      have hc_rest : c ∈ rest := mem_tail_of_lt_pairwise hp hc (by omega)
      have hd_rest : d ∈ rest := mem_tail_of_lt_pairwise hp hd (by omega)
      exact ih hp.tail (fun z hz => hpos z (List.mem_cons_of_mem y₁ hz)) hcr
        a ha_rest b hb_rest c hc_rest d hd_rest hba hdc heq hca

lemma checkRow_sound (L : List ℕ) (hp : L.Pairwise (· > ·)) (hpos : ∀ z ∈ L, 0 < z)
    (h : checkRow L = true) :
    ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, b ≤ a → d ≤ c → a + b = c + d → a = c ∧ b = d := by
  intro a ha b hb c hc d hd hba hdc heq
  rcases lt_trichotomy c a with hlt | rfl | hgt
  · exact False.elim (checkRow_sound_aux L hp hpos h a ha b hb c hc d hd hba hdc heq hlt)
  · exact ⟨rfl, by omega⟩
  · exact False.elim (checkRow_sound_aux L hp hpos h c hc d hd a ha b hb hdc hba heq.symm hgt)

lemma checkN_sound (n : ℕ) (h : checkN n = true) :
    ¬ ((sumset n).card < (n / 2 + 2).choose 2) := by
  rw [not_lt, ← OMA.R_oeis_a394957_R1.dom_card (n / 2)]
  unfold sumset
  rw [Finset.card_image_of_injOn]
  intro p hp q hq heq
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp hq
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  simp only at hp hq heq
  have hi : i ≤ n / 2 := by omega
  have hj : j ≤ n / 2 := by omega
  have hk : k ≤ n / 2 := by omega
  have hl : l ≤ n / 2 := by omega
  have hmem : ∀ m ≤ n / 2, n.choose m ∈ pascalRowDesc n := by
    intro m hm
    rw [pascalRowDesc_eq]
    simp only [List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨m, by omega, rfl⟩
  have hpair := checkRow_sound (pascalRowDesc n) (pascalRowDesc_pairwise n) (pascalRowDesc_pos n) h
    (n.choose j) (hmem j hj) (n.choose i) (hmem i hi)
    (n.choose l) (hmem l hl) (n.choose k) (hmem k hk)
    (choose_le_choose_of_le n i j hp.2 hj)
    (choose_le_choose_of_le n k l hq.2 hl)
    (by omega)
  have hjl : j = l := choose_injOn n j l hj hl hpair.1
  have hik : i = k := choose_injOn n i k hi hk hpair.2
  subst hjl hik
  rfl

-- Step 5: Range checker

def isExc (n : ℕ) : Bool :=
  n == 52 ||
  (List.range 17).any fun d =>
    4 ≤ d && (n + 4 == d * d || n + 3 == d * d || n + 2 == d * d)

def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | n, steps + 1 => (isExc n || checkN n) && checkRange (n + 1) steps

lemma isExc_sound (n : ℕ) (h : isExc n = true) :
    n = 52 ∨ ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2) := by
  simp only [isExc, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨d, _, hd, hsq⟩
  · exact Or.inl rfl
  · right
    refine ⟨d, hd, ?_⟩
    have hsq' : d * d = d ^ 2 := (sq d).symm
    omega

lemma checkRange_sound (n steps : ℕ) (h : checkRange n steps = true) :
    ∀ k < steps, isExc (n + k) = true ∨ checkN (n + k) = true := by
  induction steps generalizing n with
  | zero =>
    intro k hk
    omega
  | succ steps ih =>
    intro k hk
    simp only [checkRange, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases k with _ | k
    · simpa using h.1
    · have h' := ih (n + 1) h.2 k (by omega)
      rwa [show n + 1 + k = n + (k + 1) by omega] at h'

lemma checkRange_21_260 : checkRange 21 260 = true := by decide +kernel

end A394957H1

theorem OMA.solution : OMA.R_oeis_a394957_R1_H1_R1.H1 := by
  intro n hn1 hn2 hsmall
  have h := A394957H1.checkRange_sound 21 260 A394957H1.checkRange_21_260 (n - 21) (by omega)
  rw [show 21 + (n - 21) = n by omega] at h
  rcases h with hex | hok
  · rcases A394957H1.isExc_sound n hex with rfl | hd
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hd)))
  · exact False.elim (A394957H1.checkN_sound n hok hsmall)
