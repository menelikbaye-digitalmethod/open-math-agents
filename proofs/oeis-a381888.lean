import OMAStatements.S_oeis_a381888
open Finset List Fin Equiv

-- Problem: A381888 conjecture: T(n, k) = Sum_{j=0..n} b(n+1, j+1, k+1), with b = A381706.
-- Upstream: statements/oeis-a381888.lean (declaration OMA.S_oeis_a381888.main)
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.  Call des(w) the A381706 statistic.  (1) For a fixed first letter x, the
-- distribution of des over the duplicate-free words starting with x does not depend on x:
-- for y = x + 1 the map phi below (x u -> y x u if y is not in u; x y u -> y u; otherwise
-- exchange the letters x and y) is a des-preserving bijection from the words starting with x
-- to the words starting with y.  (2) For words starting with the largest letter, no unchosen
-- letter is larger, so des(w) = 1 + (descents of the rest) unless the rest is empty.  (3) Sorting
-- the remaining words by their set of letters gives Sum_j C(n, j) * #(permutations of [j] with
-- k - 1 descents), and complementing the values turns k - 1 descents into j - k descents.

namespace OMA.P381888
open OMA.S_oeis_a381888

lemma wordDes_cons2 {m : ℕ} (a b : Fin m) (l : List (Fin m)) :
    wordDes (a :: b :: l) = (if b < a then 1 else 0) + wordDes (b :: l) := rfl

lemma chowDes_cons {m : ℕ} (a : Fin m) (u : List (Fin m)) :
    chowDes (a :: u) = wordDes (a :: u)
      + (univ.filter (fun t : Fin m => t ∉ a :: u ∧ a < t)).card := rfl

/-- `0` on the empty word, `1 +` the number of descents otherwise. -/
def st {m : ℕ} (v : List (Fin m)) : ℕ :=
  match v with
  | [] => 0
  | _ :: _ => wordDes v + 1

lemma wordDes_map {m k : ℕ} (f : Fin m → Fin k) (hf : ∀ p q, f p < f q ↔ p < q) :
    ∀ l : List (Fin m), wordDes (l.map f) = wordDes l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := wordDes_map f hf (b :: l)
    simp only [List.map_cons, wordDes_cons2, hf] at ih ⊢
    rw [ih]

lemma st_map {m k : ℕ} (f : Fin m → Fin k) (hf : ∀ p q, f p < f q ↔ p < q) (l : List (Fin m)) :
    st (l.map f) = st l := by
  cases l with
  | nil => rfl
  | cons a l =>
    show wordDes ((a :: l).map f) + 1 = wordDes (a :: l) + 1
    rw [wordDes_map f hf]

/-! ### The exchange of two adjacent letters -/

lemma swap_val {m : ℕ} (x y a : Fin m) (ha : a ≠ x) :
    (swap x y a).val = if a = y then x.val else a.val := by
  by_cases h : a = y
  · rw [if_pos h, h, swap_apply_right]
  · rw [swap_apply_of_ne_of_ne ha h, if_neg h]

lemma swap_lt {m : ℕ} (x y a b : Fin m) (h : y.val = x.val + 1) (ha : a ≠ x) (hb : b ≠ x) :
    (Equiv.swap x y b < Equiv.swap x y a ↔ b < a) := by
  have hax := val_ne_of_ne ha
  have hbx := val_ne_of_ne hb
  rw [Fin.lt_def, Fin.lt_def, swap_val x y a ha, swap_val x y b hb]
  by_cases h1 : a = y <;> by_cases h2 : b = y
  · rw [if_pos h1, if_pos h2, h1, h2]; simp
  · have := val_ne_of_ne h2
    rw [if_pos h1, if_neg h2, h1]; omega
  · have := val_ne_of_ne h1
    rw [if_neg h1, if_pos h2, h2]; omega
  · have := val_ne_of_ne h1
    have := val_ne_of_ne h2
    rw [if_neg h1, if_neg h2]

lemma wordDes_swap {m : ℕ} (x y : Fin m) (h : y.val = x.val + 1) :
    ∀ l : List (Fin m), x ∉ l → wordDes (l.map (swap x y)) = wordDes l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, hx => by
    have ha : a ≠ x := fun e => hx (by simp [e])
    have hb : b ≠ x := fun e => hx (by simp [e])
    have ih := wordDes_swap x y h (b :: l) (fun e => hx (mem_cons_of_mem _ e))
    simp only [List.map_cons, wordDes_cons2, swap_lt x y a b h ha hb] at ih ⊢
    rw [ih]

lemma map_swap_swap {m : ℕ} (x y : Fin m) (l : List (Fin m)) :
    (l.map (Equiv.swap x y)).map (Equiv.swap y x) = l := by
  rw [Equiv.swap_comm y x, List.map_map]
  have : (⇑(swap x y) ∘ ⇑(swap x y)) = id :=
    funext (fun t => swap_apply_self x y t)
  rw [this, map_id]

/-- The map from words starting with `x` to words starting with `y`. -/
def phi {m : ℕ} (x y : Fin m) : List (Fin m) → List (Fin m)
  | [] => []
  | [_] => [y, x]
  | _ :: z :: u =>
    if z = y then y :: u
    else if y ∈ u then y :: (z :: u).map (swap x y)
    else y :: x :: z :: u

lemma phi_spec {m : ℕ} (x y : Fin m) (hne : x ≠ y) (u : List (Fin m)) (hw : (x :: u).Nodup) :
    (phi x y (x :: u)).Nodup ∧ (phi x y (x :: u)).head? = some y
      ∧ phi y x (phi x y (x :: u)) = x :: u := by
  cases u with
  | nil => exact ⟨by simp [phi, hne.symm], by simp [phi], by simp [phi]⟩
  | cons z u =>
    by_cases hzy : z = y
    · rw [hzy] at hw ⊢
      have e1 : phi x y (x :: y :: u) = y :: u := by simp [phi]
      rw [e1]
      refine ⟨(nodup_cons.mp hw).2, rfl, ?_⟩
      have hxu : x ∉ u := fun e => (nodup_cons.mp hw).1 (mem_cons_of_mem _ e)
      cases u with
      | nil => simp [phi]
      | cons c u =>
        have hcx : c ≠ x := fun e => hxu (by simp [e])
        have hxu' : x ∉ u := fun e => hxu (mem_cons_of_mem _ e)
        simp [phi, hcx, hxu']
    · have hxz : x ≠ z := fun e => (nodup_cons.mp hw).1 (by simp [e])
      have hxu : x ∉ u := fun e =>
        (nodup_cons.mp hw).1 (mem_cons_of_mem _ e)
      by_cases hyu : y ∈ u
      · have e1 : phi x y (x :: z :: u) = y :: (z :: u).map (swap x y) := by
          simp only [phi, if_neg hzy, if_pos hyu]
        have e2 : y :: (z :: u).map (swap x y) = (x :: z :: u).map (swap x y) := by
          simp only [List.map_cons, Equiv.swap_apply_left]
        have hsz : swap x y z ≠ x := by
          rw [swap_apply_of_ne_of_ne hxz.symm hzy]; exact hxz.symm
        have hxm : x ∈ u.map (swap x y) :=
          mem_map.mpr ⟨y, hyu, swap_apply_right x y⟩
        have e3 : phi y x (y :: (z :: u).map (swap x y))
            = x :: ((z :: u).map (Equiv.swap x y)).map (Equiv.swap y x) := by
          simp only [List.map_cons, phi, if_neg hsz, if_pos hxm]
        rw [e1]
        refine ⟨?_, rfl, ?_⟩
        · rw [e2]; exact hw.map (swap x y).injective
        · rw [e3, map_swap_swap]
      · have e1 : phi x y (x :: z :: u) = y :: x :: z :: u := by
          simp only [phi, if_neg hzy, if_neg hyu]
        rw [e1]
        refine ⟨nodup_cons.mpr ⟨?_, hw⟩, rfl, by simp [phi]⟩
        intro hm
        rcases mem_cons.mp hm with h1 | h1
        · exact hne h1.symm
        · rcases mem_cons.mp h1 with h2 | h2
          · exact hzy h2.symm
          · exact hyu h2

lemma des_A {m : ℕ} (x y : Fin m) (h : y.val = x.val + 1) (u : List (Fin m)) (hyu : y ∉ u) :
    chowDes (y :: x :: u) = chowDes (x :: u) := by
  have hlt : x < y := by rw [Fin.lt_def]; omega
  have hset : (univ.filter (fun t : Fin m => t ∉ x :: u ∧ x < t))
      = insert y (univ.filter (fun t : Fin m => t ∉ y :: x :: u ∧ y < t)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_cons,
      not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hty : t = y
      · exact Or.inl hty
      · refine Or.inr ⟨⟨hty, h1, h2⟩, ?_⟩
        have := val_ne_of_ne hty
        rw [Fin.lt_def] at h3 ⊢; omega
    · rintro (hty | ⟨⟨_, h1, h2⟩, h3⟩)
      · rw [hty]; exact ⟨⟨hlt.ne', hyu⟩, hlt⟩
      · exact ⟨⟨h1, h2⟩, lt_trans hlt h3⟩
  rw [chowDes_cons, chowDes_cons, hset, card_insert_of_notMem (by simp), wordDes_cons2,
    if_pos hlt]
  omega

lemma des_B {m : ℕ} (x y : Fin m) (h : y.val = x.val + 1) (u : List (Fin m)) :
    chowDes (y :: u) = chowDes (x :: y :: u) := by
  have hset : (univ.filter (fun t : Fin m => t ∉ x :: y :: u ∧ x < t))
      = univ.filter (fun t : Fin m => t ∉ y :: u ∧ y < t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have := val_ne_of_ne h1
      rw [Fin.lt_def] at h3 ⊢; omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [Fin.lt_def] at h3
      refine ⟨⟨?_, h1, h2⟩, ?_⟩
      · intro e; rw [e] at h3; omega
      · rw [Fin.lt_def]; omega
  rw [chowDes_cons, chowDes_cons, hset, wordDes_cons2 x y, if_neg (by rw [Fin.lt_def]; omega)]
  omega

lemma des_C {m : ℕ} (x y : Fin m) (h : y.val = x.val + 1) (z : Fin m) (u : List (Fin m))
    (hxz : x ≠ z) (hzy : z ≠ y) (hxu : x ∉ u) (hyu : y ∈ u) :
    chowDes (y :: (z :: u).map (swap x y)) = chowDes (x :: z :: u) := by
  have hzx := val_ne_of_ne hxz
  have hzy' := val_ne_of_ne hzy
  have e2 : y :: (z :: u).map (swap x y) = (x :: z :: u).map (swap x y) := by
    simp only [List.map_cons, Equiv.swap_apply_left]
  have hw1 : wordDes (y :: (z :: u).map (swap x y)) = wordDes (x :: z :: u) := by
    have hA := wordDes_swap x y h (z :: u) (fun e => by
      rcases mem_cons.mp e with h1 | h1
      · exact hxz h1
      · exact hxu h1)
    rw [List.map_cons] at hA ⊢
    rw [swap_apply_of_ne_of_ne hxz.symm hzy] at hA ⊢
    rw [wordDes_cons2, wordDes_cons2, hA]
    have : (z < y) ↔ (z < x) := by rw [Fin.lt_def, Fin.lt_def]; omega
    simp only [this]
  have hset : (univ.filter
        (fun t : Fin m => t ∉ y :: (z :: u).map (swap x y) ∧ y < t))
      = univ.filter (fun t : Fin m => t ∉ x :: z :: u ∧ x < t) := by
    ext t
    rw [e2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : t ∈ (x :: z :: u).map (swap x y) ↔ swap x y t ∈ x :: z :: u := by
      constructor
      · intro ht
        obtain ⟨c, hc, rfl⟩ := mem_map.mp ht
        rw [swap_apply_self]; exact hc
      · intro ht
        exact mem_map.mpr ⟨_, ht, swap_apply_self x y t⟩
    rw [hmem]
    by_cases htx : t = x
    · rw [htx, swap_apply_left]
      have h1 : y ∈ x :: z :: u := mem_cons_of_mem _ (mem_cons_of_mem _ hyu)
      have h2 : x ∈ x :: z :: u := by simp
      constructor
      · intro hq; exact absurd h1 hq.1
      · intro hq; exact absurd h2 hq.1
    · by_cases hty : t = y
      · rw [hty, swap_apply_right]
        have h1 : y ∈ x :: z :: u := mem_cons_of_mem _ (mem_cons_of_mem _ hyu)
        have h2 : x ∈ x :: z :: u := by simp
        constructor
        · intro hq; exact absurd h2 hq.1
        · intro hq; exact absurd h1 hq.1
      · rw [swap_apply_of_ne_of_ne htx hty]
        have := val_ne_of_ne htx
        have := val_ne_of_ne hty
        have : (y < t) ↔ (x < t) := by rw [Fin.lt_def, Fin.lt_def]; omega
        rw [this]
  rw [chowDes_cons, chowDes_cons, hw1, hset]

lemma phi_des {m : ℕ} (x y : Fin m) (h : y.val = x.val + 1) (u : List (Fin m))
    (hw : (x :: u).Nodup) : chowDes (phi x y (x :: u)) = chowDes (x :: u) := by
  cases u with
  | nil => exact des_A x y h [] (by simp)
  | cons z u =>
    by_cases hzy : z = y
    · rw [hzy]
      have e1 : phi x y (x :: y :: u) = y :: u := by simp [phi]
      rw [e1]; exact des_B x y h u
    · have hxz : x ≠ z := fun e => (nodup_cons.mp hw).1 (by simp [e])
      have hxu : x ∉ u := fun e =>
        (nodup_cons.mp hw).1 (mem_cons_of_mem _ e)
      by_cases hyu : y ∈ u
      · have e1 : phi x y (x :: z :: u) = y :: (z :: u).map (swap x y) := by
          simp only [phi, if_neg hzy, if_pos hyu]
        rw [e1]; exact des_C x y h z u hxz hzy hxu hyu
      · have e1 : phi x y (x :: z :: u) = y :: x :: z :: u := by
          simp only [phi, if_neg hzy, if_neg hyu]
        rw [e1]
        refine des_A x y h (z :: u) ?_
        intro hm
        rcases mem_cons.mp hm with h2 | h2
        · exact hzy h2.symm
        · exact hyu h2

lemma phi_props {m : ℕ} (x y : Fin m) (hne : x ≠ y) (w : List (Fin m)) (hw : w.Nodup)
    (hh : w.head? = some x) :
    (phi x y w).Nodup ∧ (phi x y w).head? = some y ∧ phi y x (phi x y w) = w := by
  cases w with
  | nil => simp at hh
  | cons a u =>
    have ha : a = x := by simpa using hh
    rw [ha] at hw ⊢
    exact phi_spec x y hne u hw

lemma phi_des' {m : ℕ} (x y : Fin m) (h : y.val = x.val + 1) (w : List (Fin m)) (hw : w.Nodup)
    (hh : w.head? = some x) : chowDes (phi x y w) = chowDes w := by
  cases w with
  | nil => simp at hh
  | cons a u =>
    have ha : a = x := by simpa using hh
    rw [ha] at hw ⊢
    exact phi_des x y h u hw

/-! ### Counting -/

/-- The finite set of duplicate-free words over `Fin m`. -/
noncomputable def NL (m : ℕ) : Finset (List (Fin m)) :=
  (univ : Finset {l : List (Fin m) // l.Nodup}).map (Function.Embedding.subtype _)

lemma mem_NL {m : ℕ} (l : List (Fin m)) : l ∈ NL m ↔ l.Nodup := by
  simp [NL]

/-- Number of duplicate-free words with first letter `a` and statistic `i`. -/
noncomputable def Hc (m : ℕ) (a : Fin m) (i : ℕ) : ℕ :=
  ((NL m).filter (fun w => w.head? = some a ∧ chowDes w = i)).card

lemma head_step {m : ℕ} (x y : Fin m) (h : y.val = x.val + 1) (i : ℕ) :
    Hc m x i = Hc m y i := by
  have hne : x ≠ y := fun e => by rw [e] at h; omega
  unfold Hc
  refine card_bij' (fun w _ => phi x y w) (fun w _ => phi y x w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_NL] at hw ⊢
    obtain ⟨hn, hh, hd⟩ := hw
    obtain ⟨p1, p2, _⟩ := phi_props x y hne w hn hh
    exact ⟨p1, p2, (phi_des' x y h w hn hh).trans hd⟩
  · intro w hw
    simp only [Finset.mem_filter, mem_NL] at hw ⊢
    obtain ⟨hn, hh, hd⟩ := hw
    obtain ⟨p1, p2, p3⟩ := phi_props y x hne.symm w hn hh
    refine ⟨p1, p2, ?_⟩
    have := phi_des' x y h (phi y x w) p1 p2
    rw [p3] at this
    rw [← this]; exact hd
  · intro w hw
    simp only [Finset.mem_filter, mem_NL] at hw
    exact (phi_props x y hne w hw.1 hw.2.1).2.2
  · intro w hw
    simp only [Finset.mem_filter, mem_NL] at hw
    exact (phi_props y x hne.symm w hw.1 hw.2.1).2.2

lemma head_all (n i : ℕ) (a : Fin (n + 1)) : Hc (n + 1) a i = Hc (n + 1) (last n) i := by
  induction a using reverseInduction with
  | last => rfl
  | cast j ih => exact (head_step j.castSucc j.succ (by simp) i).trans ih

lemma b_eq (n k i : ℕ) :
    b n k i = ((NL n).filter (fun w => w.length = k ∧ chowDes w + 1 = i)).card := by
  unfold b
  exact Nat.subtype_card _ (fun w => by simp [mem_NL])

lemma lhs_eq (n k : ℕ) :
    ∑ j ∈ range (n + 1), b (n + 1) (j + 1) (k + 1) = ∑ a : Fin (n + 1), Hc (n + 1) a k := by
  have h1 : ((NL (n + 1)).filter (fun w => w ≠ [] ∧ chowDes w = k)).card
      = ∑ j ∈ range (n + 1), b (n + 1) (j + 1) (k + 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun w : List (Fin (n + 1)) => w.length - 1)
      (t := range (n + 1))]
    · refine sum_congr rfl (fun j _ => ?_)
      rw [b_eq]; congr 1; ext w
      simp only [Finset.mem_filter, mem_NL]
      constructor
      · rintro ⟨⟨hn, hne, hd⟩, hl⟩
        have : w.length ≠ 0 := fun e => hne (length_eq_zero_iff.mp e)
        exact ⟨hn, by omega, by omega⟩
      · rintro ⟨hn, hl, hd⟩
        refine ⟨⟨hn, ?_, by omega⟩, by omega⟩
        intro e; rw [e] at hl; simp at hl
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, mem_NL] at hw
      have := hw.1.length_le_card
      simp only [Fintype.card_fin] at this
      simp only [Finset.mem_coe, Finset.mem_range]; omega
  have h2 : ((NL (n + 1)).filter (fun w => w ≠ [] ∧ chowDes w = k)).card
      = ∑ a : Fin (n + 1), Hc (n + 1) a k := by
    rw [card_eq_sum_card_fiberwise (f := fun w : List (Fin (n + 1)) => w.headI)
      (t := univ)]
    · refine sum_congr rfl (fun a _ => ?_)
      unfold Hc; congr 1; ext w
      simp only [Finset.mem_filter, mem_NL]
      cases w with
      | nil => simp
      | cons c u =>
        simp only [headI, head?_cons, Option.some.injEq, ne_eq, reduceCtorEq,
          not_false_eq_true, true_and]
        tauto
    · intro w _; simp
  rw [← h1, h2]

/-! ### Words starting with the largest letter -/

lemma chowDes_last (n : ℕ) (v : List (Fin n)) :
    chowDes (last n :: v.map castSucc) = st v := by
  have hF : (univ.filter (fun t : Fin (n + 1) =>
      t ∉ last n :: v.map castSucc ∧ last n < t)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t _ ht
    exact absurd ht.2 (not_lt.mpr (le_last t))
  rw [chowDes_cons, hF, add_zero]
  cases v with
  | nil => rfl
  | cons c v =>
    have := wordDes_map castSucc (fun p q => castSucc_lt_castSucc_iff) (c :: v)
    rw [List.map_cons] at this ⊢
    rw [wordDes_cons2, if_pos (castSucc_lt_last c), this]
    show _ = wordDes (c :: v) + 1
    omega

lemma exists_map_castSucc {n : ℕ} : ∀ u : List (Fin (n + 1)), (∀ c ∈ u, c ≠ last n) →
    ∃ v : List (Fin n), v.map castSucc = u
  | [], _ => ⟨[], rfl⟩
  | c :: u, h => by
    obtain ⟨v, hv⟩ := exists_map_castSucc u (fun d hd => h d (mem_cons_of_mem _ hd))
    obtain ⟨c', hc'⟩ := exists_castSucc_eq.mpr (h c (by simp))
    exact ⟨c' :: v, by rw [List.map_cons, hc', hv]⟩

/-- Number of duplicate-free words over `Fin n` with `st = i`. -/
noncomputable def Ac (n i : ℕ) : ℕ := ((NL n).filter (fun v => st v = i)).card

lemma last_eq (n i : ℕ) : Hc (n + 1) (last n) i = Ac n i := by
  unfold Hc Ac
  symm
  refine card_bij (fun v _ => last n :: v.map castSucc) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, mem_NL] at hv ⊢
    refine ⟨?_, rfl, ?_⟩
    · refine nodup_cons.mpr ⟨?_, hv.1.map (castSucc_injective n)⟩
      intro hm
      obtain ⟨c, _, hc⟩ := mem_map.mp hm
      exact (castSucc_lt_last c).ne hc
    · rw [chowDes_last]; exact hv.2
  · intro v1 _ v2 _ e
    exact (map_injective_iff.mpr (castSucc_injective n)) (cons.inj e).2
  · intro w hw
    simp only [Finset.mem_filter, mem_NL] at hw
    obtain ⟨hn, hh, hd⟩ := hw
    cases w with
    | nil => simp at hh
    | cons a u =>
      have ha : a = last n := by simpa using hh
      rw [ha] at hn hd ⊢
      have hu : ∀ c ∈ u, c ≠ last n := fun c hc e => (nodup_cons.mp hn).1 (e ▸ hc)
      obtain ⟨v, rfl⟩ := exists_map_castSucc u hu
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.mem_filter, mem_NL]
      refine ⟨List.Nodup.of_map _ (nodup_cons.mp hn).2, ?_⟩
      rw [chowDes_last] at hd; exact hd

/-! ### Sorting words by their set of letters -/

/-- Number of permutations `σ` of `Fin j` whose one-line notation has `st = i`. -/
noncomputable def Pc (j i : ℕ) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin j) => st (ofFn σ) = i)).card

lemma support_count {n : ℕ} (S : Finset (Fin n)) (j : ℕ) (hS : S.card = j) (i : ℕ) :
    ((NL n).filter (fun v => st v = i ∧ v.toFinset = S)).card = Pc j i := by
  unfold Pc
  symm
  have hmono : ∀ p q : Fin j, S.orderEmbOfFin hS p < S.orderEmbOfFin hS q ↔ p < q :=
    fun p q => (S.orderEmbOfFin hS).lt_iff_lt
  refine card_bij (fun σ _ => (ofFn σ).map (S.orderEmbOfFin hS)) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_NL] at hσ ⊢
    refine ⟨?_, ?_, ?_⟩
    · exact (nodup_ofFn.mpr σ.injective).map (S.orderEmbOfFin hS).injective
    · rw [st_map _ hmono]; exact hσ
    · ext a
      simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨c, _, rfl⟩; exact Finset.orderEmbOfFin_mem S hS c
      · intro ha
        have hr : a ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [range_orderEmbOfFin]; exact ha
        obtain ⟨c, rfl⟩ := hr
        refine ⟨c, ?_, rfl⟩
        rw [List.mem_ofFn]
        exact Exists.intro (σ.symm c) (by simp)
  · intro σ1 _ σ2 _ h
    have h1 := (map_injective_iff.mpr (S.orderEmbOfFin hS).injective) h
    exact ext (fun t => congrFun (ofFn_injective h1) t)
  · intro v hv
    simp only [Finset.mem_filter, mem_NL] at hv
    obtain ⟨hn, hst, hS'⟩ := hv
    have hl : v.length = j := by rw [← hS, ← hS', toFinset_card_of_nodup hn]
    have hex : ∀ t : Fin j, ∃ p : Fin j,
        S.orderEmbOfFin hS p = v[t.val]'(by rw [hl]; exact t.isLt) := by
      intro t
      have hm : v[t.val]'(by rw [hl]; exact t.isLt) ∈ S := by
        rw [← hS']; exact mem_toFinset.mpr (getElem_mem _)
      have hr : v[t.val]'(by rw [hl]; exact t.isLt) ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [range_orderEmbOfFin]; exact hm
      exact hr
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro t1 t2 he
      have h3 := hf t1
      rw [he, hf t2] at h3
      exact Fin.ext (hn.getElem_inj_iff.mp h3.symm)
    have hmap : (ofFn f).map (S.orderEmbOfFin hS) = v := by
      apply ext_getElem
      · simp [hl]
      · intro t h1 h2
        simp only [List.getElem_map, List.getElem_ofFn]
        exact hf ⟨t, by simpa using h1⟩
    refine ⟨ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_, hmap⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hst, ← hmap, st_map _ hmono]
    rfl

lemma Ac_eq (n i : ℕ) : Ac n i = ∑ j ∈ range (n + 1), n.choose j * Pc j i := by
  unfold Ac
  rw [card_eq_sum_card_fiberwise (f := fun v : List (Fin n) => v.toFinset)
    (t := (univ : Finset (Fin n)).powerset)]
  · have hfib : ∀ S ∈ (univ : Finset (Fin n)).powerset,
        (((NL n).filter (fun v => st v = i)).filter (fun v => v.toFinset = S)).card
          = Pc S.card i := by
      intro S _
      rw [← support_count S S.card rfl i, Finset.filter_filter]
    rw [sum_congr rfl hfib, sum_powerset_apply_card (fun j => Pc j i)]
    simp [card_univ]
  · intro v _; simp

/-! ### Complementing the values of a permutation -/

lemma rev_des {m : ℕ} : ∀ l : List (Fin m), l.Nodup → wordDes (l.map rev) + st l = l.length
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    have hab : a ≠ b := fun e => (nodup_cons.mp h).1 (by simp [e])
    have ih := rev_des (b :: l) (nodup_cons.mp h).2
    have hv := val_ne_of_ne hab
    simp only [List.map_cons, wordDes_cons2, List.length_cons, st, Fin.rev_lt_rev] at ih ⊢
    by_cases hlt : b < a
    · have hn : ¬ a < b := not_lt.mpr hlt.le
      rw [if_neg hn, if_pos hlt]; omega
    · have hp : a < b := by rw [Fin.lt_def] at hlt ⊢; omega
      rw [if_pos hp, if_neg hlt]; omega

lemma Pc_eq (j i : ℕ) : Pc j i = if i ≤ j then eulerian1 j (j - i) else 0 := by
  have key : ∀ σ : Equiv.Perm (Fin j),
      wordDes (ofFn (σ.trans revPerm)) + st (ofFn σ) = j := by
    intro σ
    have h := rev_des (ofFn σ) (nodup_ofFn.mpr σ.injective)
    rw [map_ofFn, length_ofFn] at h
    exact h
  have hE : eulerian1 j (j - i)
      = (univ.filter
          (fun σ : Equiv.Perm (Fin j) => wordDes (ofFn σ) = j - i)).card := by
    unfold eulerian1
    exact Nat.subtype_card _ (fun σ => by simp)
  have hinv : ∀ σ : Equiv.Perm (Fin j), (σ.trans revPerm).trans revPerm = σ := by
    intro σ; ext t; simp
  split_ifs with hij
  · rw [hE]
    unfold Pc
    refine card_bij' (fun σ _ => σ.trans revPerm) (fun σ _ => σ.trans revPerm)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have := key σ; omega
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have := key (σ.trans revPerm)
      rw [hinv] at this; omega
    · intro σ _; exact hinv σ
    · intro σ _; exact hinv σ
  · unfold Pc
    rw [card_eq_zero, filter_eq_empty_iff]
    intro σ _ h
    have := key σ; omega

end OMA.P381888

open OMA.S_oeis_a381888 OMA.P381888 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381888.main := by
  intro n k hk
  rw [lhs_eq]
  unfold T
  rw [Finset.sum_congr rfl (fun a _ => head_all n k a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, last_eq, Ac_eq]
  congr 1
  rw [← sum_subset (s₁ := Finset.Icc k n) (s₂ := range (n + 1))]
  · refine sum_congr rfl (fun j hj => ?_)
    rw [Pc_eq, if_pos (mem_Icc.mp hj).1]
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  · intro j hj1 hj2
    simp only [Finset.mem_Icc, Finset.mem_range] at hj1 hj2
    rw [Pc_eq, if_neg (by omega), mul_zero]
