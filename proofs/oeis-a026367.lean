import OMAStatements.S_oeis_a026367

-- Problem: OEIS A026367, Kimberling: -1 < n*r - a(n) < 2 for n >= 1, r = (1 + sqrt 3)/2, where
-- a(n) is the least k with s(k) = n and s = A026366.
-- Statement: statements/oeis-a026367.lean (declaration OMA.S_oeis_a026367.main)
-- The proof follows the proof held for the analogous entry A026363 (A026362, morphism
-- 1 -> 101, 0 -> 11), with the morphism and the bounds changed.

/-!
A026366 is read off the fixed point x of the morphism 1 -> 110, 0 -> 11 (starting with 1),
as noted in OEIS A026367 (positions of the ones of A285431) and A026368 (positions of the
zeros): the c-th one of x (0-based position F c) and the c-th zero of x (position G c) both
carry the value c + 1, and G c = 2 * F c + c + 2, because the c-th zero is the last letter of
the image of the c-th one. Running the defining rule of A026366 (n = s(m) + 2m) against this
description shows s(k) = T(k - 1), so A026367(n) = F (n - 1) + 1.

For the bound, give each zero weight 1 + sqrt(3) and each one weight -1. Substitution
multiplies the weight of a full word by 1 - sqrt(3). The weight z of the prefix in front of a
one stays in [-7/2, 33/10], and in front of a zero in [-9/2, 3/5] (these intervals are mapped
into themselves by the letters of the images). With k = F (n - 1) and D = n*r - a(n) one has
(1 + sqrt 3) * D = 1 - z, which gives -1 < D < 2.
-/

namespace A026367Proof

open OMA.S_oeis_a026367

private def image (b : Bool) : List Bool :=
  if b then [true, true, false] else [true, true]

private def morphStep (w : List Bool) : List Bool := w.flatMap image

private def word (m : ℕ) : List Bool := (morphStep^[m]) [true]

private def fixedPoint (k : ℕ) : Bool := (word (k + 1)).getD k true

private theorem step_cons (b : Bool) (w : List Bool) :
    morphStep (b :: w) = image b ++ morphStep w := rfl

private theorem step_append (u v : List Bool) :
    morphStep (u ++ v) = morphStep u ++ morphStep v := by
  simp [morphStep, List.flatMap_append]

private noncomputable def r : ℝ := Real.sqrt 3

private noncomputable def decay : ℝ := 1 - r

private theorem r_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem r_gt : 173 / 100 < r := by
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private theorem r_lt : r < 17325 / 10000 := by
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem r_gt_one : 1 < r := by
  have := r_gt
  linarith

private theorem decay_nonpos : decay ≤ 0 := by
  have := r_gt_one
  unfold decay
  linarith

private noncomputable def weight (b : Bool) : ℝ := if b then -1 else 1 + r

private noncomputable def score (w : List Bool) : ℝ := (w.map weight).sum

private theorem score_append (u v : List Bool) : score (u ++ v) = score u + score v := by
  simp [score]

private theorem image_score (b : Bool) : score (image b) = decay * weight b := by
  cases b <;> simp [image, score, weight, decay] <;> nlinarith [r_sq]

private theorem step_score (w : List Bool) : score (morphStep w) = decay * score w := by
  induction w with
  | nil => simp [morphStep, score]
  | cons b w ih =>
      rw [step_cons, score_append, image_score, ih]
      change decay * weight b + decay * score w = decay * (weight b + score w)
      rw [mul_add]

private def before : Bool → ℝ → Prop
  | true, z => -(7 / 2) ≤ z ∧ z ≤ 33 / 10
  | false, z => -(9 / 2) ≤ z ∧ z ≤ 3 / 5

private theorem image_prefixes (c b : Bool) (u v : List Bool) (h : image c = u ++ b :: v) :
    (b = true ∧ score u = 0) ∨
    (b = true ∧ score u = -1) ∨
    (c = true ∧ b = false ∧ score u = -2) := by
  rcases u with _ | ⟨a, _ | ⟨d, _ | ⟨e, u⟩⟩⟩ <;>
    cases c <;> cases b <;> simp_all [image, score, weight]
  norm_num

private theorem image_preserves (c b : Bool) (u v : List Bool) (h : image c = u ++ b :: v)
    {z : ℝ} (hb : before c z) : before b (decay * z + score u) := by
  have e3 : decay = 1 - r := rfl
  have hr₁ := r_gt
  have hr₂ := r_lt
  have hd := decay_nonpos
  rcases image_prefixes c b u v h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, rfl, hs⟩
  · rw [hs]
    cases c <;> simp only [before] at hb ⊢
    all_goals
      have l1 := mul_le_mul_of_nonpos_left hb.2 hd
      have l2 := mul_le_mul_of_nonpos_left hb.1 hd
      constructor <;> linarith
  · rw [hs]
    cases c <;> simp only [before] at hb ⊢
    all_goals
      have l1 := mul_le_mul_of_nonpos_left hb.2 hd
      have l2 := mul_le_mul_of_nonpos_left hb.1 hd
      constructor <;> linarith
  · rw [hs]
    simp only [before] at hb ⊢
    have l1 := mul_le_mul_of_nonpos_left hb.2 hd
    have l2 := mul_le_mul_of_nonpos_left hb.1 hd
    constructor <;> linarith

/-- Locate a letter of the substituted word in the image of one source letter. -/
private theorem split_image (w u v : List Bool) (b : Bool)
    (h : morphStep w = u ++ b :: v) :
    ∃ p c s q t, w = p ++ c :: s ∧ image c = q ++ b :: t ∧ u = morphStep p ++ q := by
  induction w generalizing u v with
  | nil => simp [morphStep] at h
  | cons c w ih =>
      rw [step_cons] at h
      rcases List.append_eq_append_iff.mp h with ⟨rem, hu, hw⟩ | ⟨rem, hc, hr⟩
      · obtain ⟨p, d, s, q, t, hp, hd, hq⟩ := ih rem v hw
        refine ⟨c :: p, d, s, q, t, ?_, hd, ?_⟩
        · exact congrArg (List.cons c) hp
        · rw [hu, hq, step_cons, List.append_assoc]
      · cases rem with
        | nil =>
            obtain ⟨p, d, s, q, t, hp, hd, hq⟩ := ih [] v (by simpa using hr.symm)
            refine ⟨c :: p, d, s, q, t, congrArg (List.cons c) hp, hd, ?_⟩
            rw [step_cons, List.append_assoc, ← hq]
            simpa using hc.symm
        | cons e rem =>
            have he : b = e := (List.cons.inj hr).1
            subst e
            exact ⟨[], c, w, u, rem, rfl, hc, rfl⟩

private theorem word_succ (m : ℕ) : word (m + 1) = morphStep (word m) :=
  Function.iterate_succ_apply' _ _ _

private theorem word_bounds (m : ℕ) (u v : List Bool) (b : Bool)
    (h : word m = u ++ b :: v) : before b (score u) := by
  induction m generalizing u v b with
  | zero =>
      change [true] = u ++ b :: v at h
      have hl := congrArg List.length h
      have hu : u = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
      subst u
      have hb : b = true := (List.cons.inj h).1.symm
      subst b
      simp only [before, score, List.map_nil, List.sum_nil]
      norm_num
  | succ m ih =>
      rw [word_succ] at h
      obtain ⟨p, c, s, q, t, hp, hc, hq⟩ := split_image (word m) u v b h
      rw [hq, score_append, step_score]
      exact image_preserves c b q t hc (ih p s c hp)

private theorem step_prefix {u v : List Bool} (h : u <+: v) :
    morphStep u <+: morphStep v := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨morphStep w, (step_append _ _).symm⟩

private theorem word_prefix_succ (m : ℕ) : word m <+: word (m + 1) := by
  induction m with
  | zero => exact ⟨[true, false], rfl⟩
  | succ m ih =>
      rw [word_succ (m + 1), word_succ m]
      exact step_prefix (by simpa only [word_succ m] using ih)

private theorem word_prefix {m n : ℕ} (h : m ≤ n) : word m <+: word n := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih => exact ih.trans (word_prefix_succ _)

private theorem step_length (v : List Bool) : 2 * v.length ≤ (morphStep v).length := by
  induction v with
  | nil => simp [morphStep]
  | cons b v ih =>
      rw [step_cons, List.length_append]
      cases b <;> simp [image] <;> omega

private theorem word_length (m : ℕ) : m + 1 ≤ (word m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
      have h := step_length (word m)
      rw [word_succ]
      omega

private theorem getD_prefix {u v : List Bool} (hp : u <+: v) {k : ℕ}
    (hk : k < u.length) : u.getD k true = v.getD k true := by
  simpa only [List.getElem_eq_getD true] using hp.getElem hk

private theorem word_agrees (m k : ℕ) (hk : k < (word m).length) :
    (word m).getD k true = fixedPoint k := by
  change (word m).getD k true = (word (k + 1)).getD k true
  rcases le_total m (k + 1) with h | h
  · exact getD_prefix (word_prefix h) hk
  · exact (getD_prefix (word_prefix h) (by have := word_length (k + 1); omega)).symm

private theorem word_final (m : ℕ) :
    ∃ u t, word (m + 1) = u ++ true :: t ∧ t.length ≤ 1 := by
  rcases List.eq_nil_or_concat (word m) with h | ⟨p, b, hp⟩
  · have := word_length m
    rw [h] at this
    simp at this
  · rw [word_succ, hp, List.concat_eq_append, step_append]
    cases b
    · exact ⟨morphStep p ++ [true], [], by simp [morphStep, image], by simp⟩
    · exact ⟨morphStep p ++ [true], [false], by simp [morphStep, image], by simp⟩

private abbrev zeroAt (k : ℕ) : Prop := fixedPoint k = false

private abbrev oneAt (k : ℕ) : Prop := fixedPoint k = true

private theorem zeros_infinite : (Set.ofPred zeroAt).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨u, t, hu, ht⟩ := word_final (n + 1)
  have hw : word (n + 1 + 1 + 1) = morphStep u ++ true :: true :: false :: morphStep t := by
    rw [word_succ, hu, step_append, step_cons]
    rfl
  have hu2 : 2 * u.length ≤ (morphStep u).length := step_length u
  have hlu := word_length (n + 1 + 1)
  have hl : (word (n + 1 + 1)).length = u.length + 1 + t.length := by
    rw [hu]
    simp
    omega
  have hlen : (morphStep u).length + 2 < (word (n + 1 + 1 + 1)).length := by
    rw [hw]
    simp
  have hget : (word (n + 1 + 1 + 1)).getD ((morphStep u).length + 2) true = false := by
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp
  exact ⟨(morphStep u).length + 2, (word_agrees _ _ hlen).symm.trans hget, by omega⟩

private theorem ones_infinite : (Set.ofPred oneAt).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨u, t, hu, ht⟩ := word_final (n + 1)
  have hlarge := word_length (n + 1 + 1)
  have hl : (word (n + 1 + 1)).length = u.length + 1 + t.length := by
    rw [hu]
    simp
    omega
  have hget : (word (n + 1 + 1)).getD u.length true = true := by
    rw [hu]
    simp
  exact ⟨u.length, (word_agrees _ _ (by omega)).symm.trans hget, by omega⟩

private theorem score_take (m k : ℕ) (hk : k ≤ (word m).length) :
    score ((word m).take k) = (Nat.count zeroAt k : ℝ) * (2 + r) - (k : ℝ) := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
      have hlt : k < (word m).length := by omega
      have hget : (word m)[k] = fixedPoint k :=
        (List.getElem_eq_getD true).trans (word_agrees m k hlt)
      rw [List.take_succ_eq_append_getElem hlt, score_append, ih (by omega),
        hget, Nat.count_succ]
      by_cases h : zeroAt k
      · rw [if_pos h, show fixedPoint k = false from h]
        simp [score, weight, Nat.cast_add]
        ring
      · have ht : fixedPoint k = true := by
          cases he : fixedPoint k
          · exact (h he).elim
          · rfl
        rw [if_neg h, ht]
        simp [score, weight, Nat.cast_add]
        ring

private theorem count_take (m k : ℕ) (b : Bool) (hk : k ≤ (word m).length) :
    ((word m).take k).count b = Nat.count (fun i => fixedPoint i = b) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hlt : k < (word m).length := by omega
      have hget : (word m)[k] = fixedPoint k :=
        (List.getElem_eq_getD true).trans (word_agrees m k hlt)
      rw [List.take_succ_eq_append_getElem hlt, List.count_append, ih (by omega),
        hget, Nat.count_succ]
      by_cases h : fixedPoint k = b
      · simp [h]
      · simp [h]

private theorem count_split (k : ℕ) : Nat.count zeroAt k + Nat.count oneAt k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.count_succ, Nat.count_succ]
      by_cases h : fixedPoint k = true <;> simp [zeroAt, oneAt, h] <;> omega

private theorem morph_length (u : List Bool) :
    (morphStep u).length = 2 * u.length + u.count true := by
  induction u with
  | nil => simp [morphStep]
  | cons b u ih =>
      rw [step_cons, List.length_append, ih]
      cases b <;> simp [image] <;> omega

private theorem morph_count_false (u : List Bool) :
    (morphStep u).count false = u.count true := by
  induction u with
  | nil => simp [morphStep]
  | cons b u ih =>
      rw [step_cons, List.count_append, ih]
      cases b <;> simp [image] <;> omega

/-- Position of the `c`-th one (0-based count and position). -/
private noncomputable def F (c : ℕ) : ℕ := Nat.nth oneAt c

/-- Position of the `c`-th zero (0-based count and position). -/
private noncomputable def G (c : ℕ) : ℕ := Nat.nth zeroAt c

private theorem F_mem (c : ℕ) : fixedPoint (F c) = true :=
  Nat.nth_mem_of_infinite ones_infinite c

private theorem G_mem (c : ℕ) : fixedPoint (G c) = false :=
  Nat.nth_mem_of_infinite zeros_infinite c

private theorem F_count (c : ℕ) : Nat.count oneAt (F c) = c :=
  Nat.count_nth_of_infinite ones_infinite c

private theorem G_count (c : ℕ) : Nat.count zeroAt (G c) = c :=
  Nat.count_nth_of_infinite zeros_infinite c

private theorem G_inj {c d : ℕ} (h : G c = G d) : c = d :=
  (Nat.nth_strictMono zeros_infinite).injective h

private theorem F_strictMono : StrictMono F := Nat.nth_strictMono ones_infinite

/-- The `c`-th zero is the last letter of the image of the `c`-th one. -/
private theorem G_eq (c : ℕ) : G c = 2 * F c + c + 2 := by
  set j := F c with hj
  have hjt : fixedPoint j = true := F_mem c
  have hjc : Nat.count oneAt j = c := F_count c
  have hlen : j < (word (j + 1)).length := by
    have := word_length (j + 1)
    omega
  set rest := (word (j + 1)).drop (j + 1) with hrest
  set u := (word (j + 1)).take j with hu
  have hget : (word (j + 1))[j] = true :=
    (List.getElem_eq_getD true).trans ((word_agrees _ j hlen).trans hjt)
  have hsplit : word (j + 1) = u ++ true :: rest := by
    have h := (List.take_append_drop j (word (j + 1))).symm
    rwa [List.drop_eq_getElem_cons hlen, hget] at h
  have hu_len : u.length = j := by
    rw [hu, List.length_take]
    omega
  have hu_cnt : u.count true = c := by
    rw [hu, count_take _ _ _ hlen.le]
    exact hjc
  have hw : word (j + 2) = morphStep u ++ true :: true :: false :: morphStep rest := by
    rw [show j + 2 = (j + 1) + 1 from rfl, word_succ, hsplit, step_append, step_cons]
    rfl
  have hmlen : (morphStep u).length = 2 * j + c := by
    rw [morph_length, hu_len, hu_cnt]
  have hp_lt : (morphStep u).length + 2 < (word (j + 2)).length := by
    rw [hw, List.length_append]
    simp
  have hpget : (word (j + 2)).getD ((morphStep u).length + 2) true = false := by
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp
  have hpz : fixedPoint ((morphStep u).length + 2) = false :=
    (word_agrees _ _ hp_lt).symm.trans hpget
  have htake : (word (j + 2)).take ((morphStep u).length + 2) = morphStep u ++ [true, true] := by
    rw [hw, List.take_append]
    simp
  have hpc : Nat.count zeroAt ((morphStep u).length + 2) = c := by
    have h := count_take (j + 2) ((morphStep u).length + 2) false hp_lt.le
    rw [htake, List.count_append, morph_count_false, hu_cnt] at h
    simp at h
    exact h.symm
  have hn : G c = (morphStep u).length + 2 := by
    change Nat.nth zeroAt c = _
    rw [← hpc]
    exact Nat.nth_count hpz
  rw [hn, hmlen]

private theorem F_lt_G (c : ℕ) : F c < G c := by
  rw [G_eq]
  omega

/-- The value carried by position `k`: one more than the number of earlier equal letters. -/
private noncomputable def T (k : ℕ) : ℕ :=
  (if fixedPoint k = true then Nat.count oneAt k else Nat.count zeroAt k) + 1

private theorem T_F (c : ℕ) : T (F c) = c + 1 := by
  unfold T
  rw [if_pos (F_mem c), F_count]

private theorem T_G (c : ℕ) : T (G c) = c + 1 := by
  unfold T
  rw [if_neg (by rw [G_mem c]; decide), G_count]

private theorem T_cases (k : ℕ) :
    ∃ c, T k = c + 1 ∧ ((k = F c ∧ fixedPoint k = true) ∨ (k = G c ∧ fixedPoint k = false)) := by
  cases h : fixedPoint k
  · refine ⟨Nat.count zeroAt k, ?_, Or.inr ⟨(Nat.nth_count (p := zeroAt) h).symm, rfl⟩⟩
    unfold T
    rw [if_neg (by rw [h]; decide)]
  · refine ⟨Nat.count oneAt k, ?_, Or.inl ⟨(Nat.nth_count (p := oneAt) h).symm, rfl⟩⟩
    unfold T
    rw [if_pos h]

private theorem T_eq_iff (k c : ℕ) : T k = c + 1 ↔ k = F c ∨ k = G c := by
  constructor
  · intro h
    obtain ⟨d, hd, hk⟩ := T_cases k
    have hcd : d = c := by omega
    subst hcd
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h | h)
    · rw [h, T_F]
    · rw [h, T_G]

private noncomputable def L (n : ℕ) : List ℕ := (List.range n).map T

private theorem L_succ (n : ℕ) : L (n + 1) = L n ++ [T n] := by
  simp [L, List.range_succ]

private theorem L_length (n : ℕ) : (L n).length = n := by
  simp [L]

private theorem L_getD {n i : ℕ} (hi : i < n) : (L n).getD i 0 = T i := by
  simp [L, List.getD_eq_getElem?_getD, hi]

private theorem count_L (n c : ℕ) :
    (L n).count (c + 1) = (if F c < n then 1 else 0) + (if G c < n then 1 else 0) := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
      rw [L_succ, List.count_append, ih]
      have hFG := F_lt_G c
      have hiff := T_eq_iff n c
      by_cases h1 : n = F c
      · have ht : T n = c + 1 := hiff.2 (Or.inl h1)
        simp only [ht, List.count_singleton_self]
        split_ifs <;> omega
      · by_cases h2 : n = G c
        · have ht : T n = c + 1 := hiff.2 (Or.inr h2)
          simp only [ht, List.count_singleton_self]
          split_ifs <;> omega
        · have ht : T n ≠ c + 1 := fun h => (hiff.1 h).elim h1 h2
          rw [List.count_singleton]
          simp only [beq_iff_eq, ht, if_false]
          split_ifs <;> omega

/-- The only way the first branch of the rule can fire at index `n + 1`. -/
private theorem cond_imp {n m : ℕ}
    (h : 1 ≤ m ∧ m ≤ (L n).length ∧ (L n).count ((L n).getD (m - 1) 0) = 1 ∧
      (L n).length + 1 = (L n).getD (m - 1) 0 + 2 * m) :
    ∃ c, m - 1 = F c ∧ n = G c ∧ T (m - 1) = c + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [L_length] at h2 h4
  rw [L_getD (by omega)] at h3 h4
  obtain ⟨c, hc, hk⟩ := T_cases (m - 1)
  rw [hc, count_L] at h3
  rw [hc] at h4
  have hFG := F_lt_G c
  rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
  · refine ⟨c, hk, ?_, hc⟩
    rw [G_eq, ← hk]
    omega
  · exfalso
    split_ifs at h3 <;> omega

private theorem nextTerm_L (n : ℕ) : nextTerm (L n) = T n := by
  classical
  obtain ⟨c, hc, hk⟩ := T_cases n
  have hFG := F_lt_G c
  rcases hk with ⟨hk, hkt⟩ | ⟨hk, hkf⟩
  · -- a one: the second branch, the least positive value not seen yet
    have hno : ¬ ∃ m, 1 ≤ m ∧ m ≤ (L n).length ∧ (L n).count ((L n).getD (m - 1) 0) = 1 ∧
        (L n).length + 1 = (L n).getD (m - 1) 0 + 2 * m := by
      rintro ⟨m, hm⟩
      obtain ⟨d, _, hd, _⟩ := cond_imp hm
      have := G_mem d
      rw [← hd, hkt] at this
      exact Bool.noConfusion this
    have hnot : c + 1 ∉ L n := by
      rw [← List.count_eq_zero, count_L]
      split_ifs <;> omega
    have hex : ∃ x, 0 < x ∧ x ∉ L n := ⟨c + 1, by omega, hnot⟩
    unfold nextTerm
    rw [dif_neg hno, dif_pos hex, hc]
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, hnot⟩, ?_⟩
    rintro x hx ⟨hx0, hxn⟩
    apply hxn
    obtain ⟨d, rfl⟩ : ∃ d, x = d + 1 := ⟨x - 1, by omega⟩
    rw [← List.count_pos_iff, count_L]
    have hlt : F d < F c := F_strictMono (by omega)
    split_ifs <;> omega
  · -- a zero: the first branch, repeating the value of the matching one
    have hyes : ∃ m, 1 ≤ m ∧ m ≤ (L n).length ∧ (L n).count ((L n).getD (m - 1) 0) = 1 ∧
        (L n).length + 1 = (L n).getD (m - 1) 0 + 2 * m := by
      refine ⟨F c + 1, by omega, ?_, ?_, ?_⟩
      · rw [L_length]
        omega
      · rw [Nat.add_sub_cancel, L_getD (by omega), T_F, count_L]
        split_ifs <;> omega
      · rw [Nat.add_sub_cancel, L_getD (by omega), T_F, L_length, hk, G_eq]
        omega
    unfold nextTerm
    rw [dif_pos hyes]
    obtain ⟨d, hd1, hd2, hd3⟩ := cond_imp (Nat.find_spec hyes)
    have hdc : d = c := G_inj (hd2.symm.trans hk)
    subst hdc
    have hlt : Nat.find hyes - 1 < n := by
      have h2 := (Nat.find_spec hyes).2.1
      have h3 : (L n).length = n := L_length n
      omega
    rw [L_getD hlt, hd3, hc]

private theorem terms_eq (n : ℕ) : terms n = L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [terms, ih, nextTerm_L, L_succ]

private theorem s_eq {k : ℕ} (hk : 1 ≤ k) : s k = T (k - 1) := by
  unfold s
  rw [terms_eq, L_getD (by omega)]

private theorem a_eq {n : ℕ} (hn : 1 ≤ n) : a n = F (n - 1) + 1 := by
  have hmem : F (n - 1) + 1 ∈ {k : ℕ | 1 ≤ k ∧ s k = n} := by
    refine ⟨by omega, ?_⟩
    rw [s_eq (by omega), Nat.add_sub_cancel, T_F]
    omega
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨hk1, hk2⟩
  rw [s_eq hk1] at hk2
  have h := (T_eq_iff (k - 1) (n - 1)).1 (by omega)
  have hFG := F_lt_G (n - 1)
  rcases h with h | h <;> omega

end A026367Proof

open A026367Proof OMA.S_oeis_a026367 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026367.main := by
  intro n hn
  set k := F (n - 1) with hkdef
  have hkt : fixedPoint k = true := F_mem (n - 1)
  have hko : Nat.count oneAt k = n - 1 := F_count (n - 1)
  have hsplit_cnt := count_split k
  have hk : k < (word (k + 1)).length := by
    have h := word_length (k + 1)
    omega
  have hget : (word (k + 1))[k] = true := by
    exact (List.getElem_eq_getD true).trans ((word_agrees _ k hk).trans hkt)
  have hsplit : word (k + 1) = (word (k + 1)).take k ++ true :: (word (k + 1)).drop (k + 1) := by
    have h := (List.take_append_drop k (word (k + 1))).symm
    rwa [List.drop_eq_getElem_cons hk, hget] at h
  have hb := word_bounds (k + 1) _ _ true hsplit
  simp only [before] at hb
  rw [score_take (k + 1) k hk.le] at hb
  have hz : (Nat.count zeroAt k : ℝ) + (n : ℝ) - 1 = (k : ℝ) := by
    have h : Nat.count zeroAt k + n = k + 1 := by omega
    have h' : ((Nat.count zeroAt k + n : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  rw [a_eq hn]
  push_cast
  have hr1 := r_gt_one
  have hr2 := r_sq
  change -1 < (n : ℝ) * ((1 + r) / 2) - ((k : ℝ) + 1) ∧
    (n : ℝ) * ((1 + r) / 2) - ((k : ℝ) + 1) < 2
  set z : ℝ := (Nat.count zeroAt k : ℝ)
  set D : ℝ := (n : ℝ) * ((1 + r) / 2) - ((k : ℝ) + 1) with hD
  have hkey : (1 + r) * D = 1 - (z * (2 + r) - k) := by
    rw [hD]
    linear_combination ((n : ℝ) / 2) * hr2 + (2 + r) * hz
  have hr3 := r_gt
  have hpos : (0 : ℝ) ≤ 1 + r := by linarith
  constructor
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 + r) * D ≤ (1 + r) * (-1) := mul_le_mul_of_nonneg_left hc hpos
    linarith [hb.1, hb.2]
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 + r) * 2 ≤ (1 + r) * D := mul_le_mul_of_nonneg_left hc hpos
    linarith [hb.1, hb.2]
