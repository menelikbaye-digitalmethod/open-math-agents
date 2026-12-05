import OMAStatements.S_oeis_a284506
import Mathlib

namespace OMA.S_oeis_a284506

/-- Weight of a letter: p for 0, q for anything else. -/
def wt (p q : ℝ) : ℕ → ℝ
  | 0 => p
  | _ => q

/-- Weight of a word. -/
def W (p q : ℝ) : List ℕ → ℝ
  | [] => 0
  | y :: v => wt p q y + W p q v

theorem W_append (p q : ℝ) (u v : List ℕ) : W p q (u ++ v) = W p q u + W p q v := by
  induction u with
  | nil => simp [W]
  | cons x u ih => simp only [List.cons_append, W, ih]; ring

/-- A morphism whose letter images have weights mu * p and mu * q multiplies weights by mu. -/
theorem W_flatMap (f : ℕ → List ℕ) (p q p' q' mu : ℝ) (h0 : W p' q' (f 0) = mu * p)
    (h1 : ∀ y, W p' q' (f (y + 1)) = mu * q) (u : List ℕ) :
    W p' q' (u.flatMap f) = mu * W p q u := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rw [List.flatMap_cons, W_append, ih]
    rcases x with _ | x
    · rw [h0]; simp only [W, wt]; ring
    · rw [h1]; simp only [W, wt]; ring

/-- `Chk B p q c v`: the bound B holds before every letter of v, the weight before v being c. -/
def Chk (B : ℝ → ℕ → Prop) (p q : ℝ) : ℝ → List ℕ → Prop
  | _, [] => True
  | c, y :: v => B c y ∧ Chk B p q (c + wt p q y) v

theorem Chk_spec (B : ℝ → ℕ → Prop) (p q : ℝ) : ∀ (v : List ℕ) (c : ℝ), Chk B p q c v →
    ∀ t, t < v.length → B (c + W p q (v.take t)) (v.getD t 0) := by
  intro v
  induction v with
  | nil => intro c _ t ht; simp at ht
  | cons y v ih =>
    intro c h t ht
    rcases t with _ | t
    · simpa [W] using h.1
    · have := ih (c + wt p q y) h.2 t (by simpa using ht)
      simp only [List.take_succ_cons, W, List.getD_cons_succ]
      rw [← add_assoc]
      exact this

/-- If B holds before every letter of u (after the word pre), then B' holds before every letter
of the image of u (after the image of pre). -/
theorem step (f : ℕ → List ℕ) (p q p' q' mu : ℝ) (B B' : ℝ → ℕ → Prop)
    (h0 : W p' q' (f 0) = mu * p) (h1 : ∀ y, W p' q' (f (y + 1)) = mu * q)
    (hc : ∀ e x, B e x → Chk B' p' q' (mu * e) (f x)) :
    ∀ (u pre : List ℕ), (∀ j, j < u.length → B (W p q (pre ++ u.take j)) (u.getD j 0)) →
      ∀ L, L < (u.flatMap f).length →
        B' (W p' q' (pre.flatMap f ++ (u.flatMap f).take L)) ((u.flatMap f).getD L 0) := by
  intro u
  induction u with
  | nil => intro pre _ L hL; simp at hL
  | cons x u ih =>
    intro pre hb L hL
    rw [List.flatMap_cons] at hL ⊢
    rcases Nat.lt_or_ge L (f x).length with h | h
    · have hb0 := hb 0 (by simp)
      rw [List.take_zero, List.append_nil, List.getD_cons_zero] at hb0
      have := Chk_spec B' p' q' (f x) _ (hc _ _ hb0) L h
      rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ h, W_append,
        W_flatMap f p q p' q' mu h0 h1]
      exact this
    · obtain ⟨M, rfl⟩ : ∃ M, L = (f x).length + M := ⟨L - (f x).length, by omega⟩
      have hb' : ∀ j, j < u.length → B (W p q ((pre ++ [x]) ++ u.take j)) (u.getD j 0) := by
        intro j hj
        have := hb (j + 1) (by simp; omega)
        rw [List.take_succ_cons, List.getD_cons_succ] at this
        rw [List.append_assoc, List.singleton_append]
        exact this
      have := ih (pre ++ [x]) hb' M (by rw [List.length_append] at hL; omega)
      rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc] at this
      rw [List.take_length_add_append, List.getD_append_right _ _ _ _ (by omega),
        Nat.add_sub_cancel_left]
      exact this

/-- A chain of words, each a proper prefix of the next. -/
def Chain (w : ℕ → List ℕ) : Prop := ∀ k, ∃ t, t ≠ [] ∧ w (k + 1) = w k ++ t

theorem chain_of (g : List ℕ → List ℕ) (hg : ∀ u v, g (u ++ v) = g u ++ g v)
    (hne : ∀ u, u ≠ [] → g u ≠ []) (w : ℕ → List ℕ) (hw : ∀ k, w (k + 1) = g (w k))
    (t0 : List ℕ) (ht0 : t0 ≠ []) (h01 : w 1 = w 0 ++ t0) : Chain w := by
  intro k
  induction k with
  | zero => exact ⟨t0, ht0, h01⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    exact ⟨g t, hne t ht, by rw [hw (k + 1), h, hg, ← hw k, h]⟩

theorem chain_mono (w : ℕ → List ℕ) (hw : Chain w) {j k : ℕ} (h : j ≤ k) :
    ∃ t, w k = w j ++ t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, _, hs⟩ := hw k
    exact ⟨t ++ s, by rw [hs, ht, List.append_assoc]⟩

theorem chain_len (w : ℕ → List ℕ) (hw : Chain w) (k : ℕ) : k ≤ (w k).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := hw k
    have : 1 ≤ t.length := List.length_pos_iff.2 ht
    rw [h, List.length_append]
    omega

/-- Every word of the chain long enough to contain position i agrees with `w (i + 1)` there. -/
theorem chain_agree (w : ℕ → List ℕ) (hw : Chain w) (K i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ (w K).length) : (w i).getD (i - 1) 0 = (w K).getD (i - 1) 0 := by
  have hl := chain_len w hw i
  rcases le_total i K with h | h
  · obtain ⟨t, ht⟩ := chain_mono w hw h
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := chain_mono w hw h
    rw [ht, List.getD_append _ _ _ _ (by omega)]

theorem chain_count (w : ℕ → List ℕ) (hw : Chain w) (l K m : ℕ) (hm : m ≤ (w K).length) :
    Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (m + 1) = ((w K).take m).count l := by
  induction m with
  | zero => simp [Nat.count_succ]
  | succ m ih =>
    have hlt : m < (w K).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.count_append, List.count_singleton]
    have hag := chain_agree w hw K (m + 1) (by omega) (by omega)
    rw [show (w K).getD (m + 1 - 1) 0 = (w K)[m] by
      rw [Nat.add_sub_cancel, List.getD_eq_getElem (w K) 0 hlt]] at hag
    rw [hag]
    by_cases h : (w K)[m] = l
    · simp [h]
    · simp [h]

/-- The letter l occurs infinitely often when r * (number of l) - length is bounded below on
the prefixes. -/
theorem chain_inf (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r lo : ℝ) (hr : 0 < r)
    (hb : ∀ K L, L < (w K).length → lo ≤ r * (((w K).take L).count l : ℝ) - L) :
    (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨L, hL⟩ := exists_nat_gt (r * (hfin.toFinset.card : ℝ) - lo)
  have hlen := chain_len w hw (L + 1)
  have h1 := hb (L + 1) L (by omega)
  have h2 := chain_count w hw l (L + 1) L (by omega)
  have h3 : Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (L + 1) ≤ hfin.toFinset.card :=
    Nat.count_le_card hfin _
  rw [h2] at h3
  have h4 : (((w (L + 1)).take L).count l : ℝ) ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast h3
  nlinarith

/-- The n-th position of l: the letter there, and the count of l before it. -/
theorem chain_nth (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ)
    (hinf : (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite) (n : ℕ)
    (hn : 1 ≤ n) : ∃ K L, L < (w K).length ∧ (w K).getD L 0 = l ∧
      Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) = L + 1 ∧
      ((w K).take L).count l + 1 = n := by
  have hp : 1 ≤ Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) ∧
      (w (Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1))).getD
        (Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) - 1) 0 = l :=
    Nat.nth_mem_of_infinite hinf (n - 1)
  have hc := Nat.count_nth_of_infinite hinf (n - 1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp.1
  rw [hm] at hp hc
  have hlen := chain_len w hw (m + 1)
  have h1 := chain_count w hw l (m + 1) m (by omega)
  refine ⟨m + 1, m, by omega, ?_, hm, ?_⟩
  · exact hp.2
  · have h2 := chain_count w hw l (m + 1) (m + 1) (by omega)
    rw [Nat.count_succ, hc, if_pos hp] at h2
    have h3 : ((w (m + 1)).take (m + 1)).count l = ((w (m + 1)).take m).count l + 1 := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.count_append, List.count_singleton]
      have := hp.2
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ 0 (by omega)] at this
      simp [this]
    omega

theorem W_count0 (p q : ℝ) (u : List ℕ) :
    W p q u = (p - q) * (u.count 0 : ℝ) + q * (u.length : ℝ) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rcases x with _ | x
    · simp only [W, wt, ih, List.count_cons_self, List.length_cons]; push_cast; ring
    · rw [List.count_cons_of_ne (by omega)]
      simp only [W, wt, ih, List.length_cons]; push_cast; ring

theorem flatMap_ne (f : ℕ → List ℕ) (hf : ∀ x, f x ≠ []) (u : List ℕ) (hu : u ≠ []) :
    u.flatMap f ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x u => rw [List.flatMap_cons]; simp [hf x]

/-- The bound B holds before every letter of u. -/
def Bnd (B : ℝ → ℕ → Prop) (p q : ℝ) (u : List ℕ) : Prop :=
  ∀ L, L < u.length → B (W p q (u.take L)) (u.getD L 0)

theorem Bnd_step (f : ℕ → List ℕ) (p q p' q' mu : ℝ) (B B' : ℝ → ℕ → Prop)
    (h0 : W p' q' (f 0) = mu * p) (h1 : ∀ y, W p' q' (f (y + 1)) = mu * q)
    (hc : ∀ e x, B e x → Chk B' p' q' (mu * e) (f x)) (u : List ℕ) (hu : Bnd B p q u) :
    Bnd B' p' q' (u.flatMap f) := by
  intro L hL
  have := step f p q p' q' mu B B' h0 h1 hc u []
    (fun j hj => by rw [List.nil_append]; exact hu j hj) L hL
  rw [List.flatMap_nil, List.nil_append] at this
  exact this

theorem hs_sq : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem s_lo : (1732050807 / 1000000000 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem s_hi : Real.sqrt 3 < (1732050808 / 1000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The bound on the weight of the letters before a position, by the letter there. -/
def B0 (e : ℝ) (x : ℕ) : Prop :=
  if x = 0 then ((-2 : ℝ) + (-4/3 : ℝ) * Real.sqrt 3) < e ∧ e < ((3/2 : ℝ) + (1/6 : ℝ) * Real.sqrt 3)
  else ((-1 : ℝ) + (-4/3 : ℝ) * Real.sqrt 3) < e ∧ e < ((2 : ℝ) + (2/3 : ℝ) * Real.sqrt 3)

theorem B0_zero (e : ℝ) : B0 e 0 ↔ ((-2 : ℝ) + (-4/3 : ℝ) * Real.sqrt 3) < e ∧ e < ((3/2 : ℝ) + (1/6 : ℝ) * Real.sqrt 3) := by simp [B0]

theorem B0_one (e : ℝ) : B0 e 1 ↔ ((-1 : ℝ) + (-4/3 : ℝ) * Real.sqrt 3) < e ∧ e < ((2 : ℝ) + (2/3 : ℝ) * Real.sqrt 3) := by simp [B0]

theorem B0_succ (e : ℝ) (x : ℕ) : B0 e (x + 1) ↔ ((-1 : ℝ) + (-4/3 : ℝ) * Real.sqrt 3) < e ∧ e < ((2 : ℝ) + (2/3 : ℝ) * Real.sqrt 3) := by simp [B0]

theorem mu0_pos : 0 < -((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) := by
  have h1 := s_lo
  have h2 := s_hi
  linarith

theorem e0_0 : W ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) (-1 : ℝ) (sigma 0) = ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) := by
  show (-1 : ℝ) + ((0 : ℝ)) = _
  linear_combination (1/2 : ℝ) * hs_sq

theorem e0_1 (y : ℕ) : W ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) (-1 : ℝ) (sigma (y + 1)) = ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * (-1 : ℝ) := by
  show (-1 : ℝ) + ((-1 : ℝ) + (((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) + (((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) + ((0 : ℝ))))) = _
  linear_combination (0 : ℝ) * hs_sq

theorem c0 : ∀ e x, B0 e x → Chk B0 ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) (-1 : ℝ) (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * e) (sigma x) := by
  intro e x h
  have hlo := s_lo
  have hhi := s_hi
  have hsq := hs_sq
  rcases x with _ | x
  · rw [B0_zero] at h
    obtain ⟨h1, h2⟩ := h
    have hm1 := mul_pos mu0_pos (sub_pos.2 h1)
    have hm2 := mul_pos mu0_pos (sub_pos.2 h2)
    show B0 (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * e) 1 ∧ True
    refine ⟨(B0_one _).2 ⟨?_, ?_⟩, trivial⟩ <;> linarith
  · rw [B0_succ] at h
    obtain ⟨h1, h2⟩ := h
    have hm1 := mul_pos mu0_pos (sub_pos.2 h1)
    have hm2 := mul_pos mu0_pos (sub_pos.2 h2)
    show B0 (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * e) 1 ∧
      B0 (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * e + (-1 : ℝ)) 1 ∧
      B0 (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * e + (-1 : ℝ) + (-1 : ℝ)) 0 ∧
      B0 (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 3) * e + (-1 : ℝ) + (-1 : ℝ) + ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3)) 0 ∧ True
    refine ⟨(B0_one _).2 ⟨?_, ?_⟩, (B0_one _).2 ⟨?_, ?_⟩, (B0_zero _).2 ⟨?_, ?_⟩, (B0_zero _).2 ⟨?_, ?_⟩, trivial⟩ <;> linarith

theorem sig_ne : ∀ x, sigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [sigma]

theorem iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

/-- The word used for position i is `iter i`. -/
def w (k : ℕ) : List ℕ := iter k

theorem w_chain : Chain w :=
  chain_of (fun u => u.flatMap sigma) (fun _ _ => List.flatMap_append)
    (flatMap_ne sigma sig_ne) w iter_succ [1, 0, 0] (by simp) (by rfl)

theorem bound (k : ℕ) : Bnd B0 ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) (-1 : ℝ) (w k) := by
  induction k with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      have : L < 1 := hL
      omega
    subst hL0
    show B0 (0 : ℝ) 1
    rw [B0_one]
    have hlo := s_lo
    have hhi := s_hi
    constructor <;> linarith
  | succ k ih =>
    show Bnd B0 _ _ (iter (k + 1))
    rw [iter_succ]
    exact Bnd_step sigma _ _ _ _ _ B0 B0 e0_0 e0_1 c0 _ ih

theorem B_low (e : ℝ) (x : ℕ) (h : B0 e x) : (-6 : ℝ) ≤ e := by
  have hlo := s_lo
  have hhi := s_hi
  rcases x with _ | x
  · rw [B0_zero] at h
    linarith [h.1]
  · rw [B0_succ] at h
    linarith [h.1]

theorem r_pos : 0 < ((3/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) := by
  have hlo := s_lo
  have hhi := s_hi
  linarith

theorem w_low (K L : ℕ) (hL : L < (w K).length) :
    (-6 : ℝ) ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) * (((w K).take L).count 0 : ℝ) - L := by
  have hb := B_low _ _ (bound K L hL)
  have hW := W_count0 ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) (-1 : ℝ) ((w K).take L)
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW] at hb
  linarith

theorem conjecture : ∀ n : ℕ, 1 ≤ n →
    -3 < (n : ℝ) * ((3 + Real.sqrt 3) / 2) - a n ∧ (n : ℝ) * ((3 + Real.sqrt 3) / 2) - a n < 4 := by
  intro n hn
  have hinf := chain_inf w w_chain 0 _ _ r_pos w_low
  obtain ⟨K, L, hL, hl, han, hcnt⟩ := chain_nth w w_chain 0 hinf n hn
  have han' : a n = L + 1 := han
  have hb := bound K L hL
  rw [hl, B0_zero] at hb
  have hW := W_count0 ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 3) (-1 : ℝ) ((w K).take L)
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW] at hb
  have hn' : (n : ℝ) = (((w K).take L).count 0 : ℝ) + 1 := by
    rw [← hcnt]
    push_cast
    ring
  have hlo := s_lo
  have hhi := s_hi
  have hsq := hs_sq
  obtain ⟨hb1, hb2⟩ := hb
  rw [han', hn']
  push_cast
  constructor <;> nlinarith

end OMA.S_oeis_a284506

theorem OMA.solution : type_of% @OMA.S_oeis_a284506.main :=
  OMA.S_oeis_a284506.conjecture
