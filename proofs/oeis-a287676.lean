import OMAStatements.S_oeis_a287676
import Mathlib

namespace OMA.S_oeis_a287676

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

theorem W_count1 (p q : ℝ) (u : List ℕ) (hu : ∀ y ∈ u, y ≤ 1) :
    W p q u = (q - p) * (u.count 1 : ℝ) + p * (u.length : ℝ) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    have hx : x ≤ 1 := hu x (by simp)
    have ih' := ih (fun y hy => hu y (by simp [hy]))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · rw [List.count_cons_of_ne (by omega)]
      simp only [W, wt, ih', List.length_cons]; push_cast; ring
    · simp only [W, wt, ih', List.count_cons_self, List.length_cons]; push_cast; ring

theorem bin_flatMap (f : ℕ → List ℕ) (hf : ∀ x, ∀ y ∈ f x, y ≤ 1) (u : List ℕ) :
    ∀ y ∈ u.flatMap f, y ≤ 1 := by
  intro y hy
  rw [List.mem_flatMap] at hy
  obtain ⟨x, _, hx⟩ := hy
  exact hf x y hx

theorem flatMap_ne (f : ℕ → List ℕ) (hf : ∀ x, f x ≠ []) (u : List ℕ) (hu : u ≠ []) :
    u.flatMap f ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x u => rw [List.flatMap_cons]; simp [hf x]

theorem chain_map (f : ℕ → List ℕ) (hf : ∀ x, f x ≠ []) (v : ℕ → List ℕ) (hv : Chain v) :
    Chain (fun k => (v k).flatMap f) := by
  intro k
  obtain ⟨t, ht, h⟩ := hv k
  exact ⟨t.flatMap f, flatMap_ne f hf t ht, by simp only [h, List.flatMap_append]⟩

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

theorem hs_sq : Real.sqrt 5 * Real.sqrt 5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem s_lo : (2236067977 / 1000000000 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem s_hi : Real.sqrt 5 < (2236067978 / 1000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The bound on the weight of the letters before a position, by the letter there. -/
def BF (e : ℝ) (x : ℕ) : Prop :=
  if x = 0 then ((-3 : ℝ) + (1 : ℝ) * Real.sqrt 5) < e ∧ e < ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5)
  else ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-1 : ℝ) + (1 : ℝ) * Real.sqrt 5)

theorem BF_zero (e : ℝ) : BF e 0 ↔ ((-3 : ℝ) + (1 : ℝ) * Real.sqrt 5) < e ∧ e < ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5) := by simp [BF]

theorem BF_one (e : ℝ) : BF e 1 ↔ ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-1 : ℝ) + (1 : ℝ) * Real.sqrt 5) := by simp [BF]

theorem BF_succ (e : ℝ) (x : ℕ) : BF e (x + 1) ↔ ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-1 : ℝ) + (1 : ℝ) * Real.sqrt 5) := by simp [BF]

/-- The bound on the weight of the letters before a position, by the letter there. -/
def BO (e : ℝ) (x : ℕ) : Prop :=
  if x = 0 then ((-5 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-1 : ℝ) + (1 : ℝ) * Real.sqrt 5)
  else ((-6 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5)

theorem BO_zero (e : ℝ) : BO e 0 ↔ ((-5 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-1 : ℝ) + (1 : ℝ) * Real.sqrt 5) := by simp [BO]

theorem BO_one (e : ℝ) : BO e 1 ↔ ((-6 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5) := by simp [BO]

theorem BO_succ (e : ℝ) (x : ℕ) : BO e (x + 1) ↔ ((-6 : ℝ) + (2 : ℝ) * Real.sqrt 5) < e ∧ e < ((-4 : ℝ) + (2 : ℝ) * Real.sqrt 5) := by simp [BO]

theorem mu0_pos : 0 < -((1/2 : ℝ) + (-1/2 : ℝ) * Real.sqrt 5) := by
  have h1 := s_lo
  have h2 := s_hi
  linarith

theorem e0_0 : W ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) (fibSigma 0) = ((1/2 : ℝ) + (-1/2 : ℝ) * Real.sqrt 5) * ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) := by
  show ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) + (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) + ((0 : ℝ))) = _
  linear_combination (-1/2 : ℝ) * hs_sq

theorem e0_1 (y : ℕ) : W ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) (fibSigma (y + 1)) = ((1/2 : ℝ) + (-1/2 : ℝ) * Real.sqrt 5) * ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) := by
  show ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) + ((0 : ℝ)) = _
  linear_combination (-1/2 : ℝ) * hs_sq

theorem c0 : ∀ e x, BF e x → Chk BF ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) (((1/2 : ℝ) + (-1/2 : ℝ) * Real.sqrt 5) * e) (fibSigma x) := by
  intro e x h
  have hlo := s_lo
  have hhi := s_hi
  have hsq := hs_sq
  rcases x with _ | x
  · rw [BF_zero] at h
    obtain ⟨h1, h2⟩ := h
    have hm1 := mul_pos mu0_pos (sub_pos.2 h1)
    have hm2 := mul_pos mu0_pos (sub_pos.2 h2)
    show BF (((1/2 : ℝ) + (-1/2 : ℝ) * Real.sqrt 5) * e) 0 ∧
      BF (((1/2 : ℝ) + (-1/2 : ℝ) * Real.sqrt 5) * e + ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5)) 1 ∧ True
    refine ⟨(BF_zero _).2 ⟨?_, ?_⟩, (BF_one _).2 ⟨?_, ?_⟩, trivial⟩ <;> linarith
  · rw [BF_succ] at h
    obtain ⟨h1, h2⟩ := h
    have hm1 := mul_pos mu0_pos (sub_pos.2 h1)
    have hm2 := mul_pos mu0_pos (sub_pos.2 h2)
    show BF (((1/2 : ℝ) + (-1/2 : ℝ) * Real.sqrt 5) * e) 0 ∧ True
    refine ⟨(BF_zero _).2 ⟨?_, ?_⟩, trivial⟩ <;> linarith

theorem mu1_pos : 0 < (1 : ℝ) := by
  have h1 := s_lo
  have h2 := s_hi
  linarith

theorem e1_0 : W (-1 : ℝ) ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) (phi 0) = (1 : ℝ) * ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) := by
  show ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) + ((0 : ℝ)) = _
  linear_combination (0 : ℝ) * hs_sq

theorem e1_1 (y : ℕ) : W (-1 : ℝ) ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) (phi (y + 1)) = (1 : ℝ) * ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) := by
  show (-1 : ℝ) + ((-1 : ℝ) + (((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) + ((0 : ℝ)))) = _
  linear_combination (0 : ℝ) * hs_sq

theorem c1 : ∀ e x, BF e x → Chk BO (-1 : ℝ) ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) ((1 : ℝ) * e) (phi x) := by
  intro e x h
  have hlo := s_lo
  have hhi := s_hi
  have hsq := hs_sq
  rcases x with _ | x
  · rw [BF_zero] at h
    obtain ⟨h1, h2⟩ := h
    have hm1 := mul_pos mu1_pos (sub_pos.2 h1)
    have hm2 := mul_pos mu1_pos (sub_pos.2 h2)
    show BO ((1 : ℝ) * e) 1 ∧ True
    refine ⟨(BO_one _).2 ⟨?_, ?_⟩, trivial⟩ <;> linarith
  · rw [BF_succ] at h
    obtain ⟨h1, h2⟩ := h
    have hm1 := mul_pos mu1_pos (sub_pos.2 h1)
    have hm2 := mul_pos mu1_pos (sub_pos.2 h2)
    show BO ((1 : ℝ) * e) 0 ∧
      BO ((1 : ℝ) * e + (-1 : ℝ)) 0 ∧
      BO ((1 : ℝ) * e + (-1 : ℝ) + (-1 : ℝ)) 1 ∧ True
    refine ⟨(BO_zero _).2 ⟨?_, ?_⟩, (BO_zero _).2 ⟨?_, ?_⟩, (BO_one _).2 ⟨?_, ?_⟩, trivial⟩ <;> linarith

theorem fib_bin0 : ∀ x, ∀ y ∈ fibSigma x, y ≤ 1 := by
  intro x y hy
  rcases x with _ | x <;> simp [fibSigma] at hy <;> omega

theorem fib_ne : ∀ x, fibSigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [fibSigma]

theorem phi_bin : ∀ x, ∀ y ∈ phi x, y ≤ 1 := by
  intro x y hy
  rcases x with _ | x <;> simp [phi] at hy <;> omega

theorem phi_ne : ∀ x, phi x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [phi]

theorem fib_succ (k : ℕ) : fib (k + 1) = (fib k).flatMap fibSigma := by
  unfold fib
  rw [Function.iterate_succ_apply']

theorem fib_chain : Chain fib :=
  chain_of (fun u => u.flatMap fibSigma) (fun _ _ => List.flatMap_append)
    (flatMap_ne fibSigma fib_ne) fib fib_succ [1] (by simp) (by rfl)

/-- The word used for position i. -/
def w (k : ℕ) : List ℕ := (fib k).flatMap phi

theorem w_chain : Chain w := chain_map phi phi_ne fib fib_chain

theorem w_bin (k : ℕ) : ∀ y ∈ w k, y ≤ 1 := bin_flatMap phi phi_bin _

theorem bound_fib (k : ℕ) : Bnd BF ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) (fib k) := by
  induction k with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      have : L < 1 := hL
      omega
    subst hL0
    show BF (0 : ℝ) 0
    rw [BF_zero]
    have hlo := s_lo
    have hhi := s_hi
    constructor <;> linarith
  | succ k ih =>
    rw [fib_succ]
    exact Bnd_step fibSigma _ _ _ _ _ BF BF e0_0 e0_1 c0 _ ih

theorem bound (k : ℕ) : Bnd BO (-1 : ℝ) ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) (w k) :=
  Bnd_step phi _ _ _ _ _ BF BO e1_0 e1_1 c1 _ (bound_fib k)

theorem B_low (e : ℝ) (x : ℕ) (h : BO e x) : (-3 : ℝ) ≤ e := by
  have hlo := s_lo
  have hhi := s_hi
  rcases x with _ | x
  · rw [BO_zero] at h
    linarith [h.1]
  · rw [BO_succ] at h
    linarith [h.1]

theorem r_pos : 0 < ((4 : ℝ) + (-1 : ℝ) * Real.sqrt 5) := by
  have hlo := s_lo
  have hhi := s_hi
  linarith

theorem w_low (K L : ℕ) (hL : L < (w K).length) :
    (-3 : ℝ) ≤ ((4 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * (((w K).take L).count 1 : ℝ) - L := by
  have hb := B_low _ _ (bound K L hL)
  have hW := W_count1 (-1 : ℝ) ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) ((w K).take L) (fun y hy => w_bin K y (List.mem_of_mem_take hy))
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW] at hb
  linarith

theorem conjecture : ∀ n : ℕ, 1 ≤ n →
    -1 < (n : ℝ) * (4 - Real.sqrt 5) - a n ∧ (n : ℝ) * (4 - Real.sqrt 5) - a n < 2 := by
  intro n hn
  have hinf := chain_inf w w_chain 1 _ _ r_pos w_low
  obtain ⟨K, L, hL, hl, han, hcnt⟩ := chain_nth w w_chain 1 hinf n hn
  have han' : a n = L + 1 := han
  have hb := bound K L hL
  rw [hl, BO_one] at hb
  have hW := W_count1 (-1 : ℝ) ((3 : ℝ) + (-1 : ℝ) * Real.sqrt 5) ((w K).take L) (fun y hy => w_bin K y (List.mem_of_mem_take hy))
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW] at hb
  have hn' : (n : ℝ) = (((w K).take L).count 1 : ℝ) + 1 := by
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

end OMA.S_oeis_a287676

theorem OMA.solution : type_of% @OMA.S_oeis_a287676.main :=
  OMA.S_oeis_a287676.conjecture
