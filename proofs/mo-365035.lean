import OMAStatements.S_mo_365035
import Mathlib

-- Disproof: nine explicit integer hexagons whose turn sign patterns differ pairwise up to
-- renumbering (rotation or reversal of the cycle). A turn sign cannot change during a motion
-- (intermediate value theorem), so there are at least 9 classes, not 8.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_365035
open OMA.S_mo_365035

/-- Twice the signed area of the triangle `a b c`. -/
def o (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The turn at joint `i + 1`. -/
def cr (p : Fin 6 → ℝ × ℝ) (i : Fin 6) : ℝ := o (p i) (p (i + 1)) (p (i + 2))

lemma two_eq (i : Fin 6) : i + 2 = i + 1 + 1 := by revert i; decide

lemma o_seg {a b x : ℝ × ℝ} (hx : x ∈ segment ℝ a b) : o a b x = 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  obtain rfl : s = 1 - t := by linarith
  simp only [o, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma o_aff (a b c d : ℝ × ℝ) {u v : ℝ} (huv : u + v = 1) :
    o a b (u • c + v • d) = u * o a b c + v * o a b d := by
  obtain rfl : u = 1 - v := by linarith
  simp only [o, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma sep1 {a b c d x : ℝ × ℝ} (h : 0 < o a b c * o a b d) (hx : x ∈ segment ℝ a b)
    (hy : x ∈ segment ℝ c d) : False := by
  have h0 := o_seg hx
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hy
  rw [o_aff a b c d huv] at h0
  have e : o a b c * o a b d = u * (o a b c * o a b d) + v * (o a b c * o a b d) := by
    rw [← add_mul, huv, one_mul]
  have hA := congrArg (· * o a b c) h0
  have hB := congrArg (· * o a b d) h0
  simp only [zero_mul] at hA hB
  nlinarith [mul_nonneg hu (sq_nonneg (o a b c)), mul_nonneg hv (sq_nonneg (o a b d)),
    mul_nonneg hu h.le, mul_nonneg hv h.le]

/-- A strict separation test for two segments. -/
def Sep (a b c d : ℝ × ℝ) : Prop := 0 < o a b c * o a b d ∨ 0 < o c d a * o c d b

lemma sep {a b c d x : ℝ × ℝ} (h : Sep a b c d) (hx : x ∈ segment ℝ a b)
    (hy : x ∈ segment ℝ c d) : False :=
  h.elim (fun h => sep1 h hx hy) (fun h => sep1 h hy hx)

lemma adj {a b c x : ℝ × ℝ} (h : o a b c ≠ 0) (hx : x ∈ segment ℝ a b)
    (hy : x ∈ segment ℝ b c) : x = b := by
  have h0 := o_seg hx
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hy
  rw [o_aff a b b c huv] at h0
  have hb : o a b b = 0 := by simp only [o]; ring
  rw [hb, mul_zero, zero_add] at h0
  have hv0 : v = 0 := by
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact h'
    · exact absurd h' h
  subst hv0
  obtain rfl : u = 1 := by linarith
  simp

lemma o_sbtw {a b c : ℝ × ℝ} (hs : Sbtw ℝ a b c) : o a b c = 0 := by
  have h := o_seg (mem_segment_iff_wbtw.2 hs.wbtw)
  have e : o a b c = - o a c b := by simp only [o]; ring
  rw [e, h, neg_zero]

lemma col_cases {a b c : ℝ × ℝ} (hab : a ≠ b) (hbc : b ≠ c) (h0 : o a b c = 0) :
    Sbtw ℝ a b c ∨ c ∈ segment ℝ a b ∨ a ∈ segment ℝ b c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only [o] at h0
  have hN : 0 < (b1 - a1) ^ 2 + (b2 - a2) ^ 2 := by
    by_contra hN
    apply hab
    have h1 : b1 - a1 = 0 := by nlinarith [sq_nonneg (b1 - a1), sq_nonneg (b2 - a2)]
    have h2 : b2 - a2 = 0 := by nlinarith [sq_nonneg (b1 - a1), sq_nonneg (b2 - a2)]
    ext <;> simp <;> linarith
  obtain ⟨l, e1, e2⟩ : ∃ l : ℝ, c1 - b1 = l * (b1 - a1) ∧ c2 - b2 = l * (b2 - a2) := by
    refine ⟨((b1 - a1) * (c1 - b1) + (b2 - a2) * (c2 - b2)) / ((b1 - a1) ^ 2 + (b2 - a2) ^ 2),
      ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hN.ne']
      linear_combination (-(b2 - a2)) * h0
    · rw [div_mul_eq_mul_div, eq_div_iff hN.ne']
      linear_combination (b1 - a1) * h0
  have hl0 : l ≠ 0 := by
    rintro rfl
    apply hbc
    simp only [zero_mul] at e1 e2
    ext <;> simp <;> linarith
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · rcases le_or_gt (-1) l with h1 | h1
    · right; left
      refine ⟨-l, 1 + l, by linarith, by linarith, by ring, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (-1 : ℝ) * e1
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-1 : ℝ) * e2
    · right; right
      have hl' : l ≠ 0 := hl0
      have hl1 : -1 < 1 / l := by rw [lt_div_iff_of_neg hneg]; linarith
      refine ⟨1 + 1 / l, -1 / l, by linarith, by apply div_nonneg_of_nonpos <;> linarith,
        by ring, ?_⟩
      have ec1 : c1 = b1 + l * (b1 - a1) := by linarith
      have ec2 : c2 = b2 + l * (b2 - a2) := by linarith
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [ec1]; field_simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [ec2]; field_simp; ring
  · left
    have hne : (1 + l) ≠ 0 := by linarith
    refine ⟨mem_segment_iff_wbtw.1 ⟨l / (1 + l), 1 / (1 + l), by positivity, by positivity,
      by field_simp; ring, ?_⟩, ?_, ?_⟩
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
        linear_combination e1
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
        linear_combination e2
    · exact fun h => hab h.symm
    · exact hbc

lemma ne1 : ∀ i : Fin 6, i ≠ i + 1 := by decide

lemma ne2 : ∀ i : Fin 6, i ≠ i + 1 + 1 := by decide

lemma cr_ne {p : Fin 6 → ℝ × ℝ} (hp : IsLinkage p) (i : Fin 6) : cr p i ≠ 0 := by
  obtain ⟨h4, h2, h3⟩ := hp
  intro h0
  have hj : ∀ x ∈ segment ℝ (p i) (p (i + 1)) ∩ segment ℝ (p (i + 1)) (p (i + 2)),
      x = p (i + 1) := by
    intro x hx
    rw [two_eq] at hx
    obtain ⟨k, hk, hk1, hk2⟩ := h3 i (i + 1) (ne1 i) x hx
    have : k = i + 1 := by
      rcases hk1 with h | h
      · rcases hk2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') (ne2 i)
      · exact h
    rw [hk, this]
  have hbc : p (i + 1) ≠ p (i + 2) := by rw [two_eq]; exact h4 (i + 1)
  rcases col_cases (h4 i) hbc h0 with hs | hc | ha
  · exact h2 i hs
  · exact hbc (hj _ ⟨hc, right_mem_segment ℝ _ _⟩).symm
  · exact h4 i (hj _ ⟨left_mem_segment ℝ _ _, ha⟩)

lemma sg_path {g : ℝ → Fin 6 → ℝ × ℝ} (hg : Continuous g)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinkage (g t)) (i : Fin 6) :
    (0 < cr (g 0) i ↔ 0 < cr (g 1) i) := by
  have hf : Continuous fun t => cr (g t) i := by
    unfold cr o
    fun_prop
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, cr (g t) i ≠ 0 := fun t ht => cr_ne (hv t ht) i
  have h0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hne 1 ⟨zero_le_one, le_rfl⟩
  constructor
  · intro hpos
    by_contra hneg
    have hlt : cr (g 1) i < 0 := lt_of_le_of_ne (not_lt.1 hneg) h1
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (cr (g 1) i) (cr (g 0) i) from ⟨hlt.le, hpos.le⟩)
    exact hne t ht hft
  · intro hpos
    by_contra hneg
    have hlt : cr (g 0) i < 0 := lt_of_le_of_ne (not_lt.1 hneg) h0
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (cr (g 0) i) (cr (g 1) i) from ⟨hlt.le, hpos.le⟩)
    exact hne t ht hft

lemma cr_relabel_f (q : Fin 6 → ℝ × ℝ) (k i : Fin 6) :
    cr (relabel q k false) i = cr q (k + i) := by
  simp only [cr, relabel, Bool.false_eq_true, if_false, add_assoc]

lemma cr_relabel_t (q : Fin 6 → ℝ × ℝ) (k i : Fin 6) :
    cr (relabel q k true) i = - cr q (k - i - 2) := by
  have e1 : k - i - 2 + 1 = k - (i + 1) := by revert k i; decide
  have e2 : k - i - 2 + 2 = k - i := by revert k i; decide
  have e3 : k - (i + 2) = k - i - 2 := by revert k i; decide
  simp only [cr, relabel, if_true, e1, e2, e3, o]
  ring

/-- The sign pattern of the turns. -/
noncomputable def sg (p : Fin 6 → ℝ × ℝ) : Fin 6 → Bool := fun i => decide (0 < cr p i)

/-- The effect of a renumbering on a sign pattern. -/
def act (k : Fin 6) (r : Bool) (v : Fin 6 → Bool) : Fin 6 → Bool :=
  fun i => if r then !(v (k - i - 2)) else v (k + i)

lemma sg_equiv {p q : Fin 6 → ℝ × ℝ} (hq : IsLinkage q) (h : LinkEquiv p q) :
    ∃ k r, sg p = act k r (sg q) := by
  obtain ⟨k, r, g, hg, hv, h0, h1⟩ := h
  refine ⟨k, r, ?_⟩
  funext i
  have key := sg_path hg hv i
  rw [h0, h1] at key
  cases r
  · rw [cr_relabel_f] at key
    simp only [sg, act, Bool.false_eq_true, if_false]
    exact decide_eq_decide.2 key
  · rw [cr_relabel_t] at key
    have hne := cr_ne hq (k - i - 2)
    simp only [sg, act, if_true]
    by_cases hc : 0 < cr q (k - i - 2)
    · have hn : ¬ 0 < cr p i := fun h => by linarith [key.1 h]
      simp [hc, hn]
    · have hlt : cr q (k - i - 2) < 0 := lt_of_le_of_ne (not_lt.1 hc) hne
      have hp : 0 < cr p i := key.2 (by linarith)
      simp [hc, hp]

lemma act_inv (k : Fin 6) (r : Bool) (v : Fin 6 → Bool) :
    ∃ k' r', act k' r' (act k r v) = v := by
  cases r
  · refine ⟨-k, false, ?_⟩
    funext i
    simp only [act, Bool.false_eq_true, if_false]
    congr 1
    exact add_neg_cancel_left k i
  · refine ⟨k, true, ?_⟩
    funext i
    simp only [act, if_true, Bool.not_not]
    congr 1
    have e : ∀ a b : Fin 6, a - (a - b - 2) - 2 = b := by decide
    exact e k i

lemma act_comp (k : Fin 6) (r : Bool) (k' : Fin 6) (r' : Bool) (v : Fin 6 → Bool) :
    ∃ k'' r'', act k r (act k' r' v) = act k'' r'' v := by
  cases r <;> cases r'
  · refine ⟨k' + k, false, ?_⟩
    funext i
    simp only [act, Bool.false_eq_true, if_false]
    congr 1
    exact (add_assoc k' k i).symm
  · refine ⟨k' - k, true, ?_⟩
    funext i
    simp only [act, Bool.false_eq_true, if_false, if_true]
    congr 2
    have e : ∀ a b c : Fin 6, a - (b + c) - 2 = a - b - c - 2 := by decide
    exact e k' k i
  · refine ⟨k' + k, true, ?_⟩
    funext i
    simp only [act, Bool.false_eq_true, if_false, if_true]
    congr 2
    have e : ∀ a b c : Fin 6, a + (b - c - 2) = a + b - c - 2 := by decide
    exact e k' k i
  · refine ⟨k' - k, false, ?_⟩
    funext i
    simp only [act, Bool.false_eq_true, if_false, if_true, Bool.not_not]
    congr 1
    have e : ∀ a b c : Fin 6, a - (b - c - 2) - 2 = a - b + c := by decide
    exact e k' k i

lemma valid_of {p : Fin 6 → ℝ × ℝ} (h1 : ∀ i, cr p i ≠ 0)
    (h2 : ∀ i j : Fin 6, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      Sep (p i) (p (i + 1)) (p j) (p (j + 1))) : IsLinkage p := by
  refine ⟨fun i he => h1 i ?_, fun i hs => h1 i (o_sbtw hs), ?_⟩
  · simp only [cr, o, he, sub_self, zero_mul]
  · intro i j hij x ⟨hx1, hx2⟩
    have h1' : ∀ i, o (p i) (p (i + 1)) (p (i + 1 + 1)) ≠ 0 := fun i => by
      rw [← two_eq]; exact h1 i
    by_cases hj : j = i + 1
    · subst hj
      exact ⟨i + 1, adj (h1' i) hx1 hx2, Or.inr rfl, Or.inl rfl⟩
    · by_cases hi : i = j + 1
      · subst hi
        exact ⟨j + 1, adj (h1' j) hx2 hx1, Or.inl rfl, Or.inr rfl⟩
      · exact (sep (h2 i j (Ne.symm hij) hj hi) hx1 hx2).elim

/-- Convex hexagon. -/
def w0 : Fin 6 → ℝ × ℝ := ![(1, 2), (0, 2), (0, 1), (1, 0), (2, 0), (2, 1)]
/-- One reflex joint. -/
def w1 : Fin 6 → ℝ × ℝ := ![(1, 0), (1, 1), (2, 0), (2, 1), (1, 2), (0, 2)]
/-- Two adjacent reflex joints. -/
def w2 : Fin 6 → ℝ × ℝ := ![(2, 2), (3, 1), (3, 2), (0, 3), (1, 1), (1, 2)]
/-- Two reflex joints at distance two. -/
def w3 : Fin 6 → ℝ × ℝ := ![(1, 0), (2, 1), (3, 1), (1, 3), (0, 0), (1, 2)]
/-- Two opposite reflex joints. -/
def w4 : Fin 6 → ℝ × ℝ := ![(1, 1), (3, 0), (3, 3), (1, 2), (0, 2), (0, 1)]
/-- Three consecutive reflex joints. -/
def w5 : Fin 6 → ℝ × ℝ := ![(0, 0), (9, 0), (0, 8), (2, 6), (3, 4), (3, 2)]
/-- Three reflex joints, one of a mirror pair. -/
def w6 : Fin 6 → ℝ × ℝ := ![(4, 1), (4, 2), (5, 5), (0, 2), (3, 1), (5, 0)]
/-- Three reflex joints, the other one of the mirror pair. -/
def w7 : Fin 6 → ℝ × ℝ := ![(1, 2), (2, 3), (4, 4), (3, 4), (1, 5), (0, 0)]
/-- Three alternating reflex joints (a three pointed star). -/
def w8 : Fin 6 → ℝ × ℝ := ![(0, 0), (2, 1), (4, 0), (3, 1), (2, 4), (2, 3)]

/-- The nine witnesses. -/
def W : Fin 9 → Fin 6 → ℝ × ℝ := ![w0, w1, w2, w3, w4, w5, w6, w7, w8]

/-- Their turn sign patterns. -/
def pat : Fin 9 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true], ![false, true, true, true, true, true],
    ![true, true, true, true, false, false], ![false, true, true, true, false, true],
    ![true, true, false, true, true, false], ![true, true, false, false, false, true],
    ![false, true, true, false, true, false], ![false, true, false, true, true, false],
    ![false, true, false, true, false, true]]

lemma v0 : IsLinkage w0 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w0, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w0] <;> norm_num)

lemma v1 : IsLinkage w1 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w1, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w1] <;> norm_num)

lemma v2 : IsLinkage w2 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w2, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w2] <;> norm_num)

lemma v3 : IsLinkage w3 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w3, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w3] <;> norm_num)

lemma v4 : IsLinkage w4 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w4, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w4] <;> norm_num)

lemma v5 : IsLinkage w5 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w5, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w5] <;> norm_num)

lemma v6 : IsLinkage w6 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w6, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w6] <;> norm_num)

lemma v7 : IsLinkage w7 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w7, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w7] <;> norm_num)

lemma v8 : IsLinkage w8 := by
  apply valid_of
  · intro i; fin_cases i <;> simp [w8, cr, o] <;> norm_num
  · intro i k h1 h2 h3
    fin_cases i <;> fin_cases k <;>
      first | (exfalso; revert h1 h2 h3; decide) | (simp [Sep, o, w8] <;> norm_num)

lemma W_valid : ∀ j, IsLinkage (W j) := by
  intro j
  fin_cases j
  exacts [v0, v1, v2, v3, v4, v5, v6, v7, v8]

lemma sg_W : ∀ j, sg (W j) = pat j := by
  intro j
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [sg, cr, o, W, w0, w1, w2, w3, w4, w5, w6, w7, w8, pat] <;> norm_num

lemma pats : ∀ j j' : Fin 9, j ≠ j' → ∀ k r, pat j' ≠ act k r (pat j) := by
  decide

theorem solution : ¬ (∃ L : Fin 8 → Fin 6 → ℝ × ℝ, (∀ i, IsLinkage (L i)) ∧
    (∀ q : Fin 6 → ℝ × ℝ, IsLinkage q → ∃ i, LinkEquiv q (L i)) ∧
    (∀ i j, LinkEquiv (L i) (L j) → i = j)) := by
  rintro ⟨L, hL, hcov, -⟩
  choose f hf using fun j : Fin 9 => hcov (W j) (W_valid j)
  obtain ⟨j, j', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨k, r, h1⟩ := sg_equiv (hL (f j)) (hf j)
  obtain ⟨k', r', h2⟩ := sg_equiv (hL (f j')) (hf j')
  rw [heq] at h1
  rw [sg_W] at h1 h2
  obtain ⟨ki, ri, hi⟩ := act_inv k r (sg (L (f j')))
  obtain ⟨k2, r2, h3⟩ := act_comp k' r' ki ri (pat j)
  apply pats j j' hne k2 r2
  rw [← h3, h1, hi, h2]

end OMA.P_mo_365035

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365035.main) := OMA.P_mo_365035.solution
