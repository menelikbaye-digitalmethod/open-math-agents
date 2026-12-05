import OMAStatements.S_oeis_a003157
import Mathlib

/-!
Proof of Kimberling's sentence on A003157. Hub: E n = n-th positive integer of even 2-adic
valuation (A003159). Part one shows that the mex table gives row a(n) = 2E(n) - n, so
A003157(n) = 2E(n) + n. Part two shows that the {011->0}-transform of the Thue-Morse word deletes
exactly the pairs 11, and its letters 1 sit at the positions 2E(n) + n. Part three counts the even
valuation numbers (F(x) + F(x/2) = x) to get the limit 4, and assembles the three claims.
-/

namespace OMA.P_oeis_a003157

open OMA.S_oeis_a003157

/-- Positive integers with even 2-adic valuation (A003159). -/
def ev (x : ℕ) : Prop := 0 < x ∧ Even (padicValNat 2 x)

instance : DecidablePred ev := fun x => by unfold ev; infer_instance

/-- E n = the n-th (counting from 1) positive integer with even 2-adic valuation, A003159(n). -/
noncomputable def E (n : ℕ) : ℕ := Nat.nth ev (n - 1)


theorem w1_odd_ev (x : ℕ) (h : x % 2 = 1) : ev x := by
  unfold ev
  refine ⟨by omega, ?_⟩
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  exact ⟨0, rfl⟩

theorem w1_inf : (Set.ofPred ev).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  exact ⟨2 * a + 1, w1_odd_ev _ (by omega), by omega⟩

theorem w1_ev_two_mul (y : ℕ) (hy : 0 < y) : ev (2 * y) ↔ ¬ ev y := by
  have h : padicValNat 2 (2 * y) = padicValNat 2 y + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self, add_comm]
  unfold ev
  rw [h, Nat.even_add_one]
  constructor
  · rintro ⟨_, h2⟩ ⟨_, h3⟩
    exact h2 h3
  · intro h2
    exact ⟨by omega, fun h3 => h2 ⟨hy, h3⟩⟩

theorem w1_not_ev_even (x : ℕ) (_hx : 0 < x) (h : ¬ ev x) : x % 2 = 0 := by
  by_contra hc
  exact h (w1_odd_ev x (by omega))

theorem w1_count_double (y : ℕ) (hy : 1 ≤ y) :
    Nat.count ev (2 * y) + Nat.count ev y + 1 = 2 * y := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy'
    · have h0 : ¬ ev 0 := fun h => absurd h.1 (lt_irrefl 0)
      have h1 : ev 1 := w1_odd_ev 1 rfl
      simp only [Nat.count_succ, Nat.count_zero, if_neg h0, if_pos h1]
    · have h2 : 2 * (y + 1) = 2 * y + 1 + 1 := by ring
      have hodd : ev (2 * y + 1) := w1_odd_ev _ (by omega)
      have hx := w1_ev_two_mul y hy'
      have := ih hy'
      rw [h2, Nat.count_succ, Nat.count_succ, Nat.count_succ, if_pos hodd]
      by_cases hy2 : ev y
      · rw [if_pos hy2, if_neg (fun h => hx.mp h hy2)]
        omega
      · rw [if_neg hy2, if_pos (hx.mpr hy2)]
        omega

theorem w1_count_nth (t : ℕ) : Nat.count ev (Nat.nth ev t) = t :=
  Nat.count_nth_of_infinite w1_inf t

theorem w1_nth_count {x : ℕ} (h : ev x) : Nat.nth ev (Nat.count ev x) = x := Nat.nth_count h

theorem w1_mem (t : ℕ) : ev (Nat.nth ev t) := Nat.nth_mem_of_infinite w1_inf t

theorem w1_smono : StrictMono (Nat.nth ev) := Nat.nth_strictMono w1_inf

theorem w1_nth_zero : Nat.nth ev 0 = 1 := by
  have h0 : ¬ ev 0 := fun h => absurd h.1 (lt_irrefl 0)
  have h : Nat.count ev 1 = 0 := by
    simp only [Nat.count_succ, Nat.count_zero, if_neg h0]
  have := w1_nth_count (x := 1) (w1_odd_ev 1 rfl)
  rwa [h] at this

theorem w1_ge (t : ℕ) : t + 1 ≤ Nat.nth ev t := by
  induction t with
  | zero => rw [w1_nth_zero]
  | succ t ih =>
    have := w1_smono (show t < t + 1 by omega)
    omega

theorem w1_succ_of_ev (t : ℕ) (h : ev (Nat.nth ev t + 1)) :
    Nat.nth ev (t + 1) = Nat.nth ev t + 1 := by
  have hc : Nat.count ev (Nat.nth ev t + 1) = t + 1 := by
    rw [Nat.count_succ, w1_count_nth, if_pos (w1_mem t)]
  rw [← hc, w1_nth_count h]

theorem w1_succ_of_not_ev (t : ℕ) (h : ¬ ev (Nat.nth ev t + 1)) :
    Nat.nth ev (t + 1) = Nat.nth ev t + 2 := by
  have he := w1_not_ev_even _ (by omega) h
  have h2 : ev (Nat.nth ev t + 2) := w1_odd_ev _ (by omega)
  have hc : Nat.count ev (Nat.nth ev t + 1 + 1) = t + 1 := by
    rw [Nat.count_succ, Nat.count_succ, w1_count_nth, if_pos (w1_mem t), if_neg h]
  rw [← hc, w1_nth_count h2]

theorem w1_e_odd (t : ℕ) :
    Nat.nth ev (2 * Nat.nth ev t - t - 2) = 2 * Nat.nth ev t - 1 := by
  have hy1 := w1_ge t
  have hx : ev (2 * Nat.nth ev t - 1) := w1_odd_ev _ (by omega)
  have hd := w1_count_double (Nat.nth ev t) (by omega)
  have hc := Nat.count_succ ev (2 * Nat.nth ev t - 1)
  rw [if_pos hx, show 2 * Nat.nth ev t - 1 + 1 = 2 * Nat.nth ev t by omega] at hc
  rw [w1_count_nth] at hd
  rw [show 2 * Nat.nth ev t - t - 2 = Nat.count ev (2 * Nat.nth ev t - 1) by omega,
    w1_nth_count hx]

theorem w1_gap (s : ℕ) (h : ¬ ev (Nat.nth ev s + 1)) :
    ∃ t ≤ s, 2 * Nat.nth ev t = Nat.nth ev s + 1 := by
  have he := w1_not_ev_even _ (by omega) h
  obtain ⟨y, hy⟩ : ∃ y, Nat.nth ev s + 1 = 2 * y := ⟨(Nat.nth ev s + 1) / 2, by omega⟩
  have hy0 : 0 < y := by omega
  have hyev : ev y := by
    rw [hy, w1_ev_two_mul y hy0] at h
    exact not_not.mp h
  refine ⟨Nat.count ev y, ?_, by rw [w1_nth_count hyev]; omega⟩
  have : Nat.count ev y ≤ Nat.count ev (Nat.nth ev s) := Nat.count_monotone ev (by omega)
  rwa [w1_count_nth] at this

theorem w1_A_lt {s u : ℕ} (h : s < u) :
    2 * Nat.nth ev s - s - 1 < 2 * Nat.nth ev u - u - 1 := by
  induction u with
  | zero => omega
  | succ u ih =>
    have h1 := w1_smono (show u < u + 1 by omega)
    have h2 := w1_ge u
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := ih h
      omega
    · omega

theorem w1_A_le {s u : ℕ} (h : s ≤ u) :
    2 * Nat.nth ev s - s - 1 ≤ 2 * Nat.nth ev u - u - 1 := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact (w1_A_lt h).le
  · exact le_rfl

theorem w1_notA (t u : ℕ) :
    2 * Nat.nth ev t + t + 1 ≠ 2 * Nat.nth ev u - u - 1 ∧
    2 * Nat.nth ev t + t ≠ 2 * Nat.nth ev u - u - 1 := by
  have h1 := w1_e_odd t
  have hge := w1_ge t
  have h2 : ¬ ev (Nat.nth ev (2 * Nat.nth ev t - t - 2) + 1) := by
    rw [h1, show 2 * Nat.nth ev t - 1 + 1 = 2 * Nat.nth ev t by omega,
      w1_ev_two_mul _ (by omega)]
    exact not_not.mpr (w1_mem t)
  have h3 := w1_succ_of_not_ev _ h2
  rw [h1] at h3
  have hu := w1_ge u
  rcases lt_or_ge u (2 * Nat.nth ev t - t - 2 + 1) with hu' | hu'
  · have := w1_A_le (Nat.lt_succ_iff.mp hu')
    rw [h1] at this
    omega
  · have := w1_A_le hu'
    rw [h3] at this
    omega

theorem w1_cover (n m : ℕ) (hm : 0 < m) (h : m < 2 * Nat.nth ev n - n - 1) :
    ∃ t < n, m = 2 * Nat.nth ev t - t - 1 ∨ m = 2 * Nat.nth ev t + t + 1 ∨
      m = 2 * Nat.nth ev t + t := by
  induction n with
  | zero => rw [w1_nth_zero] at h; omega
  | succ n ih =>
    have hg := w1_ge n
    rcases lt_trichotomy m (2 * Nat.nth ev n - n - 1) with h1 | h1 | h1
    · obtain ⟨t, ht, h⟩ := ih h1
      exact ⟨t, by omega, h⟩
    · exact ⟨n, by omega, Or.inl h1⟩
    · by_cases hev : ev (Nat.nth ev n + 1)
      · rw [w1_succ_of_ev n hev] at h
        omega
      · rw [w1_succ_of_not_ev n hev] at h
        obtain ⟨t, ht, h2⟩ := w1_gap n hev
        have hgt := w1_ge t
        have h3 : Nat.nth ev (2 * Nat.nth ev t - t - 2) = Nat.nth ev n := by
          rw [w1_e_odd t]; omega
        have h4 := w1_smono.injective h3
        refine ⟨t, by omega, ?_⟩
        omega

theorem w1_mex_eq (l : List ℕ) (v : ℕ) (hv : 0 < v) (hn : v ∉ l)
    (hc : ∀ m, 0 < m → m < v → m ∈ l) : mex l = v := by
  unfold mex
  rw [Nat.find_eq_iff]
  exact ⟨⟨hv, hn⟩, fun m hm h => h.2 (hc m h.1 hm)⟩

theorem w1_mex_tri (n : ℕ) (ih : ∀ m, m ∈ tri n ↔ ∃ t < n, m = 2 * Nat.nth ev t - t - 1 ∨
      m = 2 * Nat.nth ev t + t + 1 ∨ m = 2 * Nat.nth ev t + t) :
    mex (tri n) = 2 * Nat.nth ev n - n - 1 := by
  have hg := w1_ge n
  apply w1_mex_eq
  · omega
  · rw [ih]
    rintro ⟨t, ht, h | h | h⟩
    · have := w1_A_lt ht
      omega
    · exact (w1_notA t n).1 h.symm
    · exact (w1_notA t n).2 h.symm
  · intro m h0 hm
    exact (ih m).2 (w1_cover n m h0 hm)

theorem w1_tri (n : ℕ) : ∀ m, m ∈ tri n ↔ ∃ t < n, m = 2 * Nat.nth ev t - t - 1 ∨
      m = 2 * Nat.nth ev t + t + 1 ∨ m = 2 * Nat.nth ev t + t := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    have hmex := w1_mex_tri n ih
    have hg := w1_ge n
    intro m
    simp only [tri, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hmex, ih]
    constructor
    · rintro (⟨t, ht, h⟩ | h | h | h)
      · exact ⟨t, by omega, h⟩
      · exact ⟨n, by omega, Or.inl h⟩
      · exact ⟨n, by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨n, by omega, Or.inr (Or.inr (by omega))⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inl ⟨t, ht, h⟩
      · right
        omega

/-! Interface lemmas (each proved by one part). -/

/-- Part W1: row a of the mex table, A003156(n) = 2 A003159(n) - n. -/
theorem ra_eq (n : ℕ) (hn : 1 ≤ n) : ra n + n = 2 * E n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have h := w1_mex_tri t (w1_tri t)
  have hg := w1_ge t
  unfold ra E
  simp only [Nat.add_sub_cancel, h]
  omega

/-- Part W3: A286044 is a 0/1 word. -/


theorem w3_tm_le (k : ℕ) : tm k ≤ 1 := by
  unfold tm
  have := Nat.mod_lt (Nat.digits 2 k).sum (show 2 > 0 by norm_num)
  omega

theorem w3_tm_even (k : ℕ) : tm (2 * k) = tm k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · unfold tm
    rw [show 2 * k = 0 + 2 * k by ring,
      Nat.digits_add 2 (by norm_num) 0 k (by norm_num) (Or.inr hk.ne')]
    simp

theorem w3_tm_odd (k : ℕ) : tm (2 * k + 1) = 1 - tm k := by
  unfold tm
  rw [show 2 * k + 1 = 1 + 2 * k by ring,
    Nat.digits_add 2 (by norm_num) 1 k (by norm_num) (Or.inl one_ne_zero)]
  simp only [List.sum_cons]
  omega

theorem w3_rep_cons (c : ℕ) (l : List ℕ) :
    rep011 (c :: l) = if c = 0 ∧ l.take 2 = [1, 1] then 0 :: rep011 (l.drop 2)
      else c :: rep011 l := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [rep011]
  · simp [rep011]
  · rcases c with _ | _ | c <;> rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      simp [rep011]

theorem w3_rep_mem (n : ℕ) : ∀ l : List ℕ, l.length ≤ n → ∀ x ∈ rep011 l, x ∈ l := by
  induction n with
  | zero => intro l hl x hx; simp_all [List.length_eq_zero_iff, rep011]
  | succ n ih =>
    intro l hl x hx
    rcases l with _ | ⟨c, l⟩
    · simp [rep011] at hx
    · rw [w3_rep_cons] at hx
      split_ifs at hx with h
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp [h.1]
        · have := ih _ (by simp at hl ⊢; omega) x hx
          exact List.mem_cons_of_mem _ (List.mem_of_mem_drop this)
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (ih _ (by simp at hl ⊢; omega) x hx)

theorem w3_rep_tok (l : List ℕ) : rep011 (0 :: 1 :: 1 :: l) = 0 :: rep011 l := by
  rw [w3_rep_cons]; simp

theorem w3_rep_ne (c a : ℕ) (l : List ℕ) (h : ¬(c = 0 ∧ a = 1 ∧ l.head? = some 1)) :
    rep011 (c :: a :: l) = c :: rep011 (a :: l) := by
  rw [w3_rep_cons c (a :: l), if_neg]
  rintro ⟨h1, h2⟩
  apply h
  rcases l with _ | ⟨b, l⟩ <;> simp_all

def w3_T (p n : ℕ) : List ℕ := (List.range' p n).map tm

theorem w3_T_succ (p n : ℕ) : w3_T p (n + 1) = tm p :: w3_T (p + 1) n := by
  simp [w3_T, List.range'_succ]

theorem w3_T_zero (p : ℕ) : w3_T p 0 = [] := rfl

theorem w3_T_len (p n : ℕ) : (w3_T p n).length = n := by simp [w3_T]

theorem w3_T_head (p n x : ℕ) (h : (w3_T p n).head? = some x) : x = tm p := by
  cases n with
  | zero => simp [w3_T] at h
  | succ n => rw [w3_T_succ] at h; simp at h; exact h.symm

theorem w3_rep_short (e : ℕ) (he : e ≤ 1) (p : ℕ) : rep011 (w3_T p e) = w3_T p e := by
  interval_cases e
  · simp [w3_T, rep011]
  · rw [w3_T_succ, w3_T_zero, w3_rep_cons]; simp [rep011]

theorem w3_w01 (m : ℕ) : w m = 0 ∨ w m = 1 := by
  have h : w m ≤ 1 := by
    unfold w
    rw [List.getD_eq_getElem?_getD]
    cases hx : (rep011 (tmWord (3 * m + 3)))[m - 1]? with
    | none => simp
    | some x =>
      have := w3_rep_mem _ _ le_rfl x (List.mem_of_getElem? hx)
      simp [tmWord] at this
      obtain ⟨a, _, rfl⟩ := this
      simpa using w3_tm_le a
  omega

def w3_g (k : ℕ) : List ℕ :=
  if tm k = 0 ∧ tm (k + 1) = 1 then [] else [1 - tm k, tm (k + 1)]

theorem w3_struct (j : ℕ) : ∀ k e, e ≤ 1 →
    rep011 (w3_T (2 * k) (2 * j + 1 + e)) =
      tm (2 * k) :: ((List.range' k j).flatMap w3_g ++ w3_T (2 * (k + j) + 1) e) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro k e he
  have t0 := w3_tm_even k
  have t1 := w3_tm_odd k
  have t2 : tm (2 * k + 1 + 1) = tm (k + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]; exact w3_tm_even _
  have t3 : tm (2 * k + 1 + 1 + 1) = 1 - tm (k + 1) := by
    rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by ring]; exact w3_tm_odd _
  have t4 : tm (2 * k + 1 + 1 + 1 + 1) = tm (k + 2) := by
    rw [show 2 * k + 1 + 1 + 1 + 1 = 2 * (k + 2) by ring]; exact w3_tm_even _
  have t5 : tm (2 * k + 1 + 1 + 1 + 1 + 1) = 1 - tm (k + 2) := by
    rw [show 2 * k + 1 + 1 + 1 + 1 + 1 = 2 * (k + 2) + 1 by ring]; exact w3_tm_odd _
  have b0 := w3_tm_le k
  have b1 := w3_tm_le (k + 1)
  have b2 := w3_tm_le (k + 2)
  rcases j with _ | j
  · rw [show 2 * 0 + 1 + e = e + 1 by ring, w3_T_succ, w3_rep_cons, if_neg, w3_rep_short e he]
    · simp
    · rintro ⟨_, h⟩
      have := congrArg List.length h
      simp [w3_T_len] at this
      omega
  · rw [show 2 * (j + 1) + 1 + e = (2 * j + e) + 1 + 1 + 1 by ring, w3_T_succ, w3_T_succ,
      w3_T_succ, List.range'_succ, List.flatMap_cons]
    by_cases htok : tm k = 0 ∧ tm (k + 1) = 1
    · have gk : w3_g k = [] := by simp [w3_g, htok]
      rw [t0, t1, t2, htok.1, htok.2, w3_rep_tok, gk, List.nil_append]
      rcases j with _ | j
      · rw [show 2 * 0 + e = e by ring, w3_rep_short e he]
        simp only [List.range'_zero, List.flatMap_nil, List.nil_append]
        rw [show 2 * (k + (0 + 1)) + 1 = 2 * k + 1 + 1 + 1 by ring]
      · rw [show 2 * (j + 1) + e = (2 * j + e) + 1 + 1 by ring, w3_T_succ, w3_T_succ, t3,
          htok.2, Nat.sub_self, w3_rep_ne 0 _ _ (by
            rintro ⟨_, h4, h5⟩
            have := w3_T_head _ _ _ h5
            omega), ← w3_T_succ,
          show 2 * k + 1 + 1 + 1 + 1 = 2 * (k + 2) by ring,
          show 2 * j + e + 1 = 2 * j + 1 + e by ring, ih j (by omega) (k + 2) e he,
          List.range'_succ, List.flatMap_cons]
        have gk1 : w3_g (k + 1) = [0, tm (k + 2)] := by
          simp [w3_g, htok.2]
        rw [gk1, w3_tm_even (k + 2), show k + 1 + 1 = k + 2 by ring,
          show k + (j + 1 + 1) = k + 2 + j by ring]
        simp
    · have gk : w3_g k = [1 - tm k, tm (k + 1)] := by simp [w3_g, htok]
      rw [w3_rep_ne _ _ _ (by
            rintro ⟨h4, h5, h6⟩
            simp at h6
            omega),
        w3_rep_ne _ _ _ (by
            rintro ⟨h4, h5, h6⟩
            have := w3_T_head _ _ _ h6
            omega), ← w3_T_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
        show 2 * j + e + 1 = 2 * j + 1 + e by ring, ih j (by omega) (k + 1) e he, gk, t1,
        w3_tm_even (k + 1), show k + (j + 1) = k + 1 + j by ring]
      simp

def w3_pos : ℕ → ℕ
  | 0 => 1
  | k + 1 => w3_pos k + if tm k = 0 ∧ tm (k + 1) = 1 then 0 else 2

def w3_O (K : ℕ) : List ℕ := tm 0 :: (List.range K).flatMap w3_g

theorem w3_O_succ (K : ℕ) : w3_O (K + 1) = w3_O K ++ w3_g K := by
  simp [w3_O, List.range_succ, List.flatMap_append]

theorem w3_O_len (K : ℕ) : (w3_O K).length = w3_pos K := by
  induction K with
  | zero => simp [w3_O, w3_pos]
  | succ K ih =>
    rw [w3_O_succ, List.length_append, ih, w3_pos]
    unfold w3_g
    split_ifs <;> simp

theorem w3_pos_mono : Monotone w3_pos :=
  monotone_nat_of_le_succ (fun K => by simp [w3_pos])

theorem w3_pos_lt (k K : ℕ) (hk : k < K) (h : tm k = tm (k + 1)) :
    w3_pos k + tm k < w3_pos K := by
  have h1 : w3_pos (k + 1) = w3_pos k + 2 := by
    simp only [w3_pos]
    rw [if_neg (by omega)]
  have h2 := w3_pos_mono (show k + 1 ≤ K by omega)
  have := w3_tm_le k
  omega

theorem w3_tm_zero : tm 0 = 0 := by simp [tm]

theorem w3_get (K : ℕ) : ∀ idx < w3_pos K,
    ((w3_O K).getD idx 0 = 1 ↔ ∃ k < K, tm k = tm (k + 1) ∧ idx = w3_pos k + tm k) := by
  induction K with
  | zero =>
    intro idx hidx
    simp only [w3_pos] at hidx
    have : idx = 0 := by omega
    subst this
    simp [w3_O, w3_tm_zero]
  | succ K ih =>
    intro idx hidx
    rw [w3_O_succ]
    by_cases h : idx < w3_pos K
    · rw [List.getD_append _ _ _ _ (by rw [w3_O_len]; exact h), ih idx h]
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        exact ⟨k, by omega, h1, h2⟩
      · rintro ⟨k, hk, h1, h2⟩
        refine ⟨k, ?_, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact hk
        · omega
    · rw [List.getD_append_right _ _ _ _ (by rw [w3_O_len]; omega), w3_O_len]
      have b0 := w3_tm_le K
      have b1 := w3_tm_le (K + 1)
      by_cases htok : tm K = 0 ∧ tm (K + 1) = 1
      · simp only [w3_pos] at hidx
        rw [if_pos htok] at hidx
        omega
      · simp only [w3_pos] at hidx
        rw [if_neg htok] at hidx
        have gK : w3_g K = [1 - tm K, tm (K + 1)] := by simp [w3_g, htok]
        have key : (∃ k < K + 1, tm k = tm (k + 1) ∧ idx = w3_pos k + tm k) ↔
            (tm K = tm (K + 1) ∧ idx = w3_pos K + tm K) := by
          constructor
          · rintro ⟨k, hk, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
            · have := w3_pos_lt k K hk h1
              omega
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨K, by omega, h1, h2⟩
        rw [key, gK]
        have hr : idx - w3_pos K = 0 ∨ idx - w3_pos K = 1 := by omega
        rcases hr with hr | hr
        · rw [hr]
          simp only [List.getD_cons_zero]
          constructor
          · intro h3; omega
          · intro h3; omega
        · rw [hr]
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          clear key ih
          constructor
          · intro h3; omega
          · rintro ⟨h3, h4⟩; omega

theorem w3_ev_odd (u : ℕ) : ev (2 * u + 1) :=
  ⟨by omega, by rw [padicValNat.eq_zero_of_not_dvd (by omega)]; exact ⟨0, rfl⟩⟩

theorem w3_ev_double (z : ℕ) (hz : 0 < z) : ev (2 * z) ↔ ¬ ev z := by
  unfold ev
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  simp [Nat.even_add, hz]

theorem w3_tm_ne_iff (k : ℕ) : tm k ≠ tm (k + 1) ↔ ev (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [w3_tm_even, w3_tm_odd]
    have := w3_tm_le u
    simp only [w3_ev_odd, iff_true]
    omega
  · rw [show 2 * u + 1 + 1 = 2 * (u + 1) by ring, w3_ev_double _ (by omega), ← ih u (by omega),
      w3_tm_odd, w3_tm_even]
    have := w3_tm_le u
    have := w3_tm_le (u + 1)
    constructor
    · intro h1 h2; omega
    · intro h1 h2; omega

theorem w3_count_double (z : ℕ) : Nat.count ev (2 * z + 1) + Nat.count ev (z + 1) = 2 * z := by
  induction z with
  | zero => simp [Nat.count_succ, ev]
  | succ z ih =>
    rw [show 2 * (z + 1) + 1 = 2 * z + 1 + 1 + 1 by ring, Nat.count_succ, Nat.count_succ,
      Nat.count_succ ev (z + 1), if_pos (w3_ev_odd z),
      show 2 * z + 1 + 1 = 2 * (z + 1) by ring]
    have := w3_ev_double (z + 1) (by omega)
    by_cases h : ev (z + 1)
    · rw [if_pos h, if_neg (by tauto)]; omega
    · rw [if_neg h, if_pos (by tauto)]; omega

theorem w3_count_le (K : ℕ) : Nat.count ev (K + 1) ≤ K := by
  rw [Nat.count_succ']
  have := Nat.count_le (p := fun k => ev (k + 1)) (n := K)
  have h0 : ¬ ev 0 := fun h => by have := h.1; omega
  rw [if_neg h0]
  omega

theorem w3_inv (k : ℕ) : w3_pos k + tm k + Nat.count ev (k + 1) = 2 * k + 1 := by
  induction k with
  | zero => simp [w3_pos, w3_tm_zero, Nat.count_succ, ev]
  | succ k ih =>
    rw [w3_pos, Nat.count_succ ev (k + 1)]
    have := w3_tm_le k
    have := w3_tm_le (k + 1)
    have hne := w3_tm_ne_iff k
    by_cases he : ev (k + 1)
    · have := hne.2 he
      rw [if_pos he]
      split_ifs <;> omega
    · have : tm k = tm (k + 1) := by
        by_contra hc
        exact he (hne.1 hc)
      rw [if_neg he]
      split_ifs <;> omega

theorem w3_ev_inf : (Set.ofPred ev).Infinite :=
  Set.infinite_of_forall_exists_gt (fun a => ⟨2 * a + 1, w3_ev_odd a, by omega⟩)

theorem w3_w_iff (m : ℕ) (hm : 1 ≤ m) :
    w m = 1 ↔ ∃ k, tm k = tm (k + 1) ∧ m - 1 = w3_pos k + tm k := by
  obtain ⟨K, hK⟩ : ∃ K, K = (3 * m + 2) / 2 := ⟨_, rfl⟩
  obtain ⟨e, he'⟩ : ∃ e, e = (3 * m + 2) % 2 := ⟨_, rfl⟩
  have he : e ≤ 1 := by omega
  have hL : 3 * m + 3 = 2 * K + 1 + e := by omega
  have hrep : rep011 (tmWord (3 * m + 3)) = w3_O K ++ w3_T (2 * K + 1) e := by
    rw [hL, show tmWord (2 * K + 1 + e) = w3_T (2 * 0) (2 * K + 1 + e) by
      simp [tmWord, w3_T, List.range_eq_range'], w3_struct K 0 e he]
    simp [w3_O, List.range_eq_range']
  have hposK : m ≤ w3_pos K := by
    have := w3_inv K
    have := w3_count_le K
    have := w3_tm_le K
    omega
  unfold w
  rw [hrep, List.getD_append _ _ _ _ (by rw [w3_O_len]; omega), w3_get K (m - 1) (by omega)]
  constructor
  · rintro ⟨k, _, h1, h2⟩
    exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    refine ⟨k, ?_, h1, h2⟩
    by_contra hk
    have := w3_pos_mono (show K ≤ k by omega)
    omega

theorem w3_count_2y (y : ℕ) (hy : 0 < y) :
    Nat.count ev (2 * y) + Nat.count ev y = 2 * y - 1 := by
  have hd := w3_count_double (y - 1)
  have h2y : Nat.count ev (2 * y) = Nat.count ev (2 * (y - 1) + 1) + 1 := by
    rw [show 2 * y = 2 * (y - 1) + 1 + 1 by omega, Nat.count_succ, if_pos (w3_ev_odd _)]
  rw [show y - 1 + 1 = y by omega] at hd
  omega

/-- Part W3: A286044 is a 0/1 word. -/
theorem w01 (m : ℕ) : w m = 0 ∨ w m = 1 := w3_w01 m

/-- Part W3: the positions of 1 in A286044 are the numbers 2 A003159(n) + n. -/
theorem w_one_iff (m : ℕ) (hm : 1 ≤ m) : w m = 1 ↔ ∃ n, 1 ≤ n ∧ m = 2 * E n + n := by
  rw [w3_w_iff m hm]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hnev : ¬ ev (k + 1) := fun h => (w3_tm_ne_iff k).2 h h1
    obtain ⟨y, hy⟩ : ∃ y, k + 1 = 2 * y := by
      obtain ⟨u, hu | hu⟩ := Nat.even_or_odd' (k + 1)
      · exact ⟨u, hu⟩
      · exact absurd (hu ▸ w3_ev_odd u) hnev
    have hy0 : 0 < y := by omega
    have hevy : ev y := by
      by_contra hc
      exact hnev (hy ▸ (w3_ev_double y hy0).2 hc)
    obtain ⟨n', -, hn'⟩ := Nat.exists_lt_card_nth_eq hevy
    refine ⟨n' + 1, by omega, ?_⟩
    have hE : E (n' + 1) = y := by simp [E, hn']
    rw [hE]
    have hc1 := Nat.count_nth_of_infinite w3_ev_inf n'
    rw [hn'] at hc1
    have hinv := w3_inv k
    rw [hy] at hinv
    have := w3_count_2y y hy0
    omega
  · rintro ⟨n, hn, rfl⟩
    have hevy : ev (E n) := Nat.nth_mem_of_infinite w3_ev_inf (n - 1)
    have hc1 : Nat.count ev (E n) = n - 1 := Nat.count_nth_of_infinite w3_ev_inf (n - 1)
    generalize E n = y at hevy hc1 ⊢
    have hy0 : 0 < y := hevy.1
    refine ⟨2 * y - 1, ?_, ?_⟩
    · by_contra hc
      have := (w3_tm_ne_iff _).1 hc
      rw [show 2 * y - 1 + 1 = 2 * y by omega] at this
      exact (w3_ev_double y hy0).1 this hevy
    · have hinv := w3_inv (2 * y - 1)
      rw [show 2 * y - 1 + 1 = 2 * y by omega] at hinv
      have := w3_count_2y y hy0
      omega


theorem w2_ev_odd (k : ℕ) : ev (2 * k + 1) := by
  refine ⟨by omega, ?_⟩
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  exact ⟨0, rfl⟩

theorem w2_ev_inf : (Set.ofPred ev).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k => 2 * k + 1)
    (fun a b h => by simp only at h; omega) (fun k => w2_ev_odd k)

theorem w2_ev_two_mul (z : ℕ) (hz : 0 < z) : ev (2 * z) ↔ ¬ ev z := by
  unfold ev
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  simp only [hz, true_and, Nat.ofNat_pos, mul_pos_iff_of_pos_left]
  rw [add_comm, Nat.even_add_one]

theorem w2_not_ev_zero : ¬ ev 0 := fun h => (lt_irrefl 0 h.1)

/-- F x + F (x / 2) = x where F x = count ev (x + 1). -/
theorem w2_F_rec : ∀ x : ℕ, Nat.count ev (x + 1) + Nat.count ev (x / 2 + 1) = x
  | 0 => by simp [Nat.count_succ, w2_not_ev_zero]
  | x + 1 => by
    have ih := w2_F_rec x
    rw [Nat.count_succ (p := ev) (n := x + 1)]
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h1 : (k + k + 1) / 2 = (k + k) / 2 := by omega
      have h2 : ev (k + k + 1) := by
        have := w2_ev_odd k
        rwa [two_mul] at this
      rw [h1, if_pos h2]
      omega
    · subst hk
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      rw [h3] at ih
      rw [h1, Nat.count_succ (p := ev) (n := k + 1)]
      have h4 := w2_ev_two_mul (k + 1) (by omega)
      have h5 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [h5] at ih ⊢
      by_cases h : ev (k + 1)
      · rw [if_neg (fun h' => (h4.mp h') h), if_pos h]
        omega
      · rw [if_pos (h4.mpr h), if_neg h]
        omega

theorem w2_F_le (x : ℕ) : Nat.count ev (x + 1) ≤ x := by
  have := w2_F_rec x
  omega

/-- The error term e x = 3 F x - 2 x satisfies |e x| ≤ x and e x ^ 2 ≤ 4 x. -/
theorem w2_e_bound (x : ℕ) :
    |(3 * (Nat.count ev (x + 1) : ℤ) - 2 * x)| ≤ x ∧
      (3 * (Nat.count ev (x + 1) : ℤ) - 2 * x) ^ 2 ≤ 4 * x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      simp [Nat.count_succ, w2_not_ev_zero]
    · have hq : x / 2 < x := Nat.div_lt_self hx (by norm_num)
      obtain ⟨ih1, ih2⟩ := ih (x / 2) hq
      have hrec := w2_F_rec x
      set q := x / 2 with hqdef
      set y := Nat.count ev (q + 1)
      set F := Nat.count ev (x + 1)
      have hF : (F : ℤ) = x - y := by omega
      have hxr : x = 2 * q + x % 2 := by omega
      have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rw [abs_le] at ih1 ⊢
      obtain ⟨ih1a, ih1b⟩ := ih1
      have he : (3 * (F : ℤ) - 2 * x) = (x % 2 : ℕ) - (3 * (y : ℤ) - 2 * q) := by
        rw [hF]
        have : (x : ℤ) = 2 * q + (x % 2 : ℕ) := by exact_mod_cast hxr
        rw [this]
        ring
      rw [he]
      have hxz : (x : ℤ) = 2 * q + (x % 2 : ℕ) := by exact_mod_cast hxr
      rcases hr with hr | hr
      · rw [hr] at hxz ⊢
        push_cast at hxz ⊢
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        nlinarith
      · rw [hr] at hxz ⊢
        push_cast at hxz ⊢
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        nlinarith

theorem w2_count_E (n : ℕ) (hn : 1 ≤ n) : Nat.count ev (E n + 1) = n := by
  unfold E
  rw [Nat.count_succ, Nat.count_nth_of_infinite w2_ev_inf,
    if_pos (Nat.nth_mem_of_infinite w2_ev_inf _)]
  omega

theorem w2_a_eq (n : ℕ) (hn : 1 ≤ n) : a n = 2 * E n + n := by
  have := ra_eq n hn
  unfold a
  omega

/-- The key estimate: (3 n - 2 E n) ^ 2 ≤ 12 n. -/
theorem w2_d_bound (n : ℕ) (hn : 1 ≤ n) : (3 * (n : ℤ) - 2 * (E n : ℤ)) ^ 2 ≤ 12 * n := by
  obtain ⟨h1, h2⟩ := w2_e_bound (E n)
  rw [w2_count_E n hn] at h1 h2
  rw [abs_le] at h1
  nlinarith [h1.1]

open Filter Topology in
theorem w2_limit : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 4) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨⌈12 / ε ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : (12 / ε ^ 2 : ℝ) < n := by
    have := Nat.le_ceil (12 / ε ^ 2)
    have h2 : ((⌈12 / ε ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hN' : (12 : ℝ) < ε ^ 2 * n := by
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have hd := w2_d_bound n hn1
  have hd' : (3 * (n : ℝ) - 2 * (E n : ℝ)) ^ 2 ≤ 12 * n := by exact_mod_cast hd
  rw [Real.dist_eq, w2_a_eq n hn1]
  have heq : ((2 * E n + n : ℕ) : ℝ) / n - 4 = -(3 * (n : ℝ) - 2 * (E n : ℝ)) / n := by
    push_cast
    field_simp
    ring
  rw [heq]
  apply abs_lt_of_sq_lt_sq _ hε.le
  rw [div_pow, div_lt_iff₀ (by positivity), neg_sq]
  nlinarith

theorem w2_part2 (m : ℕ) (hm : 1 ≤ m) : (∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔ ¬ A286045 m := by
  unfold A286045
  rw [not_and, imp_iff_right hm]
  have h01 := w01 m
  have hiff := w_one_iff m hm
  constructor
  · rintro ⟨n, hn, rfl⟩
    have : w (a n) = 1 := hiff.mpr ⟨n, hn, w2_a_eq n hn⟩
    omega
  · intro h
    have h1 : w m = 1 := by omega
    obtain ⟨n, hn, rfl⟩ := hiff.mp h1
    exact ⟨n, hn, w2_a_eq n hn⟩

theorem w2_f_mono : StrictMono (fun k : ℕ => 2 * E (k + 1) + (k + 1)) := by
  intro i j hij
  have := Nat.nth_strictMono w2_ev_inf hij
  simp only [E, Nat.add_sub_cancel]
  omega

theorem w2_nth_eq (k : ℕ) :
    Nat.nth (fun m => 1 ≤ m ∧ w m = 1) k = 2 * E (k + 1) + (k + 1) := by
  have hP : ∀ i, (fun m => 1 ≤ m ∧ w m = 1) (2 * E (i + 1) + (i + 1)) := fun i =>
    ⟨by omega, (w_one_iff _ (by omega)).mpr ⟨i + 1, by omega, rfl⟩⟩
  have hinf : (Set.ofPred (fun m => 1 ≤ m ∧ w m = 1)).Infinite :=
    Set.infinite_of_injective_forall_mem w2_f_mono.injective hP
  have h := Nat.nth_comp_of_strictMono (n := k) w2_f_mono (p := fun m => 1 ≤ m ∧ w m = 1)
    (fun m hm => by
      obtain ⟨n, hn, rfl⟩ := (w_one_iff m hm.1).mp hm.2
      exact ⟨n - 1, by simp only [Nat.sub_add_cancel hn]⟩)
    (fun hfi => absurd hfi hinf)
  rw [← h]
  have : (fun i => 1 ≤ 2 * E (i + 1) + (i + 1) ∧ w (2 * E (i + 1) + (i + 1)) = 1) =
      fun _ => True := funext fun i => eq_true (hP i)
  simp only [this, Nat.nth_true]

theorem w2_part1 (n : ℕ) (hn : 1 ≤ n) : a n = Nat.nth (fun m => 1 ≤ m ∧ w m = 1) (n - 1) := by
  rw [w2_nth_eq, Nat.sub_add_cancel hn, w2_a_eq n hn]

theorem w2_solution : type_of% @OMA.S_oeis_a003157.main :=
  ⟨w2_part1, w2_part2, w2_limit⟩

end OMA.P_oeis_a003157

theorem OMA.solution : type_of% @OMA.S_oeis_a003157.main := OMA.P_oeis_a003157.w2_solution
