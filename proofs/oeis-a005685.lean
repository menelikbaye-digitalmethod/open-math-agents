import OMAStatements.S_oeis_a005685
import Mathlib

namespace OMA.Twopins
open OMA.S_oeis_a005685

/-- Number of Twopins positions with `n` columns (reflections counted separately). -/
def t (n : ℕ) : ℕ := (positions n).card

/-- Number of Twopins positions with `n` columns that equal their own reflection. -/
def p (n : ℕ) : ℕ := ((positions n).filter fun w => w ∘ Fin.rev = w).card

/-! Part A: the count `t`. -/

/-- Extension of a word to a function on `ℕ` (value `false` outside the range). -/
def A_ext {n : ℕ} (w : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then w ⟨i, h⟩ else false

theorem A_ext_of_lt {n : ℕ} (w : Fin n → Bool) {i : ℕ} (h : i < n) : A_ext w i = w ⟨i, h⟩ := by
  simp [A_ext, h]

theorem A_ext_val {n : ℕ} (w : Fin n → Bool) (i : Fin n) : A_ext w i.val = w i := by
  simp [A_ext]

/-- Local validity of the length-`n` prefix of `f`: starts with `true`, and no window
`1 0 1` or `1 0 0 1` inside the prefix. -/
def A_V (n : ℕ) (f : ℕ → Bool) : Prop :=
  0 < n ∧ f 0 = true ∧
    (∀ i, i + 2 < n → f i = true → f (i + 1) = false → f (i + 2) = false) ∧
    (∀ i, i + 3 < n → f i = true → f (i + 1) = false → f (i + 2) = false → f (i + 3) = false)

/-- Local characterisation of positions. -/
theorem A_isPosition_iff {n : ℕ} (w : Fin n → Bool) :
    IsPosition w ↔ A_V n (A_ext w) ∧ A_ext w (n - 1) = true := by
  constructor
  · rintro ⟨hn, hend, hgap⟩
    refine ⟨⟨hn, ?_, ?_, ?_⟩, ?_⟩
    · rw [A_ext_of_lt w hn]; exact hend _ (Or.inl rfl)
    · intro i hi h0 h1
      by_contra h2
      rw [Bool.not_eq_false] at h2
      rw [A_ext_of_lt w (by omega : i < n)] at h0
      rw [A_ext_of_lt w (by omega : i + 1 < n)] at h1
      rw [A_ext_of_lt w (by omega : i + 2 < n)] at h2
      have := hgap ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (by simp [Fin.lt_def]) h0 h2 (by
        intro k hk1 hk2
        have : k = ⟨i + 1, by omega⟩ := by
          simp only [Fin.lt_def] at hk1 hk2
          apply Fin.ext; simp only; omega
        rw [this]; exact h1)
      simp only at this
      omega
    · intro i hi h0 h1 h2
      by_contra h3
      rw [Bool.not_eq_false] at h3
      rw [A_ext_of_lt w (by omega : i < n)] at h0
      rw [A_ext_of_lt w (by omega : i + 1 < n)] at h1
      rw [A_ext_of_lt w (by omega : i + 2 < n)] at h2
      rw [A_ext_of_lt w (by omega : i + 3 < n)] at h3
      have := hgap ⟨i, by omega⟩ ⟨i + 3, by omega⟩ (by simp [Fin.lt_def]) h0 h3 (by
        intro k hk1 hk2
        simp only [Fin.lt_def] at hk1 hk2
        have hk : k = ⟨i + 1, by omega⟩ ∨ k = ⟨i + 2, by omega⟩ := by
          rcases (by omega : k.val = i + 1 ∨ k.val = i + 2) with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        rcases hk with hk | hk <;> rw [hk]
        · exact h1
        · exact h2)
      simp only at this
      omega
    · rw [A_ext_of_lt w (by omega : n - 1 < n)]; exact hend _ (Or.inr rfl)
  · rintro ⟨⟨hn, h0, h101, h1001⟩, hlast⟩
    refine ⟨hn, ?_, ?_⟩
    · rintro i (hi | hi)
      · have h := A_ext_val w i
        rw [hi] at h; rw [← h]; exact h0
      · have h := A_ext_val w i
        rw [hi] at h; rw [← h]; exact hlast
    · intro i j hij hi hj hbetween
      rw [Fin.lt_def] at hij
      by_contra hcon
      rw [← A_ext_val w i] at hi
      rw [← A_ext_val w j] at hj
      have hb : ∀ k : ℕ, i.val < k → k < j.val → A_ext w k = false := by
        intro k hk1 hk2
        rw [A_ext_of_lt w (by omega : k < n)]
        exact hbetween _ (by simp [Fin.lt_def, hk1]) (by simp [Fin.lt_def, hk2])
      rcases (by omega : j.val = i.val + 2 ∨ j.val = i.val + 3) with h | h
      · have := h101 i.val (by omega) hi (hb _ (by omega) (by omega))
        rw [h] at hj; simp [hj] at this
      · have := h1001 i.val (by omega) hi (hb _ (by omega) (by omega)) (hb _ (by omega) (by omega))
        rw [h] at hj; simp [hj] at this

/-- Transition function of the automaton. States: `0` start, `1` last column was `*`,
`2`, `3` one or two zeros since the last `*`, `4` at least three zeros, `5` dead. -/
def A_step (s : Fin 6) (b : Bool) : Fin 6 :=
  if b then (if s = 0 ∨ s = 1 ∨ s = 4 then 1 else 5)
  else (if s = 1 then 2 else if s = 2 then 3 else if s = 3 ∨ s = 4 then 4 else 5)

/-- State of the automaton after reading the first `n` values of `f`. -/
def A_run (f : ℕ → Bool) : ℕ → Fin 6
  | 0 => 0
  | n + 1 => A_step (A_run f n) (f n)

theorem A_run_congr (f g : ℕ → Bool) (n : ℕ) (h : ∀ i, i < n → f i = g i) :
    A_run f n = A_run g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [A_run]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem A_step_eq_0 : ∀ (s : Fin 6) (b : Bool), A_step s b ≠ 0 := by decide
theorem A_step_eq_1 : ∀ (s : Fin 6) (b : Bool),
    A_step s b = 1 ↔ b = true ∧ (s = 0 ∨ s = 1 ∨ s = 4) := by decide
theorem A_step_eq_2 : ∀ (s : Fin 6) (b : Bool), A_step s b = 2 ↔ b = false ∧ s = 1 := by decide
theorem A_step_eq_3 : ∀ (s : Fin 6) (b : Bool), A_step s b = 3 ↔ b = false ∧ s = 2 := by decide
theorem A_step_eq_4 : ∀ (s : Fin 6) (b : Bool),
    A_step s b = 4 ↔ b = false ∧ (s = 3 ∨ s = 4) := by decide

theorem A_V_succ (f : ℕ → Bool) (n : ℕ) (hn : 0 < n) :
    A_V (n + 1) f ↔ A_V n f ∧
      (2 ≤ n → f (n - 2) = true → f (n - 1) = false → f n = false) ∧
      (3 ≤ n → f (n - 3) = true → f (n - 2) = false → f (n - 1) = false → f n = false) := by
  constructor
  · rintro ⟨_, h0, h1, h2⟩
    refine ⟨⟨hn, h0, fun i hi => h1 i (by omega), fun i hi => h2 i (by omega)⟩, ?_, ?_⟩
    · intro h a b
      have := h1 (n - 2) (by omega) a (by rw [show n - 2 + 1 = n - 1 by omega]; exact b)
      rwa [show n - 2 + 2 = n by omega] at this
    · intro h a b c
      have := h2 (n - 3) (by omega) a (by rw [show n - 3 + 1 = n - 2 by omega]; exact b)
        (by rw [show n - 3 + 2 = n - 1 by omega]; exact c)
      rwa [show n - 3 + 3 = n by omega] at this
  · rintro ⟨⟨_, h0, h1, h2⟩, h3, h4⟩
    refine ⟨by omega, h0, ?_, ?_⟩
    · intro i hi a b
      rcases Nat.lt_or_ge (i + 2) n with h | h
      · exact h1 i h a b
      · obtain rfl : n = i + 2 := by omega
        exact h3 (by omega) a b
    · intro i hi a b c
      rcases Nat.lt_or_ge (i + 3) n with h | h
      · exact h2 i h a b c
      · obtain rfl : n = i + 3 := by omega
        exact h4 (by omega) a b c

theorem A_run_spec (f : ℕ → Bool) (n : ℕ) :
    (A_run f n = 0 ↔ n = 0) ∧
    (A_run f n = 1 ↔ A_V n f ∧ f (n - 1) = true) ∧
    (A_run f n = 2 ↔ A_V n f ∧ f (n - 1) = false ∧ f (n - 2) = true) ∧
    (A_run f n = 3 ↔ A_V n f ∧ f (n - 1) = false ∧ f (n - 2) = false ∧ f (n - 3) = true) ∧
    (A_run f n = 4 ↔ A_V n f ∧ f (n - 1) = false ∧ f (n - 2) = false ∧ f (n - 3) = false) := by
  induction n with
  | zero => simp [A_run, A_V]
  | succ n ih =>
    obtain ⟨i0, i1, i2, i3, i4⟩ := ih
    simp only [A_run, A_step_eq_1, A_step_eq_2, A_step_eq_3, A_step_eq_4, i0, i1, i2, i3, i4]
    refine ⟨by simpa using A_step_eq_0 _ _, ?_, ?_, ?_, ?_⟩
    all_goals
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [A_V]
      · rw [A_V_succ f n hn]
        simp only [Nat.add_sub_cancel]
        grind [A_V]

/-- Number of words of length `n` on which the automaton ends in state `s`. -/
def A_c (n : ℕ) (s : Fin 6) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Bool => A_run (A_ext w) n = s).card

theorem A_t_eq (n : ℕ) : t n = A_c n 1 := by
  unfold t positions A_c
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [A_isPosition_iff, (A_run_spec (A_ext w) n).2.1]

theorem A_run_snoc {n : ℕ} (v : Fin n → Bool) (b : Bool) :
    A_run (A_ext (Fin.snoc v b : Fin (n + 1) → Bool)) (n + 1) = A_step (A_run (A_ext v) n) b := by
  have h1 : A_run (A_ext (Fin.snoc v b : Fin (n + 1) → Bool)) n = A_run (A_ext v) n := by
    apply A_run_congr
    intro i hi
    simp [A_ext, Fin.snoc, hi, Nat.lt_succ_of_lt hi]
  have h2 : A_ext (Fin.snoc v b : Fin (n + 1) → Bool) n = b := by
    simp [A_ext, Fin.snoc]
  simp only [A_run, h1, h2]

theorem A_c_succ (n : ℕ) (s : Fin 6) :
    A_c (n + 1) s = ∑ b : Bool, ∑ s' : Fin 6, if A_step s' b = s then A_c n s' else 0 := by
  have hc : ∀ (m : ℕ) (s' : Fin 6),
      A_c m s' = ∑ w : Fin m → Bool, if A_run (A_ext w) m = s' then 1 else 0 := by
    intro m s'
    rw [A_c, Finset.card_filter]
  rw [hc, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, A_run_snoc, hc n]
  have : ∀ (v : Fin n → Bool) (s' : Fin 6),
      (if A_step s' b = s then (if A_run (A_ext v) n = s' then 1 else 0) else 0) =
        if A_run (A_ext v) n = s' then (if A_step (A_run (A_ext v) n) b = s then 1 else 0)
          else 0 := by
    intro v s'
    by_cases h : A_run (A_ext v) n = s'
    · subst h; simp
    · simp [h]
  have h2 : ∀ s' : Fin 6,
      (if A_step s' b = s then ∑ w : Fin n → Bool, (if A_run (A_ext w) n = s' then 1 else 0)
        else 0) =
      ∑ w : Fin n → Bool,
        if A_step s' b = s then (if A_run (A_ext w) n = s' then 1 else 0) else 0 := by
    intro s'
    split_ifs <;> simp
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem A_c_zero (s : Fin 6) : A_c 0 s = if s = 0 then 1 else 0 := by
  by_cases h : s = 0
  · subst h; simp [A_c, A_run]
  · have h' : ¬ (0 = s) := fun e => h e.symm
    simp [A_c, A_run, h, h']

theorem A_c_rec (n : ℕ) :
    A_c (n + 1) 0 = 0 ∧ A_c (n + 1) 1 = A_c n 0 + A_c n 1 + A_c n 4 ∧ A_c (n + 1) 2 = A_c n 1 ∧
      A_c (n + 1) 3 = A_c n 2 ∧ A_c (n + 1) 4 = A_c n 3 + A_c n 4 := by
  simp only [A_c_succ]
  simp [Fin.sum_univ_succ, A_step]
  omega

theorem t_init : t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 1 := by
  simp only [A_t_eq]
  have h0 := A_c_rec 0
  have h1 := A_c_rec 1
  have h2 := A_c_rec 2
  simp only [A_c_zero, Nat.reduceAdd] at h0 h1 h2
  simp at h0
  have hz := A_c_zero 1
  simp at hz
  omega

theorem t_rec (n : ℕ) : t (n + 4) + t (n + 2) = 2 * t (n + 3) + t n := by
  simp only [A_t_eq]
  have h0 := A_c_rec n
  have h1 := A_c_rec (n + 1)
  have h2 := A_c_rec (n + 2)
  have h3 := A_c_rec (n + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3
  omega

/-! ## Part B: palindromic positions -/

/-- Half-word predicate: `f 0` is the centre column, `f m` the last column. -/
def B_Q (m : ℕ) (f : ℕ → Bool) : Prop :=
  f m = true ∧
    (∀ k, k < m → f k = true → f (k + 1) = false → f (k + 2) = false ∧ f (k + 3) = false) ∧
    (f 0 = false → f 1 = false)

def B_cons (b : Bool) (f : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | i + 1 => f i

@[simp] theorem B_cons_zero (b : Bool) (f : ℕ → Bool) : B_cons b f 0 = b := rfl
@[simp] theorem B_cons_succ (b : Bool) (f : ℕ → Bool) (i : ℕ) : B_cons b f (i + 1) = f i := rfl

theorem B_cons_inj {b b' : Bool} {f f' : ℕ → Bool} (h : B_cons b f = B_cons b' f') : f = f' := by
  funext i
  exact congrFun h (i + 1)

theorem B_Q_dup {m : ℕ} {f : ℕ → Bool} (h : B_Q m f) : B_Q (m + 1) (B_cons (f 0) f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro k hk a b
    cases k with
    | zero =>
      have a' : f 0 = true := a
      have b' : f 0 = false := b
      rw [a'] at b'
      exact absurd b' (by decide)
    | succ k => exact h2 k (by omega) a b
  · intro a
    exact a

theorem B_Q_ins {m : ℕ} {f : ℕ → Bool} (h : B_Q m f) :
    B_Q (m + 2) (B_cons (!f 0) (B_cons false f)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro k hk a b
    match k, hk, a, b with
    | 0, _, a, _ =>
      have a' : (!f 0) = true := a
      have a2 : f 0 = false := by simpa using a'
      exact ⟨a2, h3 a2⟩
    | 1, _, a, _ => exact absurd a Bool.false_ne_true
    | k + 2, hk, a, b => exact h2 k (by omega) a b
  · intro _
    rfl

theorem B_Q_split {m : ℕ} {f : ℕ → Bool} (h : B_Q (m + 2) f) :
    (f 1 = f 0 ∧ B_Q (m + 1) (fun i => f (i + 1))) ∨
      (f 1 = false ∧ f 2 = (!f 0) ∧ B_Q m (fun i => f (i + 2))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have sh1 : ∀ k, k < m + 1 → f (k + 1) = true → f (k + 1 + 1) = false →
      f (k + 1 + 2) = false ∧ f (k + 1 + 3) = false := fun k hk => h2 (k + 1) (by omega)
  have sh2 : ∀ k, k < m → f (k + 2) = true → f (k + 2 + 1) = false →
      f (k + 2 + 2) = false ∧ f (k + 2 + 3) = false := fun k hk => h2 (k + 2) (by omega)
  cases h0 : f 0 with
  | true =>
    cases h10 : f 1 with
    | true =>
      left
      refine ⟨rfl, h1, sh1, ?_⟩
      intro a
      have a' : f 1 = false := a
      rw [h10] at a'
      exact absurd a' (by decide)
    | false =>
      right
      obtain ⟨a2, a3⟩ := h2 0 (by omega) h0 h10
      exact ⟨rfl, a2, h1, sh2, fun _ => a3⟩
  | false =>
    have h10 := h3 h0
    cases h20 : f 2 with
    | true =>
      right
      refine ⟨h10, rfl, h1, sh2, ?_⟩
      intro a
      have a' : f 2 = false := a
      rw [h20] at a'
      exact absurd a' (by decide)
    | false =>
      left
      exact ⟨h10, h1, sh1, fun _ => h20⟩

theorem B_disj {m : ℕ} {f f' : ℕ → Bool} (h : B_Q (m + 1) f)
    (e : B_cons (!f' 0) (B_cons false f') = B_cons (f 0) f) : False := by
  have e1 : false = f 0 := congrFun e 1
  have e2 : f' 0 = f 1 := congrFun e 2
  have e0 : (!f' 0) = f 0 := congrFun e 0
  have a := h.2.2 e1.symm
  rw [← e1] at e0
  rw [← e2] at a
  rw [a] at e0
  exact absurd e0 (by decide)

def B_ext {k : ℕ} (g : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then g ⟨i, h⟩ else false

theorem B_ext_zero {k : ℕ} (g : Fin (k + 1) → Bool) : B_ext g 0 = g 0 := by
  simp [B_ext]

theorem B_ext_inj {k : ℕ} {g g' : Fin k → Bool} (h : B_ext g = B_ext g') : g = g' := by
  funext i
  have := congrFun h i.val
  simpa [B_ext] using this

theorem B_ext_cons {k : ℕ} (b : Bool) (g : Fin k → Bool) :
    B_ext (Fin.cons b g : Fin (k + 1) → Bool) = B_cons b (B_ext g) := by
  funext i
  cases i with
  | zero => simp [B_ext]
  | succ i =>
    by_cases h : i < k
    · simp only [B_ext, B_cons_succ, h, Nat.add_lt_add_iff_right, dif_pos]
      rfl
    · simp [B_ext, h]

theorem B_ext_tail {k : ℕ} (g : Fin (k + 1) → Bool) :
    B_ext (Fin.tail g) = fun i => B_ext g (i + 1) := by
  funext i
  by_cases h : i < k
  · simp only [B_ext, h, Nat.add_lt_add_iff_right, dif_pos]
    rfl
  · simp [B_ext, h]

open Classical in
noncomputable def B_S (m : ℕ) : Finset (Fin (m + 1) → Bool) :=
  Finset.univ.filter fun g => B_Q m (B_ext g)

theorem B_mem_S {m : ℕ} (g : Fin (m + 1) → Bool) : g ∈ B_S m ↔ B_Q m (B_ext g) := by
  simp [B_S]

theorem B_S_rec (m : ℕ) : (B_S (m + 2)).card = (B_S (m + 1)).card + (B_S m).card := by
  classical
  let phi1 : (Fin (m + 2) → Bool) → (Fin (m + 3) → Bool) := fun h => Fin.cons (h 0) h
  let phi2 : (Fin (m + 1) → Bool) → (Fin (m + 3) → Bool) :=
    fun h => Fin.cons (!h 0) (Fin.cons false h)
  have e1 : ∀ h, B_ext (phi1 h) = B_cons (B_ext h 0) (B_ext h) := by
    intro h
    rw [B_ext_zero]
    exact B_ext_cons _ _
  have e2 : ∀ h, B_ext (phi2 h) = B_cons (!B_ext h 0) (B_cons false (B_ext h)) := by
    intro h
    rw [B_ext_zero]
    show B_ext (Fin.cons (!h 0) (Fin.cons false h)) = _
    rw [B_ext_cons, B_ext_cons]
  have hS : B_S (m + 2) = (B_S (m + 1)).image phi1 ∪ (B_S m).image phi2 := by
    ext g
    simp only [Finset.mem_union, Finset.mem_image, B_mem_S]
    constructor
    · intro hg
      rcases B_Q_split hg with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · left
        refine ⟨Fin.tail g, ?_, ?_⟩
        · rw [B_ext_tail]
          exact h2
        · apply B_ext_inj
          rw [e1, B_ext_tail]
          funext i
          cases i with
          | zero => exact h1
          | succ i => rfl
      · right
        refine ⟨Fin.tail (Fin.tail g), ?_, ?_⟩
        · rw [B_ext_tail, B_ext_tail]
          exact h3
        · apply B_ext_inj
          rw [e2, B_ext_tail, B_ext_tail]
          funext i
          match i with
          | 0 =>
            show (!B_ext g 2) = B_ext g 0
            rw [h2]
            simp
          | 1 => exact h1.symm
          | i + 2 => rfl
    · rintro (⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩)
      · rw [e1]
        exact B_Q_dup hh
      · rw [e2]
        exact B_Q_ins hh
  have hd : Disjoint ((B_S (m + 1)).image phi1) ((B_S m).image phi2) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    simp only [Finset.mem_image, B_mem_S] at h1 h2
    obtain ⟨h, hh, rfl⟩ := h1
    obtain ⟨h', -, e⟩ := h2
    have e' := congrArg B_ext e
    rw [e1, e2] at e'
    exact B_disj hh e'
  have i1 : Function.Injective phi1 := by
    intro h h' e
    have e' := congrArg B_ext e
    rw [e1, e1] at e'
    exact B_ext_inj (B_cons_inj e')
  have i2 : Function.Injective phi2 := by
    intro h h' e
    have e' := congrArg B_ext e
    rw [e2, e2] at e'
    exact B_ext_inj (B_cons_inj (B_cons_inj e'))
  rw [hS, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2]

def B_PosN (n : ℕ) (F : ℕ → Bool) : Prop :=
  F 0 = true ∧ F (n - 1) = true ∧
    ∀ i j, i < j → j < n → F i = true → F j = true →
      (∀ k, i < k → k < j → F k = false) → j = i + 1 ∨ i + 4 ≤ j

theorem B_pos_iff (n : ℕ) (F : ℕ → Bool) :
    IsPosition (fun i : Fin n => F i.val) ↔ 0 < n ∧ B_PosN n F := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1 ⟨0, h0⟩ (Or.inl rfl), h1 ⟨n - 1, by omega⟩ (Or.inr rfl), ?_⟩
    intro i j hij hj a b c
    exact h2 ⟨i, by omega⟩ ⟨j, hj⟩ hij a b (fun k hk1 hk2 => c k.val hk1 hk2)
  · rintro ⟨h0, a, b, c⟩
    refine ⟨h0, ?_, ?_⟩
    · intro i hi
      show F i.val = true
      rcases hi with h | h
      · rw [h]; exact a
      · rw [h]; exact b
    · intro i j hij hi hj hk
      exact c i.val j.val hij j.isLt hi hj (fun k hk1 hk2 => hk ⟨k, by omega⟩ hk1 hk2)

theorem B_link (m e : ℕ) (he : e ≤ 1) (f F : ℕ → Bool)
    (hR : ∀ k, F (m + e + k) = f k) (hL : ∀ k, k ≤ m → F (m - k) = f k) :
    B_PosN (2 * m + 1 + e) F ↔ B_Q m f := by
  have hF : ∀ x y, x = y → F x = F y := fun x y h => by rw [h]
  constructor
  · rintro ⟨a, b, c⟩
    have hm : f m = true := by
      rw [← hR m, ← b]
      exact hF _ _ (by omega)
    refine ⟨hm, ?_, ?_⟩
    · intro k hk h1 h2
      have hex : ∃ d, F (m + e + k + 1 + d) = true :=
        ⟨m - k - 1, by rw [← hm, ← hR m]; exact hF _ _ (by omega)⟩
      obtain ⟨d, hd, hmin⟩ : ∃ d, F (m + e + k + 1 + d) = true ∧
          ∀ d', d' < d → ¬ F (m + e + k + 1 + d') = true := by
        classical
        exact ⟨Nat.find hex, Nat.find_spec hex, fun d' h => Nat.find_min hex h⟩
      have hdm : d ≤ m - k - 1 := by
        by_contra hcon
        refine hmin (m - k - 1) (by omega) ?_
        rw [← hm, ← hR m]; exact hF _ _ (by omega)
      have hFk1 : F (m + e + k + 1 + 0) = false := by
        rw [← h2, ← hR (k + 1)]; exact hF _ _ (by omega)
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [hFk1] at hd
        exact absurd hd (by decide)
      have hc := c (m + e + k) (m + e + k + 1 + d) (by omega) (by omega)
        (by rw [hR]; exact h1) hd (fun x hx1 hx2 => by
          have h := hmin (x - (m + e + k + 1)) (by omega)
          rw [hF _ x (by omega)] at h
          simpa using h)
      have h2' := hmin 1 (by omega)
      have h3' := hmin 2 (by omega)
      rw [hF _ (m + e + (k + 2)) (by omega), hR] at h2'
      rw [hF _ (m + e + (k + 3)) (by omega), hR] at h3'
      exact ⟨by simpa using h2', by simpa using h3'⟩
    · intro h0
      by_contra h1
      have h1 : f 1 = true := by simpa using h1
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [h0] at hm
          exact absurd hm (by decide)
        · exact h
      have hc := c (m - 1) (m + e + 1) (by omega) (by omega)
        (by rw [hL 1 hm1]; exact h1) (by rw [hR]; exact h1) (fun x hx1 hx2 => by
          rcases (by omega : x = m ∨ x = m + e + 0) with rfl | rfl
          · exact (hL 0 (Nat.zero_le _)).trans h0
          · rw [hR]; exact h0)
      omega
  · rintro ⟨hm, hC, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · have := hL m le_rfl
      rw [Nat.sub_self] at this
      rw [this]; exact hm
    · rw [hF _ (m + e + m) (by omega), hR]; exact hm
    · intro i j hij hj hi hjt hbet
      by_contra hcon
      by_cases h1 : m + e ≤ i
      · obtain ⟨a, rfl⟩ : ∃ a, i = m + e + a := ⟨i - (m + e), by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, j = m + e + b := ⟨j - (m + e), by omega⟩
        rw [hR] at hi hjt
        have hb1 : f (a + 1) = false := by
          rw [← hR]; exact hbet _ (by omega) (by omega)
        obtain ⟨h2, h3⟩ := hC a (by omega) hi hb1
        rcases (by omega : b = a + 2 ∨ b = a + 3) with rfl | rfl
        · rw [h2] at hjt; exact absurd hjt (by decide)
        · rw [h3] at hjt; exact absurd hjt (by decide)
      · by_cases h2 : j ≤ m
        · obtain ⟨b, hb, rfl⟩ : ∃ b, b ≤ m ∧ j = m - b := ⟨m - j, by omega, by omega⟩
          obtain ⟨a, ha, rfl⟩ : ∃ a, a ≤ m ∧ i = m - a := ⟨m - i, by omega, by omega⟩
          rw [hL _ ha] at hi
          rw [hL _ hb] at hjt
          have hb1 : f (b + 1) = false := by
            rw [← hL (b + 1) (by omega)]; exact hbet _ (by omega) (by omega)
          obtain ⟨h2, h3⟩ := hC b (by omega) hjt hb1
          rcases (by omega : a = b + 2 ∨ a = b + 3) with rfl | rfl
          · rw [h2] at hi; exact absurd hi (by decide)
          · rw [h3] at hi; exact absurd hi (by decide)
        · obtain ⟨a, ha, rfl⟩ : ∃ a, a ≤ m ∧ i = m - a := ⟨m - i, by omega, by omega⟩
          obtain ⟨b, rfl⟩ : ∃ b, j = m + e + b := ⟨j - (m + e), by omega⟩
          rw [hL _ ha] at hi
          rw [hR] at hjt
          cases h0 : f 0 with
          | false =>
            have h10 := hc h0
            have ha0 : a ≠ 0 := by rintro rfl; rw [h0] at hi; exact absurd hi (by decide)
            have ha1 : a ≠ 1 := by rintro rfl; rw [h10] at hi; exact absurd hi (by decide)
            have hb0 : b ≠ 0 := by rintro rfl; rw [h0] at hjt; exact absurd hjt (by decide)
            have hb1 : b ≠ 1 := by rintro rfl; rw [h10] at hjt; exact absurd hjt (by decide)
            omega
          | true =>
            have hFm : F m = true := (hL 0 (Nat.zero_le _)).trans h0
            have hFm1 : F (m + e + 0) = true := (hR 0).trans h0
            by_cases ha0 : a = 0
            · subst ha0
              have hb0 : b = 0 := by
                by_contra hb
                have := hbet (m + e + 0) (by omega) (by omega)
                rw [hFm1] at this
                exact absurd this (by decide)
              omega
            · have := hbet m (by omega) (by omega)
              rw [hFm] at this
              exact absurd this (by decide)

def B_fold (m e i : ℕ) : ℕ := if m + e ≤ i then i - (m + e) else m - i

theorem B_p_eq (m e : ℕ) (he : e ≤ 1) : p (2 * m + 1 + e) = (B_S m).card := by
  unfold p
  have hpos : ∀ g : Fin (m + 1) → Bool,
      IsPosition (fun i : Fin (2 * m + 1 + e) => B_ext g (B_fold m e i.val)) ↔
        B_Q m (B_ext g) := by
    intro g
    rw [B_pos_iff (2 * m + 1 + e) (fun i => B_ext g (B_fold m e i))]
    rw [B_link m e he (B_ext g) (fun i => B_ext g (B_fold m e i))
      (fun k => by simp [B_fold])
      (fun k hk => by
        show B_ext g (B_fold m e (m - k)) = B_ext g k
        congr 1
        unfold B_fold
        split_ifs <;> omega)]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have hfold : ∀ i, i < 2 * m + 1 + e → B_fold m e i < m + 1 := by
    intro i hi
    unfold B_fold
    split_ifs <;> omega
  have hleft : ∀ w : Fin (2 * m + 1 + e) → Bool, w ∘ Fin.rev = w →
      (fun i : Fin (2 * m + 1 + e) =>
        B_ext (fun k : Fin (m + 1) => w ⟨m + e + k.val, by have := k.isLt; omega⟩)
          (B_fold m e i.val)) = w := by
    intro w hw
    funext x
    have hx := hfold x.val x.isLt
    simp only [B_ext, hx, dif_pos]
    by_cases h : m + e ≤ x.val
    · congr 1
      apply Fin.ext
      simp only [B_fold, h, if_pos]
      omega
    · rw [← congrFun hw x]
      show _ = w (Fin.rev x)
      congr 1
      apply Fin.ext
      have hf : B_fold m e x.val = m - x.val := by
        unfold B_fold
        rw [if_neg h]
      show m + e + B_fold m e x.val = (Fin.rev x).val
      rw [hf, Fin.val_rev]
      omega
  apply Finset.card_nbij'
    (fun w => fun k : Fin (m + 1) => w ⟨m + e + k.val, by have := k.isLt; omega⟩)
    (fun g => fun i : Fin (2 * m + 1 + e) => B_ext g (B_fold m e i.val))
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, positions, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_coe, B_mem_S]
    rw [← hpos, hleft w hw.2]
    exact hw.1
  · intro g hg
    simp only [Finset.mem_coe, B_mem_S] at hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, positions, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨(hpos g).2 hg, ?_⟩
    funext i
    show B_ext g (B_fold m e (Fin.rev i).val) = B_ext g (B_fold m e i.val)
    congr 1
    have := i.isLt
    simp only [B_fold, Fin.val_rev]
    split_ifs <;> omega
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
    exact hleft w hw.2
  · intro g _
    funext k
    have := k.isLt
    simp [B_ext, B_fold, this]

set_option maxRecDepth 100000 in
theorem p_init : p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 1 ∧ p 3 = 1 := by
  unfold p positions
  decide

theorem p_rec (n : ℕ) : p (n + 4) = p (n + 2) + p n := by
  have h2 : p 2 = (B_S 0).card := B_p_eq 0 1 le_rfl
  have h3 : p 3 = (B_S 1).card := B_p_eq 1 0 (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h4 : p 4 = (B_S 1).card := B_p_eq 1 1 le_rfl
    show p 4 = p 2 + p 0
    rw [h4, ← h3, p_init.1, p_init.2.2.1, p_init.2.2.2]
  · obtain ⟨m, e, he, rfl⟩ : ∃ m e, e ≤ 1 ∧ n = 2 * m + 1 + e :=
      ⟨(n - 1) / 2, (n - 1) % 2, by omega, by omega⟩
    have a1 : 2 * m + 1 + e + 4 = 2 * (m + 2) + 1 + e := by omega
    have a2 : 2 * m + 1 + e + 2 = 2 * (m + 1) + 1 + e := by omega
    rw [a1, a2, B_p_eq _ _ he, B_p_eq _ _ he, B_p_eq _ _ he]
    exact B_S_rec m

theorem C_rev_rev {n : ℕ} (w : Fin n → Bool) : (w ∘ Fin.rev) ∘ Fin.rev = w := by
  funext i
  simp

theorem C_isPosition_rev {n : ℕ} (w : Fin n → Bool) (h : IsPosition w) :
    IsPosition (w ∘ Fin.rev) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, ?_, ?_⟩
  · intro i hi
    apply h1
    have := Fin.val_rev i
    have := i.isLt
    omega
  · intro i j hij hi hj hk
    have key := h2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij) hj hi (by
      intro k hk1 hk2
      have := hk (Fin.rev k) (by
        have := Fin.rev_lt_rev.mpr hk2
        simpa using this) (by
        have := Fin.rev_lt_rev.mpr hk1
        simpa using this)
      simpa using this)
    have := Fin.val_rev i
    have := Fin.val_rev j
    have := i.isLt
    have := j.isLt
    have : i.val < j.val := hij
    omega

theorem C_orbit {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hf : ∀ x, f (f x) = x) (hs : ∀ x ∈ s, f x ∈ s) :
    2 * (s.image fun w => ({w, f w} : Finset α)).card
      = s.card + (s.filter fun w => f w = w).card := by
  have h1 : s.card = ∑ b ∈ s.image (fun w => ({w, f w} : Finset α)),
      (s.filter fun x => ({x, f x} : Finset α) = b).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
  have h2 : (s.filter fun w => f w = w).card
      = ∑ b ∈ s.image (fun w => ({w, f w} : Finset α)),
        ((s.filter fun w => f w = w).filter fun x => ({x, f x} : Finset α) = b).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter _ hx))
  rw [h1, h2, ← Finset.sum_add_distrib, mul_comm, Finset.card_eq_sum_ones, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
  have fib : ∀ x, ({x, f x} : Finset α) = {w, f w} ↔ (x = w ∨ x = f w) := by
    intro x
    constructor
    · intro h
      have : x ∈ ({w, f w} : Finset α) := by rw [← h]; simp
      simpa using this
    · rintro (rfl | rfl)
      · rfl
      · rw [hf]; exact Finset.pair_comm _ _
  by_cases hfix : f w = w
  · have e1 : (s.filter fun x => ({x, f x} : Finset α) = {w, f w}) = {w} := by
      ext x; simp only [Finset.mem_filter, fib]; simp only [hfix, or_self, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
    have e2 : ((s.filter fun w => f w = w).filter
        fun x => ({x, f x} : Finset α) = {w, f w}) = {w} := by
      ext x; simp only [Finset.mem_filter, fib]; simp only [hfix, or_self, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hw, h ▸ hfix⟩, h⟩⟩
    rw [e1, e2]; simp
  · have e1 : (s.filter fun x => ({x, f x} : Finset α) = {w, f w}) = {w, f w} := by
      ext x; simp only [Finset.mem_filter, fib, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with rfl | rfl
      · exact hw
      · exact hs _ hw
    have e2 : ((s.filter fun w => f w = w).filter
        fun x => ({x, f x} : Finset α) = {w, f w}) = ∅ := by
      ext x; simp only [Finset.mem_filter, fib, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hx⟩, rfl | rfl⟩
      · exact hfix hx
      · rw [hf] at hx; exact hfix hx.symm
    rw [e1, e2, Finset.card_pair (Ne.symm hfix)]; simp

theorem two_a (n : ℕ) : 2 * OMA.S_oeis_a005685.a n = t n + p n := by
  unfold OMA.S_oeis_a005685.a t p
  exact C_orbit (positions n) (fun w => w ∘ Fin.rev) C_rev_rev (by
    intro x hx
    simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact C_isPosition_rev x hx)

open PowerSeries in
theorem C_T : PowerSeries.mk (fun n => (t n : ℚ)) * (1 - 2 * X + X ^ 2 - X ^ 4)
    = (X - X ^ 2 : PowerSeries ℚ) := by
  have e : PowerSeries.mk (fun n => (t n : ℚ)) * (1 - 2 * X + X ^ 2 - X ^ 4)
      = PowerSeries.mk (fun n => (t n : ℚ)) - (PowerSeries.mk (fun n => (t n : ℚ)) * X ^ 1
        + PowerSeries.mk (fun n => (t n : ℚ)) * X ^ 1)
        + PowerSeries.mk (fun n => (t n : ℚ)) * X ^ 2
        - PowerSeries.mk (fun n => (t n : ℚ)) * X ^ 4 := by ring
  have e' : (X - X ^ 2 : PowerSeries ℚ) = X ^ 1 - X ^ 2 := by ring
  rw [e, e']
  obtain ⟨h0, h1, h2, h3⟩ := t_init
  ext n
  simp only [map_sub, map_add, coeff_mk, coeff_mul_X_pow', coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, h2]
  · simp [h1, h2, h3]
  · have := t_rec n
    have h : (t (n + 4) : ℚ) + t (n + 2) = 2 * t (n + 3) + t n := by exact_mod_cast this
    have a1 : n + 1 + 1 + 1 + 1 - 1 = n + 3 := by omega
    have a2 : n + 1 + 1 + 1 + 1 - 2 = n + 2 := by omega
    have a3 : n + 1 + 1 + 1 + 1 - 4 = n := by omega
    have a0 : n + 1 + 1 + 1 + 1 = n + 4 := by omega
    simp only [a1, a2, a3]
    simp only [a0]
    simp
    linarith

open PowerSeries in
theorem C_P : PowerSeries.mk (fun n => (p n : ℚ)) * (1 - X ^ 2 - X ^ 4)
    = (X + X ^ 2 : PowerSeries ℚ) := by
  have e : PowerSeries.mk (fun n => (p n : ℚ)) * (1 - X ^ 2 - X ^ 4)
      = PowerSeries.mk (fun n => (p n : ℚ))
        - PowerSeries.mk (fun n => (p n : ℚ)) * X ^ 2
        - PowerSeries.mk (fun n => (p n : ℚ)) * X ^ 4 := by ring
  have e' : (X + X ^ 2 : PowerSeries ℚ) = X ^ 1 + X ^ 2 := by ring
  rw [e, e']
  obtain ⟨h0, h1, h2, h3⟩ := p_init
  ext n
  simp only [map_sub, map_add, coeff_mk, coeff_mul_X_pow', coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  · simp [h0]
  · simp [h1]
  · simp [h0, h2]
  · simp [h1, h3]
  · have := p_rec n
    have h : (p (n + 4) : ℚ) = p (n + 2) + p n := by exact_mod_cast this
    have a2 : n + 1 + 1 + 1 + 1 - 2 = n + 2 := by omega
    have a3 : n + 1 + 1 + 1 + 1 - 4 = n := by omega
    have a0 : n + 1 + 1 + 1 + 1 = n + 4 := by omega
    simp only [a2, a3]
    simp only [a0]
    simp
    linarith

open PowerSeries in
theorem C_A : (2 : PowerSeries ℚ) * PowerSeries.mk (fun n => (OMA.S_oeis_a005685.a n : ℚ))
    = PowerSeries.mk (fun n => (t n : ℚ)) + PowerSeries.mk (fun n => (p n : ℚ)) := by
  ext n
  have := two_a n
  have h : (2 : ℚ) * (OMA.S_oeis_a005685.a n : ℚ) = t n + p n := by exact_mod_cast this
  rw [two_mul]
  simp only [map_add, coeff_mk]
  linarith

open PowerSeries in
theorem C_c : PowerSeries.mk (fun n => if 4 ≤ n then (OMA.S_oeis_a005685.a n : ℚ) else 0)
    = PowerSeries.mk (fun n => (OMA.S_oeis_a005685.a n : ℚ)) - X ^ 1 - X ^ 2 - X ^ 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := t_init
  obtain ⟨g0, g1, g2, g3⟩ := p_init
  have a0 : OMA.S_oeis_a005685.a 0 = 0 := by have := two_a 0; omega
  have a1 : OMA.S_oeis_a005685.a 1 = 1 := by have := two_a 1; omega
  have a2 : OMA.S_oeis_a005685.a 2 = 1 := by have := two_a 2; omega
  have a3 : OMA.S_oeis_a005685.a 3 = 1 := by have := two_a 3; omega
  ext n
  simp only [map_sub, coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  · simp [a0]
  · simp [a1]
  · simp [a2]
  · simp [a3]
  · have e : n + 1 + 1 + 1 + 1 = n + 4 := by omega
    simp only [e]
    simp

end OMA.Twopins

open PowerSeries OMA.Twopins in
theorem OMA.solution : type_of% @OMA.S_oeis_a005685.main := by
  rw [C_c]
  have hT := C_T
  have hP := C_P
  have hA := C_A
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.coeff 0) h
    rw [show (2 : PowerSeries ℚ) = 1 + 1 by norm_num] at h'
    simp at h'
  apply mul_left_cancel₀ h2
  linear_combination ((1 - 2 * X + X ^ 2 - X ^ 4) * (1 - X ^ 2 - X ^ 4)) * hA
    + (1 - X ^ 2 - X ^ 4) * hT + (1 - 2 * X + X ^ 2 - X ^ 4) * hP
