import OMAStatements.S_oeis_a288218

namespace OMA.S_oeis_a288218

open Filter Topology
open List





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem q74 {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h10 : ∀ l, P l → P (1 :: 0 :: l)) (hz : P [0]) (ho : P [1])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hoy : ∀ y l, P ((y + 1) :: l) → P (1 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  have key : ∀ n, ∀ u : List ℕ, u.length ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil => exact h0
      | cons x l => simp at hu
    | succ n ih =>
      intro u hu
      rcases u with _ | ⟨x, l⟩
      · exact h0
      · simp only [length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · rcases l with _ | ⟨y, l⟩
          · exact ho
          · rcases y with _ | y
            · exact h10 l (ih l (by simp at hu; omega))
            · exact hoy y l (ih _ (by simpa using hu))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

/-- A pass reads a final 10 as one pair, so the pass over x 1 0 w is the pass over x 1 0
followed by the pass over w. -/
lemma q43 (u : List ℕ) : ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w := by
  refine q74 (P := fun u => ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 1 :: 0 :: 0 :: 0 :: step (l ++ 1 :: 0 :: w) =
      1 :: 0 :: 0 :: 0 :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro l ih w
    show 0 :: 1 :: 0 :: step (l ++ 1 :: 0 :: w) = 0 :: 1 :: 0 :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro w
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: 0 :: w) = 0 :: step ((y + 1) :: l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro y l ih w
    show 1 :: step ((y + 1) :: l ++ 1 :: 0 :: w) = 1 :: step ((y + 1) :: l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: 0 :: w) = (x + 2) :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token j is the word 0^j 1 0. -/
def q15 (j : ℕ) : List ℕ := replicate j 0 ++ [1, 0]

/-- The word of a list of tokens. -/
def q2 (s : List ℕ) : List ℕ := s.flatMap q15

/-- The images of the tokens: 10 -> 010, 010 -> 0010, 0010 -> 10.00010, 00010 -> 10.000010,
000010 -> 10.0010.00010. -/
def q1 : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [0, 3]
  | 3 => [0, 4]
  | _ => [0, 2, 3]

/-- The token morphism. -/
def q0 (s : List ℕ) : List ℕ := s.flatMap q1

/-- All tokens are 0, 1, 2, 3 or 4. -/
def q3 (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

lemma q6 (k : ℕ) (s : List ℕ) : q2 (k :: s) = q15 k ++ q2 s := by
  simp [q2]

lemma q9 (u v : List ℕ) : q2 (u ++ v) = q2 u ++ q2 v := by
  simp [q2]

lemma q12 (k : ℕ) (s : List ℕ) : q0 (k :: s) = q1 k ++ q0 s := by
  simp [q0]

lemma q22 (u v : List ℕ) : q0 (u ++ v) = q0 u ++ q0 v := by
  simp [q0]

lemma q16 (k : ℕ) : q0 [k] = q1 k := by
  simp [q0]

lemma q17 (k : ℕ) : q3 (q1 k) := by
  intro x hx
  rcases k with _ | _ | _ | _ | k <;> simp [q1] at hx <;> omega

lemma q18 (s : List ℕ) : q3 (q0 s) := by
  intro x hx
  simp only [q0, mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact q17 k x hk

lemma q5 {k : ℕ} {s : List ℕ} (h : q3 (k :: s)) : k ≤ 4 ∧ q3 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma q13 {x : ℕ} (hx : x ≤ 4) : q3 [x] := by
  intro y hy
  simp at hy
  omega

lemma q19 (s w : List ℕ) : step (q2 s ++ w) = step (q2 s) ++ step w := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have e1 : q2 (k :: s) ++ w = replicate k 0 ++ 1 :: 0 :: (q2 s ++ w) := by
      simp [q6, q15]
    have e2 : q2 (k :: s) = replicate k 0 ++ 1 :: 0 :: q2 s := by
      simp [q6, q15]
    rw [e1, q43 (replicate k 0) (q2 s ++ w), ih, e2,
      q43 (replicate k 0) (q2 s)]
    simp only [append_assoc]

lemma q73 (k : ℕ) (hk : k ≤ 4) : step (q15 k) = q2 (q1 k) := by
  interval_cases k <;> rfl

lemma q69 (s : List ℕ) (hs : q3 s) : step (q2 s) = q2 (q0 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q5 hs
    have e : q2 (k :: s) = q2 [k] ++ q2 s := by simp [q2]
    rw [e, q19, show q2 [k] = q15 k by simp [q2], q73 k hk, ih hs',
      q12, q9]

lemma q7 (n : ℕ) (u v : List ℕ) : q0^[n] (u ++ v) = q0^[n] u ++ q0^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, q22, ih]

lemma q10 (n : ℕ) (s : List ℕ) (hs : q3 s) : q3 (q0^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact q18 _

/-! ### The iterates -/

/-- X n: the tokens of iterate n before its last two letters 00. -/
def X : ℕ → List ℕ
  | 0 => []
  | n + 1 => q0 (X n) ++ [0]

lemma q82 (n : ℕ) : q3 (X n) := by
  induction n with
  | zero => intro x hx; simp [X] at hx
  | succ n ih =>
    intro x hx
    simp only [X, mem_append, mem_singleton] at hx
    rcases hx with hx | hx
    · exact q18 _ x hx
    · omega

lemma q78 (n : ℕ) : iter n = q2 (X n) ++ [0, 0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1) = step (iter n) from rfl, ih, q19,
      q69 _ (q82 n), X, q9, append_assoc]
    rfl

lemma q88 (n : ℕ) : X (n + 1) = q0^[n] [0] ++ X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : X (n + 1 + 1) = q0 (X (n + 1)) ++ [0] := rfl
    rw [h1]
    conv_lhs => rw [ih]
    rw [q22, Function.iterate_succ_apply', append_assoc]
    rfl

/-- The first part of iterate n + 1 is the word of the tokens q0^n(0). -/
lemma q62 (n : ℕ) : q2 (q0^[n] [0]) <+: iter (n + 1) := by
  rw [q78, q88, q9, append_assoc]
  exact prefix_append _ _

/-! ### The limiting word -/

/-- Q m: the word of the tokens q0^(3m)(2). -/
def Q (m : ℕ) : List ℕ := q2 (q0^[3 * m] [2])

lemma q25 : q0^[3] [2] = [2] ++ [1, 0, 2, 3] := rfl

lemma q49 (m : ℕ) : Q m <+: Q (m + 1) := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, q25,
    q7, q9]
  exact prefix_append _ _

lemma q31 {m n : ℕ} (h : m ≤ n) : Q m <+: Q n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (q49 n)

lemma q40 (s : List ℕ) (hs : s ≠ []) : 1 ≤ (q2 s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q6, length_append]
    simp [q15]
    omega

lemma q56 (k : ℕ) : q1 k ≠ [] := by
  rcases k with _ | _ | _ | _ | k <;> simp [q1]

lemma q60 (s : List ℕ) (hs : s ≠ []) : q0 s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q12]
    intro h
    exact q56 k (append_eq_nil_iff.mp h).1

lemma q42 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : q0^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (q60 s hs)

lemma q57 (n : ℕ) : q0^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma q50 (m : ℕ) : (Q m).length + 1 ≤ (Q (m + 1)).length := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, q25,
    q7, q9, length_append]
  have := q40 _ (q42 (3 * m) [1, 0, 2, 3] (by simp))
  omega

lemma q24 (m : ℕ) : m + 4 ≤ (Q m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    have := q50 m
    omega

/-- Q m begins iterate 3k for every k >= m + 1. -/
lemma q86 (m k : ℕ) (h : m ≤ k) : Q m <+: iter (3 * (k + 1)) := by
  have e : 3 * (k + 1) = (3 * k + 2) + 1 := by ring
  rw [e]
  refine (q31 h).trans ?_
  have hq : Q k = q2 (q0^[3 * k + 2] [0]) := by
    unfold Q
    rw [Function.iterate_add_apply]
    rfl
  rw [hq]
  exact q62 _

lemma q21 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma q68 (m i : ℕ) (hi : i < (Q m).length) : W i = (Q m).getD i 0 := by
  unfold W
  have hi' : i < (Q i).length := by have := q24 i; omega
  rw [← q21 (q86 i i le_rfl) hi']
  rcases le_total i m with h | h
  · exact q21 (q31 h) hi'
  · exact (q21 (q31 h) hi).symm

/-! ### The golden ratio -/

lemma q33 : ∃ x : ℝ, 1.618 ≤ x ∧ x ≤ 1.6181 ∧ x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 2 - x - 1) (Set.Icc 1.618 1.6181) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.618 : ℝ) ≤ 1.6181 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 2 - x - 1) 1.618)
      ((fun x : ℝ => x ^ 2 - x - 1) 1.6181) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The golden ratio, the Perron root of the token morphism. -/
noncomputable def q48 : ℝ := Classical.choose q33

lemma q23 : 1.618 ≤ q48 ∧ q48 ≤ 1.6181 ∧ q48 ^ 2 - q48 - 1 = 0 :=
  Classical.choose_spec q33

/-- The limiting number of letters 0 per letter 1, q48^2 = q48 + 1. -/
noncomputable def cc : ℝ := q48 + 1

lemma q4 : 2.618 ≤ cc ∧ cc ≤ 2.6181 := by
  obtain ⟨h1, h2, -⟩ := q23
  unfold cc
  constructor <;> linarith

/-! ### Deviation of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) + (s.length : ℝ) - cc * (s.length : ℝ)

lemma q8 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, sum_append, length_append]
  push_cast
  ring

lemma q44 (k : ℕ) : g [k] = k + 1 - cc := by
  simp [g]

lemma q87 (s : List ℕ) (hs : q3 s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 + 4 * s.count 4 ∧
      s.length = s.count 0 + s.count 1 + s.count 2 + s.count 3 + s.count 4 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q5 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [count_cons] <;> omega

lemma q32 (s : List ℕ) (hs : q3 s) :
    (q0 s).count 0 = s.count 2 + s.count 3 + s.count 4 ∧ (q0 s).count 1 = s.count 0 ∧
      (q0 s).count 2 = s.count 1 + s.count 4 ∧ (q0 s).count 3 = s.count 2 + s.count 4 ∧
      (q0 s).count 4 = s.count 3 := by
  induction s with
  | nil => simp [q0]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q5 hs
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih hs'
    rw [q12, count_append, count_append, count_append, count_append,
      count_append]
    interval_cases k <;> simp [q1, count_cons] <;> omega

lemma q45 (s : List ℕ) (hs : q3 s) :
    g s = (1 - cc) * (s.count 0 : ℝ) + (2 - cc) * (s.count 1 : ℝ) + (3 - cc) * (s.count 2 : ℝ) +
      (4 - cc) * (s.count 3 : ℝ) + (5 - cc) * (s.count 4 : ℝ) := by
  obtain ⟨h1, h2⟩ := q87 s hs
  unfold g
  rw [h1, h2]
  push_cast
  ring

/-- After one step the deviation is multiplied by 1 - q48 = -1/q48 at every step. -/
lemma q75 (s : List ℕ) (hs : q3 s) : g (q0 (q0 s)) = (1 - q48) * g (q0 s) := by
  obtain ⟨-, -, hp⟩ := q23
  have hv := q18 s
  obtain ⟨a0, a1, a2, a3, a4⟩ := q32 s hs
  obtain ⟨b0, b1, b2, b3, b4⟩ := q32 (q0 s) hv
  rw [q45 _ (q18 _), q45 _ hv, b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]
  unfold cc
  push_cast
  linear_combination (-(s.count 0 : ℝ) - (s.count 1 : ℝ) - 2 * (s.count 2 : ℝ) -
    2 * (s.count 3 : ℝ) - 3 * (s.count 4 : ℝ)) * hp

lemma q89 (x : ℕ) (hx : x ≤ 4) : |g (q0 [x])| ≤ 0.77 := by
  obtain ⟨h1, h2⟩ := q4
  have e0 : g [1] = 2 - cc := by simp [g] <;> ring
  have e1 : g [2] = 3 - cc := by simp [g] <;> ring
  have e2 : g [0, 3] = 5 - 2 * cc := by simp [g] <;> ring
  have e3 : g [0, 4] = 6 - 2 * cc := by simp [g] <;> ring
  have e4 : g [0, 2, 3] = 8 - 3 * cc := by simp [g] <;> ring
  rw [q16]
  interval_cases x
  · rw [show q1 0 = [1] from rfl, e0, abs_le]; constructor <;> linarith
  · rw [show q1 1 = [2] from rfl, e1, abs_le]; constructor <;> linarith
  · rw [show q1 2 = [0, 3] from rfl, e2, abs_le]; constructor <;> linarith
  · rw [show q1 3 = [0, 4] from rfl, e3, abs_le]; constructor <;> linarith
  · rw [show q1 4 = [0, 2, 3] from rfl, e4, abs_le]; constructor <;> linarith

lemma q53 (j x : ℕ) (hx : x ≤ 4) : |g (q0^[j + 1] [x])| ≤ 0.77 * 0.62 ^ j := by
  obtain ⟨hp1, hp2, -⟩ := q23
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_zero, mul_one]
    exact q89 x hx
  | succ j ih =>
    have hv : q3 (q0^[j] [x]) := q10 j _ (q13 hx)
    have e : q0^[j + 1 + 1] [x] = q0 (q0 (q0^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : q0^[j + 1] [x] = q0 (q0^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, q75 _ hv, ← e1, abs_mul, abs_of_neg (by linarith : 1 - q48 < 0), neg_sub, pow_succ]
    have hp : 0 ≤ (0.62 : ℝ) ^ j := by positivity
    have h := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ q48 - 1)
    have h2 : (q48 - 1) * (0.77 * 0.62 ^ j) ≤ 0.62 * (0.77 * 0.62 ^ j) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

lemma q80 (j x : ℕ) (hx : x ≤ 4) : |g (q0^[j] [x])| ≤ 2.4 := by
  obtain ⟨h1, h2⟩ := q4
  rcases j with _ | j
  · simp only [Function.iterate_zero, id, q44]
    have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
    have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    rw [abs_le]
    constructor <;> linarith
  · have h := q53 j x hx
    have : (0.62 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-! ### Prefixes of token lists -/

lemma q47 (j : ℕ) : ∀ u v, q0^[j] (u ++ v) = q0^[j] u ++ q0^[j] v :=
  q7 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma q61 (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, y ≤ 4 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, q3 ys → ∀ i ≤ (T ys).length,
      ∃ q ≤ ys.length, |g ((T ys).take i) - g (T (ys.take q))| ≤ b := by
  have hnil : T [] = [] := by
    have h := hT [] []
    simp only [append_nil] at h
    have hl := congrArg length h
    rw [length_append] at hl
    exact eq_nil_of_length_eq_zero (by omega)
  intro ys
  induction ys with
  | nil =>
    intro _ i hi
    rw [hnil] at hi ⊢
    simp at hi
    subst hi
    exact ⟨0, le_rfl, by simp [hnil, g, hb0]⟩
  | cons y ys ih =>
    intro hv i hi
    obtain ⟨hy, hv'⟩ := q5 hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [take_append_of_le_length h, take_zero, hnil]
      simpa [g] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [take_append, take_of_length_le h.le, q8,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, q8]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

/-- The deviation of the image of a short token list under q0^(J+1). -/
lemma q79 (J : ℕ) : ∀ u : List ℕ, q3 u →
    |g (q0^[J + 1] u)| ≤ u.length * (0.77 * 0.62 ^ J) := by
  intro u
  induction u with
  | nil =>
    intro _
    rw [q57]
    simp [g]
  | cons y u ih =>
    intro hu
    obtain ⟨hy, hu'⟩ := q5 hu
    rw [show y :: u = [y] ++ u from rfl, q7, q8, length_append]
    have a1 := q53 J y hy
    have a2 := ih hu'
    have a3 := abs_add_le (g (q0^[J + 1] [y])) (g (q0^[J + 1] u))
    push_cast
    simp only [length_singleton, Nat.cast_one]
    linarith

lemma q30 (x : ℕ) : (q1 x).length ≤ 3 := by
  rcases x with _ | _ | _ | _ | x <;> simp [q1]

/-- |g| over the prefixes of q0^(J+1)(x). -/
lemma q37 (J : ℕ) : ∀ x, x ≤ 4 → ∀ i ≤ (q0^[J + 1] [x]).length,
    |g ((q0^[J + 1] [x]).take i)| ≤ 16 - 9.9 * 0.62 ^ (J + 1) := by
  obtain ⟨hc1, hc2⟩ := q4
  induction J with
  | zero =>
    intro x hx i hi
    simp only [zero_add, Function.iterate_one, q16] at hi ⊢
    have hv : q3 ((q1 x).take i) := fun y hy => q17 x y (mem_of_mem_take hy)
    have hl : ((q1 x).take i).length ≤ 3 := by
      rw [length_take]; have := q30 x; omega
    have key : ∀ u : List ℕ, q3 u → |g u| ≤ u.length * 2.4 := by
      intro u
      induction u with
      | nil => intro _; simp [g]
      | cons y u ih =>
        intro hu
        obtain ⟨hy, hu'⟩ := q5 hu
        rw [show y :: u = [y] ++ u from rfl, q8, length_append]
        have b1 := q80 0 y hy
        simp only [Function.iterate_zero, id] at b1
        have b2 := ih hu'
        have b3 := abs_add_le (g [y]) (g u)
        push_cast
        simp only [length_singleton, Nat.cast_one]
        linarith
    have h := key _ hv
    have hl' : (((q1 x).take i).length : ℝ) ≤ 3 := by exact_mod_cast hl
    norm_num
    nlinarith
  | succ J ih =>
    intro x hx i hi
    have hp : 0 ≤ (0.62 : ℝ) ^ J := by positivity
    have e : q0^[J + 1 + 1] [x] = q0^[J + 1] (q1 x) := by
      rw [Function.iterate_succ_apply, q16]
    rw [e] at hi ⊢
    have hb0 : (0 : ℝ) ≤ 16 - 9.9 * 0.62 ^ (J + 1) := by
      have : (0.62 : ℝ) ^ (J + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    obtain ⟨q, hq, hq'⟩ := q61 (q0^[J + 1]) (q47 (J + 1)) _ hb0 ih (q1 x)
      (q17 x) i hi
    have hvq : q3 ((q1 x).take q) := fun y hy => q17 x y (mem_of_mem_take hy)
    have hfirst : |g (q0^[J + 1] ((q1 x).take q))| ≤ 3 * (0.77 * 0.62 ^ J) := by
      have h := q79 J _ hvq
      have hl : (((q1 x).take q).length : ℝ) ≤ 3 := by
        have : ((q1 x).take q).length ≤ 3 := by
          rw [length_take]; have := q30 x; omega
        exact_mod_cast this
      have hpos : 0 ≤ 0.77 * (0.62 : ℝ) ^ J := by positivity
      nlinarith
    have htri : |g ((q0^[J + 1] (q1 x)).take i)| ≤
        |g (q0^[J + 1] ((q1 x).take q))| + (16 - 9.9 * 0.62 ^ (J + 1)) := by
      have := abs_sub_abs_le_abs_sub (g ((q0^[J + 1] (q1 x)).take i))
        (g (q0^[J + 1] ((q1 x).take q)))
      linarith
    have e1 : (0.62 : ℝ) ^ (J + 1) = 0.62 ^ J * 0.62 := pow_succ _ _
    have e2 : (0.62 : ℝ) ^ (J + 1 + 1) = 0.62 ^ J * 0.62 * 0.62 := by rw [pow_succ, pow_succ]
    rw [e2]
    rw [e1] at htri
    linarith

/-- |g| <= 16 over the prefixes of q0^J(x). -/
lemma q52 (J x : ℕ) (hx : x ≤ 4) (i : ℕ) (hi : i ≤ (q0^[J] [x]).length) :
    |g ((q0^[J] [x]).take i)| ≤ 16 := by
  rcases J with _ | J
  · obtain ⟨hc1, hc2⟩ := q4
    simp only [Function.iterate_zero, id, length_cons, length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [take_succ_cons, take_zero, q44]
      have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
      have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      rw [abs_le]
      constructor <;> linarith
  · have h := q37 J x hx i hi
    have : (0 : ℝ) ≤ 0.62 ^ (J + 1) := by positivity
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma q27 (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, count_append]
  push_cast
  ring

lemma q63 (k : ℕ) : gL (q15 k) = g [k] := by
  simp [gL, g, q15, count_replicate, count_cons] <;> ring

lemma q58 (k : ℕ) (hk : k ≤ 4) (r : ℕ) : |gL ((q15 k).take r)| ≤ 5 := by
  obtain ⟨hc1, hc2⟩ := q4
  have hz : ((q15 k).take r).count 0 ≤ 5 := by
    calc ((q15 k).take r).count 0 ≤ (q15 k).count 0 := Sublist.count_le _ (take_sublist _ _)
      _ ≤ 5 := by simp [q15, count_replicate]; omega
  have ho : ((q15 k).take r).count 1 ≤ 1 := by
    calc ((q15 k).take r).count 1 ≤ (q15 k).count 1 := Sublist.count_le _ (take_sublist _ _)
      _ ≤ 1 := by simp [q15, count_replicate]
  have hz' : (((q15 k).take r).count 0 : ℝ) ≤ 5 := by exact_mod_cast hz
  have ho' : (((q15 k).take r).count 1 : ℝ) ≤ 1 := by exact_mod_cast ho
  have hz0 : (0 : ℝ) ≤ ((q15 k).take r).count 0 := Nat.cast_nonneg _
  have ho0 : (0 : ℝ) ≤ ((q15 k).take r).count 1 := Nat.cast_nonneg _
  unfold gL
  rw [abs_le]
  constructor <;> nlinarith

lemma q64 : ∀ S : List ℕ, q3 S → ∀ t ≤ (q2 S).length,
    ∃ i ≤ S.length, |gL ((q2 S).take t) - g (S.take i)| ≤ 5 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [q2] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := q5 hv
    rw [q6] at ht ⊢
    rw [length_append] at ht
    rcases le_or_gt t (q15 k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [take_append_of_le_length h]
      simpa [g] using q58 k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (q15 k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [take_append, take_of_length_le h.le, q27, q63,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, q8]
      have : g [k] + gL ((q2 S).take (t - (q15 k).length)) - (g [k] + g (S.take i)) =
          gL ((q2 S).take (t - (q15 k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

/-- Over the prefixes of Q m, |g| <= 21. -/
lemma q36 (m N : ℕ) (hN : N ≤ (Q m).length) : |gL ((Q m).take N)| ≤ 21 := by
  unfold Q at hN ⊢
  obtain ⟨i, hi, hi'⟩ := q64 _ (q10 _ _ (q13 (by norm_num))) N hN
  have h := q52 (3 * m) 2 (by norm_num) i hi
  have := abs_sub_abs_le_abs_sub (gL ((q2 (q0^[3 * m] [2])).take N))
    (g ((q0^[3 * m] [2]).take i))
  linarith

/-! ### Counting along the limiting word -/

lemma q70 (m : ℕ) : ∀ x ∈ Q m, x ≤ 1 := by
  intro x hx
  simp only [Q, q2, mem_flatMap, q15] at hx
  obtain ⟨k, -, hk⟩ := hx
  simp at hk
  omega

lemma q90 (i : ℕ) : W i ≤ 1 := by
  have hi : i < (Q i).length := by have := q24 i; omega
  rw [q68 i i hi, getD_eq_getElem _ _ hi]
  exact q70 _ _ (getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma q67 (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q35 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma q20 (m N : ℕ) (hN : N ≤ (Q m).length) :
    Z N = ((Q m).take N).count 0 ∧ O N = ((Q m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (Q m).length := by omega
    have hW : W N = (Q m)[N] := by rw [q68 m N hN', getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [q67, q35, h1, h2, take_add_one, getElem?_eq_getElem hN',
      count_append, count_append, hW]
    constructor <;> simp [count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma q84 (N : ℕ) : |D N| ≤ 21 := by
  have hN : N ≤ (Q N).length := by have := q24 N; omega
  obtain ⟨h1, h2⟩ := q20 N N hN
  have e : D N = gL ((Q N).take N) := by simp [D, gL, h1, h2]
  rw [e]
  exact q36 N N hN

lemma q38 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [q35, q67]
    have := q90 N
    split_ifs <;> omega

/-! ### The positions of 1 -/

/-- The limit, 1 + c = q48 + 2 = (5 + sqrt 5)/2 = 3.61803... -/
noncomputable def m1 : ℝ := 1 + cc

lemma q39 : 3.618 ≤ m1 ∧ m1 ≤ 3.6181 := by
  obtain ⟨hc1, hc2⟩ := q4
  unfold m1
  constructor <;> linarith

lemma q11 : {i | W i = 1}.Infinite := by
  obtain ⟨hc1, hc2⟩ := q4
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, O (B + 1 + j) = O (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 1 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, q35, if_neg hno, ih, add_zero]
  have h := q84 (B + 1 + (4 * O (B + 1) + 22))
  have hs := q38 (B + 1 + (4 * O (B + 1) + 22))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_le] at h
  obtain ⟨-, h2⟩ := h
  have hZ : (Z (B + 1 + (4 * O (B + 1) + 22)) : ℝ) =
      ((B + 1 + (4 * O (B + 1) + 22) : ℕ) : ℝ) - O (B + 1) := by
    have : (O (B + 1) : ℝ) + Z (B + 1 + (4 * O (B + 1) + 22)) =
        ((B + 1 + (4 * O (B + 1) + 22) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hZ] at h2
  generalize ho : (O (B + 1) : ℝ) = o at h2
  have ho0 : 0 ≤ o := by rw [← ho]; exact Nat.cast_nonneg _
  have hN : ((B + 1 + (4 * O (B + 1) + 22) : ℕ) : ℝ) = (B : ℝ) + 1 + (4 * o + 22) := by
    rw [← ho]; push_cast; ring
  rw [hN] at h2
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hR : cc * o ≤ 2.6181 * o := mul_le_mul_of_nonneg_right hc2 ho0
  clear hconst hs hZ hN hB
  nlinarith [hR]

lemma q66 (n : ℕ) (hn : 1 ≤ n) : O (a n) = n ∧ Z (a n) = a n - n := by
  have hinf := q11
  have hOp : O (Nat.nth (fun i => W i = 1) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hO1 : O (a n) = n := by
    unfold a
    rw [q35, if_pos hWp, hOp]
    omega
  refine ⟨hO1, ?_⟩
  have := q38 (a n)
  omega

/-- At the n-th 1, m n - a(n) = -D. -/
lemma q59 (n : ℕ) (hn : 1 ≤ n) : m1 * n - a n = -D (a n) := by
  obtain ⟨hO, hZ⟩ := q66 n hn
  have hle : n ≤ a n := by have := q38 (a n); omega
  unfold D m1
  rw [hZ, hO]
  push_cast [hle]
  ring

/-! ### The q85 of the deviation -/

/-- A prefix of q0(S) is the image of a prefix of S followed by a proper prefix of the image of
the next token. -/
lemma q14 : ∀ (S : List ℕ) (i : ℕ), i ≤ (q0 S).length →
    ∃ q r, q ≤ S.length ∧ (q0 S).take i = q0 (S.take q) ++ (q1 (S.getD q 0)).take r ∧
      (r = 0 ∨ (q < S.length ∧ r < (q1 (S.getD q 0)).length))
  | [], i, hi => by
    have hi0 : i = 0 := by simpa [q0] using hi
    subst hi0
    exact ⟨0, 0, le_rfl, by simp [q0], Or.inl rfl⟩
  | y :: S, i, hi => by
    rw [q12, length_append] at hi
    rcases lt_or_ge i (q1 y).length with h | h
    · refine ⟨0, i, by simp, ?_, Or.inr ⟨by simp, by simpa using h⟩⟩
      rw [q12, take_append_of_le_length h.le]
      simp [q0]
    · obtain ⟨q, r, hq, he, hr⟩ := q14 S (i - (q1 y).length) (by omega)
      refine ⟨q + 1, r, by simp; omega, ?_, ?_⟩
      · rw [q12, take_append, take_of_length_le h, he]
        simp [q12, append_assoc]
      · rcases hr with hr | ⟨hq', hr'⟩
        · exact Or.inl hr
        · exact Or.inr ⟨by simp; omega, by simpa using hr'⟩

/-- The proper prefixes of the images of the tokens. -/
lemma q26 (y : ℕ) (hy : y ≤ 4) (r : ℕ) (hr : r < (q1 y).length) :
    (q1 y).take r = [] ∨ (q1 y).take r = [0] ∨ (q1 y).take r = [0, 2] := by
  interval_cases y <;> simp only [q1, length_cons, length_nil] at hr <;>
    interval_cases r <;> decide

lemma q34 {S : List ℕ} (hS : q3 S) {q : ℕ} (hq : q < S.length) : S.getD q 0 ≤ 4 :=
  hS _ (by rw [getD_eq_getElem _ _ hq]; exact getElem_mem hq)

/-- F(s) = g(q0 s) is multiplied by 1 - q48 under q0, and 1 - q48 < 0: on every prefix of
q0^J(x), -1.4 <= F <= 0.87, because (1 - q48) [-1.4, 0.87] + [-0.8543, 0] lies in [-1.4, 0.87]
and F of a proper prefix of an image lies in [-0.8543, 0]. -/
lemma q85 (J : ℕ) : ∀ x, x ≤ 4 → ∀ i, i ≤ (q0^[J] [x]).length →
    -1.4 ≤ g (q0 ((q0^[J] [x]).take i)) ∧ g (q0 ((q0^[J] [x]).take i)) ≤ 0.87 := by
  obtain ⟨hc1, hc2⟩ := q4
  obtain ⟨hp1, hp2, -⟩ := q23
  induction J with
  | zero =>
    intro x hx i hi
    simp only [Function.iterate_zero, id, length_singleton] at hi ⊢
    rcases i with _ | i
    · norm_num [q0, g]
    · rw [take_of_length_le (by simp), q16]
      have e0 : g [1] = 2 - cc := by simp [g]; ring
      have e1 : g [2] = 3 - cc := by simp [g]; ring
      have e2 : g [0, 3] = 5 - 2 * cc := by simp [g]; ring
      have e3 : g [0, 4] = 6 - 2 * cc := by simp [g]; ring
      have e4 : g [0, 2, 3] = 8 - 3 * cc := by simp [g]; ring
      interval_cases x
      · rw [show q1 0 = [1] from rfl, e0]; constructor <;> linarith
      · rw [show q1 1 = [2] from rfl, e1]; constructor <;> linarith
      · rw [show q1 2 = [0, 3] from rfl, e2]; constructor <;> linarith
      · rw [show q1 3 = [0, 4] from rfl, e3]; constructor <;> linarith
      · rw [show q1 4 = [0, 2, 3] from rfl, e4]; constructor <;> linarith
  | succ J ih =>
    intro x hx i hi
    rw [Function.iterate_succ_apply'] at hi ⊢
    have hv : q3 (q0^[J] [x]) := q10 J _ (q13 hx)
    obtain ⟨q, r, hq, he, hr⟩ := q14 (q0^[J] [x]) i hi
    have hvq : q3 ((q0^[J] [x]).take q) := fun y hy => hv y (mem_of_mem_take hy)
    rw [he, q22, q8, q75 _ hvq]
    obtain ⟨h1, h2⟩ := ih x hx q hq
    have hd : -0.8543 ≤ g (q0 ((q1 ((q0^[J] [x]).getD q 0)).take r)) ∧
        g (q0 ((q1 ((q0^[J] [x]).getD q 0)).take r)) ≤ 0 := by
      rcases hr with hr | ⟨hq', hr'⟩
      · subst hr
        norm_num [q0, g]
      · rcases q26 _ (q34 hv hq') r hr' with e | e | e <;> rw [e]
        · norm_num [q0, g]
        · rw [show q0 [0] = [1] from rfl, show g [1] = 2 - cc by simp [g]; ring]
          constructor <;> linarith
        · rw [show q0 [0, 2] = [1, 0, 3] from rfl, show g [1, 0, 3] = 7 - 3 * cc by simp [g]; ring]
          constructor <;> linarith
    have k1 : 0 ≤ (q48 - 1) * (g (q0 ((q0^[J] [x]).take q)) + 1.4) :=
      mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (q48 - 1) * (0.87 - g (q0 ((q0^[J] [x]).take q))) :=
      mul_nonneg (by linarith) (by linarith)
    obtain ⟨hd1, hd2⟩ := hd
    constructor <;> nlinarith

/-- On every prefix of q0^(J+1)(x), -3.0181 <= g <= 0.87. -/
lemma q51 (J x : ℕ) (hx : x ≤ 4) (i : ℕ) (hi : i ≤ (q0^[J + 1] [x]).length) :
    -3.0181 ≤ g ((q0^[J + 1] [x]).take i) ∧ g ((q0^[J + 1] [x]).take i) ≤ 0.87 := by
  obtain ⟨hc1, hc2⟩ := q4
  rw [Function.iterate_succ_apply'] at hi ⊢
  have hv : q3 (q0^[J] [x]) := q10 J _ (q13 hx)
  obtain ⟨q, r, hq, he, hr⟩ := q14 (q0^[J] [x]) i hi
  rw [he, q8]
  obtain ⟨h1, h2⟩ := q85 J x hx q hq
  have hd : -1.6181 ≤ g ((q1 ((q0^[J] [x]).getD q 0)).take r) ∧
      g ((q1 ((q0^[J] [x]).getD q 0)).take r) ≤ 0 := by
    rcases hr with hr | ⟨hq', hr'⟩
    · subst hr
      norm_num [g]
    · rcases q26 _ (q34 hv hq') r hr' with e | e | e <;> rw [e]
      · norm_num [g]
      · rw [show g [0] = 1 - cc by simp [g]]
        constructor <;> linarith
      · rw [show g [0, 2] = 4 - 2 * cc by simp [g]; ring]
        constructor <;> linarith
  obtain ⟨hd1, hd2⟩ := hd
  constructor <;> linarith

/-! ### The deviation at the 1s -/

lemma q81 (s : List ℕ) : gL (q2 s) = g s := by
  induction s with
  | nil => simp [gL, g, q2]
  | cons k s ih => rw [q6, q27, q63, ih, show k :: s = [k] ++ s from rfl, q8]

lemma q41 (k : ℕ) : q15 (k + 1) = 0 :: q15 k := by
  simp [q15, replicate_succ]

lemma q72 (k : ℕ) : ∀ N, N < k + 2 → (q15 k).getD N 0 = if N = k then 1 else 0 := by
  induction k with
  | zero =>
    intro N hN
    interval_cases N <;> rfl
  | succ k ih =>
    intro N hN
    rw [q41]
    rcases N with _ | N
    · simp
    · rw [getD_cons_succ, ih N (by omega)]
      simp

lemma q71 (k : ℕ) : (q15 k).take (k + 1) ++ [0] = q15 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [q41, take_succ_cons, cons_append, ih]

/-- A prefix of the word of a token list that ends with a letter 1, followed by a letter 0, is
the word of a prefix of the token list. -/
lemma q29 : ∀ (S : List ℕ) (N : ℕ), N < (q2 S).length → (q2 S).getD N 0 = 1 →
    ∃ q ≤ S.length, (q2 S).take (N + 1) ++ [0] = q2 (S.take q)
  | [], N, hN, _ => by simp [q2] at hN
  | k :: S, N, hN, h1 => by
    have hk : (q15 k).length = k + 2 := by simp [q15]
    rw [q6] at hN h1 ⊢
    rw [length_append, hk] at hN
    rcases lt_or_ge N (k + 2) with h | h
    · rw [getD_append _ _ _ _ (by omega), q72 k N h] at h1
      have hNk : N = k := by
        by_contra hne
        rw [if_neg hne] at h1
        exact absurd h1 (by norm_num)
      subst hNk
      refine ⟨1, by simp, ?_⟩
      rw [take_append_of_le_length (by omega), q71]
      simp [q2]
    · rw [getD_append_right _ _ _ _ (by omega), hk] at h1
      obtain ⟨q, hq, he⟩ := q29 S (N - (k + 2)) (by omega) h1
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [take_append, take_of_length_le (by omega), hk,
        show N + 1 - (k + 2) = N - (k + 2) + 1 by omega, append_assoc, he]
      simp [q6]

/-- At the n-th 1, -4.0181 <= D <= -0.13. -/
lemma q46 (n : ℕ) : -4.0181 ≤ D (a n) ∧ D (a n) ≤ -0.13 := by
  have hinf := q11
  have hWt : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.nth (fun i => W i = 1) (n - 1) := ⟨_, rfl⟩
  rw [← ht] at hWt ha
  rw [ha]
  have hlen : t + 2 ≤ (Q (t + 1)).length := by have := q24 (t + 1); omega
  have hWq : (q2 (q0^[3 * (t + 1)] [2])).getD t 0 = 1 := by
    have := q68 (t + 1) t (by omega)
    rw [hWt] at this
    exact this.symm
  have hlen' : t < (q2 (q0^[3 * (t + 1)] [2])).length := by unfold Q at hlen; omega
  obtain ⟨q, hq, he⟩ := q29 _ t hlen' hWq
  have hD : D (t + 1) = gL ((Q (t + 1)).take (t + 1)) := by
    obtain ⟨h1, h2⟩ := q20 (t + 1) (t + 1) (by omega)
    simp [D, gL, h1, h2]
  have hg : gL ((Q (t + 1)).take (t + 1)) = g ((q0^[3 * (t + 1)] [2]).take q) - 1 := by
    have h := congrArg gL he
    rw [q27, q81] at h
    have h0 : gL [0] = 1 := by simp [gL]
    unfold Q
    linarith
  have hw := q51 (3 * t + 2) 2 (by norm_num) q
    (by rw [show 3 * t + 2 + 1 = 3 * (t + 1) by ring]; exact hq)
  rw [show 3 * t + 2 + 1 = 3 * (t + 1) by ring] at hw
  rw [hD, hg]
  obtain ⟨hw1, hw2⟩ := hw
  constructor <;> linarith

/-! ### The first letters -/

/-- A linear scan of a word, checking 26181 (z + 1) < 10000 (t + 1) at each letter 1. -/
def q65 : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 1 then decide (26181 * (z + 1) < 10000 * (t + 1)) && q65 l (t + 1) (z + 1)
    else q65 l (t + 1) z

lemma q77 : ∀ (L : List ℕ) (t z : ℕ), q65 L t z = true →
    ∀ i < L.length, L.getD i 0 = 1 →
      26181 * (z + (L.take (i + 1)).count 1) < 10000 * (t + i + 1) := by
  intro L
  induction L with
  | nil =>
    intro t z _ i hi
    simp at hi
  | cons x l ih =>
    intro t z h i hi hx
    by_cases h1 : x = 1
    · subst h1
      have h' : 26181 * (z + 1) < 10000 * (t + 1) ∧ q65 l (t + 1) (z + 1) = true := by
        simpa [q65] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (z + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((1 :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 + 1 := by
          simp [take_succ_cons, count_cons]
        rw [e]
        omega
    · have h' : q65 l (t + 1) z = true := by simpa [q65, h1] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h1
      · have := ih (t + 1) z h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 := by
          simp [take_succ_cons, count_cons, h1]
        rw [e]
        omega

lemma q28 : (Q 2).length = 76 := by decide +kernel

lemma q76 : q65 (Q 2) 0 0 = true := by decide +kernel

lemma q83 : (Q 2).count 1 = 21 := by decide +kernel

lemma q54 (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 76) : m1 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q39
  obtain ⟨hO, -⟩ := q66 n hn
  have hinf := q11
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.nth (fun i => W i = 1) (n - 1) := ⟨_, rfl⟩
  rw [← ht] at hWp ha'
  have hlen := q28
  have hW : (Q 2).getD t 0 = 1 := by rw [← q68 2 t (by omega)]; exact hWp
  have hc := q77 (Q 2) 0 0 q76 t (by omega) hW
  have hO' : ((Q 2).take (t + 1)).count 1 = n := by
    rw [← (q20 2 (t + 1) (by omega)).2, ← ha', hO]
  rw [hO'] at hc
  simp only [zero_add] at hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (26181 : ℝ) * n < 10000 * (a n) := by
    rw [ha']
    exact_mod_cast hc
  have h1 : 2.6181 < (a n : ℝ) / n := by
    rw [lt_div_iff₀ hnpos]
    linarith
  linarith

lemma q55 (n : ℕ) (hn : 1 ≤ n) (ha : 76 < a n) : m1 - (a n : ℝ) / n < 1 := by
  have hinf := q11
  have hOp : O (Nat.nth (fun i => W i = 1) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
  have hO76 : O 76 = 21 := by
    rw [(q20 2 76 (by rw [q28])).2, ← q28, take_length, q83]
  have hmono : O 76 ≤ O (Nat.nth (fun i => W i = 1) (n - 1)) :=
    Nat.count_monotone _ (by omega)
  have hn22 : 22 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn22' : (22 : ℝ) ≤ n := by exact_mod_cast hn22
  have hdev := q59 n hn
  have hD := q46 n
  have e : m1 - (a n : ℝ) / n = -D (a n) / n := by
    field_simp
    linarith
  rw [e, div_lt_one hnpos]
  linarith [hD.1]

/-- Kimberling's conjecture: a(n)/n tends to a number m = 3.61..., and 0 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (3.61 ≤ m ∧ m < 3.62) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → 0 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q39
  refine ⟨m1, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => 4.0181 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 4.0181
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdev := q59 n hn
    obtain ⟨hD1, hD2⟩ := q46 n
    have e : (a n : ℝ) / n - m1 = D (a n) / n := by
      field_simp
      linarith
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hnpos]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  · intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdev := q59 n hn
    obtain ⟨hD1, hD2⟩ := q46 n
    have e : m1 - (a n : ℝ) / n = -D (a n) / n := by
      field_simp
      linarith
    constructor
    · rw [e]
      exact div_pos (by linarith) hnpos
    · rcases le_or_gt (a n) 76 with h | h
      · exact q54 n hn h
      · exact q55 n hn h

end OMA.S_oeis_a288218

theorem OMA.solution : type_of% @OMA.S_oeis_a288218.main :=
  OMA.S_oeis_a288218.conjecture
