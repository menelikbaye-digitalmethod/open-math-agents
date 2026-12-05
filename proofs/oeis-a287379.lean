import OMAStatements.S_oeis_a287379

namespace OMA.S_oeis_a287379

open Filter Topology





/-! ### The word A288372 -/

/-- One pass of StringReplace with the rules 00 -> 0001 and 1 -> 01, the mapping of A288372. -/
def q0 : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 0 :: 1 :: q0 l
  | 1 :: l => 0 :: 1 :: q0 l
  | x :: l => x :: q0 l
  | [] => []

/-- The iterates of the mapping of A288372, starting with 00. -/
def q1 : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => q0 (q1 n)

/-- A288372 (0-indexed), letter i read off iterate i + 1. -/
def q2 (i : ℕ) : ℕ := (q1 (i + 1)).getD i 0

/-! ### One pass of the mapping of A288372 -/

/-- Induction along the cases of `step` and `q0`. -/
theorem q3 {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h1 : ∀ l, P l → P (1 :: l)) (hz : P [0])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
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
      · simp only [List.length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · exact h1 l (ih l (by omega))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

/-- The rule 1 -> 01 reads its letter alone, so the pass restarts after every letter 1. -/
lemma q4 (u : List ℕ) : ∀ w, q0 (u ++ 1 :: w) = q0 (u ++ [1]) ++ q0 w := by
  refine q3 (P := fun u => ∀ w, q0 (u ++ 1 :: w) = q0 (u ++ [1]) ++ q0 w)
    ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 0 :: 0 :: 0 :: 1 :: q0 (l ++ 1 :: w) = 0 :: 0 :: 0 :: 1 :: q0 (l ++ [1]) ++ q0 w
    rw [ih]
    rfl
  · intro l ih w
    show 0 :: 1 :: q0 (l ++ 1 :: w) = 0 :: 1 :: q0 (l ++ [1]) ++ q0 w
    rw [ih]
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: q0 ((y + 1) :: l ++ 1 :: w) = 0 :: q0 ((y + 1) :: l ++ [1]) ++ q0 w
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: q0 (l ++ 1 :: w) = (x + 2) :: q0 (l ++ [1]) ++ q0 w
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token k is the word 0^k 1. -/
def q5 (k : ℕ) : List ℕ := List.replicate k 0 ++ [1]

/-- The word of a list of tokens. -/
def q6 (s : List ℕ) : List ℕ := s.flatMap q5

/-- The images of the tokens: 01 -> 001, 001 -> 0001.01, 0001 -> 0001.001. -/
def q7 : ℕ → List ℕ
  | 1 => [2]
  | 2 => [3, 1]
  | _ => [3, 2]

/-- The token morphism. -/
def q8 (s : List ℕ) : List ℕ := s.flatMap q7

/-- All tokens are 1, 2 or 3. -/
def q9 (s : List ℕ) : Prop := ∀ k ∈ s, 1 ≤ k ∧ k ≤ 3

lemma q10 (k : ℕ) (s : List ℕ) : q6 (k :: s) = q5 k ++ q6 s := by
  simp [q6]

lemma q11 (u v : List ℕ) : q6 (u ++ v) = q6 u ++ q6 v := by
  simp [q6]

lemma q12 (k : ℕ) (s : List ℕ) : q8 (k :: s) = q7 k ++ q8 s := by
  simp [q8]

lemma q13 (u v : List ℕ) : q8 (u ++ v) = q8 u ++ q8 v := by
  simp [q8]

lemma q14 (k : ℕ) : q8 [k] = q7 k := by
  simp [q8]

lemma q15 (k : ℕ) : q9 (q7 k) := by
  intro x hx
  rcases k with _ | _ | _ | k <;> simp [q7] at hx <;> omega

lemma q16 (s : List ℕ) : q9 (q8 s) := by
  intro x hx
  simp only [q8, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact q15 k x hk

lemma q17 {k : ℕ} {s : List ℕ} (h : q9 (k :: s)) : (1 ≤ k ∧ k ≤ 3) ∧ q9 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma q18 (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) : q0 (q5 k) = q6 (q7 k) := by
  obtain ⟨h1, h3⟩ := hk
  interval_cases k <;> rfl

lemma q19 (s : List ℕ) (hs : q9 s) : q0 (q6 s) = q6 (q8 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q17 hs
    rw [q10, q12, q11, q5, List.append_assoc,
      show [1] ++ q6 s = 1 :: q6 s from rfl, q4, ← q5, q18 k hk, ih hs']

lemma q20 (n : ℕ) (u v : List ℕ) : q8^[n] (u ++ v) = q8^[n] u ++ q8^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, q13, ih]

lemma q21 (n : ℕ) (s : List ℕ) (hs : q9 s) : q9 (q8^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact q16 _

lemma q22 : q9 [3] := by
  intro x hx
  simp at hx
  omega

lemma q23 (n : ℕ) : q1 (n + 1) = q6 (q8^[n] [3]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show q1 (n + 1 + 1) = q0 (q1 (n + 1)) from rfl, ih,
      q19 _ (q21 n _ q22), Function.iterate_succ_apply']

/-! ### The fixed point -/

lemma q24 (n : ℕ) : q8^[n + 1] [3] = q8^[n] [3] ++ q8^[n] [2] := by
  rw [Function.iterate_succ_apply, q14, show q7 3 = [3] ++ [2] from rfl, q20]

lemma q25 (n : ℕ) : q1 n <+: q1 (n + 1) := by
  cases n with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ n =>
    rw [q23 n, q23 (n + 1), q24, q11]
    exact List.prefix_append _ _

lemma q26 {m n : ℕ} (h : m ≤ n) : q1 m <+: q1 n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (q25 n)

lemma q27 (s : List ℕ) (hs : s ≠ []) : 1 ≤ (q6 s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q10, List.length_append]
    simp [q5]
    omega

lemma q28 (k : ℕ) : q7 k ≠ [] := by
  rcases k with _ | _ | _ | k <;> simp [q7]

lemma q29 (s : List ℕ) (hs : s ≠ []) : q8 s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q12]
    intro h
    exact q28 k (List.append_eq_nil_iff.mp h).1

lemma q30 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : q8^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (q29 s hs)

lemma q31 (n : ℕ) : q8^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma q32 (n : ℕ) : n + 2 ≤ (q1 n).length := by
  induction n with
  | zero => simp [q1]
  | succ n ih =>
    cases n with
    | zero => simp [q1, q0]
    | succ n =>
      rw [q23 (n + 1), q24, q11, List.length_append, ← q23 n]
      have := q27 (q8^[n] [2]) (q30 n [2] (by simp))
      omega

lemma q33 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma q34 (m i : ℕ) (hi : i < (q1 m).length) : q2 i = (q1 m).getD i 0 := by
  unfold q2
  rcases le_total (i + 1) m with h | h
  · exact q33 (q26 h) (by have := q32 (i + 1); omega)
  · exact (q33 (q26 h) hi).symm

/-! ### The Perron root -/

lemma q35 : ∃ x : ℝ, 1.8019 ≤ x ∧ x ≤ 1.802 ∧ x ^ 3 - x ^ 2 - 2 * x + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) (Set.Icc 1.8019 1.802) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.8019 : ℝ) ≤ 1.802 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) 1.8019)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) 1.802) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, 2 cos(pi/7) = 1.80193... -/
noncomputable def lam : ℝ := Classical.choose q35

lemma q36 : 1.8019 ≤ lam ∧ lam ≤ 1.802 ∧ lam ^ 3 - lam ^ 2 - 2 * lam + 1 = 0 :=
  Classical.choose_spec q35

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := lam ^ 2 - 1

lemma q37 : 2.24684 ≤ cc ∧ cc ≤ 2.24721 := by
  obtain ⟨h1, h2, -⟩ := q36
  unfold cc
  constructor <;> nlinarith

/-! ### Deviation and weight of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

lemma q38 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, List.sum_append, List.length_append]
  push_cast
  ring

lemma q39 (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma q40 (s : List ℕ) (hs : q9 s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 ∧
      s.length = s.count 1 + s.count 2 + s.count 3 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q17 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [List.count_cons] <;> omega

lemma q41 (s : List ℕ) (hs : q9 s) :
    (q8 s).count 1 = s.count 2 ∧ (q8 s).count 2 = s.count 1 + s.count 3 ∧
      (q8 s).count 3 = s.count 2 + s.count 3 := by
  induction s with
  | nil => simp [q8]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q17 hs
    obtain ⟨h1, h2, h3⟩ := ih hs'
    rw [q12, List.count_append, List.count_append, List.count_append]
    interval_cases k <;> simp [q7, List.count_cons] <;> omega

lemma q42 (s : List ℕ) (hs : q9 s) :
    g s = (1 - cc) * (s.count 1 : ℝ) + (2 - cc) * (s.count 2 : ℝ) + (3 - cc) * (s.count 3 : ℝ) := by
  obtain ⟨h1, h2⟩ := q40 s hs
  unfold g
  rw [h1, h2]
  push_cast
  ring

/-- The deviation satisfies the recurrence of the two other eigenvalues. -/
lemma q43 (s : List ℕ) (hs : q9 s) :
    g (q8 (q8 s)) = (1 - lam) * g (q8 s) + g s / lam := by
  obtain ⟨hl1, -, hp⟩ := q36
  have hl : 0 < lam := by linarith
  have hv := q16 s
  obtain ⟨a1, a2, a3⟩ := q41 s hs
  obtain ⟨b1, b2, b3⟩ := q41 (q8 s) hv
  have key : g (q8 (q8 s)) * lam = (1 - lam) * g (q8 s) * lam + g s := by
    rw [q42 _ (q16 _), q42 _ hv, q42 _ hs, b1, b2, b3, a1, a2, a3]
    unfold cc
    push_cast
    linear_combination ((s.count 1 : ℝ) * (-lam - 2) + (s.count 2 : ℝ) * (-2 * lam - 3) +
      (s.count 3 : ℝ) * (-2 * lam - 4)) * hp
  have hl0 : lam ≠ 0 := ne_of_gt hl
  field_simp
  linear_combination key

lemma q44 : ∀ j, ∀ x, 1 ≤ x → x ≤ 3 →
    |g (q8^[j] [x])| ≤ 1.25 * 1.25 ^ j ∧ |g (q8^[j + 1] [x])| ≤ 1.25 * 1.25 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := q36
  obtain ⟨hc1, hc2⟩ := q37
  intro j
  induction j with
  | zero =>
    intro x hx1 hx3
    simp only [Function.iterate_zero, id, pow_zero, mul_one, zero_add, pow_one,
      Function.iterate_one, q14]
    interval_cases x <;> simp only [q7, q39] <;>
      (try rw [show ([3, 1] : List ℕ) = [3] ++ [1] from rfl, q38, q39, q39]) <;>
      (try rw [show ([3, 2] : List ℕ) = [3] ++ [2] from rfl, q38, q39, q39]) <;>
      (try rw [q39]) <;> norm_num <;> rw [abs_le, abs_le] <;> constructor <;>
      constructor <;> linarith
  | succ j ih =>
    intro x hx1 hx3
    refine ⟨(ih x hx1 hx3).2, ?_⟩
    have hv : q9 (q8^[j] [x]) := q21 j _ (by intro y hy; simp at hy; omega)
    have e : q8^[j + 1 + 1] [x] = q8 (q8 (q8^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : q8^[j + 1] [x] = q8 (q8^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, q43 _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx1 hx3
    have hl : 0 < lam := by linarith
    have hp : 0 ≤ (1.25 : ℝ) ^ j := by positivity
    have hA : (lam - 1) * |g (q8^[j + 1] [x])| ≤ (lam - 1) * (1.25 * 1.25 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : |g (q8^[j] [x])| / lam ≤ (1.25 * 1.25 ^ j) / lam :=
      div_le_div_of_nonneg_right h0 hl.le
    have hinv : (1.25 * 1.25 ^ j) / lam ≤ 0.555 * (1.25 * 1.25 ^ j) := by
      rw [div_le_iff₀ hl]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hl1)]
    have e1 : (1.25 : ℝ) ^ (j + 1) = 1.25 ^ j * 1.25 := pow_succ _ _
    have e2 : (1.25 : ℝ) ^ (j + 1 + 1) = 1.25 ^ j * 1.25 * 1.25 := by rw [pow_succ, pow_succ]
    have hC : (lam - 1) * (1.25 * 1.25 ^ (j + 1)) ≤ 0.802 * (1.25 * 1.25 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - lam) * g (q8^[j + 1] [x]) + g (q8^[j] [x]) / lam|
        ≤ |(1 - lam) * g (q8^[j + 1] [x])| + |g (q8^[j] [x]) / lam| := abs_add_le _ _
      _ = (lam - 1) * |g (q8^[j + 1] [x])| + |g (q8^[j] [x])| / lam := by
          rw [abs_mul, abs_div, abs_of_pos hl, abs_of_neg (by linarith : 1 - lam < 0), neg_sub]
      _ ≤ 1.25 * 1.25 ^ (j + 1 + 1) := by
          linarith [hA, hB, hinv, hC, e1, e2, hp]

/-! ### Prefixes of token lists -/

lemma q45 (j : ℕ) : ∀ u v, q8^[j] (u ++ v) = q8^[j] u ++ q8^[j] v :=
  q20 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma q46 (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, 1 ≤ y → y ≤ 3 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, q9 ys → ∀ i ≤ (T ys).length,
      ∃ q ≤ ys.length, |g ((T ys).take i) - g (T (ys.take q))| ≤ b := by
  have hnil : T [] = [] := by
    have h := hT [] []
    simp only [List.append_nil] at h
    have hl := congrArg List.length h
    rw [List.length_append] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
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
    obtain ⟨⟨hy1, hy3⟩, hv'⟩ := q17 hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h, List.take_zero, hnil]
      simpa [g] using hb y hy1 hy3 i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q38,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, q38]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

lemma q47 (J : ℕ) (u : List ℕ) (hu : q9 u) (hl : u.length ≤ 2) :
    |g (q8^[J] u)| ≤ 2 * (1.25 * 1.25 ^ J) := by
  have hp : 0 ≤ (1.25 : ℝ) ^ J := by positivity
  rcases u with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, u⟩⟩⟩
  · rw [q31]
    simp [g]
    positivity
  · obtain ⟨⟨h1, h3⟩, -⟩ := q17 hu
    have := (q44 J y1 h1 h3).1
    linarith
  · obtain ⟨⟨h1, h3⟩, hv2⟩ := q17 hu
    obtain ⟨⟨h1', h3'⟩, -⟩ := q17 hv2
    rw [show [y1, y2] = [y1] ++ [y2] from rfl, q20, q38]
    have a1 := (q44 J y1 h1 h3).1
    have a2 := (q44 J y2 h1' h3').1
    calc |g (q8^[J] [y1]) + g (q8^[J] [y2])| ≤ |g (q8^[J] [y1])| + |g (q8^[J] [y2])| :=
          abs_add_le _ _
      _ ≤ 2 * (1.25 * 1.25 ^ J) := by linarith
  · simp at hl

/-- |g| over the prefixes of q8^J(x). -/
lemma q48 (J : ℕ) : ∀ x, 1 ≤ x → x ≤ 3 → ∀ i ≤ (q8^[J] [x]).length,
    |g ((q8^[J] [x]).take i)| ≤ 10 * 1.25 ^ J := by
  obtain ⟨hc1, hc2⟩ := q37
  induction J with
  | zero =>
    intro x hx1 hx3 i hi
    simp only [Function.iterate_zero, id, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [List.take_succ_cons, List.take_zero, q39]
      rw [abs_le]
      interval_cases x <;> norm_num <;> constructor <;> linarith
  | succ J ih =>
    intro x hx1 hx3 i hi
    have hp : 0 ≤ (1.25 : ℝ) ^ J := by positivity
    have e : q8^[J + 1] [x] = q8^[J] (q7 x) := by
      rw [Function.iterate_succ_apply, q14]
    rw [e] at hi ⊢
    obtain ⟨q, hq, hq'⟩ := q46 (q8^[J]) (q45 J) _ (by positivity) ih (q7 x)
      (q15 x) i hi
    have hlen : (q7 x).length ≤ 2 := by
      rcases x with _ | _ | _ | x <;> simp [q7]
    have hvq : q9 ((q7 x).take q) := by
      intro y hy
      exact q15 x y (List.mem_of_mem_take hy)
    have hfirst : |g (q8^[J] ((q7 x).take q))| ≤ 2 * (1.25 * 1.25 ^ J) :=
      q47 J _ hvq (by rw [List.length_take]; omega)
    have htri : |g ((q8^[J] (q7 x)).take i)| ≤ |g (q8^[J] ((q7 x).take q))| + 10 * 1.25 ^ J := by
      have := abs_sub_abs_le_abs_sub (g ((q8^[J] (q7 x)).take i)) (g (q8^[J] ((q7 x).take q)))
      linarith
    rw [pow_succ]
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma q49 (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

lemma q50 (k : ℕ) : gL (q5 k) = g [k] := by
  simp [gL, g, q5, List.count_replicate]

lemma q51 (s : List ℕ) : gL (q6 s) = g s := by
  induction s with
  | nil => simp [gL, g, q6]
  | cons k s ih =>
    rw [q10, q49, q50, ih, show k :: s = [k] ++ s from rfl, q38]

lemma q52 (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) (r : ℕ) : |gL ((q5 k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := q37
  rcases le_or_gt r k with h | h
  · have e : (q5 k).take r = List.replicate r 0 := by
      rw [q5, List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left h]
    have hg : gL (List.replicate r 0) = r := by
      simp [gL, List.count_replicate]
    rw [e, hg, abs_le]
    have : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
    constructor <;> linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · rw [List.take_of_length_le (by simp [q5]; omega), q50, q39]
    obtain ⟨h1, h3⟩ := hk
    have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have h3' : (k : ℝ) ≤ 3 := by exact_mod_cast h3
    rw [abs_le]
    constructor <;> linarith

lemma q53 : ∀ S : List ℕ, q9 S → ∀ t ≤ (q6 S).length,
    ∃ i ≤ S.length, |gL ((q6 S).take t) - g (S.take i)| ≤ 3 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [q6] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := q17 hv
    rw [q10] at ht ⊢
    rw [List.length_append] at ht
    rcases le_or_gt t (q5 k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g] using q52 k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (q5 k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q49, q50,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, q38]
      have : g [k] + gL ((q6 S).take (t - (q5 k).length)) - (g [k] + g (S.take i)) =
          gL ((q6 S).take (t - (q5 k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

/-- Over the prefixes of iterate J + 1, |g| <= 10 1.25^J + 3. -/
lemma q54 (J N : ℕ) (hN : N ≤ (q1 (J + 1)).length) :
    |gL ((q1 (J + 1)).take N)| ≤ 10 * 1.25 ^ J + 3 := by
  rw [q23 J] at hN ⊢
  obtain ⟨i, hi, hi'⟩ := q53 _ (q21 J _ q22) N hN
  have h := q48 J 3 (by norm_num) (by norm_num) i hi
  have := abs_sub_abs_le_abs_sub (gL ((q6 (q8^[J] [3])).take N)) (g ((q8^[J] [3]).take i))
  linarith

/-! ### The length of the iterates -/

/-- The weight of a token: lam - 1, lam (lam - 1), lam for the tokens 1, 2, 3. -/
noncomputable def wt (k : ℕ) : ℝ := if k = 1 then lam - 1 else if k = 2 then lam * (lam - 1) else lam

/-- The weight of a token list; q8 multiplies it by lam. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma q55 (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma q56 (s : List ℕ) (hs : q9 s) : Phi (q8 s) = lam * Phi s := by
  obtain ⟨-, -, hp⟩ := q36
  induction s with
  | nil => simp [Phi, q8]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q17 hs
    rw [q12, q55, ih hs', show k :: s = [k] ++ s from rfl, q55, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, q7, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hp | linear_combination hp

lemma q57 (J : ℕ) : Phi (q8^[J] [3]) = lam ^ (J + 1) := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', q56 _ (q21 J _ q22), ih, pow_succ]
    ring

lemma q58 (s : List ℕ) (hs : q9 s) : 5 / 3 * Phi s ≤ ((q6 s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := q36
  induction s with
  | nil => simp [Phi, q6]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q17 hs
    rw [q10, List.length_append, show k :: s = [k] ++ s from rfl, q55]
    push_cast
    have := ih hs'
    have hk : 5 / 3 * Phi [k] ≤ ((q5 k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, q5] <;> norm_num <;> nlinarith
    linarith

lemma q59 (J : ℕ) : 5 / 3 * lam ^ (J + 1) ≤ ((q1 (J + 1)).length : ℝ) := by
  rw [q23 J, ← q57 J]
  exact q58 _ (q21 J _ q22)

lemma q60 {m n : ℕ} (h : m ≤ n) : (q1 m).length ≤ (q1 n).length :=
  (q26 h).length_le

/-! ### Counting along the fixed point -/

lemma q61 (n : ℕ) : ∀ x ∈ q1 n, x ≤ 1 := by
  intro x hx
  cases n with
  | zero => simp [q1] at hx; omega
  | succ n =>
    rw [q23] at hx
    simp only [q6, List.mem_flatMap, q5, List.mem_append, List.mem_replicate,
      List.mem_singleton] at hx
    obtain ⟨k, -, hk⟩ := hx
    omega

lemma q62 (i : ℕ) : q2 i ≤ 1 := by
  have hi : i < (q1 (i + 1)).length := by have := q32 (i + 1); omega
  rw [q34 (i + 1) i hi, List.getD_eq_getElem _ _ hi]
  exact q61 _ _ (List.getElem_mem hi)

/-- ZB(N): the number of letters 0 among the first N letters of q2. -/
noncomputable def ZB (N : ℕ) : ℕ := Nat.count (fun i => q2 i = 0) N

/-- OB(N): the number of letters 1 among the first N letters of q2. -/
noncomputable def OB (N : ℕ) : ℕ := Nat.count (fun i => q2 i = 1) N

lemma q63 (N : ℕ) : ZB (N + 1) = ZB N + if q2 N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q64 (N : ℕ) : OB (N + 1) = OB N + if q2 N = 1 then 1 else 0 := Nat.count_succ _ _

lemma q65 (m N : ℕ) (hN : N ≤ (q1 m).length) :
    ZB N = ((q1 m).take N).count 0 ∧ OB N = ((q1 m).take N).count 1 := by
  induction N with
  | zero => simp [ZB, OB]
  | succ N ih =>
    have hN' : N < (q1 m).length := by omega
    have hW : q2 N = (q1 m)[N] := by rw [q34 m N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [q63, q64, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- DB(N) = ZB(N) - c OB(N) is the deviation over the first N letters of q2. -/
noncomputable def DB (N : ℕ) : ℝ := (ZB N : ℝ) - cc * (OB N : ℝ)

lemma q66 (m N : ℕ) (hN : N ≤ (q1 m).length) : DB N = gL ((q1 m).take N) := by
  obtain ⟨h1, h2⟩ := q65 m N hN
  simp [DB, gL, h1, h2]

lemma q67 (N : ℕ) : OB N + ZB N = N := by
  induction N with
  | zero => simp [OB, ZB]
  | succ N ih =>
    rw [q64, q63]
    have := q62 N
    split_ifs <;> omega

lemma q68 (J : ℕ) (hJ : 10 ≤ J) : 30 * 1.25 ^ J + 9 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := q36
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8019 : ℝ) ^ 10 ≤ lam ^ 10 := pow_le_pow_left₀ (by norm_num) hl1 10
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ lam ^ J := by positivity
    nlinarith

lemma q69 : (q1 10).length = 793 := by decide +kernel

/-- For N > 793 there is a level J >= 10 with (5/3) lam^J < N and |DB(N)| <= 10 1.25^J + 3. -/
lemma q70 (N : ℕ) (hN : 793 < N) :
    ∃ J, 10 ≤ J ∧ 5 / 3 * lam ^ J < (N : ℝ) ∧ |DB N| ≤ 10 * 1.25 ^ J + 3 := by
  have hex : ∃ J, N ≤ (q1 (J + 1)).length := ⟨N, by have := q32 (N + 1); omega⟩
  classical
  have hJN : N ≤ (q1 (Nat.find hex + 1)).length := Nat.find_spec hex
  have h9 := q69
  have hJ10 : 10 ≤ Nat.find hex := by
    by_contra h
    have := q60 (show Nat.find hex + 1 ≤ 10 by omega)
    omega
  have hmin : (q1 (Nat.find hex)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := q59 (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hlen
  refine ⟨Nat.find hex, hJ10, ?_, ?_⟩
  · have : ((q1 (Nat.find hex)).length : ℝ) < N := by exact_mod_cast hmin
    linarith
  · rw [q66 (Nat.find hex + 1) N hJN]
    exact q54 _ N hJN

/-- Over every prefix of q2 longer than 793 letters, |DB| < N / 5. -/
lemma q71 (N : ℕ) (hN : 793 < N) : |DB N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := q70 N hN
  have hp := q68 J hJ
  linarith

/-- |DB(N)|^2 <= 6084 N for every N >= 1. -/
lemma q72 (N : ℕ) (hN : 1 ≤ N) : DB N ^ 2 ≤ 6084 * N := by
  obtain ⟨hl1, hl2, -⟩ := q36
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases le_or_gt N 793 with h | h
  · have h9 := q69
    have hb : |gL ((q1 10).take N)| ≤ 10 * 1.25 ^ 9 + 3 :=
      q54 9 N (show N ≤ (q1 10).length by omega)
    rw [q66 10 N (by omega)]
    have h1 : |gL ((q1 10).take N)| ≤ 78 := by
      have : (10 : ℝ) * 1.25 ^ 9 + 3 ≤ 78 := by norm_num
      linarith
    have h2 : gL ((q1 10).take N) ^ 2 ≤ 78 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    clear hb h1 h9
    generalize gL ((q1 10).take N) = x at h2 ⊢
    nlinarith
  · obtain ⟨J, hJ, hNr, hD⟩ := q70 N h
    have hp : 0 ≤ (1.25 : ℝ) ^ J := by positivity
    have h1 : DB N ^ 2 ≤ (10 * 1.25 ^ J + 3) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h2 : ((1.25 : ℝ) ^ J) ^ 2 ≤ lam ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
    nlinarith [sq_nonneg ((1.25 : ℝ) ^ J - 1)]

/-! ### The word A287931 -/

/-- The rule 1 -> 10 reads its letter alone, so the pass restarts at every letter 1. -/
lemma q73 (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  refine q3 (P := fun u => ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w))
    ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 0 :: 0 :: 1 :: 0 :: step (l ++ 1 :: w) = 0 :: 0 :: 1 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro l ih w
    show 1 :: 0 :: step (l ++ 1 :: w) = 1 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: w) = 0 :: step ((y + 1) :: l) ++ step (1 :: w)
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: w) = (x + 2) :: step l ++ step (1 :: w)
    rw [ih]
    rfl

/-- The token k of A287931 is the word 1 0^k. -/
def q74 (k : ℕ) : List ℕ := 1 :: List.replicate k 0

/-- The word of a list of tokens 1 0^k. -/
def q75 (s : List ℕ) : List ℕ := s.flatMap q74

lemma q76 (k : ℕ) (s : List ℕ) : q75 (k :: s) = q74 k ++ q75 s := by
  simp [q75]

lemma q77 (u v : List ℕ) : q75 (u ++ v) = q75 u ++ q75 v := by
  simp [q75]

/-- A token list read with tokens 1 0^k and followed by a letter 1 is a letter 1 followed by the
list read with tokens 0^k 1. -/
lemma q78 (s : List ℕ) : q75 s ++ [1] = 1 :: q6 s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rw [q76, q10, List.append_assoc, ih]
    simp [q74, q5]

lemma q79 (u s : List ℕ) : step (u ++ q75 s) = step u ++ step (q75 s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show q75 [] = [] from rfl, List.append_nil, show step [] = [] from rfl, List.append_nil]
  · rw [q76, show q74 j ++ q75 s = 1 :: (List.replicate j 0 ++ q75 s) from rfl,
      q73]

/-- The passes over the tokens: 10 -> 100, 100 -> 1000.10, 1000 -> 1000.100. -/
lemma q80 (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) : step (q74 k) = q75 (q7 k) := by
  obtain ⟨h1, h3⟩ := hk
  interval_cases k <;> rfl

lemma q81 (s : List ℕ) (hs : q9 s) : step (q75 s) = q75 (q8 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q17 hs
    rw [q76, q12, q77, q79, q80 k hk, ih hs']

lemma q82 (n : ℕ) : ∃ t, q8^[n] [3] = 3 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨2 :: q8 t, by rw [Function.iterate_succ_apply', ht, q12]; rfl⟩

lemma q83 (n : ℕ) : (q8^[n + 1] [3]).tail = 2 :: q8 (q8^[n] [3]).tail := by
  obtain ⟨t, ht⟩ := q82 n
  rw [Function.iterate_succ_apply', ht, q12]
  rfl

lemma q84 (n : ℕ) : q9 (q8^[n] [3]).tail := fun x hx =>
  q21 n [3] q22 x (List.tail_subset _ hx)

/-- Iterate n + 1 is 0010 followed by the tokens 1 0^k of q8^n(3) without its first token. -/
lemma q85 (n : ℕ) : iter (n + 1) = [0, 0, 1, 0] ++ q75 (q8^[n] [3]).tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih, q79,
      q81 _ (q84 n), q83, q76]
    rfl

/-- Iterate n + 1 followed by a letter 1 is 00101 followed by iterate n + 1 of A288372 without
its first four letters 0001. -/
lemma q86 (n : ℕ) : iter (n + 1) ++ [1] = [0, 0, 1, 0, 1] ++ (q1 (n + 1)).drop 4 := by
  obtain ⟨t, ht⟩ := q82 n
  rw [q85, q23, ht, List.tail_cons, q10, List.append_assoc, q78]
  rfl

lemma q87 (n : ℕ) : 4 ≤ (q1 (n + 1)).length := by
  obtain ⟨t, ht⟩ := q82 n
  rw [q23, ht, q10, List.length_append]
  simp only [q5, List.length_append, List.length_replicate, List.length_singleton]
  omega

lemma q88 (n : ℕ) : (iter n).length = (q1 n).length := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := congrArg List.length (q86 n)
    have h4 := q87 n
    simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil] at h
    omega

lemma q89 (n : ℕ) : n + 2 ≤ (iter n).length := by
  rw [q88]
  exact q32 n

lemma q90 (n : ℕ) : iter n <+: iter (n + 1) := by
  cases n with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ n =>
    rw [q85 n, q85 (n + 1), q24,
      List.tail_append_of_ne_nil (q30 n [3] (by simp)), q77,
      ← List.append_assoc]
    exact List.prefix_append _ _

lemma q91 {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (q90 n)

lemma q92 (m i : ℕ) (hi : i < (iter m).length) : W i = (iter m).getD i 0 := by
  unfold W
  rcases le_total (i + 1) m with h | h
  · exact q33 (q91 h) (by have := q89 (i + 1); omega)
  · exact (q33 (q91 h) hi).symm

lemma q93 (l : List ℕ) (h : 4 ≤ l.length) (j : ℕ) :
    (l.drop 4).getD j 0 = l.getD (j + 4) 0 := by
  have ht : (l.take 4).length = 4 := by rw [List.length_take]; omega
  have e := List.getD_append_right (l.take 4) (l.drop 4) 0 (j + 4) (by omega)
  rw [List.take_append_drop, ht, Nat.add_sub_cancel] at e
  exact e.symm

/-- From letter 5 on (index 5, counted from 0), A287931 is A288372 moved by one place. -/
lemma q94 (i : ℕ) (hi : 4 ≤ i) : W (i + 1) = q2 i := by
  have hB := q32 (i + 1 + 1)
  have hlen : i + 1 < (iter (i + 1 + 1)).length := by rw [q88]; omega
  have e1 : W (i + 1) = (iter (i + 1 + 1) ++ [1]).getD (i + 1) 0 :=
    (List.getD_append _ _ _ _ hlen).symm
  have e2 : ([0, 0, 1, 0, 1] ++ (q1 (i + 1 + 1)).drop 4).getD (i + 1) 0 =
      ((q1 (i + 1 + 1)).drop 4).getD (i - 4) 0 := by
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    congr 1
  rw [e1, q86 (i + 1), e2, q93 (q1 (i + 1 + 1)) (by omega), Nat.sub_add_cancel hi,
    q34 (i + 1 + 1) i (by omega)]

lemma q95 (i : ℕ) : W i ≤ 1 := by
  rcases le_or_gt i 4 with h | h
  · interval_cases i <;> decide +kernel
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [q94 j (by omega)]
    exact q62 j

/-! ### Counting along A287931 -/

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma q96 (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q97 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma q98 (m N : ℕ) (hN : N ≤ (iter m).length) :
    Z N = ((iter m).take N).count 0 ∧ O N = ((iter m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (iter m).length := by omega
    have hW : W N = (iter m)[N] := by rw [q92 m N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [q96, q97, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma q99 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [q97, q96]
    have := q95 N
    split_ifs <;> omega

lemma q100 : Z 5 = ZB 4 ∧ O 5 = OB 4 + 1 := by
  constructor <;> decide +kernel

/-- From the prefix of length 5 on, W has as many letters 0 as A288372 has one letter earlier,
and one letter 1 more. -/
lemma q101 (M : ℕ) (hM : 4 ≤ M) : Z (M + 1) = ZB M ∧ O (M + 1) = OB M + 1 := by
  induction M, hM using Nat.le_induction with
  | base => exact q100
  | succ M hM ih =>
    rw [q96, q97, q63, q64, q94 M hM, ih.1, ih.2]
    constructor <;> ring

lemma q102 (M : ℕ) (hM : 4 ≤ M) : D (M + 1) = DB M - cc := by
  obtain ⟨h1, h2⟩ := q101 M hM
  unfold D DB
  rw [h1, h2]
  push_cast
  ring

lemma q103 (J : ℕ) (hJ : 10 ≤ J) : 30 * 1.25 ^ J + 18 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := q36
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8019 : ℝ) ^ 10 ≤ lam ^ 10 := pow_le_pow_left₀ (by norm_num) hl1 10
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ lam ^ J := by positivity
    nlinarith

/-- Over every prefix of W longer than 794 letters, |D| < N / 5. -/
lemma q104 (N : ℕ) (hN : 794 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨hc1, hc2⟩ := q37
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨J, hJ, hNr, hD⟩ := q70 M (by omega)
  have hp := q103 J hJ
  have hD' := abs_le.mp hD
  rw [q102 M (by omega), abs_lt]
  push_cast
  constructor <;> linarith [hD'.1, hD'.2]

/-- |D(N)|^2 <= 12180 N for every N >= 5. -/
lemma q105 (N : ℕ) (hN : 5 ≤ N) : D N ^ 2 ≤ 12180 * N := by
  obtain ⟨hc1, hc2⟩ := q37
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := q72 M (by omega)
  have hcc : cc ^ 2 ≤ 6 := by nlinarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  rw [q102 M (by omega)]
  push_cast
  nlinarith [sq_nonneg (DB M + cc)]

lemma q106 : (iter 11).length = 1431 := by decide +kernel

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = lam^2/(lam^2 - 1) = 1.44504... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma q107 : 1.4449 ≤ m0 ∧ m0 ≤ 1.4451 := by
  obtain ⟨hc1, hc2⟩ := q37
  have hc : 0 < cc := by linarith
  unfold m0
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · rw [div_le_iff₀ hc]
    linarith

lemma q108 : (setOf (fun i => W i = 0)).Infinite := by
  obtain ⟨hc1, hc2⟩ := q37
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, Z (B + 1 + j) = Z (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 0 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, q96, if_neg hno, ih, add_zero]
  have h := q104 (B + 1 + (4 * Z (B + 1) + 800)) (by omega)
  have hs := q99 (B + 1 + (4 * Z (B + 1) + 800))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_lt] at h
  obtain ⟨h1, -⟩ := h
  have hO : (O (B + 1 + (4 * Z (B + 1) + 800)) : ℝ) =
      ((B + 1 + (4 * Z (B + 1) + 800) : ℕ) : ℝ) - Z (B + 1) := by
    have : (O (B + 1 + (4 * Z (B + 1) + 800)) : ℝ) + Z (B + 1) =
        ((B + 1 + (4 * Z (B + 1) + 800) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hO] at h1
  generalize hz : (Z (B + 1) : ℝ) = z at h1
  have hz0 : 0 ≤ z := by rw [← hz]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (4 * Z (B + 1) + 800) : ℕ) : ℝ) = (B : ℝ) + 1 + (4 * z + 800) := by
    rw [← hz]; push_cast; ring
  rw [hz'] at h1
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_le_mul_of_nonneg_right hc1 hz0
  have hQ := mul_le_mul_of_nonneg_right hc1 hB0
  clear hconst hs hO hz hz' hB
  nlinarith [hP, hQ]

lemma q109 (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n ∧ O (a n) = a n - n := by
  have hinf := q108
  have hZp : Z (Nat.nth (fun i => W i = 0) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hZ1 : Z (a n) = n := by
    unfold a
    rw [q96, if_pos hWp, hZp]
    omega
  refine ⟨hZ1, ?_⟩
  have := q99 (a n)
  omega

/-- At the n-th 0, m n - a(n) = D/c. -/
lemma q110 (n : ℕ) (hn : 1 ≤ n) : m0 * n - a n = D (a n) / cc := by
  obtain ⟨hc1, -⟩ := q37
  have hc : cc ≠ 0 := by linarith
  obtain ⟨hZ, hO⟩ := q109 n hn
  have hle : n ≤ a n := by have := q99 (a n); omega
  unfold D m0
  rw [hZ, hO]
  push_cast [hle]
  field_simp
  ring

/-- A linear scan of a word, checking 10000 (t + 1) < 24449 Z(t + 1) at each letter 0. -/
def q111 : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 24449 * (z + 1)) && q111 l (t + 1) (z + 1)
    else q111 l (t + 1) z

lemma q112 : ∀ (L : List ℕ) (t z : ℕ), q111 L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 24449 * (z + (L.take (i + 1)).count 0) := by
  intro L
  induction L with
  | nil =>
    intro t z _ i hi
    simp at hi
  | cons x l ih =>
    intro t z h i hi hx
    by_cases h0 : x = 0
    · subst h0
      have h' : 10000 * (t + 1) < 24449 * (z + 1) ∧ q111 l (t + 1) (z + 1) = true := by
        simpa [q111] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (z + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((0 :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 + 1 := by
          simp [List.take_succ_cons, List.count_cons]
        rw [e]
        omega
    · have h' : q111 l (t + 1) z = true := by simpa [q111, h0] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h0
      · have := ih (t + 1) z h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 := by
          simp [List.take_succ_cons, List.count_cons, h0]
        rw [e]
        omega

lemma q113 : q111 (iter 11) 0 0 = true := by decide +kernel

lemma q114 : ∀ t < 1431, (iter 11).getD t 0 = 0 →
    10000 * (t + 1) < 24449 * ((iter 11).take (t + 1)).count 0 := by
  intro t ht hW
  have h := q112 (iter 11) 0 0 q113 t (by rw [q106]; exact ht) hW
  simpa using h

lemma q115 (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 794) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q107
  obtain ⟨hZ, hO⟩ := q109 n hn
  have hinf := q108
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 0) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 0) (n - 1) with ht
  have hlen := q106
  have hW : (iter 11).getD t 0 = 0 := by rw [← q92 11 t (by omega)]; exact hWp
  have hc := q114 t (by omega) hW
  have hZ' : ((iter 11).take (t + 1)).count 0 = n := by
    rw [← (q98 11 (t + 1) (by omega)).1, ← ha', hZ]
  rw [hZ'] at hc
  have hle : n ≤ a n := by have := q99 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 24449 * n := by
    rw [ha']
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.4449 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma q116 (n : ℕ) (hn : 1 ≤ n) (ha : 794 < a n) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := q37
  have hc : 0 < cc := by linarith
  have hD := q104 (a n) ha
  obtain ⟨hZ, hO⟩ := q109 n hn
  have hle : n ≤ a n := by have := q99 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdev := q110 n hn
  have hDdef : D (a n) = (n : ℝ) - cc * ((a n : ℝ) - n) := by
    unfold D
    rw [hZ, hO]
    push_cast [hle]
    ring
  rw [abs_lt, hDdef] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have e : m0 - (a n : ℝ) / n = (m0 * n - a n) / n := by field_simp
  rw [e, hdev, hDdef]
  have hA0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have hP : 2.24684 * (a n : ℝ) ≤ cc * a n := mul_le_mul_of_nonneg_right hc1 hA0
  have hQ1 : 2.24684 * (n : ℝ) ≤ cc * n := mul_le_mul_of_nonneg_right hc1 hnpos.le
  have hQ2 : cc * (n : ℝ) ≤ 2.24721 * n := mul_le_mul_of_nonneg_right hc2 hnpos.le
  have hE : cc * ((a n : ℝ) - n) = cc * a n - cc * n := by ring
  rw [hE] at hD1 hD2 ⊢
  constructor
  · rw [lt_div_iff₀ hnpos, lt_div_iff₀ hc]
    linarith
  · rw [div_lt_iff₀ hnpos, div_lt_iff₀ hc]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 1.44..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (1.44 ≤ m ∧ m < 1.45) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q107
  obtain ⟨hc1, hc2⟩ := q37
  have hc : 0 < cc := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
    intro n hn
    rcases le_or_gt (a n) 794 with h | h
    · exact q115 n hn h
    · exact q116 n hn h
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (12180 * 3 / cc ^ 2 / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (12180 * 3 / cc ^ 2)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hZ, hO⟩ := q109 n (by omega)
  have hle : n ≤ a n := by have := q99 (a n); omega
  have hsq := q105 (a n) (le_trans hn hle)
  have hb := hbound n (by omega)
  have ha3 : (a n : ℝ) ≤ 3 * n := by
    have h1 : (a n : ℝ) / n < 2.4451 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hdev := q110 n (by omega)
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m0 = -(D (a n) / cc) / n := by
    rw [← hdev]
    field_simp
    ring
  have key : ((a n : ℝ) / n - m0) ^ 2 = D (a n) ^ 2 / (cc ^ 2 * n ^ 2) := by
    rw [e]
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) hnpos]
  have hD3 : D (a n) ^ 2 ≤ 12180 * (3 * n) := by
    have : (12180 : ℝ) * (a n) ≤ 12180 * (3 * n) := by linarith
    linarith
  have e2 : 12180 * 3 / cc ^ 2 * (cc ^ 2 * (n : ℝ) ^ 2) = 12180 * 3 * n ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [hD3, hnpos]

end OMA.S_oeis_a287379

theorem OMA.solution : type_of% @OMA.S_oeis_a287379.main :=
  OMA.S_oeis_a287379.conjecture
