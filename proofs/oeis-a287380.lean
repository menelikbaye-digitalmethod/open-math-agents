import OMAStatements.S_oeis_a287380

namespace OMA.S_oeis_a287380

open Filter Topology





/-! ### The word A288372 -/

/-- One pass of StringReplace with the rules 00 -> 0001 and 1 -> 01, the mapping of A288372. -/
def q4 : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 0 :: 1 :: q4 l
  | 1 :: l => 0 :: 1 :: q4 l
  | x :: l => x :: q4 l
  | [] => []

/-- The iterates of the mapping of A288372, starting with 00. -/
def q1 : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => q4 (q1 n)

/-- A288372 (0-indexed), letter i read off iterate i + 1. -/
def WB (i : ℕ) : ℕ := (q1 (i + 1)).getD i 0

/-! ### One pass of the mapping of A288372 -/

/-- Induction along the cases of `step` and `q4`. -/
theorem step_rec {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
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
lemma stepB_one (u : List ℕ) : ∀ w, q4 (u ++ 1 :: w) = q4 (u ++ [1]) ++ q4 w := by
  refine step_rec (P := fun u => ∀ w, q4 (u ++ 1 :: w) = q4 (u ++ [1]) ++ q4 w)
    ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 0 :: 0 :: 0 :: 1 :: q4 (l ++ 1 :: w) = 0 :: 0 :: 0 :: 1 :: q4 (l ++ [1]) ++ q4 w
    rw [ih]
    rfl
  · intro l ih w
    show 0 :: 1 :: q4 (l ++ 1 :: w) = 0 :: 1 :: q4 (l ++ [1]) ++ q4 w
    rw [ih]
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: q4 ((y + 1) :: l ++ 1 :: w) = 0 :: q4 ((y + 1) :: l ++ [1]) ++ q4 w
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: q4 (l ++ 1 :: w) = (x + 2) :: q4 (l ++ [1]) ++ q4 w
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token k is the word 0^k 1. -/
def q54 (k : ℕ) : List ℕ := List.replicate k 0 ++ [1]

/-- The word of a list of tokens. -/
def q16 (s : List ℕ) : List ℕ := s.flatMap q54

/-- The images of the tokens: 01 -> 001, 001 -> 0001.01, 0001 -> 0001.001. -/
def q19 : ℕ → List ℕ
  | 1 => [2]
  | 2 => [3, 1]
  | _ => [3, 2]

/-- The token morphism. -/
def q3 (s : List ℕ) : List ℕ := s.flatMap q19

/-- All tokens are 1, 2 or 3. -/
def q6 (s : List ℕ) : Prop := ∀ k ∈ s, 1 ≤ k ∧ k ≤ 3

lemma q8 (k : ℕ) (s : List ℕ) : q16 (k :: s) = q54 k ++ q16 s := by
  simp [q16]

lemma q31 (u v : List ℕ) : q16 (u ++ v) = q16 u ++ q16 v := by
  simp [q16]

lemma q18 (k : ℕ) (s : List ℕ) : q3 (k :: s) = q19 k ++ q3 s := by
  simp [q3]

lemma tau_append (u v : List ℕ) : q3 (u ++ v) = q3 u ++ q3 v := by
  simp [q3]

lemma q33 (k : ℕ) : q3 [k] = q19 k := by
  simp [q3]

lemma q34 (k : ℕ) : q6 (q19 k) := by
  intro x hx
  rcases k with _ | _ | _ | k <;> simp [q19] at hx <;> omega

lemma q41 (s : List ℕ) : q6 (q3 s) := by
  intro x hx
  simp only [q3, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact q34 k x hk

lemma q2 {k : ℕ} {s : List ℕ} (h : q6 (k :: s)) : (1 ≤ k ∧ k ≤ 3) ∧ q6 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma stepB_tok (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) : q4 (q54 k) = q16 (q19 k) := by
  obtain ⟨h1, h3⟩ := hk
  interval_cases k <;> rfl

lemma stepB_flat (s : List ℕ) (hs : q6 s) : q4 (q16 s) = q16 (q3 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q2 hs
    rw [q8, q18, q31, q54, List.append_assoc,
      show [1] ++ q16 s = 1 :: q16 s from rfl, stepB_one, ← q54, stepB_tok k hk, ih hs']

lemma q20 (n : ℕ) (u v : List ℕ) : q3^[n] (u ++ v) = q3^[n] u ++ q3^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, tau_append, ih]

lemma q5 (n : ℕ) (s : List ℕ) (hs : q6 s) : q6 (q3^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact q41 _

lemma q12 : q6 [3] := by
  intro x hx
  simp at hx
  omega

lemma q11 (n : ℕ) : q1 (n + 1) = q16 (q3^[n] [3]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show q1 (n + 1 + 1) = q4 (q1 (n + 1)) from rfl, ih,
      stepB_flat _ (q5 n _ q12), Function.iterate_succ_apply']

/-! ### The fixed point -/

lemma q7 (n : ℕ) : q3^[n + 1] [3] = q3^[n] [3] ++ q3^[n] [2] := by
  rw [Function.iterate_succ_apply, q33, show q19 3 = [3] ++ [2] from rfl, q20]

lemma q36 (n : ℕ) : q1 n <+: q1 (n + 1) := by
  cases n with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ n =>
    rw [q11 n, q11 (n + 1), q7, q31]
    exact List.prefix_append _ _

lemma q26 {m n : ℕ} (h : m ≤ n) : q1 m <+: q1 n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (q36 n)

lemma q46 (s : List ℕ) (hs : s ≠ []) : 1 ≤ (q16 s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q8, List.length_append]
    simp [q54]
    omega

lemma tauT_ne_nil (k : ℕ) : q19 k ≠ [] := by
  rcases k with _ | _ | _ | k <;> simp [q19]

lemma tau_ne_nil (s : List ℕ) (hs : s ≠ []) : q3 s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q18]
    intro h
    exact tauT_ne_nil k (List.append_eq_nil_iff.mp h).1

lemma q28 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : q3^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (tau_ne_nil s hs)

lemma tauIter_nil (n : ℕ) : q3^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma q10 (n : ℕ) : n + 2 ≤ (q1 n).length := by
  induction n with
  | zero => simp [q1]
  | succ n ih =>
    cases n with
    | zero => simp [q1, q4]
    | succ n =>
      rw [q11 (n + 1), q7, q31, List.length_append, ← q11 n]
      have := q46 (q3^[n] [2]) (q28 n [2] (by simp))
      omega

lemma q24 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma WB_eq (m i : ℕ) (hi : i < (q1 m).length) : WB i = (q1 m).getD i 0 := by
  unfold WB
  rcases le_total (i + 1) m with h | h
  · exact q24 (q26 h) (by have := q10 (i + 1); omega)
  · exact (q24 (q26 h) hi).symm

/-! ### The Perron root -/

lemma q48 : ∃ x : ℝ, 1.8019 ≤ x ∧ x ≤ 1.802 ∧ x ^ 3 - x ^ 2 - 2 * x + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) (Set.Icc 1.8019 1.802) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.8019 : ℝ) ≤ 1.802 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) 1.8019)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) 1.802) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, 2 cos(pi/7) = 1.80193... -/
noncomputable def q17 : ℝ := Classical.choose q48

lemma q13 : 1.8019 ≤ q17 ∧ q17 ≤ 1.802 ∧ q17 ^ 3 - q17 ^ 2 - 2 * q17 + 1 = 0 :=
  Classical.choose_spec q48

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := q17 ^ 2 - 1

lemma q9 : 2.24684 ≤ cc ∧ cc ≤ 2.24721 := by
  obtain ⟨h1, h2, -⟩ := q13
  unfold cc
  constructor <;> nlinarith

/-! ### Deviation and weight of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

lemma q22 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, List.sum_append, List.length_append]
  push_cast
  ring

lemma q14 (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma counts (s : List ℕ) (hs : q6 s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 ∧
      s.length = s.count 1 + s.count 2 + s.count 3 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q2 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [List.count_cons] <;> omega

lemma q47 (s : List ℕ) (hs : q6 s) :
    (q3 s).count 1 = s.count 2 ∧ (q3 s).count 2 = s.count 1 + s.count 3 ∧
      (q3 s).count 3 = s.count 2 + s.count 3 := by
  induction s with
  | nil => simp [q3]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q2 hs
    obtain ⟨h1, h2, h3⟩ := ih hs'
    rw [q18, List.count_append, List.count_append, List.count_append]
    interval_cases k <;> simp [q19, List.count_cons] <;> omega

lemma q52 (s : List ℕ) (hs : q6 s) :
    g s = (1 - cc) * (s.count 1 : ℝ) + (2 - cc) * (s.count 2 : ℝ) + (3 - cc) * (s.count 3 : ℝ) := by
  obtain ⟨h1, h2⟩ := counts s hs
  unfold g
  rw [h1, h2]
  push_cast
  ring

/-- The deviation satisfies the recurrence of the two other eigenvalues. -/
lemma g_rec (s : List ℕ) (hs : q6 s) :
    g (q3 (q3 s)) = (1 - q17) * g (q3 s) + g s / q17 := by
  obtain ⟨hl1, -, hp⟩ := q13
  have hl : 0 < q17 := by linarith
  have hv := q41 s
  obtain ⟨a1, a2, a3⟩ := q47 s hs
  obtain ⟨b1, b2, b3⟩ := q47 (q3 s) hv
  have key : g (q3 (q3 s)) * q17 = (1 - q17) * g (q3 s) * q17 + g s := by
    rw [q52 _ (q41 _), q52 _ hv, q52 _ hs, b1, b2, b3, a1, a2, a3]
    unfold cc
    push_cast
    linear_combination ((s.count 1 : ℝ) * (-q17 - 2) + (s.count 2 : ℝ) * (-2 * q17 - 3) +
      (s.count 3 : ℝ) * (-2 * q17 - 4)) * hp
  have hl0 : q17 ≠ 0 := ne_of_gt hl
  field_simp
  linear_combination key

lemma q51 : ∀ j, ∀ x, 1 ≤ x → x ≤ 3 →
    |g (q3^[j] [x])| ≤ 1.25 * 1.25 ^ j ∧ |g (q3^[j + 1] [x])| ≤ 1.25 * 1.25 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := q13
  obtain ⟨hc1, hc2⟩ := q9
  intro j
  induction j with
  | zero =>
    intro x hx1 hx3
    simp only [Function.iterate_zero, id, pow_zero, mul_one, zero_add, pow_one,
      Function.iterate_one, q33]
    interval_cases x <;> simp only [q19, q14] <;>
      (try rw [show ([3, 1] : List ℕ) = [3] ++ [1] from rfl, q22, q14, q14]) <;>
      (try rw [show ([3, 2] : List ℕ) = [3] ++ [2] from rfl, q22, q14, q14]) <;>
      (try rw [q14]) <;> norm_num <;> rw [abs_le, abs_le] <;> constructor <;>
      constructor <;> linarith
  | succ j ih =>
    intro x hx1 hx3
    refine ⟨(ih x hx1 hx3).2, ?_⟩
    have hv : q6 (q3^[j] [x]) := q5 j _ (by intro y hy; simp at hy; omega)
    have e : q3^[j + 1 + 1] [x] = q3 (q3 (q3^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : q3^[j + 1] [x] = q3 (q3^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, g_rec _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx1 hx3
    have hl : 0 < q17 := by linarith
    have hp : 0 ≤ (1.25 : ℝ) ^ j := by positivity
    have hA : (q17 - 1) * |g (q3^[j + 1] [x])| ≤ (q17 - 1) * (1.25 * 1.25 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : |g (q3^[j] [x])| / q17 ≤ (1.25 * 1.25 ^ j) / q17 :=
      div_le_div_of_nonneg_right h0 hl.le
    have hinv : (1.25 * 1.25 ^ j) / q17 ≤ 0.555 * (1.25 * 1.25 ^ j) := by
      rw [div_le_iff₀ hl]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hl1)]
    have e1 : (1.25 : ℝ) ^ (j + 1) = 1.25 ^ j * 1.25 := pow_succ _ _
    have e2 : (1.25 : ℝ) ^ (j + 1 + 1) = 1.25 ^ j * 1.25 * 1.25 := by rw [pow_succ, pow_succ]
    have hC : (q17 - 1) * (1.25 * 1.25 ^ (j + 1)) ≤ 0.802 * (1.25 * 1.25 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - q17) * g (q3^[j + 1] [x]) + g (q3^[j] [x]) / q17|
        ≤ |(1 - q17) * g (q3^[j + 1] [x])| + |g (q3^[j] [x]) / q17| := abs_add_le _ _
      _ = (q17 - 1) * |g (q3^[j + 1] [x])| + |g (q3^[j] [x])| / q17 := by
          rw [abs_mul, abs_div, abs_of_pos hl, abs_of_neg (by linarith : 1 - q17 < 0), neg_sub]
      _ ≤ 1.25 * 1.25 ^ (j + 1 + 1) := by
          linarith [hA, hB, hinv, hC, e1, e2, hp]

/-! ### Prefixes of token lists -/

lemma q55 (j : ℕ) : ∀ u v, q3^[j] (u ++ v) = q3^[j] u ++ q3^[j] v :=
  q20 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma pref_split (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, 1 ≤ y → y ≤ 3 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, q6 ys → ∀ i ≤ (T ys).length,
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
    obtain ⟨⟨hy1, hy3⟩, hv'⟩ := q2 hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h, List.take_zero, hnil]
      simpa [g] using hb y hy1 hy3 i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q22,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, q22]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

lemma g_short (J : ℕ) (u : List ℕ) (hu : q6 u) (hl : u.length ≤ 2) :
    |g (q3^[J] u)| ≤ 2 * (1.25 * 1.25 ^ J) := by
  have hp : 0 ≤ (1.25 : ℝ) ^ J := by positivity
  rcases u with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, u⟩⟩⟩
  · rw [tauIter_nil]
    simp [g]
    positivity
  · obtain ⟨⟨h1, h3⟩, -⟩ := q2 hu
    have := (q51 J y1 h1 h3).1
    linarith
  · obtain ⟨⟨h1, h3⟩, hv2⟩ := q2 hu
    obtain ⟨⟨h1', h3'⟩, -⟩ := q2 hv2
    rw [show [y1, y2] = [y1] ++ [y2] from rfl, q20, q22]
    have a1 := (q51 J y1 h1 h3).1
    have a2 := (q51 J y2 h1' h3').1
    calc |g (q3^[J] [y1]) + g (q3^[J] [y2])| ≤ |g (q3^[J] [y1])| + |g (q3^[J] [y2])| :=
          abs_add_le _ _
      _ ≤ 2 * (1.25 * 1.25 ^ J) := by linarith
  · simp at hl

/-- |g| over the prefixes of q3^J(x). -/
lemma prefix_bound (J : ℕ) : ∀ x, 1 ≤ x → x ≤ 3 → ∀ i ≤ (q3^[J] [x]).length,
    |g ((q3^[J] [x]).take i)| ≤ 10 * 1.25 ^ J := by
  obtain ⟨hc1, hc2⟩ := q9
  induction J with
  | zero =>
    intro x hx1 hx3 i hi
    simp only [Function.iterate_zero, id, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [List.take_succ_cons, List.take_zero, q14]
      rw [abs_le]
      interval_cases x <;> norm_num <;> constructor <;> linarith
  | succ J ih =>
    intro x hx1 hx3 i hi
    have hp : 0 ≤ (1.25 : ℝ) ^ J := by positivity
    have e : q3^[J + 1] [x] = q3^[J] (q19 x) := by
      rw [Function.iterate_succ_apply, q33]
    rw [e] at hi ⊢
    obtain ⟨q, hq, hq'⟩ := pref_split (q3^[J]) (q55 J) _ (by positivity) ih (q19 x)
      (q34 x) i hi
    have hlen : (q19 x).length ≤ 2 := by
      rcases x with _ | _ | _ | x <;> simp [q19]
    have hvq : q6 ((q19 x).take q) := by
      intro y hy
      exact q34 x y (List.mem_of_mem_take hy)
    have hfirst : |g (q3^[J] ((q19 x).take q))| ≤ 2 * (1.25 * 1.25 ^ J) :=
      g_short J _ hvq (by rw [List.length_take]; omega)
    have htri : |g ((q3^[J] (q19 x)).take i)| ≤ |g (q3^[J] ((q19 x).take q))| + 10 * 1.25 ^ J := by
      have := abs_sub_abs_le_abs_sub (g ((q3^[J] (q19 x)).take i)) (g (q3^[J] ((q19 x).take q)))
      linarith
    rw [pow_succ]
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma gL_append (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

lemma gL_tok (k : ℕ) : gL (q54 k) = g [k] := by
  simp [gL, g, q54, List.count_replicate]


lemma gL_tok_take (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) (r : ℕ) : |gL ((q54 k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := q9
  rcases le_or_gt r k with h | h
  · have e : (q54 k).take r = List.replicate r 0 := by
      rw [q54, List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left h]
    have hg : gL (List.replicate r 0) = r := by
      simp [gL, List.count_replicate]
    rw [e, hg, abs_le]
    have : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
    constructor <;> linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · rw [List.take_of_length_le (by simp [q54]; omega), gL_tok, q14]
    obtain ⟨h1, h3⟩ := hk
    have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have h3' : (k : ℝ) ≤ 3 := by exact_mod_cast h3
    rw [abs_le]
    constructor <;> linarith

lemma flat_split : ∀ S : List ℕ, q6 S → ∀ t ≤ (q16 S).length,
    ∃ i ≤ S.length, |gL ((q16 S).take t) - g (S.take i)| ≤ 3 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [q16] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := q2 hv
    rw [q8] at ht ⊢
    rw [List.length_append] at ht
    rcases le_or_gt t (q54 k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g] using gL_tok_take k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (q54 k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, gL_append, gL_tok,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, q22]
      have : g [k] + gL ((q16 S).take (t - (q54 k).length)) - (g [k] + g (S.take i)) =
          gL ((q16 S).take (t - (q54 k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

/-- Over the prefixes of iterate J + 1, |g| <= 10 1.25^J + 3. -/
lemma q21 (J N : ℕ) (hN : N ≤ (q1 (J + 1)).length) :
    |gL ((q1 (J + 1)).take N)| ≤ 10 * 1.25 ^ J + 3 := by
  rw [q11 J] at hN ⊢
  obtain ⟨i, hi, hi'⟩ := flat_split _ (q5 J _ q12) N hN
  have h := prefix_bound J 3 (by norm_num) (by norm_num) i hi
  have := abs_sub_abs_le_abs_sub (gL ((q16 (q3^[J] [3])).take N)) (g ((q3^[J] [3]).take i))
  linarith

/-! ### The length of the iterates -/

/-- The weight of a token: q17 - 1, q17 (q17 - 1), q17 for the tokens 1, 2, 3. -/
noncomputable def wt (k : ℕ) : ℝ := if k = 1 then q17 - 1 else if k = 2 then q17 * (q17 - 1) else q17

/-- The weight of a token list; q3 multiplies it by q17. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma q35 (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma Phi_tau (s : List ℕ) (hs : q6 s) : Phi (q3 s) = q17 * Phi s := by
  obtain ⟨-, -, hp⟩ := q13
  induction s with
  | nil => simp [Phi, q3]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q2 hs
    rw [q18, q35, ih hs', show k :: s = [k] ++ s from rfl, q35, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, q19, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hp | linear_combination hp

lemma Phi_iterB (J : ℕ) : Phi (q3^[J] [3]) = q17 ^ (J + 1) := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (q5 J _ q12), ih, pow_succ]
    ring

lemma length_ge_Phi (s : List ℕ) (hs : q6 s) : 5 / 3 * Phi s ≤ ((q16 s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := q13
  induction s with
  | nil => simp [Phi, q16]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := q2 hs
    rw [q8, List.length_append, show k :: s = [k] ++ s from rfl, q35]
    push_cast
    have := ih hs'
    have hk : 5 / 3 * Phi [k] ≤ ((q54 k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, q54] <;> norm_num <;> nlinarith
    linarith

lemma q45 (J : ℕ) : 5 / 3 * q17 ^ (J + 1) ≤ ((q1 (J + 1)).length : ℝ) := by
  rw [q11 J, ← Phi_iterB J]
  exact length_ge_Phi _ (q5 J _ q12)

lemma q37 {m n : ℕ} (h : m ≤ n) : (q1 m).length ≤ (q1 n).length :=
  (q26 h).length_le

/-! ### Counting along the fixed point -/

lemma iterB_letters (n : ℕ) : ∀ x ∈ q1 n, x ≤ 1 := by
  intro x hx
  cases n with
  | zero => simp [q1] at hx; omega
  | succ n =>
    rw [q11] at hx
    simp only [q16, List.mem_flatMap, q54, List.mem_append, List.mem_replicate,
      List.mem_singleton] at hx
    obtain ⟨k, -, hk⟩ := hx
    omega

lemma WB_le (i : ℕ) : WB i ≤ 1 := by
  have hi : i < (q1 (i + 1)).length := by have := q10 (i + 1); omega
  rw [WB_eq (i + 1) i hi, List.getD_eq_getElem _ _ hi]
  exact iterB_letters _ _ (List.getElem_mem hi)

/-- ZB(N): the number of letters 0 among the first N letters of WB. -/
noncomputable def ZB (N : ℕ) : ℕ := Nat.count (fun i => WB i = 0) N

/-- OB(N): the number of letters 1 among the first N letters of WB. -/
noncomputable def OB (N : ℕ) : ℕ := Nat.count (fun i => WB i = 1) N

lemma ZB_succ (N : ℕ) : ZB (N + 1) = ZB N + if WB N = 0 then 1 else 0 := Nat.count_succ _ _

lemma OB_succ (N : ℕ) : OB (N + 1) = OB N + if WB N = 1 then 1 else 0 := Nat.count_succ _ _

lemma countsB_eq (m N : ℕ) (hN : N ≤ (q1 m).length) :
    ZB N = ((q1 m).take N).count 0 ∧ OB N = ((q1 m).take N).count 1 := by
  induction N with
  | zero => simp [ZB, OB]
  | succ N ih =>
    have hN' : N < (q1 m).length := by omega
    have hW : WB N = (q1 m)[N] := by rw [WB_eq m N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [ZB_succ, OB_succ, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- DB(N) = ZB(N) - c OB(N) is the deviation over the first N letters of WB. -/
noncomputable def DB (N : ℕ) : ℝ := (ZB N : ℝ) - cc * (OB N : ℝ)

lemma DB_eq (m N : ℕ) (hN : N ≤ (q1 m).length) : DB N = gL ((q1 m).take N) := by
  obtain ⟨h1, h2⟩ := countsB_eq m N hN
  simp [DB, gL, h1, h2]



lemma q30 : (q1 10).length = 793 := by decide +kernel

/-- For N > 793 there is a level J >= 10 with (5/3) q17^J < N and |DB(N)| <= 10 1.25^J + 3. -/
lemma levelB (N : ℕ) (hN : 793 < N) :
    ∃ J, 10 ≤ J ∧ 5 / 3 * q17 ^ J < (N : ℝ) ∧ |DB N| ≤ 10 * 1.25 ^ J + 3 := by
  have hex : ∃ J, N ≤ (q1 (J + 1)).length := ⟨N, by have := q10 (N + 1); omega⟩
  classical
  have hJN : N ≤ (q1 (Nat.find hex + 1)).length := Nat.find_spec hex
  have h9 := q30
  have hJ10 : 10 ≤ Nat.find hex := by
    by_contra h
    have := q37 (show Nat.find hex + 1 ≤ 10 by omega)
    omega
  have hmin : (q1 (Nat.find hex)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := q45 (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hlen
  refine ⟨Nat.find hex, hJ10, ?_, ?_⟩
  · have : ((q1 (Nat.find hex)).length : ℝ) < N := by exact_mod_cast hmin
    linarith
  · rw [DB_eq (Nat.find hex + 1) N hJN]
    exact q21 _ N hJN

/-- |DB(N)|^2 <= 6084 N for every N >= 1. -/
lemma DB_sq (N : ℕ) (hN : 1 ≤ N) : DB N ^ 2 ≤ 6084 * N := by
  obtain ⟨hl1, hl2, -⟩ := q13
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases le_or_gt N 793 with h | h
  · have h9 := q30
    have hb : |gL ((q1 10).take N)| ≤ 10 * 1.25 ^ 9 + 3 :=
      q21 9 N (show N ≤ (q1 10).length by omega)
    rw [DB_eq 10 N (by omega)]
    have h1 : |gL ((q1 10).take N)| ≤ 78 := by
      have : (10 : ℝ) * 1.25 ^ 9 + 3 ≤ 78 := by norm_num
      linarith
    have h2 : gL ((q1 10).take N) ^ 2 ≤ 78 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    clear hb h1 h9
    generalize gL ((q1 10).take N) = x at h2 ⊢
    nlinarith
  · obtain ⟨J, hJ, hNr, hD⟩ := levelB N h
    have hp : 0 ≤ (1.25 : ℝ) ^ J := by positivity
    have h1 : DB N ^ 2 ≤ (10 * 1.25 ^ J + 3) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h2 : ((1.25 : ℝ) ^ J) ^ 2 ≤ q17 ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
    nlinarith [sq_nonneg ((1.25 : ℝ) ^ J - 1)]

/-! ### The word A287931 -/

/-- The rule 1 -> 10 reads its letter alone, so the pass restarts at every letter 1. -/
lemma step_cut (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  refine step_rec (P := fun u => ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w))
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
def tokA (k : ℕ) : List ℕ := 1 :: List.replicate k 0

/-- The word of a list of tokens 1 0^k. -/
def q15 (s : List ℕ) : List ℕ := s.flatMap tokA

lemma q27 (k : ℕ) (s : List ℕ) : q15 (k :: s) = tokA k ++ q15 s := by
  simp [q15]

lemma q39 (u v : List ℕ) : q15 (u ++ v) = q15 u ++ q15 v := by
  simp [q15]

/-- A token list read with tokens 1 0^k and followed by a letter 1 is a letter 1 followed by the
list read with tokens 0^k 1. -/
lemma flatA_one (s : List ℕ) : q15 s ++ [1] = 1 :: q16 s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rw [q27, q8, List.append_assoc, ih]
    simp [tokA, q54]

lemma q23 (u s : List ℕ) : step (u ++ q15 s) = step u ++ step (q15 s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show q15 [] = [] from rfl, List.append_nil, show step [] = [] from rfl, List.append_nil]
  · rw [q27, show tokA j ++ q15 s = 1 :: (List.replicate j 0 ++ q15 s) from rfl,
      step_cut]

/-- The passes over the tokens: 10 -> 100, 100 -> 1000.10, 1000 -> 1000.100. -/
lemma step_tokA (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) : step (tokA k) = q15 (q19 k) := by
  obtain ⟨h1, h3⟩ := hk
  interval_cases k <;> rfl

lemma step_flatA (s : List ℕ) (hs : q6 s) : step (q15 s) = q15 (q3 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q2 hs
    rw [q27, q18, q39, q23, step_tokA k hk, ih hs']

lemma q25 (n : ℕ) : ∃ t, q3^[n] [3] = 3 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨2 :: q3 t, by rw [Function.iterate_succ_apply', ht, q18]; rfl⟩

lemma tail_succ (n : ℕ) : (q3^[n + 1] [3]).tail = 2 :: q3 (q3^[n] [3]).tail := by
  obtain ⟨t, ht⟩ := q25 n
  rw [Function.iterate_succ_apply', ht, q18]
  rfl

lemma valid_tail (n : ℕ) : q6 (q3^[n] [3]).tail := fun x hx =>
  q5 n [3] q12 x (List.tail_subset _ hx)

/-- Iterate n + 1 is 0010 followed by the tokens 1 0^k of q3^n(3) without its first token. -/
lemma q50 (n : ℕ) : iter (n + 1) = [0, 0, 1, 0] ++ q15 (q3^[n] [3]).tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih, q23,
      step_flatA _ (valid_tail n), tail_succ, q27]
    rfl

/-- Iterate n + 1 followed by a letter 1 is 00101 followed by iterate n + 1 of A288372 without
its first four letters 0001. -/
lemma q49 (n : ℕ) : iter (n + 1) ++ [1] = [0, 0, 1, 0, 1] ++ (q1 (n + 1)).drop 4 := by
  obtain ⟨t, ht⟩ := q25 n
  rw [q50, q11, ht, List.tail_cons, q8, List.append_assoc, flatA_one]
  rfl

lemma q38 (n : ℕ) : 4 ≤ (q1 (n + 1)).length := by
  obtain ⟨t, ht⟩ := q25 n
  rw [q11, ht, q8, List.length_append]
  simp only [q54, List.length_append, List.length_replicate, List.length_singleton]
  omega

lemma q29 (n : ℕ) : (iter n).length = (q1 n).length := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := congrArg List.length (q49 n)
    have h4 := q38 n
    simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil] at h
    omega

lemma iter_length (n : ℕ) : n + 2 ≤ (iter n).length := by
  rw [q29]
  exact q10 n

lemma q42 (n : ℕ) : iter n <+: iter (n + 1) := by
  cases n with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ n =>
    rw [q50 n, q50 (n + 1), q7,
      List.tail_append_of_ne_nil (q28 n [3] (by simp)), q39,
      ← List.append_assoc]
    exact List.prefix_append _ _

lemma q43 {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (q42 n)

lemma W_eq (m i : ℕ) (hi : i < (iter m).length) : W i = (iter m).getD i 0 := by
  unfold W
  rcases le_total (i + 1) m with h | h
  · exact q24 (q43 h) (by have := iter_length (i + 1); omega)
  · exact (q24 (q43 h) hi).symm

lemma getD_drop4 (l : List ℕ) (h : 4 ≤ l.length) (j : ℕ) :
    (l.drop 4).getD j 0 = l.getD (j + 4) 0 := by
  have ht : (l.take 4).length = 4 := by rw [List.length_take]; omega
  have e := List.getD_append_right (l.take 4) (l.drop 4) 0 (j + 4) (by omega)
  rw [List.take_append_drop, ht, Nat.add_sub_cancel] at e
  exact e.symm

/-- From letter 5 on (index 5, counted from 0), A287931 is A288372 moved by one place. -/
lemma W_shift (i : ℕ) (hi : 4 ≤ i) : W (i + 1) = WB i := by
  have hB := q10 (i + 1 + 1)
  have hlen : i + 1 < (iter (i + 1 + 1)).length := by rw [q29]; omega
  have e1 : W (i + 1) = (iter (i + 1 + 1) ++ [1]).getD (i + 1) 0 :=
    (List.getD_append _ _ _ _ hlen).symm
  have e2 : ([0, 0, 1, 0, 1] ++ (q1 (i + 1 + 1)).drop 4).getD (i + 1) 0 =
      ((q1 (i + 1 + 1)).drop 4).getD (i - 4) 0 := by
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    congr 1
  rw [e1, q49 (i + 1), e2, getD_drop4 (q1 (i + 1 + 1)) (by omega), Nat.sub_add_cancel hi,
    WB_eq (i + 1 + 1) i (by omega)]

lemma W_le (i : ℕ) : W i ≤ 1 := by
  rcases le_or_gt i 4 with h | h
  · interval_cases i <;> decide +kernel
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [W_shift j (by omega)]
    exact WB_le j

/-! ### Counting along A287931 -/

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma Z_succ (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q53 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma counts_eq (m N : ℕ) (hN : N ≤ (iter m).length) :
    Z N = ((iter m).take N).count 0 ∧ O N = ((iter m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (iter m).length := by omega
    have hW : W N = (iter m)[N] := by rw [W_eq m N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Z_succ, q53, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma q40 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [q53, Z_succ]
    have := W_le N
    split_ifs <;> omega

lemma shift_base : Z 5 = ZB 4 ∧ O 5 = OB 4 + 1 := by
  constructor <;> decide +kernel

/-- From the prefix of length 5 on, W has as many letters 0 as A288372 has one letter earlier,
and one letter 1 more. -/
lemma counts_shift (M : ℕ) (hM : 4 ≤ M) : Z (M + 1) = ZB M ∧ O (M + 1) = OB M + 1 := by
  induction M, hM using Nat.le_induction with
  | base => exact shift_base
  | succ M hM ih =>
    rw [Z_succ, q53, ZB_succ, OB_succ, W_shift M hM, ih.1, ih.2]
    constructor <;> ring

lemma D_shift (M : ℕ) (hM : 4 ≤ M) : D (M + 1) = DB M - cc := by
  obtain ⟨h1, h2⟩ := counts_shift M hM
  unfold D DB
  rw [h1, h2]
  push_cast
  ring

lemma q44 (J : ℕ) (hJ : 10 ≤ J) : 30 * 1.25 ^ J + 18 < q17 ^ J := by
  obtain ⟨hl1, hl2, -⟩ := q13
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8019 : ℝ) ^ 10 ≤ q17 ^ 10 := pow_le_pow_left₀ (by norm_num) hl1 10
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ q17 ^ J := by positivity
    nlinarith

/-- Over every prefix of W longer than 794 letters, |D| < N / 5. -/
lemma D_small (N : ℕ) (hN : 794 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨hc1, hc2⟩ := q9
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨J, hJ, hNr, hD⟩ := levelB M (by omega)
  have hp := q44 J hJ
  have hD' := abs_le.mp hD
  rw [D_shift M (by omega), abs_lt]
  push_cast
  constructor <;> linarith [hD'.1, hD'.2]

/-- |D(N)|^2 <= 12180 N for every N >= 5. -/
lemma D_sq (N : ℕ) (hN : 5 ≤ N) : D N ^ 2 ≤ 12180 * N := by
  obtain ⟨hc1, hc2⟩ := q9
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := DB_sq M (by omega)
  have hcc : cc ^ 2 ≤ 6 := by nlinarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  rw [D_shift M (by omega)]
  push_cast
  nlinarith [sq_nonneg (DB M + cc)]

lemma iter11_length : (iter 11).length = 1431 := by decide +kernel

/-! ### The positions of 1 -/

/-- The limit, 1 + c = q17^2 = 3.24698... -/
noncomputable def m1 : ℝ := 1 + cc

lemma m1_bounds : 3.24684 ≤ m1 ∧ m1 ≤ 3.24721 := by
  obtain ⟨hc1, hc2⟩ := q9
  unfold m1
  constructor <;> linarith

lemma q32 : (setOf (fun i => W i = 1)).Infinite := by
  obtain ⟨hc1, hc2⟩ := q9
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
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, q53, if_neg hno, ih, add_zero]
  have h := D_small (B + 1 + (5 * O (B + 1) + 800)) (by omega)
  have hs := q40 (B + 1 + (5 * O (B + 1) + 800))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_lt] at h
  obtain ⟨-, h2⟩ := h
  have hZ : (Z (B + 1 + (5 * O (B + 1) + 800)) : ℝ) =
      ((B + 1 + (5 * O (B + 1) + 800) : ℕ) : ℝ) - O (B + 1) := by
    have : (O (B + 1) : ℝ) + Z (B + 1 + (5 * O (B + 1) + 800)) =
        ((B + 1 + (5 * O (B + 1) + 800) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hZ] at h2
  generalize ho : (O (B + 1) : ℝ) = z at h2
  have hz0 : 0 ≤ z := by rw [← ho]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (5 * O (B + 1) + 800) : ℕ) : ℝ) = (B : ℝ) + 1 + (5 * z + 800) := by
    rw [← ho]; push_cast; ring
  rw [hz'] at h2
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_le_mul_of_nonneg_right hc2 hz0
  clear hconst hs hZ ho hz' hB
  nlinarith [hP]

lemma a_spec (n : ℕ) (hn : 1 ≤ n) : O (a n) = n ∧ Z (a n) = a n - n := by
  have hinf := q32
  have hOp : O (Nat.nth (fun i => W i = 1) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hO1 : O (a n) = n := by
    unfold a
    rw [q53, if_pos hWp, hOp]
    omega
  refine ⟨hO1, ?_⟩
  have := q40 (a n)
  omega

/-- At the n-th 1, m n - a(n) = -D. -/
lemma a_dev (n : ℕ) (hn : 1 ≤ n) : m1 * n - a n = -D (a n) := by
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hle : n ≤ a n := by have := q40 (a n); omega
  unfold D m1
  rw [hZ, hO]
  push_cast [hle]
  ring

/-- A linear scan of a word, checking 224721 n < 100000 (t + 1) < 424684 n at the n-th letter 1,
with t + 1 its position. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, o =>
    if x = 1 then decide (224721 * (o + 1) < 100000 * (t + 1) ∧
      100000 * (t + 1) < 424684 * (o + 1)) && chk l (t + 1) (o + 1)
    else chk l (t + 1) o

lemma chk_spec : ∀ (L : List ℕ) (t o : ℕ), chk L t o = true →
    ∀ i < L.length, L.getD i 0 = 1 →
      224721 * (o + (L.take (i + 1)).count 1) < 100000 * (t + i + 1) ∧
        100000 * (t + i + 1) < 424684 * (o + (L.take (i + 1)).count 1) := by
  intro L
  induction L with
  | nil =>
    intro t o _ i hi
    simp at hi
  | cons x l ih =>
    intro t o h i hi hx
    by_cases h1 : x = 1
    · subst h1
      have h' : (224721 * (o + 1) < 100000 * (t + 1) ∧ 100000 * (t + 1) < 424684 * (o + 1)) ∧
          chk l (t + 1) (o + 1) = true := by
        simpa [chk] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (o + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((1 :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 + 1 := by
          simp [List.take_succ_cons, List.count_cons]
        rw [e]
        constructor <;> omega
    · have h' : chk l (t + 1) o = true := by simpa [chk, h1] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h1
      · have := ih (t + 1) o h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 := by
          simp [List.take_succ_cons, List.count_cons, h1]
        rw [e]
        constructor <;> omega

lemma chk_iter : chk (iter 11) 0 0 = true := by decide +kernel

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 794) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m1_bounds
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hinf := q32
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 1) (n - 1) with ht
  have hlen := iter11_length
  have hW : (iter 11).getD t 0 = 1 := by rw [← W_eq 11 t (by omega)]; exact hWp
  have hc := chk_spec (iter 11) 0 0 chk_iter t (by omega) hW
  have hO' : ((iter 11).take (t + 1)).count 1 = n := by
    rw [← (counts_eq 11 (t + 1) (by omega)).2, ← ha', hO]
  rw [hO'] at hc
  simp only [zero_add] at hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : (224721 : ℝ) * n < 100000 * (a n) := by
    rw [ha']
    exact_mod_cast hc.1
  have hc2 : (100000 : ℝ) * (a n) < 424684 * n := by
    rw [ha']
    exact_mod_cast hc.2
  have h1 : (a n : ℝ) / n < 4.24684 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 2.24721 < (a n : ℝ) / n := by
    rw [lt_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 794 < a n) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := q9
  have hD := D_small (a n) ha
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hle : n ≤ a n := by have := q40 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdev := a_dev n hn
  have hDdef : D (a n) = ((a n : ℝ) - n) - cc * n := by
    unfold D
    rw [hZ, hO]
    push_cast [hle]
    ring
  rw [abs_lt, hDdef] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have e : m1 - (a n : ℝ) / n = (m1 * n - a n) / n := by field_simp
  rw [e, hdev, hDdef]
  have hQ1 : 2.24684 * (n : ℝ) ≤ cc * n := mul_le_mul_of_nonneg_right hc1 hnpos.le
  have hQ2 : cc * (n : ℝ) ≤ 2.24721 * n := mul_le_mul_of_nonneg_right hc2 hnpos.le
  constructor
  · rw [lt_div_iff₀ hnpos]
    linarith
  · rw [div_lt_iff₀ hnpos]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 3.24..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (3.24 ≤ m ∧ m < 3.25) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m1_bounds
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
    intro n hn
    rcases le_or_gt (a n) 794 with h | h
    · exact bound_small n hn h
    · exact bound_large n hn h
  refine ⟨m1, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (12180 * 5 / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (12180 * 5)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hO, hZ⟩ := a_spec n (by omega)
  have hle : n ≤ a n := by have := q40 (a n); omega
  have hsq := D_sq (a n) (le_trans hn hle)
  have hb := hbound n (by omega)
  have ha5 : (a n : ℝ) ≤ 5 * n := by
    have h1 : (a n : ℝ) / n < 4.2473 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hdev := a_dev n (by omega)
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m1 = D (a n) / n := by
    have : (a n : ℝ) = m1 * n + D (a n) := by linarith
    rw [this]
    field_simp
    ring
  have key : ((a n : ℝ) / n - m1) ^ 2 = D (a n) ^ 2 / (n : ℝ) ^ 2 := by
    rw [e, div_pow]
  rw [key, div_le_div_iff₀ (by positivity) hnpos]
  have hD3 : D (a n) ^ 2 ≤ 12180 * (5 * n) := by
    have : (12180 : ℝ) * (a n) ≤ 12180 * (5 * n) := by linarith
    linarith
  nlinarith [hD3, hnpos]

end OMA.S_oeis_a287380

theorem OMA.solution : type_of% @OMA.S_oeis_a287380.main :=
  OMA.S_oeis_a287380.conjecture
