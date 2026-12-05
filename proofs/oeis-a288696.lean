import OMAStatements.S_oeis_a288696

namespace OMA.S_oeis_a288696

open Filter Topology





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem q69 {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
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
      · simp only [List.length_cons] at hu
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

/-- No rule reads a letter 1 as its second letter, so the pass restarts at every letter 1. -/
lemma q70 (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  refine q69 (P := fun u => ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 0 :: 1 :: 1 :: 0 :: step (l ++ 1 :: w) = 0 :: 1 :: 1 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro l ih w
    show 1 :: 0 :: 0 :: step (l ++ 1 :: w) = 1 :: 0 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro w
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: w) = 0 :: step ((y + 1) :: l) ++ step (1 :: w)
    rw [ih]
    rfl
  · intro y l ih w
    show 1 :: step ((y + 1) :: l ++ 1 :: w) = 1 :: step ((y + 1) :: l) ++ step (1 :: w)
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: w) = (x + 2) :: step l ++ step (1 :: w)
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token k is the word 1 0^k. -/
def tok (k : ℕ) : List ℕ := 1 :: List.replicate k 0

/-- The word of a list of tokens. -/
def flat (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 1 -> 1, 10 -> 100, 100 -> 1000, 1000 -> 1000.1.10. -/
def tauT : ℕ → List ℕ
  | 0 => [0]
  | 1 => [2]
  | 2 => [3]
  | _ => [3, 0, 1]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 0, 1, 2 or 3. -/
def q7 (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 3

lemma q11 (k : ℕ) (s : List ℕ) : flat (k :: s) = tok k ++ flat s := by
  simp [flat]

lemma q12 (u v : List ℕ) : flat (u ++ v) = flat u ++ flat v := by
  simp [flat]

lemma q26 (k : ℕ) (s : List ℕ) : tau (k :: s) = tauT k ++ tau s := by
  simp [tau]

lemma q56 (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma q10 (k : ℕ) : tau [k] = tauT k := by
  simp [tau]

lemma q21 (k : ℕ) : q7 (tauT k) := by
  intro x hx
  rcases k with _ | _ | _ | k <;> simp [tauT] at hx <;> omega

lemma q16 (s : List ℕ) : q7 (tau s) := by
  intro x hx
  simp only [tau, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact q21 k x hk

lemma q3 {k : ℕ} {s : List ℕ} (h : q7 (k :: s)) : k ≤ 3 ∧ q7 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma q13 (u s : List ℕ) : step (u ++ flat s) = step u ++ step (flat s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show flat [] = [] from rfl, List.append_nil, show step [] = [] from rfl,
      List.append_nil]
  · rw [q11, show tok j ++ flat s = 1 :: (List.replicate j 0 ++ flat s) from rfl,
      q70]

lemma q68 (k : ℕ) (hk : k ≤ 3) : step (tok k) = flat (tauT k) := by
  interval_cases k <;> rfl

lemma q61 (s : List ℕ) (hs : q7 s) : step (flat s) = flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q3 hs
    rw [q11, q26, q12, q13, q68 k hk, ih hs']

lemma q4 (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, q56, ih]

lemma q2 (n : ℕ) (s : List ℕ) (hs : q7 s) : q7 (tau^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact q16 _

lemma q46 : q7 [0, 1] := by
  intro x hx
  simp at hx
  omega

lemma q14 : q7 [3] := by
  intro x hx
  simp at hx
  omega

lemma q32 (s : List ℕ) (hs : s ≠ []) : 1 ≤ (flat s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q11, List.length_append]
    simp [tok]
    omega

lemma q47 (k : ℕ) : tauT k ≠ [] := by
  rcases k with _ | _ | _ | k <;> simp [tauT]

lemma q55 (s : List ℕ) (hs : s ≠ []) : tau s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q26]
    intro h
    exact q47 k (List.append_eq_nil_iff.mp h).1

lemma q34 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : tau^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (q55 s hs)

lemma q48 (n : ℕ) : tau^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-! ### The fixed point -/

/-- Iterate n + 1 is 0 followed by the tokens tau^n(0 1). -/
lemma iter_eq (n : ℕ) : iter (n + 1) = 0 :: flat (tau^[n] [0, 1]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih,
      show 0 :: flat (tau^[n] [0, 1]) = [0] ++ flat (tau^[n] [0, 1]) from rfl, q13,
      q61 _ (q2 n _ q46), Function.iterate_succ_apply']
    rfl

/-- Y n: the word of the tokens tau^n(1). -/
def Y (n : ℕ) : List ℕ := flat (tau^[n] [1])

lemma q42 (n : ℕ) : tau^[n] [0] = [0] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, q10]; exact ih

lemma q1 (n : ℕ) : tau^[n + 2] [1] = tau^[n] [3] := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, q10]
  rfl

lemma q8 (n : ℕ) : tau^[n + 1] [3] = tau^[n] [3] ++ tau^[n] [0, 1] := by
  rw [Function.iterate_succ_apply, q10, show tauT 3 = [3] ++ [0, 1] from rfl,
    q4]

/-- The prefix 0 1 followed by Y n; it is iterate n + 1. -/
def P (n : ℕ) : List ℕ := 0 :: 1 :: Y n

lemma q19 (n : ℕ) : (P n).length = (Y n).length + 2 := by
  simp [P]

/-- Iterate n + 1 is 0 1 Y_n. -/
lemma iter_P (n : ℕ) : iter (n + 1) = P n := by
  rw [iter_eq, show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, q4, q12,
    q42]
  rfl

lemma q39 (n : ℕ) : Y n <+: Y (n + 1) := by
  rcases n with _ | _ | n
  · exact ⟨[0], rfl⟩
  · exact ⟨[0], rfl⟩
  · unfold Y
    rw [q1 n, show n + 2 + 1 = n + 1 + 2 from rfl, q1 (n + 1),
      q8, q12]
    exact List.prefix_append _ _

lemma q76 {m n : ℕ} (h : m ≤ n) : Y m <+: Y n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (q39 n)

lemma q25 (n : ℕ) : (Y n).length + 1 ≤ (Y (n + 1)).length := by
  rcases n with _ | _ | n
  · decide
  · decide
  · have h : (Y (n + 2 + 1)).length = (Y (n + 2)).length + (flat (tau^[n] [0, 1])).length := by
      unfold Y
      rw [show n + 2 + 1 = n + 1 + 2 from rfl, q1 (n + 1), q8,
        q12, List.length_append, q1 n]
    have := q32 (tau^[n] [0, 1]) (q34 n _ (by simp))
    show (Y (n + 2)).length + 1 ≤ (Y (n + 2 + 1)).length
    omega

lemma q40 (n : ℕ) : n + 2 ≤ (Y n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := q25 n
    omega

lemma q15 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma q27 {m n : ℕ} (h : m ≤ n) : P m <+: P n := by
  obtain ⟨t, ht⟩ := q76 h
  exact ⟨t, by rw [P, P, ← ht]; rfl⟩

/-- P n is a prefix of every iterate from iterate n + 1 on. -/
lemma stable (n m : ℕ) (h : n ≤ m) : P n <+: iter (m + 1) := by
  rw [iter_P]
  exact q27 h

lemma W_eq (n i : ℕ) (hi : i < (P n).length) : W i = (P n).getD i 0 := by
  unfold W
  have hi' : i < (P i).length := by have := q40 i; rw [q19]; omega
  rw [← q15 (stable i i le_rfl) hi']
  rcases le_total i n with h | h
  · exact q15 (q27 h) hi'
  · exact (q15 (q27 h) hi).symm

/-! ### The Perron root -/

lemma q35 : ∃ x : ℝ, 1.4655 ≤ x ∧ x ≤ 1.4656 ∧ x ^ 3 - x ^ 2 - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 1) (Set.Icc 1.4655 1.4656) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.4655 : ℝ) ≤ 1.4656 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 1.4655)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 1.4656) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, the root 1.46557... of x^3 - x^2 - 1. -/
noncomputable def lam : ℝ := Classical.choose q35

lemma q5 : 1.4655 ≤ lam ∧ lam ≤ 1.4656 ∧ lam ^ 3 - lam ^ 2 - 1 = 0 :=
  Classical.choose_spec q35

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := lam ^ 2 / 2

lemma q6 : 1.07384 ≤ cc ∧ cc ≤ 1.074 := by
  obtain ⟨h1, h2, -⟩ := q5
  unfold cc
  constructor <;> nlinarith

lemma q22 : 0.682 ≤ lam ^ 2 - lam ∧ lam ^ 2 - lam ≤ 0.6825 := by
  obtain ⟨h1, h2, -⟩ := q5
  constructor <;> nlinarith

/-! ### Deviation and weight of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

/-- For a list of tokens, the number of tokens 0 minus the number of other tokens. -/
noncomputable def ell (s : List ℕ) : ℝ := 2 * (s.count 0 : ℝ) - (s.length : ℝ)

/-- The deviation without its part along ell. -/
noncomputable def gp (s : List ℕ) : ℝ := g s + cc * ell s

lemma q18 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, List.sum_append, List.length_append]
  push_cast
  ring

lemma q71 (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma q65 (s : List ℕ) (hs : q7 s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 ∧
      s.length = s.count 0 + s.count 1 + s.count 2 + s.count 3 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q3 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [List.count_cons] <;> omega

lemma q20 (s : List ℕ) (hs : q7 s) :
    (tau s).count 0 = s.count 0 + s.count 3 ∧ (tau s).count 1 = s.count 3 ∧
      (tau s).count 2 = s.count 1 ∧ (tau s).count 3 = s.count 2 + s.count 3 := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q3 hs
    obtain ⟨h0, h1, h2, h3⟩ := ih hs'
    rw [q26, List.count_append, List.count_append, List.count_append, List.count_append]
    interval_cases k <;> simp [tauT, List.count_cons] <;> omega

lemma ell_tau (s : List ℕ) (hs : q7 s) : ell (tau s) = ell s := by
  obtain ⟨a0, a1, a2, a3⟩ := q20 s hs
  obtain ⟨-, l1⟩ := q65 s hs
  obtain ⟨-, l2⟩ := q65 (tau s) (q16 s)
  unfold ell
  rw [l1, l2, a0, a1, a2, a3]
  push_cast
  ring

lemma q73 (j : ℕ) (s : List ℕ) (hs : q7 s) : ell (tau^[j] s) = ell s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ell_tau _ (q2 j s hs), ih]

lemma q60 (x : ℕ) : |ell [x]| = 1 := by
  rcases x with _ | x <;> simp [ell]
  norm_num

lemma q30 (s : List ℕ) (hs : q7 s) :
    gp s = (1 - 2 * cc) * (s.count 1 : ℝ) + (2 - 2 * cc) * (s.count 2 : ℝ) +
      (3 - 2 * cc) * (s.count 3 : ℝ) := by
  obtain ⟨h1, h2⟩ := q65 s hs
  unfold gp g ell
  rw [h1, h2]
  push_cast
  ring

/-- The deviation without its part along ell satisfies the recurrence of the complex pair. -/
lemma gp_rec (s : List ℕ) (hs : q7 s) :
    gp (tau (tau s)) = (1 - lam) * gp (tau s) - (lam ^ 2 - lam) * gp s := by
  obtain ⟨-, -, hp⟩ := q5
  have hv := q16 s
  obtain ⟨-, a1, a2, a3⟩ := q20 s hs
  obtain ⟨-, b1, b2, b3⟩ := q20 (tau s) hv
  rw [q30 _ (q16 _), q30 _ hv, q30 _ hs, b1, b2, b3, a1, a2, a3]
  unfold cc
  push_cast
  linear_combination ((s.count 1 : ℝ) * (-1 - lam) + (s.count 2 : ℝ) * (-1 - lam) +
    (s.count 3 : ℝ) * (-2 - lam)) * hp

lemma gp_base (x : ℕ) (hx : x ≤ 3) : |gp [x]| ≤ 1.15 ∧ |gp (tauT x)| ≤ 1.15 * 1.1 := by
  obtain ⟨hc1, hc2⟩ := q6
  have e0 : gp [0] = 0 := by simp [gp, g, ell] <;> ring
  have e1 : gp [1] = 1 - 2 * cc := by simp [gp, g, ell] <;> ring
  have e2 : gp [2] = 2 - 2 * cc := by simp [gp, g, ell] <;> ring
  have e3 : gp [3] = 3 - 2 * cc := by simp [gp, g, ell] <;> ring
  have e4 : gp [3, 0, 1] = 4 - 4 * cc := by simp [gp, g, ell] <;> ring
  interval_cases x
  · rw [show tauT 0 = [0] from rfl, e0, abs_zero]
    constructor <;> norm_num
  · rw [show tauT 1 = [2] from rfl, e1, e2, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show tauT 2 = [3] from rfl, e2, e3, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show tauT 3 = [3, 0, 1] from rfl, e3, e4, abs_le, abs_le]
    constructor <;> constructor <;> linarith

lemma q64 : ∀ j, ∀ x, x ≤ 3 →
    |gp (tau^[j] [x])| ≤ 1.15 * 1.1 ^ j ∧ |gp (tau^[j + 1] [x])| ≤ 1.15 * 1.1 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := q5
  obtain ⟨hq1, hq2⟩ := q22
  intro j
  induction j with
  | zero =>
    intro x hx
    have h := gp_base x hx
    simp only [Function.iterate_zero, id, pow_zero, mul_one, zero_add, pow_one,
      Function.iterate_one, q10]
    exact h
  | succ j ih =>
    intro x hx
    refine ⟨(ih x hx).2, ?_⟩
    have hv : q7 (tau^[j] [x]) := q2 j _ (by intro y hy; simp at hy; omega)
    have e : tau^[j + 1 + 1] [x] = tau (tau (tau^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, gp_rec _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx
    have hp : 0 ≤ (1.1 : ℝ) ^ j := by positivity
    have hA : (lam - 1) * |gp (tau^[j + 1] [x])| ≤ (lam - 1) * (1.15 * 1.1 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : (lam ^ 2 - lam) * |gp (tau^[j] [x])| ≤ (lam ^ 2 - lam) * (1.15 * 1.1 ^ j) :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have hB' : (lam ^ 2 - lam) * (1.15 * 1.1 ^ j) ≤ 0.6825 * (1.15 * 1.1 ^ j) :=
      mul_le_mul_of_nonneg_right hq2 (by positivity)
    have e1' : (1.1 : ℝ) ^ (j + 1) = 1.1 ^ j * 1.1 := pow_succ _ _
    have e2' : (1.1 : ℝ) ^ (j + 1 + 1) = 1.1 ^ j * 1.1 * 1.1 := by rw [pow_succ, pow_succ]
    have hC : (lam - 1) * (1.15 * 1.1 ^ (j + 1)) ≤ 0.4656 * (1.15 * 1.1 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - lam) * gp (tau^[j + 1] [x]) - (lam ^ 2 - lam) * gp (tau^[j] [x])|
        ≤ |(1 - lam) * gp (tau^[j + 1] [x])| + |(lam ^ 2 - lam) * gp (tau^[j] [x])| := by
          have h := abs_add_le ((1 - lam) * gp (tau^[j + 1] [x]))
            (-((lam ^ 2 - lam) * gp (tau^[j] [x])))
          rwa [← sub_eq_add_neg, abs_neg] at h
      _ = (lam - 1) * |gp (tau^[j + 1] [x])| + (lam ^ 2 - lam) * |gp (tau^[j] [x])| := by
          rw [abs_mul, abs_mul, abs_of_neg (by linarith : 1 - lam < 0), neg_sub,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ lam ^ 2 - lam)]
      _ ≤ 1.15 * 1.1 ^ (j + 1 + 1) := by
          linarith [hA, hB, hB', hC, e1', e2', hp]

lemma q72 (j x : ℕ) (hx : x ≤ 3) : |g (tau^[j] [x])| ≤ 2.23 * 1.1 ^ j := by
  obtain ⟨hc1, hc2⟩ := q6
  have h1 := (q64 j x hx).1
  have hv : q7 [x] := by intro y hy; simp at hy; omega
  have he : ell (tau^[j] [x]) = ell [x] := q73 j [x] hv
  have hs := q60 x
  have e : g (tau^[j] [x]) = gp (tau^[j] [x]) - cc * ell (tau^[j] [x]) := by
    unfold gp
    ring
  have h3 : (1 : ℝ) ≤ 1.1 ^ j := one_le_pow₀ (by norm_num)
  rw [e, he]
  have h4 := abs_sub (gp (tau^[j] [x])) (cc * ell [x])
  rw [abs_mul, hs, abs_of_pos (by linarith : (0 : ℝ) < cc)] at h4
  linarith

/-! ### Prefixes of token lists -/

lemma q36 (j : ℕ) : ∀ u v, tau^[j] (u ++ v) = tau^[j] u ++ tau^[j] v :=
  q4 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma q57 (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, y ≤ 3 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, q7 ys → ∀ i ≤ (T ys).length,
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
    obtain ⟨hy, hv'⟩ := q3 hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h, List.take_zero, hnil]
      simpa [g] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q18,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, q18]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

lemma g_list (J : ℕ) : ∀ u : List ℕ, q7 u →
    |g (tau^[J] u)| ≤ u.length * (2.23 * 1.1 ^ J) := by
  intro u
  induction u with
  | nil =>
    intro _
    rw [q48]
    simp [g]
  | cons y u ih =>
    intro hu
    obtain ⟨hy, hu'⟩ := q3 hu
    rw [show y :: u = [y] ++ u from rfl, q4, q18, List.length_append]
    have a1 := q72 J y hy
    have a2 := ih hu'
    have a3 := abs_add_le (g (tau^[J] [y])) (g (tau^[J] u))
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linarith

/-- |g| over the prefixes of tau^J(x). -/
lemma q43 (J : ℕ) : ∀ x, x ≤ 3 → ∀ i ≤ (tau^[J] [x]).length,
    |g ((tau^[J] [x]).take i)| ≤ 67 * 1.1 ^ J := by
  obtain ⟨hc1, hc2⟩ := q6
  induction J with
  | zero =>
    intro x hx i hi
    simp only [Function.iterate_zero, id, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [List.take_succ_cons, List.take_zero, q71]
      rw [abs_le]
      interval_cases x <;> norm_num <;> constructor <;> linarith
  | succ J ih =>
    intro x hx i hi
    have hp : 0 ≤ (1.1 : ℝ) ^ J := by positivity
    have e : tau^[J + 1] [x] = tau^[J] (tauT x) := by
      rw [Function.iterate_succ_apply, q10]
    rw [e] at hi ⊢
    obtain ⟨q, hq, hq'⟩ := q57 (tau^[J]) (q36 J) _ (by positivity) ih (tauT x)
      (q21 x) i hi
    have hlen : (tauT x).length ≤ 3 := by
      rcases x with _ | _ | _ | x <;> simp [tauT]
    have hvq : q7 ((tauT x).take q) := by
      intro y hy
      exact q21 x y (List.mem_of_mem_take hy)
    have hfirst : |g (tau^[J] ((tauT x).take q))| ≤ 3 * (2.23 * 1.1 ^ J) := by
      have h := g_list J _ hvq
      have hl : (((tauT x).take q).length : ℝ) ≤ 3 := by
        have : ((tauT x).take q).length ≤ 3 := by rw [List.length_take]; omega
        exact_mod_cast this
      have hpos : 0 ≤ 2.23 * (1.1 : ℝ) ^ J := by positivity
      nlinarith
    have htri : |g ((tau^[J] (tauT x)).take i)| ≤
        |g (tau^[J] ((tauT x).take q))| + 67 * 1.1 ^ J := by
      have := abs_sub_abs_le_abs_sub (g ((tau^[J] (tauT x)).take i))
        (g (tau^[J] ((tauT x).take q)))
      linarith
    rw [pow_succ]
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma q31 (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

lemma q79 (k : ℕ) : gL (tok k) = g [k] := by
  simp [gL, g, tok, List.count_replicate, List.count_cons]

lemma gL_flat (s : List ℕ) : gL (flat s) = g s := by
  induction s with
  | nil => simp [gL, g, flat]
  | cons k s ih =>
    rw [q11, q31, q79, ih, show k :: s = [k] ++ s from rfl, q18]

lemma q49 (k : ℕ) (hk : k ≤ 3) (r : ℕ) : |gL ((tok k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := q6
  rcases r with _ | r
  · simp [gL]
  · obtain ⟨m, hm, e⟩ : ∃ m, m ≤ 3 ∧ (tok k).take (r + 1) = 1 :: List.replicate m 0 :=
      ⟨min r k, by omega, by simp [tok, List.take_replicate]⟩
    have hg : gL (1 :: List.replicate m 0) = m - cc := by
      simp [gL, List.count_replicate, List.count_cons]
    rw [e, hg, abs_le]
    have h2 : (m : ℝ) ≤ 3 := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> linarith

lemma q59 : ∀ S : List ℕ, q7 S → ∀ t ≤ (flat S).length,
    ∃ i ≤ S.length, |gL ((flat S).take t) - g (S.take i)| ≤ 3 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [flat] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := q3 hv
    rw [q11] at ht ⊢
    rw [List.length_append] at ht
    rcases le_or_gt t (tok k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g] using q49 k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (tok k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q31, q79,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, q18]
      have : g [k] + gL ((flat S).take (t - (tok k).length)) - (g [k] + g (S.take i)) =
          gL ((flat S).take (t - (tok k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

lemma q38 (J : ℕ) : Y (J + 2) = flat (tau^[J] [3]) := by
  unfold Y
  rw [q1]

/-- Over the prefixes of P (J + 2), |g| <= 67 1.1^J + 4. -/
lemma q9 (J N : ℕ) (hN : N ≤ (P (J + 2)).length) :
    |gL ((P (J + 2)).take N)| ≤ 67 * 1.1 ^ J + 4 := by
  obtain ⟨hc1, hc2⟩ := q6
  have hp : 0 ≤ (1.1 : ℝ) ^ J := by positivity
  rw [q19] at hN
  rcases N with _ | _ | N
  · simp only [List.take_zero, gL, List.count_nil, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    linarith
  · show |gL ((P (J + 2)).take 1)| ≤ 67 * 1.1 ^ J + 4
    have e : gL ((P (J + 2)).take 1) = 1 := by simp [P, gL]
    rw [e, abs_one]
    linarith
  · rw [q38] at hN
    rw [P, q38, List.take_succ_cons, List.take_succ_cons,
      show (0 :: 1 :: (flat (tau^[J] [3])).take N) =
        [0, 1] ++ (flat (tau^[J] [3])).take N from rfl, q31]
    obtain ⟨i, hi, hi'⟩ := q59 _ (q2 J _ q14) N (by omega)
    have h := q43 J 3 (by norm_num) i hi
    have h0 : gL [0, 1] = 1 - cc := by simp [gL]
    have h1 := abs_sub_abs_le_abs_sub (gL ((flat (tau^[J] [3])).take N))
      (g ((tau^[J] [3]).take i))
    have h2 := abs_add_le (gL [0, 1]) (gL ((flat (tau^[J] [3])).take N))
    have h3 : |gL [0, 1]| ≤ 1 := by
      rw [h0, abs_le]
      constructor <;> linarith
    linarith

/-! ### The length of the words Y -/

/-- The weight of a token: 0 for the token 0 and lam^(k-1) for the token k >= 1. -/
noncomputable def wt (k : ℕ) : ℝ := if k = 0 then 0 else lam ^ (k - 1)

/-- The weight of a token list; tau multiplies it by lam. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma q23 (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma Phi_tau (s : List ℕ) (hs : q7 s) : Phi (tau s) = lam * Phi s := by
  obtain ⟨-, -, hp⟩ := q5
  induction s with
  | nil => simp [Phi, tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q3 hs
    rw [q26, q23, ih hs', show k :: s = [k] ++ s from rfl, q23, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, tauT, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hp | linear_combination hp

lemma q77 (J : ℕ) : Phi (tau^[J] [3]) = lam ^ (J + 2) := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (q2 J _ q14), ih, pow_succ]
    ring

lemma q37 (s : List ℕ) (hs : q7 s) : 1.86 * Phi s ≤ ((flat s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := q5
  induction s with
  | nil => simp [Phi, flat]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q3 hs
    rw [q11, List.length_append, show k :: s = [k] ++ s from rfl, q23]
    push_cast
    have := ih hs'
    have hk' : 1.86 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, tok] <;> norm_num <;> nlinarith
    linarith

lemma q52 (J : ℕ) : 1.86 * lam ^ (J + 2) ≤ ((Y (J + 2)).length : ℝ) := by
  rw [q38, ← q77 J]
  exact q37 _ (q2 J _ q14)

lemma q41 {m n : ℕ} (h : m ≤ n) : (P m).length ≤ (P n).length :=
  (q27 h).length_le

/-! ### Counting along the fixed point -/

lemma q66 (n : ℕ) : ∀ x ∈ P n, x ≤ 1 := by
  intro x hx
  simp only [P, Y, List.mem_cons] at hx
  rcases hx with hx | hx | hx
  · omega
  · omega
  · simp only [flat, List.mem_flatMap, tok, List.mem_cons, List.mem_replicate] at hx
    obtain ⟨k, -, hk⟩ := hx
    omega

lemma W_le (i : ℕ) : W i ≤ 1 := by
  have hi : i < (P i).length := by have := q40 i; rw [q19]; omega
  rw [W_eq i i hi, List.getD_eq_getElem _ _ hi]
  exact q66 _ _ (List.getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma q80 (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q54 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma q45 (n N : ℕ) (hN : N ≤ (P n).length) :
    Z N = ((P n).take N).count 0 ∧ O N = ((P n).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (P n).length := by omega
    have hW : W N = (P n)[N] := by rw [W_eq n N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [q80, q54, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma D_eq (n N : ℕ) (hN : N ≤ (P n).length) : D N = gL ((P n).take N) := by
  obtain ⟨h1, h2⟩ := q45 n N hN
  simp [D, gL, h1, h2]

lemma q33 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [q54, q80]
    have := W_le N
    split_ifs <;> omega

lemma q62 (J : ℕ) (hJ : 17 ≤ J) : 123 * 1.1 ^ J + 8 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := q5
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.4655 : ℝ) ^ 17 ≤ lam ^ 17 := pow_le_pow_left₀ (by norm_num) hl1 17
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ lam ^ J := by positivity
    nlinarith

lemma q24 : (P 18).length = 2469 := by decide +kernel

lemma q28 (J : ℕ) : 1.4655 * lam ^ J ≤ lam ^ (J + 1) := by
  obtain ⟨hl1, -, -⟩ := q5
  have hp : 0 ≤ lam ^ J := by positivity
  rw [pow_succ]
  nlinarith

lemma q58 (J : ℕ) (L N : ℝ) (hL : 1.86 * lam ^ (J + 1) ≤ L) (hLN : L + 1 < N) :
    2.7258 * lam ^ J < N := by
  obtain ⟨hl1, -, -⟩ := q5
  have h2 := q28 J
  have hp : 0 ≤ lam ^ J := by positivity
  linarith

/-- For N > 2469 there is a q81 J >= 17 with 2.7258 lam^J < N and |D(N)| <= 67 1.1^J + 4. -/
lemma q81 (N : ℕ) (hN : 2469 < N) :
    ∃ J, 17 ≤ J ∧ 2.7258 * lam ^ J < (N : ℝ) ∧ |D N| ≤ 67 * 1.1 ^ J + 4 := by
  have hex : ∃ J, N ≤ (P (J + 2)).length :=
    ⟨N, by have := q40 (N + 2); rw [q19]; omega⟩
  classical
  have hJN : N ≤ (P (Nat.find hex + 2)).length := Nat.find_spec hex
  have h18 := q24
  have hJ17 : 17 ≤ Nat.find hex := by
    by_contra h
    have := q41 (show Nat.find hex + 2 ≤ 18 by omega)
    omega
  have hmin : (P (Nat.find hex + 1)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at this
    omega
  have hlen := q52 (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at hlen
  rw [q19] at hmin
  refine ⟨Nat.find hex, hJ17, ?_, ?_⟩
  · exact q58 _ _ _ hlen
      (by exact_mod_cast (show (Y (Nat.find hex + 1)).length + 1 < N by omega))
  · rw [D_eq (Nat.find hex + 2) N hJN]
    exact q9 _ N hJN

/-- Over every prefix of W longer than 2469 letters, |D| < N / 5. -/
lemma q67 (N : ℕ) (hN : 2469 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := q81 N hN
  have hp := q62 J hJ
  linarith

/-- |D(N)|^2 <= 100000 N for every N >= 1. -/
lemma D_sq (N : ℕ) (hN : 1 ≤ N) : D N ^ 2 ≤ 100000 * N := by
  obtain ⟨hl1, hl2, -⟩ := q5
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases le_or_gt N 2469 with h | h
  · have h18 := q24
    have hb : |gL ((P 18).take N)| ≤ 67 * 1.1 ^ 16 + 4 :=
      q9 16 N (by show N ≤ (P 18).length; omega)
    rw [D_eq 18 N (by omega)]
    have h1 : |gL ((P 18).take N)| ≤ 312 := by
      have : (67 : ℝ) * 1.1 ^ 16 + 4 ≤ 312 := by norm_num
      exact le_trans hb this
    have h2 : gL ((P 18).take N) ^ 2 ≤ 312 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    clear hb h1 h18
    generalize gL ((P 18).take N) = x at h2 ⊢
    nlinarith
  · obtain ⟨J, hJ, hNr, hD⟩ := q81 N h
    have hp : 0 ≤ (1.1 : ℝ) ^ J := by positivity
    have h1 : D N ^ 2 ≤ (67 * 1.1 ^ J + 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h2 : ((1.1 : ℝ) ^ J) ^ 2 ≤ lam ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
    have h3 : (1 : ℝ) ≤ 1.1 ^ J := one_le_pow₀ (by norm_num)
    have h4 : (67 * 1.1 ^ J + 4) ^ 2 ≤ 5041 * ((1.1 : ℝ) ^ J) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 552 * 1.1 ^ J + 16)]
    have hlp : 0 ≤ lam ^ J := by positivity
    clear hD
    linarith

/-! ### The positions of 1 -/

/-- The limit, 1 + c = 1 + lam^2/2 = 2.07397... -/
noncomputable def m1 : ℝ := 1 + cc

lemma q44 : 2.07384 ≤ m1 ∧ m1 ≤ 2.074 := by
  obtain ⟨hc1, hc2⟩ := q6
  unfold m1
  constructor <;> linarith

lemma q17 : (setOf (fun i => W i = 1)).Infinite := by
  obtain ⟨hc1, hc2⟩ := q6
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have q63 : ∀ j, O (B + 1 + j) = O (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 1 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, q54, if_neg hno, ih, add_zero]
  have h := q67 (B + 1 + (5 * O (B + 1) + 2500)) (by omega)
  have hs := q33 (B + 1 + (5 * O (B + 1) + 2500))
  rw [q63] at hs
  unfold D at h
  rw [q63, abs_lt] at h
  obtain ⟨-, h2⟩ := h
  have hZ : (Z (B + 1 + (5 * O (B + 1) + 2500)) : ℝ) =
      ((B + 1 + (5 * O (B + 1) + 2500) : ℕ) : ℝ) - O (B + 1) := by
    have : (O (B + 1) : ℝ) + Z (B + 1 + (5 * O (B + 1) + 2500)) =
        ((B + 1 + (5 * O (B + 1) + 2500) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hZ] at h2
  generalize ho : (O (B + 1) : ℝ) = z at h2
  have hz0 : 0 ≤ z := by rw [← ho]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (5 * O (B + 1) + 2500) : ℕ) : ℝ) = (B : ℝ) + 1 + (5 * z + 2500) := by
    rw [← ho]; push_cast; ring
  rw [hz'] at h2
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_le_mul_of_nonneg_right hc2 hz0
  clear q63 hs hZ ho hz' hB
  nlinarith [hP]

lemma q53 (n : ℕ) (hn : 1 ≤ n) : O (a n) = n ∧ Z (a n) = a n - n := by
  have hinf := q17
  have hOp : O (Nat.nth (fun i => W i = 1) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hO1 : O (a n) = n := by
    unfold a
    rw [q54, if_pos hWp, hOp]
    omega
  refine ⟨hO1, ?_⟩
  have := q33 (a n)
  omega

/-- At the n-th 1, m n - a(n) = -D. -/
lemma a_dev (n : ℕ) (hn : 1 ≤ n) : m1 * n - a n = -D (a n) := by
  obtain ⟨hO, hZ⟩ := q53 n hn
  have hle : n ≤ a n := by have := q33 (a n); omega
  unfold D m1
  rw [hZ, hO]
  push_cast [hle]
  ring

/-- A linear scan of a word, checking 107400 n < 100000 (t + 1) < 307384 n at the n-th letter 1,
with t + 1 its position. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, o =>
    if x = 1 then decide (107400 * (o + 1) < 100000 * (t + 1) ∧
      100000 * (t + 1) < 307384 * (o + 1)) && chk l (t + 1) (o + 1)
    else chk l (t + 1) o

lemma q75 : ∀ (L : List ℕ) (t o : ℕ), chk L t o = true →
    ∀ i < L.length, L.getD i 0 = 1 →
      107400 * (o + (L.take (i + 1)).count 1) < 100000 * (t + i + 1) ∧
        100000 * (t + i + 1) < 307384 * (o + (L.take (i + 1)).count 1) := by
  intro L
  induction L with
  | nil =>
    intro t o _ i hi
    simp at hi
  | cons x l ih =>
    intro t o h i hi hx
    by_cases h1 : x = 1
    · subst h1
      have h' : (107400 * (o + 1) < 100000 * (t + 1) ∧ 100000 * (t + 1) < 307384 * (o + 1)) ∧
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

lemma q74 : chk (P 18) 0 0 = true := by decide +kernel

lemma q50 (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 2469) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q44
  obtain ⟨hO, hZ⟩ := q53 n hn
  have hinf := q17
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 1) (n - 1) with ht
  have hlen := q24
  have hW : (P 18).getD t 0 = 1 := by rw [← W_eq 18 t (by omega)]; exact hWp
  have hc := q75 (P 18) 0 0 q74 t (by omega) hW
  have hO' : ((P 18).take (t + 1)).count 1 = n := by
    rw [← (q45 18 (t + 1) (by omega)).2, ← ha', hO]
  rw [hO'] at hc
  simp only [zero_add] at hc
  have q29 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : (107400 : ℝ) * n < 100000 * (a n) := by
    rw [ha']
    exact_mod_cast hc.1
  have hc2 : (100000 : ℝ) * (a n) < 307384 * n := by
    rw [ha']
    exact_mod_cast hc.2
  have h1 : (a n : ℝ) / n < 3.07384 := by
    rw [div_lt_iff₀ q29]
    linarith
  have h2 : 1.074 < (a n : ℝ) / n := by
    rw [lt_div_iff₀ q29]
    linarith
  constructor <;> linarith

lemma q51 (n : ℕ) (hn : 1 ≤ n) (ha : 2469 < a n) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := q6
  have hD := q67 (a n) ha
  obtain ⟨hO, hZ⟩ := q53 n hn
  have hle : n ≤ a n := by have := q33 (a n); omega
  have q29 : (0 : ℝ) < n := by exact_mod_cast hn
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
  have hQ1 : 1.07384 * (n : ℝ) ≤ cc * n := mul_le_mul_of_nonneg_right hc1 q29.le
  have hQ2 : cc * (n : ℝ) ≤ 1.074 * n := mul_le_mul_of_nonneg_right hc2 q29.le
  constructor
  · rw [lt_div_iff₀ q29]
    linarith
  · rw [div_lt_iff₀ q29]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 2.07..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (2.07 ≤ m ∧ m < 2.08) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q44
  have q78 : ∀ n : ℕ, 1 ≤ n → -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
    intro n hn
    rcases le_or_gt (a n) 2469 with h | h
    · exact q50 n hn h
    · exact q51 n hn h
  refine ⟨m1, ⟨by linarith, by linarith⟩, ?_, q78⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (100000 * 4 / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (100000 * 4)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have q29 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hO, hZ⟩ := q53 n hn
  have hle : n ≤ a n := by have := q33 (a n); omega
  have hsq := D_sq (a n) (le_trans hn hle)
  have hb := q78 n hn
  have ha4 : (a n : ℝ) ≤ 4 * n := by
    have h1 : (a n : ℝ) / n < 3.0741 := by linarith [hb.1]
    rw [div_lt_iff₀ q29] at h1
    linarith
  have hdev := a_dev n hn
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m1 = D (a n) / n := by
    have : (a n : ℝ) = m1 * n + D (a n) := by linarith
    rw [this]
    field_simp
    ring
  have key : ((a n : ℝ) / n - m1) ^ 2 = D (a n) ^ 2 / (n : ℝ) ^ 2 := by
    rw [e, div_pow]
  rw [key, div_le_div_iff₀ (by positivity) q29]
  have hD3 : D (a n) ^ 2 ≤ 100000 * (4 * n) := by
    have : (100000 : ℝ) * (a n) ≤ 100000 * (4 * n) := by linarith
    linarith
  nlinarith [hD3, q29]

end OMA.S_oeis_a288696

theorem OMA.solution : type_of% @OMA.S_oeis_a288696.main :=
  OMA.S_oeis_a288696.conjecture
