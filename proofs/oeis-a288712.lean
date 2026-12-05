import OMAStatements.S_oeis_a288712
import Mathlib

/-!
Proof idea. Every iterate is a concatenation of the 2-blocks A = 00 and B = 10, and on blocks
the mapping is the Fibonacci morphism A -> BA, B -> A (`step_code`). Write
G(v) = (1 - √5) #A(v) + 2 #B(v); then G(τ v) = ((1 - √5)/2) G(v), and every prefix of τ v is
τ (prefix of v), possibly followed by one B. By induction on the iterate, G of every prefix lies
in [-2, 1 + √5]. In the binary word the ones sit exactly at the starts of the B-blocks, so at the
n-th zero p we get n + #B(first ⌈p/2⌉ blocks) = p, and the invariant gives
3 - 2√5 ≤ (√5 - 1) n - p ≤ 3 - √5. This gives the limit and, with p an integer at n = 1,
both strict inequalities.
-/

namespace OMA.P288712

open OMA.S_oeis_a288712 Filter Topology

/-- Blocks: `false` is the block 00 and `true` the block 10. -/
def code : List Bool → List ℕ
  | [] => []
  | false :: t => 0 :: 0 :: code t
  | true :: t => 1 :: 0 :: code t

/-- The mapping on blocks: 00 -> (10)(00), 10 -> (00). -/
def tau : List Bool → List Bool
  | [] => []
  | false :: t => true :: false :: tau t
  | true :: t => false :: tau t

lemma step_code (u : List Bool) : step (code u) = code (tau u) := by
  induction u with
  | nil => rfl
  | cons b t ih =>
    cases b
    · show step (0 :: 0 :: code t) = 1 :: 0 :: 0 :: 0 :: code (tau t)
      rw [← ih]; rfl
    · show step (1 :: 0 :: code t) = 0 :: 0 :: code (tau t)
      rw [← ih]; rfl

/-- The iterates on blocks. -/
def T : ℕ → List Bool
  | 0 => [false]
  | k + 1 => tau (T k)

lemma w_eq (k : ℕ) : w k = code (T k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (w k) = code (tau (T k))
    rw [ih, step_code]

lemma tau_append (u v : List Bool) : tau (u ++ v) = tau u ++ tau v := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp [tau, ih]

lemma code_append (u v : List Bool) : code (u ++ v) = code u ++ code v := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp [code, ih]

lemma tau_prefix {u v : List Bool} (h : u <+: v) : tau u <+: tau v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨tau t, (tau_append u t).symm⟩

lemma code_prefix {u v : List Bool} (h : u <+: v) : code u <+: code v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨code t, (code_append u t).symm⟩

lemma T_prefix (k : ℕ) : T k <+: T (k + 2) := by
  induction k with
  | zero => exact ⟨[true, false], rfl⟩
  | succ k ih => exact tau_prefix ih

lemma T_prefix_odd {i K : ℕ} (h : i ≤ K) : T (2 * i + 1) <+: T (2 * K + 1) := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih =>
    refine ih.trans ?_
    have := T_prefix (2 * K + 1)
    rwa [show 2 * K + 1 + 2 = 2 * (K + 1) + 1 by ring] at this

lemma count_bool (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp <;> omega

lemma tau_counts (u : List Bool) :
    (tau u).count false = u.length ∧ (tau u).count true = u.count false := by
  induction u with
  | nil => simp [tau]
  | cons b t ih =>
    obtain ⟨h1, h2⟩ := ih
    cases b <;> simp [tau, h1, h2]

lemma length_tau (u : List Bool) : (tau u).length = u.length + u.count false := by
  have h := count_bool (tau u)
  have h2 := tau_counts u
  omega

lemma length_T_pos (k : ℕ) : 1 ≤ (T k).length := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    show 1 ≤ (tau (T k)).length
    rw [length_tau]; omega

lemma count_false_T (k : ℕ) : 1 ≤ (T k).count false := by
  cases k with
  | zero => simp [T]
  | succ k =>
    show 1 ≤ (tau (T k)).count false
    rw [(tau_counts _).1]
    exact length_T_pos k

lemma length_T (k : ℕ) : k + 1 ≤ (T k).length := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    show k + 2 ≤ (tau (T k)).length
    rw [length_tau]
    have := count_false_T k
    omega

lemma length_code (u : List Bool) : (code u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp [code, ih] <;> ring

/-- Odd positions of the binary word are 0. -/
lemma code_odd (u : List Bool) (j : ℕ) : (code u).getD (2 * j + 1) 0 = 0 := by
  induction u generalizing j with
  | nil => rfl
  | cons b t ih =>
    cases j with
    | zero => cases b <;> rfl
    | succ j =>
      have e : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
      cases b <;> simp only [code, e, List.getD_cons_succ] <;> exact ih j

/-- Zeros among the first N letters, against the B-blocks among the first ⌈N/2⌉ blocks. -/
lemma zeros_code (u : List Bool) (N : ℕ) :
    ((code u).take N).count 0 + (u.take ((N + 1) / 2)).count true = min N (2 * u.length) := by
  induction u generalizing N with
  | nil => simp [code]
  | cons b t ih =>
    rcases N with _ | _ | N
    · simp
    · cases b <;> simp [code] <;> omega
    · have e : (N + 2 + 1) / 2 = (N + 1) / 2 + 1 := by omega
      have := ih N
      rw [e]
      cases b <;> simp [code, List.take_succ_cons] <;> omega

/-- The discrepancy functional, doubled. -/
noncomputable def G (u : List Bool) : ℝ :=
  (1 - Real.sqrt 5) * (u.count false : ℝ) + 2 * (u.count true : ℝ)

lemma G_append (u v : List Bool) : G (u ++ v) = G u + G v := by
  simp only [G, List.count_append]; push_cast; ring

lemma G_tau (u : List Bool) : G (tau u) = (1 - Real.sqrt 5) / 2 * G u := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := tau_counts u
  have h3 := count_bool u
  have e1 : ((tau u).count false : ℝ) = u.count false + u.count true := by
    rw [h1, ← h3]; push_cast; ring
  have e2 : ((tau u).count true : ℝ) = u.count false := by rw [h2]
  simp only [G]
  rw [e1, e2]
  linear_combination (-(u.count false : ℝ) / 2) * hs

lemma decomp (V : List Bool) (j : ℕ) :
    ∃ m, (tau V).take j = tau (V.take m) ∨ (tau V).take j = tau (V.take m) ++ [true] := by
  induction V generalizing j with
  | nil => exact ⟨0, Or.inl (by simp [tau])⟩
  | cons b V ih =>
    cases b with
    | false =>
      rcases j with _ | _ | j
      · exact ⟨0, Or.inl (by simp [tau])⟩
      · exact ⟨0, Or.inr (by simp [tau])⟩
      · obtain ⟨m, hm⟩ := ih j
        refine ⟨m + 1, ?_⟩
        rcases hm with hm | hm
        · left; simp [tau, hm]
        · right; simp [tau, hm]
    | true =>
      rcases j with _ | j
      · exact ⟨0, Or.inl (by simp [tau])⟩
      · obtain ⟨m, hm⟩ := ih j
        refine ⟨m + 1, ?_⟩
        rcases hm with hm | hm
        · left; simp [tau, hm]
        · right; simp [tau, hm]

lemma sqrt5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 7 / 3 := by
  constructor
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (7 / 3 : ℝ) = Real.sqrt ((7 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma inv (k j : ℕ) : -2 ≤ G ((T k).take j) ∧ G ((T k).take j) ≤ 1 + Real.sqrt 5 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs2, hs3⟩ := sqrt5_bounds
  induction k generalizing j with
  | zero =>
    rcases j with _ | j
    · simp [T, G]; linarith
    · simp [T, G]; constructor <;> linarith
  | succ k ih =>
    show -2 ≤ G ((tau (T k)).take j) ∧ G ((tau (T k)).take j) ≤ 1 + Real.sqrt 5
    obtain ⟨m, hm⟩ := decomp (T k) j
    obtain ⟨hL, hU⟩ := ih m
    have hA := mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 5 - 1 by linarith) (sub_nonneg.mpr hU)
    have hB := mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 5 - 1 by linarith)
      (show (0 : ℝ) ≤ G ((T k).take m) + 2 by linarith)
    rcases hm with hm | hm
    · rw [hm, G_tau]
      constructor <;> nlinarith
    · rw [hm, G_append, G_tau]
      have h1 : G [true] = 2 := by simp [G]
      rw [h1]
      constructor <;> nlinarith

/-- The final real inequality. -/
lemma bound (s P J b I : ℝ) (hs : s ^ 2 = 5) (hs2 : 2 < s) (hs3 : s < 3)
    (hI : I = (1 - s) * (J - b) + 2 * b) (hIlo : -2 ≤ I) (hIhi : I ≤ 1 + s)
    (hPJ1 : P ≤ 2 * J) (hPJ2 : 2 * J ≤ P + 1) :
    3 - 2 * s ≤ (s - 1) * (P - b) - P ∧ (s - 1) * (P - b) - P ≤ 3 - s := by
  have e : 4 * ((s - 1) * (P - b) - P) = 4 * (s - 2) * (P - 2 * J) - (6 - 2 * s) * I := by
    rw [hI]; linear_combination 2 * (J - b) * hs
  have h1 := mul_nonneg (show (0 : ℝ) ≤ s - 2 by linarith) (show (0 : ℝ) ≤ P - 2 * J + 1 by linarith)
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 6 - 2 * s by linarith) (show (0 : ℝ) ≤ 1 + s - I by linarith)
  have h3 := mul_nonneg (show (0 : ℝ) ≤ s - 2 by linarith) (show (0 : ℝ) ≤ 2 * J - P by linarith)
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 6 - 2 * s by linarith) (show (0 : ℝ) ≤ I + 2 by linarith)
  constructor <;> nlinarith

/-! ### Reading the letters -/

lemma A_eq {i K : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ K) :
    A288711 i = (w (2 * K + 1)).getD (i - 1) 0 := by
  unfold A288711
  rw [w_eq, w_eq]
  have hpre := code_prefix (T_prefix_odd h2)
  have hlen : i - 1 < (code (T (2 * i + 1))).length := by
    rw [length_code]; have := length_T (2 * i + 1); omega
  obtain ⟨t, ht⟩ := hpre
  rw [← ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

lemma count_eq (K q : ℕ) (hq : q ≤ K) :
    Nat.count (fun i => 1 ≤ i ∧ A288711 i = 0) (q + 1) = ((w (2 * K + 1)).take q).count 0 := by
  induction q with
  | zero => simp [Nat.count_succ]
  | succ q ih =>
    rw [Nat.count_succ, ih (by omega)]
    have hA := A_eq (i := q + 1) (K := K) (by omega) hq
    simp only [Nat.add_sub_cancel] at hA
    have hlen : q < (w (2 * K + 1)).length := by
      rw [w_eq, length_code]; have := length_T (2 * K + 1); omega
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hlen]
    have hg : (w (2 * K + 1)).getD q 0 = (w (2 * K + 1))[q] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    by_cases h0 : (w (2 * K + 1))[q] = 0
    · have : A288711 (q + 1) = 0 := by rw [hA, hg, h0]
      simp [this, h0]
    · have : A288711 (q + 1) ≠ 0 := by rw [hA, hg]; exact h0
      simp [this, h0]

lemma infinite_zeros : {i | 1 ≤ i ∧ A288711 i = 0}.Infinite := by
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 2) := fun x y h => by simp at h; omega
  refine Set.infinite_of_injective_forall_mem hinj (fun j => ?_)
  refine ⟨by omega, ?_⟩
  show (w (2 * (2 * j + 2) + 1)).getD (2 * j + 2 - 1) 0 = 0
  rw [w_eq, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
  exact code_odd _ j

/-- The core estimate: 3 - 2√5 ≤ (√5 - 1) n - a(n) ≤ 3 - √5. -/
lemma core (n : ℕ) (hn : 1 ≤ n) :
    3 - 2 * Real.sqrt 5 ≤ (Real.sqrt 5 - 1) * n - a n ∧
      (Real.sqrt 5 - 1) * n - a n ≤ 3 - Real.sqrt 5 := by
  have hinf := infinite_zeros
  have hPp := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcnt := Nat.count_nth_of_infinite hinf (n - 1)
  have ha : a n = Nat.nth (fun i => 1 ≤ i ∧ A288711 i = 0) (n - 1) := rfl
  set P := Nat.nth (fun i => 1 ≤ i ∧ A288711 i = 0) (n - 1) with hPdef
  have hc1 : Nat.count (fun i => 1 ≤ i ∧ A288711 i = 0) (P + 1) = n := by
    rw [Nat.count_succ, hcnt, if_pos hPp]; omega
  rw [count_eq P P le_rfl, w_eq] at hc1
  set V := T (2 * P + 1) with hV
  have hVlen : 2 * P + 2 ≤ V.length := length_T (2 * P + 1)
  have hz := zeros_code V P
  rw [min_eq_left (by omega), hc1] at hz
  set J := (P + 1) / 2 with hJ
  have hJlen : (V.take J).length = J := by rw [List.length_take]; omega
  have hcb := count_bool (V.take J)
  rw [hJlen] at hcb
  obtain ⟨hIlo, hIhi⟩ := inv (2 * P + 1) J
  rw [← hV] at hIlo hIhi
  set b := (V.take J).count true with hb
  set c := (V.take J).count false with hc
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs2, hs3⟩ := sqrt5_bounds
  have hPr : (P : ℝ) = n + b := by exact_mod_cast hz.symm
  have hcr : (c : ℝ) = J - b := by
    have : (c : ℝ) + b = J := by exact_mod_cast hcb
    linarith
  have hJ1 : (P : ℝ) ≤ 2 * J := by
    have : P ≤ 2 * J := by omega
    exact_mod_cast this
  have hJ2 : 2 * (J : ℝ) ≤ P + 1 := by
    have : 2 * J ≤ P + 1 := by omega
    exact_mod_cast this
  have key := bound (Real.sqrt 5) P J b (G (V.take J)) hs hs2 (by linarith)
    (by simp only [G]; rw [← hc, ← hb, hcr]) hIlo hIhi hJ1 hJ2
  rw [ha]
  have hn' : (n : ℝ) = P - b := by linarith
  rw [hn']
  exact key

end OMA.P288712

open OMA.S_oeis_a288712 OMA.P288712 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288712.main := by
  obtain ⟨hs2, hs3⟩ := sqrt5_bounds
  set s := Real.sqrt 5 with hs
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ => (-1 + s) - (3 - s) / (n : ℝ)) atTop (𝓝 (-1 + s)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (3 - s))
    have h2 : Tendsto (fun n : ℕ => (-1 + s) + (2 * s - 3) / (n : ℝ)) atTop (𝓝 (-1 + s)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * s - 3))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨-, hU⟩ := core n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (-1 + s) - (3 - s) / n = ((s - 1) * n - (3 - s)) / n := by
        field_simp; ring
      rw [e]
      exact (div_le_div_iff_of_pos_right hnpos).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨hL, -⟩ := core n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (-1 + s) + (2 * s - 3) / n = ((s - 1) * n + (2 * s - 3)) / n := by
        field_simp; ring
      rw [e]
      exact (div_le_div_iff_of_pos_right hnpos).mpr (by linarith)
  · intro n hn
    obtain ⟨hL, hU⟩ := core n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (-1 + s) - (a n : ℝ) / n = ((s - 1) * n - a n) / n := by
      field_simp; ring
    rw [e]
    constructor
    · rw [lt_div_iff₀ hnpos]
      by_cases h1 : n = 1
      · subst h1
        have hP : (a 1 : ℝ) ≤ 2 := by
          have : (a 1 : ℝ) < 3 := by push_cast at hL; linarith
          have : a 1 < 3 := by exact_mod_cast this
          have : a 1 ≤ 2 := by omega
          exact_mod_cast this
        push_cast; linarith
      · have : (2 : ℝ) ≤ n := by
          have : 2 ≤ n := by omega
          exact_mod_cast this
        linarith
    · rw [div_lt_iff₀ hnpos]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
