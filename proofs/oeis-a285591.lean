import OMAStatements.S_oeis_a285591
import Mathlib

-- Problem: A285591: Positions of 1 in A285589
-- Credit: @neutroxium

namespace OMA.Proof_oeis_a285591
open OMA.S_oeis_a285591

/-!
Proof outline.

1. The words `iter (2k)` (k at least 1) are nested, and so are their reductions, so `A285589` may be
   read off any long enough `reduce (iter (2k))`.
2. `reduce` applied to `w.flatMap sigma` is a two state transducer `red`: it emits one letter 1 for
   each letter of `w`, and its number of letters 0 is the number of ones of `w` plus the number of
   maximal runs of ones of `w`.
3. On every initial segment of every `iter m`, two linear functionals `Psi` and `Del` of the letter
   and run counts are bounded by a constant times the square root of the length.
4. Hence a word `Q` that starts `reduce (iter (2k))` and contains n letters 1 has length
   `(1 + sqrt (4/5)) n` up to an error of order the square root of the length.
-/

/-- Words over the letters 0 and 1. -/
def Bin (w : List ℕ) : Prop := ∀ x ∈ w, x = 0 ∨ x = 1

lemma bin_tail {x : ℕ} {w : List ℕ} (h : Bin (x :: w)) : Bin w :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

lemma bin_sig (w : List ℕ) : Bin (w.flatMap sigma) := by
  intro x hx
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.1 hx
  cases y with
  | zero => simp [sigma] at hy; omega
  | succ y => simp [sigma] at hy; omega

lemma iter_succ (m : ℕ) : iter (m + 1) = (iter m).flatMap sigma := by
  simp only [iter, Function.iterate_succ_apply']

lemma bin_iter (m : ℕ) : Bin (iter m) := by
  cases m with
  | zero => intro x hx; simp [iter] at hx; omega
  | succ m => rw [iter_succ]; exact bin_sig _

lemma two_mul_length_le (w : List ℕ) : 2 * w.length ≤ (w.flatMap sigma).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have : 2 ≤ (sigma x).length := by cases x <;> simp [sigma]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

lemma pow_le_length_iter (m : ℕ) : 2 ^ m ≤ (iter m).length := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    have := two_mul_length_le (iter m)
    rw [iter_succ, pow_succ]
    omega

/-! ### Nesting of the even iterates and of their reductions -/

/-- The square of the morphism. -/
def tau (w : List ℕ) : List ℕ := (w.flatMap sigma).flatMap sigma

lemma tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp only [tau, List.flatMap_append]

lemma iter_two_succ (k : ℕ) : iter (2 * (k + 1)) = tau (iter (2 * k)) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, iter_succ, iter_succ, tau]

lemma iter_ext (k : ℕ) : ∃ rest, iter (2 * (k + 2)) = iter (2 * (k + 1)) ++ 1 :: rest := by
  have h1 : tau [1] = 1 :: [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1] := rfl
  induction k with
  | zero =>
    have h2 : iter 2 = [0] ++ [1] ++ [1, 0, 0, 1, 1, 0] := rfl
    have h0 : tau [0] = iter 2 := rfl
    refine ⟨[1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1] ++ tau [1, 0, 0, 1, 1, 0], ?_⟩
    rw [iter_two_succ]
    show tau (iter 2) = iter 2 ++ _
    conv_lhs => rw [h2]
    rw [tau_append, tau_append, h0, h1, List.append_assoc, List.cons_append]
  | succ k ih =>
    obtain ⟨rest, h⟩ := ih
    refine ⟨[1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1] ++ tau rest, ?_⟩
    rw [iter_two_succ (k + 2)]
    conv_lhs => rw [h, ← List.singleton_append, tau_append, tau_append, h1, ← iter_two_succ]
    rfl

lemma getLast_iter (k : ℕ) : (iter (2 * (k + 1))).getLast? = some 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 ih
    have h0 : tau [0] = [0, 1, 1, 0, 0, 1, 1] ++ [0] := rfl
    rw [iter_two_succ, hl, tau_append, h0, ← List.append_assoc, List.getLast?_concat]

lemma reduce_append (v : List ℕ) :
    ∀ u : List ℕ, u.getLast? ≠ some 1 → reduce (u ++ 1 :: v) = reduce u ++ reduce (1 :: v)
  | [], _ => by simp [reduce]
  | [x], h => by
    have hx : x ≠ 1 := by simpa using h
    simp [reduce, hx]
  | x :: y :: t, h => by
    have h2 : (y :: t).getLast? ≠ some 1 := by simpa [List.getLast?_cons_cons] using h
    have h3 : t.getLast? ≠ some 1 := by
      cases t with
      | nil => simp
      | cons z s => simpa [List.getLast?_cons_cons] using h2
    by_cases hxy : x = y
    · have := reduce_append v t h3
      simp only [List.cons_append, reduce, if_pos hxy, this]
    · have := reduce_append v (y :: t) h2
      rw [List.cons_append] at this
      simp only [List.cons_append, reduce, if_neg hxy, this]

lemma reduce_ext (k : ℕ) : reduce (iter (2 * (k + 1))) <+: reduce (iter (2 * (k + 2))) := by
  obtain ⟨rest, h⟩ := iter_ext k
  rw [h, reduce_append]
  · exact List.prefix_append _ _
  · rw [getLast_iter]; simp

lemma reduce_mono {k l : ℕ} (hk : 1 ≤ k) (h : k ≤ l) :
    reduce (iter (2 * k)) <+: reduce (iter (2 * l)) := by
  induction l, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ l hl ih =>
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    exact ih.trans (reduce_ext j)

lemma length_le_two_mul_reduce : ∀ w : List ℕ, w.length ≤ 2 * (reduce w).length
  | [] => by simp
  | [x] => by simp [reduce]
  | x :: y :: t => by
    by_cases h : x = y
    · have := length_le_two_mul_reduce t
      simp only [reduce, if_pos h, List.length_cons]
      omega
    · have := length_le_two_mul_reduce (y :: t)
      rw [List.length_cons] at this
      simp only [reduce, if_neg h, List.length_cons]
      omega

lemma mem_reduce : ∀ w : List ℕ, ∀ z ∈ reduce w, z ∈ w
  | [], z, hz => by simp [reduce] at hz
  | [x], z, hz => by simpa [reduce] using hz
  | x :: y :: t, z, hz => by
    by_cases h : x = y
    · simp only [reduce, if_pos h, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_reduce t z hz))
    · simp only [reduce, if_neg h, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_reduce (y :: t) z hz)

lemma lt_length_reduce {i k : ℕ} (h : i < 2 ^ k) (hk : 1 ≤ k) :
    i < (reduce (iter (2 * k))).length := by
  have h1 := length_le_two_mul_reduce (iter (2 * k))
  have h2 := pow_le_length_iter (2 * k)
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h3
  omega

lemma getD_of_isPrefix {u v : List ℕ} (h : u <+: v) {j d : ℕ} (hj : j < u.length) :
    u.getD j d = v.getD j d := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hj]

lemma A_eq {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) (h : i ≤ (reduce (iter (2 * k))).length) :
    A285589 i = (reduce (iter (2 * k))).getD (i - 1) 2 := by
  have hs : 1 ≤ Nat.size i := Nat.size_pos.2 hi
  have hlt := lt_length_reduce (Nat.lt_size_self i) hs
  unfold A285589
  rw [getD_of_isPrefix (reduce_mono hs (le_max_right k _)) (by omega),
    getD_of_isPrefix (reduce_mono hk (le_max_left k (Nat.size i))) (by omega)]

/-! ### The action of `reduce` after the morphism -/

/-- `red p w` is the reduction of the image of `w`, preceded by a letter 0 when `p` holds. -/
def red : Bool → List ℕ → List ℕ
  | p, [] => if p then [0] else []
  | p, 0 :: w => (if p then [0, 1] else [1]) ++ red false w
  | _, _ :: w => [0, 1] ++ red true w

lemma reduce_sig (w : List ℕ) :
    reduce (w.flatMap sigma) = red false w ∧ reduce (0 :: w.flatMap sigma) = red true w := by
  induction w with
  | nil => simp [reduce, red]
  | cons x w ih =>
    cases x with
    | zero => constructor <;> simp [sigma, reduce, red, ih.1]
    | succ x => constructor <;> simp [sigma, reduce, red, ih.2]

/-- Number of maximal runs of the letter `c`; the flag says that a run is already open. -/
def R (c : ℕ) : Bool → List ℕ → ℕ
  | p, [] => p.toNat
  | p, x :: w => if x = c then R c true w else p.toNat + R c false w

lemma count_red {w : List ℕ} (h : Bin w) :
    ∀ p, (red p w).count 1 = w.length ∧ (red p w).count 0 = w.count 1 + R 1 p w := by
  induction w with
  | nil => intro p; cases p <;> simp [red, R]
  | cons x w ih =>
    intro p
    rcases h x List.mem_cons_self with rfl | rfl
    · have := ih (bin_tail h) false
      cases p <;> simp [red, R, this.1, this.2]
      omega
    · have := ih (bin_tail h) true
      simp [red, R, this.1, this.2]
      omega

lemma count_add {u : List ℕ} (h : Bin u) : u.count 0 + u.count 1 = u.length := by
  induction u with
  | nil => simp
  | cons x w ih =>
    have := ih (bin_tail h)
    rcases h x List.mem_cons_self with rfl | rfl <;> simp <;> omega

lemma count_sig {u : List ℕ} (h : Bin u) :
    (u.flatMap sigma).count 0 = 2 * u.count 1 ∧ (u.flatMap sigma).count 1 = 2 * u.length := by
  induction u with
  | nil => simp
  | cons x w ih =>
    have := ih (bin_tail h)
    rcases h x List.mem_cons_self with rfl | rfl <;>
      simp [sigma, this.1, this.2] <;> omega

lemma R_sig {u : List ℕ} (h : Bin u) :
    ∀ q, R 1 q (u.flatMap sigma) = R 0 q u + u.count 1 := by
  induction u with
  | nil => intro q; simp [R]
  | cons x w ih =>
    intro q
    rcases h x List.mem_cons_self with rfl | rfl
    · simp [sigma, R, ih (bin_tail h) true]
    · simp [sigma, R, ih (bin_tail h) false]
      omega

lemma R_alternate {u : List ℕ} (h : Bin u) :
    R 1 true u ≤ R 0 false u + 1 ∧ R 0 false u ≤ R 1 true u ∧
      R 0 true u ≤ R 1 false u + 1 ∧ R 1 false u ≤ R 0 true u := by
  induction u with
  | nil => simp [R]
  | cons x w ih =>
    have := ih (bin_tail h)
    rcases h x List.mem_cons_self with rfl | rfl <;> simp [R] <;> omega

lemma R_near {u : List ℕ} (h : Bin u) :
    R 1 false u ≤ R 0 false u + 1 ∧ R 0 false u ≤ R 1 false u + 1 := by
  cases u with
  | nil => simp [R]
  | cons x w =>
    have := R_alternate (bin_tail h)
    rcases h x List.mem_cons_self with rfl | rfl <;> simp [R] <;> omega

lemma R_bounds (c : ℕ) (b : List ℕ) :
    ∀ p : Bool, p.toNat ≤ R c p b ∧ R c p b ≤ p.toNat + b.length := by
  induction b with
  | nil => intro p; simp [R]
  | cons x w ih =>
    intro p
    have h1 := ih true
    have h2 := ih false
    have h3 := Bool.toNat_le p
    simp only [Bool.toNat_true, Bool.toNat_false] at h1 h2
    simp only [R, List.length_cons]
    split_ifs <;> omega

lemma R_append (c : ℕ) (u v : List ℕ) :
    ∀ p : Bool, R c p u ≤ R c p (u ++ v) ∧ R c p (u ++ v) ≤ R c p u + v.length := by
  induction u with
  | nil => intro p; simpa [R] using R_bounds c v p
  | cons x w ih =>
    intro p
    have h1 := ih true
    have h2 := ih false
    simp only [List.cons_append, R]
    split_ifs <;> omega

/-! ### Two functionals of square root size on initial segments -/

/-- The functional belonging to the eigenvalue 1. -/
noncomputable def Psi (w : List ℕ) : ℝ :=
  5 * (R 1 false w : ℝ) - 2 * (w.count 0 : ℝ) - (w.count 1 : ℝ)

/-- The functional belonging to the eigenvalue 1 - sqrt 5. -/
noncomputable def Del (w : List ℕ) : ℝ :=
  (w.count 1 : ℝ) - (1 + Real.sqrt 5) / 2 * (w.count 0 : ℝ)

lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt_five_bounds : 2236 / 1000 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 2237 / 1000 := by
  have h1 := sqrt_five_sq
  have h2 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

lemma Psi_sig {u : List ℕ} (h : Bin u) : |Psi (u.flatMap sigma) - Psi u| ≤ 5 := by
  have h2 := count_sig h
  have h4 := R_near h
  have h5 : (R 1 false u : ℝ) ≤ R 0 false u + 1 := by exact_mod_cast h4.1
  have h6 : (R 0 false u : ℝ) ≤ R 1 false u + 1 := by exact_mod_cast h4.2
  unfold Psi
  rw [R_sig h false, h2.1, h2.2, ← count_add h, abs_le]
  push_cast
  constructor <;> linarith

lemma Del_sig {u : List ℕ} (h : Bin u) :
    Del (u.flatMap sigma) = (1 - Real.sqrt 5) * Del u := by
  have h2 := count_sig h
  unfold Del
  rw [h2.1, h2.2, ← count_add h]
  push_cast
  linear_combination (-(u.count 0 : ℝ) / 2) * sqrt_five_sq

lemma Psi_tail (u r : List ℕ) (hr : r.length ≤ 3) : |Psi (u ++ r) - Psi u| ≤ 30 := by
  have h1 := R_append 1 u r false
  have h2 : (R 1 false u : ℝ) ≤ R 1 false (u ++ r) := by exact_mod_cast h1.1
  have h3 : (R 1 false (u ++ r) : ℝ) ≤ R 1 false u + 3 := by
    exact_mod_cast le_trans h1.2 (Nat.add_le_add_left hr _)
  have h4 : (r.count 0 : ℝ) ≤ 3 := by exact_mod_cast le_trans List.count_le_length hr
  have h5 : (r.count 1 : ℝ) ≤ 3 := by exact_mod_cast le_trans List.count_le_length hr
  have h6 : (0 : ℝ) ≤ r.count 0 := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ r.count 1 := Nat.cast_nonneg _
  unfold Psi
  rw [List.count_append, List.count_append, abs_le]
  push_cast
  constructor <;> linarith

lemma Del_tail (u r : List ℕ) (hr : r.length ≤ 3) : |Del (u ++ r) - Del u| ≤ 9 := by
  have h4 : (r.count 0 : ℝ) ≤ 3 := by exact_mod_cast le_trans List.count_le_length hr
  have h5 : (r.count 1 : ℝ) ≤ 3 := by exact_mod_cast le_trans List.count_le_length hr
  have h6 : (0 : ℝ) ≤ r.count 0 := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ r.count 1 := Nat.cast_nonneg _
  have hs := sqrt_five_bounds
  unfold Del
  rw [List.count_append, List.count_append, abs_le]
  push_cast
  constructor <;> nlinarith

lemma split_sig (w : List ℕ) : ∀ P, P <+: w.flatMap sigma →
    ∃ u r, u <+: w ∧ P = u.flatMap sigma ++ r ∧ r.length ≤ 3 := by
  induction w with
  | nil =>
    intro P hP
    have : P = [] := by simpa using hP
    exact ⟨[], [], List.prefix_refl _, by simp [this], by simp⟩
  | cons x w ih =>
    intro P hP
    rw [List.flatMap_cons] at hP
    by_cases hl : P.length < (sigma x).length
    · have : (sigma x).length ≤ 4 := by cases x <;> simp [sigma]
      exact ⟨[], P, List.nil_prefix, by simp, by omega⟩
    · have h1 : sigma x <+: P :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hP (by omega)
      obtain ⟨P', rfl⟩ := h1
      rw [List.prefix_append_right_inj] at hP
      obtain ⟨u, r, hu, rfl, hr⟩ := ih P' hP
      exact ⟨x :: u, r, by simpa using hu, by simp, hr⟩

lemma Psi_Del_bound (n : ℕ) : ∀ m P, P.length = n → P <+: iter m →
    |Psi P| ≤ 200 * Real.sqrt n ∧ |Del P| ≤ 100 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m P hn hP
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have : P = [] := List.length_eq_zero_iff.1 (by omega)
      subst this h0
      simp [Psi, Del, R]
    have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast h0)
    have hs := sqrt_five_bounds
    cases m with
    | zero =>
      have : P = [0] := hP.eq_of_length (by
        have := hP.length_le
        simp [iter] at this ⊢
        omega)
      subst this
      simp [Psi, Del, R]
      constructor
      · linarith
      · rw [abs_of_nonneg (by positivity)]
        linarith
    | succ m =>
      rw [iter_succ] at hP
      obtain ⟨u, r, hu, rfl, hr⟩ := split_sig _ _ hP
      have h2 : 2 * u.length ≤ n := by
        have := two_mul_length_le u
        rw [List.length_append] at hn
        omega
      have hb : Bin u := fun x hx => bin_iter m x (hu.subset hx)
      obtain ⟨hP1, hD1⟩ := ih u.length (by omega) m u rfl hu
      have h2' : 2 * (u.length : ℝ) ≤ n := by exact_mod_cast h2
      have hu0 : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
      have h3 : Real.sqrt u.length ≤ 3 / 4 * Real.sqrt n := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        linarith
      have h4 : (Real.sqrt 5 - 1) * Real.sqrt u.length ≤ 7 / 8 * Real.sqrt n := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hu0]
        have h5 : (Real.sqrt 5 - 1) ^ 2 ≤ 153 / 100 := by nlinarith [sqrt_five_sq]
        have h6 := mul_le_mul_of_nonneg_right h5 hu0
        linarith
      constructor
      · have h5 := abs_le.1 (Psi_tail (u.flatMap sigma) r hr)
        have h6 := abs_le.1 (Psi_sig hb)
        have h7 := abs_le.1 hP1
        rw [abs_le]
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
      · have h5 := Del_tail (u.flatMap sigma) r hr
        have h6 : |Del (u.flatMap sigma)| ≤ (Real.sqrt 5 - 1) * (100 * Real.sqrt u.length) := by
          rw [Del_sig hb, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt 5 - 1)]
          exact mul_le_mul_of_nonneg_left hD1 (by linarith)
        have h7 := abs_sub_abs_le_abs_sub (Del (u.flatMap sigma ++ r)) (Del (u.flatMap sigma))
        linarith

lemma count_bound {m : ℕ} {P : List ℕ} (hP : P <+: iter m) :
    |((P.count 1 : ℝ) + R 1 false P) - Real.sqrt (4 / 5) * P.length| ≤
      80 * Real.sqrt P.length := by
  obtain ⟨h1, h2⟩ := Psi_Del_bound _ m P rfl hP
  have hb : Bin P := fun x hx => bin_iter m x (hP.subset hx)
  have hs := sqrt_five_bounds
  have hc : Real.sqrt (4 / 5) = 2 * Real.sqrt 5 / 5 := by
    have : (2 * Real.sqrt 5 / 5) ^ 2 = 4 / 5 := by
      rw [div_pow, mul_pow, sqrt_five_sq]; norm_num
    rw [← this, Real.sqrt_sq (by positivity)]
  have key : ((P.count 1 : ℝ) + R 1 false P) - Real.sqrt (4 / 5) * P.length =
      Psi P / 5 + (6 - 2 * Real.sqrt 5) / 5 * Del P := by
    rw [hc, ← count_add hb]
    unfold Psi Del
    push_cast
    linear_combination (-(P.count 0 : ℝ) / 5) * sqrt_five_sq
  have h3 : |(6 - 2 * Real.sqrt 5) / 5 * Del P| ≤ 31 / 100 * (100 * Real.sqrt P.length) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (6 - 2 * Real.sqrt 5) / 5)]
    exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by norm_num)
  have h4 : |Psi P / 5| ≤ 40 * Real.sqrt P.length := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  have h5 := abs_add_le (Psi P / 5) ((6 - 2 * Real.sqrt 5) / 5 * Del P)
  have h6 := Real.sqrt_nonneg (P.length : ℝ)
  rw [key]
  linarith

/-! ### The length of an initial segment of the reduced word -/

lemma split_red (w : List ℕ) : ∀ p Q, Q <+: red p w →
    ∃ P T, P <+: w ∧ red p P = Q ++ T ∧ T.length ≤ 3 := by
  induction w with
  | nil =>
    intro p Q ⟨T, hT⟩
    refine ⟨[], T, List.prefix_refl _, hT.symm, ?_⟩
    have h1 := congrArg List.length hT
    have h2 : (red p []).length ≤ 1 := by cases p <;> simp [red]
    rw [List.length_append] at h1
    omega
  | cons x w ih =>
    intro p Q hQ
    obtain ⟨b, s, h2, hr⟩ :
        ∃ (b : List ℕ) (s : Bool), b.length ≤ 2 ∧ ∀ v, red p (x :: v) = b ++ red s v := by
      cases x with
      | zero =>
        cases p
        · exact ⟨[1], false, by simp, fun v => by simp [red]⟩
        · exact ⟨[0, 1], false, by simp, fun v => by simp [red]⟩
      | succ x => exact ⟨[0, 1], true, by simp, fun v => by simp [red]⟩
    rw [hr] at hQ
    by_cases hl : Q.length ≤ b.length
    · have h1 : Q <+: b ++ red s [] :=
        (List.prefix_of_prefix_length_le hQ (List.prefix_append _ _) hl).trans
          (List.prefix_append _ _)
      obtain ⟨T, hT⟩ := h1
      refine ⟨[x], T, by simp, by rw [hr, hT], ?_⟩
      have h3 := congrArg List.length hT
      have h4 : (red s []).length ≤ 1 := by cases s <;> simp [red]
      simp only [List.length_append] at h3
      omega
    · have h1 : b <+: Q :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hQ (by omega)
      obtain ⟨Q', rfl⟩ := h1
      rw [List.prefix_append_right_inj] at hQ
      obtain ⟨P, T, hP, hR, hT⟩ := ih s Q' hQ
      exact ⟨x :: P, T, by simpa using hP, by rw [hr, hR, List.append_assoc], hT⟩

lemma length_bound {j : ℕ} {Q : List ℕ} (hQ : Q <+: reduce (iter (2 * (j + 1))))
    (h0 : 1 ≤ Q.length) :
    |(Q.length : ℝ) - (1 + Real.sqrt (4 / 5)) * (Q.count 1 : ℝ)| ≤
      200 * Real.sqrt Q.length := by
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, iter_succ, (reduce_sig _).1] at hQ
  obtain ⟨P, T, hP, hR, hT⟩ := split_red _ _ _ hQ
  have hb : Bin P := fun x hx => bin_iter _ x (hP.subset hx)
  have hb' : Bin (red false P) := by
    rw [← (reduce_sig P).1]
    exact fun x hx => bin_sig P x (mem_reduce _ x hx)
  have hc := count_red hb false
  have h1 : Q.length + T.length = P.count 1 + R 1 false P + P.length := by
    rw [← List.length_append, ← hR, ← count_add hb', hc.1, hc.2]
  have h2 : P.length = Q.count 1 + T.count 1 := by
    rw [← hc.1, hR, List.count_append]
  have h3 : T.count 1 ≤ 3 := le_trans List.count_le_length hT
  have h4 : Q.count 1 ≤ Q.length := List.count_le_length
  have h5 : P.length ≤ 4 * Q.length := by omega
  have h6 : Real.sqrt P.length ≤ 2 * Real.sqrt Q.length := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    exact_mod_cast h5
  have h7 : (1 : ℝ) ≤ Real.sqrt Q.length := Real.one_le_sqrt.2 (by exact_mod_cast h0)
  have h1' : (Q.length : ℝ) + T.length = P.count 1 + R 1 false P + P.length := by
    exact_mod_cast h1
  have h2' : (P.length : ℝ) = Q.count 1 + T.count 1 := by exact_mod_cast h2
  have h3' : (T.count 1 : ℝ) ≤ 3 := by exact_mod_cast h3
  have hT' : (T.length : ℝ) ≤ 3 := by exact_mod_cast hT
  have h8 : (0 : ℝ) ≤ T.count 1 := Nat.cast_nonneg _
  have h9 : (0 : ℝ) ≤ T.length := Nat.cast_nonneg _
  have hc0 := Real.sqrt_nonneg (4 / 5)
  have hc1 : Real.sqrt (4 / 5) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have h10 := mul_le_mul_of_nonneg_right hc1 h8
  have h11 := mul_nonneg hc0 h8
  have hA := abs_le.1 (count_bound hP)
  have key : (Q.length : ℝ) - (1 + Real.sqrt (4 / 5)) * (Q.count 1 : ℝ) =
      (((P.count 1 : ℝ) + R 1 false P) - Real.sqrt (4 / 5) * P.length) -
        T.length + (T.count 1 + Real.sqrt (4 / 5) * T.count 1) := by
    rw [show (Q.count 1 : ℝ) = P.length - T.count 1 by linarith,
      show (Q.length : ℝ) = P.count 1 + R 1 false P + P.length - T.length by linarith]
    ring
  rw [key, abs_le]
  constructor <;> linarith [hA.1, hA.2]

/-! ### Counting the positions of the letter 1 -/

lemma count_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ (reduce (iter (2 * k))).length) :
    Nat.count (fun i => 1 ≤ i ∧ A285589 i = 1) (j + 1) =
      ((reduce (iter (2 * k))).take j).count 1 := by
  induction j with
  | zero => simp [Nat.count_succ]
  | succ j ih =>
    have hj' : j < (reduce (iter (2 * k))).length := hj
    have hA : A285589 (j + 1) = (reduce (iter (2 * k)))[j] := by
      rw [A_eq hk (by omega) hj, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj']
    rw [Nat.count_succ, ih (by omega), List.take_succ_eq_append_getElem hj', List.count_append,
      List.count_singleton]
    simp [hA]

lemma infinite_ones : {i : ℕ | 1 ≤ i ∧ A285589 i = 1}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ : ∃ M, M = hfin.toFinset.card := ⟨_, rfl⟩
  have h1 := Nat.count_le_card hfin ((reduce (iter (2 * (M + 1)))).length + 1)
  rw [count_eq (by omega) _ le_rfl, List.take_length, ← hM] at h1
  have h2 : (reduce (iter (2 * (M + 1)))).count 1 = (iter (2 * M + 1)).length := by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, iter_succ, (reduce_sig _).1]
    exact (count_red (bin_iter _) false).1
  have h3 := pow_le_length_iter (2 * M + 1)
  have h4 : 2 * M + 1 < 2 ^ (2 * M + 1) := Nat.lt_two_pow_self
  omega

lemma error_bound (n : ℕ) (hn : 1 ≤ n) :
    ‖(a n : ℝ) / n - (1 + Real.sqrt (4 / 5))‖ ≤ 80000 / Real.sqrt n := by
  have hmem : 1 ≤ a n ∧ A285589 (a n) = 1 := Nat.nth_mem_of_infinite infinite_ones (n - 1)
  have hcnt : Nat.count (fun i => 1 ≤ i ∧ A285589 i = 1) (a n) = n - 1 :=
    Nat.count_nth_of_infinite infinite_ones (n - 1)
  obtain ⟨N, hN⟩ : ∃ N, N = a n := ⟨_, rfl⟩
  rw [← hN] at hmem hcnt ⊢
  obtain ⟨j, hj⟩ : ∃ j, Nat.size N = j + 1 :=
    ⟨Nat.size N - 1, by have := Nat.size_pos.2 hmem.1; omega⟩
  have hlt : N < (reduce (iter (2 * (j + 1)))).length :=
    lt_length_reduce (hj ▸ Nat.lt_size_self N) (by omega)
  have hq : ((reduce (iter (2 * (j + 1)))).take N).count 1 = n := by
    rw [← count_eq (by omega) N hlt.le, Nat.count_succ, hcnt, if_pos hmem]
    omega
  have hlen : ((reduce (iter (2 * (j + 1)))).take N).length = N :=
    List.length_take_of_le hlt.le
  have hb := length_bound (List.take_prefix N (reduce (iter (2 * (j + 1)))))
    (by rw [hlen]; exact hmem.1)
  rw [hq, hlen] at hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc0 := Real.sqrt_nonneg (4 / 5)
  have hc1 : Real.sqrt (4 / 5) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hNN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have h4 : (N : ℝ) ≤ 160000 * n := by
    by_cases h : 400 ≤ Real.sqrt N
    · have h5 := (abs_le.1 hb).2
      have h6 : 400 * Real.sqrt N ≤ N := by nlinarith
      have h7 := mul_le_mul_of_nonneg_right hc1 hn0.le
      linarith
    · have h5 : (N : ℝ) ≤ 160000 := by nlinarith
      linarith
  have h5 : Real.sqrt N ≤ 400 * Real.sqrt n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn0.le]
    linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  rw [Real.norm_eq_abs, div_sub' hn0.ne', abs_div, abs_of_pos hn0,
    div_le_div_iff₀ hn0 hsn, mul_comm (n : ℝ) (1 + Real.sqrt (4 / 5))]
  have h6 : |(N : ℝ) - (1 + Real.sqrt (4 / 5)) * n| ≤ 80000 * Real.sqrt n := by linarith
  have h7 := mul_le_mul_of_nonneg_right h6 hsn.le
  rwa [mul_assoc, hnn] at h7

theorem main_proof :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
      (nhds (1 + Real.sqrt (4 / 5))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.eventually_atTop.2 ⟨1, error_bound⟩) ?_
  exact Filter.Tendsto.const_div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) _

end OMA.Proof_oeis_a285591

theorem OMA.solution : type_of% @OMA.S_oeis_a285591.main :=
  OMA.Proof_oeis_a285591.main_proof
