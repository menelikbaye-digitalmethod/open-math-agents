import OMAStatements.S_oeis_a250761

/-!
Proof of the conjectured formulas of A250761 (7 X (n+1) arrays with entries 0..2, nondecreasing
x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction).

Walks. For a relation `Q` on a finite type, `wk761 Q m s` counts the walks with `m` steps that
start at `s`, by the recursion `wk761 Q (m + 1) s = Sum_{t, Q s t} wk761 Q m t`; the number of
all walks with `m` steps is `Sum_s wk761 Q m s` (`walk_sum761`, `walk_total761`).

Columns. Reading an array column by column, it is valid iff each pair of neighbouring columns
`s`, `t` satisfies `RC s t` (`isValid_iff_col`), so `a n = Sum_s wk761 RC n s` (`a_col`). With
`d = t - s`, condition (a) says that `d` is nondecreasing down the rows and condition (b) gives
`d 0 + d 1 ≥ 0`, so `d 1 ≥ |d 0|` and every row below row 0 is nondecreasing. Hence a column `t`
different from `s` that can follow `s` has a strictly larger bottom entry (`RC_lt`), and the
bottom entry (0, 1 or 2) can rise at most twice. With `b761 s` the number of such successors
and `c761 s` the number of chains of two such steps, induction gives
`wk761 RC m s = 1 + m b761 s + C(m,2) c761 s` (`wk761_closed`), and summing over the 3^7
columns `a n = 2187 + n B + C(n,2) C` (`a_formula`).

Rows. Reading the array row by row, it is a walk of 6 steps between rows (`isValid_iff_row`),
so `a 1` and `a 2` are walk counts over rows of 2 and 3 entries. Coding rows in base 3, stage
tables of the walk counts are checked by `decide +kernel` and give `a 1 = 9585` and
`a 2 = 22197`. The two linear equations give `B = 7398` and `C = 5214` (`solve761`), hence
`a n = 2607 n^2 + 4791 n + 2187` for all `n` (`a_closed`). The recurrence follows by
substitution and the generating function by comparing coefficients.
-/

namespace OMA.Helpers

open OMA.S_oeis_a250761 Finset

section Walk

variable {α : Type*}

/-- `f` is a walk for `Q`: consecutive entries are related. -/
def IsWalk761 (Q : α → α → Prop) {m : ℕ} (f : Fin (m + 1) → α) : Prop :=
  ∀ j : Fin m, Q (f j.castSucc) (f j.succ)

instance (Q : α → α → Prop) [DecidableRel Q] {m : ℕ} (f : Fin (m + 1) → α) :
    Decidable (IsWalk761 Q f) := by
  unfold IsWalk761
  infer_instance

theorem isWalk761_cons (Q : α → α → Prop) {m : ℕ} (x : α) (g : Fin (m + 1) → α) :
    IsWalk761 Q (Fin.cons x g : Fin (m + 2) → α) ↔ Q x (g 0) ∧ IsWalk761 Q g := by
  unfold IsWalk761
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]

variable [Fintype α] [DecidableEq α]

/-- The number of walks with `m` steps for the relation `Q` that start at `s`. -/
def wk761 (Q : α → α → Prop) [DecidableRel Q] : ℕ → α → ℕ
  | 0, _ => 1
  | m + 1, s => ∑ t, if Q s t then wk761 Q m t else 0

/-- Fibre decomposition of a count along a map `φ`. -/
theorem sum_fiber761 {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ] (φ : β → γ)
    (P : γ → Prop) [DecidablePred P] (W : β → Prop) [DecidablePred W] :
    (∑ b, if P (φ b) ∧ W b then 1 else 0 : ℕ) =
      ∑ c, if P c then ∑ b, (if W b ∧ φ b = c then 1 else 0) else 0 := by
  have h : ∀ b, (if P (φ b) ∧ W b then 1 else 0 : ℕ) =
      ∑ c, if P c then (if W b ∧ φ b = c then 1 else 0) else 0 := by
    intro b
    rw [Finset.sum_eq_single (φ b)]
    · by_cases hP : P (φ b) <;> by_cases hW : W b <;> simp [hP, hW]
    · intro c _ hc
      have : φ b ≠ c := fun h => hc h.symm
      simp [this]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hP : P c
  · simp only [hP, if_true]
  · simp only [hP, if_false, Finset.sum_const_zero]

theorem walk_sum761 (Q : α → α → Prop) [DecidableRel Q] (m : ℕ) (s : α) :
    (∑ f : Fin (m + 1) → α, if IsWalk761 Q f ∧ f 0 = s then 1 else 0) = wk761 Q m s := by
  induction m generalizing s with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ (fun x => if x = s then 1 else 0)]
    · simp [wk761]
    · intro f
      exact if_congr ⟨fun h => h.2, fun h => ⟨fun j => j.elim0, h⟩⟩ rfl rfl
  | succ m ih =>
    rw [Fintype.sum_equiv (Fin.consEquiv fun _ => α).symm _
      (fun p => if (Q p.1 (p.2 0) ∧ IsWalk761 Q p.2) ∧ p.1 = s then 1 else 0)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · simp only [and_true]
        rw [sum_fiber761 (fun g : Fin (m + 1) → α => g 0) (Q s) (IsWalk761 Q), wk761]
        exact Finset.sum_congr rfl fun t _ => by rw [ih]
      · intro x _ hx
        exact Finset.sum_eq_zero fun g _ => if_neg (fun h => hx h.2)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro f
      have hf : IsWalk761 Q f ↔ Q (f 0) (Fin.tail f 0) ∧ IsWalk761 Q (Fin.tail f) := by
        have := isWalk761_cons Q (f 0) (Fin.tail f)
        rwa [Fin.cons_self_tail] at this
      exact if_congr (and_congr hf Iff.rfl) rfl rfl

theorem walk_total761 (Q : α → α → Prop) [DecidableRel Q] (m : ℕ) :
    (∑ f : Fin (m + 1) → α, if IsWalk761 Q f then 1 else 0) = ∑ s, wk761 Q m s := by
  have h := sum_fiber761 (fun f : Fin (m + 1) → α => f 0) (fun _ => True) (IsWalk761 Q)
  rw [← Finset.sum_congr rfl fun s _ => walk_sum761 Q m s]
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun f _ => if_congr (by simp) rfl rfl
  · exact Finset.sum_congr rfl fun s _ => if_pos trivial

end Walk

/-! ### Columns -/

/-- A column of an array (its 7 entries, top to bottom). -/
abbrev Col761 := Fin 7 → Fin 3

/-- Neighbouring columns `s` (column j) and `t` (column j+1) satisfy both conditions. -/
def RC (s t : Col761) : Prop :=
  (∀ i : Fin 6, ((t i.castSucc : ℕ) : ℤ) - (s i.castSucc : ℕ) ≤
      ((t i.succ : ℕ) : ℤ) - (s i.succ : ℕ)) ∧
    (∀ i : Fin 6, ((s i.castSucc : ℕ) : ℤ) + (s i.succ : ℕ) ≤
      ((t i.castSucc : ℕ) : ℤ) + (t i.succ : ℕ))

instance : DecidableRel RC := fun s t => by
  unfold RC
  infer_instance

instance (n : ℕ) : DecidablePred (IsValid n) := fun x => by
  unfold IsValid
  infer_instance

theorem isValid_iff_col (n : ℕ) (x : Fin 7 → Fin (n + 1) → Fin 3) :
    IsValid n x ↔ IsWalk761 RC (Equiv.piComm (fun _ _ => Fin 3) x) := by
  unfold IsValid IsWalk761 RC
  exact ⟨fun ⟨h1, h2⟩ j => ⟨fun i => h1 i j, fun i => h2 i j⟩,
    fun h => ⟨fun i j => (h j).1 i, fun i j => (h j).2 i⟩⟩

theorem a_eq_sum (n : ℕ) :
    a n = ∑ x : Fin 7 → Fin (n + 1) → Fin 3, if IsValid n x then 1 else 0 := by
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem a_col (n : ℕ) : a n = ∑ s, wk761 RC n s := by
  rw [a_eq_sum, ← walk_total761 RC n]
  exact Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin 7) (_ : Fin (n + 1)) => Fin 3)) _ _
    (fun x => if_congr (isValid_iff_col n x) rfl rfl)

theorem RC_refl (s : Col761) : RC s s :=
  ⟨fun i => by omega, fun i => le_refl _⟩

theorem RC_lt {s t : Col761} (h : RC s t) (hne : t ≠ s) : (s 6 : ℕ) < t 6 := by
  by_contra hlt
  have hle := not_lt.mp hlt
  apply hne
  obtain ⟨h1, h2⟩ := h
  have a0 : ((t 0 : ℕ) : ℤ) - (s 0 : ℕ) ≤ ((t 1 : ℕ) : ℤ) - (s 1 : ℕ) := h1 0
  have a1 : ((t 1 : ℕ) : ℤ) - (s 1 : ℕ) ≤ ((t 2 : ℕ) : ℤ) - (s 2 : ℕ) := h1 1
  have a2 : ((t 2 : ℕ) : ℤ) - (s 2 : ℕ) ≤ ((t 3 : ℕ) : ℤ) - (s 3 : ℕ) := h1 2
  have a3 : ((t 3 : ℕ) : ℤ) - (s 3 : ℕ) ≤ ((t 4 : ℕ) : ℤ) - (s 4 : ℕ) := h1 3
  have a4 : ((t 4 : ℕ) : ℤ) - (s 4 : ℕ) ≤ ((t 5 : ℕ) : ℤ) - (s 5 : ℕ) := h1 4
  have a5 : ((t 5 : ℕ) : ℤ) - (s 5 : ℕ) ≤ ((t 6 : ℕ) : ℤ) - (s 6 : ℕ) := h1 5
  have b0 : ((s 0 : ℕ) : ℤ) + (s 1 : ℕ) ≤ ((t 0 : ℕ) : ℤ) + (t 1 : ℕ) := h2 0
  have e0 : (t 0 : ℕ) = s 0 := by omega
  have e1 : (t 1 : ℕ) = s 1 := by omega
  have e2 : (t 2 : ℕ) = s 2 := by omega
  have e3 : (t 3 : ℕ) = s 3 := by omega
  have e4 : (t 4 : ℕ) = s 4 := by omega
  have e5 : (t 5 : ℕ) = s 5 := by omega
  have e6 : (t 6 : ℕ) = s 6 := by omega
  funext i
  fin_cases i
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2
  · exact Fin.ext e3
  · exact Fin.ext e4
  · exact Fin.ext e5
  · exact Fin.ext e6

/-- The number of columns that can follow `s` and differ from it. -/
def b761 (s : Col761) : ℕ := ∑ t, if RC s t ∧ t ≠ s then 1 else 0

/-- The number of two-step chains of distinct neighbours starting at `s`. -/
def c761 (s : Col761) : ℕ := ∑ t, if RC s t ∧ t ≠ s then b761 t else 0

theorem b761_eq_zero {s : Col761} (hs : (s 6 : ℕ) = 2) : b761 s = 0 := by
  unfold b761
  refine Finset.sum_eq_zero fun t _ => if_neg ?_
  rintro ⟨h, hne⟩
  have h1 := RC_lt h hne
  have h2 := (t 6).isLt
  omega

theorem c761_eq_zero {s : Col761} (hs : 1 ≤ (s 6 : ℕ)) : c761 s = 0 := by
  unfold c761
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with h
  · apply b761_eq_zero
    have h1 := RC_lt h.1 h.2
    have h2 := (t 6).isLt
    omega
  · rfl

theorem wk761_closed (m : ℕ) (s : Col761) :
    wk761 RC m s = 1 + m * b761 s + m.choose 2 * c761 s := by
  induction m generalizing s with
  | zero => simp [wk761]
  | succ m ih =>
    have split : ∀ t, (if RC s t then wk761 RC m t else 0) =
        (if t = s then wk761 RC m s else 0) +
          ((if RC s t ∧ t ≠ s then 1 else 0) + m * (if RC s t ∧ t ≠ s then b761 t else 0) +
            m.choose 2 * (if RC s t ∧ t ≠ s then c761 t else 0)) := by
      intro t
      by_cases hts : t = s
      · subst hts
        simp [RC_refl]
      · by_cases h : RC s t
        · simp [h, hts, ih]
        · simp [h, hts]
    have hc : ∀ t, (if RC s t ∧ t ≠ s then c761 t else 0) = 0 := by
      intro t
      split_ifs with h
      · apply c761_eq_zero
        have := RC_lt h.1 h.2
        omega
      · rfl
    have hsum : (∑ t, if RC s t then wk761 RC m t else 0) =
        wk761 RC m s + (b761 s + m * c761 s) := by
      rw [Finset.sum_congr rfl (fun t _ => split t), Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_congr rfl (fun t _ => hc t),
        Finset.sum_const_zero, mul_zero, add_zero]
      rfl
    have p2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [wk761, hsum, ih, p2, Nat.choose_one_right]
    ring

/-- Sum over all columns of `b761`. -/
def Bsum761 : ℕ := ∑ s : Col761, b761 s

/-- Sum over all columns of `c761`. -/
def Csum761 : ℕ := ∑ s : Col761, c761 s

theorem a_formula (n : ℕ) : a n = 2187 + n * Bsum761 + n.choose 2 * Csum761 := by
  rw [a_col]
  simp only [wk761_closed, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Bsum761, Csum761]

/-! ### Rows -/

/-- Neighbouring rows `r` (row i) and `r'` (row i+1) of an array with `k + 1` columns satisfy
both conditions. -/
def RR (k : ℕ) (r r' : Fin (k + 1) → Fin 3) : Prop :=
  (∀ j : Fin k, ((r j.succ : ℕ) : ℤ) - (r j.castSucc : ℕ) ≤
      ((r' j.succ : ℕ) : ℤ) - (r' j.castSucc : ℕ)) ∧
    (∀ j : Fin k, ((r j.castSucc : ℕ) : ℤ) + (r' j.castSucc : ℕ) ≤
      ((r j.succ : ℕ) : ℤ) + (r' j.succ : ℕ))

instance (k : ℕ) : DecidableRel (RR k) := fun r r' => by
  unfold RR
  infer_instance

theorem isValid_iff_row (k : ℕ) (x : Fin 7 → Fin (k + 1) → Fin 3) :
    IsValid k x ↔ IsWalk761 (RR k) x := by
  unfold IsValid IsWalk761 RR
  exact ⟨fun ⟨h1, h2⟩ i => ⟨fun j => h1 i j, fun j => h2 i j⟩,
    fun h => ⟨fun i j => (h i).1 j, fun i j => (h i).2 j⟩⟩

theorem a_row (k : ℕ) : a k = ∑ r, wk761 (RR k) 6 r := by
  rw [a_eq_sum, ← walk_total761 (RR k) 6]
  exact Finset.sum_congr rfl fun x _ => if_congr (isValid_iff_row k x) rfl rfl

/-- Decoding of base-3 codes: entry `j` of the row with code `u` is digit `j` of `u`. -/
def dec761 (k : ℕ) (u : Fin (3 ^ (k + 1))) : Fin (k + 1) → Fin 3 :=
  fun j => ⟨u.val / 3 ^ j.val % 3, Nat.mod_lt _ (by norm_num)⟩

theorem dec761_eq (k : ℕ) : dec761 k = finFunctionFinEquiv.symm := by
  funext u j
  apply Fin.ext
  simp [dec761, finFunctionFinEquiv]

theorem dec761_bij (k : ℕ) : Function.Bijective (dec761 k) := by
  rw [dec761_eq]
  exact finFunctionFinEquiv.symm.bijective

theorem sum_dec761 (k : ℕ) (F : (Fin (k + 1) → Fin 3) → ℕ) :
    ∑ r, F r = ∑ u, F (dec761 k u) :=
  (Fintype.sum_bijective (dec761 k) (dec761_bij k) _ _ (fun _ => rfl)).symm

theorem wk_dec_table (k : ℕ) (T : ℕ → Fin (3 ^ (k + 1)) → ℕ) (M : ℕ)
    (h0 : ∀ u, T 0 u = 1)
    (hs : ∀ m < M, ∀ u,
      (∑ v, if RR k (dec761 k u) (dec761 k v) then T m v else 0) = T (m + 1) u) :
    ∀ m ≤ M, ∀ u, wk761 (RR k) m (dec761 k u) = T m u := by
  intro m
  induction m with
  | zero =>
    intro _ u
    rw [h0]
    rfl
  | succ m ih =>
    intro hm u
    rw [wk761, sum_dec761, ← hs m (by omega) u]
    exact Finset.sum_congr rfl fun v _ => by rw [ih (by omega) v]

/-- Walk counts for rows of two entries (codes `0..8`), stages `0..6`. -/
def TAB1 : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [6, 3, 1, 3, 6, 3, 1, 3, 6],
   [25, 7, 1, 7, 25, 7, 1, 7, 25],
   [90, 15, 1, 15, 90, 15, 1, 15, 90],
   [301, 31, 1, 31, 301, 31, 1, 31, 301],
   [966, 63, 1, 63, 966, 63, 1, 63, 966],
   [3025, 127, 1, 127, 3025, 127, 1, 127, 3025]]

/-- Walk counts for rows of three entries (codes `0..26`), stages `0..6`. -/
def TAB2 : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [10, 4, 1, 1, 4, 1, 0, 0, 1, 4, 1, 0, 4, 10, 4, 0, 1, 4, 1, 0, 0, 1, 4, 1, 1, 4, 10],
   [49, 10, 1, 1, 10, 1, 0, 0, 1, 10, 1, 0, 10, 49, 10, 0, 1, 10, 1, 0, 0, 1, 10, 1, 1, 10,
    49],
   [190, 22, 1, 1, 22, 1, 0, 0, 1, 22, 1, 0, 22, 190, 22, 0, 1, 22, 1, 0, 0, 1, 22, 1, 1, 22,
    190],
   [661, 46, 1, 1, 46, 1, 0, 0, 1, 46, 1, 0, 46, 661, 46, 0, 1, 46, 1, 0, 0, 1, 46, 1, 1, 46,
    661],
   [2170, 94, 1, 1, 94, 1, 0, 0, 1, 94, 1, 0, 94, 2170, 94, 0, 1, 94, 1, 0, 0, 1, 94, 1, 1, 94,
    2170],
   [6889, 190, 1, 1, 190, 1, 0, 0, 1, 190, 1, 0, 190, 6889, 190, 0, 1, 190, 1, 0, 0, 1, 190, 1,
    1, 190, 6889]]

def tab1 (m : ℕ) (u : Fin (3 ^ (1 + 1))) : ℕ := (TAB1.getD m []).getD u.val 0

def tab2 (m : ℕ) (u : Fin (3 ^ (2 + 1))) : ℕ := (TAB2.getD m []).getD u.val 0

theorem tab1_zero : ∀ u, tab1 0 u = 1 := by
  decide +kernel

theorem tab1_step : ∀ m < 6, ∀ u,
    (∑ v, if RR 1 (dec761 1 u) (dec761 1 v) then tab1 m v else 0) = tab1 (m + 1) u := by
  decide +kernel

theorem tab2_zero : ∀ u, tab2 0 u = 1 := by
  decide +kernel

theorem tab2_step : ∀ m < 6, ∀ u,
    (∑ v, if RR 2 (dec761 2 u) (dec761 2 v) then tab2 m v else 0) = tab2 (m + 1) u := by
  decide +kernel

theorem tab1_sum : ∑ u, tab1 6 u = 9585 := by
  decide +kernel

theorem tab2_sum : ∑ u, tab2 6 u = 22197 := by
  decide +kernel

theorem a_one : a 1 = 9585 := by
  rw [a_row, sum_dec761, ← tab1_sum]
  exact Finset.sum_congr rfl fun u _ => wk_dec_table 1 tab1 6 tab1_zero tab1_step 6 le_rfl u

theorem a_two : a 2 = 22197 := by
  rw [a_row, sum_dec761, ← tab2_sum]
  exact Finset.sum_congr rfl fun u _ => wk_dec_table 2 tab2 6 tab2_zero tab2_step 6 le_rfl u

/-- The two linear equations for `B` and `C` given by `a 1` and `a 2`. -/
theorem solve761 (B C : ℕ) (h1 : 9585 = 2187 + 1 * B + Nat.choose 1 2 * C)
    (h2 : 22197 = 2187 + 2 * B + Nat.choose 2 2 * C) : B = 7398 ∧ C = 5214 := by
  have c12 : Nat.choose 1 2 = 0 := by decide
  have c22 : Nat.choose 2 2 = 1 := by decide
  rw [c12] at h1
  rw [c22] at h2
  omega

theorem choose2_761 (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

/-- The closed form, for every `n` (including `n = 0`). -/
theorem a_closed (n : ℕ) : a n = 2607 * n ^ 2 + 4791 * n + 2187 := by
  obtain ⟨hB, hC⟩ := solve761 Bsum761 Csum761 (a_one.symm.trans (a_formula 1))
    (a_two.symm.trans (a_formula 2))
  have h : (a n : ℚ) = 2607 * n ^ 2 + 4791 * n + 2187 := by
    rw [a_formula, hB, hC]
    push_cast
    rw [choose2_761]
    ring
  exact_mod_cast h

theorem recurrence761 (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, a_closed, a_closed, a_closed, a_closed]
  push_cast
  ring

open PowerSeries in
theorem gen_fun761 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      3 * X * (3195 - 2186 * X + 729 * X ^ 2) := by
  set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hf
  have key : PowerSeries.mk f * (1 - X) ^ 3 =
      C 1 * (PowerSeries.mk f * X ^ 0) - C 3 * (PowerSeries.mk f * X ^ 1) +
        C 3 * (PowerSeries.mk f * X ^ 2) - C 1 * (PowerSeries.mk f * X ^ 3) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (3 * X * (3195 - 2186 * X + 729 * X ^ 2) : PowerSeries ℚ) =
      C 9585 * X ^ 1 - C 6558 * X ^ 2 + C 2187 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  have hf0 : f 0 = 0 := by simp [hf]
  have hv : ∀ j, f (j + 1) = 2607 * ((j : ℚ) + 1) ^ 2 + 4791 * ((j : ℚ) + 1) + 2187 := by
    intro j
    rw [hf]
    simp only [Nat.add_one_ne_zero, if_false]
    rw [a_closed]
    push_cast
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases hk : k < 4
  · interval_cases k
    · simp [hf0]
    · simp [hf0, hv 0]
      norm_num
    · simp [hf0, hv 0, hv 1]
      norm_num
    · simp [hf0, hv 0, hv 1, hv 2]
      norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have e0 : j + 4 - 0 = j + 3 + 1 := by omega
    have e1 : j + 4 - 1 = j + 2 + 1 := by omega
    have e2 : j + 4 - 2 = j + 1 + 1 := by omega
    have e3 : j + 4 - 3 = j + 1 := by omega
    have n1 : ¬ (j + 4 - 1 = 0) := by omega
    have n2 : ¬ (j + 4 - 2 = 0) := by omega
    have n3 : ¬ (j + 4 - 3 = 0) := by omega
    simp only [show 0 ≤ j + 4 by omega, show 1 ≤ j + 4 by omega, show 2 ≤ j + 4 by omega,
      show 3 ≤ j + 4 by omega, if_true, n1, n2, n3, if_false]
    rw [e0, e1, e2, e3, hv, hv, hv, hv]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250761.main :=
  ⟨fun n _ => OMA.Helpers.a_closed n, OMA.Helpers.gen_fun761, OMA.Helpers.recurrence761⟩
-- Re-run after the statement or reduction merged upstream.
