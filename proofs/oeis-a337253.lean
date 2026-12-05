import OMAStatements.S_oeis_a337253

-- Credit: @tomkahl

/-! No `n` has `(a n).natAbs = 40`.

With `A n = (a n).natAbs` the triple `(A (n-2), A (n-1), A n)`, `n ≥ 4`, is produced from four base
triples by two maps (`Reach`). We go backwards from 40: finitely many triples are handled by a kernel
computation (`dead`), and the infinite families `F1 .. F5` by square sandwiches for parameters `≥ 45`.
-/

namespace OMA.A337253

/-! ### Definitions (shared by all groups: copy verbatim) -/

/-- absolute value of `b` of the sum, on absolute values -/
def op (m n : ℕ) : ℕ := if (m + n) % 2 = 0 then m + n else (m - n) + (n - m)

/-- absolute values of the sequence -/
def A (n : ℕ) : ℕ := (OMA.S_oeis_a337253.a n).natAbs

/-- triples `(A (n-2), A (n-1), A n)` with `n ≥ 4` -/
inductive Reach : ℕ → ℕ → ℕ → Prop
  | b1 : Reach 1 1 1
  | b2 : Reach 1 1 0
  | b3 : Reach 1 0 1
  | b4 : Reach 0 1 2
  | even {r p q : ℕ} : Reach r p q → Reach (p * p) (op r p) (q * q)
  | odd {r p q : ℕ} : Reach r p q → Reach (op r p) (q * q) (op p q)

/-- the three odd cases `40 - c^2 = z` -/
def ZC (z c : ℕ) : Prop := (z = 39 ∧ c = 1) ∨ (z = 31 ∧ c = 3) ∨ (z = 15 ∧ c = 5)

def F1 (r p : ℕ) : Prop := op r p = p * p + 39 ∨ op r p + 39 = p * p

def F2 (z c r p q : ℕ) : Prop :=
  (p = q + c ∨ q = p + c) ∧ (op r p = q * q + z ∨ op r p + z = q * q)

def F3 (r p q : ℕ) : Prop :=
  (p = q + 1 ∨ q = p + 1) ∧
    (op (op r p) (q * q) = q * q * (q * q) + 39 ∨ op (op r p) (q * q) + 39 = q * q * (q * q))

def F4 (r p q : ℕ) : Prop := F3 (op r p) (q * q) (op p q)

def F5 (z c r p q : ℕ) : Prop := F2 z c (op r p) (q * q) (op p q)

/-! backward search, computable in the kernel -/

/-- all `s` with `op s u = t` -/
def invs (t u : ℕ) : List ℕ :=
  if t % 2 = 0 then (if u ≤ t then [t - u] else [])
  else (u + t) :: (if t ≤ u then [u - t] else [])

/-- bisection: if `x = s * s`, `lo ≤ s < hi ≤ lo + 2 ^ f` the result is `s` -/
def bis : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | f + 1, x, lo, hi =>
    if x < ((lo + hi) / 2) * ((lo + hi) / 2) then bis f x lo ((lo + hi) / 2)
    else bis f x ((lo + hi) / 2) hi

/-- list of the natural square roots of `x`, for `x ≤ 10^15` (note `33554432 = 2^25`) -/
def rts (x : ℕ) : List ℕ :=
  if bis 25 x 0 33554432 * bis 25 x 0 33554432 = x then [bis 25 x 0 33554432] else []

def preds (x y z : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((rts x).flatMap fun p => (rts z).flatMap fun q => (invs y p).map fun r => (r, p, q)) ++
  ((rts y).flatMap fun q => (invs z q).flatMap fun p => (invs x p).map fun r => (r, p, q))

def isBase (x y z : ℕ) : Bool :=
  (x == 1 && y == 1 && z == 1) || (x == 1 && y == 1 && z == 0) ||
  (x == 1 && y == 0 && z == 1) || (x == 0 && y == 1 && z == 2)

/-- `true` means: the backward tree of the triple is finite of depth `< fuel` and avoids the base -/
def dead : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, x, y, z =>
    (Nat.ble x 1000000000000000 && Nat.ble y 1000000000000000 && Nat.ble z 1000000000000000) &&
    (! isBase x y z) && (preds x y z).all fun t => dead f t.1 t.2.1 t.2.2

def allDead (l : List (ℕ × ℕ × ℕ)) : Bool := l.all fun t => dead 10 t.1 t.2.1 t.2.2

/-- the naturals at distance `d` from `x` -/
def pm (x d : ℕ) : List ℕ := (x + d) :: (if d ≤ x then [x - d] else [])

def F1list (p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (pm (p * p) 39).flatMap fun t => (invs t p).map fun r => (r, p, 1)

def F2list (z c q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (pm q c).flatMap fun p => (pm (q * q) z).flatMap fun t => (invs t p).map fun r => (r, p, q)

def F3list (q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (pm q 1).flatMap fun p => (pm (q * q * (q * q)) 39).flatMap fun t =>
    (invs t (q * q)).flatMap fun s => (invs s p).map fun r => (r, p, q)

def F4list (q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (pm (q * q) 1).flatMap fun v => (invs v q).flatMap fun p =>
    (pm (v * v * (v * v)) 39).flatMap fun t => (invs t (v * v)).flatMap fun s =>
      (invs s (q * q)).flatMap fun s2 => (invs s2 p).map fun r => (r, p, q)

def F5list (z c q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (pm (q * q) c).flatMap fun v => (invs v q).flatMap fun p => (pm (v * v) z).flatMap fun t =>
    (invs t (q * q)).flatMap fun s => (invs s p).map fun r => (r, p, q)

/-! ### Group 1: the sequence -/

open OMA.S_oeis_a337253 in
theorem a_rec (n : ℕ) : a (n + 2) =
    if (n + 2) % 2 = 0 then b (a ((n + 2) / 2) ^ 2)
    else b (a ((n + 2) / 2) + a ((n + 2) / 2 - 1)) := by
  rw [a]

theorem b_natAbs (k : ℤ) : (OMA.S_oeis_a337253.b k).natAbs = k.natAbs := by
  unfold OMA.S_oeis_a337253.b
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one]
  rcases abs_choice k with h | h
  · rw [h]
  · rw [h, Int.natAbs_neg]

theorem b_form (k : ℤ) : OMA.S_oeis_a337253.b k =
    ((OMA.S_oeis_a337253.b k).natAbs : ℤ) * (-1) ^ ((OMA.S_oeis_a337253.b k).natAbs) := by
  rw [b_natAbs]
  unfold OMA.S_oeis_a337253.b
  rw [Int.natCast_natAbs]

/-- even recurrence, valid from index 2 on -/
theorem a_even_b (j : ℕ) (hj : 1 ≤ j) :
    OMA.S_oeis_a337253.a (2 * j) =
      OMA.S_oeis_a337253.b (OMA.S_oeis_a337253.a j ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * j = m + 2 := ⟨2 * j - 2, by omega⟩
  have hd : (m + 2) / 2 = j := by omega
  rw [hm, a_rec]
  split_ifs with h
  · rw [hd]
  · omega

/-- odd recurrence, valid from index 3 on -/
theorem a_odd_b (j : ℕ) (hj : 1 ≤ j) :
    OMA.S_oeis_a337253.a (2 * j + 1) =
      OMA.S_oeis_a337253.b (OMA.S_oeis_a337253.a j + OMA.S_oeis_a337253.a (j - 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * j + 1 = m + 2 := ⟨2 * j - 1, by omega⟩
  have hd : (m + 2) / 2 = j := by omega
  rw [hm, a_rec]
  split_ifs with h
  · omega
  · rw [hd]

theorem a_is_b (n : ℕ) (hn : 2 ≤ n) :
    ∃ k, OMA.S_oeis_a337253.a n = OMA.S_oeis_a337253.b k := by
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · exact ⟨_, by rw [hj]; exact a_even_b j (by omega)⟩
  · exact ⟨_, by rw [hj]; exact a_odd_b j (by omega)⟩

/-- sign normal form, from index 2 on -/
theorem a_sign (n : ℕ) (hn : 2 ≤ n) :
    OMA.S_oeis_a337253.a n = (A n : ℤ) * (-1) ^ (A n) := by
  obtain ⟨k, hk⟩ := a_is_b n hn
  unfold A
  rw [hk]
  exact b_form k

theorem A_even (j : ℕ) (hj : 1 ≤ j) : A (2 * j) = A j * A j := by
  unfold A
  rw [a_even_b j hj, b_natAbs, Int.natAbs_pow, sq]

/-- odd recurrence on absolute values, before the sign normal form -/
theorem A_odd_abs (j : ℕ) (hj : 1 ≤ j) :
    A (2 * j + 1) = (OMA.S_oeis_a337253.a j + OMA.S_oeis_a337253.a (j - 1)).natAbs := by
  unfold A
  rw [a_odd_b j hj, b_natAbs]

theorem A_odd (j : ℕ) (hj : 3 ≤ j) : A (2 * j + 1) = op (A (j - 1)) (A j) := by
  have h1 := a_sign j (by omega)
  have h2 := a_sign (j - 1) (by omega)
  rw [A_odd_abs j (by omega), h1, h2]
  generalize A j = x
  generalize A (j - 1) = y
  unfold op
  rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy <;>
    rw [hx.neg_one_pow, hy.neg_one_pow] <;>
    obtain ⟨u, hu⟩ := hx <;> obtain ⟨v, hv⟩ := hy <;> split_ifs <;> omega

theorem a_0 : OMA.S_oeis_a337253.a 0 = 0 := by rw [OMA.S_oeis_a337253.a]

theorem a_1 : OMA.S_oeis_a337253.a 1 = 1 := by rw [OMA.S_oeis_a337253.a]

theorem A_0 : A 0 = 0 := by unfold A; rw [a_0]; rfl

theorem A_1 : A 1 = 1 := by unfold A; rw [a_1]; rfl

/-- first terms -/
theorem A_small : A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 1 ∧ A 3 = 1 ∧ A 4 = 1 ∧ A 5 = 0 ∧ A 6 = 1 ∧ A 7 = 2 := by
  have e2 : A 2 = 1 := by
    have h : A 2 = A 1 * A 1 := A_even 1 (by omega)
    rw [h, A_1]
  have e4 : A 4 = 1 := by
    have h : A 4 = A 2 * A 2 := A_even 2 (by omega)
    rw [h, e2]
  have a2 : OMA.S_oeis_a337253.a 2 = -1 := by
    rw [a_sign 2 (by omega), e2]
    rfl
  have e3 : A 3 = 1 := by
    have h : A 3 = (OMA.S_oeis_a337253.a 1 + OMA.S_oeis_a337253.a 0).natAbs :=
      A_odd_abs 1 (by omega)
    rw [h, a_0, a_1]
    rfl
  have e5 : A 5 = 0 := by
    have h : A 5 = (OMA.S_oeis_a337253.a 2 + OMA.S_oeis_a337253.a 1).natAbs :=
      A_odd_abs 2 (by omega)
    rw [h, a_1, a2]
    rfl
  have e6 : A 6 = 1 := by
    have h : A 6 = A 3 * A 3 := A_even 3 (by omega)
    rw [h, e3]
  have e7 : A 7 = 2 := by
    have h : A 7 = op (A 2) (A 3) := A_odd 3 (by omega)
    rw [h, e2, e3]
    rfl
  exact ⟨A_0, A_1, e2, e3, e4, e5, e6, e7⟩

theorem reach_A (n : ℕ) (hn : 4 ≤ n) : Reach (A (n - 2)) (A (n - 1)) (A n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨_, _, e2, e3, e4, e5, e6, e7⟩ := A_small
    by_cases h8 : n < 8
    · have hc : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · have h : Reach (A 2) (A 3) (A 4) := by rw [e2, e3, e4]; exact Reach.b1
        exact h
      · have h : Reach (A 3) (A 4) (A 5) := by rw [e3, e4, e5]; exact Reach.b2
        exact h
      · have h : Reach (A 4) (A 5) (A 6) := by rw [e4, e5, e6]; exact Reach.b3
        exact h
      · have h : Reach (A 5) (A 6) (A 7) := by rw [e5, e6, e7]; exact Reach.b4
        exact h
    · rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · have hj := ih j (by omega) (by omega)
        have h1 : A (2 * j - 2) = A (j - 1) * A (j - 1) := by
          rw [← A_even (j - 1) (by omega), show 2 * (j - 1) = 2 * j - 2 by omega]
        have h2 : A (2 * j - 1) = op (A (j - 2)) (A (j - 1)) := by
          have h := A_odd (j - 1) (by omega)
          rw [show j - 1 - 1 = j - 2 by omega, show 2 * (j - 1) + 1 = 2 * j - 1 by omega] at h
          exact h
        rw [h1, h2, A_even j (by omega)]
        exact Reach.even hj
      · have hj := ih j (by omega) (by omega)
        have h1 : A (2 * j + 1 - 2) = op (A (j - 2)) (A (j - 1)) := by
          have h := A_odd (j - 1) (by omega)
          rw [show j - 1 - 1 = j - 2 by omega, show 2 * (j - 1) + 1 = 2 * j + 1 - 2 by omega] at h
          exact h
        have h2 : A (2 * j + 1 - 1) = A j * A j := by
          rw [← A_even j (by omega), show 2 * j + 1 - 1 = 2 * j by omega]
        rw [h1, h2, A_odd j (by omega)]
        exact Reach.odd hj

/-! ### Group 2: kernel computation -/

theorem op_cases (s u t : ℕ) (h : op s u = t) :
    (t % 2 = 0 ∧ s + u = t) ∨ (t % 2 = 1 ∧ (s = u + t ∨ u = s + t)) := by
  unfold op at h
  split_ifs at h <;> omega

theorem mem_invs (s u t : ℕ) (h : op s u = t) : s ∈ invs t u := by
  unfold invs
  have hc := op_cases _ _ _ h
  split_ifs with h1 h2 h3
  · exact List.mem_singleton.mpr (by omega)
  · omega
  · by_cases h4 : s = u + t
    · exact List.mem_cons.mpr (Or.inl h4)
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by omega)))
  · exact List.mem_cons.mpr (Or.inl (by omega))

theorem mem_pm {t x d : ℕ} (h : t = x + d ∨ t + d = x) : t ∈ pm x d := by
  unfold pm
  split_ifs with h3
  · rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by omega)))
  · exact List.mem_cons.mpr (Or.inl (by omega))

theorem bis_spec (f : ℕ) : ∀ (s lo hi : ℕ), lo ≤ s → s < hi → hi ≤ lo + 2 ^ f →
    bis f (s * s) lo hi = s := by
  induction f with
  | zero => intro s lo hi h1 h2 h3; simp [bis] at *; omega
  | succ f ih =>
    intro s lo hi h1 h2 h3
    have h4 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    unfold bis
    split_ifs with h
    · apply ih
      · exact h1
      · by_contra hcon
        have := Nat.mul_le_mul (not_lt.mp hcon) (not_lt.mp hcon)
        omega
      · omega
    · apply ih
      · by_contra hcon
        have : (s + 1) * (s + 1) ≤ (lo + hi) / 2 * ((lo + hi) / 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      · exact h2
      · omega

theorem mem_rts (s : ℕ) (h : s * s ≤ 1000000000000000) : s ∈ rts (s * s) := by
  have hs : s < 33554432 := by
    by_contra hcon
    have : 33554432 * 33554432 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h1 : bis 25 (s * s) 0 33554432 = s := bis_spec 25 s 0 33554432 (by omega) hs (by norm_num)
  unfold rts
  rw [h1]
  split_ifs with h2
  · exact List.mem_singleton.mpr rfl
  · exact absurd rfl h2

theorem dead_sound (f x y z : ℕ) (h : dead f x y z = true) : ¬ Reach x y z := by
  induction f generalizing x y z with
  | zero => simp [dead] at h
  | succ f ih =>
    intro hR
    simp only [dead, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hx, hy⟩, hz⟩, hb⟩, hall⟩ := h
    cases hR with
    | b1 => simp [isBase] at hb
    | b2 => simp [isBase] at hb
    | b3 => simp [isBase] at hb
    | b4 => simp [isBase] at hb
    | @even r p q hR =>
      refine ih r p q (hall (r, p, q) ?_) hR
      unfold preds
      refine List.mem_append.mpr (Or.inl ?_)
      refine List.mem_flatMap.mpr ⟨p, mem_rts p hx, ?_⟩
      refine List.mem_flatMap.mpr ⟨q, mem_rts q hz, ?_⟩
      exact List.mem_map.mpr ⟨r, mem_invs _ _ _ rfl, rfl⟩
    | @odd r p q hR =>
      refine ih r p q (hall (r, p, q) ?_) hR
      unfold preds
      refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_flatMap.mpr ⟨q, mem_rts q hy, ?_⟩
      refine List.mem_flatMap.mpr ⟨p, mem_invs _ _ _ rfl, ?_⟩
      exact List.mem_map.mpr ⟨r, mem_invs _ _ _ rfl, rfl⟩

theorem allDead_sound {l : List (ℕ × ℕ × ℕ)} {x y z : ℕ} (h : allDead l = true)
    (hm : (x, y, z) ∈ l) : ¬ Reach x y z :=
  dead_sound 10 x y z (List.all_eq_true.mp h (x, y, z) hm)

theorem F1_check : ((List.range 45).all fun p => allDead (F1list p)) = true := by
  decide +kernel

theorem F2_check : ((List.range 45).all fun q => allDead (F2list 39 1 q) &&
    allDead (F2list 31 3 q) && allDead (F2list 15 5 q)) = true := by
  decide +kernel

theorem F3_check : ((List.range 45).all fun q => allDead (F3list q)) = true := by
  decide +kernel

theorem F4_check : ((List.range 45).all fun q => allDead (F4list q)) = true := by
  decide +kernel

theorem F5_check : ((List.range 45).all fun q => allDead (F5list 39 1 q) &&
    allDead (F5list 31 3 q) && allDead (F5list 15 5 q)) = true := by
  decide +kernel

theorem ex20_check : ((List.range 21).all fun r => dead 10 r (20 - r) 2) = true := by
  decide +kernel

theorem ex36_check : ((List.range 37).all fun r => dead 10 r (36 - r) 2) = true := by
  decide +kernel

theorem ex24_check : ((List.range 25).all fun r => dead 10 r (24 - r) 4) = true := by
  decide +kernel

theorem ex4_check : ((List.range 5).all fun r => dead 10 r (4 - r) 6) = true := by
  decide +kernel

theorem F1_small (r p : ℕ) (hp : p < 45) (h : F1 r p) : ¬ Reach r p 1 := by
  refine allDead_sound (List.all_eq_true.mp F1_check p (List.mem_range.mpr hp)) ?_
  unfold F1list
  refine List.mem_flatMap.mpr ⟨_, mem_pm h, ?_⟩
  exact List.mem_map.mpr ⟨r, mem_invs _ _ _ rfl, rfl⟩

theorem F2_mem {z c r p q : ℕ} (h : F2 z c r p q) : (r, p, q) ∈ F2list z c q := by
  obtain ⟨h1, h2⟩ := h
  unfold F2list
  refine List.mem_flatMap.mpr ⟨p, mem_pm (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_pm h2, ?_⟩
  exact List.mem_map.mpr ⟨r, mem_invs _ _ _ rfl, rfl⟩

theorem F2_small (z c r p q : ℕ) (hz : ZC z c) (hq : q < 45) (h : F2 z c r p q) :
    ¬ Reach r p q := by
  have hc := List.all_eq_true.mp F2_check q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true] at hc
  have hm := F2_mem h
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact allDead_sound hc.1.1 hm
  · exact allDead_sound hc.1.2 hm
  · exact allDead_sound hc.2 hm

theorem F3_small (r p q : ℕ) (hq : q < 45) (h : F3 r p q) : ¬ Reach r p q := by
  refine allDead_sound (List.all_eq_true.mp F3_check q (List.mem_range.mpr hq)) ?_
  obtain ⟨h1, h2⟩ := h
  unfold F3list
  refine List.mem_flatMap.mpr ⟨p, mem_pm (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_pm h2, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_invs _ _ _ rfl, ?_⟩
  exact List.mem_map.mpr ⟨r, mem_invs _ _ _ rfl, rfl⟩

theorem F4_small (r p q : ℕ) (hq : q < 45) (h : F4 r p q) : ¬ Reach r p q := by
  refine allDead_sound (List.all_eq_true.mp F4_check q (List.mem_range.mpr hq)) ?_
  obtain ⟨h1, h2⟩ := h
  unfold F4list
  refine List.mem_flatMap.mpr ⟨op p q, mem_pm (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨p, mem_invs _ _ _ rfl, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_pm h2, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_invs _ _ _ rfl, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_invs _ _ _ rfl, ?_⟩
  exact List.mem_map.mpr ⟨r, mem_invs _ _ _ rfl, rfl⟩

theorem F5_mem {z c r p q : ℕ} (h : F5 z c r p q) : (r, p, q) ∈ F5list z c q := by
  obtain ⟨h1, h2⟩ := h
  unfold F5list
  refine List.mem_flatMap.mpr ⟨op p q, mem_pm (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨p, mem_invs _ _ _ rfl, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_pm h2, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, mem_invs _ _ _ rfl, ?_⟩
  exact List.mem_map.mpr ⟨r, mem_invs _ _ _ rfl, rfl⟩

theorem F5_small (z c r p q : ℕ) (hz : ZC z c) (hq : q < 45) (h : F5 z c r p q) :
    ¬ Reach r p q := by
  have hc := List.all_eq_true.mp F5_check q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true] at hc
  have hm := F5_mem h
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact allDead_sound hc.1.1 hm
  · exact allDead_sound hc.1.2 hm
  · exact allDead_sound hc.2 hm

theorem ex20 (r p : ℕ) (h : r + p = 20) : ¬ Reach r p 2 := by
  obtain rfl : p = 20 - r := by omega
  exact dead_sound 10 _ _ _ (List.all_eq_true.mp ex20_check r (List.mem_range.mpr (by omega)))

theorem ex36 (r p : ℕ) (h : r + p = 36) : ¬ Reach r p 2 := by
  obtain rfl : p = 36 - r := by omega
  exact dead_sound 10 _ _ _ (List.all_eq_true.mp ex36_check r (List.mem_range.mpr (by omega)))

theorem ex24 (r p : ℕ) (h : r + p = 24) : ¬ Reach r p 4 := by
  obtain rfl : p = 24 - r := by omega
  exact dead_sound 10 _ _ _ (List.all_eq_true.mp ex24_check r (List.mem_range.mpr (by omega)))

theorem ex4 (r p : ℕ) (h : r + p = 4) : ¬ Reach r p 6 := by
  obtain rfl : p = 4 - r := by omega
  exact dead_sound 10 _ _ _ (List.all_eq_true.mp ex4_check r (List.mem_range.mpr (by omega)))

/-! ### Group 3: square sandwiches (pure arithmetic, no `Reach`) -/

theorem gap (a X : ℕ) : a * a ≤ X * X ∨ X * X + 2 * X + 1 ≤ a * a := by
  rcases Nat.lt_or_ge X a with h | h
  · right
    have : (X + 1) * (X + 1) ≤ a * a := Nat.mul_le_mul h h
    nlinarith
  · left
    exact Nat.mul_le_mul h h

theorem gap' (a X : ℕ) : a * a + 2 * X ≤ X * X + 1 ∨ X * X ≤ a * a := by
  rcases Nat.lt_or_ge a X with h | h
  · left
    have : (a + 1) * (a + 1) ≤ X * X := Nat.mul_le_mul h h
    nlinarith
  · right
    exact Nat.mul_le_mul h h

theorem sq_mod (q : ℕ) : (q * q) % 2 = q % 2 := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [Nat.mul_mod, h]

theorem F1_sq (a p : ℕ) (h : F1 (a * a) p) (hp : 45 ≤ p) : False := by
  unfold F1 at h
  have h1 := op_cases _ _ _ (rfl : op (a * a) p = op (a * a) p)
  have h2 := sq_mod p
  have g1 := gap a p
  have g2 := gap' a p
  omega

theorem F2_sq (z c a p q : ℕ) (hz : ZC z c) (h : F2 z c (a * a) p q) (hq : 45 ≤ q) : False := by
  unfold ZC at hz
  unfold F2 at h
  have h1 := op_cases _ _ _ (rfl : op (a * a) p = op (a * a) p)
  have h2 := sq_mod q
  have g1 := gap a q
  have g2 := gap' a q
  have h5 : 45 * q ≤ q * q := Nat.mul_le_mul hq le_rfl
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h | h, h' | h'⟩ <;>
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> omega

theorem F3_sq (a p q : ℕ) (h : F3 (a * a) p q) (hq : 45 ≤ q) : False := by
  unfold F3 at h
  have h1 := op_cases _ _ _ (rfl : op (a * a) p = op (a * a) p)
  have h3 := op_cases _ _ _ (rfl : op (op (a * a) p) (q * q) = _)
  have h2 := sq_mod q
  have h4 := sq_mod (q * q)
  have h5 : 45 * q ≤ q * q := Nat.mul_le_mul hq le_rfl
  have g1 := gap a (q * q)
  have g2 := gap' a (q * q)
  have h6 : 45 * (q * q) ≤ q * q * (q * q) := Nat.mul_le_mul (by omega) le_rfl
  omega

theorem F4_sq2 (r b q : ℕ) (h : F4 r (b * b) q) (hq : 45 ≤ q) : False := by
  unfold F4 F3 at h
  have h1 := op_cases _ _ _ (rfl : op (b * b) q = op (b * b) q)
  have h2 := sq_mod q
  have h5 : 45 * q ≤ q * q := Nat.mul_le_mul hq le_rfl
  have g1 := gap b q
  have g2 := gap' b q
  have h3 := h.1
  clear h
  omega

theorem op_even {s u t : ℕ} (h : op s u = t) (ht : t % 2 = 0) : s + u = t := by
  have := op_cases _ _ _ h
  omega

theorem op_odd {s u t : ℕ} (h : op s u = t) (ht : t % 2 = 1) (hu : u < t) : s = u + t := by
  have := op_cases _ _ _ h
  omega

theorem F4_sq1 (a p q : ℕ) (h : F4 (a * a) p q) (hq : 45 ≤ q) : False := by
  unfold F4 F3 at h
  obtain ⟨h, h'⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, op p q = v := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ v, op (a * a) p = v := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ v, op s1 (q * q) = v := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, op s2 (v * v) = t := ⟨_, rfl⟩
  rw [hs1, hs2, hv, ht] at h'
  rw [hv] at h
  have h2 := sq_mod q
  have h7 := sq_mod v
  have h8 := sq_mod (v * v)
  have h5 : 45 * q ≤ q * q := Nat.mul_le_mul hq le_rfl
  have hv1 : 45 * 44 ≤ v := by omega
  have h9 : 1000 * v ≤ v * v := Nat.mul_le_mul (by omega) le_rfl
  have g1 := gap a (v * v)
  have g2 := gap' a (v * v)
  have h10 : 45 * (v * v) ≤ v * v * (v * v) := Nat.mul_le_mul (by omega) le_rfl
  generalize v * v * (v * v) = V2 at *
  generalize v * v = V at *
  generalize q * q = Q at *
  generalize a * a = aa at *
  rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
  · have m1 : v % 2 = 1 := by omega
    have e1 : p = q + v := op_odd hv m1 (by omega)
    have m2 : t % 2 = 0 := by clear g1 g2; omega
    have e3 : s2 + V = t := op_even ht m2
    have e4 : s1 = Q + s2 := op_odd hs2 (by clear g1 g2; omega) (by clear g1 g2; omega)
    have e5 : aa = p + s1 := op_odd hs1 (by clear g1 g2; omega) (by clear g1 g2; omega)
    clear hv hs1 hs2 ht
    rcases h' with h' | h' <;> rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> omega
  · have m1 : v % 2 = 0 := by omega
    have e1 : p + q = v := op_even hv m1
    have m2 : t % 2 = 1 := by clear g1 g2; omega
    have e3 : s2 = V + t := op_odd ht m2 (by clear g1 g2; omega)
    have e4 : s1 = Q + s2 := op_odd hs2 (by clear g1 g2; omega) (by clear g1 g2; omega)
    have e5 : aa + p = s1 := op_even hs1 (by clear g1 g2; omega)
    clear hv hs1 hs2 ht
    rcases h' with h' | h' <;> rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> omega

theorem F5_sq2 (z c r b q : ℕ) (hz : ZC z c) (h : F5 z c r (b * b) q) (hq : 45 ≤ q) : False := by
  unfold F5 F2 at h
  unfold ZC at hz
  obtain ⟨h, -⟩ := h
  have h1 := op_cases _ _ _ (rfl : op (b * b) q = op (b * b) q)
  have h2 := sq_mod q
  have h5 : 45 * q ≤ q * q := Nat.mul_le_mul hq le_rfl
  have g1 := gap b q
  have g2 := gap' b q
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with h | h <;>
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> omega

theorem F5_sq1 (z c a p q : ℕ) (hz : ZC z c) (h : F5 z c (a * a) p q) (hq : 45 ≤ q) : False := by
  unfold F5 F2 at h
  unfold ZC at hz
  obtain ⟨h, h'⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, op p q = v := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ v, op (a * a) p = v := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, op s1 (q * q) = t := ⟨_, rfl⟩
  rw [hs1, hv, ht] at h'
  rw [hv] at h
  have h2 := sq_mod q
  have h7 := sq_mod v
  have h5 : 45 * q ≤ q * q := Nat.mul_le_mul hq le_rfl
  have hz1 : z % 2 = 1 ∧ c % 2 = 1 ∧ z + c ≤ 40 := by omega
  have hv1 : 1000 ≤ v := by omega
  have h9 : 1000 * v ≤ v * v := Nat.mul_le_mul (by omega) le_rfl
  have hmod : (v + q) % 2 = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
  · have m1 : v % 2 = 1 := by omega
    have e1 : p = q + v := op_odd hv m1 (by omega)
    have e3 : s1 + q * q = t := op_even ht (by omega)
    have e5 : a * a + p = s1 := op_even hs1 (by omega)
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have e6 : (w + 1) * (w + 1) = w * w + 2 * w + 1 := by ring
    rw [e6] at h' h9
    have g1 := gap a w
    have g2 := gap' a w
    clear hv hs1 ht h2 h7 hz e6
    rcases h with h | h <;> rcases h' with h' | h' <;> rcases g1 with g1 | g1 <;>
      rcases g2 with g2 | g2 <;> omega
  · have m1 : v % 2 = 0 := by omega
    have e1 : p + q = v := op_even hv m1
    have e3 : s1 = q * q + t := op_odd ht (by omega) (by omega)
    have e5 : a * a + p = s1 := op_even hs1 (by omega)
    have g1 := gap a v
    have g2 := gap' a v
    clear hv hs1 ht h2 h7 hz
    rcases h with h | h <;> rcases h' with h' | h' <;> rcases g1 with g1 | g1 <;>
      rcases g2 with g2 | g2 <;> omega

/-! ### Assembly -/

theorem reach_inv {x y z : ℕ} (h : Reach x y z) :
    (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 2) ∨
    (∃ r p q, Reach r p q ∧ x = p * p ∧ y = op r p ∧ z = q * q) ∨
    (∃ r p q, Reach r p q ∧ x = op r p ∧ y = q * q ∧ z = op p q) := by
  cases h with
  | b1 => left; omega
  | b2 => left; omega
  | b3 => left; omega
  | b4 => left; omega
  | even h => exact Or.inr (Or.inl ⟨_, _, _, h, rfl, rfl, rfl⟩)
  | odd h => exact Or.inr (Or.inr ⟨_, _, _, h, rfl, rfl, rfl⟩)

theorem F4_false {r p q : ℕ} (hR : Reach r p q) (h : F4 r p q) : False := by
  by_cases hq : q < 45
  · exact F4_small r p q hq h hR
  · rcases reach_inv hR with hb | ⟨r', p', q', _, rfl, rfl, rfl⟩ | ⟨r', p', q', _, rfl, rfl, rfl⟩
    · omega
    · exact F4_sq1 _ _ _ h (by omega)
    · exact F4_sq2 _ _ _ h (by omega)

theorem F3_false {r p q : ℕ} (hR : Reach r p q) (h : F3 r p q) : False := by
  by_cases hq : q < 45
  · exact F3_small r p q hq h hR
  · rcases reach_inv hR with hb | ⟨r', p', q', _, rfl, rfl, rfl⟩ | ⟨r', p', q', hR', rfl, rfl, rfl⟩
    · omega
    · exact F3_sq _ _ _ h (by omega)
    · exact F4_false hR' h

theorem F1_false {r p : ℕ} (hR : Reach r p 1) (h : F1 r p) : False := by
  by_cases hp : p < 45
  · exact F1_small r p hp h hR
  · rcases reach_inv hR with hb | ⟨r', p', q', _, rfl, rfl, hq⟩ | ⟨r', p', q', hR', rfl, rfl, hq⟩
    · omega
    · exact F1_sq _ _ h (by omega)
    · have h3 := op_cases _ _ _ hq.symm
      exact F3_false hR' ⟨by omega, h⟩

theorem F5_false {z c r p q : ℕ} (hz : ZC z c) (hR : Reach r p q) (h : F5 z c r p q) : False := by
  by_cases hq : q < 45
  · exact F5_small z c r p q hz hq h hR
  · rcases reach_inv hR with hb | ⟨r', p', q', _, rfl, rfl, rfl⟩ | ⟨r', p', q', _, rfl, rfl, rfl⟩
    · omega
    · exact F5_sq1 z c _ _ _ hz h (by omega)
    · exact F5_sq2 z c _ _ _ hz h (by omega)

theorem F2_false {z c r p q : ℕ} (hz : ZC z c) (hR : Reach r p q) (h : F2 z c r p q) : False := by
  by_cases hq : q < 45
  · exact F2_small z c r p q hz hq h hR
  · rcases reach_inv hR with hb | ⟨r', p', q', _, rfl, rfl, rfl⟩ | ⟨r', p', q', hR', rfl, rfl, rfl⟩
    · omega
    · exact F2_sq z c _ _ _ hz h (by omega)
    · exact F5_false hz hR' h

theorem Q_false {z c r p : ℕ} (hz : ZC z c) (hR : Reach r p c) (h : r = p + z ∨ p = r + z) :
    False := by
  have hz' := hz
  unfold ZC at hz'
  rcases reach_inv hR with hb | ⟨r', p', q', hR', hx, hy, hq⟩ | ⟨r', p', q', hR', hx, hy, hq⟩
  · omega
  · have hq1 : q' < 3 := by
      by_contra hcon
      have : 3 * 3 ≤ q' * q' := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hq2 : q' = 1 := by interval_cases q' <;> omega
    subst hq2
    refine F1_false hR' ?_
    unfold F1
    omega
  · have h3 := op_cases _ _ _ hq.symm
    refine F2_false hz hR' ⟨by omega, by omega⟩

theorem not_sq {q n : ℕ} (hn : n = 20 ∨ n = 34 ∨ n = 40 ∨ n = 2 ∨ n = 3 ∨ n = 5) (h : n = q * q) :
    False := by
  have hq : q < 7 := by
    by_contra hcon
    have : 7 * 7 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases q <;> omega

theorem sq4 {q : ℕ} (h : 4 = q * q) : q = 2 := by
  have hq : q < 3 := by
    by_contra hcon
    have : 3 * 3 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases q <;> omega

theorem pairs {x y : ℕ} (hx : x ≠ 40) (h : op (y * y) (op x y) = 40) :
    (x = 34 ∧ (y = 2 ∨ y = 3)) ∨ (x = 20 ∧ (y = 4 ∨ y = 5)) := by
  have h1 := op_cases _ _ _ h
  have h2 := op_cases _ _ _ (rfl : op x y = op x y)
  have hy : y < 7 := by
    by_contra hcon
    have : 7 * 7 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases y <;> omega

theorem op20 {r p q : ℕ} (hR : Reach r p q) (h : 20 = op r p) (hq : 4 = q * q) : False := by
  have hq2 := sq4 hq
  subst hq2
  have h3 := op_cases _ _ _ h.symm
  exact ex20 r p (by omega) hR

theorem caseI_first {r p q : ℕ} (hR : Reach r p q) (hr : r ≠ 40) : op (p * p) (op r p) ≠ 40 := by
  intro h
  have hp := pairs hr h
  rcases reach_inv hR with hb | ⟨r', p', q', hR', hx, hy, hq⟩ | ⟨r', p', q', hR', hx, hy, hq⟩
  · omega
  · exact not_sq (by omega) hx
  · by_cases h4 : p = 4
    · exact op20 hR' (by omega) (by omega)
    · exact not_sq (by omega) hy

theorem caseI_last {r p q : ℕ} (hR : Reach r p q) (hp : p ≠ 40) : op (q * q) (op p q) ≠ 40 := by
  intro h
  have hp := pairs hp h
  rcases reach_inv hR with hb | ⟨r', p', q', hR', hx, hy, hq⟩ | ⟨r', p', q', hR', hx, hy, hq⟩
  · omega
  · by_cases h4 : q = 4
    · exact op20 hR' (by omega) (by omega)
    · exact not_sq (by omega) hq
  · exact not_sq (by omega) hy

theorem caseII {r p q : ℕ} (hR : Reach r p q) (h0 : op r p ≠ 40) : op (op r p) (q * q) ≠ 40 := by
  intro h
  have h1 := op_cases _ _ _ h
  have h2 := op_cases _ _ _ (rfl : op r p = op r p)
  have hq : q < 7 := by
    by_contra hcon
    have : 7 * 7 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases q
  · omega
  · exact Q_false (z := 39) (c := 1) (Or.inl ⟨rfl, rfl⟩) hR (by omega)
  · exact ex36 r p (by omega) hR
  · exact Q_false (z := 31) (c := 3) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hR (by omega)
  · exact ex24 r p (by omega) hR
  · exact Q_false (z := 15) (c := 5) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hR (by omega)
  · exact ex4 r p (by omega) hR

theorem inv40 {r p q : ℕ} (hR : Reach r p q) :
    r ≠ 40 ∧ p ≠ 40 ∧ q ≠ 40 ∧ op r p ≠ 40 ∧ op p q ≠ 40 := by
  induction hR with
  | b1 => simp [op]
  | b2 => simp [op]
  | b3 => simp [op]
  | b4 => simp [op]
  | even hR ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    exact ⟨fun h => not_sq (by omega) h.symm, i4, fun h => not_sq (by omega) h.symm,
      caseI_first hR i1, caseII hR i4⟩
  | odd hR ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    exact ⟨i4, fun h => not_sq (by omega) h.symm, i5, caseII hR i4, caseI_last hR i2⟩

theorem A_ne (n : ℕ) : A n ≠ 40 := by
  by_cases hn : 4 ≤ n
  · exact (inv40 (reach_A n hn)).2.2.1
  · obtain ⟨h0, h1, h2, h3, _⟩ := A_small
    interval_cases n <;> omega

end OMA.A337253

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337253.main) := by
  intro h
  obtain ⟨n, hn⟩ := h 40
  exact OMA.A337253.A_ne n hn
