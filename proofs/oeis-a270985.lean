import OMAStatements.S_oeis_a270985

/-!
# A270985 (Rule 238): the closed form, the order-four recurrence and the generating function

Every cell of the automaton is described explicitly. For the cell with `{|i|, |j|} = {x, y}`, `x ≤ y`, and
`p` the largest power of two `≤ x + y`:

* it first turns ON at time `G x y`, a two-copy recursion: a forward copy `p + G x (y - p)` when `p ≤ y`,
  and a reflected side copy `p - 1 + G (p - y) (x + 1)` otherwise (never, on `y = x` and `y = x + 1`);
* it turns OFF again (for good) at time `K x y`, the same recursion with three explicit exceptional families.

Both are verified against the local rule by induction on `x + y` (`mono`, `off_rule`, `cell_eq`). Counting the
cells then gives two linear recursions over dyadic scales.
-/

namespace OMA.Rule238

open OMA.S_oeis_a270985


/-! ## Definitions -/

/-- First-ON time on the octant `x ≤ y`. -/
def G (x y : ℕ) : Option ℕ :=
  if h0 : x + y = 0 then some 0
  else if x = y then none
  else
    if h1 : 2 ^ Nat.log 2 (x + y) ≤ y then
      (G (min x (y - 2 ^ Nat.log 2 (x + y))) (max x (y - 2 ^ Nat.log 2 (x + y)))).map
        (· + 2 ^ Nat.log 2 (x + y))
    else if h2 : y ≤ x + 1 then none
    else
      (G (min (2 ^ Nat.log 2 (x + y) - y) (x + 1)) (max (2 ^ Nat.log 2 (x + y) - y) (x + 1))).map
        (· + (2 ^ Nat.log 2 (x + y) - 1))
termination_by x + y
decreasing_by
  all_goals
    have hp := Nat.pow_log_le_self 2 h0
    have hp1 : 0 < 2 ^ Nat.log 2 (x + y) := Nat.two_pow_pos _
    omega

/-- First-OFF time on the octant `x ≤ y`. -/
def K (x y : ℕ) : Option ℕ :=
  if h0 : x + y = 0 then some 2
  else if x + y = 1 then none
  else if x = y then none
  else
    if h1 : 2 ^ Nat.log 2 (x + y) ≤ y then
      if y = 2 ^ Nat.log 2 (x + y) ∧ 0 < x then
        if x % 4 = 2 ∧ x + 6 ≤ 2 ^ Nat.log 2 (x + y) then some (2 ^ Nat.log 2 (x + y) + x + 4)
        else none
      else
        (K (min x (y - 2 ^ Nat.log 2 (x + y))) (max x (y - 2 ^ Nat.log 2 (x + y)))).map
          (· + 2 ^ Nat.log 2 (x + y))
    else if h2 : y ≤ x + 1 then none
    else if x + y = 2 ^ Nat.log 2 (x + y) ∧ 2 ^ Nat.log 2 (x + 1) = x + 1 ∧
        4 * (x + 1) ≤ 2 ^ Nat.log 2 (x + y) then
      some (2 ^ Nat.log 2 (x + y) + 4 * x + 2)
    else if y + 1 = 2 ^ Nat.log 2 (x + y) ∧ x % 8 = 6 ∧ x + 10 ≤ 2 ^ Nat.log 2 (x + y) then none
    else
      (K (min (2 ^ Nat.log 2 (x + y) - y) (x + 1)) (max (2 ^ Nat.log 2 (x + y) - y) (x + 1))).map
        (· + (2 ^ Nat.log 2 (x + y) - 1))
termination_by x + y
decreasing_by
  all_goals
    have hp := Nat.pow_log_le_self 2 h0
    have hp1 : 0 < 2 ^ Nat.log 2 (x + y) := Nat.two_pow_pos _
    omega

def g (a b : ℕ) : Option ℕ := G (min a b) (max a b)
def k (a b : ℕ) : Option ℕ := K (min a b) (max a b)

lemma g_comm (a b : ℕ) : g a b = g b a := by unfold g; rw [min_comm, max_comm]
lemma k_comm (a b : ℕ) : k a b = k b a := by unfold k; rw [min_comm, max_comm]
lemma g_le {a b : ℕ} (h : a ≤ b) : g a b = G a b := by
  unfold g; rw [min_eq_left h, max_eq_right h]
lemma k_le {a b : ℕ} (h : a ≤ b) : k a b = K a b := by
  unfold k; rw [min_eq_left h, max_eq_right h]

/-! ## Levels -/

/-- `p` is a power of two. -/
def Pw (p : ℕ) : Prop := ∃ m, p = 2 ^ m

lemma log_level {p s : ℕ} (hp : Pw p) (h1 : p ≤ s) (h2 : s < 2 * p) : 2 ^ Nat.log 2 s = p := by
  obtain ⟨m, rfl⟩ := hp
  have : Nat.log 2 s = m :=
    Nat.log_eq_of_pow_le_of_lt_pow h1 (by rw [pow_succ]; omega)
  rw [this]

lemma exists_level {s : ℕ} (h : 0 < s) : ∃ p, Pw p ∧ p ≤ s ∧ s < 2 * p := by
  refine ⟨2 ^ Nat.log 2 s, ⟨_, rfl⟩, Nat.pow_log_le_self 2 (by omega), ?_⟩
  have := Nat.lt_pow_succ_log_self (b := 2) (by omega) s
  rw [Nat.succ_eq_add_one, pow_succ] at this
  omega

lemma Pw.pos {p : ℕ} (hp : Pw p) : 0 < p := by
  obtain ⟨m, rfl⟩ := hp; exact Nat.two_pow_pos m

/-- A power of two that exceeds `n` is divisible by `n`, for `n = 2, 4, 8`. -/
lemma Pw.mod2 {p : ℕ} (hp : Pw p) (h : 2 ≤ p) : p % 2 = 0 := by
  obtain ⟨m, rfl⟩ := hp
  match m with
  | 0 => simp at h
  | j + 1 => rw [pow_succ]; omega

lemma Pw.mod4 {p : ℕ} (hp : Pw p) (h : 3 ≤ p) : p % 4 = 0 := by
  obtain ⟨m, rfl⟩ := hp
  match m with
  | 0 => simp at h
  | 1 => simp at h
  | j + 2 => rw [pow_add]; omega

lemma Pw.mod8 {p : ℕ} (hp : Pw p) (h : 5 ≤ p) : p % 8 = 0 := by
  obtain ⟨m, rfl⟩ := hp
  match m with
  | 0 => simp at h
  | 1 => simp at h
  | 2 => simp at h
  | j + 3 => rw [pow_add]; omega

lemma Pw.dvd_two_mul {p q : ℕ} (hp : Pw p) (hq : Pw q) (h : p < q) : 2 * p ≤ q := by
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨n, rfl⟩ := hq
  have hmn : m < n := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show m + 1 ≤ n by omega)
  rw [pow_succ] at this
  omega

lemma Pw.double {p : ℕ} (hp : Pw p) : Pw (2 * p) := by
  obtain ⟨m, rfl⟩ := hp
  exact ⟨m + 1, by rw [pow_succ]; ring⟩

lemma Pw.half {p : ℕ} (hp : Pw p) (h : 2 ≤ p) : ∃ q, Pw q ∧ p = 2 * q := by
  obtain ⟨m, rfl⟩ := hp
  match m with
  | 0 => simp at h
  | j + 1 => exact ⟨2 ^ j, ⟨j, rfl⟩, by rw [pow_succ]; ring⟩

lemma isPow_iff (n : ℕ) : 2 ^ Nat.log 2 n = n ↔ Pw n := by
  constructor
  · intro h; exact ⟨_, h.symm⟩
  · rintro ⟨m, rfl⟩; rw [Nat.log_pow (by norm_num)]

instance : DecidablePred Pw := fun n => decidable_of_iff _ (isPow_iff n)

/-! ## Unfolding equations -/

lemma g_zero : g 0 0 = some 0 := by
  rw [g_le le_rfl, G]; simp

lemma k_zero : k 0 0 = some 2 := by
  rw [k_le le_rfl, K]; simp

lemma g_diag {x : ℕ} (h : 0 < x) : g x x = none := by
  rw [g_le le_rfl, G, dif_neg (by omega), if_pos rfl]

lemma k_diag {x : ℕ} (h : 0 < x) : k x x = none := by
  rw [k_le le_rfl, K, dif_neg (by omega)]
  split_ifs <;> first | rfl | omega

lemma k_one : k 0 1 = none := by
  rw [k_le (by omega), K, dif_neg (by omega), if_pos (by omega)]

/-- Forward copy. -/
lemma g_U {p x y : ℕ} (hp : Pw p) (hxy : x ≤ y) (hy : p ≤ y) (hs : x + y < 2 * p) :
    g x y = (g x (y - p)).map (· + p) := by
  have h0 := hp.pos
  have hl := log_level hp (show p ≤ x + y by omega) hs
  rw [g_le hxy, G, dif_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_pos hy]; rfl

/-- Side copy. -/
lemma g_L {p x y : ℕ} (hp : Pw p) (hxy : x + 2 ≤ y) (hy : y < p) (hs : p ≤ x + y) :
    g x y = (g (p - y) (x + 1)).map (· + (p - 1)) := by
  have hl := log_level hp hs (show x + y < 2 * p by omega)
  rw [g_le (by omega), G, dif_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_neg (by omega), dif_neg (by omega)]; rfl

lemma g_W {p x y : ℕ} (hp : Pw p) (hxy : y = x + 1) (hy : y < p) (hs : p ≤ x + y) :
    g x y = none := by
  have hl := log_level hp hs (show x + y < 2 * p by omega)
  rw [g_le (by omega), G, dif_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_neg (by omega), dif_pos (by omega)]

lemma k_row {p x : ℕ} (hp : Pw p) (hx : 0 < x) (hxp : x < p) :
    k x p = if x % 4 = 2 ∧ x + 6 ≤ p then some (p + x + 4) else none := by
  have hl := log_level hp (show p ≤ x + p by omega) (show x + p < 2 * p by omega)
  rw [k_le hxp.le, K, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_pos le_rfl, if_pos (And.intro (by trivial) hx)]

lemma k_U {p x y : ℕ} (hp : Pw p) (hp2 : 2 ≤ p) (hxy : x ≤ y) (hy : p ≤ y) (hs : x + y < 2 * p)
    (hrow : y ≠ p ∨ x = 0) : k x y = (k x (y - p)).map (· + p) := by
  have hl := log_level hp (show p ≤ x + y by omega) hs
  rw [k_le hxy, K, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_pos hy, if_neg (by omega)]; rfl

lemma k_W {p x y : ℕ} (hp : Pw p) (hxy : y = x + 1) (hy : y < p) (hs : p ≤ x + y) :
    k x y = none := by
  have hl := log_level hp hs (show x + y < 2 * p by omega)
  rw [k_le (by omega), K, dif_neg (by omega)]
  split_ifs with h1 h2 h3 <;> first | rfl | (simp only [hl] at *; omega)

lemma k_A {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hxy : x + 2 ≤ y) (hy : y < p) (hs : x + y = p)
    (hx1 : Pw (x + 1)) (h4 : 4 * (x + 1) ≤ p) : k x y = some (p + 4 * x + 2) := by
  have hl := log_level hp (show p ≤ x + y by omega) (show x + y < 2 * p by omega)
  have hx1' := (isPow_iff (x + 1)).2 hx1
  rw [k_le (by omega), K, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_neg (by omega), dif_neg (by omega), if_pos ⟨hs, hx1', h4⟩]

lemma k_B {p x y : ℕ} (hp : Pw p) (hy : y + 1 = p) (h8 : x % 8 = 6) (h10 : x + 10 ≤ p) :
    k x y = none := by
  have hl := log_level hp (show p ≤ x + y by omega) (show x + y < 2 * p by omega)
  rw [k_le (by omega), K, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos ⟨hy, h8, h10⟩]

lemma k_L {p x y : ℕ} (hp : Pw p) (hxy : x + 2 ≤ y) (hy : y < p) (hs : p ≤ x + y)
    (hA : ¬ (x + y = p ∧ Pw (x + 1) ∧ 4 * (x + 1) ≤ p))
    (hB : ¬ (y + 1 = p ∧ x % 8 = 6 ∧ x + 10 ≤ p)) :
    k x y = (k (p - y) (x + 1)).map (· + (p - 1)) := by
  have hl := log_level hp hs (show x + y < 2 * p by omega)
  rw [k_le (by omega), K, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [hl]
  rw [dif_neg (by omega), dif_neg (by omega), if_neg (by rw [isPow_iff]; exact hA), if_neg hB]
  rfl

/-! ## Elementary facts about the two time functions -/

/-- Induction along `a + b`, on the octant. -/
lemma oct_induction {P : ℕ → ℕ → Prop} (hsymm : ∀ a b, P a b → P b a)
    (h : ∀ x y, x ≤ y → (∀ a b, a + b < x + y → P a b) → P x y) : ∀ a b, P a b := by
  have : ∀ s a b, a + b = s → P a b := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b hab
      rcases le_total a b with hle | hle
      · exact h a b hle (fun c d hcd => ih (c + d) (by omega) c d rfl)
      · exact hsymm b a (h b a hle (fun c d hcd => ih (c + d) (by omega) c d rfl))
  exact fun a b => this _ a b rfl

lemma map_add_eq_some {o : Option ℕ} {d v : ℕ} (h : o.map (· + d) = some v) :
    ∃ u, o = some u ∧ v = u + d := by
  cases o with
  | none => simp at h
  | some u => simp at h; exact ⟨u, rfl, h.symm⟩

/-- The cases of the recursion, packaged once. -/
lemma cases_oct (x y : ℕ) (hxy : x ≤ y) :
    (x = 0 ∧ y = 0) ∨ (0 < x ∧ x = y) ∨
    (∃ p, Pw p ∧ x < y ∧ p ≤ y ∧ x + y < 2 * p) ∨
    (∃ p, Pw p ∧ y = x + 1 ∧ y < p ∧ p ≤ x + y) ∨
    (∃ p, Pw p ∧ x + 2 ≤ y ∧ y < p ∧ p ≤ x + y) := by
  by_cases h0 : x + y = 0
  · left; omega
  right
  by_cases hd : x = y
  · left; omega
  right
  obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < x + y by omega)
  by_cases hy : p ≤ y
  · left; exact ⟨p, hp, by omega, hy, h2⟩
  right
  by_cases hw : y = x + 1
  · left; exact ⟨p, hp, hw, by omega, h1⟩
  right
  exact ⟨p, hp, by omega, by omega, h1⟩

/-- A cell turns on no earlier than its distance to the seed, with the same parity. -/
lemma g_bound : ∀ a b v, g a b = some v → a + b ≤ v ∧ v % 2 = (a + b) % 2 := by
  refine oct_induction (P := fun a b => ∀ v, g a b = some v → a + b ≤ v ∧ v % 2 = (a + b) % 2)
    ?_ ?_
  · intro a b h v hv
    rw [g_comm] at hv
    have := h v hv
    omega
  intro x y hxy ih v hv
  rcases cases_oct x y hxy with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩ | ⟨p, hp, hlt, hy, hs⟩ |
    ⟨p, hp, hw, hy, hs⟩ | ⟨p, hp, h2, hy, hs⟩
  · rw [g_zero] at hv; simp at hv; omega
  · rw [g_diag hx] at hv; simp at hv
  · rw [g_U hp hxy hy hs] at hv
    obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
    have h0 := hp.pos
    have := ih x (y - p) (by omega) u hu
    rcases Nat.lt_or_ge p 2 with h1 | h1
    · omega
    · have := hp.mod2 h1; omega
  · rw [g_W hp hw hy hs] at hv; simp at hv
  · rw [g_L hp h2 hy hs] at hv
    obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
    have := ih (p - y) (x + 1) (by omega) u hu
    have := hp.mod2 (by omega)
    omega

/-- All cells at distance `< q` that ever turn on do so before time `q`. -/
lemma g_lt : ∀ a b v q, g a b = some v → Pw q → a + b < q → v < q := by
  refine oct_induction (P := fun a b => ∀ v q, g a b = some v → Pw q → a + b < q → v < q) ?_ ?_
  · intro a b h v q hv hq hs
    rw [g_comm] at hv
    exact h v q hv hq (by omega)
  intro x y hxy ih v q hv hq hq'
  rcases cases_oct x y hxy with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩ | ⟨p, hp, hlt, hy, hs⟩ |
    ⟨p, hp, hw, hy, hs⟩ | ⟨p, hp, h2, hy, hs⟩
  · rw [g_zero] at hv; simp at hv; have := hq.pos; omega
  · rw [g_diag hx] at hv; simp at hv
  · rw [g_U hp hxy hy hs] at hv
    obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
    have h0 := hp.pos
    have := ih x (y - p) (by omega) u p hu hp (by omega)
    have := hp.dvd_two_mul hq (by omega)
    omega
  · rw [g_W hp hw hy hs] at hv; simp at hv
  · rw [g_L hp h2 hy hs] at hv
    obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
    have := ih (p - y) (x + 1) (by omega) u p hu hp (by omega)
    have := hp.dvd_two_mul hq (by omega)
    omega

lemma k_bound : ∀ a b v, k a b = some v → 2 ≤ v ∧ v % 2 = (a + b) % 2 := by
  refine oct_induction (P := fun a b => ∀ v, k a b = some v → 2 ≤ v ∧ v % 2 = (a + b) % 2) ?_ ?_
  · intro a b h v hv
    rw [k_comm] at hv
    have := h v hv
    omega
  intro x y hxy ih v hv
  rcases cases_oct x y hxy with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩ | ⟨p, hp, hlt, hy, hs⟩ |
    ⟨p, hp, hw, hy, hs⟩ | ⟨p, hp, h2, hy, hs⟩
  · rw [k_zero] at hv; simp at hv; omega
  · rw [k_diag hx] at hv; simp at hv
  · have h0 := hp.pos
    rcases Nat.lt_or_ge p 2 with h1 | h1
    · have e1 : y = 1 := by omega
      have e2 : x = 0 := by omega
      subst e1 e2
      rw [k_one] at hv; simp at hv
    have := hp.mod2 h1
    by_cases hrow : y ≠ p ∨ x = 0
    · rw [k_U hp h1 hxy hy hs hrow] at hv
      obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
      have := ih x (y - p) (by omega) u hu
      omega
    · have e : y = p := by omega
      subst e
      rw [k_row hp (by omega) hlt] at hv
      split_ifs at hv with h
      simp at hv; omega
  · rw [k_W hp hw hy hs] at hv; simp at hv
  · have := hp.mod2 (by omega)
    by_cases hA : x + y = p ∧ Pw (x + 1) ∧ 4 * (x + 1) ≤ p
    · rcases Nat.eq_zero_or_pos x with hx | hx
      · omega
      rw [k_A hp hx h2 hy hA.1 hA.2.1 hA.2.2] at hv
      simp at hv; omega
    by_cases hB : y + 1 = p ∧ x % 8 = 6 ∧ x + 10 ≤ p
    · rw [k_B hp hB.1 hB.2.1 hB.2.2] at hv; simp at hv
    rw [k_L hp h2 hy hs hA hB] at hv
    obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
    have := ih (p - y) (x + 1) (by omega) u hu
    omega

/-! ## Boolean state predicates -/

/-- Turned on by time `t`. -/
def B (a b t : ℕ) : Bool := (g a b).any (fun v => decide (v ≤ t))
/-- Turned off by time `t`. -/
def Z (a b t : ℕ) : Bool := (k a b).any (fun v => decide (v ≤ t))
/-- ON at time `t`. -/
def S (a b t : ℕ) : Bool := B a b t && !Z a b t

lemma B_comm (a b t : ℕ) : B a b t = B b a t := by unfold B; rw [g_comm]
lemma Z_comm (a b t : ℕ) : Z a b t = Z b a t := by unfold Z; rw [k_comm]
lemma S_comm (a b t : ℕ) : S a b t = S b a t := by unfold S; rw [B_comm, Z_comm]

lemma B_some {a b v : ℕ} (h : g a b = some v) (t : ℕ) : B a b t = decide (v ≤ t) := by
  simp [B, h]
lemma B_none {a b : ℕ} (h : g a b = none) (t : ℕ) : B a b t = false := by simp [B, h]
lemma Z_some {a b v : ℕ} (h : k a b = some v) (t : ℕ) : Z a b t = decide (v ≤ t) := by
  simp [Z, h]
lemma Z_none {a b : ℕ} (h : k a b = none) (t : ℕ) : Z a b t = false := by simp [Z, h]

lemma any_shift (o : Option ℕ) (d t : ℕ) :
    (o.map (· + d)).any (fun v => decide (v ≤ t)) =
      (decide (d ≤ t) && o.any (fun v => decide (v ≤ t - d))) := by
  cases o with
  | none => simp
  | some u =>
    simp only [Option.map_some, Option.any_some]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

lemma B_shift {a b c e d : ℕ} (h : g a b = (g c e).map (· + d)) (t : ℕ) :
    B a b t = (decide (d ≤ t) && B c e (t - d)) := by
  unfold B; rw [h, any_shift]

lemma Z_shift {a b c e d : ℕ} (h : k a b = (k c e).map (· + d)) (t : ℕ) :
    Z a b t = (decide (d ≤ t) && Z c e (t - d)) := by
  unfold Z; rw [h, any_shift]

lemma S_shift {a b c e d : ℕ} (h : g a b = (g c e).map (· + d))
    (h' : k a b = (k c e).map (· + d)) (t : ℕ) :
    S a b t = (decide (d ≤ t) && S c e (t - d)) := by
  unfold S; rw [B_shift h, Z_shift h']
  by_cases hd : d ≤ t <;> simp [hd]

lemma B_early {a b t : ℕ} (h : t < a + b) : B a b t = false := by
  cases e : g a b with
  | none => exact B_none e t
  | some v =>
    rw [B_some e]
    have := (g_bound a b v e).1
    exact decide_eq_false (by omega)

lemma B_mono {a b t : ℕ} (h : B a b t = true) : B a b (t + 1) = true := by
  cases e : g a b with
  | none => rw [B_none e] at h; simp at h
  | some v =>
    rw [B_some e] at h ⊢
    simp only [decide_eq_true_eq] at h ⊢
    omega

lemma Z_zero (a b : ℕ) : Z a b 0 = false := by
  cases e : k a b with
  | none => exact Z_none e 0
  | some v =>
    rw [Z_some e]
    have := (k_bound a b v e).1
    exact decide_eq_false (by omega)

/-! ## Special rows and columns -/

lemma g_axis (y : ℕ) : g 0 y = some y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · exact g_zero
    obtain ⟨p, hp, h1, h2⟩ := exists_level hy
    have h0 := hp.pos
    rw [g_U hp (by omega) h1 (by omega), ih (y - p) (by omega)]
    simp; omega

lemma g_row {p x : ℕ} (hp : Pw p) (hx : x < p) : g x p = some (p + x) := by
  rw [g_U hp hx.le le_rfl (by omega), Nat.sub_self, g_comm, g_axis]
  simp; omega

lemma g_front (m : ℕ) : ∀ x y, x + y + 1 = 2 ^ m → g x y = some (x + y) := by
  induction m with
  | zero =>
    intro x y h
    have hx : x = 0 := by simp at h; omega
    subst hx
    exact (g_axis y).trans (by simp)
  | succ m ih =>
    intro x y h
    have hp : Pw (2 ^ m) := ⟨m, rfl⟩
    have h0 := hp.pos
    rw [pow_succ] at h
    have key : ∀ x y, x ≤ y → x + y + 1 = 2 ^ m * 2 → g x y = some (x + y) := by
      intro x y hxy h
      rw [g_U hp hxy (by omega) (by omega), ih x (y - 2 ^ m) (by omega)]
      simp; omega
    rcases le_total x y with hxy | hxy
    · exact key x y hxy h
    · rw [g_comm, key y x hxy (by omega), add_comm]

lemma g_front' {p x y : ℕ} (hp : Pw p) (h : x + y + 1 = p) : g x y = some (p - 1) := by
  obtain ⟨m, hm⟩ := hp
  rw [g_front m x y (by omega)]
  simp; omega

/-- Cells on a front line `x + y = 2 ^ m - 1` off the axes have a backward neighbour that never
turns on, and never switch off. -/
lemma front_dead (m : ℕ) : ∀ x y, 0 < x → 0 < y → x + y + 1 = 2 ^ m →
    (g (x - 1) y = none ∨ g x (y - 1) = none) ∧ k x y = none := by
  induction m with
  | zero => intro x y hx hy h; simp at h; omega
  | succ m ih =>
    intro x y hx hy h
    have hp : Pw (2 ^ m) := ⟨m, rfl⟩
    have h0 := hp.pos
    rw [pow_succ] at h
    have key : ∀ x y, 0 < x → x < y → x + y + 1 = 2 ^ m * 2 →
        (g (x - 1) y = none ∨ g x (y - 1) = none) ∧ k x y = none := by
      intro x y hx hxy h
      have hp2 : 2 ≤ 2 ^ m := by omega
      have hy : 2 ^ m ≤ y := by omega
      by_cases e : y = 2 ^ m
      · have ex : x = y - 1 := by omega
        refine ⟨Or.inr (ex ▸ g_diag (by omega)), ?_⟩
        rw [e, k_row hp hx (by omega), if_neg]
        omega
      · obtain ⟨h1, h2⟩ := ih x (y - 2 ^ m) hx (by omega) (by omega)
        constructor
        · rcases h1 with h1 | h1
          · left
            rw [g_U hp (by omega) hy (by omega), h1]; rfl
          · right
            rw [g_U hp (by omega) (by omega) (by omega),
              show y - 1 - 2 ^ m = y - 2 ^ m - 1 by omega, h1]; rfl
        · rw [k_U hp hp2 hxy.le hy (by omega) (Or.inl e), h2]; rfl
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact key x y hx hxy h
    · omega
    · obtain ⟨h1, h2⟩ := key y x hy hxy (by omega)
      refine ⟨?_, by rwa [k_comm]⟩
      rw [g_comm (x - 1), g_comm x (y - 1)]
      exact h1.symm

lemma g_one_even (y : ℕ) (hy : y % 2 = 0) : g 1 y = some (y + 1) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | h
    · rw [g_comm, g_axis]
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 1 by omega)
    have h0 := hp.pos
    have hp2 := hp.mod2 (by omega)
    rw [g_U hp (by omega) (by omega) (by omega), ih (y - p) (by omega) (by omega)]
    simp; omega

lemma g_one_one (y : ℕ) (hy : y % 4 = 1) : g 1 y = none := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.lt_or_ge y 2 with h | h
    · have : y = 1 := by omega
      subst this; exact g_diag (by omega)
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 1 by omega)
    have hp4 := hp.mod4 (by omega)
    rw [g_U hp (by omega) (by omega) (by omega), ih (y - p) (by omega) (by omega)]
    rfl

lemma g_one_three (y : ℕ) (hy : y % 4 = 3) : g 1 y = some (y + 3) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 1 by omega)
    have hp4 := hp.mod4 (by omega)
    by_cases e : y < p
    · rw [g_L hp (by omega) e (by omega), show p - y = 1 by omega,
        g_one_even (1 + 1) (by norm_num)]
      simp; omega
    · rw [g_U hp (by omega) (by omega) (by omega), ih (y - p) (by omega) (by omega)]
      simp; omega

lemma g_two_six (y : ℕ) (hy : y % 8 = 6) : g 2 y = none := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 2 by omega)
    have hp8 := hp.mod8 (by omega)
    by_cases e : y < p
    · have h23 : g 2 3 = none :=
        g_W (p := 4) ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
      rw [g_L hp (by omega) e (by omega), show p - y = 2 by omega, show 2 + 1 = 3 by norm_num, h23]
      rfl
    · rw [g_U hp (by omega) (by omega) (by omega), ih (y - p) (by omega) (by omega)]
      rfl

lemma g_two_three (y : ℕ) (hy : y % 4 = 3) : ∀ v, g 2 y = some v → y + 4 ≤ v := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro v hv
    rcases Nat.lt_or_ge y 4 with h | h
    · have : y = 3 := by omega
      subst this
      rw [g_W (p := 4) ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)] at hv
      simp at hv
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 2 by omega)
    have hp8 := hp.mod8 (by omega)
    by_cases e : y < p
    · rw [g_L hp (by omega) e (by omega), show p - y = 1 by omega,
        show 2 + 1 = 3 by norm_num, g_one_three 3 (by norm_num)] at hv
      simp at hv; omega
    · rw [g_U hp (by omega) (by omega) (by omega)] at hv
      obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
      have := ih (y - p) (by omega) (by omega) u hu
      omega

lemma k_one_none (y : ℕ) (hy : y % 8 ≠ 7) : k 1 y = none := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.lt_or_ge y 2 with h | h
    · rcases Nat.eq_zero_or_pos y with rfl | h'
      · rw [k_comm]; exact k_one
      · have : y = 1 := by omega
        subst this; exact k_diag (by omega)
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 1 by omega)
    have h0 := hp.pos
    have hp2 := hp.mod2 (by omega)
    by_cases e : y < p
    · have hp4 : 4 ≤ p := by
        rcases Nat.lt_or_ge p 3 with h3 | h3
        · omega
        · have := hp.mod4 h3; omega
      have e1 : y = p - 1 := by omega
      have hsmall : p = 4 := by
        by_contra hne
        have := hp.mod8 (by omega)
        omega
      subst hsmall
      have e3 : y = 3 := by omega
      subst e3
      rw [k_L hp (by omega) (by omega) (by omega) (by omega) (by omega),
        show 4 - 3 = 1 by norm_num, show 1 + 1 = 2 by norm_num]
      have h12 : k 1 2 = none := by
        rw [k_row (p := 2) ⟨1, rfl⟩ (by norm_num) (by norm_num), if_neg]
        omega
      rw [h12]; rfl
    by_cases e2 : y = p
    · rw [e2, k_row hp (by omega) (by omega), if_neg]
      omega
    rw [k_U hp (by omega) (by omega) (by omega) (by omega) (Or.inl e2),
      ih (y - p) (by omega)]
    · rfl
    rcases Nat.lt_or_ge p 5 with h5 | h5
    · omega
    · have := hp.mod8 h5; omega

lemma k_one_seven (y : ℕ) (hy : y % 8 = 7) : k 1 y = some (y + 7) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 1 by omega)
    have hp8 := hp.mod8 (by omega)
    by_cases e : y < p
    · rw [k_A hp (by omega) (by omega) e (by omega) ⟨1, rfl⟩ (by omega)]
      congr 1; omega
    · rw [k_U hp (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
        ih (y - p) (by omega) (by omega)]
      simp; omega

lemma k_two_seven (y : ℕ) (hy : y % 8 = 7) : k 2 y = none := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    obtain ⟨p, hp, h1, h2⟩ := exists_level (show 0 < y + 2 by omega)
    have hp8 := hp.mod8 (by omega)
    by_cases e : y < p
    · rw [k_L hp (by omega) e (by omega) (by omega) (by omega), show p - y = 1 by omega,
        show 2 + 1 = 3 by norm_num, k_one_none 3 (by norm_num)]
      rfl
    · rw [k_U hp (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
        ih (y - p) (by omega) (by omega)]
      rfl

lemma k_axis (y : ℕ) (hy : 0 < y) : k 0 y = if y % 2 = 0 then some (y + 2) else none := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.lt_or_ge y 2 with h | h
    · have : y = 1 := by omega
      subst this; rw [k_one]; rfl
    obtain ⟨p, hp, h1, h2⟩ := exists_level hy
    have h0 := hp.pos
    have hp2 := hp.mod2 (by omega)
    rw [k_U hp (by omega) (by omega) h1 (by omega) (Or.inr rfl)]
    rcases Nat.eq_zero_or_pos (y - p) with e | e
    · rw [e, k_zero, if_pos (by omega)]
      simp; omega
    · rw [ih (y - p) (by omega) e]
      by_cases h3 : y % 2 = 0
      · rw [if_pos h3, if_pos (by omega)]
        simp; omega
      · rw [if_neg h3, if_neg (by omega)]
        rfl

/-! ## The monotone rule -/

/-- Absolute value of the left neighbour. -/
def pr (x : ℕ) : ℕ := if x = 0 then 1 else x - 1

lemma pr_pos {x : ℕ} (h : 0 < x) : pr x = x - 1 := if_neg (by omega)

/-- Parity of the number of neighbours already turned on. -/
def par (x y t : ℕ) : Bool :=
  Bool.xor (Bool.xor (B (pr x) y t) (B (x + 1) y t)) (Bool.xor (B x (pr y) t) (B x (y + 1) t))

lemma par_comm (x y t : ℕ) : par x y t = par y x t := by
  unfold par
  rw [B_comm (pr x), B_comm (x + 1), B_comm x (pr y), B_comm x (y + 1)]
  generalize B y (pr x) t = a
  generalize B y (x + 1) t = b
  generalize B (pr y) x t = c
  generalize B (y + 1) x t = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def MonoAt (x y : ℕ) : Prop := 0 < x + y → ∀ t, B x y (t + 1) = (B x y t || par x y t)

/-- It is enough to treat cells that are not yet on. -/
lemma mono_of {x y t : ℕ} (h : B x y t = false → B x y (t + 1) = par x y t) :
    B x y (t + 1) = (B x y t || par x y t) := by
  cases e : B x y t with
  | true => rw [B_mono e]; rfl
  | false => rw [h e]; rfl

lemma mono_diag {x : ℕ} (hx : 0 < x) : MonoAt x x := by
  intro _ t
  have h : par x x t = false := by
    unfold par
    rw [B_comm (pr x), B_comm (x + 1)]
    generalize B x (pr x) t = a
    generalize B x (x + 1) t = b
    cases a <;> cases b <;> rfl
  rw [h, B_none (g_diag hx), B_none (g_diag hx)]
  rfl

lemma mono_axis {y : ℕ} (hy : 0 < y) : MonoAt 0 y := by
  intro _ t
  have h : par 0 y t = Bool.xor (decide (y - 1 ≤ t)) (decide (y + 1 ≤ t)) := by
    unfold par
    rw [show pr 0 = 1 from rfl, pr_pos hy, B_some (g_axis (y - 1)), B_some (g_axis (y + 1)),
      show 0 + 1 = 1 from rfl]
    generalize B 1 y t = a
    cases a <;> simp
  rw [h, B_some (g_axis y), B_some (g_axis y), Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
  omega

lemma mono_row {p x : ℕ} (hp : Pw p) (hx : 0 < x) (hxp : x < p) : MonoAt x p := by
  intro _ t
  apply mono_of
  intro hB
  have hc := g_row hp hxp
  rw [B_some hc] at hB ⊢
  simp only [decide_eq_false_iff_not] at hB
  have h1 : B (x - 1) p t = decide (p + (x - 1) ≤ t) := B_some (g_row hp (by omega)) t
  have h2 : B (x + 1) p t = false := B_early (by omega)
  have h3 : B x (p + 1) t = false := B_early (by omega)
  have h4 : B x (p - 1) t = false := by
    by_cases e1 : x = p - 1
    · rw [← e1]; exact B_none (g_diag hx) t
    by_cases e2 : x = p - 2
    · exact B_none (g_W hp (by omega) (by omega) (by omega)) t
    rw [B_shift (g_L hp (by omega) (by omega) (by omega))]
    rw [show p - (p - 1) = 1 by omega, B_early (a := 1) (b := x + 1) (by omega), Bool.and_false]
  unfold par
  rw [pr_pos hx, pr_pos (show 0 < p by omega), h1, h2, h3, h4]
  simp only [Bool.xor_false]
  rw [decide_eq_decide]
  omega

/-- Forward copy, valid also on the line `a + b = 2 p` for early times. -/
lemma B_fwd {p a b t : ℕ} (hp : Pw p) (hab : a ≤ b) (hb : p ≤ b) (hs : a + b ≤ 2 * p)
    (h : a + b < 2 * p ∨ t < 2 * p - 1) :
    B a b t = (decide (p ≤ t) && B a (b - p) (t - p)) := by
  have h0 := hp.pos
  by_cases e : a + b < 2 * p
  · exact B_shift (g_U hp hab hb e) t
  rw [B_early (a := a) (b := b) (by omega)]
  by_cases h' : p ≤ t
  · rw [B_early (a := a) (b := b - p) (by omega), Bool.and_false]
  · simp [h']

lemma mono_up {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hxy : x < y) (hy : p < y) (hs : x + y < 2 * p)
    (ih : MonoAt x (y - p)) : MonoAt x y := by
  intro _ t
  apply mono_of
  intro hB
  have h0 := hp.pos
  have hc : ∀ t, B x y t = (decide (p ≤ t) && B x (y - p) (t - p)) :=
    fun t => B_shift (g_U hp hxy.le hy.le hs) t
  have hfront : x + y < 2 * p - 1 ∨ t < 2 * p - 1 := by
    by_cases e : x + y < 2 * p - 1
    · exact Or.inl e
    right
    have hf : g x y = some (2 * p - 1) := g_front' hp.double (by omega)
    rw [B_some hf] at hB
    simp only [decide_eq_false_iff_not] at hB
    omega
  have n1 := B_fwd (a := x - 1) (b := y) (t := t) hp (by omega) (by omega) (by omega) (by omega)
  have n2 := B_fwd (a := x + 1) (b := y) (t := t) hp (by omega) (by omega) (by omega) (by omega)
  have n3 := B_fwd (a := x) (b := y - 1) (t := t) hp (by omega) (by omega) (by omega) (by omega)
  have n4 := B_fwd (a := x) (b := y + 1) (t := t) hp (by omega) (by omega) (by omega) (by omega)
  rw [show y - 1 - p = y - p - 1 by omega] at n3
  rw [show y + 1 - p = y - p + 1 by omega] at n4
  rw [hc]
  unfold par
  rw [pr_pos hx, pr_pos (show 0 < y by omega), n1, n2, n3, n4]
  by_cases ht : p ≤ t
  · have e := ih (by omega) (t - p)
    have hB' : B x (y - p) (t - p) = false := by
      rw [hc] at hB; simpa [ht] using hB
    rw [show t + 1 - p = t - p + 1 by omega, e, hB']
    unfold par
    rw [pr_pos hx, pr_pos (show 0 < y - p by omega)]
    simp [ht, show p ≤ t + 1 by omega]
  · simp only [ht, decide_false, Bool.false_and, Bool.xor_false]
    by_cases h1 : p ≤ t + 1
    · rw [show t + 1 - p = 0 by omega, B_early (a := x) (b := y - p) (by omega), Bool.and_false]
    · simp [h1]

lemma mono_wall {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hw : y = x + 1) (hy : y < p)
    (hs : p ≤ x + y) : MonoAt x y := by
  intro _ t
  have hp2 := hp.mod2 (by omega)
  have hc : g x y = none := g_W hp hw hy hs
  have h2 : B (x + 1) y t = false := by
    rw [← hw]; exact B_none (g_diag (by omega)) t
  have h3 : B x (y - 1) t = false := by
    rw [show y - 1 = x by omega]; exact B_none (g_diag hx) t
  have h1 : B (x - 1) y t = decide (2 * p - 2 ≤ t) := by
    have e : g (x - 1) y = some (2 * p - 2) := by
      rw [g_L hp (by omega) hy (by omega),
        g_front' (p := p) (x := p - y) (y := x - 1 + 1) hp (by omega)]
      simp; omega
    exact B_some e t
  have h4 : B x (y + 1) t = decide (2 * p - 2 ≤ t) := by
    have e : g x (y + 1) = some (2 * p - 2) := by
      by_cases e : y + 1 < p
      · rw [g_L hp (by omega) e (by omega),
          g_front' (p := p) (x := p - (y + 1)) (y := x + 1) hp (by omega)]
        simp; omega
      · rw [show y + 1 = p by omega, g_row hp (by omega)]
        congr 1; omega
    exact B_some e t
  have h : par x y t = false := by
    unfold par
    rw [pr_pos hx, pr_pos (show 0 < y by omega), h1, h2, h3, h4]
    simp
  rw [h, B_none hc, B_none hc]
  rfl

lemma mono_side {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hxy : x + 2 ≤ y) (hy : y < p)
    (hs : p ≤ x + y) (ih : MonoAt (p - y) (x + 1)) : MonoAt x y := by
  intro _ t
  apply mono_of
  intro hB
  have hp2 := hp.mod2 (by omega)
  have hc : ∀ t, B x y t = (decide (p - 1 ≤ t) && B (p - y) (x + 1) (t - (p - 1))) :=
    fun t => B_shift (g_L hp hxy hy hs) t
  rw [hc]
  by_cases ht : p - 1 ≤ t
  swap
  · have z : par x y t = false := by
      unfold par
      rw [pr_pos hx, pr_pos (show 0 < y by omega), B_early (a := x - 1) (by omega),
        B_early (a := x + 1) (by omega), B_early (a := x) (b := y - 1) (by omega),
        B_early (a := x) (b := y + 1) (by omega)]
      rfl
    rw [z]
    by_cases h1 : p - 1 ≤ t + 1
    · rw [show t + 1 - (p - 1) = 0 by omega,
        B_early (a := p - y) (b := x + 1) (by omega), Bool.and_false]
    · simp [h1]
  have hB' : B (p - y) (x + 1) (t - (p - 1)) = false := by
    rw [hc] at hB; simpa [ht] using hB
  -- when the cell touches the wall, it is not yet time `2 p - 2`
  have hwall : x + 2 = y → t < 2 * p - 2 := by
    intro e
    have f : g (p - y) (x + 1) = some (p - 1) := g_front' hp (by omega)
    rw [B_some f] at hB'
    simp only [decide_eq_false_iff_not] at hB'
    omega
  -- the four neighbours and their images
  have transfer : ∀ a b, a + 2 ≤ b → b < p → p ≤ a + b →
      B a b t = B (p - b) (a + 1) (t - (p - 1)) := by
    intro a b h1 h2 h3
    rw [B_shift (g_L hp h1 h2 h3)]
    simp [ht]
  have n2 : B (x + 1) y t = B (p - y) (x + 1 + 1) (t - (p - 1)) := by
    by_cases e : x + 2 = y
    · have := hwall e
      rw [B_none (g_W hp (x := x + 1) (y := y) (by omega) hy (by omega)),
        B_early (a := p - y) (by omega)]
    · exact transfer (x + 1) y (by omega) hy (by omega)
  have n4 : B x (y + 1) t = B (p - y - 1) (x + 1) (t - (p - 1)) := by
    by_cases e : y + 1 < p
    · rw [show p - y - 1 = p - (y + 1) by omega]
      exact transfer x (y + 1) (by omega) e (by omega)
    · rw [show y + 1 = p by omega, show p - y - 1 = 0 by omega,
        B_some (g_row hp (show x < p by omega)), B_some (g_axis (x + 1)), decide_eq_decide]
      omega
  have n13 : Bool.xor (B (x - 1) y t) (B x (y - 1) t) =
      Bool.xor (B (p - y) x (t - (p - 1))) (B (p - y + 1) (x + 1) (t - (p - 1))) := by
    by_cases e : x + y = p
    · have a1 : B (x - 1) y t = true := by
        rw [B_some (g_front' hp (x := x - 1) (y := y) (by omega))]; simpa using ht
      have a3 : B x (y - 1) t = true := by
        rw [B_some (g_front' hp (x := x) (y := y - 1) (by omega))]; simpa using ht
      rw [a1, a3, show p - y = x by omega, B_none (g_diag hx), B_none (g_diag (by omega))]
      rfl
    · have a1 : B (x - 1) y t = B (p - y) x (t - (p - 1)) := by
        have := transfer (x - 1) y (by omega) hy (by omega)
        rwa [show x - 1 + 1 = x by omega] at this
      have a3 : B x (y - 1) t = B (p - y + 1) (x + 1) (t - (p - 1)) := by
        by_cases w : x + 2 = y
        · have := hwall w
          rw [B_none (g_W hp (x := x) (y := y - 1) (by omega) (by omega) (by omega)),
            B_early (a := p - y + 1) (by omega)]
        · have := transfer x (y - 1) (by omega) (by omega) (by omega)
          rwa [show p - (y - 1) = p - y + 1 by omega] at this
      rw [a1, a3]
  have e := ih (by omega) (t - (p - 1))
  rw [show t + 1 - (p - 1) = t - (p - 1) + 1 by omega, e, hB']
  simp only [Bool.false_or, show p - 1 ≤ t + 1 by omega, decide_true, Bool.true_and]
  unfold par
  rw [pr_pos hx, pr_pos (show 0 < y by omega), pr_pos (show 0 < p - y by omega),
    pr_pos (show 0 < x + 1 by omega), show x + 1 - 1 = x by omega, n2, n4]
  revert n13
  generalize B (x - 1) y t = a1
  generalize B x (y - 1) t = a3
  generalize B (p - y) x (t - (p - 1)) = b1
  generalize B (p - y + 1) (x + 1) (t - (p - 1)) = b3
  generalize B (p - y) (x + 1 + 1) (t - (p - 1)) = c2
  generalize B (p - y - 1) (x + 1) (t - (p - 1)) = c4
  cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c2 <;> cases c4 <;> decide

theorem mono : ∀ x y, MonoAt x y := by
  refine oct_induction (P := MonoAt) ?_ ?_
  · intro a b h hs t
    rw [B_comm b a, B_comm b a, par_comm]
    exact h (by omega) t
  intro x y hxy ih
  rcases cases_oct x y hxy with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩ | ⟨p, hp, hlt, hy, hs⟩ |
    ⟨p, hp, hw, hy, hs⟩ | ⟨p, hp, h2, hy, hs⟩
  · intro h; omega
  · exact mono_diag hx
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact mono_axis (by omega)
    by_cases e : y = p
    · rw [e]; exact mono_row hp hx (by omega)
    have h0 := hp.pos
    exact mono_up hp hx hlt (by omega) hs (ih _ _ (by omega))
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact mono_axis (by omega)
    exact mono_wall hp hx hw hy hs
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact mono_axis (by omega)
    exact mono_side hp hx h2 hy hs (ih _ _ (by omega))

/-! ## The switch-off rule -/

/-- All four neighbours are ON. -/
def allOn (x y t : ℕ) : Bool :=
  S (pr x) y t && S (x + 1) y t && S x (pr y) t && S x (y + 1) t

lemma allOn_comm (x y t : ℕ) : allOn x y t = allOn y x t := by
  unfold allOn
  rw [S_comm (pr x), S_comm (x + 1), S_comm x (pr y), S_comm x (y + 1)]
  generalize S y (pr x) t = a
  generalize S y (x + 1) t = b
  generalize S (pr y) x t = c
  generalize S (y + 1) x t = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def OffAt (x y : ℕ) : Prop := ∀ t, Z x y (t + 1) = (Z x y t || (B x y t && allOn x y t))

/-- A cell that never switches off and never has all neighbours on. -/
lemma off_never {x y : ℕ} (hk : k x y = none) (h : ∀ t, (B x y t && allOn x y t) = false) :
    OffAt x y := by
  intro t
  rw [h, Z_none hk, Z_none hk]
  rfl

/-- A cell that switches off at `T + 1`, the first all-neighbours-on time being `T`. -/
lemma off_at {x y T : ℕ} (hk : k x y = some (T + 1))
    (h : ∀ t, (B x y t && allOn x y t) = decide (T ≤ t)) : OffAt x y := by
  intro t
  rw [h, Z_some hk, Z_some hk, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

lemma off_diag {x : ℕ} (hx : 0 < x) : OffAt x x :=
  off_never (k_diag hx) (fun t => by rw [B_none (g_diag hx)]; rfl)

lemma off_origin : OffAt 0 0 := by
  refine off_at (T := 1) k_zero (fun t => ?_)
  have h : S 1 0 t = decide (1 ≤ t) := by
    rw [S_comm]; unfold S
    rw [B_some (g_axis 1), Z_none k_one]
    simp
  have h' : S 0 1 t = decide (1 ≤ t) := by rw [S_comm]; exact h
  unfold allOn
  rw [show pr 0 = 1 from rfl, show 0 + 1 = 1 from rfl, h, h', B_some g_zero]
  simp

lemma off_axis {y : ℕ} (hy : 0 < y) : OffAt 0 y := by
  have hS : ∀ j t, j % 2 = 1 → S 0 j t = decide (j ≤ t) := by
    intro j t hj
    unfold S
    rw [B_some (g_axis j), Z_none (by rw [k_axis j (by omega), if_neg (by omega)])]
    simp
  by_cases he : y % 2 = 0
  · refine off_at (T := y + 1) (by rw [k_axis y hy, if_pos he]) (fun t => ?_)
    have h1 : S 1 y t = decide (y + 1 ≤ t) := by
      unfold S
      rw [B_some (g_one_even y he), Z_none (k_one_none y (by omega))]
      simp
    unfold allOn
    rw [show pr 0 = 1 from rfl, show 0 + 1 = 1 from rfl, pr_pos hy, h1,
      hS (y - 1) t (by omega), hS (y + 1) t (by omega), B_some (g_axis y), Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · refine off_never (by rw [k_axis y hy, if_neg he]) (fun t => ?_)
    have h1 : (S 0 (y - 1) t && S 0 (y + 1) t) = false := by
      have a : S 0 (y - 1) t = (decide (y - 1 ≤ t) && !decide (y + 1 ≤ t)) := by
        unfold S
        rw [B_some (g_axis (y - 1))]
        rcases Nat.eq_zero_or_pos (y - 1) with e | e
        · rw [e, Z_some k_zero, show y + 1 = 2 by omega]
        · rw [Z_some (show k 0 (y - 1) = some (y + 1) by
            rw [k_axis _ e, if_pos (by omega)]; congr 1; omega)]
      have b : S 0 (y + 1) t = true → y + 1 ≤ t := by
        intro h
        unfold S at h
        rw [B_some (g_axis (y + 1))] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      rw [a]
      by_cases h : y + 1 ≤ t
      · simp [h]
      · have : S 0 (y + 1) t = false := by
          by_contra c
          exact h (b (by simpa using c))
        rw [this, Bool.and_false]
    unfold allOn
    rw [pr_pos hy]
    revert h1
    generalize S (pr 0) y t = a
    generalize S (0 + 1) y t = b
    generalize S 0 (y - 1) t = c
    generalize S 0 (y + 1) t = d
    cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- A neighbour that never turns on keeps `allOn` false. -/
lemma allOn_false {x y t : ℕ} (h : S (pr x) y t = false ∨ S (x + 1) y t = false ∨
    S x (pr y) t = false ∨ S x (y + 1) t = false) : allOn x y t = false := by
  unfold allOn
  rcases h with h | h | h | h <;> simp [h]

lemma S_never {a b : ℕ} (h : g a b = none) (t : ℕ) : S a b t = false := by
  unfold S; rw [B_none h]; rfl

lemma off_row {p x : ℕ} (hp : Pw p) (hx : 0 < x) (hxp : x < p) : OffAt x p := by
  have hk := k_row hp hx hxp
  have never : (x % 4 = 2 → ¬ x + 6 ≤ p) → (∀ t, allOn x p t = false) → OffAt x p := by
    intro h1 h2
    refine off_never ?_ (fun t => by rw [h2, Bool.and_false])
    rw [hk, if_neg]
    exact fun h => h1 h.1 h.2
  have hpx : 0 < p := by omega
  by_cases e1 : x = p - 1
  · refine never (by omega) (fun t => allOn_false (Or.inr (Or.inl ?_)))
    rw [show x + 1 = p by omega]
    exact S_never (g_diag hpx) t
  by_cases e2 : x = p - 2
  · refine never (by omega) (fun t => allOn_false (Or.inr (Or.inr (Or.inl ?_))))
    rw [pr_pos hpx]
    exact S_never (g_W hp (by omega) (by omega) (by omega)) t
  have hx3 : x + 3 ≤ p := by omega
  have hp4 := hp.mod4 (by omega)
  have hp2 : 2 ≤ p := by omega
  have gup : g x (p + 1) = (g x 1).map (· + p) := by
    rw [g_U hp (by omega) (by omega) (by omega), show p + 1 - p = 1 by omega]
  have gdown : g x (p - 1) = (g 1 (x + 1)).map (· + (p - 1)) := by
    rw [g_L hp (by omega) (by omega) (by omega), show p - (p - 1) = 1 by omega]
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with m | m | m | m
  · refine never (by omega) (fun t => allOn_false (Or.inr (Or.inr (Or.inl ?_))))
    rw [pr_pos hpx]
    refine S_never ?_ t
    rw [gdown, g_one_one (x + 1) (by omega)]; rfl
  · refine never (by omega) (fun t => allOn_false (Or.inr (Or.inr (Or.inr ?_))))
    refine S_never ?_ t
    rw [gup, g_comm x 1, g_one_one x m]; rfl
  swap
  · refine never (by omega) (fun t => allOn_false ?_)
    have hoff : k (x - 1) p = some (p + x + 3) := by
      rw [k_row hp (by omega) (by omega), if_pos (by omega)]
      congr 1; omega
    by_cases ht : p + x + 3 ≤ t
    · left
      rw [pr_pos hx]; unfold S
      rw [Z_some hoff]
      simp [ht]
    · right; right; right
      have e : g x (p + 1) = some (p + x + 3) := by
        rw [gup, g_comm x 1, g_one_three x m]
        simp; omega
      unfold S
      rw [B_some e]
      simp [ht]
  -- the switching case `x % 4 = 2`
  have hx6 : x + 6 ≤ p := by omega
  refine off_at (T := p + x + 3) (by rw [hk, if_pos ⟨m, hx6⟩]) (fun t => ?_)
  have s1 : S (x - 1) p t = decide (p + (x - 1) ≤ t) := by
    unfold S
    rw [B_some (g_row hp (by omega)),
      Z_none (by rw [k_row hp (by omega) (by omega), if_neg (by omega)])]
    simp
  have s2 : S (x + 1) p t = decide (p + (x + 1) ≤ t) := by
    unfold S
    rw [B_some (g_row hp (by omega)),
      Z_none (by rw [k_row hp (by omega) (by omega), if_neg (by omega)])]
    simp
  have s4 : S x (p + 1) t = decide (p + x + 1 ≤ t) := by
    have e : g x (p + 1) = some (p + x + 1) := by
      rw [gup, g_comm x 1, g_one_even x (by omega)]
      simp; omega
    have z : k x (p + 1) = none := by
      rw [k_U hp hp2 (by omega) (by omega) (by omega) (Or.inl (by omega)),
        show p + 1 - p = 1 by omega, k_comm, k_one_none x (by omega)]
      rfl
    unfold S
    rw [B_some e, Z_none z]
    simp
  have s3 : S x (p - 1) t = decide (p + x + 3 ≤ t) := by
    have e : g x (p - 1) = some (p + x + 3) := by
      rw [gdown, g_one_three (x + 1) (by omega)]
      simp; omega
    have z : k x (p - 1) = none := by
      by_cases m8 : x % 8 = 6
      · have := hp.mod8 (by omega)
        exact k_B hp (by omega) m8 (by omega)
      · rw [k_L hp (by omega) (by omega) (by omega) (by omega) (by omega),
          show p - (p - 1) = 1 by omega, k_one_none (x + 1) (by omega)]
        rfl
    unfold S
    rw [B_some e, Z_none z]
    simp
  unfold allOn
  rw [pr_pos hx, pr_pos hpx, s1, s2, s3, s4, B_some (g_row hp hxp), Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Transfer of the switch-off rule along a copy. -/
lemma off_copy {x y x' y' d : ℕ} (hg : g x y = (g x' y').map (· + d))
    (hk : k x y = (k x' y').map (· + d))
    (hn : ∀ t, d ≤ t → allOn x y t = allOn x' y' (t - d)) (ih : OffAt x' y') : OffAt x y := by
  intro t
  rw [Z_shift hk, Z_shift hk, B_shift hg]
  by_cases ht : d ≤ t
  · rw [show t + 1 - d = t - d + 1 by omega, ih (t - d), hn t ht]
    simp [ht, show d ≤ t + 1 by omega]
  · by_cases h1 : d ≤ t + 1
    · rw [show t + 1 - d = 0 by omega, Z_zero]
      simp [ht]
    · simp [ht, h1]

lemma off_up {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hxy : x < y) (hy : p < y) (hs : x + y < 2 * p)
    (ih : OffAt x (y - p)) : OffAt x y := by
  have h0 := hp.pos
  have hp2 : 2 ≤ p := by omega
  have hpe := hp.mod2 hp2
  have hg : g x y = (g x (y - p)).map (· + p) := g_U hp hxy.le hy.le hs
  have hk : k x y = (k x (y - p)).map (· + p) :=
    k_U hp hp2 hxy.le hy.le hs (Or.inl (by omega))
  by_cases hfront : x + y = 2 * p - 1
  · obtain ⟨m, hm⟩ := hp.double
    obtain ⟨h1, h2⟩ := front_dead m x y hx (by omega) (by omega)
    refine off_never h2 (fun t => ?_)
    rw [allOn_false, Bool.and_false]
    rcases h1 with h1 | h1
    · left; rw [pr_pos hx]; exact S_never h1 t
    · right; right; left; rw [pr_pos (show 0 < y by omega)]; exact S_never h1 t
  have gfwd : ∀ a b, a ≤ b → p ≤ b → a + b < 2 * p → g a b = (g a (b - p)).map (· + p) :=
    fun a b h1 h2 h3 => g_U hp h1 h2 h3
  by_cases hspecial : y = p + 1 ∧ x % 2 = 0
  · obtain ⟨rfl, he⟩ := hspecial
    refine off_never ?_ (fun t => ?_)
    · rw [hk, show p + 1 - p = 1 by omega, k_comm, k_one_none x (by omega)]; rfl
    rw [allOn_false, Bool.and_false]
    rcases (show (x - 1) % 4 = 1 ∨ (x + 1) % 4 = 1 by omega) with m | m
    · left
      rw [pr_pos hx]
      refine S_never ?_ t
      rw [gfwd (x - 1) (p + 1) (by omega) (by omega) (by omega), show p + 1 - p = 1 by omega,
        g_comm, g_one_one _ m]
      rfl
    · right; left
      refine S_never ?_ t
      rw [gfwd (x + 1) (p + 1) (by omega) (by omega) (by omega), show p + 1 - p = 1 by omega,
        g_comm, g_one_one _ m]
      rfl
  refine off_copy hg hk (fun t ht => ?_) ih
  have tr : ∀ a b, a ≤ b → p ≤ b → a + b < 2 * p → (b ≠ p ∨ a = 0) →
      S a b t = S a (b - p) (t - p) := by
    intro a b h1 h2 h3 h4
    rw [S_shift (gfwd a b h1 h2 h3) (k_U hp hp2 h1 h2 h3 h4)]
    simp [ht]
  have n1 := tr (x - 1) y (by omega) (by omega) (by omega) (Or.inl (by omega))
  have n2 := tr (x + 1) y (by omega) (by omega) (by omega) (Or.inl (by omega))
  have n4 := tr x (y + 1) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have n3 : S x (y - 1) t = S x (y - 1 - p) (t - p) := by
    by_cases e : y - 1 = p
    · have hodd : x % 2 = 1 := by omega
      have z1 : k x p = none := by
        rw [k_row hp hx (by omega), if_neg (by omega)]
      have z2 : k x 0 = none := by
        rw [k_comm, k_axis x hx, if_neg (by omega)]
      unfold S
      rw [e, Nat.sub_self, Z_none z1, Z_none z2,
        B_shift (show g x p = (g x 0).map (· + p) by
          rw [gfwd x p (by omega) le_rfl (by omega), Nat.sub_self])]
      simp [ht]
    · exact tr x (y - 1) (by omega) (by omega) (by omega) (Or.inl e)
  unfold allOn
  rw [pr_pos hx, pr_pos (show 0 < y by omega), pr_pos (show 0 < y - p by omega), n1, n2, n3, n4,
    show y - 1 - p = y - p - 1 by omega, show y + 1 - p = y - p + 1 by omega]

/-- Side cells on the line `x + y = p`. -/
lemma off_side_front {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hxy : x + 2 ≤ y) (hy : y < p)
    (hs : x + y = p) : OffAt x y := by
  have hp2 := hp.mod2 (by omega)
  have hgc : g x y = (g x (x + 1)).map (· + (p - 1)) := by
    rw [g_L hp hxy hy (by omega), show p - y = x by omega]
  by_cases hpow : Pw (x + 1)
  swap
  · have g0 : g x (x + 1) = none := by
      obtain ⟨q, hq, h1, h2⟩ := exists_level (show 0 < x + (x + 1) by omega)
      refine g_W hq rfl ?_ h1
      rcases Nat.lt_or_ge (x + 1) q with h | h
      · exact h
      · exact absurd (show x + 1 = q by omega) (fun e => hpow (e ▸ hq))
    have k0 : k x (x + 1) = none := by
      obtain ⟨q, hq, h1, h2⟩ := exists_level (show 0 < x + (x + 1) by omega)
      refine k_W hq rfl ?_ h1
      rcases Nat.lt_or_ge (x + 1) q with h | h
      · exact h
      · exact absurd (show x + 1 = q by omega) (fun e => hpow (e ▸ hq))
    refine off_never ?_ (fun t => ?_)
    · rw [k_L hp hxy hy (by omega) (fun h => hpow h.2.1) (by omega),
        show p - y = x by omega, k0]
      rfl
    · rw [B_none (show g x y = none by rw [hgc, g0]; rfl), Bool.false_and]
  -- `x + 1 = q` is a power of two
  have hq2 : 2 ≤ x + 1 := by omega
  have hqp : 2 * (x + 1) ≤ p := by omega
  have hqe : (x + 1) % 2 = 0 := hpow.mod2 hq2
  have front1 : g x (x + 1) = some (2 * (x + 1) - 1) := g_front' hpow.double (by omega)
  have kfront : k x (x + 1) = none := by
    rw [k_row hpow (by omega) (by omega), if_neg (by omega)]
  by_cases h4 : 4 * (x + 1) ≤ p
  swap
  · have e : p = 2 * (x + 1) := by
      by_contra hne
      have h5 := (hpow.double).dvd_two_mul hp (by omega)
      omega
    refine off_never ?_ (fun t => ?_)
    · rw [k_L hp hxy hy (by omega) (fun h => h4 h.2.2) (by omega), show p - y = x by omega,
        kfront]
      rfl
    rw [allOn_false, Bool.and_false]
    right; left
    exact S_never (g_W hp (x := x + 1) (y := y) (by omega) hy (by omega)) t
  have hk : k x y = some (p + 4 * x + 1 + 1) := by
    rw [k_A hp hx hxy hy hs hpow h4]
  refine off_at hk (fun t => ?_)
  have bc : B x y t = decide (p + 2 * x ≤ t) := by
    have e : g x y = some (p + 2 * x) := by
      rw [hgc, front1]; simp; omega
    exact B_some e t
  have fr : ∀ a b, 0 < b → a + b + 1 = p → (0 < a ∨ b % 2 = 1) → S a b t = decide (p - 1 ≤ t) := by
    intro a b hb h h'
    have z : k a b = none := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · rw [ha, k_axis b hb, if_neg (by omega)]
      · obtain ⟨m, hm⟩ := hp
        exact (front_dead m a b ha hb (by omega)).2
    unfold S
    rw [B_some (g_front' hp h), Z_none z]
    simp
  have s1 := fr (x - 1) y (by omega) (by omega) (by omega)
  have s3 := fr x (y - 1) (by omega) (by omega) (Or.inl hx)
  have gq : g x (x + 1 + 1) = some (4 * (x + 1) - 2) := by
    rw [g_L hpow.double (by omega) (by omega) (by omega),
      show 2 * (x + 1) - (x + 1 + 1) = x by omega, front1]
    simp; omega
  have kq : k x (x + 1 + 1) = none := by
    rw [k_L hpow.double (by omega) (by omega) (by omega) (by omega) (by omega),
      show 2 * (x + 1) - (x + 1 + 1) = x by omega, kfront]
    rfl
  have s2 : S (x + 1) y t = decide (p + 4 * x + 1 ≤ t) := by
    have e : g (x + 1) y = some (p + 4 * x + 1) := by
      rw [g_L hp (by omega) hy (by omega), show p - y = x by omega, gq]
      simp; omega
    have z : k (x + 1) y = none := by
      rw [k_L hp (by omega) hy (by omega) (by omega) (by omega), show p - y = x by omega, kq]
      rfl
    unfold S
    rw [B_some e, Z_none z]
    simp
  have s4 : S x (y + 1) t = decide (p + 2 * x - 1 ≤ t) := by
    have hboth : g x (y + 1) = some (p + 2 * x - 1) ∧ k x (y + 1) = none := by
      by_cases e1 : x = 1
      · have ey : y + 1 = p := by omega
        constructor
        · rw [ey, g_row hp (by omega)]; congr 1; omega
        · rw [ey, k_row hp hx (by omega), if_neg (by omega)]
      · have hx3 : 3 ≤ x := by
          have := hpow.mod4 (by omega)
          omega
        have hq4 := hpow.mod4 (by omega)
        have g2 : g (x - 1) (x + 1) = some (2 * (x + 1) - 2) := by
          rw [g_row hpow (by omega)]; congr 1; omega
        have k2 : k (x - 1) (x + 1) = none := by
          rw [k_row hpow (by omega) (by omega), if_neg (by omega)]
        constructor
        · rw [g_L hp (by omega) (by omega) (by omega), show p - (y + 1) = x - 1 by omega, g2]
          simp; omega
        · rw [k_L hp (by omega) (by omega) (by omega) (by omega) (by omega),
            show p - (y + 1) = x - 1 by omega, k2]
          rfl
    unfold S
    rw [B_some hboth.1, Z_none hboth.2]
    simp
  unfold allOn
  rw [pr_pos hx, pr_pos (show 0 < y by omega), s1, s2, s3, s4, bc, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Side cells on the line `y = p - 1`, off the front. -/
lemma off_side_top {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hxy : x + 3 ≤ y) (hy : y + 1 = p)
    (hs : p < x + y) : OffAt x y := by
  have hp4 := hp.mod4 (by omega)
  have hyp : y < p := by omega
  have gc : ∀ a, a + 2 ≤ y → p ≤ a + y → g a y = (g 1 (a + 1)).map (· + (p - 1)) := by
    intro a h1 h2
    rw [g_L hp h1 hyp h2, show p - y = 1 by omega]
  have hk : k x y = none := by
    by_cases m8 : x % 8 = 6
    · have := hp.mod8 (by omega)
      exact k_B hp hy m8 (by omega)
    · rw [k_L hp (by omega) hyp (by omega) (by omega) (by omega), show p - y = 1 by omega,
        k_one_none (x + 1) (by omega)]
      rfl
  refine off_never hk (fun t => ?_)
  rcases (show x % 2 = 1 ∨ x % 4 = 0 ∨ x % 4 = 2 by omega) with m | m | m
  · rw [allOn_false, Bool.and_false]
    rcases (show x % 4 = 1 ∨ (x + 1 + 1) % 4 = 1 by omega) with m' | m'
    · left
      rw [pr_pos hx]
      refine S_never ?_ t
      rw [gc (x - 1) (by omega) (by omega), show x - 1 + 1 = x by omega, g_one_one x m']
      rfl
    · right; left
      refine S_never ?_ t
      rw [gc (x + 1) (by omega) (by omega), g_one_one _ m']
      rfl
  · rw [B_none (show g x y = none by
      rw [gc x (by omega) (by omega), g_one_one (x + 1) (by omega)]; rfl), Bool.false_and]
  -- `x % 4 = 2`: the neighbour above switches off too early
  have hx6 : x + 6 ≤ p := by omega
  have bc : B x y t = decide (p + x + 3 ≤ t) := by
    have e : g x y = some (p + x + 3) := by
      rw [gc x (by omega) (by omega), g_one_three (x + 1) (by omega)]
      simp; omega
    exact B_some e t
  by_cases ht1 : p + x + 3 ≤ t
  swap
  · rw [bc]; simp [ht1]
  rw [allOn_false, Bool.and_false]
  by_cases ht2 : p + x + 4 ≤ t
  · right; right; right
    rw [hy]
    unfold S
    rw [Z_some (show k x p = some (p + x + 4) by
      rw [k_row hp hx (by omega), if_pos ⟨m, hx6⟩])]
    simp [ht2]
  · right; right; left
    rw [pr_pos (show 0 < y by omega)]
    have hx2 : x = 2 ∨ 6 ≤ x := by omega
    have e : g x (y - 1) = (g 2 (x + 1)).map (· + (p - 1)) := by
      have := hp.mod8 (by omega)
      rw [g_L hp (by omega) (by omega) (by omega), show p - (y - 1) = 2 by omega]
    unfold S
    rw [B_shift e]
    have : B 2 (x + 1) (t - (p - 1)) = false := by
      cases h : g 2 (x + 1) with
      | none => exact B_none h _
      | some v =>
        rw [B_some h]
        have := g_two_three (x + 1) (by omega) v h
        exact decide_eq_false (by omega)
    rw [this]; simp

lemma off_side {p x y : ℕ} (hp : Pw p) (hx : 0 < x) (hxy : x + 2 ≤ y) (hy : y < p)
    (hs : p ≤ x + y) (ih : OffAt (p - y) (x + 1)) : OffAt x y := by
  have hp2 := hp.mod2 (by omega)
  by_cases hfr : x + y = p
  · exact off_side_front hp hx hxy hy hfr
  have hs' : p < x + y := by omega
  have gside : ∀ a b, a + 2 ≤ b → b < p → p ≤ a + b →
      g a b = (g (p - b) (a + 1)).map (· + (p - 1)) :=
    fun a b h1 h2 h3 => g_L hp h1 h2 h3
  -- the cell next to the wall
  by_cases hw : x + 2 = y
  · refine off_never ?_ (fun t => ?_)
    · obtain ⟨m, hm⟩ := hp
      have hf := (front_dead m (p - y) (x + 1) (by omega) (by omega) (by omega)).2
      rw [k_L ⟨m, hm⟩ hxy hy hs (by omega) (by omega), hf]
      rfl
    · rw [allOn_false, Bool.and_false]
      right; left
      exact S_never (g_W hp (x := x + 1) (y := y) (by omega) hy (by omega)) t
  have hxy3 : x + 3 ≤ y := by omega
  by_cases htop : y + 1 = p
  · exact off_side_top hp hx hxy3 htop hs'
  have hp8 : 8 ≤ p := by
    rcases Nat.lt_or_ge p 5 with h | h
    · omega
    · have := hp.mod8 h; omega
  have hg : g x y = (g (p - y) (x + 1)).map (· + (p - 1)) := gside x y hxy hy hs
  have hk : k x y = (k (p - y) (x + 1)).map (· + (p - 1)) :=
    k_L hp hxy hy hs (by omega) (by omega)
  -- exceptional neighbour above
  by_cases hB : y + 2 = p ∧ x % 8 = 6 ∧ x + 10 ≤ p
  · obtain ⟨h1, h2, h3⟩ := hB
    refine off_never ?_ (fun t => ?_)
    · rw [hk, show p - y = 2 by omega, k_two_seven (x + 1) (by omega)]; rfl
    · rw [allOn_false, Bool.and_false]
      left
      rw [pr_pos hx]
      refine S_never ?_ t
      rw [gside (x - 1) y (by omega) hy (by omega), show x - 1 + 1 = x by omega,
        show p - y = 2 by omega, g_two_six x h2]
      rfl
  -- exceptional neighbour to the left
  by_cases hA1 : x + y = p + 1 ∧ Pw x ∧ 4 * x ≤ p
  · obtain ⟨h1, h2, h3⟩ := hA1
    have hx2 : 2 ≤ x := by
      rcases Nat.lt_or_ge x 2 with h | h
      · omega
      · exact h
    have hxe := h2.mod2 hx2
    have kc : k (p - y) (x + 1) = none := by
      rw [k_L h2.double (x := p - y) (y := x + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega), show 2 * x - (x + 1) = x - 1 by omega, show p - y + 1 = x by omega,
        k_row h2 (by omega) (by omega), if_neg (by omega)]
      rfl
    refine off_never (by rw [hk, kc]; rfl) (fun t => ?_)
    rw [allOn_false, Bool.and_false]
    right; right; left
    rw [pr_pos (show 0 < y by omega)]
    refine S_never ?_ t
    have z : g x (x + 1) = none := by
      refine g_W h2.double rfl (by omega) (by omega)
    rw [gside x (y - 1) (by omega) (by omega) (by omega), show p - (y - 1) = x by omega, z]
    rfl
  -- exceptional neighbour below
  by_cases hA2 : x + y = p + 1 ∧ Pw (x + 1) ∧ 4 * (x + 1) ≤ p
  · obtain ⟨h1, h2, h3⟩ := hA2
    have hx3 : 3 ≤ x := by
      rcases Nat.lt_or_ge x 2 with h | h
      · omega
      · have := h2.mod4 (by omega); omega
    have hq4 := h2.mod4 (by omega)
    have kc : k (p - y) (x + 1) = none := by
      rw [show p - y = x - 1 by omega, k_row h2 (by omega) (by omega), if_neg (by omega)]
    refine off_never (by rw [hk, kc]; rfl) (fun t => ?_)
    rw [allOn_false, Bool.and_false]
    left
    rw [pr_pos hx]
    refine S_never ?_ t
    have z : g (x - 1) x = none := by
      obtain ⟨q, hq, e⟩ := h2.half (by omega)
      have := hq.mod2 (by omega)
      refine g_W h2 (by omega) (by omega) (by omega)
    rw [gside (x - 1) y (by omega) hy (by omega), show x - 1 + 1 = x by omega,
      show p - y = x - 1 by omega, z]
    rfl
  -- generic cell: everything is a copy
  refine off_copy hg hk (fun t ht => ?_) ih
  have tr : ∀ a b, a + 2 ≤ b → b < p → p ≤ a + b →
      ¬ (a + b = p ∧ Pw (a + 1) ∧ 4 * (a + 1) ≤ p) →
      ¬ (b + 1 = p ∧ a % 8 = 6 ∧ a + 10 ≤ p) →
      S a b t = S (p - b) (a + 1) (t - (p - 1)) := by
    intro a b h1 h2 h3 h4 h5
    rw [S_shift (gside a b h1 h2 h3) (k_L hp h1 h2 h3 h4 h5)]
    simp [ht]
  have n1 : S (x - 1) y t = S (p - y) x (t - (p - 1)) := by
    have := tr (x - 1) y (by omega) hy (by omega)
      (fun h => hA1 ⟨by omega, by rw [show x - 1 + 1 = x by omega] at h; exact h.2.1, by omega⟩)
      (by omega)
    rwa [show x - 1 + 1 = x by omega] at this
  have n2 := tr (x + 1) y (by omega) hy (by omega) (by omega) (by omega)
  have n3 : S x (y - 1) t = S (p - y + 1) (x + 1) (t - (p - 1)) := by
    have := tr x (y - 1) (by omega) (by omega) (by omega)
      (fun h => hA2 ⟨by omega, h.2.1, h.2.2⟩) (by omega)
    rwa [show p - (y - 1) = p - y + 1 by omega] at this
  have n4 : S x (y + 1) t = S (p - y - 1) (x + 1) (t - (p - 1)) := by
    have := tr x (y + 1) (by omega) (by omega) (by omega) (by omega)
      (fun h => hB ⟨by omega, h.2.1, h.2.2⟩)
    rwa [show p - (y + 1) = p - y - 1 by omega] at this
  unfold allOn
  rw [pr_pos hx, pr_pos (show 0 < y by omega), pr_pos (show 0 < p - y by omega),
    pr_pos (show 0 < x + 1 by omega), show x + 1 - 1 = x by omega, n1, n2, n3, n4]
  generalize S (p - y) x (t - (p - 1)) = b1
  generalize S (p - y) (x + 1 + 1) (t - (p - 1)) = b2
  generalize S (p - y + 1) (x + 1) (t - (p - 1)) = b3
  generalize S (p - y - 1) (x + 1) (t - (p - 1)) = b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem off_rule : ∀ x y, OffAt x y := by
  refine oct_induction (P := OffAt) ?_ ?_
  · intro a b h t
    rw [Z_comm b a, Z_comm b a, B_comm b a, allOn_comm]
    exact h t
  intro x y hxy ih
  rcases cases_oct x y hxy with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩ | ⟨p, hp, hlt, hy, hs⟩ |
    ⟨p, hp, hw, hy, hs⟩ | ⟨p, hp, h2, hy, hs⟩
  · exact off_origin
  · exact off_diag hx
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact off_axis (by omega)
    by_cases e : y = p
    · rw [e]; exact off_row hp hx (by omega)
    have h0 := hp.pos
    exact off_up hp hx hlt (by omega) hs (ih _ _ (by omega))
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact off_axis (by omega)
    exact off_never (k_W hp hw hy hs) (fun t => by
      rw [B_none (g_W hp hw hy hs), Bool.false_and])
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact off_axis (by omega)
    exact off_side hp hx h2 hy hs (ih _ _ (by omega))

/-! ## The automaton -/

/-- `(a, b)` and `(c, e)` are neighbours on the quadrant, in the sense used by `allOn`. -/
def Nbr (a b c e : ℕ) : Prop :=
  (c = pr a ∧ e = b) ∨ (c = a + 1 ∧ e = b) ∨ (c = a ∧ e = pr b) ∨ (c = a ∧ e = b + 1)

lemma Nbr_symm {a b c e : ℕ} (h : Nbr a b c e) : Nbr c e a b := by
  unfold Nbr pr at *
  split_ifs at h ⊢ <;> omega

lemma Nbr_parity {a b c e : ℕ} (h : Nbr a b c e) : (c + e) % 2 = (a + b + 1) % 2 := by
  unfold Nbr pr at h
  split_ifs at h <;> omega

lemma allOn_iff (a b t : ℕ) : allOn a b t = true ↔ ∀ c e, Nbr a b c e → S c e t = true := by
  unfold allOn Nbr
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ c e (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      assumption
  · intro h
    exact ⟨⟨⟨h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
      h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩, h _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

/-- A switched-off cell has been on. -/
lemma Z_B (a b : ℕ) : ∀ t, Z a b t = true → B a b t = true := by
  intro t
  induction t with
  | zero => intro h; rw [Z_zero] at h; simp at h
  | succ t ih =>
    intro h
    rw [off_rule a b t] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact B_mono (ih h)
    · exact B_mono h.1

/-- The switching time has the parity of the cell. -/
lemma Z_new {a b t : ℕ} (h0 : Z a b t = false) (h1 : Z a b (t + 1) = true) :
    (t + 1) % 2 = (a + b) % 2 := by
  cases e : k a b with
  | none => rw [Z_none e] at h1; simp at h1
  | some v =>
    rw [Z_some e] at h0 h1
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h0 h1
    have := (k_bound a b v e).2
    rwa [show v = t + 1 by omega] at this

lemma Z_nbrs : ∀ t a b, Z a b t = true → ∀ c e, Nbr a b c e → S c e t = true := by
  intro t
  induction t with
  | zero => intro a b h; rw [Z_zero] at h; simp at h
  | succ t ih =>
    intro a b h c e hn
    have hS : S c e t = true := by
      rw [off_rule a b t] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact ih a b h c e hn
      · exact (allOn_iff a b t).1 h.2 c e hn
    unfold S at hS ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hS ⊢
    refine ⟨B_mono hS.1, ?_⟩
    by_contra hz
    have hz' : Z c e (t + 1) = true := by simpa using hz
    have hz'' := hz'
    rw [off_rule c e t, hS.2] at hz''
    simp only [Bool.false_or, Bool.and_eq_true] at hz''
    have hab := (allOn_iff c e t).1 hz''.2 a b (Nbr_symm hn)
    unfold S at hab
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
    have p1 := Z_new hS.2 hz'
    have p2 := Z_new hab.2 h
    have p3 := Nbr_parity hn
    omega

/-- One step of rule 238, in terms of the explicit state. -/
lemma step (a b t : ℕ) (hab : 0 < a + b ∨ True) :
    S a b (t + 1) = Nat.testBit 238 ((S a b t).toNat + 2 * ((S (a + 1) b t).toNat +
      (S (pr a) b t).toNat + (S a (b + 1) t).toNat + (S a (pr b) t).toNat)) := by
  have hZ := off_rule a b t
  have hM : B a b (t + 1) = (B a b t || (decide (0 < a + b) && par a b t)) := by
    by_cases h : 0 < a + b
    · rw [mono a b h t]; simp [h]
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      rw [B_some g_zero, B_some g_zero]
      simp
  have n1 : Nbr a b (pr a) b := Or.inl ⟨rfl, rfl⟩
  have n2 : Nbr a b (a + 1) b := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have n3 : Nbr a b a (pr b) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have n4 : Nbr a b a (b + 1) := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  cases hB : B a b t with
  | false =>
    have hz : Z a b t = false := by
      by_contra h
      rw [Z_B a b t (by simpa using h)] at hB
      simp at hB
    have pos : 0 < a + b := by
      by_contra h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      rw [B_some g_zero] at hB
      simp at hB
    have nb : ∀ c e, Nbr a b c e → S c e t = B c e t := by
      intro c e hn
      have : Z c e t = false := by
        by_contra h
        have := Z_nbrs t c e (by simpa using h) a b (Nbr_symm hn)
        unfold S at this
        rw [hB] at this
        simp at this
      unfold S; rw [this]; simp
    have hz1 : Z a b (t + 1) = false := by rw [hZ, hz, hB]; rfl
    have hb1 : B a b (t + 1) = par a b t := by rw [hM, hB]; simp [pos]
    have s0 : S a b t = false := by unfold S; rw [hB]; rfl
    have s1 : S a b (t + 1) = par a b t := by unfold S; rw [hb1, hz1]; simp
    rw [s0, s1, nb _ _ n1, nb _ _ n2, nb _ _ n3, nb _ _ n4]
    unfold par
    generalize B (pr a) b t = c1
    generalize B (a + 1) b t = c2
    generalize B a (pr b) t = c3
    generalize B a (b + 1) t = c4
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
  | true =>
    have hb1 : B a b (t + 1) = true := B_mono hB
    cases hz : Z a b t with
    | false =>
      have hz1 : Z a b (t + 1) = allOn a b t := by rw [hZ, hz, hB]; simp
      have s0 : S a b t = true := by unfold S; rw [hB, hz]; rfl
      have s1 : S a b (t + 1) = !allOn a b t := by unfold S; rw [hb1, hz1]; simp
      rw [s0, s1]
      unfold allOn
      generalize S (pr a) b t = c1
      generalize S (a + 1) b t = c2
      generalize S a (pr b) t = c3
      generalize S a (b + 1) t = c4
      cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
    | true =>
      have hz1 : Z a b (t + 1) = true := by rw [hZ, hz]; rfl
      have s0 : S a b t = false := by unfold S; rw [hz]; simp
      have s1 : S a b (t + 1) = false := by unfold S; rw [hz1]; simp
      have nb := Z_nbrs t a b hz
      rw [s0, s1, nb _ _ n1, nb _ _ n2, nb _ _ n3, nb _ _ n4]
      decide

lemma nbr_abs (i : ℤ) (f : ℕ → Bool) :
    (f (i + 1).natAbs).toNat + (f (i - 1).natAbs).toNat =
      (f (i.natAbs + 1)).toNat + (f (pr i.natAbs)).toNat := by
  rcases lt_trichotomy i 0 with h | h | h
  · have e1 : (i + 1).natAbs = pr i.natAbs := by
      rw [pr_pos (by omega)]; omega
    have e2 : (i - 1).natAbs = i.natAbs + 1 := by omega
    rw [e1, e2, add_comm]
  · subst h; rfl
  · have e1 : (i + 1).natAbs = i.natAbs + 1 := by omega
    have e2 : (i - 1).natAbs = pr i.natAbs := by
      rw [pr_pos (by omega)]; omega
    rw [e1, e2]

/-- The explicit description of the whole automaton. -/
theorem cell_eq (t : ℕ) : ∀ i j : ℤ, cell 238 t i j = S i.natAbs j.natAbs t := by
  induction t with
  | zero =>
    intro i j
    simp only [cell]
    by_cases h : i.natAbs + j.natAbs = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi hj
      unfold S
      rw [show (0 : ℤ).natAbs = 0 from rfl, B_some g_zero, Z_zero]
      simp
    · have : ¬ (i = 0 ∧ j = 0) := by omega
      unfold S
      rw [B_early (by omega)]
      simp [this]
  | succ t ih =>
    intro i j
    simp only [cell]
    rw [step i.natAbs j.natAbs t (Or.inr trivial)]
    simp only [ih]
    congr 1
    have h1 := nbr_abs i (fun a => S a j.natAbs t)
    have h2 := nbr_abs j (fun b => S i.natAbs b t)
    omega

/-! ## Counting -/

/-- Octant interior below the line `x + y = p`. -/
def T (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p ×ˢ Finset.range p).filter (fun c => 0 < c.1 ∧ c.1 < c.2 ∧ c.1 + c.2 < p)

lemma mem_T {p : ℕ} {c : ℕ × ℕ} : c ∈ T p ↔ 0 < c.1 ∧ c.1 < c.2 ∧ c.1 + c.2 < p := by
  simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Interior of the whole quadrant triangle. -/
def Q (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p ×ˢ Finset.range p).filter (fun c => 0 < c.1 ∧ 0 < c.2 ∧ c.1 + c.2 < p)

lemma mem_Q {p : ℕ} {c : ℕ × ℕ} : c ∈ Q p ↔ 0 < c.1 ∧ 0 < c.2 ∧ c.1 + c.2 < p := by
  simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma sum_Q (p : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) (hd : ∀ a, 0 < a → f a a = 0) :
    ∑ c ∈ Q p, f c.1 c.2 = 2 * ∑ c ∈ T p, f c.1 c.2 := by
  rw [two_mul, ← Finset.sum_filter_add_sum_filter_not (Q p) (fun c => c.1 < c.2)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, mem_Q, mem_T]
    omega
  · rw [← Finset.sum_filter_add_sum_filter_not ((Q p).filter (fun c => ¬ c.1 < c.2))
      (fun c => c.1 = c.2)]
    have z : ∑ c ∈ ((Q p).filter (fun c => ¬ c.1 < c.2)).filter (fun c => c.1 = c.2),
        f c.1 c.2 = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      simp only [Finset.mem_filter, mem_Q] at hc
      rw [← hc.2]
      exact hd _ hc.1.1.1
    rw [z, zero_add]
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, mem_Q] at hc
      simp only [mem_T, Prod.fst_swap, Prod.snd_swap]
      omega
    · intro c hc
      simp only [mem_T] at hc
      simp only [Finset.mem_filter, mem_Q, Prod.fst_swap, Prod.snd_swap]
      omega
    · intro c _; exact Prod.swap_swap c
    · intro c _; exact Prod.swap_swap c
    · intro c _; exact hf _ _

/-- The doubling decomposition of the octant. -/
lemma sum_double (p : ℕ) (f : ℕ → ℕ → ℕ) (hW : ∀ x, 0 < x → x + 1 < p → p ≤ x + (x + 1) →
      f x (x + 1) = 0) :
    ∑ c ∈ T (2 * p), f c.1 c.2 =
      ∑ c ∈ T p, f c.1 c.2 + ∑ x ∈ Finset.Ico 1 p, f x p + ∑ c ∈ Q p, f c.1 (c.2 + p) +
        ∑ c ∈ T p, f (c.2 - 1) (p - c.1) := by
  have h1 : ∑ c ∈ (T (2 * p)).filter (fun c => c.1 + c.2 < p), f c.1 c.2 =
      ∑ c ∈ T p, f c.1 c.2 := by
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, mem_T]
    omega
  have h2 : ∑ c ∈ ((T (2 * p)).filter (fun c => ¬ c.1 + c.2 < p)).filter (fun c => c.2 = p),
      f c.1 c.2 = ∑ x ∈ Finset.Ico 1 p, f x p := by
    refine Finset.sum_nbij' (fun c => c.1) (fun x => (x, p)) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, mem_T] at hc
      simp only [Finset.mem_Ico]
      omega
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_filter, mem_T, and_true]
      omega
    · intro c hc
      simp only [Finset.mem_filter] at hc
      exact Prod.ext rfl hc.2.symm
    · intro x _; rfl
    · intro c hc
      simp only [Finset.mem_filter] at hc
      rw [hc.2]
  have h3 : ∑ c ∈ (((T (2 * p)).filter (fun c => ¬ c.1 + c.2 < p)).filter
        (fun c => ¬ c.2 = p)).filter (fun c => p < c.2), f c.1 c.2 =
      ∑ c ∈ Q p, f c.1 (c.2 + p) := by
    refine Finset.sum_nbij' (fun c => (c.1, c.2 - p)) (fun c => (c.1, c.2 + p)) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, mem_T] at hc
      simp only [mem_Q]
      omega
    · intro c hc
      simp only [mem_Q] at hc
      simp only [Finset.mem_filter, mem_T]
      omega
    · intro c hc
      simp only [Finset.mem_filter] at hc
      exact Prod.ext rfl (by show c.2 - p + p = c.2; omega)
    · intro c _
      exact Prod.ext rfl (by show c.2 + p - p = c.2; omega)
    · intro c hc
      simp only [Finset.mem_filter] at hc
      show f c.1 c.2 = f c.1 (c.2 - p + p)
      rw [show c.2 - p + p = c.2 by omega]
  have h4 : ∑ c ∈ (((T (2 * p)).filter (fun c => ¬ c.1 + c.2 < p)).filter
        (fun c => ¬ c.2 = p)).filter (fun c => ¬ p < c.2), f c.1 c.2 =
      ∑ c ∈ T p, f (c.2 - 1) (p - c.1) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((((T (2 * p)).filter
      (fun c => ¬ c.1 + c.2 < p)).filter (fun c => ¬ c.2 = p)).filter (fun c => ¬ p < c.2))
      (fun c => c.2 = c.1 + 1)]
    have z : ∑ c ∈ ((((T (2 * p)).filter (fun c => ¬ c.1 + c.2 < p)).filter
        (fun c => ¬ c.2 = p)).filter (fun c => ¬ p < c.2)).filter (fun c => c.2 = c.1 + 1),
        f c.1 c.2 = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      simp only [Finset.mem_filter, mem_T] at hc
      rw [hc.2]
      exact hW c.1 (by omega) (by omega) (by omega)
    rw [z, zero_add]
    refine Finset.sum_nbij' (fun c => (p - c.2, c.1 + 1)) (fun c => (c.2 - 1, p - c.1))
      ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, mem_T] at hc
      simp only [mem_T]
      omega
    · intro c hc
      simp only [mem_T] at hc
      simp only [Finset.mem_filter, mem_T]
      omega
    · intro c hc
      simp only [Finset.mem_filter, mem_T] at hc
      exact Prod.ext (by show c.1 + 1 - 1 = c.1; omega)
        (by show p - (p - c.2) = c.2; omega)
    · intro c hc
      simp only [mem_T] at hc
      exact Prod.ext (by show p - (p - c.1) = c.1; omega)
        (by show c.2 - 1 + 1 = c.2; omega)
    · intro c hc
      simp only [Finset.mem_filter, mem_T] at hc
      show f c.1 c.2 = f (c.1 + 1 - 1) (p - (p - c.2))
      rw [show c.1 + 1 - 1 = c.1 by omega, show p - (p - c.2) = c.2 by omega]
  rw [← Finset.sum_filter_add_sum_filter_not (T (2 * p)) (fun c => c.1 + c.2 < p),
    ← Finset.sum_filter_add_sum_filter_not ((T (2 * p)).filter (fun c => ¬ c.1 + c.2 < p))
      (fun c => c.2 = p),
    ← Finset.sum_filter_add_sum_filter_not (((T (2 * p)).filter (fun c => ¬ c.1 + c.2 < p)).filter
      (fun c => ¬ c.2 = p)) (fun c => p < c.2), h1, h2, h3, h4]
  ring

def ig (a b : ℕ) : ℕ := if (g a b).isSome then 1 else 0
def ik (a b : ℕ) : ℕ := if (k a b).isSome then 1 else 0
def CC (p : ℕ) : ℕ := ∑ c ∈ T p, ig c.1 c.2
def AA (p : ℕ) : ℕ := ∑ c ∈ T p, ik c.1 c.2

lemma isSome_shift (o : Option ℕ) (d : ℕ) : (o.map (· + d)).isSome = o.isSome := by
  cases o <;> rfl

lemma CC_double {p : ℕ} (hp : Pw p) : CC (2 * p) + 1 = 4 * CC p + p := by
  have h0 := hp.pos
  have hsym : ∀ a b, ig a b = ig b a := fun a b => by unfold ig; rw [g_comm]
  have hdiag : ∀ a, 0 < a → ig a a = 0 := fun a ha => by unfold ig; rw [g_diag ha]; rfl
  have hrow : ∑ x ∈ Finset.Ico 1 p, ig x p = p - 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      unfold ig; rw [g_row hp hx.2]; rfl
  have hup : ∑ c ∈ Q p, ig c.1 (c.2 + p) = 2 * CC p := by
    rw [CC, ← sum_Q p ig hsym hdiag]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [mem_Q] at hc
    unfold ig
    rw [g_U hp (by omega) (by omega) (by omega), show c.2 + p - p = c.2 by omega, isSome_shift]
  have hside : ∑ c ∈ T p, ig (c.2 - 1) (p - c.1) = CC p := by
    apply Finset.sum_congr rfl
    intro c hc
    simp only [mem_T] at hc
    unfold ig
    rw [g_L hp (by omega) (by omega) (by omega), show p - (p - c.1) = c.1 by omega,
      show c.2 - 1 + 1 = c.2 by omega, isSome_shift]
  have h := sum_double p ig (fun x _ h2 h3 => by
    unfold ig; rw [g_W hp rfl h2 h3]; rfl)
  rw [hrow, hup, hside] at h
  unfold CC at h ⊢
  omega

lemma count_row (j : ℕ) :
    ((Finset.Ico 1 (8 * (j + 1))).filter (fun x => x % 4 = 2 ∧ x + 6 ≤ 8 * (j + 1))).card + 1 =
      2 * (j + 1) := by
  have h : (Finset.Ico 1 (8 * (j + 1))).filter (fun x => x % 4 = 2 ∧ x + 6 ≤ 8 * (j + 1)) =
      (Finset.range (2 * j + 1)).image (fun i => 4 * i + 2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨x / 4, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [h, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  omega

lemma count_B (j : ℕ) :
    ((T (8 * (j + 1))).filter (fun c => c.1 = 1 ∧ c.2 % 8 = 7 ∧ c.2 + 9 ≤ 8 * (j + 1))).card =
      j := by
  have h : (T (8 * (j + 1))).filter (fun c => c.1 = 1 ∧ c.2 % 8 = 7 ∧ c.2 + 9 ≤ 8 * (j + 1)) =
      (Finset.range j).image (fun i => (1, 8 * i + 7)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_T, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨b / 8, by omega, by omega, by omega⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      omega
  rw [h, Finset.card_image_of_injective _ (fun a b h => by
    simp only [Prod.mk.injEq] at h; omega), Finset.card_range]

lemma count_A (n : ℕ) :
    ((T (2 ^ (n + 2))).filter (fun c => c.2 = c.1 + 1 ∧ Pw c.2 ∧ 4 * c.2 ≤ 2 ^ (n + 2))).card =
      n := by
  have h : (T (2 ^ (n + 2))).filter
        (fun c => c.2 = c.1 + 1 ∧ Pw c.2 ∧ 4 * c.2 ≤ 2 ^ (n + 2)) =
      (Finset.range n).image (fun i => (2 ^ (i + 1) - 1, 2 ^ (i + 1))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_T, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, ⟨m, hm⟩, h5⟩
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
        omega
      have hmn : m ≤ n := by
        have h6 : 2 ^ (m + 2) ≤ 2 ^ (n + 2) := by
          rw [pow_add]; omega
        have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h6
        omega
      refine ⟨m - 1, by omega, ?_, ?_⟩
      · rw [show m - 1 + 1 = m by omega]; omega
      · rw [show m - 1 + 1 = m by omega]; omega
    · rintro ⟨i, hi, rfl, rfl⟩
      have h1 : 2 ≤ 2 ^ (i + 1) := by
        have := Nat.two_pow_pos i
        rw [pow_succ]; omega
      have h2 : 4 * 2 ^ (i + 1) ≤ 2 ^ (n + 2) := by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show i + 3 ≤ n + 2 by omega)
        rw [show i + 3 = i + 1 + 2 by omega, pow_add] at this
        omega
      exact ⟨by omega, by omega, ⟨i + 1, rfl⟩, h2⟩
  rw [h, Finset.card_image_of_injective _ (fun a b h => by
    simp only [Prod.mk.injEq] at h
    have := Nat.pow_right_injective (le_refl 2) h.2
    omega), Finset.card_range]

/-- The recursion for the number of switched-off cells, before evaluating the three counts. -/
lemma AA_double_raw {p : ℕ} (hp : Pw p) (hp4 : 4 ≤ p) :
    AA (2 * p) +
        ((T p).filter (fun c => c.1 = 1 ∧ c.2 % 8 = 7 ∧ c.2 + 9 ≤ p)).card =
      4 * AA p + ((Finset.Ico 1 p).filter (fun x => x % 4 = 2 ∧ x + 6 ≤ p)).card +
        ((T p).filter (fun c => c.2 = c.1 + 1 ∧ Pw c.2 ∧ 4 * c.2 ≤ p)).card := by
  have h0 := hp.pos
  have hp2 : 2 ≤ p := by omega
  have hpe := hp.mod2 hp2
  have hsym : ∀ a b, ik a b = ik b a := fun a b => by unfold ik; rw [k_comm]
  have hdiag : ∀ a, 0 < a → ik a a = 0 := fun a ha => by unfold ik; rw [k_diag ha]; rfl
  have hrow : ∑ x ∈ Finset.Ico 1 p, ik x p =
      ((Finset.Ico 1 p).filter (fun x => x % 4 = 2 ∧ x + 6 ≤ p)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_Ico] at hx
    unfold ik
    rw [k_row hp (by omega) hx.2]
    split_ifs <;> simp_all
  have hup : ∑ c ∈ Q p, ik c.1 (c.2 + p) = 2 * AA p := by
    rw [AA, ← sum_Q p ik hsym hdiag]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [mem_Q] at hc
    unfold ik
    rw [k_U hp hp2 (by omega) (by omega) (by omega) (Or.inl (by omega)),
      show c.2 + p - p = c.2 by omega, isSome_shift]
  have hside : ∑ c ∈ T p, ik (c.2 - 1) (p - c.1) +
        ((T p).filter (fun c => c.1 = 1 ∧ c.2 % 8 = 7 ∧ c.2 + 9 ≤ p)).card =
      AA p + ((T p).filter (fun c => c.2 = c.1 + 1 ∧ Pw c.2 ∧ 4 * c.2 ≤ p)).card := by
    rw [AA, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hc
    simp only [mem_T] at hc
    obtain ⟨ha, hab, hs⟩ := hc
    simp only
    have hx1 : b - 1 + 1 = b := by omega
    have hy1 : p - (p - a) = a := by omega
    by_cases hA : b = a + 1 ∧ Pw b ∧ 4 * b ≤ p
    · obtain ⟨h1, h2, h3⟩ := hA
      have v : k (b - 1) (p - a) = some (p + 4 * (b - 1) + 2) :=
        k_A hp (by omega) (by omega) (by omega) (by omega) (hx1.symm ▸ h2) (by omega)
      have w : k a b = none := by
        rw [h1, k_row (h1 ▸ h2) ha (by omega), if_neg (by omega)]
      rw [if_neg (show ¬ (a = 1 ∧ b % 8 = 7 ∧ b + 9 ≤ p) by omega),
        if_pos (show b = a + 1 ∧ Pw b ∧ 4 * b ≤ p from ⟨h1, h2, h3⟩)]
      unfold ik
      rw [v, w]
      rfl
    rw [if_neg hA]
    by_cases hB : a = 1 ∧ b % 8 = 7 ∧ b + 9 ≤ p
    · obtain ⟨h1, h2, h3⟩ := hB
      have v : k (b - 1) (p - a) = none := k_B hp (by omega) (by omega) (by omega)
      have w : k a b = some (b + 7) := by rw [h1]; exact k_one_seven b h2
      rw [if_pos (show a = 1 ∧ b % 8 = 7 ∧ b + 9 ≤ p from ⟨h1, h2, h3⟩)]
      unfold ik
      rw [v, w]
      rfl
    rw [if_neg hB]
    have v : k (b - 1) (p - a) = (k a b).map (· + (p - 1)) := by
      have := k_L hp (x := b - 1) (y := p - a) (by omega) (by omega) (by omega)
        (fun h => hA ⟨by omega, hx1 ▸ h.2.1, by omega⟩) (fun h => hB (by omega))
      rwa [hy1, hx1] at this
    unfold ik
    rw [v, isSome_shift]
  have h := sum_double p ik (fun x _ h2 h3 => by
    unfold ik; rw [k_W hp rfl h2 h3]; rfl)
  rw [hrow, hup] at h
  unfold AA at h hside ⊢
  omega

lemma CC_two : CC 2 = 0 := by
  have : T 2 = ∅ := by decide
  simp [CC, this]

lemma AA_four : AA 4 = 0 := by
  have h : T 4 = {(1, 2)} := by decide
  have z : k 1 2 = none := k_one_none 2 (by norm_num)
  rw [AA, h, Finset.sum_singleton]
  unfold ik
  rw [z]; rfl

lemma AA_eight : AA 8 = 0 := by
  have h := AA_double_raw (p := 4) ⟨2, rfl⟩ le_rfl
  have c1 : (T 4).filter (fun c => c.1 = 1 ∧ c.2 % 8 = 7 ∧ c.2 + 9 ≤ 4) = ∅ := by decide
  have c2 : (Finset.Ico 1 4).filter (fun x => x % 4 = 2 ∧ x + 6 ≤ 4) = ∅ := by decide
  have c3 : (T 4).filter (fun c => c.2 = c.1 + 1 ∧ Pw c.2 ∧ 4 * c.2 ≤ 4) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c hc
    simp only [mem_T] at hc
    rintro ⟨h1, _, h3⟩
    omega
  rw [c1, c2, c3, AA_four] at h
  simpa using h

lemma CC_closed (n : ℕ) : (6 : ℤ) * CC (2 ^ (n + 1)) = 4 ^ (n + 1) - 3 * 2 ^ (n + 1) + 2 := by
  induction n with
  | zero => rw [zero_add, pow_one, CC_two]; norm_num
  | succ n ih =>
    have h := CC_double (p := 2 ^ (n + 1)) ⟨_, rfl⟩
    have h' : (CC (2 * 2 ^ (n + 1)) : ℤ) + 1 = 4 * CC (2 ^ (n + 1)) + 2 ^ (n + 1) := by
      exact_mod_cast h
    have e : (2 : ℕ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [e]
    have e4 : (4 : ℤ) ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by ring
    have e2 : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [e4, e2]
    omega

lemma AA_closed (m : ℕ) : (1152 : ℤ) * AA (2 ^ (m + 3)) =
    17 * 4 ^ (m + 3) - 72 * 2 ^ (m + 3) - 384 * ((m : ℤ) + 3) + 640 := by
  induction m with
  | zero =>
    rw [show (2 : ℕ) ^ (0 + 3) = 8 by norm_num, AA_eight]
    norm_num
  | succ m ih =>
    have hp : Pw (2 ^ (m + 3)) := ⟨_, rfl⟩
    have e8 : (2 : ℕ) ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
    have h4 : 4 ≤ 2 ^ (m + 3) := by
      have := Nat.two_pow_pos m
      omega
    have h := AA_double_raw hp h4
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ m = j + 1 := ⟨2 ^ m - 1, by
      have := Nat.two_pow_pos m
      omega⟩
    have eA := count_A (m + 1)
    rw [show m + 1 + 2 = m + 3 by omega] at eA
    have eB := count_B j
    have eR := count_row j
    rw [show 8 * (j + 1) = 2 ^ (m + 3) by omega] at eB eR
    rw [eA, eB] at h
    have e : (2 : ℕ) ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by ring
    have h' : AA (2 ^ (m + 1 + 3)) = 4 * AA (2 ^ (m + 3)) + 2 ^ m + (m + 1) := by
      rw [e]; omega
    rw [h']
    have e4 : (4 : ℤ) ^ (m + 1 + 3) = 4 * 4 ^ (m + 3) := by ring
    have e2 : (2 : ℤ) ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by ring
    have e2' : (2 : ℤ) ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
    rw [e4, e2, e2']
    rw [e2'] at ih
    push_cast
    omega

/-! ### Dihedral decomposition of the square -/

lemma sum_abs (h : ℕ → ℕ) (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t + 1), h ((i : ℤ) - t).natAbs =
      h 0 + 2 * ∑ a ∈ Finset.Ico 1 (t + 1), h a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', Finset.sum_Ico_succ_top (show 1 ≤ t + 1 by omega)]
    have e : ∑ i ∈ Finset.range (2 * t + 1), h (((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs =
        ∑ i ∈ Finset.range (2 * t + 1), h ((i : ℤ) - t).natAbs := by
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      push_cast; ring
    have e1 : (((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs = t + 1 := by omega
    have e2 : (((2 * t + 1 + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs = t + 1 := by omega
    rw [e, e1, e2, ih]
    ring

def f (t a b : ℕ) : ℕ := if S a b t then 1 else 0

lemma f_far {t a b : ℕ} (h : t < a + b) : f t a b = 0 := by
  unfold f S; rw [B_early h]; rfl

/-- Interior cells: ON cells = born minus switched off. -/
lemma k_lt : ∀ a b v q, 0 < a → 0 < b → k a b = some v → Pw q → a + b < q → v < q := by
  have main : ∀ a b, ∀ v q, 0 < a → 0 < b → k a b = some v → Pw q → a + b < q → v < q := by
    refine oct_induction (P := fun a b => ∀ v q, 0 < a → 0 < b → k a b = some v → Pw q →
      a + b < q → v < q) ?_ ?_
    · intro a b h v q h1 h2 hv hq hs
      rw [k_comm] at hv
      exact h v q h2 h1 hv hq (by omega)
    intro x y hxy ih v q hx hy0 hv hq hq'
    rcases cases_oct x y hxy with ⟨rfl, rfl⟩ | ⟨hx', rfl⟩ | ⟨p, hp, hlt, hy, hs⟩ |
      ⟨p, hp, hw, hy, hs⟩ | ⟨p, hp, h2, hy, hs⟩
    · omega
    · rw [k_diag hx'] at hv; simp at hv
    · have h0 := hp.pos
      have hpq := hp.dvd_two_mul hq (by omega)
      have hp2 : 2 ≤ p := by omega
      by_cases e : y = p
      · subst e
        rw [k_row hp hx hlt] at hv
        split_ifs at hv with h
        simp at hv; omega
      rw [k_U hp hp2 hxy hy hs (Or.inl e)] at hv
      obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
      have := ih x (y - p) (by omega) u p hx (by omega) hu hp (by omega)
      omega
    · rw [k_W hp hw hy hs] at hv; simp at hv
    · have h0 := hp.pos
      have hpq := hp.dvd_two_mul hq (by omega)
      have hp2 := hp.mod2 (by omega)
      by_cases hA : x + y = p ∧ Pw (x + 1) ∧ 4 * (x + 1) ≤ p
      · rw [k_A hp hx h2 hy hA.1 hA.2.1 hA.2.2] at hv
        simp at hv; omega
      by_cases hB : y + 1 = p ∧ x % 8 = 6 ∧ x + 10 ≤ p
      · rw [k_B hp hB.1 hB.2.1 hB.2.2] at hv; simp at hv
      rw [k_L hp h2 hy hs hA hB] at hv
      obtain ⟨u, hu, rfl⟩ := map_add_eq_some hv
      have := ih (p - y) (x + 1) (by omega) u p (by omega) (by omega) hu hp (by omega)
      omega
  exact fun a b v q => main a b v q

lemma f_interior {q a b : ℕ} (hq : Pw q) (ha : 0 < a) (hab : a < b) (hs : a + b < q) :
    f (q - 1) a b + ik a b = ig a b := by
  have hB : B a b (q - 1) = (g a b).isSome := by
    cases e : g a b with
    | none => rw [B_none e]; rfl
    | some v =>
      rw [B_some e]
      have := g_lt a b v q e hq hs
      simp; omega
  have hZ : Z a b (q - 1) = (k a b).isSome := by
    cases e : k a b with
    | none => rw [Z_none e]; rfl
    | some v =>
      rw [Z_some e]
      have := k_lt a b v q ha (by omega) e hq hs
      simp; omega
  have hle : (k a b).isSome = true → (g a b).isSome = true := by
    intro h
    rw [← hB]
    exact Z_B a b _ (hZ.trans h)
  unfold f ik ig S
  rw [hB, hZ]
  cases hk : (k a b).isSome
  · simp
  · simp [hle hk]

lemma sum_axis (n : ℕ) :
    ∑ b ∈ Finset.Ico 1 (2 ^ (n + 2)), f (2 ^ (n + 2) - 1) 0 b = 2 * 2 ^ n + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ n = j + 1 := ⟨2 ^ n - 1, by
    have := Nat.two_pow_pos n
    omega⟩
  have e4 : 2 ^ (n + 2) = 4 * (j + 1) := by rw [pow_add, hj]; ring
  rw [e4, hj]
  have h : ∀ b ∈ Finset.Ico 1 (4 * (j + 1)), f (4 * (j + 1) - 1) 0 b =
      if ¬ (b % 2 = 0 ∧ b + 2 < 4 * (j + 1)) then 1 else 0 := by
    intro b hb
    simp only [Finset.mem_Ico] at hb
    have hB : B 0 b (4 * (j + 1) - 1) = true := by
      rw [B_some (g_axis b)]; simp; omega
    have hZ : Z 0 b (4 * (j + 1) - 1) = decide (b % 2 = 0 ∧ b + 2 < 4 * (j + 1)) := by
      by_cases m : b % 2 = 0
      · rw [Z_some (show k 0 b = some (b + 2) by rw [k_axis b (by omega), if_pos m]),
          decide_eq_decide]
        omega
      · rw [Z_none (by rw [k_axis b (by omega), if_neg m])]
        simp [m]
    unfold f S
    rw [hB, hZ]
    by_cases m : b % 2 = 0 ∧ b + 2 < 4 * (j + 1)
    · rw [decide_eq_true m, if_neg (not_not.2 m)]; rfl
    · rw [decide_eq_false m, if_pos m]; rfl
  rw [Finset.sum_congr rfl h, ← Finset.card_filter, Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have e : (Finset.Ico 1 (4 * (j + 1))).filter (fun b => b % 2 = 0 ∧ b + 2 < 4 * (j + 1)) =
      (Finset.range (2 * j)).image (fun i => 2 * i + 2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨x / 2 - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [e, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range,
    Nat.card_Ico]
  omega

lemma onCount_eq (t : ℕ) (ht : 2 ≤ t) :
    onCount 238 t = 4 * ∑ b ∈ Finset.Ico 1 (t + 1), f t 0 b +
      8 * ∑ c ∈ T (t + 1), f t c.1 c.2 := by
  have h0 : onCount 238 t = ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      f t ((i : ℤ) - t).natAbs ((j : ℤ) - t).natAbs := by
    unfold onCount f
    simp only [cell_eq]
  have hsym : ∀ a b, f t a b = f t b a := fun a b => by unfold f; rw [S_comm]
  have horigin : f t 0 0 = 0 := by
    unfold f S
    rw [Z_some k_zero]
    simp [ht]
  have h1 : onCount 238 t = ∑ i ∈ Finset.range (2 * t + 1),
      (fun a => f t a 0 + 2 * ∑ b ∈ Finset.Ico 1 (t + 1), f t a b) ((i : ℤ) - t).natAbs := by
    rw [h0]
    exact Finset.sum_congr rfl (fun i _ => sum_abs _ t)
  rw [h1, sum_abs (fun a => f t a 0 + 2 * ∑ b ∈ Finset.Ico 1 (t + 1), f t a b) t]
  simp only [horigin, zero_add]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e1 : ∑ a ∈ Finset.Ico 1 (t + 1), f t a 0 = ∑ b ∈ Finset.Ico 1 (t + 1), f t 0 b :=
    Finset.sum_congr rfl (fun a _ => hsym a 0)
  have e2 : ∑ a ∈ Finset.Ico 1 (t + 1), ∑ b ∈ Finset.Ico 1 (t + 1), f t a b =
      2 * ∑ c ∈ T (t + 1), f t c.1 c.2 := by
    rw [← sum_Q (t + 1) (f t) hsym (fun a ha => by
      unfold f; rw [S_never (g_diag ha)]; rfl),
      ← Finset.sum_product' (Finset.Ico 1 (t + 1)) (Finset.Ico 1 (t + 1)) (f t)]
    symm
    apply Finset.sum_subset
    · intro c hc
      simp only [mem_Q] at hc
      simp only [Finset.mem_product, Finset.mem_Ico]
      omega
    · intro c hc hn
      simp only [Finset.mem_product, Finset.mem_Ico] at hc
      simp only [mem_Q] at hn
      exact f_far (by omega)
  rw [e1, e2]
  ring

/-- The closed form of A270985 for all `n ≥ 3`. -/
theorem closed_form (n : ℕ) (hn : 3 ≤ n) :
    (144 : ℤ) * onCount 238 (2 ^ n - 1) =
      320 - 27 * 2 ^ (3 + n) + 175 * 4 ^ n + 384 * (n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hq : Pw (2 ^ (m + 3)) := ⟨_, rfl⟩
  have e8 : (2 : ℕ) ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
  have hm := Nat.two_pow_pos m
  have et : 2 ^ (m + 3) - 1 + 1 = 2 ^ (m + 3) := by omega
  have h := onCount_eq (2 ^ (m + 3) - 1) (by omega)
  rw [et] at h
  have hax := sum_axis (m + 1)
  rw [show m + 1 + 2 = m + 3 by omega] at hax
  have hint : ∑ c ∈ T (2 ^ (m + 3)), f (2 ^ (m + 3) - 1) c.1 c.2 + AA (2 ^ (m + 3)) =
      CC (2 ^ (m + 3)) := by
    unfold AA CC
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [mem_T] at hc
    exact f_interior hq hc.1 hc.2.1 hc.2.2
  rw [hax] at h
  have hC := CC_closed (m + 2)
  have hA := AA_closed m
  rw [show m + 2 + 1 = m + 3 by omega] at hC
  have ep : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hval : (onCount 238 (2 ^ (m + 3) - 1) : ℤ) + 8 * AA (2 ^ (m + 3)) =
      16 * 2 ^ m + 4 + 8 * CC (2 ^ (m + 3)) := by
    have : onCount 238 (2 ^ (m + 3) - 1) + 8 * AA (2 ^ (m + 3)) =
        16 * 2 ^ m + 4 + 8 * CC (2 ^ (m + 3)) := by
      rw [ep] at h; omega
    exact_mod_cast this
  have e3 : (2 : ℤ) ^ (3 + (m + 3)) = 64 * 2 ^ m := by
    rw [pow_add, pow_add]; ring
  have e2 : (2 : ℤ) ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
  rw [e3]
  rw [e2] at hC hA
  push_cast
  omega


/-! ### From the closed form to the three statements -/

lemma closed_rat (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = (320 - 27 * (2 : ℚ) ^ (3 + n) + 175 * (4 : ℚ) ^ n + 384 * (n : ℚ)) / 144 := by
  have h := closed_form n hn
  have e : a n = (onCount 238 (2 ^ n - 1) : ℤ) := rfl
  rw [eq_div_iff (by norm_num), e, mul_comm]
  exact_mod_cast h

/-! ### Reduction to the closed form -/

def ClosedForm : Prop :=
  ∀ n : ℕ, 3 ≤ n → (a n : ℚ) = (320 - 27 * (2 : ℚ) ^ (3 + n) + 175 * (4 : ℚ) ^ n + 384 * (n : ℚ)) / 144

lemma a0 : a 0 = 1 := by
  have h : onCount 238 0 = 1 := by decide
  simp [a, h]

lemma a1 : a 1 = 5 := by
  have h : onCount 238 1 = 5 := by decide
  simp [a, h]

lemma a2 : a 2 = 20 := by
  have h : onCount 238 3 = 20 := by decide +kernel
  have e : (2 : ℕ) ^ 2 - 1 = 3 := by norm_num
  simp [a, e, h]

lemma recurrence (h : ClosedForm) (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 21 * a (n - 2) + 22 * a (n - 3) - 8 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have e1 : m + 7 - 1 = m + 6 := by omega
  have e2 : m + 7 - 2 = m + 5 := by omega
  have e3 : m + 7 - 3 = m + 4 := by omega
  have e4 : m + 7 - 4 = m + 3 := by omega
  rw [e1, e2, e3, e4, h (m + 7) (by omega), h (m + 6) (by omega), h (m + 5) (by omega),
    h (m + 4) (by omega), h (m + 3) (by omega)]
  simp only [pow_add]
  push_cast
  ring

open PowerSeries in
lemma genfun (h : ClosedForm) :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ)
      = (1 + X) * (1 - 4 * X + 5 * X ^ 2 - 6 * X ^ 3 + 16 * X ^ 4 - 8 * X ^ 5) := by
  set f : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ)) with hf
  have hL : f * ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 4 * X))
      = f - C (8 : ℚ) * (f * X ^ 1) + C (21 : ℚ) * (f * X ^ 2) - C (22 : ℚ) * (f * X ^ 3)
        + C (8 : ℚ) * (f * X ^ 4) := by
    simp only [map_ofNat]; ring
  have hR : ((1 + X) * (1 - 4 * X + 5 * X ^ 2 - 6 * X ^ 3 + 16 * X ^ 4 - 8 * X ^ 5) : PowerSeries ℚ)
      = 1 - C (3 : ℚ) * X ^ 1 + C (1 : ℚ) * X ^ 2 - C (1 : ℚ) * X ^ 3 + C (10 : ℚ) * X ^ 4
        + C (8 : ℚ) * X ^ 5 - C (8 : ℚ) * X ^ 6 := by
    simp only [map_ofNat, map_one]; ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_one]
  have v3 := h 3 (by omega)
  have v4 := h 4 (by omega)
  have v5 := h 5 (by omega)
  have v6 := h 6 (by omega)
  norm_num at v3 v4 v5 v6
  by_cases hn : 7 ≤ n
  · have r := recurrence h n hn
    have c1 : 1 ≤ n := by omega
    have c2 : 2 ≤ n := by omega
    have c3 : 3 ≤ n := by omega
    have c4 : 4 ≤ n := by omega
    have d0 : n ≠ 0 := by omega
    have d1 : n ≠ 1 := by omega
    have d2 : n ≠ 2 := by omega
    have d3 : n ≠ 3 := by omega
    have d4 : n ≠ 4 := by omega
    have d5 : n ≠ 5 := by omega
    have d6 : n ≠ 6 := by omega
    simp only [hf, coeff_mk, if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_neg d0, if_neg d1,
      if_neg d2, if_neg d3, if_neg d4, if_neg d5, if_neg d6]
    have e1 : n - 1 ≠ 0 := by omega
    have e2 : n - 2 ≠ 0 := by omega
    have e3 : n - 3 ≠ 0 := by omega
    have e4 : n - 4 ≠ 0 := by omega
    have e5 : n - 5 ≠ 0 := by omega
    have e6 : n - 6 ≠ 0 := by omega
    rw [r]
    simp only [coeff_C, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, ite_self]
    ring
  · have : n < 7 := by omega
    interval_cases n <;> simp [hf, a0, a1, a2, v3, v4, v5, v6] <;> norm_num

end OMA.Rule238

theorem OMA.solution : type_of% @OMA.S_oeis_a270985.main :=
  ⟨OMA.Rule238.closed_rat, OMA.Rule238.recurrence OMA.Rule238.closed_rat,
    OMA.Rule238.genfun OMA.Rule238.closed_rat⟩
