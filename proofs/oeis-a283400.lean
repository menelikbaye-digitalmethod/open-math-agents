import OMAStatements.S_oeis_a283400

-- Sections 1-4 (the symmetries, the light cone, the verified grid evaluator, the periodic moving
-- front triangle and the stable axis strip of Rule 633) are taken from @longling12's proof of
-- A283407 (pull request #24203), with Rule 633 in place of Rule 637. Section 5 and the bridge are new.

namespace Adapt283400

open PowerSeries


def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 633 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)


def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 10 ^ (n - i)


section StripProof_S_oeis_a283400
open Adapt283400
open PowerSeries

-- 1. Basic symmetries and light-cone bound
lemma q16 (t : ℕ) : ∀ x y : ℤ, state t (-x) y = state t x y := by
  induction t with
  | zero => intro x y; simp only [state, neg_eq_zero]
  | succ t ih =>
    intro x y
    change step (state t) (-x) y = step (state t) x y
    unfold step
    have h1 : -x - 1 = -(x + 1) := by omega
    have h2 : -x + 1 = -(x - 1) := by omega
    rw [h1, h2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    congr 1; omega

lemma state_neg_y (t : ℕ) : ∀ x y : ℤ, state t x (-y) = state t x y := by
  induction t with
  | zero => intro x y; simp only [state, neg_eq_zero]
  | succ t ih =>
    intro x y
    change step (state t) x (-y) = step (state t) x y
    unfold step
    have h1 : -y - 1 = -(y + 1) := by omega
    have h2 : -y + 1 = -(y - 1) := by omega
    rw [h1, h2, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1; omega

lemma q17 (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
  cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega

lemma q5 (x y : ℤ) (h : (0 : ℤ) < |x| + |y|) : state 0 x y = false := by
  have hne : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at h
  simp [state, hne]

lemma state_out_cone (t : ℕ) (ht : 1 ≤ t) :
    ∀ x y : ℤ, (t : ℤ) < |x| + |y| → state t x y = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro x y h
    change step (state t) x y = true
    unfold step
    have hx := q17 x
    have hy := q17 y
    cases t with
    | zero =>
      rw [q5 x y (by omega), q5 (x - 1) y (by omega),
          q5 (x + 1) y (by omega), q5 x (y - 1) (by omega),
          q5 x (y + 1) (by omega)]
      decide
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      rw [ih hk x y (by omega), ih hk (x - 1) y (by omega), ih hk (x + 1) y (by omega),
          ih hk x (y - 1) (by omega), ih hk x (y + 1) (by omega)]
      decide

-- 2. O(1)-per-cell sliding-window grid evaluator
def q56 {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | b :: _, 0, _ => b
  | _ :: bs, i + 1, d => q56 bs i d

def q74 {α : Type} : ℕ → (ℕ → α) → List α
  | 0, _ => []
  | n + 1, f => f 0 :: q74 n (fun i => f (i + 1))

lemma q6 {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) :
    q56 (q74 n f) i d = if i < n then f i else d := by
  induction n generalizing f i with
  | zero => simp [q74, q56]
  | succ n ih =>
    cases i with
    | zero => simp [q74, q56]
    | succ i => simp only [q74, q56, ih, Nat.succ_lt_succ_iff]

lemma lookupL_map {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (da : α) (db : β)
    (hi : i < xs.length) :
    q56 (xs.map f) i db = f (q56 xs i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

lemma lookupL_append {α : Type} (xs ys : List α) (i : ℕ) (d : α) :
    q56 (xs ++ ys) i d = if i < xs.length then q56 xs i d else q56 ys (i - xs.length) d := by
  induction xs generalizing i with
  | nil => simp [q56]
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.cons_append, q56, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, ih]

lemma q1 {α : Type} (n i : ℕ) (v : α) :
    q56 (List.replicate n v) i v = v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

lemma q18 {α : Type} (xs : List α) (i : ℕ) (d : α) (h : xs.length ≤ i) :
    q56 xs i d = d := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simp at h; omega)

lemma q7 {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    q56 xs i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [q56]
    | succ i => exact List.mem_cons_of_mem x (ih i (by simp at hi; omega))

lemma q2 {α : Type} (xs : List α) (i : ℕ) (d1 d2 : α) (hi : i < xs.length) :
    q56 xs i d1 = q56 xs i d2 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

def pad1 {α : Type} (v : α) (xs : List α) : List α :=
  v :: v :: (xs ++ [v, v])

lemma q19 {α : Type} (v : α) (xs : List α) : (pad1 v xs).length = xs.length + 4 := by
  simp [pad1]

lemma q10 {α : Type} (v : α) (xs : List α) (n i : ℕ) (h : xs.length = n) :
    q56 (pad1 v xs) i v = if 2 ≤ i ∧ i < n + 2 then q56 xs (i - 2) v else v := by
  subst h
  cases i with
  | zero => simp [pad1, q56]
  | succ i =>
    cases i with
    | zero => simp [pad1, q56]
    | succ j =>
      simp only [pad1, q56, lookupL_append]
      by_cases hj : j < xs.length
      · have hcond : 2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2 := by omega
        simp [hj, hcond]
      · have hcond : ¬(2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2) := by omega
        simp only [if_neg hj, if_neg hcond]
        rcases (show j - xs.length = 0 ∨ j - xs.length = 1 ∨ 2 ≤ j - xs.length by omega) with h0 | h1 | h2
        · rw [h0]; rfl
        · rw [h1]; rfl
        · exact q18 [v, v] (j - xs.length) v (by simp; omega)

def q25 : List Bool → List Bool → List Bool → List Bool
  | _ :: d :: ds, l :: c :: r :: cs, _ :: u :: us =>
      Nat.testBit 633 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) ::
        q25 (d :: ds) (c :: r :: cs) (u :: us)
  | _, _, _ => []

lemma length_stepRow3 (r1 r2 r3 : List Bool) (n : ℕ)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) :
    (q25 r1 r2 r3).length = n := by
  induction n generalizing r1 r2 r3 with
  | zero =>
    match r2 with
    | [_, _] => simp [q25]
    | [] | [_] | _ :: _ :: _ :: _ => simp at h2
  | succ n ih =>
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [q25, List.length_cons]
      rw [ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3)
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega)]
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3

lemma lookupL_stepRow3 (r1 r2 r3 : List Bool) (n i : ℕ) (d : Bool)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) (hi : i < n) :
    q56 (q25 r1 r2 r3) i d =
      Nat.testBit 633 ((q56 r2 (i + 1) d).toNat + 2 *
        ((q56 r2 i d).toNat + (q56 r2 (i + 2) d).toNat +
         (q56 r1 (i + 1) d).toNat + (q56 r3 (i + 1) d).toNat)) := by
  induction i generalizing r1 r2 r3 n with
  | zero =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: _ :: _, _ :: _ :: _ :: _, _ :: _ :: _ => rfl
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3
  | succ i ih =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [q25, q56]
      exact ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3) n
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega) (by omega)

def q26 : List (List Bool) → List (List Bool)
  | r1 :: r2 :: r3 :: rs => q25 r1 r2 r3 :: q26 (r2 :: r3 :: rs)
  | _ => []

lemma q3 (ps : List (List Bool)) (m w : ℕ)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2) :
    (q26 ps).length = m ∧ ∀ r ∈ q26 ps, r.length = w := by
  induction m generalizing ps with
  | zero =>
    match ps with
    | [_, _] => simp [q26]
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  | succ m ih =>
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      have hr1 : r1.length = w + 2 := hrow r1 (by simp)
      have hr2 : r2.length = w + 2 := hrow r2 (by simp)
      have hr3 : r3.length = w + 2 := hrow r3 (by simp)
      have hsub := ih (r2 :: r3 :: rs) (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr))
      simp only [q26, List.length_cons, hsub.1, true_and, List.mem_cons]
      rintro r (rfl | hr)
      · exact length_stepRow3 r1 r2 r3 w hr1 hr2 hr3
      · exact hsub.2 r hr
    | [] | [_] | [_, _] => simp at hlen

lemma lookupL_stepGrid (ps : List (List Bool)) (m w iy ix : ℕ) (bg : Bool)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2)
    (hiy : iy < m) (hix : ix < w) :
    q56 (q56 (q26 ps) iy []) ix bg =
      Nat.testBit 633 ((q56 (q56 ps (iy + 1) []) (ix + 1) bg).toNat + 2 *
        ((q56 (q56 ps (iy + 1) []) ix bg).toNat +
         (q56 (q56 ps (iy + 1) []) (ix + 2) bg).toNat +
         (q56 (q56 ps iy []) (ix + 1) bg).toNat +
         (q56 (q56 ps (iy + 2) []) (ix + 1) bg).toNat)) := by
  induction iy generalizing ps m with
  | zero =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [q26, q56]
      exact lookupL_stepRow3 r1 r2 r3 w ix bg
        (hrow r1 (by simp)) (hrow r2 (by simp)) (hrow r3 (by simp)) hix
    | [] | [_] | [_, _] => simp at hlen
  | succ iy ih =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [q26, q56]
      exact ih (r2 :: r3 :: rs) m (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr)) (by omega)
    | [] | [_] | [_, _] => simp at hlen

def q57 (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then
    q56 (q56 rows (y + ↑t).toNat []) (x + ↑t).toNat bg
  else bg

lemma q20 (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ)
    (h : ¬(-↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t)) :
    q57 rows t bg x y = bg :=
  if_neg h

def q58 (t : ℕ) (c : Bool × List (List Bool)) : Bool × List (List Bool) :=
  let bg := c.1
  let bg' := Nat.testBit 633 (bg.toNat + 2 * (bg.toNat + bg.toNat + bg.toNat + bg.toNat))
  let blank := List.replicate (2 * t + 5) bg
  let padded := pad1 blank (c.2.map (pad1 bg))
  (bg', q26 padded)

def cfg : ℕ → Bool × List (List Bool)
  | 0 => (false, [[true]])
  | t + 1 => q58 t (cfg t)

def CfgWf (t : ℕ) (c : Bool × List (List Bool)) : Prop :=
  c.2.length = 2 * t + 1 ∧ ∀ r ∈ c.2, r.length = 2 * t + 1

lemma q23 (t : ℕ) (c : Bool × List (List Bool)) (hwf : CfgWf t c) :
    let blank := List.replicate (2 * t + 5) c.1
    let padded := pad1 blank (c.2.map (pad1 c.1))
    padded.length = (2 * (t + 1) + 1) + 2 ∧
      ∀ r ∈ padded, r.length = (2 * (t + 1) + 1) + 2 := by
  dsimp only
  refine ⟨by rw [q19, List.length_map, hwf.1]; omega, ?_⟩
  intro r hr
  simp only [pad1, List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | rfl | ⟨⟨row, hmem, rfl⟩ | hr2⟩
  · simp; omega
  · simp; omega
  · simp [hwf.2 row hmem]; omega
  · simp only [List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl <;> (simp; omega)

lemma cfg_wf (t : ℕ) : CfgWf t (cfg t) := by
  induction t with
  | zero => simp [CfgWf, cfg]
  | succ t ih =>
    unfold CfgWf cfg q58
    dsimp only
    have hp := q23 t (cfg t) ih
    exact q3 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2

lemma q8 (t : ℕ) (c : Bool × List (List Bool)) (hwf : CfgWf t c) (ky kx : ℕ) :
    q56 (q56 (pad1 (List.replicate (2 * t + 5) c.1) (c.2.map (pad1 c.1))) ky []) kx c.1 =
      q57 c.2 t c.1 ((kx : ℤ) - ↑t - 2) ((ky : ℤ) - ↑t - 2) := by
  set blank := List.replicate (2 * t + 5) c.1
  have hmap_len : (c.2.map (pad1 c.1)).length = 2 * t + 1 := by simp [hwf.1]
  have hp_len : (pad1 blank (c.2.map (pad1 c.1))).length = 2 * t + 5 := by
    rw [q19, hmap_len]
  have hswap : q56 (q56 (pad1 blank (c.2.map (pad1 c.1))) ky []) kx c.1 =
      q56 (q56 (pad1 blank (c.2.map (pad1 c.1))) ky blank) kx c.1 := by
    by_cases hky : ky < 2 * t + 5
    · rw [q2 _ ky [] blank (by omega)]
    · rw [q18 _ ky [] (by omega), q18 _ ky blank (by omega),
          q1]
      rfl
  rw [hswap, q10 blank (c.2.map (pad1 c.1)) (2 * t + 1) ky hmap_len]
  by_cases hky : 2 ≤ ky ∧ ky < (2 * t + 1) + 2
  · rw [if_pos hky, lookupL_map (pad1 c.1) c.2 (ky - 2) [] blank (by rw [hwf.1]; omega)]
    have hrow_len : (q56 c.2 (ky - 2) []).length = 2 * t + 1 :=
      hwf.2 _ (q7 c.2 (ky - 2) [] (by rw [hwf.1]; omega))
    rw [q10 c.1 _ (2 * t + 1) kx hrow_len]
    unfold q57
    by_cases hkx : 2 ≤ kx ∧ kx < (2 * t + 1) + 2
    · have hbox : -(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
          -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t := by omega
      rw [if_pos hkx, if_pos hbox]
      have ey : ((ky : ℤ) - ↑t - 2 + ↑t).toNat = ky - 2 := by omega
      have ex : ((kx : ℤ) - ↑t - 2 + ↑t).toNat = kx - 2 := by omega
      rw [ey, ex]
    · have hbox : ¬(-(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
          -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t) := by omega
      rw [if_neg hkx, if_neg hbox]
  · rw [if_neg hky, q1]
    unfold q57
    have hbox : ¬(-(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
        -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t) := by omega
    rw [if_neg hbox]

lemma q11 (t : ℕ) : state t = q57 (cfg t).2 t (cfg t).1 := by
  induction t with
  | zero =>
    funext x y
    simp only [state, cfg, q57, Nat.cast_zero, neg_zero, add_zero]
    by_cases h : 0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by omega, by omega⟩
      simp [q56]
    · have hxy : ¬(x = 0 ∧ y = 0) := by omega
      simp [h, hxy]
  | succ t ih =>
    funext x y
    change step (state t) x y = q57 (q58 t (cfg t)).2 (t + 1) (q58 t (cfg t)).1 x y
    rw [ih]
    have hwf := cfg_wf t
    have hp := q23 t (cfg t) hwf
    have hsg := q3 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2
    by_cases h : -↑(t + 1) ≤ x ∧ x ≤ ↑(t + 1) ∧ -↑(t + 1) ≤ y ∧ y ≤ ↑(t + 1)
    · unfold q57 q58
      rw [if_pos h]
      dsimp only
      set iy := (y + ↑(t + 1)).toNat
      set ix := (x + ↑(t + 1)).toNat
      have hrow_len : (q56 (q26 (pad1 (List.replicate (2 * t + 5) (cfg t).1)
          ((cfg t).2.map (pad1 (cfg t).1)))) iy []).length = 2 * (t + 1) + 1 :=
        hsg.2 _ (q7 _ iy [] (by rw [hsg.1]; omega))
      rw [q2 _ ix _ (cfg t).1 (by rw [hrow_len]; omega)]
      rw [lookupL_stepGrid _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) iy ix (cfg t).1
        hp.1 hp.2 (by omega) (by omega)]
      rw [q8 t (cfg t) hwf (iy + 1) (ix + 1),
          q8 t (cfg t) hwf (iy + 1) ix,
          q8 t (cfg t) hwf (iy + 1) (ix + 2),
          q8 t (cfg t) hwf iy (ix + 1),
          q8 t (cfg t) hwf (iy + 2) (ix + 1)]
      unfold step
      have cx : ((ix + 1 : ℕ) : ℤ) - ↑t - 2 = x := by omega
      have cy : ((iy + 1 : ℕ) : ℤ) - ↑t - 2 = y := by omega
      have lx : (ix : ℤ) - ↑t - 2 = x - 1 := by omega
      have rx : ((ix + 2 : ℕ) : ℤ) - ↑t - 2 = x + 1 := by omega
      have dy : (iy : ℤ) - ↑t - 2 = y - 1 := by omega
      have uy : ((iy + 2 : ℕ) : ℤ) - ↑t - 2 = y + 1 := by omega
      rw [cx, cy, lx, rx, dy, uy]
      rfl
    · rw [q20 _ _ _ _ _ h]
      unfold step q58
      dsimp only
      rw [q20 _ _ _ x y (by omega),
          q20 _ _ _ (x - 1) y (by omega),
          q20 _ _ _ (x + 1) y (by omega),
          q20 _ _ _ x (y - 1) (by omega),
          q20 _ _ _ x (y + 1) (by omega)]

def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumUp f k + f k

lemma sum_range_eq_sumUp (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) = sumUp f k := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih => rw [Finset.sum_range_succ, ih, sumUp]

def q27 (t : ℕ) (c : Bool × List (List Bool)) : ℕ :=
  sumUp (fun i => (q57 c.2 t c.1 ((i : ℤ) - t) 0).toNat * 10 ^ (t - i)) (t + 1)

lemma a_eq_aFromCfg (t : ℕ) : a t = q27 t (cfg t) := by
  unfold a q27
  rw [q11, sum_range_eq_sumUp]

def q12 : ℕ → Bool × List (List Bool) → List ℕ → Bool
  | _, _, [] => true
  | t, c, v :: vs => (q27 t c == v) && q12 (t + 1) (q58 t c) vs

lemma q4 (t : ℕ) (vals : List ℕ) (h : q12 t (cfg t) vals = true) :
    ∀ i, i < vals.length → a (t + i) = q56 vals i 0 := by
  induction vals generalizing t with
  | nil => intro i hi; simp at hi
  | cons v vs ih =>
    simp only [q12, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero, q56]
      rw [a_eq_aFromCfg]; exact h.1
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [q56]
      have hj := ih (t + 1) h.2 j hi
      have ht : t + (j + 1) = t + 1 + j := by omega
      rw [ht]; exact hj

def q28 : List ℕ := [1, 0, 11, 1, 1110, 110, 111110, 11100, 11111011, 1110001, 1111111110, 111111110, 111111111110, 11111111110, 11111111111110, 1111111111110, 1111111111111110, 111111111111110, 111111111111111110, 11111111111111110, 11111111111111111110, 1111111111111111110, 1111111111111111111110, 111111111111111111100, 111111111111111111111111, 11111111111111111111111, 11111111111111111111111111, 1111111111111111111111111, 1111111111111111111111111111, 111111111111111111111111111, 111111111111111111111111111111, 11111111111111111111111111111, 11111111111111111111111111111111, 1111111111111111111111111111111]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q59 : q12 0 (cfg 0) q28 = true := by decide

lemma q60 : a 0 = 1 := by
  have h := q4 0 q28 q59 0 (by decide)
  simpa [q28, q56] using h
lemma q61 : a 1 = 0 := by
  have h := q4 0 q28 q59 1 (by decide)
  simpa [q28, q56] using h
lemma q62 : a 2 = 11 := by
  have h := q4 0 q28 q59 2 (by decide)
  simpa [q28, q56] using h
lemma q63 : a 3 = 1 := by
  have h := q4 0 q28 q59 3 (by decide)
  simpa [q28, q56] using h
lemma q64 : a 4 = 1110 := by
  have h := q4 0 q28 q59 4 (by decide)
  simpa [q28, q56] using h
lemma q65 : a 5 = 110 := by
  have h := q4 0 q28 q59 5 (by decide)
  simpa [q28, q56] using h
lemma q66 : a 6 = 111110 := by
  have h := q4 0 q28 q59 6 (by decide)
  simpa [q28, q56] using h
lemma q67 : a 7 = 11100 := by
  have h := q4 0 q28 q59 7 (by decide)
  simpa [q28, q56] using h
lemma q68 : a 8 = 11111011 := by
  have h := q4 0 q28 q59 8 (by decide)
  simpa [q28, q56] using h
lemma q69 : a 9 = 1110001 := by
  have h := q4 0 q28 q59 9 (by decide)
  simpa [q28, q56] using h
lemma q29 : a 10 = 1111111110 := by
  have h := q4 0 q28 q59 10 (by decide)
  simpa [q28, q56] using h
lemma q30 : a 11 = 111111110 := by
  have h := q4 0 q28 q59 11 (by decide)
  simpa [q28, q56] using h
lemma q31 : a 12 = 111111111110 := by
  have h := q4 0 q28 q59 12 (by decide)
  simpa [q28, q56] using h
lemma q32 : a 13 = 11111111110 := by
  have h := q4 0 q28 q59 13 (by decide)
  simpa [q28, q56] using h
lemma q33 : a 14 = 11111111111110 := by
  have h := q4 0 q28 q59 14 (by decide)
  simpa [q28, q56] using h
lemma q34 : a 15 = 1111111111110 := by
  have h := q4 0 q28 q59 15 (by decide)
  simpa [q28, q56] using h
lemma q35 : a 16 = 1111111111111110 := by
  have h := q4 0 q28 q59 16 (by decide)
  simpa [q28, q56] using h
lemma q36 : a 17 = 111111111111110 := by
  have h := q4 0 q28 q59 17 (by decide)
  simpa [q28, q56] using h
lemma q37 : a 18 = 111111111111111110 := by
  have h := q4 0 q28 q59 18 (by decide)
  simpa [q28, q56] using h
lemma q38 : a 19 = 11111111111111110 := by
  have h := q4 0 q28 q59 19 (by decide)
  simpa [q28, q56] using h
lemma q39 : a 20 = 11111111111111111110 := by
  have h := q4 0 q28 q59 20 (by decide)
  simpa [q28, q56] using h
lemma q40 : a 21 = 1111111111111111110 := by
  have h := q4 0 q28 q59 21 (by decide)
  simpa [q28, q56] using h
lemma q41 : a 22 = 1111111111111111111110 := by
  have h := q4 0 q28 q59 22 (by decide)
  simpa [q28, q56] using h
lemma q42 : a 23 = 111111111111111111100 := by
  have h := q4 0 q28 q59 23 (by decide)
  simpa [q28, q56] using h
lemma q43 : a 24 = 111111111111111111111111 := by
  have h := q4 0 q28 q59 24 (by decide)
  simpa [q28, q56] using h
lemma q44 : a 25 = 11111111111111111111111 := by
  have h := q4 0 q28 q59 25 (by decide)
  simpa [q28, q56] using h
lemma q45 : a 26 = 11111111111111111111111111 := by
  have h := q4 0 q28 q59 26 (by decide)
  simpa [q28, q56] using h
lemma q46 : a 27 = 1111111111111111111111111 := by
  have h := q4 0 q28 q59 27 (by decide)
  simpa [q28, q56] using h
lemma q47 : a 28 = 1111111111111111111111111111 := by
  have h := q4 0 q28 q59 28 (by decide)
  simpa [q28, q56] using h
lemma q48 : a 29 = 111111111111111111111111111 := by
  have h := q4 0 q28 q59 29 (by decide)
  simpa [q28, q56] using h
lemma q49 : a 30 = 111111111111111111111111111111 := by
  have h := q4 0 q28 q59 30 (by decide)
  simpa [q28, q56] using h
lemma q50 : a 31 = 11111111111111111111111111111 := by
  have h := q4 0 q28 q59 31 (by decide)
  simpa [q28, q56] using h
lemma q51 : a 32 = 11111111111111111111111111111111 := by
  have h := q4 0 q28 q59 32 (by decide)
  simpa [q28, q56] using h
lemma q52 : a 33 = 1111111111111111111111111111111 := by
  have h := q4 0 q28 q59 33 (by decide)
  simpa [q28, q56] using h

-- 3. Moving right-front triangle T_5
def q70 (tr : List (List Bool)) (dx y : ℤ) : Bool :=
  if 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx then
    q56 (q56 tr dx.toNat []) (y + dx).toNat true
  else true

def q53 (t : ℕ) (tr : List (List Bool)) : Prop :=
  ∀ dx y : ℤ, 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx →
    state t ((t : ℤ) - dx) y = q70 tr dx y

lemma q9 (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : q53 t tr)
    (dx' y' : ℤ) (hdx : dx' ≤ 5) :
    state t ((t : ℤ) - dx') y' = q70 tr dx' y' := by
  by_cases hin : 0 ≤ dx' ∧ dx' ≤ 5 ∧ -dx' ≤ y' ∧ y' ≤ dx'
  · exact hm dx' y' hin
  · unfold q70
    rw [if_neg hin]
    apply state_out_cone t (by omega)
    cases abs_cases ((t : ℤ) - dx') <;> cases abs_cases y' <;> omega

def q71 (tr : List (List Bool)) : List (List Bool) :=
  q74 (5 + 1) fun idx =>
    let dx : ℤ := idx
    q74 (2 * idx + 1) fun iy =>
      let y : ℤ := (iy : ℤ) - dx
      let c := q70 tr (dx - 1) y
      let l := q70 tr dx y
      let r := q70 tr (dx - 2) y
      let d := q70 tr (dx - 1) (y - 1)
      let u := q70 tr (dx - 1) (y + 1)
      Nat.testBit 633 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma triMatch_step (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : q53 t tr) :
    q53 (t + 1) (q71 tr) := by
  intro dx y h
  change step (state t) (((t + 1 : ℕ) : ℤ) - dx) y = q70 (q71 tr) dx y
  unfold q70 q71
  rw [if_pos h]
  rw [q6, if_pos (by omega : dx.toNat < 5 + 1)]
  rw [q6, if_pos (by omega : (y + dx).toNat < 2 * dx.toNat + 1)]
  have hdx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have hy : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  simp only [hdx, hy]
  unfold step
  have el : ((t + 1 : ℕ) : ℤ) - dx - 1 = (t : ℤ) - dx := by omega
  have er : ((t + 1 : ℕ) : ℤ) - dx + 1 = (t : ℤ) - (dx - 2) := by omega
  have ec : ((t + 1 : ℕ) : ℤ) - dx = (t : ℤ) - (dx - 1) := by omega
  rw [el, er, ec,
      q9 t ht tr hm (dx - 1) y (by omega),
      q9 t ht tr hm dx y (by omega),
      q9 t ht tr hm (dx - 2) y (by omega),
      q9 t ht tr hm (dx - 1) (y - 1) (by omega),
      q9 t ht tr hm (dx - 1) (y + 1) (by omega)]

def tri0 : List (List Bool) := [[false], [false, false, false], [false, true, false, true, false], [false, false, false, true, false, false, false], [false, true, false, true, true, true, false, true, false], [false, false, false, true, false, true, false, true, false, false, false]]

def q75 : ℕ → List (List Bool)
  | 0 => tri0
  | k + 1 => q71 (q75 k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma triSeq_period_base : q75 8 = tri0 := by decide

lemma triSeq_add_period (k : ℕ) : q75 (k + 8) = q75 k := by
  induction k with
  | zero => simpa [q75] using triSeq_period_base
  | succ k ih =>
    have heq : k + 1 + 8 = (k + 8) + 1 := by omega
    rw [heq, q75, ih, ← q75]

lemma q21 (k : ℕ) : q75 k = q75 (k % 8) := by
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_lhs => rw [hdiv]
  generalize k / 8 = q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 8 * (q + 1) + k % 8 = (8 * q + k % 8) + 8 := by ring
    rw [heq, triSeq_add_period, ih]

-- 4. Self-preserving interior strip
def q72 : Bool :=
  let c := cfg 31
  (List.range (5 + 1)).all (fun idx =>
    (List.range (2 * idx + 1)).all (fun iy =>
      q57 c.2 31 c.1 ((31 : ℤ) - idx) ((iy : ℤ) - idx) ==
        q70 tri0 idx ((iy : ℤ) - idx))) &&
  (List.range (55)).all (fun ix =>
    q57 c.2 31 c.1 ((ix : ℤ) - 27) 0 == true)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q13 : q72 = true := by decide

lemma triMatch_t0 : q53 31 tri0 := by
  have hc := q13
  unfold q72 at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  intro dx y h
  rw [q11 31]
  have h1 := hc.1 dx.toNat (by omega) (y + dx).toNat (by omega)
  have edx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have ey : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  rw [edx, ey] at h1
  exact h1

lemma q14 (k : ℕ) : q53 (31 + k) (q75 k) := by
  induction k with
  | zero => simpa [q75] using triMatch_t0
  | succ k ih =>
    have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
    rw [heq]
    exact triMatch_step (31 + k) (by omega) (q75 k) ih

lemma xaxis_triple_stay (t : ℕ) (x : ℤ)
    (hl : state t (x - 1) 0 = true) (hc : state t x 0 = true) (hr : state t (x + 1) 0 = true) :
    state (t + 1) x 0 = true := by
  change step (state t) x 0 = true
  unfold step
  have hd : state t x (0 - 1) = state t x 1 := by
    have : (0 : ℤ) - 1 = -(1 : ℤ) := by omega
    rw [this, state_neg_y]
  have hu : (0 : ℤ) + 1 = 1 := by omega
  rw [hc, hl, hr, hd, hu]
  cases state t x 1 <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma tri_feed_y0 : ∀ r ∈ List.range 8,
    q70 (q75 r) 4 0 = true ∧ q70 (q75 r) 5 0 = true := by decide

lemma strip_hold (t : ℕ) (ht : 31 ≤ t) :
    ∀ x : ℤ, |x| ≤ (t : ℤ) - 4 → state t x 0 = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 31 + k := ⟨t - 31, by omega⟩
  induction k with
  | zero =>
    have hc := q13
    unfold q72 at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    intro x hx
    rw [Nat.add_zero, q11 31]
    have hix : (x + 27).toNat < 55 := by
      cases abs_cases x <;> omega
    have h2 := hc.2 (x + 27).toNat hix
    have ex : (((x + 27).toNat : ℕ) : ℤ) - 27 = x := by
      cases abs_cases x <;> omega
    rw [ex] at h2
    exact h2
  | succ k ih =>
    intro x hx
    have ihk := ih (by omega)
    by_cases hin : |x| ≤ ((31 + k : ℕ) : ℤ) - 4 - 1
    · have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
      rw [heq]
      apply xaxis_triple_stay (31 + k) x
      · exact ihk (x - 1) (by cases abs_cases x <;> cases abs_cases (x - 1) <;> omega)
      · exact ihk x (by omega)
      · exact ihk (x + 1) (by cases abs_cases x <;> cases abs_cases (x + 1) <;> omega)
    · have hwlog : ∀ u : ℤ, 0 ≤ u →
          (u = ((31 + (k + 1) : ℕ) : ℤ) - 5 ∨ u = ((31 + (k + 1) : ℕ) : ℤ) - 4) →
          state (31 + (k + 1)) u 0 = true := by
        intro u _ hcases
        have hm := q14 (k + 1)
        rw [q21] at hm
        have hf := tri_feed_y0 ((k + 1) % 8) (by rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
        rcases hcases with rfl | rfl
        · rw [hm 5 0 (by omega)]; exact hf.2
        · rw [hm 4 0 (by omega)]; exact hf.1
      by_cases hnn : 0 ≤ x
      · exact hwlog x hnn (by rw [abs_of_nonneg hnn] at hx hin; omega)
      · rw [← q16 (31 + (k + 1)) x 0]
        exact hwlog (-x) (by omega) (by cases abs_cases x <;> omega)

-- 5. Left-to-origin reading: decomposition, recurrence, and generating function
def q73 (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 4, ((q70 (q75 r) (i : ℤ) 0).toNat : ℤ) * 10 ^ (3 - i)

def G (k : ℕ) : ℤ := ∑ x ∈ Finset.range k, (10 : ℤ) ^ x

lemma G_succ (k : ℕ) : G (k + 1) = G k + 10 ^ k := by
  unfold G; rw [Finset.sum_range_succ]

lemma q54 (n : ℕ) (hn : 31 ≤ n) :
    (a n : ℤ) = 10 ^ (n - 3) * q73 ((n - 31) % 8) + G (n - 3) := by
  unfold a
  push_cast
  have hsplit : n + 1 = 4 + (n - 3) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hm := q14 (n - 31)
  have htn : 31 + (n - 31) = n := by omega
  rw [htn, q21] at hm
  congr 1
  · unfold q73
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hx : ((i : ℕ) : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) := by ring
    rw [hx, q16, hm (i : ℤ) 0 (by omega)]
    have hp : (10 : ℤ) ^ (n - i) = 10 ^ (n - 3) * 10 ^ (3 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; ring
  · unfold G
    rw [← Finset.sum_range_reflect (fun x => (10 : ℤ) ^ x) (n - 3)]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    have hs : state n (((4 + x : ℕ) : ℤ) - (n : ℤ)) 0 = true := by
      apply strip_hold n hn
      rw [abs_of_nonpos (by omega)]
      omega
    rw [hs]
    have he : n - (4 + x) = n - 3 - 1 - x := by omega
    rw [he]
    simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma tail_periodic : ∀ r0 ∈ List.range 8,
    1000 * q73 ((r0 + 3) % 8) - 100 * q73 ((r0 + 2) % 8) -
      1000 * q73 ((r0 + 1) % 8) - (-100) * q73 r0 +
      (111 - 11 - 100) = 0 := by decide

lemma rec_big (m : ℕ) :
    (a (m + 34) : ℤ) = a (m + 34 - 1) + 100 * a (m + 34 - 2) - 100 * a (m + 34 - 3) := by
  rw [q54 (m + 34) (by omega), q54 (m + 34 - 1) (by omega),
    q54 (m + 34 - 2) (by omega), q54 (m + 34 - 3) (by omega)]
  have e0 : (m + 34 - 31) % 8 = (m % 8 + 3) % 8 := by omega
  have e1 : (m + 34 - 1 - 31) % 8 = (m % 8 + 2) % 8 := by omega
  have e2 : (m + 34 - 2 - 31) % 8 = (m % 8 + 1) % 8 := by omega
  have e3 : (m + 34 - 3 - 31) % 8 = m % 8 := by omega
  have p3 : m + 34 - 3 - 3 = m + 28 := by omega
  have p1 : m + 34 - 1 - 3 = m + 30 := by omega
  have p2 : m + 34 - 2 - 3 = m + 29 := by omega
  have p0 : m + 34 - 3 = m + 31 := by omega
  rw [e0, e1, e2, e3, p3, p1, p2, p0]
  have hr_lt : m % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp := tail_periodic (m % 8) (by rw [List.mem_range]; exact hr_lt)
  generalize m % 8 = r at hp ⊢
  generalize q73 = tv at hp ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = m + 28 := ⟨_, rfl⟩
  rw [show m + 31 = q + 1 + 1 + 1 by omega, show m + 30 = q + 1 + 1 by omega,
    show m + 29 = q + 1 by omega, show m + 28 = q by omega]
  simp only [G_succ, pow_succ]
  generalize G q = g
  generalize (10 : ℤ) ^ q = P
  linear_combination P * hp

lemma q24 (n : ℕ) (hn : 26 < n) :
    (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3) := by
  by_cases hbig : 34 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 34 := ⟨n - 34, by omega⟩
    exact rec_big m
  · interval_cases n <;> norm_num [q60, q61, q62, q63, q64, q65, q66, q67, q68, q69, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52]

lemma gf_claim :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (10 * X - 1) * (10 * X + 1)) =
      -1100 * X ^ 26 + 1000 * X ^ 25 + 11 * X ^ 24 - 10 * X ^ 23 - 110900 * X ^ 12 + 101000 * X ^ 11 + 10009 * X ^ 10 - 10 * X ^ 9 - 89 * X ^ 8 - 10 * X ^ 7 + 100 * X ^ 6 + 9 * X ^ 4 + 90 * X ^ 3 - 89 * X ^ 2 - X + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hring : s * ((X - 1) * (10 * X - 1) * (10 * X + 1)) =
      C (1 : ℤ) * (s * X ^ 0) + C (-1 : ℤ) * (s * X ^ 1) + C (-100 : ℤ) * (s * X ^ 2) + C (100 : ℤ) * (s * X ^ 3) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  have hrhs : (-1100 * X ^ 26 + 1000 * X ^ 25 + 11 * X ^ 24 - 10 * X ^ 23 - 110900 * X ^ 12 + 101000 * X ^ 11 + 10009 * X ^ 10 - 10 * X ^ 9 - 89 * X ^ 8 - 10 * X ^ 7 + 100 * X ^ 6 + 9 * X ^ 4 + 90 * X ^ 3 - 89 * X ^ 2 - X + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (-1 : ℤ) * X ^ 1 + C (-89 : ℤ) * X ^ 2 + C (90 : ℤ) * X ^ 3 + C (9 : ℤ) * X ^ 4 + C (100 : ℤ) * X ^ 6 + C (-10 : ℤ) * X ^ 7 + C (-89 : ℤ) * X ^ 8 + C (-10 : ℤ) * X ^ 9 + C (10009 : ℤ) * X ^ 10 + C (101000 : ℤ) * X ^ 11 + C (-110900 : ℤ) * X ^ 12 + C (-10 : ℤ) * X ^ 23 + C (11 : ℤ) * X ^ 24 + C (1000 : ℤ) * X ^ 25 + C (-1100 : ℤ) * X ^ 26 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hrhs]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
  by_cases hn : n ≤ 26
  · interval_cases n <;> norm_num [q60, q61, q62, q63, q64, q65, q66, q67, q68, q69, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52]
  · have hrec := q24 n (by omega)
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 23 by omega, show n ≠ 24 by omega, show n ≠ 25 by omega, show n ≠ 26 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]
    linarith

end StripProof_S_oeis_a283400


lemma q55 : (∀ n : ℕ, 26 < n → (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (10 * X - 1) * (10 * X + 1)) = -1100 * X ^ 26 + 1000 * X ^ 25 + 11 * X ^ 24 - 10 * X ^ 23 - 110900 * X ^ 12 + 101000 * X ^ 11 + 10009 * X ^ 10 - 10 * X ^ 9 - 89 * X ^ 8 - 10 * X ^ 7 + 100 * X ^ 6 + 9 * X ^ 4 + 90 * X ^ 3 - 89 * X ^ 2 - X + 1 :=
  ⟨q24, gf_claim⟩

lemma cell_bridge (n : ℕ) (x y : ℤ) : OMA.S_oeis_a283400.cell 633 n x y = state n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_oeis_a283400.cell, state, step, ih]
    congr 1
    omega

lemma q15 (n : ℕ) : OMA.S_oeis_a283400.a n = (a n : ℤ) := by
  unfold OMA.S_oeis_a283400.a a
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [cell_bridge]
  split <;> rename_i h
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

lemma q22 (f : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk f) =
      PowerSeries.mk (fun n => (f n : ℚ)) := by
  ext n
  simp
end Adapt283400

open Adapt283400 (q15 q22 q55)

theorem OMA.solution : type_of% @OMA.S_oeis_a283400.main := by
  simp only [q15]
  obtain ⟨hrec, hgf⟩ := q55
  refine ⟨?_ , ?_ ⟩
  · intro n hn
    exact_mod_cast hrec n (by omega)
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
    simpa only [map_mul, map_one, map_add, map_sub, map_pow, map_neg, map_ofNat, PowerSeries.map_X, q22, Int.cast_natCast] using h
