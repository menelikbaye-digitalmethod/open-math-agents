import OMAStatements.S_mo_510810

namespace OMA.Mo510810

open S_mo_510810

def bump (m b c : ℕ) : ℕ := if marked m b c then 0 else 1

def advance (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.2.1, s.2.2, (s.1 + bump m s.2.1 s.2.2) % m)

def Bounded (m : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  s.1 < m ∧ s.2.1 < m ∧ s.2.2 < m

def castState (m : ℕ) (s : ℕ × ℕ × ℕ) : ZMod m × ZMod m × ZMod m :=
  (s.1, s.2.1, s.2.2)

theorem advance_bounded {m : ℕ} {s : ℕ × ℕ × ℕ} (hs : Bounded m s) :
    Bounded m (advance m s) :=
  ⟨hs.2.1, hs.2.2, Nat.mod_lt _ (Nat.zero_lt_of_lt hs.1)⟩

theorem cast_advance {m : ℕ} [NeZero m] {s : ℕ × ℕ × ℕ} (hs : Bounded m s) :
    castState m (advance m s) = step m (castState m s) := by
  rcases s with ⟨a, b, c⟩
  rcases hs with ⟨ha, hb, hc⟩
  change a < m at ha
  change b < m at hb
  change c < m at hc
  simp only [advance, castState, ZMod.natCast_mod, Nat.cast_add, step, ZMod.val_natCast,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
  by_cases h : marked m b c <;> simp [bump, h]

theorem advance_iter_bounded {m : ℕ} {s : ℕ × ℕ × ℕ} (hs : Bounded m s) (k : ℕ) :
    Bounded m ((advance m)^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact advance_bounded ih

theorem cast_iterate {m : ℕ} [NeZero m] {s : ℕ × ℕ × ℕ} (hs : Bounded m s) (k : ℕ) :
    castState m ((advance m)^[k] s) = (step m)^[k] (castState m s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      cast_advance (advance_iter_bounded hs k), ih]

-- The appended coordinate recovers the dropped coordinate.
theorem step_injective (m : ℕ) : Function.Injective (step m) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have hbc : (b, c) = (b', c') := by
    simpa [step, apply_ite (fun (v : ZMod m × ZMod m × ZMod m) => (v.1, v.2.1))]
      using congrArg (fun (v : ZMod m × ZMod m × ZMod m) => (v.1, v.2.1)) h
  obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
  subst b'
  subst c'
  by_cases hm : marked m b.val c.val <;> simpa [step, hm] using h

theorem bump_even_zero {h b c : ℕ} (hb : b < 2 * h) (hc : c < 2 * h) :
    bump (2 * h) b c = 0 ↔ (b < h ∧ h ≤ c) ∨ (h < b ∧ b + c + 1 = 2 * h) := by
  have d : (2 * h) / 2 = h := by omega
  have r : (2 * h) % 2 ≠ 1 := by omega
  unfold bump marked
  simp only [d, r, false_and, if_false, hb, hc, and_true, true_and]
  split <;> rename_i H <;> simp_all <;> omega

theorem bump_odd_zero {h b c : ℕ} (hb : b < 2 * h + 1) (hc : c < 2 * h + 1) :
    bump (2 * h + 1) b c = 0 ↔
      ¬ (b = 0 ∧ c = h) ∧
        ((b = 2 * h ∧ c = h) ∨ (b < h ∧ h ≤ c) ∨ (h < b ∧ b + c = 2 * h)) := by
  have d : (2 * h + 1) / 2 = h := by omega
  have r : (2 * h + 1) % 2 = 1 := by omega
  unfold bump marked
  simp only [d, r, true_and, hb, hc, and_true]
  split <;> rename_i H
  · simp [H]
  · split <;> rename_i G
    · simp_all <;> omega
    · split <;> rename_i J <;> simp_all <;> omega

theorem bump_eq_one_iff (m b c : ℕ) : bump m b c = 1 ↔ ¬ bump m b c = 0 := by
  unfold bump
  split <;> simp

theorem bump_even_one {h b c : ℕ} (hb : b < 2 * h) (hc : c < 2 * h) :
    bump (2 * h) b c = 1 ↔ ¬ ((b < h ∧ h ≤ c) ∨ (h < b ∧ b + c + 1 = 2 * h)) :=
  (bump_eq_one_iff _ _ _).trans (not_congr (bump_even_zero hb hc))

theorem bump_odd_one {h b c : ℕ} (hb : b < 2 * h + 1) (hc : c < 2 * h + 1) :
    bump (2 * h + 1) b c = 1 ↔ ¬ (¬ (b = 0 ∧ c = h) ∧
        ((b = 2 * h ∧ c = h) ∨ (b < h ∧ h ≤ c) ∨ (h < b ∧ b + c = 2 * h))) :=
  (bump_eq_one_iff _ _ _).trans (not_congr (bump_odd_zero hb hc))

def Reach (m : ℕ) (s t : ℕ × ℕ × ℕ) : Prop :=
  ∃ k : ℕ, (advance m)^[k] s = t

theorem Reach.refl (m : ℕ) (s : ℕ × ℕ × ℕ) : Reach m s s := ⟨0, rfl⟩

theorem Reach.trans {m : ℕ} {r s t : ℕ × ℕ × ℕ} (h₁ : Reach m r s) (h₂ : Reach m s t) :
    Reach m r t := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨l, hl⟩ := h₂
  exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

theorem reach_step {m a b c d : ℕ} (hd : bump m b c = d) (h : a + d < m) :
    Reach m (a, b, c) (b, c, a + d) :=
  ⟨1, by simp [advance, hd, Nat.mod_eq_of_lt h]⟩

theorem reach_drop {m a b c : ℕ} (hd : bump m b c = 1) (h : a + 1 = m) :
    Reach m (a, b, c) (b, c, 0) :=
  ⟨1, by simp [advance, hd, h]⟩

theorem reach_blocks {m a b c u v w k : ℕ}
    (cert : ∀ i < k,
      let A := a + i * u
      let B := b + i * v
      let C := c + i * w
      bump m B C = u ∧ A + u < m ∧
      bump m C (A + u) = v ∧ B + v < m ∧
      bump m (A + u) (B + v) = w ∧ C + w < m) :
    Reach m (a, b, c) (a + k * u, b + k * v, c + k * w) := by
  induction k with
  | zero => simpa using Reach.refl m (a, b, c)
  | succ k ih =>
    obtain ⟨hu, hau, hv, hbv, hw, hcw⟩ := cert k (Nat.lt_succ_self _)
    exact (ih (fun i hi => cert i (Nat.lt_succ_of_lt hi))).trans
      ((reach_step hu hau).trans ((reach_step hv hbv).trans
        (by simpa [Nat.succ_mul, add_assoc] using reach_step hw hcw)))



/- A drop is an increment that sends the first coordinate from m-1 to zero. Between drops the sum increases at every increment. Three consecutive rotations would require a triangle of marked pairs. -/

def readState {m : ℕ} (s : ZMod m × ZMod m × ZMod m) : ℕ × ℕ × ℕ :=
  (s.1.val, s.2.1.val, s.2.2.val)

theorem read_castState {m : ℕ} [NeZero m] {s : ℕ × ℕ × ℕ} (hs : Bounded m s) :
    readState (castState m s) = s := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨ha, hb, hc⟩ := hs
  simpa [readState, castState, ZMod.val_natCast, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem readState_bounded {m : ℕ} [NeZero m] (s : ZMod m × ZMod m × ZMod m) :
    Bounded m (readState s) :=
  ⟨ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩

theorem cast_readState {m : ℕ} [NeZero m] (s : ZMod m × ZMod m × ZMod m) :
    castState m (readState s) = s := by
  obtain ⟨a, b, c⟩ := s
  simp [castState, readState, ZMod.natCast_zmod_val]

theorem Reach.symm {m : ℕ} [NeZero m] {s t : ℕ × ℕ × ℕ}
    (hs : Bounded m s) (ht : Bounded m t) (hst : Reach m s t) :
    Reach m t s := by
  obtain ⟨k, hk⟩ := hst
  let start := castState m s
  let period := Function.minimalPeriod (step m) start
  have hp : 0 < period := Function.minimalPeriod_pos_of_mem_periodicPts
    ((step_injective m).mem_periodicPts start)
  let r := k % period
  have hr : r < period := Nat.mod_lt _ hp
  have hv : (step m)^[r] start = castState m t := by
    change (step m)^[k % Function.minimalPeriod (step m) start] start = _
    rw [Function.iterate_mod_minimalPeriod_eq, ← cast_iterate hs, hk]
  refine ⟨period - r, ?_⟩
  have hu : castState m ((advance m)^[period - r] t) = castState m s := by
    rw [cast_iterate ht, ← hv, ← Function.iterate_add_apply, Nat.sub_add_cancel hr.le]
    exact Function.iterate_minimalPeriod
  have hr' := congrArg readState hu
  rw [read_castState (advance_iter_bounded ht _), read_castState hs] at hr'
  exact hr'

def NoMarkedTriangle (m : ℕ) : Prop :=
  ∀ a b c : ℕ, a < m → b < m → c < m →
    bump m b c = 1 ∨ bump m c a = 1 ∨ bump m a b = 1

theorem no_marked_triangle_even (h : ℕ) : NoMarkedTriangle (2 * h) := by
  intro a b c ha hb hc
  rw [bump_even_one hb hc, bump_even_one hc ha, bump_even_one ha hb]
  omega

theorem no_marked_triangle_odd (h : ℕ) (hh : 0 < h) : NoMarkedTriangle (2 * h + 1) := by
  intro a b c ha hb hc
  rw [bump_odd_one hb hc, bump_odd_one hc ha, bump_odd_one ha hb]
  omega

theorem bump_zero_of_ne_one {m b c : ℕ} (hu : bump m b c ≠ 1) : bump m b c = 0 := by
  by_contra hh
  exact hu ((bump_eq_one_iff m b c).2 hh)

def height (s : ℕ × ℕ × ℕ) : ℕ := s.1 + s.2.1 + s.2.2

theorem reach_next_bump {m : ℕ} (hm : NoMarkedTriangle m) {s : ℕ × ℕ × ℕ}
    (hs : Bounded m s) :
    ∃ a b c : ℕ, a < m ∧ b < m ∧ c < m ∧ bump m b c = 1 ∧
      a + b + c = height s ∧ Reach m s (a,b,c) := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨ha,hb,hc⟩ := hs
  change a < m at ha
  change b < m at hb
  change c < m at hc
  rcases hm a b c ha hb hc with H | H | H
  · exact ⟨a,b,c,ha,hb,hc,H,rfl,Reach.refl _ _⟩
  · by_cases J : bump m b c = 1
    · exact ⟨a,b,c,ha,hb,hc,J,rfl,Reach.refl _ _⟩
    · have r : Reach m (a,b,c) (b,c,a) := by
        simpa only [Nat.add_zero] using reach_step (bump_zero_of_ne_one J) (d := 0)
          (a := a) (by simpa only [Nat.add_zero] using ha)
      exact ⟨b,c,a,hb,hc,ha,H,by simp [height]; omega,r⟩
  · by_cases J : bump m b c = 1
    · exact ⟨a,b,c,ha,hb,hc,J,rfl,Reach.refl _ _⟩
    · have r : Reach m (a,b,c) (b,c,a) := by
        simpa only [Nat.add_zero] using reach_step (bump_zero_of_ne_one J) (d := 0)
          (a := a) (by simpa only [Nat.add_zero] using ha)
      by_cases K : bump m c a = 1
      · exact ⟨b,c,a,hb,hc,ha,K,by simp [height]; omega,r⟩
      · have t : Reach m (b,c,a) (c,a,b) := by
          simpa only [Nat.add_zero] using reach_step (bump_zero_of_ne_one K) (d := 0)
            (a := b) (by simpa only [Nat.add_zero] using hb)
        exact ⟨c,a,b,hc,ha,hb,H,by simp [height]; omega,r.trans t⟩

theorem reach_post_drop {m : ℕ} (hm : NoMarkedTriangle m) {s : ℕ × ℕ × ℕ}
    (hs : Bounded m s) :
    ∃ p q : ℕ, p < m ∧ q < m ∧ bump m p q = 1 ∧ Reach m s (p,q,0) := by
  suffices ∀ d s, Bounded m s → 3 * m - height s = d →
      ∃ p q : ℕ, p < m ∧ q < m ∧ bump m p q = 1 ∧ Reach m s (p,q,0) from
    this (3 * m - height s) s hs rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s hs hd
    obtain ⟨a,b,c,ha,hb,hc,hu,he,hr⟩ := reach_next_bump hm hs
    by_cases H : a + 1 = m
    · exact ⟨b,c,hb,hc,hu,hr.trans (reach_drop hu H)⟩
    · have hak : a + 1 < m := by omega
      have bh : Bounded m (b,c,a+1) := ⟨hb,hc,hak⟩
      have small : 3 * m - height (b,c,a+1) < d := by
        simp only [height, Prod.fst, Prod.snd]
        omega
      obtain ⟨p,q,hp,hq,hu',hr'⟩ := ih _ small _ bh rfl
      exact ⟨p,q,hp,hq,hu',hr.trans ((reach_step hu hak).trans hr')⟩

/- The first two tables give the next post-drop pair. The last two tables give the next such pair with both entries below h. -/

def evenReturn (h p q : ℕ) : ℕ × ℕ :=
  let n := 2 * h - 1
  if p < h then
    if p = 0 ∧ q = 0 then (n, n)
    else if q = p + 1 then (n - q, n - q)
    else if p < q then (n - p, n + 1 - q)
    else if p = q then (n - p, n + 1 - p)
    else if p = h - 1 then (q, h - 1)
    else (n - p - 1, n - q)
  else if p = n then
    if q = n then (n, 1) else (q, 0)
  else
    let k := n - p
    if q < h then (q, k - if q < k then 1 else 0)
    else (q, k + if h < q ∧ n - q ≤ k then 1 else 0)

def oddReturn (h p q : ℕ) : ℕ × ℕ :=
  let n := 2 * h
  if p < h then
    if q = h then (h, n - 1)
    else if p = 0 ∧ q = 0 then (n, n)
    else if p = h - 1 then
      if q = h - 1 then (h + 1, h + 1) else (h, n - q - 2)
    else if q = h - 1 then
      if p = 0 then (h + 1, n) else (n + 1 - p, h + 2)
    else if q = 0 then (n - p, n)
    else if q = p + 1 then (n - q, n - q)
    else if p < q then (n - p, n + 1 - q)
    else (n - p - 1, n - q)
  else if p = n then
    if q = n then (n, 1) else (q, 0)
  else
    let k := n - p
    if q < h then (q, k - if q < k then 1 else 0)
    else if q = h then (h, k - 1)
    else if p = h then
      if q = n then (0, h) else (q + 1, h + 1)
    else if q = n ∧ p = h + 1 then (h, n)
    else (q, k + if n - q ≤ k then 1 else 0)

def evenLow (h p q : ℕ) : ℕ × ℕ :=
  let n := h - 1
  if p = n then
    if q < n then (q, n) else (n - 1, n - 1)
  else if q < p then
    if p = n - 1 then (q, n - 1) else (p + 2, q)
  else if q = p then
    if p = 0 then (1, 0) else (p + 1, p - 1)
  else if q = p + 1 then
    if p = n - 1 then (n, n) else (p + 2, q)
  else (p, q - 2)

def oddLow (h p q : ℕ) : ℕ × ℕ :=
  let n := h - 1
  if p = n then
    if q < n - 1 then (q + 1, n - 1)
    else if q = n - 1 then (n, n) else (n - 1, n)
  else if q = 0 then (p + 1, 0)
  else if p = n - 1 then
    if q < n then (q - 1, n) else (n - 2, n - 2)
  else if q = n then
    if p = 0 then (0, n - 1) else (p - 1, n - 2)
  else if q ≤ p + 1 then (p + 2, q)
  else (p, q - 2)

/- Even-modulus paths. Each block repeats three prescribed feedback bits and thus translates the three entries by the corresponding bits. The final step wraps to zero. -/

theorem er_LLLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : q < p)
    (h4 : p + 2 < h)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (2 * h - (p + 2), 2 * h - (q + 1)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (p + 1)) * 1
  let b1 := q + (h - (p + 1)) * 1
  let c1 := 0 + (h - (p + 1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (p - (q)) * 1
  let b2 := b1 + (p - (q)) * 0
  let c2 := c1 + (p - (q)) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 1
  let b3 := b2 + (1) * 0
  let c3 := c2 + (1) * 0
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (q + 1) * 1
  let b4 := b3 + (q + 1) * 0
  let c4 := c3 + (q + 1) * 1
  have walk3 : Reach (2 * h) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (p + 1 - (q)) * 0
  let b5 := b4 + (p + 1 - (q)) * 1
  let c5 := c4 + (p + 1 - (q)) * 1
  have walk4 : Reach (2 * h) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (p + 1 - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a6 := a5 + (h - (p + 2)) * 1
  let b6 := b5 + (h - (p + 2)) * 1
  let c6 := c5 + (h - (p + 2)) * 1
  have walk5 : Reach (2 * h) (a5, b5, c5) (a6, b6, c6) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (p + 2)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk6 : Reach (2 * h) (a6, b6, c6) (b6, c6, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b6 = 2 * h - (p + 2) := by omega
  have eb : c6 = 2 * h - (q + 1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem er_LLLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : q < p)
    (h4 : ¬ (p + 2 < h))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (h, h + p + 1 - (q)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 1
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (p - (q)) * 1
  let b2 := b1 + (p - (q)) * 0
  let c2 := c1 + (p - (q)) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 1
  let b3 := b2 + (1) * 0
  let c3 := c2 + (1) * 0
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (q + 1) * 1
  let b4 := b3 + (q + 1) * 0
  let c4 := c3 + (q + 1) * 1
  have walk3 : Reach (2 * h) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (p + 1 - (q)) * 0
  let b5 := b4 + (p + 1 - (q)) * 1
  let c5 := c4 + (p + 1 - (q)) * 1
  have walk4 : Reach (2 * h) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (p + 1 - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk5 : Reach (2 * h) (a5, b5, c5) (b5, c5, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b5 = h := by omega
  have eb : c5 = h + p + 1 - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5)))))

theorem er_LLRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : p + 1 < q)
    (h5 : q + 1 < h)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (2 * h - (p + 1), 2 * h - (q)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (q + 1)) * 1
  let b1 := q + (h - (q + 1)) * 1
  let c1 := 0 + (h - (q + 1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q - (p)) * 1
  let b2 := b1 + (q - (p)) * 1
  let c2 := c1 + (q - (p)) * 0
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (p + 1) * 1
  let b3 := b2 + (p + 1) * 0
  let c3 := c2 + (p + 1) * 1
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 0
  let b4 := b3 + (1) * 0
  let c4 := c3 + (1) * 1
  have walk3 : Reach (2 * h) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (q - (p + 1)) * 1
  let b5 := b4 + (q - (p + 1)) * 0
  let c5 := c4 + (q - (p + 1)) * 1
  have walk4 : Reach (2 * h) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a6 := a5 + (h - (q)) * 1
  let b6 := b5 + (h - (q)) * 1
  let c6 := c5 + (h - (q)) * 1
  have walk5 : Reach (2 * h) (a5, b5, c5) (a6, b6, c6) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk6 : Reach (2 * h) (a6, b6, c6) (b6, c6, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b6 = 2 * h - (p + 1) := by omega
  have eb : c6 = 2 * h - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem er_LLRLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : p + 1 < q)
    (h5 : ¬ (q + 1 < h))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (h + q - (p), h + 1) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (q - (p)) * 1
  let b1 := q + (q - (p)) * 1
  let c1 := 0 + (q - (p)) * 0
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (p + 1) * 1
  let b2 := b1 + (p + 1) * 0
  let c2 := c1 + (p + 1) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 0
  let b3 := b2 + (1) * 0
  let c3 := c2 + (1) * 1
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (q - (p + 1)) * 1
  let b4 := b3 + (q - (p + 1)) * 0
  let c4 := c3 + (q - (p + 1)) * 1
  have walk3 : Reach (2 * h) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (1) * 1
  let b5 := b4 + (1) * 1
  let c5 := c4 + (1) * 1
  have walk4 : Reach (2 * h) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk5 : Reach (2 * h) (a5, b5, c5) (b5, c5, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b5 = h + q - (p) := by omega
  have eb : c5 = h + 1 := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5)))))

theorem er_LLRRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : p < q)
    (h6 : q + 1 < h)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (2 * h - (q + 1), 2 * h - (q + 1)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (q + 1)) * 1
  let b1 := q + (h - (q + 1)) * 1
  let c1 := 0 + (h - (q + 1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q + 1) * 1
  let b3 := b2 + (q + 1) * 0
  let c3 := c2 + (q + 1) * 1
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (h - (q + 1)) * 1
  let b4 := b3 + (h - (q + 1)) * 1
  let c4 := c3 + (h - (q + 1)) * 1
  have walk3 : Reach (2 * h) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk4 : Reach (2 * h) (a4, b4, c4) (b4, c4, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b4 = 2 * h - (q + 1) := by omega
  have eb : c4 = 2 * h - (q + 1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4))))

theorem er_LLRRLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : p < q)
    (h6 : ¬ (q + 1 < h))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (h, h) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 1
  let c1 := 0 + (1) * 0
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (h) * 1
  let b2 := b1 + (h) * 0
  let c2 := c1 + (h) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (h))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = h := by omega
  have eb : c2 = h := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem er_LLRRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : ¬ (p < q))
    (h6 : 0 < q)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (2 * h - (q + 1), 2 * h - (q)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (q + 1)) * 1
  let b1 := q + (h - (q + 1)) * 1
  let c1 := 0 + (h - (q + 1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q + 1) * 1
  let b2 := b1 + (q + 1) * 0
  let c2 := c1 + (q + 1) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 0
  let b3 := b2 + (1) * 1
  let c3 := c2 + (1) * 1
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (h - (q + 1)) * 1
  let b4 := b3 + (h - (q + 1)) * 1
  let c4 := c3 + (h - (q + 1)) * 1
  have walk3 : Reach (2 * h) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk4 : Reach (2 * h) (a4, b4, c4) (b4, c4, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b4 = 2 * h - (q + 1) := by omega
  have eb : c4 = 2 * h - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4))))

theorem er_LLRRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : ¬ (p < q))
    (h6 : ¬ (0 < q))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (2 * h - (1), 2 * h - (1)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (1)) * 1
  let b1 := q + (h - (1)) * 1
  let c1 := 0 + (h - (1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 0
  let b3 := b2 + (1) * 1
  let c3 := c2 + (1) * 1
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (h - (2)) * 1
  let b4 := b3 + (h - (2)) * 1
  let c4 := c3 + (h - (2)) * 1
  have walk3 : Reach (2 * h) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (2)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk4 : Reach (2 * h) (a4, b4, c4) (b4, c4, a4 + 1) := by
    apply reach_step
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have walk5 : Reach (2 * h) (b4, c4, a4 + 1) (c4, a4 + 1, b4 + 1) := by
    apply reach_step
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have walk6 : Reach (2 * h) (c4, a4 + 1, b4 + 1) (a4 + 1, b4 + 1, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : a4 + 1 = 2 * h - (1) := by omega
  have eb : b4 + 1 = 2 * h - (1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem er_LRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : 0 < q)
    (h4 : p + q + 2 < 2 * h)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, 2 * h - (p + 2)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (p + q + 2)) * 1
  let b1 := q + (2 * h - (p + q + 2)) * 0
  let c1 := 0 + (2 * h - (p + q + 2)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (p + q + 2)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q) * 1
  let b3 := b2 + (q) * 0
  let c3 := c2 + (q) * 1
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk3 : Reach (2 * h) (a3, b3, c3) (b3, c3, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b3 = q := by omega
  have eb : c3 = 2 * h - (p + 2) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem er_LRLRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : 0 < q)
    (h4 : ¬ (p + q + 2 < 2 * h))
    (h5 : q < p)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, q) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 0
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q) * 1
  let b2 := b1 + (q) * 0
  let c2 := c1 + (q) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = q := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem er_LRLRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : 0 < q)
    (h4 : ¬ (p + q + 2 < 2 * h))
    (h5 : ¬ (q < p))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (h, h + 1) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h) * 1
  let b1 := q + (h) * 0
  let c1 := 0 + (h) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (h))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 0
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = h := by omega
  have eb : c2 = h + 1 := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem er_LRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : ¬ (0 < q))
    (h4 : p + 2 < 2 * h)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (0, 2 * h - (p + 2)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (p + 2)) * 1
  let b1 := q + (2 * h - (p + 2)) * 0
  let c1 := 0 + (2 * h - (p + 2)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (p + 2)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = 0 := by omega
  have eb : c2 = 2 * h - (p + 2) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem er_LRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : ¬ (0 < q))
    (h4 : ¬ (p + 2 < 2 * h))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (0, 0) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 0
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = 0 := by omega
  have eb : c1 = 0 := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem er_RLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : p < q)
    (h3 : q + 1 < 2 * h)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, 2 * h - (p)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (q + 1)) * 1
  let b1 := q + (2 * h - (q + 1)) * 0
  let c1 := 0 + (2 * h - (q + 1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 0
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q - (p)) * 1
  let b3 := b2 + (q - (p)) * 0
  let c3 := c2 + (q - (p)) * 1
  have walk2 : Reach (2 * h) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk3 : Reach (2 * h) (a3, b3, c3) (b3, c3, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b3 = q := by omega
  have eb : c3 = 2 * h - (p) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem er_RLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : p < q)
    (h3 : ¬ (q + 1 < 2 * h))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, q + 1 - (p)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 0
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q - (p)) * 1
  let b2 := b1 + (q - (p)) * 0
  let c2 := c1 + (q - (p)) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = q + 1 - (p) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem er_RRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : p + 1 < 2 * h)
    (h4 : q < p)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, 2 * h - (p + 1)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (p + 1)) * 1
  let b1 := q + (2 * h - (p + 1)) * 0
  let c1 := 0 + (2 * h - (p + 1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = q := by omega
  have eb : c1 = 2 * h - (p + 1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem er_RRLRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : p + 1 < 2 * h)
    (h4 : ¬ (q < p))
    (h5 : h < q)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, 2 * h - (q)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (q + 1)) * 1
  let b1 := q + (2 * h - (q + 1)) * 0
  let c1 := 0 + (2 * h - (q + 1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 0
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = 2 * h - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem er_RRLRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : p + 1 < 2 * h)
    (h4 : ¬ (q < p))
    (h5 : ¬ (h < q))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, q - (1)) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (q - (1)) * 1
  let b1 := q + (q - (1)) * 0
  let c1 := 0 + (q - (1)) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = q := by omega
  have eb : c1 = q - (1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem er_RRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : ¬ (p + 1 < 2 * h))
    (h4 : q < p)
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, 0) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  have walk0 : Reach (2 * h) (p, q, 0) (q, 0, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : q = q := by omega
  have eb : 0 = 0 := by omega
  simpa only [ea, eb] using walk0

theorem er_RRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1)
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : ¬ (p + 1 < 2 * h))
    (h4 : ¬ (q < p))
    : Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  have hu' := (bump_even_one hp hq).mp hu
  have destination : evenReturn h p q = (q, 1) := by
    unfold evenReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 0
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_even_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = q := by omega
  have eb : c1 = 1 := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem reach_evenReturn {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : bump (2 * h) p q = 1) :
    Reach (2 * h) (p, q, 0) ((evenReturn h p q).1, (evenReturn h p q).2, 0) := by
  by_cases h1 : p + q + 1 < 2 * h
  · by_cases h2 : p + 1 < h
    · by_cases h3 : q < p
      · by_cases h4 : p + 2 < h
        · exact er_LLLL hh hp hq hu h1 h2 h3 h4
        · exact er_LLLR hh hp hq hu h1 h2 h3 h4
      · by_cases h4 : p + 1 < q
        · by_cases h5 : q + 1 < h
          · exact er_LLRLL hh hp hq hu h1 h2 h3 h4 h5
          · exact er_LLRLR hh hp hq hu h1 h2 h3 h4 h5
        · by_cases h5 : p < q
          · by_cases h6 : q + 1 < h
            · exact er_LLRRLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact er_LLRRLR hh hp hq hu h1 h2 h3 h4 h5 h6
          · by_cases h6 : 0 < q
            · exact er_LLRRRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact er_LLRRRR hh hp hq hu h1 h2 h3 h4 h5 h6
    · by_cases h3 : 0 < q
      · by_cases h4 : p + q + 2 < 2 * h
        · exact er_LRLL hh hp hq hu h1 h2 h3 h4
        · by_cases h5 : q < p
          · exact er_LRLRL hh hp hq hu h1 h2 h3 h4 h5
          · exact er_LRLRR hh hp hq hu h1 h2 h3 h4 h5
      · by_cases h4 : p + 2 < 2 * h
        · exact er_LRRL hh hp hq hu h1 h2 h3 h4
        · exact er_LRRR hh hp hq hu h1 h2 h3 h4
  · by_cases h2 : p < q
    · by_cases h3 : q + 1 < 2 * h
      · exact er_RLL hh hp hq hu h1 h2 h3
      · exact er_RLR hh hp hq hu h1 h2 h3
    · by_cases h3 : p + 1 < 2 * h
      · by_cases h4 : q < p
        · exact er_RRLL hh hp hq hu h1 h2 h3 h4
        · by_cases h5 : h < q
          · exact er_RRLRL hh hp hq hu h1 h2 h3 h4 h5
          · exact er_RRLRR hh hp hq hu h1 h2 h3 h4 h5
      · by_cases h4 : q < p
        · exact er_RRRL hh hp hq hu h1 h2 h3 h4
        · exact er_RRRR hh hp hq hu h1 h2 h3 h4

/- Odd-modulus paths, including the two modifications of the marking rule. -/

theorem or_LLLLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : h + 1 < p)
    (h5 : q < h)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 2 * h - (p)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (p)) * 1
  let b1 := q + (2 * h - (p)) * 0
  let c1 := 0 + (2 * h - (p)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = q := by omega
  have eb : c1 = 2 * h - (p) := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem or_LLLLRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : h + 1 < p)
    (h5 : ¬ (q < h))
    (h6 : h < q)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 2 * h - (p)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (p)) * 1
  let b1 := q + (2 * h - (p)) * 0
  let c1 := 0 + (2 * h - (p)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = q := by omega
  have eb : c1 = 2 * h - (p) := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem or_LLLLRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : h + 1 < p)
    (h5 : ¬ (q < h))
    (h6 : ¬ (h < q))
    (h7 : p + 1 < h + q)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 2 * q - (p + 1)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * q - (p + 1)) * 1
  let b1 := q + (2 * q - (p + 1)) * 0
  let c1 := 0 + (2 * q - (p + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * q - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = 2 * q - (p + 1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem or_LLLLRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : h + 1 < p)
    (h5 : ¬ (q < h))
    (h6 : ¬ (h < q))
    (h7 : ¬ (p + 1 < h + q))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 0) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = q := by omega
  have eb : c1 = 0 := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem or_LLLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : ¬ (h + 1 < p))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, q - (2)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (q - (2)) * 1
  let b1 := q + (q - (2)) * 0
  let c1 := 0 + (q - (2)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (2)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = q - (2) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem or_LLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : ¬ (p < 2 * h))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 0) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  have walk0 : Reach (2 * h + 1) (p, q, 0) (q, 0, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : q = q := by omega
  have eb : 0 = 0 := by omega
  simpa only [ea, eb] using walk0

theorem or_LRLLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : h < p)
    (h5 : q < 2 * h)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 2 * h + 1 - (p)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (q)) * 1
  let b1 := q + (2 * h - (q)) * 0
  let c1 := 0 + (2 * h - (q)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 0
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q - (p)) * 1
  let b3 := b2 + (q - (p)) * 0
  let c3 := c2 + (q - (p)) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (b3, c3, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b3 = q := by omega
  have eb : c3 = 2 * h + 1 - (p) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem or_LRLLRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : h < p)
    (h5 : ¬ (q < 2 * h))
    (h6 : h + 1 < p)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, q + 1 - (p)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 0
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q - (p)) * 1
  let b2 := b1 + (q - (p)) * 0
  let c2 := c1 + (q - (p)) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = q + 1 - (p) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem or_LRLLRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : h < p)
    (h5 : ¬ (q < 2 * h))
    (h6 : ¬ (h + 1 < p))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (h, q) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 0
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (h - (1)) * 1
  let b2 := b1 + (h - (1)) * 0
  let c2 := c1 + (h - (1)) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (h - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, a2 + 0) := by
    apply reach_step
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · omega
  have walk3 : Reach (2 * h + 1) (b2, c2, a2 + 0) (c2, a2 + 0, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : c2 = h := by omega
  have eb : a2 + 0 = q := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem or_LRLRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (h < p))
    (h5 : p + 1 < q)
    (h6 : q < h + p)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q + 1, p + 1) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * p - (q)) * 1
  let b1 := q + (2 * p - (q)) * 0
  let c1 := 0 + (2 * p - (q)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * p - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 0
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q - (p + 1)) * 1
  let b3 := b2 + (q - (p + 1)) * 0
  let c3 := c2 + (q - (p + 1)) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 1
  let b4 := b3 + (1) * 1
  let c4 := c3 + (1) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (b4, c4, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b4 = q + 1 := by omega
  have eb : c4 = p + 1 := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4))))

theorem or_LRLRLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (h < p))
    (h5 : p + 1 < q)
    (h6 : ¬ (q < h + p))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (0, p) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  have walk0 : Reach (2 * h + 1) (p, q, 0) (q, 0, p + 0) := by
    apply reach_step
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · omega
  have walk1 : Reach (2 * h + 1) (q, 0, p + 0) (0, p + 0, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : 0 = 0 := by omega
  have eb : p + 0 = p := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem or_LRLRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (h < p))
    (h5 : ¬ (p + 1 < q))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q + 1, q) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (p - (1)) * 1
  let b1 := q + (p - (1)) * 0
  let c1 := 0 + (p - (1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 0
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 1
  let b3 := b2 + (1) * 1
  let c3 := c2 + (1) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (b3, c3, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b3 = q + 1 := by omega
  have eb : c3 = q := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem or_LRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : q < 2 * h)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 2 * h + 1 - (q)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (q)) * 1
  let b1 := q + (2 * h - (q)) * 0
  let c1 := 0 + (2 * h - (q)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 0
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = 2 * h + 1 - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem or_LRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (q < 2 * h))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 1) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 0
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = q := by omega
  have eb : c1 = 1 := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem or_RLLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : p + 2 < q)
    (h4 : q + 1 < h)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (2 * h - (p), 2 * h + 1 - (q)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (q + 1)) * 1
  let b1 := q + (h - (q + 1)) * 1
  let c1 := 0 + (h - (q + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q - (p)) * 1
  let b2 := b1 + (q - (p)) * 1
  let c2 := c1 + (q - (p)) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (p + 2) * 1
  let b3 := b2 + (p + 2) * 0
  let c3 := c2 + (p + 2) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p + 2))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 0
  let b4 := b3 + (1) * 0
  let c4 := c3 + (1) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (q - (p + 2)) * 1
  let b5 := b4 + (q - (p + 2)) * 0
  let c5 := c4 + (q - (p + 2)) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p + 2)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a6 := a5 + (h + 1 - (q)) * 1
  let b6 := b5 + (h + 1 - (q)) * 1
  let c6 := c5 + (h + 1 - (q)) * 1
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (a6, b6, c6) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h + 1 - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk6 : Reach (2 * h + 1) (a6, b6, c6) (b6, c6, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b6 = 2 * h - (p) := by omega
  have eb : c6 = 2 * h + 1 - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem or_RLLRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : p + 2 < q)
    (h4 : ¬ (q + 1 < h))
    (h5 : 0 < p)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (2 * h + 1 - (p), h + 2) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (q - (p)) * 1
  let b1 := q + (q - (p)) * 1
  let c1 := 0 + (q - (p)) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (q - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (p) * 1
  let b3 := b2 + (p) * 0
  let c3 := c2 + (p) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 0
  let b4 := b3 + (1) * 0
  let c4 := c3 + (1) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (q - (p + 1)) * 1
  let b5 := b4 + (q - (p + 1)) * 0
  let c5 := c4 + (q - (p + 1)) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a6 := a5 + (2) * 1
  let b6 := b5 + (2) * 1
  let c6 := c5 + (2) * 1
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (a6, b6, c6) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (2))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk6 : Reach (2 * h + 1) (a6, b6, c6) (b6, c6, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b6 = 2 * h + 1 - (p) := by omega
  have eb : c6 = h + 2 := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem or_RLLRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : p + 2 < q)
    (h4 : ¬ (q + 1 < h))
    (h5 : ¬ (0 < p))
    (h6 : q < h)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (h + 1, 2 * h) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (q) * 1
  let b1 := q + (q) * 1
  let c1 := 0 + (q) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 0
  let b3 := b2 + (1) * 0
  let c3 := c2 + (1) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (q - (1)) * 1
  let b4 := b3 + (q - (1)) * 0
  let c4 := c3 + (q - (1)) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (1) * 1
  let b5 := b4 + (1) * 1
  let c5 := c4 + (1) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (b5, c5, a5 + 1) := by
    apply reach_step
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have walk6 : Reach (2 * h + 1) (b5, c5, a5 + 1) (c5, a5 + 1, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : c5 = h + 1 := by omega
  have eb : a5 + 1 = 2 * h := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem or_RLLRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : p + 2 < q)
    (h4 : ¬ (q + 1 < h))
    (h5 : ¬ (0 < p))
    (h6 : ¬ (q < h))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 2 * q - (1)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (q - (1)) * 1
  let b1 := q + (q - (1)) * 1
  let c1 := 0 + (q - (1)) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (q - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q - (1)) * 1
  let b3 := b2 + (q - (1)) * 0
  let c3 := c2 + (q - (1)) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (b3, c3, a3 + 0) := by
    apply reach_step
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · omega
  have walk4 : Reach (2 * h + 1) (b3, c3, a3 + 0) (c3, a3 + 0, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : c3 = q := by omega
  have eb : a3 + 0 = 2 * q - (1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4))))

theorem or_RLRLLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : p + 1 < q)
    (h6 : q + 1 < h)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (2 * h - (p), 2 * h + 1 - (q)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (q + 1)) * 1
  let b1 := q + (h - (q + 1)) * 1
  let c1 := 0 + (h - (q + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (2) * 1
  let b2 := b1 + (2) * 1
  let c2 := c1 + (2) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (2))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q) * 1
  let b3 := b2 + (q) * 0
  let c3 := c2 + (q) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 0
  let b4 := b3 + (1) * 0
  let c4 := c3 + (1) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (h + 1 - (q)) * 1
  let b5 := b4 + (h + 1 - (q)) * 1
  let c5 := c4 + (h + 1 - (q)) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h + 1 - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (b5, c5, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b5 = 2 * h - (p) := by omega
  have eb : c5 = 2 * h + 1 - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5)))))

theorem or_RLRLLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : p + 1 < q)
    (h6 : ¬ (q + 1 < h))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (h + 4, h + 2) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2) * 1
  let b1 := q + (2) * 1
  let c1 := 0 + (2) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (2))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (p) * 1
  let b3 := b2 + (p) * 0
  let c3 := c2 + (p) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 0
  let b4 := b3 + (1) * 0
  let c4 := c3 + (1) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (1) * 1
  let b5 := b4 + (1) * 0
  let c5 := c4 + (1) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a6 := a5 + (2) * 1
  let b6 := b5 + (2) * 1
  let c6 := c5 + (2) * 1
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (a6, b6, c6) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (2))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk6 : Reach (2 * h + 1) (a6, b6, c6) (b6, c6, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b6 = h + 4 := by omega
  have eb : c6 = h + 2 := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem or_RLRLRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : ¬ (p + 1 < q))
    (h6 : q + 1 < h)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (2 * h - (q), 2 * h - (q)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (q + 1)) * 1
  let b1 := q + (h - (q + 1)) * 1
  let c1 := 0 + (h - (q + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q + 1) * 1
  let b3 := b2 + (q + 1) * 0
  let c3 := c2 + (q + 1) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (h - (q)) * 1
  let b4 := b3 + (h - (q)) * 1
  let c4 := c3 + (h - (q)) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (b4, c4, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b4 = 2 * h - (q) := by omega
  have eb : c4 = 2 * h - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4))))

theorem or_RLRLRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : ¬ (p + 1 < q))
    (h6 : ¬ (q + 1 < h))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (h + 3, h + 2) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 1
  let c1 := 0 + (1) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 1
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (p) * 1
  let b3 := b2 + (p) * 0
  let c3 := c2 + (p) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 0
  let b4 := b3 + (1) * 0
  let c4 := c3 + (1) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (2) * 1
  let b5 := b4 + (2) * 1
  let c5 := c4 + (2) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (2))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (b5, c5, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b5 = h + 3 := by omega
  have eb : c5 = h + 2 := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5)))))

theorem or_RLRRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : p + 1 < h)
    (h6 : 0 < q)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (2 * h - (p + 1), 2 * h - (q)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (p + 1)) * 1
  let b1 := q + (h - (p + 1)) * 1
  let c1 := 0 + (h - (p + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (p + 1 - (q)) * 1
  let b2 := b1 + (p + 1 - (q)) * 0
  let c2 := c1 + (p + 1 - (q)) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p + 1 - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 1
  let b3 := b2 + (1) * 0
  let c3 := c2 + (1) * 0
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (q) * 1
  let b4 := b3 + (q) * 0
  let c4 := c3 + (q) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (p + 1 - (q)) * 0
  let b5 := b4 + (p + 1 - (q)) * 1
  let c5 := c4 + (p + 1 - (q)) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (p + 1 - (q)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a6 := a5 + (h - (p + 1)) * 1
  let b6 := b5 + (h - (p + 1)) * 1
  let c6 := c5 + (h - (p + 1)) * 1
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (a6, b6, c6) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk6 : Reach (2 * h + 1) (a6, b6, c6) (b6, c6, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b6 = 2 * h - (p + 1) := by omega
  have eb : c6 = 2 * h - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem or_RLRRLRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : p + 1 < h)
    (h6 : ¬ (0 < q))
    (h7 : 0 < p)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (2 * h - (p), 2 * h) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (p + 1)) * 1
  let b1 := q + (h - (p + 1)) * 1
  let c1 := 0 + (h - (p + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (p + 1) * 1
  let b2 := b1 + (p + 1) * 0
  let c2 := c1 + (p + 1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 0
  let b3 := b2 + (1) * 1
  let c3 := c2 + (1) * 0
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 0) (v := 1) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (p) * 0
  let b4 := b3 + (p) * 1
  let c4 := c3 + (p) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (p))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (h - (p)) * 1
  let b5 := b4 + (h - (p)) * 1
  let c5 := c4 + (h - (p)) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (p)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (b5, c5, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b5 = 2 * h - (p) := by omega
  have eb : c5 = 2 * h := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5)))))

theorem or_RLRRLRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : p + 1 < h)
    (h6 : ¬ (0 < q))
    (h7 : ¬ (0 < p))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (2 * h, 2 * h) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (h - (1)) * 1
  let b1 := q + (h - (1)) * 1
  let c1 := 0 + (h - (1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 0
  let b3 := b2 + (1) * 1
  let c3 := c2 + (1) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (h - (1)) * 1
  let b4 := b3 + (h - (1)) * 1
  let c4 := c3 + (h - (1)) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (h - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (b4, c4, a4 + 1) := by
    apply reach_step
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have walk5 : Reach (2 * h + 1) (b4, c4, a4 + 1) (c4, a4 + 1, b4 + 1) := by
    apply reach_step
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have walk6 : Reach (2 * h + 1) (c4, a4 + 1, b4 + 1) (a4 + 1, b4 + 1, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : a4 + 1 = 2 * h := by omega
  have eb : b4 + 1 = 2 * h := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem or_RLRRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : ¬ (p + 1 < h))
    (h6 : q + 1 < p)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (h, 2 * p - (q)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 1
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (p - (q + 1)) * 1
  let b2 := b1 + (p - (q + 1)) * 0
  let c2 := c1 + (p - (q + 1)) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 1
  let b3 := b2 + (1) * 0
  let c3 := c2 + (1) * 0
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (q + 1) * 1
  let b4 := b3 + (q + 1) * 0
  let c4 := c3 + (q + 1) * 1
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q + 1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a5 := a4 + (p - (q + 1)) * 0
  let b5 := b4 + (p - (q + 1)) * 1
  let c5 := c4 + (p - (q + 1)) * 1
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (a5, b5, c5) := by
    apply reach_blocks (u := 0) (v := 1) (w := 1) (k := (p - (q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a6 := a5 + (1) * 0
  let b6 := b5 + (1) * 1
  let c6 := c5 + (1) * 0
  have walk5 : Reach (2 * h + 1) (a5, b5, c5) (a6, b6, c6) := by
    apply reach_blocks (u := 0) (v := 1) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk6 : Reach (2 * h + 1) (a6, b6, c6) (b6, c6, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b6 = h := by omega
  have eb : c6 = 2 * p - (q) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem or_RLRRRRL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : ¬ (p + 1 < h))
    (h6 : ¬ (q + 1 < p))
    (h7 : q < p)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (h, h) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 1
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (p) * 1
  let b3 := b2 + (p) * 0
  let c3 := c2 + (p) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (p))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a4 := a3 + (1) * 0
  let b4 := b3 + (1) * 1
  let c4 := c3 + (1) * 0
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (a4, b4, c4) := by
    apply reach_blocks (u := 0) (v := 1) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk4 : Reach (2 * h + 1) (a4, b4, c4) (b4, c4, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b4 = h := by omega
  have eb : c4 = h := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4))))

theorem or_RLRRRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : ¬ (p + 1 < h))
    (h6 : ¬ (q + 1 < p))
    (h7 : ¬ (q < p))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (h + 1, h + 1) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 1
  let c1 := 0 + (1) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q) * 1
  let b2 := b1 + (q) * 0
  let c2 := c1 + (q) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (1) * 1
  let b3 := b2 + (1) * 1
  let c3 := c2 + (1) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 1) (w := 1) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (b3, c3, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b3 = h + 1 := by omega
  have eb : c3 = h + 1 := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem or_RRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : p + q + 1 < 2 * h)
    (h4 : 0 < q)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, 2 * h - (p + 1)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (p + q + 1)) * 1
  let b1 := q + (2 * h - (p + q + 1)) * 0
  let c1 := 0 + (2 * h - (p + q + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (p + q + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a3 := a2 + (q) * 1
  let b3 := b2 + (q) * 0
  let c3 := c2 + (q) * 1
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (a3, b3, c3) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk3 : Reach (2 * h + 1) (a3, b3, c3) (b3, c3, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b3 = q := by omega
  have eb : c3 = 2 * h - (p + 1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem or_RRLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : p + q + 1 < 2 * h)
    (h4 : ¬ (0 < q))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (0, 2 * h - (p + 1)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (2 * h - (p + 1)) * 1
  let b1 := q + (2 * h - (p + 1)) * 0
  let c1 := 0 + (2 * h - (p + 1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (2 * h - (p + 1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = 0 := by omega
  have eb : c2 = 2 * h - (p + 1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem or_RRRLL {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : ¬ (p + q + 1 < 2 * h))
    (h4 : 0 < q)
    (h5 : q < p)
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, q) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (q) * 1
  let b2 := b1 + (q) * 0
  let c2 := c1 + (q) * 1
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = q := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem or_RRRLR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : ¬ (p + q + 1 < 2 * h))
    (h4 : 0 < q)
    (h5 : ¬ (q < p))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (q, q - (1)) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (q - (1)) * 1
  let b1 := q + (q - (1)) * 0
  let c1 := 0 + (q - (1)) * 1
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 1) (k := (q - (1)))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
  let a2 := a1 + (1) * 1
  let b2 := b1 + (1) * 0
  let c2 := c1 + (1) * 0
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (a2, b2, c2) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk2 : Reach (2 * h + 1) (a2, b2, c2) (b2, c2, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b2 = q := by omega
  have eb : c2 = q - (1) := by omega
  simpa only [ea, eb] using walk0.trans (walk1.trans (walk2))

theorem or_RRRR {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1)
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : ¬ (p + q + 1 < 2 * h))
    (h4 : ¬ (0 < q))
    : Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  have hu' := (bump_odd_one hp hq).mp hu
  have destination : oddReturn h p q = (0, 0) := by
    unfold oddReturn; dsimp only; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> first | omega | (constructor <;> omega)
  rw [destination]
  let a1 := p + (1) * 1
  let b1 := q + (1) * 0
  let c1 := 0 + (1) * 0
  have walk0 : Reach (2 * h + 1) (p, q, 0) (a1, b1, c1) := by
    apply reach_blocks (u := 1) (v := 0) (w := 0) (k := (1))
    intro i hi
    dsimp only
    refine ⟨?_, by omega, ?_, by omega, ?_, by omega⟩
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
    · exact (bump_odd_zero (by omega) (by omega)).2 (by omega)
  have walk1 : Reach (2 * h + 1) (a1, b1, c1) (b1, c1, 0) := by
    apply reach_drop
    · exact (bump_odd_one (by omega) (by omega)).2 (by omega)
    · omega
  have ea : b1 = 0 := by omega
  have eb : c1 = 0 := by omega
  simpa only [ea, eb] using walk0.trans (walk1)

theorem reach_oddReturn {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : bump (2 * h + 1) p q = 1) :
    Reach (2 * h + 1) (p, q, 0) ((oddReturn h p q).1, (oddReturn h p q).2, 0) := by
  by_cases h1 : 2 * h < p + q
  · by_cases h2 : q < p
    · by_cases h3 : p < 2 * h
      · by_cases h4 : h + 1 < p
        · by_cases h5 : q < h
          · exact or_LLLLL hh hp hq hu h1 h2 h3 h4 h5
          · by_cases h6 : h < q
            · exact or_LLLLRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · by_cases h7 : p + 1 < h + q
              · exact or_LLLLRRL hh hp hq hu h1 h2 h3 h4 h5 h6 h7
              · exact or_LLLLRRR hh hp hq hu h1 h2 h3 h4 h5 h6 h7
        · exact or_LLLR hh hp hq hu h1 h2 h3 h4
      · exact or_LLR hh hp hq hu h1 h2 h3
    · by_cases h3 : p < q
      · by_cases h4 : h < p
        · by_cases h5 : q < 2 * h
          · exact or_LRLLL hh hp hq hu h1 h2 h3 h4 h5
          · by_cases h6 : h + 1 < p
            · exact or_LRLLRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_LRLLRR hh hp hq hu h1 h2 h3 h4 h5 h6
        · by_cases h5 : p + 1 < q
          · by_cases h6 : q < h + p
            · exact or_LRLRLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_LRLRLR hh hp hq hu h1 h2 h3 h4 h5 h6
          · exact or_LRLRR hh hp hq hu h1 h2 h3 h4 h5
      · by_cases h4 : q < 2 * h
        · exact or_LRRL hh hp hq hu h1 h2 h3 h4
        · exact or_LRRR hh hp hq hu h1 h2 h3 h4
  · by_cases h2 : p < h
    · by_cases h3 : p + 2 < q
      · by_cases h4 : q + 1 < h
        · exact or_RLLL hh hp hq hu h1 h2 h3 h4
        · by_cases h5 : 0 < p
          · exact or_RLLRL hh hp hq hu h1 h2 h3 h4 h5
          · by_cases h6 : q < h
            · exact or_RLLRRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_RLLRRR hh hp hq hu h1 h2 h3 h4 h5 h6
      · by_cases h4 : p < q
        · by_cases h5 : p + 1 < q
          · by_cases h6 : q + 1 < h
            · exact or_RLRLLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_RLRLLR hh hp hq hu h1 h2 h3 h4 h5 h6
          · by_cases h6 : q + 1 < h
            · exact or_RLRLRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_RLRLRR hh hp hq hu h1 h2 h3 h4 h5 h6
        · by_cases h5 : p + 1 < h
          · by_cases h6 : 0 < q
            · exact or_RLRRLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · by_cases h7 : 0 < p
              · exact or_RLRRLRL hh hp hq hu h1 h2 h3 h4 h5 h6 h7
              · exact or_RLRRLRR hh hp hq hu h1 h2 h3 h4 h5 h6 h7
          · by_cases h6 : q + 1 < p
            · exact or_RLRRRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · by_cases h7 : q < p
              · exact or_RLRRRRL hh hp hq hu h1 h2 h3 h4 h5 h6 h7
              · exact or_RLRRRRR hh hp hq hu h1 h2 h3 h4 h5 h6 h7
    · by_cases h3 : p + q + 1 < 2 * h
      · by_cases h4 : 0 < q
        · exact or_RRLL hh hp hq hu h1 h2 h3 h4
        · exact or_RRLR hh hp hq hu h1 h2 h3 h4
      · by_cases h4 : 0 < q
        · by_cases h5 : q < p
          · exact or_RRRLL hh hp hq hu h1 h2 h3 h4 h5
          · exact or_RRRLR hh hp hq hu h1 h2 h3 h4 h5
        · exact or_RRRR hh hp hq hu h1 h2 h3 h4

/- A post-drop pair is unmarked. The explicit maps preserve this condition. -/

def InSection (m p q : ℕ) : Prop :=
  p < m ∧ q < m ∧ bump m p q = 1

theorem evenReturn_closed {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h) p q) :
    InSection (2*h) (evenReturn h p q).1 (evenReturn h p q).2 := by
  obtain ⟨hp,hq,hu⟩ := hs
  have hm := (bump_even_one hp hq).mp hu
  unfold evenReturn
  dsimp only
  split_ifs <;> dsimp only <;>
    exact ⟨by omega, by omega, (bump_even_one (by omega) (by omega)).2 (by omega)⟩

theorem oddReturn_closed {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h+1) p q) :
    InSection (2*h+1) (oddReturn h p q).1 (oddReturn h p q).2 := by
  obtain ⟨hp,hq,hu⟩ := hs
  have hm := (bump_odd_one hp hq).mp hu
  unfold oddReturn
  dsimp only
  split_ifs <;> dsimp only <;>
    exact ⟨by omega, by omega, (bump_odd_one (by omega) (by omega)).2 (by omega)⟩

theorem evenTransition {h p q r s : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h) p q)
    (eq : evenReturn h p q = (r,s)) : InSection (2*h) r s ∧ Reach (2*h) (p,q,0) (r,s,0) := by
  have closed := evenReturn_closed hh hs
  have walk := reach_evenReturn hh hs.1 hs.2.1 hs.2.2
  rw [eq] at closed walk
  exact ⟨closed, walk⟩

theorem oddTransition {h p q r s : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h+1) p q)
    (eq : oddReturn h p q = (r,s)) : InSection (2*h+1) r s ∧ Reach (2*h+1) (p,q,0) (r,s,0) := by
  have closed := oddReturn_closed hh hs
  have walk := reach_oddReturn hh hs.1 hs.2.1 hs.2.2
  rw [eq] at closed walk
  exact ⟨closed, walk⟩

/- The maximum row and the midpoint row and column lead into the smaller square. -/

def ToLow (m h p q : ℕ) : Prop :=
  ∃ x y : ℕ, x < h ∧ y < h ∧ Reach m (p,q,0) (x,y,0)

theorem ToLow.prepend {m h p q r s : ℕ}
    (walk : Reach m (p,q,0) (r,s,0)) (tail : ToLow m h r s) : ToLow m h p q := by
  obtain ⟨x,y,hx,hy,path⟩ := tail
  exact ⟨x,y,hx,hy,walk.trans path⟩

theorem even_low_column {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h) p q)
    (hql : q < h) : ToLow (2*h) h p q := by
  by_cases hpl : p < h
  · exact ⟨p,q,hpl,hql,Reach.refl _ _⟩
  have hp := hs.1
  have hq := hs.2.1
  have levels : (evenReturn h p q).1 < h ∧ (evenReturn h p q).2 < h := by
    unfold evenReturn
    dsimp only
    split_ifs <;> dsimp only <;> constructor <;> omega
  exact ⟨_,_,levels.1,levels.2,reach_evenReturn hh hs.1 hs.2.1 hs.2.2⟩

theorem even_final_row {h q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h) (2*h-1) q) :
    ToLow (2*h) h (2*h-1) q := by
  by_cases last : q = 2*h-1
  · have e : evenReturn h (2*h-1) q = (2*h-1,1) := by
      have hl : ¬ 2*h-1 < h := by omega
      simp [evenReturn, hl, last]
    obtain ⟨good,walk⟩ := evenTransition hh hs e
    exact (even_low_column hh good (by omega)).prepend walk
  · have e : evenReturn h (2*h-1) q = (q,0) := by
      have hl : ¬ 2*h-1 < h := by omega
      simp [evenReturn, hl, last]
    obtain ⟨good,walk⟩ := evenTransition hh hs e
    exact (even_low_column hh good (by omega)).prepend walk

theorem even_middle_column {h p : ℕ} (hh : 4 ≤ h) (hp : h < p)
    (hl : p < 2*h-1) (hs : InSection (2*h) p h) : ToLow (2*h) h p h := by
  have e : evenReturn h p h = (h,2*h-1-p) := by
    have no1 : ¬ p < h := by omega
    have no2 : p ≠ 2*h-1 := by omega
    simp [evenReturn, no1, no2]
  obtain ⟨good,walk⟩ := evenTransition hh hs e
  exact (even_low_column hh good (by omega)).prepend walk

theorem reach_evenToLow {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h) p q) :
    ToLow (2*h) h p q := by
  by_cases lower : q < h
  · exact even_low_column hh hs lower
  have high : h ≤ p := by
    have hm := (bump_even_one hs.1 hs.2.1).mp hs.2.2
    omega
  have hp := hs.1
  have hq := hs.2.1
  by_cases last : p = 2*h-1
  · subst p
    exact even_final_row hh hs
  let r := evenReturn h p q
  have levels : r.1 = q ∧ r.2 ≤ h ∧ (r.2 = h → h < q) := by
    dsimp only [r, evenReturn]
    split_ifs <;> dsimp only <;> refine ⟨by omega,by omega,by omega⟩
  have good := evenReturn_closed hh hs
  have walk := reach_evenReturn hh hs.1 hs.2.1 hs.2.2
  change InSection (2*h) r.1 r.2 at good
  change Reach (2*h) (p,q,0) (r.1,r.2,0) at walk
  apply ToLow.prepend walk
  by_cases qlast : q = 2*h-1
  · have eq : r.1 = 2*h-1 := levels.1.trans qlast
    rw [eq] at good ⊢
    exact even_final_row hh good
  by_cases rs : r.2 < h
  · exact even_low_column hh good rs
  have e : r.2 = h := by omega
  have lo := levels.2.2 e
  rw [levels.1,e] at good ⊢
  exact even_middle_column hh lo (by omega) good

theorem odd_low_column {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h+1) p q)
    (hql : q < h) : ToLow (2*h+1) h p q := by
  by_cases hpl : p < h
  · exact ⟨p,q,hpl,hql,Reach.refl _ _⟩
  have hp := hs.1
  have hq := hs.2.1
  have levels : (oddReturn h p q).1 < h ∧ (oddReturn h p q).2 < h := by
    unfold oddReturn
    dsimp only
    split_ifs <;> dsimp only <;> constructor <;> omega
  exact ⟨_,_,levels.1,levels.2,reach_oddReturn hh hs.1 hs.2.1 hs.2.2⟩

theorem odd_final_row {h q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h+1) (2*h) q) :
    ToLow (2*h+1) h (2*h) q := by
  by_cases last : q = 2*h
  · have e : oddReturn h (2*h) q = (2*h,1) := by
      have hl : ¬ 2*h < h := by omega
      simp [oddReturn, hl, last]
    obtain ⟨good,walk⟩ := oddTransition hh hs e
    exact (odd_low_column hh good (by omega)).prepend walk
  · have e : oddReturn h (2*h) q = (q,0) := by
      have hl : ¬ 2*h < h := by omega
      simp [oddReturn, hl, last]
    obtain ⟨good,walk⟩ := oddTransition hh hs e
    exact (odd_low_column hh good (by omega)).prepend walk

theorem odd_middle_column {h p : ℕ} (hh : 4 ≤ h) (hp : h ≤ p)
    (hl : p < 2*h) (hs : InSection (2*h+1) p h) : ToLow (2*h+1) h p h := by
  have e : oddReturn h p h = (h,2*h-p-1) := by
    have no1 : ¬ p < h := by omega
    have no2 : p ≠ 2*h := by omega
    simp [oddReturn, no1, no2]
  obtain ⟨good,walk⟩ := oddTransition hh hs e
  exact (odd_low_column hh good (by omega)).prepend walk

theorem odd_exception {h : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h+1) 0 h) :
    ToLow (2*h+1) h 0 h := by
  have e : oddReturn h 0 h = (h,2*h-1) := by
    have hpos : 0 < h := by omega
    simp [oddReturn, hpos]
  obtain ⟨good,first⟩ := oddTransition hh hs e
  have e' : oddReturn h h (2*h-1) = (2*h,h+1) := by
    unfold oddReturn
    dsimp only
    split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
      first | omega | (constructor <;> omega)
  obtain ⟨good',second⟩ := oddTransition hh good e'
  exact (odd_final_row hh good').prepend (first.trans second)

theorem odd_middle_corner {h : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h+1) h (2*h)) :
    ToLow (2*h+1) h h (2*h) := by
  have e : oddReturn h h (2*h) = (0,h) := by
    unfold oddReturn
    dsimp only
    split_ifs <;> first | rfl | omega
  obtain ⟨good,walk⟩ := oddTransition hh hs e
  exact (odd_exception hh good).prepend walk

theorem odd_above_middle {h p q : ℕ} (hh : 4 ≤ h) (hp : h < p) (hpl : p < 2*h)
    (hq : h < q) (hs : InSection (2*h+1) p q) : ToLow (2*h+1) h p q := by
  by_cases exception : q=2*h ∧ p=h+1
  · obtain ⟨rfl,rfl⟩ := exception
    have e : oddReturn h (h+1) (2*h) = (h,2*h) := by
      unfold oddReturn
      dsimp only
      split_ifs <;> first | rfl | omega
    obtain ⟨good,walk⟩ := oddTransition hh hs e
    exact (odd_middle_corner hh good).prepend walk
  have hqu := hs.2.1
  let r := oddReturn h p q
  have levels : r.1 = q ∧ r.2 ≤ h := by
    dsimp only [r, oddReturn]
    split_ifs <;> dsimp only <;> constructor <;> omega
  have good := oddReturn_closed hh hs
  have walk := reach_oddReturn hh hs.1 hs.2.1 hs.2.2
  change InSection (2*h+1) r.1 r.2 at good
  change Reach (2*h+1) (p,q,0) (r.1,r.2,0) at walk
  apply ToLow.prepend walk
  by_cases qlast : q = 2*h
  · have eq : r.1 = 2*h := levels.1.trans qlast
    rw [eq] at good ⊢
    exact odd_final_row hh good
  by_cases rs : r.2 < h
  · exact odd_low_column hh good rs
  have e : r.2 = h := by omega
  rw [levels.1,e] at good ⊢
  exact odd_middle_column hh (by omega) (by omega) good

theorem odd_middle_row {h q : ℕ} (hh : 4 ≤ h) (hq : h < q)
    (hs : InSection (2*h+1) h q) : ToLow (2*h+1) h h q := by
  by_cases last : q = 2*h
  · subst q
    exact odd_middle_corner hh hs
  have hqu := hs.2.1
  have e : oddReturn h h q = (q+1,h+1) := by
    unfold oddReturn
    dsimp only
    split_ifs <;> first | rfl | omega
  obtain ⟨good,walk⟩ := oddTransition hh hs e
  apply ToLow.prepend walk
  by_cases nextlast : q+1=2*h
  · rw [nextlast] at good ⊢
    exact odd_final_row hh good
  · exact odd_above_middle hh (by omega) (by omega) (by omega) good

theorem reach_oddToLow {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2*h+1) p q) :
    ToLow (2*h+1) h p q := by
  by_cases lower : q < h
  · exact odd_low_column hh hs lower
  by_cases lowp : p < h
  · have hm := (bump_odd_one hs.1 hs.2.1).mp hs.2.2
    have ep : p=0 := by omega
    have eq : q=h := by omega
    subst p
    subst q
    exact odd_exception hh hs
  have hp := hs.1
  by_cases last : p=2*h
  · subst p
    exact odd_final_row hh hs
  by_cases midq : q=h
  · subst q
    exact odd_middle_column hh (by omega) (by omega) hs
  by_cases midp : p=h
  · subst p
    exact odd_middle_row hh (by omega) hs
  · exact odd_above_middle hh (by omega) (by omega) (by omega) hs

/- Even return paths within the smaller square. -/

theorem reach_evenLowCaseLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    : evenReturn h (p) (q) = (2 * h - (p + 1), 2 * h - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    : evenReturn h (2 * h - (p + 1)) (2 * h - (q)) = (2 * h - (q), p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    : evenReturn h (2 * h - (q)) (p) = (p, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    : evenLow h p q = (p, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    : evenReturn h (p) (q) = (2 * h - (1), 2 * h - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    : evenReturn h (2 * h - (1)) (2 * h - (q)) = (2 * h - (q), 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    : evenReturn h (2 * h - (q)) (0) = (0, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    : evenLow h p q = (0, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : 0 < q)
    : evenReturn h (p) (q) = (2 * h - (p + 2), 2 * h - (q + 1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : 0 < q)
    : evenReturn h (2 * h - (p + 2)) (2 * h - (q + 1)) = (2 * h - (q + 1), p + 2) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : 0 < q)
    : evenReturn h (2 * h - (q + 1)) (p + 2) = (p + 2, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : 0 < q)
    : evenLow h p q = (p + 2, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : ¬ (0 < q))
    : evenReturn h (p) (q) = (2 * h - (p + 2), 2 * h - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : ¬ (0 < q))
    : evenReturn h (2 * h - (p + 2)) (2 * h - (1)) = (2 * h - (1), p + 2) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : ¬ (0 < q))
    : evenReturn h (2 * h - (1)) (p + 2) = (p + 2, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLLREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : ¬ (0 < q))
    : evenLow h p q = (p + 2, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : 0 < q)
    : evenReturn h (p) (q) = (h, h + p + 1 - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : 0 < q)
    : evenReturn h (h) (h + p + 1 - (q)) = (h + p + 1 - (q), h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : 0 < q)
    : evenReturn h (h + p + 1 - (q)) (h) = (h, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : 0 < q)
    : evenReturn h (h) (q) = (q, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLLEq4 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : 0 < q)
    : evenLow h p q = (q, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : ¬ (0 < q))
    : evenReturn h (p) (q) = (h, h + p + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : ¬ (0 < q))
    : evenReturn h (h) (h + p + 1) = (h + p + 1, h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : ¬ (0 < q))
    : evenReturn h (h + p + 1) (h) = (h, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : ¬ (0 < q))
    : evenReturn h (h) (0) = (0, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRLREq4 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : ¬ (0 < q))
    : evenLow h p q = (0, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : ¬ (p + 1 < h))
    : evenReturn h (p) (q) = (q, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRLRREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : ¬ (p + 1 < h))
    : evenLow h p q = (q, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : p + q < h)
    : evenReturn h (p) (q) = (2 * h - (q + 1), 2 * h - (q + 1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : p + q < h)
    : evenReturn h (2 * h - (q + 1)) (2 * h - (q + 1)) = (2 * h - (q + 1), q + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : p + q < h)
    : evenReturn h (2 * h - (q + 1)) (q + 1) = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : p + q < h)
    : evenLow h p q = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : q + 3 < h)
    : evenReturn h (p) (q) = (2 * h - (q + 1), 2 * h - (q + 1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : q + 3 < h)
    : evenReturn h (2 * h - (q + 1)) (2 * h - (q + 1)) = (2 * h - (q + 1), q + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : q + 3 < h)
    : evenReturn h (2 * h - (q + 1)) (q + 1) = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : q + 3 < h)
    : evenLow h p q = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : q + 1 < h)
    : evenReturn h (p) (q) = (2 * h - (q + 1), 2 * h - (q + 1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : q + 1 < h)
    : evenReturn h (2 * h - (q + 1)) (2 * h - (q + 1)) = (2 * h - (q + 1), q + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : q + 1 < h)
    : evenReturn h (2 * h - (q + 1)) (q + 1) = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : q + 1 < h)
    : evenLow h p q = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : ¬ (q + 1 < h))
    : evenReturn h (p) (q) = (h, h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : ¬ (q + 1 < h))
    : evenReturn h (h) (h) = (h, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : ¬ (q + 1 < h))
    : evenReturn h (h) (q) = (q, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRLRRREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : ¬ (q + 1 < h))
    : evenLow h p q = (q, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : q + 1 < h)
    : evenReturn h (p) (q) = (2 * h - (q + 1), 2 * h - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : q + 1 < h)
    : evenReturn h (2 * h - (q + 1)) (2 * h - (q)) = (2 * h - (q), q + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : q + 1 < h)
    : evenReturn h (2 * h - (q)) (q + 1) = (q + 1, q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : q + 1 < h)
    : evenLow h p q = (q + 1, q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : ¬ (q + 1 < h))
    : evenReturn h (p) (q) = (h, h + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : ¬ (q + 1 < h))
    : evenReturn h (h) (h + 1) = (h + 1, h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : ¬ (q + 1 < h))
    : evenReturn h (h + 1) (h) = (h, q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : ¬ (q + 1 < h))
    : evenReturn h (h) (q - (1)) = (q - (1), q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRLREq4 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : ¬ (q + 1 < h))
    : evenLow h p q = (q - (1), q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : 0 < q)
    : evenReturn h (p) (q) = (2 * h - (2), 2 * h - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : 0 < q)
    : evenReturn h (2 * h - (2)) (2 * h - (1)) = (2 * h - (1), 2) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : 0 < q)
    : evenReturn h (2 * h - (1)) (2) = (2, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : 0 < q)
    : evenLow h p q = (2, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : ¬ (0 < q))
    : evenReturn h (p) (q) = (2 * h - (1), 2 * h - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : ¬ (0 < q))
    : evenReturn h (2 * h - (1)) (2 * h - (1)) = (2 * h - (1), 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : ¬ (0 < q))
    : evenReturn h (2 * h - (1)) (1) = (1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseRRRRREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : ¬ (0 < q))
    : evenLow h p q = (1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_even_one hp hq).mp hs.2.2
  unfold evenLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_evenLowCaseLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseLLEq0 hh hs hlp hlq h1 h2
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseLLEq1 hh hs hlp hlq h1 h2
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseLLEq2 hh hs hlp hlq h1 h2
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseLLEq3 hh hs hlp hlq h1 h2
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseLR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseLREq0 hh hs hlp hlq h1 h2
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseLREq1 hh hs hlp hlq h1 h2
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseLREq2 hh hs hlp hlq h1 h2
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseLREq3 hh hs hlp hlq h1 h2
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRLLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : 0 < q)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRLLLEq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRLLLEq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRLLLEq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRLLLEq3 hh hs hlp hlq h1 h2 h3 h4
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRLLR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : ¬ (0 < q))
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRLLREq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRLLREq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRLLREq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRLLREq3 hh hs hlp hlq h1 h2 h3 h4
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRLRLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : 0 < q)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRLRLLEq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRLRLLEq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRLRLLEq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRLRLLEq3 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s4, walk3⟩ := evenTransition hh s3 e3
  have e4 := reach_evenLowCaseRLRLLEq4 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e4]
  exact walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem reach_evenLowCaseRLRLR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : ¬ (0 < q))
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRLRLREq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRLRLREq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRLRLREq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRLRLREq3 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s4, walk3⟩ := evenTransition hh s3 e3
  have e4 := reach_evenLowCaseRLRLREq4 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e4]
  exact walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem reach_evenLowCaseRLRR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : ¬ (p + 1 < h))
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRLRREq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRLRREq1 hh hs hlp hlq h1 h2 h3 h4
  rw [e1]
  exact walk0

theorem reach_evenLowCaseRRLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : p + q < h)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRLLEq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRLLEq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRLLEq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRLLEq3 hh hs hlp hlq h1 h2 h3 h4
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRRLRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : q + 3 < h)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRLRLEq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRLRLEq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRLRLEq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRLRLEq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRRLRRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : q + 1 < h)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRLRRLEq0 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRLRRLEq1 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRLRRLEq2 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRLRRLEq3 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRRLRRR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : ¬ (q + 1 < h))
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRLRRREq0 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRLRRREq1 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRLRRREq2 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRLRRREq3 hh hs hlp hlq h1 h2 h3 h4 h5 h6
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRRRLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : q + 1 < h)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRRLLEq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRRLLEq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRRLLEq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRRLLEq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRRRLR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : ¬ (q + 1 < h))
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRRLREq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRRLREq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRRLREq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRRLREq3 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s4, walk3⟩ := evenTransition hh s3 e3
  have e4 := reach_evenLowCaseRRRLREq4 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e4]
  exact walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem reach_evenLowCaseRRRRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : 0 < q)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRRRLEq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRRRLEq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRRRLEq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRRRLEq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLowCaseRRRRR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : ¬ (0 < q))
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  have e0 := reach_evenLowCaseRRRRREq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := evenTransition hh hs e0
  have e1 := reach_evenLowCaseRRRRREq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := evenTransition hh s1 e1
  have e2 := reach_evenLowCaseRRRRREq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := evenTransition hh s2 e2
  have e3 := reach_evenLowCaseRRRRREq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_evenLow {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    : Reach (2 * h) (p,q,0) ((evenLow h p q).1, (evenLow h p q).2,0) := by
  by_cases h1 : p + 1 < q
  · by_cases h2 : 0 < p
    · exact reach_evenLowCaseLL hh hs hlp hlq h1 h2
    · exact reach_evenLowCaseLR hh hs hlp hlq h1 h2
  · by_cases h2 : q < p
    · by_cases h3 : p + 2 < h
      · by_cases h4 : 0 < q
        · exact reach_evenLowCaseRLLL hh hs hlp hlq h1 h2 h3 h4
        · exact reach_evenLowCaseRLLR hh hs hlp hlq h1 h2 h3 h4
      · by_cases h4 : p + 1 < h
        · by_cases h5 : 0 < q
          · exact reach_evenLowCaseRLRLL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_evenLowCaseRLRLR hh hs hlp hlq h1 h2 h3 h4 h5
        · exact reach_evenLowCaseRLRR hh hs hlp hlq h1 h2 h3 h4
    · by_cases h3 : p < q
      · by_cases h4 : p + q < h
        · exact reach_evenLowCaseRRLL hh hs hlp hlq h1 h2 h3 h4
        · by_cases h5 : q + 3 < h
          · exact reach_evenLowCaseRRLRL hh hs hlp hlq h1 h2 h3 h4 h5
          · by_cases h6 : q + 1 < h
            · exact reach_evenLowCaseRRLRRL hh hs hlp hlq h1 h2 h3 h4 h5 h6
            · exact reach_evenLowCaseRRLRRR hh hs hlp hlq h1 h2 h3 h4 h5 h6
      · by_cases h4 : 1 < q
        · by_cases h5 : q + 1 < h
          · exact reach_evenLowCaseRRRLL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_evenLowCaseRRRLR hh hs hlp hlq h1 h2 h3 h4 h5
        · by_cases h5 : 0 < q
          · exact reach_evenLowCaseRRRRL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_evenLowCaseRRRRR hh hs hlp hlq h1 h2 h3 h4 h5

/- Odd return paths within the smaller square. -/

theorem reach_oddLowCaseLLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : q + 1 < h)
    : oddReturn h (p) (q) = (2 * h - (p), 2 * h + 1 - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : q + 1 < h)
    : oddReturn h (2 * h - (p)) (2 * h + 1 - (q)) = (2 * h + 1 - (q), p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : q + 1 < h)
    : oddReturn h (2 * h + 1 - (q)) (p) = (p, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : q + 1 < h)
    : oddLow h p q = (p, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : 1 < p)
    : oddReturn h (p) (q) = (2 * h + 1 - (p), h + 2) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : 1 < p)
    : oddReturn h (2 * h + 1 - (p)) (h + 2) = (h + 2, p - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : 1 < p)
    : oddReturn h (h + 2) (p - (1)) = (p - (1), q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : 1 < p)
    : oddLow h p q = (p - (1), q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : ¬ (1 < p))
    : oddReturn h (p) (q) = (2 * h, h + 2) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : ¬ (1 < p))
    : oddReturn h (2 * h) (h + 2) = (h + 2, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : ¬ (1 < p))
    : oddReturn h (h + 2) (0) = (0, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLRREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : ¬ (1 < p))
    : oddLow h p q = (0, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : q + 1 < h)
    : oddReturn h (p) (q) = (2 * h, 2 * h + 1 - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : q + 1 < h)
    : oddReturn h (2 * h) (2 * h + 1 - (q)) = (2 * h + 1 - (q), 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : q + 1 < h)
    : oddReturn h (2 * h + 1 - (q)) (0) = (0, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : q + 1 < h)
    : oddLow h p q = (0, q - (2)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddReturn h (p) (q) = (h + 1, 2 * h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddReturn h (h + 1) (2 * h) = (h, 2 * h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddReturn h (h) (2 * h) = (0, h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddReturn h (0) (h) = (h, h + q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq4 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddReturn h (h) (h + q) = (2 * h, h + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq5 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddReturn h (2 * h) (h + 1) = (h + 1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq6 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddReturn h (h + 1) (0) = (0, q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLRREq7 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : oddLow h p q = (0, q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : p < q)
    : oddReturn h (p) (q) = (2 * h - (q), 2 * h - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : p < q)
    : oddReturn h (2 * h - (q)) (2 * h - (q)) = (2 * h - (q), q + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : p < q)
    : oddReturn h (2 * h - (q)) (q + 1) = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : p < q)
    : oddLow h p q = (q + 1, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : 0 < q)
    : oddReturn h (p) (q) = (2 * h - (p + 1), 2 * h - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : 0 < q)
    : oddReturn h (2 * h - (p + 1)) (2 * h - (q)) = (2 * h - (q), p + 2) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : 0 < q)
    : oddReturn h (2 * h - (q)) (p + 2) = (p + 2, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : 0 < q)
    : oddLow h p q = (p + 2, q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : 0 < p)
    : oddReturn h (p) (q) = (2 * h - (p), 2 * h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : 0 < p)
    : oddReturn h (2 * h - (p)) (2 * h) = (2 * h, p + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : 0 < p)
    : oddReturn h (2 * h) (p + 1) = (p + 1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : 0 < p)
    : oddLow h p q = (p + 1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : ¬ (0 < p))
    : oddReturn h (p) (q) = (2 * h, 2 * h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : ¬ (0 < p))
    : oddReturn h (2 * h) (2 * h) = (2 * h, 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : ¬ (0 < p))
    : oddReturn h (2 * h) (1) = (1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRLRRREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : ¬ (0 < p))
    : oddLow h p q = (1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : p < q)
    : oddReturn h (p) (q) = (h + 3, h + 2) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : p < q)
    : oddReturn h (h + 3) (h + 2) = (h + 2, p - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : p < q)
    : oddReturn h (h + 2) (p - (1)) = (p - (1), p - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : p < q)
    : oddLow h p q = (p - (1), p - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : ¬ (p < q))
    : oddReturn h (p) (q) = (h + 1, 2 * h - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : ¬ (p < q))
    : oddReturn h (h + 1) (2 * h - (q)) = (2 * h - (q), h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : ¬ (p < q))
    : oddReturn h (2 * h - (q)) (h) = (h, q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : ¬ (p < q))
    : oddReturn h (h) (q - (1)) = (q - (1), p + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLLREq4 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : ¬ (p < q))
    : oddLow h p q = (q - (1), p + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : ¬ (0 < q))
    : oddReturn h (p) (q) = (h + 2, 2 * h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : ¬ (0 < q))
    : oddReturn h (h + 2) (2 * h) = (2 * h, p + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : ¬ (0 < q))
    : oddReturn h (2 * h) (p + 1) = (p + 1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRLREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : ¬ (0 < q))
    : oddLow h p q = (p + 1, 0) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : q + 1 < p)
    : oddReturn h (p) (q) = (h, 2 * p - (q)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : q + 1 < p)
    : oddReturn h (h) (2 * p - (q)) = (h + p - (q), h + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : q + 1 < p)
    : oddReturn h (h + p - (q)) (h + 1) = (h + 1, q + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : q + 1 < p)
    : oddReturn h (h + 1) (q + 1) = (q + 1, p - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRLEq4 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : q + 1 < p)
    : oddLow h p q = (q + 1, p - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRLEq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : q < p)
    : oddReturn h (p) (q) = (h, h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRLEq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : q < p)
    : oddReturn h (h) (h) = (h, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRLEq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : q < p)
    : oddReturn h (h) (p) = (p, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRLEq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : q < p)
    : oddLow h p q = (p, p) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRREq0 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : ¬ (q < p))
    : oddReturn h (p) (q) = (h + 1, h + 1) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRREq1 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : ¬ (q < p))
    : oddReturn h (h + 1) (h + 1) = (h + 1, h) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRREq2 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : ¬ (q < p))
    : oddReturn h (h + 1) (h) = (h, q - (1)) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRREq3 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : ¬ (q < p))
    : oddReturn h (h) (q - (1)) = (q - (1), q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddReturn
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseRRRRREq4 {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : ¬ (q < p))
    : oddLow h p q = (q - (1), q) := by
  have hp := hs.1
  have hq := hs.2.1
  have hu := (bump_odd_one hp hq).mp hs.2.2
  unfold oddLow
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
    first | omega | (constructor <;> omega)

theorem reach_oddLowCaseLLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : q + 1 < h)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseLLLEq0 hh hs hlp hlq h1 h2 h3
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseLLLEq1 hh hs hlp hlq h1 h2 h3
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseLLLEq2 hh hs hlp hlq h1 h2 h3
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseLLLEq3 hh hs hlp hlq h1 h2 h3
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseLLRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : 1 < p)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseLLRLEq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseLLRLEq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseLLRLEq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseLLRLEq3 hh hs hlp hlq h1 h2 h3 h4
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseLLRR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : ¬ (1 < p))
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseLLRREq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseLLRREq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseLLRREq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseLLRREq3 hh hs hlp hlq h1 h2 h3 h4
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseLRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : q + 1 < h)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseLRLEq0 hh hs hlp hlq h1 h2 h3
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseLRLEq1 hh hs hlp hlq h1 h2 h3
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseLRLEq2 hh hs hlp hlq h1 h2 h3
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseLRLEq3 hh hs hlp hlq h1 h2 h3
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseLRR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseLRREq0 hh hs hlp hlq h1 h2 h3
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseLRREq1 hh hs hlp hlq h1 h2 h3
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseLRREq2 hh hs hlp hlq h1 h2 h3
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseLRREq3 hh hs hlp hlq h1 h2 h3
  obtain ⟨s4, walk3⟩ := oddTransition hh s3 e3
  have e4 := reach_oddLowCaseLRREq4 hh hs hlp hlq h1 h2 h3
  obtain ⟨s5, walk4⟩ := oddTransition hh s4 e4
  have e5 := reach_oddLowCaseLRREq5 hh hs hlp hlq h1 h2 h3
  obtain ⟨s6, walk5⟩ := oddTransition hh s5 e5
  have e6 := reach_oddLowCaseLRREq6 hh hs hlp hlq h1 h2 h3
  obtain ⟨s7, walk6⟩ := oddTransition hh s6 e6
  have e7 := reach_oddLowCaseLRREq7 hh hs hlp hlq h1 h2 h3
  rw [e7]
  exact walk0.trans (walk1.trans (walk2.trans (walk3.trans (walk4.trans (walk5.trans (walk6))))))

theorem reach_oddLowCaseRLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : p < q)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRLLEq0 hh hs hlp hlq h1 h2 h3
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRLLEq1 hh hs hlp hlq h1 h2 h3
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRLLEq2 hh hs hlp hlq h1 h2 h3
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRLLEq3 hh hs hlp hlq h1 h2 h3
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseRLRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : 0 < q)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRLRLEq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRLRLEq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRLRLEq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRLRLEq3 hh hs hlp hlq h1 h2 h3 h4
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseRLRRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : 0 < p)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRLRRLEq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRLRRLEq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRLRRLEq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRLRRLEq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseRLRRR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : ¬ (0 < p))
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRLRRREq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRLRRREq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRLRRREq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRLRRREq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseRRLLL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : p < q)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRRLLLEq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRRLLLEq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRRLLLEq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRRLLLEq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseRRLLR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : ¬ (p < q))
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRRLLREq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRRLLREq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRRLLREq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRRLLREq3 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s4, walk3⟩ := oddTransition hh s3 e3
  have e4 := reach_oddLowCaseRRLLREq4 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e4]
  exact walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem reach_oddLowCaseRRLR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : ¬ (0 < q))
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRRLREq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRRLREq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRRLREq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRRLREq3 hh hs hlp hlq h1 h2 h3 h4
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseRRRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : q + 1 < p)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRRRLEq0 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRRRLEq1 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRRRLEq2 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRRRLEq3 hh hs hlp hlq h1 h2 h3 h4
  obtain ⟨s4, walk3⟩ := oddTransition hh s3 e3
  have e4 := reach_oddLowCaseRRRLEq4 hh hs hlp hlq h1 h2 h3 h4
  rw [e4]
  exact walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem reach_oddLowCaseRRRRL {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : q < p)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRRRRLEq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRRRRLEq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRRRRLEq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRRRRLEq3 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e3]
  exact walk0.trans (walk1.trans (walk2))

theorem reach_oddLowCaseRRRRR {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : ¬ (q < p))
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  have e0 := reach_oddLowCaseRRRRREq0 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s1, walk0⟩ := oddTransition hh hs e0
  have e1 := reach_oddLowCaseRRRRREq1 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s2, walk1⟩ := oddTransition hh s1 e1
  have e2 := reach_oddLowCaseRRRRREq2 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s3, walk2⟩ := oddTransition hh s2 e2
  have e3 := reach_oddLowCaseRRRRREq3 hh hs hlp hlq h1 h2 h3 h4 h5
  obtain ⟨s4, walk3⟩ := oddTransition hh s3 e3
  have e4 := reach_oddLowCaseRRRRREq4 hh hs hlp hlq h1 h2 h3 h4 h5
  rw [e4]
  exact walk0.trans (walk1.trans (walk2.trans (walk3)))

theorem reach_oddLow {h p q : ℕ} (hh : 4 ≤ h) (hs : InSection (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    : Reach (2 * h + 1) (p,q,0) ((oddLow h p q).1, (oddLow h p q).2,0) := by
  by_cases h1 : p + 1 < q
  · by_cases h2 : 0 < p
    · by_cases h3 : q + 1 < h
      · exact reach_oddLowCaseLLL hh hs hlp hlq h1 h2 h3
      · by_cases h4 : 1 < p
        · exact reach_oddLowCaseLLRL hh hs hlp hlq h1 h2 h3 h4
        · exact reach_oddLowCaseLLRR hh hs hlp hlq h1 h2 h3 h4
    · by_cases h3 : q + 1 < h
      · exact reach_oddLowCaseLRL hh hs hlp hlq h1 h2 h3
      · exact reach_oddLowCaseLRR hh hs hlp hlq h1 h2 h3
  · by_cases h2 : p + 2 < h
    · by_cases h3 : p < q
      · exact reach_oddLowCaseRLL hh hs hlp hlq h1 h2 h3
      · by_cases h4 : 0 < q
        · exact reach_oddLowCaseRLRL hh hs hlp hlq h1 h2 h3 h4
        · by_cases h5 : 0 < p
          · exact reach_oddLowCaseRLRRL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_oddLowCaseRLRRR hh hs hlp hlq h1 h2 h3 h4 h5
    · by_cases h3 : p + 1 < h
      · by_cases h4 : 0 < q
        · by_cases h5 : p < q
          · exact reach_oddLowCaseRRLLL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_oddLowCaseRRLLR hh hs hlp hlq h1 h2 h3 h4 h5
        · exact reach_oddLowCaseRRLR hh hs hlp hlq h1 h2 h3 h4
      · by_cases h4 : q + 1 < p
        · exact reach_oddLowCaseRRRL hh hs hlp hlq h1 h2 h3 h4
        · by_cases h5 : q < p
          · exact reach_oddLowCaseRRRRL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_oddLowCaseRRRRR hh hs hlp hlq h1 h2 h3 h4 h5

/- In the even square, the two bottom rows connect each lower-triangular entry to its transpose. The diagonal and the next diagonal then connect every entry to zero. -/

theorem even_square_connected {h : ℕ} (hh : 4 ≤ h) (P : ℕ → ℕ → Prop)
    (zero : P 0 0)
    (edge : ∀ p q, p < h → q < h →
      (P p q ↔ P (evenLow h p q).1 (evenLow h p q).2)) :
    ∀ p q, p < h → q < h → P p q := by
  let n := h - 1
  have route {p q r s : ℕ} (hp : p ≤ n) (hq : q ≤ n)
      (he : evenLow h p q = (r,s)) : P p q ↔ P r s := by
    simpa only [he] using edge p q (by omega) (by omega)
  have upper {p q : ℕ} (hpq : p + 2 ≤ q) (hq : q ≤ n) :
      P p q ↔ P p (q-2) := by
    apply route (by omega) hq
    unfold evenLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have swap {p q : ℕ} (hpq : q < p) (hp : p ≤ n) : P p q ↔ P q p := by
    suffices ∀ d p q, n - p = d → q < p → p ≤ n → (P p q ↔ P q p) from
      this (n-p) p q rfl hpq hp
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p q hd hqp hp
      by_cases top : n ≤ p+1
      · apply route hp (by omega)
        unfold evenLow
        dsimp only
        split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
          first | omega | (constructor <;> omega)
      · have firstStep : P p q ↔ P (p+2) q := by
          apply route hp (by omega)
          unfold evenLow
          dsimp only
          split_ifs <;> first | rfl | omega
        have mid := ih (n-(p+2)) (by omega) (p+2) q rfl (by omega) (by omega)
        have last := upper (p := q) (q := p+2) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at last
        exact firstStep.trans (mid.trans last)
  have diag : ∀ i, i ≤ n → P i i := by
    intro i
    induction i with
    | zero => intro _; exact zero
    | succ i ih =>
      intro hi
      have known := ih (by omega)
      by_cases top : i+1 = n
      · have move : P (i+1) (i+1) ↔ P i i := by
          apply route hi hi
          unfold evenLow
          dsimp only
          split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
            first | omega | (constructor <;> omega)
        exact move.mpr known
      · have move : P (i+1) (i+1) ↔ P (i+2) i := by
          apply route hi hi
          have ne : i+1 ≠ h-1 := top
          simp [evenLow, ne, Nat.succ_eq_add_one, Nat.add_assoc]
        have finish := upper (p:=i) (q:=i+2) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at finish
        exact move.mpr ((swap (by omega) (by omega)).mpr (finish.mpr known))
  have adjacent : ∀ i, i+1 ≤ n → P i (i+1) := by
    suffices ∀ d i, n-i=d → i+1 ≤ n → P i (i+1) from
      fun i hi => this (n-i) i rfl hi
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd hi
      by_cases top : i+1 = n
      · have move : P i (i+1) ↔ P n n := by
          apply route (by omega) hi
          unfold evenLow
          dsimp only
          split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;>
            first | omega | (constructor <;> omega)
        exact move.mpr (diag n le_rfl)
      · have move : P i (i+1) ↔ P (i+2) (i+1) := by
          apply route (by omega) hi
          unfold evenLow
          dsimp only
          split_ifs <;> first | rfl | omega
        have next := ih (n-(i+1)) (by omega) (i+1) rfl (by omega)
        exact move.mpr ((swap (by omega) (by omega)).mpr next)
  have upperAll {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) : P p q := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases same : q=p
      · subst q
        exact diag p hq
      by_cases near : q=p+1
      · subst q
        exact adjacent p hq
      exact (upper (by omega) hq).mpr (ih (q-2) (by omega) (by omega) (by omega))
  intro p q hp hq
  by_cases sense : p ≤ q
  · exact upperAll sense (by omega)
  · exact (swap (by omega) (by omega)).mpr (upperAll (by omega) (by omega))

/- In the odd square, row and column moves preserve the parity of the moving coordinate. The boundary joins the resulting paths along the two diagonals. -/

theorem parity_interval (P : ℕ → Prop) (low high : ℕ)
    (step : ∀ i, low ≤ i → i+2 ≤ high → (P i ↔ P (i+2))) :
    ∀ a b, low ≤ a → a ≤ b → b ≤ high → a % 2 = b % 2 → (P a ↔ P b) := by
  intro a b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro ha hab hb he
    by_cases same : a=b
    · subst b
      rfl
    · have move := ih (b-2) (by omega) ha (by omega) (by omega) (by omega)
      have last := step (b-2) (by omega) (by omega)
      have eq : b-2+2=b := by omega
      rw [eq] at last
      exact move.trans last

theorem odd_square_connected {h : ℕ} (hh : 4 ≤ h) (P : ℕ → ℕ → Prop)
    (zero : P 0 0)
    (edge : ∀ p q, p < h → q < h →
      (P p q ↔ P (oddLow h p q).1 (oddLow h p q).2)) :
    ∀ p q, p < h → q < h → P p q := by
  let n := h-1
  let D := fun i => P i i
  let U := fun i => P i (i+1)
  have route {p q r s : ℕ} (hp : p ≤ n) (hq : q ≤ n)
      (he : oddLow h p q = (r,s)) : P p q ↔ P r s := by
    simpa only [he] using edge p q (by omega) (by omega)
  have row {p a b : ℕ} (ha : p ≤ a) (hab : a ≤ b) (hb : b < n)
      (par : a % 2 = b % 2) : P p a ↔ P p b := by
    apply parity_interval (P p) p (n-1) _ a b ha hab (by omega) par
    intro i hi hib
    have go : P p (i+2) ↔ P p i := by
      apply route (by omega) (by omega)
      change i+2 ≤ h-1-1 at hib
      have h1 : p ≠ h-1 := by omega
      have h2 : i+2 ≠ 0 := by omega
      have h3 : p ≠ h-1-1 := by omega
      have h4 : i+2 ≠ h-1 := by omega
      have h5 : ¬ i+2 ≤ p+1 := by omega
      simp only [oddLow, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
        Nat.add_sub_cancel]
    exact go.symm
  have col {q a b : ℕ} (ha : q ≤ a+1) (hab : a ≤ b) (hb : b ≤ n)
      (h0 : 0 < q) (hq : q < n) (par : a % 2 = b % 2) : P a q ↔ P b q := by
    apply parity_interval (fun i => P i q) (q-1) n _ a b (by omega) hab hb par
    intro i hi hib
    apply route (by omega) (by omega)
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have lastRow {q : ℕ} (hq : q+1 < n) : P n q ↔ P (q+1) (n-1) := by
    apply route le_rfl (by omega)
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have penultimateRow {q : ℕ} (hq : q < n) (h0 : 0 < q) : P (n-1) q ↔ P (q-1) n := by
    apply route (by omega) (by omega)
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have lastCol {p : ℕ} (hp : p+1 < n) (h0 : 0 < p) : P p n ↔ P (p-1) (n-2) := by
    apply route (by omega) le_rfl
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have rowZeroEnd : P 0 n ↔ P 0 (n-1) := by
    apply route (by omega) le_rfl
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have colZero : ∀ a, a ≤ n → P a 0 := by
    intro a
    induction a with
    | zero => intro _; exact zero
    | succ a ih =>
      intro ha
      have move : P a 0 ↔ P (a+1) 0 := by
        apply route (by omega) (by omega)
        unfold oddLow
        dsimp only
        split_ifs <;> first | rfl | omega
      exact move.mp (ih (by omega))
  have corner : P (n-1) n ↔ D (n-2) := by
    apply route (by omega) le_rfl
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have cornerNext : D n ↔ P (n-1) n := by
    apply route le_rfl le_rfl
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have edgeToCorner : P n (n-1) ↔ D n := by
    apply route le_rfl (by omega)
    unfold oddLow
    dsimp only
    split_ifs <;> first | rfl | omega
  have dNext {i : ℕ} (hi : 0 < i) (hb : i+2 ≤ n) (par : i % 2 = n % 2) :
      D i ↔ D (i+1) := by
    exact (col (q:=i) (a:=i) (b:=n) (by omega) (by omega) le_rfl hi (by omega) par).trans
      ((lastRow (by omega)).trans ((row (p:=i+1) (a:=i+1) (b:=n-1) le_rfl
        (by omega) (by omega) (by omega)).symm))
  have dToU {i : ℕ} (hi : 2 ≤ i) (hb : i < n) (par : i % 2 ≠ n % 2) :
      D i ↔ U (i-2) := by
    have tail := row (p:=i-2) (a:=i-2+1) (b:=n-2)
      (by omega) (by omega) (by omega) (by omega)
    have e : i-1-1=i-2 := by omega
    exact (col (q:=i) (a:=i) (b:=n-1) (by omega) (by omega) (by omega)
      (by omega) hb (by omega)).trans
      ((penultimateRow hb (by omega)).trans ((lastCol (p:=i-1) (by omega) (by omega)).trans
        (by simpa only [e] using tail.symm)))
  have uToD {i : ℕ} (hi : 0 < i) (hb : i+2 ≤ n) (par : i % 2 ≠ n % 2) :
      U i ↔ D (i-1) := by
    have middle := penultimateRow (q:=i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at middle
    exact (col (q:=i+1) (a:=i) (b:=n-1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans
      (middle.trans ((lastCol (p:=i) (by omega) hi).trans
        ((row (p:=i-1) (a:=i-1) (b:=n-2) le_rfl (by omega) (by omega) (by omega)).symm)))
  have uNext {i : ℕ} (hb : i+3 ≤ n) (par : i % 2 = n % 2) :
      U i ↔ U (i+2) := by
    exact (col (q:=i+1) (a:=i) (b:=n) le_rfl (by omega) le_rfl (by omega)
      (by omega) par).trans
      ((lastRow (q:=i+1) (by omega)).trans
        ((row (p:=i+2) (a:=i+2+1) (b:=n-1) (by omega) (by omega) (by omega) (by omega)).symm))
  have uZeroOdd (par : n % 2 = 1) : U 0 := by
    have path := col (q:=1) (a:=0) (b:=n-1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have tail := row (p:=0) (a:=0) (b:=n-1) le_rfl (by omega) (by omega) (by omega)
    exact (path.trans ((penultimateRow (q:=1) (by omega) (by omega)).trans
      (rowZeroEnd.trans tail.symm))).mpr zero
  have diagOne : D 1 := by
    by_cases par : n % 2 = 0
    · have tail := row (p:=1) (a:=1) (b:=n-1) le_rfl (by omega) (by omega) (by omega)
      exact tail.mpr ((lastRow (q:=0) (by omega)).mp (colZero n le_rfl))
    · have move := dNext (i:=1) (by omega) (by omega) (by omega)
      have next := dToU (i:=2) (by omega) (by omega) (by omega)
      exact (move.trans next).mpr (uZeroOdd (by omega))
  have alignedDiag : ∀ i, i ≤ n → i % 2 = n % 2 → D i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi par
      by_cases base : i=0 ∨ i=1
      · rcases base with rfl | rfl
        · exact zero
        · exact diagOne
      have prev : D (i-2) := ih (i-2) (by omega) (by omega) (by omega)
      by_cases top : i=n
      · subst i
        exact (cornerNext.trans corner).mpr prev
      · have mid := dToU (i:=i+1) (by omega) (by omega) (by omega)
        have e : i+1-2=i-1 := by omega
        rw [e] at mid
        have last := uToD (i:=i-1) (by omega) (by omega) (by omega)
        have e' : i-1-1=i-2 := by omega
        change U (i-1) ↔ D (i-1-1) at last
        rw [e'] at last
        exact ((dNext (by omega) (by omega) par).trans (mid.trans last)).mpr prev
  have diag : ∀ i, i ≤ n → D i := by
    intro i hi
    by_cases par : i % 2 = n % 2
    · exact alignedDiag i hi par
    by_cases base : i=0 ∨ i=1 ∨ i=2
    · rcases base with rfl | rfl | rfl
      · exact zero
      · exact diagOne
      · exact (dToU (i:=2) (by omega) (by omega) par).mpr (uZeroOdd (by omega))
    have next := dToU (i:=i) (by omega) (by omega) par
    have last := uToD (i:=i-2) (by omega) (by omega) (by omega)
    exact (next.trans last).mpr (alignedDiag (i-2-1) (by omega) (by omega))
  have alignedU : ∀ d i, n-i=d → i+1 ≤ n → i % 2 = n % 2 → U i := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd hi par
      by_cases top : i+2=n
      · have last := col (q:=i+1) (a:=i) (b:=n) le_rfl (by omega) le_rfl
          (by omega) (by omega) par
        have e : i+1=n-1 := by omega
        rw [e] at last
        have known := (last.trans edgeToCorner).mpr (diag n le_rfl)
        simpa only [U, e] using known
      · exact (uNext (by omega) par).mpr (ih (n-(i+2)) (by omega) (i+2) rfl (by omega) (by omega))
  have adjacent : ∀ i, i+1 ≤ n → U i := by
    intro i hi
    by_cases par : i % 2 = n % 2
    · exact alignedU (n-i) i rfl hi par
    by_cases top : i+1=n
    · have e : i=n-1 := by omega
      change P i (i+1)
      rw [top, e]
      exact corner.mpr (diag (n-2) (by omega))
    by_cases base : i=0
    · subst i
      exact uZeroOdd (by omega)
    · exact (uToD (by omega) (by omega) par).mpr (diag (i-1) (by omega))
  have upper {p q : ℕ} (hpq : p ≤ q) (hq : q < n) : P p q := by
    by_cases par : p % 2 = q % 2
    · exact (row (p:=p) (a:=p) (b:=q) le_rfl hpq hq par).mp (diag p (by omega))
    · exact (row (p:=p) (a:=p+1) (b:=q) (by omega) (by omega) hq (by omega)).mp
        (adjacent p (by omega))
  intro p q hp hq
  by_cases top : q=n
  · subst q
    by_cases corner1 : p=n
    · subst p
      exact diag n le_rfl
    by_cases corner2 : p=n-1
    · subst p
      exact corner.mpr (diag (n-2) (by omega))
    by_cases base : p=0
    · subst p
      exact rowZeroEnd.mpr (upper (by omega) (by omega))
    · exact (lastCol (by omega) (by omega)).mpr (upper (by omega) (by omega))
  by_cases lower : q ≤ p
  · by_cases base : q=0
    · subst q
      exact colZero p (by omega)
    by_cases par : q % 2 = p % 2
    · exact (col (q:=q) (a:=q) (b:=p) (by omega) lower (by omega) (by omega)
        (by omega) par).mp (diag q (by omega))
    · have e : q-1+1=q := by omega
      have known := adjacent (q-1) (by omega)
      change P (q-1) (q-1+1) at known
      rw [e] at known
      exact (col (q:=q) (a:=q-1) (b:=p) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).mp known
  · exact upper (by omega) (by omega)

/- It suffices to rule out a return at the period candidate divided by each of its prime divisors. -/

theorem full_of_period_eq_card {α : Type*} [Fintype α] {f : α → α} {z : α}
    (full : Function.minimalPeriod f z = Fintype.card α) :
    ∀ x : α, ∃ k : ℕ, f^[k] z = x := by
  let orbit := fun i : Fin (Fintype.card α) => f^[i.val] z
  have unique : Function.Injective orbit := by
    intro i j eq
    apply Fin.ext
    have hi : i.val < Function.minimalPeriod f z := by rw [full]; exact i.isLt
    have hj : j.val < Function.minimalPeriod f z := by rw [full]; exact j.isLt
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp eq
  have onto : Function.Surjective orbit := by
    by_contra h
    have lt := Fintype.card_lt_of_injective_not_surjective orbit unique h
    rw [Fintype.card_fin] at lt
    exact (lt_irrefl _ lt)
  intro x
  obtain ⟨i, hi⟩ := onto x
  exact ⟨i.val, hi⟩

theorem full_of_prime_checks {m : ℕ} [NeZero m]
    (finish : (advance m)^[m^3] (0,0,0) = (0,0,0))
    (tests : ∀ p : ℕ, Nat.Prime p → p ∣ m → (advance m)^[m^3/p] (0,0,0) ≠ (0,0,0)) :
    ∀ x : ZMod m × ZMod m × ZMod m, ∃ k : ℕ, (step m)^[k] (0,0,0) = x := by
  let origin : ℕ × ℕ × ℕ := (0,0,0)
  let z := castState m origin
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hs : Bounded m origin := ⟨hpos,hpos,hpos⟩
  have periodic : Function.IsPeriodicPt (step m) (m^3) z := by
    change (step m)^[m^3] z = z
    rw [← cast_iterate hs, finish]
  let d := Function.minimalPeriod (step m) z
  have divides : d ∣ m^3 := periodic.minimalPeriod_dvd
  have full : d = m^3 := by
    by_contra ne
    obtain ⟨k, hk⟩ := divides
    have kon : k ≠ 1 := by
      intro eq
      apply ne
      simpa [eq] using hk.symm
    let p := k.minFac
    have prime : Nat.Prime p := Nat.minFac_prime kon
    have pk : p ∣ k := Nat.minFac_dvd k
    have pd : d*p ∣ m^3 := hk ▸ Nat.mul_dvd_mul_left d pk
    have pm3 : p ∣ m^3 := (dvd_mul_left p d).trans pd
    have pm : p ∣ m := prime.dvd_of_dvd_pow pm3
    have testDiv : d ∣ m^3/p := (Nat.dvd_div_iff_mul_dvd pm3).2
      (by simpa only [Nat.mul_comm p d] using pd)
    have htest := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr testDiv
    have ztest : castState m ((advance m)^[m^3/p] origin) = z :=
      (cast_iterate hs _).trans htest
    have et := congrArg readState ztest
    rw [read_castState (advance_iter_bounded hs _), read_castState hs] at et
    exact tests p prime pm et
  have hf : Function.minimalPeriod (step m) z = Fintype.card (ZMod m × ZMod m × ZMod m) := by
    calc
      _ = m^3 := full
      _ = _ := by simp only [Fintype.card_prod, ZMod.card]; ring
  simpa only [z, origin, castState, Nat.cast_zero] using full_of_period_eq_card hf

/- Explicit short iterate calculations for moduli below eight. -/

theorem advance_1_1 : (advance 1)^[1] (0, 0, 0) = (0, 0, 0) := by
  rfl

theorem advance_2_8 : (advance 2)^[8] (0, 0, 0) = (0, 0, 0) := by
  rfl

theorem advance_3_27 : (advance 3)^[27] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (advance 3)^[16] (0, 0, 0) = (0, 1, 2) := rfl
  have e2 : (advance 3)^[11] (0, 1, 2) = (0, 0, 0) := rfl
  rw [show 27 = 11 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2]

theorem advance_4_64 : (advance 4)^[64] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (advance 4)^[16] (0, 0, 0) = (3, 1, 0) := rfl
  have e2 : (advance 4)^[16] (3, 1, 0) = (1, 3, 2) := rfl
  have e3 : (advance 4)^[16] (1, 3, 2) = (3, 1, 2) := rfl
  have e4 : (advance 4)^[16] (3, 1, 2) = (0, 0, 0) := rfl
  rw [show 64 = 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4]

theorem advance_5_125 : (advance 5)^[125] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (advance 5)^[16] (0, 0, 0) = (4, 0, 4) := rfl
  have e2 : (advance 5)^[16] (4, 0, 4) = (4, 2, 2) := rfl
  have e3 : (advance 5)^[16] (4, 2, 2) = (1, 0, 2) := rfl
  have e4 : (advance 5)^[16] (1, 0, 2) = (3, 2, 0) := rfl
  have e5 : (advance 5)^[16] (3, 2, 0) = (0, 2, 3) := rfl
  have e6 : (advance 5)^[16] (0, 2, 3) = (4, 2, 4) := rfl
  have e7 : (advance 5)^[16] (4, 2, 4) = (0, 3, 3) := rfl
  have e8 : (advance 5)^[13] (0, 3, 3) = (0, 0, 0) := rfl
  rw [show 125 = 13 + 16 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7, e8]

theorem advance_6_216 : (advance 6)^[216] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (advance 6)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (advance 6)^[16] (4, 5, 5) = (4, 1, 2) := rfl
  have e3 : (advance 6)^[16] (4, 1, 2) = (4, 5, 2) := rfl
  have e4 : (advance 6)^[16] (4, 5, 2) = (2, 1, 2) := rfl
  have e5 : (advance 6)^[16] (2, 1, 2) = (4, 1, 5) := rfl
  have e6 : (advance 6)^[16] (4, 1, 5) = (5, 1, 2) := rfl
  have e7 : (advance 6)^[16] (5, 1, 2) = (0, 4, 3) := rfl
  have e8 : (advance 6)^[16] (0, 4, 3) = (2, 1, 4) := rfl
  have e9 : (advance 6)^[16] (2, 1, 4) = (4, 2, 5) := rfl
  have e10 : (advance 6)^[16] (4, 2, 5) = (0, 2, 2) := rfl
  have e11 : (advance 6)^[16] (0, 2, 2) = (0, 4, 5) := rfl
  have e12 : (advance 6)^[16] (0, 4, 5) = (0, 2, 0) := rfl
  have e13 : (advance 6)^[16] (0, 2, 0) = (4, 3, 5) := rfl
  have e14 : (advance 6)^[8] (4, 3, 5) = (0, 0, 0) := rfl
  rw [show 216 = 8 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem advance_7_343 : (advance 7)^[343] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (advance 7)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (advance 7)^[16] (4, 5, 5) = (3, 1, 2) := rfl
  have e3 : (advance 7)^[16] (3, 1, 2) = (5, 6, 0) := rfl
  have e4 : (advance 7)^[16] (5, 6, 0) = (2, 5, 1) := rfl
  have e5 : (advance 7)^[16] (2, 5, 1) = (1, 5, 4) := rfl
  have e6 : (advance 7)^[16] (1, 5, 4) = (1, 0, 6) := rfl
  have e7 : (advance 7)^[16] (1, 0, 6) = (2, 3, 5) := rfl
  have e8 : (advance 7)^[16] (2, 3, 5) = (5, 3, 0) := rfl
  have e9 : (advance 7)^[16] (5, 3, 0) = (0, 1, 3) := rfl
  have e10 : (advance 7)^[16] (0, 1, 3) = (5, 6, 4) := rfl
  have e11 : (advance 7)^[16] (5, 6, 4) = (3, 0, 1) := rfl
  have e12 : (advance 7)^[16] (3, 0, 1) = (3, 5, 0) := rfl
  have e13 : (advance 7)^[16] (3, 5, 0) = (0, 5, 0) := rfl
  have e14 : (advance 7)^[16] (0, 5, 0) = (2, 4, 3) := rfl
  have e15 : (advance 7)^[16] (2, 4, 3) = (2, 0, 6) := rfl
  have e16 : (advance 7)^[16] (2, 0, 6) = (2, 3, 6) := rfl
  have e17 : (advance 7)^[16] (2, 3, 6) = (4, 2, 0) := rfl
  have e18 : (advance 7)^[16] (4, 2, 0) = (5, 3, 3) := rfl
  have e19 : (advance 7)^[16] (5, 3, 3) = (0, 5, 3) := rfl
  have e20 : (advance 7)^[16] (0, 5, 3) = (2, 0, 2) := rfl
  have e21 : (advance 7)^[16] (2, 0, 2) = (4, 6, 6) := rfl
  have e22 : (advance 7)^[7] (4, 6, 6) = (0, 0, 0) := rfl
  rw [show 343 = 7 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]

theorem advance_2_4 : (advance 2)^[4] (0, 0, 0) = (0, 1, 1) := by
  rfl

theorem advance_3_9 : (advance 3)^[9] (0, 0, 0) = (0, 2, 2) := by
  rfl

theorem advance_4_32 : (advance 4)^[32] (0, 0, 0) = (1, 3, 2) := by
  have e1 : (advance 4)^[16] (0, 0, 0) = (3, 1, 0) := rfl
  have e2 : (advance 4)^[16] (3, 1, 0) = (1, 3, 2) := rfl
  rw [show 32 = 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2]

theorem advance_5_25 : (advance 5)^[25] (0, 0, 0) = (1, 3, 1) := by
  have e1 : (advance 5)^[16] (0, 0, 0) = (4, 0, 4) := rfl
  have e2 : (advance 5)^[9] (4, 0, 4) = (1, 3, 1) := rfl
  rw [show 25 = 9 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2]

theorem advance_6_108 : (advance 6)^[108] (0, 0, 0) = (2, 5, 3) := by
  have e1 : (advance 6)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (advance 6)^[16] (4, 5, 5) = (4, 1, 2) := rfl
  have e3 : (advance 6)^[16] (4, 1, 2) = (4, 5, 2) := rfl
  have e4 : (advance 6)^[16] (4, 5, 2) = (2, 1, 2) := rfl
  have e5 : (advance 6)^[16] (2, 1, 2) = (4, 1, 5) := rfl
  have e6 : (advance 6)^[16] (4, 1, 5) = (5, 1, 2) := rfl
  have e7 : (advance 6)^[12] (5, 1, 2) = (2, 5, 3) := rfl
  rw [show 108 = 12 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7]

theorem advance_6_72 : (advance 6)^[72] (0, 0, 0) = (4, 3, 3) := by
  have e1 : (advance 6)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (advance 6)^[16] (4, 5, 5) = (4, 1, 2) := rfl
  have e3 : (advance 6)^[16] (4, 1, 2) = (4, 5, 2) := rfl
  have e4 : (advance 6)^[16] (4, 5, 2) = (2, 1, 2) := rfl
  have e5 : (advance 6)^[8] (2, 1, 2) = (4, 3, 3) := rfl
  rw [show 72 = 8 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5]

theorem advance_7_49 : (advance 7)^[49] (0, 0, 0) = (6, 0, 5) := by
  have e1 : (advance 7)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (advance 7)^[16] (4, 5, 5) = (3, 1, 2) := rfl
  have e3 : (advance 7)^[16] (3, 1, 2) = (5, 6, 0) := rfl
  have e4 : (advance 7)^[1] (5, 6, 0) = (6, 0, 5) := rfl
  rw [show 49 = 1 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4]

def Full (m : ℕ) : Prop :=
  ∀ x : ZMod m × ZMod m × ZMod m, ∃ k : ℕ, (step m)^[k] (0,0,0) = x

theorem small_full {m : ℕ} (hm : 1 ≤ m) (hb : m < 8) : Full m := by
  letI : NeZero m := ⟨by omega⟩
  apply full_of_prime_checks
  · interval_cases m
    · exact advance_1_1
    · exact advance_2_8
    · exact advance_3_27
    · exact advance_4_64
    · exact advance_5_125
    · exact advance_6_216
    · exact advance_7_343
  · intro p prime pd
    have lower := prime.two_le
    have upper := Nat.le_of_dvd (by omega : 0 < m) pd
    interval_cases m <;> interval_cases p <;> norm_num at prime <;> norm_num at pd
    · rw [show 2^3/2=4 by rfl, advance_2_4]; decide
    · rw [show 3^3/3=9 by rfl, advance_3_9]; decide
    · rw [show 4^3/2=32 by rfl, advance_4_32]; decide
    · rw [show 5^3/5=25 by rfl, advance_5_25]; decide
    · rw [show 6^3/2=108 by rfl, advance_6_108]; decide
    · rw [show 6^3/3=72 by rfl, advance_6_72]; decide
    · rw [show 7^3/7=49 by rfl, advance_7_49]; decide

theorem full_from_square {m h : ℕ} [NeZero m] {next : ℕ → ℕ → ℕ × ℕ}
    (hm : h ≤ m)
    (triangles : NoMarkedTriangle m)
    (enter : ∀ p q, InSection m p q → ToLow m h p q)
    (move : ∀ p q, p < h → q < h →
      Reach m (p,q,0) ((next p q).1,(next p q).2,0))
    (connected : ∀ P : ℕ → ℕ → Prop, P 0 0 →
      (∀ p q, p < h → q < h → (P p q ↔ P (next p q).1 (next p q).2)) →
      ∀ p q, p < h → q < h → P p q) : Full m := by
  let inOrbit := fun p q => Reach m (0,0,0) (p,q,0)
  have pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have allLow : ∀ p q, p < h → q < h → inOrbit p q := by
    apply connected inOrbit (Reach.refl _ _)
    intro p q hp hq
    have r := move p q hp hq
    have start : Bounded m (p,q,0) := ⟨lt_of_lt_of_le hp hm,lt_of_lt_of_le hq hm,pos⟩
    have finish : Bounded m ((next p q).1,(next p q).2,0) := by
      obtain ⟨k, eq⟩ := r
      rw [← eq]
      exact advance_iter_bounded start k
    exact ⟨fun h => h.trans r, fun h => h.trans (r.symm start finish)⟩
  intro x
  have bounded := readState_bounded x
  obtain ⟨p,q,hp,hq,hu,walk⟩ := reach_post_drop triangles bounded
  obtain ⟨a,b,ha,hb,tail⟩ := enter p q ⟨hp,hq,hu⟩
  have boundLow : Bounded m (a,b,0) := ⟨lt_of_lt_of_le ha hm,lt_of_lt_of_le hb hm,pos⟩
  obtain ⟨k,eq⟩ := (allLow a b ha hb).trans ((walk.trans tail).symm bounded boundLow)
  refine ⟨k, ?_⟩
  have H := cast_iterate (m:=m) (s:=(0,0,0)) ⟨pos,pos,pos⟩ k
  rw [eq, cast_readState] at H
  simpa only [castState, Nat.cast_zero] using H.symm

theorem full_even {h : ℕ} (hh : 4 ≤ h) : Full (2*h) := by
  letI : NeZero (2*h) := ⟨by omega⟩
  refine full_from_square (h:=h) (next:=evenLow h) (by omega) (no_marked_triangle_even h)
    (fun _ _ hs => reach_evenToLow hh hs) ?_ (even_square_connected hh)
  intro p q hp hq
  have hs : InSection (2*h) p q :=
    ⟨by omega, by omega, (bump_even_one (by omega) (by omega)).2 (by omega)⟩
  exact reach_evenLow hh hs hp hq

theorem full_odd {h : ℕ} (hh : 4 ≤ h) : Full (2*h+1) := by
  letI : NeZero (2*h+1) := ⟨by omega⟩
  refine full_from_square (h:=h) (next:=oddLow h) (by omega) (no_marked_triangle_odd h (by omega))
    (fun _ _ hs => reach_oddToLow hh hs) ?_ (odd_square_connected hh)
  intro p q hp hq
  have hs : InSection (2*h+1) p q :=
    ⟨by omega, by omega, (bump_odd_one (by omega) (by omega)).2 (by omega)⟩
  exact reach_oddLow hh hs hp hq

end OMA.Mo510810

open OMA.Mo510810

theorem OMA.solution : type_of% @OMA.S_mo_510810.main := by
  intro m hm
  change Full m
  by_cases small : m < 8
  · exact small_full hm small
  have large : 8 ≤ m := by omega
  obtain ⟨h, eh⟩ : ∃ h : ℕ, m = 2*h ∨ m = 2*h+1 := ⟨m/2, by omega⟩
  rcases eh with rfl | rfl
  · exact full_even (by omega)
  · exact full_odd (by omega)
