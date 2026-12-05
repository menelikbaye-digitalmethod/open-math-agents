import OMAStatements.S_oeis_a329233

namespace Grasshopper

open OMA.S_oeis_a329233

/-- Minimum odd sum of two positive factors whose product is divisible by the modulus. -/
def bound : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | n + 2 => 3 * bound n

lemma bound_le_pow (n : ℕ) : bound n ≤ 3 ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [bound, show n + 2 + 1 = (n + 1) + 2 by omega, pow_add]
    linarith

lemma sum_bound (n x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hp : (x + y) % 2 = 1) (hd : 3 ^ n ∣ x * y) : bound n ≤ x + y := by
  induction n using Nat.twoStepInduction generalizing x y with
  | zero =>
    change 3 ≤ x + y
    omega
  | one =>
    change 5 ≤ x + y
    rw [pow_one] at hd
    rcases Nat.prime_three.dvd_mul.mp hd with h | h <;> omega
  | more n ih _ =>
    rw [bound]
    have hlarge : 3 * bound n ≤ 3 ^ (n + 2) := by
      rw [pow_succ]
      linarith [bound_le_pow n]
    -- Removing a factor of three from each side reduces the exponent by two.
    -- If one side is coprime to three, the other contains the full prime power.
    by_cases h₁ : 3 ∣ x
    · by_cases h₂ : 3 ∣ y
      · obtain ⟨u, rfl⟩ := h₁
        obtain ⟨v, rfl⟩ := h₂
        have huv : 3 ^ n ∣ u * v := by
          rw [pow_add] at hd
          have hd' : 9 * 3 ^ n ∣ 9 * (u * v) := by
            convert hd using 1 <;> ring
          exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) hd')
        have hsmall := ih u v (by omega) (by omega) (by omega) huv
        omega
      · have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h₂).pow_left (n + 2)
        have hle := Nat.le_of_dvd hx (hc.dvd_of_dvd_mul_right hd)
        omega
    · have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h₁).pow_left (n + 2)
      have hle := Nat.le_of_dvd hy (hc.dvd_of_dvd_mul_left hd)
      omega

lemma bound_attained (n : ℕ) : ∃ x y : ℕ,
    0 < x ∧ x < y ∧ x + y = bound n ∧ x * y = 2 * 3 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, 2, by decide⟩
  | one => exact ⟨2, 3, by decide⟩
  | more n ih _ =>
    obtain ⟨x, y, hx, hxy, hs, hm⟩ := ih
    refine ⟨3 * x, 3 * y, by omega, by omega, ?_, ?_⟩
    · rw [bound, ← hs]
      ring
    · rw [pow_add]
      calc
        3 * x * (3 * y) = 9 * (x * y) := by ring
        _ = _ := by rw [hm]; ring

lemma bound_b (k : ℕ) : bound (k + 1) = 2 * (b k + 1) + 1 := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, bound, ih, b]
    ring

def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + (k + 1)

lemma twice_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri, Nat.mul_add, ih]; ring

lemma twice_diff (s d : ℕ) :
    2 * tri (s + d) = 2 * tri s + d * (s + d + s + 1) := by
  rw [twice_tri, twice_tri]
  ring

lemma collision_bound {s t n : ℕ} (hst : s < t)
    (he : (tri s : ZMod (3 ^ n)) = (tri t : ZMod (3 ^ n))) :
    bound n ≤ 2 * t + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst.le
  have hm := ((ZMod.natCast_eq_natCast_iff ..).mp he).mul_left 2
  have hf := twice_diff s d
  have hdiv : 3 ^ n ∣ d * (s + d + s + 1) := by
    have hle : 2 * tri s ≤ 2 * tri (s + d) := by omega
    have hdiv' := (Nat.modEq_iff_dvd' hle).mp hm
    rwa [hf, Nat.add_sub_cancel_left] at hdiv'
  have hmin := sum_bound n d (s + d + s + 1) (by omega) (by omega) (by omega) hdiv
  omega

lemma first_collision {n t : ℕ} (ht : bound n = 2 * t + 1) :
    ∃ s < t, (tri s : ZMod (3 ^ n)) = (tri t : ZMod (3 ^ n)) := by
  obtain ⟨x, y, hx, hxy, hs, hm⟩ := bound_attained n
  let s := t - x
  have htx : s + x = t := by dsimp [s]; omega
  have hty : s + x + s + 1 = y := by omega
  have hf := twice_diff s x
  rw [hty, htx, hm] at hf
  have he : tri t = tri s + 3 ^ n := by omega
  refine ⟨s, by omega, ?_⟩
  rw [he, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _), add_zero]

lemma b_succ_nonzero (k : ℕ) : (b k : ZMod 3) + 1 ≠ 0 := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k => simp [b, show (3 : ZMod 3) = 0 by decide]

lemma twice_tri_mod (m j : ℕ) :
    (2 : ZMod m) * (tri j : ZMod m) = (j : ZMod m) * (j + 1) := by
  simpa using congrArg (fun z : ℕ => (z : ZMod m)) (twice_tri j)

-- At the collision step t, twice the counterclockwise position is t² modulo three.
-- It is one, whereas twice a triangular position is always zero or two.
lemma ccw_fresh (k j : ℕ) :
    (tri (b k) : ZMod (3 ^ (k + 1))) - ((b k + 1 : ℕ) : ZMod (3 ^ (k + 1))) ≠
      (tri j : ZMod (3 ^ (k + 1))) := by
  intro he
  have hdiv : 3 ∣ 3 ^ (k + 1) := by simp [pow_succ]
  have hm := congrArg (ZMod.castHom hdiv (ZMod 3)) he
  simp only [map_sub, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one] at hm
  have hexcl : ∀ u v : ZMod 3, u + 1 ≠ 0 →
      u * (u + 1) - 2 * (u + 1) ≠ v * (v + 1) := by decide
  apply hexcl (b k) j (b_succ_nonzero k)
  rw [← twice_tri_mod, ← twice_tri_mod, ← mul_sub, hm]

/-- The position and the set of visited sites after following the clockwise path. -/
def tracked (m k : ℕ) : Prop :=
  (st m k).1 = (tri k : ZMod m) ∧ ∀ z : ZMod m,
    0 < (st m k).2 z ↔ ∃ j ≤ k, (tri j : ZMod m) = z

lemma cw_position {m k : ℕ} (h : tracked m k) :
    (st m k).1 + ((k + 1 : ℕ) : ZMod m) = (tri (k + 1) : ZMod m) := by
  simp only [h.1, tri, Nat.cast_add]

lemma cw_empty {n k : ℕ} (hk : 2 * (k + 1) + 1 < bound n) (h : tracked (3 ^ n) k) :
    (st (3 ^ n) k).2 ((st (3 ^ n) k).1 + ((k + 1 : ℕ) : ZMod (3 ^ n))) = 0 := by
  by_contra! hn
  obtain ⟨j, hj, he⟩ := (h.2 _).mp (Nat.pos_of_ne_zero hn)
  rw [cw_position h] at he
  have := collision_bound (show j < k + 1 by omega) he
  omega

lemma tracked_before (n k : ℕ) (hk : 2 * k + 1 < bound n) : tracked (3 ^ n) k := by
  induction k with
  | zero =>
    refine ⟨by simp [st, tri], fun z => ?_⟩
    by_cases hz : z = 0 <;> simp [st, tri, hz, eq_comm]
  | succ k ih =>
    have h := ih (by omega)
    have hz := cw_empty hk h
    have hstep : st (3 ^ n) (k + 1) =
        ((tri (k + 1) : ZMod (3 ^ n)), Function.update (st (3 ^ n) k).2 (tri (k + 1)) 1) := by
      rw [st]
      rw [cw_position h] at hz
      simp only [cw_position h, hz, Nat.not_lt_zero, if_false, zero_add]
    unfold tracked
    rw [hstep]
    refine ⟨rfl, fun z => ?_⟩
    change 0 < Function.update (st (3 ^ n) k).2 (tri (k + 1) : ZMod (3 ^ n)) 1 z ↔ _
    by_cases he : z = (tri (k + 1) : ZMod (3 ^ n))
    · subst z
      rw [Function.update_self]
      exact iff_of_true (by decide) ⟨k + 1, le_rfl, rfl⟩
    · rw [Function.update_of_ne he, h.2]
      constructor
      · rintro ⟨j, hj, hjz⟩
        exact ⟨j, by omega, hjz⟩
      · rintro ⟨j, hj, hjz⟩
        have hj' : j ≠ k + 1 := by rintro rfl; exact he hjz.symm
        exact ⟨j, by omega, hjz⟩

lemma walk_result (k : ℕ) : a (3 ^ (k + 1)) = b k + 1 := by
  let m := 3 ^ (k + 1)
  let r := b k
  let turns := {t : ℕ | 1 ≤ t ∧ (st m (t - 1)).2 ((st m (t - 1)).1 - (t : ZMod m)) <
      (st m (t - 1)).2 ((st m (t - 1)).1 + (t : ZMod m))}
  change sInf turns = r + 1
  have hb : bound (k + 1) = 2 * (r + 1) + 1 := bound_b k
  have h : tracked m r := tracked_before (k + 1) r (by omega)
  have hin : r + 1 ∈ turns := by
    refine ⟨by omega, ?_⟩
    change (st m r).2 ((st m r).1 - ((r + 1 : ℕ) : ZMod m)) <
      (st m r).2 ((st m r).1 + ((r + 1 : ℕ) : ZMod m))
    have hz : (st m r).2 ((st m r).1 - ((r + 1 : ℕ) : ZMod m)) = 0 := by
      by_contra! hn
      obtain ⟨j, _, he⟩ := (h.2 _).mp (Nat.pos_of_ne_zero hn)
      rw [h.1] at he
      exact ccw_fresh k j he.symm
    rw [hz, cw_position h, h.2]
    obtain ⟨j, hj, he⟩ := first_collision hb
    exact ⟨j, by omega, he⟩
  apply le_antisymm (Nat.sInf_le hin)
  suffices hmin : ∀ t ∈ turns, r + 1 ≤ t from hmin _ (Nat.sInf_mem ⟨_, hin⟩)
  intro t ht
  obtain ⟨htpos, htturn⟩ := ht
  by_contra! hlt
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hsmall : 2 * (p + 1) + 1 < bound (k + 1) := by omega
  have hp := tracked_before (k + 1) p (by omega)
  have hz := cw_empty hsmall hp
  change (st m p).2 _ < (st m p).2 ((st m p).1 + ((p + 1 : ℕ) : ZMod m)) at htturn
  rw [show (st m p).2 ((st m p).1 + ((p + 1 : ℕ) : ZMod m)) = 0 from hz] at htturn
  exact Nat.not_lt_zero _ htturn

end Grasshopper

theorem OMA.solution : type_of% @OMA.S_oeis_a329233.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Grasshopper.walk_result k
