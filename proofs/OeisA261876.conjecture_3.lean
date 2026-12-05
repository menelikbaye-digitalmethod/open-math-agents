import FormalConjectures.OEIS.«261876»

/-!
# Disproof of `OeisA261876.conjecture_3`

Witness: `t = (42, 98, 14) ∈ triples` and `n = 56271`. Since `56271 ≡ 7 (mod 8)`,
every 4-square representation has one coordinate `e ≡ 2 (mod 4)` and three odd
coordinates `u ≤ v ≤ s`. A two-pointer `(v, s)` scan for each `(e, u)` checks all
24 ordered triples via `decide +kernel`, with concise modular and binary-sqrt soundness.
-/

namespace OeisA261876Disproof

def Q (x y z : Nat) : Nat := x * y * (42 * x * x + 98 * y * y + 14 * z * z)

def isqrtBin (v : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ v then isqrtBin v fuel mid hi else isqrtBin v fuel lo mid

def notSq (v : Nat) : Bool :=
  if v % 7 == 0 && v % 49 != 0 then true
  else
    let m16 := v % 16
    if m16 != 0 && m16 != 1 && m16 != 4 && m16 != 9 then true
    else
      let m9 := v % 9
      if m9 == 2 || m9 == 3 || m9 == 5 || m9 == 6 || m9 == 8 then true
      else
        let m5 := v % 5
        if m5 == 2 || m5 == 3 then true
        else
          let r := isqrtBin v 20 0 1048576
          r * r < v && v < (r + 1) * (r + 1)

def check6 (a b c : Nat) : Bool :=
  notSq (Q a b c) && notSq (Q a c b) && notSq (Q b a c) &&
  notSq (Q b c a) && notSq (Q c a b) && notSq (Q c b a)

def check24 (a b c d : Nat) : Bool :=
  check6 a b c && check6 a b d && check6 a c d && check6 b c d

def sStart (rem : Nat) : Nat :=
  let r := isqrtBin rem 8 0 256
  if r % 2 == 1 then r else r + 1

def checkVS (e u rem : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, v, s =>
    if v > s then true
    else
      let sum := v * v + s * s
      if sum < rem then checkVS e u rem fuel (v + 2) s
      else if sum > rem then if s < 2 then true else checkVS e u rem fuel v (s - 2)
      else check24 e u v s && (if s < 2 then true else checkVS e u rem fuel (v + 2) (s - 2))

def checkU (e remE : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if 3 * u * u > remE then true
    else
      let rem := remE - u * u
      let s0 := sStart rem
      (s0 * s0 + 2 * s0 + 1 > rem) && checkVS e u rem 130 u s0 && checkU e remE fuel (u + 2)

def checkE (e : Nat) : Bool :=
  if e * e > 56271 then true else checkU e (56271 - e * e) 75 1

def NoSq6 (a b c : Nat) : Prop :=
  ¬ IsSquare (Q a b c) ∧ ¬ IsSquare (Q a c b) ∧ ¬ IsSquare (Q b a c) ∧
  ¬ IsSquare (Q b c a) ∧ ¬ IsSquare (Q c a b) ∧ ¬ IsSquare (Q c b a)

def NoSq24 (a b c d : Nat) : Prop :=
  NoSq6 a b c ∧ NoSq6 a b d ∧ NoSq6 a c d ∧ NoSq6 b c d

lemma sw6_12 {a b c : Nat} (h : NoSq6 a b c) : NoSq6 b a c := ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
lemma sw6_23 {a b c : Nat} (h : NoSq6 a b c) : NoSq6 a c b := ⟨h.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
lemma sw24_12 {a b c d : Nat} (h : NoSq24 a b c d) : NoSq24 b a c d := ⟨sw6_12 h.1, sw6_12 h.2.1, h.2.2.2, h.2.2.1⟩
lemma sw24_23 {a b c d : Nat} (h : NoSq24 a b c d) : NoSq24 a c b d := ⟨sw6_23 h.1, h.2.2.1, h.2.1, sw6_12 h.2.2.2⟩
lemma sw24_34 {a b c d : Nat} (h : NoSq24 a b c d) : NoSq24 a b d c := ⟨h.2.1, h.1, sw6_23 h.2.2.1, sw6_23 h.2.2.2⟩

lemma notSq_sound (v : Nat) (h : notSq v = true) : ¬ IsSquare v := by
  rintro ⟨r, rfl⟩
  have h49 : ((r * r % 7 == 0) && (r * r % 49 != 0)) = false := by
    have hm : r * r % 49 = (r % 49) * (r % 49) % 49 := Nat.mul_mod r r 49
    have hm7 : r * r % 7 = (r % 49) * (r % 49) % 49 % 7 := by omega
    rw [hm, hm7]; exact (by decide : ∀ m < 49, ((m * m % 49 % 7 == 0) && (m * m % 49 != 0)) = false) _ (Nat.mod_lt r (by decide))
  have h16 : ((r * r % 16 != 0) && (r * r % 16 != 1) && (r * r % 16 != 4) && (r * r % 16 != 9)) = false := by
    rw [Nat.mul_mod r r 16]; exact (by decide : ∀ m < 16, ((m * m % 16 != 0) && (m * m % 16 != 1) && (m * m % 16 != 4) && (m * m % 16 != 9)) = false) _ (Nat.mod_lt r (by decide))
  have h9 : ((r * r % 9 == 2) || (r * r % 9 == 3) || (r * r % 9 == 5) || (r * r % 9 == 6) || (r * r % 9 == 8)) = false := by
    rw [Nat.mul_mod r r 9]; exact (by decide : ∀ m < 9, ((m * m % 9 == 2) || (m * m % 9 == 3) || (m * m % 9 == 5) || (m * m % 9 == 6) || (m * m % 9 == 8)) = false) _ (Nat.mod_lt r (by decide))
  have h5 : ((r * r % 5 == 2) || (r * r % 5 == 3)) = false := by
    rw [Nat.mul_mod r r 5]; exact (by decide : ∀ m < 5, ((m * m % 5 == 2) || (m * m % 5 == 3)) = false) _ (Nat.mod_lt r (by decide))
  simp only [notSq, h49, h16, h9, h5, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  set s := isqrtBin (r * r) 20 0 1048576
  by_cases hr : r ≤ s
  · nlinarith
  · have : s + 1 ≤ r := by omega
    nlinarith

lemma check24_sound {a b c d : Nat} (h : check24 a b c d = true) : NoSq24 a b c d := by
  have c6 {x y z : Nat} (h : check6 x y z = true) : NoSq6 x y z := by
    simp only [check6, Bool.and_eq_true] at h
    exact ⟨notSq_sound _ h.1.1.1.1.1, notSq_sound _ h.1.1.1.1.2, notSq_sound _ h.1.1.1.2,
      notSq_sound _ h.1.1.2, notSq_sound _ h.1.2, notSq_sound _ h.2⟩
  simp only [check24, Bool.and_eq_true] at h
  exact ⟨c6 h.1.1.1, c6 h.1.1.2, c6 h.1.2, c6 h.2⟩

lemma checkVS_sound (e u rem : Nat) :
    ∀ fuel v s, checkVS e u rem fuel v s = true → v % 2 = 1 → s % 2 = 1 →
      ∀ v' s', v' % 2 = 1 → s' % 2 = 1 → v ≤ v' → v' ≤ s' → s' ≤ s →
        v' * v' + s' * s' = rem → NoSq24 e u v' s'
  | 0, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [checkVS] at h
  | fuel + 1, v, s, h, hv, hs, v', s', hv', hs', hvv', hv's', hs's, hsum => by
    unfold checkVS at h
    by_cases hgt : v > s
    · omega
    rw [if_neg hgt] at h
    by_cases hlt : v * v + s * s < rem
    · rw [if_pos hlt] at h
      exact checkVS_sound e u rem fuel (v + 2) s h (by omega) hs v' s' hv' hs'
        (by by_contra hge; have hv'eq : v' = v := by { omega }; subst hv'eq; nlinarith) hv's' hs's hsum
    rw [if_neg hlt] at h
    by_cases hbig : v * v + s * s > rem
    · rw [if_pos hbig] at h
      have hlt' : s' < s := by by_contra hle; have hs'eq : s' = s := by { omega }; subst hs'eq; nlinarith
      rw [if_neg (by omega)] at h
      exact checkVS_sound e u rem fuel v (s - 2) h hv (by omega) v' s' hv' hs' hvv' hv's' (by omega) hsum
    rw [if_neg hbig] at h
    simp only [Bool.and_eq_true] at h
    have heq : v * v + s * s = rem := by omega
    by_cases hve : v' = v
    · have hse : s' = s := by subst hve; by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      exact hve ▸ hse ▸ check24_sound h.1
    by_cases hse : s' = s
    · have : v' = v := by subst hse; by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      exact this ▸ hse ▸ check24_sound h.1
    have hrest := h.2; rw [if_neg (by omega)] at hrest
    exact checkVS_sound e u rem fuel (v + 2) (s - 2) hrest (by omega) (by omega) v' s' hv' hs' (by omega) hv's' (by omega) hsum

lemma checkU_sound (e remE : Nat) :
    ∀ fuel u, checkU e remE fuel u = true → u % 2 = 1 →
      ∀ u' v' s', u' % 2 = 1 → v' % 2 = 1 → s' % 2 = 1 →
        u ≤ u' → u' ≤ v' → v' ≤ s' → u' * u' + v' * v' + s' * s' = remE → NoSq24 e u' v' s'
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkU] at h
  | fuel + 1, u, h, hu, u', v', s', hu', hv', hs', huu', hu'v', hv's', hsum => by
    unfold checkU at h
    split_ifs at h with hstop
    · nlinarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases heq : u' = u
      · subst heq
        set s0 := sStart (remE - u' * u')
        have hs0_odd : s0 % 2 = 1 := by
          dsimp [s0, sStart]; split_ifs with h'
          · exact beq_iff_eq.1 h'
          · have := beq_iff_eq.not.1 h'; omega
        have hgt0 : s0 * s0 + 2 * s0 + 1 > remE - u' * u' := h.1.1
        have hs'le : s' ≤ s0 := by
          by_contra hgt
          have h1 : s0 + 1 ≤ s' := by omega
          have h2 := Nat.mul_le_mul h1 h1
          have : (s0 + 1) * (s0 + 1) = s0 * s0 + 2 * s0 + 1 := by ring
          omega
        exact checkVS_sound e u' (remE - u' * u') 130 u' s0 h.1.2 hu' hs0_odd v' s' hv' hs' hu'v' hv's' hs'le (by omega)
      · exact checkU_sound e remE fuel (u + 2) h.2 (by omega) u' v' s' hu' hv' hs' (by omega) hu'v' hv's' hsum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma checkE_all : ∀ t ≤ 58, checkE (4 * t + 2) = true := by decide +kernel

lemma noSq24_e (e a b c : Nat) (he : e % 4 = 2) (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hsum : e * e + a * a + b * b + c * c = 56271) : NoSq24 e a b c := by
  have he_le : e ≤ 234 := by
    have : e ≤ 237 := by by_contra h; have h238 : 238 ≤ e := by { omega }; nlinarith
    omega
  have hchk : checkE e = true := by rw [show e = 4 * (e / 4) + 2 by omega]; exact checkE_all (e / 4) (by omega)
  have hE {u v s} (hu : u % 2 = 1) (hv : v % 2 = 1) (hs : s % 2 = 1) (huv : u ≤ v) (hvs : v ≤ s)
      (hsm : e * e + u * u + v * v + s * s = 56271) : NoSq24 e u v s := by
    unfold checkE at hchk; rw [if_neg (by nlinarith)] at hchk
    exact checkU_sound e (56271 - e * e) 75 1 hchk (by omega) u v s hu hv hs (by omega) huv hvs (by omega)
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c
  · exact hE ha hb hc hab hbc hsum
  · omega
  · exact sw24_34 (hE ha hc hb hac (by omega) (by omega))
  · exact sw24_34 (sw24_23 (hE hc ha hb (by omega) hab (by omega)))
  · exact sw24_23 (hE hb ha hc (by omega) hac (by omega))
  · exact sw24_23 (sw24_34 (hE hb hc ha hbc (by omega) (by omega)))
  · omega
  · exact sw24_34 (sw24_23 (sw24_34 (hE hc hb ha (by omega) (by omega) (by omega))))

end OeisA261876Disproof

open OeisA261876Disproof in
theorem OMA.disproof : ¬ (type_of% @OeisA261876.conjecture_3) := by
  intro h
  rcases h (42, 98, 14) (by decide) 56271 with ⟨x, y, z, w, hsum, hsq⟩
  have hsq' : x * x + y * y + z * z + w * w = 56271 := by linarith [sq x, sq y, sq z, sq w]
  have hmod : (x * x % 8 + y * y % 8 + z * z % 8 + w * w % 8) % 8 = 7 := by have := congrArg (· % 8) hsq'; omega
  have h8 (a : Nat) : (a % 4 = 0 ∧ a * a % 8 = 0) ∨ (a % 2 = 1 ∧ a * a % 8 = 1) ∨ (a % 4 = 2 ∧ a * a % 8 = 4) := by
    have hm : a * a % 8 = (a % 8) * (a % 8) % 8 := Nat.mul_mod a a 8
    have hlt := Nat.mod_lt a (by decide : 0 < 8)
    have h4 : a % 4 = a % 8 % 4 := by omega
    have h2 : a % 2 = a % 8 % 2 := by omega
    rw [hm, h2, h4]; interval_cases (a % 8) <;> decide
  have h24 : NoSq24 x y z w := by
    rcases h8 x with ⟨hx4, hxm⟩ | ⟨hx2, hxm⟩ | ⟨hx4, hxm⟩ <;>
    rcases h8 y with ⟨hy4, hym⟩ | ⟨hy2, hym⟩ | ⟨hy4, hym⟩ <;>
    rcases h8 z with ⟨hz4, hzm⟩ | ⟨hz2, hzm⟩ | ⟨hz4, hzm⟩ <;>
    rcases h8 w with ⟨hw4, hwm⟩ | ⟨hw2, hwm⟩ | ⟨hw4, hwm⟩ <;>
    simp only [hxm, hym, hzm, hwm] at hmod <;> try (exfalso; omega)
    · exact sw24_34 (sw24_23 (sw24_12 (noSq24_e w x y z hw4 hx2 hy2 hz2 (by omega))))
    · exact sw24_23 (sw24_12 (noSq24_e z x y w hz4 hx2 hy2 hw2 (by omega)))
    · exact sw24_12 (noSq24_e y x z w hy4 hx2 hz2 hw2 (by omega))
    · exact noSq24_e x y z w hx4 hy2 hz2 hw2 (by omega)
  exact h24.1.1 (by rwa [show Q x y z = x * y * (42 * x ^ 2 + 98 * y ^ 2 + 14 * z ^ 2) by unfold Q; ring])
