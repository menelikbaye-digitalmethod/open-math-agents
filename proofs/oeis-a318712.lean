import OMAStatements.S_oeis_a318712
import Mathlib

open OMA.S_oeis_a318712

private lemma iterate_eq {m s : ℕ} (hk : 3 ≤ m * s) (t : ℕ) :
    (shuffle m s)^[t] 1 = m ^ t % (m * s - 1) := by
  have shuf (x : ℕ) (hx : x < m * s - 1) : shuffle m s x = x * m % (m * s - 1) := by
    unfold shuffle
    have hs : 0 < s := Nat.pos_of_ne_zero fun h => by subst h; simp at hx
    set a := x / s; set b := x % s
    have hxab : x = s * a + b := (Nat.div_add_mod x s).symm
    have hbs : b < s := Nat.mod_lt x hs
    have hlt : s * a + b + 1 < m * s := by omega
    have hbound : b * m + a < m * s - 1 := by
      suffices b * m + a + 2 ≤ m * s by omega
      have ham : a < m := Nat.lt_of_mul_lt_mul_left (by nlinarith : s * a < s * m)
      rcases Nat.lt_or_ge (b + 1) s with h1 | h1
      · have := Nat.mul_le_mul_right m (show b + 2 ≤ s by omega); nlinarith
      · have hb1 : b + 1 = s := by omega
        have ham2 : a + 1 < m := Nat.lt_of_mul_lt_mul_left (by rw [← hb1] at hlt ⊢; nlinarith : s * (a + 1) < s * m)
        nlinarith
    have hxm : x * m = (b * m + a) + (m * s - 1) * a := by
      have e : (m * s - 1) * a + a = m * s * a := by rw [← Nat.add_one_mul, show m * s - 1 + 1 = m * s by omega]
      rw [hxab]; nlinarith
    rw [hxm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
  induction t with
  | zero => simp; rw [Nat.mod_eq_of_lt (by omega)]
  | succ t ih => rw [Function.iterate_succ_apply', ih, shuf _ (Nat.mod_lt _ (by omega)), Nat.mod_mul_mod, pow_succ]

private lemma isTerm_iff (k : ℕ) : isTerm k ↔ 4 ≤ k ∧ isA225184 (k - 1) := by
  constructor
  · rintro ⟨m, hm, hm2, hmk, hit, hne⟩
    have hk0 : k ≠ 0 := (Nat.mem_divisors.1 hm).2
    obtain ⟨s, rfl⟩ := (Nat.mem_divisors.1 hm).1
    have hs2 : 2 ≤ s := by by_contra hc; push Not at hc; interval_cases s <;> simp_all
    have hk4 : 4 ≤ m * s := by nlinarith
    rw [Nat.mul_div_cancel_left s (by omega)] at hit hne
    have it := iterate_eq (m := m) (s := s) (by omega)
    rw [it] at hit
    have h1 : m ^ (m * s - 1 - 1) % (m * s - 1) = 1 := by simpa [show m * s - 1 - 1 = m * s - 2 by omega] using hit
    have h2 : ∀ t ∈ Finset.Ico 1 (m * s - 1 - 1), m ^ t % (m * s - 1) ≠ 1 := fun t ht => by
      have := hne t (by simpa [show m * s - 1 - 1 = m * s - 2 by omega] using ht); rwa [it] at this
    have hp : (m * s - 1).Prime := by
      apply lucas_primality (m * s - 1) (m : ZMod (m * s - 1))
        (by rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one])
      intro q hq hqd he
      rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (m * s - 1)), ZMod.natCast_eq_natCast_iff'] at he
      have hpos : 0 < m * s - 1 - 1 := by omega
      exact h2 _ (Finset.mem_Ico.2 ⟨(Nat.one_le_div_iff hq.pos).2 (Nat.le_of_dvd hpos hqd),
        Nat.div_lt_self hpos hq.one_lt⟩) (by rw [he, Nat.mod_eq_of_lt (by omega)])
    exact ⟨hk4, hp, m, Nat.mem_divisors.2 ⟨by rw [show m * s - 1 + 1 = m * s by omega]; exact dvd_mul_right m s, by omega⟩, h1, h2⟩
  · rintro ⟨hk4, hp, r, hr, h1, h2⟩
    rw [show k - 1 + 1 = k by omega] at hr
    have hrd := (Nat.mem_divisors.1 hr).1
    have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hrd (by omega)
    have hrk : r ≤ k := Nat.le_of_dvd (by omega) hrd
    have hlt : 1 < k - 1 - 1 := by omega
    have hr1 : r ≠ 1 := by rintro rfl; exact h2 1 (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩) (by rw [one_pow]; exact Nat.mod_eq_of_lt (by omega))
    have hrk' : r ≠ k := by
      rintro rfl; apply h2 1 (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩)
      rw [pow_one]; simpa [show 1 + (r - 1) = r by omega, Nat.mod_eq_of_lt (by omega : 1 < r - 1)] using Nat.add_mod_right 1 (r - 1)
    obtain ⟨s, hs⟩ := hrd
    have hs2 : 2 ≤ s := by by_contra hc; push Not at hc; interval_cases s <;> omega
    have hdiv : k / r = s := by rw [hs]; exact Nat.mul_div_cancel_left s hr0
    have it := iterate_eq (m := r) (s := s) (by rw [← hs]; omega)
    refine ⟨r, Nat.mem_divisors.2 ⟨⟨s, hs⟩, by omega⟩, by omega, by omega, ?_, fun t ht => ?_⟩
    · rw [hdiv, it, ← hs, show k - 2 = k - 1 - 1 by omega]; exact h1
    · rw [hdiv, it, ← hs]; exact h2 t (by rwa [show k - 2 = k - 1 - 1 by omega] at ht)

private lemma count_eq (k : ℕ) (hk : 4 ≤ k) : Nat.count isA225184 (k - 1) = Nat.count isTerm k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.count_succ, Nat.count_succ, ih]
    have hiff : isTerm k ↔ isA225184 (k - 1) := by rw [isTerm_iff]; exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    by_cases h : isTerm k <;> simp [h, ← hiff]

theorem OMA.solution : type_of% @OMA.S_oeis_a318712.main := by
  intro n hn k; constructor
  · rintro ⟨hk, hc⟩; obtain ⟨hk4, hA⟩ := (isTerm_iff k).1 hk
    exact ⟨k - 1, by omega, hA, by rw [count_eq k hk4]; omega⟩
  · rintro ⟨p, rfl, hp, hc⟩
    have hp3 : 3 ≤ p := by
      have := hp.1.two_le; by_contra h; obtain rfl : p = 2 := by omega
      have : Nat.count isA225184 2 = 0 := by decide
      omega
    refine ⟨(isTerm_iff _).2 ⟨by omega, by simpa using hp⟩, ?_⟩
    have := count_eq (p + 1) (by omega); simp only [Nat.add_sub_cancel] at this; omega
