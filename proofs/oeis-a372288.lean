import OMAStatements.S_oeis_a372288
import Mathlib

open OMA.S_oeis_a372288

theorem OMA.a372288_halve (j w : ℕ) : collatzStep^[j] (2 ^ j * w) = w := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : collatzStep (2 ^ (j + 1) * w) = 2 ^ j * w := by
      have e : 2 ^ (j + 1) * w = 2 * (2 ^ j * w) := by ring
      rw [e, collatzStep, if_pos (by omega)]
      omega
    rw [Function.iterate_succ_apply, h, ih]

theorem OMA.a372288_expand (f o : ℕ) (ho : o % 2 = 1) :
    3 * expandBits (2 ^ f * o) + 1 = 4 ^ f * (3 * o + 1) := by
  induction f with
  | zero =>
    have h : expandBits o = o := by
      rw [expandBits, dif_neg (by omega)]
    simp [h]
  | succ f ih =>
    have e : 2 ^ (f + 1) * o = 2 * (2 ^ f * o) := by ring
    have hpos : 0 < 2 ^ f * o := Nat.mul_pos (by positivity) (by omega)
    have h : expandBits (2 * (2 ^ f * o)) = 4 * expandBits (2 ^ f * o) + 1 := by
      rw [expandBits, dif_pos ⟨by omega, by omega⟩]
      have h2 : 2 * (2 ^ f * o) / 2 = 2 ^ f * o := by omega
      rw [h2]
    rw [e, h, pow_succ]
    nlinarith [ih]

theorem OMA.a372288_infl_mod (x : ℕ) (hx : x % 2 = 1) : inflated x % 4 = 1 := by
  unfold inflated
  rw [expandBits, dif_pos ⟨by omega, by omega⟩]
  omega

theorem OMA.a372288_odd (x : ℕ) (hx : x % 2 = 1) : ∀ n, (inflated^[n] x) % 2 = 1 := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := OMA.a372288_infl_mod _ ih
    omega

theorem OMA.a372288_inv (x : ℕ) (hx : x % 2 = 1) : ∀ n, ∃ a z t, z % 2 = 1 ∧
    collatzStep^[t] x = z ∧ 3 * (inflated^[n] x) + 1 = 4 ^ a * (3 * z + 1) := by
  intro n
  induction n with
  | zero => exact ⟨0, x, 0, hx, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨a, z, t, hz, ht, he⟩ := ih
    obtain ⟨e, o, ho, hzo⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * z + 1) (by omega)
    have ho' : o % 2 = 1 := Nat.odd_iff.mp ho
    refine ⟨2 * a + e, o, (e + 1) + t, ho', ?_, ?_⟩
    · have hs : collatzStep z = 2 ^ e * o := by
        rw [collatzStep, if_neg (by omega), hzo]
      rw [Function.iterate_add_apply, ht, Function.iterate_succ_apply, hs, OMA.a372288_halve]
    · rw [Function.iterate_succ_apply', inflated, he]
      have h4 : 4 ^ a * (3 * z + 1) = 2 ^ (2 * a + e) * o := by
        rw [hzo, pow_add, pow_mul]; norm_num; ring
      rw [h4, OMA.a372288_expand _ _ ho']

theorem OMA.a372288_fwd : ∀ t y z a, z % 2 = 1 → 3 * y + 1 = 4 ^ a * (3 * z + 1) →
    collatzStep^[t] z = 1 → ∃ n i, 3 * (inflated^[n] y) + 1 = 4 ^ i := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro y z a hz hy ht
  by_cases h1 : z = 1
  · subst h1
    exact ⟨0, a + 1, by rw [pow_succ]; simpa using hy⟩
  · obtain ⟨e, o, ho, hzo⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * z + 1) (by omega)
    have ho' : o % 2 = 1 := Nat.odd_iff.mp ho
    have hstep : collatzStep z = 2 ^ e * o := by rw [collatzStep, if_neg (by omega), hzo]
    have hte : e + 1 ≤ t := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        exact h1 (by simpa using ht)
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [Function.iterate_succ_apply, hstep] at ht
        have hsplit : 2 ^ e * o = 2 ^ s * (2 ^ (e - s) * o) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
        rw [hsplit, OMA.a372288_halve] at ht
        have h2 : 2 ≤ 2 ^ (e - s) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (e - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 1 ≤ o := by omega
        nlinarith
    obtain ⟨r, rfl⟩ : ∃ r, t = r + (e + 1) := ⟨t - (e + 1), by omega⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, hstep, OMA.a372288_halve] at ht
    have hy' : 3 * inflated y + 1 = 4 ^ (2 * a + e) * (3 * o + 1) := by
      unfold inflated
      have h3 : 3 * y + 1 = 2 ^ (2 * a + e) * o := by
        rw [hy, hzo, pow_add, pow_mul]; norm_num; ring
      rw [h3, OMA.a372288_expand _ _ ho']
    obtain ⟨n, i, hn⟩ := ih r (by omega) (inflated y) o (2 * a + e) ho' hy' ht
    exact ⟨n + 1, i, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem OMA.a372288_close (y i : ℕ) (h : 3 * y + 1 = 4 ^ i) :
    3 * inflated y + 1 = 4 ^ (2 * i + 1) := by
  unfold inflated
  have h2 : 3 * y + 1 = 2 ^ (2 * i) * 1 := by rw [h, pow_mul]; norm_num
  rw [h2, OMA.a372288_expand _ _ (by norm_num), pow_succ, pow_mul]

theorem OMA.a372288_closeiter (x n i : ℕ) (h : 3 * (inflated^[n] x) + 1 = 4 ^ i) :
    ∀ m, ∃ j, 3 * (inflated^[n + m] x) + 1 = 4 ^ j := by
  intro m
  induction m with
  | zero => exact ⟨i, h⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨2 * j + 1, by rw [← add_assoc, Function.iterate_succ_apply', OMA.a372288_close _ _ hj]⟩

theorem OMA.a372288_jac : ∀ n, 3 * jacobsthal (2 * n) + 1 = 4 ^ n ∧
    3 * jacobsthal (2 * n + 1) = 2 * 4 ^ n + 1 := by
  intro n
  induction n with
  | zero => simp [jacobsthal]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : jacobsthal (2 * n + 2) = jacobsthal (2 * n + 1) + 2 * jacobsthal (2 * n) := rfl
    have e2 : jacobsthal (2 * n + 3) = jacobsthal (2 * n + 2) + 2 * jacobsthal (2 * n + 1) := rfl
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 + 1 = 2 * n + 3 by ring, pow_succ]
    constructor <;> omega

theorem OMA.a372288_gc (y i : ℕ) (hy : 0 < y) (h : 3 * y + 1 = 4 ^ i) : GreedyCount y 1 := by
  have hJ := (OMA.a372288_jac i).1
  have hyJ : jacobsthal (2 * i) = y := by omega
  have := GreedyCount.add (j := 2 * i) (rem := 0) (cnt := 0) (by omega)
    (fun k hk => by simpa using hk) GreedyCount.zero
  simpa [hyJ] using this

theorem OMA.a372288_gc0 (y c : ℕ) (h : GreedyCount y c) (hc : c = 0) : y = 0 := by
  cases h with
  | zero => rfl
  | add _ _ _ => omega

theorem OMA.a372288_gc1 (y : ℕ) (h : GreedyCount y 1) :
    ∃ j, 0 < jacobsthal j ∧ y = jacobsthal j := by
  generalize hc : (1 : ℕ) = c at h
  cases h with
  | zero => omega
  | add hpos _ hrest =>
    have h0 := OMA.a372288_gc0 _ _ hrest (by omega)
    exact ⟨_, hpos, by rw [h0, add_zero]⟩

theorem OMA.a372288_pow4 (y : ℕ) (hy : y % 4 = 1) (h : GreedyCount y 1) :
    ∃ i, 3 * y + 1 = 4 ^ i := by
  obtain ⟨j, hpos, rfl⟩ := OMA.a372288_gc1 y h
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact ⟨i, (OMA.a372288_jac i).1⟩
  · have h2 := (OMA.a372288_jac i).2
    rcases i with _ | i
    · refine ⟨1, ?_⟩
      norm_num at h2 ⊢
      omega
    · rw [pow_succ] at h2
      exfalso
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a372288.main := by
  show CollatzConjecture ↔ ColumnCondition
  unfold CollatzConjecture ColumnCondition
  constructor
  · intro hC k hk
    have hx : (2 * k - 1) % 2 = 1 := by omega
    obtain ⟨t, ht⟩ := hC (2 * k - 1) (by omega)
    obtain ⟨n, i, hn⟩ := OMA.a372288_fwd t (2 * k - 1) (2 * k - 1) 0 hx (by simp) ht
    refine ⟨n + 2, by omega, fun m hm => ?_⟩
    obtain ⟨j, hj⟩ := OMA.a372288_closeiter (2 * k - 1) n i hn (m - 1 - n)
    rw [show n + (m - 1 - n) = m - 1 by omega] at hj
    have hodd := OMA.a372288_odd (2 * k - 1) hx (m - 1)
    exact OMA.a372288_gc _ j (by omega) hj
  · intro hCol x hx
    obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := x) (by omega)
    have ho' : o % 2 = 1 := Nat.odd_iff.mp ho
    obtain ⟨N, hN1, hN⟩ := hCol ((o + 1) / 2) (by omega)
    have hk : 2 * ((o + 1) / 2) - 1 = o := by omega
    have hg := hN N le_rfl
    rw [hk] at hg
    obtain ⟨s, hs⟩ : ∃ s, N - 1 = s + 1 := ⟨N - 2, by omega⟩
    rw [hs] at hg
    have hmod : (inflated^[s + 1] o) % 4 = 1 := by
      rw [Function.iterate_succ_apply']
      exact OMA.a372288_infl_mod _ (OMA.a372288_odd o ho' s)
    obtain ⟨i, hi⟩ := OMA.a372288_pow4 _ hmod hg
    obtain ⟨a, z, t, hz, ht, he⟩ := OMA.a372288_inv o ho' (s + 1)
    have h4 : 4 ^ i = (3 * z + 1) * 4 ^ a := by rw [← hi, he, mul_comm]
    have h24 : 2 ^ (2 * i) = 4 ^ i := by rw [pow_mul]; norm_num
    have hdvd : 3 * z + 1 ∣ 2 ^ (2 * i) := by
      rw [h24, h4]
      exact Dvd.intro _ rfl
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    refine ⟨(b + 1 + t) + e, ?_⟩
    rw [Function.iterate_add_apply, OMA.a372288_halve, Function.iterate_add_apply, ht,
      Function.iterate_succ_apply]
    have hz1 : collatzStep z = 2 ^ b * 1 := by rw [collatzStep, if_neg (by omega), hb, mul_one]
    rw [hz1, OMA.a372288_halve]
