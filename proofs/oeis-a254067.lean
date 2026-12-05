import OMAStatements.S_oeis_a254067

-- Problem: A254067: Rectangular array A read by upward antidiagonals, A(n,k) = S(4*A257499(n,k) - 3).
-- Upstream: statements/oeis-a254067.lean (declaration OMA.S_oeis_a254067.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver; AI-assisted, Claude Code)
-- Conjecture of L. Edson Jeffery (May 02 2015): the array, sorted, is A189707.
--
-- Idea. The closed form of the entry gives 2*A(n,k) - 1 = 3^(n-1) * (6*k - 3 + 2*(-1)^n), so with
-- e = n - 1 and t = k - 1 the number x is in the array iff 2*x - 1 = 3^e * (6*t + c), where c = 1
-- for even e and c = 5 for odd e (predicate `Q 0`). Every odd number is uniquely 3^e * m with
-- m = 1 or 5 mod 6, so `Q 0` and its mirror image `Q 1` partition the odd numbers, and
-- `Q 0 (3*z)` iff `Q 1 z`. The word satisfies w(3q+1) = 0, w(3q+3) = 1, w(3q+2) = 1 - w(q+1)
-- (1-based), read off from the morphism, and 2*(3q+2) - 1 = 3*(2*(q+1) - 1). Induction on the
-- iterates of the morphism then gives: w(x) = 0 iff `Q 0 (2*x - 1)`. Uniqueness of (n,k) is the
-- uniqueness of the factorisation 3^e * m (the 3-adic analogue of Alekseyev's argument for
-- A257499).

namespace OMA.P254067
open OMA.S_oeis_a254067

/-- The residue mod 6 of the cofactor: 1 if `e + s` is even, 5 otherwise. -/
def c (s e : ℕ) : ℕ := if (e + s) % 2 = 0 then 1 else 5

/-- `z = 3^e * m` with `m = c s e` mod 6. -/
def Q (s z : ℕ) : Prop := ∃ e t : ℕ, z = 3 ^ e * (6 * t + c s e)

lemma c_cases (s e : ℕ) : c s e = 1 ∨ c s e = 5 := by
  unfold c; split <;> simp

lemma c_sum (e : ℕ) : c 0 e + c 1 e = 6 := by
  unfold c; split <;> split <;> omega

lemma c_succ (e : ℕ) : c 0 (e + 1) = c 1 e := rfl

lemma uniq : ∀ (e e' m m' : ℕ), m % 3 ≠ 0 → m' % 3 ≠ 0 → 3 ^ e * m = 3 ^ e' * m' →
    e = e' ∧ m = m' := by
  intro e
  induction e with
  | zero =>
    rintro (_ | e') m m' hm hm' h
    · simpa using h
    · have : 3 ∣ m := ⟨3 ^ e' * m', by rw [pow_zero, one_mul, pow_succ] at h; rw [h]; ring⟩
      omega
  | succ e ih =>
    rintro (_ | e') m m' hm hm' h
    · have : 3 ∣ m' := ⟨3 ^ e * m, by rw [pow_zero, one_mul, pow_succ] at h; rw [← h]; ring⟩
      omega
    · have h3 := ih e' m m' hm hm' (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
        (by rw [pow_succ, pow_succ] at h; linarith))
      exact ⟨by omega, h3.2⟩

lemma exist : ∀ z : ℕ, z % 2 = 1 → ∃ e m : ℕ, z = 3 ^ e * m ∧ (m % 6 = 1 ∨ m % 6 = 5) := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro hz
    by_cases h3 : z % 3 = 0
    · obtain ⟨e, m, he, hm⟩ := ih (z / 3) (by omega) (by omega)
      refine ⟨e + 1, m, ?_, hm⟩
      have : z = 3 * (z / 3) := by omega
      rw [this, he, pow_succ, ← mul_assoc, mul_comm 3]
    · exact ⟨0, z, by simp, by omega⟩

lemma Q_total (z : ℕ) (hz : z % 2 = 1) : Q 0 z ∨ Q 1 z := by
  obtain ⟨e, m, he, hm⟩ := exist z hz
  have h6 := c_sum e
  by_cases h : m % 6 = c 0 e
  · left
    refine ⟨e, m / 6, ?_⟩
    rw [he]; congr 1; omega
  · right
    refine ⟨e, m / 6, ?_⟩
    rw [he]; congr 1
    rcases c_cases 0 e with h0 | h0 <;> omega

lemma Q_excl (z : ℕ) (h0 : Q 0 z) (h1 : Q 1 z) : False := by
  obtain ⟨e, t, he⟩ := h0
  obtain ⟨e', t', he'⟩ := h1
  have ha := c_cases 0 e
  have hb := c_cases 1 e'
  have hu := uniq e e' (6 * t + c 0 e) (6 * t' + c 1 e') (by omega) (by omega) (by rw [← he, ← he'])
  obtain ⟨hee, hm⟩ := hu
  subst hee
  have h6 := c_sum e
  omega

lemma Q_three (z : ℕ) : Q 0 (3 * z) ↔ Q 1 z := by
  constructor
  · rintro ⟨e, t, he⟩
    cases e with
    | zero =>
      exfalso
      have := c_cases 0 0
      rw [pow_zero, one_mul] at he
      omega
    | succ e =>
      refine ⟨e, t, ?_⟩
      rw [c_succ, pow_succ, mul_comm (3 ^ e) 3, mul_assoc] at he
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) he
  · rintro ⟨e, t, he⟩
    refine ⟨e + 1, t, ?_⟩
    rw [c_succ, he, pow_succ, mul_comm (3 ^ e) 3, mul_assoc]

lemma Q_a (q : ℕ) : Q 0 (2 * (3 * q) + 1) := by
  exact ⟨0, q, by simp [c]; omega⟩

lemma Q_b (q : ℕ) : Q 0 (2 * (3 * q + 1) + 1) ↔ ¬ Q 0 (2 * q + 1) := by
  rw [show 2 * (3 * q + 1) + 1 = 3 * (2 * q + 1) by omega, Q_three]
  exact ⟨fun h1 h0 => Q_excl _ h0 h1, fun h0 => (Q_total _ (by omega)).resolve_left h0⟩

lemma Q_c (q : ℕ) : ¬ Q 0 (2 * (3 * q + 2) + 1) := by
  rintro ⟨e, t, he⟩
  cases e with
  | zero =>
    simp [c] at he
    omega
  | succ e =>
    rw [pow_succ, mul_comm (3 ^ e) 3, mul_assoc] at he
    generalize 3 ^ e * (6 * t + c 0 (e + 1)) = u at he
    omega

lemma phi_len (a : ℕ) : (phi a).length = 3 := by
  cases a <;> rfl

lemma step_get (l : List ℕ) : ∀ (q b : ℕ), l[q]? = some b →
    (l.flatMap phi)[3 * q]? = some 0 ∧
    (l.flatMap phi)[3 * q + 1]? = some (if b = 0 then 1 else 0) ∧
    (l.flatMap phi)[3 * q + 2]? = some 1 := by
  induction l with
  | nil => intro q b h; simp at h
  | cons a l ih =>
    intro q b h
    cases q with
    | zero =>
      simp at h
      subst h
      cases a <;> simp [phi]
    | succ q =>
      have h' : l[q]? = some b := by simpa using h
      obtain ⟨h0, h1, h2⟩ := ih q b h'
      have hl := phi_len a
      rw [List.flatMap_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega), hl,
          show 3 * (q + 1) - 3 = 3 * q by omega]
        exact h0
      · rw [List.getElem?_append_right (by omega), hl,
          show 3 * (q + 1) + 1 - 3 = 3 * q + 1 by omega]
        exact h1
      · rw [List.getElem?_append_right (by omega), hl,
          show 3 * (q + 1) + 2 - 3 = 3 * q + 2 by omega]
        exact h2

lemma word : ∀ (j i : ℕ), i < 3 ^ j →
    ∃ b : ℕ, (iter j)[i]? = some b ∧ (b = 0 ↔ Q 0 (2 * i + 1)) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨0, by simp [iter], by simpa using Q_a 0⟩
  | succ j ih =>
    intro i hi
    have hit : iter (j + 1) = (iter j).flatMap phi := Function.iterate_succ_apply' _ _ _
    have hq : i / 3 < 3 ^ j := by
      rw [pow_succ] at hi; omega
    obtain ⟨b, hb, hbq⟩ := ih (i / 3) hq
    obtain ⟨h0, h1, h2⟩ := step_get (iter j) (i / 3) b hb
    rw [hit]
    have hr : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have hi3 : i = 3 * (i / 3) := by omega
      rw [hi3]
      exact ⟨0, h0, by simpa using Q_a (i / 3)⟩
    · have hi3 : i = 3 * (i / 3) + 1 := by omega
      rw [hi3]
      refine ⟨_, h1, ?_⟩
      rw [Q_b, ← hbq]
      by_cases hb0 : b = 0 <;> simp [hb0]
    · have hi3 : i = 3 * (i / 3) + 2 := by omega
      rw [hi3]
      exact ⟨1, h2, by simpa using Q_c (i / 3)⟩

lemma a_zero (x : ℕ) (hx : 1 ≤ x) : A189706 x = 0 ↔ Q 0 (2 * x - 1) := by
  have hlt : x - 1 < 3 ^ x := by
    have : x < 3 ^ x := Nat.lt_pow_self (by norm_num)
    omega
  obtain ⟨b, hb, hbq⟩ := word x (x - 1) hlt
  have hA : A189706 x = b := by
    unfold A189706
    rw [List.getD_eq_getElem?_getD, hb]
    rfl
  rw [hA, hbq, show 2 * (x - 1) + 1 = 2 * x - 1 by omega]

lemma pv (a : ℕ) (y : ℤ) (hy : y % 2 = 1) : padicValInt 2 (2 ^ a * y) = a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hyn : y.natAbs % 2 = 1 := by omega
  have h1 : padicValInt 2 (2 ^ a * y) = padicValNat 2 (2 ^ a * y.natAbs) := by
    unfold padicValInt
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  rw [h1, padicValNat.mul (pow_ne_zero _ (by norm_num)) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  rfl

lemma four (r : ℕ) : ∃ u : ℤ, (4 : ℤ) ^ r = 3 * u + 1 := by
  induction r with
  | zero => exact ⟨0, by norm_num⟩
  | succ r ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨4 * u + 1, by rw [pow_succ, hu]; ring⟩

/-- The entry of the array in terms of `e = n - 1`, `t = k - 1`. -/
lemma cofactor (e t : ℕ) :
    (6 * ((t + 1 : ℕ) : ℤ) - 3 + 2 * (-1) ^ (e + 1) = ((6 * t + c 0 e : ℕ) : ℤ)) ∧
    ∃ w : ℤ, (2 : ℤ) ^ (e + 1) * ((6 * t + c 0 e : ℕ) : ℤ) = 3 * w + 2 := by
  rcases Nat.even_or_odd e with he | he
  · obtain ⟨r, hr⟩ := he
    have hc : c 0 e = 1 := by
      unfold c; rw [if_pos (by omega)]
    have hodd : Odd (e + 1) := ⟨r, by omega⟩
    obtain ⟨u, hu⟩ := four r
    refine ⟨?_, 2 * u * (6 * t + 1) + 4 * t, ?_⟩
    · rw [hodd.neg_one_pow, hc]; push_cast; ring
    · rw [hc, hr, show r + r + 1 = 2 * r + 1 by ring, pow_succ, pow_mul]
      norm_num
      rw [hu]; ring
  · obtain ⟨r, hr⟩ := he
    have hc : c 0 e = 5 := by
      unfold c; rw [if_neg (by omega)]
    have hev : Even (e + 1) := ⟨r + 1, by omega⟩
    obtain ⟨u, hu⟩ := four r
    refine ⟨?_, 4 * u * (6 * t + 5) + 8 * t + 6, ?_⟩
    · rw [hev.neg_one_pow, hc]; push_cast; ring
    · rw [hc, hr, show 2 * r + 1 + 1 = 2 * (r + 1) by ring, pow_mul, pow_succ]
      norm_num
      rw [hu]; ring

lemma A_eq (e t : ℕ) :
    A (e + 1) (t + 1) = ((3 ^ e * (6 * t + c 0 e) + 1 : ℕ) : ℚ) / 2 := by
  obtain ⟨h1, w, hw⟩ := cofactor e t
  have hcc := c_cases 0 e
  have hd : ((6 * t + c 0 e : ℕ) : ℤ) % 2 = 1 := by omega
  generalize hdd : ((6 * t + c 0 e : ℕ) : ℤ) = d at h1 hw hd
  have hm : A257499 (e + 1) (t + 1) = w + 1 := by
    unfold A257499
    rw [h1, hw]; omega
  have hpow : (2 : ℤ) ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have hwodd : (3 * w + 1) % 2 = 1 := by
    have : 3 * w + 1 = 2 * (2 ^ e * d) - 1 := by rw [← mul_assoc, ← hpow, hw]; ring
    rw [this]; omega
  have h3x : 3 * (4 * (w + 1) - 3) + 1 = 2 ^ 2 * (3 * w + 1) := by ring
  have hF : F (4 * (w + 1) - 3) = 3 * w + 1 := by
    unfold F
    rw [h3x, pv 2 _ hwodd]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have h1F : 1 + (3 * w + 1) = 2 ^ (e + 1) * d := by rw [hw]; ring
  unfold A
  rw [hm]
  unfold S
  rw [hF, h1F, pv (e + 1) d hd]
  have hdq : (d : ℚ) = ((6 * t + c 0 e : ℕ) : ℚ) := by rw [← hdd]; push_cast; ring
  have h2 : ((2 : ℚ)) ^ (e + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  rw [hdq, div_pow]
  field_simp
  push_cast
  ring

end OMA.P254067

open OMA.S_oeis_a254067 OMA.P254067 in
theorem OMA.solution : type_of% @OMA.S_oeis_a254067.main := by
  constructor
  · intro n k hn hk
    obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have hcc := c_cases 0 e
    have hodd : Odd (3 ^ e * (6 * t + c 0 e)) := by
      apply Odd.mul
      · exact Odd.pow (by decide)
      · rcases hcc with h | h <;> rw [h]
        · exact ⟨3 * t, by ring⟩
        · exact ⟨3 * t + 2, by ring⟩
    obtain ⟨y, hy⟩ := hodd
    refine ⟨y + 1, by omega, ?_, ?_⟩
    · rw [A_eq, hy]; push_cast; ring
    · rw [a_zero _ (by omega)]
      exact ⟨e, t, by omega⟩
  · intro x hx hx0
    rw [a_zero x hx] at hx0
    obtain ⟨e, t, he⟩ := hx0
    have key : ∀ e' t' : ℕ, A (e' + 1) (t' + 1) = (x : ℚ) ↔
        3 ^ e' * (6 * t' + c 0 e') = 2 * x - 1 := by
      intro e' t'
      rw [A_eq]
      constructor
      · intro h
        have h2 : ((3 ^ e' * (6 * t' + c 0 e') + 1 : ℕ) : ℚ) = ((2 * x : ℕ) : ℚ) := by
          push_cast at h ⊢; linarith
        have h3 : 3 ^ e' * (6 * t' + c 0 e') + 1 = 2 * x := by exact_mod_cast h2
        omega
      · intro h
        have h3 : 3 ^ e' * (6 * t' + c 0 e') + 1 = 2 * x := by omega
        rw [h3]; push_cast; ring
    refine ⟨(e + 1, t + 1), ⟨by simp, by simp, (key e t).mpr he.symm⟩, ?_⟩
    rintro ⟨n, k⟩ ⟨hn, hk, hA⟩
    simp only at hn hk hA
    obtain ⟨e', rfl⟩ : ∃ e', n = e' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t', rfl⟩ : ∃ t', k = t' + 1 := ⟨k - 1, by omega⟩
    have h := (key e' t').mp hA
    have ha := c_cases 0 e
    have hb := c_cases 0 e'
    obtain ⟨hee, hm⟩ := uniq e' e (6 * t' + c 0 e') (6 * t + c 0 e) (by omega) (by omega)
      (by rw [h, he])
    subst hee
    have : t' = t := by omega
    rw [this]
