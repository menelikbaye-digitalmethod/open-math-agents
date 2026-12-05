import OMAStatements.S_oeis_a037065
import Mathlib

/-! Reduction oeis-a037065.R1 of A037065 (smallest prime with exactly n digits 6).

Proved here: the whole digit-structure part of the conjecture. If a prime `p` has exactly `n`
digits 6 and lies below `66...670` (`n + 1` sixes), then `p` is `66...6b` (`n + 1` sixes, last
digit `b` with `1 ≤ b ≤ 9`) with one of the sixes replaced by a digit `c < 6` (a leading `0` gives
the shorter numbers `6...6b`). The proof classifies digit lists with all, or all but one, entries
equal to 6, uses that a prime other than 2 cannot end in 6 or 0, and rules out a replaced digit
`c > 6` by the size bound.

Left over: two pure existence statements about primes. H1: some prime with exactly `n` sixes has
at most `n + 2` digits. H2: if so, then some prime with exactly `n` sixes lies below `66...670`,
that is, the replaced digit can be taken below 6. -/

namespace OMA.R_oeis_a037065_R1

/-- Some prime with exactly `n` digits 6 has at most `n + 2` digits. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 6 = n ∧ q < 10 ^ (n + 2)

/-- If a prime with exactly `n` digits 6 and at most `n + 2` digits exists, then one exists below
`66...670` (`n + 1` sixes). -/
def H2 : Prop :=
  ∀ n : ℕ, (∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 6 = n ∧ q < 10 ^ (n + 2)) →
    ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 6 = n ∧ q < (10 ^ (n + 1) / 9) * 60 + 10

lemma count_cons_six (d : ℕ) (L : List ℕ) :
    (d :: L).count 6 = L.count 6 + (if d = 6 then 1 else 0) := by
  simp [List.count_cons]

/-- A digit list consisting only of sixes has value `6 * (10 ^ len - 1) / 9`. -/
lemma allsix : ∀ L : List ℕ, L.count 6 = L.length →
    3 * Nat.ofDigits (10 : ℕ) L + 2 = 2 * 10 ^ L.length := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons d L ih =>
    intro h
    have hle := List.count_le_length (a := 6) (l := L)
    rw [count_cons_six, List.length_cons] at h
    by_cases hd : d = 6
    · rw [if_pos hd] at h
      have h' := ih (by omega)
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, hd]
      omega
    · rw [if_neg hd] at h
      omega

/-- A digit list with exactly one entry different from 6. -/
lemma onebad : ∀ L : List ℕ, (∀ d ∈ L, d < 10) → L.count 6 + 1 = L.length →
    ∃ i c : ℕ, i < L.length ∧ c < 10 ∧ c ≠ 6 ∧
      3 * (Nat.ofDigits (10 : ℕ) L + 6 * 10 ^ i) + 2 = 2 * 10 ^ L.length + 3 * c * 10 ^ i := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons d L ih =>
    intro hlt h
    have hle := List.count_le_length (a := 6) (l := L)
    rw [count_cons_six, List.length_cons] at h
    by_cases hd : d = 6
    · rw [if_pos hd] at h
      obtain ⟨i, c, hi, hc, hc6, he⟩ :=
        ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) (by omega)
      refine ⟨i + 1, c, by simp; omega, hc, hc6, ?_⟩
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_succ, hd]
      have e : 3 * c * (10 ^ i * 10) = 10 * (3 * c * 10 ^ i) := by ring
      rw [e]
      omega
    · rw [if_neg hd] at h
      have h' := allsix L (by omega)
      refine ⟨0, d, by simp, hlt d (List.mem_cons_self), hd, ?_⟩
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
      simp only [pow_zero, mul_one]
      omega

lemma rep (m : ℕ) : 9 * (10 ^ m / 9) + 1 = 10 ^ m := by
  have h1 : 10 ^ m % 9 = 1 := by norm_num [Nat.pow_mod]
  have h2 := Nat.div_add_mod (10 ^ m) 9
  omega

/-- The digit-structure part of the conjecture. -/
lemma form (n p : ℕ) (hp : p.Prime) (hc : (Nat.digits 10 p).count 6 = n)
    (hlt : p < (10 ^ (n + 1) / 9) * 60 + 10) :
    ∃ b k c : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 6 ∧
      p + (6 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 60 + b := by
  have hrep := rep (n + 1)
  generalize hR : 10 ^ (n + 1) / 9 = R at hlt hrep ⊢
  have hp0 : 0 < p := hp.pos
  have hdig := Nat.digits_def' (b := 10) (by norm_num) hp0
  rw [hdig, count_cons_six] at hc
  have hpm := Nat.div_add_mod p 10
  have hb9 : p % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have h2 : ∀ t : ℕ, p = 2 * t → p = 2 := by
    intro t ht
    have hd : 2 ∣ p := ⟨t, ht⟩
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · exact h.symm
  have hb6 : p % 10 ≠ 6 := by
    intro h6
    have := h2 (5 * (p / 10) + 3) (by omega)
    omega
  have hb0 : p % 10 ≠ 0 := by
    intro h0
    have := h2 (5 * (p / 10)) (by omega)
    omega
  rw [if_neg hb6, add_zero] at hc
  have hofd := Nat.ofDigits_digits 10 (p / 10)
  have hall : ∀ d ∈ Nat.digits 10 (p / 10), d < 10 :=
    fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hle := List.count_le_length (a := 6) (l := Nat.digits 10 (p / 10))
  have hlen : (Nat.digits 10 (p / 10)).length ≤ n + 1 := by
    rw [Nat.digits_length_le_iff (by norm_num)]
    omega
  generalize hL : Nat.digits 10 (p / 10) = L at hc hofd hall hle hlen
  generalize hm : p / 10 = m at hofd hpm
  generalize hbb : p % 10 = b at hpm hb9 hb6 hb0
  rcases Nat.lt_or_ge L.length (n + 1) with hl | hl
  · -- all digits of `m` are sixes
    have ha := allsix L (by omega)
    have hln : L.length = n := by omega
    rw [hofd, hln] at ha
    rw [pow_succ] at hrep
    refine ⟨b, n + 1, 0, by omega, by omega, by omega, le_refl _, by norm_num, ?_⟩
    rw [pow_succ]
    omega
  · have hln : L.length = n + 1 := by omega
    obtain ⟨i, c, hi, hc10, hc6, he⟩ := onebad L hall (by omega)
    rw [hofd, hln] at he
    have hX : 0 < 10 ^ i := by positivity
    obtain ⟨X, hXe⟩ : ∃ X : ℕ, 10 ^ i = X := ⟨_, rfl⟩
    rw [hXe] at he hX
    have key : c < 6 := by
      by_contra hcon
      have h7 : 7 * X ≤ c * X := Nat.mul_le_mul_right X (by omega)
      have e2 : 3 * c * X = 3 * (c * X) := by ring
      rw [e2] at he
      omega
    refine ⟨b, i + 1, c, by omega, by omega, by omega, by omega, key, ?_⟩
    rw [pow_succ, hXe]
    interval_cases c <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037065.main := by
  intro h1 h2 n p hpl
  obtain ⟨hp, hc, hmin⟩ := hpl
  obtain ⟨q, hq, hqc, hqlt⟩ := h2 n (h1 n)
  have hpq : p ≤ q := by
    by_contra hcon
    exact hmin q (by omega) hq hqc
  exact form n p hp hc (lt_of_le_of_lt hpq hqlt)

end OMA.R_oeis_a037065_R1
