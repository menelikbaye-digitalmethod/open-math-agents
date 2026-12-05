import OMAStatements.S_oeis_a084189

open OMA.S_oeis_a084189

private theorem decimal_interval (n : ℕ) (hn : n ≠ 0) (hp : Pal n) :
    ∃ k : ℕ, n % 10 * 10^k ≤ n ∧ n < (n % 10 + 1) * 10^k := by
  unfold Pal at hp
  cases h : (Nat.digits 10 n).reverse with
  | nil =>
    have hn' : Nat.digits 10 n = [] := by rw [← hp, h]
    exact (hn (Nat.digits_eq_nil_iff_eq_zero.mp hn')).elim
  | cons d t =>
    have hdg : Nat.digits 10 n = t.reverse ++ [d] := by
      simpa [List.reverse_cons] using congrArg List.reverse h
    have hmod : n % 10 = d := by
      rw [← Nat.head!_digits (b:=10) (n:=n) (by decide), ← hp, h]
      rfl
    have digit_bound (u : ℕ) (hu : u ∈ t.reverse) : u < 10 := by
      apply Nat.digits_lt_base (by decide : 1 < 10)
      rw [hdg]
      exact List.mem_append_left _ hu
    have hv := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=t.reverse) (by decide) digit_bound
    have heq : n = Nat.ofDigits 10 t.reverse + 10^t.reverse.length * d := by
      rw [← Nat.ofDigits_digits 10 n, hdg, Nat.ofDigits_append, Nat.ofDigits_singleton]
    refine ⟨t.reverse.length, ?_⟩
    rw [hmod]
    constructor <;> nlinarith only [heq, hv, Nat.zero_le (Nat.ofDigits 10 t.reverse)]

private theorem prime_digits (p : ℕ) (hp : p.Prime)
    (h : ∀ d ∈ Nat.digits 10 p, 4 ≤ d) :
    p % 10 = 5 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have hn : Nat.digits 10 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
  have hd := h _ (List.head!_mem_self hn)
  rw [Nat.head!_digits (by decide : (10 : ℕ) ≠ 1)] at hd
  have hm : p % 10 < 10 := Nat.mod_lt _ (by decide)
  rcases hp.eq_two_or_odd with he | ho
  · omega
  · omega

private theorem prime_five {p : ℕ} (hp : p.Prime) (h : p % 10 = 5) : p = 5 := by
  have hd : 5 ∣ p := by omega
  rcases (Nat.dvd_prime hp).mp hd with h0 | h0
  · omega
  · exact h0.symm

private theorem mul_strict {a b c d : ℕ} (h1 : a < c) (h2 : b < d) : a*b < c*d := by
  exact (Nat.mul_le_mul_right b h1.le).trans_lt (Nat.mul_lt_mul_of_pos_left h2 (by omega))

private theorem pow_scale_unique {n j k : ℕ} (hj : 10^j ≤ n) (hj' : n < 10^(j+1))
    (hk : 10^k ≤ n) (hk' : n < 10^(k+1)) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact ((not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : j+1 ≤ k))).elim
      (hk.trans_lt hj'))
  · exact h
  · exact ((not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : k+1 ≤ j))).elim
      (hj.trans_lt hk'))

theorem OMA.solution : type_of% @OMA.S_oeis_a084189.main := by
  intro p q hp hq pp qp rp
  by_contra! h
  have hd (d : ℕ) (hd : d ∈ Nat.digits 10 p) : 4 ≤ d :=
    by have he := h d (List.mem_append_left _ hd); omega
  have he (d : ℕ) (he : d ∈ Nat.digits 10 q) : 4 ≤ d :=
    by have er := h d (List.mem_append_right _ he); omega
  have dp := prime_digits p hp hd
  have dq := prime_digits q hq he
  obtain ⟨a, lp, up⟩ := decimal_interval p hp.ne_zero pp
  obtain ⟨b, lq, uq⟩ := decimal_interval q hq.ne_zero qp
  obtain ⟨c, lr, ur⟩ := decimal_interval (p*q) (mul_ne_zero hp.ne_zero hq.ne_zero) rp
  let m : ℕ := 10^a * 10^b
  have hm : 0 < m := by dsimp [m]; positivity
  have ha : 0 < 10^a := by positivity
  have hb : 0 < 10^b := by positivity
  have hpU : p < 10 * 10^a := up.trans_le
    (Nat.mul_le_mul_right _ (by have := Nat.mod_lt p (by decide : 0 < 10); omega))
  have hqU : q < 10 * 10^b := uq.trans_le
    (Nat.mul_le_mul_right _ (by have := Nat.mod_lt q (by decide : 0 < 10); omega))
  have hpL : 5 * 10^a ≤ p :=
    (Nat.mul_le_mul_right _ (by rcases dp with x|x|x <;> omega : 5 ≤ p%10)).trans lp
  have hqL : 5 * 10^b ≤ q :=
    (Nat.mul_le_mul_right _ (by rcases dq with x|x|x <;> omega : 5 ≤ q%10)).trans lq
  have hrl : 10^((a+b)+1) ≤ p*q := by
    rw [pow_succ, pow_add]
    have h1 := Nat.mul_le_mul hpL hqL
    nlinarith only [h1, Nat.zero_le (10^a * 10^b)]
  have hru : p*q < 10^((a+b)+1+1) := by
    rw [pow_succ, pow_succ, pow_add]
    have h1 := mul_strict hpU hqU
    nlinarith only [h1]
  have hlast : (p*q)%10 = ((p%10)*(q%10))%10 := Nat.mul_mod _ _ _
  have hpos : 1 ≤ (p*q)%10 := by
    rw [hlast]
    rcases dp with h1|h1|h1 <;> rcases dq with h2|h2|h2 <;> norm_num [h1,h2]
  have hlScale : 10^c ≤ p*q := by
    have h0 : 1 * 10^c ≤ (p*q)%10 * 10^c := Nat.mul_le_mul_right _ hpos
    exact (by simpa only [one_mul] using h0 : 10^c ≤ (p*q)%10 * 10^c).trans lr
  have huScale : p*q < 10^(c+1) := by
    rw [pow_succ, mul_comm (10^c) 10]
    exact ur.trans_le (Nat.mul_le_mul_right _ (by have := Nat.mod_lt (p*q) (by decide : 0 < 10); omega))
  have hc := pow_scale_unique hlScale huScale hrl hru
  have h10 : 10^c = 10*m := by
    rw [hc, pow_succ, pow_add]
    exact mul_comm _ _
  rw [h10] at lr ur
  have lo := Nat.mul_le_mul lp lq
  have hi := mul_strict up uq
  have p5 (e : p%10=5) : p*q < 50*m := by
    rw [prime_five hp e]
    have hq' := Nat.mul_lt_mul_of_pos_left hqU (by decide : 0<5)
    have hb' : 10^b ≤ m := by
      dsimp [m]
      simpa using Nat.mul_le_mul_right (10^b) (show 1≤10^a by omega)
    nlinarith only [hq', hb']
  have q5 (e : q%10=5) : p*q < 50*m := by
    rw [prime_five hq e]
    have hp' := Nat.mul_lt_mul_of_pos_right hpU (by decide : 0<5)
    have ha' : 10^a ≤ m := by
      dsimp [m]
      simpa using Nat.mul_le_mul_left (10^a) (show 1≤10^b by omega)
    nlinarith only [hp', ha']
  rcases dp with xp|xp|xp <;> rcases dq with xq|xq|xq
  all_goals norm_num [xp,xq] at hlast lo hi
  all_goals rw [hlast] at lr ur
  all_goals first
    | dsimp [m] at lr ur hm
      nlinarith only [lo, hi, lr, ur, hm]
    | have hs := p5 xp
      nlinarith only [hs,lr]
    | have hs := q5 xq
      nlinarith only [hs,lr]