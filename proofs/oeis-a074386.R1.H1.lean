import OMAReductions.R_oeis_a074386_R1
import Mathlib

-- Step oeis-a074386.R1.H1: hypothesis H1 of reduction oeis-a074386.R1
-- Credit: @sebastianbachmaier
-- H1 := ∀ q a r : ℕ, q.Prime → 1 ≤ a → r.Prime → ArithmeticFunction.sigma 1 (q ^ a) = r ^ 2 →     q ^ a = 3 ∨ q ^ a = 81

/-! Package A: the sequence of all positive solutions of x X^2 - (x-1) Y^2 = 1. -/

def ljXY (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | k + 1 => ((2 * x - 1) * (ljXY x k).1 + 2 * (x - 1) * (ljXY x k).2,
              2 * x * (ljXY x k).1 + (2 * x - 1) * (ljXY x k).2)

def ljPQ (x X Y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (X, Y)
  | i + 1 => ((2 * x * X ^ 2 - 1) * (ljPQ x X Y i).1 + 2 * X * Y * (x - 1) * (ljPQ x X Y i).2,
              (2 * x * X ^ 2 - 1) * (ljPQ x X Y i).2 + 2 * X * Y * x * (ljPQ x X Y i).1)

theorem ljA_zero (x : ℤ) : ljXY x 0 = (1, 1) := rfl

theorem ljA_succ (x : ℤ) (k : ℕ) :
    ljXY x (k + 1) = ((2 * x - 1) * (ljXY x k).1 + 2 * (x - 1) * (ljXY x k).2,
      2 * x * (ljXY x k).1 + (2 * x - 1) * (ljXY x k).2) := rfl

theorem ljA_succ_fst (x : ℤ) (k : ℕ) :
    (ljXY x (k + 1)).1 = (2 * x - 1) * (ljXY x k).1 + 2 * (x - 1) * (ljXY x k).2 := rfl

theorem ljA_succ_snd (x : ℤ) (k : ℕ) :
    (ljXY x (k + 1)).2 = 2 * x * (ljXY x k).1 + (2 * x - 1) * (ljXY x k).2 := rfl

theorem ljA_PQ_zero (x X Y : ℤ) : ljPQ x X Y 0 = (X, Y) := rfl

theorem ljA_PQ_succ (x X Y : ℤ) (i : ℕ) :
    ljPQ x X Y (i + 1) =
      ((2 * x * X ^ 2 - 1) * (ljPQ x X Y i).1 + 2 * X * Y * (x - 1) * (ljPQ x X Y i).2,
        (2 * x * X ^ 2 - 1) * (ljPQ x X Y i).2 + 2 * X * Y * x * (ljPQ x X Y i).1) := rfl

theorem lj_inv (x : ℤ) (k : ℕ) : x * (ljXY x k).1 ^ 2 - (x - 1) * (ljXY x k).2 ^ 2 = 1 := by
  induction k with
  | zero =>
    rw [ljA_zero]
    dsimp only
    ring
  | succ k ih =>
    rw [ljA_succ_fst, ljA_succ_snd]
    linear_combination ih

theorem lj_pos (x : ℤ) (hx : 2 ≤ x) (k : ℕ) : 0 < (ljXY x k).1 ∧ 0 < (ljXY x k).2 := by
  induction k with
  | zero =>
    rw [ljA_zero]
    exact ⟨one_pos, one_pos⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have b1 : 0 ≤ (x - 2) * (ljXY x k).1 := mul_nonneg (by linarith) h1.le
    have b2 : 0 ≤ (x - 2) * (ljXY x k).2 := mul_nonneg (by linarith) h2.le
    rw [ljA_succ_fst, ljA_succ_snd]
    constructor <;> nlinarith

theorem ljA_step_le (x : ℤ) (hx : 2 ≤ x) (k : ℕ) :
    (2 * x - 1) * (ljXY x k).1 ≤ (ljXY x (k + 1)).1 := by
  rw [ljA_succ_fst]
  have h2 : 0 ≤ (x - 1) * (ljXY x k).2 := mul_nonneg (by linarith) (lj_pos x hx k).2.le
  linarith

theorem lj_growth (x : ℤ) (hx : 2 ≤ x) {j k : ℕ} (hjk : j < k) :
    (2 * x - 1) * (ljXY x j).1 ≤ (ljXY x k).1 := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ k ih =>
    rcases Nat.lt_or_ge j k with h | h
    · have h1 := ih h
      have h2 := ljA_step_le x hx k
      have h3 : 0 ≤ (x - 1) * (ljXY x k).1 := mul_nonneg (by linarith) (lj_pos x hx k).1.le
      linarith
    · have e : j = k := by omega
      subst e
      exact ljA_step_le x hx _

/-- The solution (2x-1, 2) of the Pell equation u^2 - x(x-1) v^2 = 1. -/
def ljA_fund (x : ℤ) : Pell.Solution₁ (x * (x - 1)) :=
  Pell.Solution₁.mk (2 * x - 1) 2 (by ring)

theorem ljA_fund_x (x : ℤ) : (ljA_fund x).x = 2 * x - 1 := Pell.Solution₁.x_mk _ _ _

theorem ljA_fund_y (x : ℤ) : (ljA_fund x).y = 2 := Pell.Solution₁.y_mk _ _ _

theorem ljA_pow_succ_x (x : ℤ) (n : ℕ) :
    (ljA_fund x ^ (n + 1)).x =
      (2 * x - 1) * (ljA_fund x ^ n).x + 2 * (x * (x - 1)) * (ljA_fund x ^ n).y := by
  rw [pow_succ, Pell.Solution₁.x_mul, ljA_fund_x, ljA_fund_y]
  ring

theorem ljA_pow_succ_y (x : ℤ) (n : ℕ) :
    (ljA_fund x ^ (n + 1)).y = 2 * (ljA_fund x ^ n).x + (2 * x - 1) * (ljA_fund x ^ n).y := by
  rw [pow_succ, Pell.Solution₁.y_mul, ljA_fund_x, ljA_fund_y]
  ring

theorem ljA_fund_aux (x u v : ℤ) (hx : 2 ≤ x) (hu : 1 < u)
    (h : u ^ 2 - x * (x - 1) * v ^ 2 = 1) : 2 * x - 1 ≤ u := by
  by_contra hlt0
  have hlt : u < 2 * x - 1 := not_le.mp hlt0
  have hd : 0 < x * (x - 1) := mul_pos (by linarith) (by linarith)
  have h1 : u ^ 2 < (2 * x - 1) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hlt) (show (0 : ℤ) < 2 * x - 1 + u by linarith)]
  have h2 : x * (x - 1) * v ^ 2 < x * (x - 1) * 4 := by nlinarith
  have hv2 : v ^ 2 < 4 := lt_of_mul_lt_mul_left h2 hd.le
  have hv_lo : -2 < v := by nlinarith
  have hv_hi : v < 2 := by nlinarith
  have hv : v ^ 2 = 0 ∨ v ^ 2 = 1 := by
    have h3 : v = -1 ∨ v = 0 ∨ v = 1 := by omega
    rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> norm_num
  rcases hv with h0 | h0
  · rw [h0] at h
    nlinarith
  · rw [h0] at h
    have h3 : x - 1 < u := by
      by_contra hc0
      have hc : u ≤ x - 1 := not_lt.mp hc0
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (show (0 : ℤ) ≤ x - 1 + u by linarith)]
    have h4 : u < x := by
      by_contra hc0
      have hc : x ≤ u := not_lt.mp hc0
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (show (0 : ℤ) ≤ u + x by linarith)]
    omega

theorem ljA_isFund (x : ℤ) (hx : 2 ≤ x) : Pell.IsFundamental (ljA_fund x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ljA_fund_x]
    linarith
  · rw [ljA_fund_y]
    norm_num
  · intro b hb
    rw [ljA_fund_x]
    exact ljA_fund_aux x b.x b.y hx hb b.prop

theorem ljA_pow (x : ℤ) (k : ℕ) :
    (ljXY x k).1 = (ljA_fund x ^ k).x + (x - 1) * (ljA_fund x ^ k).y ∧
      (ljXY x k).2 = (ljA_fund x ^ k).x + x * (ljA_fund x ^ k).y := by
  induction k with
  | zero =>
    rw [ljA_zero, pow_zero, Pell.Solution₁.x_one, Pell.Solution₁.y_one]
    constructor <;> dsimp only <;> ring
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [ljA_succ_fst, ljA_succ_snd, ljA_pow_succ_x, ljA_pow_succ_y, h1, h2]
    constructor <;> ring

theorem lj_param (x X Y : ℤ) (hx : 2 ≤ x) (hX : 0 < X) (hY : 0 < Y)
    (h : x * X ^ 2 - (x - 1) * Y ^ 2 = 1) : ∃ k : ℕ, (ljXY x k).1 = X ∧ (ljXY x k).2 = Y := by
  have hu : 0 < x * X - (x - 1) * Y := by
    by_contra hc0
    have hc : x * X - (x - 1) * Y ≤ 0 := not_lt.mp hc0
    have p1 : 0 < x * X := mul_pos (by linarith) hX
    have p2 : 0 ≤ (x - 1) * Y := mul_nonneg (by linarith) hY.le
    have h1 : 0 ≤ ((x - 1) * Y - x * X) * ((x - 1) * Y + x * X) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : x ^ 2 * X ^ 2 = x + x * (x - 1) * Y ^ 2 := by linear_combination x * h
    have h3 : 0 ≤ (x - 1) * Y ^ 2 := mul_nonneg (by linarith) (sq_nonneg Y)
    nlinarith
  have hv : 0 ≤ Y - X := by
    by_contra hc0
    have hc : Y - X < 0 := not_le.mp hc0
    have h0 : Y + 1 ≤ X := by linarith
    have h1 : Y ^ 2 + 1 ≤ X ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h0) (show (0 : ℤ) ≤ X + (Y + 1) by linarith)]
    have h2 : 0 ≤ (x - 1) * (X ^ 2 - (Y ^ 2 + 1)) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg Y]
  have hprop : (x * X - (x - 1) * Y) ^ 2 - x * (x - 1) * (Y - X) ^ 2 = 1 := by
    linear_combination h
  obtain ⟨n, hn⟩ := (ljA_isFund x hx).eq_pow_of_nonneg
    (a := Pell.Solution₁.mk (x * X - (x - 1) * Y) (Y - X) hprop)
    (by rw [Pell.Solution₁.x_mk]; exact hu) (by rw [Pell.Solution₁.y_mk]; exact hv)
  refine ⟨n, ?_, ?_⟩
  · rw [(ljA_pow x n).1, ← hn, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]
    ring
  · rw [(ljA_pow x n).2, ← hn, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]
    ring

theorem ljA_add (x : ℤ) (k n : ℕ) :
    ljXY x (k + n) =
      ((ljA_fund x ^ n).x * (ljXY x k).1 + (x - 1) * (ljA_fund x ^ n).y * (ljXY x k).2,
        x * (ljA_fund x ^ n).y * (ljXY x k).1 + (ljA_fund x ^ n).x * (ljXY x k).2) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_zero, Pell.Solution₁.x_one, Pell.Solution₁.y_one]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  | succ n ih =>
    rw [← Nat.add_assoc, ljA_succ, ih, ljA_pow_succ_x, ljA_pow_succ_y]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

theorem ljA_odd (x : ℤ) (j : ℕ) :
    (ljA_fund x ^ (2 * j + 1)).x = 2 * x * (ljXY x j).1 ^ 2 - 1 ∧
      (ljA_fund x ^ (2 * j + 1)).y = 2 * (ljXY x j).1 * (ljXY x j).2 := by
  have hp := (ljA_fund x ^ j).prop
  obtain ⟨h1, h2⟩ := ljA_pow x j
  have e : ljA_fund x ^ (2 * j + 1) = ljA_fund x ^ j * ljA_fund x ^ j * ljA_fund x := by
    rw [pow_succ, two_mul, pow_add]
  rw [e, h1, h2]
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, ljA_fund_x, ljA_fund_y]
  constructor
  · linear_combination (-1 : ℤ) * hp
  · ring

theorem lj_comp (x : ℤ) (j i : ℕ) :
    ljXY x (j * (2 * i + 1) + i) = ljPQ x (ljXY x j).1 (ljXY x j).2 i := by
  induction i with
  | zero =>
    rw [ljA_PQ_zero]
    have e : j * (2 * 0 + 1) + 0 = j := by ring
    rw [e]
  | succ i ih =>
    have e : j * (2 * (i + 1) + 1) + (i + 1) = (j * (2 * i + 1) + i) + (2 * j + 1) := by ring
    rw [e, ljA_add, ih, (ljA_odd x j).1, (ljA_odd x j).2, ljA_PQ_succ]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

-- Package B: congruences for the two sequences, and the two closing lemmas

theorem ljB_XY_zero_fst (x : ℤ) : (ljXY x 0).1 = 1 := rfl

theorem ljB_XY_zero_snd (x : ℤ) : (ljXY x 0).2 = 1 := rfl

theorem ljB_XY_succ_fst (x : ℤ) (k : ℕ) :
    (ljXY x (k + 1)).1 = (2 * x - 1) * (ljXY x k).1 + 2 * (x - 1) * (ljXY x k).2 := rfl

theorem ljB_XY_succ_snd (x : ℤ) (k : ℕ) :
    (ljXY x (k + 1)).2 = 2 * x * (ljXY x k).1 + (2 * x - 1) * (ljXY x k).2 := rfl

theorem ljB_PQ_zero_fst (x X Y : ℤ) : (ljPQ x X Y 0).1 = X := rfl

theorem ljB_PQ_zero_snd (x X Y : ℤ) : (ljPQ x X Y 0).2 = Y := rfl

theorem ljB_PQ_succ_fst (x X Y : ℤ) (i : ℕ) :
    (ljPQ x X Y (i + 1)).1 =
      (2 * x * X ^ 2 - 1) * (ljPQ x X Y i).1 + 2 * X * Y * (x - 1) * (ljPQ x X Y i).2 := rfl

theorem ljB_PQ_succ_snd (x X Y : ℤ) (i : ℕ) :
    (ljPQ x X Y (i + 1)).2 =
      (2 * x * X ^ 2 - 1) * (ljPQ x X Y i).2 + 2 * X * Y * x * (ljPQ x X Y i).1 := rfl

/-- Both components of `ljXY` modulo `x`. -/
theorem ljB_modx_aux (x : ℤ) (k : ℕ) :
    x ∣ (ljXY x k).1 - (-1) ^ k * (2 * (k : ℤ) + 1) ∧ x ∣ (ljXY x k).2 - (-1) ^ k := by
  induction k with
  | zero =>
    rw [ljB_XY_zero_fst, ljB_XY_zero_snd, Nat.cast_zero]
    exact ⟨⟨0, by ring⟩, ⟨0, by ring⟩⟩
  | succ k ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    rw [ljB_XY_succ_fst, ljB_XY_succ_snd]
    constructor
    · refine ⟨2 * (-1) ^ k * (2 * (k : ℤ) + 1) + (2 * x - 1) * a + 2 * (-1) ^ k
        + 2 * (x - 1) * b, ?_⟩
      push_cast
      linear_combination (2 * x - 1) * ha + 2 * (x - 1) * hb
    · refine ⟨2 * (ljXY x k).1 + 2 * (-1) ^ k + (2 * x - 1) * b, ?_⟩
      linear_combination (2 * x - 1) * hb

theorem lj_modx (x : ℤ) (k : ℕ) : x ∣ (ljXY x k).1 - (-1) ^ k * (2 * (k : ℤ) + 1) :=
  (ljB_modx_aux x k).1

/-- The strengthened induction statement behind `lj_core`: with `E = x * X ^ 2`, the numbers
`p = (-1) ^ i * P_i / X` and `t = (-1) ^ (i + 1) * (x - 1) * Y * Q_i` are known modulo `E ^ 2`
(after multiplication by 3). -/
theorem ljB_core_aux (x X Y : ℤ) (h : x * X ^ 2 - (x - 1) * Y ^ 2 = 1) (i : ℕ) :
    ∃ p t c d : ℤ, (ljPQ x X Y i).1 = (-1) ^ i * X * p ∧
      (x - 1) * Y * (ljPQ x X Y i).2 = (-1) ^ (i + 1) * t ∧
      3 * p = (2 * (i : ℤ) + 1) * (3 - 2 * (x * X ^ 2) * ((i : ℤ) * ((i : ℤ) + 1)))
        + (x * X ^ 2) ^ 2 * c ∧
      3 * t = 3 * (1 - (x * X ^ 2) * (2 * (i : ℤ) ^ 2 + 2 * (i : ℤ) + 1))
        + (x * X ^ 2) ^ 2 * d := by
  induction i with
  | zero =>
    refine ⟨1, 1 - x * X ^ 2, 0, 0, ?_, ?_, ?_, ?_⟩
    · rw [ljB_PQ_zero_fst]
      ring
    · rw [ljB_PQ_zero_snd]
      linear_combination (-1 : ℤ) * h
    · rw [Nat.cast_zero]
      ring
    · rw [Nat.cast_zero]
      ring
  | succ i ih =>
    obtain ⟨p, t, c, d, hP, hQ, hp, ht⟩ := ih
    refine ⟨(1 - 2 * (x * X ^ 2)) * p + 2 * t,
      (1 - 2 * (x * X ^ 2)) * t + 2 * (x * X ^ 2) * (x * X ^ 2 - 1) * p,
      4 * (i : ℤ) * ((i : ℤ) + 1) * (2 * (i : ℤ) + 1) + (1 - 2 * (x * X ^ 2)) * c + 2 * d,
      6 * (2 * (i : ℤ) ^ 2 + 2 * (i : ℤ) + 1) + (1 - 2 * (x * X ^ 2)) * d
        + 6 * (2 * (i : ℤ) + 1)
        - 4 * (x * X ^ 2 - 1) * (2 * (i : ℤ) + 1) * ((i : ℤ) * ((i : ℤ) + 1))
        + 2 * (x * X ^ 2) * (x * X ^ 2 - 1) * c, ?_, ?_, ?_, ?_⟩
    · rw [ljB_PQ_succ_fst]
      linear_combination (2 * x * X ^ 2 - 1) * hP + 2 * X * hQ
    · rw [ljB_PQ_succ_snd]
      linear_combination (2 * x * X ^ 2 - 1) * hQ + 2 * x * X * (x * X ^ 2 - 1) * hP
        - 2 * x * X * (ljPQ x X Y i).1 * h
    · push_cast
      linear_combination (1 - 2 * (x * X ^ 2)) * hp + 2 * ht
    · push_cast
      linear_combination (1 - 2 * (x * X ^ 2)) * ht
        + 2 * (x * X ^ 2) * (x * X ^ 2 - 1) * hp

theorem lj_core (x X Y : ℤ) (h : x * X ^ 2 - (x - 1) * Y ^ 2 = 1) (i : ℕ) :
    ∃ p : ℤ, (ljPQ x X Y i).1 = (-1) ^ i * X * p ∧
      (x * X ^ 2) ^ 2 ∣ 3 * p - (2 * (i : ℤ) + 1) * (3 - 2 * (x * X ^ 2) * ((i : ℤ) * ((i : ℤ) + 1))) := by
  obtain ⟨p, t, c, d, hP, -, hp, -⟩ := ljB_core_aux x X Y h i
  exact ⟨p, hP, ⟨c, by linear_combination hp⟩⟩

theorem lj_end5 {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (m i : ℕ) (hi : 2 * i + 1 = q) (X p : ℤ) (hX : 0 < X)
    (hprod : (q : ℤ) ^ m = (-1) ^ i * X * p)
    (hdiv : ((q : ℤ) * X ^ 2) ^ 2 ∣
      3 * p - (2 * (i : ℤ) + 1) * (3 - 2 * ((q : ℤ) * X ^ 2) * ((i : ℤ) * ((i : ℤ) + 1)))) :
    (q : ℤ) ^ m = q * X := by
  have hi' : 2 * (i : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hi
  have hq5 : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast h5
  have hqpos : (0 : ℤ) < (q : ℤ) := by linarith
  -- q ^ 2 is prime to 3
  have hcop3 : IsCoprime ((q : ℤ) ^ 2) (3 : ℤ) := by
    have hc : Nat.Coprime q 3 := (Nat.coprime_primes hq Nat.prime_three).2 (by omega)
    have hc' : IsCoprime (q : ℤ) (3 : ℤ) := by
      exact_mod_cast Nat.isCoprime_iff_coprime.2 hc
    exact hc'.pow_left
  -- q ^ 2 divides 3 * (p - q), hence p - q
  obtain ⟨c, hc⟩ := hdiv
  have h1 : (q : ℤ) ^ 2 ∣ 3 * (p - q) :=
    ⟨X ^ 4 * c - 2 * X ^ 2 * ((i : ℤ) * ((i : ℤ) + 1)), by
      linear_combination hc + (3 - 2 * ((q : ℤ) * X ^ 2) * ((i : ℤ) * ((i : ℤ) + 1))) * hi'⟩
  obtain ⟨d, hd⟩ := hcop3.dvd_of_dvd_mul_left h1
  -- p = q * (1 + q * d), and the cofactor is a unit because it divides q ^ m and is prime to q
  have hp : p = (q : ℤ) * (1 + q * d) := by linear_combination hd
  have hcop0 : IsCoprime (1 + (q : ℤ) * d) (q : ℤ) := ⟨1, -d, by ring⟩
  have hcop : IsCoprime (1 + (q : ℤ) * d) ((q : ℤ) ^ m) := hcop0.pow_right
  have hdvd : (1 + (q : ℤ) * d) ∣ (q : ℤ) ^ m :=
    ⟨(-1) ^ i * X * q, by linear_combination hprod + (-1) ^ i * X * hp⟩
  have hu : IsUnit (1 + (q : ℤ) * d) := hcop.isUnit_of_dvd hdvd
  rcases Int.isUnit_iff.1 hu with h1' | h1'
  · have hpq : p = (q : ℤ) := by linear_combination hp + (q : ℤ) * h1'
    rcases neg_one_pow_eq_or ℤ i with hs | hs
    · linear_combination hprod + X * p * hs + X * hpq
    · have hneg : (q : ℤ) ^ m = -(X * q) := by
        linear_combination hprod + X * p * hs - X * hpq
      have hpos1 : 0 < (q : ℤ) ^ m := pow_pos hqpos m
      have hpos2 : 0 < X * (q : ℤ) := mul_pos hX hqpos
      linarith
  · have hle : (q : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) ⟨-d, by linear_combination h1'⟩
    linarith

/-- A divisor of a power of 3 that is bigger than 1 is a multiple of 3. -/
theorem ljB_three_dvd (n : ℤ) (m : ℕ) (hn : 1 < n) (h : n ∣ (3 : ℤ) ^ m) : (3 : ℤ) ∣ n := by
  by_contra h3
  have hc : IsCoprime (3 : ℤ) n := Int.prime_three.coprime_iff_not_dvd.2 h3
  have hc2 : IsCoprime n ((3 : ℤ) ^ m) := hc.symm.pow_right
  have hu : IsUnit n := hc2.isUnit_of_dvd h
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> linarith

theorem lj_end3 (m : ℕ) (X : ℤ) (hX : 0 < X) (h : (3 : ℤ) ^ m = 3 * X * (4 * X ^ 2 - 1)) : m = 2 := by
  have hX1 : X = 1 := by
    by_contra hne
    have h2 : 2 ≤ X := by omega
    obtain ⟨a, ha⟩ := ljB_three_dvd (2 * X - 1) m (by linarith)
      ⟨3 * X * (2 * X + 1), by rw [h]; ring⟩
    obtain ⟨b, hb⟩ := ljB_three_dvd (2 * X + 1) m (by linarith)
      ⟨3 * X * (2 * X - 1), by rw [h]; ring⟩
    omega
  rw [hX1] at h
  have h9 : (3 : ℤ) ^ m = 3 ^ 2 := by
    rw [h]
    norm_num
  exact Int.pow_right_injective (by decide) h9

-- Package C: the case of an odd exponent, the equation for an even exponent, the final glue.

theorem ljC_geom_split (q u : ℕ) :
    ∑ i ∈ Finset.range (2 * u), q ^ i = (q ^ u + 1) * ∑ i ∈ Finset.range u, q ^ i := by
  rw [two_mul, Finset.sum_range_add]
  simp only [pow_add, ← Finset.mul_sum]
  ring

theorem ljC_PQ_one (x X Y : ℤ) :
    (ljPQ x X Y 1).1 = (2 * x * X ^ 2 - 1) * X + 2 * X * Y * (x - 1) * Y := rfl

theorem lj_odd_case {q a r : ℕ} (hq : q.Prime) (hr : r.Prime) (ha : Odd a)
    (h : ∑ i ∈ Finset.range (a + 1), q ^ i = r ^ 2) : q ^ a = 3 := by
  obtain ⟨t, rfl⟩ := ha
  have h2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have e : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
  rw [e, ljC_geom_split] at h
  have hlt : ∑ i ∈ Finset.range (t + 1), q ^ i < q ^ (t + 1) :=
    Nat.geomSum_lt h2 (fun k hk => Finset.mem_range.mp hk)
  have hdiv : ∑ i ∈ Finset.range (t + 1), q ^ i ∣ r ^ 2 := Dvd.intro_left _ h
  obtain ⟨j, hj, hA⟩ := (Nat.dvd_prime_pow hr).mp hdiv
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · -- the short factor is 1
    rw [pow_zero] at hA
    have ht : t = 0 := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · exact h0
      · exfalso
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [Finset.sum_range_succ] at hA
        have hge : 2 ≤ q ^ (s + 1) :=
          calc 2 ≤ q := h2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    subst ht
    rw [hA] at h
    have hq1 : q + 1 = r ^ 2 := by simpa using h
    obtain ⟨w, rfl⟩ : ∃ w, r = w + 1 := ⟨r - 1, by omega⟩
    have hd : w ∣ q := ⟨w + 2, by nlinarith [hq1]⟩
    rcases (Nat.dvd_prime hq).mp hd with h1 | h1
    · rw [h1] at hq1
      have h3 : q = 3 := by
        norm_num at hq1
        omega
      rw [h3]
      norm_num
    · exfalso
      rw [h1] at hq1
      nlinarith [hq1, h2]
  · -- the short factor is r
    exfalso
    rw [pow_one] at hA
    rw [hA] at h hlt
    have h' : (q ^ (t + 1) + 1) * r = r * r := by rw [h, sq]
    have h'' := Nat.eq_of_mul_eq_mul_right hr.pos h'
    omega
  · -- the short factor is r ^ 2
    exfalso
    rw [hA] at h
    nlinarith [Nat.mul_pos (pow_pos hq.pos (t + 1)) (pow_pos hr.pos 2)]

theorem lj_even_eq {q m r : ℕ} (hq : q.Prime) (h : ∑ i ∈ Finset.range (2 * m + 1), q ^ i = r ^ 2) :
    (q : ℤ) * ((q : ℤ) ^ m) ^ 2 - ((q : ℤ) - 1) * (r : ℤ) ^ 2 = 1 := by
  have _hq2 : 2 ≤ q := hq.two_le
  have hz : ∑ i ∈ Finset.range (2 * m + 1), (q : ℤ) ^ i = (r : ℤ) ^ 2 := by exact_mod_cast h
  have g := geom_sum_mul (q : ℤ) (2 * m + 1)
  rw [hz] at g
  linear_combination (-1 : ℤ) * g

theorem lj_even_case {q m r : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (h : ∑ i ∈ Finset.range (2 * m + 1), q ^ i = r ^ 2) : q = 3 ∧ m = 2 := by
  have heq := lj_even_eq hq h
  have hq2 : 2 ≤ q := hq.two_le
  have hq2z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
  have hsum : 0 < ∑ i ∈ Finset.range (2 * m + 1), q ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  rw [h] at hsum
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0] at hsum
      norm_num at hsum
    · exact h0
  have hrz : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hrpos
  have hXpos : (0 : ℤ) < (q : ℤ) ^ m := pow_pos (by linarith) m
  obtain ⟨k, hk1, _⟩ := lj_param (q : ℤ) ((q : ℤ) ^ m) (r : ℤ) hq2z hXpos hrz heq
  -- q divides 2 * k + 1
  have hmod := lj_modx (q : ℤ) k
  rw [hk1] at hmod
  have hqdvd : (q : ℤ) ∣ (q : ℤ) ^ m := dvd_pow_self _ (by omega)
  have h3 := dvd_sub hqdvd hmod
  rw [sub_sub_cancel] at h3
  have h4 : (q : ℤ) ∣ 2 * (k : ℤ) + 1 := by
    rcases neg_one_pow_eq_or ℤ k with e | e
    · rw [e, one_mul] at h3
      exact h3
    · rw [e, neg_one_mul] at h3
      exact dvd_neg.mp h3
  have h5 : q ∣ 2 * k + 1 := by exact_mod_cast h4
  obtain ⟨c, hc⟩ := h5
  have hodd : Odd (q * c) := ⟨k, hc.symm⟩
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := Nat.odd_mul.mp hodd
  have hi1 : 1 ≤ i := by omega
  have hkk : k = j * (2 * i + 1) + i := by
    have e : 2 * k + 1 = 2 * (j * (2 * i + 1) + i) + 1 := by
      rw [hc, hi, hj]
      ring
    omega
  have hjk : j < k := by
    rw [hkk]
    nlinarith [Nat.zero_le (j * i), hi1]
  -- the solution number k is an odd power of the solution number j
  have hcomp := lj_comp (q : ℤ) j i
  have hinv := lj_inv (q : ℤ) j
  have hXp := (lj_pos (q : ℤ) hq2z j).1
  have hP : (q : ℤ) ^ m = (ljPQ (q : ℤ) (ljXY (q : ℤ) j).1 (ljXY (q : ℤ) j).2 i).1 := by
    rw [← hk1, hkk, hcomp]
  obtain ⟨p, hp1, hp2⟩ := lj_core (q : ℤ) (ljXY (q : ℤ) j).1 (ljXY (q : ℤ) j).2 hinv i
  rcases Nat.lt_or_ge q 5 with h5' | h5'
  · have hi1' : i = 1 := by omega
    have hq3 : q = 3 := by omega
    have hq3z : (q : ℤ) = 3 := by
      rw [hq3]
      norm_num
    rw [hi1', ljC_PQ_one] at hP
    rw [hq3z] at hP hinv hXp
    have hfin : (3 : ℤ) ^ m = 3 * (ljXY 3 j).1 * (4 * (ljXY 3 j).1 ^ 2 - 1) := by
      linear_combination hP - 2 * (ljXY 3 j).1 * hinv
    exact ⟨hq3, lj_end3 m _ hXp hfin⟩
  · exfalso
    have hend := lj_end5 hq h5' m i hi.symm _ p hXp (hP.trans hp1) hp2
    have hgr := lj_growth (q : ℤ) hq2z hjk
    rw [hk1, hend] at hgr
    nlinarith [mul_pos (by linarith : (0 : ℤ) < (q : ℤ) - 1) hXp]

theorem OMA.solution : OMA.R_oeis_a074386_R1.H1 := by
  intro q a r hq ha hr h
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq] at h
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    obtain ⟨rfl, rfl⟩ := lj_even_case hq hm h
    right
    norm_num
  · left
    exact lj_odd_case hq hr ⟨m, rfl⟩ h
