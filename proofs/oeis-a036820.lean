import OMAStatements.S_oeis_a036820
import Mathlib

namespace OMA.Hept
open PowerSeries

/-- Parts allowed in A036820: residues 0, 1, 4 modulo 5. -/
def allowed (i : ℕ) : Prop := i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 4

instance : DecidablePred allowed := fun i => by unfold allowed; infer_instance

/-- Truncated Euler-type denominator: product of `1 - X^i` over allowed `i` in `1..M`. -/
noncomputable def den (M : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ (Finset.Icc 1 M).filter allowed, (1 - (X : PowerSeries ℤ) ^ i)

/-- The generating series of A036820. -/
noncomputable def genA : PowerSeries ℤ :=
  PowerSeries.mk fun n => (OMA.S_oeis_a036820.a n : ℤ)

open OMA.S_oeis_a036820 (hept sgn)

/-! ### Arithmetic of `hept` and `sgn` -/

theorem two_hept_odd (t : ℕ) : 2 * hept (2 * t + 1) = (t + 1) * (5 * t + 2) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have h3 : 5 * (t + 1) - 3 = 5 * t + 2 := by omega
  have h4 : 2 ∣ (t + 1) * (5 * t + 2) := by
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exact ⟨(2 * s + 1) * (5 * s + 1), by ring⟩
    · exact ⟨(s + 1) * (10 * s + 7), by ring⟩
  rw [hept, if_pos h1, h2, h3, Nat.mul_div_cancel' h4]

theorem two_hept_even (t : ℕ) : 2 * hept (2 * t + 2) = (t + 1) * (5 * t + 8) := by
  have h1 : ¬ (2 * t + 2) % 2 = 1 := by omega
  have h2 : (2 * t + 2) / 2 = t + 1 := by omega
  have h3 : 5 * (t + 1) + 3 = 5 * t + 8 := by omega
  have h4 : 2 ∣ (t + 1) * (5 * t + 8) := by
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exact ⟨(2 * s + 1) * (5 * s + 4), by ring⟩
    · exact ⟨(s + 1) * (10 * s + 13), by ring⟩
  rw [hept, if_neg h1, h2, h3, Nat.mul_div_cancel' h4]

theorem sgn_odd (t : ℕ) : sgn (2 * t + 1) = (-1) ^ t := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · have h : (2 * (2 * s) + 1 - 1) % 4 < 2 := by omega
    rw [sgn, if_pos h, Even.neg_one_pow ⟨s, by ring⟩]
  · have h : ¬ (2 * (2 * s + 1) + 1 - 1) % 4 < 2 := by omega
    rw [sgn, if_neg h, Odd.neg_one_pow ⟨s, rfl⟩]

theorem sgn_even (t : ℕ) : sgn (2 * t + 2) = (-1) ^ t := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · have h : (2 * (2 * s) + 2 - 1) % 4 < 2 := by omega
    rw [sgn, if_pos h, Even.neg_one_pow ⟨s, by ring⟩]
  · have h : ¬ (2 * (2 * s + 1) + 2 - 1) % 4 < 2 := by omega
    rw [sgn, if_neg h, Odd.neg_one_pow ⟨s, rfl⟩]

theorem hept_odd_ge (t : ℕ) : 5 * t + 1 ≤ hept (2 * t + 1) := by
  nlinarith [two_hept_odd t, Nat.le_mul_self t]

theorem hept_even_ge (t : ℕ) : 5 * t + 1 ≤ hept (2 * t + 2) := by
  nlinarith [two_hept_even t, Nat.le_mul_self t]

theorem le_hept (k : ℕ) : k ≤ hept k := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · rcases s with _ | t
    · exact Nat.zero_le _
    · have := hept_even_ge t
      have e : 2 * (t + 1) = 2 * t + 2 := by ring
      rw [e]
      have := two_hept_even t
      nlinarith [Nat.le_mul_self t]
  · have := two_hept_odd s
    nlinarith [Nat.le_mul_self s]

theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have := Nat.choose_succ_succ n 1
  simp at this
  omega

theorem two_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [choose_two_succ]; nlinarith

theorem exp0 (N : ℕ) :
    5 * N.choose 2 + N + 5 * N * (2 * N - N) = 5 * N.choose 2 + N + 5 * N * N + 0 := by
  have : 2 * N - N = N := by omega
  rw [this]; rfl

theorem exp1 (N t : ℕ) (h : t < N) :
    5 * (N + (t + 1)).choose 2 + (N + (t + 1)) + 5 * N * (2 * N - (N + (t + 1)))
      = 5 * N.choose 2 + N + 5 * N * N + hept (2 * t + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + (t + 1) := ⟨N - (t + 1), by omega⟩
  have e : 2 * (r + (t + 1)) - (r + (t + 1) + (t + 1)) = r := by omega
  rw [e]
  have h1 := two_choose (r + (t + 1) + (t + 1))
  have h2 := two_choose (r + (t + 1))
  have h3 := two_hept_odd t
  nlinarith

theorem exp2 (N t : ℕ) (h : t < N) :
    5 * (N - (t + 1)).choose 2 + (N - (t + 1)) + 5 * N * (2 * N - (N - (t + 1)))
      = 5 * N.choose 2 + N + 5 * N * N + hept (2 * t + 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + (t + 1) := ⟨N - (t + 1), by omega⟩
  have e : 2 * (r + (t + 1)) - (r + (t + 1) - (t + 1)) = r + (t + 1) + (t + 1) := by omega
  have e' : r + (t + 1) - (t + 1) = r := by omega
  rw [e, e']
  have h1 := two_choose r
  have h2 := two_choose (r + (t + 1))
  have h3 := two_hept_even t
  nlinarith

/-! ### Reindexing sums -/

theorem center_split {α : Type*} [AddCommMonoid α] (N : ℕ) : ∀ c : ℕ → α,
    ∑ j ∈ Finset.range (2 * N + 1), c j
      = c N + ∑ t ∈ Finset.range N, (c (N + (t + 1)) + c (N - (t + 1))) := by
  induction N with
  | zero => intro c; simp
  | succ N ih =>
    intro c
    have e : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ', ih (fun j => c (j + 1)),
      Finset.sum_range_succ]
    have e1 : N + 1 + (N + 1) = 2 * N + 1 + 1 := by ring
    have e2 : N + 1 - (N + 1) = 0 := by omega
    rw [e1, e2]
    have e3 : ∑ t ∈ Finset.range N, (c (N + (t + 1) + 1) + c (N - (t + 1) + 1))
        = ∑ t ∈ Finset.range N, (c (N + 1 + (t + 1)) + c (N + 1 - (t + 1))) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have := Finset.mem_range.1 ht
      have a1 : N + (t + 1) + 1 = N + 1 + (t + 1) := by ring
      have a2 : N - (t + 1) + 1 = N + 1 - (t + 1) := by omega
      rw [a1, a2]
    rw [e3]
    abel

theorem pair_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * N), f k
      = ∑ t ∈ Finset.range N, (f (2 * t + 1) + f (2 * t + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ, add_assoc]

/-! ### Gaussian binomials -/

section Gauss
variable {R : Type*} [CommRing R]

/-- Gaussian binomial coefficients, via the Pascal recursion. -/
def gauss (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gauss q n k + q ^ (k + 1) * gauss q n (k + 1)

theorem gauss_zero_right (q : R) (n : ℕ) : gauss q n 0 = 1 := by
  cases n <;> simp [gauss]

theorem gauss_succ_succ (q : R) (n k : ℕ) :
    gauss q (n + 1) (k + 1) = gauss q n k + q ^ (k + 1) * gauss q n (k + 1) := by
  rw [gauss]

theorem gauss_eq_zero (q : R) : ∀ n k : ℕ, n < k → gauss q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [gauss]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [gauss_succ_succ, ih k (by omega), ih (k + 1) (by omega)]; simp

theorem gauss_self (q : R) (n : ℕ) : gauss q n n = 1 := by
  induction n with
  | zero => simp [gauss]
  | succ n ih => rw [gauss_succ_succ, ih, gauss_eq_zero q n (n + 1) (by omega)]; simp

/-- Homogeneous q-binomial theorem. -/
theorem qbinom (q : R) (M : ℕ) : ∀ u w : R,
    ∏ i ∈ Finset.range M, (u + w * q ^ i)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
          gauss q M p.1 * q ^ (p.1.choose 2) * w ^ p.1 * u ^ p.2 := by
  induction M with
  | zero => intro u w; simp [gauss_zero_right]
  | succ M ih =>
    intro u w
    rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ]
    have h1 : ∀ i, u + w * q ^ (i + 1) = u + (w * q) * q ^ i := fun i => by ring
    simp only [h1, ih u (w * q), pow_zero, mul_one, gauss_zero_right, gauss_succ_succ,
      Nat.choose_zero_succ, one_mul]
    have key := Finset.Nat.sum_antidiagonal_succ' (n := M)
      (f := fun p => gauss q M p.1 * q ^ ((p.1 + 1).choose 2) * w ^ p.1 * u ^ p.2)
    rw [Finset.Nat.sum_antidiagonal_succ] at key
    simp only [gauss_eq_zero q M (M + 1) (by omega), gauss_zero_right, zero_mul, zero_add,
      pow_zero, mul_one, one_mul] at key
    have hc1 : Nat.choose 1 2 = 0 := by decide
    rw [hc1, pow_zero, one_mul] at key
    rw [Finset.sum_mul]
    have hL : ∀ p : ℕ × ℕ, gauss q M p.1 * q ^ (p.1.choose 2) * (w * q) ^ p.1 * u ^ p.2 * (u + w)
        = gauss q M p.1 * q ^ ((p.1 + 1).choose 2) * w ^ p.1 * u ^ (p.2 + 1)
          + gauss q M p.1 * q ^ ((p.1 + 1).choose 2) * w ^ (p.1 + 1) * u ^ p.2 := by
      intro p; rw [choose_two_succ]; ring
    have hR : ∀ p : ℕ × ℕ, (gauss q M p.1 + q ^ (p.1 + 1) * gauss q M (p.1 + 1))
          * q ^ ((p.1 + 1).choose 2) * w ^ (p.1 + 1) * u ^ p.2
        = gauss q M (p.1 + 1) * q ^ ((p.1 + 1 + 1).choose 2) * w ^ (p.1 + 1) * u ^ p.2
          + gauss q M p.1 * q ^ ((p.1 + 1).choose 2) * w ^ (p.1 + 1) * u ^ p.2 := by
      intro p; rw [choose_two_succ (p.1 + 1)]; ring
    simp only [hL, hR, Finset.sum_add_distrib]
    rw [← key]
    ring

/-- Product formula for Gaussian binomials. -/
theorem gauss_mul_prod (q : R) : ∀ r k : ℕ,
    gauss q (r + k) k * ∏ i ∈ Finset.range k, (1 - q ^ (i + 1))
      = ∏ i ∈ Finset.range k, (1 - q ^ (r + i + 1)) := by
  intro r
  induction r with
  | zero => intro k; simp [gauss_self]
  | succ r ihr =>
    intro k
    induction k with
    | zero => simp [gauss_zero_right]
    | succ k ihk =>
      have e1 : r + 1 + (k + 1) = (r + 1 + k) + 1 := by ring
      have e2 : r + (k + 1) = r + 1 + k := by ring
      have h2 := ihr (k + 1)
      rw [e2] at h2
      have hR : ∏ i ∈ Finset.range (k + 1), (1 - q ^ (r + i + 1))
          = (∏ i ∈ Finset.range k, (1 - q ^ (r + 1 + i + 1))) * (1 - q ^ (r + 1)) := by
        rw [Finset.prod_range_succ']
        congr 1
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have : r + (i + 1) + 1 = r + 1 + i + 1 := by ring
        rw [this]
      rw [hR] at h2
      rw [e1, gauss_succ_succ, Finset.prod_range_succ (fun i => 1 - q ^ (r + 1 + i + 1))]
      calc (gauss q (r + 1 + k) k + q ^ (k + 1) * gauss q (r + 1 + k) (k + 1))
              * ∏ i ∈ Finset.range (k + 1), (1 - q ^ (i + 1))
          = gauss q (r + 1 + k) k * (∏ i ∈ Finset.range k, (1 - q ^ (i + 1))) * (1 - q ^ (k + 1))
            + q ^ (k + 1) * (gauss q (r + 1 + k) (k + 1)
              * ∏ i ∈ Finset.range (k + 1), (1 - q ^ (i + 1))) := by
            rw [Finset.prod_range_succ (fun i => 1 - q ^ (i + 1))]; ring
        _ = (∏ i ∈ Finset.range k, (1 - q ^ (r + 1 + i + 1))) * (1 - q ^ (k + 1))
            + q ^ (k + 1) * ((∏ i ∈ Finset.range k, (1 - q ^ (r + 1 + i + 1)))
              * (1 - q ^ (r + 1))) := by rw [ihk, h2]
        _ = _ := by ring

theorem neg_one_pow_mul (a b c s : ℕ) (h : a + b = 2 * c + s) :
    (-1 : R) ^ a * (-1) ^ b = (-1) ^ s := by
  rw [← pow_add, h, pow_add, pow_mul]; simp

end Gauss

/-! ### Power series -/

theorem dvd_prod_sub_one (K : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, K ≤ f i) :
    (X : PowerSeries ℤ) ^ K ∣ ∏ i ∈ s, (1 - (X : PowerSeries ℤ) ^ (f i)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have e : (1 - (X : PowerSeries ℤ) ^ f a) * ∏ i ∈ s, (1 - (X : PowerSeries ℤ) ^ (f i)) - 1
        = (∏ i ∈ s, (1 - (X : PowerSeries ℤ) ^ (f i)) - 1)
          - X ^ f a * ∏ i ∈ s, (1 - (X : PowerSeries ℤ) ^ (f i)) := by ring
    rw [e]
    exact dvd_sub (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
      (Dvd.dvd.mul_right (pow_dvd_pow X (h a (Finset.mem_insert_self a s))) _)

/-- `∏_{i=1..N} (1 - X^(5i))`. -/
noncomputable def qp (N : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range N, (1 - ((X : PowerSeries ℤ) ^ 5) ^ (i + 1))

/-- `∏_{i=1..N} (1 - X^(5i-1)) (1 - X^(5i-4))`. -/
noncomputable def PN (N : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range N,
    ((1 - (X : PowerSeries ℤ) ^ (5 * i + 4)) * (1 - (X : PowerSeries ℤ) ^ (5 * i + 1)))

theorem trunc_term (c r j h K : ℕ) (hr : c ≤ r) (hj : c ≤ j) (hK : K ≤ 5 * (c + 1) + h) :
    (X : PowerSeries ℤ) ^ K ∣
      (gauss ((X : PowerSeries ℤ) ^ 5) (r + j) j * qp (r + j) - 1) * X ^ h := by
  have e : gauss ((X : PowerSeries ℤ) ^ 5) (r + j) j * qp (r + j)
      = (∏ i ∈ Finset.range j, (1 - (X : PowerSeries ℤ) ^ (5 * (r + i + 1))))
        * ∏ i ∈ Finset.range r, (1 - (X : PowerSeries ℤ) ^ (5 * (j + i + 1))) := by
    have : qp (r + j) = (∏ i ∈ Finset.range j, (1 - ((X : PowerSeries ℤ) ^ 5) ^ (i + 1)))
        * ∏ i ∈ Finset.range r, (1 - ((X : PowerSeries ℤ) ^ 5) ^ (j + i + 1)) := by
      rw [qp, add_comm r j, Finset.prod_range_add]
    rw [this, ← mul_assoc, gauss_mul_prod]
    simp only [← pow_mul]
  have d1 := dvd_prod_sub_one (5 * (c + 1)) (Finset.range j) (fun i => 5 * (r + i + 1))
    (fun i _ => by omega)
  have d2 := dvd_prod_sub_one (5 * (c + 1)) (Finset.range r) (fun i => 5 * (j + i + 1))
    (fun i _ => by omega)
  have d3 : (X : PowerSeries ℤ) ^ (5 * (c + 1)) ∣
      gauss ((X : PowerSeries ℤ) ^ 5) (r + j) j * qp (r + j) - 1 := by
    rw [e]
    have e' : ∀ a b : PowerSeries ℤ, a * b - 1 = (a - 1) * b + (b - 1) := fun a b => by ring
    rw [e']
    exact dvd_add (Dvd.dvd.mul_right d1 _) d2
  exact dvd_trans (pow_dvd_pow X hK) (by rw [pow_add]; exact mul_dvd_mul d3 dvd_rfl)

theorem first_half (N : ℕ) :
    ∏ i ∈ Finset.range N, ((X : PowerSeries ℤ) ^ (5 * N) + (-X) * (X ^ 5) ^ i)
      = (-1) ^ N * X ^ (5 * N.choose 2 + N)
        * ∏ i ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ (5 * i + 4)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ']
    have h1 : ∀ i, (X : PowerSeries ℤ) ^ (5 * (N + 1)) + (-X) * (X ^ 5) ^ (i + 1)
        = X ^ 5 * (X ^ (5 * N) + (-X) * (X ^ 5) ^ i) := fun i => by ring
    simp only [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ih,
      Finset.prod_range_succ, choose_two_succ]
    ring

theorem second_half (N : ℕ) :
    ∏ i ∈ Finset.range N, ((X : PowerSeries ℤ) ^ (5 * N) + (-X) * (X ^ 5) ^ (N + i))
      = X ^ (5 * N * N)
        * ∏ i ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ (5 * i + 1)) := by
  have h1 : ∀ i, (X : PowerSeries ℤ) ^ (5 * N) + (-X) * (X ^ 5) ^ (N + i)
      = X ^ (5 * N) * (1 - X ^ (5 * i + 1)) := fun i => by ring
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]

theorem jtp (N : ℕ) :
    (-1) ^ N * (X : PowerSeries ℤ) ^ (5 * N.choose 2 + N + 5 * N * N) * PN N
      = ∑ j ∈ Finset.range (2 * N + 1),
          gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) j * (X ^ 5) ^ (j.choose 2) * (-X) ^ j
            * (X ^ (5 * N)) ^ (2 * N - j) := by
  have h := qbinom ((X : PowerSeries ℤ) ^ 5) (2 * N) (X ^ (5 * N)) (-X)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [← h, two_mul, Finset.prod_range_add, first_half, second_half, PN,
    Finset.prod_mul_distrib]
  ring

theorem cterm (N j e s : ℕ) (g : PowerSeries ℤ)
    (he : 5 * j.choose 2 + j + 5 * N * (2 * N - j) = 5 * N.choose 2 + N + 5 * N * N + e)
    (hs : (-1 : PowerSeries ℤ) ^ N * (-1) ^ j = (-1) ^ s) :
    (-1) ^ N * (g * ((X : PowerSeries ℤ) ^ 5) ^ (j.choose 2) * (-X) ^ j
        * (X ^ (5 * N)) ^ (2 * N - j))
      = X ^ (5 * N.choose 2 + N + 5 * N * N) * ((-1) ^ s * (g * X ^ e)) := by
  have h1 : ((X : PowerSeries ℤ) ^ 5) ^ (j.choose 2) * X ^ j * (X ^ (5 * N)) ^ (2 * N - j)
      = X ^ (5 * N.choose 2 + N + 5 * N * N + e) := by
    rw [← he]; ring
  calc (-1) ^ N * (g * ((X : PowerSeries ℤ) ^ 5) ^ (j.choose 2) * (-X) ^ j
        * (X ^ (5 * N)) ^ (2 * N - j))
      = ((-1) ^ N * (-1) ^ j) * g
        * (((X : PowerSeries ℤ) ^ 5) ^ (j.choose 2) * X ^ j * (X ^ (5 * N)) ^ (2 * N - j)) := by
        rw [neg_pow X j]; ring
    _ = _ := by rw [hs, h1, pow_add]; ring

theorem PN_expand (N : ℕ) :
    PN N = gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) N
      + ∑ t ∈ Finset.range N, (-1) ^ (t + 1)
          * (gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N + (t + 1)) * X ^ hept (2 * t + 1)
            + gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N - (t + 1)) * X ^ hept (2 * t + 2)) := by
  apply X_pow_mul_cancel (k := 5 * N.choose 2 + N + 5 * N * N)
  have hsq : (-1 : PowerSeries ℤ) ^ N * (-1) ^ N = 1 := by
    rw [← mul_pow]; simp
  have h := jtp N
  rw [center_split] at h
  have h' : (X : PowerSeries ℤ) ^ (5 * N.choose 2 + N + 5 * N * N) * PN N
      = (-1) ^ N * ((-1) ^ N * X ^ (5 * N.choose 2 + N + 5 * N * N) * PN N) := by
    rw [← mul_assoc, ← mul_assoc, hsq, one_mul]
  rw [h', h, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
  congr 1
  · have c0 := cterm N N 0 0 (gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) N) (exp0 N)
      (neg_one_pow_mul N N N 0 (by ring))
    simp only [pow_zero, mul_one, one_mul] at c0
    linear_combination c0
  · refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' := Finset.mem_range.1 ht
    have c1 := cterm N (N + (t + 1)) _ (t + 1)
      (gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N + (t + 1))) (exp1 N t ht')
        (neg_one_pow_mul N (N + (t + 1)) N (t + 1) (by ring))
    have c2 := cterm N (N - (t + 1)) _ (t + 1)
      (gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N - (t + 1))) (exp2 N t ht')
        (neg_one_pow_mul N (N - (t + 1)) (N - (t + 1)) (t + 1) (by omega))
    linear_combination c1 + c2

theorem main_dvd (N : ℕ) :
    (X : PowerSeries ℤ) ^ (5 * N + 1) ∣ PN N * qp (2 * N)
      - (1 - ∑ k ∈ Finset.Icc 1 (2 * N), C (sgn k) * (X : PowerSeries ℤ) ^ hept k) := by
  rw [pair_split, PN_expand]
  have e : (gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) N
      + ∑ t ∈ Finset.range N, (-1) ^ (t + 1)
          * (gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N + (t + 1)) * X ^ hept (2 * t + 1)
            + gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N - (t + 1)) * X ^ hept (2 * t + 2)))
        * qp (2 * N)
      - (1 - ∑ t ∈ Finset.range N, (C (sgn (2 * t + 1)) * (X : PowerSeries ℤ) ^ hept (2 * t + 1)
          + C (sgn (2 * t + 2)) * (X : PowerSeries ℤ) ^ hept (2 * t + 2)))
      = (gauss ((X : PowerSeries ℤ) ^ 5) (N + N) N * qp (N + N) - 1) * X ^ 0
        + ∑ t ∈ Finset.range N, (-1) ^ (t + 1)
          * ((gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N + (t + 1)) * qp (2 * N) - 1)
              * X ^ hept (2 * t + 1)
            + (gauss ((X : PowerSeries ℤ) ^ 5) (2 * N) (N - (t + 1)) * qp (2 * N) - 1)
              * X ^ hept (2 * t + 2)) := by
    rw [add_mul, Finset.sum_mul, ← two_mul, pow_zero, mul_one]
    have : ∀ a b c d : PowerSeries ℤ, a + b - (1 - c) = (a - 1) + d ↔ b + c = d := by
      intro a b c d; constructor <;> intro h <;> linear_combination h
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [sgn_odd, sgn_even, map_pow, map_neg, map_one]
    ring
  rw [e]
  refine dvd_add (trunc_term N N N 0 _ le_rfl le_rfl (by omega))
    (Finset.dvd_sum (fun t ht => Dvd.dvd.mul_left (dvd_add ?_ ?_) _))
  · have ht' := Finset.mem_range.1 ht
    have e1 : (N - (t + 1)) + (N + (t + 1)) = 2 * N := by omega
    have := trunc_term (N - (t + 1)) (N - (t + 1)) (N + (t + 1)) (hept (2 * t + 1)) (5 * N + 1)
      le_rfl (by omega) (by have := hept_odd_ge t; omega)
    rwa [e1] at this
  · have ht' := Finset.mem_range.1 ht
    have e1 : (N + (t + 1)) + (N - (t + 1)) = 2 * N := by omega
    have := trunc_term (N - (t + 1)) (N + (t + 1)) (N - (t + 1)) (hept (2 * t + 2)) (5 * N + 1)
      (by omega) le_rfl (by have := hept_even_ge t; omega)
    rwa [e1] at this

theorem den_eq (N : ℕ) : den (5 * N) = PN N * qp N := by
  induction N with
  | zero => simp [den, PN, qp]
  | succ N ih =>
    rw [den, Finset.prod_filter] at ih ⊢
    have a1 : allowed (5 * N + 1) := by unfold allowed; omega
    have a2 : ¬ allowed (5 * N + 1 + 1) := by unfold allowed; omega
    have a3 : ¬ allowed (5 * N + 1 + 1 + 1) := by unfold allowed; omega
    have a4 : allowed (5 * N + 1 + 1 + 1 + 1) := by unfold allowed; omega
    have a5 : allowed (5 * N + 1 + 1 + 1 + 1 + 1) := by unfold allowed; omega
    have e : 5 * (N + 1) = 5 * N + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e, Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), ih, if_pos a1, if_neg a2, if_neg a3, if_pos a4,
      if_pos a5]
    simp only [PN, qp, Finset.prod_range_succ]
    ring

theorem core (A : PowerSeries ℤ)
    (hA : ∀ M d : ℕ, d ≤ M → PowerSeries.coeff d (A * den M) = if d = 0 then 1 else 0) :
    ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n A =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => OMA.S_oeis_a036820.hept k ≤ n),
        OMA.S_oeis_a036820.sgn k * PowerSeries.coeff (n - OMA.S_oeis_a036820.hept k) A := by
  intro n hn
  have h1 : (X : PowerSeries ℤ) ^ (5 * n + 1) ∣ A * den (5 * n) - 1 := by
    refine X_pow_dvd_iff.2 (fun m hm => ?_)
    rw [map_sub, hA (5 * n) m (by omega), coeff_one, sub_self]
  have h2 := main_dvd n
  have h3 : (X : PowerSeries ℤ) ^ (5 * n + 1) ∣
      ∏ i ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ (5 * (n + i + 1))) - 1 :=
    dvd_prod_sub_one _ _ (fun i => 5 * (n + i + 1)) (fun i _ => by omega)
  have h4 : PN n * qp (2 * n)
      = den (5 * n) * ∏ i ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ (5 * (n + i + 1))) := by
    rw [den_eq, two_mul]
    conv_lhs => rw [qp, Finset.prod_range_add]
    simp only [← pow_mul, qp, mul_assoc]
  have h5 : (X : PowerSeries ℤ) ^ (5 * n + 1) ∣
      A * (1 - ∑ k ∈ Finset.Icc 1 (2 * n), C (sgn k) * (X : PowerSeries ℤ) ^ hept k) - 1 := by
    have e : A * (1 - ∑ k ∈ Finset.Icc 1 (2 * n), C (sgn k) * (X : PowerSeries ℤ) ^ hept k) - 1
        = (A * den (5 * n) - 1)
          + A * den (5 * n)
            * (∏ i ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ (5 * (n + i + 1))) - 1)
          - A * (PN n * qp (2 * n)
            - (1 - ∑ k ∈ Finset.Icc 1 (2 * n), C (sgn k) * (X : PowerSeries ℤ) ^ hept k)) := by
      rw [h4]; ring
    rw [e]
    exact dvd_sub (dvd_add h1 (Dvd.dvd.mul_left h3 _)) (Dvd.dvd.mul_left h2 _)
  have h6 := X_pow_dvd_iff.1 h5 n (by omega)
  rw [mul_sub, mul_one, Finset.mul_sum, map_sub, map_sub, map_sum, coeff_one,
    if_neg (by omega)] at h6
  have h7 : ∀ k, coeff n (A * (C (sgn k) * (X : PowerSeries ℤ) ^ hept k))
      = if hept k ≤ n then sgn k * coeff (n - hept k) A else 0 := by
    intro k
    have : A * (C (sgn k) * (X : PowerSeries ℤ) ^ hept k) = C (sgn k) * (A * X ^ hept k) := by
      ring
    rw [this, coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> simp
  simp only [h7] at h6
  rw [← Finset.sum_filter] at h6
  have h8 : (Finset.Icc 1 (2 * n)).filter (fun k => hept k ≤ n)
      = (Finset.Icc 1 n).filter (fun k => hept k ≤ n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := le_hept k
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, c⟩
  rw [h8] at h6
  linarith

open scoped PowerSeries.WithPiTopology in
theorem genA_eq_tprod : genA =
    ∏' i : ℕ, if ((i + 1) % 5 ≠ 2 ∧ (i + 1) % 5 ≠ 3)
      then ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * j) else 1 := by
  rw [← Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ
    (fun i => i % 5 ≠ 2 ∧ i % 5 ≠ 3)]
  unfold genA OMA.S_oeis_a036820.a Nat.Partition.restricted
  congr

theorem den_succ (M : ℕ) : den (M + 1) =
    den M * (if ((M + 1) % 5 ≠ 2 ∧ (M + 1) % 5 ≠ 3)
      then 1 - (X : PowerSeries ℤ) ^ (M + 1) else 1) := by
  unfold den
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
  by_cases h : allowed (M + 1)
  · have h' : (M + 1) % 5 ≠ 2 ∧ (M + 1) % 5 ≠ 3 := by unfold allowed at h; omega
    rw [if_pos h, if_pos h', Finset.prod_insert (by simp), mul_comm]
  · have h' : ¬ ((M + 1) % 5 ≠ 2 ∧ (M + 1) % 5 ≠ 3) := by unfold allowed at h; omega
    rw [if_neg h, if_neg h', mul_one]

theorem den_eq_prod (M : ℕ) : den M =
    ∏ i ∈ Finset.range M, (if ((i + 1) % 5 ≠ 2 ∧ (i + 1) % 5 ≠ 3)
      then 1 - (X : PowerSeries ℤ) ^ (i + 1) else 1) := by
  induction M with
  | zero => simp [den]
  | succ M ih => rw [den_succ, Finset.prod_range_succ, ih]

open scoped PowerSeries.WithPiTopology in
theorem genA_mul_den (M : ℕ) : genA * den M =
    PowerSeries.mk fun n => ((Nat.Partition.restricted n
      (fun i => (i % 5 ≠ 2 ∧ i % 5 ≠ 3) ∧ M < i)).card : ℤ) := by
  have hD : den M = ∏' i : ℕ, (if i < M then (if ((i + 1) % 5 ≠ 2 ∧ (i + 1) % 5 ≠ 3)
      then 1 - (X : PowerSeries ℤ) ^ (i + 1) else 1) else 1) := by
    rw [tprod_eq_prod (s := Finset.range M) (by intro b hb; simp at hb; simp [hb]), den_eq_prod]
    exact Finset.prod_congr rfl (fun i hi => by simp at hi; simp [hi])
  have hm : Multipliable (fun i : ℕ => (if i < M then (if ((i + 1) % 5 ≠ 2 ∧ (i + 1) % 5 ≠ 3)
      then 1 - (X : PowerSeries ℤ) ^ (i + 1) else 1) else 1)) :=
    multipliable_of_ne_finset_one (s := Finset.range M) (by intro b hb; simp at hb; simp [hb])
  rw [genA_eq_tprod, hD,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ
      (fun i => i % 5 ≠ 2 ∧ i % 5 ≠ 3)).tprod_mul hm,
    Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ]
  refine tprod_congr (fun i => ?_)
  by_cases hP : ((i + 1) % 5 ≠ 2 ∧ (i + 1) % 5 ≠ 3)
  · by_cases hi : i < M
    · have hi' : ¬ M < i + 1 := by omega
      have key : (∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
        simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      simp [hP, hi, hi', key]
    · have hi' : M < i + 1 := by omega
      simp [hP, hi, hi']
  · simp [hP]

theorem genA_den (M d : ℕ) (hd : d ≤ M) :
    PowerSeries.coeff d (genA * den M) = if d = 0 then 1 else 0 := by
  rw [genA_mul_den, PowerSeries.coeff_mk]
  by_cases h0 : d = 0
  · subst h0
    rw [if_pos rfl]
    have : Nat.Partition.restricted 0 (fun i => (i % 5 ≠ 2 ∧ i % 5 ≠ 3) ∧ M < i)
        = Finset.univ := by
      unfold Nat.Partition.restricted
      refine Finset.filter_true_of_mem (fun p _ => ?_)
      simp
    rw [this]
    simp
  · rw [if_neg h0]
    have : Nat.Partition.restricted d (fun i => (i % 5 ≠ 2 ∧ i % 5 ≠ 3) ∧ M < i) = ∅ := by
      unfold Nat.Partition.restricted
      refine Finset.filter_false_of_mem (fun p _ hp => ?_)
      have hne : p.parts ≠ 0 := by
        intro h
        have := p.parts_sum
        rw [h] at this
        simp at this
        omega
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := (hp i hi).2
      have h2 := Nat.Partition.le_of_mem_parts hi
      omega
    rw [this]
    simp

end OMA.Hept

theorem OMA.solution : type_of% @OMA.S_oeis_a036820.main := by
  have h1 : ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a036820.a n : ℤ) = OMA.S_oeis_a036820.rowSum n := by
    intro n hn
    have := OMA.Hept.core OMA.Hept.genA OMA.Hept.genA_den n hn
    simpa [OMA.Hept.genA, OMA.S_oeis_a036820.rowSum] using this
  refine ⟨h1, ?_⟩
  intro T hT0 hT n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [hT0]
      simp [OMA.S_oeis_a036820.a]
    · have hn1 : 1 ≤ n := by omega
      rw [hT n hn1, h1 n hn1, OMA.S_oeis_a036820.rowSum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hpos : 1 ≤ OMA.S_oeis_a036820.hept k := by
        obtain ⟨⟨hk1, _⟩, _⟩ := hk
        unfold OMA.S_oeis_a036820.hept
        split_ifs with h
        · have : 1 ≤ (k + 1) / 2 := by omega
          obtain ⟨m, hm⟩ : ∃ m, (k + 1) / 2 = m + 1 := ⟨(k + 1) / 2 - 1, by omega⟩
          rw [hm]
          have : 2 ≤ (m + 1) * (5 * (m + 1) - 3) := by
            have : 5 * (m + 1) - 3 = 5 * m + 2 := by omega
            rw [this]; nlinarith
          omega
        · have : 1 ≤ k / 2 := by omega
          have : 2 ≤ (k / 2) * (5 * (k / 2) + 3) := by nlinarith
          omega
      rw [ih (n - OMA.S_oeis_a036820.hept k) (by omega)]
