import OMAReductions.R_Erdos30_erdos_30_R1

-- Reduction Erdos30.erdos_30.R1.H2.R2 of step Erdos30.erdos_30.R1.H2
-- Credit: @Lexovian

/-!
# Splitting the Sidon diameter lower bound at ε = 1/2 via a 4-step linear-ramp window

The target step `OMA.R_Erdos30_erdos_30_R1.H2` asks whether for every `ε > 0`, every sufficiently
large finite Sidon set `A ⊆ ℕ` satisfies `diam(A) ≥ |A|^2 - |A|^(1 + ε)`.

Inside this reduction we prove a weighted four-step linear-ramp Erdős–Turán window inequality with
weights `(4, 3, 2, 1)` and damped-oscillation test function
`φ = 60 - 44·1_{(-4t,-3t]} - 25·1_{(-3t,-2t]} - 2·1_{(-2t,-t]} + 25·1_{(-t,0]} - 11·1_{(0,t]} - 3·1_{(t,2t]} + 2·1_{(2t,3t]} + 3·1_{(3t,4t]}`,
yielding the exact polynomial bound
$$4000\, t\, |A|^2 \le (400\, N + 1237\, t)(10\, t + 3\, |A|)$$
(asymptotic `N^(1/4)` coefficient `√(3711 / 4000) ≈ 0.9632 < 1`), and hence
`diam(A) ≥ |A|^2 - (97/50) * |A|^(3/2)` for all finite Sidon sets `A` with `|A| ≥ 10000`.

This closes the entire regime `ε > 1/2` unconditionally and splits `0 < ε ≤ 1/2` into:
- `H1`: The exact `ε = 1/2` diameter threshold `diam(A) ≥ |A|^2 - |A|^(3/2)`.
- `H2`: The strictly sub-Lindström diameter regime `0 < ε < 1/2`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R2

open Finset Filter

/-- Exact `ε = 1/2` Sidon diameter threshold: every sufficiently large finite Sidon set `A ⊆ ℕ`
satisfies `diam(A) ≥ |A|^2 - |A|^(3/2)`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ ((3 : ℝ) / 2) ≤ (b : ℝ) - (a : ℝ)

/-- Strictly sub-Lindström Sidon diameter regime `0 < ε < 1/2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ (1 + ε) ≤ (b : ℝ) - (a : ℝ)

section Proof

private def ind (c d j : ℤ) : ℤ := if c < j ∧ j ≤ d then 1 else 0

private lemma ind_mul (c d c' d' j : ℤ) :
    ind c d j * ind c' d' j = ind (max c c') (min d d') j := by
  unfold ind
  split_ifs <;> omega

private lemma sum_ind (lo hi c d : ℤ) :
    ∑ j ∈ Ioc lo hi, ind c d j = ((min hi d - max lo c).toNat : ℤ) := by
  have hf : (Ioc lo hi).filter (fun j => c < j ∧ j ≤ d) = Ioc (max lo c) (min hi d) := by
    ext j
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  unfold ind
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hf, Int.card_Ioc]
  simp

private def phi (t j : ℤ) : ℤ :=
  60 - 44 * ind (-4 * t) (-3 * t) j - 25 * ind (-3 * t) (-2 * t) j
     - 2 * ind (-2 * t) (-t) j + 25 * ind (-t) 0 j
     - 11 * ind 0 t j - 3 * ind t (2 * t) j
     + 2 * ind (2 * t) (3 * t) j + 3 * ind (3 * t) (4 * t) j

private def U (t a j : ℤ) : ℤ :=
  ind (a - 4 * t) a j + ind (a - 3 * t) a j + ind (a - 2 * t) a j + ind (a - t) a j

private lemma cover_one (t N a c d : ℤ) (_ht : 0 < t) (hc : -4 * t ≤ c) (hd : d ≤ N)
    (_haN : a ≤ N) (k : ℤ) (_hk1 : 1 ≤ k) (_hk4 : k ≤ 4) :
    ∑ j ∈ Ioc (-4 * t) N, ind c d j * ind (a - k * t) a j =
      ((min d a - max c (a - k * t)).toNat : ℤ) := by
  have he : ∀ j, ind c d j * ind (a - k * t) a j = ind (max c (a - k * t)) (min d a) j :=
    fun j => ind_mul c d (a - k * t) a j
  simp only [he, sum_ind]
  have h1 : max (-4 * t) (max c (a - k * t)) = max c (a - k * t) :=
    max_eq_right (le_max_of_le_left hc)
  have h2 : min N (min d a) = min d a :=
    min_eq_right (min_le_of_left_le hd)
  rw [h1, h2]

private lemma sum_ind_U (t N a c d : ℤ) (ht : 0 < t) (hc : -4 * t ≤ c) (hd : d ≤ N)
    (haN : a ≤ N) :
    ∑ j ∈ Ioc (-4 * t) N, ind c d j * U t a j =
      ((min d a - max c (a - 4 * t)).toNat : ℤ) +
      ((min d a - max c (a - 3 * t)).toNat : ℤ) +
      ((min d a - max c (a - 2 * t)).toNat : ℤ) +
      ((min d a - max c (a - t)).toNat : ℤ) := by
  have he : ∀ j, ind c d j * U t a j =
      ind c d j * ind (a - 4 * t) a j + ind c d j * ind (a - 3 * t) a j +
      ind c d j * ind (a - 2 * t) a j + ind c d j * ind (a - t) a j := by
    intro j; unfold U; ring
  simp only [he, Finset.sum_add_distrib]
  rw [cover_one t N a c d ht hc hd haN 4 (by omega) (by omega),
      cover_one t N a c d ht hc hd haN 3 (by omega) (by omega),
      cover_one t N a c d ht hc hd haN 2 (by omega) (by omega)]
  have h1 := cover_one t N a c d ht hc hd haN 1 (by omega) (by omega)
  simp only [one_mul] at h1
  rw [h1]

private lemma sum_U (t N a : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (haN : a ≤ N) :
    ∑ j ∈ Ioc (-4 * t) N, U t a j = 10 * t := by
  unfold U
  simp only [Finset.sum_add_distrib, sum_ind]
  simp (disch := omega) only [max_eq_right, min_eq_right, Int.toNat_of_nonneg]
  omega

private lemma cover (t N a : ℤ) (ht : 0 < t) (h4t : 4 * t ≤ N) (ha1 : 1 ≤ a) (haN : a ≤ N) :
    600 * t ≤ ∑ j ∈ Ioc (-4 * t) N, phi t j * U t a j := by
  have he : ∀ j, phi t j * U t a j =
      60 * U t a j
      - 44 * (ind (-4 * t) (-3 * t) j * U t a j)
      - 25 * (ind (-3 * t) (-2 * t) j * U t a j)
      - 2 * (ind (-2 * t) (-t) j * U t a j)
      + 25 * (ind (-t) 0 j * U t a j)
      - 11 * (ind 0 t j * U t a j)
      - 3 * (ind t (2 * t) j * U t a j)
      + 2 * (ind (2 * t) (3 * t) j * U t a j)
      + 3 * (ind (3 * t) (4 * t) j * U t a j) := by
    intro j; unfold phi; ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_U t N a ht ha1 haN,
      sum_ind_U t N a (-4 * t) (-3 * t) ht (by omega) (by omega) haN,
      sum_ind_U t N a (-3 * t) (-2 * t) ht (by omega) (by omega) haN,
      sum_ind_U t N a (-2 * t) (-t) ht (by omega) (by omega) haN,
      sum_ind_U t N a (-t) 0 ht (by omega) (by omega) haN,
      sum_ind_U t N a 0 t ht (by omega) (by omega) haN,
      sum_ind_U t N a t (2 * t) ht (by omega) (by omega) haN,
      sum_ind_U t N a (2 * t) (3 * t) ht (by omega) (by omega) haN,
      sum_ind_U t N a (3 * t) (4 * t) ht (by omega) (by omega) haN]
  obtain h | h | h | h | h | h | h | h | h :
      a ≤ t ∨ (t < a ∧ a ≤ 2 * t) ∨ (2 * t < a ∧ a ≤ 3 * t) ∨ (3 * t < a ∧ a ≤ 4 * t) ∨
      (4 * t < a ∧ a ≤ 5 * t) ∨ (5 * t < a ∧ a ≤ 6 * t) ∨ (6 * t < a ∧ a ≤ 7 * t) ∨
      (7 * t < a ∧ a ≤ 8 * t) ∨ 8 * t < a := by omega
  all_goals simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      Int.toNat_of_nonneg, Int.toNat_of_nonpos, Nat.cast_zero]
  all_goals omega

private lemma phi_sq (t j : ℤ) (_ht : 0 ≤ t) :
    phi t j ^ 2 = 3600
      - 3344 * ind (-4 * t) (-3 * t) j - 2375 * ind (-3 * t) (-2 * t) j
      - 236 * ind (-2 * t) (-t) j + 3625 * ind (-t) 0 j
      - 1199 * ind 0 t j - 351 * ind t (2 * t) j
      + 244 * ind (2 * t) (3 * t) j + 369 * ind (3 * t) (4 * t) j := by
  unfold phi ind
  obtain h | h | h | h | h | h | h | h | h | h :
      j ≤ -4 * t ∨ (-4 * t < j ∧ j ≤ -3 * t) ∨ (-3 * t < j ∧ j ≤ -2 * t) ∨
      (-2 * t < j ∧ j ≤ -t) ∨ (-t < j ∧ j ≤ 0) ∨ (0 < j ∧ j ≤ t) ∨
      (t < j ∧ j ≤ 2 * t) ∨ (2 * t < j ∧ j ≤ 3 * t) ∨ (3 * t < j ∧ j ≤ 4 * t) ∨ 4 * t < j := by
    omega
  all_goals simp (disch := omega) only [if_pos, if_neg]
  all_goals norm_num

private lemma sum_phi_sq (t N : ℤ) (ht : 0 < t) (hN : 4 * t ≤ N) :
    ∑ j ∈ Ioc (-4 * t) N, phi t j ^ 2 = 3600 * N + 11133 * t := by
  simp only [phi_sq t _ ht.le, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ind, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_right, Int.toNat_of_nonneg]
  omega

private def cc (t d : ℤ) : ℤ :=
  if d ≤ t then 30 * t - 10 * d
  else if d ≤ 2 * t then 29 * t - 9 * d
  else if d ≤ 3 * t then 25 * t - 7 * d
  else if d ≤ 4 * t then 16 * t - 4 * d
  else 0

private lemma cc_nonneg (t d : ℤ) (ht : 0 ≤ t) (_hd : 0 ≤ d) : 0 ≤ cc t d := by
  unfold cc
  split_ifs <;> omega

private lemma corr_pair (t N a b k1 k2 : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N)
    (_hk1 : 1 ≤ k1) (hk1' : k1 ≤ 4) (_hk2 : 1 ≤ k2) (_hk2' : k2 ≤ 4) :
    ∑ j ∈ Ioc (-4 * t) N, ind (a - k1 * t) a j * ind (b - k2 * t) b j =
      ((a - max (a - k1 * t) (b - k2 * t)).toNat : ℤ) := by
  have he : ∀ j, ind (a - k1 * t) a j * ind (b - k2 * t) b j =
      ind (max (a - k1 * t) (b - k2 * t)) (min a b) j :=
    fun j => ind_mul (a - k1 * t) a (b - k2 * t) b j
  simp only [he, sum_ind]
  have hlo : -4 * t ≤ max (a - k1 * t) (b - k2 * t) := by
    have : -4 * t ≤ a - k1 * t := by nlinarith
    exact le_max_of_le_left this
  have hhi : min a b ≤ N := min_le_of_left_le (hab.trans hbN)
  rw [max_eq_right hlo, min_eq_right hhi, min_eq_left hab]

private lemma corr_le (t N a b : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j ∈ Ioc (-4 * t) N, U t a j * U t b j ≤ cc t (b - a) := by
  have he : ∀ j, U t a j * U t b j =
      ind (a - 4 * t) a j * ind (b - 4 * t) b j + ind (a - 4 * t) a j * ind (b - 3 * t) b j +
      ind (a - 4 * t) a j * ind (b - 2 * t) b j + ind (a - 4 * t) a j * ind (b - 1 * t) b j +
      ind (a - 3 * t) a j * ind (b - 4 * t) b j + ind (a - 3 * t) a j * ind (b - 3 * t) b j +
      ind (a - 3 * t) a j * ind (b - 2 * t) b j + ind (a - 3 * t) a j * ind (b - 1 * t) b j +
      ind (a - 2 * t) a j * ind (b - 4 * t) b j + ind (a - 2 * t) a j * ind (b - 3 * t) b j +
      ind (a - 2 * t) a j * ind (b - 2 * t) b j + ind (a - 2 * t) a j * ind (b - 1 * t) b j +
      ind (a - 1 * t) a j * ind (b - 4 * t) b j + ind (a - 1 * t) a j * ind (b - 3 * t) b j +
      ind (a - 1 * t) a j * ind (b - 2 * t) b j + ind (a - 1 * t) a j * ind (b - 1 * t) b j := by
    intro j; unfold U; simp only [one_mul]; ring
  simp only [he, Finset.sum_add_distrib]
  rw [corr_pair t N a b 4 4 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 4 3 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 4 2 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 4 1 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 3 4 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 3 3 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 3 2 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 3 1 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 2 4 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 2 3 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 2 2 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 2 1 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 1 4 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 1 3 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 1 2 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega),
      corr_pair t N a b 1 1 ht ha1 hab hbN (by omega) (by omega) (by omega) (by omega)]
  unfold cc
  obtain h | h | h | h | h :
      b - a ≤ t ∨ (t < b - a ∧ b - a ≤ 2 * t) ∨ (2 * t < b - a ∧ b - a ≤ 3 * t) ∨
      (3 * t < b - a ∧ b - a ≤ 4 * t) ∨ 4 * t < b - a := by omega
  all_goals simp (disch := omega) only [if_pos, if_neg, max_eq_left, max_eq_right,
      Int.toNat_of_nonneg, Int.toNat_of_nonpos, Nat.cast_zero]
  all_goals omega

private lemma lin_sum (x β : ℤ) :
    ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (x + β * k) = 2 * n * x + β * n * (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma cc_sum_two (t : ℕ) :
    2 * ∑ e ∈ Finset.range (4 * t), cc t ((e : ℤ) + 1) = 100 * (t : ℤ) ^ 2 - 30 * t := by
  rw [show 4 * t = ((t + t) + t) + t by omega]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [mul_add]
  have h1 : ∀ e ∈ Finset.range t, cc t ((e : ℤ) + 1) = (30 * (t : ℤ) - 10) + (-10) * e := by
    intro e he; rw [Finset.mem_range] at he; unfold cc; rw [if_pos (by omega)]; ring
  have h2 : ∀ e ∈ Finset.range t,
      cc t (((t + e : ℕ) : ℤ) + 1) = (20 * (t : ℤ) - 9) + (-9) * e := by
    intro e he; rw [Finset.mem_range] at he; unfold cc
    rw [if_neg (by omega), if_pos (by omega)]; push_cast; ring
  have h3 : ∀ e ∈ Finset.range t,
      cc t ((((t + t) + e : ℕ) : ℤ) + 1) = (11 * (t : ℤ) - 7) + (-7) * e := by
    intro e he; rw [Finset.mem_range] at he; unfold cc
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring
  have h4 : ∀ e ∈ Finset.range t,
      cc t (((((t + t) + t) + e : ℕ) : ℤ) + 1) = (4 * (t : ℤ) - 4) + (-4) * e := by
    intro e he; rw [Finset.mem_range] at he; unfold cc
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
      Finset.sum_congr rfl h4, lin_sum, lin_sum, lin_sum, lin_sum]
  ring

private lemma sum_B_sq_le (t N : ℕ) (ht : 0 < t) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, (∑ a ∈ A, U t (a : ℤ) j) ^ 2 ≤
      30 * (t : ℤ) * A.card + 100 * (t : ℤ) ^ 2 := by
  have hexp : ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, (∑ a ∈ A, U t (a : ℤ) j) ^ 2 =
      ∑ p ∈ A ×ˢ A, ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j := by
    trans ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, ∑ p ∈ A ×ˢ A, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    · exact Finset.sum_comm
  rw [hexp]
  let ltP := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let gtP := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let eqP := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hsplit : A ×ˢ A = eqP ∪ (ltP ∪ gtP) := by
    ext ⟨a, b⟩
    simp only [eqP, ltP, gtP, mem_union, mem_filter, mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨h, hlt⟩)
      · exact Or.inl ⟨h, heq⟩
      · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint eqP (ltP ∪ gtP) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [eqP, ltP, gtP, mem_union, mem_filter] at h1 h2; omega
  have hd2 : Disjoint ltP gtP := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [ltP, gtP, mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : ∑ p ∈ eqP, ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j ≤
      30 * (t : ℤ) * A.card := by
    have hcard : eqP.card = A.card := by
      have : eqP = A.image (fun a => (a, a)) := by
        ext ⟨a, b⟩
        simp only [eqP, mem_filter, mem_product, mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    calc ∑ p ∈ eqP, ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j
        ≤ ∑ _p ∈ eqP, (30 * (t : ℤ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [eqP, mem_filter, mem_product] at hp
          have hm := Finset.mem_Icc.mp (hA hp.1.1)
          have hc := corr_le (t : ℤ) (N : ℤ) (p.1 : ℤ) (p.2 : ℤ) (by exact_mod_cast ht)
            (by exact_mod_cast hm.1) (by exact_mod_cast hp.2.le) (by rw [← hp.2]; exact_mod_cast hm.2)
          have hcc : cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) = 30 * (t : ℤ) := by
            rw [hp.2, sub_self]; unfold cc; rw [if_pos (by omega)]; ring
          simpa only [← neg_mul, hcc] using hc
      _ = 30 * (t : ℤ) * A.card := by simp [hcard, mul_comm]
  have hsymm : ∑ p ∈ gtP, ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j =
      ∑ p ∈ ltP, ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [gtP, ltP, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; simp only [ltP, mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), by simp only [gtP, mem_filter, mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    · intro p _; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hlt_le : ∑ p ∈ ltP, ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j ≤
      ∑ e ∈ Finset.range (4 * t), cc t ((e : ℤ) + 1) := by
    have hstep1 : ∑ p ∈ ltP, ∑ j ∈ Ioc (-(4 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j ≤
        ∑ p ∈ ltP, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [ltP, mem_filter, mem_product] at hp
      have hm1 := Finset.mem_Icc.mp (hA hp.1.1)
      have hm2 := Finset.mem_Icc.mp (hA hp.1.2)
      simpa only [← neg_mul] using corr_le (t : ℤ) (N : ℤ) (p.1 : ℤ) (p.2 : ℤ)
        (by exact_mod_cast ht) (by exact_mod_cast hm1.1)
        (by exact_mod_cast hp.2.le) (by exact_mod_cast hm2.2)
    let ltSmall := ltP.filter (fun p => p.2 - p.1 ≤ 4 * t)
    have hstep2 : ∑ p ∈ ltP, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) =
        ∑ p ∈ ltSmall, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [ltSmall, mem_filter, not_and, not_le] at hnot
      have hgt : 4 * t < p.2 - p.1 := hnot hp
      simp only [ltP, mem_filter] at hp
      unfold cc
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1 - 1) (ltSmall : Set (ℕ × ℕ)) := by
      intro p1 h1 p2 h2 heq
      dsimp only at heq
      simp only [ltSmall, ltP, mem_coe, mem_filter, mem_product] at h1 h2
      have hdiff : p1.2 - p1.1 = p2.2 - p2.1 := by omega
      have hpair := Finset.IsSidon.eq_of_tsub hS h1.1.1.2 h1.1.1.1 h2.1.1.2 h2.1.1.1 h1.1.2 h2.1.2 hdiff
      exact Prod.ext hpair.2 hpair.1
    have himg_sub : ltSmall.image (fun p : ℕ × ℕ => p.2 - p.1 - 1) ⊆ Finset.range (4 * t) := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      simp only [ltSmall, ltP, mem_filter] at hp
      exact Finset.mem_range.mpr (by omega)
    have hstep3 : ∑ p ∈ ltSmall, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) =
        ∑ e ∈ ltSmall.image (fun p : ℕ × ℕ => p.2 - p.1 - 1), cc (t : ℤ) ((e : ℤ) + 1) := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [ltSmall, ltP, mem_filter] at hp
      congr 1; omega
    have hstep4 : ∑ e ∈ ltSmall.image (fun p : ℕ × ℕ => p.2 - p.1 - 1), cc (t : ℤ) ((e : ℤ) + 1) ≤
        ∑ e ∈ Finset.range (4 * t), cc (t : ℤ) ((e : ℤ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ => cc_nonneg t (e + 1) (by omega) (by omega)
    exact hstep1.trans ((hstep2.trans hstep3).trans_le hstep4)
  have hcc := cc_sum_two t
  linarith

/-- Four-step linear-ramp Cauchy–Schwarz inequality for finite Sidon sets in `{1, ..., N}`:
`4000 * t * |A|^2 ≤ (400 * N + 1237 * t) * (10 * t + 3 * |A|)` (asymptotic constant `0.9632`). -/
theorem four_step_ramp_bound (t N : ℕ) (ht : 0 < t) (h4t : 4 * t ≤ N) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    4000 * (t : ℝ) * (A.card : ℝ) ^ 2 ≤
      (400 * (N : ℝ) + 1237 * (t : ℝ)) * (10 * (t : ℝ) + 3 * (A.card : ℝ)) := by
  let S := Ioc (-(4 * (t : ℤ))) N
  let B : ℤ → ℤ := fun j => ∑ a ∈ A, U t (a : ℤ) j
  have hlin : 600 * (t : ℤ) * A.card ≤ ∑ j ∈ S, phi t j * B j := by
    have hswap : ∑ j ∈ S, phi t j * B j = ∑ a ∈ A, ∑ j ∈ S, phi t j * U t (a : ℤ) j := by
      simp only [B, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap]
    calc 600 * (t : ℤ) * A.card = ∑ _a ∈ A, (600 * (t : ℤ)) := by simp [mul_comm]
      _ ≤ ∑ a ∈ A, ∑ j ∈ S, phi t j * U t (a : ℤ) j := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hm := Finset.mem_Icc.mp (hA ha)
          simpa only [S, ← neg_mul] using cover (t : ℤ) (N : ℤ) (a : ℤ)
            (by exact_mod_cast ht) (by exact_mod_cast h4t)
            (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
  have hcs : (∑ j ∈ S, phi t j * B j) ^ 2 ≤
      (∑ j ∈ S, phi t j ^ 2) * (∑ j ∈ S, B j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun j => phi t j) B
  have hphi : ∑ j ∈ S, phi t j ^ 2 = 3600 * (N : ℤ) + 11133 * (t : ℤ) := by
    simpa only [S, ← neg_mul] using sum_phi_sq (t : ℤ) (N : ℤ)
      (by exact_mod_cast ht) (by exact_mod_cast h4t)
  have hB : ∑ j ∈ S, B j ^ 2 ≤ 30 * (t : ℤ) * A.card + 100 * (t : ℤ) ^ 2 :=
    sum_B_sq_le t N ht A hA hS
  have hlin_nn : 0 ≤ 600 * (t : ℤ) * A.card := by positivity
  have hphi_nn : 0 ≤ 3600 * (N : ℤ) + 11133 * (t : ℤ) := by positivity
  have hsq : (600 * (t : ℤ) * A.card) ^ 2 ≤
      (3600 * (N : ℤ) + 11133 * (t : ℤ)) * (30 * (t : ℤ) * A.card + 100 * (t : ℤ) ^ 2) := by
    have h1 := pow_le_pow_left₀ hlin_nn hlin 2
    have h2 : (∑ j ∈ S, phi t j ^ 2) * (∑ j ∈ S, B j ^ 2) ≤
        (3600 * (N : ℤ) + 11133 * (t : ℤ)) * (30 * (t : ℤ) * A.card + 100 * (t : ℤ) ^ 2) := by
      rw [hphi]; exact mul_le_mul_of_nonneg_left hB hphi_nn
    exact h1.trans (hcs.trans h2)
  have hsqR : (600 * (t : ℝ) * (A.card : ℝ)) ^ 2 ≤
      (3600 * (N : ℝ) + 11133 * (t : ℝ)) * (30 * (t : ℝ) * (A.card : ℝ) + 100 * (t : ℝ) ^ 2) := by
    exact_mod_cast hsq
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hfac : (90 * (t : ℝ)) * (4000 * (t : ℝ) * (A.card : ℝ) ^ 2) ≤
      (90 * (t : ℝ)) * ((400 * (N : ℝ) + 1237 * (t : ℝ)) * (10 * (t : ℝ) + 3 * (A.card : ℝ))) := by
    nlinarith
  exact le_of_mul_le_mul_left hfac (by positivity)

private lemma trivial_diff_lower {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    A.card * (A.card - 1) ≤ 2 * N := by
  let ltP := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (ltP : Set (ℕ × ℕ)) := by
    intro p1 h1 p2 h2 heq
    dsimp only at heq
    simp only [ltP, mem_coe, mem_filter, mem_product] at h1 h2
    have hpair := Finset.IsSidon.eq_of_tsub hS h1.1.2 h1.1.1 h2.1.2 h2.1.1 h1.2 h2.2 heq
    exact Prod.ext hpair.2 hpair.1
  have himg : ltP.image (fun p : ℕ × ℕ => p.2 - p.1) ⊆ Finset.Icc 1 N := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    simp only [ltP, mem_filter, mem_product] at hp
    have hm1 := Finset.mem_Icc.mp (hA hp.1.1)
    have hm2 := Finset.mem_Icc.mp (hA hp.1.2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle : ltP.card ≤ N := by
    calc ltP.card = (ltP.image (fun p : ℕ × ℕ => p.2 - p.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card himg
      _ = N := by simp
  let gtP := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let eqP := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hgt_card : gtP.card = ltP.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [gtP, ltP, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; simp only [ltP, mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), by simp only [gtP, mem_filter, mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have heq_card : eqP.card = A.card := by
    have : eqP = A.image (fun a => (a, a)) := by
      ext ⟨a, b⟩; simp only [eqP, mem_filter, mem_product, mem_image]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hsplit : A ×ˢ A = eqP ∪ (ltP ∪ gtP) := by
    ext ⟨a, b⟩; simp only [eqP, ltP, gtP, mem_union, mem_filter, mem_product]
    constructor
    · intro h; rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨h, hlt⟩)
      · exact Or.inl ⟨h, heq⟩
      · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint eqP (ltP ∪ gtP) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [eqP, ltP, gtP, mem_union, mem_filter] at h1 h2; omega
  have hd2 : Disjoint ltP gtP := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [ltP, gtP, mem_filter] at h1 h2; omega
  have hcard_prod : A.card * A.card = eqP.card + ltP.card + gtP.card := by
    have h := congrArg Finset.card hsplit
    rw [Finset.card_product, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2] at h
    omega
  have hsub : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- Diameter lower bound from the 4-step linear-ramp theorem: every finite Sidon set `A ⊆ ℕ`
with `|A| ≥ 10000` has two elements at distance at least `|A|^2 - (97/50) * |A|^(3/2)`. -/
theorem diam_ge_four_step {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) (hK : 10000 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A,
      (A.card : ℝ) ^ 2 - (97 : ℝ) / 50 * (A.card : ℝ) ^ ((3 : ℝ) / 2) ≤ (b : ℝ) - (a : ℝ) := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := Finset.min'_mem A hne
  have hb : b ∈ A := Finset.max'_mem A hne
  have hab : a ≤ b := Finset.min'_le A b hb
  refine ⟨a, ha, b, hb, ?_⟩
  let N : ℕ := b - a + 1
  let A' : Finset ℕ := A.image (fun x => x - a + 1)
  have hA'_sub : A' ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxa : a ≤ x := Finset.min'_le A x hx
    have hxb : x ≤ b := Finset.le_max' A x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA'_card : A'.card = A.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hxa : a ≤ x := Finset.min'_le A x hx
    have hya : a ≤ y := Finset.min'_le A y hy
    omega
  have hA'_sidon : IsSidon (A' : Set ℕ) := by
    intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₂)
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
    have h1 := Finset.min'_le A u₁ hu₁
    have h2 := Finset.min'_le A v₁ hv₁
    have h3 := Finset.min'_le A u₂ hu₂
    have h4 := Finset.min'_le A v₂ hv₂
    have hs : u₁ + u₂ = v₁ + v₂ := by omega
    rcases hS u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  set u : ℝ := Real.sqrt (A.card : ℝ)
  have hu2 : u ^ 2 = (A.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg A.card)
  have hu100 : (100 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg A.card)]
    have : (10000 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hK
    linarith
  have hu_pos : 0 < u := by linarith only [hu100]
  have hrpow : (A.card : ℝ) ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [← hu2]
    have h1 : (u ^ 2) ^ ((3 : ℝ) / 2) = u ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; norm_num
    rw [h1]; norm_num
  set t : ℕ := Nat.floor (31 * u ^ 3 / 100)
  have ht_le : (t : ℝ) ≤ 31 * u ^ 3 / 100 := Nat.floor_le (by positivity)
  have ht_gt : 31 * u ^ 3 / 100 - 1 < (t : ℝ) := by
    have := Nat.lt_floor_add_one (31 * u ^ 3 / 100); linarith
  have hu2_ge : (10000 : ℝ) ≤ u ^ 2 := by nlinarith only [hu100]
  have hu3_ge : 100 * u ^ 2 ≤ u ^ 3 := by nlinarith only [hu100, hu2_ge]
  have hu4_ge : 100 * u ^ 3 ≤ u ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hu100 (show (0 : ℝ) ≤ u ^ 3 by positivity)
    nlinarith only [h]
  have hu5_ge : 100 * u ^ 4 ≤ u ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hu100 (show (0 : ℝ) ≤ u ^ 4 by positivity)
    nlinarith only [h]
  have hu6_ge : 100 * u ^ 5 ≤ u ^ 6 := by
    have h := mul_le_mul_of_nonneg_right hu100 (show (0 : ℝ) ≤ u ^ 5 by positivity)
    nlinarith only [h]
  have ht_pos : 0 < t := by
    have : (1 : ℝ) < (t : ℝ) := by linarith only [ht_gt, hu2_ge, hu3_ge]
    exact_mod_cast (by linarith : (0 : ℝ) < (t : ℝ))
  have htriv := trivial_diff_lower hA'_sub hA'_sidon
  rw [hA'_card] at htriv
  have h4t : 4 * t ≤ N := by
    have htrivR : (A.card : ℝ) * ((A.card : ℝ) - 1) ≤ 2 * (N : ℝ) := by
      have h1 : (1 : ℕ) ≤ A.card := by omega
      have h2 : ((A.card * (A.card - 1) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast htriv
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h2
      exact h2
    rw [← hu2] at htrivR
    have h4R : 4 * (t : ℝ) ≤ (N : ℝ) := by nlinarith only [ht_le, htrivR, hu2_ge, hu3_ge, hu4_ge]
    exact_mod_cast h4R
  have hcb := four_step_ramp_bound t N ht_pos h4t A' hA'_sub hA'_sidon
  rw [hA'_card, ← hu2] at hcb
  rw [hrpow, ← hu2]
  have hN_eq : (N : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    change ((b - a + 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1
    rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
  by_contra! hlt
  have hN_lt : (N : ℝ) < (u ^ 2) ^ 2 - (97 : ℝ) / 50 * u ^ 3 + 1 := by linarith only [hN_eq, hlt]
  have hcb_strict : 4000 * (t : ℝ) * (u ^ 2) ^ 2 <
      (400 * ((u ^ 2) ^ 2 - (97 : ℝ) / 50 * u ^ 3 + 1) + 1237 * (t : ℝ)) *
        (10 * (t : ℝ) + 3 * u ^ 2) := by
    have hpos2 : (0 : ℝ) < 10 * (t : ℝ) + 3 * u ^ 2 := by positivity
    have hlt1 : 400 * (N : ℝ) + 1237 * (t : ℝ) <
        400 * ((u ^ 2) ^ 2 - (97 : ℝ) / 50 * u ^ 3 + 1) + 1237 * (t : ℝ) := by linarith only [hN_lt]
    exact lt_of_le_of_lt hcb (mul_lt_mul_of_pos_right hlt1 hpos2)
  set E : ℝ := 31 * u ^ 3 - 100 * (t : ℝ)
  have hE0 : 0 ≤ E := by dsimp [E]; linarith only [ht_le]
  have hE100 : E < 100 := by dsimp [E]; linarith only [ht_gt]
  have hT_eq : 100 * (t : ℝ) = 31 * u ^ 3 - E := by dsimp [E]; ring
  have hcb1000 : 40000 * (100 * (t : ℝ)) * u ^ 4 <
      (40000 * u ^ 4 - 77600 * u ^ 3 + 40000 + 1237 * (100 * (t : ℝ))) *
        ((100 * (t : ℝ)) + 30 * u ^ 2) := by
    have h1000 := mul_lt_mul_of_pos_left hcb_strict (by norm_num : (0 : ℝ) < 1000)
    linarith only [h1000]
  rw [hT_eq] at hcb1000
  have hid : 40000 * (31 * u ^ 3 - E) * u ^ 4 -
      (40000 * u ^ 4 - 77600 * u ^ 3 + 40000 + 1237 * (31 * u ^ 3 - E)) *
        ((31 * u ^ 3 - E) + 30 * u ^ 2) =
      16843 * u ^ 6 + 1177590 * u ^ 5 - 1240000 * u ^ 3 - 906 * u ^ 3 * E
      - 1200000 * u ^ 2 + 37110 * u ^ 2 * E + 40000 * E - 1237 * E ^ 2 := by ring
  have hE_u3 : 906 * u ^ 3 * E ≤ 90600 * u ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hE100.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 906) (pow_nonneg hu_pos.le 3))
    linarith only [h]
  have hE_u2 : 0 ≤ 37110 * u ^ 2 * E :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 37110) (sq_nonneg u)) hE0
  have hE_pos : 0 ≤ 40000 * E := mul_nonneg (by norm_num : (0 : ℝ) ≤ 40000) hE0
  have hE2 : E ^ 2 ≤ 10000 := by nlinarith only [hE0, hE100]
  have hpos : 0 < 40000 * (31 * u ^ 3 - E) * u ^ 4 -
      (40000 * u ^ 4 - 77600 * u ^ 3 + 40000 + 1237 * (31 * u ^ 3 - E)) *
        ((31 * u ^ 3 - E) + 30 * u ^ 2) := by
    rw [hid]
    linarith only [hu2_ge, hu3_ge, hu4_ge, hu5_ge, hu6_ge, hE_u3, hE_u2, hE_pos, hE2]
  linarith only [hcb1000, hpos]

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1.H2 := by
  intro h1 h2 ε hε
  rcases lt_trichotomy ε ((1 : ℝ) / 2) with hlt | heq | hgt
  · exact h2 ε hε hlt
  · subst heq
    have h32 : (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 := by norm_num
    rw [h32]
    exact h1
  · have hδ : 0 < ε - (1 : ℝ) / 2 := by linarith
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (97 : ℝ) / 50 ≤ (n : ℝ) ^ (ε - (1 : ℝ) / 2) :=
      ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((97 : ℝ) / 50)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max 10000 K₀, fun A hS hK => ?_⟩
    obtain ⟨a, ha, b, hb, hdiam⟩ := diam_ge_four_step hS (le_trans (le_max_left _ _) hK)
    refine ⟨a, ha, b, hb, ?_⟩
    have hpow_ge : (97 : ℝ) / 50 ≤ (A.card : ℝ) ^ (ε - (1 : ℝ) / 2) :=
      hK₀ A.card (le_trans (le_max_right _ _) hK)
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by
      exact_mod_cast (show 0 < A.card by have := le_trans (le_max_left 10000 K₀) hK; omega)
    have hmul : (97 : ℝ) / 50 * (A.card : ℝ) ^ ((3 : ℝ) / 2) ≤ (A.card : ℝ) ^ (1 + ε) := by
      have h1 := mul_le_mul_of_nonneg_right hpow_ge
        (Real.rpow_nonneg hcard_pos.le ((3 : ℝ) / 2))
      have h2 : (A.card : ℝ) ^ (ε - (1 : ℝ) / 2) * (A.card : ℝ) ^ ((3 : ℝ) / 2) =
          (A.card : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_add hcard_pos]
        congr 1; ring
      linarith only [h1, h2]
    linarith only [hdiam, hmul]

end Proof

end OMA.R_Erdos30_erdos_30_R1_H2_R2
