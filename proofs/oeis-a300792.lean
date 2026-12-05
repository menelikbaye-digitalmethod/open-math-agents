import OMAStatements.S_oeis_a300792

-- Problem: A300792 (four squares x^2+y^2+z^2+w^2 with 9x^2+16y^2+24z^2 a square).
-- Upstream: statements/oeis-a300792.lean (declaration OMA.S_oeis_a300792.main)
-- Credit: @azmiozgen
-- Refutation: a(2519) = 1 (the only representation is (41, 26, 9, 9), with z = 9 = 3^2 and
-- 9*41^2 + 16*26^2 + 24*9^2 = 167^2), but 2519 is odd and not in the conjectured list.
-- Uniqueness is a finite search over x, y, z ≤ 50, run by `decide` on structural Bool loops.

namespace OMA.A300792

/-- Binary search for the integer square root, with fuel (structural recursion). -/
def bs (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | f + 1 => if ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n then bs n ((lo + hi) / 2) hi f
      else bs n lo ((lo + hi) / 2) f

/-- Integer square root for `n < 256 ^ 2`. -/
def rt (n : ℕ) : ℕ := bs n 0 256 9

/-- Boolean square test (correct on squares of numbers below 247). -/
def sq (n : ℕ) : Bool := rt n * rt n == n

set_option maxRecDepth 100000 in
theorem rt_sq : ∀ k < 247, rt (k * k) = k := by decide

lemma sq_of_isSquare {n : ℕ} (h : IsSquare n) (hn : n ≤ 60456) : sq n = true := by
  obtain ⟨r, rfl⟩ := h
  have hr : r < 247 := by nlinarith
  simp [sq, rt_sq r hr]

/-- `good x y z`: the triple gives a representation of 2519 other than (41, 26, 9, _). -/
def good (x y z : ℕ) : Bool :=
  x ^ 2 + y ^ 2 + z ^ 2 < 2519 && sq (2519 - x ^ 2 - y ^ 2 - z ^ 2) &&
    (sq x || sq y || sq z) && sq (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2) &&
    !(x == 41 && y == 26 && z == 9)

def loopZ (x y : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !good x y k && loopZ x y k

def loopY (x : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => loopZ x k 51 && loopY x k

def loopXR (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => loopY (lo + k) 51 && loopXR lo k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunks : loopXR 0 6 = true ∧ loopXR 6 6 = true ∧ loopXR 12 6 = true ∧ loopXR 18 6 = true ∧ loopXR 24 6 = true ∧ loopXR 30 6 = true ∧ loopXR 36 6 = true ∧ loopXR 42 6 = true ∧ loopXR 48 3 = true := by decide +kernel









lemma loopZ_spec {x y n : ℕ} (h : loopZ x y n = true) : ∀ z < n, good x y z = false := by
  induction n with
  | zero => intro z hz; omega
  | succ k ih =>
    simp only [loopZ, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro z hz
    rcases Nat.lt_succ_iff_lt_or_eq.1 hz with hz | rfl
    · exact ih h.2 z hz
    · exact h.1

lemma loopY_spec {x n : ℕ} (h : loopY x n = true) : ∀ y < n, loopZ x y 51 = true := by
  induction n with
  | zero => intro y hy; omega
  | succ k ih =>
    simp only [loopY, Bool.and_eq_true] at h
    intro y hy
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
    · exact ih h.2 y hy
    · exact h.1

lemma loopXR_spec {lo n : ℕ} (h : loopXR lo n = true) :
    ∀ x, lo ≤ x → x < lo + n → loopY x 51 = true := by
  induction n with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [loopXR, Bool.and_eq_true] at h
    intro x h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show x < lo + k + 1 by omega) with h3 | h3
    · exact ih h.2 x h1 h3
    · rw [show x = lo + k by omega]; exact h.1

lemma loopX_rows : ∀ x < 51, loopY x 51 = true := by
  intro x hx
  by_cases h0 : x < 6
  · exact loopXR_spec chunks.1 x (by omega) (by omega)
  by_cases h1 : x < 12
  · exact loopXR_spec chunks.2.1 x (by omega) (by omega)
  by_cases h2 : x < 18
  · exact loopXR_spec chunks.2.2.1 x (by omega) (by omega)
  by_cases h3 : x < 24
  · exact loopXR_spec chunks.2.2.2.1 x (by omega) (by omega)
  by_cases h4 : x < 30
  · exact loopXR_spec chunks.2.2.2.2.1 x (by omega) (by omega)
  by_cases h5 : x < 36
  · exact loopXR_spec chunks.2.2.2.2.2.1 x (by omega) (by omega)
  by_cases h6 : x < 42
  · exact loopXR_spec chunks.2.2.2.2.2.2.1 x (by omega) (by omega)
  by_cases h7 : x < 48
  · exact loopXR_spec chunks.2.2.2.2.2.2.2.1 x (by omega) (by omega)
  exact loopXR_spec chunks.2.2.2.2.2.2.2.2 x (by omega) (by omega)

lemma good_false {x y z : ℕ} (hx : x < 51) (hy : y < 51) (hz : z < 51) : good x y z = false :=
  loopZ_spec (loopY_spec (loopX_rows x hx) y hy) z hz

open OMA.S_oeis_a300792 in
lemma only_rep {x y z w : ℕ} (h : P 2519 x y z w) : x = 41 ∧ y = 26 ∧ z = 9 ∧ w = 9 := by
  obtain ⟨hsum, hw, hsq, hq⟩ := h
  have hx : x < 51 := by nlinarith
  have hy : y < 51 := by nlinarith
  have hz : z < 51 := by nlinarith
  have hlt : x ^ 2 + y ^ 2 + z ^ 2 < 2519 := by nlinarith
  have hrest : 2519 - x ^ 2 - y ^ 2 - z ^ 2 = w ^ 2 := by omega
  have hg := good_false hx hy hz
  have h1 : sq (2519 - x ^ 2 - y ^ 2 - z ^ 2) = true := by
    rw [hrest]; exact sq_of_isSquare ⟨w, by ring⟩ (by nlinarith)
  have h2 : (sq x || sq y || sq z) = true := by
    rcases hsq with h | h | h
    · simp [sq_of_isSquare h (by omega)]
    · simp [sq_of_isSquare h (by omega)]
    · simp [sq_of_isSquare h (by omega)]
  have h3 : sq (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2) = true := sq_of_isSquare hq (by nlinarith)
  simp only [good, h1, h2, h3, Bool.and_true, Bool.true_and, decide_eq_true hlt,
    Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hg
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hw2 : w ^ 2 = 9 ^ 2 := by omega
  exact (Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)) hw2

open OMA.S_oeis_a300792 in
lemma a_2519 : a 2519 = 1 := by
  rw [a, Set.ncard_eq_one]
  refine ⟨(41, 26, 9, 9), ?_⟩
  ext ⟨x, y, z, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · exact only_rep
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨167, by norm_num⟩⟩

end OMA.A300792

open OMA.A300792 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300792.main) := by
  intro h
  obtain ⟨k, m, hm, he⟩ := (h 2519 (by norm_num)).2 a_2519
  rcases k with _ | k
  · simp only [pow_zero, one_mul] at he
    subst he
    revert hm
    decide
  · have : 2 ∣ 2519 := ⟨8 * 16 ^ k * m, by rw [he]; ring⟩
    omega
