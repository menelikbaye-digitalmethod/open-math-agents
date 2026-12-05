import OMAStatements.S_oeis_a343400

-- Problem: A343400 (n = 3^x + floor(y^2/3) + floor(z^2/4) with y, z > 0).
-- Upstream: statements/oeis-a343400.lean (declaration OMA.S_oeis_a343400.main)
-- Credit: @azmiozgen
-- Refutation: a(4051736) = 0 (as Giovanni Resta's comment in the OEIS entry already reports).
-- For x ≤ 13 and 1 ≤ y ≤ 3486, m = n - 3^x - floor(y^2/3) would need floor(z^2/4) = m, i.e.
-- z^2 = 4m or 4m + 1; neither is a square in any case. 14 kernel-checked chunks, one per x.

namespace OMA.A343400

/-- Binary search for the integer square root, with fuel (structural recursion). -/
def bs (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | f + 1 => if ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n then bs n ((lo + hi) / 2) hi f
      else bs n lo ((lo + hi) / 2) f

lemma bs_spec (n : ℕ) : ∀ f lo hi, lo * lo ≤ n → n < hi * hi → hi ≤ lo + 2 ^ f → lo < hi →
    bs n lo hi f * bs n lo hi f ≤ n ∧ n < (bs n lo hi f + 1) * (bs n lo hi f + 1) := by
  intro f
  induction f with
  | zero =>
    intro lo hi h1 h2 h3 h4
    have : hi = lo + 1 := by simp at h3; omega
    subst this; exact ⟨h1, h2⟩
  | succ f ih =>
    intro lo hi h1 h2 h3 h4
    simp only [bs]
    split_ifs with hm
    · rcases Nat.lt_or_ge ((lo + hi) / 2) hi with hlt | hge
      · exact ih _ _ hm h2 (by rw [pow_succ] at h3; omega) hlt
      · omega
    · push Not at hm
      have hlo : lo < (lo + hi) / 2 := Nat.mul_self_lt_mul_self_iff.1 (lt_of_le_of_lt h1 hm)
      exact ih _ _ h1 hm (by rw [pow_succ] at h3; omega) hlo

/-- Integer square root for `n < 16384 ^ 2`. -/
def rt (n : ℕ) : ℕ := bs n 0 16384 14

lemma rt_sq (k : ℕ) (hk : k < 16384) : rt (k * k) = k := by
  have h := bs_spec (k * k) 14 0 16384 (by simp) (by nlinarith) (by norm_num) (by norm_num)
  rw [rt]
  set r := bs (k * k) 0 16384 14
  obtain ⟨h1, h2⟩ := h
  have a1 : r ≤ k := Nat.mul_self_le_mul_self_iff.1 h1
  have a2 : k < r + 1 := Nat.mul_self_lt_mul_self_iff.1 h2
  omega


/-- `hit x y`: some `z` would give a representation of 4051736 with these `x`, `y`. -/
def hit (x y : ℕ) : Bool :=
  let t := 3 ^ x + y * y / 3
  let m := 4051736 - t
  0 < y && t ≤ 4051736 &&
    (rt (4 * m) * rt (4 * m) == 4 * m || rt (4 * m + 1) * rt (4 * m + 1) == 4 * m + 1)

def loopY (x : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !hit x k && loopY x k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk0 : loopY 0 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk1 : loopY 1 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk2 : loopY 2 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk3 : loopY 3 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk4 : loopY 4 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk5 : loopY 5 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk6 : loopY 6 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk7 : loopY 7 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk8 : loopY 8 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk9 : loopY 9 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk10 : loopY 10 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk11 : loopY 11 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk12 : loopY 12 3487 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk13 : loopY 13 3487 = true := by decide +kernel

lemma loopY_spec {x n : ℕ} (h : loopY x n = true) : ∀ y < n, hit x y = false := by
  induction n with
  | zero => intro y hy; omega
  | succ k ih =>
    simp only [loopY, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro y hy
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
    · exact ih h.2 y hy
    · exact h.1

set_option maxRecDepth 100000 in
lemma all_chunks : ∀ x < 14, loopY x 3487 = true := by
  intro x hx
  interval_cases x
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13]

open OMA.S_oeis_a343400 in
lemma no_rep {x y z : ℕ} (h : P 4051736 x y z) : False := by
  obtain ⟨hy, hz, he⟩ := h
  generalize hp : 3 ^ x = p at he
  have hx : x < 14 := by
    by_contra hc; push Not at hc
    have : 3 ^ 14 ≤ 3 ^ x := Nat.pow_le_pow_right (by norm_num) hc
    rw [hp] at this
    omega
  have hyl : y < 3487 := by
    by_contra hc; push Not at hc
    have h1 : 3487 * 3487 ≤ y ^ 2 := by nlinarith
    have h2 : 3487 * 3487 / 3 ≤ y ^ 2 / 3 := Nat.div_le_div_right h1
    omega
  have hg := loopY_spec (all_chunks x hx) y hyl
  have key : ∀ t < 4, t * t % 4 = 0 ∨ t * t % 4 = 1 := by decide
  have hz4 : z * z % 4 = 0 ∨ z * z % 4 = 1 := by
    rw [Nat.mul_mod]; exact key _ (Nat.mod_lt _ (by norm_num))
  have hzz : z ^ 2 = z * z := by ring
  have hyy : y ^ 2 = y * y := by ring
  have hzl : z < 16384 := by
    by_contra hc; push Not at hc
    have : 16384 * 16384 ≤ z * z := Nat.mul_le_mul hc hc
    omega
  simp only [hit, hp, hy, decide_true, Bool.true_and, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at hg
  rcases hg with hg | ⟨h1, h2⟩
  · simp only [decide_eq_false_iff_not] at hg; omega
  · rcases hz4 with h4 | h4
    · have : 4 * (4051736 - (p + y * y / 3)) = z * z := by omega
      rw [this, rt_sq z hzl] at h1; exact h1 rfl
    · have : 4 * (4051736 - (p + y * y / 3)) + 1 = z * z := by omega
      rw [this, rt_sq z hzl] at h2; exact h2 rfl

open OMA.S_oeis_a343400 in
lemma a_zero : a 4051736 = 0 := by
  have : {t : ℕ × ℕ × ℕ | P 4051736 t.1 t.2.1 t.2.2} = ∅ := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => no_rep h
  rw [a, this, Set.ncard_empty]

end OMA.A343400

open OMA.A343400 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a343400.main) := by
  intro h
  have := h 4051736 (by norm_num)
  rw [a_zero] at this
  exact absurd this (lt_irrefl 0)
