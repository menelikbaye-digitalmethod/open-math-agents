import OMAStatements.S_arxiv_2208_01175
import Mathlib

/-!
Proof of arxiv-2208.01175 (Proposition 5.8 formula for `R(A_n; q)`).
Independent sets of the path satisfy `a(n+2, k+1) = a(n+1, k+1) + a(n, k)` (split on whether the
last vertex is used), so with `c = q - 1` one has `R n = cⁿ · P_n(q / c²)` where
`P_{n+2} = P_{n+1} + x P_n`, hence `R (n+2) = c R (n+1) + q R n`. Induction on `n = 2m, 2m+1`
with the even/odd splitting of `∑ (-q)^j` gives both formulas.
-/

namespace OMA.P_arxiv_2208_01175

open OMA.S_arxiv_2208_01175



theorem a_zero (n : ℕ) : a n 0 = 1 := by
  unfold a
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h, -⟩; exact h
  · rintro rfl; simp

theorem a_big (m k : ℕ) (h : m < k) : a m k = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s hs ⟨hc, -⟩
  have := Finset.card_le_card (Finset.mem_powerset.1 hs)
  simp at this; omega

theorem a_rec (n k : ℕ) : a (n + 2) (k + 1) = a (n + 1) (k + 1) + a n k := by
  unfold a
  set P := fun (m : ℕ) (s : Finset ℕ) => s.card = m ∧ ∀ i ∈ s, i + 1 ∉ s
  have key : (Finset.range (n + 2)).powerset.filter (P (k + 1)) =
      (Finset.range (n + 1)).powerset.filter (P (k + 1)) ∪
        ((Finset.range n).powerset.filter (P k)).image (insert (n + 1)) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, P]
    constructor
    · rintro ⟨hs, hc, hi⟩
      by_cases hn : n + 1 ∈ s
      · right
        refine ⟨s.erase (n + 1), ⟨?_, ?_, ?_⟩, Finset.insert_erase hn⟩
        · intro x hx
          have hx' := Finset.mem_erase.1 hx
          have := Finset.mem_range.1 (hs hx'.2)
          have hxn : x ≠ n := fun h => hi x hx'.2 (h ▸ hn)
          exact Finset.mem_range.2 (by omega)
        · rw [Finset.card_erase_of_mem hn, hc]; rfl
        · intro i hi1 hi2
          exact hi i (Finset.mem_of_mem_erase hi1) (Finset.mem_of_mem_erase hi2)
      · left
        refine ⟨fun x hx => ?_, hc, hi⟩
        have hx1 := Finset.mem_range.1 (hs hx)
        have hx2 : x ≠ n + 1 := fun h => hn (h ▸ hx)
        exact Finset.mem_range.2 (by omega)
    · rintro (⟨hs, hc, hi⟩ | ⟨t, ⟨ht, hc, hi⟩, rfl⟩)
      · exact ⟨fun x hx => Finset.mem_range.2 (by have := Finset.mem_range.1 (hs hx); omega), hc, hi⟩
      · have hnt : n + 1 ∉ t := fun h => by have := Finset.mem_range.1 (ht h); omega
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_range.2 (by omega)
          · exact Finset.mem_range.2 (by have := Finset.mem_range.1 (ht hx); omega)
        · rw [Finset.card_insert_of_notMem hnt, hc]
        · intro i hi1 hi2
          rcases Finset.mem_insert.1 hi1 with rfl | hi1
          · rcases Finset.mem_insert.1 hi2 with h | h
            · omega
            · have := Finset.mem_range.1 (ht h); omega
          · rcases Finset.mem_insert.1 hi2 with h | h
            · have := Finset.mem_range.1 (ht hi1); omega
            · exact hi i hi1 h
  rw [key, Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · intro t ht u hu h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at ht hu
    have h1 : n + 1 ∉ t := fun h => by have := Finset.mem_range.1 (ht.1 h); omega
    have h2 : n + 1 ∉ u := fun h => by have := Finset.mem_range.1 (hu.1 h); omega
    rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h]
  · rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at hs hs'
    obtain ⟨t, -, rfl⟩ := hs'
    have := Finset.mem_range.1 (hs.1 (Finset.mem_insert_self _ _))
    omega


def P {K : Type} [Field K] (n : ℕ) (x : K) : K := ∑ k ∈ Finset.range (n + 1), (a n k : K) * x ^ k

theorem P_ext {K : Type} [Field K] (n : ℕ) (x : K) :
    P n x = ∑ k ∈ Finset.range (n + 2), (a n k : K) * x ^ k := by
  unfold P; rw [Finset.sum_range_succ _ (n + 1), a_big n (n + 1) (by omega)]; simp

theorem P_rec {K : Type} [Field K] (n : ℕ) (x : K) : P (n + 2) x = P (n + 1) x + x * P n x := by
  rw [P_ext n, P]
  unfold P
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' (fun k => (a (n + 1) k : K) * x ^ k) (n + 1),
    Finset.mul_sum]
  simp only [a_rec, a_zero, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun k => (a (n + 1) (k + 1) : K) * x ^ (k + 1)) (n + 1),
    a_big (n + 1) (n + 1 + 1) (by omega)]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have : ∀ k, (a n k : K) * x ^ (k + 1) = x * ((a n k : K) * x ^ k) := fun k => by ring
  simp only [this]
  ring

theorem R_form {K : Type} [Field K] (q : K) (hq : q ≠ 1) (n : ℕ) :
    R n q = (q - 1) ^ n * P n (q / (q - 1) ^ 2) := by
  have hc : q - 1 ≠ 0 := sub_ne_zero.2 hq
  unfold R P
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zpow_sub₀ hc, show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zpow_natCast, div_pow, ← pow_mul]
  field_simp

theorem R_rec {K : Type} [Field K] (q : K) (hq : q ≠ 1) (n : ℕ) :
    R (n + 2) q = (q - 1) * R (n + 1) q + q * R n q := by
  have hc : q - 1 ≠ 0 := sub_ne_zero.2 hq
  rw [R_form q hq, R_form q hq, R_form q hq, P_rec]
  field_simp
  ring

theorem Lsplit {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), (-q) ^ j =
      ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) - q * ∑ j ∈ Finset.range m, q ^ (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ _ (2 * m + 1 + 1),
      Finset.sum_range_succ _ (2 * m + 1), ih, Finset.sum_range_succ _ (m + 1),
      Finset.sum_range_succ _ m]
    have h1 : (-q) ^ (2 * m + 1) = -(q ^ (2 * m + 1)) := by rw [Odd.neg_pow ⟨m, by ring⟩]
    have h2 : (-q) ^ (2 * m + 1 + 1) = q ^ (2 * m + 1 + 1) := by rw [Even.neg_pow ⟨m + 1, by ring⟩]
    rw [h1, h2]
    ring

theorem I1 {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), q ^ (2 * j) =
      ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j + q * ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) := by
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, Lsplit]
  ring

theorem I2 {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 5), (-q) ^ j =
      (q - 1) ^ 2 * ∑ j ∈ Finset.range (m + 2), q ^ (2 * j) +
        q * ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j := by
  rw [show 2 * m + 5 = 2 * (m + 2) + 1 by ring, Lsplit, show 2 * m + 3 = 2 * (m + 1) + 1 by ring,
    Lsplit, Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1)]
  ring

theorem both {K : Type} [Field K] (q : K) (hq : q ≠ 1) (m : ℕ) :
    R (2 * m) q = ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) ∧
      (q - 1) * R (2 * m + 1) q = ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j := by
  have hc : q - 1 ≠ 0 := sub_ne_zero.2 hq
  induction m with
  | zero =>
    have h11 : a 1 1 = 1 := by decide
    constructor
    · simp [R, a_zero]
    · simp only [R, Finset.sum_range_succ, Finset.sum_range_zero, a_zero, h11]
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, mul_zero, zero_add, Nat.cast_ofNat]
      norm_num
      field_simp
      ring
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    have e0 : R (2 * (m + 1)) q = ∑ j ∈ Finset.range (m + 2), q ^ (2 * j) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, R_rec q hq, h1, h0, I1]
    refine ⟨e0, ?_⟩
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, R_rec q hq,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, e0, show 2 * (m + 1) + 3 = 2 * m + 5 by ring, I2]
    rw [← h1]
    ring

end OMA.P_arxiv_2208_01175

open OMA.S_arxiv_2208_01175 OMA.P_arxiv_2208_01175 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01175.main := by
  intro K _ q hq n
  constructor
  · rintro ⟨m, rfl⟩
    rw [show m + m = 2 * m by ring, Nat.mul_div_cancel_left m (by norm_num)]
    exact (both q hq m).1
  · rintro ⟨m, rfl⟩
    rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring]
    exact (both q hq m).2
