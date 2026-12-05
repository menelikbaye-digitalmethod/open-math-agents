import OMAStatements.S_oeis_a350053

namespace OMA.P_oeis_a350053

open OMA.S_oeis_a350053

lemma C_double (m : ℕ) : collatz (2 * m) = m := by
  unfold collatz
  simp

lemma C_odd (m : ℕ) (h : m % 2 = 1) : collatz m = 3 * m + 1 := by
  unfold collatz
  simp [h]

lemma iter_pow (j : ℕ) : ∀ w : ℕ, collatz^[j] (2 ^ j * w) = w := by
  induction j with
  | zero => intro w; simp
  | succ j ih =>
    intro w
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ j) 2, mul_assoc, C_double, ih]

/-- number of odd terms among the first `n` terms of the trajectory of `m` -/
def cnt (m n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if collatz^[i] m % 2 = 1 then 1 else 0

lemma cnt_add (m a b : ℕ) : cnt m (a + b) = cnt m a + cnt (collatz^[a] m) b := by
  unfold cnt
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm a i, Function.iterate_add_apply]

/-- first hit of `1` after `k` steps, with `c` odd terms -/
def P (m k c : ℕ) : Prop :=
  collatz^[k] m = 1 ∧ (∀ i < k, collatz^[i] m ≠ 1) ∧ cnt m (k + 1) = c

lemma P_zero (m k : ℕ) : ¬ P m k 0 := by
  rintro ⟨h1, -, h3⟩
  unfold cnt at h3
  rw [Finset.sum_range_succ, h1] at h3
  simp at h3

lemma P_one (k c : ℕ) (h : P 1 k c) : c = 1 := by
  obtain ⟨-, h2, h3⟩ := h
  have hk : k = 0 := by
    by_contra hk
    exact h2 0 (Nat.pos_of_ne_zero hk) rfl
  subst hk
  simp only [cnt, zero_add, Finset.sum_range_one, Function.iterate_zero, id_eq] at h3
  simp at h3
  omega

lemma P_base : P 1 0 1 := ⟨rfl, by simp, by
  simp only [cnt, zero_add, Finset.sum_range_one, Function.iterate_zero, id_eq]
  simp⟩

lemma block_end (m e w : ℕ) (hm : m % 2 = 1) (h : 3 * m + 1 = 2 ^ e * w) :
    collatz^[e + 1] m = w := by
  rw [Function.iterate_succ_apply, C_odd m hm, h, iter_pow]

lemma block_mid (m e w : ℕ) (hm : m % 2 = 1) (h : 3 * m + 1 = 2 ^ e * w) (j d : ℕ)
    (hj : j + (d + 1) = e) : collatz^[j + 1] m = 2 * (2 ^ d * w) := by
  rw [Function.iterate_succ_apply, C_odd m hm, h, ← hj, pow_add, mul_assoc, iter_pow]
  ring

lemma block_ne (m e w : ℕ) (hm : m % 2 = 1) (hm1 : m ≠ 1) (h : 3 * m + 1 = 2 ^ e * w) :
    ∀ i < e + 1, collatz^[i] m ≠ 1 := by
  intro i hi
  rcases i with _ | j
  · simpa using hm1
  · obtain ⟨d, hd⟩ : ∃ d, j + (d + 1) = e := ⟨e - j - 1, by omega⟩
    rw [block_mid m e w hm h j d hd]
    omega

lemma block_cnt (m e w : ℕ) (hm : m % 2 = 1) (h : 3 * m + 1 = 2 ^ e * w) :
    cnt m (e + 1) = 1 := by
  unfold cnt
  rw [Finset.sum_range_succ']
  have hz : ∀ j ∈ Finset.range e, (if collatz^[j + 1] m % 2 = 1 then 1 else 0) = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨d, hd⟩ : ∃ d, j + (d + 1) = e := ⟨e - j - 1, by omega⟩
    rw [block_mid m e w hm h j d hd, Nat.mul_mod_right]
    simp
  rw [Finset.sum_congr rfl hz]
  simp [hm]

lemma step (m e w : ℕ) (hm : m % 2 = 1) (hm1 : m ≠ 1) (h : 3 * m + 1 = 2 ^ e * w) (k c : ℕ) :
    P m k (c + 1) ↔ ∃ k', k = k' + (e + 1) ∧ P w k' c := by
  have hend := block_end m e w hm h
  have hne := block_ne m e w hm hm1 h
  have hcnt := block_cnt m e w hm h
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hk : e + 1 ≤ k := by
      by_contra hk
      exact hne k (by omega) h1
    refine ⟨k - (e + 1), by omega, ?_, ?_, ?_⟩
    · rw [← hend, ← Function.iterate_add_apply, Nat.sub_add_cancel hk, h1]
    · intro i hi
      rw [← hend, ← Function.iterate_add_apply]
      exact h2 _ (by omega)
    · rw [show k + 1 = (e + 1) + (k - (e + 1) + 1) by omega, cnt_add, hcnt, hend] at h3
      omega
  · rintro ⟨k', rfl, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_add_apply, hend, h1]
    · intro i hi
      by_cases hie : i < e + 1
      · exact hne i hie
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + (e + 1) := ⟨i - (e + 1), by omega⟩
        rw [Function.iterate_add_apply, hend]
        exact h2 i' (by omega)
    · rw [show k' + (e + 1) + 1 = (e + 1) + (k' + 1) by omega, cnt_add, hcnt, hend, h3]
      omega

lemma decomp (n : ℕ) : ∃ e w : ℕ, w % 2 = 1 ∧ 3 * n + 1 = 2 ^ e * w := by
  obtain ⟨e, w, hw, h⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * n + 1) (by omega)
  exact ⟨e, w, Nat.odd_iff.mp hw, h⟩

lemma mem_iff (x : ℕ) : x ∈ A198584 ↔ x % 2 = 1 ∧ x ≠ 1 ∧
    ∃ e y f : ℕ, 3 * x + 1 = 2 ^ e * y ∧ y % 2 = 1 ∧ y ≠ 1 ∧ 3 * y + 1 = 2 ^ f := by
  have hA : x ∈ A198584 ↔ x % 2 = 1 ∧ ∃ k, P x k 3 := by
    unfold A198584 P cnt
    simp only [Set.mem_ofPred_eq, Finset.card_filter]
  rw [hA]
  constructor
  · rintro ⟨hx, k, hk⟩
    have hx1 : x ≠ 1 := by
      rintro rfl
      have := P_one k 3 hk
      omega
    obtain ⟨e, y, hy, he⟩ := decomp x
    obtain ⟨k', -, hk'⟩ := (step x e y hx hx1 he k 2).1 hk
    have hy1 : y ≠ 1 := by
      rintro rfl
      have := P_one k' 2 hk'
      omega
    obtain ⟨f, z, hz, hf⟩ := decomp y
    obtain ⟨k'', -, hk''⟩ := (step y f z hy hy1 hf k' 1).1 hk'
    by_cases hz1 : z = 1
    · exact ⟨hx, hx1, e, y, f, he, hy, hy1, by rw [hf, hz1, mul_one]⟩
    · obtain ⟨g, w, -, hg⟩ := decomp z
      obtain ⟨k''', -, hk'''⟩ := (step z g w hz hz1 hg k'' 0).1 hk''
      exact absurd hk''' (P_zero _ _)
  · rintro ⟨hx, hx1, e, y, f, he, hy, hy1, hf⟩
    exact ⟨hx, _, (step x e y hx hx1 he _ 2).2
      ⟨_, rfl, (step y f 1 hy hy1 (by rw [hf, mul_one]) _ 1).2 ⟨0, rfl, P_base⟩⟩⟩

lemma R_eq (n : ℕ) : A385109 n = if n % 8 = 5 then A385109 ((n - 1) / 4) else n := by
  rw [A385109]

lemma R_red (y : ℕ) (hy : y % 2 = 1) (e : ℕ) : ∀ x, x % 2 = 1 → 3 * x + 1 = 2 ^ e * y →
    3 * A385109 x + 1 = 2 ^ (if e % 2 = 0 then 2 else 1) * y := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro x hx h
  rcases e with _ | _ | _ | e'
  · simp at h
    omega
  · have h8 : x % 8 ≠ 5 := by simp at h; omega
    rw [R_eq, if_neg h8]
    simpa using h
  · have h8 : x % 8 ≠ 5 := by norm_num at h; omega
    rw [R_eq, if_neg h8]
    norm_num at h ⊢
    omega
  · have h' : 3 * x + 1 = 8 * (2 ^ e' * y) := by rw [h]; ring
    have h8 : x % 8 = 5 := by omega
    rw [R_eq, if_pos h8]
    have hx' : ((x - 1) / 4) % 2 = 1 := by omega
    have h2 : 3 * ((x - 1) / 4) + 1 = 2 ^ (e' + 1) * y := by
      have : 2 ^ (e' + 1) * y = 2 * (2 ^ e' * y) := by ring
      omega
    rw [ih (e' + 1) (by omega) _ hx' h2]
    split_ifs <;> first | rfl | omega

lemma pow64 (q : ℕ) : 64 ^ q % 9 = 1 := by
  rw [Nat.pow_mod]
  norm_num

lemma a_even (q : ℕ) : a (2 * q) = (16 * (64 : ℚ) ^ q - 7) / 9 := by
  unfold a
  have h1 : ((-1 : ℤ)) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
  have h2 : ((-1 : ℚ)) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
  rw [h1, h2]
  have h3 : (3 * ((2 * q : ℕ) : ℤ) + 3 + 1) = ((6 * q + 4 : ℕ) : ℤ) := by push_cast; ring
  rw [h3, zpow_natCast, pow_add, pow_mul]
  norm_num
  ring

lemma a_odd (q : ℕ) : a (2 * q + 1) = (32 * (64 : ℚ) ^ q - 5) / 9 := by
  unfold a
  have h1 : ((-1 : ℤ)) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h2 : ((-1 : ℚ)) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [h1, h2]
  have h3 : (3 * ((2 * q + 1 : ℕ) : ℤ) + 3 + -1) = ((6 * q + 5 : ℕ) : ℤ) := by push_cast; ring
  rw [h3, zpow_natCast, pow_add, pow_mul]
  norm_num
  ring

lemma forward (x : ℕ) (hx : x ∈ A198584) : ∃ n : ℕ, 1 ≤ n ∧ a n = (A385109 x : ℚ) := by
  obtain ⟨hx2, -, e, y, f, he, hy, hy1, hf⟩ := (mem_iff x).1 hx
  have hr := R_red y hy e x hx2 he
  generalize A385109 x = r at hr ⊢
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 6 ∧ f = 6 * q + s :=
    ⟨f / 6, f % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod f 6).symm⟩
  have hM := pow64 q
  obtain ⟨u, hu⟩ : ∃ u, 64 ^ q = 9 * u + 1 := ⟨64 ^ q / 9, by omega⟩
  have key : 3 * y + 1 = (9 * u + 1) * 2 ^ s := by
    rw [hf, pow_add, pow_mul, show (2 : ℕ) ^ 6 = 64 by norm_num, hu]
  have hu' : (64 : ℚ) ^ q = 9 * u + 1 := by exact_mod_cast hu
  have hq : q = 0 → u = 0 := by
    rintro rfl
    simp at hu
    omega
  split_ifs at hr with hpar
  · norm_num at hr
    have hs2 : s = 2 := by
      interval_cases s <;> norm_num at key <;> omega
    subst hs2
    norm_num at key
    have hu0 : u ≠ 0 := by omega
    refine ⟨2 * q, by omega, ?_⟩
    rw [a_even, hu']
    have hr16 : r = 16 * u + 1 := by omega
    rw [hr16]
    push_cast
    ring
  · norm_num at hr
    have hs4 : s = 4 := by
      interval_cases s <;> norm_num at key <;> omega
    subst hs4
    norm_num at key
    refine ⟨2 * q + 1, by omega, ?_⟩
    rw [a_odd, hu']
    have hr32 : r = 32 * u + 3 := by omega
    rw [hr32]
    push_cast
    ring

lemma backward (n : ℕ) (hn : 1 ≤ n) : ∃ x ∈ A198584, (A385109 x : ℚ) = a n := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hM := pow64 q
    obtain ⟨u, hu⟩ : ∃ u, 64 ^ q = 9 * u + 1 := ⟨64 ^ q / 9, by omega⟩
    have hu' : (64 : ℚ) ^ q = 9 * u + 1 := by exact_mod_cast hu
    have hq : 1 ≤ q := by omega
    have h64 : 64 ≤ 64 ^ q := by
      calc 64 = 64 ^ 1 := by norm_num
        _ ≤ 64 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    have hx3 : 3 * (16 * u + 1) + 1 = 2 ^ 2 * (12 * u + 1) := by ring
    have hy3 : 3 * (12 * u + 1) + 1 = 2 ^ (6 * q + 2) := by
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 6 = 64 by norm_num, hu]
      ring
    have hmem : 16 * u + 1 ∈ A198584 :=
      (mem_iff _).2 ⟨by omega, by omega, 2, 12 * u + 1, 6 * q + 2, hx3, by omega, by omega, hy3⟩
    have hR := R_red (12 * u + 1) (by omega) 2 (16 * u + 1) (by omega) hx3
    norm_num at hR
    refine ⟨16 * u + 1, hmem, ?_⟩
    rw [a_even, hu', show A385109 (16 * u + 1) = 16 * u + 1 by omega]
    push_cast
    ring
  · have hM := pow64 q
    obtain ⟨u, hu⟩ : ∃ u, 64 ^ q = 9 * u + 1 := ⟨64 ^ q / 9, by omega⟩
    have hu' : (64 : ℚ) ^ q = 9 * u + 1 := by exact_mod_cast hu
    have hx3 : 3 * (32 * u + 3) + 1 = 2 ^ 1 * (48 * u + 5) := by ring
    have hy3 : 3 * (48 * u + 5) + 1 = 2 ^ (6 * q + 4) := by
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 6 = 64 by norm_num, hu]
      ring
    have hmem : 32 * u + 3 ∈ A198584 :=
      (mem_iff _).2 ⟨by omega, by omega, 1, 48 * u + 5, 6 * q + 4, hx3, by omega, by omega, hy3⟩
    have hR := R_red (48 * u + 5) (by omega) 1 (32 * u + 3) (by omega) hx3
    norm_num at hR
    refine ⟨32 * u + 3, hmem, ?_⟩
    rw [a_odd, hu', show A385109 (32 * u + 3) = 32 * u + 3 by omega]
    push_cast
    ring

end OMA.P_oeis_a350053

open OMA.P_oeis_a350053 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350053.main := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn, h⟩ := forward x hx
      exact ⟨n, hn, h⟩
    · rintro ⟨n, hn, rfl⟩
      exact backward n hn
  · intro n hn
    have hpos : ∀ q : ℕ, (1 : ℚ) ≤ 64 ^ q := fun q => one_le_pow₀ (by norm_num)
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [a_even, a_odd]
      linarith [hpos q]
    · rw [a_odd, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, a_even, pow_succ]
      linarith [hpos q]
