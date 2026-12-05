import OMAStatements.S_oeis_a352763

/-!
Every two consecutive terms cannot both be odd because odd integers share bit 0, so even terms
occur infinitely often. Whenever an even term occurs, the least unset bit at or above a given
threshold yields an admissible power of two unless all sufficiently large powers of two appear.
Arbitrarily large powers of two make every smaller even integer admissible, so every positive even
integer appears. Finally, multiples of the form `m * 2 ^ L * C` are even and hence appear
arbitrarily late, making any missing `m > 1` admissible with `2 ^ L > m`.
-/

namespace OMA.P_oeis_a352763

open OMA.S_oeis_a352763

private noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

private lemma b_zero : b 0 = 2 := rfl

private lemma b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

private lemma terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

private lemma not_coprime_of_dvd {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y) :
    ¬ Nat.Coprime x y := by
  intro h
  have := Nat.dvd_one.mp (h ▸ Nat.dvd_gcd hx hy)
  omega

private lemma land_two_pow_eq_zero {x j : ℕ} (hx : x.testBit j = false) :
    2 ^ j &&& x = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow]
  by_cases h : j = i
  · subst i
    simp [hx]
  · simp [h]

private lemma land_eq_zero_of_lt_of_dvd {m x L : ℕ} (hm : m < 2 ^ L) (hx : 2 ^ L ∣ x) :
    m &&& x = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land]
  by_cases hi : i < L
  · have hmod : x % 2 ^ L = 0 := Nat.mod_eq_zero_of_dvd hx
    have ht := Nat.testBit_mod_two_pow x L i
    rw [hmod, Nat.zero_testBit] at ht
    simp only [decide_eq_true hi, Bool.true_and] at ht
    simp [← ht]
  · have hle : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm hle)]

private lemma bounded_list (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max x B, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact (hB y hy).trans (le_max_right _ _)

private lemma step_exists {k : ℕ} (hx : 1 < b k) :
    ∃ m : ℕ, 0 < m ∧ m ∉ terms k ∧ ¬ Nat.Coprime m (b k) ∧ m &&& b k = 0 := by
  obtain ⟨B, hB⟩ := bounded_list (terms k)
  let j := B + b k + 1
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  let m := 2 ^ j * b k
  have hm_pos : 0 < m := Nat.mul_pos (Nat.two_pow_pos j) (by omega)
  have h1 : 2 ^ j ≤ m := Nat.le_mul_of_pos_right (2 ^ j) (by omega)
  have hBj : B < 2 ^ j := lt_of_lt_of_le (by dsimp [j]; omega) hj.le
  have hbkj : b k < 2 ^ j := lt_of_lt_of_le (by dsimp [j]; omega) hj.le
  have hm_gt : B < m := by omega
  refine ⟨m, hm_pos, fun hmem => (not_le_of_gt hm_gt) (hB _ hmem), ?_, ?_⟩
  · exact not_coprime_of_dvd hx (dvd_mul_left (b k) (2 ^ j)) dvd_rfl
  · rw [Nat.land_comm]
    exact land_eq_zero_of_lt_of_dvd hbkj (dvd_mul_right (2 ^ j) (b k))

private lemma step_spec (k : ℕ) :
    1 < b k ∧ (0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧
      ¬ Nat.Coprime (b (k + 1)) (b k) ∧ b (k + 1) &&& b k = 0) := by
  induction k with
  | zero =>
    have hb0 : 1 < b 0 := by rw [b_zero]; decide
    refine ⟨hb0, ?_⟩
    exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms 0 ∧
      ¬ Nat.Coprime m (b 0) ∧ m &&& b 0 = 0}) (step_exists hb0)
  | succ k ih =>
    have hk : 1 < b (k + 1) := by
      by_contra! hle
      have h1 : b (k + 1) = 1 := by have := ih.2.1; omega
      have hc : Nat.Coprime (b (k + 1)) (b k) := by rw [h1]; exact Nat.coprime_one_left _
      exact ih.2.2.2.1 hc
    exact ⟨hk, Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms (k + 1) ∧
      ¬ Nat.Coprime m (b (k + 1)) ∧ m &&& b (k + 1) = 0}) (step_exists hk)⟩

private lemma b_gt_one (k : ℕ) : 1 < b k := (step_spec k).1

private lemma mem_terms {k x : ℕ} :
    x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, b i = x := by
  induction k with
  | zero => simp [terms, b_zero, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

private lemma b_inj : Function.Injective b := by
  have excl : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step_spec k).2.2.1 (mem_terms.mpr (Or.inr ⟨i, by omega, h⟩))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (excl i j hij h).elim
  · exact hij
  · exact (excl j i hij h.symm).elim

private lemma finite_below (m : ℕ) : {k : ℕ | b (k + 1) ≤ m}.Finite := by
  have hinj : Function.Injective (fun k : ℕ => b (k + 1)) := by
    intro i j h
    have := b_inj h
    omega
  exact (Set.finite_le_nat m).preimage hinj.injOn

private lemma eventually_gt (m : ℕ) : ∃ N, ∀ k ≥ N, m < b (k + 1) := by
  obtain ⟨B, hB⟩ := (finite_below m).bddAbove
  refine ⟨B + 1, fun k hk => ?_⟩
  by_contra! hle
  have := hB hle
  omega

private lemma candidate_le {k m : ℕ} (hm : 0 < m) (hmiss : m ∉ Set.range b)
    (hnc : ¬ Nat.Coprime m (b k)) (hdisj : m &&& b k = 0) : b (k + 1) ≤ m := by
  rw [b_succ]
  apply Nat.sInf_le
  refine ⟨hm, ?_, hnc, hdisj⟩
  intro hmem
  rcases mem_terms.mp hmem with rfl | ⟨i, _, hi⟩
  · exact hnc (Nat.coprime_one_left _)
  · exact hmiss ⟨i, hi⟩

private lemma even_consec (k : ℕ) : 2 ∣ b k ∨ 2 ∣ b (k + 1) := by
  by_contra! h
  have h1 : (b k).testBit 0 = true := by
    rw [Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    omega
  have h2 : (b (k + 1)).testBit 0 = true := by
    rw [Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    omega
  have h0 : (b (k + 1) &&& b k).testBit 0 = true := by
    rw [Nat.testBit_land, h1, h2]
    rfl
  rw [(step_spec k).2.2.2.2] at h0
  simp at h0

private lemma bit_false_of_disjoint {x y i : ℕ} (h : y &&& x = 0)
    (hi : x.testBit i = true) : y.testBit i = false := by
  have e := congrArg (fun n : ℕ => n.testBit i) h
  simpa [Nat.testBit_land, hi] using e

private lemma no_missing_powers_tail {K : ℕ} (hK : 0 < K)
    (hmiss : ∀ j ≥ K, 2 ^ j ∉ Set.range b) : False := by
  classical
  obtain ⟨N, hN⟩ := eventually_gt (2 ^ K)
  have heven : ∃ k ≥ N, 2 ∣ b k := by
    rcases even_consec N with h | h
    · exact ⟨N, le_rfl, h⟩
    · exact ⟨N + 1, by omega, h⟩
  obtain ⟨k, hk, h2x⟩ := heven
  let x := b k
  let y := b (k + 1)
  have hxy : y &&& x = 0 := (step_spec k).2.2.2.2
  have hyK : 2 ^ K < y := hN k hk
  have hex : ∃ j, K ≤ j ∧ x.testBit j = false := by
    refine ⟨K + x, by omega, Nat.testBit_eq_false_of_lt ?_⟩
    exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  let j := Nat.find hex
  have hj : K ≤ j ∧ x.testBit j = false := Nat.find_spec hex
  have hj_pos : 0 < j := by omega
  have h2j : 2 ∣ (2 : ℕ) ^ j := by
    simpa only [pow_one] using pow_dvd_pow (2 : ℕ) hj_pos
  have hle : y ≤ 2 ^ j :=
    candidate_le (Nat.two_pow_pos j) (hmiss j hj.1)
      (not_coprime_of_dvd (by decide : 1 < 2) h2j h2x) (land_two_pow_eq_zero hj.2)
  have hlt : y < 2 ^ j :=
    lt_of_le_of_ne hle (fun e => hmiss j hj.1 ⟨k + 1, e⟩)
  have hy : y % 2 ^ K = y := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < K
    · simp [hi]
    · have hb : y.testBit i = false := by
        by_cases hij : i < j
        · have hn := Nat.find_min hex (show i < Nat.find hex from hij)
          have ht : x.testBit i = true := by
            cases e : x.testBit i
            · exact (hn ⟨by omega, e⟩).elim
            · rfl
          exact bit_false_of_disjoint hxy ht
        · exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hb]
  have hmod := Nat.mod_lt y (Nat.two_pow_pos K)
  omega

private lemma all_evens {m : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) : m ∈ Set.range b := by
  by_contra hmiss
  obtain ⟨N, hN⟩ := eventually_gt m
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  let K := B + m + 1
  have hK_pos : 0 < K := by omega
  have hK_lt : K < 2 ^ K := Nat.lt_two_pow_self
  have hBK : B < 2 ^ K := lt_of_lt_of_le (by dsimp [K]; omega) hK_lt.le
  have hmK : m < 2 ^ K := lt_of_lt_of_le (by dsimp [K]; omega) hK_lt.le
  have hex : ∃ j ≥ K, 2 ^ j ∈ Set.range b := by
    by_contra! hall
    exact no_missing_powers_tail hK_pos hall
  obtain ⟨j, hj, k, hk⟩ := hex
  have hpow : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have hNk : N ≤ k := by
    by_contra! hlt
    have hmem : 2 ^ j ∈ terms N := hk ▸ mem_terms.mpr (Or.inr ⟨k, hlt.le, rfl⟩)
    have hle := hB _ hmem
    omega
  have hle : b (k + 1) ≤ m := by
    apply candidate_le hm hmiss
    · rw [hk]
      have h2j : 2 ∣ (2 : ℕ) ^ j := by
        simpa only [pow_one] using pow_dvd_pow (2 : ℕ) (by omega : 1 ≤ j)
      exact not_coprime_of_dvd (by decide : 1 < 2) h2 h2j
    · rw [hk]
      exact land_eq_zero_of_lt_of_dvd (by omega) dvd_rfl
  exact (not_le_of_gt (hN k hNk)) hle

private lemma b_surj {m : ℕ} (hm : 1 < m) : m ∈ Set.range b := by
  by_contra hmiss
  obtain ⟨N, hN⟩ := eventually_gt m
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  let L := m + 1
  have hL_pos : 0 < L := by omega
  have hL_lt : m < 2 ^ L := lt_of_lt_of_le (by dsimp [L]; omega) Nat.lt_two_pow_self.le
  let x := m * 2 ^ L * (B + 1)
  have hx_pos : 0 < x :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos L)) (by omega)
  have hx_even : 2 ∣ x := by
    have h2L : 2 ∣ (2 : ℕ) ^ L := by
      simpa only [pow_one] using pow_dvd_pow (2 : ℕ) hL_pos
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2L m) (B + 1)
  obtain ⟨k, hk⟩ := all_evens hx_pos hx_even
  have hx_gt : B < x := by
    have hmul : 4 ≤ m * 2 ^ L := by
      have hm2 : 2 ≤ m := hm
      have hpow2 : 2 ≤ 2 ^ L := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hL_pos
      exact Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul hm2 hpow2)
    have h1 : B + 1 ≤ x := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.two_pow_pos L))
    omega
  have hNk : N ≤ k := by
    by_contra! hlt
    have hmem : x ∈ terms N := hk ▸ mem_terms.mpr (Or.inr ⟨k, hlt.le, rfl⟩)
    exact (not_le_of_gt hx_gt) (hB _ hmem)
  have hle : b (k + 1) ≤ m := by
    apply candidate_le (by omega) hmiss
    · rw [hk]
      exact not_coprime_of_dvd hm dvd_rfl (dvd_mul_of_dvd_left (dvd_mul_right m _) _)
    · rw [hk]
      exact land_eq_zero_of_lt_of_dvd hL_lt (dvd_mul_of_dvd_left (dvd_mul_left (2 ^ L) m) _)
  exact (not_le_of_gt (hN k hNk)) hle

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private lemma b_read (k d : ℕ) : (terms (k + d)).reverse.getD (k + 1) 0 = b k := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
    rw [show k + 2 - 1 - (k + 1) = 0 by omega]
    exact List.headD_eq_getD.symm
  | succ d ih =>
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · simp [terms_length]

private lemma a_one : a 1 = 1 := by
  simp [a, terms, List.reverse_cons]

private lemma a_add_two (k : ℕ) : a (k + 2) = b k := by
  simpa [a, show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega] using b_read k 2

end OMA.P_oeis_a352763

open OMA.S_oeis_a352763 OMA.P_oeis_a352763 in
theorem OMA.solution : type_of% @OMA.S_oeis_a352763.main := by
  have cases_index : ∀ n : ℕ, 1 ≤ n → n = 1 ∨ ∃ k, n = k + 2 := by
    intro n hn
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ a n
    rcases cases_index n hn with rfl | ⟨k, rfl⟩
    · rw [a_one]
    · rw [a_add_two]; exact (b_gt_one k).le
  · intro n hn j hj h
    rcases cases_index n hn with rfl | ⟨k, rfl⟩ <;>
      rcases cases_index j hj with rfl | ⟨l, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at h
      have := b_gt_one l
      omega
    · rw [a_add_two, a_one] at h
      have := b_gt_one k
      omega
    · rw [a_add_two, a_add_two] at h
      rw [b_inj h]
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · exact ⟨1, (show 1 ≤ (1 : ℕ) from le_rfl), a_one.trans h.symm⟩
    · obtain ⟨k, hk⟩ := b_surj (m := m) (by omega)
      exact ⟨k + 2, by change 1 ≤ k + 2; omega, (a_add_two k).trans hk⟩
