import OMAStatements.S_oeis_a372143

namespace BitTreeProof

open OMA.S_oeis_a372143

theorem and_ne_zero_of_bit {x y i : ℕ} (hx : x.testBit i = true) (hy : y.testBit i = true) :
    x &&& y ≠ 0 := by
  intro h
  have h2 : (x &&& y).testBit i = true := by
    rw [Nat.testBit_and, hx, hy]
    rfl
  rw [h] at h2
  simp at h2

theorem bit_of_and_ne_zero {x y : ℕ} (h : x &&& y ≠ 0) :
    ∃ i, x.testBit i = true ∧ y.testBit i = true := by
  obtain ⟨i, hi, _⟩ := Nat.exists_most_significant_bit h
  rw [Nat.testBit_and] at hi
  have h2 := Bool.and_eq_true _ _ ▸ hi
  exact ⟨i, h2.1, h2.2⟩

theorem exists_lowbit (P : ℕ) (hP : P ≠ 0) :
    ∃ c, P.testBit c = true ∧ ∀ j, j < c → P.testBit j = false := by
  classical
  have hex : ∃ i, P.testBit i = true := by
    obtain ⟨i, hi, _⟩ := Nat.exists_most_significant_bit hP
    exact ⟨i, hi⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have := Nat.find_min hex hj
  simpa using this

def SE (n : ℕ) : Set ℕ := {x : ℕ | (∀ i : Fin n, a i ≠ x) ∧ x &&& a (n / 2) ≠ 0}

def SO (n : ℕ) : Set ℕ :=
  {x : ℕ | (∀ i : Fin n, a i ≠ x) ∧ x &&& a (n / 2) &&& a (n - 1) ≠ 0}

theorem a_small (n : ℕ) (h : n ≤ 1) : a n = n := by
  rw [a]
  rw [dif_pos h]

theorem a_even (n : ℕ) (h : 2 ≤ n) (he : n % 2 = 0) : a n = sInf (SE n) := by
  rw [a]
  rw [dif_neg (by omega), if_pos he]
  rfl

theorem a_odd (n : ℕ) (h : 2 ≤ n) (ho : n % 2 = 1) : a n = sInf (SO n) := by
  rw [a]
  rw [dif_neg (by omega), if_neg (by omega)]
  rfl

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

/-- A number with bits `i` and `M + 1` set; it exceeds `M`. -/
theorem big_bit (i M : ℕ) : M < 2 ^ i ||| 2 ^ (M + 1) := by
  have hb : (2 ^ i ||| 2 ^ (M + 1)).testBit (M + 1) = true := by
    rw [Nat.testBit_or, Nat.testBit_two_pow_self]
    simp
  have h1 := Nat.ge_two_pow_of_testBit hb
  have h2 : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
  omega

theorem big_bit_i (i M : ℕ) : (2 ^ i ||| 2 ^ (M + 1)).testBit i = true := by
  rw [Nat.testBit_or, Nat.testBit_two_pow_self]
  rfl

theorem basic : ∀ n, 1 ≤ n → a n ≠ 0 ∧ (2 ≤ n → n % 2 = 0 → a n ∈ SE n) ∧
    (2 ≤ n → n % 2 = 1 → a n ∈ SO n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      subst h1
      refine ⟨?_, fun h2 => by omega, fun h2 => by omega⟩
      rw [a_small 1 (le_refl _)]
      norm_num
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · have hp := (ih (n / 2) (by omega) (by omega)).1
        obtain ⟨i, hi, _⟩ := Nat.exists_most_significant_bit hp
        have hne : (SE n).Nonempty := by
          refine ⟨2 ^ i ||| 2 ^ ((∑ t ∈ Finset.range n, a t) + 1), ?_, ?_⟩
          · intro j hj
            have h1 := le_sum n j j.isLt
            have h2 := big_bit i (∑ t ∈ Finset.range n, a t)
            omega
          · exact and_ne_zero_of_bit (big_bit_i i _) hi
        have hmem : a n ∈ SE n := by
          rw [a_even n h he]
          exact Nat.sInf_mem hne
        refine ⟨?_, fun _ _ => hmem, fun _ ho => by omega⟩
        intro h0
        have h3 := hmem.2
        rw [h0] at h3
        simp at h3
      · have hsib := (ih (n - 1) (by omega) (by omega)).2.1 (by omega) (by omega)
        have hcom : a (n - 1) &&& a ((n - 1) / 2) ≠ 0 := hsib.2
        have e : (n - 1) / 2 = n / 2 := by omega
        rw [e] at hcom
        obtain ⟨i, hi1, hi2⟩ := bit_of_and_ne_zero hcom
        have hne : (SO n).Nonempty := by
          refine ⟨2 ^ i ||| 2 ^ ((∑ t ∈ Finset.range n, a t) + 1), ?_, ?_⟩
          · intro j hj
            have h1 := le_sum n j j.isLt
            have h2 := big_bit i (∑ t ∈ Finset.range n, a t)
            omega
          · apply and_ne_zero_of_bit (i := i) _ hi1
            rw [Nat.testBit_and, big_bit_i, hi2]
            rfl
        have hmem : a n ∈ SO n := by
          rw [a_odd n h ho]
          exact Nat.sInf_mem hne
        refine ⟨?_, fun _ he => by omega, fun _ _ => hmem⟩
        intro h0
        have h3 := hmem.2
        rw [h0] at h3
        simp at h3

theorem a_ne_zero (n : ℕ) (hn : 1 ≤ n) : a n ≠ 0 := (basic n hn).1

theorem a_ne {i n : ℕ} (h : i < n) : a i ≠ a n := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hn : n = 1 := by omega
    have hi : i = 0 := by omega
    subst hn hi
    rw [a_small 0 (by norm_num), a_small 1 (le_refl _)]
    norm_num
  · rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · exact ((basic n (by omega)).2.1 h2 he).1 ⟨i, h⟩
    · exact ((basic n (by omega)).2.2 h2 ho).1 ⟨i, h⟩

theorem a_inj : Function.Injective a := by
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne h1 h
  · exact a_ne h1 h.symm

theorem a_even_mem (k : ℕ) (hk : 1 ≤ k) : a (2 * k) &&& a k ≠ 0 := by
  have h := ((basic (2 * k) (by omega)).2.1 (by omega) (by omega)).2
  have e : 2 * k / 2 = k := by omega
  rw [e] at h
  exact h

theorem a_even_min (k x : ℕ) (hk : 1 ≤ k) (hnew : ∀ i, i < 2 * k → a i ≠ x)
    (hx : x &&& a k ≠ 0) : a (2 * k) ≤ x := by
  rw [a_even (2 * k) (by omega) (by omega)]
  apply Nat.sInf_le
  refine ⟨fun i => hnew i i.isLt, ?_⟩
  have e : 2 * k / 2 = k := by omega
  rw [e]
  exact hx

/-- If bit `b` occurs in infinitely many terms, every number having bit `b` occurs. -/
theorem claim1 (b : ℕ) (hrec : ∀ N, ∃ n, N ≤ n ∧ (a n).testBit b = true) (m : ℕ)
    (hm : m.testBit b = true) : ∃ n, a n = m := by
  by_contra hcon
  push Not at hcon
  have hS : {n | 1 ≤ n ∧ (a n).testBit b = true}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hd⟩ := hrec (B + 1)
    have := hB (show n ∈ {n | 1 ≤ n ∧ (a n).testBit b = true} from ⟨by omega, hd⟩)
    omega
  have hinj : Set.InjOn (fun n => a (2 * n)) {n | 1 ≤ n ∧ (a n).testBit b = true} := by
    intro i _ j _ hij
    have := a_inj hij
    omega
  apply hS.image hinj
  apply (Set.finite_Iio m).subset
  rintro y ⟨n, ⟨hn1, hbit⟩, rfl⟩
  have h1 := a_even_min n m hn1 (fun i _ => hcon i) (and_ne_zero_of_bit hm hbit)
  have h2 := hcon (2 * n)
  show a (2 * n) < m
  omega

theorem bit_c_succ (c : ℕ) (hc : 1 ≤ c) : (2 ^ c + 1).testBit c = true := by
  rw [Nat.testBit_two_pow_add_eq]
  have h : (2 ^ 0).testBit c = false := Nat.testBit_two_pow_of_ne (by omega)
  rw [pow_zero] at h
  rw [h]
  rfl

theorem bit_zero_succ (c : ℕ) (hc : 1 ≤ c) : (2 ^ c + 1).testBit 0 = true := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [Nat.testBit_zero, pow_succ]
  exact decide_eq_true (by omega)

/-- If `2^c + 1` never occurs and `c ≥ 1` is the lowest bit of `a n`, then `a (2n) = 2^c`. -/
theorem keyL (n : ℕ) (hn : 1 ≤ n) (c : ℕ) (hc1 : 1 ≤ c) (hc : (a n).testBit c = true)
    (hlow : ∀ j, j < c → (a n).testBit j = false) (hnever : ∀ j, a j ≠ 2 ^ c + 1) :
    a (2 * n) = 2 ^ c := by
  have hle : a (2 * n) ≤ 2 ^ c + 1 :=
    a_even_min n (2 ^ c + 1) hn (fun i _ => hnever i) (and_ne_zero_of_bit (bit_c_succ c hc1) hc)
  have hge : 2 ^ c ≤ a (2 * n) := by
    obtain ⟨i, hi1, hi2⟩ := bit_of_and_ne_zero (a_even_mem n hn)
    have hic : c ≤ i := by
      by_contra hlt
      have := hlow i (by omega)
      rw [this] at hi2
      exact absurd hi2 (by simp)
    have h1 := Nat.ge_two_pow_of_testBit hi1
    have h2 : 2 ^ c ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hic
    omega
  have hne := hnever (2 * n)
  omega

/-- For every term with lowest bit `c ≥ 1`, the number `2^c + 1` occurs. -/
theorem key (n : ℕ) (hn : 1 ≤ n) (c : ℕ) (hc1 : 1 ≤ c) (hc : (a n).testBit c = true)
    (hlow : ∀ j, j < c → (a n).testBit j = false) : ∃ j, a j = 2 ^ c + 1 := by
  by_contra hcon
  push Not at hcon
  have h1 := keyL n hn c hc1 hc hlow hcon
  have h2 := keyL (2 * n) (by omega) c hc1 (by rw [h1]; exact Nat.testBit_two_pow_self)
    (by
      intro j hj
      rw [h1]
      exact Nat.testBit_two_pow_of_ne (by omega)) hcon
  have := a_inj (h1.trans h2.symm)
  omega

/-- Some bit occurs in infinitely many terms. -/
theorem exists_rec : ∃ b, ∀ N, ∃ n, N ≤ n ∧ (a n).testBit b = true := by
  by_contra hcon
  push Not at hcon
  choose B hB using hcon
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ t ∈ Finset.range (B 0), a t := ⟨_, rfl⟩
  have hlow_le : ∀ n, 1 ≤ n → ∀ c, (a n).testBit c = true →
      (∀ j, j < c → (a n).testBit j = false) → c ≤ E := by
    intro n hn c hc hlow
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · omega
    · obtain ⟨j, hj⟩ := key n hn c h0 hc hlow
      have hodd : (a j).testBit 0 = true := by
        rw [hj]
        exact bit_zero_succ c h0
      have hjlt : j < B 0 := by
        by_contra hc2
        exact hB 0 j (by omega) hodd
      have h1 := le_sum (B 0) j hjlt
      have h2 : c < 2 ^ c := Nat.lt_two_pow_self
      omega
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + ∑ b ∈ Finset.range (E + 1), B b := ⟨_, rfl⟩
  obtain ⟨c, hc, hlow⟩ := exists_lowbit (a N) (a_ne_zero N (by omega))
  have hcE := hlow_le N (by omega) c hc hlow
  have hBc : B c ≤ ∑ b ∈ Finset.range (E + 1), B b :=
    Finset.single_le_sum (f := fun b => B b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  exact hB c N (by omega) hc

theorem rec_all (b : ℕ) : ∀ N, ∃ n, N ≤ n ∧ (a n).testBit b = true := by
  obtain ⟨j, hj⟩ := exists_rec
  intro N
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ t ∈ Finset.range N, a t := ⟨_, rfl⟩
  have hbj : (2 ^ j ||| (2 ^ b ||| 2 ^ (M + 1))).testBit j = true := by
    rw [Nat.testBit_or, Nat.testBit_two_pow_self]
    rfl
  have hbb : (2 ^ j ||| (2 ^ b ||| 2 ^ (M + 1))).testBit b = true := by
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self]
    simp
  have hbM : (2 ^ j ||| (2 ^ b ||| 2 ^ (M + 1))).testBit (M + 1) = true := by
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self]
    simp
  obtain ⟨n, hn⟩ := claim1 j hj _ hbj
  refine ⟨n, ?_, ?_⟩
  · by_contra hlt
    have h1 := le_sum N n (by omega)
    have h2 := Nat.ge_two_pow_of_testBit hbM
    have h3 : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
    omega
  · rw [hn]
    exact hbb

theorem surj (m : ℕ) : ∃ n, a n = m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · exact ⟨0, by rw [a_small 0 (by norm_num), h0]⟩
  · obtain ⟨b, hb, _⟩ := Nat.exists_most_significant_bit (Nat.pos_iff_ne_zero.1 h0)
    exact claim1 b (rec_all b) m hb

end BitTreeProof

theorem OMA.solution : type_of% @OMA.S_oeis_a372143.main :=
  ⟨BitTreeProof.surj, BitTreeProof.a_inj⟩
