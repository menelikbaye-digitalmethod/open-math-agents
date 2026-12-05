import OMAReductions.R_oeis_a363011_R1

-- Step oeis-a363011.R1.H2: hypothesis H2 of reduction oeis-a363011.R1
-- Credit: @sonyafarmer54-art
-- H2 := for the lexicographically earliest valid sequence a and the set T of A362815: if the first n
-- terms of a lie in T, and x is a member of T that does not occur among them, then a n ≤ x.
--
-- Proof. Extend the prefix a 0, ..., a (n-1), x to a sequence c by c j = B * 3 ^ j for j > n, where B
-- exceeds x and every prefix term. Each of these later terms is more than twice every earlier term, so
-- three terms at indices in arithmetic progression ending at such an index are never in arithmetic
-- progression. Hence a progression of length at least 3 in c ends at an index at most n. If it ends
-- before n it is a progression of a and the validity of a applies. If it ends at n, its common
-- difference is not zero because x is unused. If the difference is positive, the membership rule for
-- x bounds the length by the first (smallest) term. If it is negative, the membership rule for the
-- first term bounds the length by x, the smallest term. Progressions of length at most 2 only need all
-- terms to be at least 2. So c is valid, and minimality of a gives a n ≤ c n = x.

open OMA.S_oeis_a363011

/-- Every member of the set is at least 2. -/
theorem OMA.two_le' {T : Set ℕ} (hT : IsA362815 T) {x : ℕ} (hx : x ∈ T) : 2 ≤ x := by
  rcases (hT x).mp hx with h | ⟨h, _⟩ <;> omega

/-- A prefix of a valid sequence with all terms in the set, followed by an unused member of the set,
extends to a valid sequence. The extension continues with the values `B * 3 ^ j`, each larger than
twice every earlier term, so that no progression of length three or more reaches past index `n`. -/
theorem OMA.ext_valid (a : ℕ → ℕ) (ha : Valid a) (T : Set ℕ) (hT : IsA362815 T) (n x : ℕ)
    (hpre : ∀ i < n, a i ∈ T) (hx : x ∈ T) (hun : ∀ i < n, a i ≠ x) :
    ∃ c : ℕ → ℕ, Valid c ∧ (∀ i < n, c i = a i) ∧ c n = x := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = x + (∑ i ∈ Finset.range n, a i) + 1 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℕ,
      c = fun j => if j < n then a j else if j = n then x else B * 3 ^ j := ⟨_, rfl⟩
  have c_lt : ∀ j, j < n → c j = a j := by
    intro j hj
    rw [hcdef]
    simp only [if_pos hj]
  have c_n : c n = x := by
    rw [hcdef]
    simp only [lt_irrefl, if_false, if_true]
  have c_gt : ∀ j, n < j → c j = B * 3 ^ j := by
    intro j hj
    rw [hcdef]
    simp only [if_neg (not_lt.mpr hj.le), if_neg (ne_of_gt hj)]
  have hx2 : 2 ≤ x := OMA.two_le' hT hx
  have a_le : ∀ j, j < n → a j ≤ ∑ i ∈ Finset.range n, a i := fun j hj =>
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  have c_small : ∀ j, j ≤ n → c j < B := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · rw [c_lt j h]
      have := a_le j h
      omega
    · rw [h, c_n]
      omega
  have c_two : ∀ j, 2 ≤ c j := by
    intro j
    rcases lt_trichotomy j n with h | h | h
    · rw [c_lt j h]
      exact OMA.two_le' hT (hpre j h)
    · rw [h, c_n]
      exact hx2
    · rw [c_gt j h]
      have h3 : 0 < 3 ^ j := Nat.pos_of_ne_zero (pow_ne_zero j (by norm_num))
      calc 2 ≤ B * 1 := by omega
        _ ≤ B * 3 ^ j := Nat.mul_le_mul_left B h3
  have c_big : ∀ j, n < j → ∀ k, k < j → 2 * c k < c j := by
    intro j hj k hk
    rw [c_gt j hj]
    rcases Nat.lt_or_ge n k with h | h
    · rw [c_gt k h]
      have hpow : 3 ^ k * 3 ≤ 3 ^ j := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by norm_num) hk
      have hk3 : 0 < 3 ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by norm_num))
      have hpos : 0 < B * 3 ^ k := Nat.mul_pos (by omega) hk3
      have e : B * (3 ^ k * 3) = 3 * (B * 3 ^ k) := by ring
      calc 2 * (B * 3 ^ k) < B * (3 ^ k * 3) := by rw [e]; omega
        _ ≤ B * 3 ^ j := Nat.mul_le_mul_left B hpow
    · have h1 := c_small k h
      have hj1 : 3 ^ 1 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_one] at hj1
      calc 2 * c k < B * 3 := by omega
        _ ≤ B * 3 ^ j := Nat.mul_le_mul_left B hj1
  have hc : Valid c := by
    refine ⟨fun m => le_trans (by norm_num) (c_two m), ?_⟩
    intro i d L hd hprog t ht
    rcases Nat.lt_or_ge L 3 with hL | hL
    · exact le_trans (by omega) (c_two _)
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 3 := ⟨L - 3, by omega⟩
    -- the progression cannot end past index n
    have hlast : i + (L' + 2) * d ≤ n := by
      by_contra hcon
      rw [not_le] at hcon
      have e2 := hprog (L' + 2) (by omega)
      have e1 := hprog (L' + 1) (by omega)
      have e0 := hprog L' (by omega)
      push_cast at e2 e1 e0
      have hstep : (L' + 2) * d = (L' + 1) * d + d := by ring
      have hlt : i + (L' + 1) * d < i + (L' + 2) * d := by omega
      have hbig := c_big _ hcon _ hlt
      have hbig' : (2 : ℤ) * c (i + (L' + 1) * d) < c (i + (L' + 2) * d) := by exact_mod_cast hbig
      have hq : (0 : ℤ) ≤ c (i + L' * d) := Int.natCast_nonneg _
      have hlin : (c (i + (L' + 2) * d) : ℤ) = 2 * c (i + (L' + 1) * d) - c (i + L' * d) := by
        linear_combination e2 - 2 * e1 + e0
      linarith
    have hidx' : ∀ s, s < L' + 2 → i + s * d < n := by
      intro s hs
      have h1 := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hs)
      rw [Nat.succ_mul] at h1
      omega
    rcases Nat.lt_or_eq_of_le hlast with hB1 | hB2
    · -- the progression lies strictly before n, so it is a progression of a
      have hall : ∀ s, s < L' + 3 → i + s * d < n := fun s hs =>
        lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : s ≤ L' + 2)) i) hB1
      have hid : i + d < n := by simpa using hall 1 (by omega)
      have hi : i < n := by simpa using hall 0 (by omega)
      have hproga : ∀ s < L' + 3, (a (i + s * d) : ℤ) = a i + s * ((a (i + d) : ℤ) - a i) := by
        intro s hs
        have := hprog s hs
        rwa [c_lt _ (hall s hs), c_lt _ hi, c_lt _ hid] at this
      have := ha.2 i d (L' + 3) hd hproga t ht
      rwa [← c_lt _ (hall t ht)] at this
    · -- the progression ends exactly at n, where the value is x
      have hi : i < n := by simpa using hidx' 0 (by omega)
      have hid : i + d < n := by simpa using hidx' 1 (by omega)
      have ex : c (i + (L' + 2) * d) = x := by rw [hB2, c_n]
      have hcT : ∀ s, s ≤ L' + 2 → c (i + s * d) ∈ T := by
        intro s hs
        rcases Nat.lt_or_eq_of_le hs with h | h
        · rw [c_lt _ (hidx' s h)]
          exact hpre _ (hidx' s h)
        · rw [h, ex]
          exact hx
      have ai2 : 2 ≤ a i := OMA.two_le' hT (hpre i hi)
      have hprog' : ∀ s < L' + 3, (c (i + s * d) : ℤ) = a i + s * ((a (i + d) : ℤ) - a i) := by
        intro s hs
        have := hprog s hs
        rwa [c_lt _ hi, c_lt _ hid] at this
      rcases lt_trichotomy (a i) (a (i + d)) with hlt | heq | hgt
      · -- increasing towards x: use the membership rule for x
        obtain ⟨e, he, epos⟩ : ∃ e, a (i + d) = a i + e ∧ 0 < e :=
          ⟨a (i + d) - a i, by omega, by omega⟩
        have hnat : ∀ s < L' + 3, c (i + s * d) = a i + s * e := by
          intro s hs
          have := hprog' s hs
          have he' : (a (i + d) : ℤ) = a i + e := by exact_mod_cast he
          have h2 : (c (i + s * d) : ℤ) = ((a i + s * e : ℕ) : ℤ) := by
            push_cast
            linear_combination this + (s : ℤ) * he'
          exact_mod_cast h2
        have hxe : x = a i + (L' + 2) * e := by
          rw [← ex]
          exact hnat _ (by omega)
        have hprod : 0 < (L' + 2) * e := Nat.mul_pos (by omega) epos
        rcases (hT x).mp hx with h2 | ⟨h3, rule⟩
        · omega
        · have hr := rule e (L' + 3) epos (by omega) (by
            show (L' + 3 - 1) * e < x
            rw [show L' + 3 - 1 = L' + 2 by omega, hxe]
            omega) (by
            intro s hs1 hs2
            have hsplit : (L' + 2) * e = (L' + 2 - s) * e + s * e := by
              rw [← Nat.add_mul]
              congr 1
              omega
            have hval : x - s * e = a i + (L' + 2 - s) * e := by omega
            rw [hval, ← hnat (L' + 2 - s) (by omega)]
            exact hcT _ (by omega))
          rw [show L' + 3 - 1 = L' + 2 by omega] at hr
          rw [hnat t ht]
          omega
      · -- constant: x would already occur in the prefix
        exfalso
        have := hprog' (L' + 2) (by omega)
        rw [ex, ← heq] at this
        have h2 : (x : ℤ) = (a i : ℤ) := by linear_combination this
        exact hun i hi (by exact_mod_cast h2.symm)
      · -- decreasing towards x: use the membership rule for the first term
        obtain ⟨e, he, epos⟩ : ∃ e, a i = a (i + d) + e ∧ 0 < e :=
          ⟨a i - a (i + d), by omega, by omega⟩
        have hnat : ∀ s < L' + 3, c (i + s * d) + s * e = a i := by
          intro s hs
          have := hprog' s hs
          have he' : (a i : ℤ) = a (i + d) + e := by exact_mod_cast he
          have h2 : ((c (i + s * d) + s * e : ℕ) : ℤ) = (a i : ℤ) := by
            push_cast
            linear_combination this - (s : ℤ) * he'
          exact_mod_cast h2
        have hxe : x + (L' + 2) * e = a i := by
          rw [← ex]
          exact hnat _ (by omega)
        have hprod : 0 < (L' + 2) * e := Nat.mul_pos (by omega) epos
        rcases (hT (a i)).mp (hpre i hi) with h2 | ⟨h3, rule⟩
        · omega
        · have hr := rule e (L' + 3) epos (by omega) (by
            show (L' + 3 - 1) * e < a i
            rw [show L' + 3 - 1 = L' + 2 by omega]
            omega) (by
            intro s hs1 hs2
            have hval : a i - s * e = c (i + s * d) := by
              have := hnat s hs2
              omega
            rw [hval]
            exact hcT _ (by omega))
          rw [show L' + 3 - 1 = L' + 2 by omega] at hr
          have hte : t * e ≤ (L' + 2) * e := Nat.mul_le_mul_right e (by omega)
          have := hnat t ht
          omega
  exact ⟨c, hc, c_lt, c_n⟩

theorem OMA.solution : OMA.R_oeis_a363011_R1.H2 := by
  unfold OMA.R_oeis_a363011_R1.H2
  intro a ha T hT n x hpre hx hun
  obtain ⟨c, hc, hca, hcn⟩ := OMA.ext_valid a ha.1 T hT n x hpre hx hun
  have h := ha.2 c hc n hca
  rwa [hcn] at h
