import OMAStatements.S_oeis_a268132

namespace OMA.S_oeis_a268132

private theorem square_factor_even {n : ℕ} (h : IsSquare n) (p : ℕ) :
    n.factorization p % 2 = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [← pow_two, Nat.factorization_pow]
  simp [Finsupp.smul_apply, smul_eq_mul]

private theorem square_ratios {x y : ℕ} (hx : IsSquare x) (hy : IsSquare y)
    (hy0 : 0 < y) : x ≠ 2*y ∧ x ≠ 3*y ∧ 2*x ≠ 3*y := by
  have hf2 := Nat.prime_two.factorization
  have hf3 := Nat.prime_three.factorization
  have f2 (z : ℕ) (hz : z ≠ 0) :
      (2*z).factorization 2 = 1 + z.factorization 2 := by
    rw [Nat.factorization_mul (by decide) hz, Finsupp.add_apply, hf2]
    simp
  have f3 (z : ℕ) (hz : z ≠ 0) :
      (3*z).factorization 3 = 1 + z.factorization 3 := by
    rw [Nat.factorization_mul (by decide) hz, Finsupp.add_apply, hf3]
    simp
  have f32 : (3*y).factorization 2 = y.factorization 2 := by
    rw [Nat.factorization_mul (by decide) hy0.ne', Finsupp.add_apply, hf3]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := square_factor_even hx 2
    rw [h, f2 y hy0.ne'] at h1
    have h2 := square_factor_even hy 2
    omega
  · intro h
    have h1 := square_factor_even hx 3
    rw [h, f3 y hy0.ne'] at h1
    have h2 := square_factor_even hy 3
    omega
  · intro h
    have h1 := congrArg (fun n : ℕ => n.factorization 2) h
    change (2*x).factorization 2 = (3*y).factorization 2 at h1
    rw [f2 x (by omega), f32] at h1
    have h2 := square_factor_even hx 2
    have h3 := square_factor_even hy 2
    omega

private theorem square_gap {s : ℕ} (hs : IsSquare s) (h : 1 < s) :
    ¬ IsSquare (s-1) := by
  rintro ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hs
  have huv : v < u := by
    by_contra! hn
    have := Nat.mul_le_mul hn hn
    omega
  have hmul := Nat.mul_le_mul (show v+1 ≤ u by omega) (show v+1 ≤ u by omega)
  have he : s = v*v + 1 := by omega
  have hvp : 0 < v := by
    by_contra! hn
    have : v = 0 := by omega
    simp [this] at he
    omega
  nlinarith

private theorem third_not_square {s : ℕ} (hs : 0 < s) :
    ¬ IsSquare (3*s-1) := by
  rintro ⟨r, hr⟩
  have hm : (3*s-1) % 3 = 2 := by omega
  rw [hr, Nat.mul_mod] at hm
  have hb : r % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases r % 3 <;> simp_all

private noncomputable def mex (l : List ℕ) : ℕ := sInf {m | 0 < m ∧ m ∉ l}

private theorem mex_spec (l : List ℕ) :
    0 < mex l ∧ mex l ∉ l ∧ ∀ m, 0 < m → m < mex l → m ∈ l := by
  have h : (mex l) ∈ {m | 0 < m ∧ m ∉ l} := by
    apply Nat.sInf_mem
    exact ⟨l.sum + 1, by omega, fun hm => by have := List.le_sum_of_mem hm; omega⟩
  refine ⟨h.1, h.2, fun m hp hm => ?_⟩
  by_contra hn
  have := Nat.sInf_le (s := {m | 0 < m ∧ m ∉ l}) (m := m) ⟨hp, hn⟩
  exact (not_le_of_gt hm) this

private theorem terms_nonempty (k : ℕ) : terms k ≠ [] := by
  cases k <;> simp [terms]

-- A block starts with the least unused positive integer and includes the sums
-- it triggers. Treat the initial singleton as a block with starting value 1.
-- At the end of a block starting at b, all positive numbers through b
-- have appeared, and every larger entry came from an earlier square start.
private structure Boundary (k b : ℕ) : Prop where
  pos : 0 < b
  nodup : (terms k).Nodup
  positive : ∀ m ∈ terms k, 0 < m
  covered : ∀ m, 0 < m → m ≤ b → m ∈ terms k
  extra : ∀ m ∈ terms k, b < m →
    ∃ t, 0 < t ∧ t ≤ b ∧ IsSquare t ∧ (m = 2*t-1 ∨ m = 3*t-1)
  ready : ¬ (IsSquare ((terms k).headD 0) ∧ 1 < (terms k).length)
  head : (terms k).headD 0 = b ∨ IsSquare b

private theorem boundary_zero : Boundary 0 1 where
  pos := by decide
  nodup := by simp [terms]
  positive := by simp [terms]
  covered := by intro m hp hm; simp [terms]; omega
  extra := by simp [terms]
  ready := by simp [terms]
  head := by simp [terms]

private theorem boundary_step {k b : ℕ} (hb : Boundary k b) :
    ∃ j c, k < j ∧ b < c ∧ Boundary j c := by
  let l := terms k
  let s := mex l
  obtain ⟨hs, hnew, hbelow⟩ := mex_spec l
  have hbs : b < s := by
    by_contra! h
    exact hnew (hb.covered s hs h)
  have hs1 : 1 < s := by have := hb.pos; omega
  have e1 : terms (k+1) = s :: l := by
    rw [terms, next, if_neg hb.ready]
    rfl
  have hc : ∀ m, 0 < m → m ≤ s → m ∈ s :: l := by
    intro m hp hm
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · exact List.mem_cons_of_mem _ (hbelow m hp hm)
  have he : ∀ m ∈ s :: l, s < m →
      ∃ t, 0 < t ∧ t ≤ s ∧ IsSquare t ∧ (m = 2*t-1 ∨ m = 3*t-1) := by
    intro m hm hsm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    obtain ⟨t, ht, htb, hsq, heq⟩ := hb.extra m hm (by omega)
    exact ⟨t, ht, by omega, hsq, heq⟩
  have hn : (s :: l).Nodup := List.nodup_cons.mpr ⟨hnew, hb.nodup⟩
  have hp : ∀ m ∈ s :: l, 0 < m := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hs
    · exact hb.positive m hm
  by_cases hsq : IsSquare s
  · -- The predecessor of a square cannot be one of the inserted sums.
    have hb1 : b = s-1 := by
      by_contra h
      have hm := hbelow (s-1) (by omega) (by omega)
      obtain ⟨t, ht, _, htsq, heq⟩ := hb.extra _ hm (by omega)
      obtain ⟨h2, h3, _⟩ := square_ratios hsq htsq ht
      rcases heq with heq | heq <;> omega
    have hhead : l.headD 0 = b := hb.head.resolve_right (hb1 ▸ square_gap hsq hs1)
    let u := 2*s-1
    let v := 3*s-1
    have hu : s < u := by dsimp [u]; omega
    have hv : u < v := by dsimp [u, v]; omega
    -- Each kind of sum is strictly increasing in its square start. The
    -- two kinds also have disjoint values by the square ratio lemma.
    have hnu : u ∉ l := by
      intro hm
      obtain ⟨t, ht, htb, htsq, heq⟩ := hb.extra u hm (by omega)
      have h23 := (square_ratios hsq htsq ht).2.2
      dsimp [u] at heq
      rcases heq with heq | heq <;> omega
    have hnv : v ∉ l := by
      intro hm
      obtain ⟨t, ht, htb, htsq, heq⟩ := hb.extra v hm (by omega)
      have h23 := (square_ratios htsq hsq hs).2.2
      dsimp [v] at heq
      rcases heq with heq | heq <;> omega
    have e2 : terms (k+1+1) = u :: s :: l := by
      have hlen : 1 < (s :: l).length := by
        have hne : l ≠ [] := terms_nonempty k
        have hl := List.length_pos_iff.mpr hne
        simpa using Nat.succ_lt_succ hl
      rw [terms, e1, next, if_pos ⟨by simpa using hsq, hlen⟩]
      have hget : (s :: l).getD 1 0 = l.headD 0 := by cases l <;> rfl
      rw [hget]
      change (s + l.headD 0) :: s :: l = _
      rw [hhead, hb1]
      congr 1
      dsimp [u]
      omega
    have bu : (u :: s :: l).Nodup := by
      exact List.nodup_cons.mpr ⟨by simp [hnu, ne_of_gt hu], hn⟩
    have pu : ∀ m ∈ u :: s :: l, 0 < m := by
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · exact hp m hm
    have eu : ∀ m ∈ u :: s :: l, s < m →
        ∃ t, 0 < t ∧ t ≤ s ∧ IsSquare t ∧ (m = 2*t-1 ∨ m = 3*t-1) := by
      intro m hm hsm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨s, hs, le_rfl, hsq, Or.inl rfl⟩
      · exact he m hm hsm
    by_cases husq : IsSquare u
    · have e3 : terms (k+1+1+1) = v :: u :: s :: l := by
        rw [terms, e2, next, if_pos ⟨by simpa using husq, by simp⟩]
        change (u + s) :: u :: s :: l = _
        congr 1
        dsimp [u, v]
        omega
      refine ⟨k+1+1+1, s, by omega, hbs, ?_⟩
      constructor
      · exact hs
      · rw [e3]
        exact List.nodup_cons.mpr ⟨by simp [hnv, ne_of_gt hv, show v ≠ s by omega], bu⟩
      · rw [e3]
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact pu m hm
      · rw [e3]
        exact fun m hm hms => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hc m hm hms))
      · rw [e3]
        intro m hm hms
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨s, hs, le_rfl, hsq, Or.inr rfl⟩
        · exact eu m hm hms
      · rw [e3]
        exact fun h => third_not_square hs h.1
      · exact Or.inr hsq
    · refine ⟨k+1+1, s, by omega, hbs, hs, e2 ▸ bu, ?_, ?_, e2 ▸ eu, ?_, Or.inr hsq⟩
      · exact e2 ▸ pu
      · rw [e2]
        exact fun m hm hms => List.mem_cons_of_mem _ (hc m hm hms)
      · rw [e2]
        exact fun h => husq h.1
  · refine ⟨k+1, s, by omega, hbs, hs, e1 ▸ hn, e1 ▸ hp, e1 ▸ hc, e1 ▸ he, ?_, ?_⟩
    · rw [e1]
      exact fun h => hsq h.1
    · rw [e1]
      exact Or.inl rfl

private theorem boundary_cofinal (n : ℕ) :
    ∃ k b, n ≤ k ∧ n ≤ b ∧ Boundary k b := by
  induction n with
  | zero => exact ⟨0, 1, by omega, by omega, boundary_zero⟩
  | succ n ih =>
    obtain ⟨k, b, hk, hb, h⟩ := ih
    obtain ⟨j, c, hj, hc, H⟩ := boundary_step h
    exact ⟨j, c, by omega, by omega, H⟩

private theorem terms_properties {i j : ℕ} (h : i ≤ j)
    (hn : (terms j).Nodup) (hp : ∀ m ∈ terms j, 0 < m) :
    (terms i).Nodup ∧ ∀ m ∈ terms i, 0 < m := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simpa [this] using And.intro hn hp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      exact ⟨hn, hp⟩
    · rw [terms] at hn hp
      exact ih (by omega) (List.nodup_cons.mp hn).2
        (fun m hm => hp m (List.mem_cons_of_mem _ hm))

private theorem term_mem {m k : ℕ} :
    m ∈ terms k ↔ ∃ i, i ≤ k ∧ a (i+1) = m := by
  induction k with
  | zero => simp [terms, a, eq_comm]
  | succ k ih =>
    have ha : a (k+1+1) = next (terms k) := by simp [a, terms]
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, he⟩)
      · exact ⟨k+1, le_rfl, ha⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases hh : i = k+1
      · subst i
        exact Or.inl (ha.symm.trans he).symm
      · exact Or.inr ⟨i, by omega, he⟩

private theorem all_terms (i : ℕ) :
    (terms i).Nodup ∧ ∀ m ∈ terms i, 0 < m := by
  obtain ⟨j, _, hj, _, H⟩ := boundary_cofinal i
  exact terms_properties hj H.nodup H.positive

private theorem distinct_terms {i j : ℕ} (h : i < j) :
    a (i+1) ≠ a (j+1) := by
  intro he
  cases j with
  | zero => omega
  | succ j =>
    have hm : a (j+1+1) ∈ terms j := term_mem.mpr ⟨i, by omega, he⟩
    have hn := (all_terms (j+1)).1
    rw [terms] at hn
    apply (List.nodup_cons.mp hn).1
    simpa [a, terms] using hm

end OMA.S_oeis_a268132

open OMA.S_oeis_a268132 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268132.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    have h : n-1+1 = n := by omega
    have hm : a n ∈ terms (n-1) := term_mem.mpr ⟨n-1, le_rfl, congrArg a h⟩
    exact (all_terms (n-1)).2 _ hm
  · intro n hn m hm he
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    have h₁ : n-1+1 = n := by omega
    have h₂ : m-1+1 = m := by omega
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (distinct_terms (i := n-1) (j := m-1) (by omega)
        (by rwa [h₁, h₂]))
    · exact h
    · exact False.elim (distinct_terms (i := m-1) (j := n-1) (by omega)
        (by rw [h₁, h₂]; exact he.symm))
  · intro m hm
    change 1 ≤ m at hm
    obtain ⟨k, b, _, hb, H⟩ := boundary_cofinal m
    obtain ⟨i, _, hi⟩ := term_mem.mp (H.covered m hm hb)
    exact ⟨i+1, by change 1 ≤ i+1; omega, hi⟩
