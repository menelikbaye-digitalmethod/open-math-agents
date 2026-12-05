import OMAStatements.S_oeis_a247225

-- Reduction oeis-a247225.R2: prime support clustering and blocker-free parity comparison.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a247225_R2

open OMA.S_oeis_a247225

/-- Every finite nonempty prime support is contained in the support of
arbitrarily late individual terms. Prime multiplicities are irrelevant. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ∀ B : ℕ, ∃ i ≥ B, ∀ p : ℕ, p.Prime → p ∣ m → p ∣ a i

/-- In the first eight even-lane transitions, compare the even frontier with
unused odd candidates after excluding those that conflict with the blockers. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 8 → let l := terms (3 * r)
    Even (l.getD 2 0) →
    ∀ o : ℕ, Odd o → o ∉ l → 1 < Nat.gcd o (l.getD 2 0) →
      Nat.Coprime o (l.getD 0 0 * l.getD 1 0) →
      ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ l ∧
        Nat.Coprime e (l.getD 0 0 * l.getD 1 0)

/-- From the ninth even-lane transition, the even frontier beats every
unused odd number sharing a factor with its predecessor, without looking
at whether that odd number is blocked by the other two terms. -/
def H3 : Prop :=
  ∀ r : ℕ, 8 ≤ r → let l := terms (3 * r)
    Even (l.getD 2 0) →
    ∀ o : ℕ, Odd o → o ∉ l → 1 < Nat.gcd o (l.getD 2 0) →
      ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ l ∧
        Nat.Coprime e (l.getD 0 0 * l.getD 1 0)

lemma prefix_length (k : ℕ) : (terms k).length = k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

lemma read_stable {i j t : ℕ} (hij : i ≤ j) (ht : t < i + 4) :
    (terms j).reverse.getD t 0 = (terms i).reverse.getD t 0 := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases h : i ≤ j
    · rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by
        rw [List.length_reverse, prefix_length]; omega)]
      exact ih h
    · have : i = j + 1 := by omega
      subst i
      rfl

lemma read_a (k n : ℕ) (hn : 1 ≤ n) (hk : n ≤ k + 4) :
    (terms k).reverse.getD (n - 1) 0 = a n := by
  unfold a
  by_cases h : n ≤ k
  · exact read_stable h (by omega)
  · exact (read_stable (i := k) (j := n) (by omega) (by omega)).symm

lemma recent_eq (k j : ℕ) (hj : j < 3) :
    (terms k).getD j 0 = a (k + 4 - j) := by
  rw [← read_a k (k + 4 - j) (by omega) (by omega),
    List.getD_eq_getElem _ _ (by rw [prefix_length]; omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, prefix_length]; omega),
    List.getElem_reverse]
  congr 1
  rw [prefix_length]
  omega

lemma next_eq (k : ℕ) : next (terms k) = a (k + 5) := by
  rw [← read_a (k + 1) (k + 5) (by omega) (by omega), terms,
    List.reverse_cons, List.getD_append_right _ _ _ _ (by
      rw [List.length_reverse, prefix_length]; omega), List.length_reverse, prefix_length]
  simp

lemma prefix_contains_value {m k : ℕ} (hm : m ∈ terms k) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
  have hj' : j < k + 4 := by simpa [prefix_length] using hj
  refine ⟨j + 1, by omega, ?_⟩
  rw [← read_a k (j + 1) (by omega) (by omega), Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hj]
  exact he

lemma legal_exists (l : List ℕ) (hl : 3 ≤ l.length)
    (h0 : 1 < l.getD 0 0) (h1 : 1 < l.getD 1 0) (h2 : 1 < l.getD 2 0)
    (hc : Nat.Coprime (l.getD 2 0) (l.getD 0 0 * l.getD 1 0)) :
    {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
      Nat.Coprime m (l.getD 0 0 * l.getD 1 0)}.Nonempty := by
  obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (l.sum + 1)
  have cop (j : ℕ) (hj : j < 3) (hjPos : 0 < l.getD j 0) :
      Nat.Coprime p (l.getD j 0) := by
    have hmem : l.getD j 0 ∈ l := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact hpPrime.coprime_iff_not_dvd.2 fun h =>
      (not_le_of_gt (show l.sum < p by omega))
        ((Nat.le_of_dvd hjPos h).trans (List.le_sum_of_mem hmem))
  have hq : 0 < l.getD 2 0 := by omega
  have hmpos : 0 < p * l.getD 2 0 := Nat.mul_pos hpPrime.pos hq
  refine ⟨p * l.getD 2 0, hmpos, ?_, ?_, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    have := Nat.le_mul_of_pos_right p hq
    omega
  · have hd : l.getD 2 0 ∣ Nat.gcd (p * l.getD 2 0) (l.getD 2 0) :=
      Nat.dvd_gcd (dvd_mul_left _ _) (dvd_refl _)
    exact h2.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) hd)
  · exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨cop 0 (by decide) (by omega), cop 1 (by decide) (by omega)⟩, hc⟩

lemma prefix_invariant (k : ℕ) :
    (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup ∧
    1 < (terms k).getD 0 0 ∧ 1 < (terms k).getD 1 0 ∧ 1 < (terms k).getD 2 0 ∧
    Nat.Coprime ((terms k).getD 2 0) ((terms k).getD 0 0 * (terms k).getD 1 0) ∧
    Nat.Coprime ((terms k).getD 0 0) ((terms k).getD 1 0) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hpos, hnd, h0, h1, h2, hc, h01⟩ := ih
    have hlegal := Nat.sInf_mem (legal_exists (terms k) (by rw [prefix_length]; omega) h0 h1 h2 hc)
    change 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      1 < Nat.gcd (next (terms k)) ((terms k).getD 2 0) ∧
      Nat.Coprime (next (terms k)) ((terms k).getD 0 0 * (terms k).getD 1 0) at hlegal
    obtain ⟨hnpos, hnfresh, hshare, hnc⟩ := hlegal
    obtain ⟨hn0, hn1⟩ := Nat.coprime_mul_iff_right.1 hnc
    refine ⟨?_, List.nodup_cons.2 ⟨hnfresh, hnd⟩,
      hshare.trans_le (Nat.gcd_le_left _ hnpos), h0, h1,
      Nat.coprime_mul_iff_right.2 ⟨hn1.symm, h01.symm⟩, hn0⟩
    intro x hx
    change x ∈ next (terms k) :: terms k at hx
    rcases List.mem_cons.mp hx with he | ht
    · simpa [he] using hnpos
    · exact hpos x ht

lemma next_spec (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    1 < Nat.gcd (next (terms k)) ((terms k).getD 2 0) ∧
    Nat.Coprime (next (terms k)) ((terms k).getD 0 0 * (terms k).getD 1 0) := by
  obtain ⟨_, _, h0, h1, h2, hc, _⟩ := prefix_invariant k
  exact Nat.sInf_mem (legal_exists (terms k) (by rw [prefix_length]; omega) h0 h1 h2 hc)

lemma injective_positive : Set.InjOn a {n | 1 ≤ n} := by
  intro m hm n hn hmn
  let k := max m n
  have hleM : m ≤ k := le_max_left m n
  have hleN : n ≤ k := le_max_right m n
  have hbM : m - 1 < (terms k).reverse.length := by
    rw [List.length_reverse, prefix_length]
    omega
  have hbN : n - 1 < (terms k).reverse.length := by
    rw [List.length_reverse, prefix_length]
    omega
  have hend : (terms k).reverse[m - 1] = (terms k).reverse[n - 1] := by
    rw [← List.getD_eq_getElem _ 0 hbM, ← List.getD_eq_getElem _ 0 hbN,
      read_a k m hm (by omega), read_a k n hn (by omega)]
    exact hmn
  have h := (List.nodup_reverse.mpr (prefix_invariant k).2.1).getElem_inj_iff.mp hend
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  omega

lemma eventually_above (m : ℕ) : ∃ B : ℕ, ∀ i ≥ B, m < a i := by
  let s : Set ℕ := {i | 1 ≤ i ∧ a i ≤ m}
  have hi : (a '' s).Finite := (Set.finite_Iic m).subset <| by
    rintro y ⟨i, hi, rfl⟩
    exact hi.2
  have hf : s.Finite := hi.of_finite_image (injective_positive.mono fun _ h => h.1)
  obtain ⟨B, hB⟩ := hf.bddAbove
  refine ⟨B + 1, fun i hi => ?_⟩
  by_contra! hbad
  exact (not_le_of_gt (show B < i by omega)) (hB (show i ∈ s from ⟨by omega, hbad⟩))

lemma positive_surjective (h1 : H1) : Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  intro m hm
  change 1 ≤ m at hm
  by_contra hmiss
  have hNever (i : ℕ) (hi : 1 ≤ i) : a i ≠ m := fun he =>
    hmiss ⟨i, hi, he⟩
  have ha1 : a 1 = 1 := by rw [← read_a 0 1 (by decide) (by decide)]; rfl
  have hm' : 1 < m := by
    by_contra! h
    exact hNever 1 le_rfl (by omega)
  obtain ⟨B, hB⟩ := eventually_above m
  obtain ⟨i, hi, hSupport⟩ := h1 m hm' (max 2 B)
  let k := i - 2
  let blocker := (terms k).getD 0 0 * (terms k).getD 1 0
  let anchor := (terms k).getD 2 0
  have hAnchor : anchor = a i := by
    dsimp [anchor]
    rw [recent_eq k 2 (by decide)]
    congr 1
    omega
  have hcop : Nat.Coprime anchor blocker := (prefix_invariant k).2.2.2.2.2.1
  have hBlock : Nat.Coprime m blocker := by
    by_contra hc
    change Nat.gcd m blocker ≠ 1 at hc
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc
    have hpA : p ∣ anchor := hAnchor ▸ hSupport p hp (hpd.trans (Nat.gcd_dvd_left _ _))
    have hpB : p ∣ blocker := hpd.trans (Nat.gcd_dvd_right _ _)
    change Nat.gcd anchor blocker = 1 at hcop
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpA hpB)
  obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hShare : 1 < Nat.gcd m anchor := by
    have hpA : p ∣ anchor := hAnchor ▸ hSupport p hp hpD
    exact hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hpD hpA))
  have hfresh : m ∉ terms k := by
    intro hmMem
    obtain ⟨j, hj, he⟩ := prefix_contains_value hmMem
    exact hNever j hj he
  have hle : next (terms k) ≤ m :=
    Nat.sInf_le ⟨by omega, hfresh, hShare, hBlock⟩
  rw [next_eq] at hle
  exact (not_le_of_gt (hB (k + 5) (by omega))) hle

lemma even_lane (h2 : H2) (h3 : H3) (r : ℕ) : Even (a (3 * r + 2)) := by
  induction r with
  | zero =>
    rw [show 3 * 0 + 2 = 2 by decide, ← read_a 0 2 (by decide) (by decide)]
    decide
  | succ r ih =>
    rw [show 3 * (r + 1) + 2 = 3 * r + 5 by omega, ← next_eq]
    by_contra hEven
    have hOld : Even ((terms (3 * r)).getD 2 0) := by
      rw [recent_eq (3 * r) 2 (by decide), show 3 * r + 4 - 2 = 3 * r + 2 by omega]
      exact ih
    obtain ⟨hpos, hfresh, hshare, hcop⟩ := next_spec (3 * r)
    obtain ⟨e, he, heEven, hlt, heFresh, heCop⟩ := by
      let l := terms (3 * r)
      let o := next l
      have ho := Nat.not_even_iff_odd.1 hEven
      have hWinner : ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ l ∧
          Nat.Coprime e (l.getD 0 0 * l.getD 1 0) := by
        by_cases hr : r < 8
        · exact h2 r hr hOld o ho hfresh hshare hcop
        · exact h3 r (by omega) hOld o ho hfresh hshare
      exact hWinner
    have hTwo : 2 ∣ Nat.gcd e ((terms (3 * r)).getD 2 0) :=
      Nat.dvd_gcd (even_iff_two_dvd.1 heEven) (even_iff_two_dvd.1 hOld)
    have hShare : 1 < Nat.gcd e ((terms (3 * r)).getD 2 0) :=
      (by decide : 1 < 2).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ he) hTwo)
    exact (not_le_of_gt hlt) (Nat.sInf_le ⟨he, heFresh, hShare, heCop⟩)

lemma odd_of_coprime_even {x y : ℕ} (hx : Even x) (hxy : Nat.Coprime x y) : Odd y := by
  apply Nat.not_even_iff_odd.1
  intro hy
  have hTwo := Nat.dvd_gcd (even_iff_two_dvd.1 hx) (even_iff_two_dvd.1 hy)
  change Nat.gcd x y = 1 at hxy
  rw [hxy] at hTwo
  omega

lemma following_odds (h2 : H2) (h3 : H3) (r : ℕ) : Odd (a (3 * r + 3)) ∧ Odd (a (3 * r + 4)) := by
  have hc := (prefix_invariant (3 * r)).2.2.2.2.2.1
  rw [recent_eq (3 * r) 0 (by decide), recent_eq (3 * r) 1 (by decide),
    recent_eq (3 * r) 2 (by decide),
    show 3 * r + 4 - 0 = 3 * r + 4 by omega,
    show 3 * r + 4 - 1 = 3 * r + 3 by omega,
    show 3 * r + 4 - 2 = 3 * r + 2 by omega] at hc
  obtain ⟨hRight, hLeft⟩ := Nat.coprime_mul_iff_right.1 hc
  exact ⟨odd_of_coprime_even (even_lane h2 h3 r) hLeft, odd_of_coprime_even (even_lane h2 h3 r) hRight⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a247225.main := by
  intro h1 h2 h3
  refine ⟨⟨?_, injective_positive, positive_surjective h1⟩, ?_⟩
  · intro n hn
    rw [← read_a n n hn (by omega)]
    have hb : n - 1 < (terms n).reverse.length := by rw [List.length_reverse, prefix_length]; omega
    rw [List.getD_eq_getElem _ _ hb]
    exact (prefix_invariant n).1 _ (List.mem_reverse.mp (List.getElem_mem _))
  · intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hEven := even_lane h2 h3 r
    have hOdd := following_odds h2 h3 r
    refine ⟨?_, ?_, ?_⟩
    · rwa [show 3 * (1 + r) - 1 = 3 * r + 2 by omega]
    · rw [show 3 * (1 + r) = 3 * r + 3 by omega]
      exact hOdd.1
    · cases r with
      | zero =>
        rw [show 3 * (1 + 0) - 2 = 1 by decide, ← read_a 0 1 (by decide) (by decide)]
        decide
      | succ r =>
        rw [show 3 * (1 + (r + 1)) - 2 = 3 * r + 4 by omega]
        exact (following_odds h2 h3 r).2

end OMA.R_oeis_a247225_R2
