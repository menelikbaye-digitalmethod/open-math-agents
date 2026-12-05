import OMAStatements.S_oeis_a003016

/-! Paired descending factors constrain the column widths of a common binomial
value to narrow integer-power windows. The elementary reflection, fixed-column
injectivity and Kummer residue lemma follow @eskrishnaram-ai's R1, PR #110552;
the centered-power test follows @drdedge's unregistered R2 branch, restated
without `Nat.nthRoot` so that the test itself is provable (the product of the
descending factors is squeezed between (2r-k)^k and (2r-k+1)^k). The split at a
fourth power puts the complementary asymptotic region in the interior covered
by Matomäki–Radziwiłł–Shao–Tao–Teräväinen.
-/
namespace OMA.R_oeis_a003016_R3
open Finset
private theorem choose_succ_row_lt {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n.choose k < (n + 1).choose k := by
  have hpred : k - 1 ≤ n := Nat.le_trans (Nat.sub_le k 1) hn
  rw [Nat.choose_succ_left n k hk]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos hpred)

theorem choose_row_inj {r s k : ℕ} (hk : 0 < k) (hr : k ≤ r) (hs : k ≤ s)
    (heq : r.choose k = s.choose k) : r = s := by
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · exact absurd heq ((choose_succ_row_lt hk hr).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne
  · rfl
  · exact absurd heq ((choose_succ_row_lt hk hs).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne.symm

private theorem card_first_two_columns {n : ℕ} (hn : 2 ≤ n) (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧ rk.2 < 3) :
    s.card ≤ 2 := by
  have hbound : s.card ≤ (Icc (1 : ℕ) 2).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨_, hval, hk⟩ := hs rk hrk
      have hpos : rk.2 ≠ 0 := by
        intro hzero
        simp [hzero] at hval
        omega
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨r, k⟩ hmem ⟨s, j⟩ hmem' hkj
      change k = j at hkj
      subst j
      obtain ⟨hr, hval, _⟩ := hs (r, k) hmem
      obtain ⟨hs', hval', _⟩ := hs (s, k) hmem'
      have hpos : 0 < k := by
        by_contra! h
        have : k = 0 := by omega
        simp [this] at hval
        omega
      have hrs : r = s := choose_row_inj hpos hr hs' (hval.trans hval'.symm)
      rw [hrs]
  simpa using hbound

private theorem card_at_most_double_left_half (n : ℕ) :
    OMA.S_oeis_a003016.a n ≤ 2 *
      #{rk ∈ range (n + 1) ×ˢ range (n + 1) |
        2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n} := by
  let hits := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let reflect (rk : ℕ × ℕ) := (rk.1, rk.1 - rk.2)
  have hsubset : hits ⊆ left ∪ left.image reflect := by
    rintro ⟨r, k⟩ hrk
    have hmem : r ≤ n ∧ k ≤ n ∧ k ≤ r ∧ r.choose k = n := by
      simpa [hits, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    obtain ⟨hr, hk, hkr, hval⟩ := hmem
    apply mem_union.mpr
    by_cases hhalf : 2 * k ≤ r
    · exact Or.inl (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf, hval⟩)
    · apply Or.inr
      apply mem_image.mpr
      refine ⟨(r, r - k), ?_, ?_⟩
      · have hhalf' : 2 * (r - k) ≤ r := by omega
        have hbound : r - k ≤ n := by omega
        have hval' : r.choose (r - k) = n := (Nat.choose_symm hkr).trans hval
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf', hval'⟩
      · exact Prod.ext rfl (by dsimp [reflect]; omega)
  change hits.card ≤ 2 * left.card
  calc
    hits.card ≤ (left ∪ left.image reflect).card := card_le_card hsubset
    _ ≤ left.card + (left.image reflect).card := card_union_le ..
    _ ≤ 2 * left.card := by
      have himage : (left.image reflect).card ≤ left.card := card_image_le
      omega

private theorem card_le_of_deep_left_bound {n C : ℕ} (hn : 2 ≤ n)
    (h : ∀ s : Finset (ℕ × ℕ),
      (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n) →
      s.card ≤ C) :
    OMA.S_oeis_a003016.a n ≤ 2 * (2 + C) := by
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  have hLeft : ∀ rk ∈ left, rk.1 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
    intro rk hrk
    obtain ⟨hr, _, hhalf, hval⟩ :
        rk.1 ≤ n ∧ rk.2 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
      simpa [left, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    exact ⟨hr, hhalf, hval⟩
  let P := fun rk : ℕ × ℕ => rk.2 < 3
  have hLow : (left.filter P).card ≤ 2 := card_first_two_columns hn _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨_, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨by omega, hval, hk⟩)
  have hHigh : (left.filter fun rk => ¬ P rk).card ≤ C := h _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨hr, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨hr, Nat.le_of_not_gt hk, hhalf, hval⟩)
  have hsum := left.card_filter_add_card_filter_not P
  have hleftBound : left.card ≤ 2 + C := by omega
  exact (card_at_most_double_left_half n).trans (Nat.mul_le_mul_left 2 hleftBound)

theorem choose_mod_primePower_lt {p r k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkr : k ≤ r) :
    r % (p ^ (r.choose k).factorization p) < k := by
  let e := (r.choose k).factorization p
  change r % p ^ e < k
  by_cases he : e = 0
  · simpa [he, Nat.mod_one] using hk
  let S := {j ∈ Ico 1 (Nat.log p r + 1) | p ^ j ≤ k % p ^ j + (r - k) % p ^ j}
  have hcard : S.card = e := (Nat.factorization_choose hp hkr (Nat.lt_add_one _)).symm
  obtain ⟨j, hj, hej⟩ : ∃ j ∈ S, e ≤ j := by
    by_contra! h
    have hsub : S ⊆ Ico 1 e := by
      intro a ha
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp ha).1).1, h a ha⟩
    have hcount := card_le_card hsub
    rw [hcard, Nat.card_Ico] at hcount
    omega
  let Q := p ^ j
  have hcarry : Q ≤ k % Q + (r - k) % Q := (mem_filter.mp hj).2
  have hQpos : 0 < Q := pow_pos hp.pos _
  have hklt := Nat.mod_lt k hQpos
  have hdifflt := Nat.mod_lt (r - k) hQpos
  have hmod : r % Q < k := by
    have hadd : k + (r - k) = r := by omega
    have hrem : r % Q = k % Q + (r - k) % Q - Q := calc
      r % Q = (k + (r - k)) % Q := congrArg (fun x : ℕ => x % Q) hadd.symm
      _ = (k % Q + (r - k) % Q) % Q := Nat.add_mod _ _ _
      _ = k % Q + (r - k) % Q - Q := by
        rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
    have hkbound := Nat.mod_le k Q
    omega
  have hdiv : p ^ e ∣ Q := pow_dvd_pow _ hej
  rw [← Nat.mod_mod_of_dvd r hdiv]
  exact (Nat.mod_le _ _).trans_lt hmod


private theorem choose_column_mono {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem left_column_le_of_large_prime_power {t d p r k : ℕ}
    (ht : (2 ^ (d + 1) * (d + 1).factorial + 2 * (d + 1)) ^ d < t)
    (hlarge : t ≤ (p ^ t.factorization p) ^ d) (hk : 2 * k ≤ r)
    (hchoose : r.choose k = t) : k ≤ d := by
  let m := d + 1
  let B := 2 ^ m * m.factorial + 2 * m
  let Q := p ^ t.factorization p
  change B ^ d < t at ht
  have htQ : t ≤ Q ^ d := hlarge
  have hQB : B < Q := by
    by_contra! hQB
    exact (not_lt_of_ge (htQ.trans (pow_le_pow_left' hQB d))) ht
  have hQpos : 0 < Q := by dsimp [B, m] at hQB; omega
  by_contra! hkd
  have hm : m ≤ k := by dsimp [m]; omega
  have hr : 0 < r := by dsimp [m] at hm; omega
  have hQr : Q ≤ r := by
    change p ^ t.factorization p ≤ r
    rw [← hchoose]
    exact Nat.pow_factorization_choose_le hr
  have hchooseQ : Q.choose m ≤ t :=
    ((Nat.choose_le_choose m hQr).trans (choose_column_mono hm hk)).trans_eq hchoose
  have hpower : Q ^ m ≤ (2 ^ m * m.factorial) * Q.choose m := calc
    Q ^ m ≤ (2 * (Q + 1 - m)) ^ m := by
      apply pow_le_pow_left'
      dsimp [B] at hQB
      omega
    _ = 2 ^ m * (Q + 1 - m) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * Q.descFactorial m := Nat.mul_le_mul_left _ (Q.pow_sub_le_descFactorial m)
    _ = (2 ^ m * m.factorial) * Q.choose m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  have hstrict : (2 ^ m * m.factorial) * t < Q ^ m := calc
    (2 ^ m * m.factorial) * t ≤ (2 ^ m * m.factorial) * Q ^ d :=
      Nat.mul_le_mul_left _ htQ
    _ < Q * Q ^ d := Nat.mul_lt_mul_of_pos_right (by dsimp [B] at hQB; omega) (pow_pos hQpos _)
    _ = Q ^ m := by rw [show m = d + 1 from rfl, pow_succ']
  exact (not_lt_of_ge (hpower.trans (Nat.mul_le_mul_left _ hchooseQ))) hstrict

private theorem card_le_of_column_cap {t d : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, 0 < rk.2 ∧ rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = t ∧ rk.2 ≤ d) :
    s.card ≤ d := by
  have h : s.card ≤ (Icc (1 : ℕ) d).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨hk, _, _, hd⟩ := hs rk hrk
      exact mem_Icc.mpr ⟨hk, hd⟩
    · rintro ⟨r, k⟩ hmem ⟨r', k'⟩ hmem' hkk'
      change k = k' at hkk'
      subst k'
      obtain ⟨hk, hr, hval, _⟩ := hs (r, k) hmem
      obtain ⟨_, hr', hval', _⟩ := hs (r', k) hmem'
      exact Prod.ext (choose_row_inj hk hr hr' (hval.trans hval'.symm)) rfl
  simpa using h

/-- Near-edge exactness. For an entry `t = r.choose k` with `3 <= k`, `2k <= r`
and `k^2 < 4r`, the product of the descending factors `2(r-i)` lies in the
half-open window `[(2r-k)^k, (2r-k+1)^k)`; the squared window also holds; and
the Kummer carry data of `t` is that of `r.choose k`. Conversely those three
numerical conditions and the carry counts force `t = r.choose k`. -/
def H1 : Prop := ∀ r k t : ℕ, 3 ≤ k → 2*k ≤ r → k^2 < 4*r → 2 ≤ t →
  (r.choose k = t ↔
    (2*r-k)^k ≤ 2^k * k.factorial * t - 1 ∧
    2^k * k.factorial * t - 1 < (2*r-k+1)^k ∧
    ((2*r-k+1)^2 - (k-1)^2)^k ≤ (2^k * k.factorial * t)^2 ∧
    ∀ p ∈ t.primeFactors, r % p^(t.factorization p) < k ∧
      t.factorization p ≤ #{j ∈ Ico 1 (Nat.log p r + 1) | p^j ≤ k%p^j + (r-k)%p^j})

/-- Interior: for sufficiently large rows either disjunct implies
log k ≥ (log r)^(2/3+1/24), and hence is covered by Theorem 1.3 of
Matomäki et al. (arXiv:2106.03335). The base-two logarithms below are integers. -/
def H2 : Prop := ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∀ s : Finset (ℕ × ℕ),
  (∀ x ∈ s, 3 ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧ (4*x.1 ≤ x.2^2 ∨ (Nat.log 2 x.1)^3 ≤ (Nat.log 2 x.2)^4) ∧ x.1.choose x.2 = t) → s.card ≤ C

/-- A uniform count of the near-edge representations which survive the centered
window test and the simultaneous prime-power residue tests. -/
def H3 : Prop := ∃ d C : ℕ, 4 ≤ d ∧ ∀ t : ℕ, 2 ≤ t → (∀ p : ℕ, (p^t.factorization p)^d < t) →
  ∀ s : Finset (ℕ × ℕ),
  (∀ x ∈ s, 3 ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧
      (2*x.1 - x.2)^x.2 ≤ 2^x.2 * x.2.factorial * t - 1 ∧
      2^x.2 * x.2.factorial * t - 1 < (2*x.1 - x.2 + 1)^x.2 ∧
      ((2*x.1 - x.2 + 1)^2 - (x.2 - 1)^2)^x.2 ≤ (2^x.2 * x.2.factorial * t)^2 ∧
      ∀ p ∈ t.primeFactors, x.1 % p^(t.factorization p) < x.2 ∧
        t.factorization p ≤ #{j ∈ Ico 1 (Nat.log p x.1 + 1) | p^j ≤ x.2%p^j + (x.1-x.2)%p^j}) →
  s.card ≤ C

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a003016.main := by
  classical
  rintro hw ⟨B, hinter⟩ ⟨d, C, hd, hsieve⟩
  let T : ℕ := (2^(d+1)*(d+1).factorial+2*(d+1))^d
  refine ⟨max ((T+1)^2) (max (2*(2+d)) (2*(2+(B+C)))), fun t => ?_⟩
  by_cases hT : T < t
  · by_cases ht : 2 ≤ t
    swap
    · have hsmall : OMA.S_oeis_a003016.a t ≤ 3 := by interval_cases t <;> decide
      exact hsmall.trans ((show 3 ≤ 2*(2+d) by omega).trans ((le_max_left _ _).trans (le_max_right _ _)))
    by_cases hq : ∀ p : ℕ, (p^t.factorization p)^d < t
    swap
    · push Not at hq
      obtain ⟨p, hp⟩ := hq
      apply le_trans _ ((le_max_left (2*(2+d)) _).trans (le_max_right _ _))
      apply card_le_of_deep_left_bound (C := d) ht
      intro s hs
      apply card_le_of_column_cap
      intro x hx
      obtain ⟨_,hk,hh,hv⟩ := hs x hx
      exact ⟨by omega,by omega,hv,left_column_le_of_large_prime_power (d := d) hT hp hh hv⟩
    apply le_trans _ ((le_max_right (2*(2+d)) _).trans (le_max_right _ _))
    apply card_le_of_deep_left_bound ht
    intro s hs
    let P (x : ℕ × ℕ) := 4*x.1 ≤ x.2^2 ∨ (Nat.log 2 x.1)^3 ≤ (Nat.log 2 x.2)^4
    let E := s.filter fun x => ¬ P x
    have iBound : (s.filter P).card ≤ B := hinter t ht _ (by
      intro x hx
      obtain ⟨hx,hP⟩ := mem_filter.mp hx
      obtain ⟨_,hk,hh,hv⟩ := hs x hx
      exact ⟨hk,hh,hP,hv⟩)
    have edge (x : ℕ × ℕ) (hx : x ∈ E) :
        3 ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧ x.2^2 < 4*x.1 ∧ (Nat.log 2 x.2)^4 < (Nat.log 2 x.1)^3 ∧ x.1.choose x.2 = t := by
      obtain ⟨hx,hP⟩ := mem_filter.mp hx
      obtain ⟨_,hk,hh,hv⟩ := hs x hx
      exact ⟨hk,hh,lt_of_not_ge (fun h => hP (Or.inl h)),lt_of_not_ge (fun h => hP (Or.inr h)),hv⟩
    have eBound : E.card ≤ C := hsieve t ht hq E (by
      intro x hx
      obtain ⟨hk,hh,hdec,hlog,hv⟩ := edge x hx
      obtain ⟨h1,h2,hwin,hp⟩ := (hw x.1 x.2 t hk hh hdec ht).mp hv
      exact ⟨hk,hh,h1,h2,hwin,hp⟩)
    have hsplit := s.card_filter_add_card_filter_not P
    change (s.filter P).card + E.card = s.card at hsplit
    omega
  · apply le_trans _ (le_max_left _ _)
    have hbound : OMA.S_oeis_a003016.a t ≤ (t+1)^2 := calc
      _ ≤ (range (t+1) ×ˢ range (t+1)).card := card_filter_le _ _
      _ = _ := by simp [pow_two]
    exact hbound.trans (Nat.pow_le_pow_left (by omega) _)

end OMA.R_oeis_a003016_R3
