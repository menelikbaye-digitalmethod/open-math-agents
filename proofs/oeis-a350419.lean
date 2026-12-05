import OMAStatements.S_oeis_a350419

open OMA.S_oeis_a350419

private theorem semiprime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Semiprime (p * q) := by
  simp [Semiprime, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero, hp, hq]

private theorem sorted_prime_pair {n : ℕ} (hn : Semiprime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = n ∧ n.primeFactorsList = [p, q] := by
  have hpos : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by
    unfold Semiprime at hn
    omega)
  obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp hn
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist])
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist])
  have hsorted := (Nat.primeFactorsList_sorted n).pairwise
  have hpq : p ≤ q := by simpa [hlist] using hsorted
  have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  exact ⟨p, q, hp, hq, hpq, by simpa [hlist] using hprod, hlist⟩

private theorem row_factor_pair {k s t n p q : ℕ}
    (hentry : RowEntry k s t) (hprod : s * t = n) (hlist : n.primeFactorsList = [p, q]) :
    (s = 1 ∧ t = n) ∨ (s = p ∧ t = q) := by
  obtain ⟨_, hs, hst, _, hsemi⟩ := hentry
  by_cases hunit : s = 1
  · exact Or.inl ⟨hunit, by simpa [hunit] using hprod⟩
  right
  have hspos : 1 < s := by omega
  have htpos : 1 < t := lt_of_lt_of_le hspos hst
  have hs0 : s ≠ 0 := by omega
  have ht0 : t ≠ 0 := by omega
  have hcount := ArithmeticFunction.cardFactors_mul hs0 ht0
  change ArithmeticFunction.cardFactors (s * t) = 2 at hsemi
  have hsCount := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hspos
  have htCount := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr htpos
  have hsp := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (show
    ArithmeticFunction.cardFactors s = 1 by omega)
  have htp := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (show
    ArithmeticFunction.cardFactors t = 1 by omega)
  have hperm : List.Perm n.primeFactorsList [s, t] := by
    rw [← hprod]
    simpa [Nat.primeFactorsList_prime hsp, Nat.primeFactorsList_prime htp] using
      Nat.perm_primeFactorsList_mul hs0 ht0
  have hsorted : List.Pairwise (· ≤ ·) [s, t] := by simpa using hst
  have hstList := hperm.eq_of_pairwise' (Nat.primeFactorsList_sorted n).pairwise hsorted
  simpa using hstList.symm.trans hlist

private theorem odd_occurrence_rows {n : ℕ} (hn : Semiprime n) (hodd : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p * q = n ∧
      let u := (p + q) / 2 - 1
      let v := (n - 1) / 2
      u < v ∧ RowEntry u p q ∧ RowEntry v 1 n ∧
        ∀ j : ℕ, Occurs j n ↔ j = u ∨ j = v := by
  obtain ⟨p, q, hp, hq, hpq, hprod, hlist⟩ := sorted_prime_pair hn
  have ⟨hpOdd, hqOdd⟩ := Nat.odd_mul.mp (hprod.symm ▸ hodd)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpMod := Nat.odd_iff.mp hpOdd
  have hqMod := Nat.odd_iff.mp hqOdd
  have hnMod := Nat.odd_iff.mp hodd
  have hpInt : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  have hqInt : 1 < (q : ℤ) := by exact_mod_cast hq.one_lt
  have hgap : p + q < p * q + 1 := by
    exact_mod_cast (show (p : ℤ) + q < (p : ℤ) * q + 1 by
      nlinarith [mul_pos (sub_pos.mpr hpInt) (sub_pos.mpr hqInt)])
  have hsumLt : p + q < n + 1 := by simpa [hprod] using hgap
  let u := (p + q) / 2 - 1
  let v := (n - 1) / 2
  have huSum : p + q = 2 * u + 2 := by dsimp [u]; omega
  have hvSum : 1 + n = 2 * v + 2 := by dsimp [v]; omega
  have hu : RowEntry u p q := ⟨by omega, by omega, hpq, huSum, hprod.symm ▸ hn⟩
  have hv : RowEntry v 1 n :=
    ⟨by omega, le_rfl, by omega, hvSum, by simpa only [one_mul] using hn⟩
  refine ⟨p, q, hp, hq, hpOdd, hqOdd, hprod, by omega, hu, hv, ?_⟩
  intro j
  constructor
  · rintro ⟨s, t, hentry, hst⟩
    rcases row_factor_pair hentry hst hlist with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (by have hsum := hentry.2.2.2.1; omega)
    · exact Or.inl (by have hsum := hentry.2.2.2.1; omega)
  · rintro (rfl | rfl)
    · exact ⟨p, q, hu, hprod⟩
    · exact ⟨1, n, hv, one_mul n⟩

private theorem first_of_two_rows {u v n : ℕ} (huv : u < v)
    (hrows : ∀ j : ℕ, Occurs j n ↔ j = u ∨ j = v) : FirstOccurrence u n := by
  refine ⟨(hrows u).mpr (Or.inl rfl), ?_⟩
  intro j hj
  rcases (hrows j).mp hj with rfl | rfl
  · exact le_rfl
  · exact huv.le

theorem OMA.solution : type_of% @OMA.S_oeis_a350419.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro hg k hk
    obtain ⟨s, t, hs, ht, hsum⟩ := hg (2 * k + 2) (by omega) ⟨k + 1, by omega⟩
    rcases le_total s t with hst | hts
    · exact ⟨s, t, ⟨hk, hs.one_lt.le, hst, hsum, semiprime_mul hs ht⟩, hs, ht⟩
    · exact ⟨t, s, ⟨hk, ht.one_lt.le, hts, by omega, semiprime_mul ht hs⟩, ht, hs⟩
  · intro u n hodd hfirst
    obtain ⟨s, t, hentry, hprod⟩ := hfirst.1
    have hn : Semiprime n := hprod ▸ hentry.2.2.2.2
    obtain ⟨p, q, _, _, _, _, hpq, huv, hu, hv, hrows⟩ := odd_occurrence_rows hn hodd
    have hfirstRow := first_of_two_rows huv hrows
    have huEq : u = (p + q) / 2 - 1 :=
      le_antisymm (hfirst.2 _ hfirstRow.1) (hfirstRow.2 _ hfirst.1)
    refine ⟨p, q, huEq.symm ▸ hu, hpq, huEq, ?_, ?_, ?_⟩
    · simpa only [huEq, hpq] using huv
    · simpa only [hpq] using hv
    · intro j hj hjOccurs
      rcases (hrows j).mp hjOccurs with hjEq | hjEq
      · omega
      · simpa only [hpq] using hjEq
  · intro v n hodd hsecond
    obtain ⟨s, t, hentry, hprod⟩ := hsecond.1
    have hn : Semiprime n := hprod ▸ hentry.2.2.2.2
    obtain ⟨p, q, hp, hq, hpOdd, hqOdd, hpq, huv, hu, hv, hrows⟩ :=
      odd_occurrence_rows hn hodd
    have hfirst := first_of_two_rows huv hrows
    obtain ⟨j, hj, _⟩ := hsecond.2
    have hvEq : v = (n - 1) / 2 := by
      rcases (hrows v).mp hsecond.1 with hvEq | hvEq
      · have hle := hfirst.2 j hj.2
        have hlt := hj.1
        omega
      · exact hvEq
    exact ⟨p, q, hp, hq, hpOdd, hqOdd, hpq, by simpa only [hvEq, hpq] using hv,
      by simpa only [hvEq] using huv, hu, hfirst⟩
