import OMAStatements.S_oeis_a372974

namespace OMA.A372974

open ArithmeticFunction OMA.S_oeis_a372974
open scoped ArithmeticFunction.omega

private theorem prime_above (B x : ℕ) (hx : 0 < x) :
    ∃ p > B, p.Prime ∧ x.Coprime p := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max B x + 1)
  refine ⟨p, by omega, hprime, (hprime.coprime_iff_not_dvd.mpr ?_).symm⟩
  intro hd
  have := Nat.le_of_dvd hx hd
  omega

private theorem omega_two_above (B x : ℕ) (hx : 0 < x) :
    ∃ m > B, x.Coprime m ∧ ω m = 2 := by
  obtain ⟨p, hp, hp', hxp⟩ := prime_above B x hx
  obtain ⟨q, _, hq', hxpq⟩ := prime_above p (x * p) (Nat.mul_pos hx hp'.pos)
  obtain ⟨hxq, hpq⟩ := Nat.coprime_mul_iff_left.mp hxpq
  refine ⟨p * q, hp.trans_le (Nat.le_mul_of_pos_right _ hq'.pos),
    Nat.coprime_mul_iff_right.mpr ⟨hxp, hxq⟩, ?_⟩
  rw [cardDistinctFactors_mul hpq, cardDistinctFactors_apply_prime hp',
    cardDistinctFactors_apply_prime hq']

private def Eligible (L : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∉ L ∧ (L.getLastD 0).Coprime x ∧ ω x ≠ ω (L.getLastD 0)

private theorem next_eligible {L : List ℕ} (hL : 0 < L.getLastD 0) :
    Eligible L (next L) := by
  apply Nat.sInf_mem (s := {m | Eligible L m})
  suffices ∃ x > L.sum, (L.getLastD 0).Coprime x ∧ ω x ≠ ω (L.getLastD 0) by
    obtain ⟨x, hx, hc, hw⟩ := this
    exact ⟨x, (Nat.zero_le _).trans_lt hx, fun hm => hx.not_ge (List.le_sum_of_mem hm), hc, hw⟩
  by_cases hw : ω (L.getLastD 0) = 1
  · obtain ⟨x, hx, hc, hωx⟩ := omega_two_above L.sum _ hL
    exact ⟨x, hx, hc, by rw [hωx, hw]; decide⟩
  · obtain ⟨p, hp, hp', hc⟩ := prime_above L.sum _ hL
    exact ⟨p, hp, hc, by rw [cardDistinctFactors_apply_prime hp']; exact Ne.symm hw⟩

private noncomputable def tailTerm (n : ℕ) : ℕ := (terms n).getLastD 0

private theorem tailTerm_succ (n : ℕ) : tailTerm (n + 1) = next (terms n) := by
  rw [tailTerm, terms, List.getLastD_concat]

private theorem tailTerm_pos (n : ℕ) : 0 < tailTerm n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 1
  | succ n ih =>
    rw [tailTerm_succ]
    exact (next_eligible ih).1

private theorem step_spec (n : ℕ) : Eligible (terms n) (tailTerm (n + 1)) := by
  rw [tailTerm_succ]
  exact next_eligible (tailTerm_pos n)

-- adapted from `mem_prefix` in proofs/oeis-a382374.lean
private theorem mem_terms (x n : ℕ) :
    x ∈ terms n ↔ x = 1 ∨ ∃ j ≤ n, tailTerm j = x := by
  induction n with
  | zero => simp [terms, tailTerm, eq_comm]
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton, ih, ← tailTerm_succ]
    constructor
    · rintro ((h | ⟨j, hj, rfl⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj.trans (Nat.le_succ n), rfl⟩
      · exact Or.inr ⟨n + 1, le_rfl, h.symm⟩
    · rintro (rfl | ⟨j, hj, he⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases eq_or_lt_of_le hj with rfl | hlt
        · exact Or.inr he.symm
        · exact Or.inl (Or.inr ⟨j, Nat.le_of_lt_succ hlt, he⟩)

private theorem tailTerm_ne_one (n : ℕ) : tailTerm n ≠ 1 := by
  cases n with
  | zero => exact Nat.succ_ne_self 1
  | succ n =>
    intro h
    exact (step_spec n).2.1 ((mem_terms _ _).2 (Or.inl h))

-- adapted from `term_inj` in proofs/oeis-a382374.lean
private theorem tailTerm_injective : Function.Injective tailTerm := by
  have earlier_ne {i j : ℕ} (hij : i < j) : tailTerm i ≠ tailTerm j := by
    cases j with
    | zero => omega
    | succ j =>
      intro h
      exact (step_spec j).2.1 ((mem_terms _ _).2 (Or.inr ⟨i, Nat.le_of_lt_succ hij, h⟩))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (earlier_ne hij h).elim
  · exact hij
  · exact (earlier_ne hij h.symm).elim

private theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_append, List.length_singleton, ih]

-- adapted from `list_coherent` in proofs/oeis-a176610.lean
private theorem getD_terms_stable {n m i : ℕ} (hnm : n ≤ m) (hi : i < (terms n).length) :
    (terms m).getD i 0 = (terms n).getD i 0 := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [terms, List.getD_append _ _ _ _ (by simp only [terms_length] at hi ⊢; omega), ih]

private theorem a_one : a 1 = 1 := by
  unfold a
  rw [getD_terms_stable (n := 0) (by decide) (by decide)]
  rfl

private theorem a_add_two (n : ℕ) : a (n + 2) = tailTerm n := by
  unfold a tailTerm
  rw [getD_terms_stable (n := n) (by omega) (by rw [terms_length]; omega)]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, terms_length]
  rfl

private def Omitted (x : ℕ) : Prop := 1 < x ∧ ∀ n, tailTerm n ≠ x

private def Neighbors (x : ℕ) : Set ℕ :=
  {n | (tailTerm n).Coprime x ∧ ω x ≠ ω (tailTerm n)}

-- adapted from `finite_near_missing` in proofs/oeis-a382374.lean
private theorem finite_neighbors {x : ℕ} (hx : Omitted x) : (Neighbors x).Finite := by
  refine Set.Finite.of_injOn (f := fun n => tailTerm (n + 1)) (t := Set.Iic x)
    ?_ ?_ (Set.finite_Iic x)
  · intro n hn
    change (tailTerm n).Coprime x ∧ ω x ≠ ω (tailTerm n) at hn
    change tailTerm (n + 1) ≤ x
    rw [tailTerm_succ]
    refine Nat.sInf_le (s := {m | Eligible (terms n) m}) ⟨Nat.zero_lt_of_lt hx.1, ?_, hn.1, hn.2⟩
    intro hm
    rcases (mem_terms x n).1 hm with h | ⟨j, _, hj⟩
    · exact (ne_of_gt hx.1) h
    · exact hx.2 j hj
  · intro i _ j _ he
    exact Nat.succ.inj (tailTerm_injective he)

private theorem omitted_of_large_neighbor {x : ℕ} (hx : Omitted x) :
    ∃ B, ∀ y > B, 1 < y → y.Coprime x → ω x ≠ ω y → Omitted y := by
  obtain ⟨B, hB⟩ := ((finite_neighbors hx).image tailTerm).bddAbove
  refine ⟨B, fun y hy hy' hc hw => ⟨hy', ?_⟩⟩
  intro n hn
  have h : n ∈ Neighbors x := by
    change (tailTerm n).Coprime x ∧ ω x ≠ ω (tailTerm n)
    rw [hn]
    exact ⟨hc, hw⟩
  exact hy.not_ge (hB ⟨n, h, hn⟩)

private theorem omitted_prime {x : ℕ} (hx : Omitted x) (hw : ω x ≠ 1) :
    ∃ q, q.Prime ∧ Omitted q := by
  obtain ⟨B, hB⟩ := omitted_of_large_neighbor hx
  obtain ⟨q, hq, hp, hc⟩ := prime_above B x (Nat.zero_lt_of_lt hx.1)
  exact ⟨q, hp, hB q hq hp.one_lt hc.symm (by rwa [cardDistinctFactors_apply_prime hp])⟩

private theorem omitted_two {x c : ℕ} (hx : Omitted x) (hw : ω x ≠ 2) (hc : 0 < c) :
    ∃ y, Omitted y ∧ ω y = 2 ∧ c.Coprime y := by
  obtain ⟨B, hB⟩ := omitted_of_large_neighbor hx
  obtain ⟨y, hy, hxy, hyw⟩ := omega_two_above (max B 1) (x * c)
    (Nat.mul_pos (Nat.zero_lt_of_lt hx.1) hc)
  obtain ⟨hxy, hcy⟩ := Nat.coprime_mul_iff_left.mp hxy
  exact ⟨y, hB y (by omega) (by omega) hxy.symm (by rwa [hyw]), hyw, hcy⟩

private theorem late_not_coprime {x : ℕ} (hx : Omitted x) :
    ∃ N, ∀ n ≥ N, ω (tailTerm n) ≠ ω x → ¬ (tailTerm n).Coprime x := by
  obtain ⟨B, hB⟩ := (finite_neighbors hx).bddAbove
  refine ⟨B + 1, fun n hn hw hc => ?_⟩
  have hle : n ≤ B := hB (show n ∈ Neighbors x from ⟨hc, hw.symm⟩)
  omega

private theorem tailTerm_surjective {x : ℕ} (hx : 1 < x) : ∃ n, tailTerm n = x := by
  by_contra! h
  have hox : Omitted x := ⟨hx, h⟩
  obtain ⟨u, hu, huw⟩ : ∃ u, Omitted u ∧ ω u ≠ 1 := by
    by_cases hw : ω x = 1
    · obtain ⟨u, hu, huw, _⟩ :=
        omitted_two (c := 1) hox (by rw [hw]; decide) Nat.one_pos
      exact ⟨u, hu, by rw [huw]; decide⟩
    · exact ⟨x, hox, hw⟩
  obtain ⟨q, hqp, hq⟩ := omitted_prime hu huw
  have hqw : ω q = 1 := cardDistinctFactors_apply_prime hqp
  obtain ⟨v, hv, hvw, huv⟩ :=
    omitted_two hq (by rw [hqw]; decide) (Nat.zero_lt_of_lt hu.1)
  obtain ⟨U, hU⟩ := late_not_coprime hu
  obtain ⟨V, hV⟩ := late_not_coprime hv
  obtain ⟨Q, hQ⟩ := late_not_coprime hq
  -- A late prime power would share its prime with both coprime omissions.
  have no_prime_power (n : ℕ) (hnu : U ≤ n) (hnv : V ≤ n) : ω (tailTerm n) ≠ 1 := by
    intro hw
    obtain ⟨p, k, hp, _, hpow⟩ :=
      (isPrimePow_nat_iff _).1 (cardDistinctFactors_eq_one_iff.1 hw)
    have divides (z : ℕ) (hnc : ¬ (tailTerm n).Coprime z) : p ∣ z := by
      by_contra hd
      apply hnc
      rw [← hpow]
      exact (hp.coprime_iff_not_dvd.mpr hd).pow_left k
    have hpu := divides u (hU n hnu (by rw [hw]; exact huw.symm))
    have hpv := divides v (hV n hnv (by rw [hw, hvw]; decide))
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes huv hpu hpv)
  -- The omitted prime would then divide two consecutive terms.
  let N := max U (max V Q)
  have prime_dvd (n : ℕ) (hn : N ≤ n) : q ∣ tailTerm n := by
    have hnu : U ≤ n := (le_max_left _ _).trans hn
    have hnv : V ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnq : Q ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    by_contra hd
    apply hQ n hnq (by rw [hqw]; exact no_prime_power n hnu hnv)
    exact (hqp.coprime_iff_not_dvd.mpr hd).symm
  exact hqp.ne_one (Nat.eq_one_of_dvd_coprimes (step_spec N).2.2.1
    (prime_dvd N le_rfl) (prime_dvd (N + 1) (Nat.le_succ N)))

end OMA.A372974

theorem OMA.solution : type_of% @OMA.S_oeis_a372974.main := by
  open OMA.S_oeis_a372974 OMA.A372974 in
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    by_cases h : n = 1
    · rw [h, a_one]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [a_add_two]
      exact tailTerm_pos k
  · intro n hn m hm he
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    rcases eq_or_lt_of_le hn with rfl | hn'
    · rcases eq_or_lt_of_le hm with rfl | hm'
      · rfl
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        rw [a_one, a_add_two] at he
        exact (tailTerm_ne_one j he.symm).elim
    · obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
      rcases eq_or_lt_of_le hm with rfl | hm'
      · rw [a_one, a_add_two] at he
        exact (tailTerm_ne_one i he).elim
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        rw [a_add_two, a_add_two] at he
        rw [tailTerm_injective he]
  · intro m hm
    change 1 ≤ m at hm
    rcases eq_or_lt_of_le hm with rfl | hm'
    · exact ⟨1, show 1 ≤ (1 : ℕ) from le_rfl, a_one⟩
    · obtain ⟨k, hk⟩ := tailTerm_surjective hm'
      exact ⟨k + 2, by change 1 ≤ k + 2; omega, (a_add_two k).trans hk⟩
