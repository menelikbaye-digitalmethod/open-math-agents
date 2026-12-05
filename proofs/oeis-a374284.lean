import OMAStatements.S_oeis_a374284

namespace OMA.S_oeis_a374284

private abbrev weight (k : ℕ) := k.primeFactors.card
private abbrev rad (k : ℕ) := k.primeFactors.prod id
private noncomputable def term (n : ℕ) := (build n).getLastD 1

private lemma large_multiple {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∃ k ≥ d, d ∣ k ∧ r ≤ weight k := by
  induction r with
  | zero => exact ⟨d, le_rfl, dvd_rfl, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨k, hk, hdk, hr⟩ := ih
    have hk0 : 0 < k := hd.trans_le hk
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (k + 1)
    have hnew : p ∉ k.primeFactors := fun h => by
      have := Nat.le_of_mem_primeFactors h
      omega
    have hw : weight (p * k) = weight k + 1 := by
      change (p * k).primeFactors.card = k.primeFactors.card + 1
      rw [Nat.primeFactors_mul hprime.ne_zero hk0.ne', hprime.primeFactors,
        Finset.singleton_union, Finset.card_insert_of_notMem hnew]
    have hdiv : k ∣ p * k := dvd_mul_left _ _
    exact ⟨p * k, hk.trans (Nat.le_of_dvd (Nat.mul_pos hprime.pos hk0) hdiv),
      hdk.trans hdiv, by omega⟩

private lemma next_spec (l : List ℕ) :
    allowed l (next l) ∧ ∀ k, allowed l k → next l ≤ k := by
  have hex : ∃ k, allowed l k := by
    let B := (l.toFinset.sup id) + 1
    obtain ⟨k, hk, _, hw⟩ := large_multiple (d := B) (by dsimp [B]; omega)
      (weight (l.getLastD 1) + 1)
    refine ⟨k, by dsimp [B] at hk; omega, ?_, Or.inl (show weight (l.getLastD 1) < weight k by omega)⟩
    intro hm
    have hb : k ≤ l.toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
    dsimp [B] at hk
    omega
  exact ⟨Nat.sInf_mem hex, fun k hk => Nat.sInf_le hk⟩

private lemma term_succ (n : ℕ) : term (n + 1) = next (build n) := by
  simp [term, build]

private lemma term_pos (n : ℕ) : 0 < term n := by
  cases n with
  | zero => decide
  | succ n => rw [term_succ]; exact (next_spec _).1.1

private lemma build_mem (k n : ℕ) :
    k ∈ build n ↔ k = 1 ∨ ∃ i ≤ n, term i = k := by
  induction n with
  | zero => simp [build, term, eq_comm]
  | succ n ih =>
    rw [build, List.mem_append, ih, ← term_succ]
    simp only [List.mem_singleton]
    constructor
    · rintro ((h | ⟨i, hi, rfl⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨n + 1, le_rfl, h.symm⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl h)
      · by_cases h : i = n + 1
        · exact Or.inr (congrArg term h)
        · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

private lemma term_ne_one (n : ℕ) : term n ≠ 1 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [term_succ]
    intro h
    exact (next_spec _).1.2.1 ((build_mem _ _).2 (Or.inl h))

private lemma term_injective : Function.Injective term := by
  have hlt (i j : ℕ) (hij : i < j) : term i ≠ term j := by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [term_succ]
    intro he
    exact (next_spec _).1.2.1 ((build_mem _ _).2 (Or.inr ⟨i, by omega, he⟩))
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (hlt _ _ h' h).elim
  · exact h'
  · exact (hlt _ _ h' h.symm).elim

private lemma a_one : a 1 = 1 := by rfl

private lemma a_term (n : ℕ) : a (n + 2) = term n := by
  have hlen (i : ℕ) : (build i).length = i + 2 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [build, ih]
  cases n with
  | zero => rfl
  | succ n =>
    rw [a, show n.succ + 2 - 2 = n.succ by omega,
      show n.succ + 2 - 1 = n + 2 by omega, term_succ,
      List.getD_eq_getElem?_getD, build, List.getElem?_append_right (by rw [hlen]), hlen]
    simp

-- Any fixed bound contains only finitely many terms, so a missing value
-- eventually cannot be an allowed candidate.
private lemma missing (k : ℕ) (hk : 0 < k) (hmiss : ∀ n, k ∉ build n) :
    ∃ N, ∀ n ≥ N, weight k ≤ weight (term n) ∧ ¬ rad k ∣ term n := by
  have hfin : ({i | term i ≤ k} : Set ℕ).Finite :=
    Set.Finite.preimage term_injective.injOn (Set.finite_le_nat k)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun n hn => ?_⟩
  have hnot : ¬ (weight (term n) < weight k ∨ rad k ∣ term n) := by
    intro h
    have hle : term (n + 1) ≤ k := by
      rw [term_succ]
      exact (next_spec _).2 k ⟨hk, hmiss n, h⟩
    have hb : n + 1 ≤ B := hB hle
    omega
  exact ⟨le_of_not_gt fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩

private lemma prefix_bound (f : ℕ → ℕ) (N : ℕ) :
    ∃ B, ∀ i ≤ N, f i ≤ B := by
  obtain ⟨B, hB⟩ := ((Set.finite_le_nat N).image f).bddAbove
  exact ⟨B, fun i hi => hB ⟨i, hi, rfl⟩⟩

-- Large multiples of a missing value are themselves missing. Their weights
-- give arbitrarily large lower bounds on the weight of the tail.
private lemma weight_grows {m : ℕ} (hm : 0 < m) (hmiss : ∀ n, m ∉ build n) :
    ∀ r, ∃ N, ∀ n ≥ N, r ≤ weight (term n) := by
  obtain ⟨M, hM⟩ := missing m hm hmiss
  obtain ⟨B, hB⟩ := prefix_bound term M
  intro r
  obtain ⟨k, hk, hd, hw⟩ :=
    large_multiple (Nat.mul_pos hm (Nat.succ_pos B)) r
  have hkB : B < k := by
    have hb : B + 1 ≤ m * (B + 1) := Nat.le_mul_of_pos_left _ hm
    exact (Nat.lt_succ_self B).trans_le (hb.trans hk)
  have hmk : rad m ∣ k :=
    (Nat.prod_primeFactors_dvd m).trans ((dvd_mul_right _ _).trans hd)
  have hk0 : 0 < k := by omega
  have hmissk (n : ℕ) : k ∉ build n := by
    intro h
    rcases (build_mem k n).1 h with h | ⟨i, _, hi⟩
    · have hm1 : m ≠ 1 := fun he => hmiss 0 ((build_mem m 0).2 (Or.inl he))
      have hmk' : m ∣ k := (dvd_mul_right _ _).trans hd
      exact hm1 (Nat.dvd_one.mp (h ▸ hmk'))
    · by_cases hle : i ≤ M
      · have := hB i hle
        omega
      · exact (hM i (by omega)).2 (hi.symm ▸ hmk)
  obtain ⟨N, hN⟩ := missing k hk0 hmissk
  exact ⟨N, fun n hn => hw.trans (hN n hn).1⟩

private lemma weight_replace {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : t ≠ 0) (hqt : ¬ q ∣ t) : weight (p * t) ≤ weight (q * t) := by
  have hq' : q ∉ t.primeFactors := fun h => hqt (Nat.dvd_of_mem_primeFactors h)
  change (p * t).primeFactors.card ≤ (q * t).primeFactors.card
  rw [Nat.primeFactors_mul hp.ne_zero ht, Nat.primeFactors_mul hq.ne_zero ht,
    hp.primeFactors, hq.primeFactors, Finset.singleton_union, Finset.singleton_union,
    Finset.card_insert_of_notMem hq']
  exact Finset.card_insert_le _ _

private lemma term_surjective {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) :
    ∃ i, term i = m := by
  by_contra! hmiss
  have hg := weight_grows hm (fun n h => by
    rcases (build_mem m n).1 h with h | ⟨i, _, hi⟩
    · exact hm1 h
    · exact hmiss i hi)
  obtain ⟨P, hP⟩ := hg 2
  obtain ⟨B, hB⟩ := prefix_bound term P
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (B + 1)
  have hqmiss (n : ℕ) : q ∉ build n := by
    intro h
    rcases (build_mem q n).1 h with h | ⟨i, _, hi⟩
    · exact hq.ne_one h
    · by_cases hle : i ≤ P
      · have := hB i hle
        omega
      · have hh := hP i (by omega)
        simp [hi, weight, hq.primeFactors] at hh
  obtain ⟨Q, hQ⟩ := missing q hq.pos hqmiss
  have hQ' (i : ℕ) (hi : Q ≤ i) : ¬ q ∣ term i := by
    simpa [rad, hq.primeFactors] using (hQ i hi).2
  obtain ⟨C, hC⟩ := prefix_bound (fun i => weight (term i)) Q
  obtain ⟨R, hR⟩ := hg (max C (q + 1) + 1)
  let N := max Q R
  -- On the tail, replacing a prime p > q by q preserves or increases weight.
  -- The replacement is unused since all earlier multiples of q have weight at most C.
  have hstep (n : ℕ) (hn : N ≤ n) : weight (term (n + 1)) ≤ weight (term n) := by
    by_contra! hinc
    have hlarge := hR (n + 1) (by dsimp [N] at hn; omega)
    have hpEx : ∃ p ∈ (term (n + 1)).primeFactors, q < p := by
      by_contra! h
      have hs : (term (n + 1)).primeFactors ⊆ Finset.range (q + 1) :=
        fun p hp => Finset.mem_range.mpr (by have := h p hp; omega)
      have hc := Finset.card_le_card hs
      rw [Finset.card_range] at hc
      change weight (term (n + 1)) ≤ q + 1 at hc
      omega
    obtain ⟨p, hp, hpq⟩ := hpEx
    obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hp
    have ht0 : 0 < t := by
      have hh := term_pos (n + 1)
      rw [ht] at hh
      exact Nat.pos_of_mul_pos_left hh
    have hqt : ¬ q ∣ t := fun h =>
      hQ' (n + 1) (by dsimp [N] at hn; omega) (ht ▸ h.trans (dvd_mul_left _ _))
    have hw : weight (term (n + 1)) ≤ weight (q * t) := by
      rw [ht]
      exact weight_replace (Nat.prime_of_mem_primeFactors hp) hq ht0.ne' hqt
    have hlt : q * t < term (n + 1) := ht ▸ Nat.mul_lt_mul_of_pos_right hpq ht0
    have hfresh : q * t ∉ build n := by
      intro h
      rcases (build_mem _ _).1 h with he | ⟨i, _, hi⟩
      · exact hq.ne_one (Nat.dvd_one.mp (he ▸ dvd_mul_right q t))
      · by_cases hle : i ≤ Q
        · have hc := hC i hle
          rw [hi] at hc
          omega
        · exact hQ' i (by omega) (hi.symm ▸ dvd_mul_right q t)
    have hall : allowed (build n) (q * t) :=
      ⟨Nat.mul_pos hq.pos ht0, hfresh, Or.inl (lt_of_lt_of_le hinc hw)⟩
    have hmin := (next_spec (build n)).2 _ hall
    rw [← term_succ] at hmin
    omega
  have hbound (j : ℕ) : weight (term (N + j)) ≤ weight (term N) := by
    induction j with
    | zero => simp
    | succ j => exact (hstep (N + j) (by omega)).trans ‹_›
  obtain ⟨S, hS⟩ := hg (weight (term N) + 1)
  have hle := hbound S
  have hge := hS (N + S) (by omega)
  omega

end OMA.S_oeis_a374284

open OMA.S_oeis_a374284

theorem OMA.solution : type_of% @OMA.S_oeis_a374284.main := by
  have index (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ i, n = i + 2 := by
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases index n hn with rfl | ⟨i, rfl⟩
    · simp [a_one]
    · change 1 ≤ a (i + 2)
      rw [a_term]
      exact term_pos i
  · intro n hn m hm he
    rcases index n hn with rfl | ⟨i, rfl⟩ <;>
      rcases index m hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_term] at he
      exact (term_ne_one j he.symm).elim
    · rw [a_one, a_term] at he
      exact (term_ne_one i he).elim
    · rw [a_term, a_term] at he
      rw [term_injective he]
  · intro m hm
    by_cases h : m = 1
    · exact ⟨1, by simp, a_one.trans h.symm⟩
    · obtain ⟨i, hi⟩ := term_surjective hm h
      exact ⟨i + 2, by change 1 ≤ i + 2; omega, (a_term i).trans hi⟩
