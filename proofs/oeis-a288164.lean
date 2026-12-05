import OMAStatements.S_oeis_a288164

namespace OMA.S_oeis_a288164
open Finset Filter Asymptotics
open scoped Topology

private lemma prod_bound (s : Finset ℕ) :
    1 + ∑ p ∈ s, (1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have h₁ : 0 ≤ (1 / (p : ℝ)) := by positivity
    have h₂ : 0 ≤ ∑ p ∈ s, (1 / (p : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + 1 / (p : ℝ) by positivity),
      mul_nonneg h₁ h₂]

-- The divergence of the prime reciprocal sum gives moduli with arbitrarily
-- small totient ratios, even when all prime factors must exceed a fixed bound.
private lemma small_totient (b : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, b ≤ p) ∧
      (q.totient : ℝ) ≤ δ * q := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime then 1 / (p : ℝ) else 0
  let g : ℕ → ℝ := fun p => if b ≤ p then f p else 0
  have hg : ¬ Summable g := by
    intro h
    have he : ∀ᶠ p in atTop, g p = f p := by
      filter_upwards [eventually_ge_atTop b] with p hp using if_pos hp
    have hf := (summable_congr_atTop he).mp h
    apply not_summable_one_div_on_primes
    have heq : Set.indicator {p : ℕ | p.Prime} (fun n => (1 : ℝ) / n) = f := by
      funext p
      by_cases hp : p.Prime <;> simp [f, hp]
    rw [heq]
    exact hf
  obtain ⟨N, hN⟩ : ∃ N, δ⁻¹ < ∑ p ∈ range N, g p := by
    by_contra! h
    exact hg (summable_of_sum_range_le (fun p => by dsimp [g, f]; split_ifs <;> positivity) h)
  let s := (range N).filter fun p => b ≤ p ∧ p.Prime
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.2
  have hsum : δ⁻¹ < ∑ p ∈ s, (1 / (p : ℝ)) := by
    rw [sum_filter]
    convert hN using 2 with p
    by_cases hbp : b ≤ p <;> by_cases hpp : p.Prime <;> simp [g, f, hbp, hpp]
  let q := ∏ p ∈ s, p
  have hq : 0 < q := Finset.prod_pos fun p hp => (hs p hp).pos
  have hfac : q.primeFactors = s := Nat.primeFactors_prod hs
  have ht : (q.totient : ℝ) = q * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have hh := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors q)
    simpa [hfac, map_prod] using hh
  refine ⟨q, hq, fun p hp => (mem_filter.mp (hfac ▸ hp)).2.1, ?_⟩
  have hprod : (∏ p ∈ s, (1 + 1 / (p : ℝ))) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ 1 := by
    rw [← prod_mul_distrib]
    apply Finset.prod_le_one
    · intro p hp
      have h : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
      have := inv_le_one_of_one_le₀ h
      rw [one_div]
      positivity
    · intro p hp
      rw [one_div]
      nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
  rw [ht, mul_comm (q : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hnon : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).one_lt.le))
  suffices δ⁻¹ * (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) ≤ 1 by
    simpa using (inv_mul_le_iff₀ hδ).mp this
  calc
    _ ≤ (∏ p ∈ s, (1 + 1 / (p : ℝ))) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith [prod_bound s]) hnon
    _ ≤ 1 := hprod

private lemma coprime_count (q X : ℕ) (hq : 0 < q) :
    ((range X).filter (fun n => q.Coprime n)).card ≤ (X / q + 1) * q.totient := by
  rw [Nat.totient_eq_card_coprime, ← card_range (X / q + 1), ← card_product]
  apply card_le_card_of_injOn (fun n => (n / q, n % q))
  · intro n hn
    obtain ⟨hnX, hnq⟩ := mem_filter.mp hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hnX).le)), ?_⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    change q.Coprime (n % q)
    exact (Nat.coprime_add_mul_right_right q (n % q) (n / q)).mp (by
      rw [mul_comm (n / q), Nat.mod_add_div]; exact hnq)
  · intro n _ m _ h
    have hd : n / q = m / q := congrArg Prod.fst h
    have hm : n % q = m % q := congrArg Prod.snd h
    calc
      n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
      _ = m % q + q * (m / q) := by rw [hd, hm]
      _ = m := Nat.mod_add_div m q

private def few (b k X : ℕ) : Finset ℕ :=
  (range X).filter fun n => (n.primeFactors.filter (b ≤ ·)).card < k

-- A number with fewer than k + 1 eligible factors either avoids the modulus
-- or has fewer than k factors above the modulus.
private lemma few_bound (δ : ℝ) (hδ : 0 < δ) (k b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ((few b k X).card : ℝ) ≤ k * δ * X + C := by
  induction k generalizing b with
  | zero => exact ⟨0, le_rfl, by simp [few]⟩
  | succ k ih =>
    obtain ⟨q, hq, hqb, ht⟩ := small_totient b δ hδ
    obtain ⟨C, hC, hbound⟩ := ih (q + 1)
    refine ⟨C + q.totient + 1, by positivity, fun X => ?_⟩
    have hu : few b (k + 1) X ⊆
        ((range X).filter (fun n => q.Coprime n)) ∪ few (q + 1) k X ∪ {0} := by
      intro n hn
      obtain ⟨hnX, hnk⟩ := mem_filter.mp hn
      by_cases hn0 : n = 0
      · simp [hn0]
      rw [mem_union, mem_union]
      left
      by_cases hc : q.Coprime n
      · exact Or.inl (mem_filter.mpr ⟨hnX, hc⟩)
      right
      obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpq' := Nat.le_of_dvd hq hpq
      have hpb := hqb p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩)
      have hp_mem : p ∈ n.primeFactors.filter (b ≤ ·) :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hpb⟩
      have hsub : insert p (n.primeFactors.filter (q + 1 ≤ ·)) ⊆ n.primeFactors.filter (b ≤ ·) := by
        intro r hr
        rcases mem_insert.mp hr with rfl | hr
        · exact hp_mem
        · obtain ⟨hr, hqr⟩ := mem_filter.mp hr
          exact mem_filter.mpr ⟨hr, by omega⟩
      have hnot : p ∉ n.primeFactors.filter (q + 1 ≤ ·) := by
        simp only [mem_filter]; omega
      have hh := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hh
      exact mem_filter.mpr ⟨hnX, by omega⟩
    have hcard := (card_le_card hu).trans (card_union_le _ _)
    have hu' := card_union_le ((range X).filter (fun n => q.Coprime n)) (few (q + 1) k X)
    have hnat : (few b (k+1) X).card ≤
        (X / q + 1) * q.totient + (few (q+1) k X).card + 1 := by
      rw [card_singleton] at hcard
      have := coprime_count q X hq
      omega
    have hr : ((few b (k+1) X).card : ℝ) ≤
        ((X / q : ℕ) + 1 : ℝ) * q.totient + (few (q+1) k X).card + 1 := by
      exact_mod_cast hnat
    have hd : ((X / q : ℕ) : ℝ) * q ≤ X := by exact_mod_cast Nat.div_mul_le_self X q
    have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ ((X / q : ℕ) : ℝ) by positivity)
    have hmul' := mul_le_mul_of_nonneg_left hd hδ.le
    push_cast
    linarith only [hr, hbound X,
      show ((X / q : ℕ) : ℝ) * q.totient ≤ δ * X by
        calc
          _ ≤ ((X / q : ℕ) : ℝ) * (δ * q) := hmul
          _ = δ * (((X / q : ℕ) : ℝ) * q) := by ring
          _ ≤ _ := hmul']

private def bad (X : ℕ) : Finset ℕ := (range X).filter fun n => n.primeFactors.card < 5

private lemma bad_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ((bad X).card : ℝ) ≤ ε * X + C := by
  obtain ⟨C, hC, h⟩ := few_bound (ε / 5) (by positivity) 5 0
  exact ⟨C, hC, fun X => by simpa [bad, few, show (5 : ℝ) * (ε / 5) = ε by ring] using h X⟩

private def good (m : ℕ) : Prop := 5 ≤ m.primeFactors.card

private instance (m : ℕ) : Decidable (good m) := inferInstanceAs (Decidable (5 ≤ m.primeFactors.card))

private theorem good_pos {m : ℕ} (h : good m) : 0 < m := by
  by_contra! h'
  simp [Nat.eq_zero_of_le_zero h', good] at h

private theorem good_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : good x ∨ good y) : good (x * y) := by
  rcases h with h | h
  · exact h.trans (card_le_card (Nat.primeFactors_mono (dvd_mul_right x y) (by positivity)))
  · exact h.trans (card_le_card (Nat.primeFactors_mono (dvd_mul_left y x) (by positivity)))

private theorem good_multiple (i : ℕ) : good (2310 * (i + 1)) := by
  have h : good 2310 := by
    change 5 ≤ (2310 : ℕ).primeFactors.card
    have hs : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ (2310 : ℕ).primeFactors := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Nat.mem_primeFactors] <;> decide
    exact (show 5 ≤ ({2, 3, 5, 7, 11} : Finset ℕ).card by decide).trans (card_le_card hs)
  exact good_mul (by decide) (by omega) (Or.inl h)

private theorem tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem a_succ (n : ℕ) : a (n + 1) = next (tab n) := by
  simp [a, tab, tab_length]

private theorem tab_map (n : ℕ) : tab n = (List.range n).map (fun i => a (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tab, List.range_succ, List.map_append, ← ih]
    simp [a_succ]

private theorem tab_mem {n i : ℕ} (hi : i < n) : a (i + 1) ∈ tab n := by
  rw [tab_map]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem tab_get (n i : ℕ) (hi : i < n) : (tab n).getD i 0 = a (i + 1) := by
  rw [tab_map]
  rw [List.getD_eq_getElem _ 0 (by simpa : i < ((List.range n).map (fun i => a (i + 1))).length)]
  simp

private def choices (l : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ l ∧
    (2 ≤ l.length → good (l.getD (l.length - 2) 0 * m))}

private theorem available (n : ℕ) :
    ∃ m, m ≤ 2310 * (n + 1) ∧ good m ∧ m ∉ tab n := by
  classical
  by_contra! h
  have hh := card_le_card_of_injOn (s := range (n+1)) (t := (tab n).toFinset)
    (fun i => 2310 * (i+1))
    (fun i hi => List.mem_toFinset.mpr (h _ (by
      have := mem_range.mp hi
      dsimp
      omega) (good_multiple i)))
    (fun i _ j _ hij => by dsimp at hij; omega)
  rw [card_range] at hh
  have := (List.toFinset_card_le (tab n)).trans_eq (tab_length n)
  omega

private theorem next_spec (n : ℕ) :
    a (n+1) ∈ choices (tab n) ∧ a (n+1) ≤ 2310 * (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, hm, hg, hu⟩ := available n
    have hc : m ∈ choices (tab n) := by
      refine ⟨good_pos hg, hu, ?_⟩
      rw [tab_length]
      intro hn
      rw [tab_get n (n - 2) (by omega)]
      exact good_mul ((ih (n-2) (by omega)).1.1) (good_pos hg) (Or.inr hg)
    rw [a_succ]
    change sInf (choices (tab n)) ∈ choices (tab n) ∧ _
    exact ⟨Nat.sInf_mem ⟨m, hc⟩, (Nat.sInf_le hc).trans hm⟩

private theorem greedy {n m : ℕ} (h : m ∈ choices (tab n)) : a (n+1) ≤ m := by
  rw [a_succ]
  exact Nat.sInf_le h

private theorem a_inj : Function.Injective (fun i : ℕ => a (i+1)) := by
  intro i j hij
  change a (i+1) = a (j+1) at hij
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((next_spec j).1.2.1 (hij ▸ tab_mem h))
  · exact h
  · exact False.elim ((next_spec i).1.2.1 (hij.symm ▸ tab_mem h))

-- Every unused good number is admissible, so enough good numbers below X
-- force the next selection below X.
private theorem upper {n X : ℕ} (hX : n + (bad X).card < X) : a (n+1) < X := by
  classical
  let G := (range X).filter good
  have hG : G.card + (bad X).card = X := by
    simpa [G, bad, good, not_le] using card_filter_add_card_filter_not (s := range X) good
  obtain ⟨m, hm, hu⟩ : ∃ m ∈ G, m ∉ tab n := by
    by_contra! h
    have hh := card_le_card (s := G) (t := (tab n).toFinset)
      (fun m hm => List.mem_toFinset.mpr (h m hm))
    have := (List.toFinset_card_le (tab n)).trans_eq (tab_length n)
    omega
  obtain ⟨hmX, hg⟩ := mem_filter.mp hm
  apply (greedy ⟨good_pos hg, hu, ?_⟩).trans_lt (mem_range.mp hmX)
  rw [tab_length]
  intro hn
  rw [tab_get n (n-2) (by omega)]
  exact good_mul ((next_spec (n-2)).1.1) (good_pos hg) (Or.inr hg)

-- At each earlier step with a good predecessor, the eventual value a (n + 1)
-- was admissible. Distinctness bounds the number of such steps by a (n + 1).
private theorem lower (n : ℕ) :
    n - 2 ≤ a (n+1) + (bad (2310 * (n+1) + 1)).card := by
  classical
  let B := (range (n-2)).filter (fun i => ¬ good (a (i+1)))
  let G := (range (n-2)).filter (fun i => good (a (i+1)))
  have hB : B.card ≤ (bad (2310 * (n+1) + 1)).card := by
    apply card_le_card_of_injOn (fun i => a (i+1)) _ (fun i _ j _ h => a_inj h)
    intro i hi
    obtain ⟨hi, hb⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.lt_of_not_ge hb⟩
    have hb := (next_spec i).2
    have := mem_range.mp hi
    dsimp
    omega
  have hG : G.card ≤ a (n+1) := by
    have he : (Icc 1 (a (n+1))).card = a (n+1) := by rw [Nat.card_Icc]; omega
    rw [← he]

    apply card_le_card_of_injOn (fun i => a ((i+2)+1)) _ (fun i _ j _ h => by
      have := a_inj h
      omega)
    intro i hi
    obtain ⟨hi, hg⟩ := mem_filter.mp hi
    have hj : i+2 < n := by have := mem_range.mp hi; omega
    refine mem_Icc.mpr ⟨(next_spec (i+2)).1.1, greedy ⟨(next_spec n).1.1, ?_, ?_⟩⟩
    · rw [tab_map]
      intro h
      obtain ⟨j, hj', he⟩ := List.mem_map.mp h
      have hjn := List.mem_range.mp hj'
      have := a_inj he
      omega
    · rw [tab_length]
      intro _
      rw [tab_get (i+2) (i+2-2) (by omega), Nat.add_sub_cancel]
      exact good_mul (good_pos hg) ((next_spec n).1.1) (Or.inl hg)
  have hsum : G.card + B.card = n-2 := by
    simpa [G, B] using
      (card_filter_add_card_filter_not (s := range (n-2)) (fun i => good (a (i+1))))
  omega

private theorem equivalent :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  have hnz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact_mod_cast (show n ≠ 0 by omega)
  rw [isEquivalent_iff_tendsto_one hnz, Metric.tendsto_nhds]
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨C, hC, hbad⟩ := bad_bound (e / 10000) (by positivity)
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (4 * (C + 4) / e)
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  change 4 * (C + 4) / e ≤ (n+1 : ℕ) at hN
  have hsize := (div_le_iff₀ he).mp hN
  have hn : (0 : ℝ) < (n+1 : ℕ) := by positivity
  let y : ℝ := (1 + e / 2) * (n+1 : ℕ)
  let X : ℕ := ⌊y⌋₊ + 1
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hyX : y < (X : ℝ) := by simpa [X] using Nat.lt_floor_add_one y
  have hXle : (X : ℝ) ≤ 2 * (n+1 : ℕ) + 1 := by
    have h := Nat.floor_le hy
    have h' := mul_le_mul_of_nonneg_right (show 1 + e / 2 ≤ 2 by linarith) hn.le
    simpa only [X, Nat.cast_add, Nat.cast_one] using
      add_le_add_left (h.trans (show y ≤ 2 * (n+1 : ℕ) from h')) (1 : ℝ)
  have hsmall : (e / 10000) * X ≤ (e / 10000) * (2 * (n+1 : ℕ) + 1) :=
    mul_le_mul_of_nonneg_left hXle (by positivity)
  have hX : n + (bad X).card < X := by
    have hb := hbad X
    have hh : (n : ℝ) + ((bad X).card : ℝ) < X := by
      dsimp [y] at hyX
      push_cast at hsize hsmall hyX
      nlinarith only [hsize, hsmall, hyX, hb, he1, mul_pos he hn]
    exact_mod_cast hh
  have hup : (a (n+1) : ℝ) ≤ y := by
    have hh : a (n+1) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.mp (upper hX)
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hy)
  have hlo : (n+1 : ℝ) ≤ (a (n+1) : ℝ) + (e / 2) * (n+1) := by
    have hh := lower n
    have hh' : n+1 ≤ a (n+1) + (bad (2310 * (n+1) + 1)).card + 3 := by omega
    have hc : (n+1 : ℝ) ≤ (a (n+1) : ℝ) + (bad (2310 * (n+1) + 1)).card + 3 := by
      exact_mod_cast hh'
    have hb := hbad (2310 * (n+1) + 1)
    push_cast at hb hsize
    nlinarith only [hc, hb, hsize, he1, mul_pos he hn]
  change dist ((a (n+1) : ℝ) / (n+1 : ℕ)) 1 < ε
  rw [Real.dist_eq, abs_lt]
  have hh : (e / 2) * (n+1 : ℕ) < ε * (n+1 : ℕ) :=
    mul_lt_mul_of_pos_right (by linarith) hn
  constructor
  · have h := (lt_div_iff₀ hn).mpr
        (show (1 - ε) * (n+1 : ℕ) < (a (n+1) : ℝ) by push_cast at *; nlinarith only [hlo, hh])
    linarith
  · have h := (div_lt_iff₀ hn).mpr
        (show (a (n+1) : ℝ) < (1 + ε) * (n+1 : ℕ) by
          dsimp [y] at hup
          nlinarith only [hup, hh])
    linarith

end OMA.S_oeis_a288164

theorem OMA.solution : type_of% @OMA.S_oeis_a288164.main :=
  OMA.S_oeis_a288164.equivalent
