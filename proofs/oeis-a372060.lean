import OMAStatements.S_oeis_a372060

namespace OMA.A372060Proof

open S_oeis_a372060

private def hits (x y : ℕ) : Prop := x &&& y ≠ 0

private theorem hits_iff {x y : ℕ} :
    hits x y ↔ ∃ j, x.testBit j = true ∧ y.testBit j = true := by
  classical
  unfold hits
  constructor
  · intro h
    by_contra! hn
    apply h
    apply Nat.zero_of_testBit_eq_false
    intro j
    rw [Nat.testBit_land]
    cases hx : x.testBit j <;> simp [hx, hn j]
  · rintro ⟨j, hx, hy⟩ h
    have := congrArg (fun v : ℕ => v.testBit j) h
    simp [hx, hy] at this

private theorem hit_pow {x j : ℕ} : hits (2 ^ j) x ↔ x.testBit j = true := by
  simp [hits, Nat.two_pow_and]

private theorem bit_le {x j : ℕ} (h : x.testBit j = true) : 2 ^ j ≤ x := by
  by_contra! hl
  simp [Nat.testBit_eq_false_of_lt hl] at h

private theorem pow_large (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (terms n).getD 0 0

private theorem a_next (n : ℕ) : a (n + 3) = next (terms n) := by
  simp [a, terms]

private theorem terms_second (n : ℕ) : (terms n).getD 1 0 = a (n + 1) := by
  cases n <;> rfl

private theorem terms_length (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem mem_terms (n x : ℕ) :
    x ∈ terms n ↔ ∃ i ≤ n + 2, a i = x := by
  induction n with
  | zero =>
    constructor
    · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
  | succ n ih =>
    rw [terms, List.mem_cons, ih, ← a_next]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n + 3, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = n + 3
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem a_eq_c (n : ℕ) : a n = c n := by
  have aux (k i : ℕ) (hi : i ≤ k + 2) : (terms k).reverse.getD i 0 = a i := by
    induction k with
    | zero =>
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    | succ k ih =>
      rw [terms, List.reverse_cons]
      by_cases h : i < k + 3
      · rw [List.getD_append _ _ _ _ (by simpa [terms_length] using h)]
        exact ih (by omega)
      · have he : i = k + 3 := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by simp [terms_length])]
        simp [terms_length, a_next]
  exact (aux n n (by omega)).symm

private theorem prefix_bound (N : ℕ) : ∃ B : ℕ, ∀ i < N, a i < B := by
  induction N with
  | zero => exact ⟨0, by omega⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (a N + 1), fun i hi => ?_⟩
    by_cases h : i = N
    · subst i
      omega
    · have := hB i (by omega)
      omega

private theorem step (i : ℕ) (hi : 1 ≤ i) (hx : a i ≠ 0)
    (hd : ¬ hits (a i) (a (i + 1))) :
    (∀ k ≤ i + 1, a (i + 2) ≠ a k) ∧
    hits (a (i + 2)) (a i) ∧ ¬ hits (a (i + 2)) (a (i + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨B, hB⟩ := prefix_bound (n + 3)
  -- Adding a bit above the prefix bound produces an unused eligible value.
  let p := 2 ^ (B + a (n + 2))
  have hp : B + a (n + 2) < p := pow_large _
  have hbit : p.testBit (B + a (n + 2)) = true := by simp [p]
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hx
  let S : Set ℕ := {m | m ∉ terms n ∧ hits m (a (n + 1)) ∧ m &&& a (n + 2) = 0}
  have hS : S.Nonempty := by
    refine ⟨a (n + 1) ||| p, ?_, ?_, ?_⟩
    · intro hm
      have hle : p ≤ a (n + 1) ||| p :=
        bit_le (j := B + a (n + 2)) (by simp [hbit])
      obtain ⟨k, hk, he⟩ := (mem_terms _ _).mp hm
      rw [← he] at hle
      have := hB k (by omega)
      omega
    · exact hits_iff.mpr ⟨j, by simp [hj], hj⟩
    · apply not_not.mp
      intro hh
      obtain ⟨k, hk, hy⟩ := hits_iff.mp hh
      rw [Nat.testBit_lor, Bool.or_eq_true] at hk
      rcases hk with hk | hk
      · exact hd (hits_iff.mpr ⟨k, hk, hy⟩)
      · have he : k = B + a (n + 2) := by
          by_contra hn
          simp [p, Nat.testBit_two_pow_of_ne, Ne.symm hn] at hk
        subst k
        have := bit_le hy
        change p ≤ a (n + 2) at this
        omega
  have hn : a (n + 3) ∈ S := by
    rw [a_next, next, terms_second]
    change sInf S ∈ S
    exact csInf_mem hS
  obtain ⟨hf, hh, hz⟩ := hn
  exact ⟨fun k hk he => hf ((mem_terms _ _).mpr ⟨k, hk, he.symm⟩), hh, fun h => h hz⟩

private theorem greedy (i : ℕ) (hi : 1 ≤ i) {m : ℕ}
    (hf : ∀ k ≤ i + 1, a k ≠ m) (hh : hits m (a i))
    (hd : ¬ hits m (a (i + 1))) : a (i + 2) ≤ m := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [a_next, next, terms_second]
  exact csInf_le' ⟨fun hm => by
    obtain ⟨k, hk, he⟩ := (mem_terms _ _).mp hm
    exact hf k hk he, hh, not_not.mp hd⟩

private theorem invariants (i : ℕ) (hi : 1 ≤ i) :
    a i ≠ 0 ∧ a (i + 1) ≠ 0 ∧ ¬ hits (a i) (a (i + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  clear hi
  induction n with
  | zero => simp [a, terms, hits]
  | succ n ih =>
    obtain ⟨hf, _, hd⟩ := step (n + 1) (by omega) ih.1 ih.2.2
    refine ⟨ih.2.1, hf 0 (by omega), ?_⟩
    simpa [hits, Nat.land_comm] using hd

private theorem fresh {i k : ℕ} (h : k < i) : a i ≠ a k := by
  rcases i with _ | _ | _ | i
  · omega
  · have : k = 0 := by omega
    subst k
    decide
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have hv := invariants (i + 1) (by omega)
    exact (step _ (by omega) hv.1 hv.2.2).1 k (by omega)

private theorem inj : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hl | he | hg
  · exact False.elim (fresh hl h.symm)
  · exact he
  · exact False.elim (fresh hg h)


private theorem disjoint (i : ℕ) (hi : 1 ≤ i) {j : ℕ}
    (h : (a i).testBit j = true) : ¬ hits (2 ^ j) (a (i + 1)) :=
  fun hh => (invariants i hi).2.2 (hits_iff.mpr ⟨j, h, hit_pow.mp hh⟩)

private theorem late (b : ℕ) : ∃ N : ℕ, ∀ i ≥ N, b < a i := by
  induction b with
  | zero =>
    exact ⟨1, fun i hi => Nat.pos_of_ne_zero (invariants i hi).1⟩
  | succ b ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ i, a i = b + 1
    · obtain ⟨k, hk⟩ := h
      refine ⟨max N (k + 1), fun i hi => ?_⟩
      have hl := hN i (by omega)
      have hn := fresh (show k < i by omega)
      rw [hk] at hn
      omega
    · refine ⟨N, fun i hi => ?_⟩
      have hl := hN i hi
      have hn : a i ≠ b + 1 := fun he => h ⟨i, he⟩
      omega

private theorem missing_avoided {m : ℕ} (hm : ∀ i, a i ≠ m) :
    ∃ N : ℕ, ∀ i ≥ N, ¬ hits m (a i) := by
  obtain ⟨N, hN⟩ := late m
  -- Once the terms exceed m, a hit followed by a miss would make m eligible.
  have advance (i : ℕ) (hi : i ≥ max N 1) :
      hits m (a i) → hits m (a (i + 1)) := by
    intro hh
    by_contra hd
    have hg := greedy i (by omega) (fun k _ => hm k) hh hd
    have hl := hN (i + 2) (by omega)
    omega
  refine ⟨max N 1, fun i hi hh => ?_⟩
  have hall (k : ℕ) (hk : i ≤ k) : hits m (a k) := by
    obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
    clear hk
    induction d with
    | zero => exact hh
    | succ d ih => exact advance (i + d) (by omega) ih
  obtain ⟨B, hB⟩ := prefix_bound i
  let J := max B m
  have hJ : J < 2 ^ J := pow_large J
  obtain ⟨K, hK⟩ := late (2 ^ J)
  -- If every term in the tail hits m, sufficiently large powers of two are
  -- missing. They give strict bounds on the next term two positions later.
  have decrease (k : ℕ) (hk : max i K ≤ k) : a (k + 2) < a k := by
    have hl : 2 ^ J < a k := hK k (by omega)
    obtain ⟨j, hj, hb⟩ : ∃ j ≥ J, (a k).testBit j = true := by
      by_contra! hn
      have hc : a k < 2 ^ J := by
        apply Nat.lt_of_testBit J
        · simpa using hn J le_rfl
        · simp
        · intro t ht
          simp [hn t (by omega), Nat.testBit_two_pow_of_ne (show J ≠ t by omega)]
      omega
    have hp : 2 ^ J ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    have hdis : ¬ hits m (2 ^ j) := by
      rw [hits, Nat.land_comm, ← hits, hit_pow]
      have hlt : m < 2 ^ j := by
        have : m ≤ J := le_max_right _ _
        omega
      simp [Nat.testBit_eq_false_of_lt hlt]
    have hmissing (t : ℕ) : a t ≠ 2 ^ j := by
      intro he
      by_cases ht : t < i
      · have := hB t ht
        have : B ≤ J := le_max_left _ _
        omega
      · exact hdis (he ▸ hall t (by omega))
    have hki : 1 ≤ k := by omega
    have hg := greedy k hki (fun t _ => hmissing t) (hit_pow.mpr hb) (disjoint k hki hb)
    exact (lt_of_le_of_ne hg (hmissing _)).trans_le (bit_le hb)
  let P := fun v => ∃ k ≥ max i K, a k = v
  have hP : ∃ v, P v := ⟨a (max i K), max i K, le_rfl, rfl⟩
  classical
  obtain ⟨k, hk, he⟩ := Nat.find_spec hP
  exact (Nat.find_min hP (by rw [← he]; exact decrease k hk))
    ⟨k + 2, by omega, rfl⟩

private theorem eventual_bits {m : ℕ} (hm : ∀ i, a i ≠ m) (j : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, (a i).testBit j = false := by
  obtain ⟨N, hN⟩ := missing_avoided hm
  have hm0 : m ≠ 0 := by simpa [a, eq_comm] using hm 0
  obtain ⟨r, hr, _⟩ := Nat.exists_most_significant_bit hm0
  obtain ⟨B, hB⟩ := prefix_bound N
  -- The bit r excludes w from the tail, and the bit B excludes it from the prefix.
  let w := (2 ^ r ||| 2 ^ j) ||| 2 ^ B
  have wr : w.testBit r = true := by simp [w]
  have wj : w.testBit j = true := by simp [w]
  have wb : w.testBit B = true := by simp [w]
  have hw (i : ℕ) : a i ≠ w := by
    intro he
    by_cases hi : i < N
    · have := hB i hi
      have := bit_le wb
      have := pow_large B
      omega
    · exact hN i (by omega) (hits_iff.mpr ⟨r, hr, he ▸ wr⟩)
  obtain ⟨M, hM⟩ := missing_avoided hw
  refine ⟨M, fun i hi => ?_⟩
  cases hb : (a i).testBit j
  · rfl
  · exact (hM i hi (hits_iff.mpr ⟨j, wj, hb⟩)).elim

private theorem eventual_small_bits {m : ℕ} (hm : ∀ i, a i ≠ m) (B : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≤ B, (a i).testBit j = false := by
  induction B with
  | zero =>
    obtain ⟨N, hN⟩ := eventual_bits hm 0
    exact ⟨N, fun i hi j hj => by simpa [show j = 0 by omega] using hN i hi⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := eventual_bits hm (B + 1)
    refine ⟨max N M, fun i hi j hj => ?_⟩
    by_cases h : j = B + 1
    · subst j
      exact hM i (by omega)
    · exact hN i (by omega) j (by omega)

private theorem surj : Function.Surjective a := by
  classical
  intro m
  by_contra! hm
  obtain ⟨N, hN⟩ := eventual_bits hm 0
  obtain ⟨B, hB⟩ := prefix_bound N
  obtain ⟨M, hM⟩ := eventual_small_bits hm B
  let i := max (max N M) 1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hiN : N ≤ i := by dsimp [i]; omega
  have hiM : M ≤ i := by dsimp [i]; omega
  have hx : ∃ t, (a i).testBit t = true := Nat.exists_testBit_of_ne_zero (invariants i hi).1
  let j := Nat.find hx
  have hj : (a i).testBit j = true := Nat.find_spec hx
  have hjB : B < j := by
    by_contra! h
    rw [hM i hiM j h] at hj
    contradiction
  have hj0 : 0 < j := by omega
  let w := 1 ||| 2 ^ j
  have wj : w.testBit j = true := by simp [w]
  have w0 : w.testBit 0 = true := by
    change (1 ||| 2 ^ j).testBit 0 = true
    rw [Nat.testBit_lor, Nat.testBit_one_zero]
    rfl
  have hw : w = 2 ^ j + 1 := by
    rw [show w = 1 ||| 2 ^ j from rfl,
      Nat.or_two_pow_eq_add_of_lt (Nat.one_lt_two_pow (by omega : j ≠ 0)), Nat.add_comm]
  have missing (k : ℕ) : a k ≠ w := by
    intro he
    by_cases hk : k < N
    · have := hB k hk
      have := pow_large j
      omega
    · have := hN k (by omega)
      rw [he, w0] at this
      contradiction
  have eligible {k : ℕ} (hk : k ≥ i) (hb : (a k).testBit j = true) :
      a (k + 2) ≤ w := by
    have hk1 : 1 ≤ k := by omega
    apply greedy k hk1 (fun t _ => missing t) (hits_iff.mpr ⟨j, wj, hb⟩)
    intro hh
    obtain ⟨t, ht, ha⟩ := hits_iff.mp hh
    have ht' : (1 : ℕ).testBit t = true ∨ (2 ^ j).testBit t = true := by
      simpa only [w, Nat.testBit_lor, Bool.or_eq_true] using ht
    rcases ht' with h0 | hp
    · have : t = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
      subst t
      rw [hN (k + 1) (by omega)] at ha
      contradiction
    · have : t = j := by
        by_contra hn
        simp [Nat.testBit_two_pow_of_ne (Ne.symm hn)] at hp
      subst t
      exact disjoint k hk1 hb (hit_pow.mpr ha)
  have lower {k : ℕ} (hk : 1 ≤ k)
      (least : ∀ t, (a k).testBit t = true → j ≤ t) : 2 ^ j ≤ a (k + 2) := by
    have h := (step k hk (invariants k hk).1 (invariants k hk).2.2).2.1
    obtain ⟨t, ha, hb⟩ := hits_iff.mp h
    exact (Nat.pow_le_pow_right (by decide) (least t hb)).trans (bit_le ha)
  -- The unused odd value 2^j + 1 bounds both steps. The required overlap
  -- gives the lower bound 2^j, so both steps would have to select 2^j.
  have he : a (i + 2) = 2 ^ j := by
    have hu := eligible le_rfl hj
    have hl := lower hi (fun t ht => Nat.find_min' hx ht)
    have hn := missing (i + 2)
    omega
  have hb : (a (i + 2)).testBit j = true := by rw [he]; simp
  have hu := eligible (show i ≤ i + 2 by omega) hb
  have hl := lower (k := i + 2) (by omega) (fun t ht => by
    rw [he] at ht
    by_contra! hn
    simp [Nat.testBit_two_pow_of_ne (show j ≠ t by omega)] at ht)
  have hn := missing (i + 2 + 2)
  have hf := fresh (show i + 2 < i + 2 + 2 by omega)
  omega

theorem bijective : Function.Bijective c := by
  have he : a = c := funext a_eq_c
  rw [← he]
  exact ⟨inj, surj⟩

end OMA.A372060Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372060.main :=
  OMA.A372060Proof.bijective
