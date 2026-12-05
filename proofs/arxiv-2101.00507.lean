import OMAStatements.S_arxiv_2101_00507
import Mathlib

/-!
# arxiv-2101.00507: the minimum number of copies of `K_{1,2}` in a `K_s`-saturated graph

`sat(n, K_{1,2}, K_s) = (s - 2) C(n - 1, 2) + (n - s + 2) C(s - 2, 2)` for `n ≥ s ≥ 4`.

* The number of copies of `K_{1,2}` in `G` is `∑ v, C(deg v, 2)` (`copies_eq`).
* Upper bound: the first `s - 2` vertices joined to everything (`G0`) is `K_s`-saturated.
* Lower bound. For every non-adjacent pair fix an `s`-clique of `G + uv`. A weighted form of
  Bollobás's two families inequality for pairs (`bollobas_pairs`, by induction on the size of the
  ground set) shows that a family of pairs `{a i, b i}` inside `k`-sets `K i ⊆ X`, with no other
  pair of the family inside `K i`, has at most `C(|X| - k + 2, 2)` members. Applied to all
  non-adjacent pairs it gives the Erdős–Hajnal–Moon bound (`ehm`); applied inside the neighbourhood
  of each vertex `v`, to the pairs whose clique passes through `v`, and summed over `v`, it gives
  the degree-sum inequality of Kim, Kim, Kostochka and O (`kkko`):
  `(s - 2) · 2 · #nonedges ≤ ∑ v, (deg v + 2 - s) (deg v + 3 - s)`.
  Together with `∑ v, deg v = n (n - 1) - 2 · #nonedges` these two bounds give the claim
  (`final_arith`).
-/

namespace Sat

open OMA.S_arxiv_2101_00507

theorem inner_sum {α : Type*} [DecidableEq α] (m : ℕ) (X K : Finset α) (p q : α)
    (hX : X.card = m + 1) (hpq : p ≠ q) (hp : p ∈ K) (hq : q ∈ K) (hK : K ⊆ X)
    (hlt : K.card ≤ m) :
    ∑ x ∈ X, (if p ≠ x ∧ q ≠ x then
        (2 : ℚ) / (((m : ℚ) - ((K.erase x).card : ℚ) + 1) * ((m : ℚ) - ((K.erase x).card : ℚ) + 2))
        else 0) =
      (m + 1 : ℚ) * (2 / (((m + 1 : ℚ) - (K.card : ℚ) + 1) * ((m + 1 : ℚ) - (K.card : ℚ) + 2))) := by
  have hK2 : 2 ≤ K.card := by
    have hsub : ({p, q} : Finset α) ⊆ K := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hpq] at hc
    exact hc
  have h1 : ∀ x ∈ X \ K, (if p ≠ x ∧ q ≠ x then
        (2 : ℚ) / (((m : ℚ) - ((K.erase x).card : ℚ) + 1) * ((m : ℚ) - ((K.erase x).card : ℚ) + 2))
        else 0) =
      2 / (((m : ℚ) - (K.card : ℚ) + 1) * ((m : ℚ) - (K.card : ℚ) + 2)) := by
    intro x hx
    have hxK : x ∉ K := (Finset.mem_sdiff.mp hx).2
    have hpx : p ≠ x := fun h => hxK (h ▸ hp)
    have hqx : q ≠ x := fun h => hxK (h ▸ hq)
    rw [if_pos ⟨hpx, hqx⟩, Finset.erase_eq_of_notMem hxK]
  have h2 : ∀ x ∈ K, (if p ≠ x ∧ q ≠ x then
        (2 : ℚ) / (((m : ℚ) - ((K.erase x).card : ℚ) + 1) * ((m : ℚ) - ((K.erase x).card : ℚ) + 2))
        else 0) =
      if p ≠ x ∧ q ≠ x then
        2 / (((m + 1 : ℚ) - (K.card : ℚ) + 1) * ((m + 1 : ℚ) - (K.card : ℚ) + 2)) else 0 := by
    intro x hx
    by_cases h : p ≠ x ∧ q ≠ x
    · rw [if_pos h, if_pos h, Finset.card_erase_of_mem hx, Nat.cast_sub (by omega : 1 ≤ K.card)]
      have e1 : (m : ℚ) - ((K.card : ℚ) - ((1 : ℕ) : ℚ)) + 1 = (m + 1 : ℚ) - (K.card : ℚ) + 1 := by
        push_cast
        ring
      have e2 : (m : ℚ) - ((K.card : ℚ) - ((1 : ℕ) : ℚ)) + 2 = (m + 1 : ℚ) - (K.card : ℚ) + 2 := by
        push_cast
        ring
      rw [e1, e2]
    · rw [if_neg h, if_neg h]
  have c1 : (X \ K).card = m + 1 - K.card := by
    rw [Finset.card_sdiff_of_subset hK, hX]
  have c2 : (K.filter (fun x => p ≠ x ∧ q ≠ x)).card = K.card - 2 := by
    have e : K.filter (fun x => p ≠ x ∧ q ≠ x) = (K.erase p).erase q := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, h3, h4⟩
        exact ⟨Ne.symm h4, Ne.symm h3, hx⟩
      · rintro ⟨h4, h3, hx⟩
        exact ⟨hx, Ne.symm h3, Ne.symm h4⟩
    rw [e, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  rw [← Finset.sum_sdiff hK, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const,
    ← Finset.sum_filter, Finset.sum_const, c1, c2, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (by omega : K.card ≤ m + 1), Nat.cast_sub hK2]
  have hk : (K.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast hlt
  have n1 : (m : ℚ) - (K.card : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) < (m : ℚ) - (K.card : ℚ) + 1 := by linarith
    exact ne_of_gt this
  have n2 : (m : ℚ) - (K.card : ℚ) + 2 ≠ 0 := by
    have : (0 : ℚ) < (m : ℚ) - (K.card : ℚ) + 2 := by linarith
    exact ne_of_gt this
  have n3 : (m + 1 : ℚ) - (K.card : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) < (m + 1 : ℚ) - (K.card : ℚ) + 1 := by linarith
    exact ne_of_gt this
  have n4 : (m + 1 : ℚ) - (K.card : ℚ) + 2 ≠ 0 := by
    have : (0 : ℚ) < (m + 1 : ℚ) - (K.card : ℚ) + 2 := by linarith
    exact ne_of_gt this
  have e3 : (m + 1 : ℚ) - (K.card : ℚ) + 1 = (m : ℚ) - (K.card : ℚ) + 2 := by ring
  push_cast
  rw [e3] at n3 ⊢
  field_simp
  ring

/-- Weighted Bollobás inequality for a family of pairs `{a i, b i}` with sets `K i` containing
them, such that no other pair of the family lies inside `K i`. -/
theorem bollobas_pairs {α ι : Type*} [DecidableEq α] [DecidableEq ι] :
    ∀ (m : ℕ) (X : Finset α) (I : Finset ι) (a b : ι → α) (K : ι → Finset α),
      X.card = m →
      (∀ i ∈ I, a i ≠ b i ∧ a i ∈ K i ∧ b i ∈ K i ∧ K i ⊆ X) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (a j ∈ K i ∧ b j ∈ K i)) →
      ∑ i ∈ I, (2 : ℚ) / (((m : ℚ) - ((K i).card : ℚ) + 1) * ((m : ℚ) - ((K i).card : ℚ) + 2)) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro X I a b K hX h1 h2
    have hI : I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have h := (h1 i hi).2.2.2 (h1 i hi).2.1
      rw [Finset.card_eq_zero.mp hX] at h
      exact absurd h (Finset.notMem_empty _)
    rw [hI, Finset.sum_empty]
    exact zero_le_one
  | succ m ih =>
    intro X I a b K hX h1 h2
    by_cases hfull : ∃ i₀ ∈ I, K i₀ = X
    · obtain ⟨i₀, hi₀, hK⟩ := hfull
      have hI : I = {i₀} := by
        ext j
        rw [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hne
          apply h2 i₀ hi₀ j hj (Ne.symm hne)
          rw [hK]
          exact ⟨(h1 j hj).2.2.2 (h1 j hj).2.1, (h1 j hj).2.2.2 (h1 j hj).2.2.1⟩
        · intro hj
          rw [hj]
          exact hi₀
      rw [hI, Finset.sum_singleton, hK, hX]
      push_cast
      norm_num
    · push_neg at hfull
      have hlt : ∀ i ∈ I, (K i).card ≤ m := by
        intro i hi
        have hss : K i ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨(h1 i hi).2.2.2, hfull i hi⟩
        have hc := Finset.card_lt_card hss
        omega
      have hx : ∀ x ∈ X, ∑ i ∈ I.filter (fun i => a i ≠ x ∧ b i ≠ x),
          (2 : ℚ) / (((m : ℚ) - (((K i).erase x).card : ℚ) + 1) *
            ((m : ℚ) - (((K i).erase x).card : ℚ) + 2)) ≤ 1 := by
        intro x hxX
        apply ih (X.erase x) (I.filter (fun i => a i ≠ x ∧ b i ≠ x)) a b (fun i => (K i).erase x)
        · rw [Finset.card_erase_of_mem hxX, hX, Nat.add_sub_cancel]
        · intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨hiI, hax, hbx⟩ := hi
          obtain ⟨hab, haK, hbK, hKX⟩ := h1 i hiI
          exact ⟨hab, Finset.mem_erase.mpr ⟨hax, haK⟩, Finset.mem_erase.mpr ⟨hbx, hbK⟩,
            Finset.erase_subset_erase x hKX⟩
        · intro i hi j hj hij h34
          exact h2 i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
            ⟨Finset.mem_of_mem_erase h34.1, Finset.mem_of_mem_erase h34.2⟩
      have hsum : ∑ x ∈ X, ∑ i ∈ I.filter (fun i => a i ≠ x ∧ b i ≠ x),
          (2 : ℚ) / (((m : ℚ) - (((K i).erase x).card : ℚ) + 1) *
            ((m : ℚ) - (((K i).erase x).card : ℚ) + 2)) ≤ (m + 1 : ℚ) := by
        calc _ ≤ ∑ x ∈ X, (1 : ℚ) := Finset.sum_le_sum hx
          _ = (m + 1 : ℚ) := by
            rw [Finset.sum_const, hX]
            simp
      have hswap : ∑ x ∈ X, ∑ i ∈ I.filter (fun i => a i ≠ x ∧ b i ≠ x),
          (2 : ℚ) / (((m : ℚ) - (((K i).erase x).card : ℚ) + 1) *
            ((m : ℚ) - (((K i).erase x).card : ℚ) + 2)) =
          (m + 1 : ℚ) * ∑ i ∈ I, (2 : ℚ) / (((m + 1 : ℚ) - ((K i).card : ℚ) + 1) *
            ((m + 1 : ℚ) - ((K i).card : ℚ) + 2)) := by
        have e : ∀ x ∈ X, ∑ i ∈ I.filter (fun i => a i ≠ x ∧ b i ≠ x),
            (2 : ℚ) / (((m : ℚ) - (((K i).erase x).card : ℚ) + 1) *
              ((m : ℚ) - (((K i).erase x).card : ℚ) + 2)) =
            ∑ i ∈ I, (if a i ≠ x ∧ b i ≠ x then
              (2 : ℚ) / (((m : ℚ) - (((K i).erase x).card : ℚ) + 1) *
                ((m : ℚ) - (((K i).erase x).card : ℚ) + 2)) else 0) :=
          fun x _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl e, Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hab, haK, hbK, hKX⟩ := h1 i hi
        exact inner_sum m X (K i) (a i) (b i) hX hab haK hbK hKX (hlt i hi)
      rw [hswap] at hsum
      have hpos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
      have h3 : (m + 1 : ℚ) * ∑ i ∈ I, (2 : ℚ) / (((m + 1 : ℚ) - ((K i).card : ℚ) + 1) *
            ((m + 1 : ℚ) - ((K i).card : ℚ) + 2)) ≤ (m + 1 : ℚ) * 1 := by
        rw [mul_one]
        exact hsum
      have h4 := le_of_mul_le_mul_left h3 hpos
      push_cast
      exact h4

/-- Uniform consequence: at most `C(|X| - k + 2, 2)` pairs. -/
theorem pairs_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι] (X : Finset α) (I : Finset ι)
    (a b : ι → α) (K : ι → Finset α) (k : ℕ)
    (h1 : ∀ i ∈ I, a i ≠ b i ∧ a i ∈ K i ∧ b i ∈ K i ∧ K i ⊆ X ∧ (K i).card = k)
    (h2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (a j ∈ K i ∧ b j ∈ K i)) :
    2 * I.card ≤ (X.card + 1 - k) * (X.card + 2 - k) := by
  rcases Finset.eq_empty_or_nonempty I with hI | ⟨i₀, hi₀⟩
  · rw [hI, Finset.card_empty]
    exact Nat.zero_le _
  · have hk : k ≤ X.card := by
      have h := Finset.card_le_card (h1 i₀ hi₀).2.2.2.1
      rw [(h1 i₀ hi₀).2.2.2.2] at h
      exact h
    have hb := bollobas_pairs X.card X I a b K rfl
      (fun i hi => ⟨(h1 i hi).1, (h1 i hi).2.1, (h1 i hi).2.2.1, (h1 i hi).2.2.2.1⟩) h2
    have e : ∀ i ∈ I, (2 : ℚ) / (((X.card : ℚ) - ((K i).card : ℚ) + 1) *
        ((X.card : ℚ) - ((K i).card : ℚ) + 2)) =
        2 / (((X.card : ℚ) - (k : ℚ) + 1) * ((X.card : ℚ) - (k : ℚ) + 2)) := by
      intro i hi
      rw [(h1 i hi).2.2.2.2]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul] at hb
    have hkq : (k : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast hk
    have p1 : (0 : ℚ) < (X.card : ℚ) - (k : ℚ) + 1 := by linarith
    have p2 : (0 : ℚ) < (X.card : ℚ) - (k : ℚ) + 2 := by linarith
    have hq : (2 : ℚ) * (I.card : ℚ) ≤
        ((X.card : ℚ) - (k : ℚ) + 1) * ((X.card : ℚ) - (k : ℚ) + 2) := by
      have hden : (0 : ℚ) < ((X.card : ℚ) - (k : ℚ) + 1) * ((X.card : ℚ) - (k : ℚ) + 2) :=
        mul_pos p1 p2
      rw [mul_div_assoc', div_le_one hden] at hb
      linarith
    have e1 : ((X.card + 1 - k : ℕ) : ℚ) = (X.card : ℚ) - (k : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have e2 : ((X.card + 2 - k : ℕ) : ℚ) = (X.card : ℚ) - (k : ℚ) + 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hq' : ((2 * I.card : ℕ) : ℚ) ≤ (((X.card + 1 - k) * (X.card + 2 - k) : ℕ) : ℚ) := by
      push_cast
      rw [e1, e2]
      exact hq
    exact_mod_cast hq'

open Classical in
/-- Neighbourhood of a vertex. -/
noncomputable def nb {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G.Adj v u)

open Classical in
/-- Non-adjacent pairs, listed once (smaller vertex first). -/
noncomputable def nonE {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ ¬ G.Adj p.1 p.2)

theorem mem_nb {n : ℕ} (G : SimpleGraph (Fin n)) (v u : Fin n) : u ∈ nb G v ↔ G.Adj v u := by
  unfold nb
  simp

theorem mem_nonE {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) :
    p ∈ nonE G ↔ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 := by
  unfold nonE
  simp

theorem exists_clique {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (hG : KSaturated G s)
    (p : Fin n × Fin n) :
    ∃ t : Finset (Fin n), p ∈ nonE G → (t.card = s ∧ p.1 ∈ t ∧ p.2 ∈ t ∧
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
        (G.Adj x y ∨ (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1))) := by
  by_cases hp : p ∈ nonE G
  · rw [mem_nonE] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp.1
    have h := hG.2 p.1 p.2 hne hp.2
    unfold SimpleGraph.CliqueFree at h
    push_neg at h
    obtain ⟨t, ht⟩ := h
    have hadj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
        (G.Adj x y ∨ (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)) := by
      intro x hx y hy hxy
      have h1 := ht.isClique (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.1
    have hmem : p.1 ∈ t ∧ p.2 ∈ t := by
      by_contra hcon
      apply hG.1 t
      refine ⟨?_, ht.card_eq⟩
      intro x hx y hy hxy
      rcases hadj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy with h1 | h1 | h1
      · exact h1
      · exfalso
        apply hcon
        exact ⟨h1.1 ▸ Finset.mem_coe.mp hx, h1.2 ▸ Finset.mem_coe.mp hy⟩
      · exfalso
        apply hcon
        exact ⟨h1.2 ▸ Finset.mem_coe.mp hy, h1.1 ▸ Finset.mem_coe.mp hx⟩
    exact ⟨t, fun _ => ⟨ht.card_eq, hmem.1, hmem.2, hadj⟩⟩
  · exact ⟨∅, fun h => absurd h hp⟩

/-- No other non-adjacent pair lies inside the completing clique of `p`. -/
theorem cross {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n × Fin n) (t : Finset (Fin n))
    (hp : p ∈ nonE G) (hq : q ∈ nonE G) (hpq : p ≠ q)
    (ht : ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
        (G.Adj x y ∨ (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1))) :
    ¬ (q.1 ∈ t ∧ q.2 ∈ t) := by
  rintro ⟨h1, h2⟩
  rw [mem_nonE] at hp hq
  rcases ht q.1 h1 q.2 h2 (ne_of_lt hq.1) with h | h | h
  · exact hq.2 h
  · exact hpq (Prod.ext h.1.symm h.2.symm)
  · have h3 := hq.1
    rw [h.1, h.2] at h3
    exact lt_asymm hp.1 h3

/-- Erdős–Hajnal–Moon: a `K_s`-saturated graph has at most `C(n - s + 2, 2)` non-edges. -/
theorem ehm {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (hG : KSaturated G s) :
    2 * (nonE G).card ≤ (n + 1 - s) * (n + 2 - s) := by
  choose K hK using exists_clique G s hG
  have h := pairs_bound (Finset.univ : Finset (Fin n)) (nonE G) Prod.fst Prod.snd K s
    (fun p hp => ⟨ne_of_lt ((mem_nonE G p).mp hp).1, (hK p hp).2.1, (hK p hp).2.2.1,
      Finset.subset_univ _, (hK p hp).1⟩)
    (fun p hp q hq hpq => cross G p q (K p) hp hq hpq (hK p hp).2.2.2)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The degree-sum inequality of Kim, Kim, Kostochka and O, in the form used here. -/
theorem kkko {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (hs : 2 ≤ s) (hG : KSaturated G s) :
    (s - 2) * (2 * (nonE G).card) ≤
      ∑ v : Fin n, ((nb G v).card + 1 - (s - 1)) * ((nb G v).card + 2 - (s - 1)) := by
  classical
  choose K hK using exists_clique G s hG
  -- the pairs whose completing clique passes through `v`
  have hv : ∀ v : Fin n,
      2 * ((nonE G).filter (fun p => v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2)).card ≤
        ((nb G v).card + 1 - (s - 1)) * ((nb G v).card + 2 - (s - 1)) := by
    intro v
    apply pairs_bound (nb G v) ((nonE G).filter (fun p => v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2))
      Prod.fst Prod.snd (fun p => (K p).erase v) (s - 1)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpE, hvK, hv1, hv2⟩ := hp
      obtain ⟨hcard, h1, h2, hadj⟩ := hK p hpE
      refine ⟨ne_of_lt ((mem_nonE G p).mp hpE).1, Finset.mem_erase.mpr ⟨Ne.symm hv1, h1⟩,
        Finset.mem_erase.mpr ⟨Ne.symm hv2, h2⟩, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_erase] at hx
        rw [mem_nb]
        rcases hadj v hvK x hx.2 (Ne.symm hx.1) with h | h | h
        · exact h
        · exact absurd h.1 hv1
        · exact absurd h.1 hv2
      · rw [Finset.card_erase_of_mem hvK, hcard]
    · intro p hp q hq hpq h12
      rw [Finset.mem_filter] at hp hq
      exact cross G p q (K p) hp.1 hq.1 hpq (hK p hp.1).2.2.2
        ⟨Finset.mem_of_mem_erase h12.1, Finset.mem_of_mem_erase h12.2⟩
  -- double counting
  have hcount : ∑ v : Fin n, ((nonE G).filter (fun p => v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2)).card =
      (s - 2) * (nonE G).card := by
    have e1 : ∀ v : Fin n, ((nonE G).filter (fun p => v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2)).card =
        ∑ p ∈ nonE G, if v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2 then 1 else 0 :=
      fun v => Finset.card_filter _ _
    rw [Finset.sum_congr rfl (fun v _ => e1 v), Finset.sum_comm]
    have e2 : ∀ p ∈ nonE G,
        (∑ v : Fin n, if v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2 then 1 else 0) = s - 2 := by
      intro p hp
      obtain ⟨hcard, h1, h2, _⟩ := hK p hp
      rw [← Finset.card_filter]
      have e3 : (Finset.univ.filter (fun v => v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2)) =
          ((K p).erase p.1).erase p.2 := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨h3, h4, h5⟩
          exact ⟨h5, h4, h3⟩
        · rintro ⟨h5, h4, h3⟩
          exact ⟨h3, h4, h5⟩
      have hne : p.2 ≠ p.1 := ne_of_gt ((mem_nonE G p).mp hp).1
      rw [e3, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, h2⟩),
        Finset.card_erase_of_mem h1, hcard]
      omega
    rw [Finset.sum_congr rfl e2, Finset.sum_const, smul_eq_mul, mul_comm]
  calc (s - 2) * (2 * (nonE G).card) = ∑ v : Fin n,
        2 * ((nonE G).filter (fun p => v ∈ K p ∧ v ≠ p.1 ∧ v ≠ p.2)).card := by
        rw [← Finset.mul_sum, hcount]
        ring
    _ ≤ _ := Finset.sum_le_sum (fun v _ => hv v)

/-- Counting ordered pairs: the degrees and the non-edges account for all pairs. -/
theorem degree_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v : Fin n, (nb G v).card + 2 * (nonE G).card + n = n * n := by
  classical
  have e1 : ∀ v : Fin n, (nb G v).card = ∑ u : Fin n, if G.Adj v u then 1 else 0 :=
    fun v => (Finset.card_filter _ _).trans (Finset.sum_congr rfl (fun u _ => by congr))
  have eA : ∑ v : Fin n, (nb G v).card =
      ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun v _ => e1 v)
  have eB : (nonE G).card =
      ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 then 1 else 0 :=
    (Finset.card_filter _ _).trans (Finset.sum_congr rfl (fun u _ => by congr))
  have eB' : (∑ p : Fin n × Fin n, if p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 then 1 else 0) =
      ∑ p : Fin n × Fin n, if p.2 < p.1 ∧ ¬ G.Adj p.1 p.2 then 1 else 0 := by
    rw [← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
    apply Finset.sum_congr rfl
    intro p _
    have h : (G.Adj p.2 p.1) ↔ (G.Adj p.1 p.2) := G.adj_comm _ _
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, h]
  have eC : (∑ p : Fin n × Fin n, if p.1 = p.2 then 1 else 0) = n := by
    rw [Fintype.sum_prod_type]
    simp
  have eT : (∑ _p : Fin n × Fin n, 1) = n * n := by
    simp
  have key : (∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then 1 else 0) +
      (∑ p : Fin n × Fin n, if p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 then 1 else 0) +
      (∑ p : Fin n × Fin n, if p.2 < p.1 ∧ ¬ G.Adj p.1 p.2 then 1 else 0) +
      (∑ p : Fin n × Fin n, if p.1 = p.2 then 1 else 0) = ∑ _p : Fin n × Fin n, 1 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · by_cases ha : G.Adj p.1 p.2
      · simp [ha, h, ne_of_lt h, not_lt_of_gt h]
      · simp [ha, h, ne_of_lt h, not_lt_of_gt h]
    · have ha : ¬ G.Adj p.1 p.2 := by
        rw [h]
        exact G.irrefl
      simp [ha, h]
    · by_cases ha : G.Adj p.1 p.2
      · simp [ha, h, ne_of_gt h, not_lt_of_gt h]
      · simp [ha, h, ne_of_gt h, not_lt_of_gt h]
  rw [eA, eB]
  linarith

/-- The path with centre `v` and end vertices `P`, as a subgraph of `G`. -/
def cherry {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n)) : G.Subgraph where
  verts := insert v (P : Set (Fin n))
  Adj a b := ((a = v ∧ b ∈ P) ∨ (b = v ∧ a ∈ P)) ∧ G.Adj a b
  adj_sub := fun h => h.2
  edge_vert := fun h => by
    rcases h.1 with h1 | h1
    · rw [h1.1]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr h1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem cherry_adj_center {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (hP : P ⊆ nb G v) (b : Fin n) : (cherry G v P).Adj v b ↔ b ∈ P := by
  constructor
  · intro h
    rcases h.1 with h1 | h1
    · exact h1.2
    · exfalso
      have h2 := h.2
      rw [h1.1] at h2
      exact G.irrefl h2
  · intro hb
    exact ⟨Or.inl ⟨rfl, hb⟩, (mem_nb G v b).mp (hP hb)⟩

theorem cherry_inj {n : ℕ} (G : SimpleGraph (Fin n)) (v v' : Fin n) (P P' : Finset (Fin n))
    (hP : P ⊆ nb G v) (hP' : P' ⊆ nb G v') (hc : P.card = 2)
    (h : cherry G v P = cherry G v' P') : v = v' ∧ P = P' := by
  have hadj : ∀ a b, (cherry G v P).Adj a b ↔ (cherry G v' P').Adj a b := by
    intro a b
    rw [h]
  obtain ⟨a, b, hab, hPab⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ P := by
    rw [hPab]
    exact Finset.mem_insert_self _ _
  have hb : b ∈ P := by
    rw [hPab]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hv : v = v' := by
    by_contra hne
    have h1 := (hadj v a).mp ((cherry_adj_center G v P hP a).mpr ha)
    have h2 := (hadj v b).mp ((cherry_adj_center G v P hP b).mpr hb)
    rcases h1.1 with h3 | h3
    · exact hne h3.1
    · rcases h2.1 with h4 | h4
      · exact hne h4.1
      · exact hab (h3.1.trans h4.1.symm)
  subst hv
  refine ⟨rfl, ?_⟩
  ext x
  rw [← cherry_adj_center G v P hP x, ← cherry_adj_center G v P' hP' x, hadj]

theorem cherry_iso {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (hP : P ⊆ nb G v) (hc : P.card = 2) :
    Nonempty ((cherry G v P).coe ≃g completeBipartiteGraph (Fin 1) (Fin 2)) := by
  classical
  obtain ⟨a, b, hab, hPab⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ P := by
    rw [hPab]
    exact Finset.mem_insert_self _ _
  have hb : b ∈ P := by
    rw [hPab]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hvP : ∀ x ∈ P, x ≠ v := by
    intro x hx h
    have h1 := (mem_nb G v x).mp (hP hx)
    rw [h] at h1
    exact G.irrefl h1
  have hav : a ≠ v := hvP a ha
  have hbv : b ≠ v := hvP b hb
  have hverts : ∀ x : (cherry G v P).verts, x.val = v ∨ x.val = a ∨ x.val = b := by
    intro x
    have hPm : ∀ y : Fin n, y ∈ P → y = a ∨ y = b := by
      intro y hy
      rw [hPab, Finset.mem_insert, Finset.mem_singleton] at hy
      exact hy
    rcases x.property with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hPm x.val hx)
  let g : Fin n → Fin 1 ⊕ Fin 2 :=
    fun x => if x = v then Sum.inl 0 else if x = a then Sum.inr 0 else Sum.inr 1
  have hgv : g v = Sum.inl 0 := by
    simp [g]
  have hga : g a = Sum.inr 0 := by
    simp [g, hav]
  have hgb : g b = Sum.inr 1 := by
    simp [g, hbv, hab.symm]
  have hleft : ∀ x : Fin n, (g x).isLeft = true ↔ x = v := by
    intro x
    by_cases h1 : x = v
    · simp [g, h1]
    · by_cases h2 : x = a
      · simp [g, h2, hav]
      · simp [g, h1, h2]
  have hright : ∀ x : Fin n, (g x).isRight = true ↔ x ≠ v := by
    intro x
    by_cases h1 : x = v
    · simp [g, h1]
    · by_cases h2 : x = a
      · simp [g, h2, hav]
      · simp [g, h1, h2]
  have hinj : Function.Injective (fun x : (cherry G v P).verts => g x.val) := by
    intro x y hxy
    apply Subtype.ext
    have hxy' : g x.val = g y.val := hxy
    rcases hverts x with hx | hx | hx <;> rcases hverts y with hy | hy | hy
    · rw [hx, hy]
    · rw [hx, hy, hgv, hga] at hxy'
      exact absurd hxy' (by decide)
    · rw [hx, hy, hgv, hgb] at hxy'
      exact absurd hxy' (by decide)
    · rw [hx, hy, hgv, hga] at hxy'
      exact absurd hxy' (by decide)
    · rw [hx, hy]
    · rw [hx, hy, hga, hgb] at hxy'
      exact absurd hxy' (by decide)
    · rw [hx, hy, hgv, hgb] at hxy'
      exact absurd hxy' (by decide)
    · rw [hx, hy, hga, hgb] at hxy'
      exact absurd hxy' (by decide)
    · rw [hx, hy]
  have hsurj : Function.Surjective (fun x : (cherry G v P).verts => g x.val) := by
    intro z
    rcases z with i | j
    · refine ⟨⟨v, Set.mem_insert _ _⟩, ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact hgv
    · have hj : j = 0 ∨ j = 1 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj with hj | hj
      · refine ⟨⟨a, Set.mem_insert_of_mem _ (Finset.mem_coe.mpr ha)⟩, ?_⟩
        rw [hj]
        exact hga
      · refine ⟨⟨b, Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hb)⟩, ?_⟩
        rw [hj]
        exact hgb
  refine ⟨{ toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }⟩
  intro x y
  show (completeBipartiteGraph (Fin 1) (Fin 2)).Adj (g x.val) (g y.val) ↔
    (cherry G v P).Adj x.val y.val
  have hxP : x.val ≠ v → x.val ∈ P := by
    intro h
    rcases x.property with hx | hx
    · exact absurd hx h
    · exact hx
  have hyP : y.val ≠ v → y.val ∈ P := by
    intro h
    rcases y.property with hy | hy
    · exact absurd hy h
    · exact hy
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ex := (hleft x.val).mp h1
      have ey := hyP ((hright y.val).mp h2)
      refine ⟨Or.inl ⟨ex, ey⟩, ?_⟩
      rw [ex]
      exact (mem_nb G v y.val).mp (hP ey)
    · have ey := (hleft y.val).mp h2
      have ex := hxP ((hright x.val).mp h1)
      refine ⟨Or.inr ⟨ey, ex⟩, ?_⟩
      rw [ey]
      exact ((mem_nb G v x.val).mp (hP ex)).symm
  · intro h
    rcases h.1 with h1 | h1
    · exact Or.inl ⟨(hleft x.val).mpr h1.1, (hright y.val).mpr (hvP _ h1.2)⟩
    · exact Or.inr ⟨(hright x.val).mpr (hvP _ h1.2), (hleft y.val).mpr h1.1⟩

theorem eq_cherry {n : ℕ} (G : SimpleGraph (Fin n)) (S : G.Subgraph)
    (φ : S.coe ≃g completeBipartiteGraph (Fin 1) (Fin 2)) :
    ∃ (v : Fin n) (P : Finset (Fin n)), P ⊆ nb G v ∧ P.card = 2 ∧ S = cherry G v P := by
  classical
  have hca : S.Adj (φ.symm (Sum.inl 0)).val (φ.symm (Sum.inr 0)).val := by
    have h : (completeBipartiteGraph (Fin 1) (Fin 2)).Adj (φ (φ.symm (Sum.inl 0)))
        (φ (φ.symm (Sum.inr 0))) := by
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
      exact Or.inl ⟨rfl, rfl⟩
    exact φ.map_adj_iff.mp h
  have hcb : S.Adj (φ.symm (Sum.inl 0)).val (φ.symm (Sum.inr 1)).val := by
    have h : (completeBipartiteGraph (Fin 1) (Fin 2)).Adj (φ (φ.symm (Sum.inl 0)))
        (φ (φ.symm (Sum.inr 1))) := by
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
      exact Or.inl ⟨rfl, rfl⟩
    exact φ.map_adj_iff.mp h
  have hab : (φ.symm (Sum.inr 0)).val ≠ (φ.symm (Sum.inr 1)).val := by
    intro h
    have h1 : φ.symm (Sum.inr 0) = φ.symm (Sum.inr 1) := Subtype.ext h
    have h2 := congrArg φ h1
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h2
    exact absurd h2 (by decide)
  have hL : ∀ z : S.verts, (φ z).isLeft = true → z = φ.symm (Sum.inl 0) := by
    intro z hz
    rcases hφ : φ z with i | j
    · have hi : i = 0 := Subsingleton.elim _ _
      rw [← φ.symm_apply_apply z, hφ, hi]
    · rw [hφ] at hz
      simp at hz
  have hR : ∀ z : S.verts, (φ z).isRight = true →
      z = φ.symm (Sum.inr 0) ∨ z = φ.symm (Sum.inr 1) := by
    intro z hz
    rcases hφ : φ z with i | j
    · rw [hφ] at hz
      simp at hz
    · have hj : j = 0 ∨ j = 1 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj with hj | hj
      · left
        rw [← φ.symm_apply_apply z, hφ, hj]
      · right
        rw [← φ.symm_apply_apply z, hφ, hj]
  have hall : ∀ z : S.verts, z = φ.symm (Sum.inl 0) ∨ z = φ.symm (Sum.inr 0) ∨
      z = φ.symm (Sum.inr 1) := by
    intro z
    rcases hφ : φ z with i | j
    · left
      apply hL
      rw [hφ]
      rfl
    · right
      apply hR
      rw [hφ]
      rfl
  refine ⟨(φ.symm (Sum.inl 0)).val, {(φ.symm (Sum.inr 0)).val, (φ.symm (Sum.inr 1)).val}, ?_,
    Finset.card_pair hab, ?_⟩
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_nb]
    rcases hx with hx | hx
    · rw [hx]
      exact S.adj_sub hca
    · rw [hx]
      exact S.adj_sub hcb
  · apply SimpleGraph.Subgraph.ext
    · ext x
      constructor
      · intro hx
        rcases hall ⟨x, hx⟩ with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · right
          have h' : x = (φ.symm (Sum.inr 0)).val := congrArg Subtype.val h
          rw [h']
          exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · right
          have h' : x = (φ.symm (Sum.inr 1)).val := congrArg Subtype.val h
          rw [h']
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · intro hx
        rcases hx with hx | hx
        · rw [hx]
          exact (φ.symm (Sum.inl 0)).property
        · have hx' : x ∈ ({(φ.symm (Sum.inr 0)).val, (φ.symm (Sum.inr 1)).val} : Finset (Fin n)) :=
            hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with hx' | hx'
          · rw [hx']
            exact (φ.symm (Sum.inr 0)).property
          · rw [hx']
            exact (φ.symm (Sum.inr 1)).property
    · funext x y
      apply propext
      constructor
      · intro hxy
        have hx : x ∈ S.verts := S.edge_vert hxy
        have hy : y ∈ S.verts := S.edge_vert (S.adj_symm hxy)
        have h1 : (completeBipartiteGraph (Fin 1) (Fin 2)).Adj (φ ⟨x, hx⟩) (φ ⟨y, hy⟩) :=
          φ.map_adj_iff.mpr hxy
        refine ⟨?_, S.adj_sub hxy⟩
        rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · left
          have ex : x = (φ.symm (Sum.inl 0)).val := congrArg Subtype.val (hL _ h2)
          refine ⟨ex, ?_⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hR _ h3 with e | e
          · exact Or.inl (congrArg Subtype.val e)
          · exact Or.inr (congrArg Subtype.val e)
        · right
          have ey : y = (φ.symm (Sum.inl 0)).val := congrArg Subtype.val (hL _ h3)
          refine ⟨ey, ?_⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hR _ h2 with e | e
          · exact Or.inl (congrArg Subtype.val e)
          · exact Or.inr (congrArg Subtype.val e)
      · intro hxy
        rcases hxy.1 with h1 | h1
        · have hy := h1.2
          rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [h1.1]
          rcases hy with hy | hy
          · rw [hy]
            exact hca
          · rw [hy]
            exact hcb
        · have hx := h1.2
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [h1.1]
          rcases hx with hx | hx
          · rw [hx]
            exact S.adj_symm hca
          · rw [hx]
            exact S.adj_symm hcb

/-- The number of copies of `K_{1,2}` is the sum of `C(deg v, 2)`. -/
theorem copies_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    copies (completeBipartiteGraph (Fin 1) (Fin 2)) G =
      ∑ v : Fin n, ((nb G v).card).choose 2 := by
  classical
  unfold copies
  have hset : {S : G.Subgraph | S.verts.ncard = Nat.card (Fin 1 ⊕ Fin 2) ∧
        Nonempty (S.coe ≃g completeBipartiteGraph (Fin 1) (Fin 2))} =
      (fun x : (Σ _ : Fin n, Finset (Fin n)) => cherry G x.1 x.2) ''
        (↑((Finset.univ : Finset (Fin n)).sigma (fun v => (nb G v).powersetCard 2)) :
          Set (Σ _ : Fin n, Finset (Fin n))) := by
    ext S
    constructor
    · rintro ⟨_, ⟨φ⟩⟩
      obtain ⟨v, P, hP, hc, hS⟩ := eq_cherry G S φ
      refine ⟨⟨v, P⟩, ?_, hS.symm⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨hP, hc⟩⟩
    · rintro ⟨⟨v, P⟩, hx, hS⟩
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hx
      obtain ⟨_, hP, hc⟩ := hx
      rw [← hS]
      refine ⟨?_, cherry_iso G v P hP hc⟩
      have hv : v ∉ (P : Set (Fin n)) := by
        intro h
        have h1 := (mem_nb G v v).mp (hP (Finset.mem_coe.mp h))
        exact G.irrefl h1
      show (insert v (P : Set (Fin n))).ncard = Nat.card (Fin 1 ⊕ Fin 2)
      rw [Set.ncard_insert_of_notMem hv (Finset.finite_toSet P), Set.ncard_coe_finset, hc]
      simp
  rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_sigma]
  · apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_powersetCard]
  · rintro ⟨v, P⟩ hx ⟨v', P'⟩ hx' h
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hx hx'
    obtain ⟨h1, h2⟩ := cherry_inj G v v' P P' hx.2.1 hx'.2.1 hx.2.2 h
    subst h1
    subst h2
    rfl

/-- The extremal graph: the first `k` vertices are joined to everything else. -/
def G0 (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val < k ∨ j.val < k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem G0_adj (n k : ℕ) (i j : Fin n) :
    (G0 n k).Adj i j ↔ i ≠ j ∧ (i.val < k ∨ j.val < k) := Iff.rfl

theorem card_low (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) n,
    ← Finset.card_filter]
  have e : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]

theorem card_high (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => ¬ i.val < k)).card = n - k := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n => i.val < k)
  rw [card_low n k hk, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem nb_G0_low (n k : ℕ) (v : Fin n) (hv : v.val < k) :
    nb (G0 n k) v = Finset.univ.erase v := by
  ext u
  rw [mem_nb, Finset.mem_erase, G0_adj]
  constructor
  · intro h
    exact ⟨h.1.symm, Finset.mem_univ _⟩
  · intro h
    exact ⟨h.1.symm, Or.inl hv⟩

theorem nb_G0_high (n k : ℕ) (v : Fin n) (hv : ¬ v.val < k) :
    nb (G0 n k) v = Finset.univ.filter (fun i : Fin n => i.val < k) := by
  ext u
  rw [mem_nb, Finset.mem_filter, G0_adj]
  constructor
  · intro h
    rcases h.2 with h1 | h1
    · exact absurd h1 hv
    · exact ⟨Finset.mem_univ _, h1⟩
  · intro h
    refine ⟨?_, Or.inr h.2⟩
    intro e
    rw [e] at hv
    exact hv h.2

theorem cherries_G0 (n k : ℕ) (hk : k ≤ n) :
    ∑ v : Fin n, ((nb (G0 n k) v).card).choose 2 =
      k * (n - 1).choose 2 + (n - k) * k.choose 2 := by
  have e : ∀ v : Fin n, ((nb (G0 n k) v).card).choose 2 =
      if v.val < k then (n - 1).choose 2 else k.choose 2 := by
    intro v
    by_cases hv : v.val < k
    · rw [if_pos hv, nb_G0_low n k v hv, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hv, nb_G0_high n k v hv, card_low n k hk]
  rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, card_low n k hk, card_high n k hk]

theorem G0_sat (n s : ℕ) (hs : 2 ≤ s) (hn : s ≤ n) : KSaturated (G0 n (s - 2)) s := by
  classical
  constructor
  · intro t ht
    have hcl := ht.isClique
    have hcard := ht.card_eq
    have h1 : (t.filter (fun i : Fin n => i.val < s - 2)).card ≤ s - 2 := by
      calc (t.filter (fun i : Fin n => i.val < s - 2)).card
          ≤ (Finset.univ.filter (fun i : Fin n => i.val < s - 2)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ = s - 2 := card_low n (s - 2) (by omega)
    have h2 : (t.filter (fun i : Fin n => ¬ i.val < s - 2)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      by_contra hne
      have hadj := (G0_adj n (s - 2) x y).mp
        (hcl (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hy.1) hne)
      rcases hadj.2 with h | h
      · exact hx.2 h
      · exact hy.2 h
    have h3 := Finset.card_filter_add_card_filter_not (s := t)
      (fun i : Fin n => i.val < s - 2)
    omega
  · intro u v huv hnadj
    have hu : ¬ u.val < s - 2 := fun h => hnadj ((G0_adj n (s - 2) u v).mpr ⟨huv, Or.inl h⟩)
    have hv : ¬ v.val < s - 2 := fun h => hnadj ((G0_adj n (s - 2) u v).mpr ⟨huv, Or.inr h⟩)
    intro hfree
    apply hfree (insert u (insert v (Finset.univ.filter (fun i : Fin n => i.val < s - 2))))
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj, G0_adj]
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_filter] at hx hy
      by_cases hxl : x.val < s - 2
      · exact Or.inl ⟨hxy, Or.inl hxl⟩
      · by_cases hyl : y.val < s - 2
        · exact Or.inl ⟨hxy, Or.inr hyl⟩
        · right
          have hx' : x = u ∨ x = v := by
            rcases hx with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h.2 hxl
          have hy' : y = u ∨ y = v := by
            rcases hy with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h.2 hyl
          refine ⟨?_, hxy⟩
          rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2
          · exact absurd (h1.trans h2.symm) hxy
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) hxy
    · have hv' : v ∉ Finset.univ.filter (fun i : Fin n => i.val < s - 2) := by
        rw [Finset.mem_filter]
        exact fun h => hv h.2
      have hu' : u ∉ insert v (Finset.univ.filter (fun i : Fin n => i.val < s - 2)) := by
        rw [Finset.mem_insert, Finset.mem_filter]
        rintro (h | h)
        · exact huv h
        · exact hu h.2
      rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv',
        card_low n (s - 2) (by omega)]
      omega

theorem final_arith (n s : ℕ) (hs : 4 ≤ s) (hn : s ≤ n) (D : Fin n → ℕ) (M : ℕ)
    (h1 : ∑ v, D v + 2 * M + n = n * n)
    (h2 : 2 * M ≤ (n + 1 - s) * (n + 2 - s))
    (h3 : (s - 2) * (2 * M) ≤ ∑ v, (D v + 1 - (s - 1)) * (D v + 2 - (s - 1))) :
    (s - 2) * (n - 1).choose 2 + (n - s + 2) * (s - 2).choose 2 ≤ ∑ v, (D v).choose 2 := by
  have hsq : (4 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  have c1 : ((s - 2 : ℕ) : ℚ) = (s : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c2 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c3 : ((n - s + 2 : ℕ) : ℚ) = (n : ℚ) - s + 2 := by
    rw [Nat.cast_add, Nat.cast_sub hn]
    norm_num
  have c4 : ((n + 1 - s : ℕ) : ℚ) = (n : ℚ) + 1 - s := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have c5 : ((n + 2 - s : ℕ) : ℚ) = (n : ℚ) + 2 - s := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h1q : (∑ v, (D v : ℚ)) = (n : ℚ) * n - n - 2 * M := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    linarith
  have h2q : (2 : ℚ) * M ≤ ((n : ℚ) + 1 - s) * ((n : ℚ) + 2 - s) := by
    have h := (Nat.cast_le (α := ℚ)).mpr h2
    rw [Nat.cast_mul, Nat.cast_mul, c4, c5] at h
    simpa using h
  have hv : ∀ v, (((D v + 1 - (s - 1)) * (D v + 2 - (s - 1)) : ℕ) : ℚ) ≤
      ((D v : ℚ) + 2 - s) * ((D v : ℚ) + 3 - s) := by
    intro v
    by_cases hd : s - 1 ≤ D v + 1
    · have d1 : ((D v + 1 - (s - 1) : ℕ) : ℚ) = (D v : ℚ) + 2 - s := by
        rw [Nat.cast_sub hd, Nat.cast_sub (by omega : 1 ≤ s)]
        push_cast
        ring
      have d2 : ((D v + 2 - (s - 1) : ℕ) : ℚ) = (D v : ℚ) + 3 - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ s)]
        push_cast
        ring
      rw [Nat.cast_mul, d1, d2]
    · have hz : D v + 1 - (s - 1) = 0 := by omega
      rw [hz, zero_mul, Nat.cast_zero]
      have hle : D v + 3 ≤ s := by omega
      have hle' : (D v : ℚ) + 3 ≤ (s : ℚ) := by exact_mod_cast hle
      nlinarith
  have h3q : ((s : ℚ) - 2) * (2 * M) ≤ ∑ v, ((D v : ℚ) + 2 - s) * ((D v : ℚ) + 3 - s) := by
    have h := (Nat.cast_le (α := ℚ)).mpr h3
    rw [Nat.cast_mul, c1, Nat.cast_sum] at h
    have h' : ((s : ℚ) - 2) * (2 * M) ≤
        ∑ v, (((D v + 1 - (s - 1)) * (D v + 2 - (s - 1)) : ℕ) : ℚ) := by
      simpa using h
    exact h'.trans (Finset.sum_le_sum (fun v _ => hv v))
  have e1 : ∑ v, ((D v : ℚ) + 2 - s) * ((D v : ℚ) + 3 - s) =
      ∑ v, (D v : ℚ) * ((D v : ℚ) - 1) + (6 - 2 * (s : ℚ)) * ∑ v, (D v : ℚ) +
        (n : ℚ) * (((s : ℚ) - 2) * ((s : ℚ) - 3)) := by
    have e0 : (n : ℚ) * (((s : ℚ) - 2) * ((s : ℚ) - 3)) =
        ∑ _v : Fin n, (((s : ℚ) - 2) * ((s : ℚ) - 3)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e0, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have h4 : ((s : ℚ) - 4) * (2 * M) ≤ ((s : ℚ) - 4) * (((n : ℚ) + 1 - s) * ((n : ℚ) + 2 - s)) :=
    mul_le_mul_of_nonneg_left h2q (by linarith)
  rw [e1, h1q] at h3q
  have goal : (((s - 2) * (n - 1).choose 2 + (n - s + 2) * (s - 2).choose 2 : ℕ) : ℚ) ≤
      ((∑ v, (D v).choose 2 : ℕ) : ℚ) := by
    have e2 : ∀ v, (((D v).choose 2 : ℕ) : ℚ) = (D v : ℚ) * ((D v : ℚ) - 1) / 2 :=
      fun v => Nat.cast_choose_two ℚ (D v)
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun v _ => e2 v), ← Finset.sum_div, Nat.cast_add,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_choose_two, c1, c2, c3]
    nlinarith [h3q, h4]
  exact_mod_cast goal

theorem lower {n s : ℕ} (hs : 4 ≤ s) (hn : s ≤ n) (G : SimpleGraph (Fin n))
    (hG : KSaturated G s) :
    (s - 2) * (n - 1).choose 2 + (n - s + 2) * (s - 2).choose 2 ≤
      ∑ v : Fin n, ((nb G v).card).choose 2 :=
  final_arith n s hs hn (fun v => (nb G v).card) (nonE G).card (degree_sum G) (ehm G s hG)
    (kkko G s (by omega) hG)

end Sat

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00507.main := by
  intro n s hs hn
  constructor
  · refine ⟨Sat.G0 n (s - 2), Sat.G0_sat n s (by omega) hn, ?_⟩
    rw [Sat.copies_eq, Sat.cherries_G0 n (s - 2) (by omega)]
    have e : n - (s - 2) = n - s + 2 := by omega
    rw [e]
  · rintro N ⟨G, hG, rfl⟩
    rw [Sat.copies_eq]
    exact Sat.lower hs hn G hG
