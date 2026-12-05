import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

-- Credit: @oglesbyn

/-!
# Endpoint normalization for 2-increasing triples

The first two triples can be lowered to (1,1,1) and (1,2,2) after a
coordinate permutation. The last two can be raised to a permutation of
(n,n-1,n-1) and (n,n,n). The interchange of the last two coordinates fixes
the initial pair and leaves just two possible final pairs.
-/

namespace OMA.R_Arxiv_1609_08688_maximalLength_le_strong_R1

open Arxiv.«1609.08688»

private theorem compare_of_le {a a' b b' : Fin 3 → Nat}
    (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b i ≤ b' i) (h : lt₂ a b) : lt₂ a' b' := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, (ha i).trans_lt (hi.trans_le (hb i)),
    (ha j).trans_lt (hj.trans_le (hb j))⟩

private theorem permute (e : Equiv.Perm (Fin 3)) (s : List (Fin 3 → Nat))
    (hs : IsIncreasing₂ s) : IsIncreasing₂ (s.map fun p i => p (e i)) := by
  apply List.Pairwise.map _ _ hs
  intro a b h
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨e.symm i, e.symm j, fun h => hij (e.symm.injective h), by simpa, by simpa⟩

private theorem two_coordinates {a b : Fin 3 → Nat} (hab : lt₂ a b) :
    (a 0 < b 0 ∧ a 1 < b 1) ∨
      (a 0 < b 0 ∧ a 2 < b 2) ∨ (a 1 < b 1 ∧ a 2 < b 2) := by
  obtain ⟨i, j, hij, hi, hj⟩ := hab
  fin_cases i <;> fin_cases j <;> simp_all

private theorem moveFirstPair {a b : Fin 3 → Nat} (ha : ∀ i, 1 ≤ a i)
    (hab : lt₂ a b) : ∃ e : Equiv.Perm (Fin 3), 2 ≤ b (e 1) ∧ 2 ≤ b (e 2) := by
  rcases two_coordinates hab with h | h | h
  · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
      exact (ha 1).trans_lt h.2
    · rw [Equiv.swap_apply_right]
      exact (ha 0).trans_lt h.1
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
    · rw [Equiv.swap_apply_right]
      exact (ha 0).trans_lt h.1
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
      exact (ha 2).trans_lt h.2
  · exact ⟨Equiv.refl _, (ha 1).trans_lt h.1, (ha 2).trans_lt h.2⟩

private theorem replaceFirst {a b a' b' : Fin 3 → Nat} {rest : List (Fin 3 → Nat)}
    (hs : IsIncreasing₂ (a :: b :: rest))
    (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b' i ≤ b i) (hab : lt₂ a' b') :
    IsIncreasing₂ (a' :: b' :: rest) := by
  obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hsecond, hrest⟩ := List.pairwise_cons.mp htail
  apply List.pairwise_cons.mpr
  refine ⟨?_, List.pairwise_cons.mpr ⟨fun p hp =>
    compare_of_le hb (fun _ => le_rfl) (hsecond p hp), hrest⟩⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hab
  · exact compare_of_le ha (fun _ => le_rfl) (hhead p (List.mem_cons_of_mem _ hp))

private theorem replaceLast {c d c' d' : Fin 3 → Nat} {rest : List (Fin 3 → Nat)}
    (hs : IsIncreasing₂ (rest ++ [c, d]))
    (hc : ∀ i, c i ≤ c' i) (hd : ∀ i, d i ≤ d' i) (hcd : lt₂ c' d') :
    IsIncreasing₂ (rest ++ [c', d']) := by
  obtain ⟨hrest, _, hcross⟩ := List.pairwise_append.mp hs
  apply List.pairwise_append.mpr
  refine ⟨hrest, ?_, ?_⟩
  · exact List.pairwise_cons.mpr ⟨fun p hp => (List.mem_singleton.mp hp) ▸ hcd, by simp⟩
  · intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact compare_of_le (fun _ => le_rfl) hc (hcross a ha c (by simp))
    · have he : b = d' := List.mem_singleton.mp hb
      subst b
      exact compare_of_le (fun _ => le_rfl) hd (hcross a ha d (by simp))

private theorem split_ends {α : Type*} (s : List α) (hlen : 4 ≤ s.length) :
    ∃ (a b : α) (t : List α) (c d : α), s = a :: b :: (t ++ [c, d]) := by
  cases s with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest =>
      have hrest : 2 ≤ rest.reverse.length := by
        simp only [List.length_cons, List.length_reverse] at hlen ⊢
        omega
      cases h : rest.reverse with
      | nil => simp [h] at hrest
      | cons d last =>
        cases last with
        | nil => simp [h] at hrest
        | cons c middle =>
          have h' := congrArg List.reverse h
          refine ⟨a, b, middle.reverse, c, d, ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using
            congrArg (fun t => a :: b :: t) h'

private theorem no_three_in_two {a b c : Fin 3 → Nat} (ha : ∀ i, 1 ≤ a i)
    (hc : ∀ i, c i ≤ 2) (hab : lt₂ a b) (hbc : lt₂ b c) : False := by
  have := ha 0
  have := ha 1
  have := ha 2
  have := hc 0
  have := hc 1
  have := hc 2
  rcases two_coordinates hab with h | h | h <;>
    rcases two_coordinates hbc with h' | h' | h' <;> omega

/-- The two non-maximal entries of the penultimate triple are in the same
coordinates as the two incremented entries of the second triple. -/
def H1 : Prop :=
  ∀ (n : Nat) (middle : List (Fin 3 → Nat)), 3 ≤ n →
    (∀ a ∈ middle, Set.range a ⊆ Set.Icc 1 n) →
    IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
      (middle ++ [![n, n - 1, n - 1], ![n, n, n]])) →
    ((middle.length + 4 : Nat) : ℝ) ≤ Real.sqrt n ^ 3

/-- One non-maximal entry of the penultimate triple occupies the first
coordinate. Interchanging coordinates 1 and 2 suffices to place the other. -/
def H2 : Prop :=
  ∀ (n : Nat) (middle : List (Fin 3 → Nat)), 3 ≤ n →
    (∀ a ∈ middle, Set.range a ⊆ Set.Icc 1 n) →
    IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
      (middle ++ [![n - 1, n - 1, n], ![n, n, n]])) →
    ((middle.length + 4 : Nat) : ℝ) ≤ Real.sqrt n ^ 3

private theorem bound_sqrt_cube {n : Nat} {k : Nat} (hk : k ^ 2 ≤ n ^ 3) :
    (k : ℝ) ≤ Real.sqrt n ^ 3 := by
  have hx : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hc : ((k : Nat) : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by exact_mod_cast hk
  have hsq : (Real.sqrt (n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, hs]
  exact (sq_le_sq₀ (Nat.cast_nonneg k) (pow_nonneg hx 3)).mp (hsq ▸ hc)

theorem normalize_endpoints {n : Nat} (hn : 3 ≤ n)
    (s : List (Fin 3 → Nat)) (hlarge : 4 ≤ s.length)
    (hrange : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs : IsIncreasing₂ s) :
    ∃ middle : List (Fin 3 → Nat), s.length = middle.length + 4 ∧
      (∀ a ∈ middle, Set.range a ⊆ Set.Icc 1 n) ∧
      (IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
        (middle ++ [![n, n - 1, n - 1], ![n, n, n]])) ∨
      IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
        (middle ++ [![n - 1, n - 1, n], ![n, n, n]]))) := by
  obtain ⟨a, b, middle, c, d, rfl⟩ := split_ends s hlarge
  have bounds (u : Fin 3 → Nat) (hu : u ∈ a :: b :: (middle ++ [c, d])) (i : Fin 3) :
      1 ≤ u i ∧ u i ≤ n := hrange u hu ⟨i, rfl⟩
  have hab : lt₂ a b := (List.pairwise_cons.mp hs).1 b (by simp)
  obtain ⟨e, he1, he2⟩ := moveFirstPair (fun i => (bounds a (by simp) i).1) hab
  have finish (f : Equiv.Perm (Fin 3)) (hf1 : 2 ≤ b (f 1)) (hf2 : 2 ≤ b (f 2))
      (endTriple : Fin 3 → Nat) (hend : ∀ i, c (f i) ≤ endTriple i)
      (hfinal : lt₂ endTriple ![n, n, n]) :
      IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
        ((middle.map fun p i => p (f i)) ++ [endTriple, ![n, n, n]])) := by
    have hmap := permute f _ hs
    simp only [List.map_cons, List.map_append, List.map_nil] at hmap
    have hhead : lt₂ (![1, 1, 1] : Fin 3 → Nat) ![1, 2, 2] := ⟨1, 2, by decide, by decide, by decide⟩
    have hfirst := replaceFirst (a' := ![1, 1, 1]) hmap
      (by intro i; fin_cases i <;> exact (bounds a (by simp) _).1)
      (show ∀ i, (![1, 2, 2] : Fin 3 → Nat) i ≤ b (f i) by
        intro i
        fin_cases i
        · exact (bounds b (by simp) (f 0)).1
        · exact hf1
        · exact hf2) hhead
    let body : List (Fin 3 → Nat) := middle.map (fun p i => p (f i))
    have hwhole : IsIncreasing₂
        ((![1, 1, 1] :: ![1, 2, 2] :: body) ++ [fun i => c (f i), fun i => d (f i)]) :=
      hfirst
    have hnew : IsIncreasing₂ ((![1, 1, 1] :: ![1, 2, 2] :: body) ++ [endTriple, ![n, n, n]]) :=
      replaceLast hwhole hend
        (by intro i; fin_cases i <;> exact (bounds d (by simp) _).2) hfinal
    exact hnew
  have hmiddle (f : Equiv.Perm (Fin 3)) :
      ∀ p ∈ middle.map (fun p i => p (f i)), Set.range p ⊆ Set.Icc 1 n := by
    intro p hp x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := hx
    exact bounds u (by simp [hu]) (f i)
  have hmap := permute e _ hs
  have hcd : lt₂ (fun i => c (e i)) (fun i => d (e i)) := by
    simp only [List.map_cons, List.map_append, List.map_nil] at hmap
    exact (List.pairwise_cons.mp (List.pairwise_append.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hmap).2).2).2.1).1 _ (by simp)
  have hd (i : Fin 3) : d (e i) ≤ n := (bounds d (by simp) (e i)).2
  have hl (i : Fin 3) (h : c (e i) < d (e i)) : c (e i) ≤ n - 1 := by
    have := hd i
    omega
  have hsuc : n - 1 < n := by omega
  rcases two_coordinates hcd with h | h | h
  · have hrun := finish e he1 he2 ![n - 1, n - 1, n]
      (by intro i; fin_cases i
          · exact hl 0 h.1
          · exact hl 1 h.2
          · exact (bounds c (by simp) (e 2)).2)
      ⟨0, 1, by decide, hsuc, hsuc⟩
    exact ⟨_, by simp [Nat.add_assoc], hmiddle e, Or.inr hrun⟩
  · let f := (Equiv.swap (1 : Fin 3) 2).trans e
    have f0 : f 0 = e 0 := by simp [f, Equiv.swap_apply_of_ne_of_ne]
    have f1 : f 1 = e 2 := by simp [f]
    have f2 : f 2 = e 1 := by simp [f]
    have hrun := finish f (by rw [f1]; exact he2) (by rw [f2]; exact he1) ![n - 1, n - 1, n]
      (by intro i; fin_cases i
          · change c (f 0) ≤ n - 1; rw [f0]; exact hl 0 h.1
          · change c (f 1) ≤ n - 1; rw [f1]; exact hl 2 h.2
          · change c (f 2) ≤ n; rw [f2]; exact (bounds c (by simp) (e 1)).2)
      ⟨0, 1, by decide, hsuc, hsuc⟩
    exact ⟨_, by simp [Nat.add_assoc], hmiddle f, Or.inr hrun⟩
  · have hrun := finish e he1 he2 ![n, n - 1, n - 1]
      (by intro i; fin_cases i
          · exact (bounds c (by simp) (e 0)).2
          · exact hl 1 h.1
          · exact hl 2 h.2)
      ⟨1, 2, by decide, hsuc, hsuc⟩
    exact ⟨_, by simp [Nat.add_assoc], hmiddle e, Or.inl hrun⟩

theorem main : H1 → H2 → type_of% @Arxiv.«1609.08688».maximalLength_le_strong := by
  intro h1 h2 n
  by_cases hsmall : n < 2
  · interval_cases n
    · simp [maximalLength_zero]
    · simp [maximalLength_one]
  have hnonneg : 0 ≤ Real.sqrt (n : ℝ) ^ 3 := by positivity
  apply (Nat.le_floor_iff hnonneg).mp
  unfold maximalLength
  refine csSup_le ⟨0, [], by simp, isIncreasing₂_nil, rfl⟩ ?_
  rintro _ ⟨s, hrange, hs, rfl⟩
  apply (Nat.le_floor_iff hnonneg).mpr
  by_cases hn : 3 ≤ n
  · by_cases hlen : 4 ≤ s.length
    · obtain ⟨middle, hlen', hmiddle, hshape⟩ := normalize_endpoints hn s hlen hrange hs
      rw [hlen']
      exact hshape.elim (h1 n middle hn hmiddle) (h2 n middle hn hmiddle)
    · have hlen' : s.length ≤ 3 := by omega
      refine (show (s.length : ℝ) ≤ 3 by exact_mod_cast hlen').trans ?_
      exact bound_sqrt_cube
        ((by decide : (3 : Nat) ^ 2 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hn _))
  · have hn' : n = 2 := by omega
    subst n
    have hlen : s.length ≤ 2 := by
      by_contra h
      match s with
      | [] => simp at h
      | [_] => simp at h
      | [_, _] => simp at h
      | a :: b :: c :: rest =>
        have hab := (List.pairwise_cons.mp hs).1 b (by simp)
        have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
        exact no_three_in_two (fun i => (hrange a (by simp) ⟨i, rfl⟩).1)
          (fun i => (hrange c (by simp) ⟨i, rfl⟩).2) hab hbc
    exact (show (s.length : ℝ) ≤ 2 by exact_mod_cast hlen).trans
      (bound_sqrt_cube (by decide : (2 : Nat) ^ 2 ≤ 2 ^ 3))

end OMA.R_Arxiv_1609_08688_maximalLength_le_strong_R1
