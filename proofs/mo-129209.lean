import OMAStatements.S_mo_129209

/-!
# Proof of `mo-129209`: Tower of Hanoi configurations and cyclic 3-colorings

We establish a direct bijection between `hanoiStates n` and proper 3-colorings of a path
`v : Fin (n + 1) → Fin 3` starting at `v 0 = 2`, where each edge `{v i, v (i + 1)}` is
weighted by its unique *missing* color `miss (v i) (v (i + 1)) ∈ Fin 3`.

1. By induction on `n`, the list `hanoiStates n` has the exact same multiplicity of every
   triple `(a, b, c)` as the set of proper 3-colored paths `v : Fin (n + 1) → Fin 3` with
   `v 0 = 2` having `a, b, c` edges of missing colors `0, 1, 2` respectively.
2. For any path `v : Fin (n + 1) → Fin 3`, double-counting incidences of color `r` with edges
   gives `e_s + e_t = 2 * c_r - [v 0 = r] + [v n = r]` (for `{r, s, t} = Fin 3`), where
   `c_r` counts vertices `i < n` of color `r`.
3. When `n = 3k` and `(e_0, e_1, e_2) = (k, k, k)`, parity at `r = 2` forces `v (3k) = 2`
   (a closed cyclic 3-coloring), and then `2 * c_r = 2 * k` forces `c_0 = c_1 = c_2 = k`.
4. Swapping colors `0 ↔ 2` maps these closed paths bijectively to `balls (k - 1)`.
-/

-- Credit: @mjsechrest2

open OMA.S_mo_129209
open scoped Classical

namespace Mo129209Proof

/-- The unique color in `Fin 3` different from `x` and `y` (when `x ≠ y`). -/
def miss (x y : Fin 3) : Fin 3 :=
  if x = 0 then (if y = 1 then 2 else 1)
  else if x = 1 then (if y = 0 then 2 else 0)
  else (if y = 0 then 1 else 0)

/-- Swap colors `1` and `2`, fixing `0`. -/
def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Swap colors `0` and `2`, fixing `1`. -/
def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private lemma miss_ne_left {x y : Fin 3} (h : x ≠ y) : miss x y ≠ x := by
  fin_cases x <;> fin_cases y <;> simp_all [miss]

private lemma miss_ne_right {x y : Fin 3} (h : x ≠ y) : miss x y ≠ y := by
  fin_cases x <;> fin_cases y <;> simp_all [miss]

private lemma mem_edge_iff_miss_ne {x y r : Fin 3} (h : x ≠ y) :
    (x = r ∨ y = r) ↔ miss x y ≠ r := by
  fin_cases x <;> fin_cases y <;> fin_cases r <;> simp_all [miss]

private lemma miss_swap12 {x y : Fin 3} (h : x ≠ y) :
    miss (swap12 x) (swap12 y) = swap12 (miss x y) := by
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl h | decide

private lemma miss_swap02 {x y : Fin 3} (h : x ≠ y) :
    miss (swap02 x) (swap02 y) = swap02 (miss x y) := by
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl h | decide

/-- Proper 3-colored paths of length `n` starting at color `2`. -/
def ValidPath (n : ℕ) : Finset (Fin (n + 1) → Fin 3) :=
  Finset.univ.filter fun v => v 0 = 2 ∧ ∀ i : Fin n, v i.castSucc ≠ v i.succ

/-- Number of edges of `v` whose missing color is `r`. -/
def edgeCount {n : ℕ} (v : Fin (n + 1) → Fin 3) (r : Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin n => miss (v i.castSucc) (v i.succ) = r).card

/-- Triple of missing-color edge counts `(e_0, e_1, e_2)`. -/
def edgeTriple {n : ℕ} (v : Fin (n + 1) → Fin 3) : ℕ × ℕ × ℕ :=
  (edgeCount v 0, edgeCount v 1, edgeCount v 2)

/-- Count of paths in `ValidPath n` with `edgeTriple v = t`. -/
def pathCount (n : ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  ((ValidPath n).filter fun v => edgeTriple v = t).card

private lemma dp_succ (t : ℕ × ℕ × ℕ) (n : ℕ) :
    (hanoiStates (n + 1)).count t =
    ((hanoiStates n).map (fun s => (s.1 + 1, s.2.2, s.2.1))).count t +
    ((hanoiStates n).map (fun s => (s.2.2, s.2.1 + 1, s.1))).count t := by
  simp [hanoiStates, List.count_append]

private lemma count_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (L : List α) (y : β) :
    (L.map f).count y = if h : ∃ x, f x = y then L.count h.choose else 0 := by
  by_cases h1 : ∃ x, f x = y
  · rw [dif_pos h1]; conv_lhs => rw [← h1.choose_spec]
    exact List.count_map_of_injective L f hf h1.choose
  · rw [dif_neg h1, List.count_eq_zero]
    intro hmem
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
    exact h1 ⟨x, hx⟩

private lemma pathCount_eq_hanoi_count :
    ∀ (n : ℕ) (t : ℕ × ℕ × ℕ), (hanoiStates n).count t = pathCount n t := by
  intro n
  induction n with
  | zero =>
    intro ⟨a, b, c⟩
    have huniq : ValidPath 0 = {fun _ => 2} := by
      ext v
      simp only [ValidPath, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hv0, _⟩; funext i; fin_cases i; exact hv0
      · rintro rfl; exact ⟨rfl, fun i => Fin.elim0 i⟩
    unfold pathCount
    rw [huniq]
    have htr : edgeTriple (fun _ : Fin 1 => (2 : Fin 3)) = (0, 0, 0) := by
      simp [edgeTriple, edgeCount]
    simp only [hanoiStates, List.count_singleton, Finset.filter_singleton, htr]
    by_cases h : (a, b, c) = (0, 0, 0)
    · rw [h]; simp
    · have h' : (0, 0, 0) ≠ (a, b, c) := Ne.symm h
      simp [h']
  | succ n ih =>
    intro ⟨a, b, c⟩
    rw [dp_succ]
    -- Partition ValidPath (n + 1) by v 1 ∈ {1, 0} (since v 0 = 2 and v 0 ≠ v 1)
    let S := (ValidPath (n + 1)).filter fun v => edgeTriple v = (a, b, c)
    let S1 := S.filter fun v => v 1 = 1
    let S0 := S.filter fun v => v 1 = 0
    have hpart : S = S1 ∪ S0 := by
      ext v
      simp only [S1, S0, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        have hvValid : v ∈ ValidPath (n + 1) := (Finset.mem_filter.mp hv).1
        obtain ⟨hv0, hvadj⟩ := (Finset.mem_filter.mp hvValid).2
        have hne : v 0 ≠ v 1 := hvadj 0
        rw [hv0] at hne
        have hcases : v 1 = 1 ∨ v 1 = 0 := by
          generalize hx : v 1 = x at hne ⊢
          fin_cases x <;> simp_all
        rcases hcases with h1 | h0
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, h0⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint S1 S0 := Finset.disjoint_left.mpr fun v h1 h0 => by
      have e1 := (Finset.mem_filter.mp h1).2
      have e0 := (Finset.mem_filter.mp h0).2
      rw [e1] at e0; exact absurd e0 (by decide)
    have hScard : pathCount (n + 1) (a, b, c) = S1.card + S0.card := by
      unfold pathCount
      change S.card = S1.card + S0.card
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    rw [hScard]
    -- Bijection 1: S1 ↔ ValidPath n with edgeTriple = (a - 1, c, b) (when a ≥ 1; else S1 = ∅)
    have hcard1 : ((hanoiStates n).map (fun s => (s.1 + 1, s.2.2, s.2.1))).count (a, b, c) = S1.card := by
      have hinj : Function.Injective (fun s : ℕ × ℕ × ℕ => (s.1 + 1, s.2.2, s.2.1)) := by
        rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        exact Prod.ext (by dsimp; omega) (Prod.ext h3 h2)
      rw [count_map_inj hinj]
      by_cases ha : a = 0
      · subst ha
        have hno : ¬ ∃ s : ℕ × ℕ × ℕ, (s.1 + 1, s.2.2, s.2.1) = (0, b, c) := by
          rintro ⟨⟨x, y, z⟩, h⟩; simp at h
        rw [dif_neg hno]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hv1
        have hvtr : edgeTriple v = (0, b, c) := (Finset.mem_filter.mp hv).2
        have hv0 : v 0 = 2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2).1
        have he0 : edgeCount v 0 = 0 := congrArg Prod.fst hvtr
        have hmem0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter
            (fun i : Fin (n + 1) => miss (v i.castSucc) (v i.succ) = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp [Fin.castSucc_zero, Fin.succ_zero_eq_one, hv0, hv1, miss]
        have hpos : 0 < edgeCount v 0 := Finset.card_pos.mpr ⟨0, hmem0⟩
        omega
      · have hex : ∃ s : ℕ × ℕ × ℕ, (s.1 + 1, s.2.2, s.2.1) = (a, b, c) :=
          ⟨(a - 1, c, b), by simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]⟩
        rw [dif_pos hex]
        have hch : hex.choose = (a - 1, c, b) := hinj (by
          dsimp only; rw [hex.choose_spec]; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)])
        rw [hch, ih]
        unfold pathCount
        refine Finset.card_bij (fun u _ => Fin.cons (2 : Fin 3) (fun j => swap12 (u j))) ?_ ?_ ?_
        · intro u hu
          obtain ⟨huV, hutr⟩ := Finset.mem_filter.mp hu
          obtain ⟨hu0, huadj⟩ := (Finset.mem_filter.mp huV).2
          have hvValid : Fin.cons (2 : Fin 3) (fun j => swap12 (u j)) ∈ ValidPath (n + 1) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun i => ?_⟩
            refine Fin.cases ?_ ?_ i
            · simp [hu0, swap12]
            · intro j
              simpa [Fin.cons_succ] using swap12.injective.ne (huadj j)
          have hcnt : ∀ r : Fin 3, edgeCount (Fin.cons (2 : Fin 3) (fun j => swap12 (u j))) r =
              (if r = 0 then 1 else 0) + edgeCount u (swap12 r) := by
            intro r
            unfold edgeCount
            have hsplit : (Finset.univ.filter fun i : Fin (n + 1) =>
                miss ((Fin.cons (2 : Fin 3) (fun j => swap12 (u j)) : Fin (n + 2) → Fin 3) i.castSucc)
                     ((Fin.cons (2 : Fin 3) (fun j => swap12 (u j)) : Fin (n + 2) → Fin 3) i.succ) = r).card =
                (if r = 0 then 1 else 0) +
                (Finset.univ.filter fun j : Fin n =>
                  miss (swap12 (u j.castSucc)) (swap12 (u j.succ)) = r).card := by
              simp_rw [Finset.card_filter]
              rw [Fin.sum_univ_succ]
              simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, hu0]
              have hmiss0 : miss 2 (swap12 2) = 0 := by decide
              rw [hmiss0]
              congr 1
              by_cases hr : r = 0 <;> simp [hr, eq_comm]
            rw [hsplit]
            congr 1
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [miss_swap12 (huadj j)]
            constructor
            · intro h; rw [← h]; simp [swap12]
            · intro h; rw [h]; simp [swap12]
          have htr : edgeTriple (Fin.cons (2 : Fin 3) (fun j => swap12 (u j))) = (a, b, c) := by
            have h0 := congrArg Prod.fst hutr
            have h1 := congrArg (fun p => p.2.1) hutr
            have h2 := congrArg (fun p => p.2.2) hutr
            dsimp [edgeTriple] at h0 h1 h2 ⊢
            rw [hcnt 0, hcnt 1, hcnt 2]
            have s0 : swap12 0 = 0 := by decide
            have s1 : swap12 1 = 2 := by decide
            have s2 : swap12 2 = 1 := by decide
            rw [s0, s1, s2, h0, h1, h2]
            simp; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvValid, htr⟩, by simp [hu0, swap12]⟩
        · intro u1 _ u2 _ h
          funext j
          have hj := congrFun h j.succ
          simp only [Fin.cons_succ] at hj
          exact swap12.injective hj
        · intro v hv
          obtain ⟨hvS, hv1⟩ := Finset.mem_filter.mp hv
          obtain ⟨hvV, hvtr⟩ := Finset.mem_filter.mp hvS
          obtain ⟨hv0, hvadj⟩ := (Finset.mem_filter.mp hvV).2
          let u : Fin (n + 1) → Fin 3 := fun j => swap12 (v j.succ)
          have huV : u ∈ ValidPath n := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j => ?_⟩
            · simp [u, hv1, swap12]
            · exact swap12.injective.ne (hvadj j.succ)
          have hv_eq : Fin.cons (2 : Fin 3) (fun j => swap12 (u j)) = v := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [hv0]
            · intro j; simp [u, swap12]
          have hcnt : ∀ r : Fin 3, edgeCount v r =
              (if r = 0 then 1 else 0) + edgeCount u (swap12 r) := by
            intro r
            rw [← hv_eq]
            unfold edgeCount
            simp_rw [Finset.card_filter]
            rw [Fin.sum_univ_succ]
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
            have hu0 : u 0 = 2 := by simp [u, hv1, swap12]
            rw [hu0]
            have hmiss0 : miss 2 (swap12 2) = 0 := by decide
            rw [hmiss0]
            congr 1
            · by_cases hr : r = 0 <;> simp [hr, eq_comm]
            · refine Finset.sum_congr rfl fun j _ => ?_
              have huadj : u j.castSucc ≠ u j.succ := (Finset.mem_filter.mp huV).2.2 j
              rw [miss_swap12 huadj]
              have hiff : swap12 (miss (u j.castSucc) (u j.succ)) = r ↔
                  miss (u j.castSucc) (u j.succ) = swap12 r := by
                constructor <;> intro h <;> [rw [← h]; rw [h]] <;> simp [swap12]
              simp [hiff]
          have hutr : edgeTriple u = (a - 1, c, b) := by
            have h0 := congrArg Prod.fst hvtr
            have h1 := congrArg (fun p => p.2.1) hvtr
            have h2 := congrArg (fun p => p.2.2) hvtr
            dsimp [edgeTriple] at h0 h1 h2 ⊢
            rw [hcnt 0] at h0; rw [hcnt 1] at h1; rw [hcnt 2] at h2
            have s0 : swap12 0 = 0 := by decide
            have s1 : swap12 1 = 2 := by decide
            have s2 : swap12 2 = 1 := by decide
            rw [s0] at h0; rw [s1] at h1; rw [s2] at h2
            simp at h0 h1 h2
            exact Prod.ext (by dsimp; omega) (Prod.ext h2 h1)
          exact ⟨u, Finset.mem_filter.mpr ⟨huV, hutr⟩, hv_eq⟩
    -- Bijection 2: S0 ↔ ValidPath n with edgeTriple = (c, b - 1, a) (when b ≥ 1; else S0 = ∅)
    have hcard0 : ((hanoiStates n).map (fun s => (s.2.2, s.2.1 + 1, s.1))).count (a, b, c) = S0.card := by
      have hinj : Function.Injective (fun s : ℕ × ℕ × ℕ => (s.2.2, s.2.1 + 1, s.1)) := by
        rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        exact Prod.ext h3 (Prod.ext (by dsimp; omega) h1)
      rw [count_map_inj hinj]
      by_cases hb : b = 0
      · subst hb
        have hno : ¬ ∃ s : ℕ × ℕ × ℕ, (s.2.2, s.2.1 + 1, s.1) = (a, 0, c) := by
          rintro ⟨⟨x, y, z⟩, h⟩; simp at h
        rw [dif_neg hno]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hv1
        have hvtr : edgeTriple v = (a, 0, c) := (Finset.mem_filter.mp hv).2
        have hv0 : v 0 = 2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2).1
        have he1 : edgeCount v 1 = 0 := congrArg (fun p => p.2.1) hvtr
        have hmem1 : (0 : Fin (n + 1)) ∈ Finset.univ.filter
            (fun i : Fin (n + 1) => miss (v i.castSucc) (v i.succ) = 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp [Fin.castSucc_zero, Fin.succ_zero_eq_one, hv0, hv1, miss]
        have hpos : 0 < edgeCount v 1 := Finset.card_pos.mpr ⟨0, hmem1⟩
        omega
      · have hex : ∃ s : ℕ × ℕ × ℕ, (s.2.2, s.2.1 + 1, s.1) = (a, b, c) :=
          ⟨(c, b - 1, a), by simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]⟩
        rw [dif_pos hex]
        have hch : hex.choose = (c, b - 1, a) := hinj (by
          dsimp only; rw [hex.choose_spec]; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)])
        rw [hch, ih]
        unfold pathCount
        refine Finset.card_bij (fun u _ => Fin.cons (2 : Fin 3) (fun j => swap02 (u j))) ?_ ?_ ?_
        · intro u hu
          obtain ⟨huV, hutr⟩ := Finset.mem_filter.mp hu
          obtain ⟨hu0, huadj⟩ := (Finset.mem_filter.mp huV).2
          have hvValid : Fin.cons (2 : Fin 3) (fun j => swap02 (u j)) ∈ ValidPath (n + 1) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun i => ?_⟩
            refine Fin.cases ?_ ?_ i
            · simp [hu0, swap02]
            · intro j
              simpa [Fin.cons_succ] using swap02.injective.ne (huadj j)
          have hcnt : ∀ r : Fin 3, edgeCount (Fin.cons (2 : Fin 3) (fun j => swap02 (u j))) r =
              (if r = 1 then 1 else 0) + edgeCount u (swap02 r) := by
            intro r
            unfold edgeCount
            have hsplit : (Finset.univ.filter fun i : Fin (n + 1) =>
                miss ((Fin.cons (2 : Fin 3) (fun j => swap02 (u j)) : Fin (n + 2) → Fin 3) i.castSucc)
                     ((Fin.cons (2 : Fin 3) (fun j => swap02 (u j)) : Fin (n + 2) → Fin 3) i.succ) = r).card =
                (if r = 1 then 1 else 0) +
                (Finset.univ.filter fun j : Fin n =>
                  miss (swap02 (u j.castSucc)) (swap02 (u j.succ)) = r).card := by
              simp_rw [Finset.card_filter]
              rw [Fin.sum_univ_succ]
              simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, hu0]
              have hmiss1 : miss 2 (swap02 2) = 1 := by decide
              rw [hmiss1]
              congr 1
              by_cases hr : r = 1 <;> simp [hr, eq_comm]
            rw [hsplit]
            congr 1
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [miss_swap02 (huadj j)]
            constructor
            · intro h; rw [← h]; simp [swap02]
            · intro h; rw [h]; simp [swap02]
          have htr : edgeTriple (Fin.cons (2 : Fin 3) (fun j => swap02 (u j))) = (a, b, c) := by
            have h0 := congrArg Prod.fst hutr
            have h1 := congrArg (fun p => p.2.1) hutr
            have h2 := congrArg (fun p => p.2.2) hutr
            dsimp [edgeTriple] at h0 h1 h2 ⊢
            rw [hcnt 0, hcnt 1, hcnt 2]
            have s0 : swap02 0 = 2 := by decide
            have s1 : swap02 1 = 1 := by decide
            have s2 : swap02 2 = 0 := by decide
            rw [s0, s1, s2, h0, h1, h2]
            simp; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvValid, htr⟩, by simp [hu0, swap02]⟩
        · intro u1 _ u2 _ h
          funext j
          have hj := congrFun h j.succ
          simp only [Fin.cons_succ] at hj
          exact swap02.injective hj
        · intro v hv
          obtain ⟨hvS, hv1⟩ := Finset.mem_filter.mp hv
          obtain ⟨hvV, hvtr⟩ := Finset.mem_filter.mp hvS
          obtain ⟨hv0, hvadj⟩ := (Finset.mem_filter.mp hvV).2
          let u : Fin (n + 1) → Fin 3 := fun j => swap02 (v j.succ)
          have huV : u ∈ ValidPath n := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j => ?_⟩
            · simp [u, hv1, swap02]
            · exact swap02.injective.ne (hvadj j.succ)
          have hv_eq : Fin.cons (2 : Fin 3) (fun j => swap02 (u j)) = v := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [hv0]
            · intro j; simp [u, swap02]
          have hcnt : ∀ r : Fin 3, edgeCount v r =
              (if r = 1 then 1 else 0) + edgeCount u (swap02 r) := by
            intro r
            rw [← hv_eq]
            unfold edgeCount
            simp_rw [Finset.card_filter]
            rw [Fin.sum_univ_succ]
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
            have hu0 : u 0 = 2 := by simp [u, hv1, swap02]
            rw [hu0]
            have hmiss1 : miss 2 (swap02 2) = 1 := by decide
            rw [hmiss1]
            congr 1
            · by_cases hr : r = 1 <;> simp [hr, eq_comm]
            · refine Finset.sum_congr rfl fun j _ => ?_
              have huadj : u j.castSucc ≠ u j.succ := (Finset.mem_filter.mp huV).2.2 j
              rw [miss_swap02 huadj]
              have hiff : swap02 (miss (u j.castSucc) (u j.succ)) = r ↔
                  miss (u j.castSucc) (u j.succ) = swap02 r := by
                constructor <;> intro h <;> [rw [← h]; rw [h]] <;> simp [swap02]
              simp [hiff]
          have hutr : edgeTriple u = (c, b - 1, a) := by
            have h0 := congrArg Prod.fst hvtr
            have h1 := congrArg (fun p => p.2.1) hvtr
            have h2 := congrArg (fun p => p.2.2) hvtr
            dsimp [edgeTriple] at h0 h1 h2 ⊢
            rw [hcnt 0] at h0; rw [hcnt 1] at h1; rw [hcnt 2] at h2
            have s0 : swap02 0 = 2 := by decide
            have s1 : swap02 1 = 1 := by decide
            have s2 : swap02 2 = 0 := by decide
            rw [s0] at h0; rw [s1] at h1; rw [s2] at h2
            simp at h0 h1 h2
            exact Prod.ext h2 (Prod.ext (by dsimp; omega) h0)
          exact ⟨u, Finset.mem_filter.mpr ⟨huV, hutr⟩, hv_eq⟩
    rw [hcard1, hcard0]

/-- Double-counting incidences of color `r` along the `n` edges of a proper 3-colored path `v`. -/
private lemma edge_vertex_balance {n : ℕ} (v : Fin (n + 1) → Fin 3)
    (hadj : ∀ i : Fin n, v i.castSucc ≠ v i.succ) (r : Fin 3) :
    (n - edgeCount v r) + (if v 0 = r then 1 else 0) =
    2 * (Finset.univ.filter fun i : Fin n => v i.castSucc = r).card +
      (if v (Fin.last n) = r then 1 else 0) := by
  have hL : n - edgeCount v r =
      ∑ i : Fin n, ((if v i.castSucc = r then 1 else 0) + (if v i.succ = r then 1 else 0)) := by
    have hcomp : (Finset.univ.filter fun i : Fin n => miss (v i.castSucc) (v i.succ) ≠ r).card =
        n - edgeCount v r := by
      have htot : (Finset.univ.filter fun i : Fin n => miss (v i.castSucc) (v i.succ) = r).card +
          (Finset.univ.filter fun i : Fin n => miss (v i.castSucc) (v i.succ) ≠ r).card = n := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hunion : (Finset.univ.filter fun i : Fin n => miss (v i.castSucc) (v i.succ) = r) ∪
            (Finset.univ.filter fun i : Fin n => miss (v i.castSucc) (v i.succ) ≠ r) = Finset.univ := by
          ext i; by_cases h : miss (v i.castSucc) (v i.succ) = r <;> simp [h]
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      unfold edgeCount; omega
    rw [← hcomp, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff := mem_edge_iff_miss_ne (hadj i) (r := r)
    have hnotboth : ¬ (v i.castSucc = r ∧ v i.succ = r) := fun ⟨h1, h2⟩ => hadj i (h1.trans h2.symm)
    by_cases h1 : v i.castSucc = r <;> by_cases h2 : v i.succ = r <;> simp_all
  rw [hL, Finset.sum_add_distrib]
  -- Telescope: ∑ i : Fin n, f (i.succ) + f 0 = ∑ i : Fin n, f (i.castSucc) + f (Fin.last n)
  let f : Fin (n + 1) → ℕ := fun j => if v j = r then 1 else 0
  have htel : (∑ i : Fin n, f i.succ) + f 0 = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
    have h1 := Fin.sum_univ_succ f
    have h2 := Fin.sum_univ_castSucc f
    omega
  have hcard : (Finset.univ.filter fun i : Fin n => v i.castSucc = r).card =
      ∑ i : Fin n, f i.castSucc := by
    rw [Finset.card_filter]
  dsimp [f] at htel hcard
  omega

end Mo129209Proof

theorem OMA.solution : type_of% @OMA.S_mo_129209.main := by
  intro k hk
  have hn : 3 * (k - 1) + 3 = 3 * k := by omega
  unfold dp
  rw [Mo129209Proof.pathCount_eq_hanoi_count]
  unfold Mo129209Proof.pathCount balls
  -- Bijection between closed balanced paths of length 3k (starting at 2) and balls (k - 1)
  refine Finset.card_bij
    (fun (v : Fin (3 * k + 1) → Fin 3) _ =>
      fun i : Fin (3 * (k - 1) + 3) => Mo129209Proof.swap02 (v ⟨i.1, by omega⟩))
    ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvV, hvtr⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv0, hvadj⟩ := (Finset.mem_filter.mp hvV).2
    have he0 : Mo129209Proof.edgeCount v 0 = k := congrArg Prod.fst hvtr
    have he1 : Mo129209Proof.edgeCount v 1 = k := congrArg (fun p => p.2.1) hvtr
    have he2 : Mo129209Proof.edgeCount v 2 = k := congrArg (fun p => p.2.2) hvtr
    have hbal0 := Mo129209Proof.edge_vertex_balance v hvadj 0
    have hbal1 := Mo129209Proof.edge_vertex_balance v hvadj 1
    have hbal2 := Mo129209Proof.edge_vertex_balance v hvadj 2
    rw [he2, hv0] at hbal2
    have hlast : v (Fin.last (3 * k)) = 2 := by
      by_contra hne
      simp [hne] at hbal2
      omega
    rw [hlast] at hbal0 hbal1 hbal2
    rw [hv0] at hbal0 hbal1
    rw [he0] at hbal0; rw [he1] at hbal1
    have hc0 : (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = 0).card = k := by
      simp at hbal0; omega
    have hc1 : (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = 1).card = k := by
      simp at hbal1; omega
    have hc2 : (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = 2).card = k := by
      simp at hbal2; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · have h0eq : (⟨(0 : Fin (3 * (k - 1) + 3)).1, by omega⟩ : Fin (3 * k + 1)) = 0 := rfl
      dsimp only; rw [h0eq, hv0]; decide
    · intro j
      have hcard_eq : (Finset.univ.filter fun i : Fin (3 * (k - 1) + 3) =>
          Mo129209Proof.swap02 (v ⟨i.1, by omega⟩) = j).card =
          (Finset.univ.filter fun i : Fin (3 * k) =>
            v i.castSucc = Mo129209Proof.swap02 j).card := by
        refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
        · intro i hi
          have heq := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change v ⟨i.1, by omega⟩ = Mo129209Proof.swap02 j
          rw [← heq]; simp [Mo129209Proof.swap02]
        · intro i1 _ i2 _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi
          refine ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have heq := (Finset.mem_filter.mp hi).2
          change Mo129209Proof.swap02 (v i.castSucc) = j
          rw [heq]; simp [Mo129209Proof.swap02]
      rw [hcard_eq]
      fin_cases j
      · change (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = 2).card = k - 1 + 1
        rw [hc2]; omega
      · change (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = 1).card = k - 1 + 1
        rw [hc1]; omega
      · change (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = 0).card = k - 1 + 1
        rw [hc0]; omega
    · intro i
      apply Mo129209Proof.swap02.injective.ne
      by_cases hlt : i.1 + 1 < 3 * (k - 1) + 3
      · have hi1 : (i + 1).1 = i.1 + 1 := by
          rw [Fin.val_add_one, if_neg (by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)]
        have h1 := hvadj ⟨i.1, by omega⟩
        convert h1 using 2 <;> exact Fin.ext (by simp [hi1])
      · have hi_last : i.1 + 1 = 3 * k := by omega
        have hi1 : (i + 1).1 = 0 := by
          rw [Fin.val_add_one, if_pos (Fin.ext (by simp [Fin.last]; omega))]
        have h1 := hvadj ⟨i.1, by omega⟩
        have hsucc : (⟨i.1, by omega⟩ : Fin (3 * k)).succ = Fin.last (3 * k) :=
          Fin.ext (by simp [hi_last])
        rw [hsucc, hlast, ← hv0] at h1
        convert h1 using 2 <;> exact Fin.ext (by simp [hi1])
  · intro v1 hv1 v2 hv2 h
    -- v1 and v2 both have v (Fin.last (3k)) = 2
    have hlast_of : ∀ v ∈ (Mo129209Proof.ValidPath (3 * k)).filter
        (fun v => Mo129209Proof.edgeTriple v = (k, k, k)), v (Fin.last (3 * k)) = 2 := by
      intro v hv
      obtain ⟨hvV, hvtr⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv0, hvadj⟩ := (Finset.mem_filter.mp hvV).2
      have hbal2 := Mo129209Proof.edge_vertex_balance v hvadj 2
      have he2 : Mo129209Proof.edgeCount v 2 = k := congrArg (fun p => p.2.2) hvtr
      rw [he2, hv0] at hbal2
      by_contra hne; simp [hne] at hbal2; omega
    funext i
    by_cases hi : i.1 < 3 * k
    · have hj := congrFun h ⟨i.1, by omega⟩
      exact Mo129209Proof.swap02.injective hj
    · have hi_last : i = Fin.last (3 * k) := Fin.ext (by simp [Fin.last]; omega)
      rw [hi_last, hlast_of v1 hv1, hlast_of v2 hv2]
  · intro w hw
    obtain ⟨hw0, hwbal, hwadj⟩ := (Finset.mem_filter.mp hw).2
    let v : Fin (3 * k + 1) → Fin 3 := fun i =>
      if h : i.1 < 3 * k then Mo129209Proof.swap02 (w ⟨i.1, by omega⟩) else 2
    have hv0 : v 0 = 2 := by
      have hk0 : 0 < 3 * k := by omega
      dsimp only [v]
      rw [dif_pos (by simp [hk0])]
      have h0eq : (⟨(0 : Fin (3 * k + 1)).1, by simp⟩ : Fin (3 * (k - 1) + 3)) = 0 := rfl
      rw [h0eq, hw0]; decide
    have hvlast : v (Fin.last (3 * k)) = 2 := by
      simp [v]
    have hvadj : ∀ i : Fin (3 * k), v i.castSucc ≠ v i.succ := by
      intro i
      by_cases hlt : i.1 + 1 < 3 * k
      · simp only [v, Fin.val_castSucc, Fin.val_succ, dif_pos i.2, dif_pos hlt]
        apply Mo129209Proof.swap02.injective.ne
        have hstep := hwadj ⟨i.1, by omega⟩
        have hi1 : ((⟨i.1, by omega⟩ : Fin (3 * (k - 1) + 3)) + 1).1 = i.1 + 1 := by
          rw [Fin.val_add_one, if_neg (by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)]
        convert hstep using 2
        exact Fin.ext hi1.symm
      · have hnot : ¬ (i.1 + 1 < 3 * k) := hlt
        simp only [v, Fin.val_castSucc, Fin.val_succ, dif_pos i.2, dif_neg hnot]
        have hstep := hwadj ⟨i.1, by omega⟩
        have hi1 : ((⟨i.1, by omega⟩ : Fin (3 * (k - 1) + 3)) + 1) = 0 := by
          apply Fin.ext
          rw [Fin.val_add_one, if_pos (Fin.ext (by simp [Fin.last]; omega))]; rfl
        rw [hi1, hw0] at hstep
        intro heq
        have : w ⟨i.1, by omega⟩ = 0 := by
          have := congrArg Mo129209Proof.swap02 heq
          simpa [Mo129209Proof.swap02] using this
        exact hstep this
    have hvV : v ∈ Mo129209Proof.ValidPath (3 * k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvadj⟩
    have hc : ∀ r : Fin 3, (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = r).card = k := by
      intro r
      have hcard_eq : (Finset.univ.filter fun i : Fin (3 * k) => v i.castSucc = r).card =
          (Finset.univ.filter fun i : Fin (3 * (k - 1) + 3) =>
            w i = Mo129209Proof.swap02 r).card := by
        refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
        · intro i hi
          have heq := (Finset.mem_filter.mp hi).2
          simp only [v, Fin.val_castSucc, dif_pos i.2] at heq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← heq]; simp [Mo129209Proof.swap02]
        · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi
          refine ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have heq := (Finset.mem_filter.mp hi).2
          simp only [v, Fin.val_castSucc, dif_pos (show i.1 < 3 * k by omega)]
          rw [heq]; simp [Mo129209Proof.swap02]
      rw [hcard_eq, hwbal (Mo129209Proof.swap02 r)]
      omega
    have he : ∀ r : Fin 3, Mo129209Proof.edgeCount v r = k := by
      intro r
      have hbal := Mo129209Proof.edge_vertex_balance v hvadj r
      rw [hv0, hvlast, hc r] at hbal
      have hle : Mo129209Proof.edgeCount v r ≤ 3 * k := by
        unfold Mo129209Proof.edgeCount
        exact (Finset.card_le_univ _).trans (by simp)
      omega
    have hvtr : Mo129209Proof.edgeTriple v = (k, k, k) := by
      simp [Mo129209Proof.edgeTriple, he 0, he 1, he 2]
    refine ⟨v, Finset.mem_filter.mpr ⟨hvV, hvtr⟩, ?_⟩
    ext i
    simp [v, show i.1 < 3 * k by omega, Mo129209Proof.swap02]
