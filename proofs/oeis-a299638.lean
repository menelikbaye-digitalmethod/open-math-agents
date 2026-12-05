import OMAStatements.S_oeis_a299638

/-!
Disproof of OEIS A299638 (Clark Kimberling conjecture).

At `n = 26`, the sequence values are
`a 26 = 111, b 26 = 112, c 26 = 113, d 26 = 115, e 26 = 451`
(since `e 6 = 114` was already placed at step 6).
Hence `17 * (26 + 1) - 3 - 4 * c 26 = 459 - 3 - 452 = 4 > 3`,
refuting the conjectured upper bound `≤ 3` on `17 * (n + 1) - 3 - 4 * c n`.
-/

namespace OMA.A299638Proof

open OMA.S_oeis_a299638

private def findNew (es : List ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if k ∈ es then findNew es fuel (k + 1) else k

private lemma findNew_ge (es : List ℕ) : ∀ fuel k, k ≤ findNew es fuel k
  | 0, _ => le_rfl
  | fuel + 1, k => by
    simp only [findNew]
    split_ifs
    · exact le_trans (Nat.le_succ k) (findNew_ge es fuel (k + 1))
    · exact le_rfl

private lemma findNew_not_mem (es : List ℕ) :
    ∀ fuel k, (∃ m, k ≤ m ∧ m < k + fuel ∧ m ∉ es) → findNew es fuel k ∉ es
  | 0, k, ⟨m, hm1, hm2, _⟩ => by omega
  | fuel + 1, k, ⟨m, hm1, hm2, hmn⟩ => by
    simp only [findNew]
    split_ifs with hk
    · apply findNew_not_mem es fuel (k + 1)
      refine ⟨m, ?_, by omega, hmn⟩
      have hne : m ≠ k := fun h => hmn (h ▸ hk)
      omega
    · exact hk

private lemma findNew_min (es : List ℕ) :
    ∀ fuel k m, k ≤ m → m < findNew es fuel k → m ∈ es
  | 0, k, m, hkm, hlt => by simp [findNew] at hlt; omega
  | fuel + 1, k, m, hkm, hlt => by
    simp only [findNew] at hlt
    split_ifs at hlt with hk
    · by_cases heq : m = k
      · exact heq ▸ hk
      · exact findNew_min es fuel (k + 1) m (by omega) hlt
    · omega

private lemma exists_not_mem_range (es : List ℕ) (k : ℕ) :
    ∃ m, k ≤ m ∧ m < k + (es.length + 1) ∧ m ∉ es := by
  let S : Finset ℕ := (Finset.range (es.length + 1)).image (k + ·)
  have hcard : es.toFinset.card < S.card := by
    rw [Finset.card_image_of_injective _ (add_right_injective k), Finset.card_range]
    exact Nat.lt_succ_of_le (List.toFinset_card_le es)
  obtain ⟨m, hmS, hml⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rcases Finset.mem_image.mp hmS with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  exact ⟨k + j, Nat.le_add_right k j, by omega, fun h => hml (List.mem_toFinset.mpr h)⟩

private def nextNew (lo : ℕ) (es : List ℕ) : ℕ :=
  findNew es (es.length + 1) lo

private lemma nextNew_ge (lo : ℕ) (es : List ℕ) : lo ≤ nextNew lo es :=
  findNew_ge es (es.length + 1) lo

private lemma leastNew_eq_nextNew (s : Finset ℕ) (lo : ℕ) (es : List ℕ)
    (hlo : 0 < lo)
    (hs : ∀ x, x ∈ s ↔ (0 < x ∧ x < lo) ∨ x ∈ es) :
    leastNew s = nextNew lo es := by
  have hnot : nextNew lo es ∉ es :=
    findNew_not_mem es (es.length + 1) lo (exists_not_mem_range es lo)
  have hge : lo ≤ nextNew lo es := nextNew_ge lo es
  have hpos : 0 < nextNew lo es := by omega
  have hnotS : nextNew lo es ∉ s := by
    rw [hs]
    rintro (⟨_, hlt⟩ | hmem)
    · omega
    · exact hnot hmem
  have hne : ({k : ℕ | 0 < k ∧ k ∉ s}).Nonempty := ⟨nextNew lo es, hpos, hnotS⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpos, hnotS⟩
  · refine le_csInf hne ?_
    rintro m ⟨hm0, hmS⟩
    by_contra hlt
    apply hmS
    rw [hs]
    by_cases hmlo : m < lo
    · exact Or.inl ⟨hm0, hmlo⟩
    · have hmlt : m < findNew es (es.length + 1) lo := by
        change m < nextNew lo es
        omega
      exact Or.inr (findNew_min es (es.length + 1) lo m (by omega) hmlt)

private lemma mem_insert_nextNew (s : Finset ℕ) (lo : ℕ) (es : List ℕ)
    (hlo : 0 < lo)
    (hs : ∀ x, x ∈ s ↔ (0 < x ∧ x < lo) ∨ x ∈ es) :
    ∀ x, x ∈ insert (nextNew lo es) s ↔ (0 < x ∧ x < nextNew lo es + 1) ∨ x ∈ es := by
  have hge : lo ≤ nextNew lo es := nextNew_ge lo es
  intro x
  rw [Finset.mem_insert, hs]
  constructor
  · rintro (rfl | ⟨hx0, hxlt⟩ | hmem)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨hx0, by omega⟩
    · exact Or.inr hmem
  · rintro (⟨hx0, hxlt⟩ | hmem)
    · by_cases heq : x = nextNew lo es
      · exact Or.inl heq
      · by_cases hxlo : x < lo
        · exact Or.inr (Or.inl ⟨hx0, hxlo⟩)
        · have hxlt2 : x < findNew es (es.length + 1) lo := by
            change x < nextNew lo es
            omega
          exact Or.inr (Or.inr (findNew_min es (es.length + 1) lo x (by omega) hxlt2))
    · exact Or.inr (Or.inr hmem)

private def stepE (p : ℕ × ℕ × ℕ × List ℕ) : ℕ × ℕ × ℕ × List ℕ :=
  let lo := p.1
  let es := p.2.2.2
  let A := nextNew lo es
  let B := nextNew (A + 1) es
  let C := nextNew (B + 1) es
  let D := nextNew (C + 1) es
  let E := A + B + C + D
  (D + 1, C, E, E :: es)

private def stateE : ℕ → ℕ × ℕ × ℕ × List ℕ
  | 0 => (5, 3, 10, [10])
  | n + 1 => stepE (stateE n)

private lemma state_equiv (n : ℕ) :
    (state n).2.2.1 = (stateE n).2.1 ∧
    0 < (stateE n).1 ∧
    (∀ x, x ∈ (state n).2.2.2.2.2 ↔ (0 < x ∧ x < (stateE n).1) ∨ x ∈ (stateE n).2.2.2) := by
  induction n with
  | zero =>
    refine ⟨rfl, by decide, ?_⟩
    intro x
    simp only [state, stateE, Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
    omega
  | succ n ih =>
    rcases ih with ⟨_, hlo, hU⟩
    set S := (state n).2.2.2.2.2 with hS_def
    set lo := (stateE n).1 with hlo_def
    set es := (stateE n).2.2.2 with hes_def
    have hA : leastNew S = nextNew lo es := leastNew_eq_nextNew S lo es hlo hU
    set A := nextNew lo es
    have hUA : ∀ x, x ∈ insert A S ↔ (0 < x ∧ x < A + 1) ∨ x ∈ es :=
      mem_insert_nextNew S lo es hlo hU
    have hB : leastNew (insert A S) = nextNew (A + 1) es :=
      leastNew_eq_nextNew (insert A S) (A + 1) es (by omega) hUA
    set B := nextNew (A + 1) es
    have hUB : ∀ x, x ∈ insert B (insert A S) ↔ (0 < x ∧ x < B + 1) ∨ x ∈ es :=
      mem_insert_nextNew (insert A S) (A + 1) es (by omega) hUA
    have hC : leastNew (insert B (insert A S)) = nextNew (B + 1) es :=
      leastNew_eq_nextNew (insert B (insert A S)) (B + 1) es (by omega) hUB
    set C := nextNew (B + 1) es
    have hUC : ∀ x, x ∈ insert C (insert B (insert A S)) ↔ (0 < x ∧ x < C + 1) ∨ x ∈ es :=
      mem_insert_nextNew (insert B (insert A S)) (B + 1) es (by omega) hUB
    have hD : leastNew (insert C (insert B (insert A S))) = nextNew (C + 1) es :=
      leastNew_eq_nextNew (insert C (insert B (insert A S))) (C + 1) es (by omega) hUC
    set D := nextNew (C + 1) es
    have hUD : ∀ x, x ∈ insert D (insert C (insert B (insert A S))) ↔
        (0 < x ∧ x < D + 1) ∨ x ∈ es :=
      mem_insert_nextNew (insert C (insert B (insert A S))) (C + 1) es (by omega) hUC
    have hstep : state (n + 1) =
        (A, B, C, D, A + B + C + D,
          insert (A + B + C + D) (insert D (insert C (insert B (insert A S))))) := by
      dsimp only [state]
      rw [← hS_def, hA, hB, hC, hD]
    have hstepE : stateE (n + 1) = (D + 1, C, A + B + C + D, (A + B + C + D) :: es) := rfl
    rw [hstep, hstepE]
    refine ⟨rfl, Nat.succ_pos D, ?_⟩
    intro x
    rw [Finset.mem_insert, List.mem_cons, hUD]
    tauto

lemma c_26 : c 26 = 113 := by
  have h1 : c 26 = (stateE 26).2.1 := (state_equiv 26).1
  have h2 : (stateE 26).2.1 = 113 := by decide +kernel
  exact h1.trans h2

end OMA.A299638Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299638.main) := by
  intro h
  have hc := (h 26).2.2.1.2
  rw [OMA.A299638Proof.c_26] at hc
  omega
