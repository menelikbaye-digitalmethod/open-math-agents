import OMAStatements.S_oeis_a394676

namespace OMA.S_oeis_a394676

private noncomputable def term (i : ℕ) := a (i + 1)
private noncomputable def sumFour (i : ℕ) :=
  term i + term (i + 1) + term (i + 2) + term (i + 3)

private theorem term_zero : term 0 = 1 := rfl

private theorem term_succ (i : ℕ) : term (i + 1) = next (terms (i + 1)) := by
  simp only [term, a, terms, List.getLastD_concat]

-- Express the finite history in sequence indices, so subsequent steps can use the greedy rule directly.
private theorem history (n : ℕ) : terms n = List.ofFn (fun i : Fin n => term i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have append : terms (n + 1) = terms n ++ [term n] := by
      cases n with
      | zero => rfl
      | succ n => simp only [term_succ]; rfl
    rw [append, List.ofFn_succ', List.concat_eq_append, ih]
    rfl

private def eligible (n : ℕ) : Set ℕ :=
  {m | term n < m ∧ ∀ k, k + 3 ≤ n → sumFour k ≠ m}

private theorem greedy (n : ℕ) : term (n + 1) = sInf (eligible n) := by
  rw [term_succ, next]
  congr 1
  ext m
  change (term n < m ∧ _) ↔ (term n < m ∧ _)
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  rw [history, List.length_ofFn, Nat.lt_succ_iff]
  apply forall_congr'
  intro hk
  unfold sumFour
  have get (i : ℕ) (hi : i < n + 1) :
      (List.ofFn (fun j : Fin (n + 1) => term j.val)).getD i 0 = term i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  rw [get k (by omega), get (k + 1) (by omega), get (k + 2) (by omega), get (k + 3) (by omega)]

private theorem chosen (n : ℕ) : term (n + 1) ∈ eligible n := by
  rw [greedy]
  apply Nat.sInf_mem
  let M := (Finset.range (n + 1)).sup sumFour
  refine ⟨max (term n) M + 1, Nat.lt_succ_of_le (le_max_left _ _), fun k hk => ?_⟩
  have : sumFour k ≤ M := Finset.le_sup (f := sumFour) (Finset.mem_range.mpr (by omega))
  omega

private theorem term_mono : StrictMono term :=
  strictMono_nat_of_lt_succ fun i => (chosen i).1

private theorem index_le_term (i : ℕ) : i + 1 ≤ term i := by
  induction i with
  | zero => rw [term_zero]
  | succ i ih =>
    exact (Nat.succ_le_succ ih).trans (term_mono (Nat.lt_succ_self i))

private theorem term_pos (i : ℕ) : 0 < term i :=
  (Nat.succ_pos i).trans_le (index_le_term i)

private theorem sum_mono : StrictMono sumFour := by
  intro i j h
  dsimp [sumFour]
  have := term_mono h
  have := term_mono (show i + 1 < j + 1 by omega)
  have := term_mono (show i + 2 < j + 2 by omega)
  have := term_mono (show i + 3 < j + 3 by omega)
  omega

private theorem sum_ne_term (k i : ℕ) : sumFour k ≠ term i := by
  by_cases h : k + 3 < i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (chosen j).2 k (by omega)
  · have hi := term_mono.monotone (show i ≤ k + 3 by omega)
    have hp := term_pos k
    unfold sumFour
    omega

private theorem skipped (n m : ℕ) (hm : 0 < m) (hn : m ≤ term n)
    (hne : ∀ i ≤ n, term i ≠ m) : ∃ k, k + 3 < n ∧ sumFour k = m := by
  induction n with
  | zero =>
    rw [term_zero] at hn
    exact (hne 0 le_rfl (by rw [term_zero]; omega)).elim
  | succ n ih =>
    by_cases h : m ≤ term n
    · obtain ⟨k, hk, he⟩ := ih h (fun i hi => hne i (by omega))
      exact ⟨k, by omega, he⟩
    · by_contra! hall
      have hel : m ∈ eligible n := ⟨by omega, fun k hk => hall k (by omega)⟩
      have hmin := Nat.sInf_le hel
      rw [← greedy] at hmin
      exact hne (n + 1) le_rfl (by omega)

open Finset

private noncomputable def used (n : ℕ) := (range (n + 1)).image term
private noncomputable def missing (n x : ℕ) := Icc 1 x \ used n

private theorem card_missing (n x : ℕ) (hx : term n ≤ x) :
    (missing n x).card = x - (n + 1) := by
  have hsub : used n ⊆ Icc 1 x := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hi' : i ≤ n := by simpa using mem_range.mp hi
    exact mem_Icc.mpr ⟨term_pos i, (term_mono.monotone hi').trans hx⟩
  rw [missing, card_sdiff_of_subset hsub, Nat.card_Icc, used,
    card_image_of_injective _ term_mono.injective, card_range]
  omega

-- Induct on both bounds. The lower bound counts early forbidden sums, and the
-- upper bound uses the lower bound on the summands of each skipped value.
private theorem bounds (n : ℕ) :
    n + 1 + (n - 5) / 4 ≤ term n ∧ term n ≤ n + 1 + n / 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have bracket (k : ℕ) (hk : k + 3 < n) :
        5 * (k + 1) ≤ sumFour k ∧ sumFour k ≤ 5 * k + 10 := by
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have h₂ := ih (k + 2) (by omega)
      have h₃ := ih (k + 3) hk
      unfold sumFour
      constructor <;> omega
    constructor
    · let j := (n - 5) / 4
      change n + 1 + j ≤ term n
      by_contra! h
      have hx : term n ≤ n + j := by omega
      have hsub : (range j).image sumFour ⊆ missing n (n + j) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk' := mem_range.mp hk
        have hj : 4 * j ≤ n - 5 := by dsimp [j]; omega
        have hbound := (bracket k (by omega)).2
        have hpos := term_pos k
        apply mem_sdiff.mpr
        refine ⟨mem_Icc.mpr ⟨?_, by omega⟩, ?_⟩
        · unfold sumFour
          omega
        · intro hmem
          obtain ⟨i, _, he⟩ := mem_image.mp hmem
          exact sum_ne_term k i he.symm
      have hc := card_le_card hsub
      rw [card_image_of_injective _ sum_mono.injective, card_range, card_missing n _ hx] at hc
      have hcard := (index_le_term n).trans hx
      omega
    · have hsub : missing n (term n) ⊆ (range ((term n - 1) / 5)).image sumFour := by
        intro m hm
        obtain ⟨hm, hmiss⟩ := mem_sdiff.mp hm
        obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
        have hne (i : ℕ) (hi : i ≤ n) : term i ≠ m := by
          intro he
          exact hmiss (mem_image.mpr ⟨i, mem_range.mpr (by omega), he⟩)
        obtain ⟨k, hk, rfl⟩ := skipped n m hpos hle hne
        have hb := (bracket k hk).1
        have ht := hne n le_rfl
        exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
      have hc := card_le_card hsub
      rw [card_missing n _ le_rfl, card_image_of_injective _ sum_mono.injective, card_range] at hc
      omega

end OMA.S_oeis_a394676

theorem OMA.solution : type_of% @OMA.S_oeis_a394676.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have h := (OMA.S_oeis_a394676.bounds i).2
  change OMA.S_oeis_a394676.term i ≤ (5 * (i + 1) - 1) / 4
  omega

