import OMAStatements.S_arxiv_2610_40321
-- Credit: @LordMike. Shortened from the proof by @marcusbuffett.
open List


/-!
Proof of Theorem 2 of arXiv:2610.40321 (Terry Easlick), using the paper's dice.

For `n = 2k + 1` (`k ≥ 4`), in multiplicity form `A = (1^k, (k+1)^1, (2k+1)^k)`,
`B = (3^(k+1), (2k-1)^k)`, `C = (2^1, k^(k-1), (k+2)^(k+1))`. For `n = 2k` (`k ≥ 5`),
`A = (1^(k-1), 3^1, (2k-2)^1, (2k)^(k-1))`, `B = (2^1, 5^(2k-4), 7^3)`,
`C = (4^(k-1), 6^k, (2k-1)^1)`. Dice are given by face lists; `wins_ofList` turns the winning
count into a sum over the lists, which `simp` evaluates block by block.
-/
namespace OMA.P_arxiv_2610_40321

open OMA.S_arxiv_2610_40321

/-- The die whose faces are the entries of `L`. -/
def ofList (n : ℕ) (L : List ℕ) : Fin n → ℕ := fun i => L.getD i 0

theorem sum_ofList {n : ℕ} (L : List ℕ) (h : L.length = n) (f : ℕ → ℕ) :
    ∑ i : Fin n, f (ofList n L i) = (L.map f).sum := by
  subst h
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ofList]

theorem wins_ofList {n : ℕ} (L M : List ℕ) (hL : L.length = n) (hM : M.length = n) :
    wins (ofList n L) (ofList n M) =
      (L.map fun x => (M.map fun y => if y < x then 1 else 0).sum).sum := by
  unfold wins
  rw [Finset.card_filter, Finset.sum_product]
  rw [← sum_ofList L hL (fun x => (M.map fun y => if y < x then 1 else 0).sum)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_ofList M hM (fun y => if y < ofList n L i then 1 else 0)

theorem isDie_ofList {n : ℕ} (L : List ℕ) (hL : L.length = n) (hv : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n) :
    IsDie n (ofList n L) := by
  intro i
  apply hv
  simp only [ofList]
  rw [getD_eq_getElem _ _ (by omega)]
  exact getElem_mem _

theorem mem_ofList {n : ℕ} (L : List ℕ) (hL : L.length = n) (i : Fin n) : ofList n L i ∈ L := by
  simp only [ofList]
  rw [getD_eq_getElem _ _ (by omega)]
  exact getElem_mem _

theorem dis {n : ℕ} (P Q : List ℕ) (h : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y) (hP : P.length = n)
    (hQ : Q.length = n) (a b : Fin n) : ofList n P a ≠ ofList n Q b :=
  h _ (mem_ofList P hP a) _ (mem_ofList Q hQ b)

theorem final :
    ∀ n : ℕ, 9 ≤ n → ∃ A B C : Fin n → ℕ,
      IsDie n A ∧ IsDie n B ∧ IsDie n C ∧
      wins A B = n ^ 2 / 2 + 1 ∧ wins B C = n ^ 2 / 2 + 1 ∧ wins C A = n ^ 2 / 2 + 1 ∧
      ∀ i j, A i ≠ B j ∧ B i ≠ C j ∧ C i ≠ A j := by
  intro n hn
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j + 9 ∨ n = 2 * j + 10 :=
    ⟨(n - 9) / 2, by omega⟩
  · -- n = 2k + 1 with k = j + 4
    have hdiv : (2 * j + 9) ^ 2 / 2 + 1 = 2 * (j + 4) ^ 2 + 2 * (j + 4) + 1 := by
      have : (2 * j + 9) ^ 2 = 2 * (2 * (j + 4) ^ 2 + 2 * (j + 4)) + 1 := by ring
      rw [this]
      omega
    let LA := replicate (j + 4) 1 ++ [j + 5] ++ replicate (j + 4) (2 * j + 9)
    let LB := replicate (j + 5) 3 ++ replicate (j + 4) (2 * j + 7)
    let LC := [2] ++ replicate (j + 3) (j + 4) ++ replicate (j + 5) (j + 6)
    have hA : LA.length = 2 * j + 9 := by simp [LA]; omega
    have hB : LB.length = 2 * j + 9 := by simp [LB]; omega
    have hC : LC.length = 2 * j + 9 := by simp [LC]; omega
    refine ⟨ofList _ LA, ofList _ LB, ofList _ LC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isDie_ofList LA hA (by intro x hx; simp [LA] at hx; omega)
    · exact isDie_ofList LB hB (by intro x hx; simp [LB] at hx; omega)
    · exact isDie_ofList LC hC (by intro x hx; simp [LC] at hx; omega)
    · rw [wins_ofList LA LB hA hB, hdiv]
      simp (disch := omega) only [LA, LB, map_append, sum_append, map_replicate,
        sum_replicate, map_cons, map_nil, sum_cons, sum_nil, if_pos,
        if_neg, smul_eq_mul]
      ring
    · rw [wins_ofList LB LC hB hC, hdiv]
      simp (disch := omega) only [LB, LC, map_append, sum_append, map_replicate,
        sum_replicate, map_cons, map_nil, sum_cons, sum_nil, if_pos,
        if_neg, smul_eq_mul]
      ring
    · rw [wins_ofList LC LA hC hA, hdiv]
      simp (disch := omega) only [LA, LC, map_append, sum_append, map_replicate,
        sum_replicate, map_cons, map_nil, sum_cons, sum_nil, if_pos,
        if_neg, smul_eq_mul]
      ring
    · intro a b
      refine ⟨dis LA LB ?_ hA hB a b, dis LB LC ?_ hB hC a b, dis LC LA ?_ hC hA a b⟩ <;>
      · intro x hx y hy
        simp [LA, LB, LC] at hx hy
        omega
  · -- n = 2k with k = j + 5
    have hdiv : (2 * j + 10) ^ 2 / 2 + 1 = 2 * (j + 5) ^ 2 + 1 := by
      have : (2 * j + 10) ^ 2 = 2 * (2 * (j + 5) ^ 2) := by ring
      rw [this]
      omega
    let LA := replicate (j + 4) 1 ++ [3] ++ [2 * j + 8] ++ replicate (j + 4) (2 * j + 10)
    let LB := [2] ++ replicate (2 * j + 6) 5 ++ replicate 3 7
    let LC := replicate (j + 4) 4 ++ replicate (j + 5) 6 ++ [2 * j + 9]
    have hA : LA.length = 2 * j + 10 := by simp [LA]; omega
    have hB : LB.length = 2 * j + 10 := by simp [LB]
    have hC : LC.length = 2 * j + 10 := by simp [LC]; omega
    refine ⟨ofList _ LA, ofList _ LB, ofList _ LC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isDie_ofList LA hA (by intro x hx; simp [LA] at hx; omega)
    · exact isDie_ofList LB hB (by intro x hx; simp [LB] at hx; omega)
    · exact isDie_ofList LC hC (by intro x hx; simp [LC] at hx; omega)
    · rw [wins_ofList LA LB hA hB, hdiv]
      simp (disch := omega) only [LA, LB, map_append, sum_append, map_replicate,
        sum_replicate, map_cons, map_nil, sum_cons, sum_nil, if_pos,
        if_neg, smul_eq_mul]
      ring
    · rw [wins_ofList LB LC hB hC, hdiv]
      simp (disch := omega) only [LB, LC, map_append, sum_append, map_replicate,
        sum_replicate, map_cons, map_nil, sum_cons, sum_nil, if_pos,
        if_neg, smul_eq_mul]
      ring
    · rw [wins_ofList LC LA hC hA, hdiv]
      simp (disch := omega) only [LA, LC, map_append, sum_append, map_replicate,
        sum_replicate, map_cons, map_nil, sum_cons, sum_nil, if_pos,
        if_neg, smul_eq_mul]
      ring
    · intro a b
      refine ⟨dis LA LB ?_ hA hB a b, dis LB LC ?_ hB hC a b, dis LC LA ?_ hC hA a b⟩ <;>
      · intro x hx y hy
        simp [LA, LB, LC] at hx hy
        omega

end OMA.P_arxiv_2610_40321

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40321.main := OMA.P_arxiv_2610_40321.final
