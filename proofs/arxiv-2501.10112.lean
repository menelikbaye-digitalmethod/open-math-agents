import OMAStatements.S_arxiv_2501_10112

/-!
# arXiv 2501.10112: the complement of a path graph is word-representable

The word is `L₁ L₂`, where `L₁` lists the vertices with `2j - 1` and `2j` swapped and
`L₂` lists them with `2j` and `2j + 1` swapped. Every letter occurs once in each half,
so `x` and `y` alternate exactly when both halves put them in the same order, which
happens exactly when `x` and `y` are not consecutive on the path.
-/

namespace OMA.P_arxiv_2501_10112

open OMA.S_arxiv_2501_10112

/-- First permutation: swaps `2j - 1` and `2j`. -/
def t1 (n k : ℕ) : ℕ :=
  if k % 2 = 1 then (if k + 1 < n then k + 1 else k) else (if k = 0 then 0 else k - 1)

/-- Second permutation: swaps `2j` and `2j + 1`. -/
def t2 (n k : ℕ) : ℕ :=
  if k % 2 = 0 then (if k + 1 < n then k + 1 else k) else k - 1

lemma t1_spec (n k : ℕ) (hk : k < n) :
    (k % 2 = 1 ∧ k + 1 < n ∧ t1 n k = k + 1) ∨ (k % 2 = 1 ∧ n ≤ k + 1 ∧ t1 n k = k) ∨
    (k = 0 ∧ t1 n k = 0) ∨ (k % 2 = 0 ∧ k ≠ 0 ∧ t1 n k + 1 = k) := by
  unfold t1; split_ifs <;> omega

lemma t2_spec (n k : ℕ) (hk : k < n) :
    (k % 2 = 0 ∧ k + 1 < n ∧ t2 n k = k + 1) ∨ (k % 2 = 0 ∧ n ≤ k + 1 ∧ t2 n k = k) ∨
    (k % 2 = 1 ∧ t2 n k + 1 = k) := by
  unfold t2; split_ifs <;> omega

lemma t1_lt {n k : ℕ} (hk : k < n) : t1 n k < n := by
  rcases t1_spec n k hk with h | h | h | h <;> omega

lemma t2_lt {n k : ℕ} (hk : k < n) : t2 n k < n := by
  rcases t2_spec n k hk with h | h | h <;> omega

lemma t1_t1 {n k : ℕ} (hk : k < n) : t1 n (t1 n k) = k := by
  rcases t1_spec n k hk with h | h | h | h <;>
  rcases t1_spec n (t1 n k) (t1_lt hk) with h' | h' | h' | h' <;> omega

lemma t2_t2 {n k : ℕ} (hk : k < n) : t2 n (t2 n k) = k := by
  rcases t2_spec n k hk with h | h | h <;>
  rcases t2_spec n (t2 n k) (t2_lt hk) with h' | h' | h' <;> omega

/-- The two permutations put `x < y` in the same order exactly when `x, y` are not
consecutive. -/
lemma order_iff (n x y : ℕ) (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    ((t1 n x < t1 n y ↔ t2 n x < t2 n y) ↔ ¬ (x + 1 = y ∨ y + 1 = x)) := by
  rcases t1_spec n x hx with h1 | h1 | h1 | h1 <;>
  rcases t1_spec n y hy with h2 | h2 | h2 | h2 <;>
  rcases t2_spec n x hx with h3 | h3 | h3 <;>
  rcases t2_spec n y hy with h4 | h4 | h4 <;> omega

def s1 (n : ℕ) (k : Fin n) : Fin n := ⟨t1 n k, t1_lt k.2⟩

def s2 (n : ℕ) (k : Fin n) : Fin n := ⟨t2 n k, t2_lt k.2⟩

lemma s1_s1 (n : ℕ) (k : Fin n) : s1 n (s1 n k) = k := Fin.ext (t1_t1 k.2)

lemma s2_s2 (n : ℕ) (k : Fin n) : s2 n (s2 n k) = k := Fin.ext (t2_t2 k.2)

lemma filter_range (n a b : ℕ) (hab : a < b) :
    (List.range n).filter (fun k => k = a ∨ k = b) =
      (if a < n then [a] else []) ++ (if b < n then [b] else []) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases ha : n = a
    · subst ha; simp; split_ifs <;> simp_all <;> omega
    · by_cases hb : n = b
      · subst hb; simp [ha]; split_ifs <;> simp_all <;> omega
      · simp [ha, hb]; split_ifs <;> simp_all <;> omega

lemma filter_fin {n : ℕ} (a b : Fin n) (hab : a.val < b.val) :
    (List.finRange n).filter (fun k => k = a ∨ k = b) = [a, b] := by
  apply List.map_injective_iff.2 Fin.val_injective
  have hp : (fun k : Fin n => decide (k = a ∨ k = b)) =
      (fun m : ℕ => decide (m = a.val ∨ m = b.val)) ∘ Fin.val := by
    funext k; simp [Fin.ext_iff]
  rw [hp, ← List.filter_map, List.map_coe_finRange_eq_range, filter_range _ _ _ hab]
  simp [a.2, b.2]

lemma filter_word {n : ℕ} (s : Fin n → Fin n) (hs : ∀ k, s (s k) = k) (x y : Fin n)
    (hxy : x ≠ y) :
    ((List.finRange n).map s).filter (fun z => z = x ∨ z = y) =
      if (s x).val < (s y).val then [x, y] else [y, x] := by
  rw [List.filter_map]
  have key : ∀ k a, s k = a ↔ k = s a := fun k a => by
    constructor
    · rintro rfl; exact (hs k).symm
    · rintro rfl; exact hs a
  have hne : s x ≠ s y := fun h => hxy (by rw [← hs x, h, hs y])
  split_ifs with h
  · have hp : ((fun z => decide (z = x ∨ z = y)) ∘ s) = fun k => decide (k = s x ∨ k = s y) := by
      funext k; simp [key]
    rw [hp, filter_fin _ _ h]; simp [hs]
  · have h' : (s y).val < (s x).val := by
      have : (s x).val ≠ (s y).val := fun e => hne (Fin.ext e)
      omega
    have hp : ((fun z => decide (z = x ∨ z = y)) ∘ s) = fun k => decide (k = s y ∨ k = s x) := by
      funext k; simp [key, or_comm]
    rw [hp, filter_fin _ _ h']; simp [hs]

theorem main_proof : type_of% @OMA.S_arxiv_2501_10112.main := by
  intro n
  refine ⟨(List.finRange n).map (s1 n) ++ (List.finRange n).map (s2 n), fun v => ?_,
    fun x y hxy => ?_⟩
  · exact List.mem_append_left _ (List.mem_map.2 ⟨s1 n v, List.mem_finRange _, s1_s1 n v⟩)
  · have hv : x.val ≠ y.val := fun e => hxy (Fin.ext e)
    have hord := order_iff n x y x.2 y.2 hv
    rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj, Alternate, List.filter_append,
      filter_word _ (s1_s1 n) x y hxy, filter_word _ (s2_s2 n) x y hxy]
    simp only [s1, s2] at *
    by_cases h1 : t1 n x < t1 n y <;> by_cases h2 : t2 n x < t2 n y <;>
      simp [h1, h2, hxy, Ne.symm hxy] at hord ⊢ <;> tauto

end OMA.P_arxiv_2501_10112

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_10112.main :=
  OMA.P_arxiv_2501_10112.main_proof
