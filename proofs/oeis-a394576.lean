import OMAStatements.S_oeis_a394576

namespace OMA.S_oeis_a394576

-- The bounds are indexed chronologically, while the list stores newest terms first.
private def Fits (k : ℕ) (l : List ℕ) : Prop :=
  l.length = k + 1 ∧ ∀ i ≤ k,
    (4 * (k - i) + 1) / 3 ≤ l.getD i 0 ∧
      l.getD i 0 ≤ (4 * (k - i) + 3) / 3

private theorem fits_cons {k x : ℕ} {l : List ℕ} (h : Fits k l)
    (hx : (4 * (k + 1) + 1) / 3 ≤ x) (hx' : x ≤ (4 * (k + 1) + 3) / 3) :
    Fits (k + 1) (x :: l) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], ?_⟩
  intro i hi
  cases i with
  | zero => simpa using And.intro hx hx'
  | succ i => simpa using h i (by omega)

private def triple (l : List ℕ) (i : ℕ) : ℕ :=
  l.getD i 0 + l.getD (i + 1) 0 + l.getD (i + 2) 0

private theorem mem_triples {l : List ℕ} {t : ℕ} :
    t ∈ triples l ↔ ∃ i < l.length - 2, triple l i = t := by
  simp [triples, triple]

-- The triple starting at chronological index j lies between 4*(j+1) and 4*(j+1)+2.
private theorem triple_bounds {k : ℕ} {l : List ℕ} (h : Fits k l)
    {i : ℕ} (hi : i < l.length - 2) :
    4 * (k - i - 1) ≤ triple l i ∧ triple l i ≤ 4 * (k - i - 1) + 2 := by
  obtain ⟨hlen, h⟩ := h
  have h₀ := h i (by omega)
  have h₁ := h (i + 1) (by omega)
  have h₂ := h (i + 2) (by omega)
  unfold triple
  have hm := Nat.mod_lt (k - (i + 2)) (by decide : 0 < 3)
  interval_cases hr : (k - (i + 2)) % 3 <;> omega

private theorem mem_triples_cons {l : List ℕ} {t : ℕ} (h : t ∈ triples l)
    (x : ℕ) : t ∈ triples (x :: l) := by
  obtain ⟨i, hi, rfl⟩ := mem_triples.mp h
  apply mem_triples.mpr
  refine ⟨i + 1, ?_, ?_⟩
  · simp only [List.length_cons]
    omega
  · simp [triple, Nat.add_assoc]

private theorem block_unique {k b t m : ℕ} {l : List ℕ} (h : Fits k l)
    (ht : t ∈ triples l) (ht₁ : 4 * b ≤ t) (ht₂ : t ≤ 4 * b + 3)
    (hm₁ : 4 * b ≤ m) (hm₂ : m ≤ 4 * b + 3) :
    m ∈ triples l ↔ m = t := by
  refine ⟨?_, fun he => he.symm ▸ ht⟩
  intro hm
  obtain ⟨i, hi, rfl⟩ := mem_triples.mp ht
  obtain ⟨j, hj, rfl⟩ := mem_triples.mp hm
  have hb₁ := triple_bounds h hi
  have hb₂ := triple_bounds h hj
  have hlen := h.1
  have : j = i := by omega
  rw [this]

private theorem next_eq {l : List ℕ} {m : ℕ} (hhead : l.headD 0 < m)
    (hm : m ∉ triples l)
    (hskip : ∀ j, l.headD 0 < j → j < m → j ∈ triples l) :
    next l = m := by
  have hmem : m ∈ {j : ℕ | l.headD 0 < j ∧ j ∉ triples l} := ⟨hhead, hm⟩
  have hle : next l ≤ m := Nat.sInf_le hmem
  have hn : l.headD 0 < next l ∧ next l ∉ triples l := Nat.sInf_mem ⟨m, hmem⟩
  exact le_antisymm hle (Nat.le_of_not_gt fun hlt => hn.2 (hskip _ hn.1 hlt))

-- While visiting a block, keep the excluded triple t together with the current head.
private def Stage (t k p : ℕ) : Prop :=
  Fits k (terms k) ∧ (terms k).headD 0 = p ∧ t ∈ triples (terms k)

private theorem advance {k b t p m : ℕ} (h : Stage t k p)
    (ht : 4 * b ≤ t ∧ t ≤ 4 * b + 2) (hm : 4 * b ≤ m ∧ m ≤ 4 * b + 3)
    (hx : (4 * (k + 1) + 1) / 3 ≤ m ∧ m ≤ (4 * (k + 1) + 3) / 3)
    (hpm : p < m) (hne : m ≠ t) (hskip : ∀ u, p < u → u < m → u = t) :
    Stage t (k + 1) m := by
  obtain ⟨fit, head, mem⟩ := h
  have hn : next (terms k) = m := by
    apply next_eq (by omega) (fun hmem =>
      hne ((block_unique fit mem ht.1 (by omega) hm.1 hm.2).mp hmem))
    intro u hu hu'
    exact hskip u (by omega) hu' ▸ mem
  unfold Stage
  rw [terms, hn]
  exact ⟨fits_cons fit hx.1 hx.2, rfl, mem_triples_cons mem m⟩

-- The earlier terms already contain the triple that excludes one entry of this block.
-- Its other three entries are therefore appended in order.
private theorem finish_block {b : ℕ} (hb : 0 < b)
    (hf : Fits (3 * b - 1) (terms (3 * b - 1)))
    (hh : (terms (3 * b - 1)).headD 0 = 4 * b - 1) :
    Fits (3 * b) (terms (3 * b)) ∧
      Fits (3 * b + 1) (terms (3 * b + 1)) ∧
      Fits (3 * b + 2) (terms (3 * b + 2)) := by
  let k := 3 * b - 1
  let l := terms k
  let i := k - b - 1
  let t := triple l i
  have hi : i < l.length - 2 := by
    have hlen := hf.1
    dsimp [i, l, k]
    omega
  have ht : t ∈ triples l := mem_triples.mpr ⟨i, hi, rfl⟩
  have hbounds := triple_bounds hf hi
  have he : k - i - 1 = b := by dsimp [i, k]; omega
  rw [he] at hbounds
  change 4 * b ≤ t ∧ t ≤ 4 * b + 2 at hbounds
  -- These are the entries of the block in order, with t omitted.
  let entry (r : ℕ) := if 4 * b + r < t then 4 * b + r else 4 * b + r + 1
  have hk : 3 * b = k + 1 := by dsimp [k]; omega
  have start : Stage t k (4 * b - 1) := ⟨hf, hh, ht⟩
  have run (r : ℕ) (hr : r ≤ 2) : Stage t (3 * b + r) (entry r) := by
    induction r with
    | zero =>
      rw [Nat.add_zero, hk]
      apply advance (b := b) start hbounds <;> simp only [entry] <;> split_ifs <;> omega
    | succ r ih =>
      apply advance (b := b) (ih (by omega)) hbounds <;>
        simp only [entry] <;> split_ifs <;> omega
  exact ⟨(run 0 (by decide)).1, (run 1 (by decide)).1, (run 2 (by decide)).1⟩

private theorem fits_block (b : ℕ) :
    Fits (3 * b) (terms (3 * b)) ∧
      Fits (3 * b + 1) (terms (3 * b + 1)) ∧
      Fits (3 * b + 2) (terms (3 * b + 2)) := by
  induction b with
  | zero =>
    have h₁ : next [1] = 2 := by apply next_eq <;> simp [triples]
    have h₂ : next [2, 1] = 3 := by
      apply next_eq <;> simp [triples]
      omega
    norm_num [terms, Fits, h₁, h₂]
    decide
  | succ b ih =>
    obtain ⟨_, _, last⟩ := ih
    have head := last.2 0 (Nat.zero_le _)
    rw [← List.headD_eq_getD] at head
    apply finish_block (by omega) <;> rw [show 3 * (b + 1) - 1 = 3 * b + 2 by omega]
    · exact last
    · omega

end OMA.S_oeis_a394576

theorem OMA.solution : type_of% @OMA.S_oeis_a394576.main := by
  intro n hn
  open OMA.S_oeis_a394576 in
    have hf : Fits (n - 1) (terms (n - 1)) := by
      obtain ⟨h₀, h₁, h₂⟩ := fits_block ((n - 1) / 3)
      grind
    have h := (hf.2 0 (Nat.zero_le _)).2
    rw [a, List.headD_eq_getD]
    omega
