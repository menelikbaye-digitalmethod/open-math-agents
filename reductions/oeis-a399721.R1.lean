import OMAStatements.S_oeis_a399721

/-!
# Reduction of OEIS A399721 (Lucas–Collatz Attractors)

Proves unconditionally two structural invariants of the Lucas–Collatz step function `step`:
1. Positivity: `0 < n → 0 < step n` (from `((indices n).map lucas).sum = n`).
2. Exact mod-5 dynamics: `step n % 5 = (2 * n) % 5` (from `lucas (k - 1) ≡ 2 * lucas k [MOD 5]`
   for all `k ≥ 1`), which proves that the two basins `5 ∣ n` and `5 ∤ n` are invariant under
   `step` and explains the two-basin attractor split `{5, 70}` vs `{2, 23}`.
3. Direct verification of all 33 base cases (`n ≤ 70` for `5 ∣ n` and `n ≤ 23` for `5 ∤ n`).

By strong induction on `n`, this reduces the full attractor conjecture to strict descent
(`∃ t > 0, step^[t] n < n`) on each invariant basin (`H1` for `5 ∣ n, n > 70`; `H2` for
`5 ∤ n, n > 23`).
-/

namespace OMA.R_oeis_a399721_R1

open OMA.S_oeis_a399721

private lemma lucasPair_pos (k : ℕ) : 0 < (lucasPair k).1 ∧ 0 < (lucasPair k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [lucasPair]
    exact ⟨ih.2, Nat.add_pos_left ih.1 _⟩

private lemma lucas_pos (k : ℕ) : 0 < lucas k := (lucasPair_pos k).1

private lemma lucasPair_mod5 (k : ℕ) : (lucasPair k).2 % 5 = (3 * (lucasPair k).1) % 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [lucasPair]
    omega

private lemma lucas_pred_mod5 {k : ℕ} (hk : 1 ≤ k) :
    lucas (k - 1) % 5 = (2 * lucas k) % 5 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := lucasPair_mod5 j
  simp only [Nat.add_sub_cancel, lucas, lucasPair]
  omega

private lemma greedyIndices_sum : ∀ fuel m : ℕ, m ≤ fuel →
    ((greedyIndices fuel m).map lucas).sum = m
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this
    rfl
  | fuel + 1, 0, _ => rfl
  | fuel + 1, 1, _ => rfl
  | fuel + 1, 2, _ => rfl
  | fuel + 1, m + 3, hm => by
    simp only [greedyIndices, List.map_cons, List.sum_cons]
    let B := 2 * (m + 3).log2 + 1
    let k := Nat.findGreatest (fun i => lucas i ≤ m + 3) B
    have h2le : 2 ≤ B := by
      have : 1 ≤ (m + 3).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
      omega
    have h2ok : lucas 2 ≤ m + 3 := by
      have : lucas 2 = 3 := rfl
      omega
    have hk_le : lucas k ≤ m + 3 :=
      Nat.findGreatest_spec (P := fun i => lucas i ≤ m + 3) (m := 2) h2le h2ok
    have hk_pos : 0 < lucas k := lucas_pos k
    have hrem : m + 3 - lucas k ≤ fuel := by omega
    change lucas k + ((greedyIndices fuel (m + 3 - lucas k)).map lucas).sum = m + 3
    rw [greedyIndices_sum fuel (m + 3 - lucas k) hrem]
    omega

private lemma indices_sum (n : ℕ) : ((indices n).map lucas).sum = n :=
  greedyIndices_sum n n le_rfl

private lemma sum_shift_mod5 : ∀ (l : List ℕ), (∀ k ∈ l, 1 ≤ k) →
    ((l.map (fun k => k - 1)).map lucas).sum % 5 = (2 * (l.map lucas).sum) % 5
  | [], _ => rfl
  | k :: ks, h => by
    have hk : 1 ≤ k := h k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]
    have h1 := lucas_pred_mod5 hk
    have h2 := sum_shift_mod5 ks hks
    omega

private lemma step_mod5 (n : ℕ) : step n % 5 = (2 * n) % 5 := by
  unfold step
  dsimp only
  split_ifs with h0 hcanon
  · rfl
  · have hpos : ∀ k ∈ indices n, 1 ≤ k := by
      intro k hk
      by_contra hlt
      have : k = 0 := by omega
      subst this
      exact h0 hk
    rw [sum_shift_mod5 (indices n) hpos, indices_sum n]
  · rfl

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  dsimp only
  split_ifs with h0 hcanon
  · omega
  · have hne : indices n ≠ [] := by
      intro hemp
      have := indices_sum n
      rw [hemp] at this
      simp at this
      omega
    cases hd : indices n with
    | nil => exact absurd hd hne
    | cons k ks =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_pos_left (lucas_pos (k - 1)) _
  · omega

private lemma iter_step_pos (t : ℕ) {n : ℕ} (hn : 0 < n) : 0 < step^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos ih

private lemma iter_step_mod5_iff (t n : ℕ) : (step^[t] n) % 5 = 0 ↔ n % 5 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', step_mod5]
    have h2 : (2 * step^[t] n) % 5 = 0 ↔ (step^[t] n) % 5 = 0 := by omega
    exact h2.trans ih

private lemma base_div5 {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 70) (h5 : n % 5 = 0) :
    ∃ t : ℕ, step^[t] n = 5 ∨ step^[t] n = 70 := by
  have hcases :
      n = 5 ∨ n = 10 ∨ n = 15 ∨ n = 20 ∨ n = 25 ∨ n = 30 ∨ n = 35 ∨
      n = 40 ∨ n = 45 ∨ n = 50 ∨ n = 55 ∨ n = 60 ∨ n = 65 ∨ n = 70 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inl (by decide)⟩
  · exact ⟨2, Or.inl (by decide)⟩
  · exact ⟨5, Or.inl (by decide)⟩
  · exact ⟨3, Or.inl (by decide)⟩
  · exact ⟨6, Or.inl (by decide)⟩
  · exact ⟨1, Or.inr (by decide)⟩
  · exact ⟨4, Or.inl (by decide)⟩
  · exact ⟨4, Or.inr (by decide)⟩
  · exact ⟨7, Or.inl (by decide)⟩
  · exact ⟨2, Or.inr (by decide)⟩
  · exact ⟨7, Or.inr (by decide)⟩
  · exact ⟨5, Or.inl (by decide)⟩
  · exact ⟨0, Or.inr rfl⟩

private lemma base_ndiv5 {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 23) (h5 : n % 5 ≠ 0) :
    ∃ t : ℕ, step^[t] n = 2 ∨ step^[t] n = 23 := by
  have hcases :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨
      n = 21 ∨ n = 22 ∨ n = 23 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl (by decide)⟩
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨2, Or.inl (by decide)⟩
  · exact ⟨3, Or.inl (by decide)⟩
  · exact ⟨9, Or.inl (by decide)⟩
  · exact ⟨4, Or.inl (by decide)⟩
  · exact ⟨10, Or.inl (by decide)⟩
  · exact ⟨7, Or.inl (by decide)⟩
  · exact ⟨5, Or.inl (by decide)⟩
  · exact ⟨8, Or.inl (by decide)⟩
  · exact ⟨18, Or.inl (by decide)⟩
  · exact ⟨11, Or.inl (by decide)⟩
  · exact ⟨21, Or.inl (by decide)⟩
  · exact ⟨16, Or.inl (by decide)⟩
  · exact ⟨6, Or.inl (by decide)⟩
  · exact ⟨19, Or.inl (by decide)⟩
  · exact ⟨9, Or.inl (by decide)⟩
  · exact ⟨12, Or.inl (by decide)⟩
  · exact ⟨0, Or.inr rfl⟩

/-- Strict descent in the `5 ∣ n` invariant basin: every multiple of 5 greater than 70
eventually drops below itself under `step`. -/
def H1 : Prop :=
  ∀ n : ℕ, 70 < n → n % 5 = 0 → ∃ t : ℕ, 0 < t ∧ step^[t] n < n

/-- Strict descent in the `5 ∤ n` invariant basin: every non-multiple of 5 greater than 23
eventually drops below itself under `step`. -/
def H2 : Prop :=
  ∀ n : ℕ, 23 < n → n % 5 ≠ 0 → ∃ t : ℕ, 0 < t ∧ step^[t] n < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399721.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0
    by_cases h5 : n % 5 = 0
    · simp only [h5, ↓reduceIte]
      by_cases hle : n ≤ 70
      · exact base_div5 hn0 hle h5
      · obtain ⟨t₁, _, hlt⟩ := h1 n (by omega) h5
        have hpos₁ : 0 < step^[t₁] n := iter_step_pos t₁ hn0
        have h5₁ : (step^[t₁] n) % 5 = 0 := (iter_step_mod5_iff t₁ n).mpr h5
        obtain ⟨t₂, ht₂⟩ := ih (step^[t₁] n) hlt hpos₁
        simp only [h5₁, ↓reduceIte] at ht₂
        refine ⟨t₂ + t₁, ?_⟩
        rwa [Function.iterate_add_apply]
    · simp only [h5, ↓reduceIte]
      by_cases hle : n ≤ 23
      · exact base_ndiv5 hn0 hle h5
      · obtain ⟨t₁, _, hlt⟩ := h2 n (by omega) h5
        have hpos₁ : 0 < step^[t₁] n := iter_step_pos t₁ hn0
        have h5₁ : (step^[t₁] n) % 5 ≠ 0 := fun h => h5 ((iter_step_mod5_iff t₁ n).mp h)
        obtain ⟨t₂, ht₂⟩ := ih (step^[t₁] n) hlt hpos₁
        simp only [h5₁, ↓reduceIte] at ht₂
        refine ⟨t₂ + t₁, ?_⟩
        rwa [Function.iterate_add_apply]

end OMA.R_oeis_a399721_R1
