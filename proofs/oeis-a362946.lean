import OMAStatements.S_oeis_a362946

open Finset OMA.S_oeis_a362946

private def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + k + 1

private def sums : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (sums k).image (· + (k + 1)) ∪ (sums k).image (· + (k + 1) ^ 2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma iv (k : ℕ) (hk : 9 ≤ k) (j : ℕ) (hj : j ≤ tri k) : tri k + 68 + 2 * j ∈ sums k := by
  have t2 (m) : 2 * tri m = m * (m + 1) := by induction m with | zero => rfl | succ m ih => simp only [tri]; nlinarith
  induction k, hk using Nat.le_induction generalizing j with
  | base => exact (by decide : ∀ i : Fin 46, tri 9 + 68 + 2 * i.1 ∈ sums 9) ⟨j, by change j ≤ 45 at hj; omega⟩
  | succ k hk ih =>
    have hle : k + 1 ≤ tri k := by have := Nat.mul_le_mul_right (k + 1) (show 2 ≤ k by omega); have := t2 k; omega
    by_cases hjk : j ≤ tri k
    · exact mem_union_left _ (mem_image.2 ⟨_, ih j hjk, by simp [tri]; omega⟩)
    · exact mem_union_right _ (mem_image.2 ⟨_, ih (j - tri k) (by simp only [tri] at hj; omega), by
        have : j - tri k + tri k = j := by omega
        have := t2 k; simp only [tri]; nlinarith⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a362946.main := (Set.finite_lt_nat 134).subset fun n hn => by
  change n < 134; by_contra! h134; apply hn.2
  have t2 (m) : 2 * tri m = m * (m + 1) := by induction m with | zero => rfl | succ m ih => simp only [tri]; nlinarith
  have rl {k m : ℕ} (h : m ∈ sums k) : ∃ e : ℕ → ℕ, (∀ i, 1 ≤ e i) ∧ m = ∑ i ∈ Icc 1 k, i ^ e i := by
    induction k generalizing m with
    | zero => exact ⟨fun _ => 1, by simp, by simpa [sums] using h⟩
    | succ k ih =>
      have adj (a) (ha : a ∈ sums k) (t) (ht : 1 ≤ t) : ∃ e : ℕ → ℕ, (∀ i, 1 ≤ e i) ∧ a + (k + 1) ^ t = ∑ i ∈ Icc 1 (k + 1), i ^ e i := by
        obtain ⟨e, he, rfl⟩ := ih ha
        refine ⟨Function.update e (k + 1) t, fun i => by by_cases hx : i = k + 1 <;> simp [hx, ht, he], ?_⟩
        rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), Function.update_self]
        congr 1; exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (by have := (mem_Icc.1 hi).2; omega)]
      rcases mem_union.1 h with h | h <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 h
      · simpa using adj a ha 1 (by decide)
      · exact adj a ha 2 (by decide)
  have av (k) (hk : 9 ≤ k) (hlo : tri k + 68 ≤ n) (hhi : n ≤ 3 * tri k + 68) (hp : n % 2 = tri k % 2) : IsExpressible n :=
    ⟨k, by omega, rl (show n = tri k + 68 + 2 * ((n - (tri k + 68)) / 2) by omega ▸ iv k hk _ (by omega))⟩
  have cov (k) (hk : 9 ≤ k) (hb : n ≤ tri (k + 2) + 68) : IsExpressible n := by
    induction k, hk using Nat.le_induction with
    | base =>
      change n ≤ 134 at hb
      have : n = 134 := by omega
      subst this; exact av 11 (by decide) (by decide) (by decide) (by decide)
    | succ k hk ih =>
      by_cases hold : n ≤ tri (k + 2) + 68; · exact ih hold
      have hbig : n ≤ 3 * tri k + 68 := by have := Nat.mul_le_mul_right (k + 1) (show 4 ≤ k by omega); have := t2 k; simp only [tri] at hb; omega
      by_cases hp : n % 2 = tri k % 2
      · exact av k hk (by simp only [tri] at hold; omega) hbig hp
      · exact av (k + 2) (by omega) (by omega) (by simp only [tri]; omega) (by simp only [tri]; omega)
  exact cov (n + 9) (by omega) (by
    have htr : ∀ l, l ≤ tri l := fun l => by cases l <;> simp [tri]
    have := htr (n + 9 + 2); omega)
