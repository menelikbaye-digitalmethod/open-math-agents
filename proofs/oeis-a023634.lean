import OMAStatements.S_oeis_a023634
import Mathlib

/-!
# OEIS A023634: proof of Dekking's conjecture

Let (s, c) be any pair with the defining property of A023633 (`IsA023633`), and put c(0) = 0.
The terms of s are 1, 2 and the triples s(3k+3), s(3k+4), s(3k+5), three consecutive integers;
the complement is the union of the gaps between s(3k+2) and s(3k+3). By induction on m this
gives c(m) = m + 3k + 2 whenever c(k) < m <= c(k+1) (`c_formula`). Hence the differences
b(i+1) = c(i+1) - c(i) are 3 for i = 0, 4 at i = c(k+1), and 1 elsewhere, so the morphism
1 -> 4, 3 -> 311, 4 -> 4111 sends b(1..N) to b(1..c(N)) for every N (`fp`), and its iterates
on the first letter are prefixes of b. The sequence a = b + 1 is treated by the same lemma.
Controls: a(1) = 4, a(2) = 2, a(3) = 2, a(4) = 5 and c(1) = 3 for every such pair (`controls`).
-/

namespace A023634P

open OMA.S_oeis_a023634

/-- The complement with Dekking's convention c(0) = 0. -/
def cz (c : ℕ → ℕ) (n : ℕ) : ℕ := if n = 0 then 0 else c n

theorem cz_zero (c : ℕ → ℕ) : cz c 0 = 0 := by simp [cz]

theorem cz_pos (c : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : cz c n = c n := by
  unfold cz
  rw [if_neg (by omega)]

/-- The first `N` letters `w 0, ..., w (N - 1)` of a word. -/
def pre (w : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | N + 1 => pre w N ++ [w N]

theorem pre_succ (w : ℕ → ℕ) (N : ℕ) : pre w (N + 1) = pre w N ++ [w N] := rfl

theorem pre_add4 (w : ℕ → ℕ) (L : ℕ) :
    pre w (L + 4) = pre w L ++ [w L, w (L + 1), w (L + 2), w (L + 3)] := by
  show (((pre w L ++ [w L]) ++ [w (L + 1)]) ++ [w (L + 2)]) ++ [w (L + 3)] = _
  simp

theorem pre_eq (w : ℕ → ℕ) (N : ℕ) : pre w N = (List.range N).map w := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.map_append, ← ih]
    rfl

theorem pre_getD (w : ℕ → ℕ) {N k : ℕ} (hk : k < N) : (pre w N).getD k 0 = w k := by
  rw [pre_eq]
  simp [List.getD_eq_getElem?_getD, hk]

/-- The differences of the complement: `bw c i` is b(i + 1) = c(i + 1) - c(i). -/
def bw (c : ℕ → ℕ) (i : ℕ) : ℕ := cz c (i + 1) - cz c i

/-- The letter maps of the two morphisms. -/
def gA (x : ℕ) : List ℕ :=
  if x = 2 then [5] else if x = 4 then [4, 2, 2] else if x = 5 then [5, 2, 2, 2] else []

def gB (x : ℕ) : List ℕ :=
  if x = 1 then [4] else if x = 3 then [3, 1, 1] else if x = 4 then [4, 1, 1, 1] else []

section
variable {s c : ℕ → ℕ} (h : IsA023633 s c)
include h

theorem spec : s 1 = 1 ∧ s 2 = 2 ∧ (∀ n, 3 ≤ n → s n = c (n / 3) + n) ∧
    (∀ m n, 1 ≤ m → m < n → c m < c n) ∧
    (∀ x, (∃ m, 1 ≤ m ∧ c m = x) ↔ (1 ≤ x ∧ ∀ n, 1 ≤ n → s n ≠ x)) := h

theorem c_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ c m :=
  (((spec h).2.2.2.2 (c m)).mp ⟨m, hm, rfl⟩).1

theorem cz_lt {m n : ℕ} (hmn : m < n) : cz c m < cz c n := by
  rw [cz_pos c (show 1 ≤ n by omega)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [cz_zero]
    exact c_pos h (by omega)
  · rw [cz_pos c hm]
    exact (spec h).2.2.2.1 m n hm hmn

theorem cz_le {m n : ℕ} (hmn : m ≤ n) : cz c m ≤ cz c n := by
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (cz_lt h hlt).le

/-- s(n) = c(floor(n/3)) + n for every n >= 1, with c(0) = 0. -/
theorem s_eq {n : ℕ} (hn : 1 ≤ n) : s n = cz c (n / 3) + n := by
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · rw [(spec h).1]
    simp [cz]
  · rw [(spec h).2.1]
    simp [cz]
  · rw [(spec h).2.2.1 n h3, cz_pos c (show 1 ≤ n / 3 by omega)]

/-- A number strictly between s(3k+2) and s(3k+3) is in the complement. -/
theorem mem_gap (k y : ℕ) (h1 : cz c k + 3 * k + 2 < y) (h2 : y < cz c (k + 1) + 3 * k + 3) :
    ∃ m, 1 ≤ m ∧ c m = y := by
  refine ((spec h).2.2.2.2 y).mpr ⟨by omega, fun j hj hsj => ?_⟩
  rw [s_eq h hj] at hsj
  by_cases hjk : j / 3 ≤ k
  · have := cz_le h hjk
    omega
  · have := cz_le h (show k + 1 ≤ j / 3 by omega)
    omega

/-- A term of s is not in the complement. -/
theorem not_mem {j : ℕ} (hj : 1 ≤ j) : ¬ ∃ m, 1 ≤ m ∧ c m = s j := fun hm =>
  (((spec h).2.2.2.2 (s j)).mp hm).2 j hj rfl

/-- If c(j) = x, y is in the complement and nothing of the complement lies strictly between
x and y, then c(j + 1) = y. -/
theorem squeeze (j x y : ℕ) (hjx : cz c j = x) (hxy : x < y) (hy : ∃ m, 1 ≤ m ∧ c m = y)
    (hgap : ∀ z, x < z → z < y → ¬ ∃ m, 1 ≤ m ∧ c m = z) : c (j + 1) = y := by
  obtain ⟨m, hm, rfl⟩ := hy
  have hjm : j < m := by
    by_contra hcon
    have h3 := cz_le h (show m ≤ j by omega)
    rw [cz_pos c hm] at h3
    omega
  have h1 : c (j + 1) ≤ c m := by
    have h3 := cz_le h (show j + 1 ≤ m by omega)
    rwa [cz_pos c (show 1 ≤ j + 1 by omega), cz_pos c hm] at h3
  have h2 : x < c (j + 1) := by
    have h3 := cz_lt h (show j < j + 1 by omega)
    rwa [cz_pos c (show 1 ≤ j + 1 by omega), hjx] at h3
  by_contra hne
  exact hgap (c (j + 1)) h2 (by omega) ⟨j + 1, by omega, rfl⟩

/-- The complement in closed form: c(m) = m + 3k + 2 for c(k) < m <= c(k+1). -/
theorem c_formula : ∀ m, 1 ≤ m → ∀ k, cz c k < m → m ≤ cz c (k + 1) → c m = m + 3 * k + 2 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk1 hk2
    have hk : k = 0 := by
      by_contra hk0
      have h3 := cz_lt h (show 0 < k by omega)
      rw [cz_zero] at h3
      omega
    subst hk
    have hc1 := c_pos h (show 1 ≤ 1 by omega)
    have hz := cz_zero c
    have hp : cz c (0 + 1) = c 1 := cz_pos c (by omega)
    have hgap : ∀ z, 0 < z → z < 3 → ¬ ∃ m, 1 ≤ m ∧ c m = z := by
      rintro z hz1 hz2 ⟨m', hm', e⟩
      have hsz : s z = z := by
        rw [s_eq h (show 1 ≤ z by omega), show z / 3 = 0 by omega, cz_zero]
        omega
      exact not_mem h (show 1 ≤ z by omega) ⟨m', hm', e.trans hsz.symm⟩
    have key : c (0 + 1) = 3 :=
      squeeze h 0 0 3 hz (by omega) (mem_gap h 0 3 (by omega) (by omega)) hgap
    simpa using key
  | succ m hm ih =>
    intro k hk1 hk2
    have hczm := cz_pos c hm
    by_cases hA : cz c k < m
    · have hcm := ih k hA (by omega)
      have key := squeeze h m (m + 3 * k + 2) (m + 3 * k + 3) (by omega) (by omega)
        (mem_gap h k _ (by omega) (by omega)) (fun z hz1 hz2 _ => by omega)
      omega
    · have hkm : cz c k = m := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
        have hk0 : k ≠ 0 := by
          rintro rfl
          rw [cz_zero] at hkm
          omega
        omega⟩
      have hcm := ih k' (by have h3 := cz_lt h (show k' < k' + 1 by omega); omega) (by omega)
      have hgap : ∀ z, m + 3 * k' + 2 < z → z < m + 3 * k' + 6 → ¬ ∃ m, 1 ≤ m ∧ c m = z := by
        rintro z hz1 hz2 ⟨m', hm', e⟩
        have hsz : s (z - m) = z := by
          rw [s_eq h (show 1 ≤ z - m by omega), show (z - m) / 3 = k' + 1 by omega, hkm]
          omega
        exact not_mem h (show 1 ≤ z - m by omega) ⟨m', hm', e.trans hsz.symm⟩
      have key := squeeze h m (m + 3 * k' + 2) (m + 3 * k' + 6) (by omega) (by omega)
        (mem_gap h (k' + 1) _ (by omega) (by omega)) hgap
      omega

/-- Every index m >= 1 lies in exactly one block c(k) < m <= c(k+1). -/
theorem block : ∀ m, 1 ≤ m → ∃ k, cz c k < m ∧ m ≤ cz c (k + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 := cz_zero c
    have h2 := cz_lt h (show 0 < 0 + 1 by omega)
    exact ⟨0, by omega, by omega⟩
  | succ m hm ih =>
    obtain ⟨k, hk1, hk2⟩ := ih
    by_cases hlt : m + 1 ≤ cz c (k + 1)
    · exact ⟨k, by omega, hlt⟩
    · have h2 := cz_lt h (show k + 1 < k + 1 + 1 by omega)
      exact ⟨k + 1, by omega, by omega⟩

theorem cz_succ (i : ℕ) : cz c (i + 1) = cz c i + bw c i := by
  have h3 := cz_lt h (show i < i + 1 by omega)
  unfold bw
  omega

/-- Control: c(1) = 3. -/
theorem cz_one : cz c 1 = 3 := by
  have hz := cz_zero c
  have h2 := cz_lt h (show 0 < 0 + 1 by omega)
  have h1 := c_formula h 1 le_rfl 0 (by omega) (by omega)
  have h3 := cz_pos c (show 1 ≤ 1 by omega)
  omega

theorem cz_gt {n : ℕ} (hn : 1 ≤ n) : n + 2 ≤ cz c n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h3 := cz_one h
    omega
  | succ n hn ih =>
    have h3 := cz_lt h (show n < n + 1 by omega)
    omega

theorem bw_zero : bw c 0 = 3 := by
  have h1 := cz_one h
  have h2 := cz_zero c
  show cz c 1 - cz c 0 = 3
  omega

theorem bw_in (k i : ℕ) (h1 : cz c k < i) (h2 : i < cz c (k + 1)) : bw c i = 1 := by
  have e1 := c_formula h i (by omega) k h1 (by omega)
  have e2 := c_formula h (i + 1) (by omega) k (by omega) (by omega)
  have p1 := cz_pos c (show 1 ≤ i by omega)
  have p2 := cz_pos c (show 1 ≤ i + 1 by omega)
  unfold bw
  omega

theorem bw_end (k : ℕ) : bw c (cz c (k + 1)) = 4 := by
  have h3 := cz_lt h (show k < k + 1 by omega)
  have h4 := cz_lt h (show k + 1 < k + 1 + 1 by omega)
  have hpos : 1 ≤ cz c (k + 1) := by omega
  have e1 := c_formula h (cz c (k + 1)) hpos k h3 le_rfl
  have e2 := c_formula h (cz c (k + 1) + 1) (by omega) (k + 1) (by omega) (by omega)
  have p1 := cz_pos c hpos
  have p2 := cz_pos c (show 1 ≤ cz c (k + 1) + 1 by omega)
  unfold bw
  omega

/-- The image of the letter number N under the morphism is the next block of letters. Here the
word is `φ ∘ b` for a renaming `φ` of the letters 3, 1, 4, and `g` is the renamed morphism. -/
theorem step_pre (φ : ℕ → ℕ) (g : ℕ → List ℕ) (hg3 : g (φ 3) = [φ 3, φ 1, φ 1])
    (hg1 : g (φ 1) = [φ 4]) (hg4 : g (φ 4) = [φ 4, φ 1, φ 1, φ 1]) (N : ℕ) :
    pre (fun i => φ (bw c i)) (cz c (N + 1))
      = pre (fun i => φ (bw c i)) (cz c N) ++ g (φ (bw c N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : cz c (0 + 1) = 3 := cz_one h
    have hz := cz_zero c
    have b0 := bw_zero h
    have b1 : bw c 1 = 1 := bw_in h 0 1 (by omega) (by omega)
    have b2 : bw c 2 = 1 := bw_in h 0 2 (by omega) (by omega)
    rw [h1, cz_zero, b0, hg3]
    show ([] ++ [φ (bw c 0)] ++ [φ (bw c 1)] ++ [φ (bw c 2)]) = [] ++ [φ 3, φ 1, φ 1]
    rw [b0, b1, b2]
    rfl
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have e0 : bw c (cz c (N' + 1)) = 4 := bw_end h N'
    have hsucc := cz_succ h (N' + 1)
    obtain ⟨k, hk1, hk2⟩ := block h (N' + 1) (by omega)
    rcases Nat.eq_or_lt_of_le hk2 with heq | hlt
    · have bN : bw c (N' + 1) = 4 := by
        have e := bw_end h k
        rwa [← heq] at e
      have e1 : bw c (cz c (N' + 1) + 1) = 1 := bw_in h (N' + 1) _ (by omega) (by omega)
      have e2 : bw c (cz c (N' + 1) + 2) = 1 := bw_in h (N' + 1) _ (by omega) (by omega)
      have e3 : bw c (cz c (N' + 1) + 3) = 1 := bw_in h (N' + 1) _ (by omega) (by omega)
      rw [hsucc, bN, hg4, pre_add4]
      simp only [e0, e1, e2, e3]
    · have bN : bw c (N' + 1) = 1 := bw_in h k (N' + 1) hk1 hlt
      rw [hsucc, bN, hg1, pre_succ]
      simp only [e0]

/-- The morphism sends the first N letters to the first c(N) letters. -/
theorem fp (φ : ℕ → ℕ) (g : ℕ → List ℕ) (hg3 : g (φ 3) = [φ 3, φ 1, φ 1])
    (hg1 : g (φ 1) = [φ 4]) (hg4 : g (φ 4) = [φ 4, φ 1, φ 1, φ 1]) (N : ℕ) :
    (pre (fun i => φ (bw c i)) N).flatMap g = pre (fun i => φ (bw c i)) (cz c N) := by
  induction N with
  | zero =>
    rw [cz_zero]
    rfl
  | succ N ih =>
    rw [pre_succ, List.flatMap_append, ih, step_pre h φ g hg3 hg1 hg4 N]
    simp

/-- The iterates of the morphism on the first letter are prefixes of the word. -/
theorem iter (φ : ℕ → ℕ) (g : ℕ → List ℕ) (hg3 : g (φ 3) = [φ 3, φ 1, φ 1])
    (hg1 : g (φ 1) = [φ 4]) (hg4 : g (φ 4) = [φ 4, φ 1, φ 1, φ 1])
    (mor : List ℕ → List ℕ) (hmor : ∀ l, mor l = l.flatMap g) (j : ℕ) :
    mor^[j] [φ 3] = pre (fun i => φ (bw c i)) ((cz c)^[j] 1) := by
  induction j with
  | zero =>
    show [φ 3] = [] ++ [φ (bw c 0)]
    rw [bw_zero h]
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hmor,
      fp h φ g hg3 hg1 hg4]

theorem it_ge (j : ℕ) : j + 1 ≤ (cz c)^[j] 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h3 := cz_gt h (show 1 ≤ (cz c)^[j] 1 by omega)
    omega

theorem iterA (j : ℕ) : morA^[j] [4] = pre (fun i => bw c i + 1) ((cz c)^[j] 1) :=
  iter h (fun x => x + 1) gA rfl rfl rfl morA (fun _ => rfl) j

theorem iterB (j : ℕ) : morB^[j] [3] = pre (fun i => bw c i) ((cz c)^[j] 1) :=
  iter h (fun x => x) gB rfl rfl rfl morB (fun _ => rfl) j

theorem fixA_eq (i : ℕ) : fixA i = bw c i + 1 := by
  unfold fixA
  rw [iterA h (i + 1)]
  have h3 := it_ge h (i + 1)
  exact pre_getD _ (by omega)

theorem fixB_eq (i : ℕ) : fixB i = bw c i := by
  unfold fixB
  rw [iterB h (i + 1)]
  have h3 := it_ge h (i + 1)
  exact pre_getD _ (by omega)

/-- a(n) = s(3n) - s(3n-1) is letter n - 1 of the fixed point of 2 -> 5, 4 -> 422, 5 -> 5222. -/
theorem sol_a (n : ℕ) (hn : 1 ≤ n) :
    (s (3 * n) : ℤ) - (s (3 * n - 1) : ℤ) = (fixA (n - 1) : ℤ) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hA := fixA_eq h i
  have e1 := s_eq h (show 1 ≤ 3 * (i + 1) by omega)
  have e2 := s_eq h (show 1 ≤ 3 * (i + 1) - 1 by omega)
  rw [show 3 * (i + 1) / 3 = i + 1 by omega] at e1
  rw [show (3 * (i + 1) - 1) / 3 = i by omega] at e2
  have e3 := cz_succ h i
  have hN : s (3 * (i + 1)) = s (3 * (i + 1) - 1) + fixA i := by omega
  rw [show i + 1 - 1 = i by omega, hN]
  push_cast
  ring

/-- b(n) = c(n) - c(n-1), with c(0) = 0, is letter n - 1 of the fixed point of 1 -> 4,
3 -> 311, 4 -> 4111. -/
theorem sol_b (n : ℕ) (hn : 1 ≤ n) :
    (c n : ℤ) - (if n = 1 then (0 : ℤ) else (c (n - 1) : ℤ)) = (fixB (n - 1) : ℤ) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hB := fixB_eq h i
  have e3 := cz_succ h i
  have p := cz_pos c (show 1 ≤ i + 1 by omega)
  rw [show i + 1 - 1 = i by omega, hB]
  by_cases hi : i + 1 = 1
  · rw [if_pos hi]
    have hz : cz c i = 0 := by
      rw [show i = 0 by omega]
      exact cz_zero c
    have hN : c (i + 1) = bw c i := by omega
    rw [hN]
    simp
  · rw [if_neg hi]
    have q := cz_pos c (show 1 ≤ i by omega)
    have hN : c (i + 1) = c i + bw c i := by omega
    rw [hN]
    push_cast
    ring

end

end A023634P

theorem OMA.solution : type_of% @OMA.S_oeis_a023634.main := by
  intro s c h
  exact ⟨fun n hn => A023634P.sol_a h n hn, fun n hn => A023634P.sol_b h n hn⟩
