import OMAStatements.S_arxiv_2309_07358
import Mathlib

/-!
Proof of Theorem 1.3 of arXiv:2309.07358: `E(n, k)^2 ≥ E(n, k - 1) E(n, k + 1)` for
`2 ≤ k ≤ n - 1`, strictly when `n ≥ k^2 - 2k + 2`, following the paper.

* `exchange` (Lemmas 2.1 and 2.2): take maximizers `a` for `E(n, k)` and `b` for
  `E(n + 1, k - 1)`. Some `a_i + 1 ≤ b_j` (else `n ≥ (k - 1) min a + 1 ≥ n + 2`), and
  `(a_i + 1)(b_j - 1) ≥ a_i b_j`, so `E(n, k) E(n + 1, k - 1) ≤ E(n + 1, k) E(n, k - 1)`. When
  `n ≥ (k - 1)^2` even `a_i + 2 ≤ b_j` holds, and the inequality is strict.
* `chain`: the ratio `E(m, k) / E(m, k - 1)` is nondecreasing in `m ≥ k`.
* `split`: a maximizer `b` for `E(n, k + 1)` splits as `k` parts with sum `m` and a last part
  `t`, so `E(n, k + 1) ≤ E(m, k) t`, while a maximizer for `E(m, k - 1)` glued to `t` gives
  `E(m, k - 1) t ≤ E(n, k)`. With `chain` from `m` to `n` this is the theorem.
-/

namespace OMA.P_arxiv_2309_07358

open Finset OMA.S_arxiv_2309_07358

/-- Positive `k`-tuples with sum `n`. -/
abbrev T (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i)

lemma mem_T {k n : ℕ} {a : Fin k → ℕ} : a ∈ T k n ↔ ∑ i, a i = n ∧ ∀ i, 1 ≤ a i := by
  simp [T, Finset.Nat.mem_antidiagonalTuple]

lemma E_eq (n k : ℕ) : E n k = (T k n).sup (fun a => ∏ i, a i) := rfl

lemma le_E {k n : ℕ} {a : Fin k → ℕ} (h : a ∈ T k n) : ∏ i, a i ≤ E n k := by
  rw [E_eq]; exact Finset.le_sup (f := fun a : Fin k → ℕ => ∏ i, a i) h

lemma T_nonempty {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : (T k n).Nonempty := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨Fin.cons (n - j) (fun _ => 1), mem_T.mpr ⟨?_, ?_⟩⟩
  · rw [Fin.sum_univ_succ]; simp; omega
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp; omega
    · simp

lemma exists_max {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ a ∈ T k n, ∏ i, a i = E n k := by
  rw [E_eq]
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup _ (T_nonempty hk hkn) (fun a => ∏ i, a i)
  exact ⟨a, ha, h.symm⟩

lemma prod_pos_of_mem {k n : ℕ} {a : Fin k → ℕ} (h : a ∈ T k n) : 0 < ∏ i, a i :=
  Finset.prod_pos fun i _ => (mem_T.mp h).2 i

lemma E_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < E n k := by
  obtain ⟨a, ha, h⟩ := exists_max hk hkn
  rw [← h]; exact prod_pos_of_mem ha

/-- The exchange step behind Lemmas 2.1 and 2.2: if `a_i + d ≤ b_j` for some `i`, `j`, then
moving one unit from `b_j` to `a_i` does not decrease (`d = 1`) or increases (`d = 2`) the
product. -/
lemma exchange {j n : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n) (d : ℕ) (hd : 1 ≤ d)
    (hex : ∀ a ∈ T (j + 1) n, ∀ b ∈ T j (n + 1), ∃ i i', a i + d ≤ b i') :
    E n (j + 1) * E (n + 1) j + (d - 1) ≤ E (n + 1) (j + 1) * E n j := by
  obtain ⟨a, ha, hEa⟩ := exists_max (by omega) hn
  obtain ⟨b, hb, hEb⟩ := exists_max (k := j) (n := n + 1) hj (by omega)
  obtain ⟨i, i', hii⟩ := hex a ha b hb
  have ha' := mem_T.mp ha
  have hb' := mem_T.mp hb
  set P := ∏ x ∈ univ.erase i, a x
  set Q := ∏ x ∈ univ.erase i', b x
  have hPa : ∏ x, a x = a i * P := (Finset.mul_prod_erase _ _ (mem_univ i)).symm
  have hQb : ∏ x, b x = b i' * Q := (Finset.mul_prod_erase _ _ (mem_univ i')).symm
  have hsa : ∑ x, a x = a i + ∑ x ∈ univ.erase i, a x := (Finset.add_sum_erase _ _ (mem_univ i)).symm
  have hsb : ∑ x, b x = b i' + ∑ x ∈ univ.erase i', b x :=
    (Finset.add_sum_erase _ _ (mem_univ i')).symm
  have hai := ha'.2 i
  have hP : 0 < P := Finset.prod_pos fun x _ => ha'.2 x
  have hQ : 0 < Q := Finset.prod_pos fun x _ => hb'.2 x
  -- the modified tuples
  have m1 : Function.update a i (a i + 1) ∈ T (j + 1) (n + 1) := by
    refine mem_T.mpr ⟨?_, fun x => ?_⟩
    · rw [Finset.sum_update_of_mem (mem_univ i), Finset.sdiff_singleton_eq_erase]; omega
    · by_cases hx : x = i
      · subst hx; simp
      · rw [Function.update_of_ne hx]; exact ha'.2 x
  have m2 : Function.update b i' (b i' - 1) ∈ T j n := by
    refine mem_T.mpr ⟨?_, fun x => ?_⟩
    · rw [Finset.sum_update_of_mem (mem_univ i'), Finset.sdiff_singleton_eq_erase]; omega
    · by_cases hx : x = i'
      · subst hx; simp; omega
      · rw [Function.update_of_ne hx]; exact hb'.2 x
  have e1 := le_E m1
  have e2 := le_E m2
  rw [Finset.prod_update_of_mem (mem_univ i), Finset.sdiff_singleton_eq_erase] at e1
  rw [Finset.prod_update_of_mem (mem_univ i'), Finset.sdiff_singleton_eq_erase] at e2
  rw [← hEa, ← hEb, hPa, hQb]
  have key : a i * b i' + (d - 1) ≤ (a i + 1) * (b i' - 1) := by
    obtain ⟨c, hc⟩ : ∃ c, b i' = a i + d + c := ⟨b i' - (a i + d), by omega⟩
    rw [hc]
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    subst he
    simp only [Nat.add_sub_cancel]
    rw [show a i + (e + 1) + c - 1 = a i + e + c by omega]
    nlinarith
  calc a i * P * (b i' * Q) + (d - 1) ≤ a i * P * (b i' * Q) + (d - 1) * (P * Q) := by
        have : 1 ≤ P * Q := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith
    _ = (a i * b i' + (d - 1)) * (P * Q) := by ring
    _ ≤ (a i + 1) * (b i' - 1) * (P * Q) := Nat.mul_le_mul_right _ key
    _ = ((a i + 1) * P) * ((b i' - 1) * Q) := by ring
    _ ≤ E (n + 1) (j + 1) * E n j := Nat.mul_le_mul e1 e2

/-- Lemma 2.1. -/
lemma lemma21 {j n : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n) :
    E n (j + 1) * E (n + 1) j ≤ E (n + 1) (j + 1) * E n j := by
  have := exchange hj hn 1 le_rfl (by
    intro a ha b hb
    by_contra hcon
    push Not at hcon
    have ha' := mem_T.mp ha
    have hb' := mem_T.mp hb
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ a ⟨0, mem_univ _⟩
    have h1 : ∑ x, b x ≤ ∑ _x : Fin j, a i0 :=
      Finset.sum_le_sum fun x _ => by have := hcon i0 x; omega
    have h2 : ∑ _x : Fin (j + 1), a i0 ≤ ∑ x, a x := Finset.sum_le_sum fun x _ => hi0 x (mem_univ _)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
    have := ha'.2 i0
    nlinarith [ha'.1, hb'.1])
  simpa using this

/-- Lemma 2.2. -/
lemma lemma22 {j n : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n) (hn2 : j ^ 2 ≤ n) :
    E n (j + 1) * E (n + 1) j < E (n + 1) (j + 1) * E n j := by
  have := exchange hj hn 2 (by norm_num) (by
    intro a ha b hb
    by_contra hcon
    push Not at hcon
    have ha' := mem_T.mp ha
    have hb' := mem_T.mp hb
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ a ⟨0, mem_univ _⟩
    obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image univ b ⟨⟨0, by omega⟩, mem_univ _⟩
    have hB : b i1 ≤ a i0 + 1 := by have := hcon i0 i1; omega
    have h1 : ∑ x, b x ≤ ∑ _x : Fin j, b i1 := Finset.sum_le_sum fun x _ => hi1 x (mem_univ _)
    have h2 : ∑ _x : Fin (j + 1), a i0 ≤ ∑ x, a x := Finset.sum_le_sum fun x _ => hi0 x (mem_univ _)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
    rw [ha'.1] at h2
    rw [hb'.1] at h1
    -- n + 1 ≤ j * b i1 ≤ j * (a i0 + 1), (j + 1) * a i0 ≤ n
    have h3 : n + 1 ≤ j * (a i0 + 1) := le_trans h1 (Nat.mul_le_mul_left _ hB)
    have h4 : a i0 + 1 ≤ j := by nlinarith
    have h5 : j * (a i0 + 1) ≤ j * j := Nat.mul_le_mul_left _ h4
    nlinarith)
  omega

/-- The ratio `E(·, j + 1) / E(·, j)` is nondecreasing (cross-multiplied). -/
lemma chain {j : ℕ} (hj : 1 ≤ j) {m : ℕ} (hm : j + 1 ≤ m) :
    ∀ n, m ≤ n → E m (j + 1) * E n j ≤ E n (j + 1) * E m j := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [mul_comm]
  | succ n hmn ih =>
    have hx := E_pos (k := j + 1) (n := n) (by omega) (by omega)
    have hy := E_pos (k := j) (n := n) hj (by omega)
    have l := lemma21 hj (n := n) (by omega)
    have := Nat.mul_le_mul ih l
    have h' : (E n (j + 1) * E n j) * (E m (j + 1) * E (n + 1) j)
        ≤ (E n (j + 1) * E n j) * (E (n + 1) (j + 1) * E m j) := by
      calc (E n (j + 1) * E n j) * (E m (j + 1) * E (n + 1) j)
          = E m (j + 1) * E n j * (E n (j + 1) * E (n + 1) j) := by ring
        _ ≤ E n (j + 1) * E m j * (E (n + 1) (j + 1) * E n j) := this
        _ = (E n (j + 1) * E n j) * (E (n + 1) (j + 1) * E m j) := by ring
    exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos hx hy)

/-- Splitting a maximizer for `E(n, j + 2)` and gluing one for `E(m, j)`. -/
lemma split {j n : ℕ} (hj : 1 ≤ j) (hn : j + 2 ≤ n) :
    ∃ m t, j + 1 ≤ m ∧ 1 ≤ t ∧ m + t = n ∧ E n (j + 2) ≤ E m (j + 1) * t ∧
      E m j * t ≤ E n (j + 1) := by
  obtain ⟨b, hb, hEb⟩ := exists_max (by omega) hn
  have hb' := mem_T.mp hb
  set t := b (Fin.last _)
  set c : Fin (j + 1) → ℕ := Fin.init b
  have hsum : ∑ i, c i + t = n := by
    rw [← hb'.1, Fin.sum_univ_castSucc (f := b)]; rfl
  have hc : c ∈ T (j + 1) (n - t) := mem_T.mpr ⟨by omega, fun i => hb'.2 _⟩
  have hcm : j + 1 ≤ n - t := by
    have : ∑ _i : Fin (j + 1), 1 ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => hb'.2 _
    simp at this; omega
  have ht : 1 ≤ t := hb'.2 _
  refine ⟨n - t, t, hcm, ht, by omega, ?_, ?_⟩
  · rw [← hEb, Fin.prod_univ_castSucc]
    exact Nat.mul_le_mul_right _ (le_E hc)
  · obtain ⟨d, hd, hEd⟩ := exists_max hj (by omega : j ≤ n - t)
    have hd' := mem_T.mp hd
    have hs : Fin.snoc (α := fun _ => ℕ) d t ∈ T (j + 1) n := by
      refine mem_T.mpr ⟨?_, fun i => ?_⟩
      · rw [Fin.sum_univ_castSucc]; simp [hd'.1]; omega
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using ht
        · simpa using hd'.2 i
    have := le_E hs
    rw [Fin.prod_univ_castSucc] at this
    simpa [hEd] using this

theorem main_proof :
    (∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → E n (k - 1) * E n (k + 1) ≤ E n k ^ 2) ∧
    (∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → k ^ 2 - 2 * k + 2 ≤ n →
      E n (k - 1) * E n (k + 1) < E n k ^ 2) := by
  constructor
  · intro n k _ hk hkn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hj : 1 ≤ j := by omega
    obtain ⟨m, t, hm, ht, hmt, h1, h2⟩ := split hj (n := n) (by omega)
    have hc := chain hj hm n (by omega)
    calc E n j * E n (j + 1 + 1) ≤ E n j * (E m (j + 1) * t) := Nat.mul_le_mul_left _ h1
      _ = (E m (j + 1) * E n j) * t := by ring
      _ ≤ (E n (j + 1) * E m j) * t := Nat.mul_le_mul_right _ hc
      _ = E n (j + 1) * (E m j * t) := by ring
      _ ≤ E n (j + 1) * E n (j + 1) := Nat.mul_le_mul_left _ h2
      _ = E n (j + 1) ^ 2 := by ring
  · intro n k _ hk hkn hk2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hj : 1 ≤ j := by omega
    have hn2 : j ^ 2 + 1 ≤ n := by
      have e : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      rw [e] at hk2; omega
    obtain ⟨m, t, hm, ht, hmt, h1, h2⟩ := split hj (n := n) (by omega)
    -- strict chain from m to n through n - 1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hc := chain hj hm n' (by omega)
    have l := lemma22 hj (n := n') (by omega) (by omega)
    have hx := E_pos (k := j + 1) (n := n') (by omega) (by omega)
    have hy := E_pos (k := j) (n := n') hj (by omega)
    have hstrict : E m (j + 1) * E (n' + 1) j < E (n' + 1) (j + 1) * E m j := by
      have hmul := Nat.mul_lt_mul_of_le_of_lt hc l (Nat.mul_pos hx (E_pos hj (by omega : j ≤ m)))
      have h' : (E n' (j + 1) * E n' j) * (E m (j + 1) * E (n' + 1) j)
          < (E n' (j + 1) * E n' j) * (E (n' + 1) (j + 1) * E m j) := by
        calc (E n' (j + 1) * E n' j) * (E m (j + 1) * E (n' + 1) j)
            = E m (j + 1) * E n' j * (E n' (j + 1) * E (n' + 1) j) := by ring
          _ < E n' (j + 1) * E m j * (E (n' + 1) (j + 1) * E n' j) := hmul
          _ = (E n' (j + 1) * E n' j) * (E (n' + 1) (j + 1) * E m j) := by ring
      exact Nat.lt_of_mul_lt_mul_left h'
    calc E (n' + 1) j * E (n' + 1) (j + 1 + 1)
        ≤ E (n' + 1) j * (E m (j + 1) * t) := Nat.mul_le_mul_left _ h1
      _ = (E m (j + 1) * E (n' + 1) j) * t := by ring
      _ < (E (n' + 1) (j + 1) * E m j) * t := Nat.mul_lt_mul_of_pos_right hstrict ht
      _ = E (n' + 1) (j + 1) * (E m j * t) := by ring
      _ ≤ E (n' + 1) (j + 1) * E (n' + 1) (j + 1) := Nat.mul_le_mul_left _ h2
      _ = E (n' + 1) (j + 1) ^ 2 := by ring

end OMA.P_arxiv_2309_07358

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07358.main :=
  OMA.P_arxiv_2309_07358.main_proof
