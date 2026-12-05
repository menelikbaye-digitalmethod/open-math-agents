import OMAStatements.S_mo_127974
import Mathlib

/-! Proof. (1) `product (x :: xs) = step x * product xs`, and row `i` of `step x` is `x` on the
columns `t < i` and `1` elsewhere, so the entry is `∑_t P t j + (x - 1) ∑_{t < i} P t j`.
(2) Induction on `xs`. For `[]` the product is `1`. For `x :: xs`, by (1) the column
`g r = entry (product (x :: xs)) j r` satisfies `g (u + 1) - g u = (x - 1) · entry (product xs) j u`
whenever `u + 1 < n`. The `k`-th difference at `r` only depends on values on `[r, r + k]` and is
linear, so `diff (k + 1) g r = (x - 1) · diff k (entry (product xs) j) r`, and the induction
hypothesis finishes. -/

namespace OMA.P127974

open OMA.S_mo_127974

variable {R : Type} [CommRing R]

lemma diff_congr : ∀ (k : ℕ) (f g : ℕ → R) (r : ℕ),
    (∀ u, r ≤ u → u ≤ r + k → f u = g u) → diff k f r = diff k g r := by
  intro k
  induction k with
  | zero => intro f g r h; exact h r le_rfl (by omega)
  | succ k ih =>
    intro f g r h
    show diff k (fun u => f (u + 1) - f u) r = diff k (fun u => g (u + 1) - g u) r
    apply ih
    intro u h1 h2
    rw [h (u + 1) (by omega) (by omega), h u h1 (by omega)]

lemma diff_smul : ∀ (k : ℕ) (c : R) (f : ℕ → R) (r : ℕ),
    diff k (fun u => c * f u) r = c * diff k f r := by
  intro k
  induction k with
  | zero => intro c f r; rfl
  | succ k ih =>
    intro c f r
    show diff k (fun u => c * f (u + 1) - c * f u) r = c * diff k (fun u => f (u + 1) - f u) r
    rw [← ih]
    congr 1
    funext u
    ring

lemma product_cons (n : ℕ) (x : R) (xs : List R) :
    product n (x :: xs) = step n x * product n xs := by
  simp [product]

lemma part1 (n : ℕ) (x : R) (xs : List R) (i j : Fin n) :
    product n (x :: xs) i j = (∑ t, product n xs t j) +
      (x - 1) * ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val), product n xs t j := by
  rw [product_cons, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun t : Fin n => t.val < i.val)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n => t.val < i.val)
    (fun t => product n xs t j)]
  have h1 : ∀ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val),
      step n x i t * product n xs t j = product n xs t j + (x - 1) * product n xs t j := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [step, if_pos ht]
    ring
  have h2 : ∀ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t.val < i.val),
      step n x i t * product n xs t j = product n xs t j := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [step, if_neg ht, one_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
  ring

end OMA.P127974

open OMA.S_mo_127974 OMA.P127974 in
theorem OMA.solution : type_of% @OMA.S_mo_127974.main := by
  intro R _ n
  refine ⟨fun x xs i j => part1 n x xs i j, ?_⟩
  intro xs
  induction xs with
  | nil =>
    intro j r hr
    simp only [List.length_nil, List.map_nil, List.prod_nil, one_mul]
    show entry (product n []) j r = _
    simp only [entry, dif_pos (show r < n by simpa using hr), product, List.map_nil, List.prod_nil]
    rw [Matrix.one_apply]
    by_cases h : r = j.val
    · rw [if_pos (Fin.ext h), if_pos h]
    · rw [if_neg (fun e => h (congrArg Fin.val e)), if_neg h]
  | cons x xs ih =>
    intro j r hr
    simp only [List.length_cons] at hr ⊢
    show diff xs.length (fun u => entry (product n (x :: xs)) j (u + 1) -
      entry (product n (x :: xs)) j u) r = _
    have hstep : ∀ u, r ≤ u → u ≤ r + xs.length →
        entry (product n (x :: xs)) j (u + 1) - entry (product n (x :: xs)) j u =
          (x - 1) * entry (product n xs) j u := by
      intro u _ hu
      have hu1 : u + 1 < n := by omega
      have hu0 : u < n := by omega
      simp only [entry, dif_pos hu1, dif_pos hu0]
      rw [part1, part1]
      have hsplit : (Finset.univ.filter (fun t : Fin n => t.val < u + 1)) =
          insert ⟨u, hu0⟩ (Finset.univ.filter (fun t : Fin n => t.val < u)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (h | h)
          · rw [h]; exact Nat.lt_succ_self u
          · omega
      have hnot : (⟨u, hu0⟩ : Fin n) ∉ Finset.univ.filter (fun t : Fin n => t.val < u) := by
        simp
      rw [hsplit, Finset.sum_insert hnot]
      ring
    rw [diff_congr _ _ (fun u => (x - 1) * entry (product n xs) j u) r hstep, diff_smul,
      ih j r (by omega)]
    simp only [List.map_cons, List.prod_cons]
    ring
