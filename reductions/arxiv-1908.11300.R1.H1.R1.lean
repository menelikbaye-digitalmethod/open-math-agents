import OMAReductions.R_arxiv_1908_11300_R1

-- Reduction arxiv-1908.11300.R1.H1.R1 of step arxiv-1908.11300.R1.H1
-- Credit: @lettucrisp

/-!
# Reduction of step H1 of arxiv-1908.11300.R1 (at least three odd circuits)

Target: every disjoint union of at least three odd circuits, all of length ≥ 3, has a graceful
difference labeling (gdl).

Proved here:
* All lists of `n` circuits of length 3 with `3 ≤ n ≤ 9`, by explicit labelings found by computer
  and checked by the kernel.
* The case split: a list of odd circuits of length ≥ 3 with no circuit of length ≥ 5 consists of
  3-cycles only.

What remains:
* `H1`: `n C₃` has a gdl for every `n ≥ 10`. This is proved in the source paper (Hertz–Picouleau,
  arXiv:1908.11300, Lemma 7: an induction `n = 7t + r` adding `n - t` triangles around a gdl of
  `t C₃`, in four cases, with flips of single triangles), but it is not formalized.
* `H2`: at least three odd circuits, one of them of length ≥ 5. This is the case the paper leaves
  open (its Section 2 and Conjecture 1).
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R1

open OMA.S_arxiv_1908_11300

/-- `n C₃` has a gdl for every `n ≥ 10` (Lemma 7 of the source paper, not formalized here). -/
def H1 : Prop := ∀ n : ℕ, 10 ≤ n → HasGDL (List.replicate n 3)

/-- The open case: at least three odd circuits of length ≥ 3, one of them of length ≥ 5. -/
def H2 : Prop := ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    (∃ k ∈ ks, 5 ≤ k) → HasGDL ks

section

private lemma card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

private lemma hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ)) :
    HasGDL ks := by
  let g : Vert ks → Fin (Fintype.card (Vert ks)) :=
    fun v => ⟨f v, by rw [card_vert]; exact hbound v⟩
  have hg : Function.Injective g := fun u v h => hinj (congrArg Fin.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
  exact ⟨Equiv.ofBijective g hbij, fun u v h => hdiff h⟩

/-- Labels of 3C3 (row i = triangle i, in cyclic order), found by computer search. -/
private def tbl3 : List (List ℕ) := [[0, 5, 3], [1, 7, 6], [2, 4, 8]]

private lemma gdl3 : HasGDL (List.replicate 3 3) :=
  hasGDL_of_nat (ks := List.replicate 3 3) (fun v => (tbl3.getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Labels of 4C3 (row i = triangle i, in cyclic order), found by computer search. -/
private def tbl4 : List (List ℕ) := [[0, 9, 10], [1, 8, 4], [2, 7, 11], [3, 6, 5]]

private lemma gdl4 : HasGDL (List.replicate 4 3) :=
  hasGDL_of_nat (ks := List.replicate 4 3) (fun v => (tbl4.getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Labels of 5C3 (row i = triangle i, in cyclic order), found by computer search. -/
private def tbl5 : List (List ℕ) := [[0, 2, 11], [1, 4, 8], [3, 14, 9], [5, 6, 13], [7, 12, 10]]

private lemma gdl5 : HasGDL (List.replicate 5 3) :=
  hasGDL_of_nat (ks := List.replicate 5 3) (fun v => (tbl5.getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Labels of 6C3 (row i = triangle i, in cyclic order), found by computer search. -/
private def tbl6 : List (List ℕ) := [[0, 3, 15], [1, 6, 10], [2, 16, 5], [4, 12, 14], [7, 13, 11], [8, 17, 9]]

private lemma gdl6 : HasGDL (List.replicate 6 3) :=
  hasGDL_of_nat (ks := List.replicate 6 3) (fun v => (tbl6.getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Labels of 7C3 (row i = triangle i, in cyclic order), found by computer search. -/
private def tbl7 : List (List ℕ) := [[0, 11, 19], [1, 2, 8], [3, 6, 20], [4, 14, 18], [5, 17, 13], [7, 9, 16], [10, 15, 12]]

private lemma gdl7 : HasGDL (List.replicate 7 3) :=
  hasGDL_of_nat (ks := List.replicate 7 3) (fun v => (tbl7.getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Labels of 8C3 (row i = triangle i, in cyclic order), found by computer search. -/
private def tbl8 : List (List ℕ) := [[0, 21, 22], [1, 15, 13], [2, 9, 6], [3, 11, 17], [4, 23, 12], [5, 10, 20], [7, 18, 8], [14, 16, 19]]

private lemma gdl8 : HasGDL (List.replicate 8 3) :=
  hasGDL_of_nat (ks := List.replicate 8 3) (fun v => (tbl8.getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Labels of 9C3 (row i = triangle i, in cyclic order), found by computer search. -/
private def tbl9 : List (List ℕ) := [[0, 15, 1], [2, 20, 4], [3, 23, 18], [5, 13, 17], [6, 19, 16], [7, 12, 26], [8, 9, 25], [10, 22, 14], [11, 21, 24]]

private lemma gdl9 : HasGDL (List.replicate 9 3) :=
  hasGDL_of_nat (ks := List.replicate 9 3) (fun v => (tbl9.getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma gdl_small (n : ℕ) (h3 : 3 ≤ n) (h9 : n < 10) : HasGDL (List.replicate n 3) := by
  interval_cases n
  · exact gdl3
  · exact gdl4
  · exact gdl5
  · exact gdl6
  · exact gdl7
  · exact gdl8
  · exact gdl9

end

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1.H1 := by
  intro h1 h2 ks hlen hodd
  by_cases h5 : ∃ k ∈ ks, 5 ≤ k
  · exact h2 ks hlen hodd h5
  · have h3 : ∀ k ∈ ks, k = 3 := fun k hk => by
      have := hodd k hk
      have : ¬ 5 ≤ k := fun h => h5 ⟨k, hk, h⟩
      omega
    have hks : ks = List.replicate ks.length 3 := List.eq_replicate_iff.mpr ⟨rfl, h3⟩
    rw [hks]
    rcases Nat.lt_or_ge ks.length 10 with h | h
    · exact gdl_small _ hlen h
    · exact h1 _ h

end OMA.R_arxiv_1908_11300_R1_H1_R1
