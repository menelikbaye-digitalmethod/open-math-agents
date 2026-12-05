import OMAStatements.S_oeis_a000769
import Mathlib

/-!
A maximum placement is the union of two disjoint permutation graphs.
Following one matching forward and the other backward gives the relative
permutation of the rows. Its two-cycles correspond to axis-parallel
rectangles. The first case below is the four-cycle subproblem discussed by
Achim Flammenkamp; the second allows a longer alternating cycle.
-/

namespace OMA.R_oeis_a000769_R1

open Finset Filter OMA.S_oeis_a000769

/-- All components of the two matchings are rectangles. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ σ τ : Equiv.Perm (Fin n), (∀ i, σ i ≠ τ i) →
    (∀ i, σ.symm (τ (σ.symm (τ i))) = i) →
    ¬ NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))

/-- Some component has more than four edges. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ σ τ : Equiv.Perm (Fin n), (∀ i, σ i ≠ τ i) →
    (∃ i, σ.symm (τ (σ.symm (τ i))) ≠ i) →
    ¬ NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))

/-- Hall's condition follows by counting incidences above a set of rows. -/
lemma matching {n d : ℕ} (hd : 0 < d) (R : Fin n → Fin n → Prop) [DecidableRel R]
    (rows : ∀ i, d ≤ (univ.filter (R i)).card)
    (cols : ∀ j, (univ.filter (fun i => R i j)).card ≤ d) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, R i (σ i) := by
  classical
  obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp (by
    intro A
    let B := univ.filter (fun j => ∃ i ∈ A, R i j)
    suffices h : A.card ≤ B.card by
      convert h using 1
      congr 1
      ext j
      simp [B]
    have count : A.card*d ≤ B.card*d := by
      apply card_mul_le_card_mul R
      · intro i hi
        have eq : B.bipartiteAbove R i = univ.filter (R i) := by
          ext j
          simp only [mem_bipartiteAbove, B, mem_filter, mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨⟨i, hi, h⟩, h⟩⟩
        rw [eq]
        exact rows i
      · intro j hj
        exact (card_le_card (show A.bipartiteBelow R j ⊆ univ.filter (fun i => R i j) from
          fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)).trans (cols j)
    exact Nat.le_of_mul_le_mul_right count hd)
  exact ⟨Equiv.ofBijective f hf.bijective_of_finite, hr⟩

lemma two_matchings {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (rows : ∀ i, (univ.filter (R i)).card = 2)
    (cols : ∀ j, (univ.filter (fun i => R i j)).card ≤ 2) :
    ∃ σ τ : Equiv.Perm (Fin n), (∀ i, σ i ≠ τ i) ∧
      (∀ i, R i (σ i)) ∧ (∀ i, R i (τ i)) := by
  classical
  obtain ⟨σ, hσ⟩ := matching (by decide : 0 < 2) R (fun i => (rows i).ge) cols
  let T := fun i j => R i j ∧ j ≠ σ i
  have low (i) : 1 ≤ (univ.filter (T i)).card := by
    have eq : univ.filter (T i) = (univ.filter (R i)).erase (σ i) := by
      ext j
      simp [T, and_comm]
    rw [eq, card_erase_of_mem (by simp [hσ]), rows]
  have high (j) : (univ.filter (fun i => T i j)).card ≤ 1 := by
    have eq : univ.filter (fun i => T i j) =
        (univ.filter (fun i => R i j)).erase (σ.symm j) := by
      ext i
      simp only [T, mem_filter, mem_univ, true_and, mem_erase]
      have iff : i = σ.symm j ↔ j = σ i := by rw [Equiv.eq_symm_apply, eq_comm]
      tauto
    have hit : R (σ.symm j) j := by simpa using hσ (σ.symm j)
    rw [eq, card_erase_of_mem (by simp [hit])]
    have := cols j
    omega
  obtain ⟨τ, hτ⟩ := matching (by decide : 0 < 1) T low high
  exact ⟨σ, τ, fun i => (hτ i).2.symm, hσ, fun i => (hτ i).1⟩

/-- An integer-grid placement of size 2n supplies the two regular matchings. -/
lemma placement {n : ℕ} (S : Finset (ℤ × ℤ))
    (grid : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n)
    (size : S.card = 2*n) (lines : NoThreeInLine S) :
    ∃ σ τ : Equiv.Perm (Fin n), (∀ i, σ i ≠ τ i) ∧
      NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
        (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ)))) := by
  classical
  let R := fun i j : Fin n => ((i.val : ℤ), (j.val : ℤ)) ∈ S
  have line_bound (f : Fin n → ℤ × ℤ) (hf : Function.Injective f)
      (straight : ∀ x y z, Collinear3 (f x) (f y) (f z)) :
      (univ.filter (fun i => f i ∈ S)).card ≤ 2 := by
    by_contra! large
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp large
    exact lines _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc).2
      (hf.ne hab) (hf.ne hac) (hf.ne hbc) (straight a b c)
  have row_le (i) : (univ.filter (R i)).card ≤ 2 := by
    apply line_bound (fun j => ((i.val : ℤ), (j.val : ℤ)))
    · intro j k h
      have eq : (j.val : ℤ) = k.val := congrArg Prod.snd h
      exact Fin.ext (by exact_mod_cast eq)
    · simp [Collinear3]
  have col_le (j) : (univ.filter (fun i => R i j)).card ≤ 2 := by
    apply line_bound (fun i => ((i.val : ℤ), (j.val : ℤ)))
    · intro i k h
      have eq : (i.val : ℤ) = k.val := congrArg Prod.fst h
      exact Fin.ext (by exact_mod_cast eq)
    · simp [Collinear3]
  let rows := fun i => univ.filter (R i)
  have count : (univ.sigma rows).card = S.card := by
    apply card_bij (fun x _ => ((x.1.val : ℤ), (x.2.val : ℤ)))
    · intro x hx
      exact (mem_filter.mp (mem_sigma.mp hx).2).2
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      have x : (i.val : ℤ) = k.val := congrArg Prod.fst h
      have y : (j.val : ℤ) = l.val := congrArg Prod.snd h
      have hi : i = k := Fin.ext (by exact_mod_cast x)
      have hj : j = l := Fin.ext (by exact_mod_cast y)
      subst k; subst l; rfl
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hxn,hy,hyn⟩ := grid (x,y) hxy
      let i : Fin n := ⟨x.toNat, by dsimp at hxn hx; omega⟩
      let j : Fin n := ⟨y.toNat, by dsimp at hyn hy; omega⟩
      have ix : (i.val : ℤ) = x := Int.toNat_of_nonneg hx
      have jy : (j.val : ℤ) = y := Int.toNat_of_nonneg hy
      refine ⟨⟨i,j⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
      · simpa [R, ix, jy] using hxy
      · exact Prod.ext ix jy
  rw [card_sigma, size] at count
  have row_eq (i) : (rows i).card = 2 := by
    apply le_antisymm (row_le i)
    by_contra! lt
    have smaller : (∑ x : Fin n, (rows x).card) < ∑ _ : Fin n, 2 :=
      sum_lt_sum (fun j _ => row_le j) ⟨i, mem_univ _, lt⟩
    simp [count, Nat.mul_comm] at smaller
  obtain ⟨σ, τ, disj, left, right⟩ := two_matchings R row_eq col_le
  have subset : ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ)))) ⊆ S := by
    intro p hp
    rcases mem_union.mp hp with hp | hp <;> obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    · exact left i
    · exact right i
  exact ⟨σ, τ, disj, fun p hp q hq r hr => lines p (subset hp) q (subset hq) r (subset hr)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000769.main := by
  intro rectangles longer
  filter_upwards [rectangles, longer] with n hRect hLong
  rintro ⟨S, grid, size, lines⟩
  obtain ⟨σ, τ, disj, inside⟩ := placement S grid size lines
  by_cases cycles : ∀ i, σ.symm (τ (σ.symm (τ i))) = i
  · exact hRect σ τ disj cycles inside
  · exact hLong σ τ disj (not_forall.mp cycles) inside

end OMA.R_oeis_a000769_R1
