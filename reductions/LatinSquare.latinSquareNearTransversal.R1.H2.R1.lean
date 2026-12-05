import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1
import Mathlib

/-!
# Near transversals for non-odd-group squares: small orders and parity split

Discharges orders `n ≤ 4` directly and splits `n ≥ 5` of `R1.H2` by parity:

* `n ≤ 2`: `Fin (n - 1)` is a subsingleton, so any selector pair is vacuously a near transversal.
* `n = 3`: either `(0, 0), (1, 1)` or `(0, 0), (1, 2)` have distinct symbols by row injectivity.
* `n = 4`: normalizing row `0` and column `0` to the identity and inspecting `(1, 1)` and `(1, 2)`
  always yields a 3-cell near transversal.
* `H1`: even orders `n ≥ 6`, where full transversals need not exist (e.g. cyclic groups).
* `H2`: odd orders `n ≥ 5` not isotopic to a group Cayley table, where Ryser's conjecture applies.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1

private theorem small_le_two (n : ℕ) (hn : n ≤ 2) (L : LatinSquare n) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  refine ⟨fun i => ⟨i.1, by omega⟩, fun i => ⟨i.1, by omega⟩, ?_, ?_, ?_⟩
  · intro a b _; ext; omega
  · intro a b _; ext; omega
  · intro a b _; ext; omega

private theorem order_three (L : LatinSquare 3) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  by_cases h : L.mat 0 0 = L.mat 1 1
  · refine ⟨![0, 1], ![0, 2], ?_, ?_, ?_⟩
    · decide
    · decide
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        have h12 : L.mat 1 2 = L.mat 1 1 := hab.symm.trans h
        exact (by decide : (2 : Fin 3) ≠ 1) (L.row_injective 1 h12)
      · exfalso
        have h12 : L.mat 1 2 = L.mat 1 1 := hab.trans h
        exact (by decide : (2 : Fin 3) ≠ 1) (L.row_injective 1 h12)
      · rfl
  · refine ⟨![0, 1], ![0, 1], ?_, ?_, ?_⟩
    · decide
    · decide
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab h
      · exact absurd hab.symm h
      · rfl

private theorem exists_avoiding_col (M : LatinSquare 4) (hcol0 : ∀ i, M.mat i 0 = i)
    (r c1 c2 : Fin 4) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (h12 : c1 ≠ c2) :
    ∃ c, (c = c1 ∨ c = c2) ∧ M.mat r c ≠ 0 ∧ M.mat r c ≠ r := by
  have hr1 : M.mat r c1 ≠ r := fun h => hc1 (M.row_injective r (h.trans (hcol0 r).symm))
  have hr2 : M.mat r c2 ≠ r := fun h => hc2 (M.row_injective r (h.trans (hcol0 r).symm))
  by_cases h01 : M.mat r c1 = 0
  · refine ⟨c2, Or.inr rfl, ?_, hr2⟩
    intro h02
    exact h12 (M.row_injective r (h01.trans h02.symm))
  · exact ⟨c1, Or.inl rfl, h01, hr1⟩

private theorem mk_near_three (M : LatinSquare 4) (hrow0 : ∀ j, M.mat 0 j = j)
    (r c1 c2 : Fin 4) (hr : r ≠ 0 ∧ r ≠ 1)
    (hc : c1 ≠ 0 ∧ c2 ≠ 0 ∧ c1 ≠ c2)
    (h1 : M.mat 1 c1 ≠ 0) (h2 : M.mat r c2 ≠ 0) (h12 : M.mat 1 c1 ≠ M.mat r c2) :
    ∃ ρ σ, IsNearTransversal M ρ σ := by
  refine ⟨![0, 1, r], ![0, c1, c2], ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hrow0 0]

private theorem order_four (L : LatinSquare 4) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  let A : Fin 4 ≃ Fin 4 := Equiv.ofBijective (L.mat 0)
    ⟨L.row_injective 0, Finite.surjective_of_injective (L.row_injective 0)⟩
  let r : Fin 4 ≃ Fin 4 := Equiv.ofBijective (fun i => A.symm (L.mat i 0))
    ⟨A.symm.injective.comp (L.col_injective 0),
      Finite.surjective_of_injective (A.symm.injective.comp (L.col_injective 0))⟩
  let M : LatinSquare 4 := {
    mat := fun i j => A.symm (L.mat (r.symm i) j)
    row_injective := fun i => A.symm.injective.comp (L.row_injective (r.symm i))
    col_injective := fun j => A.symm.injective.comp ((L.col_injective j).comp r.symm.injective) }
  have r0 : r 0 = 0 := A.symm_apply_eq.mpr rfl
  have hrow0 : ∀ j, M.mat 0 j = j := fun j => by
    change A.symm (L.mat (r.symm 0) j) = j
    rw [r.symm_apply_eq.mpr r0.symm]
    exact A.symm_apply_apply j
  have hcol0 : ∀ i, M.mat i 0 = i := fun i => r.apply_symm_apply i
  have hM : ∃ ρ σ, IsNearTransversal M ρ σ := by
    have h11_ne_1 : M.mat 1 1 ≠ 1 := fun h =>
      (by decide : (1 : Fin 4) ≠ 0) (M.row_injective 1 (h.trans (hcol0 1).symm))
    match h11 : M.mat 1 1 with
    | 0 =>
      have h12_ne_0 : M.mat 1 2 ≠ 0 := fun h =>
        (by decide : (2 : Fin 4) ≠ 1) (M.row_injective 1 (h.trans h11.symm))
      have h12_ne_1 : M.mat 1 2 ≠ 1 := fun h =>
        (by decide : (2 : Fin 4) ≠ 0) (M.row_injective 1 (h.trans (hcol0 1).symm))
      match h12 : M.mat 1 2 with
      | 0 => exact absurd h12 h12_ne_0
      | 1 => exact absurd h12 h12_ne_1
      | 2 =>
        obtain ⟨c, hc_or, hc0, hc2⟩ :=
          exists_avoiding_col M hcol0 2 1 3 (by decide) (by decide) (by decide)
        have hc_ne0 : c ≠ 0 := by rcases hc_or with rfl | rfl <;> decide
        have hc_ne2 : c ≠ 2 := by rcases hc_or with rfl | rfl <;> decide
        exact mk_near_three M hrow0 2 2 c ⟨by decide, by decide⟩ ⟨by decide, hc_ne0, hc_ne2.symm⟩
          (by rw [h12]; decide) hc0 (by rw [h12]; exact Ne.symm hc2)
      | 3 =>
        obtain ⟨c, hc_or, hc0, hc3⟩ :=
          exists_avoiding_col M hcol0 3 1 3 (by decide) (by decide) (by decide)
        have hc_ne0 : c ≠ 0 := by rcases hc_or with rfl | rfl <;> decide
        have hc_ne2 : c ≠ 2 := by rcases hc_or with rfl | rfl <;> decide
        exact mk_near_three M hrow0 3 2 c ⟨by decide, by decide⟩ ⟨by decide, hc_ne0, hc_ne2.symm⟩
          (by rw [h12]; decide) hc0 (by rw [h12]; exact Ne.symm hc3)
    | 1 => exact absurd h11 h11_ne_1
    | 2 =>
      obtain ⟨c, hc_or, hc0, hc2⟩ :=
        exists_avoiding_col M hcol0 2 2 3 (by decide) (by decide) (by decide)
      have hc_ne0 : c ≠ 0 := by rcases hc_or with rfl | rfl <;> decide
      have hc_ne1 : c ≠ 1 := by rcases hc_or with rfl | rfl <;> decide
      exact mk_near_three M hrow0 2 1 c ⟨by decide, by decide⟩ ⟨by decide, hc_ne0, hc_ne1.symm⟩
        (by rw [h11]; decide) hc0 (by rw [h11]; exact Ne.symm hc2)
    | 3 =>
      obtain ⟨c, hc_or, hc0, hc3⟩ :=
        exists_avoiding_col M hcol0 3 2 3 (by decide) (by decide) (by decide)
      have hc_ne0 : c ≠ 0 := by rcases hc_or with rfl | rfl <;> decide
      have hc_ne1 : c ≠ 1 := by rcases hc_or with rfl | rfl <;> decide
      exact mk_near_three M hrow0 3 1 c ⟨by decide, by decide⟩ ⟨by decide, hc_ne0, hc_ne1.symm⟩
        (by rw [h11]; decide) hc0 (by rw [h11]; exact Ne.symm hc3)
  obtain ⟨ρ, σ, hρ, hσ, hs⟩ := hM
  refine ⟨fun k => r.symm (ρ k), σ, r.symm.injective.comp hρ, hσ, ?_⟩
  intro a b hab
  exact hs (congrArg A.symm hab)

/-- Even-order Latin squares of order `n ≥ 6` have a near transversal. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → Even n → ∀ (L : LatinSquare n), ∃ ρ σ, IsNearTransversal L ρ σ

/-- Odd-order Latin squares of order `n ≥ 5` not isotopic to a group Cayley table
have a near transversal. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G), ∀ i j, h (L.mat i j) = f i * g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R1.H2 := by
  intro h1 h2 n L hnot
  by_cases hn : n ≤ 4
  · by_cases hn2 : n ≤ 2
    · exact small_le_two n hn2 L
    · have h34 : n = 3 ∨ n = 4 := by omega
      rcases h34 with rfl | rfl
      · exact order_three L
      · exact order_four L
  · rcases Nat.even_or_odd n with heven | hodd
    · have h6 : 6 ≤ n := by
        rcases heven with ⟨k, rfl⟩
        omega
      exact h1 n h6 heven L
    · refine h2 n (by omega) hodd L ?_
      intro hg
      exact hnot ⟨hodd, hg⟩

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1
