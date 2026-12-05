import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3

-- Credit: @Oceanswave

/-!
# Bounded-Lattice Normalization & Ground-Set Support Compression for Union-Closed Families

`UnionClosed.union_closed.R1.H3.R3.H2` asks for Frankl's union-closed sets conjecture on
families `A : Finset (Finset (Fin m))` above the Falgas-Ravry threshold whose every nonempty
member has cardinality at least `4`, with the conclusion stated over `ℚ`.

Adjoining `∅` to `A` preserves union-closure, the minimum nonempty size `≥ 4`, and every
element's occurrence filter `A.filter (i ∈ ·)` while non-decreasing `A.card`. Compressing the
ambient universe `Fin m` to the support `U := (insert ∅ A).sup id ∈ insert ∅ A` (which has
cardinality `n ≥ 4`) via `U.orderIsoOfFin rfl : Fin n ≃o U` produces a bounded join-semilattice
`B : Finset (Finset (Fin n))` containing both `∅` and `Finset.univ`, where every element occurs
in at least one member (eliminating `.erase ∅`), the Falgas-Ravry threshold still holds, and the
frequent-element conclusion reduces to pure `ℕ` arithmetic:
* `H1`: **Bounded-Lattice Normalization & Support Compression**: every family `(m, A)` meeting
  the hypotheses of `R3.H2` compresses to `(n, B)` with `4 ≤ n`, `∅ ∈ B`, `Finset.univ ∈ B`,
  union-closure, nonempty member size `≥ 4`, `2 * #(occurrence patterns of B) < B.card`, and
  frequent-element lifting back to `A`.
* `H2`: **Normalized Bounded-Lattice Union-Closed Conjecture**: pure `ℕ` version of Frankl's
  conjecture on bounded lattices `B` with `4 ≤ n`, `∅ ∈ B`, `Finset.univ ∈ B`, nonempty member
  size `≥ 4`, and `2 * #(occurrence patterns of B) < B.card`.
-/

namespace OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1

/-- Bounded-lattice normalization and support compression: any union-closed family `A` above the
Falgas-Ravry threshold with all nonempty sets of size at least `4` compresses to a bounded
union-closed family `B` on `Fin n` (`4 ≤ n`) containing `∅` and `Finset.univ` with no empty
occurrence pattern and a pure `ℕ` lifting property. -/
def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.Nonempty → 4 ≤ X.card) →
    (∃ X ∈ A, X ≠ ∅) →
    2 * ((Finset.univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    ∃ (n : ℕ) (B : Finset (Finset (Fin n))),
      4 ≤ n ∧ ∅ ∈ B ∧ Finset.univ ∈ B ∧
      UnionClosed.IsUnionClosed B ∧
      (∀ Y ∈ B, Y.Nonempty → 4 ≤ Y.card) ∧
      2 * (Finset.univ.image (fun j : Fin n ↦ B.filter (fun Y ↦ j ∈ Y))).card < B.card ∧
      (∀ j : Fin n, B.card ≤ 2 * (B.filter (fun Y => j ∈ Y)).card →
        ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card)

/-- Normalized bounded-lattice Frankl conjecture above the Falgas-Ravry threshold in pure `ℕ`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : Finset (Finset (Fin n))),
    4 ≤ n → ∅ ∈ B → Finset.univ ∈ B →
    UnionClosed.IsUnionClosed B →
    (∀ Y ∈ B, Y.Nonempty → 4 ≤ Y.card) →
    2 * (Finset.univ.image (fun j : Fin n ↦ B.filter (fun Y ↦ j ∈ Y))).card < B.card →
    ∃ j : Fin n, B.card ≤ 2 * (B.filter (fun Y => j ∈ Y)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R3.H2 := by
  intro h1 h2 m A _ huc hmin hne hocc
  obtain ⟨n, B, hn4, hemp, huniv, hucB, hminB, hoccB, hlift⟩ := h1 m A huc hmin hne hocc
  obtain ⟨j, hj⟩ := h2 n B hn4 hemp huniv hucB hminB hoccB
  exact hlift j hj

end OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1
