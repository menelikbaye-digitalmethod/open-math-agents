import OMAReductions.R_opg_olsons_conjecture_R1
import Mathlib

-- Reduction opg-olsons-conjecture.R1.H2.R1
-- of step opg-olsons-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Order obstructions, Lagrange multiplicity elimination, and solvable / non-solvable split for `opg-olsons-conjecture.R1.H2`

We prove unconditionally for every finite non-abelian group `G` of order `m = Fintype.card G` and
every sequence `a : Fin (2 * m - 1) → G`:
1. **Non-abelian order obstructions (`card_ge_six`, `not_prime_card`, `not_prime_sq_card`):**
   every group of order `1`, prime `p` (`isCyclic_of_prime_card`), or prime square `p ^ 2`
   (`IsPGroup.isMulCommutative_of_card_eq_prime_sq`) is commutative; hence `¬ m.Prime`,
   `¬ ∃ p, p.Prime ∧ m = p ^ 2`, and `6 ≤ m`.
2. **Lagrange multiplicity elimination (`exists_subseq_of_card_ge`):** if any element `x : G`
   occurs at least `m` times in `a`, selecting `m` indices via `Finset.orderEmbOfFin` produces a
   strictly monotone `j : Fin m → Fin (2 * m - 1)` whose ordered product is `x ^ m = 1`
   (`pow_card_eq_one`).
3. **Solvable / non-solvable group split:**
   - `H1`: solvable non-abelian groups (`IsSolvable G`, `6 ≤ m`, `¬ m.Prime`, `¬ ∃ p, p.Prime ∧ m = p ^ 2`,
     every element occurs `< m` times);
   - `H2`: non-solvable finite groups (`¬ IsSolvable G`, `6 ≤ m`, `¬ m.Prime`, `¬ ∃ p, p.Prime ∧ m = p ^ 2`,
     every element occurs `< m` times).
-/

namespace OMA.R_opg_olsons_conjecture_R1_H2_R1

private theorem not_prime_card {G : Type} [Group G] [Fintype G] {m : ℕ}
    (hm : Fintype.card G = m) (hnc : ¬ ∀ x y : G, x * y = y * x) : ¬ m.Prime := by
  intro hp
  have : Fact m.Prime := ⟨hp⟩
  have hnat : Nat.card G = m := by rw [Nat.card_eq_fintype_card, hm]
  have hcyc : IsCyclic G := isCyclic_of_prime_card hnat
  exact hnc (fun x y => hcyc.isMulCommutative.is_comm.comm x y)

private theorem not_prime_sq_card {G : Type} [Group G] [Fintype G] {m : ℕ}
    (hm : Fintype.card G = m) (hnc : ¬ ∀ x y : G, x * y = y * x) :
    ¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2 := by
  rintro ⟨p, hp, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  have hnat : Nat.card G = p ^ 2 := by rw [Nat.card_eq_fintype_card, hm]
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq hnat
  exact hnc (fun x y => hcomm.is_comm.comm x y)

private theorem card_ge_six {G : Type} [Group G] [Fintype G] {m : ℕ}
    (hm : Fintype.card G = m) (hnc : ¬ ∀ x y : G, x * y = y * x) : 6 ≤ m := by
  have hm_pos : 0 < m := hm ▸ Fintype.card_pos
  have hnp := not_prime_card hm hnc
  have hnps := not_prime_sq_card hm hnc
  by_contra hlt
  have hle5 : m ≤ 5 := by omega
  interval_cases m
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hnc (fun x y => Subsingleton.elim _ _)
  · exact hnp (by decide)
  · exact hnp (by decide)
  · exact hnps ⟨2, by decide, by decide⟩
  · exact hnp (by decide)

private theorem prod_ofFn_const {G : Type*} [Group G] (x : G) :
    ∀ k : ℕ, (List.ofFn fun _ : Fin k => x).prod = x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_const x k, pow_succ']

private theorem exists_subseq_of_card_ge {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : Fintype.card G = m) (a : Fin (2 * m - 1) → G) (x : G)
    (hcard : m ≤ (Finset.univ.filter fun i : Fin (2 * m - 1) => a i = x).card) :
    ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1 := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin m ↪o Fin (2 * m - 1) := S.orderEmbOfFin hScard
  refine ⟨e, e.strictMono, ?_⟩
  have heq : (fun i : Fin m => a (e i)) = (fun _ : Fin m => x) := by
    ext i
    have hmem : e i ∈ Finset.univ.filter (fun idx => a idx = x) :=
      hSsub (Finset.orderEmbOfFin_mem S hScard i)
    exact (Finset.mem_filter.mp hmem).2
  rw [heq, prod_ofFn_const, ← hm, pow_card_eq_one]

/-- Ordered EGZ / Olson property for solvable non-abelian finite groups (`6 ≤ m`, non-prime,
non-prime-square, every element occurring strictly fewer than `m` times). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G = m →
    6 ≤ m → ¬ m.Prime → (¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2) →
    (¬ ∀ x y : G, x * y = y * x) → Group.IsSolvable G →
    ∀ a : Fin (2 * m - 1) → G,
      (∀ x : G, ∀ [DecidableEq G], (Finset.univ.filter fun i => a i = x).card < m) →
      ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

/-- Ordered EGZ / Olson property for non-solvable finite groups (`6 ≤ m`, non-prime,
non-prime-square, every element occurring strictly fewer than `m` times). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G = m →
    6 ≤ m → ¬ m.Prime → (¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2) →
    (¬ ∀ x y : G, x * y = y * x) → ¬ Group.IsSolvable G →
    ∀ a : Fin (2 * m - 1) → G,
      (∀ x : G, ∀ [DecidableEq G], (Finset.univ.filter fun i => a i = x).card < m) →
      ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

theorem main : H1 → H2 → OMA.R_opg_olsons_conjecture_R1.H2 := by
  classical
  intro hsolv hnsolv G _ _ m hm hnc a
  have hm6 := card_ge_six hm hnc
  have hnp := not_prime_card hm hnc
  have hnps := not_prime_sq_card hm hnc
  by_cases hmult : ∃ x : G, m ≤ (Finset.univ.filter fun i => a i = x).card
  · obtain ⟨x, hx⟩ := hmult
    exact exists_subseq_of_card_ge hm a x hx
  · push Not at hmult
    have hmult' : ∀ x : G, ∀ [DecidableEq G], (Finset.univ.filter fun i => a i = x).card < m := by
      intro x _
      have heq : (Finset.univ.filter fun i => a i = x) =
          (@Finset.filter _ (fun i => a i = x) (fun _ => Classical.propDecidable _) Finset.univ) := by
        ext i; simp
      rw [heq]
      exact hmult x
    by_cases hs : Group.IsSolvable G
    · exact hsolv G m hm hm6 hnp hnps hnc hs a hmult'
    · exact hnsolv G m hm hm6 hnp hnps hnc hs a hmult'

end OMA.R_opg_olsons_conjecture_R1_H2_R1
