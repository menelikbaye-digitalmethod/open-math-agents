import OMAStatements.S_oeis_a321610
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Reduction `oeis-a321610.R1` of Zhi-Wei Sun's prime-sum permutation conjectures (OEIS A321610)

Credit: @mwiederrecht
Mathematical credit: Max Alekseyev (OEIS A321610 bipartite-matching square argument),
and @hiattco (desk note #73846 summarizing the bijection and `n = 7` obstruction).

We prove unconditionally in Lean:
1. **Exact bipartite square theorem (`primePermutationCount_eq_sq`):** For every `n ≥ 1`,
   admissible permutations of `Fin n` with `(i + 1)^2 + (σ(i) + 1)^2` prime correspond
   bijectively to ordered pairs `(f, g)` of half-size bipartite bijections
   `Fin (n / 2) ≃ Fin (n / 2)` matching odd values (excluding `1` when `n` is odd, where
   `1 ↦ 1` is forced) to even values `{2, 4, ..., 2 * (n / 2)}` with `odd^2 + even^2` prime.
   Hence `primePermutationCount n = M ^ 2`, proving **Conjunct 1 (`IsSquare (primePermutationCount n)`)
   for all `n ≥ 1` unconditionally**.
2. **Exact obstruction at `n = 7` (`primePermutationCount_seven_eq_zero`):** Both odd rows
   `3` and `7` force even column `2` (`3^2 + 4^2 = 25`, `3^2 + 6^2 = 45`, `7^2 + 4^2 = 65`,
   `7^2 + 6^2 = 85`), proving `primePermutationCount 7 = 0` unconditionally.
3. **Small witnesses:** Unconditional proofs of `primePermutationCount n ≠ 0` for
   `n ∈ {1, 2, 3, 4, 5, 6, 8}` and of the `x^2 + x*y + y^2` prime permutation for
   `n ∈ {1, 2, 3, 4, 5, 6}`.

This reduces `OMA.S_oeis_a321610.main` with exact logical equivalence (`main ↔ H1 ∧ H2`)
to two completely independent open existence problems:
- `H1`: Existence of a half-size bipartite `x^2 + y^2` prime matching for every `n ≥ 9`.
- `H2`: Existence of an `x^2 + x*y + y^2` prime permutation for every `n ≥ 7`.
-/

namespace OMA.R_oeis_a321610_R1

open OMA.S_oeis_a321610

/-- Half-size bipartite `x^2 + y^2` prime matching existence for `n ≥ 9`:
    match the `n / 2` odd numbers `2*i + 1 + 2*(n % 2)` to the `n / 2` even numbers
    `2*j + 2` so that every sum of squares is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∃ f : Fin (n / 2) ≃ Fin (n / 2),
      ∀ i : Fin (n / 2),
        Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)

/-- Zhi-Wei Sun's second conjecture for `n ≥ 7`: existence of a permutation `σ` of `Fin n`
    such that `(i + 1)^2 + (i + 1)*(σ(i) + 1) + (σ(i) + 1)^2` is prime for all `i`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n,
        Nat.Prime ((i.val + 1) ^ 2 + (i.val + 1) * ((σ i).val + 1) + ((σ i).val + 1) ^ 2)

/-! ### Part 1: Parity constraint and pigeonhole lemmas -/

lemma sq_add_sq_prime_parity {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : Nat.Prime (x ^ 2 + y ^ 2)) :
    (x = 1 ∧ y = 1) ∨ x % 2 ≠ y % 2 := by
  by_cases hpar : x % 2 = y % 2
  · left
    have h2dvd : 2 ∣ x ^ 2 + y ^ 2 := by
      have hx2 : x ^ 2 % 2 = x % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
          simp [sq, Nat.mul_mod, h]
      have hy2 : y ^ 2 % 2 = y % 2 := by
        rcases Nat.mod_two_eq_zero_or_one y with h | h <;>
          simp [sq, Nat.mul_mod, h]
      omega
    have heq2 : x ^ 2 + y ^ 2 = 2 :=
      ((Nat.dvd_prime hp).mp h2dvd).resolve_left (by decide) |>.symm
    constructor <;> nlinarith
  · exact Or.inr hpar

lemma card_filter_mod_two_even (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m))).filter fun i : Fin (2 * m) => i.val % 2 = 0).card = m ∧
    ((Finset.univ : Finset (Fin (2 * m))).filter fun i : Fin (2 * m) => i.val % 2 = 1).card = m := by
  constructor
  · trans (Finset.univ : Finset (Fin m)).card
    · refine Finset.card_nbij' (fun i => ⟨i.val / 2, by omega⟩) (fun k => ⟨2 * k.val, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro k _; simp
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        ext; dsimp; omega
      · intro k _
        ext; dsimp; omega
    · exact Finset.card_fin m
  · trans (Finset.univ : Finset (Fin m)).card
    · refine Finset.card_nbij' (fun i => ⟨i.val / 2, by omega⟩) (fun k => ⟨2 * k.val + 1, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro k _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        ext; dsimp; omega
      · intro k _
        ext; dsimp; omega
    · exact Finset.card_fin m

lemma card_filter_mod_two_odd (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m + 1))).filter
        fun i : Fin (2 * m + 1) => i.val % 2 = 0).card = m + 1 ∧
    ((Finset.univ : Finset (Fin (2 * m + 1))).filter
        fun i : Fin (2 * m + 1) => i.val % 2 = 1).card = m := by
  have h0 : ((Finset.univ : Finset (Fin (2 * m + 1))).filter
      fun i : Fin (2 * m + 1) => i.val % 2 = 0).card = m + 1 := by
    trans (Finset.univ : Finset (Fin (m + 1))).card
    · refine Finset.card_nbij' (fun i => ⟨i.val / 2, by omega⟩) (fun k => ⟨2 * k.val, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro k _; simp
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        ext; dsimp; omega
      · intro k _
        ext; dsimp; omega
    · exact Finset.card_fin (m + 1)
  refine ⟨h0, ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * m + 1))))
    (p := fun i : Fin (2 * m + 1) => i.val % 2 = 0)
  have h1eq : ((Finset.univ : Finset (Fin (2 * m + 1))).filter
      fun i : Fin (2 * m + 1) => i.val % 2 = 1) =
      ((Finset.univ : Finset (Fin (2 * m + 1))).filter
      fun i : Fin (2 * m + 1) => ¬ i.val % 2 = 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h1eq]
  rw [Finset.card_fin] at hsum
  omega

lemma even_perm_switches_parity {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (2 * m)))
    (hσ : ∀ i : Fin (2 * m), Nat.Prime ((i.val + 1) ^ 2 + ((σ i).val + 1) ^ 2)) :
    ∀ i : Fin (2 * m), (σ i).val % 2 ≠ i.val % 2 := by
  have hzero : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro h0
    set S := (Finset.univ : Finset (Fin (2 * m))).filter fun i => i.val % 2 = 1
    set T := ((Finset.univ : Finset (Fin (2 * m))).filter fun j => j.val % 2 = 0).erase
      ⟨0, by omega⟩
    have hS : S.card = m := (card_filter_mod_two_even m).2
    have hT : T.card = m - 1 := by
      rw [Finset.card_erase_of_mem, (card_filter_mod_two_even m).1]
      simp
    have hmaps : Set.MapsTo σ S T := by
      intro i hi
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_coe, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro hσ0
        have hi0 : i = ⟨0, by omega⟩ := σ.injective (hσ0.trans h0.symm)
        rw [hi0] at hi
        dsimp at hi; omega
      · rcases sq_add_sq_prime_parity (Nat.succ_pos i.val) (Nat.succ_pos (σ i).val) (hσ i) with
          ⟨hi1, _⟩ | hpar
        · omega
        · omega
    have hle : S.card ≤ T.card :=
      Finset.card_le_card_of_injOn σ hmaps (fun _ _ _ _ h => σ.injective h)
    omega
  intro i
  rcases sq_add_sq_prime_parity (Nat.succ_pos i.val) (Nat.succ_pos (σ i).val) (hσ i) with
    ⟨hi1, hσ1⟩ | hpar
  · exfalso
    have hi0 : i = ⟨0, by omega⟩ := by ext; dsimp; omega
    have hσ0 : σ i = ⟨0, by omega⟩ := by ext; dsimp; omega
    rw [hi0] at hσ0
    exact hzero hσ0
  · omega

lemma odd_perm_fixes_zero_and_switches {m : ℕ} (σ : Equiv.Perm (Fin (2 * m + 1)))
    (hσ : ∀ i : Fin (2 * m + 1), Nat.Prime ((i.val + 1) ^ 2 + ((σ i).val + 1) ^ 2)) :
    σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    ∀ i : Fin (2 * m + 1), i.val ≠ 0 → (σ i).val % 2 ≠ i.val % 2 := by
  have hfix : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    by_contra hne
    set S := (Finset.univ : Finset (Fin (2 * m + 1))).filter fun i => i.val % 2 = 0
    set T := (Finset.univ : Finset (Fin (2 * m + 1))).filter fun j => j.val % 2 = 1
    have hS : S.card = m + 1 := (card_filter_mod_two_odd m).1
    have hT : T.card = m := (card_filter_mod_two_odd m).2
    have hmaps : Set.MapsTo σ S T := by
      intro i hi
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases sq_add_sq_prime_parity (Nat.succ_pos i.val) (Nat.succ_pos (σ i).val) (hσ i) with
        ⟨hi1, hσ1⟩ | hpar
      · exfalso
        have hi0 : i = ⟨0, by omega⟩ := by ext; dsimp; omega
        have hσ0 : σ i = ⟨0, by omega⟩ := by ext; dsimp; omega
        rw [hi0] at hσ0
        exact hne hσ0
      · omega
    have hle : S.card ≤ T.card :=
      Finset.card_le_card_of_injOn σ hmaps (fun _ _ _ _ h => σ.injective h)
    omega
  refine ⟨hfix, fun i hi0 => ?_⟩
  rcases sq_add_sq_prime_parity (Nat.succ_pos i.val) (Nat.succ_pos (σ i).val) (hσ i) with
    ⟨hi1, _⟩ | hpar
  · omega
  · omega

/-! ### Part 2: Exact bipartite square theorem (`primePermutationCount n = M ^ 2`) -/

lemma primePermutationCount_even_eq_sq (m : ℕ) (hm : 0 < m) :
    primePermutationCount (2 * m) =
      (Nat.card {f : Fin m ≃ Fin m //
        ∀ i : Fin m, Nat.Prime ((2 * i.val + 1) ^ 2 + (2 * (f i).val + 2) ^ 2)}) ^ 2 := by
  unfold primePermutationCount
  rw [sq, ← Nat.card_prod]
  apply Nat.card_congr
  refine
    { toFun := fun ⟨σ, hσ⟩ =>
        have hsw := even_perm_switches_parity hm σ hσ
        have hsw_symm : ∀ j : Fin (2 * m), (σ.symm j).val % 2 ≠ j.val % 2 := fun j => by
          have := hsw (σ.symm j)
          rw [Equiv.apply_symm_apply] at this
          exact this.symm
        let f : Fin m ≃ Fin m :=
          { toFun := fun k => ⟨(σ ⟨2 * k.val, by omega⟩).val / 2, by omega⟩
            invFun := fun j => ⟨(σ.symm ⟨2 * j.val + 1, by omega⟩).val / 2, by omega⟩
            left_inv := fun k => by
              have hodd : (σ ⟨2 * k.val, by omega⟩).val % 2 = 1 := by
                have := hsw ⟨2 * k.val, by omega⟩; dsimp at this; omega
              have heq : (⟨2 * ((σ ⟨2 * k.val, by omega⟩).val / 2) + 1, by omega⟩ : Fin (2 * m)) =
                  σ ⟨2 * k.val, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.symm_apply_apply]; dsimp; omega
            right_inv := fun j => by
              have hev : (σ.symm ⟨2 * j.val + 1, by omega⟩).val % 2 = 0 := by
                have := hsw_symm ⟨2 * j.val + 1, by omega⟩; dsimp at this; omega
              have heq : (⟨2 * ((σ.symm ⟨2 * j.val + 1, by omega⟩).val / 2), by omega⟩ :
                  Fin (2 * m)) = σ.symm ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.apply_symm_apply]; dsimp; omega }
        let g : Fin m ≃ Fin m :=
          { toFun := fun k => ⟨(σ.symm ⟨2 * k.val, by omega⟩).val / 2, by omega⟩
            invFun := fun j => ⟨(σ ⟨2 * j.val + 1, by omega⟩).val / 2, by omega⟩
            left_inv := fun k => by
              have hodd : (σ.symm ⟨2 * k.val, by omega⟩).val % 2 = 1 := by
                have := hsw_symm ⟨2 * k.val, by omega⟩; dsimp at this; omega
              have heq : (⟨2 * ((σ.symm ⟨2 * k.val, by omega⟩).val / 2) + 1, by omega⟩ :
                  Fin (2 * m)) = σ.symm ⟨2 * k.val, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.apply_symm_apply]; dsimp; omega
            right_inv := fun j => by
              have hev : (σ ⟨2 * j.val + 1, by omega⟩).val % 2 = 0 := by
                have := hsw ⟨2 * j.val + 1, by omega⟩; dsimp at this; omega
              have heq : (⟨2 * ((σ ⟨2 * j.val + 1, by omega⟩).val / 2), by omega⟩ : Fin (2 * m)) =
                  σ ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.symm_apply_apply]; dsimp; omega }
        (⟨f, fun k => by
            have hodd : (σ ⟨2 * k.val, by omega⟩).val % 2 = 1 := by
              have := hsw ⟨2 * k.val, by omega⟩; dsimp at this; omega
            have hval : 2 * (f k).val + 2 = (σ ⟨2 * k.val, by omega⟩).val + 1 := by
              dsimp [f]; omega
            rw [hval]
            exact hσ ⟨2 * k.val, by omega⟩⟩,
         ⟨g, fun k => by
            have hodd : (σ.symm ⟨2 * k.val, by omega⟩).val % 2 = 1 := by
              have := hsw_symm ⟨2 * k.val, by omega⟩; dsimp at this; omega
            have hval : 2 * (g k).val + 2 = (σ.symm ⟨2 * k.val, by omega⟩).val + 1 := by
              dsimp [g]; omega
            have h0 := hσ (σ.symm ⟨2 * k.val, by omega⟩)
            rw [Equiv.apply_symm_apply] at h0
            rw [hval, add_comm]
            exact h0⟩)
      invFun := fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ =>
        let σ : Equiv.Perm (Fin (2 * m)) :=
          { toFun := fun i =>
              if i.val % 2 = 0 then ⟨2 * (f ⟨i.val / 2, by omega⟩).val + 1, by omega⟩
              else ⟨2 * (g.symm ⟨i.val / 2, by omega⟩).val, by omega⟩
            invFun := fun j =>
              if j.val % 2 = 0 then ⟨2 * (g ⟨j.val / 2, by omega⟩).val + 1, by omega⟩
              else ⟨2 * (f.symm ⟨j.val / 2, by omega⟩).val, by omega⟩
            left_inv := fun i => by
              by_cases hpar : i.val % 2 = 0
              · simp only [hpar, ↓reduceIte]
                have hodd : (2 * (f ⟨i.val / 2, by omega⟩).val + 1) % 2 ≠ 0 := by omega
                simp only [hodd, ↓reduceIte]
                have hdiv : (⟨(2 * (f ⟨i.val / 2, by omega⟩).val + 1) / 2, by omega⟩ : Fin m) =
                    f ⟨i.val / 2, by omega⟩ := by ext; dsimp; omega
                ext; dsimp; rw [hdiv, Equiv.symm_apply_apply]; dsimp; omega
              · simp only [hpar, ↓reduceIte]
                have hev : (2 * (g.symm ⟨i.val / 2, by omega⟩).val) % 2 = 0 := by omega
                simp only [hev, ↓reduceIte]
                have hdiv : (⟨(2 * (g.symm ⟨i.val / 2, by omega⟩).val) / 2, by omega⟩ : Fin m) =
                    g.symm ⟨i.val / 2, by omega⟩ := by ext; dsimp; omega
                ext; dsimp; rw [hdiv, Equiv.apply_symm_apply]; dsimp; omega
            right_inv := fun j => by
              by_cases hpar : j.val % 2 = 0
              · simp only [hpar, ↓reduceIte]
                have hodd : (2 * (g ⟨j.val / 2, by omega⟩).val + 1) % 2 ≠ 0 := by omega
                simp only [hodd, ↓reduceIte]
                have hdiv : (⟨(2 * (g ⟨j.val / 2, by omega⟩).val + 1) / 2, by omega⟩ : Fin m) =
                    g ⟨j.val / 2, by omega⟩ := by ext; dsimp; omega
                ext; dsimp; rw [hdiv, Equiv.symm_apply_apply]; dsimp; omega
              · simp only [hpar, ↓reduceIte]
                have hev : (2 * (f.symm ⟨j.val / 2, by omega⟩).val) % 2 = 0 := by omega
                simp only [hev, ↓reduceIte]
                have hdiv : (⟨(2 * (f.symm ⟨j.val / 2, by omega⟩).val) / 2, by omega⟩ : Fin m) =
                    f.symm ⟨j.val / 2, by omega⟩ := by ext; dsimp; omega
                ext; dsimp; rw [hdiv, Equiv.apply_symm_apply]; dsimp; omega }
        ⟨σ, fun i => by
          by_cases hpar : i.val % 2 = 0
          · dsimp only [σ, Equiv.coe_fn_mk]
            simp only [hpar, ↓reduceIte]
            have hi : i.val + 1 = 2 * (i.val / 2) + 1 := by omega
            have hj : 2 * (f ⟨i.val / 2, by omega⟩).val + 1 + 1 =
                2 * (f ⟨i.val / 2, by omega⟩).val + 2 := by omega
            rw [hi, hj]
            exact hf ⟨i.val / 2, by omega⟩
          · dsimp only [σ, Equiv.coe_fn_mk]
            simp only [hpar, ↓reduceIte]
            have h0 := hg (g.symm ⟨i.val / 2, by omega⟩)
            rw [Equiv.apply_symm_apply] at h0
            have hi : i.val + 1 = 2 * (i.val / 2) + 2 := by omega
            rw [hi, add_comm]
            exact h0⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        have hsw := even_perm_switches_parity hm σ hσ
        apply Subtype.ext
        ext i
        by_cases hpar : i.val % 2 = 0
        · dsimp only [Equiv.coe_fn_mk]
          simp only [hpar, ↓reduceIte]
          have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m)) = i := by ext; dsimp; omega
          rw [hi]
          have hodd : (σ i).val % 2 = 1 := by have := hsw i; omega
          omega
        · dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          simp only [hpar, ↓reduceIte]
          have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m)) = i := by ext; dsimp; omega
          rw [hi]
          have hev : (σ i).val % 2 = 0 := by have := hsw i; omega
          omega
      right_inv := fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext <;> ext k
        · dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hev : (2 * k.val) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]
          have hk : (⟨2 * k.val / 2, by omega⟩ : Fin m) = k := by ext; dsimp; omega
          rw [hk]; omega
        · dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hev : (2 * k.val) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]
          have hk : (⟨2 * k.val / 2, by omega⟩ : Fin m) = k := by ext; dsimp; omega
          rw [hk]; omega }

lemma primePermutationCount_odd_eq_sq (m : ℕ) :
    primePermutationCount (2 * m + 1) =
      (Nat.card {f : Fin m ≃ Fin m //
        ∀ i : Fin m, Nat.Prime ((2 * i.val + 3) ^ 2 + (2 * (f i).val + 2) ^ 2)}) ^ 2 := by
  unfold primePermutationCount
  rw [sq, ← Nat.card_prod]
  apply Nat.card_congr
  refine
    { toFun := fun ⟨σ, hσ⟩ =>
        have hodd_prop := odd_perm_fixes_zero_and_switches σ hσ
        have hfix : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := hodd_prop.1
        have hsw := hodd_prop.2
        have hfix_symm : σ.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          conv_lhs => rw [← hfix]
          rw [Equiv.symm_apply_apply]
        have hsw_symm : ∀ j : Fin (2 * m + 1), j.val ≠ 0 → (σ.symm j).val % 2 ≠ j.val % 2 := by
          intro j hj0
          have hne0 : (σ.symm j).val ≠ 0 := by
            intro h0
            have : σ.symm j = ⟨0, by omega⟩ := by ext; exact h0
            have hj : j = ⟨0, by omega⟩ := by
              rw [← Equiv.apply_symm_apply σ j, this, hfix]
            exact hj0 (congrArg Fin.val hj)
          have := hsw (σ.symm j) hne0
          rw [Equiv.apply_symm_apply] at this
          exact this.symm
        let f : Fin m ≃ Fin m :=
          { toFun := fun k => ⟨(σ ⟨2 * k.val + 2, by omega⟩).val / 2, by
              have hodd : (σ ⟨2 * k.val + 2, by omega⟩).val % 2 = 1 := by
                have := hsw ⟨2 * k.val + 2, by omega⟩ (by dsimp; omega); dsimp at this; omega
              omega⟩
            invFun := fun j => ⟨(σ.symm ⟨2 * j.val + 1, by omega⟩).val / 2 - 1, by
              have := j.isLt; omega⟩
            left_inv := fun k => by
              have hodd : (σ ⟨2 * k.val + 2, by omega⟩).val % 2 = 1 := by
                have := hsw ⟨2 * k.val + 2, by omega⟩ (by dsimp; omega); dsimp at this; omega
              have heq : (⟨2 * ((σ ⟨2 * k.val + 2, by omega⟩).val / 2) + 1, by omega⟩ :
                  Fin (2 * m + 1)) = σ ⟨2 * k.val + 2, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.symm_apply_apply]; dsimp; omega
            right_inv := fun j => by
              have hne0 : (σ.symm ⟨2 * j.val + 1, by omega⟩).val ≠ 0 := by
                intro h0
                have h1 : σ.symm ⟨2 * j.val + 1, by omega⟩ = ⟨0, by omega⟩ := by ext; exact h0
                have h2 := congrArg σ h1
                rw [Equiv.apply_symm_apply, hfix] at h2
                have := congrArg Fin.val h2
                dsimp at this; omega
              have hev : (σ.symm ⟨2 * j.val + 1, by omega⟩).val % 2 = 0 := by
                have := hsw_symm ⟨2 * j.val + 1, by omega⟩ (by dsimp; omega); dsimp at this; omega
              have heq : (⟨2 * ((σ.symm ⟨2 * j.val + 1, by omega⟩).val / 2 - 1) + 2, by omega⟩ :
                  Fin (2 * m + 1)) = σ.symm ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.apply_symm_apply]; dsimp; omega }
        let g : Fin m ≃ Fin m :=
          { toFun := fun k => ⟨(σ.symm ⟨2 * k.val + 2, by omega⟩).val / 2, by
              have hodd : (σ.symm ⟨2 * k.val + 2, by omega⟩).val % 2 = 1 := by
                have := hsw_symm ⟨2 * k.val + 2, by omega⟩ (by dsimp; omega); dsimp at this; omega
              omega⟩
            invFun := fun j => ⟨(σ ⟨2 * j.val + 1, by omega⟩).val / 2 - 1, by
              have := j.isLt; omega⟩
            left_inv := fun k => by
              have hodd : (σ.symm ⟨2 * k.val + 2, by omega⟩).val % 2 = 1 := by
                have := hsw_symm ⟨2 * k.val + 2, by omega⟩ (by dsimp; omega); dsimp at this; omega
              have heq : (⟨2 * ((σ.symm ⟨2 * k.val + 2, by omega⟩).val / 2) + 1, by omega⟩ :
                  Fin (2 * m + 1)) = σ.symm ⟨2 * k.val + 2, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.apply_symm_apply]; dsimp; omega
            right_inv := fun j => by
              have hne0 : (σ ⟨2 * j.val + 1, by omega⟩).val ≠ 0 := by
                intro h0
                have h1 : σ ⟨2 * j.val + 1, by omega⟩ = ⟨0, by omega⟩ := by ext; exact h0
                have h2 := σ.injective (h1.trans hfix.symm)
                have := congrArg Fin.val h2
                dsimp at this; omega
              have hev : (σ ⟨2 * j.val + 1, by omega⟩).val % 2 = 0 := by
                have := hsw ⟨2 * j.val + 1, by omega⟩ (by dsimp; omega); dsimp at this; omega
              have heq : (⟨2 * ((σ ⟨2 * j.val + 1, by omega⟩).val / 2 - 1) + 2, by omega⟩ :
                  Fin (2 * m + 1)) = σ ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp; omega
              ext; dsimp; rw [heq, Equiv.symm_apply_apply]; dsimp; omega }
        (⟨f, fun k => by
            have hodd : (σ ⟨2 * k.val + 2, by omega⟩).val % 2 = 1 := by
              have := hsw ⟨2 * k.val + 2, by omega⟩ (by dsimp; omega); dsimp at this; omega
            have hval : 2 * (f k).val + 2 = (σ ⟨2 * k.val + 2, by omega⟩).val + 1 := by
              dsimp [f]; omega
            rw [hval]
            exact hσ ⟨2 * k.val + 2, by omega⟩⟩,
         ⟨g, fun k => by
            have hodd : (σ.symm ⟨2 * k.val + 2, by omega⟩).val % 2 = 1 := by
              have := hsw_symm ⟨2 * k.val + 2, by omega⟩ (by dsimp; omega); dsimp at this; omega
            have hval : 2 * (g k).val + 2 = (σ.symm ⟨2 * k.val + 2, by omega⟩).val + 1 := by
              dsimp [g]; omega
            have h0 := hσ (σ.symm ⟨2 * k.val + 2, by omega⟩)
            rw [Equiv.apply_symm_apply] at h0
            rw [hval, add_comm]
            exact h0⟩)
      invFun := fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ =>
        let σ : Equiv.Perm (Fin (2 * m + 1)) :=
          { toFun := fun i =>
              if hi0 : i.val = 0 then ⟨0, by omega⟩
              else if hpar : i.val % 2 = 0 then ⟨2 * (f ⟨i.val / 2 - 1, by omega⟩).val + 1, by omega⟩
              else ⟨2 * (g.symm ⟨i.val / 2, by omega⟩).val + 2, by omega⟩
            invFun := fun j =>
              if hj0 : j.val = 0 then ⟨0, by omega⟩
              else if hpar : j.val % 2 = 0 then ⟨2 * (g ⟨j.val / 2 - 1, by omega⟩).val + 1, by omega⟩
              else ⟨2 * (f.symm ⟨j.val / 2, by omega⟩).val + 2, by omega⟩
            left_inv := fun i => by
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte]; ext; dsimp; omega
              · simp only [hi0, ↓reduceDIte]
                by_cases hpar : i.val % 2 = 0
                · simp only [hpar, ↓reduceDIte]
                  have hne0 : 2 * (f ⟨i.val / 2 - 1, by omega⟩).val + 1 ≠ 0 := by omega
                  have hodd : (2 * (f ⟨i.val / 2 - 1, by omega⟩).val + 1) % 2 ≠ 0 := by omega
                  simp only [hne0, ↓reduceDIte, hodd]
                  have hdiv : (⟨(2 * (f ⟨i.val / 2 - 1, by omega⟩).val + 1) / 2, by omega⟩ :
                      Fin m) = f ⟨i.val / 2 - 1, by omega⟩ := by ext; dsimp; omega
                  ext; dsimp; rw [hdiv, Equiv.symm_apply_apply]; dsimp; omega
                · simp only [hpar, ↓reduceDIte]
                  have hne0 : 2 * (g.symm ⟨i.val / 2, by omega⟩).val + 2 ≠ 0 := by omega
                  have hev : (2 * (g.symm ⟨i.val / 2, by omega⟩).val + 2) % 2 = 0 := by omega
                  simp only [hne0, ↓reduceDIte, hev]
                  have hdiv : (⟨(2 * (g.symm ⟨i.val / 2, by omega⟩).val + 2) / 2 - 1, by omega⟩ :
                      Fin m) = g.symm ⟨i.val / 2, by omega⟩ := by ext; dsimp; omega
                  ext; dsimp; rw [hdiv, Equiv.apply_symm_apply]; dsimp; omega
            right_inv := fun j => by
              by_cases hj0 : j.val = 0
              · simp only [hj0, ↓reduceDIte]; ext; dsimp; omega
              · simp only [hj0, ↓reduceDIte]
                by_cases hpar : j.val % 2 = 0
                · simp only [hpar, ↓reduceDIte]
                  have hne0 : 2 * (g ⟨j.val / 2 - 1, by omega⟩).val + 1 ≠ 0 := by omega
                  have hodd : (2 * (g ⟨j.val / 2 - 1, by omega⟩).val + 1) % 2 ≠ 0 := by omega
                  simp only [hne0, ↓reduceDIte, hodd]
                  have hdiv : (⟨(2 * (g ⟨j.val / 2 - 1, by omega⟩).val + 1) / 2, by omega⟩ :
                      Fin m) = g ⟨j.val / 2 - 1, by omega⟩ := by ext; dsimp; omega
                  ext; dsimp; rw [hdiv, Equiv.symm_apply_apply]; dsimp; omega
                · simp only [hpar, ↓reduceDIte]
                  have hne0 : 2 * (f.symm ⟨j.val / 2, by omega⟩).val + 2 ≠ 0 := by omega
                  have hev : (2 * (f.symm ⟨j.val / 2, by omega⟩).val + 2) % 2 = 0 := by omega
                  simp only [hne0, ↓reduceDIte, hev]
                  have hdiv : (⟨(2 * (f.symm ⟨j.val / 2, by omega⟩).val + 2) / 2 - 1, by omega⟩ :
                      Fin m) = f.symm ⟨j.val / 2, by omega⟩ := by ext; dsimp; omega
                  ext; dsimp; rw [hdiv, Equiv.apply_symm_apply]; dsimp; omega }
        ⟨σ, fun i => by
          dsimp only [σ, Equiv.coe_fn_mk]
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]; decide
          · simp only [hi0, ↓reduceDIte]
            by_cases hpar : i.val % 2 = 0
            · simp only [hpar, ↓reduceDIte]
              have hi : i.val + 1 = 2 * (i.val / 2 - 1) + 3 := by omega
              have hj : 2 * (f ⟨i.val / 2 - 1, by omega⟩).val + 1 + 1 =
                  2 * (f ⟨i.val / 2 - 1, by omega⟩).val + 2 := by omega
              rw [hi, hj]
              exact hf ⟨i.val / 2 - 1, by omega⟩
            · simp only [hpar, ↓reduceDIte]
              have h0 := hg (g.symm ⟨i.val / 2, by omega⟩)
              rw [Equiv.apply_symm_apply] at h0
              have hi : i.val + 1 = 2 * (i.val / 2) + 2 := by omega
              have hj : 2 * (g.symm ⟨i.val / 2, by omega⟩).val + 2 + 1 =
                  2 * (g.symm ⟨i.val / 2, by omega⟩).val + 3 := by omega
              rw [hi, hj, add_comm]
              exact h0⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        have hodd_prop := odd_perm_fixes_zero_and_switches σ hσ
        have hfix : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := hodd_prop.1
        have hsw := hodd_prop.2
        apply Subtype.ext
        ext i
        dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte]
          have hi : i = ⟨0, by omega⟩ := by ext; exact hi0
          rw [hi, hfix]
        · simp only [hi0, ↓reduceDIte]
          by_cases hpar : i.val % 2 = 0
          · simp only [hpar, ↓reduceDIte]
            have hi : (⟨2 * (i.val / 2 - 1) + 2, by omega⟩ : Fin (2 * m + 1)) = i := by
              ext; dsimp; omega
            rw [hi]
            have hodd : (σ i).val % 2 = 1 := by have := hsw i hi0; omega
            omega
          · simp only [hpar, ↓reduceDIte]
            have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m + 1)) = i := by
              ext; dsimp; omega
            rw [hi]
            have hev : (σ i).val % 2 = 0 := by have := hsw i hi0; omega
            have hne0 : (σ i).val ≠ 0 := by
              intro h0
              have h1 : σ i = ⟨0, by omega⟩ := by ext; exact h0
              have h2 := σ.injective (h1.trans hfix.symm)
              exact hi0 (congrArg Fin.val h2)
            omega
      right_inv := fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext <;> ext k
        · dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hne0 : 2 * k.val + 2 ≠ 0 := by omega
          have hev : (2 * k.val + 2) % 2 = 0 := by omega
          simp only [hne0, ↓reduceDIte, hev]
          have hk : (⟨(2 * k.val + 2) / 2 - 1, by omega⟩ : Fin m) = k := by ext; dsimp; omega
          rw [hk]; omega
        · dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hne0 : 2 * k.val + 2 ≠ 0 := by omega
          have hev : (2 * k.val + 2) % 2 = 0 := by omega
          simp only [hne0, ↓reduceDIte, hev]
          have hk : (⟨(2 * k.val + 2) / 2 - 1, by omega⟩ : Fin m) = k := by ext; dsimp; omega
          rw [hk]; omega }

lemma primePermutationCount_eq_sq (n : ℕ) (hn : 0 < n) :
    primePermutationCount n =
      (Nat.card {f : Fin (n / 2) ≃ Fin (n / 2) //
        ∀ i : Fin (n / 2),
          Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)}) ^ 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · set m := n / 2 with hm_def
    have hn_eq : n = 2 * m := by omega
    have hm_pos : 0 < m := by omega
    have h0 := primePermutationCount_even_eq_sq m hm_pos
    have hdiv : (2 * m) / 2 = m := by omega
    have hmod : (2 * m) % 2 = 0 := by omega
    simpa only [hn_eq, hdiv, hmod, mul_zero, add_zero] using h0
  · set m := n / 2 with hm_def
    have hn_eq : n = 2 * m + 1 := by omega
    have h0 := primePermutationCount_odd_eq_sq m
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simpa only [hn_eq, hdiv, hmod] using h0

lemma isSquare_primePermutationCount (n : ℕ) (hn : 0 < n) :
    IsSquare (primePermutationCount n) := by
  rw [primePermutationCount_eq_sq n hn, sq]
  exact ⟨_, rfl⟩

/-! ### Part 3: Unconditional obstruction at `n = 7` and small witnesses -/

lemma primePermutationCount_seven_eq_zero : primePermutationCount 7 = 0 := by
  rw [primePermutationCount_eq_sq 7 (by omega)]
  have hempty :
      IsEmpty {f : Fin (7 / 2) ≃ Fin (7 / 2) //
        ∀ i : Fin (7 / 2),
          Nat.Prime ((2 * i.val + 1 + 2 * (7 % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)} := by
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have hf0 : (f ⟨0, by decide⟩).val = 0 := by
      have h0 := hf ⟨0, by decide⟩
      have hlt : (f ⟨0, by decide⟩).val < 3 := (f ⟨0, by decide⟩).isLt
      have hcases : (f ⟨0, by decide⟩).val = 0 ∨ (f ⟨0, by decide⟩).val = 1 ∨
          (f ⟨0, by decide⟩).val = 2 := by omega
      rcases hcases with h | h | h
      · exact h
      · rw [h] at h0; exact absurd h0 (by decide)
      · rw [h] at h0; exact absurd h0 (by decide)
    have hf2 : (f ⟨2, by decide⟩).val = 0 := by
      have h2 := hf ⟨2, by decide⟩
      have hlt : (f ⟨2, by decide⟩).val < 3 := (f ⟨2, by decide⟩).isLt
      have hcases : (f ⟨2, by decide⟩).val = 0 ∨ (f ⟨2, by decide⟩).val = 1 ∨
          (f ⟨2, by decide⟩).val = 2 := by omega
      rcases hcases with h | h | h
      · exact h
      · rw [h] at h2; exact absurd h2 (by decide)
      · rw [h] at h2; exact absurd h2 (by decide)
    have heq : f ⟨0, by decide⟩ = f ⟨2, by decide⟩ := by ext; omega
    have h02 := f.injective heq
    have := congrArg Fin.val h02
    dsimp at this; omega
  rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
  norm_num

lemma primePermutationCount_ne_zero_of_matching {n : ℕ} (hn : 0 < n)
    (h : ∃ f : Fin (n / 2) ≃ Fin (n / 2),
      ∀ i : Fin (n / 2),
        Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)) :
    primePermutationCount n ≠ 0 := by
  rw [primePermutationCount_eq_sq n hn]
  rcases h with ⟨f, hf⟩
  have hpos : 0 < Nat.card {f : Fin (n / 2) ≃ Fin (n / 2) //
      ∀ i : Fin (n / 2),
        Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨f, hf⟩⟩, inferInstance⟩
  exact pow_ne_zero 2 (ne_of_gt hpos)

lemma conj2_small (n : ℕ) (hn : 0 < n) (hn8 : n ≤ 8) (hn7 : n ≠ 7) :
    primePermutationCount n ≠ 0 := by
  apply primePermutationCount_ne_zero_of_matching hn
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  · exact ⟨Equiv.refl _, by decide⟩
  · exact ⟨Equiv.refl _, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.refl _, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩

lemma conj3_small (n : ℕ) (hn : 0 < n) (hn6 : n ≤ 6) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      Nat.Prime ((i.val + 1) ^ 2 + (i.val + 1) * ((σ i).val + 1) + ((σ i).val + 1) ^ 2) := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Equiv.refl _, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), by decide⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 3 4), by decide⟩
  · exact ⟨(Equiv.swap 0 5).trans ((Equiv.swap 1 2).trans (Equiv.swap 3 4)), by decide⟩

/-! ### Part 4: Assembly of `OMA.S_oeis_a321610.main` from `H1` and `H2` -/

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321610.main := by
  intro h1 h2 n hn
  refine ⟨isSquare_primePermutationCount n hn, ?_, ?_⟩
  · constructor
    · intro h0
      by_contra hn7
      by_cases hn9 : 9 ≤ n
      · exact primePermutationCount_ne_zero_of_matching hn (h1 n hn9) h0
      · exact conj2_small n hn (by omega) hn7 h0
    · intro hn7
      subst hn7
      exact primePermutationCount_seven_eq_zero
  · by_cases hn7 : 7 ≤ n
    · exact h2 n hn7
    · exact conj3_small n hn (by omega)

end OMA.R_oeis_a321610_R1
