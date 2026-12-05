import OMAReductions.R_Erdos723_erdos_723_R1
import Mathlib

/-!
Reduction R1 of Erdos723.erdos_723.R1.H3 (collision-free orthogonal arrays of order n ≥ 12):
1. Eliminates all prime powers (13, 16, 17, 19, 23) and Bruck-Ryser two-square exclusions
   (14, 21, 22) below 24, showing n ∈ {12, 15, 18, 20} ∨ 24 ≤ n.
2. Proves that any collision-free array A : Fin (n ^ 2) → Fin (n - 1) → Fin n induces a
   bijection Fin (n ^ 2) ≃ Fin n × Fin n from its first two columns, turning the remaining
   n - 3 columns into n - 3 mutually orthogonal Latin squares of order n, and normalizes
   every square's top row to the identity permutation via symbol relabeling.
3. Splits the surviving non-prime-power orders into four disjoint regimes H1..H4:
   order 12 (9 normalized MOLS), order 15 (12 normalized MOLS), order 18 (15 normalized MOLS),
   and surviving orders n = 20 ∨ 24 ≤ n.
-/

section
namespace E723MOLS
open Finset

private def IsNormalizedMOLS (n m : ℕ) (hn : 0 < n) (L : Fin m → Fin n → Fin n → Fin n) : Prop :=
  (∀ k c, L k ⟨0, hn⟩ c = c) ∧
  (∀ k r, Function.Injective (L k r)) ∧
  (∀ k c, Function.Injective (fun r => L k r c)) ∧
  (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin n × Fin n => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

theorem mols_of_collision_free {n : ℕ} (hn3 : 3 ≤ n)
    (A : Fin (n ^ 2) → Fin (n - 1) → Fin n)
    (hno : ∀ x y i j, i ≠ j → A x i = A y i → A x j = A y j → x = y) :
    ∃ L : Fin (n - 3) → Fin n → Fin n → Fin n, IsNormalizedMOLS n (n - 3) (by omega) L := by
  classical
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, i1] at this
    omega
  let coord : Fin (n ^ 2) → Fin n × Fin n := fun x => (A x i0, A x i1)
  have coord_inj : Function.Injective coord := by
    intro x y hxy
    exact hno x y i0 i1 hi01 (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  have coord_bij : Function.Bijective coord :=
    (Fintype.bijective_iff_injective_and_card coord).mpr ⟨coord_inj, by simp [pow_two]⟩
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := Equiv.ofBijective coord coord_bij
  have he_i0 (r c : Fin n) : A (e.symm (r, c)) i0 = r := by
    have h := e.apply_symm_apply (r, c)
    exact congrArg Prod.fst h
  have he_i1 (r c : Fin n) : A (e.symm (r, c)) i1 = c := by
    have h := e.apply_symm_apply (r, c)
    exact congrArg Prod.snd h
  let ik (k : Fin (n - 3)) : Fin (n - 1) := ⟨k.val + 2, by omega⟩
  let S (k : Fin (n - 3)) (r c : Fin n) : Fin n := A (e.symm (r, c)) (ik k)
  have row_inj (k : Fin (n - 3)) (r : Fin n) : Function.Injective (S k r) := by
    intro c₁ c₂ hS
    have hik0 : i0 ≠ ik k := by
      intro h
      have := congrArg Fin.val h
      dsimp [i0, ik] at this
      omega
    have hxy := hno (e.symm (r, c₁)) (e.symm (r, c₂)) i0 (ik k) hik0
      (by rw [he_i0, he_i0]) hS
    have hpair : (r, c₁) = (r, c₂) := by
      calc (r, c₁) = e (e.symm (r, c₁)) := (e.apply_symm_apply _).symm
        _ = e (e.symm (r, c₂)) := congrArg e hxy
        _ = (r, c₂) := e.apply_symm_apply _
    exact congrArg Prod.snd hpair
  have col_inj (k : Fin (n - 3)) (c : Fin n) : Function.Injective (fun r => S k r c) := by
    intro r₁ r₂ hS
    have hik1 : i1 ≠ ik k := by
      intro h
      have := congrArg Fin.val h
      dsimp [i1, ik] at this
      omega
    have hxy := hno (e.symm (r₁, c)) (e.symm (r₂, c)) i1 (ik k) hik1
      (by rw [he_i1, he_i1]) hS
    have hpair : (r₁, c) = (r₂, c) := by
      calc (r₁, c) = e (e.symm (r₁, c)) := (e.apply_symm_apply _).symm
        _ = e (e.symm (r₂, c)) := congrArg e hxy
        _ = (r₂, c) := e.apply_symm_apply _
    exact congrArg Prod.fst hpair
  have orth (k₁ k₂ : Fin (n - 3)) (hk : k₁ ≠ k₂) :
      Function.Injective (fun p : Fin n × Fin n => (S k₁ p.1 p.2, S k₂ p.1 p.2)) := by
    intro p q hpq
    have hik : ik k₁ ≠ ik k₂ := by
      intro h
      apply hk
      ext
      have := congrArg Fin.val h
      dsimp [ik] at this
      omega
    have hxy := hno (e.symm p) (e.symm q) (ik k₁) (ik k₂) hik
      (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)
    calc p = e (e.symm p) := (e.apply_symm_apply _).symm
      _ = e (e.symm q) := congrArg e hxy
      _ = q := e.apply_symm_apply _
  let z0 : Fin n := ⟨0, by omega⟩
  let perm0 (k : Fin (n - 3)) : Fin n ≃ Fin n :=
    Equiv.ofBijective (S k z0)
      ((Fintype.bijective_iff_injective_and_card (S k z0)).mpr ⟨row_inj k z0, rfl⟩)
  refine ⟨fun k r c => (perm0 k).symm (S k r c), ?_, ?_, ?_, ?_⟩
  · intro k c
    exact (perm0 k).symm_apply_apply c
  · intro k r
    exact (perm0 k).symm.injective.comp (row_inj k r)
  · intro k c
    exact (perm0 k).symm.injective.comp (col_inj k c)
  · intro k₁ k₂ hk p q hpq
    have h1 : S k₁ p.1 p.2 = S k₁ q.1 q.2 :=
      (perm0 k₁).symm.injective (congrArg Prod.fst hpq)
    have h2 : S k₂ p.1 p.2 = S k₂ q.1 q.2 :=
      (perm0 k₂).symm.injective (congrArg Prod.snd hpq)
    exact orth k₁ k₂ hk (Prod.ext h1 h2)

private lemma not_two_sq_14 : ¬ ∃ a b : ℕ, 14 = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, h⟩
  have ha : a < 4 := by nlinarith
  have hb : b < 4 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

private lemma not_two_sq_21 : ¬ ∃ a b : ℕ, 21 = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, h⟩
  have ha : a < 5 := by nlinarith
  have hb : b < 5 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

private lemma not_two_sq_22 : ¬ ∃ a b : ℕ, 22 = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, h⟩
  have ha : a < 5 := by nlinarith
  have hb : b < 5 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

theorem surviving_orders {n : ℕ} (hn12 : 12 ≤ n) (hnpp : ¬ IsPrimePow n)
    (hbr : n % 4 = 1 ∨ n % 4 = 2 → ∃ a b : ℕ, n = a ^ 2 + b ^ 2) :
    n = 12 ∨ n = 15 ∨ n = 18 ∨ (n = 20 ∨ 24 ≤ n) := by
  by_cases hn24 : 24 ≤ n
  · exact Or.inr (Or.inr (Or.inr (Or.inr hn24)))
  · interval_cases n
    · exact Or.inl rfl
    · exact absurd (by decide : Nat.Prime 13).isPrimePow hnpp
    · exact absurd (hbr (Or.inr rfl)) not_two_sq_14
    · exact Or.inr (Or.inl rfl)
    · exact absurd ((isPrimePow_nat_iff 16).mpr ⟨2, 4, Nat.prime_two, by decide, by decide⟩) hnpp
    · exact absurd (by decide : Nat.Prime 17).isPrimePow hnpp
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (by decide : Nat.Prime 19).isPrimePow hnpp
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd (hbr (Or.inl rfl)) not_two_sq_21
    · exact absurd (hbr (Or.inr rfl)) not_two_sq_22
    · exact absurd (by decide : Nat.Prime 23).isPrimePow hnpp

end E723MOLS
end

namespace OMA.R_Erdos723_erdos_723_R1_H3_R1

/-- Nonexistence of 9 top-row-normalized mutually orthogonal Latin squares of order 12. -/
def H1 : Prop :=
  ¬ ∃ L : Fin 9 → Fin 12 → Fin 12 → Fin 12,
    (∀ k c, L k 0 c = c) ∧
    (∀ k r, Function.Injective (L k r)) ∧
    (∀ k c, Function.Injective (fun r => L k r c)) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin 12 × Fin 12 => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

/-- Nonexistence of 12 top-row-normalized mutually orthogonal Latin squares of order 15. -/
def H2 : Prop :=
  ¬ ∃ L : Fin 12 → Fin 15 → Fin 15 → Fin 15,
    (∀ k c, L k 0 c = c) ∧
    (∀ k r, Function.Injective (L k r)) ∧
    (∀ k c, Function.Injective (fun r => L k r c)) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin 15 × Fin 15 => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

/-- Nonexistence of 15 top-row-normalized mutually orthogonal Latin squares of order 18. -/
def H3 : Prop :=
  ¬ ∃ L : Fin 15 → Fin 18 → Fin 18 → Fin 18,
    (∀ k c, L k 0 c = c) ∧
    (∀ k r, Function.Injective (L k r)) ∧
    (∀ k c, Function.Injective (fun r => L k r c)) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin 18 × Fin 18 => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

/-- Nonexistence of (n - 3) top-row-normalized MOLS for surviving orders `n = 20 ∨ 24 ≤ n`. -/
def H4 : Prop :=
  ∀ n : ℕ, (n = 20 ∨ 24 ≤ n) → ¬ IsPrimePow n →
    (n % 4 = 1 ∨ n % 4 = 2 → ∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ h0 : 0 < n,
    ¬ ∃ L : Fin (n - 3) → Fin n → Fin n → Fin n,
      (∀ k c, L k ⟨0, h0⟩ c = c) ∧
      (∀ k r, Function.Injective (L k r)) ∧
      (∀ k c, Function.Injective (fun r => L k r c)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin n × Fin n => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_R1.H3 := by
  intro h12 h15 h18 h20 n hn12 hnpp hbr A
  by_contra hcol
  have hno : ∀ x y i j, i ≠ j → A x i = A y i → A x j = A y j → x = y := by
    intro x y i j hij hi hj
    by_contra hxy
    exact hcol ⟨x, y, i, j, hxy, hij, hi, hj⟩
  rcases E723MOLS.surviving_orders hn12 hnpp hbr with rfl | rfl | rfl | hlarge
  · obtain ⟨L, htop, hrow, hcol', horth⟩ := E723MOLS.mols_of_collision_free (by decide) A hno
    exact h12 ⟨L, htop, hrow, hcol', horth⟩
  · obtain ⟨L, htop, hrow, hcol', horth⟩ := E723MOLS.mols_of_collision_free (by decide) A hno
    exact h15 ⟨L, htop, hrow, hcol', horth⟩
  · obtain ⟨L, htop, hrow, hcol', horth⟩ := E723MOLS.mols_of_collision_free (by decide) A hno
    exact h18 ⟨L, htop, hrow, hcol', horth⟩
  · obtain ⟨L, htop, hrow, hcol', horth⟩ := E723MOLS.mols_of_collision_free (by omega) A hno
    exact h20 n hlarge hnpp hbr (by omega) ⟨L, htop, hrow, hcol', horth⟩

end OMA.R_Erdos723_erdos_723_R1_H3_R1
