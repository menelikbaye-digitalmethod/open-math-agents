import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2

/-! Retain the parity checks of the incidence row space in the weight-19 support profile.
The profile and primitive-word definitions follow the public R1 reduction by @avivorly. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2

def H1 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    let word : (Fin 111 → ZMod 2) → Fin 112 → ZMod 2 := fun a =>
      Fin.cons (∑ l, a l) (fun p : Fin 111 => ∑ l, a l * (if incidence l p = true then 1 else 0))
    let wt := fun a => hammingNorm (fun p : Fin 111 => word a p.succ)
    ∀ a, wt a = 19 → (∀ b c, wt b < 19 → wt c < 19 → word a ≠ word b + word c) →
      ∃ S, profile S ∧ ∀ z : Fin 111 → ZMod 2,
        (∀ l, (∑ p, (if incidence l p = true then (1 : ZMod 2) else 0) * z p) = 0) →
        (∑ p ∈ S, z p) = 0

def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∀ z : Fin 111 → ZMod 2,
        (∀ l, (∑ p, (if incidence l p = true then (1 : ZMod 2) else 0) * z p) = 0) →
        (∑ p ∈ S, z p) = 0

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2.H4 := by
  intro support exclude I rows cols rp cp
  dsimp only
  rintro ⟨a, wt, prim⟩
  exact exclude I rows cols rp cp (support I rows cols rp cp a wt prim)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2
