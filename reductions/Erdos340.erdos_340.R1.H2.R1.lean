import OMAReductions.R_Erdos340_erdos_340_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Erdős 340. Reduce the growth of the greedy Sidon sequence to the
frequency of values attained by many oriented additive triples.
The first hypothesis is a finite polynomial estimate. The second asks
how often many distinct triples produce the same excluded value. -/
-- Credit: @Aranduil

namespace OMA.R_Erdos340_erdos_340_R1_H2_R1
open Finset

/-- The oriented certificates give an explicit cubic bound at every cutoff. -/
def H1 : Prop :=
  ∀ N : ℕ, let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
    6*N ≤ m^3 + 5*m

/-- Each ordered triple c<a≤b of prefix elements produces the forbidden
value a+b-c. At every sufficiently large cutoff there should be many
values with many such certificates. The integer parameter h measures
the number of certificates per value. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let T := Set.range greedySidon ∩ Set.Icc 1 N
    let A := ((Set.finite_Icc 1 N).subset (show T ⊆ Set.Icc 1 N from Set.inter_subset_right)).toFinset
    let B := (A ×ˢ A ×ˢ A).filter (fun t => t.1<t.2.1 ∧ t.2.1≤t.2.2)
    let values := fun x : ℕ => (B.filter (fun t => t.2.1+t.2.2-t.1=x)).card
    ∃ h : ℕ, A.card^(j-1) ≤ h^j ∧
      N^j ≤ A.card * (((Icc 1 (2*N)).filter (fun x => h ≤ values x)).card)^j

private lemma collision_budget (A : Finset ℕ) (N h : ℕ) :
    let B := (A ×ˢ A ×ˢ A).filter (fun t => t.1<t.2.1 ∧ t.2.1≤t.2.2)
    let values := fun x : ℕ => (B.filter (fun t => t.2.1+t.2.2-t.1=x)).card
    h * (((Icc 1 (2*N)).filter (fun x => h ≤ values x)).card) ≤ A.card^3 := by
  intro B values
  let W := (Icc 1 (2*N)).filter (fun x => h ≤ values x)
  have total : (∑ x ∈ W, values x) ≤ B.card := by
    change (∑ x ∈ W, (B.filter (fun t => t.2.1+t.2.2-t.1=x)).card) ≤ _
    rw [sum_card_fiberwise_eq_card_filter B W (fun t => t.2.1+t.2.2-t.1)]
    exact card_filter_le .. 
  have enough : h*W.card ≤ ∑ x ∈ W, values x := calc
    _ = ∑ _x ∈ W, h := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
  have b := Finset.card_filter_le (A ×ˢ A ×ˢ A) (fun t : ℕ × ℕ × ℕ => t.1<t.2.1 ∧ t.2.1≤t.2.2)
  change _ ≤ A.card^3
  exact (enough.trans total).trans (b.trans_eq (by simp [pow_succ,Nat.mul_assoc]))

private lemma count_bound {j N m h w : ℕ} (hj : 1≤j) (hm : 0 < m)
    (many : N^j ≤ m*w^j) (multiple : m^(j-1) ≤ h^j) (cap : h*w ≤ m^3) :
    N^j ≤ m^(2*j+2) := by
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hm (j-1))
  calc N^j*m^(j-1) ≤ (m*w^j)*h^j := Nat.mul_le_mul many multiple
       _ = m*(h*w)^j := by rw [mul_pow]; ring
       _ ≤ m*(m^3)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
       _ = m^(2*j+2)*m^(j-1) := by
         rw [←pow_add,←pow_mul,←pow_succ']
         congr 1
         omega

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_R1.H2 := by
  intro cubic collisions j
  by_cases small : j ≤ 2
  · refine ⟨1,1,le_rfl,?_⟩
    intro N hp
    let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
    have hc := cubic N
    change 6*N ≤ m^3+5*m at hc
    have mp : 0 < m := by
      by_contra! hz
      have z : m=0 := by omega
      rw [z] at hc
      simp at hc
      omega
    have p3 : m ≤ m^3 := by simpa using Nat.pow_le_pow_right mp (by decide : 1≤3)
    have cube : N ≤ m^3 := by omega
    change _ ≤ 1*m^(2*j+2)
    rw [Nat.one_mul]
    interval_cases j
    · simpa using (Nat.one_le_pow 2 m (by omega))
    · simpa using cube.trans (Nat.pow_le_pow_right mp (by decide : 3≤4))
    · simpa only [←Nat.pow_mul] using Nat.pow_le_pow_left cube 2
  obtain ⟨N₀,good⟩ := collisions j (by omega)
  refine ⟨1,max 1 N₀,le_rfl,?_⟩
  intro N hn
  let T := Set.range greedySidon ∩ Set.Icc 1 N
  have fin : T.Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  let A := fin.toFinset
  have card : A.card=T.ncard := (Set.ncard_eq_toFinset_card T fin).symm
  have hc := cubic N
  change 6*N ≤ T.ncard^3+5*T.ncard at hc
  have pos : 0 < A.card := by
    rw [card]
    by_contra! small
    rw [show T.ncard=0 by omega] at hc
    simp at hc
    omega
  obtain ⟨h,mul,qty⟩ := good N ((le_max_right ..).trans hn)
  have res := count_bound (by omega : 1 ≤ j) pos qty mul (collision_budget A N h)
  change N^j ≤ 1*T.ncard^(2*j+2)
  simpa only [Nat.one_mul,←card] using res

end OMA.R_Erdos340_erdos_340_R1_H2_R1