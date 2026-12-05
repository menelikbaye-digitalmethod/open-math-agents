import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2

/-!
Use every residue that certifies the small-prime part of a window, for
every lift, at a fixed prime-power depth. H1 is an exact characterization.
If the window crosses the zero residue then the lifts p^b+r have
arbitrarily large demand and at most a+1 carries. Otherwise the window
demand is constant and the least residue already minimizes the supply.

H2 uses low digits to test the least residue. Count borrows when
subtracting the length and carries when doubling the residue. H3 is the
remaining joint existence problem at the fixed alignment depths used in
the earlier factorial-modulus construction. Its small-prime constraints are
finite tests, independent of the high digits of n.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R4

open Finset

/-- Exact certification of an entire residue class at one prime. -/
def H1 : Prop :=
  ∀ p a r L : ℕ, p.Prime → r<p^a →
    ((∀ n : ℕ, L≤n → n ≡ r [MOD p^a] →
       (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p) ↔
     L≤r ∧ (r.descFactorial L).factorization p ≤ r.centralBinom.factorization p)

/-- Finite borrow and carry counts evaluate the representative. -/
def H2 : Prop :=
  ∀ p a r L : ℕ, p.Prime → r<p^a → L≤r →
    ((r.descFactorial L).factorization p ≤ r.centralBinom.factorization p ↔
     L.factorial.factorization p + ((Icc 1 a).filter (fun j => r%p^j < L%p^j)).card ≤
       ((Icc 1 a).filter (fun j => p^j ≤ 2*(r%p^j))).card)

/-- The outstanding simultaneous small-residue and large-prime window. -/
def H3 : Prop :=
  ∀ k : ℕ, 5≤k → ∃ n : ℕ, k+1≤n ∧
    (∀ p : ℕ, p.Prime → p≤k+1 →
      let L := k+1
      let a := max (L.factorial.factorization p) (Nat.log p L+1)
      let r := n%p^a
      L≤r ∧ L.factorial.factorization p + ((Icc 1 a).filter (fun j => r%p^j<L%p^j)).card ≤
        ((Icc 1 a).filter (fun j => p^j≤2*(r%p^j))).card) ∧
    (∀ p : ℕ, p.Prime → k+1<p → ∀ i : ℕ, i≤k →
      (n-i).factorization p ≤
        ((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2.H2 := by
  intro universal digits joint k hk
  obtain ⟨n,valid,small,large⟩ := joint k hk
  refine ⟨n,valid,?_,large⟩
  intro p hp lim
  let L := k+1
  let a := max (L.factorial.factorization p) (Nat.log p L+1)
  let r := n%p^a
  have sr : r<p^a := Nat.mod_lt _ (pow_pos hp.pos _)
  obtain ⟨fits,test⟩ := small p hp lim
  have passed := (digits p a r L hp sr fits).mpr test
  have cong : n ≡ r [MOD p^a] := Nat.mod_modEq _ _ |>.symm
  have localBound := (universal p a r L hp sr).mpr ⟨fits,passed⟩ n valid cong
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.choose_pos valid).ne',Finsupp.add_apply] at localBound
  have kum := Nat.factorization_choose' (n:=n) (k:=n) hp (Nat.lt_succ_self _)
  change L.factorial.factorization p + (n.choose L).factorization p ≤ _
  convert localBound using 1
  simpa only [Nat.centralBinom,two_mul,Nat.succ_eq_add_one,Ico_add_one_right_eq_Icc] using kum.symm

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R4
