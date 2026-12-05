import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1

/-!
Credit: @epowell40. Balog and Wooley constructed smooth consecutive windows
on power-polynomial families. @sobrien032 formalized the aligned family in
the project's earlier reduction. Rescaling the parameter by R arranges R∣A.

This reduction uses a different property of those families. At a fixed odd
prime with a nonzero root, the higher digits are uniformly distributed in
every complete lifted parameter block. An interval estimate and union bound
control all primes up to 2^s at once. H1 states the resulting unconditional
estimate. H2 asks for enough candidates passing the remaining prime tests
to survive the explicitly bounded exceptional set.
-/

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-- At most one parameter in 2^s fails any of the indicated prime tests. -/
def H1 : Prop :=
  ∀ (k : ℕ), 17≤k → ∀ (A R : ℕ), 0<R → R∣A → ∀ S N s : ℕ,
    let q := 8*(s+1)
    (2^s)^(q*q)*(2^s)≤N →
    ∃ E : Finset ℕ, 2^s*E.card≤N ∧ ∀ t∈range N, t∉E →
      let X := A*(S+t)^R
      k+2≤X → (k+1).factorial^2∣X →
      ∀ i≤k, ∀ p : ℕ, p.Prime → k<p → p≤2^s → p∣(X-1)-i →
      let v := padicValNat p ((X-1)-i)
      let z := ((X-1)-i)/p^v
      v ≤ ((Ico 1 (Nat.log p z+2)).filter fun j => p≤2*(z/p^(j-1)%p)).card+
        (if p≤2*i then 1 else 0)

/-- Find a collection clearing the primes above the cutoff with a positive
margin over the exceptional count. The family and interval may depend on k. -/
def H2 : Prop :=
  ∀ (k : ℕ), 17≤k → ∃ (A R S N s : ℕ) (F : Finset ℕ),
    0<R ∧ R∣A ∧ k+1≤2^s ∧
    (2^s)^((8*(s+1))*(8*(s+1)))*(2^s)≤N ∧ N<2^s*F.card ∧
    ∀ t∈F, t∈range N ∧
      let X := A*(S+t)^R
      k+2≤X ∧ (k+1).factorial^2∣X ∧
      ∀ i≤k, ∀ p : ℕ, p.Prime → k<p → 2^s<p → p∣(X-1)-i →
      let v := padicValNat p ((X-1)-i)
      let z := ((X-1)-i)/p^v
      v ≤ ((Ico 1 (Nat.log p z+2)).filter fun j => p≤2*(z/p^(j-1)%p)).card+
        (if p≤2*i then 1 else 0)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro estimate select k hk
  obtain ⟨A,R,S,N,s,F,hr,aligned,_,size,many,collection⟩ := select k hk
  obtain ⟨E,few,medium⟩ := estimate k hk A R hr aligned S N s size
  have intact : ∃ t∈F, t∉E := by
    by_contra! all
    exact (not_lt_of_ge ((Nat.mul_le_mul_left (2^s) (card_le_card all)).trans few)) many
  obtain ⟨t,member,off⟩ := intact
  let X := A*(S+t)^R
  obtain ⟨inside,large,align,above⟩ := collection t member
  change k+2≤X at large
  change (k+1).factorial^2∣X at align
  have recover : X-1+1=X := by omega
  refine ⟨X-1,by omega,?_,?_,?_⟩
  · rw [recover]
    exact (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans align
  · intro p hp limit _
    rw [recover]
    have square : p^2∣X := (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (by omega : p≤k+1)) 2).trans align
    intro bad
    have dv := Nat.dvd_sub square bad
    have eq : X-(X-p)=p := by omega
    rw [eq] at dv
    have small := Nat.le_of_dvd hp.pos dv
    nlinarith [hp.two_le]
  · intro i hi p hp kp hit
    by_cases low : p≤2^s
    · exact medium t inside off large align i hi p hp kp low hit
    · exact above i hi p hp kp (by omega) hit

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
