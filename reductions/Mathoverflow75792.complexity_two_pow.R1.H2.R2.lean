import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1

/-! A saving at one power of two produces a linear saving at all large
exponents. At dyadic exponents compare the odd integers one below and one
above the power. Only a square-root tolerance and a cofinal subsequence
are needed. The first hypothesis is constructive via Fermat factorization. -/
namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2
open Mathoverflow75792

theorem repeat_reach {v a : ℕ} (h : Reachable v a) {q : ℕ} (hq : 0<q) :
    Reachable (v^q) (a*q) := by
  induction q with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simpa using h
    | succ t =>
      simpa only [pow_succ, Nat.mul_succ] using (ih (by omega)).mul h

/-- A single one saved at exponent n saves at least floor(m / n) ones
at every exponent m at least n. -/
theorem amplify {n a : ℕ} (hn : 0<n) (h : Reachable (2^n) a) (saving : a<2*n)
    (m : ℕ) (hm : n  ≤  m) :
    ∃ b, Reachable (2^m) b ∧ b+m / n ≤ 2*m := by
  let q := m / n
  let r := m % n
  have hq : 0<q := Nat.div_pos hm hn
  have eq : n*q+r=m := by simpa [q,r,Nat.add_comm] using Nat.mod_add_div m n
  have rep : Reachable (2^(n*q)) (a*q) := by simpa only [pow_mul] using repeat_reach h hq
  have bound : a*q+q  ≤  2*(n*q) := by
    have := Nat.mul_le_mul_right q (show a+1 ≤ 2*n by omega)
    simpa only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] using this
  by_cases hr : r=0
  · have e : n*q=m := by omega
    exact ⟨a*q,e ▸ rep,by change a*q+q ≤ 2*m; omega⟩
  · have tail : Reachable (2^r) (2*r) := Reachable.pow 2 r (by decide) (by omega)
    have both := rep.mul tail
    rw [←pow_add,eq] at both
    exact ⟨a*q+2*r,both,by change a*q+2*r+q ≤ 2*m; omega⟩


private theorem two_times_succ (t : ℕ) (ht : 3 ≤ t) : 2*(t+1) ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

/-- Construct the odd predecessor at every dyadic exponent with logarithmic overhead. -/
def H1 : Prop := ∀ j : ℕ, ∃ b, Reachable (2^(2^j)-1) b ∧ b ≤ 2*(2^j)+j

/-- Along some unbounded sequence of dyadic exponents, the two odd neighbors
cannot jointly save more than the square-root scale in their two separate expressions. -/
def H2 : Prop := ∀ B : ℕ, ∃ j>B, ∀ b c : ℕ,
  Reachable (2^(2^j)-1) b → Reachable (2^(2^j)+1) c → 4*(2^j) ≤ b+c+2^(j/2)

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1.H2 := by
  intro upper pair n hn a ha cheap
  obtain ⟨j,hj,hpair⟩ := pair (4*n+8)
  let m : ℕ := 2^j
  let t := j/2
  let s : ℕ := 2^t
  have ht : 3 ≤ t := by dsimp [t]; omega
  have hs : j+1 ≤ s := by
    have hh := two_times_succ t ht
    change 2*(j/2+1) ≤ s at hh
    omega
  have hts : t ≤ j-t := by dsimp [t]; omega
  have hns : 3*n ≤ 2^(j-t) := by
    have bnd := Nat.pow_le_pow_right (by decide : 0<2) hts
    change s ≤ 2^(j-t) at bnd
    omega
  have eq : m=s*2^(j-t) := by
    dsimp only [m,s]
    rw [←pow_add,show t+(j-t)=j by dsimp [t]; omega]
  have mul : (3*s)*n ≤ m := by
    rw [eq,show (3*s)*n=s*(3*n) by ring]
    exact Nat.mul_le_mul_left s hns
  have big : 3*s ≤ m/n := (Nat.le_div_iff_mul_le hn).mpr mul
  have nle : n ≤ m := by
    have := Nat.mul_le_mul_right n (show 1 ≤ 3*s by omega)
    omega
  obtain ⟨b,hb,save⟩ := amplify hn cheap ha m nle
  obtain ⟨c,hc,init⟩ := upper j
  have both := hpair c (b+1) hc (hb.add .one)
  change 4*m ≤ c+(b+1)+s at both
  change c ≤ 2*m+j at init
  omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2
