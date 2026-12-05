import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1
import Mathlib

/-! A four-factor descent for the even converse. One unconditional family
fails the ternary counts by four modulo eight. A second, unbounded family has
explicit triangles obtained from the squarefree part of 2p(2p-1)(2p+1).
For the remaining integers one can search the finitely many ordered
factorizations n=A B C D for two simultaneous diagonal quadratic equations.
The construction below gives an actual rational triangle from such a solution.
The parent split at 127 is due to @dogaozden. -/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2

def H1 : Prop := ∀ p : ℕ, p.Prime → p%8=5 →
  (2*((CongruentNumber.C (2*p)).ncard:ℤ)-(CongruentNumber.D (2*p)).ncard)%8=4

def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  ∃ n d : ℕ, 0<n ∧ 0<d ∧ d^2*n=2*p*(2*p-1)*(2*p+1) ∧ Squarefree n ∧
    p ∣ n ∧ n%8=(6*p)%8 ∧ CongruentNumber.congruentNumber n

def H3 : Prop := ∀ n : ℕ, 127≤n → Squarefree n → Even n →
  2*(CongruentNumber.C n).ncard=(CongruentNumber.D n).ncard →
  (∀ p : ℕ, p.Prime → p%8=5 → n≠2*p) →
  (∀ p d : ℕ, p.Prime → Odd p → 0<d → d^2*n≠2*p*(2*p-1)*(2*p+1)) →
  ∃ A B C D x y z w : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 0<w ∧ A*B*C*D=n ∧
    A*x^2=B*y^2+C*z^2 ∧ A*x^2+B*y^2=D*w^2

private theorem unique_squarefree_area {n m d e : ℕ} (hn : Squarefree n) (hm : Squarefree m)
    (hd : 0<d) (he : 0<e) (h : d^2*n=e^2*m) : n=m := by
  apply Nat.eq_of_factorization_eq hn.ne_zero hm.ne_zero
  intro p
  have h₁ := hn.natFactorization_le_one p
  have h₂ := hm.natFactorization_le_one p
  have hf := congrArg (fun v : ℕ ↦ v.factorization p) h
  change (d^2*n).factorization p=(e^2*m).factorization p at hf
  rw [Nat.factorization_mul (pow_ne_zero _ hd.ne') hn.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ he.ne') hm.ne_zero,
    Nat.factorization_pow, Nat.factorization_pow] at hf
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  omega

private theorem triangle_of_quadrics {n A B C D x y z w : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w) (hn : A*B*C*D=n)
    (hm : A*x^2=B*y^2+C*z^2) (hp : A*x^2+B*y^2=D*w^2) :
    CongruentNumber.congruentNumber n := by
  let m : ℚ := (A:ℚ)*x^2
  let k : ℚ := (B:ℚ)*y^2
  let t : ℚ := (x:ℚ)*y*z*w
  have ht : t≠0 := by dsimp [t]; positivity
  have hadd : m+k=(D:ℚ)*w^2 := by dsimp [m,k]; exact_mod_cast hp
  have hsub : m-k=(C:ℚ)*z^2 := by
    have h : m=k+(C:ℚ)*z^2 := by dsimp [m,k]; exact_mod_cast hm
    linarith
  have harea : (m^2-k^2)*m*k=(n:ℚ)*t^2 := by
    calc
      _ = (m-k)*(m+k)*m*k := by ring
      _ = _ := by rw [hsub,hadd,← hn]; dsimp [m,k,t]; push_cast; ring
  refine ⟨(m^2-k^2)/t,2*m*k/t,(m^2+k^2)/t,?_,?_⟩
  · field_simp
    ring
  · field_simp
    nlinarith only [harea]

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_even_converse_R1.H2 := by
  intro h1 h2 h3 n hbound hs he hc
  have hneg : ∀ p : ℕ, p.Prime → p%8=5 → n≠2*p := by
    intro p hp h8 hn
    subst n
    have := h1 p hp h8
    omega
  by_cases hfam : ∃ p d : ℕ, p.Prime ∧ Odd p ∧ 0<d ∧ d^2*n=2*p*(2*p-1)*(2*p+1)
  · obtain ⟨p,d,hp,ho,hd,heq⟩ := hfam
    obtain ⟨m,e,_,he',hprod,hsm,_,_,htri⟩ := h2 p hp ho
    rwa [unique_squarefree_area hs hsm hd he' (heq.trans hprod.symm)]
  · have hout : ∀ p d : ℕ, p.Prime → Odd p → 0<d → d^2*n≠2*p*(2*p-1)*(2*p+1) :=
      fun p d hp ho hd h ↦ hfam ⟨p,d,hp,ho,hd,h⟩
    obtain ⟨A,B,C,D,x,y,z,w,hx,hy,hz,hw,hN,hm,hp⟩ := h3 n hbound hs he hc hneg hout
    exact triangle_of_quadrics hx hy hz hw hN hm hp

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
