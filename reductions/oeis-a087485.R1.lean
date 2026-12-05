import OMAStatements.S_oeis_a087485

/-! Search for an odd deficient core with two new prime factors by factoring a
single explicit integer. All products and differences in the certificate are
over the integers. -/

namespace OMA.R_oeis_a087485_R1

open OMA.S_oeis_a087485

/-- Multiplicativity of the divisor sum converts deficiency six into a
factor-pair equation at any coprime core and two distinct new primes. -/
def H1 : Prop := ∀ x p q : ℕ, p.Prime → q.Prime → p≠q →
  x.Coprime p → x.Coprime q →
  let D := 2*(x:ℤ)-sigma x
  0<D →
  (2*(x*p*q)=sigma (x*p*q)+6 ↔
    (D*p-sigma x)*(D*q-sigma x) = 2*(x:ℤ)*sigma x+6*D)

/-- Find a positive factor pair of the explicit integer associated with
an odd core. Adding its divisor sum to either factor and dividing by the
deficiency must recover distinct new primes, both bigger than five. -/
def H2 : Prop := ∃ x p q : ℕ, ∃ u v : ℤ,
  let D := 2*(x:ℤ)-sigma x
  0<x ∧ Odd x ∧ x.Coprime 5 ∧ 0<D ∧
  5<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ x.Coprime p ∧ x.Coprime q ∧
  0<u ∧ 0<v ∧ u*v=2*(x:ℤ)*sigma x+6*D ∧
  u+sigma x=D*p ∧ v+sigma x=D*q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087485.main := by
  rintro test ⟨x,p,q,u,v,hx,odd,cop,hd,hp,hq,pp,pq,cp,cq,_,_,mul,cu,cv⟩
  have op := pp.odd_of_ne_two (by omega)
  have oq := pq.odd_of_ne_two (by omega)
  have five (z : ℕ) (h : z.Prime) (gt : 5<z) : z.Coprime 5 :=
    h.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0<5) d; omega)
  refine ⟨x*p*q,?_,(odd.mul op).mul oq,?_,(cop.mul_left (five p pp hp)).mul_left (five q pq (by omega))⟩
  · have a := Nat.mul_le_mul hx (Nat.le_refl p)
    have b := Nat.mul_le_mul (show 1≤x*p by nlinarith) (Nat.le_refl q)
    nlinarith [Nat.mul_le_mul (show 2≤x*p by nlinarith) (show 6≤q by omega)]
  · apply (test x p q pp pq hq.ne cp cq hd).mpr
    rw [← cu,← cv]; simpa using mul

end OMA.R_oeis_a087485_R1
