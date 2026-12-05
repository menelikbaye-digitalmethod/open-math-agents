import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! # Arithmetic inputs and exponential occupation for moving even nodes -/

-- Credit: @carterleffen

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∃ c A W : ℝ,0<c ∧ 0<A ∧ 1<W ∧ ∀ w : ℝ,W≤w → ∀ u v : ℝ,1/2≤u → u≤v → ∀ l h : Bool,
    |(∑ p∈Nat.primesLE ⌊w^v⌋₊,let t:=log p/log w

      if (if l then u≤t else u<t) ∧ (if h then t≤v else t<v) then (p:ℝ)⁻¹ else 0)-(log v-log u)|
      ≤ A*exp (-c*sqrt (u*log w))

def H2 : Prop := ∃ c A X : ℝ,0<c ∧ 0<A ∧ 2≤X ∧ ∀ x : ℝ,X≤x →
    |(∏ p∈(Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,(1-(1:ℝ)/p))/(exp (-eulerMascheroniConstant)/log x)-1|
      ≤ A*exp (-c*sqrt (log x))

def H3 : Prop := (∃ c A W : ℝ,0<c ∧ 0<A ∧ 1<W ∧ ∀ w : ℝ,W≤w → ∀ u v : ℝ,1/2≤u → u≤v → ∀ l h : Bool,
    |(∑ p∈Nat.primesLE ⌊w^v⌋₊,let t:=log p/log w

      if (if l then u≤t else u<t) ∧ (if h then t≤v else t<v) then (p:ℝ)⁻¹ else 0)-(log v-log u)|
      ≤ A*exp (-c*sqrt (u*log w))) →
  ∀ c : ℝ,0<c → ∃ A W N : ℝ,0<A ∧ ∀ w z r : ℝ,W≤w →
    let B:=log z/log w
    N≤B → log B≤2*log w → (199/100)*B≤r → r≤(23/10)*B →
    let e:=fun p : ℕ => log p/log w
    let P:=(Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let F:=P.powerset.filter fun s => ∀ p∈s,let t:=s.filter (p ≤ ·)
      Even t.card → max (2*e p) (e p+2)≤r-∑ q∈t,e q
    0<z → B^2*(∑ s∈F,(∏ p∈s,(p:ℝ)⁻¹)*exp (-c*(r-∑ q∈s,e q)))≤A

def H4 : Prop := (∃ c A W : ℝ,0<c ∧ 0<A ∧ 1<W ∧ ∀ w : ℝ,W≤w → ∀ u v : ℝ,1/2≤u → u≤v → ∀ l h : Bool,
    |(∑ p∈Nat.primesLE ⌊w^v⌋₊,let t:=log p/log w

      if (if l then u≤t else u<t) ∧ (if h then t≤v else t<v) then (p:ℝ)⁻¹ else 0)-(log v-log u)|
      ≤ A*exp (-c*sqrt (u*log w))) →
  (∃ c A X : ℝ,0<c ∧ 0<A ∧ 2≤X ∧ ∀ x : ℝ,X≤x →
    |(∏ p∈(Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,(1-(1:ℝ)/p))/(exp (-eulerMascheroniConstant)/log x)-1|
      ≤ A*exp (-c*sqrt (log x))) →
  (∀ c : ℝ,0<c → ∃ A W N : ℝ,0<A ∧ ∀ w z r : ℝ,W≤w →
    let B:=log z/log w
    N≤B → log B≤2*log w → (199/100)*B≤r → r≤(23/10)*B →
    let e:=fun p : ℕ => log p/log w
    let P:=(Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let F:=P.powerset.filter fun s => ∀ p∈s,let t:=s.filter (p ≤ ·)
      Even t.card → max (2*e p) (e p+2)≤r-∑ q∈t,e q
    0<z → B^2*(∑ s∈F,(∏ p∈s,(p:ℝ)⁻¹)*exp (-c*(r-∑ q∈s,e q)))≤A) →
  ∀ K b : ℝ, 0<K → 1<b → ∀ᶠ z : ℝ in atTop,
  let L := log z; let w := L/(log L)^2
  let P := (Icc (⌊w⌋₊+1) ⌊z⌋₊).filter Nat.Prime
  let Q := (range (⌊w⌋₊+1)).filter Nat.Prime
  let v := fun S : Finset ℕ => ∏ p∈S,(1-(p:ℝ)⁻¹)
  let e := fun p : ℕ => log p/log w
  ∀ m∈P, exp (K*(log w)^3) ≤ m → (m:ℝ) ≤ exp (b*K*(log w)^3) →
  ∀ r : ℝ, 2 ≤ r/e m → r/e m ≤ 11/5 →
    let U := (P.filter (· < m)).powerset.filter fun s => ∀ p∈s,
      let A := s.filter (p ≤ ·)
      Even A.card → max (2*e p) (e p+2) ≤ r-∑ q∈A,e q
    v Q*(∑ s∈U,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤
      (2*exp eulerMascheroniConstant*log (r/e m-1)/(r/e m)+1/500)*v (Nat.primesLE m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h q o t
  exact t h q (o h)

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
