import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! # Boundary mass, moving local approximation, and the last prime -/

-- Credit: @carterleffen

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := (∃ c A W : ℝ,0<c ∧ 0<A ∧ 1<W ∧ ∀ w : ℝ,W≤w → ∀ u v : ℝ,1/2≤u → u≤v → ∀ l h : Bool,
    |(∑ p∈Nat.primesLE ⌊w^v⌋₊,let t:=log p/log w

      if (if l then u≤t else u<t) ∧ (if h then t≤v else t<v) then (p:ℝ)⁻¹ else 0)-(log v-log u)|
      ≤ A*exp (-c*sqrt (u*log w))) →
  (∀ c : ℝ,0<c → ∃ A W N : ℝ,0<A ∧ ∀ w z r : ℝ,W≤w →
    let B:=log z/log w
    N≤B → log B≤2*log w → (199/100)*B≤r → r≤(23/10)*B →
    let e:=fun p : ℕ => log p/log w
    let P:=(Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let F:=P.powerset.filter fun s => ∀ p∈s,let t:=s.filter (p ≤ ·)
      Even t.card → max (2*e p) (e p+2)≤r-∑ q∈t,e q
    0<z → B^2*(∑ s∈F,(∏ p∈s,(p:ℝ)⁻¹)*exp (-c*(r-∑ q∈s,e q)))≤A) →
  ∃ C N W : ℝ,0<C ∧ ∀ w b r : ℝ,∀ h : Bool,W≤w → N≤b → log b≤log w →
    199/100*b≤r → r≤23/10*b →
    let e:=fun p : ℕ => log p/log w
    let P:=(Nat.primesLE ⌊w^b⌋₊).filter fun p : ℕ => w^2<(p:ℝ) ∧ (h=true ∨ (p:ℝ)<w^b)
    let L:=(Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime
    let F (P : Finset ℕ) (i : Bool) (v : ℝ):=P.powerset.filter fun s => ∀ p∈s,let t:=s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2)≤v-∑ q∈t,e q
    let a:=fun s : Finset ℕ => (-1:ℝ)^s.card/(∏p∈s,(p:ℝ))
    let d (c u : ℝ):=Nat.rec (motive:=fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1+c*∫t in (1:ℝ)..max 1 v,g (t-1)/max 1 t) ⌈u⌉₊ u
    let f (i : Bool) (s : ℝ):=exp eulerMascheroniConstant/s*
      (if i then d 1 (s-1)+d (-1) (s-1) else if s≤2 then 0 else d 1 (s-1)-d (-1) (s-1))
    |∑u∈F P false r,a u*(let t:=r-∑q∈u,e q; let i:=decide (Odd u.card)
      (∑v∈F L i t,a v)-(∏p∈L,(1-(p:ℝ)⁻¹))*f i (t/2))| ≤ C/b^2

def H2 : Prop := (∃ c A W : ℝ,0<c ∧ 0<A ∧ 1<W ∧ ∀ w : ℝ,W≤w → ∀ u v : ℝ,1/2≤u → u≤v → ∀ l h : Bool,
    |(∑ p∈Nat.primesLE ⌊w^v⌋₊,let t:=log p/log w

      if (if l then u≤t else u<t) ∧ (if h then t≤v else t<v) then (p:ℝ)⁻¹ else 0)-(log v-log u)|
      ≤ A*exp (-c*sqrt (u*log w))) →
  (∃ c A X : ℝ,0<c ∧ 0<A ∧ 2≤X ∧ ∀ x : ℝ,X≤x →
    |(∏ p∈(Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,(1-(1:ℝ)/p))/(exp (-eulerMascheroniConstant)/log x)-1|
      ≤ A*exp (-c*sqrt (log x))) →
  (∃ C N W : ℝ,0<C ∧ ∀ w b r : ℝ,∀ h : Bool,W≤w → N≤b → log b≤log w →
    199/100*b≤r → r≤23/10*b →
    let e:=fun p : ℕ => log p/log w
    let P:=(Nat.primesLE ⌊w^b⌋₊).filter fun p : ℕ => w^2<(p:ℝ) ∧ (h=true ∨ (p:ℝ)<w^b)
    let L:=(Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime
    let F (P : Finset ℕ) (i : Bool) (v : ℝ):=P.powerset.filter fun s => ∀ p∈s,let t:=s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2)≤v-∑ q∈t,e q
    let a:=fun s : Finset ℕ => (-1:ℝ)^s.card/(∏p∈s,(p:ℝ))
    let d (c u : ℝ):=Nat.rec (motive:=fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1+c*∫t in (1:ℝ)..max 1 v,g (t-1)/max 1 t) ⌈u⌉₊ u
    let f (i : Bool) (s : ℝ):=exp eulerMascheroniConstant/s*
      (if i then d 1 (s-1)+d (-1) (s-1) else if s≤2 then 0 else d 1 (s-1)-d (-1) (s-1))
    |∑u∈F P false r,a u*(let t:=r-∑q∈u,e q; let i:=decide (Odd u.card)
      (∑v∈F L i t,a v)-(∏p∈L,(1-(p:ℝ)⁻¹))*f i (t/2))| ≤ C/b^2) →
  ∀ K η : ℝ, 0 < K → 0 < η → ∃ N W : ℝ, ∀ w : ℝ, W ≤ w →
    ∀ m : ℕ, m.Prime → let b := log m / log w
    N ≤ b → b ≤ K * (log w)^2 → ∀ r : ℝ, 2 ≤ r/b → r/b ≤ 11/5 →
    let P := (Nat.primesLE (m-1)).filter fun p : ℕ => w < (p:ℝ)
    let e := fun p : ℕ => log p / log w
    let F := P.powerset.filter fun s => ∀ p∈s, let t := s.filter (p ≤ ·)
      Even t.card → max (2*e p) (e p+2) ≤ r-∑ q∈t,e q
    (∑ s∈F,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤
      (2*exp eulerMascheroniConstant*log (r/b-1)/(r/b)+η)*(∏ p∈P,(1-(p:ℝ)⁻¹))

def H3 : Prop := (∀ K η : ℝ, 0 < K → 0 < η → ∃ N W : ℝ, ∀ w : ℝ, W ≤ w →
    ∀ m : ℕ, m.Prime → let b := log m / log w
    N ≤ b → b ≤ K * (log w)^2 → ∀ r : ℝ, 2 ≤ r/b → r/b ≤ 11/5 →
    let P := (Nat.primesLE (m-1)).filter fun p : ℕ => w < (p:ℝ)
    let e := fun p : ℕ => log p / log w
    let F := P.powerset.filter fun s => ∀ p∈s, let t := s.filter (p ≤ ·)
      Even t.card → max (2*e p) (e p+2) ≤ r-∑ q∈t,e q
    (∑ s∈F,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤
      (2*exp eulerMascheroniConstant*log (r/b-1)/(r/b)+η)*(∏ p∈P,(1-(p:ℝ)⁻¹))) →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h k t p v o
  exact t (k p v (h p o))

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
