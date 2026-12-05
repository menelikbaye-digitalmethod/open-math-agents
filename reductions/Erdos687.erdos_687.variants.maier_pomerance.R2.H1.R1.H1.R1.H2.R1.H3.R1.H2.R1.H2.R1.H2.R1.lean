import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @carterleffen

/-!
# Distinct-rational collisions and first-tag failure

In a search bin, two distinct admissible rationals can agree with the same residue only at primes dividing their cross-determinant. The prime number theorem makes this intersection small relative to the whole bin. The second hypothesis uses this local input in the weighted selection of the first tag.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ C x : ℝ, 0≤C → 0<x → x≤1 → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lo := fun i : ℕ => w*exp (i*δl)
  let J := fun i : ℕ => Nat.primesLE ⌊w*exp ((i+1)*δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  ∀ a : ℕ → ℕ,
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  ∀ i : ℕ, exp (w^((1:ℝ)/4)*log w)≤lo i → ∀ r s : ℚ, ht r → ht s → r≠s →
    w^2*(((J i).filter (fun p => al r p ∧ al s p)).card:ℝ)≤(J i).card

def H2 : Prop := ∀ k δ d C c x : ℝ, 3≤k → 0<δ → 0<d → d≤1/4 → 0≤C → 1≤c →
 0<x → x≤1 → 2*c*x≤1 → ∀ N : ℕ, ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lo := fun i : ℕ => w*exp (i*δl); let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  let J := fun i : ℕ => Nat.primesLE ⌊w*exp ((i+1)*δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  let search := fun p : ℕ => exp (w^((1:ℝ)/4)*log w)≤lo (lab p)
  let reg := fun u : Finset ℕ => (u.card:ℝ)≤c*log B ∧
    (∀ p∈u,Even (u.filter (p≤·)).card → max (2*e p) (e p+2)+20*c*x<g (u.filter (p≤·))) ∧
    ∀ p∈u,search p → (u.filter (fun q => lab q=lab p)).card=1
  ∀ a : ℕ → ℕ,
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  let own := fun (i : ℕ) (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2) ∧ (1-d)*((J i).card:ℝ)≤((J i).filter (al r)).card
  let tg := fun (p : ℕ) (r : ℚ) => search p ∧
    own (lab p) r ∧ (∀ r',own (lab p) r' → r≤r') ∧ al r p
  let tag := fun (u : Finset ℕ) (r : ℚ) => ∃ p∈u,tg p r ∧ ∀ q∈u,p<q → ∀ r',¬tg q r'
  ∀ V : Multiset ℕ → Finset ℚ, (∀ t,(V t).card≤N ∧ ∀ r∈V t,ht r) →
  let bad := fun u : Finset ℕ => ∃ r∈V (u.val.map lab),(∀ p∈u,C<e p → al r p) ∧ ¬tag u r
  (∀ i : ℕ, exp (w^((1:ℝ)/4)*log w)≤lo i → ∀ r s : ℚ, ht r → ht s → r≠s →
    w^2*(((J i).filter (fun p => al r p ∧ al s p)).card:ℝ)≤(J i).card) →
  B^2*(∑ u∈T.filter (fun u => g u≤k ∧ reg u ∧ bad u),(D u)⁻¹)≤δ

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro collide rates k δ d C c x hk hd hη hη' hC hc hx hx1 hcx N
  filter_upwards [collide C x hC hx hx1,rates k δ d C c x hk hd hη hη' hC hc hx hx1 hcx N]
    with z hp htag
  dsimp only
  intro a V hV
  exact htag a V hV (hp a)
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
