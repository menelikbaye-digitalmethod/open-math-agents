import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @carterleffen

/-!
# Inverse estimates within prime-bin multiplicity classes

The envelope bounds the total reciprocal mass of histories with gap at most one above the cutoff. On each multiplicity class, compare the unexplained mass to its share of this envelope. A separate error allowance covers exceptional histories.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ k : ℝ, 3≤k → ∃ C : ℝ, 0<C ∧ ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  B^2*(∑ u∈T.filter (fun u => g u≤k),(D u)⁻¹)≤C

def H2 : Prop := ∀ k ε δ τ : ℝ, 3≤k → 0<ε → 0<δ → 0<τ →
 ∃ C : ℝ, 0≤C ∧ ∃ N : ℕ, ∃ x₀ : ℝ, 0<x₀ ∧ ∀ x : ℝ, 0<x → x≤x₀ → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let μ := Y*(∏ p∈Q,(1-(p:ℝ)⁻¹)); let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  ∀ a : ℕ → ℕ,
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  ∃ V : Multiset ℕ → Finset ℚ, (∀ t,(V t).card≤N ∧ ∀ r∈V t,ht r) ∧
  let Qr := fun u : Finset ℕ => ∃ r∈V (u.val.map lab), ∀ p∈u,C<e p → al r p
  let A := T.filter fun u => ¬Qr u ∧ g u≤k ∧ ε < |(((Icc 1 Y).filter fun n =>
    (∀ p∈u,n≡a p [MOD p]) ∧ ∀ p∈Q,¬n≡a p [MOD p]).card:ℝ)/(μ/D u)-1|
  ∃ G ⊆ A, B^2*(∑ u∈A\G,(D u)⁻¹)≤δ ∧
   let Z := T.filter (fun u => g u≤k+1)
   ∀ t : Multiset ℕ, (∑ u∈G.filter (fun u => u.val.map lab=t),(D u)⁻¹) ≤
    τ*(∑ u∈Z.filter (fun u => u.val.map lab=t),(D u)⁻¹)

lemma add_fiber_errors {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F G U : Finset α) (hG : G ⊆ F) (j : α → β) (f : α → ℝ) (τ B δ c : ℝ)
    (hτ : 0≤τ) (hb : B^2*(∑ u∈U,f u)≤c) (hf : B^2*(∑ u∈F\G,f u)≤δ/2)
    (hn : ∀ i, (∑ u∈G.filter (fun u => j u=i),f u)≤τ*(∑ u∈U.filter (fun u => j u=i),f u))
    (hτc : τ*c≤δ/2) : B^2*(∑ u∈F,f u)≤δ := by
  let I := (G ∪ U).image j
  have hmapG : ∀ u∈G,j u∈I := fun u hu => mem_image_of_mem _ (mem_union_left _ hu)
  have hmapU : ∀ u∈U,j u∈I := fun u hu => mem_image_of_mem _ (mem_union_right _ hu)
  have hh := sum_le_sum (s:=I) (fun i _ => hn i)
  rw [←mul_sum, sum_fiberwise_of_maps_to hmapG, sum_fiberwise_of_maps_to hmapU] at hh
  have hscaled := mul_le_mul_of_nonneg_left hh (sq_nonneg B)
  rw [←mul_assoc, mul_comm (B^2) τ, mul_assoc] at hscaled
  have ht := (hscaled.trans (mul_le_mul_of_nonneg_left hb hτ)).trans hτc
  rw [←sum_sdiff hG,mul_add]
  linarith

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro bounded localBoxes k ε δ hk he hd
  obtain ⟨c,hc,hB⟩ := bounded (k+1) (by linarith)
  let τ := δ/(2*c)
  have ht : 0<τ := by dsimp [τ]; positivity
  obtain ⟨C,hC,N,x₀,hx₀,hV⟩ := localBoxes k ε (δ/2) τ hk he (by positivity) ht
  refine ⟨C,hC,N,x₀,hx₀,?_⟩
  intro x hx hx'
  filter_upwards [hV x hx hx',hB] with z hl hb
  dsimp only
  intro a
  obtain ⟨V,heights,G,hG,hex,hbox⟩ := hl a
  refine ⟨V,heights,?_⟩
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let μ := Y*(∏ p∈Q,(1-(p:ℝ)⁻¹)); let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let Qr := fun u : Finset ℕ => ∃ r∈V (u.val.map lab), ∀ p∈u,C<e p → al r p
  let A := T.filter fun u => ¬Qr u ∧ g u≤k ∧ ε < |(((Icc 1 Y).filter fun n =>
    (∀ p∈u,n≡a p [MOD p]) ∧ ∀ p∈Q,¬n≡a p [MOD p]).card:ℝ)/(μ/D u)-1|
  let U := T.filter (fun u => g u≤k+1)
  let j := fun u : Finset ℕ => u.val.map lab
  have hτc : τ*c≤δ/2 := by
    apply le_of_eq
    dsimp [τ]
    field_simp
  apply add_fiber_errors A G U hG j (fun u => (D u)⁻¹) τ B δ c ht.le hb hex _ hτc
  exact hbox
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
