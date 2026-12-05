import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @carterleffen

/-!
# Compact discrepancy and capture by a stopped prefix

For each vector of bin multiplicities, the inverse estimate supplies a bounded list of
eligible rationals. The capture estimate holds for any such list. Each compact bad
word either lacks an aligned rational on its large primes or is covered by the capture
estimate. Each exceptional family receives half of the reciprocal-mass budget.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ k ε δ : ℝ, 3≤k → 0<ε → 0<δ →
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
  B^2*(∑ u∈A,(D u)⁻¹)≤δ

def H2 : Prop := ∀ k δ d C x₀ : ℝ, 3≤k → 0<δ → 0<d → d≤1/4 → 0≤C → 0<x₀ → ∀ N : ℕ,
 ∃ c x ρ : ℝ, 1≤c ∧ 0<x ∧ x ≤ min 1 x₀ ∧ 10<ρ ∧ ∀ K : ℝ, 0<K → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lo := fun i : ℕ => w*exp (i*δl); let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  let rep := fun p : ℕ => 1+((lab p:ℝ)+1)*δl/log w
  let gr := fun s : Finset ℕ => log Y/log w+2-1/100-∑ p∈s,rep p
  let J := fun i : ℕ => Nat.primesLE ⌊w*exp ((i+1)*δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  ∀ a : ℕ → ℕ,
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  let own := fun (i : ℕ) (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2) ∧ (1-d)*((J i).card:ℝ)≤((J i).filter (al r)).card
  let tg := fun (p : ℕ) (r : ℚ) => exp (w^((1:ℝ)/4)*log w)≤lo (lab p) ∧
    own (lab p) r ∧ (∀ r',own (lab p) r' → r≤r') ∧ al r p
  let S := fun u : Finset ℕ => u.Nonempty ∧ Even u.card ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*rep p) (rep p+2)+6*c*x≤gr (u.filter (p≤·))) ∧
    (∀ m∈u, (∀ q∈u,m≤q) → 2*K*(log w)^2≤rep m ∧ rep m≤2*ρ*K*(log w)^2 ∧
      206/100≤gr u/rep m ∧ gr u/rep m≤216/100) ∧
    (∃ p∈u, ∃ r : ℚ, tg p r ∧ (∀ q∈u,p<q → ∀ r',¬tg q r') ∧
      (u.filter (fun q => lab q=lab p)).card=1 ∧ ∀ q∈u,al r q)
  let E := T.filter fun u => ∀ p∈u, ¬S (u.filter (p≤·))
  ∀ V : Multiset ℕ → Finset ℚ, (∀ t,(V t).card≤N ∧ ∀ r∈V t,ht r) →
  let Qr := fun u : Finset ℕ => ∃ r∈V (u.val.map lab), ∀ p∈u,C<e p → al r p
  B^2*(∑ u∈E.filter (fun u => g u≤k ∧ Qr u),(D u)⁻¹)≤δ

lemma mass_split {α : Type*} [DecidableEq α] (T U V : Finset α)
    (f : α → ℝ) (hf : ∀ i,0≤f i) (B t : ℝ)
    (hU : B^2 * (∑ i∈U,f i) ≤ t/2) (hV : B^2 * (∑ i∈V,f i) ≤ t/2)
    (hT : T ⊆ U ∪ V) : B^2 * (∑ i∈T,f i) ≤ t := by
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=f) hT (fun i _ _ => hf i)
  have h₂ : (∑ i∈U∪V,f i)+(∑ i∈U∩V,f i)=(∑ i∈U,f i)+(∑ i∈V,f i) := sum_union_inter
  have h₃ := sum_nonneg (s:=U∩V) (fun i _ => hf i)
  have h := mul_le_mul_of_nonneg_left (show (∑ i∈T,f i) ≤ (∑ i∈U,f i) + (∑ i∈V,f i) by linarith) (sq_nonneg B)
  rw [mul_add] at h
  linarith

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro hi hc k ε δ d hk hε hδ hd hd'
  have hd2 : 0 < δ/2 := by positivity
  obtain ⟨C,hC,N,x₀,hx₀,hI⟩ := hi k ε (δ/2) hk hε hd2
  obtain ⟨c,x,ρ,hc,hx,hx',hρ,hCap⟩ := hc k (δ/2) d C x₀ hk hd2 hd hd' hC hx₀ N
  refine ⟨c,C,x,ρ,hc,hC,hx,hx'.trans (min_le_left _ _),hρ,?_⟩
  intro K hK
  filter_upwards [hI x hx (hx'.trans (min_le_right _ _)),hCap K hK] with z hi hv
  dsimp only
  intro a
  obtain ⟨V,hV,hU⟩ := hi a
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let μ := Y*(∏ p∈Q,(1-(p:ℝ)⁻¹)); let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lo := fun i : ℕ => w*exp (i*δl); let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  let rep := fun p : ℕ => 1+((lab p:ℝ)+1)*δl/log w
  let gr := fun s : Finset ℕ => log Y/log w+2-1/100-∑ p∈s,rep p
  let J := fun i : ℕ => Nat.primesLE ⌊w*exp ((i+1)*δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let own := fun (i : ℕ) (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2) ∧
    (1-d)*((J i).card:ℝ)≤((J i).filter (al r)).card
  let tg := fun (p : ℕ) (r : ℚ) => exp (w^((1:ℝ)/4)*log w)≤lo (lab p) ∧
    own (lab p) r ∧ (∀ r',own (lab p) r' → r≤r') ∧ al r p
  let S := fun u : Finset ℕ => u.Nonempty ∧ Even u.card ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*rep p) (rep p+2)+6*c*x≤gr (u.filter (p≤·))) ∧
    (∀ m∈u, (∀ q∈u,m≤q) → 2*K*(log w)^2≤rep m ∧ rep m≤2*ρ*K*(log w)^2 ∧
      206/100≤gr u/rep m ∧ gr u/rep m≤216/100) ∧
    (∃ p∈u, ∃ r : ℚ, tg p r ∧ (∀ q∈u,p<q → ∀ r',¬tg q r') ∧
      (u.filter (fun q => lab q=lab p)).card=1 ∧ ∀ q∈u,al r q)
  let E := T.filter fun u => ∀ p∈u, ¬S (u.filter (p≤·))
  let err := fun u : Finset ℕ => ε < |(((Icc 1 Y).filter fun n =>
    (∀ p∈u,n≡a p [MOD p]) ∧ ∀ p∈Q,¬n≡a p [MOD p]).card:ℝ)/(μ/D u)-1|
  let W := fun u : Finset ℕ => ∃ r∈V (u.val.map lab),∀ p∈u,C<e p → al r p
  have hU' : B^2 * (∑ i∈T.filter (fun i => ¬W i ∧ g i≤k ∧ err i),(D i)⁻¹) ≤ δ/2 := hU
  have hL : B^2 * (∑ i∈E.filter (fun i => g i≤k ∧ W i),(D i)⁻¹) ≤ δ/2 := hv a V hV
  change B^2 * (∑ i∈E.filter (fun i => g i≤k ∧ err i),(D i)⁻¹) ≤ δ
  refine mass_split _ _ _ (fun i => (D i)⁻¹) (fun i => by dsimp [D]; positivity) B δ hU' hL ?_
  intro u hu
  obtain ⟨hu,hg,he⟩ := mem_filter.mp hu
  by_cases hw : W u
  · exact mem_union_right _ (mem_filter.mpr ⟨hu,hg,hw⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hu).1,hw,hg,he⟩)
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
