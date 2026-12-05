import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @carterleffen

/-!
# Regular windows and aligned first tags

A compact history with a regular window contains every searchable prime in the window prefix. A correct first tag therefore persists in that prefix and yields the sentinel. Charge the remaining histories to the missing window or the wrong first tag.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ k δ C x₀ : ℝ, 3≤k → 0<δ → 0≤C → 0<x₀ →
 ∃ c x ρ : ℝ, 1≤c ∧ 0<x ∧ x ≤ min 1 x₀ ∧ 2*c*x≤1 ∧ 10<ρ ∧ ∀ K : ℝ, 0<K → ∀ᶠ z : ℝ in atTop,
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
  let search := fun p : ℕ => exp (w^((1:ℝ)/4)*log w)≤lo (lab p)
  let reg := fun u : Finset ℕ => (u.card:ℝ)≤c*log B ∧
    (∀ p∈u,Even (u.filter (p≤·)).card → max (2*e p) (e p+2)+20*c*x<g (u.filter (p≤·))) ∧
    ∀ p∈u,search p → (u.filter (fun q => lab q=lab p)).card=1
  let front := fun u : Finset ℕ => u.Nonempty ∧ Even u.card ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*rep p) (rep p+2)+6*c*x≤gr (u.filter (p≤·))) ∧
    (∀ m∈u, (∀ q∈u,m≤q) → 2*K*(log w)^2≤rep m ∧ rep m≤2*ρ*K*(log w)^2 ∧
      206/100≤gr u/rep m ∧ gr u/rep m≤216/100)
  let win := fun u : Finset ℕ => ∃ m∈u, let v := u.filter (m≤·)
    front v ∧ (∀ p∈v,C<e p) ∧ ∀ p∈u,search p → p∈v
  B^2*(∑ u∈T.filter (fun u => g u≤k ∧ ¬(reg u ∧ win u)),(D u)⁻¹)≤δ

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
  B^2*(∑ u∈T.filter (fun u => g u≤k ∧ reg u ∧ bad u),(D u)⁻¹)≤δ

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
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro window ownership k δ d C x₀ hk hd hη hη' hC hx₀ N
  have hd2 : 0 < δ/2 := by positivity
  obtain ⟨c,x,ρ,hc,hx,hx',hcx,hρ,hwin⟩ := window k (δ/2) C x₀ hk hd2 hC hx₀
  have htag := ownership k (δ/2) d C c x hk hd2 hη hη' hC hc hx (hx'.trans (min_le_left _ _)) hcx N
  refine ⟨c,x,ρ,hc,hx,hx',hρ,?_⟩
  intro K hK
  filter_upwards [hwin K hK,htag] with z hwin htag
  dsimp only
  intro a V hV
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
  let search := fun p : ℕ => exp (w^((1:ℝ)/4)*log w)≤lo (lab p)
  let reg := fun u : Finset ℕ => (u.card:ℝ)≤c*log B ∧
    (∀ p∈u,Even (u.filter (p≤·)).card → max (2*e p) (e p+2)+20*c*x<g (u.filter (p≤·))) ∧
    ∀ p∈u,search p → (u.filter (fun q => lab q=lab p)).card=1
  let front := fun u : Finset ℕ => u.Nonempty ∧ Even u.card ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*rep p) (rep p+2)+6*c*x≤gr (u.filter (p≤·))) ∧
    (∀ m∈u, (∀ q∈u,m≤q) → 2*K*(log w)^2≤rep m ∧ rep m≤2*ρ*K*(log w)^2 ∧
      206/100≤gr u/rep m ∧ gr u/rep m≤216/100)
  let win := fun u : Finset ℕ => ∃ m∈u, let v := u.filter (m≤·)
    front v ∧ (∀ p∈v,C<e p) ∧ ∀ p∈u,search p → p∈v
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  let own := fun (i : ℕ) (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2) ∧ (1-d)*((J i).card:ℝ)≤((J i).filter (al r)).card
  let tg := fun (p : ℕ) (r : ℚ) => search p ∧
    own (lab p) r ∧ (∀ r',own (lab p) r' → r≤r') ∧ al r p
  let tag := fun (u : Finset ℕ) (r : ℚ) => ∃ p∈u,tg p r ∧ ∀ q∈u,p<q → ∀ r',¬tg q r'
  let bad := fun u : Finset ℕ => ∃ r∈V (u.val.map lab),(∀ p∈u,C<e p → al r p) ∧ ¬tag u r
  let S := fun u : Finset ℕ => u.Nonempty ∧ Even u.card ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*rep p) (rep p+2)+6*c*x≤gr (u.filter (p≤·))) ∧
    (∀ m∈u, (∀ q∈u,m≤q) → 2*K*(log w)^2≤rep m ∧ rep m≤2*ρ*K*(log w)^2 ∧
      206/100≤gr u/rep m ∧ gr u/rep m≤216/100) ∧
    (∃ p∈u, ∃ r : ℚ, tg p r ∧ (∀ q∈u,p<q → ∀ r',¬tg q r') ∧
      (u.filter (fun q => lab q=lab p)).card=1 ∧ ∀ q∈u,al r q)
  let E := T.filter fun u => ∀ p∈u, ¬S (u.filter (p≤·))
  let Qr := fun u : Finset ℕ => ∃ r∈V (u.val.map lab), ∀ p∈u,C<e p → al r p
  let U := T.filter (fun u => g u≤k ∧ ¬(reg u ∧ win u))
  let A := T.filter (fun u => g u≤k ∧ reg u ∧ bad u)
  have hU : B^2*(∑ u∈U,(D u)⁻¹) ≤ δ/2 := hwin
  have hA : B^2*(∑ u∈A,(D u)⁻¹) ≤ δ/2 := htag a V hV
  change B^2*(∑ u∈E.filter (fun u => g u≤k ∧ Qr u),(D u)⁻¹)≤δ
  refine mass_split _ U A _ (fun i => by dsimp [D]; positivity) B δ hU hA ?_
  intro u hu
  obtain ⟨hu,hg,r,hr,hal⟩ := mem_filter.mp hu
  obtain ⟨hu,hno⟩ := mem_filter.mp hu
  by_cases hrw : reg u ∧ win u
  · refine mem_union_right _ (mem_filter.mpr ⟨hu,hg,hrw.1,r,hr,hal,?_⟩)
    rintro ⟨p,hp,htg,hbefore⟩
    obtain ⟨m,hm,hfront,hhi,hsearch⟩ := hrw.2
    let v := u.filter (m≤·)
    have hsub : v⊆u := filter_subset _ _
    have hpv : p∈v := hsearch p hp htg.1
    have hsingle := hrw.1.2.2 p hp htg.1
    have hcard : (v.filter (fun q => lab q=lab p)).card=1 := by
      have hle : (v.filter (fun q => lab q=lab p)).card≤1 := by
        rw [←hsingle]
        exact card_le_card (filter_subset_filter _ hsub)
      have hp' : p∈v.filter (fun q => lab q=lab p) := mem_filter.mpr ⟨hpv,rfl⟩
      have hn : 0 < (v.filter (fun q => lab q=lab p)).card := Finset.card_pos.mpr ⟨p,hp'⟩
      omega
    exact hno m hm ⟨hfront.1,hfront.2.1,hfront.2.2.1,hfront.2.2.2.1,hfront.2.2.2.2,
      p,hpv,r,htg,(fun q hq => hbefore q (hsub hq)),hcard,(fun q hq => hal q (hsub hq) (hhi q hq))⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hu,hg,hrw⟩)
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
