import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! # Prime and continuous endpoint counts for compact radial occupation -/
-- Credit: @carterleffen

open Filter Finset Real MeasureTheory Set
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
    P 0 = Measure.dirac 0 → (∀ n, P (n+1) = (P n).conv μ) →
    (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k*r} ≠ 1) →
    MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
    (∫⁻ x, ENNReal.ofReal (exp (-(1*x))) ∂μ) < 1 →
    ((∀ H : ℝ → ℝ, Continuous H →
      (∑' k : ℤ, ⨆ x ∈ Set.Icc (k:ℝ) (k+1), ‖H x‖ₑ) ≠ ∞ →
      Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y-s) ∂P n)
        atTop (𝓝 ((∫ x, H x)/(∫ x, x ∂μ)))) ∧
     ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y+ell)) ≤ ENNReal.ofReal C)) → ∃ M : ℝ, 0<M ∧ M≤8 ∧ ∀ i : Bool,
  ∀ h : ℕ → Prop, h=(fun n : ℕ => decide (Odd n)=i) →
  let K:=exp eulerMascheroniConstant/M
  let ρ:=fun r : ℝ => if i then K*(max 0 (r-2))^2/2 else K*(max 0 r)*(max 0 (r/2-2))
  ∀ U R : ℝ → ℝ, Tendsto U atTop atTop → Tendsto (fun z => R z/U z) atTop (𝓝 2) →
   ∀ a b : ℝ, a≤b → Tendsto (fun z => ENNReal.ofReal ((U z)^2)*(∑' n : ℕ, if h n then
    volume {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U z) ∧
     (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R z-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
     (R z-∑ i,exp (y i))∈Set.Icc a b} else 0)) atTop (𝓝 (ENNReal.ofReal (∫ t in a..b,ρ t)))

def H2 : Prop :=
  ∃ c C W : ℝ, 0<c ∧ 0<C ∧ 1<W ∧ ∀ w≥W, ∀ u v : ℝ, 1/2≤u → u≤v → ∀ l r : Bool,
   |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊, let t:=log p/log w
     if (if l then u≤t else u<t) ∧ (if r then t≤v else t<v) then (p:ℝ)⁻¹ else 0)
     -(log v-log u)|≤C*exp (-c*sqrt (u*log w))

def H3 : Prop :=
  (∃ c C W : ℝ, 0<c ∧ 0<C ∧ 1<W ∧ ∀ w≥W, ∀ u v : ℝ, 1/2≤u → u≤v → ∀ l r : Bool,
   |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊, let t:=log p/log w
     if (if l then u≤t else u<t) ∧ (if r then t≤v else t<v) then (p:ℝ)⁻¹ else 0)
     -(log v-log u)|≤C*exp (-c*sqrt (u*log w))) →
  ∀ (h : ℕ → Prop) (ρ : ℝ → ℝ), Continuous ρ → (∀ x, 0≤ρ x) →
  (∀ U R : ℝ → ℝ, Tendsto U atTop atTop → Tendsto (fun z => R z/U z) atTop (𝓝 2) →
   ∀ a b : ℝ, a≤b → Tendsto (fun z => ENNReal.ofReal ((U z)^2)*(∑' n : ℕ, if h n then
    volume {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U z) ∧
     (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R z-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
     (R z-∑ i,exp (y i))∈Set.Icc a b} else 0)) atTop (𝓝 (ENNReal.ofReal (∫ t in a..b,ρ t)))) →
  ∀ (w : ℝ → ℝ) (Y : ℝ → ℕ), let B:=fun z => log z/log (w z)
  Tendsto w atTop atTop → Tendsto B atTop atTop → (∀ᶠ z in atTop,log (B z)≤2*log (w z)) →
  Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/B z) atTop (𝓝 2) →
  ∀ a b : ℝ, Tendsto (fun z => let e:=fun p : ℕ => log p/log (w z)
   let G:=fun s : Finset ℕ => log ((Y z:ℝ)/(∏ p ∈ s,(p:ℝ)))/log (w z)+2-1/100
   let P:=(Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
   let T:=P.powerset.filter fun s => ∀ p∈s, let t:=s.filter (p ≤ ·)
     Even t.card → max (2*e p) (e p+2) ≤ G t
   ENNReal.ofReal ((B z)^2)*(∑ s ∈ T.filter (fun s => h s.card ∧ G s∈Set.Icc a b),
     ∏ p ∈ s,ENNReal.ofReal ((p:ℝ)⁻¹))) atTop (𝓝 (ENNReal.ofReal (∫ t in a..b,ρ t)))

def H4 : Prop :=
  ∀ (M : ℝ) (w : ℝ → ℝ) (Y : ℝ → ℕ), 0<M →
  let B:=fun z => log z/log (w z)
  let g:=fun (z : ℝ) (s : Finset ℕ) => log ((Y z:ℝ)/(∏ p∈s,(p:ℝ)))/log (w z)+2-1/100
  let T:=fun z => ((Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime).powerset.filter fun s =>
    ∀ p : ℕ, p∈s → let t:=s.filter (p ≤ ·)
    Even t.card → max (2*(log p/log (w z))) (log p/log (w z)+2) ≤ g z t
  let K:=exp eulerMascheroniConstant/M
  Tendsto w atTop atTop → Tendsto B atTop atTop →
  Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/B z) atTop (𝓝 2) →
  (∀ (i : Bool) (a b : ℝ), a≤b → Tendsto (fun z => ENNReal.ofReal ((B z)^2)*
    (∑ s∈(T z).filter (fun s => decide (Odd s.card)=i ∧ g z s∈Set.Icc a b),
      ∏ p∈s,ENNReal.ofReal ((p:ℝ)⁻¹))) atTop (𝓝 (ENNReal.ofReal (∫ r in a..b,
        if i then K*(max 0 (r-2))^2/2 else K*(max 0 r)*(max 0 (r/2-2)))))) →
  ∀ v : Bool → ℝ → ℝ, (∀ i, ContinuousOn (v i) (Ici 2)) →
  (∃ N : ℝ, ∀ r≥N,∀ i,v i r=0) → Tendsto (fun z => (B z)^2*∑ s∈T z,
    (-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))*v (decide (Odd s.card)) (g z s)) atTop
    (𝓝 (K*((∫ r in Ioi (4:ℝ),r*(r/2-2)*v false r)-
      ∫ r in Ioi (2:ℝ),(r^2/2-2*r+2)*v true r)))

private theorem cast_suffix (s : Finset ℕ) (p : ℕ) :
    (s.filter (fun q : ℝ => (p:ℝ) ≤ q)) =
      (s.filter (p ≤ ·)).image (fun n : ℕ => (n:ℝ)) := by
  change ((s.sup fun n => ({(n:ℝ)} : Finset ℝ)).filter (fun q => (p:ℝ) ≤ q)) = _
  rw [Finset.sup_eq_biUnion,Finset.biUnion_singleton,Finset.filter_image]
  simp

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 hh hp ht ren
  obtain ⟨M,hM,h8,h⟩ := h1 ren
  refine ⟨M,hM,h8,?_⟩
  intro w Y B hw hB hd hr L Q v hv hvc
  let K := exp eulerMascheroniConstant/M
  let ρ (i : Bool) (r : ℝ) := if i then K*(max 0 (r-2))^2/2 else K*(max 0 r)*(max 0 (r/2-2))
  have hK : 0≤K := div_nonneg (exp_pos _).le hM.le
  have hcont (i : Bool) : Continuous (ρ i) := by
    cases i <;> unfold ρ <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hpos (i : Bool) (r : ℝ) : 0≤ρ i r := by cases i <;> simp [ρ] <;> positivity
  have hs (i : Bool) := hp hh (fun n => decide (Odd n)=i) (ρ i) (hcont i) (hpos i)
    (h i _ rfl) w Y hw hB hd hr
  have ht' := ht M w Y hM hw hB hr (fun i a b _ => by
    apply (hs i a b).congr'
    filter_upwards [] with z
    dsimp only
    congr 2
    ext s
    simp only [Finset.mem_filter]) v hv hvc
  rw [show exp eulerMascheroniConstant*(L v/M) = K*L v by dsimp [K]; ring]
  apply ht'.congr'
  filter_upwards [] with z
  dsimp only [Q]
  congr 2
  apply Finset.filter_congr
  intro s _
  simp only [cast_suffix,Finset.card_image_of_injective _ (Nat.cast_injective (R:=ℝ)),
    Finset.prod_image (Nat.cast_injective (R:=ℝ)).injOn]

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
