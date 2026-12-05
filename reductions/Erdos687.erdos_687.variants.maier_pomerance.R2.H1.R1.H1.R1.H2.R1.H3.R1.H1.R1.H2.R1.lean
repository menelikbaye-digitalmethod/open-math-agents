import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! # Recentring the reference polynomial at the last prime -/

-- Credit: @carterleffen

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ (P : Finset ℕ) (Y w : ℝ), 0 < Y → (∀ p∈P,0<p) →
  let D := fun d : Finset ℕ => ∏ p∈d,(p:ℝ)
  let e := fun p : ℕ => log p/log w
  let g := fun d => log (Y/D d)/log w+2-1/100
  let A := fun (s : Finset ℕ) p => s.filter (p ≤ ·)
  let T := P.powerset.filter fun s => ∀ p∈s, Even (A s p).card →
    max (2*e p) (e p+2) ≤ g (A s p)
  ∀ u∈T, ∀ hu : u.Nonempty, Even u.card →
    let M := (P.filter (· < u.min' hu)).powerset
    M.filter (fun s => u∪s∈T) = M.filter (fun s => ∀ p∈s, Even (A s p).card →
      max (2*e p) (e p+2) ≤ g u-∑ q∈A s p,e q)

def H2 : Prop := ∀ K b : ℝ, 0<K → 1<b → ∀ᶠ z : ℝ in atTop,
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

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro hsub href K b hK hb
  filter_upwards [href K b hK hb,eventually_ge_atTop (2:ℝ)] with z hz hz2
  dsimp only at hz ⊢
  intro u hu hne he hlow hhigh ht ht'
  have hz0 : 0 < z := by linarith
  have hlog : 0 < log z := log_pos (by linarith)
  have hs := Real.log_le_sub_one_of_pos hz0
  have hsq := pow_le_pow_left₀ hlog.le (show log z ≤ z by linarith) 2
  have hy0 : 1 ≤ ⌊z^2/(log z)^2⌋₊ :=
    Nat.le_floor (by simpa using (one_le_div (pow_pos hlog 2)).mpr hsq)
  have hy : (0:ℝ)<⌊z^2/(log z)^2⌋₊ := by exact_mod_cast (show 0<⌊z^2/(log z)^2⌋₊ by omega)
  have hrec := hsub _ _ _ hy (fun _ hp => (mem_filter.mp hp).2.pos) u hu hne he
  dsimp only at hrec
  rw [hrec]
  exact hz _ (mem_powerset.mp (mem_filter.mp hu).1 (u.min'_mem hne)) hlow hhigh _ ht ht'

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
