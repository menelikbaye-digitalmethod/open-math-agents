import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2

/-!
A balanced quadratic correlation can certify a density increment on a long
arithmetic progression. The certificate controls the total approximation
error of the phase by constants on the long progressions and the number
of discarded points. The finite implication also applies to arbitrary
complex test functions, with the sharper signed mass on the discarded cell.
-/
open Finset
open scoped Classical

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1

/-- Find a correlated quadratic phase admitting an approximation on long arithmetic cells. -/
def H1 : Prop := ∃ (C c : ℝ) (B q : ℕ), 1≤C ∧ 0<c ∧ c≤1 ∧ 0<B ∧ ∀ (N : ℕ) (A : Finset ℕ),
    A⊆range N → 0<A.card →
    C*(2+Real.log ((N : ℝ)/A.card))^B ≤ Real.log N →
    (¬ ∃ a d : ℕ, 0<d ∧ ∀ i : Fin 4, a+i.val*d∈A) →
    let α := (A.card : ℝ)/N
    let η := c/(2+Real.log ((N : ℝ)/A.card))^q
    let f := fun x : ℕ => (if x∈A then (1:ℝ) else 0)-α
    ∃ (θ φ : ℝ), let ψ := fun x : ℕ => Complex.exp (2*Real.pi*Complex.I*((θ*(x : ℝ)^2+φ*x : ℝ) : ℂ))
      3*η*A.card < ‖∑ x ∈ range N, (f x : ℂ)*ψ x‖ ∧
      ∃ (m : ℕ) (p : ℕ → Option (Fin m)) (z : Option (Fin m) → ℂ),
        (∀ i, ‖z i‖≤1) ∧
        2*(((range N).filter (fun x => p x=none)).card : ℝ) +
          ∑ x ∈ range N, ‖ψ x-z (p x)‖ ≤ η*A.card ∧
        ∀ i : Fin m, ∃ a d l : ℕ, 0<d ∧ 0<l ∧ a+(l-1)*d<N ∧
          Real.log (N : ℝ)-C*(2+Real.log ((N : ℝ)/A.card))^B ≤ Real.log l ∧
          (range N).filter (fun x => p x=some i)=(range l).image (fun j => a+j*d)

/-- A correlation larger than the approximation and discarded-mass errors forces a positive cell. -/
def H2 : Prop := ∀ (S : Finset ℕ) (m : ℕ) (p : ℕ → Option (Fin m)) (f : ℕ → ℝ)
    (ψ : ℕ → ℂ) (z : Option (Fin m) → ℂ) (t : ℝ), 0≤t →
    (∑ x ∈ S, f x)=0 → (∀ i, ‖z i‖≤1) →
    2*t*S.card + 2*|∑ x ∈ S.filter (fun x => p x=none), f x| +
      ∑ x ∈ S, |f x| *‖ψ x-z (p x)‖ < ‖∑ x ∈ S, (f x : ℂ)*ψ x‖ →
    ∃ i : Fin m, t*((S.filter (fun x => p x=some i)).card : ℝ) <
      ∑ x ∈ S.filter (fun x => p x=some i), f x

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2.H1 := by
  classical
  rintro ⟨C,c,B,q,hC,hc,hc₁,hB,H⟩ detect
  refine ⟨C,c,B,q,hC,hc,hc₁,hB,?_⟩
  intro N A hA hcard hscale hfree
  let α := (A.card : ℝ)/N
  let η := c/(2+Real.log ((N : ℝ)/A.card))^q
  let f := fun x : ℕ => (if x∈A then (1:ℝ) else 0)-α
  have cardN : A.card≤N := by simpa using card_le_card hA
  have ha : (0:ℝ)<A.card := by exact_mod_cast hcard
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hcN : (A.card : ℝ)≤N := by exact_mod_cast cardN
  have hα : 0≤α := div_nonneg ha.le hn.le
  have hα₁ : α≤1 := (div_le_one hn).mpr hcN
  have hlog : 0≤Real.log ((N : ℝ)/A.card) := Real.log_nonneg ((one_le_div ha).mpr hcN)
  have hη : 0≤η := by dsimp [η]; positivity
  obtain ⟨θ,φ,hcorr,m,p,z,hz,herr,shape⟩ := H N A hA hcard hscale hfree
  let ψ := fun x : ℕ => Complex.exp (2*Real.pi*Complex.I*((θ*(x : ℝ)^2+φ*x : ℝ) : ℂ))
  change 3*η*A.card < ‖∑ x ∈ range N, (f x : ℂ)*ψ x‖ at hcorr
  have count (T : Finset ℕ) : ∑ x ∈ T, f x = ((T.filter (fun x => x∈A)).card : ℝ)-α*T.card := by
    simp [f,sum_sub_distrib,mul_comm,filter_mem_eq_inter]
  have he : (range N).filter (fun x => x∈A)=A := by ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨hA hx,hx⟩⟩
  have eqmass : α*N=A.card := div_mul_cancel₀ _ hn.ne'
  have zero : ∑ x ∈ range N, f x=0 := by rw [count,he,card_range,eqmass,sub_self]
  have hfx (x : ℕ) : |f x|≤1 := by
    dsimp [f]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  let bad := (range N).filter (fun x => p x=none)
  have hbad : |∑ x ∈ bad, f x|≤(bad.card : ℝ) := calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ bad, (1:ℝ) := sum_le_sum (fun x _ => hfx x)
    _ = _ := by simp
  have he' : (∑ x ∈ range N, |f x| *‖ψ x-z (p x)‖) ≤ ∑ x ∈ range N, ‖ψ x-z (p x)‖ :=
    sum_le_sum (fun x _ => by simpa using mul_le_mul_of_nonneg_right (hfx x) (norm_nonneg (ψ x-z (p x))))
  change 2*(bad.card : ℝ)+(∑ x ∈ range N, ‖ψ x-z (p x)‖) ≤ η*A.card at herr
  have threshold : 2*(η*α)*((range N).card : ℝ)+2*|∑ x ∈ bad, f x|+
      ∑ x ∈ range N, |f x| *‖ψ x-z (p x)‖ < ‖∑ x ∈ range N, (f x : ℂ)*ψ x‖ := by
    rw [card_range,show 2*(η*α)*N = 2*η*A.card by rw [←eqmass]; ring]
    linarith
  obtain ⟨i,hi⟩ := detect (range N) m p f ψ z (η*α) (mul_nonneg hη hα) zero hz threshold
  obtain ⟨a,d,l,hd,hl,hend,hlen,hF⟩ := shape i
  have inj : Function.Injective (fun j : ℕ => a+j*d) := fun i j he => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  rw [count,hF,card_image_of_injective _ inj,card_range,filter_image,card_image_of_injective _ inj] at hi
  refine ⟨a,d,l,hd,hl,hend,hlen,?_⟩
  change (1+η)*α ≤ _/(l : ℝ)
  apply (le_div_iff₀ (by exact_mod_cast hl)).mpr
  nlinarith only [hi.le]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1

