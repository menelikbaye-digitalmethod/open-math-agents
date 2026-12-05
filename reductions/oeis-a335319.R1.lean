import OMAStatements.S_oeis_a335319

/-! Reduces the 87 registered digits of A335319 to two explicit numerical estimates. Eldar (OEIS, 2020) gave the product identity. Its proof and absolute convergence are formalized below. The analytic tail bound and rational computational certificates for the two remaining targets are at https://github.com/lefttosolve2/open-math-agents/pull/72634#issuecomment-7270073466 . -/
namespace TotientSeries

theorem totient_bounds : ∀ n : ℕ, n ≤ 2*n.totient^2 ∧ (Odd n → n ≤ n.totient^2) := by
  let bounds (n : ℕ) : Prop := n ≤ 2*n.totient^2 ∧ (Odd n → n ≤ n.totient^2)
  change ∀ n, bounds n
  apply induction_on_primes
  · norm_num [bounds]
  · norm_num [bounds]
  intro p n hp ih
  rcases ih with ⟨ha,hb⟩
  obtain rfl|hodd := hp.eq_two_or_odd
  · constructor
    · rcases Nat.even_or_odd n with he|ho
      · rw [Nat.totient_two_mul_of_even he]; nlinarith
      · rw [Nat.totient_two_mul_of_odd ho]; nlinarith [hb ho]
    · simp
  have hp3 : 3 ≤ p := by
    have H := hp.two_le
    omega
  have gain : p ≤ (p-1)^2 := by
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hp3
    rw [hk]; simp; nlinarith [Nat.zero_le (k^2)]
  have ph : (p-1)*n.totient ≤ (p*n).totient := by
    by_cases h : p ∣ n
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]; gcongr; omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
  constructor
  · calc p*n ≤ (p-1)^2*(2*n.totient^2) := Nat.mul_le_mul gain ha
         _ = 2*((p-1)*n.totient)^2 := by ring
         _ ≤ _ := by gcongr
  · intro h
    have hn := (Nat.odd_mul.mp h).2
    calc p*n ≤ (p-1)^2*n.totient^2 := Nat.mul_le_mul gain (hb hn)
         _ = ((p-1)*n.totient)^2 := by ring
         _ ≤ _ := by gcongr


theorem summable_g : Summable (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change Summable g
  have H := (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ)<3/2 by norm_num)).mul_left 2
  apply Summable.of_nonneg_of_le (fun n=>by unfold g; positivity) _ H
  intro n
  by_cases hn : n=0
  · subst n;norm_num [g]
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have tpos : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have b : (n:ℝ) ≤ 2*(n.totient:ℝ)^2 := by exact_mod_cast (totient_bounds n).1
  have sq : Real.sqrt n ≤ 2*(n.totient:ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (n.totient:ℝ)]
  have rexp : (n:ℝ)^(3/2:ℝ)=(n:ℝ)*Real.sqrt n := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_add pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  change 1 / ((n:ℝ)*n.totient) ≤ 2 * (1 / (n:ℝ)^(3/2:ℝ))
  rw [rexp]
  have sp:=Real.sqrt_pos.mpr pos
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left sq pos.le]

theorem summable_f : Summable OMA.S_oeis_a335319.f := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change Summable OMA.S_oeis_a335319.f
  apply Summable.of_norm_bounded (show Summable g from summable_g)
  intro n
  unfold OMA.S_oeis_a335319.f g
  split_ifs with h
  · simp; positivity
  · simp [norm_div, norm_pow, norm_mul]

open OMA.S_oeis_a335319

private theorem g_nonneg (n : ℕ) : 0 ≤ (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) n := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change 0 ≤ g n
  unfold g; positivity

theorem two_even (n : ℕ) (hn : Even n) : (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) (2*n)=(fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) n/4 := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change g (2*n)=g n/4
  simp only [g,Nat.totient_two_mul_of_even hn,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

theorem two_odd (n : ℕ) (hn : Odd n) : (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) (2*n)=(fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) n/2 := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change g (2*n)=g n/2
  simp only [g,Nat.totient_two_mul_of_odd hn,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

theorem alternating_sum : ∑' n, f n = 1 - (∑' n, (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) n) / 5 := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change ∑' n, f n = 1 - (∑' n, g n) / 5
  let E := ∑' k : ℕ, g (2*k)
  let O := ∑' k : ℕ, g (2*k+1)
  have he : HasSum (fun k:ℕ => g (2*k)) E := (summable_g.comp_injective
    (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
  have ho : HasSum (fun k:ℕ=>g (2*k+1)) O := (summable_g.comp_injective (by intro x y h;change 2*x+1=2*y+1 at h;omega)).hasSum
  have total : (∑' n, g n)=E+O := (he.even_add_odd ho).tsum_eq
  have EE : HasSum (fun k:ℕ=>g (2*(2*k))) (E/4) := by
    apply (he.div_const 4).congr_fun
    intro k; exact two_even (2*k) (Even.mul_right even_two k)
  have EO : HasSum (fun k:ℕ=>g (2*(2*k+1))) (O/2) := by
    apply (ho.div_const 2).congr_fun
    intro k;exact two_odd (2*k+1) (by exact ⟨k,rfl⟩)
  have relation : E=E/4+O/2 := HasSum.unique he (EE.even_add_odd EO)
  have altE : HasSum (fun k:ℕ=>(-1:ℝ)^(2*k)*g (2*k)) E := by simpa [pow_mul] using he
  have altO : HasSum (fun k:ℕ=>(-1:ℝ)^(2*k+1)*g (2*k+1)) (-O) := by
    simpa [pow_succ,pow_mul] using ho.neg
  have alt : HasSum (fun k:ℕ=>(-1:ℝ)^k*g k) (E-O) := by
    exact (show E+ -O=E-O from rfl) ▸ HasSum.even_add_odd (f:=fun k:ℕ=>(-1:ℝ)^k*g k) altE altO
  have single : HasSum (fun k:ℕ=>if k=1 then (1:ℝ) else 0) 1 := by
    simpa using (hasSum_ite_eq 1 (1:ℝ))
  have sumF : HasSum f (E-O+1) := by
    apply (alt.add single).congr_fun
    intro k
    by_cases h:k<2
    · interval_cases k <;> norm_num [f,g]
    · simp [f,h,show k≠1 by omega,g,div_eq_mul_inv]
  rw [sumF.tsum_eq,total];linarith

theorem at_prime (p : Nat.Primes) :
    (∑' e:ℕ, (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) ((p:ℕ)^e)) = 1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)) := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change (∑' e:ℕ, g ((p:ℕ)^e)) = 1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1))
  have hpNat := p.property
  have hp : (1:ℝ)<(p:ℕ) := by exact_mod_cast hpNat.one_lt
  have pp : (0:ℝ)<(p:ℕ) := by linarith
  let z : ℝ := 1 / (p:ℝ)^2
  have hz : |z|<1 := by
    rw [abs_of_nonneg (by dsimp [z];positivity)]
    dsimp [z]; rw [div_lt_one (by positivity)]; nlinarith
  have H := (hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hz)).mul_left
    (1 / ((p:ℝ)*((p:ℝ)-1)))
  have tail : HasSum (fun e:ℕ=>g ((p:ℕ)^(e+1))) (1 / ((p:ℝ)*((p:ℝ)-1))*(1-z)⁻¹) := by
    apply H.congr_fun;intro e
    unfold g
    rw [Nat.totient_prime_pow_succ hpNat, Nat.cast_mul, Nat.cast_sub hpNat.one_le]
    simp only [Nat.cast_pow,Nat.cast_one,z,div_pow,one_pow]
    rw [pow_succ]
    have PD : ((p:ℝ)^2)^e=((p:ℝ)^e)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [PD]
    field_simp [pp.ne', (sub_pos.mpr hp).ne']
    <;> ring
  have ht := (hasSum_nat_add_iff (f:=fun e:ℕ=>g ((p:ℕ)^e)) 1).mp tail
  simp only [Finset.sum_range_one,pow_zero,show g 1 = 1 by norm_num [g]] at ht
  rw [ht.tsum_eq];dsimp [z]
  have h₁ : (p:ℝ)-1 ≠ 0 := (sub_pos.mpr hp).ne'
  have h₂ : (p:ℝ)+1 ≠ 0 := by positivity
  have rearr : 1-1/(p:ℝ)^2 = (((p:ℝ)-1)*((p:ℝ)+1))/(p:ℝ)^2 := by
    field_simp [pp.ne']; ring
  rw [rearr, inv_div]
  field_simp [pp.ne',h₁,h₂]
  <;> ring

theorem product_formula : HasProd (fun p : Nat.Primes =>
    1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1))) (∑' n, (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ))) n) := by
  let g : ℕ → ℝ := (fun n : ℕ => 1 / ((n : ℝ)*(n.totient:ℝ)))
  change HasProd (fun p : Nat.Primes =>
    1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1))) (∑' n, g n)
  have H0 : g 0 = 0 := by norm_num [g]
  have H1 : g 1 = 1 := by norm_num [g]
  have mult {a b : ℕ} (h : Nat.Coprime a b) : g (a*b)=g a*g b := by
    simp only [g,Nat.totient_mul h,Nat.cast_mul];ring
  have gn (n : ℕ) : 0 ≤ g n := g_nonneg n
  have A (p : Nat.Primes) : (∑' e : ℕ, g ((p : ℕ)^e)) = 1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)) := at_prime p
  have H := EulerProduct.eulerProduct_hasProd H1 (fun {a b} h => mult (a:=a) (b:=b) h)
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg (gn _)] using summable_g) H0
  simpa only [A] using H


end TotientSeries
namespace OMA.R_oeis_a335319_R1
open TotientSeries

/- The exponents match degree 80 in the local logarithm. -/
def H1 : Prop :=
  let euler : ℝ := ∏' p:Nat.Primes,
    (1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)))
  let exponents : List ℤ := [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,-44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,-345,223,826,1146,920,111,-990,-1870]
  let approx : ℝ :=
    (∏ p ∈ Nat.primesBelow 128, (1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)))) *
    ∏ s ∈ Finset.Icc 2 80, ((∑' n:ℕ, 1 / (n:ℝ)^s) *
      ∏ p ∈ Nat.primesBelow 128, (1 - 1 / (p:ℝ)^s)) ^ (exponents[s]?.getD 0)
  |euler - approx| ≤ (1:ℝ)/10^100

def H2 : Prop :=
  let exponents : List ℤ := [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,-44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,-345,223,826,1146,920,111,-990,-1870]
  let approx : ℝ :=
    (∏ p ∈ Nat.primesBelow 128, (1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)))) *
    ∏ s ∈ Finset.Icc 2 80, ((∑' n:ℕ, 1 / (n:ℝ)^s) *
      ∏ p ∈ Nat.primesBelow 128, (1 - 1 / (p:ℝ)^s)) ^ (exponents[s]?.getD 0)
  |approx - (22038565964378597878728283164800896625671731937878586341704955448716688681185269549757266041901395625:ℝ)/10^100| ≤ (1:ℝ)/10^100

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335319.main := by
  intro hp hq
  let euler : ℝ := ∏' p:Nat.Primes,
    (1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)))
  let exponents : List ℤ := [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,-44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,-345,223,826,1146,920,111,-990,-1870]
  let approx : ℝ :=
    (∏ p ∈ Nat.primesBelow 128, (1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)))) *
    ∏ s ∈ Finset.Icc 2 80, ((∑' n:ℕ, 1 / (n:ℝ)^s) *
      ∏ p ∈ Nat.primesBelow 128, (1 - 1 / (p:ℝ)^s)) ^ (exponents[s]?.getD 0)
  change |euler - approx| ≤ (1:ℝ)/10^100 at hp
  change |approx - (22038565964378597878728283164800896625671731937878586341704955448716688681185269549757266041901395625:ℝ)/10^100| ≤ (1:ℝ)/10^100 at hq
  refine ⟨summable_f, ?_⟩
  rw [alternating_sum, ←product_formula.tprod_eq]
  change ⌊(1 - euler / 5) * (10:ℝ)^OMA.S_oeis_a335319.digitsList.length⌋ =
    ((Nat.ofDigits 10 OMA.S_oeis_a335319.digitsList.reverse : ℕ) : ℤ)
  have len : OMA.S_oeis_a335319.digitsList.length = 87 := by decide +kernel
  have number : Nat.ofDigits 10 OMA.S_oeis_a335319.digitsList.reverse = 559228680712428042425434336703982067486565361242428273165900891025666226376294609004854 := by decide +kernel
  rw [len,number,Int.floor_eq_iff]
  have P := abs_le.mp hp
  have Q := abs_le.mp hq
  norm_num at P Q ⊢
  constructor <;> linarith [P.1,P.2,Q.1,Q.2]
end OMA.R_oeis_a335319_R1
