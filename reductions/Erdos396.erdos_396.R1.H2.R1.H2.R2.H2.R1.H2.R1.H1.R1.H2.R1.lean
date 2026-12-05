import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-! A single shift with two prescribed coprime divisors in a length-X interval. -/
namespace PairCounts396
open Finset

/-- If M≤X, every length-X interval contains at least floor(X/M) members
of every residue class. Offsets are written in the form used by Erdős 396. -/
theorem count_pair_lower {X p q : ℕ} (hX : 8 ≤ X) (hp : 0 < p) (hq : 0 < q) (i : ℕ) :
    X / (p*q) ≤ ((Ico X (X+X)).filter (fun m => p ∣ m-8+i ∧ q ∣ m-8+i)).card := by
  let M := p*q
  let z := X-8+i
  let b := (z+M-1)/M
  have hM : 0<M := Nat.mul_pos hp hq
  have low : z ≤ b*M := by
    have h := Nat.mod_add_div (z+M-1) M
    have hh := Nat.mod_lt (z+M-1) hM
    dsimp [b]
    rw [Nat.mul_comm M] at h
    omega
  have high : b*M < z+M := by
    have h := Nat.div_mul_le_self (z+M-1) M
    dsimp [b]
    omega
  let g := fun j : ℕ => X+(b*M-z)+j*M
  have sub : ∀ j ∈ range (X/M), g j ∈ (Ico X (X+X)).filter
      (fun m => p ∣ m-8+i ∧ q ∣ m-8+i) := by
    intro j hj
    have hj' := mem_range.mp hj
    have t := Nat.le_trans (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hj')) (Nat.div_mul_le_self X M)
    rw [Nat.succ_mul] at t
    have val : g j-8+i = b*M+j*M := by dsimp [g,z] at *; omega
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by dsimp [g]; omega,by dsimp [g]; omega⟩,?_⟩
    rw [val,← Nat.add_mul]
    have d : M ∣ (b+j)*M := dvd_mul_left _ _
    exact ⟨(dvd_mul_right p q).trans d,(dvd_mul_left q p).trans d⟩
  have inj : Function.Injective g := by
    intro u v he
    have e : u*M=v*M := by dsimp [g] at he; omega
    exact Nat.eq_of_mul_eq_mul_right hM e
  simpa only [card_range] using Finset.card_le_card_of_injOn g sub (fun _ _ _ _ h => inj h)

/-- Rounding at the two ends costs at most a factor two when pq ≤ X. -/
theorem weighted_pair {X p q : ℕ} (hX : 8 ≤ X) (hp : 0 < p) (hq : 0 < q)
    (hsize : p*q ≤ X) (i : ℕ) :
    (X : ℚ) * (p : ℚ)⁻¹ * (q : ℚ)⁻¹ ≤
      2 * (((Ico X (X+X)).filter (fun m => p ∣ m-8+i ∧ q ∣ m-8+i)).card : ℚ) := by
  have hc := count_pair_lower hX hp hq i
  have hmod := Nat.mod_lt X (Nat.mul_pos hp hq)
  have hdiv := Nat.mod_add_div X (p*q)
  have ha := Nat.mul_le_mul_left (p*q) hc
  have one : 1 ≤ X / (p*q) := (Nat.le_div_iff_mul_le (Nat.mul_pos hp hq)).mpr (by simpa using hsize)
  have pos := Nat.mul_le_mul_left (p*q) (one.trans hc)
  simp only [Nat.mul_one] at pos
  let C := ((Ico X (X+X)).filter (fun m => p ∣ m-8+i ∧ q ∣ m-8+i)).card
  have raw : X ≤ 2*((p*q)*C) := by dsimp [C]; omega
  have casted : (X : ℚ) ≤ 2*((p:ℚ)*q*C) := by exact_mod_cast raw
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have pq : (0:ℚ)<q := by exact_mod_cast hq
  change (X:ℚ)*_⁻¹*_⁻¹ ≤ 2*C
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ pq,div_le_iff₀ pp]
  linarith [casted]

end PairCounts396

namespace PairWindows396
open Finset

theorem single {t : ℕ} (ht : 2 ≤ t) {f : ((Fin 18 × Fin 2) → ℕ)} (i : Fin 18) :
  let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
  let choices (t : ℕ) := Fintype.piFinset (primes t)
  let pair (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (i : Fin 18) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => f (i,0) ∣ m-8+i.val ∧ f (i,1) ∣ m-8+i.val)
  f ∈ choices t → (t : ℚ)^6 * ∏ l : Fin 2, (f (i,l) : ℚ)⁻¹ ≤ 2*((pair t f i).card : ℚ) := by
  intro primes choices pair hf
  have hf' := Fintype.mem_piFinset.mp hf
  have bounds (l : Fin 2) : 0<f (i,l) ∧ f (i,l) ≤ t^3 := by
    have e := mem_Ioc.mp (mem_filter.mp (hf' (i,l))).1
    exact ⟨by omega,e.2⟩
  have size : f (i,0)*f (i,1) ≤ t^6 := by
    calc
      _ ≤ t^3*t^3 := Nat.mul_le_mul (bounds 0).2 (bounds 1).2
      _ = _ := by ring
  have lo : 8 ≤ t^6 := by
    have h := Nat.pow_le_pow_left ht 6
    norm_num at h
    omega
  have h := PairCounts396.weighted_pair lo (bounds 0).1 (bounds 1).1 size i.val
  simpa only [Fin.prod_univ_two, pair, two_mul, Nat.cast_pow, mul_assoc] using h

theorem calibrated {t : ℕ} (ht : 2 ≤ t) :
  let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
  let choices (t : ℕ) := Fintype.piFinset (primes t)
  let pair (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (i : Fin 18) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => f (i,0) ∣ m-8+i.val ∧ f (i,1) ∣ m-8+i.val)
  let localMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ∏ i : Fin 18, ((pair t f i).card : ℚ)
  let reciprocalMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ∏ j, (f j : ℚ)⁻¹
  ((t:ℚ)^6)^18 * reciprocalMass t ≤ 2^18 * localMass t := by
  intro primes choices pair localMass reciprocalMass
  dsimp only [reciprocalMass,localMass]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have h := Finset.prod_le_prod (s:= (univ : Finset (Fin 18)))
    (f:=fun i => (t:ℚ)^6 * ∏ l : Fin 2, (f (i,l):ℚ)⁻¹)
    (g:=fun i => 2*((pair t f i).card:ℚ))
    (fun i _ => by positivity) (fun i _ => single (f:=f) ht i hf)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.prod_prod_type] using h

end PairWindows396

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
open PairWindows396
open Finset

/-- Within the two nine-offset blocks, the measured marginal counts predict
the two block counts up to a uniform constant on sufficiently large scales. -/
def H1 : Prop :=
  let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
  let choices (t : ℕ) := Fintype.piFinset (primes t)
  let pair (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (i : Fin 18) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => f (i,0) ∣ m-8+i.val ∧ f (i,1) ∣ m-8+i.val)
  let half (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (b : Bool) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ j : (Fin 18 × Fin 2), decide (j.1.val < 9) = b → f j ∣ m-8+j.1.val)
  let localMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ∏ i : Fin 18, ((pair t f i).card : ℚ)
  let halvesMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ((half t f true).card : ℚ) * ((half t f false).card : ℚ)
  ∃ A T : ℕ, ∀ t ≥ T, localMass t ≤ (A:ℚ) * ((t:ℚ)^6)^16 * halvesMass t

/-- The two nine-offset blocks overlap sufficiently often at cofinally many scales. -/
def H2 : Prop :=
  let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
  let choices (t : ℕ) := Fintype.piFinset (primes t)
  let half (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (b : Bool) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ j : (Fin 18 × Fin 2), decide (j.1.val < 9) = b → f j ∣ m-8+j.1.val)
  let hits (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ j : (Fin 18 × Fin 2), f j ∣ m-8+j.1.val)
  let halvesMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ((half t f true).card : ℚ) * ((half t f false).card : ℚ)
  let fullMass (t : ℕ) : ℚ := ((∑ f ∈ choices t, (hits t f).card : ℕ) : ℚ)
  ∃ B : ℕ, ∀ L : ℕ, ∃ t ≥ L, halvesMass t ≤ (B:ℚ) * (t:ℚ)^6 * fullMass t

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
  let choices (t : ℕ) := Fintype.piFinset (primes t)
  let pair (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (i : Fin 18) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => f (i,0) ∣ m-8+i.val ∧ f (i,1) ∣ m-8+i.val)
  let half (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (b : Bool) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ j : (Fin 18 × Fin 2), decide (j.1.val < 9) = b → f j ∣ m-8+j.1.val)
  let hits (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ j : (Fin 18 × Fin 2), f j ∣ m-8+j.1.val)
  let localMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ∏ i : Fin 18, ((pair t f i).card : ℚ)
  let halvesMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ((half t f true).card : ℚ) * ((half t f false).card : ℚ)
  let fullMass (t : ℕ) : ℚ := ((∑ f ∈ choices t, (hits t f).card : ℕ) : ℚ)
  let reciprocalMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ∏ j, (f j : ℚ)⁻¹
  rintro ⟨A,T,hA⟩ ⟨B,hB⟩
  refine ⟨2^18*A*B,fun L => ?_⟩
  obtain ⟨t,ht,cross⟩ := hB (max (max L T) 2)
  have large : 2 ≤ t := by omega
  have inblock := hA t (by omega)
  refine ⟨t,by omega,?_⟩
  change (t:ℚ)^6 * reciprocalMass t ≤ ((2^18*A*B : ℕ):ℚ) * fullMass t
  push_cast
  let X := (t:ℚ)^6
  have hx : 0<X := by dsimp [X]; positivity
  have bound : X^17 * (X * reciprocalMass t) ≤ X^17 * ((2^18*(A:ℚ)*B)*fullMass t) := calc
    _ = X^18 * reciprocalMass t := by ring
    _ ≤ (2:ℚ)^18 * localMass t := calibrated large
    _ ≤ (2:ℚ)^18 * ((A:ℚ)*X^16*halvesMass t) := mul_le_mul_of_nonneg_left inblock (by positivity)
    _ ≤ (2:ℚ)^18 * ((A:ℚ)*X^16*((B:ℚ)*X*fullMass t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left cross (by positivity)
    _ = _ := by ring
  exact (le_of_mul_le_mul_left bound (by positivity : 0<X^17))
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
