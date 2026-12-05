import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1

/-!
# Remove the marked prime and recover it from the deficiency

Erase the distinguished prime from the product. Its successor uses one of the
two powers of three, and its own prime factor cancels from the divisibility.
For a small marked prime the 90-bit inequality determines it uniquely from
the ratio of the remaining products. For a larger marked prime those products
alone must already come within a 43-bit interval of the threshold.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open Finset


private theorem deficiency {s k d : ℕ} (positive : 0 < d)
    (below : s*(d+1) < k*d) (near : 2^90*k*d ≤ (2^90+1)*s*(d+1)) :
    s < k ∧
    (d ≤ 2^44 → d = s/(k-s)+1) ∧
    (2^44 < d → 2^43*k ≤ (2^43+1)*s) := by
  have sk : s < k := by
    by_contra! h
    have a := Nat.mul_le_mul_right d h
    nlinarith only [a,below]
  let D := k-s
  have dp : 0 < D := by dsimp [D]; omega
  have identity : k = s+D := by dsimp [D]; omega
  rw [identity] at below near
  have low : s < D*d := by nlinarith only [below]
  refine ⟨sk,?_,?_⟩
  · intro small
    have bound : d*(d+1) < 2^90 :=
      (Nat.mul_le_mul small (Nat.succ_le_succ small)).trans_lt (by decide +kernel)
    have u := Nat.mul_lt_mul_of_pos_right low (Nat.succ_pos d)
    have v := Nat.mul_le_mul_left D bound.le
    have under : D*d < s+D := by nlinarith only [u,v,near]
    have div1 : s/D < d := (Nat.div_lt_iff_lt_mul dp).mpr (by simpa only [Nat.mul_comm] using low)
    obtain ⟨x,dx⟩ : ∃ x, d=x+1 := ⟨d-1,by omega⟩
    have past : x*D ≤ s := by rw [dx] at under; nlinarith only [under]
    have div2 := (Nat.le_div_iff_mul_le dp).mpr past
    change d=s/D+1
    omega
  · intro large
    by_contra! narrow
    rw [identity] at narrow
    have sep : s<2^43*D := by nlinarith only [narrow]
    have coeff : 2^43*(2^90+d+1) ≤ 2^90*d := by omega
    have mulS := Nat.mul_lt_mul_of_pos_left sep (show 0 < 2^90+d+1 by omega)
    have mulD := Nat.mul_le_mul_left D coeff
    nlinarith only [mulS,mulD,near]

private theorem cancel_mark {d N L U V : ℕ} (pos : 0 < d) (three : d%3=2)
    (h : d*((d+1)*U) ∣ 2^N*9*L*(d*V)) :
    ((d+1)/3)*U ∣ 2^N*3*L*V := by
  have dv := Nat.dvd_of_mul_dvd_mul_left pos
    (show d*((d+1)*U) ∣ d*(2^N*9*L*V) by convert h using 1; ring)
  have div3 : 3 ∣ d+1 := by omega
  have eq := Nat.div_mul_cancel div3
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
  convert dv using 1
  · calc 3*((d+1)/3*U) = ((d+1)/3*3)*U := by ring
         _ = _ := by rw [eq]
  · ring

private theorem as_fraction (V : Finset ℕ) :
    (∏ p ∈ V, (((p:ℚ)+1)/p)) = ((∏ p ∈ V, (p+1) : ℕ):ℚ)/((∏ p ∈ V, p : ℕ):ℚ) := by
  rw [prod_div_distrib]
  push_cast
  rfl

private theorem clear_near {r d a b : ℕ} (pd : 0<d) (pb : 0<b)
    (near : ((2274129/2097152:ℚ)*(r:ℚ)/(r+1))*((2^90:ℚ)/(2^90+1)) ≤ (((d+1)*a:ℕ):ℚ)/((d*b:ℕ):ℚ))
    (below : (((d+1)*a:ℕ):ℚ)/((d*b:ℕ):ℚ)<(2274129/2097152:ℚ)*(r:ℚ)/(r+1)) :
    (2097152*(r+1)*a)*(d+1) < (2274129*r*b)*d ∧
    2^90*(2274129*r*b)*d ≤ (2^90+1)*(2097152*(r+1)*a)*(d+1) := by
  have ratio : (2274129/2097152:ℚ)*(r:ℚ)/(r+1) =
      ((2274129*r:ℕ):ℚ)/((2097152*(r+1):ℕ):ℚ) := by
    push_cast
    field_simp
  rw [ratio,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)] at near
  rw [ratio,div_lt_div_iff₀ (by positivity) (by positivity)] at below
  push_cast at near below
  constructor
  · exact_mod_cast (show 2097152*((r:ℚ)+1)*a*(d+1) < 2274129*r*b*d by linarith only [below])
  · exact_mod_cast (show 2^90*(2274129*(r:ℚ)*b)*d ≤ (2^90+1)*(2097152*(r+1)*a)*(d+1)
      by linarith only [near])

def H1 : Prop := ∀ r : ℕ, r=37 ∨ r=43 → ∀ (W : Finset ℕ) (N : ℕ),
    (∀ p ∈ W, p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ)) →
    let a := ∏ p ∈ W, (p+1)
    let b := ∏ p ∈ W, p
    let L := 84227*r/((r+1)/2^((r+1).factorization 2))
    let s := 2097152*(r+1)*a
    let k := 2274129*r*b
    let d := s/(k-s)+1
    d.Prime → 47≤d → d≤2^44 → d∉W → d∉({137,547}:Finset ℕ) →
    d%3=2 → (d+1).factorization 3=1 →
    ((d+1)/3)*a ∣ 2^N*3*L*b → s<k → s*(d+1)<k*d →
    (2^90+1)*s*(d+1)<2^90*k*d

def H2 : Prop := ∀ r : ℕ, r=37 ∨ r=43 → ∀ (W : Finset ℕ) (N : ℕ),
    (∀ p ∈ W, p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ)) →
    let a := ∏ p ∈ W, (p+1)
    let b := ∏ p ∈ W, p
    let L := 84227*r/((r+1)/2^((r+1).factorization 2))
    let s := 2097152*(r+1)*a
    let k := 2274129*r*b
    a ∣ 2^N*3*L*b → s<k → (2^43+1)*s<2^43*k


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  classical
  intro small large r rcase V d N primes hd mod3 val3 balance near below
  let W := V.erase d
  let a := ∏ p ∈ W, (p+1)
  let b := ∏ p ∈ W, p
  let L := 84227*r/((r+1)/2^((r+1).factorization 2))
  let s := 2097152*(r+1)*a
  let k := 2274129*r*b
  have dprime := primes d hd
  have rest : ∀ p ∈ W, p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ) :=
    fun p hp => primes p (mem_of_mem_erase hp)
  have dn : d ∉ W := notMem_erase d V
  have splitA : (∏ p ∈ V,(p+1)) = (d+1)*a := (mul_prod_erase V (fun p => p+1) hd).symm
  have splitB : (∏ p ∈ V,p) = d*b := (mul_prod_erase V (fun p=>p) hd).symm
  rw [splitA,splitB] at balance
  have erased : ((d+1)/3)*a ∣ 2^N*3*L*b := cancel_mark dprime.1.pos mod3 balance
  have pb : 0<b := prod_pos (fun p hp => (rest p hp).1.pos)
  rw [as_fraction,splitA,splitB] at near below
  obtain ⟨lo,hi⟩ := clear_near dprime.1.pos pb near below
  obtain ⟨gap,unique,coarse⟩ := deficiency dprime.1.pos lo hi
  by_cases smallD : d≤2^44
  · have eq : d=s/(k-s)+1 := unique smallD
    have found := small r rcase W N rest
    change (s/(k-s)+1).Prime → 47 ≤ s/(k-s)+1 → s/(k-s)+1 ≤ 2^44 →
      s/(k-s)+1 ∉ W → s/(k-s)+1 ∉ ({137,547}:Finset ℕ) →
      (s/(k-s)+1)%3=2 → ((s/(k-s)+1)+1).factorization 3=1 →
      (((s/(k-s)+1)+1)/3)*a ∣ 2^N*3*L*b → s<k →
      s*((s/(k-s)+1)+1)<k*(s/(k-s)+1) →
      (2^90+1)*s*((s/(k-s)+1)+1) < 2^90*k*(s/(k-s)+1) at found
    rw [←eq] at found
    exact (Nat.not_lt_of_ge hi) (found dprime.1 dprime.2.1 smallD dn dprime.2.2 mod3 val3 erased gap lo)
  · have weak : a ∣ 2^N*3*L*b := (dvd_mul_left a ((d+1)/3)).trans erased
    have far : (2^43+1)*s<2^43*k := large r rcase W N rest weak gap
    exact (Nat.not_lt_of_ge (coarse (by omega))) far

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
