import OMAStatements.S_oeis_a230148

/-!
For a reduced target ratio a/b, the remaining denominator divides the remaining
integer. Start with 3³·19 | n, strip the exact 3 and 19 powers, and divide the
new required ratio by its gcd. Its denominator b then forces the rest of n
to be b*t, with both factors odd and coprime to the stripped part.
-/
namespace OMA.R_oeis_a230148_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10^24 →
  513 * ArithmeticFunction.sigma 1 n = 1024*n →
  n ∈ ({397575,3145425129,7096702977,53164445037705,130468907286855,
    1229923663366167,2774951736355071} : Set ℕ)

def H2 : Prop := ∀ i j t : ℕ, 3 ≤ i → 1 ≤ j → 0 < t →
  let c := 3^i * 19^j
  let A := 1024*c
  let B := 513 * ArithmeticFunction.sigma 1 c
  let b := B / A.gcd B
  let a := A / A.gcd B
  c.Coprime (b*t) → Odd (b*t) → 10^24 < c*(b*t) →
  ArithmeticFunction.sigma 1 (b*t) ≠ a*t

theorem cross {n : ℕ} (hn : 0 < n)
    (he : ((∑ d ∈ n.divisors, d : ℕ) : ℚ)/n = 1024/513) :
    513 * ArithmeticFunction.sigma 1 n = 1024*n := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq := (div_eq_div_iff hnq (by norm_num : (513 : ℚ) ≠ 0)).mp he
  rw [ArithmeticFunction.sigma_one_apply]
  have hnat : (∑ d ∈ n.divisors, d)*513 = 1024*n := by exact_mod_cast hq
  simpa only [Nat.mul_comm 513] using hnat

theorem above_cap {n : ℕ} (hn : 0 < n)
    (he : ((∑ d ∈ n.divisors, d : ℕ) : ℚ)/n = 1024/513)
    (hl : 10^24 < n) (h2 : H2) : False := by
  have eqn := cross hn he
  have hd : 513 ∣ n := (show Nat.Coprime 513 1024 by decide).dvd_of_dvd_mul_left
    (eqn ▸ dvd_mul_right 513 _)
  have hodd : Odd n := by
    by_contra hnodd
    have heven : 2 ∣ n := (Nat.even_or_odd n).resolve_right hnodd |>.two_dvd
    have hd' : 1026 ∣ n := (show Nat.Coprime 2 513 by decide).mul_dvd_of_dvd_of_dvd heven hd
    have h := Nat.abundancyIndex_le_of_dvd hn.ne' hd'
    have hhi : (1024 / 513 : ℚ) < Nat.abundancyIndex 1026 := by decide +kernel
    rw [show n.abundancyIndex = 1024/513 from he] at h
    linarith
  let i := n.factorization 3
  let u := n / 3^i
  have h3 : Nat.Prime 3 := by decide
  have h19 : Nat.Prime 19 := by decide
  have hi : 3 ≤ i := (h3.pow_dvd_iff_le_factorization hn.ne').mp
    ((show 3^3 ∣ 513 by decide).trans hd)
  have hu : 0 < u := Nat.ordCompl_pos 3 hn.ne'
  have hnu : 3^i*u = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have h19n : 19 ∣ n := (show 19 ∣ 513 by decide).trans hd
  have hpu : 19 ∣ u := ((show Nat.Coprime 19 3 by decide).pow_right i).dvd_of_dvd_mul_left
    (hnu.symm ▸ h19n)
  let j := u.factorization 19
  let r := u / 19^j
  have hj : 1 ≤ j := h19.factorization_pos_of_dvd hu.ne' hpu
  have hr : 0 < r := Nat.ordCompl_pos 19 hu.ne'
  have hur : 19^j*r = u := Nat.ordProj_mul_ordCompl_eq_self u 19
  let c := 3^i * 19^j
  have hc : 0 < c := Nat.mul_pos (by positivity) (by positivity)
  have hnr : c*r = n := by dsimp [c]; rw [Nat.mul_assoc,hur,hnu]
  have h3r : Nat.Coprime 3 r := (Nat.coprime_ordCompl h3 hn.ne').coprime_dvd_right (Nat.ordCompl_dvd u 19)
  have hcr : c.Coprime r := (h3r.pow_left i).mul_left ((Nat.coprime_ordCompl h19 hu.ne').pow_left j)
  let A := 1024*c
  let B := 513 * ArithmeticFunction.sigma 1 c
  let g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B (Nat.mul_pos (by decide) hc)
  let b := B/g
  let a := A/g
  have hnext : B * ArithmeticFunction.sigma 1 r = A*r := by
    rw [←hnr, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcr] at eqn
    simpa [A,B,Nat.mul_assoc] using eqn
  have hred : b*ArithmeticFunction.sigma 1 r = a*r := by
    apply Nat.eq_of_mul_eq_mul_left hg
    have hgb : g ∣ B := Nat.gcd_dvd_right A B
    have hga : g ∣ A := Nat.gcd_dvd_left A B
    simpa only [a,b,←Nat.mul_assoc,Nat.mul_div_cancel' hga,Nat.mul_div_cancel' hgb] using hnext
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨t,ht⟩ := hcop.symm.dvd_of_dvd_mul_left (show b ∣ a*r from hred ▸ dvd_mul_right b _)
  have htpos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [ht, hz] at hr
    simp at hr
  have hbpos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [ht, hz] at hr
    simp at hr
  have hor : Odd r := by
    rw [←hnr] at hodd
    exact (Nat.odd_mul.mp hodd).2
  have hval : ArithmeticFunction.sigma 1 (b*t) = a*t := by
    apply Nat.eq_of_mul_eq_mul_left hbpos
    calc b * ArithmeticFunction.sigma 1 (b*t) = a*(b*t) := ht ▸ hred
         _ = b*(a*t) := by ring
  apply h2 i j t hi hj htpos (ht ▸ hcr) (ht ▸ hor) (by change 10^24 < c*(b*t); rwa [←ht,hnr])
  exact hval

theorem sigma_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ArithmeticFunction.sigma 1 (p^e) = ∑ j ∈ Finset.range (e+1), p^j :=
  ArithmeticFunction.sigma_one_apply_prime_pow hp

theorem sigma_product {a b x y : ℕ} (hab : a.Coprime b)
    (h₁ : ArithmeticFunction.sigma 1 a = x) (h₂ : ArithmeticFunction.sigma 1 b = y) :
    ArithmeticFunction.sigma 1 (a*b)=x*y := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, h₁, h₂]

theorem has_ratio {n s : ℕ} (hs : ArithmeticFunction.sigma 1 n = s) (hn : 0 < n)
    (hi : 513*s=1024*n) : ((∑ d ∈ n.divisors, d : ℕ) : ℚ) / n = 1024/513 := by
  rw [← ArithmeticFunction.sigma_one_apply, hs]
  apply (div_eq_div_iff (by exact_mod_cast hn.ne') (by norm_num : (513 : ℚ) ≠ 0)).mpr
  exact_mod_cast (show s*513=1024*n by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem listed_ratio (n : ℕ) (h : n ∈ ({397575,3145425129,7096702977,53164445037705,130468907286855,1229923663366167,2774951736355071} : Set ℕ)) :
    ((∑ d ∈ n.divisors, d : ℕ) : ℚ) / n = 1024/513 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : ArithmeticFunction.sigma 1 27 = 40 := by
      rw [show 27 = 3^3 by decide, sigma_power (by norm_num : Nat.Prime 3)]
      decide
    have h1 : ArithmeticFunction.sigma 1 25 = 31 := by
      rw [show 25 = 5^2 by decide, sigma_power (by norm_num : Nat.Prime 5)]
      decide
    have c1 := @sigma_product 27 25 40 31 (by decide) h0 h1
    norm_num1 at c1
    have h2 : ArithmeticFunction.sigma 1 19 = 20 := by
      rw [show 19 = 19^1 by decide, sigma_power (by norm_num : Nat.Prime 19)]
      decide
    have c2 := @sigma_product 675 19 1240 20 (by decide) c1 h2
    norm_num1 at c2
    have h3 : ArithmeticFunction.sigma 1 31 = 32 := by
      rw [show 31 = 31^1 by decide, sigma_power (by norm_num : Nat.Prime 31)]
      decide
    have c3 := @sigma_product 12825 31 24800 32 (by decide) c2 h3
    norm_num1 at c3
    exact @has_ratio 397575 793600 c3 (by decide) (by decide)
  · have h0 : ArithmeticFunction.sigma 1 81 = 121 := by
      rw [show 81 = 3^4 by decide, sigma_power (by norm_num : Nat.Prime 3)]
      decide
    have h1 : ArithmeticFunction.sigma 1 121 = 133 := by
      rw [show 121 = 11^2 by decide, sigma_power (by norm_num : Nat.Prime 11)]
      decide
    have c1 := @sigma_product 81 121 121 133 (by decide) h0 h1
    norm_num1 at c1
    have h2 : ArithmeticFunction.sigma 1 7 = 8 := by
      rw [show 7 = 7^1 by decide, sigma_power (by norm_num : Nat.Prime 7)]
      decide
    have c2 := @sigma_product 9801 7 16093 8 (by decide) c1 h2
    norm_num1 at c2
    have h3 : ArithmeticFunction.sigma 1 361 = 381 := by
      rw [show 361 = 19^2 by decide, sigma_power (by norm_num : Nat.Prime 19)]
      decide
    have c3 := @sigma_product 68607 361 128744 381 (by decide) c2 h3
    norm_num1 at c3
    have h4 : ArithmeticFunction.sigma 1 127 = 128 := by
      rw [show 127 = 127^1 by decide, sigma_power (by norm_num : Nat.Prime 127)]
      decide
    have c4 := @sigma_product 24767127 127 49051464 128 (by decide) c3 h4
    norm_num1 at c4
    exact @has_ratio 3145425129 6278587392 c4 (by decide) (by decide)
  · have h0 : ArithmeticFunction.sigma 1 243 = 364 := by
      rw [show 243 = 3^5 by decide, sigma_power (by norm_num : Nat.Prime 3)]
      decide
    have h1 : ArithmeticFunction.sigma 1 49 = 57 := by
      rw [show 49 = 7^2 by decide, sigma_power (by norm_num : Nat.Prime 7)]
      decide
    have c1 := @sigma_product 243 49 364 57 (by decide) h0 h1
    norm_num1 at c1
    have h2 : ArithmeticFunction.sigma 1 13 = 14 := by
      rw [show 13 = 13^1 by decide, sigma_power (by norm_num : Nat.Prime 13)]
      decide
    have c2 := @sigma_product 11907 13 20748 14 (by decide) c1 h2
    norm_num1 at c2
    have h3 : ArithmeticFunction.sigma 1 361 = 381 := by
      rw [show 361 = 19^2 by decide, sigma_power (by norm_num : Nat.Prime 19)]
      decide
    have c3 := @sigma_product 154791 361 290472 381 (by decide) c2 h3
    norm_num1 at c3
    have h4 : ArithmeticFunction.sigma 1 127 = 128 := by
      rw [show 127 = 127^1 by decide, sigma_power (by norm_num : Nat.Prime 127)]
      decide
    have c4 := @sigma_product 55879551 127 110669832 128 (by decide) c3 h4
    norm_num1 at c4
    exact @has_ratio 7096702977 14165738496 c4 (by decide) (by decide)
  · have h0 : ArithmeticFunction.sigma 1 59049 = 88573 := by
      rw [show 59049 = 3^10 by decide, sigma_power (by norm_num : Nat.Prime 3)]
      decide
    have h1 : ArithmeticFunction.sigma 1 19 = 20 := by
      rw [show 19 = 19^1 by decide, sigma_power (by norm_num : Nat.Prime 19)]
      decide
    have c1 := @sigma_product 59049 19 88573 20 (by decide) h0 h1
    norm_num1 at c1
    have h2 : ArithmeticFunction.sigma 1 5 = 6 := by
      rw [show 5 = 5^1 by decide, sigma_power (by norm_num : Nat.Prime 5)]
      decide
    have c2 := @sigma_product 1121931 5 1771460 6 (by decide) c1 h2
    norm_num1 at c2
    have h3 : ArithmeticFunction.sigma 1 23 = 24 := by
      rw [show 23 = 23^1 by decide, sigma_power (by norm_num : Nat.Prime 23)]
      decide
    have c3 := @sigma_product 5609655 23 10628760 24 (by decide) c2 h3
    norm_num1 at c3
    have h4 : ArithmeticFunction.sigma 1 3851 = 3852 := by
      rw [show 3851 = 3851^1 by decide, sigma_power (by norm_num : Nat.Prime 3851)]
      decide
    have c4 := @sigma_product 129022065 3851 255090240 3852 (by decide) c3 h4
    norm_num1 at c4
    have h5 : ArithmeticFunction.sigma 1 107 = 108 := by
      rw [show 107 = 107^1 by decide, sigma_power (by norm_num : Nat.Prime 107)]
      decide
    have c5 := @sigma_product 496863972315 107 982607604480 108 (by decide) c4 h5
    norm_num1 at c5
    exact @has_ratio 53164445037705 106121621283840 c5 (by decide) (by decide)
  · have h0 : ArithmeticFunction.sigma 1 729 = 1093 := by
      rw [show 729 = 3^6 by decide, sigma_power (by norm_num : Nat.Prime 3)]
      decide
    have h1 : ArithmeticFunction.sigma 1 19 = 20 := by
      rw [show 19 = 19^1 by decide, sigma_power (by norm_num : Nat.Prime 19)]
      decide
    have c1 := @sigma_product 729 19 1093 20 (by decide) h0 h1
    norm_num1 at c1
    have h2 : ArithmeticFunction.sigma 1 5 = 6 := by
      rw [show 5 = 5^1 by decide, sigma_power (by norm_num : Nat.Prime 5)]
      decide
    have c2 := @sigma_product 13851 5 21860 6 (by decide) c1 h2
    norm_num1 at c2
    have h3 : ArithmeticFunction.sigma 1 1093 = 1094 := by
      rw [show 1093 = 1093^1 by decide, sigma_power (by norm_num : Nat.Prime 1093)]
      decide
    have c3 := @sigma_product 69255 1093 131160 1094 (by decide) c2 h3
    norm_num1 at c3
    have h4 : ArithmeticFunction.sigma 1 547 = 548 := by
      rw [show 547 = 547^1 by decide, sigma_power (by norm_num : Nat.Prime 547)]
      decide
    have c4 := @sigma_product 75695715 547 143489040 548 (by decide) c3 h4
    norm_num1 at c4
    have h5 : ArithmeticFunction.sigma 1 137 = 138 := by
      rw [show 137 = 137^1 by decide, sigma_power (by norm_num : Nat.Prime 137)]
      decide
    have c5 := @sigma_product 41405556105 137 78631993920 138 (by decide) c4 h5
    norm_num1 at c5
    have h6 : ArithmeticFunction.sigma 1 23 = 24 := by
      rw [show 23 = 23^1 by decide, sigma_power (by norm_num : Nat.Prime 23)]
      decide
    have c6 := @sigma_product 5672561186385 23 10851215160960 24 (by decide) c5 h6
    norm_num1 at c6
    exact @has_ratio 130468907286855 260429163863040 c6 (by decide) (by decide)
  · have h0 : ArithmeticFunction.sigma 1 81 = 121 := by
      rw [show 81 = 3^4 by decide, sigma_power (by norm_num : Nat.Prime 3)]
      decide
    have h1 : ArithmeticFunction.sigma 1 121 = 133 := by
      rw [show 121 = 11^2 by decide, sigma_power (by norm_num : Nat.Prime 11)]
      decide
    have c1 := @sigma_product 81 121 121 133 (by decide) h0 h1
    norm_num1 at c1
    have h2 : ArithmeticFunction.sigma 1 7 = 8 := by
      rw [show 7 = 7^1 by decide, sigma_power (by norm_num : Nat.Prime 7)]
      decide
    have c2 := @sigma_product 9801 7 16093 8 (by decide) c1 h2
    norm_num1 at c2
    have h3 : ArithmeticFunction.sigma 1 130321 = 137561 := by
      rw [show 130321 = 19^4 by decide, sigma_power (by norm_num : Nat.Prime 19)]
      decide
    have c3 := @sigma_product 68607 130321 128744 137561 (by decide) c2 h3
    norm_num1 at c3
    have h4 : ArithmeticFunction.sigma 1 151 = 152 := by
      rw [show 151 = 151^1 by decide, sigma_power (by norm_num : Nat.Prime 151)]
      decide
    have c4 := @sigma_product 8940932847 151 17710153384 152 (by decide) c3 h4
    norm_num1 at c4
    have h5 : ArithmeticFunction.sigma 1 911 = 912 := by
      rw [show 911 = 911^1 by decide, sigma_power (by norm_num : Nat.Prime 911)]
      decide
    have c5 := @sigma_product 1350080859897 911 2691943314368 912 (by decide) c4 h5
    norm_num1 at c5
    exact @has_ratio 1229923663366167 2455052302703616 c5 (by decide) (by decide)
  · have h0 : ArithmeticFunction.sigma 1 243 = 364 := by
      rw [show 243 = 3^5 by decide, sigma_power (by norm_num : Nat.Prime 3)]
      decide
    have h1 : ArithmeticFunction.sigma 1 49 = 57 := by
      rw [show 49 = 7^2 by decide, sigma_power (by norm_num : Nat.Prime 7)]
      decide
    have c1 := @sigma_product 243 49 364 57 (by decide) h0 h1
    norm_num1 at c1
    have h2 : ArithmeticFunction.sigma 1 13 = 14 := by
      rw [show 13 = 13^1 by decide, sigma_power (by norm_num : Nat.Prime 13)]
      decide
    have c2 := @sigma_product 11907 13 20748 14 (by decide) c1 h2
    norm_num1 at c2
    have h3 : ArithmeticFunction.sigma 1 130321 = 137561 := by
      rw [show 130321 = 19^4 by decide, sigma_power (by norm_num : Nat.Prime 19)]
      decide
    have c3 := @sigma_product 154791 130321 290472 137561 (by decide) c2 h3
    norm_num1 at c3
    have h4 : ArithmeticFunction.sigma 1 151 = 152 := by
      rw [show 151 = 151^1 by decide, sigma_power (by norm_num : Nat.Prime 151)]
      decide
    have c4 := @sigma_product 20172517911 151 39957618792 152 (by decide) c3 h4
    norm_num1 at c4
    have h5 : ArithmeticFunction.sigma 1 911 = 912 := by
      rw [show 911 = 911^1 by decide, sigma_power (by norm_num : Nat.Prime 911)]
      decide
    have c5 := @sigma_product 3046050204561 911 6073558056384 912 (by decide) c4 h5
    norm_num1 at c5
    exact @has_ratio 2774951736355071 5539084947422208 c5 (by decide) (by decide)



theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230148.main := by
  intro h1 h2
  ext n
  constructor
  · rintro ⟨hn,he⟩
    by_cases small : n ≤ 10^24
    · exact h1 n hn small (cross hn he)
    · exact (above_cap hn he (by omega) h2).elim
  · intro h
    refine ⟨?_, listed_ratio n h⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    omega

end OMA.R_oeis_a230148_R1
