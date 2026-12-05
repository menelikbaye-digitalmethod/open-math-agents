import OMAReductions.R_oeis_a110073_R1

-- Reduction oeis-a110073.R1.H1.R1 of step oeis-a110073.R1.H1
-- Credit: @jknollm

/-!
A solution above 76 that fails divisibility by ten falls into one of three
branches. Odd solutions need at least three distinct prime divisors. For
an even solution, split off its power of two. Its odd part is either prime
with a two-adic exponent at least three, or has at least two distinct prime
divisors. In both even branches each odd prime divisor exceeds the divisor
sum of the power of two.
-/

namespace OMA.R_oeis_a110073_R1_H1_R1
open ArithmeticFunction Finset

private theorem sigma_mod_of_prime_mod_one {p modulus : ℕ} (hp : p.Prime) (h : p ≡ 1 [MOD modulus]) (e : ℕ) :
    sigma 1 (p ^ e) ≡ e + 1 [MOD modulus] := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simpa using (Nat.ModEq.refl (n := modulus) 1)
  | succ e ih =>
    rw [sum_range_succ]
    have hpow : p ^ (e + 1) ≡ 1 [MOD modulus] := by simpa using h.pow (e + 1)
    exact ih.add hpow

private theorem sigma_prime_power_mod_self {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) ≡ 1 [MOD p] := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simpa using (Nat.ModEq.refl (n := p) 1)
  | succ e ih =>
    rw [sum_range_succ]
    have hz : p ≡ 0 [MOD p] := by simp [Nat.ModEq]
    simpa using ih.add (hz.pow (e + 1))

private theorem sigma_two_power (a : ℕ) : sigma 1 (2 ^ a) + 1 = 2 ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => decide
  | succ a ih => rw [sum_range_succ, pow_succ]; omega

private theorem totient_mul_two_power (a t : ℕ) (ht : Even t) :
    (2 ^ a * t).totient = 2 ^ a * t.totient := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, Nat.totient_two_mul_of_even (ht.mul_left _), ih, ← mul_assoc]

private theorem even_part_equation {a m : ℕ} (ha : 1 ≤ a) (hm : 2 < m) (ho : Odd m)
    (heq : sigma 1 (2 ^ a * m) + (2 ^ a * m).totient.totient = 2 * (2 ^ a * m)) :
    (2 ^ (a + 1) - 1) * sigma 1 m + 2 ^ (a - 1) * m.totient.totient = 2 ^ (a + 1) * m := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
  have hcop := ho.coprime_two_left.pow_left (b + 1)
  have hs := sigma_two_power (b + 1)
  have hs' : sigma 1 (2 ^ (b + 1)) = 2 ^ (b + 1 + 1) - 1 := by omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hs', Nat.totient_mul hcop,
    Nat.totient_prime_pow_succ Nat.prime_two, show (2 - 1 : ℕ) = 1 by decide, mul_one,
    totient_mul_two_power _ _ (Nat.totient_even hm),
    show 2 * (2 ^ (b + 1) * m) = 2 ^ (b + 1 + 1) * m by rw [pow_succ']; ring] at heq
  simpa only [Nat.add_sub_cancel] using heq

private theorem prime_even_part_equation {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hpo : Odd p)
    (heq : sigma 1 (2 ^ a * p) + (2 ^ a * p).totient.totient = 2 * (2 ^ a * p)) :
    p = 2 ^ (a + 1) - 1 + 2 ^ (a - 1) * (p - 1).totient := by
  have h2 := Nat.odd_iff.mp hpo
  have h := even_part_equation ha (by have := hp.two_le; omega) hpo heq
  have hpow := Nat.two_pow_pos (a + 1)
  have hs : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  rw [hs, Nat.totient_prime hp] at h
  have hn : 2 ^ (a + 1) - 1 + 1 = 2 ^ (a + 1) := by omega
  have hn' := congrArg (fun n : ℕ => n * p) hn
  simp only [Nat.add_mul, one_mul] at hn'
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

private theorem totient_bound_of_prime_dvd {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    n.totient ≤ n - n / p := by
  rw [Nat.totient_eq_card_coprime]
  have hsub : {i ∈ range n | n.Coprime i} ⊆ {i ∈ range n | ¬ p ∣ i} := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hr, hc⟩
    refine mem_filter.mpr ⟨hr, ?_⟩
    exact (hp.coprime_iff_not_dvd).mp (hc.coprime_dvd_left hd)
  have hcomp : {i ∈ range n | ¬ p ∣ i}.card + {i ∈ range n | p ∣ i}.card = n := by
    simpa [add_comm] using (card_filter_add_card_filter_not (s := range n) (p := fun i => p ∣ i))
  have hcount : n / p ≤ {i ∈ range n | p ∣ i}.card := by
    have hinj : Set.InjOn (fun i : ℕ => p * i) (↑(range (n / p))) := by
      intro x hx y hy hxy
      exact (Nat.eq_of_mul_eq_mul_left hp.pos hxy)
    have hmap : (range (n / p)).image (fun i => p * i) ⊆ {i ∈ range n | p ∣ i} := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
      exact (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp.pos).trans_le (Nat.mul_div_le _ _)
    simpa [card_image_of_injOn hinj] using card_le_card hmap
  exact (card_le_card hsub).trans (by omega)

private theorem two_times_prime {p : ℕ} (hp : p.Prime) (hpo : Odd p)
    (heq : sigma 1 (2 * p) + (2 * p).totient.totient = 2 * (2 * p)) : p = 5 := by
  have he : sigma 1 (2 ^ 1 * p) + (2 ^ 1 * p).totient.totient = 2 * (2 ^ 1 * p) := by
    simpa using heq
  have h := prime_even_part_equation (by decide : 1 ≤ 1) hp hpo he
  norm_num at h
  have hp2 := Nat.odd_iff.mp hpo
  have hφ := totient_bound_of_prime_dvd Nat.prime_two (show 2 ∣ p - 1 by omega)
  have hl := hp.two_le
  have hcase : p = 3 ∨ p = 5 := by omega
  rcases hcase with rfl | h
  · exfalso
    exact (by decide : sigma 1 (2*3) + (2*3 : ℕ).totient.totient ≠ 2*(2*3)) heq
  · exact h

private theorem odd_defect_three {s : ℕ} (ho : Odd s) (h : s = s.totient + 3) : s = 9 := by
  obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  obtain ⟨k, hk⟩ := hr_dvd
  have hk0 : k ≠ 0 := fun hz => by simp [hz] at hk; omega
  have hk1 : k ≠ 1 := fun h1 => by
    have hsr : s = r := by simpa [h1] using hk
    rw [hsr, Nat.totient_prime hr] at h
    have := hr.two_le
    omega
  have hko : Odd k := (Nat.odd_mul.mp (hk ▸ ho)).2
  have hkl : 3 ≤ k := by have := Nat.odd_iff.mp hko; omega
  have hrdiv := totient_bound_of_prime_dvd hr (show r ∣ s from ⟨k, hk⟩)
  have hd : s / r = k := by rw [hk, Nat.mul_div_cancel_left _ hr.pos]
  rw [hd] at hrdiv
  have hks : k ≤ s := hd ▸ Nat.div_le_self s r
  have hk3 : k = 3 := by omega
  have hs3 : 3 ∣ s := ⟨r, by rw [hk, hk3, Nat.mul_comm]⟩
  rw [hk3] at hk
  have h3 := totient_bound_of_prime_dvd Nat.prime_three hs3
  have hd3 : s / 3 = r := by rw [hk, Nat.mul_div_cancel _ (by decide : 0 < 3)]
  rw [hd3] at h3
  have hrs : r ≤ s := hd3 ▸ Nat.div_le_self s 3
  have hr_evenfree := Nat.odd_iff.mp ((Nat.odd_mul.mp (hk ▸ ho)).1)
  have hr2 := hr.two_le
  have hr3 : r = 3 := by omega
  omega

private theorem four_times_prime {p : ℕ} (hp : p.Prime) (hpo : Odd p)
    (heq : sigma 1 (4 * p) + (4 * p).totient.totient = 2 * (4 * p)) : p = 19 := by
  have he : sigma 1 (2 ^ 2 * p) + (2 ^ 2 * p).totient.totient = 2 * (2 ^ 2 * p) := by
    simpa using heq
  have h := prime_even_part_equation (by decide : 1 ≤ 2) hp hpo he
  norm_num at h
  obtain ⟨k, hk⟩ := Nat.totient_even (show 2 < p - 1 by omega)
  let s := 2 * k + 3
  have hs : p = 2 * s + 1 := by dsimp [s]; omega
  have hso : Odd s := ⟨k+1, by dsimp [s]; omega⟩
  have htot : (p - 1).totient = s.totient := by
    rw [show p - 1 = 2 * s by omega, Nat.totient_two_mul_of_odd hso]
  rw [htot] at h
  have h9 := odd_defect_three hso (by omega)
  omega

private theorem powers_two_at_most_four {a : ℕ}
    (heq : sigma 1 (2 ^ a) + (2 ^ a : ℕ).totient.totient = 2 * 2 ^ a) : a ≤ 2 := by
  have hs := sigma_two_power a
  have hφ : (2 ^ a : ℕ).totient.totient = 1 := by rw [pow_succ'] at hs; omega
  rcases Nat.totient_eq_one_iff.mp hφ with h | h
  · rcases Nat.totient_eq_one_iff.mp h with h1 | h2
    · by_contra hn
      have hv : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ a)
      omega
    · by_contra hn
      have hv : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ a)
      omega
  · by_contra hn
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 3 := ⟨a - 3, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
    have hv : 4 ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ b + 2)
    omega

private theorem sigma_prime_power_geometric {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * sigma 1 (p ^ e) + 1 = p * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have hp' : 1 + (p - 1) = p := by have := hp.two_le; omega
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [sum_range_succ, Nat.mul_add]
    calc
      _ = p * p ^ e + (p - 1) * p ^ (e + 1) := by omega
      _ = (1 + (p - 1)) * p ^ (e + 1) := by rw [Nat.add_mul, one_mul, pow_succ']
      _ = _ := by rw [hp']

private theorem sigma_two_prime_power_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (a b : ℕ) :
    ((p - 1) * (q - 1)) * sigma 1 (p ^ a * q ^ b) < (p * q) * (p ^ a * q ^ b) := by
  have hc : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have ha := sigma_prime_power_geometric hp a
  have hb := sigma_prime_power_geometric hq b
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left a).pow_right b)]
  calc
    _ = ((p - 1) * sigma 1 (p ^ a)) * ((q - 1) * sigma 1 (q ^ b)) := by ring
    _ ≤ (p * p ^ a) * ((q - 1) * sigma 1 (q ^ b)) := Nat.mul_le_mul_right _ (by omega)
    _ < (p * p ^ a) * (q * q ^ b) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hp.pos (Nat.pow_pos hp.pos))
    _ = _ := by ring

private theorem sigma_ratio_bound {s t n u v : ℕ} (h : s * sigma 1 n < t * n)
    (hr : u * t ≤ v * s) (hu : 0 < u) (hs : 0 < s) : u * sigma 1 n < v * n := by
  apply (Nat.mul_lt_mul_left hs).mp
  calc
    _ = u * (s * sigma 1 n) := by ring
    _ < u * (t * n) := Nat.mul_lt_mul_of_pos_left h hu
    _ = (u * t) * n := by ring
    _ ≤ (v * s) * n := Nat.mul_le_mul_right n hr
    _ = _ := by ring

private theorem iterated_totient_le_half {n : ℕ} (hn : 2 < n) : 2 * n.totient.totient ≤ n.totient := by
  obtain ⟨k, hk⟩ := Nat.totient_even hn
  have h2 : 2 ∣ n.totient := ⟨k, by omega⟩
  have h := totient_bound_of_prime_dvd Nat.prime_two h2
  omega

private theorem totient_le_two_thirds {n : ℕ} (hd : 3 ∣ n) : 3 * n.totient ≤ 2 * n := by
  have h := totient_bound_of_prime_dvd Nat.prime_three hd
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at h
  rw [hk]
  omega

private theorem large_odd_prime_factors {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (horder : p < q) (ha : 0 < a) (_hb : 0 < b) :
    sigma 1 (p ^ a * q ^ b) + (p ^ a * q ^ b).totient.totient < 2 * (p ^ a * q ^ b) := by
  let n := p ^ a * q ^ b
  have hq7 : 7 ≤ q := by
    have hqne : q ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hq)
    omega
  have hp' : 4 * p ≤ 5 * (p - 1) := by omega
  have hq' : 6 * q ≤ 7 * (q - 1) := by omega
  have hscale : 24 * (p*q) ≤ 35 * ((p - 1) * (q - 1)) := by
    calc
      _ = (4*p) * (6*q) := by ring
      _ ≤ (5*(p-1)) * (7*(q-1)) := Nat.mul_le_mul hp' hq'
      _ = _ := by ring
  have hs := sigma_ratio_bound (sigma_two_prime_power_bound hp hq horder.ne a b)
    hscale (by decide : 0 < 24) (Nat.mul_pos (by omega) (by omega))
  have hn : 2 < n := by
    have hp' := dvd_pow_self p ha.ne'
    have hp'' := hp'.trans (dvd_mul_right (p^a) (q^b))
    have hpos : 0 < n := by dsimp [n]; positivity
    have := Nat.le_of_dvd hpos hp''
    omega
  have hh := (iterated_totient_le_half hn).trans (Nat.totient_le n)
  change 24 * sigma 1 n < 35 * n at hs
  change sigma 1 n + n.totient.totient < 2 * n
  omega

private theorem three_and_large_prime {q a b : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q)
    (ha : 0 < a) (_hb : 0 < b) :
    sigma 1 (3 ^ a * q ^ b) + (3 ^ a * q ^ b).totient.totient < 2 * (3 ^ a * q ^ b) := by
  let n := 3 ^ a * q ^ b
  have hscale : 20 * (3 * q) ≤ 33 * ((3 - 1) * (q - 1)) := by omega
  have hpos : 0 < (3 - 1) * (q - 1) := Nat.mul_pos (by decide) (by omega)
  have hs := sigma_ratio_bound (sigma_two_prime_power_bound Nat.prime_three hq (by omega) a b)
    hscale (by decide : 0 < 20) hpos
  have hd : 3 ∣ n := (dvd_pow_self 3 ha.ne').trans (dvd_mul_right _ _)
  have hn : 2 < n := by
    have hpos : 0 < n := by dsimp [n]; positivity
    have := Nat.le_of_dvd hpos hd
    omega
  have hh := iterated_totient_le_half hn
  have ht := totient_le_two_thirds hd
  change 20 * sigma 1 n < 33 * n at hs
  change sigma 1 n + n.totient.totient < 2 * n
  omega

private theorem phi_three_seven (a b : ℕ) :
    (3 ^ (a + 1) * 7 ^ (b + 1) : ℕ).totient.totient = 4 * 3 ^ a * (7 ^ b : ℕ).totient := by
  have hc : Nat.Coprime 3 7 := by decide
  have hc' : Nat.Coprime 4 (3 ^ (a + 1) * 7 ^ b) :=
    ((by decide : Nat.Coprime 4 3).pow_right _).mul_right ((by decide : Nat.Coprime 4 7).pow_right _)
  rw [Nat.totient_mul ((hc.pow_left _).pow_right _), Nat.totient_prime_pow_succ Nat.prime_three,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  norm_num only [Nat.reduceSub]
  rw [show 3 ^ a * 2 * (7 ^ b * 6) = 4 * (3 ^ (a + 1) * 7 ^ b) by rw [pow_succ]; ring,
    Nat.totient_mul hc', Nat.totient_mul ((hc.pow_left _).pow_right _),
    Nat.totient_prime_pow_succ Nat.prime_three, show Nat.totient 4 = 2 by decide]
  norm_num only [Nat.reduceSub]
  ring

private theorem three_and_seven (a b : ℕ) :
    sigma 1 (3 ^ (a + 1) * 7 ^ (b + 1)) + (3 ^ (a + 1) * 7 ^ (b + 1)).totient.totient <
      2 * (3 ^ (a + 1) * 7 ^ (b + 1)) := by
  let n := 3 ^ (a + 1) * 7 ^ (b + 1)
  have h := sigma_two_prime_power_bound Nat.prime_three (by decide : Nat.Prime 7)
    (by decide : (3 : ℕ) ≠ 7) (a + 1) (b + 1)
  change 12 * sigma 1 n < 21 * n at h
  have hφ : 21 * n.totient.totient ≤ 4 * n := by
    dsimp [n]
    rw [phi_three_seven]
    calc
      _ ≤ 21 * (4 * 3 ^ a * 7 ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.totient_le _))
      _ = _ := by rw [pow_succ (n := a), pow_succ (n := b)]; ring
  change sigma 1 n + n.totient.totient < 2 * n
  omega

private theorem phi_three_five (a b : ℕ) :
    (3 ^ (a + 1) * 5 ^ (b + 1) : ℕ).totient.totient = 4 * (3 ^ a : ℕ).totient * (5 ^ b : ℕ).totient := by
  have hc : Nat.Coprime 3 5 := by decide
  have hc' : Nat.Coprime 8 (3 ^ a * 5 ^ b) :=
    ((by decide : Nat.Coprime 8 3).pow_right _).mul_right ((by decide : Nat.Coprime 8 5).pow_right _)
  rw [Nat.totient_mul ((hc.pow_left _).pow_right _), Nat.totient_prime_pow_succ Nat.prime_three,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  norm_num only [Nat.reduceSub]
  rw [show 3 ^ a * 2 * (5 ^ b * 4) = 8 * (3 ^ a * 5 ^ b) by ring,
    Nat.totient_mul hc', Nat.totient_mul ((hc.pow_left _).pow_right _),
    show Nat.totient 8 = 4 by decide]
  ring

private theorem three_times_five_power (b : ℕ) :
    sigma 1 (3 * 5 ^ (b + 1)) + (3 * 5 ^ (b + 1)).totient.totient < 2 * (3 * 5 ^ (b + 1)) := by
  have hp : Nat.Prime 5 := by decide
  have hσ := sigma_prime_power_geometric hp (b + 1)
  change 4 * sigma 1 (5 ^ (b + 1)) + 1 = 5 * 5 ^ (b + 1) at hσ
  rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right _),
    show sigma 1 3 = 4 by decide]
  have hφ := phi_three_five 0 b
  simp only [Nat.zero_add, pow_one, pow_zero, Nat.totient_one, mul_one] at hφ
  rw [hφ, pow_succ (n := b)] at *
  have hle := Nat.totient_le (5 ^ b)
  omega

private theorem five_times_three_power (a : ℕ) :
    sigma 1 (3 ^ (a + 2) * 5) + (3 ^ (a + 2) * 5).totient.totient < 2 * (3 ^ (a + 2) * 5) := by
  have hσ := sigma_prime_power_geometric Nat.prime_three (a + 2)
  change 2 * sigma 1 (3 ^ (a + 2)) + 1 = 3 * 3 ^ (a + 2) at hσ
  rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_left _),
    show sigma 1 5 = 6 by decide]
  have hφ := phi_three_five (a + 1) 0
  simp only [Nat.zero_add, pow_one, pow_zero, Nat.totient_one, mul_one] at hφ
  rw [hφ, Nat.totient_prime_pow_succ Nat.prime_three]
  rw [show 3 ^ (a + 2) = 9 * 3 ^ a by rw [pow_succ, pow_succ]; ring] at *
  omega

private theorem three_five_high_exponents (a b : ℕ) :
    sigma 1 (3 ^ (a + 2) * 5 ^ (b + 2)) + (3 ^ (a + 2) * 5 ^ (b + 2)).totient.totient ≠
      2 * (3 ^ (a + 2) * 5 ^ (b + 2)) := by
  let u := 3 ^ (a + 2)
  let v := 5 ^ (b + 2)
  intro heq
  have hcop : Nat.Coprime u v := ((by decide : Nat.Coprime 3 5).pow_left _).pow_right _
  change sigma 1 (u * v) + (u * v).totient.totient = 2 * (u * v) at heq
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at heq
  have hσu : 2 * sigma 1 u + 1 = 3 * u := sigma_prime_power_geometric Nat.prime_three _
  have hσv : 4 * sigma 1 v + 1 = 5 * v := sigma_prime_power_geometric (by decide : Nat.Prime 5) _
  have hprod := congrArg₂ (fun x y : ℕ => x * y) hσu hσv
  have hφ : 225 * (u * v).totient.totient = 32 * (u * v) := by
    dsimp [u, v]
    rw [phi_three_five (a + 1) (b + 1), Nat.totient_prime_pow_succ Nat.prime_three,
      Nat.totient_prime_pow_succ (by decide : Nat.Prime 5),
      show 3 ^ (a + 2) = 9 * 3 ^ a by rw [pow_succ, pow_succ]; ring,
      show 5 ^ (b + 2) = 25 * 5 ^ b by rw [pow_succ, pow_succ]; ring]
    norm_num only [Nat.reduceSub]
    ring
  have hpoly : 31 * (u * v) + 225 = 675 * u + 1125 * v := by
    have hSu := hσu
    have hSv := hσv
    nlinarith only [hprod, heq, hφ, hSu, hSv]
  have hu9 : 9 ≤ u := show (3 : ℕ)^2 ≤ 3^(a+2) from
    Nat.pow_le_pow_right (by decide) (show 2 ≤ a+2 by omega)
  have hv25 : 25 ≤ v := show (5 : ℕ)^2 ≤ 5^(b+2) from
    Nat.pow_le_pow_right (by decide) (show 2 ≤ b+2 by omega)
  have hu27 : 27 < u := by
    by_contra! hu
    have hmul : 31 * (u * v) ≤ 837 * v := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right v (by omega)
    omega
  have ha4 : 4 ≤ a + 2 := by
    by_contra! ha
    have h : u ≤ 27 := show (3 : ℕ)^(a+2) ≤ 3^3 from
      Nat.pow_le_pow_right (by decide) (show a+2 ≤ 3 by omega)
    omega
  have hu81 : 81 ≤ u := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha4
  have hnonneg : 1125 ≤ 31 * u := by omega
  have hmul := Nat.mul_le_mul_left (31 * u - 1125) hv25
  have hcancel : (31 * u - 1125) * v + 1125 * v = 31 * (u * v) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hnonneg, Nat.mul_assoc]
  have hu279 : u ≤ 279 := by omega
  have ha5 : a + 2 ≤ 5 := by
    by_contra! ha
    have h : 729 ≤ u := show (3 : ℕ)^6 ≤ 3^(a+2) from
      Nat.pow_le_pow_right (by decide) (show 6 ≤ a+2 by omega)
    omega
  have ha : a = 2 ∨ a = 3 := by omega
  rcases ha with rfl | rfl <;> norm_num [u] at hpoly <;> omega

private theorem three_and_five (a b : ℕ) :
    sigma 1 (3 ^ (a + 1) * 5 ^ (b + 1)) + (3 ^ (a + 1) * 5 ^ (b + 1)).totient.totient ≠
      2 * (3 ^ (a + 1) * 5 ^ (b + 1)) := by
  cases a with
  | zero => simpa using (three_times_five_power b).ne
  | succ a =>
    cases b with
    | zero => simpa using (five_times_three_power a).ne
    | succ b => exact three_five_high_exponents a b

private theorem no_odd_two_prime_powers {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqodd : Odd q) (horder : p < q) (ha : 0 < a) (hb : 0 < b) :
    sigma 1 (p ^ a * q ^ b) + (p ^ a * q ^ b).totient.totient ≠ 2 * (p ^ a * q ^ b) := by
  by_cases hp5 : 5 ≤ p
  · exact (large_odd_prime_factors hp hq hp5 horder ha hb).ne
  have hp3 : p = 3 := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
  subst p
  by_cases hq11 : 11 ≤ q
  · exact (three_and_large_prime hq hq11 ha hb).ne
  have hq57 : q = 5 ∨ q = 7 := by
    have hq' := Nat.odd_iff.mp hqodd
    have hq9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hq)
    omega
  obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  rcases hq57 with rfl | rfl
  · exact three_and_five a b
  · exact (three_and_seven a b).ne

private theorem prime_dvd_iterated_totient_of_cube {p n : ℕ} (hp : p.Prime) (h : p ^ 3 ∣ n) :
    p ∣ n.totient.totient := by
  have h1 := Nat.totient_dvd_of_dvd h
  rw [Nat.totient_prime_pow_succ hp] at h1
  have h' : p ^ 2 ∣ n.totient := (dvd_mul_right _ _).trans h1
  have h2 := Nat.totient_dvd_of_dvd h'
  rw [Nat.totient_prime_pow_succ hp, pow_one] at h2
  exact (dvd_mul_right _ _).trans h2

private theorem no_odd_prime_power {p e : ℕ} (hp : p.Prime) (hpo : Odd p) (he : 0 < e) :
    sigma 1 (p ^ e) + (p ^ e).totient.totient ≠ 2 * p ^ e := by
  intro heq
  have hp2 := hp.two_le
  have hpo' := Nat.odd_iff.mp hpo
  have hp3 : 3 ≤ p := by omega
  by_cases h3 : 3 ≤ e
  · have hpe : p ∣ p ^ e := dvd_pow_self _ he.ne'
    have hd := prime_dvd_iterated_totient_of_cube hp (pow_dvd_pow p h3)
    have hσ : p ∣ sigma 1 (p ^ e) := (Nat.dvd_add_left hd).mp (heq ▸ hpe.mul_left 2)
    have h := ((sigma_prime_power_mod_self hp e).dvd_iff dvd_rfl).mp hσ
    exact hp.ne_one (Nat.dvd_one.mp h)
  · have hcase : e = 1 ∨ e = 2 := by omega
    rcases hcase with rfl | rfl
    · rw [pow_one, sigma_one_apply, hp.sum_divisors, Nat.totient_prime hp] at heq
      have ht := Nat.totient_lt (p - 1) (by omega)
      omega
    · have h : sigma 1 (p ^ 2) ≡ 3 [MOD 2] :=
        sigma_mod_of_prime_mod_one hp hpo' 2
      have hφ : 2 < (p ^ 2).totient := by
        rw [Nat.totient_prime_pow_succ hp, pow_one]
        have hv := Nat.mul_le_mul hp3 (show 2 ≤ p - 1 by omega)
        omega
      obtain ⟨j, hj⟩ := Nat.totient_even hφ
      unfold Nat.ModEq at h
      omega

private theorem odd_prime_divisor {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (ho : Odd n) : Odd p := by
  apply Nat.odd_iff.mpr
  exact hp.eq_two_or_odd.resolve_left fun h => ho.not_two_dvd_nat (h ▸ hpn)

private theorem odd_solution_three_prime_factors {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (heq : sigma 1 n + n.totient.totient = 2 * n) : 3 ≤ n.primeFactors.card := by
  by_contra! hh
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hpos : 0 < n.primeFactors.card := card_pos.mpr ⟨p, hp.mem_primeFactors hpn hn0⟩
  have hc : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
  rcases hc with h1 | h2
  · obtain ⟨r, a, hr, ha, hra⟩ := (isPrimePow_nat_iff n).mp
      (isPrimePow_iff_card_primeFactors_eq_one.mpr h1)
    have hrn : r ∣ n := hra ▸ dvd_pow_self r ha.ne'
    have hro := odd_prime_divisor hr hrn ho
    exact no_odd_prime_power hr hro ha (hra.symm ▸ heq)
  · obtain ⟨r, s, hrs, hset⟩ := card_eq_two.mp h2
    have hrmem : r ∈ n.primeFactors := by simp [hset]
    have hsmem : s ∈ n.primeFactors := by simp [hset]
    obtain ⟨hr, hrn, _⟩ := Nat.mem_primeFactors.mp hrmem
    obtain ⟨hs, hsn, _⟩ := Nat.mem_primeFactors.mp hsmem
    have hr0 := hr.factorization_pos_of_dvd hn0 hrn
    have hs0 := hs.factorization_pos_of_dvd hn0 hsn
    have hro := odd_prime_divisor hr hrn ho
    have hso := odd_prime_divisor hs hsn ho
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    change ∏ q ∈ n.factorization.support, q ^ n.factorization q = n at hprod
    rw [Nat.support_factorization, hset, prod_insert (by simp [hrs]), prod_singleton] at hprod
    have he := hprod.symm ▸ heq
    rcases lt_or_gt_of_ne hrs with h | h
    · exact no_odd_two_prime_powers hr hs hro hso h hr0 hs0 he
    · exact no_odd_two_prime_powers hs hr hso hro h hs0 hr0 (by simpa [Nat.mul_comm] using he)

private theorem sigma_ge_own_and_quotient {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) (hm : 0 < m) :
    m + m / p ≤ sigma 1 m := by
  obtain ⟨k, rfl⟩ := hd
  rw [sigma_one_apply, Nat.mul_div_cancel_left _ hp.pos]
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm
  have hlt : k < p * k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
  have hsub : ({p*k, k} : Finset ℕ) ⊆ (p*k).divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors_self _ hm.ne'
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hm.ne'⟩
  have h := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rwa [sum_insert (by simp [hlt.ne']), sum_singleton] at h

private theorem odd_factor_lower_bound {a m : ℕ} (_ha : 1 ≤ a) (hm : 2 < m)
    (heq : (2 ^ (a + 1) - 1) * sigma 1 m + 2 ^ (a - 1) * m.totient.totient = 2 ^ (a + 1) * m)
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : 2 ^ (a + 1) - 1 < p := by
  let A : ℕ := 2 ^ (a + 1) - 1
  change A * sigma 1 m + 2 ^ (a - 1) * m.totient.totient = 2 ^ (a + 1) * m at heq
  change A < p
  by_contra! hle
  have hσ := sigma_ge_own_and_quotient hp hpm (by omega)
  obtain ⟨k, hk⟩ := hpm
  have hdiv : m / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv] at hσ
  have hmul : m ≤ A * k := hk ▸ Nat.mul_le_mul_right k hle
  have hA : A + 1 = 2 ^ (a + 1) := by
    have := Nat.two_pow_pos (a + 1)
    dsimp [A]
    omega
  have hl : 2 ^ (a + 1) * m ≤ A * sigma 1 m := by
    calc
      _ = A * m + m := by rw [← hA, Nat.add_mul, one_mul]
      _ ≤ A * m + A * k := Nat.add_le_add_left hmul _
      _ = A * (m + k) := by rw [Nat.mul_add]
      _ ≤ _ := Nat.mul_le_mul_left A hσ
  have hφ : 0 < m.totient.totient := Nat.totient_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hterm := Nat.mul_pos (Nat.two_pow_pos (a - 1)) hφ
  omega

private theorem no_even_composite_prime_power {a p e : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hpo : Odd p) (he : 2 ≤ e) (h : (2 ^ (a + 1) - 1) * sigma 1 (p ^ e) +
        2 ^ (a - 1) * (p ^ e).totient.totient = 2 ^ (a + 1) * p ^ e) : False := by
  let A := 2 ^ (a + 1) - 1
  have hm : 2 < p ^ e := by
    have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
    have hpow : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at hpow
    omega
  have hdiv : p ∣ p ^ e := dvd_pow_self _ (by omega)
  have hpA : A < p := odd_factor_lower_bound ha hm h hp hdiv
  change A * sigma 1 (p ^ e) + 2 ^ (a - 1) * (p ^ e).totient.totient = 2 ^ (a + 1) * p ^ e at h
  by_cases h3 : 3 ≤ e
  · have hφ := prime_dvd_iterated_totient_of_cube hp (pow_dvd_pow p h3)
    have hσ : p ∣ A * sigma 1 (p ^ e) :=
      (Nat.dvd_add_left (hφ.mul_left _)).mp (h ▸ hdiv.mul_left _)
    have hmod := (sigma_prime_power_mod_self hp e).mul_left A
    rw [mul_one] at hmod
    have hA := (hmod.dvd_iff dvd_rfl).mp hσ
    have hP : 4 ≤ 2 ^ (a + 1) := show (2 : ℕ) ^ 2 ≤ 2 ^ (a + 1) from
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpositive : 0 < A := by dsimp [A]; omega
    exact hpA.not_ge (Nat.le_of_dvd hpositive hA)
  · have he2 : e = 2 := by omega
    subst e
    have hs := sigma_mod_of_prime_mod_one hp
      (Nat.odd_iff.mp hpo : p ≡ 1 [MOD 2]) 2
    have hA : A ≡ 1 [MOD 2] := by
      dsimp [A]
      rw [pow_succ']
      have := Nat.two_pow_pos a
      unfold Nat.ModEq
      omega
    have hodd := hA.mul hs
    have hφ : 2 < (p ^ 2).totient := by
      rw [Nat.totient_prime_pow_succ hp, pow_one]
      have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
      have hv := Nat.mul_le_mul hp3 (show 2 ≤ p - 1 by omega)
      omega
    obtain ⟨k, hk⟩ := Nat.totient_even hφ
    rw [hk, show 2 ^ (a - 1) * (k + k) = 2 * (2 ^ (a - 1) * k) by ring,
      show 2 ^ (a + 1) * p ^ 2 = 2 * (2 ^ a * p ^ 2) by rw [pow_succ' (n := a)]; ring] at h
    unfold Nat.ModEq at hodd
    omega

private theorem prime_cofactor_two_power_dvd {a p : ℕ} (ha : 1 ≤ a) (hp7 : 3 < p)
    (h : p = 2 ^ (a + 1) - 1 + 2 ^ (a - 1) * (p - 1).totient) : 2 ^ a ∣ p + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨k, hk⟩ := Nat.totient_even (show 2 < p - 1 by omega)
  have hsum : p + 1 = 2 ^ (b + 1 + 1) + 2 ^ b * (p - 1).totient := by
    have := Nat.two_pow_pos (b + 1 + 1)
    simpa only [Nat.add_sub_cancel] using (show p + 1 = 2 ^ (b + 1 + 1) +
      2 ^ (b + 1 - 1) * (p - 1).totient by omega)
  refine ⟨2 + k, ?_⟩
  rw [hsum, hk, pow_succ (n := b + 1), pow_succ (n := b)]
  ring

/-- Odd solutions must have at least three distinct prime divisors. -/
def H1 : Prop := ∀ n : ℕ, 76 < n → Odd n → 3 ≤ n.primeFactors.card →
  sigma 1 n + n.totient.totient ≠ 2 * n

/-- The remaining even branch with an odd prime cofactor. -/
def H2 : Prop := ∀ a p : ℕ, 3 ≤ a → p.Prime → ¬ 5 ∣ p →
  2 ^ (a + 1) - 1 < p → 2 ^ a ∣ p + 1 →
  p ≠ 2 ^ (a + 1) - 1 + 2 ^ (a - 1) * (p - 1).totient

/-- The remaining even branch with at least two distinct odd prime divisors. -/
def H3 : Prop := ∀ a m : ℕ, 1 ≤ a → 2 < m → 76 < 2 ^ a * m → Odd m → ¬ 5 ∣ m →
  ¬ IsPrimePow m → (∀ p, p.Prime → p ∣ m → 2 ^ (a + 1) - 1 < p) →
  (2 ^ (a + 1) - 1) * sigma 1 m + 2 ^ (a - 1) * m.totient.totient ≠ 2 ^ (a + 1) * m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a110073_R1.H1 := by
  intro hodd hprime hcomposite n hn hs
  have he : sigma 1 n + n.totient.totient = 2 * n := by
    zify
    omega
  by_cases ho : Odd n
  · exact False.elim (hodd n hn ho (odd_solution_three_prime_factors (by omega) ho he) he)
  obtain ⟨a, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have ha : 1 ≤ a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    have heq : n = m := by simpa [ha0] using hfac
    exact ho (heq.symm ▸ hm)
  subst n
  by_cases h5 : 5 ∣ m
  · exact Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) h5
  exfalso
  by_cases hm1 : m = 1
  · subst m
    simp only [mul_one] at he hn
    have ha2 := powers_two_at_most_four he
    have h4 : 2 ^ a ≤ (2 : ℕ) ^ 2 := Nat.pow_le_pow_right (by decide) ha2
    omega
  have hm3 : 2 < m := by have := Nat.odd_iff.mp hm; omega
  have heven := even_part_equation ha hm3 hm he
  have hbound (p : ℕ) (hp : p.Prime) (hp' : p ∣ m) := odd_factor_lower_bound ha hm3 heven hp hp'
  by_cases hp : m.Prime
  · by_cases ha3 : 3 ≤ a
    · have hpm := hbound m hp dvd_rfl
      have hpow : 4 ≤ 2 ^ (a + 1) := show (2 : ℕ) ^ 2 ≤ 2 ^ (a + 1) from
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpe := prime_even_part_equation ha hp hm he
      exact hprime a m ha3 hp h5 hpm (prime_cofactor_two_power_dvd ha (by omega) hpe) hpe
    · have hcase : a = 1 ∨ a = 2 := by omega
      rcases hcase with rfl | rfl
      · have he' : sigma 1 (2 * m) + (2 * m).totient.totient = 2 * (2 * m) := by simpa using he
        have hm5 := two_times_prime hp hm he'
        omega
      · have he' : sigma 1 (4 * m) + (4 * m).totient.totient = 2 * (4 * m) := he
        have hm19 := four_times_prime hp hm he'
        omega
  · have hnpp : ¬ IsPrimePow m := by
      intro hpow
      obtain ⟨p, e, hpp, he0, hpm⟩ := (isPrimePow_nat_iff m).mp hpow
      have hpo := odd_prime_divisor hpp (hpm ▸ dvd_pow_self p he0.ne') hm
      have he2 : 2 ≤ e := by
        by_contra! hl
        have he1 : e = 1 := by omega
        rw [he1, pow_one] at hpm
        exact hp (hpm ▸ hpp)
      exact no_even_composite_prime_power ha hpp hpo he2 (hpm.symm ▸ heven)
    exact hcomposite a m ha hm3 hn hm h5 hnpp hbound heven

end OMA.R_oeis_a110073_R1_H1_R1
