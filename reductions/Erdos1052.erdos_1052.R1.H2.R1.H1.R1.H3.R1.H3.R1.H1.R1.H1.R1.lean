import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open scoped BigOperators
namespace OMA.SecondRepeatedPrime

private theorem fixed_order_forces_odd_multiple {a d m : ℕ} (hm : 2 < m)
    (ho : orderOf (2 : ZMod m) = 2*d) (hd : m ∣ 2^a+1) :
    ∃ k : ℕ, Odd k ∧ a = d*k := by
  have hneg : (2 : ZMod m)^a = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ m).mpr hd
  have h2a : (2 : ZMod m)^(2*a) = 1 := by
    rw [Nat.mul_comm 2, pow_mul, hneg]
    norm_num
  have hdiv := orderOf_dvd_of_pow_eq_one h2a
  rw [ho] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hak : a = d*k := by rw [Nat.mul_assoc] at hk; omega
  refine ⟨k, ?_, hak⟩
  by_contra hko
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hko
  have haord : 2*d ∣ a := by
    refine ⟨j, ?_⟩
    rw [hak, hj, ← two_mul, ← Nat.mul_assoc, Nat.mul_comm d 2]
  have haone := orderOf_dvd_iff_pow_eq_one.mp (ho ▸ haord)
  have htwo : (2 : ZMod m) = 0 := by
    have heq : (1 : ZMod m) = -1 := haone.symm.trans hneg
    calc
      (2 : ZMod m) = 1+1 := by norm_num
      _ = (-1)+1 := congrArg (·+1) heq
      _ = 0 := neg_add_cancel 1
  have hd2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by exact_mod_cast htwo)
  exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) hd2)

private theorem dvd_seed_for_odd_multiple {p a d : ℕ} (h : p ∣ 2^d+1)
    (hodd : ∃ k : ℕ, Odd k ∧ a = d*k) : p ∣ 2^a+1 := by
  obtain ⟨k, hk, rfl⟩ := hodd
  refine h.trans ?_
  rw [pow_mul]
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (x := 2^d) (y := 1)

private theorem prime_source_is_repeated {a q p : ℕ} {S : Finset ℕ}
    (hq : q % 9 ≠ 8)
    (hS : ∀ v, v.Prime → v % 3 = 2 → v ∣ 2^a+1 → v = q ∨ v ∈ S)
    (hp : p.Prime) (hp9 : p % 9 = 8) (hd : p ∣ 2^a+1) : p ∈ S := by
  have hp3 : p % 3 = 2 := by omega
  rcases hS p hp hp3 hd with rfl | hs
  · exact (hq hp9).elim
  · exact hs

private theorem order_17_sq : orderOf (2 : ZMod (17^2)) = 136 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  have h : r = 2 ∨ r = 17 := by
    change r ∣ 2^3 * 17 at hd
    rcases hr.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide

private theorem seed_354689 : 354689 ∣ (2 : ℕ)^68+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

theorem layer_four_mod_eight {a q z : ℕ} {S : Finset ℕ}
    (ha : a % 8 = 4) (hq : q % 9 ≠ 8)
    (hS : ∀ v, v.Prime → v % 3 = 2 → v ∣ 2^a+1 → v = q ∨ v ∈ S)
    (hz : z.Prime) (hz2 : z ≠ 2) (hleast : ∀ v ∈ S, z ≤ v)
    (hzseed : z^2 ∣ 2^a+1) :
    z = 17 ∧ a % 136 = 68 ∧ 17 ∈ S ∧ 354689 ∈ S := by
  have h4 : ∃ k : ℕ, Odd k ∧ a = 4*k := by
    refine ⟨a/4, ⟨a/8, by omega⟩, by omega⟩
  have hd17 : 17 ∣ 2^a+1 := dvd_seed_for_odd_multiple (d := 4) (by decide) h4
  have hm17 : 17 ∈ S := prime_source_is_repeated hq hS (by decide) (by decide) hd17
  have hle := hleast 17 hm17
  have hzseed' := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzseed
  have hzform : z ∣ (2^(a/4))^(2^2) + 1 := by
    rwa [← pow_mul, show a/4*2^2 = a by omega]
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hz hz2 hzform
  norm_num at hk
  have hzeq : z = 17 := by
    have h : z = 1 ∨ z = 9 ∨ z = 17 := by omega
    rcases h with rfl | rfl | rfl
    · exact (Nat.not_prime_one hz).elim
    · exact ((by decide : ¬ Nat.Prime 9) hz).elim
    · rfl
  rw [hzeq] at hzseed
  have ho := fixed_order_forces_odd_multiple (d := 68) (m := 17^2) (by decide) order_17_sq hzseed
  refine ⟨hzeq, ?_, hm17, ?_⟩
  · obtain ⟨k, ⟨j, hj⟩, ha⟩ := ho
    omega
  · exact prime_source_is_repeated hq hS (by norm_num) (by decide)
      (dvd_seed_for_odd_multiple seed_354689 ho)

private theorem last_of_three_forces_card {x y z : ℕ} {S : Finset ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : 3 ≤ S.card := by
  have hs : ({x,y,z} : Finset ℕ) ⊆ S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  simpa [Finset.card_insert_of_notMem, hxy, hxz, hyz] using Finset.card_le_card hs

theorem square_exponent_layer_forces_third_repeat {q w : ℕ} {S : Finset ℕ}
    (hleast : ∀ v ∈ S, 17 ≤ v) (h17 : 17 ∈ S) (h354689 : 354689 ∈ S)
    (hw : w % 4 = 2)
    (hS : ∀ v, v.Prime → v % 3 = 2 → v ∣ 17^w+1 → v = q ∨ v ∈ S) :
    3 ≤ S.card := by
  have hw' : ∃ j : ℕ, Odd j ∧ w = 2*j := by
    exact ⟨w/2, ⟨w/4, by omega⟩, by omega⟩
  obtain ⟨j, hj, rfl⟩ := hw'
  have he : 17^2+1 ∣ 17^(2*j)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using hj.nat_add_dvd_pow_add_pow (x := (17 : ℕ)^2) (y := 1)
  rcases hS 5 (by decide) (by decide) ((by decide : 5 ∣ 17^2+1).trans he) with hq | h5
  · subst q
    have h29 := (hS 29 (by decide) (by decide) ((by decide : 29 ∣ 17^2+1).trans he))
      |>.resolve_left (by decide)
    exact last_of_three_forces_card h17 h354689 h29 (by decide) (by decide) (by decide)
  · exact (by have := hleast 5 h5; omega)


private theorem prime_2879347902817 : Nat.Prime 2879347902817 := by
  apply lucas_primality 2879347902817 15 (by reduce_mod_char)
  intro r hr hd
  have h : r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 11 ∨ r = 17 ∨ r = 19 ∨ r = 1205951 := by
    change r ∣ (2^5 * (3 * (7 * (11 * (17 * (19 * 1205951)))))) at hd
    simp only [Nat.Prime.dvd_mul hr] at hd
    rcases hd with ha | ha | ha | ha | ha | ha | ha
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ha))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp ha))))))
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem seed_2879347902817 : 2879347902817 ∣ (2 : ℕ)^68+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

private theorem prime_power_from_balance {a k q : ℕ} {e : ℕ → ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hb : (2^a+1)*(∏ p ∈ P, (1+p^(e p))) = 2^(a+1)*(∏ p ∈ P, p^(e p)))
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 0 < k)
    (hd : q^k ∣ (2^a+1)*(∏ p ∈ P, (1+p^(e p)))) :
    q ∈ P ∧ k ≤ e q := by
  rw [hb] at hd
  have hpow : (2 : ℕ)^(a+1) ≠ 0 := pow_ne_zero _ (by decide)
  have hn : ∀ p ∈ P, p^(e p) ≠ 0 := fun p hp => pow_ne_zero _ (hP p hp).ne_zero
  have hf := (hq.pow_dvd_iff_le_factorization
    (mul_ne_zero hpow (Finset.prod_ne_zero_iff.mpr hn))).mp hd
  rw [Nat.factorization_mul hpow (Finset.prod_ne_zero_iff.mpr hn),
    Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_apply,
    if_neg (Ne.symm hq2), zero_add, Nat.factorization_prod_apply hn] at hf
  have hsum :
      (∑ p ∈ P, (p^(e p)).factorization q) = (if q ∈ P then e q else 0) := by
    calc
      _ = ∑ p ∈ P, (if q = p then e p else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(hP p hp).factorization_pow]
        simp [Finsupp.single_apply, eq_comm]
      _ = _ := by simp
  rw [hsum] at hf
  split_ifs at hf with h
  · exact ⟨h, hf⟩
  · omega

private theorem simple_if_two_repeats {p x y : ℕ} {e : ℕ → ℕ} {P S : Finset ℕ}
    (hc : S.card = 2) (hx : x ∈ S) (hy : y ∈ S) (hp : p ∈ P)
    (hxy : x ≠ y) (hp1 : p ≠ x) (hp2 : p ≠ y)
    (he : ∀ v ∈ P, 0 < e v) (hrep : ∀ v ∈ P, v ∈ S ↔ 2 ≤ e v) :
    e p = 1 := by
  have hpos := he p hp
  by_contra! h
  have hm := (hrep p hp).mpr (by omega)
  have hbig := last_of_three_forces_card hx hy hm hxy hp1.symm hp2.symm
  omega

set_option maxHeartbeats 5000000 in
theorem two_repeats_not_four_mod_eight {a q z : ℕ} {e : ℕ → ℕ} {P S : Finset ℕ}
    (ha : a % 8 = 4) (hq : q % 9 ≠ 8)
    (hS : ∀ v, v.Prime → v % 3 = 2 → v ∣ 2^a+1 → v = q ∨ v ∈ S)
    (hz : z.Prime) (hz2 : z ≠ 2) (hmin : ∀ v ∈ S, z ≤ v)
    (hzseed : z^2 ∣ 2^a+1) (hc : S.card = 2)
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, 0 < e p)
    (hrep : ∀ p ∈ P, p ∈ S ↔ 2 ≤ e p)
    (hb : (2^a+1)*(∏ p ∈ P, (1+p^(e p))) = 2^(a+1)*(∏ p ∈ P, p^(e p))) :
    False := by
  obtain ⟨hz17, _, h17, h354689⟩ := layer_four_mod_eight ha hq hS hz hz2 hmin hzseed
  rw [hz17] at hzseed
  have ho := fixed_order_forces_odd_multiple (d := 68) (m := 17^2) (by decide) order_17_sq hzseed
  have hd0 := dvd_seed_for_odd_multiple seed_2879347902817 ho
  have hpow0 : 2879347902817^1 ∣ (2^a+1)*(∏ p ∈ P, (1+p^(e p))) := by
    rw [pow_one]
    exact hd0.trans (dvd_mul_right _ _)
  have hm0 := (prime_power_from_balance hP hb prime_2879347902817 (by decide) (by decide) hpow0).1
  have he0 := simple_if_two_repeats hc h17 h354689 hm0 (by decide) (by decide) (by decide) he hrep
  have hd1 : 3161749^1 ∣ 1+2879347902817^(e 2879347902817) := by
    rw [he0]
    exact ⟨910682, by decide⟩
  have hpow1 := (hd1.trans (Finset.dvd_prod_of_mem (fun p => 1+p^(e p)) hm0)).trans
    (dvd_mul_left _ (2^a+1))
  have hm1 := (prime_power_from_balance hP hb (by norm_num : Nat.Prime 3161749)
    (by decide) (by decide) hpow1).1
  have he1 := simple_if_two_repeats hc h17 h354689 hm1 (by decide) (by decide) (by decide) he hrep
  have hd5 : 5^3 ∣ 1+3161749^(e 3161749) := by
    rw [he1]
    exact ⟨25294, by decide⟩
  have hpow5 := (hd5.trans (Finset.dvd_prod_of_mem (fun p => 1+p^(e p)) hm1)).trans
    (dvd_mul_left _ (2^a+1))
  obtain ⟨hm5, he5⟩ := prime_power_from_balance hP hb (by decide : Nat.Prime 5)
    (by decide) (by decide) hpow5
  have h5 := (hrep 5 hm5).mpr (by omega)
  have hlt := hmin 5 h5
  omega


set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas_primality 67280421310721 3 (by reduce_mod_char)
  intro r hr hd
  have h : r = 2 ∨ r = 5 ∨ r = 47 ∨ r = 373 ∨ r = 2998279 := by
    change r ∣ (2^8 * (5 * (47 * (373 * 2998279)))) at hd
    simp only [Nat.Prime.dvd_mul hr] at hd
    rcases hd with ha | ha | ha | ha | ha
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ha))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp ha))))
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem seed_67280421310721 : 67280421310721 ∣ (2 : ℕ)^64+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

private theorem odd_shift_power {a p q k : ℕ} {e : ℕ → ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hb : (2^a+1)*(∏ p ∈ P, (1+p^(e p))) = 2^(a+1)*(∏ p ∈ P, p^(e p)))
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 0 < k)
    (hp : p ∈ P) (hd : q^k ∣ 1+p^(e p)) :
    q ∈ P ∧ k ≤ e q :=
  prime_power_from_balance hP hb hq hq2 hk
    ((hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p^(e p)) hp)).trans (dvd_mul_left _ _))

private theorem sum_two_donor_exponents {a p r q : ℕ} {e : ℕ → ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hb : (2^a+1)*(∏ p ∈ P, (1+p^(e p))) = 2^(a+1)*(∏ p ∈ P, p^(e p)))
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ P) (hr : r ∈ P) (hne : p ≠ r)
    (hd : q ∣ 1+p^(e p)) (hd' : q ∣ 1+r^(e r)) :
    q ∈ P ∧ 2 ≤ e q := by
  classical
  have hs : {p,r} ⊆ P := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> assumption
  have hdvd : q^2 ∣ ∏ s ∈ ({p,r} : Finset ℕ), (1+s^(e s)) := by
    rw [Finset.prod_pair hne, pow_two]
    exact Nat.mul_dvd_mul hd hd'
  exact prime_power_from_balance hP hb hq hq2 (by decide)
    ((hdvd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hs)).trans (dvd_mul_left _ _))

set_option maxHeartbeats 5000000 in
theorem two_repeats_not_sixty_four_mod_128 {a q z : ℕ} {e : ℕ → ℕ} {P S : Finset ℕ}
    (ha : a % 128 = 64) (hq : q % 9 ≠ 8)
    (hS : ∀ v, v.Prime → v % 3 = 2 → v ∣ 2^a+1 → v = q ∨ v ∈ S)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzS : z ∈ S)
    (hmin : ∀ v ∈ S, z ≤ v) (hzsmall : z ≤ 5251)
    (hzseed : z^2 ∣ 2^a+1) (hc : S.card = 2)
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, 0 < e p)
    (hrep : ∀ p ∈ P, p ∈ S ↔ 2 ≤ e p)
    (hb : (2^a+1)*(∏ p ∈ P, (1+p^(e p))) = 2^(a+1)*(∏ p ∈ P, p^(e p))) :
    False := by
  have ho : ∃ j : ℕ, Odd j ∧ a = 64*j := by
    exact ⟨a/64, ⟨a/128, by omega⟩, by omega⟩
  have hmR := prime_source_is_repeated hq hS prime_67280421310721 (by decide)
    (dvd_seed_for_odd_multiple seed_67280421310721 ho)
  have hRne : z ≠ 67280421310721 := by omega
  have hzdiv := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzseed
  have hzbase : z ∣ (2^(a/64))^(2^6)+1 := by
    rwa [← pow_mul, show a/64*2^6 = a by omega]
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hz hz2 hzbase
  have hz5 : 5 < z := by
    have hne := hz.ne_one
    norm_num at hj
    omega
  have hd0 : 274177 ∣ 2^a+1 := dvd_seed_for_odd_multiple (d := 64) (by decide) ho
  have hpow0 : 274177^1 ∣ (2^a+1)*(∏ p ∈ P, (1+p^(e p))) := by
    rw [pow_one]
    exact hd0.trans (dvd_mul_right _ _)
  have hm0 := (prime_power_from_balance hP hb (by norm_num : Nat.Prime 274177)
    (by decide) (by decide) hpow0).1
  have he0 := simple_if_two_repeats hc hzS hmR hm0 hRne (by omega) (by decide) he hrep
  have hd1 : 137089^1 ∣ 1+274177^(e 274177) := by rw [he0]; decide
  have hm1 := (odd_shift_power hP hb (by norm_num : Nat.Prime 137089)
    (by decide) (by decide) hm0 hd1).1
  have he1 := simple_if_two_repeats hc hzS hmR hm1 hRne (by omega) (by decide) he hrep
  have hd2 : 13709^1 ∣ 1+137089^(e 137089) := by rw [he1]; decide
  have hm2 := (odd_shift_power hP hb (by norm_num : Nat.Prime 13709)
    (by decide) (by decide) hm1 hd2).1
  have he2 := simple_if_two_repeats hc hzS hmR hm2 hRne (by omega) (by decide) he hrep
  have hd5a : 5 ∣ 1+137089^(e 137089) := by rw [he1]; decide
  have hd5b : 5 ∣ 1+13709^(e 13709) := by rw [he2]; decide
  obtain ⟨hm5, he5⟩ := sum_two_donor_exponents hP hb (by decide : Nat.Prime 5)
    (by decide) hm1 hm2 (by decide) hd5a hd5b
  have h5 := (hrep 5 hm5).mpr he5
  exact (not_le_of_gt hz5) (hmin 5 h5)


private theorem no_seed_if_fixed_odd_power_one {p d m a : ℕ} (hp : 2 < p) (hm : Odd m)
    (hpow : (2 : ZMod p)^(d*m) = 1)
    (ha : ∃ k : ℕ, Odd k ∧ a = d*k) : ¬ p ∣ 2^a+1 := by
  intro hseed
  have hneg : (2 : ZMod p)^a = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hseed
  obtain ⟨k, _, rfl⟩ := ha
  have hone : (1 : ZMod p) = -1 := by
    calc
      1 = ((2 : ZMod p)^(d*m))^k := by rw [hpow, one_pow]
      _ = ((2 : ZMod p)^(d*k))^m := by
        rw [← pow_mul, ← pow_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm m k]
      _ = -1 := by rw [hneg, hm.neg_one_pow]
  have htwo : (2 : ZMod p) = 0 := by
    calc
      (2 : ZMod p) = 1+1 := by norm_num
      _ = (-1)+1 := congrArg (·+1) hone
      _ = 0 := neg_add_cancel 1
  have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast htwo)
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd2)

private theorem order_193 : orderOf (2 : ZMod 193) = 96 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  change r ∣ (2^5) * (3^1) at hd
  have h : r = 2 ∨ r = 3 := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide

private theorem order_449 : orderOf (2 : ZMod 449) = 224 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  change r ∣ (2^5) * (7^1) at hd
  have h : r = 2 ∨ r = 7 := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide

private theorem order_1153 : orderOf (2 : ZMod 1153) = 288 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  change r ∣ (2^5) * (3^2) at hd
  have h : r = 2 ∨ r = 3 := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide

private theorem order_2689 : orderOf (2 : ZMod 2689) = 224 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  change r ∣ (2^5) * (7^1) at hd
  have h : r = 2 ∨ r = 7 := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide

private theorem order_641 : orderOf (2 : ZMod 641) = 64 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  change r ∣ 2^6 at hd
  have hr2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)
  subst r
  reduce_mod_char
  decide

private theorem order_769 : orderOf (2 : ZMod 769) = 384 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  change r ∣ (2^7) * (3^1) at hd
  have h : r = 2 ∨ r = 3 := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide

private theorem order_1409 : orderOf (2 : ZMod 1409) = 704 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro r hr hd
  change r ∣ (2^6) * (11^1) at hd
  have h : r = 2 ∨ r = 11 := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxHeartbeats 3000000 in
private theorem small_prime_candidates_in_layer_16 {a z : ℕ} (ha : a % 32 = 16)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzlim : z < 2753) (hseed : z ∣ 2^a+1) :
    z = 193 ∨ z = 449 ∨ z = 1153 ∨ z = 2689 := by
  have hodd : ∃ k : ℕ, Odd k ∧ a = 16*k :=
    ⟨a/16, ⟨a/32, by omega⟩, by omega⟩
  have hzform : z ∣ (2^(a/16))^(2^4)+1 := by
    rwa [← pow_mul, show a/16*2^4 = a by omega]
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hz hz2 hzform
  norm_num at hj
  have hjlim : j < 86 := by omega
  rw [hj] at hz hseed ⊢
  interval_cases j <;> norm_num at hz
  all_goals try norm_num
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 3)
      (by decide : 2 < 97) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 1)
      (by decide : 2 < 257) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 11)
      (by decide : 2 < 353) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 9)
      (by decide : 2 < 577) (by decide) (by reduce_mod_char) hodd hseed).elim
  · obtain ⟨k, _, hk⟩ := fixed_order_forces_odd_multiple (d := 32)
      (by decide : 2 < 641) order_641 hseed
    omega
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 21)
      (by decide : 2 < 673) (by decide) (by reduce_mod_char) hodd hseed).elim
  · obtain ⟨k, _, hk⟩ := fixed_order_forces_odd_multiple (d := 192)
      (by decide : 2 < 769) order_769 hseed
    omega
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 29)
      (by decide : 2 < 929) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 19)
      (by decide : 2 < 1217) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 39)
      (by decide : 2 < 1249) (by decide) (by reduce_mod_char) hodd hseed).elim
  · obtain ⟨k, _, hk⟩ := fixed_order_forces_odd_multiple (d := 352)
      (by decide : 2 < 1409) order_1409 hseed
    omega
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 25)
      (by decide : 2 < 1601) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 53)
      (by decide : 2 < 1697) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 59)
      (by decide : 2 < 1889) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 63)
      (by decide : 2 < 2017) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 65)
      (by decide : 2 < 2081) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 33)
      (by decide : 2 < 2113) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 71)
      (by decide : 2 < 2273) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 81)
      (by decide : 2 < 2593) (by decide) (by reduce_mod_char) hodd hseed).elim
  · exact (no_seed_if_fixed_odd_power_one (d := 16) (m := 83)
      (by decide : 2 < 2657) (by decide) (by reduce_mod_char) hodd hseed).elim


private theorem cutoff_2753 {z : ℕ} {S : Finset ℕ}
    (hc : S.card = 2) (hz : z ∈ S) (hR : 65537 ∈ S) (hne : z ≠ 65537)
    (hbad : ¬ ((∀ v ∈ S, 128 ≤ v ∧ S.card+3 ≤ v) ∧
      ∏ v ∈ S, (((v : ℚ)+1)/((v : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)) :
    z < 2753 := by
  by_contra! hbig
  have hsub : {z,65537} ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hEq : ({z,65537} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hc,hne])
  apply hbad
  refine ⟨?_, ?_⟩
  · rw [hc, ← hEq]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega
  · rw [hc, ← hEq, Finset.prod_pair hne]
    have hlarge : (2753 : ℚ) ≤ z := by exact_mod_cast hbig
    have hpos : 0 < (z : ℚ)-2-(2 : ℕ) := by push_cast; linarith
    have hf : ((z : ℚ)+1)/((z : ℚ)-2-(2 : ℕ)) ≤ (2754 : ℚ)/2749 := by
      apply (div_le_div_iff₀ hpos (by norm_num)).mpr
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right hf (by norm_num)).trans ?_
    norm_num

private theorem prime_22253377 : Nat.Prime 22253377 := by
  apply lucas_primality 22253377 5 (by reduce_mod_char)
  intro r hr hd
  have h : r = 2 ∨ r = 3 ∨ r = 115903 := by
    change r ∣ (2^6*(3*115903)) at hd
    simp only [Nat.Prime.dvd_mul hr] at hd
    rcases hd with ha | ha | ha
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ha))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ha))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp ha))
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem seed_22253377 : 22253377 ∣ (2 : ℕ)^48+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

private theorem seed_449 : 449 ∣ (2 : ℕ)^112+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

private theorem seed_2689 : 2689 ∣ (2 : ℕ)^112+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

set_option maxHeartbeats 5000000 in
theorem two_repeats_not_sixteen_mod_32 {a q z : ℕ} {e : ℕ → ℕ} {P S : Finset ℕ}
    (ha : a % 32 = 16) (hq : q % 9 ≠ 8)
    (hS : ∀ v, v.Prime → v % 3 = 2 → v ∣ 2^a+1 → v = q ∨ v ∈ S)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzS : z ∈ S)
    (hmin : ∀ v ∈ S, z ≤ v) (hzsmall : z ≤ 5251)
    (hzseed : z^2 ∣ 2^a+1) (hc : S.card = 2)
    (hbad : ¬ ((∀ v ∈ S, 128 ≤ v ∧ S.card+3 ≤ v) ∧
      ∏ v ∈ S, (((v : ℚ)+1)/((v : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097))
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, 0 < e p)
    (hrep : ∀ p ∈ P, p ∈ S ↔ 2 ≤ e p)
    (hb : (2^a+1)*(∏ p ∈ P, (1+p^(e p))) = 2^(a+1)*(∏ p ∈ P, p^(e p))) :
    False := by
  have ho : ∃ j : ℕ, Odd j ∧ a = 16*j :=
    ⟨a/16, ⟨a/32, by omega⟩, by omega⟩
  have hmR := prime_source_is_repeated hq hS (by norm_num : Nat.Prime 65537) (by decide)
    (dvd_seed_for_odd_multiple (d := 16) (by decide) ho)
  have hRne : z ≠ 65537 := by omega
  have hzlim := cutoff_2753 hc hzS hmR hRne hbad
  have hd := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzseed
  have hcases := small_prime_candidates_in_layer_16 ha hz hz2 hzlim hd
  have hthree (h48 : ∃ j : ℕ, Odd j ∧ a = 48*j) (hzspec : z = 193 ∨ z = 1153) :
      False := by
    have hd0 := dvd_seed_for_odd_multiple seed_22253377 h48
    have hpow0 : 22253377^1 ∣ (2^a+1)*(∏ p ∈ P, (1+p^(e p))) := by
      rw [pow_one]
      exact hd0.trans (dvd_mul_right _ _)
    have hm0 := (prime_power_from_balance hP hb prime_22253377
      (by decide) (by decide) hpow0).1
    have he0 := simple_if_two_repeats hc hzS hmR hm0 hRne (by omega) (by decide) he hrep
    have hd1 : 971^1 ∣ 1+22253377^(e 22253377) := by rw [he0]; exact ⟨22918, by decide⟩
    have hm1 := (odd_shift_power hP hb (by norm_num : Nat.Prime 971)
      (by decide) (by decide) hm0 hd1).1
    have he1 := simple_if_two_repeats hc hzS hmR hm1 hRne (by omega) (by decide) he hrep
    have hd3 : 3^5 ∣ 1+971^(e 971) := by rw [he1]; decide
    obtain ⟨hm3, he3⟩ := odd_shift_power hP hb Nat.prime_three (by decide) (by decide) hm1 hd3
    have h3 := (hrep 3 hm3).mpr (by omega)
    have hz3 := hmin 3 h3
    omega
  rcases hcases with hz193 | hz449 | hz1153 | hz2689
  · rw [hz193] at hd
    exact hthree (fixed_order_forces_odd_multiple (d := 48) (by decide) order_193 hd)
      (Or.inl hz193)
  · rw [hz449] at hd
    have h112 := fixed_order_forces_odd_multiple (d := 112) (by decide) order_449 hd
    have hd0 := dvd_seed_for_odd_multiple seed_2689 h112
    have hpow0 : 2689^1 ∣ (2^a+1)*(∏ p ∈ P, (1+p^(e p))) := by
      rw [pow_one]
      exact hd0.trans (dvd_mul_right _ _)
    have hm0 := (prime_power_from_balance hP hb (by norm_num : Nat.Prime 2689)
      (by decide) (by decide) hpow0).1
    have he0 := simple_if_two_repeats hc hzS hmR hm0 hRne (by omega) (by decide) he hrep
    have hd1 : 269^1 ∣ 1+2689^(e 2689) := by rw [he0]; decide
    have hm1 := (odd_shift_power hP hb (by norm_num : Nat.Prime 269)
      (by decide) (by decide) hm0 hd1).1
    have he1 := simple_if_two_repeats hc hzS hmR hm1 hRne (by omega) (by decide) he hrep
    have hd5a : 5 ∣ 1+2689^(e 2689) := by rw [he0]; decide
    have hd5b : 5 ∣ 1+269^(e 269) := by rw [he1]; decide
    obtain ⟨hm5, he5⟩ := sum_two_donor_exponents hP hb (by decide : Nat.Prime 5)
      (by decide) hm0 hm1 (by decide) hd5a hd5b
    have h5 := (hrep 5 hm5).mpr he5
    have hz5 := hmin 5 h5
    omega
  · rw [hz1153] at hd
    obtain ⟨k, hk, hak⟩ := fixed_order_forces_odd_multiple (d := 144)
      (by decide) order_1153 hd
    exact hthree ⟨3*k, Nat.odd_mul.mpr ⟨by decide,hk⟩, by omega⟩ (Or.inr hz1153)
  · rw [hz2689] at hd
    have h112 := fixed_order_forces_odd_multiple (d := 112)
      (by decide) order_2689 hd
    have hm449 := prime_source_is_repeated hq hS (by norm_num : Nat.Prime 449)
      (by decide) (dvd_seed_for_odd_multiple seed_449 h112)
    have hz449 := hmin 449 hm449
    omega

end OMA.SecondRepeatedPrime


/-!
# Two-repeated-prime layers of the least squared seed branch

The unitary balance excludes the layers with even positive v₂(a) when the
least repeated odd prime has its square in the binary seed and there are
exactly two repeated odd primes. The remaining cases separate the number
of repeated primes and the odd layers of v₂(a).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

open OMA.SecondRepeatedPrime

private theorem balance_odd_prime_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (2^padicValNat 2 n+1)*(∏ p ∈ n.primeFactors.erase 2, (1+p^(n.factorization p))) =
      2^(padicValNat 2 n+1)*(∏ p ∈ n.primeFactors.erase 2, p^(n.factorization p)) := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hs := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self hn.2.ne'
  rw [← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two] at hp hs
  calc
    _ = 2*n := by simpa only [Nat.add_comm (2^padicValNat 2 n) 1] using hp
    _ = 2*(2^padicValNat 2 n*(∏ p ∈ n.primeFactors.erase 2, p^(n.factorization p))) :=
      congrArg (fun x : ℕ => 2*x) hs.symm
    _ = _ := by rw [pow_succ]; ring

private theorem remaining_exponent_layers {a : ℕ} (he : a%2=0) (h128 : ¬128 ∣ a)
    (h4 : a%8≠4) (h16 : a%32≠16) (h64 : a%128≠64) :
    a%4=2 ∨ a%16=8 ∨ a%64=32 := by
  have hmod : a%128 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h128
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ w ∈ S, z ≤ w) → 4 * (z + 1) < 2101 * S.card * (S.card + 3) →
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ t : ℕ, 2 ^ t ∣ padicValNat 2 n → 2 ^ (t + 1) ∣ z - 1) →
    (S.card = 2 → ¬ 128 ∣ padicValNat 2 n) →
    3 ≤ S.card →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ w ∈ S, z ≤ w) → 4 * (z + 1) < 2101 * S.card * (S.card + 3) →
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ t : ℕ, 2 ^ t ∣ padicValNat 2 n → 2 ^ (t + 1) ∣ z - 1) →
    (S.card = 2 → ¬ 128 ∣ padicValNat 2 n) →
    S.card = 2 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ w ∈ S, z ≤ w) → 4 * (z + 1) < 2101 * S.card * (S.card + 3) →
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ t : ℕ, 2 ^ t ∣ padicValNat 2 n → 2 ^ (t + 1) ∣ z - 1) →
    (S.card = 2 → ¬ 128 ∣ padicValNat 2 n) →
    S.card = 2 → (padicValNat 2 n % 16 = 8 ∨ padicValNat 2 n % 64 = 32) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hcard hbad h3 ha hq hsource z hz hmin hcut hseed horder h128
  by_cases hlarge : 3 ≤ S.card
  · exact (hA n hn S hS hcard hbad h3 ha hq hsource z hz hmin hcut hseed horder h128 hlarge).trans
      (le_max_left _ _)
  have hc : S.card=2 := by omega
  have hzsmall : z ≤ 5251 := by rw [hc] at hcut; omega
  have hqOriginal := hq
  obtain ⟨q, hqp, hq3, hq9, hqexp, hqu, hsome, hclass, hf2, hf4, hparity⟩ := hq
  obtain ⟨hzp, hz2, _⟩ := (hS z).mp hz
  let P := n.primeFactors.erase 2
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have he (p : ℕ) (hp : p ∈ P) : 0 < n.factorization p :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (Finset.mem_of_mem_erase hp)
  have hrep (p : ℕ) (hp : p ∈ P) : p ∈ S ↔ 2 ≤ n.factorization p := by
    rw [hS]
    have hd := (hP p hp).pow_dvd_iff_le_factorization (k := 2) hn.2.ne'
    exact ⟨fun h => hd.mp h.2.2,
      fun h => ⟨hP p hp, Finset.ne_of_mem_erase hp, hd.mpr h⟩⟩
  have hb := balance_odd_prime_support hn
  have h4 : padicValNat 2 n % 8 ≠ 4 := fun h =>
    two_repeats_not_four_mod_eight h hq9 hclass hzp hz2 hmin hseed hc hP he hrep hb
  have h16 : padicValNat 2 n % 32 ≠ 16 := fun h =>
    two_repeats_not_sixteen_mod_32 h hq9 hclass hzp hz2 hz hmin hzsmall hseed hc hbad hP he hrep hb
  have h64 : padicValNat 2 n % 128 ≠ 64 := fun h =>
    two_repeats_not_sixty_four_mod_128 h hq9 hclass hzp hz2 hz hmin hzsmall hseed hc hP he hrep hb
  rcases remaining_exponent_layers ha (h128 hc) h4 h16 h64 with hone | hrest
  · exact (hB n hn S hS hcard hbad h3 ha hqOriginal hsource z hz hmin hcut hseed horder h128 hc hone).trans
      ((le_max_left B C).trans (le_max_right A _))
  · exact (hC n hn S hS hcard hbad h3 ha hqOriginal hsource z hz hmin hcut hseed horder h128 hc hrest).trans
      ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
