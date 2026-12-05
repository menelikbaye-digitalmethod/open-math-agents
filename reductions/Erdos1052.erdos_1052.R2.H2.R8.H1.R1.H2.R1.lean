import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ k m : ℕ, a = 2^k*m → Odd m →
      let F := 2^(2^k : ℕ)+1
      ∀ q ∈ S, q ∣ F → (∀ t ∈ S, ¬q ∣ 1+t) →
        ∀ p ∈ S, p ∣ 1+q → p ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ k m : ℕ, a = 2^k*m → Odd m →
      let F := 2^(2^k : ℕ)+1
      ∀ q ∈ S, q ∣ ((2^a+1) / F) → (∀ t ∈ S, ¬q ∣ 1+t) →
        ∀ p ∈ S, p ∣ 1+q → p ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1.H2 := by
  classical
  intro fermat cofactor c hc hpow hex
  obtain ⟨K, hK⟩ := fermat c hc hpow hex
  obtain ⟨L, hL⟩ := cofactor c hc hpow hex
  let C := ∏ s ∈ c.primeFactors, (1+s^c.factorization s)
  refine ⟨max C (max K L), ?_⟩
  intro a S b u ha hcard hsub hpr E p hp s hs hps
  let T := S.filter fun r => ∃ t ∈ S, r ∣ 1+t
  have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hp,s,hs,hps⟩
  let r := T.max' ⟨p,hpT⟩
  have hrT : r ∈ T := Finset.max'_mem _ _
  obtain ⟨hr,q,hq,hrq⟩ := Finset.mem_filter.mp hrT
  apply (Finset.le_max' T p hpT).trans
  have hlt : r < q := by
    have hle := Nat.le_of_dvd (by omega : 0 < 1+q) hrq
    have hro := (hpr r hr).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hr)).1; omega)
    have hqo := (hpr q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
    obtain ⟨i,hi⟩ := hro
    obtain ⟨j,hj⟩ := hqo
    have hne : r ≠ q := by
      rintro h
      rw [← h, Nat.dvd_add_left (dvd_refl r)] at hrq
      have := Nat.dvd_one.mp hrq
      have := (hpr r hr).1.two_le
      omega
    omega
  have terminal : ∀ t ∈ S, ¬q ∣ 1+t := by
    intro t ht hqt
    have hqT : q ∈ T := Finset.mem_filter.mpr ⟨hq,t,ht,hqt⟩
    exact (not_le.mpr hlt) (Finset.le_max' T q hqT)
  have dvd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t) hq) (2*b)
  rw [← E] at dvd
  rcases (hpr q hq).1.dvd_mul.mp dvd with hu | shifted
  · change q ∣ ∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t) at hu
    rw [Core42255027.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] at hu
    rcases (hpr q hq).1.dvd_mul.mp hu with seed | core
    · obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a ≠ 0)
      let F : ℕ := 2^(2^k : ℕ)+1
      have hF : F ∣ 2^a+1 := by
        rw [he, pow_mul]
        simpa [F] using hm.nat_add_dvd_pow_add_pow (2^(2^k : ℕ) : ℕ) 1
      have hprod := Nat.div_mul_cancel hF
      rw [← hprod] at seed
      rcases (hpr q hq).1.dvd_mul.mp seed with h | h
      · have := hL a S ha hcard hsub hpr E k m he hm q hq h terminal r hr hrq
        omega
      · have := hK a S ha hcard hsub hpr E k m he hm q hq h terminal r hr hrq
        omega
    · have hC : 0 < C := Finset.prod_pos fun t _ => by positivity
      have := Nat.le_of_dvd hC core
      omega
  · obtain ⟨t,ht,d⟩ := ((hpr q hq).1.prime.dvd_finsetProd_iff _).mp shifted
    exact False.elim (terminal t ht d)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H2_R1
