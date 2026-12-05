import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-! Two generations below a seed fork: bound the pure 2-parts, the mixed pair,
and the pair of distinct odd grandchildren. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2^a+1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → min (ordProj[2] (1+p)) (ordProj[2] (1+r)) ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2^a+1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → ∀ z ∈ S, z ∣ 1+r → min (ordProj[2] (1+p)) z ≤ B

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2^a+1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → ∀ z ∈ S, z ∣ 1+p → ∀ w ∈ S, w ∣ 1+r → z ≠ w → min z w ≤ B

/-- If every simple prime feeding the odd part of a shift is small, this
odd part divides the core times a fixed interval product. -/
theorem odd_shift_dvd {S : Finset ℕ} {c t M : ℕ}
    (hp : ∀ z ∈ S, z.Prime) (hd : ordCompl[2] (1+t) ∣ c * ∏ z ∈ S, z)
    (hsmall : ∀ z ∈ S, z ∣ 1+t → z ≤ M) :
    ordCompl[2] (1+t) ∣ c * ∏ z ∈ Finset.Icc 1 M, z := by
  classical
  let T := S.filter (fun z => z ∣ 1+t)
  let U := S.filter (fun z => ¬z ∣ 1+t)
  have hprod : (∏ z ∈ T, z) * (∏ z ∈ U, z) = ∏ z ∈ S, z :=
    Finset.prod_filter_mul_prod_filter_not S _ _
  rw [← hprod, ← mul_assoc] at hd
  have hcop : (ordCompl[2] (1+t)).Coprime (∏ z ∈ U, z) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro z hz
    obtain ⟨hzS, hz'⟩ := Finset.mem_filter.mp hz
    exact ((hp z hzS).coprime_iff_not_dvd.mpr
      (fun h => hz' (h.trans (Nat.ordCompl_dvd _ _)))).symm
  have hsub : T ⊆ Finset.Icc 1 M := by
    intro z hz
    obtain ⟨hzS,hz'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_Icc.mpr ⟨(hp z hzS).pos, hsmall z hzS hz'⟩
  exact (hcop.dvd_of_dvd_mul_right hd).trans
    (Nat.mul_dvd_mul_left c (Finset.prod_dvd_prod_of_subset _ _ _ hsub))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H1 := by
  intro h₁ h₂ h₃ c hc hpow
  obtain ⟨A,hA⟩ := h₁ c hc hpow
  obtain ⟨B,hB⟩ := h₂ c hc hpow
  obtain ⟨C,hC⟩ := h₃ c hc hpow
  let M := max A (max B C)
  let K := M * (c * ∏ z ∈ Finset.Icc 1 M, z)
  refine ⟨K, ?_⟩
  intro a S b u ha hcard hsub hS hbal q hq hseed p r hp hr hps hrs hpr hfork
  have hd := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega : 0<a) hc S hbal
  have witness (t : ℕ) (ht : t ∈ S) (hbig : K < t) :
      M < ordProj[2] (1+t) ∨ ∃ z ∈ S, z ∣ 1+t ∧ M < z := by
    by_contra! small
    have hs := odd_shift_dvd (fun z hz => (hS z hz).1)
      (((Finset.dvd_prod_of_mem (fun s : ℕ => ordCompl[2] (1+s)) ht).mul_left _).trans hd)
      small.2
    have hpos : 0 < c * ∏ z ∈ Finset.Icc 1 M, z := Nat.mul_pos hc.pos
      (Finset.prod_pos (fun z hz => (Finset.mem_Icc.mp hz).1))
    have hle := Nat.mul_le_mul small.1 (Nat.le_of_dvd hpos hs)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hle
    exact (by dsimp [K] at hbig; omega)
  by_contra! hbig
  have hpa : K < p := lt_of_lt_of_le hbig (min_le_left _ _)
  have hra : K < r := lt_of_lt_of_le hbig (min_le_right _ _)
  specialize hA a S ha hcard hsub hS hbal q hq hseed p r hp hr hps hrs hpr hfork
  specialize hB a S ha hcard hsub hS hbal q hq hseed
  specialize hC a S ha hcard hsub hS hbal q hq hseed p r hp hr hps hrs hpr hfork
  have hAM : A ≤ M := le_max_left _ _
  have hBM : B ≤ M := (le_max_left B C).trans (le_max_right _ _)
  have hCM : C ≤ M := (le_max_right B C).trans (le_max_right _ _)
  rcases witness p hps hpa with h2p | ⟨z,hz,hzp,hzM⟩ <;>
    rcases witness r hrs hra with h2r | ⟨w,hw,hwr,hwM⟩
  · omega
  · have := hB p r hp hr hps hrs hpr hfork w hw hwr
    omega
  · have := hB r p hr hp hrs hps hpr.symm (by rwa [mul_comm]) z hz hzp
    omega
  · have hne : z ≠ w := by
      rintro rfl
      have htwo := Nat.mul_dvd_mul hzp hwr
      have hprod : (1+p)*(1+r) ∣ ∏ s ∈ S, (1+s) := by
        rw [← Finset.mul_prod_erase S (fun s : ℕ => 1+s) hps]
        exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hpr.symm,hrs⟩))
      have hz2 : z ≠ 2 := by have := (Finset.mem_Icc.mp (hsub hz)).1; omega
      have hcore := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.odd_sq_dvd_lhs_dvd_core
        hS hbal (hS z hz).1 hz2 (by rw [pow_two]; exact ((htwo.trans hprod).mul_left _))
      exact (hS z hz).2 (dvd_mul_of_dvd_right hcore _)
    have := hC z hz hzp w hw hwr hne
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3
