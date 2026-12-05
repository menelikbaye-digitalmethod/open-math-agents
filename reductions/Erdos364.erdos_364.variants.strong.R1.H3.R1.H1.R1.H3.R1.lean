import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1

/-!
For an even root, the three factors of x⁴ − 1 are pairwise coprime.
Combine their cube kernels to obtain a Pell equation with first coordinate x².
The gcds with the three factors record which factors are nonsquare.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1

/-- The even-root case of Cohn's theorem on the quartic Pell equation.
The second Pell power has odd first coordinate, leaving the fundamental solution.
Cohn, Acta Arithmetica 78 (1997), 401–403, doi:10.4064/aa-78-4-401-403. -/
def H1 : Prop :=
  ∀ x d z : ℕ, 0 < x → x % 2 = 0 → 1 < d → Squarefree d → 0 < z →
    x ^ 4 = d * z ^ 2 + 1 →
    ∀ r s : ℕ, 0 < s → r ^ 2 = d * s ^ 2 + 1 → x ^ 2 ≤ r

/-- Exclude the fundamental solutions satisfying the kernel and residue conditions. -/
def H2 : Prop :=
  ¬ ∃ x d z : ℕ,
    1024 < x ∧ x % 2 = 0 ∧ ¬ x.Powerful ∧ Squarefree d ∧ d ∣ z ∧
    x ^ 4 = d * z ^ 2 + 1 ∧
    ((x % 6 = 0 ∧ d % 24 = 23) ∨ ((x % 9 = 1 ∨ x % 9 = 8) ∧ d % 8 = 7)) ∧
    1 < d.gcd (x - 1) ∧ 1 < d.gcd (x + 1) ∧ 1 < d.gcd (x ^ 2 + 1) ∧
    (∀ r s : ℕ, 0 < s → r ^ 2 = d * s ^ 2 + 1 → x ^ 2 ≤ r)

section Proof

-- Factorization and coprimality arguments from the two parent reductions.
private theorem prime_sq_dvd_of_powerful {n p : ℕ} (hn : n.Powerful) (hp : p.Prime)
    (hd : p ∣ n) : p^2 ∣ n := by
  by_cases hz : n = 0
  · simp [hz]
  · exact hn p (Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩)

/-- The squarefree part of a powerful number divides its square-root factor.
This is the factorization argument used in the parent reduction. -/
private theorem cube_kernel {n : ℕ} (hn : n.Powerful) (hn0 : 0 < n)
    (hnonsq : ¬ ∃ a : ℕ, n = a^2) :
    ∃ a u : ℕ, 1 < u ∧ Squarefree u ∧ n = a^2*u^3 ∧ u ∣ n := by
  obtain ⟨u, s, hu, hs, hprod, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn0
  have hfact : n.factorization = 2 • s.factorization + u.factorization := by
    rw [← hprod, Nat.factorization_mul (pow_ne_zero 2 hs.ne') hu.ne', Nat.factorization_pow]
  have hdiv : u ∣ s := by
    rw [← Nat.factorization_le_iff_dvd hu.ne' hs.ne', Finsupp.le_iff]
    intro p hp
    have hpu : p ∈ u.primeFactors := Nat.support_factorization u ▸ hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hpu
    have hpn : p ∣ n := hprod ▸ (hpd.mul_left (s^2))
    have h₂ := (Nat.Prime.pow_dvd_iff_le_factorization hpp hn0.ne').mp
      (prime_sq_dvd_of_powerful hn hpp hpn)
    have h₁ := (Nat.squarefree_iff_factorization_le_one hu.ne').mp hsf p
    have he : n.factorization p = 2 * s.factorization p + u.factorization p := by
      simp [hfact, Finsupp.add_apply, two_smul, two_mul]
    omega
  obtain ⟨a, ha⟩ := hdiv
  have he : n = a^2*u^3 := by
    rw [← hprod, ha]
    ring
  refine ⟨a,u,?_,hsf,he,he.symm ▸ (dvd_pow_self u (by decide : (3 : ℕ) ≠ 0)).mul_left (a^2)⟩
  by_contra! h
  have hu1 : u = 1 := by omega
  exact hnonsq ⟨a, by simpa [hu1] using he⟩

private theorem prime_divisor_four {x p : ℕ} (hxe : x%2 = 0) (hp : p.Prime)
    (hd : p ∣ x^2+1) : p%4 = 1 := by
  have hodd : (x^2+1)%2 = 1 := by
    simp [Nat.add_mod, Nat.pow_mod x 2 2, hxe]
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  have hoddp := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have h' : (x : ZMod p)^2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_one h'
  omega

private theorem coprime_neighbors {x : ℕ} (hx : 2 ≤ x) (he : x%2 = 0) :
    (x-1).Coprime (x+1) ∧ (x-1).Coprime (x^2+1) ∧ (x+1).Coprime (x^2+1) := by
  have ho₁ : Odd (x-1) := Nat.odd_iff.mpr (by omega)
  have ho₂ : Odd (x+1) := Nat.odd_iff.mpr (by omega)
  have hform : x^2+1 = (x-1)*(x+1)+2 := by
    obtain ⟨y,rfl⟩ : ∃ y : ℕ, x=y+1 := ⟨x-1,by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [show x+1 = (x-1)+2 by omega, Nat.coprime_self_add_right, Nat.coprime_two_right]
    exact ho₁
  · rw [hform, Nat.coprime_add_iff_right (dvd_mul_right _ _), Nat.coprime_two_right]
    exact ho₁
  · rw [hform, Nat.coprime_add_iff_right (dvd_mul_left _ _), Nat.coprime_two_right]
    exact ho₂

private theorem powerful_sq_cube (a u : ℕ) : (a^2*u^3).Powerful := by
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hpr.dvd_mul.mp hd with ha | hu
  · exact (pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow ha) 2).mul_right _
  · have h : p^2 ∣ u^3 :=
      (pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow hu) 2).trans
        (pow_dvd_pow u (by decide : 2 ≤ 3))
    exact h.mul_left _

private theorem powerful_of_coprime_factor {a b : ℕ} (hab : a.Coprime b)
    (h : (a * b).Powerful) : a.Powerful := by
  intro p hp
  obtain ⟨hpPrime, hpa, _⟩ := Nat.mem_primeFactors.mp hp
  have hpb : (p ^ 2).Coprime b :=
    (Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ)) p b).mpr
      (hab.coprime_dvd_left hpa)
  exact hpb.dvd_of_dvd_mul_right (prime_sq_dvd_of_powerful h hpPrime (hpa.mul_right b))

private lemma neighbor_product (x : ℕ) (hx : 1 ≤ x) :
    (x - 1) * (x + 1) * (x ^ 2 + 1) + 1 = x ^ 4 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

private lemma cube_dvd (a u : ℕ) : u ∣ a ^ 2 * u ^ 3 :=
  (dvd_pow_self u (by decide : (3 : ℕ) ≠ 0)).mul_left (a ^ 2)

private lemma gcd_gt_one {s d n : ℕ} (hs : 1 < s) (hn : 0 < n)
    (hd : s ∣ d) (h : s ∣ n) : 1 < d.gcd n :=
  hs.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right d hn) (Nat.dvd_gcd hd h))

private lemma pell_mod_eight {x d z : ℕ} (he : x % 2 = 0)
    (h : x ^ 4 = d * z ^ 2 + 1) : d % 8 = 7 := by
  have hx : x ^ 4 % 8 = 0 := by
    have even_remainder : (x % 8) % 2 = 0 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    rw [Nat.pow_mod]
    have test : ∀ i : Fin 8, i.val % 2 = 0 → i.val ^ 4 % 8 = 0 := by decide
    exact test ⟨x % 8, Nat.mod_lt _ (by decide)⟩ even_remainder
  rw [h] at hx
  have hmod : (d * z ^ 2 + 1) % 8 = ((d % 8) * (z % 8) ^ 2 + 1) % 8 := by
    exact (((Nat.mod_modEq d 8).symm.mul ((Nat.mod_modEq z 8).symm.pow 2)).add_right 1)
  rw [hmod] at hx
  have test : ∀ i j : Fin 8, (i.val * j.val ^ 2 + 1) % 8 = 0 → i.val = 7 := by decide
  exact test ⟨d % 8, Nat.mod_lt _ (by decide)⟩ ⟨z % 8, Nat.mod_lt _ (by decide)⟩ hx

private lemma pell_mod_three {x d z : ℕ} (he : x % 3 = 0)
    (h : x ^ 4 = d * z ^ 2 + 1) : d % 3 = 2 := by
  have hx : x ^ 4 % 3 = 0 := by rw [Nat.pow_mod, he]
  rw [h] at hx
  have hmod : (d * z ^ 2 + 1) % 3 = ((d % 3) * (z % 3) ^ 2 + 1) % 3 := by
    exact (((Nat.mod_modEq d 3).symm.mul ((Nat.mod_modEq z 3).symm.pow 2)).add_right 1)
  rw [hmod] at hx
  have test : ∀ i j : Fin 3, (i.val * j.val ^ 2 + 1) % 3 = 0 → i.val = 2 := by decide
  exact test ⟨d % 3, Nat.mod_lt _ (by decide)⟩ ⟨z % 3, Nat.mod_lt _ (by decide)⟩ hx

private lemma root_mod_nine {x : ℕ} (hx : 1 ≤ x) (h₃ : x % 3 ≠ 0)
    (hl : (x - 1).Powerful) (hr : (x + 1).Powerful) : x % 9 = 1 ∨ x % 9 = 8 := by
  by_cases hm : x % 3 = 1
  · left
    have h : 3 ∣ x - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hh := Nat.dvd_iff_mod_eq_zero.mp (prime_sq_dvd_of_powerful hl Nat.prime_three h)
    change (x - 1) % 9 = 0 at hh
    omega
  · right
    have h : 3 ∣ x + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hh := Nat.dvd_iff_mod_eq_zero.mp (prime_sq_dvd_of_powerful hr Nat.prime_three h)
    change (x + 1) % 9 = 0 at hh
    omega

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1.H3 := by
  rintro h₁ h₂ ⟨x,a,b,c,u,v,w,hx,he,hn,ha,hb,hc,hu,hv,hw,hsu,hsv,hsw,huv,huw,hvw,_⟩
  let d := u * v * w
  let z := (a * b * c) * d
  have hsf : Squarefree d := by
    exact (Nat.squarefree_mul (huw.mul_left hvw)).mpr ⟨(Nat.squarefree_mul huv).mpr ⟨hsu,hsv⟩, hsw⟩
  have hp : x ^ 4 = d * z ^ 2 + 1 := by
    rw [← neighbor_product x (by omega), ha, hb, hc]
    dsimp only [d,z]
    ring
  have hd : d ∣ z := dvd_mul_left _ _
  have gu : 1 < d.gcd (x - 1) := by
    refine gcd_gt_one hu (by omega) ((dvd_mul_right u v).trans (dvd_mul_right _ w)) ?_
    rw [ha]
    exact cube_dvd a u
  have gv : 1 < d.gcd (x + 1) := by
    refine gcd_gt_one hv (by omega) ((dvd_mul_left v u).trans (dvd_mul_right _ w)) ?_
    rw [hb]
    exact cube_dvd b v
  have gw : 1 < d.gcd (x ^ 2 + 1) := by
    refine gcd_gt_one hw (by omega) (dvd_mul_left _ _) ?_
    rw [hc]
    exact cube_dvd c w
  have h8 := pell_mod_eight he hp
  have residue : (x % 6 = 0 ∧ d % 24 = 23) ∨
      ((x % 9 = 1 ∨ x % 9 = 8) ∧ d % 8 = 7) := by
    by_cases h3 : x % 3 = 0
    · have hD3 := pell_mod_three h3 hp
      exact Or.inl ⟨by omega, by omega⟩
    · have h9 := root_mod_nine (by omega) h3 (ha ▸ powerful_sq_cube a u)
        (hb ▸ powerful_sq_cube b v)
      exact Or.inr ⟨h9,h8⟩
  have hz : 0 < z := by
    by_contra! hz
    have hz0 : z = 0 := by omega
    have hx4 : 1 < x ^ 4 := by
      simpa using Nat.pow_lt_pow_left (show 1 < x by omega) (by decide : 4 ≠ 0)
    simp [hz0] at hp
    omega
  exact h₂ ⟨x,d,z,hx,he,hn,hsf,hd,hp,residue,gu,gv,gw,h₁ x d z (by omega) he
    (by omega) hsf hz hp⟩

private lemma nonsquare_of_kernel {d z s t : ℕ} (hd : Squarefree d)
    (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hprod : s * t = d * z ^ 2) (hg : 1 < d.gcd s) : ¬ ∃ r : ℕ, s = r ^ 2 := by
  rintro ⟨r, hr⟩
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show d.gcd s ≠ 1 by omega)
  have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left _ _)
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpt : ¬ p ∣ t := (hp.coprime_iff_not_dvd).mp (hc.coprime_dvd_left hps)
  have hd0 : d ≠ 0 := by
    intro h
    simp [h] at hprod
    omega
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hprod
    omega
  have hr0 : r ≠ 0 := by
    intro h
    simp [h] at hr
    omega
  have hdf : d.factorization p = 1 := by
    have hle := (Nat.squarefree_iff_factorization_le_one hd0).mp hd p
    have hlo := (hp.pow_dvd_iff_le_factorization hd0).mp (show p ^ 1 ∣ d by simpa using hpd)
    omega
  have htf := Nat.factorization_eq_zero_of_not_dvd hpt
  have h₁ : (s * t).factorization p = 2 * r.factorization p := by
    rw [Nat.factorization_mul hs.ne' ht.ne', Finsupp.add_apply, htf, add_zero, hr,
      Nat.factorization_pow]
    simp [two_smul, two_mul]
  have h₂ : (d * z ^ 2).factorization p = 1 + 2 * z.factorization p := by
    rw [Nat.factorization_mul hd0 (pow_ne_zero _ hz0), Finsupp.add_apply, hdf,
      Nat.factorization_pow]
    simp [two_smul, two_mul]
  rw [hprod, h₂] at h₁
  omega

private lemma recover_factors {x d z : ℕ} (hx : 1024 < x) (he : x % 2 = 0)
    (hn : ¬ x.Powerful) (hd : Squarefree d) (hz : d ∣ z) (hp : x ^ 4 = d * z ^ 2 + 1)
    (hga : 1 < d.gcd (x - 1)) (hgb : 1 < d.gcd (x + 1)) (hgc : 1 < d.gcd (x ^ 2 + 1)) :
    ¬ OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1.H3 := by
  let A := x - 1
  let B := x + 1
  let C := x ^ 2 + 1
  have ha : 0 < A := by dsimp [A]; omega
  have hb : 0 < B := by dsimp [B]; omega
  have hc : 0 < C := by dsimp [C]; omega
  obtain ⟨hab,hac,hbc⟩ : A.Coprime B ∧ A.Coprime C ∧ B.Coprime C :=
    coprime_neighbors (by omega) he
  have haC := hab.mul_right hac
  have hbC := hab.symm.mul_right hbc
  have hcC := hac.symm.mul_right hbc.symm
  have hprod : A * B * C = d * z ^ 2 :=
    Nat.add_right_cancel ((neighbor_product x (by omega)).trans hp)
  have hA : A * (B * C) = d * z ^ 2 := by rw [← mul_assoc, hprod]
  have hB : B * (A * C) = d * z ^ 2 := by rw [← mul_assoc, mul_comm B A, hprod]
  have hC : C * (A * B) = d * z ^ 2 := by rw [mul_comm C (A * B), hprod]
  obtain ⟨y, hy⟩ := hz
  have hform : d * z ^ 2 = y ^ 2 * d ^ 3 := by rw [hy]; ring
  have hpow : (d * z ^ 2).Powerful := by rw [hform]; exact powerful_sq_cube y d
  obtain ⟨a,u,hu,hsu,hau,hud⟩ := cube_kernel
    (powerful_of_coprime_factor haC (hA.symm ▸ hpow)) ha
    (nonsquare_of_kernel hd ha (Nat.mul_pos hb hc) haC hA hga)
  obtain ⟨b,v,hv,hsv,hbv,hvd⟩ := cube_kernel
    (powerful_of_coprime_factor hbC (hB.symm ▸ hpow)) hb
    (nonsquare_of_kernel hd hb (Nat.mul_pos ha hc) hbC hB hgb)
  obtain ⟨c,w,hw,hsw,hcw,hwd⟩ := cube_kernel
    (powerful_of_coprime_factor hcC (hC.symm ▸ hpow)) hc
    (nonsquare_of_kernel hd hc (Nat.mul_pos ha hb) hcC hC hgc)
  intro h
  exact h ⟨x,a,b,c,u,v,w,hx,he,hn,hau,hbv,hcw,hu,hv,hw,hsu,hsv,hsw,
    (hab.coprime_dvd_left hud).coprime_dvd_right hvd,
    (hac.coprime_dvd_left hud).coprime_dvd_right hwd,
    (hbc.coprime_dvd_left hvd).coprime_dvd_right hwd,
    fun p hprime hdiv => prime_divisor_four he hprime (hdiv.trans hwd)⟩

/-- The conditions on the gcds suffice to recover all three nontrivial kernels. -/
theorem fundamental_case_iff (hcohn : H1) :
    H2 ↔ OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1.H3 := by
  refine ⟨main hcohn, ?_⟩
  rintro h ⟨x,d,z,hx,he,hn,hd,hz,hp,_,ha,hb,hc,_⟩
  exact recover_factors hx he hn hd hz hp ha hb hc h

end Proof

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1
