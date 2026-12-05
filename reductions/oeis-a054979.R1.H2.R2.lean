import OMAReductions.R_oeis_a054979_R1

/-!
A 3-free e-perfect number must have two-adic valuation at least 203.
For odd p the exponent-two local sum contributes v₂(p+1) to the
two-adic budget, and exponent three contributes one. The other local
ratios are bounded by convergent tails. The finite rational certificates
round upwards at every multiplication and are checked in the kernel.
-/

namespace OMA.R_oeis_a054979_R1_H2_R2

open Finset OMA.S_oeis_a054979

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem three_dvd_of_two_exp_le_202 {k : ℕ} (hk : IsEPerfect k)
    (hlo : 2 ≤ k.factorization 2) (hhi : k.factorization 2 ≤ 202) : 3 ∣ k := by
  let S (p a : ℕ) : ℕ := ∑ b ∈ a.divisors, p ^ b

  let ratio (p a : ℕ) : ℚ := ((Nat.cast (S p a)) : ℚ) / (p : ℚ)^a

  let fourInc (p : ℕ) : ℚ := 1/(p : ℚ)^2 + 1/(p : ℚ)^3

  let highInc (p : ℕ) : ℚ := 1/((p : ℚ)^2*((p : ℚ)-1))

  have local_one (p : ℕ) : S p 1 = p := by simp [S]

  have local_two (p : ℕ) : S p 2 = p + p^2 := by
    simp [S, Nat.Prime.divisors Nat.prime_two]

  have local_three (p : ℕ) : S p 3 = p + p^3 := by
    simp [S, Nat.Prime.divisors (by decide : Nat.Prime 3)]

  have local_four (p : ℕ) : S p 4 = p + p^2 + p^4 := by
    simp [S, show (4:ℕ).divisors = {1,2,4} by decide +kernel]
    ring

  have prod_inc_bound {s : Finset ℕ} {u : ℕ → ℚ}
      (hu : ∀ p ∈ s, 0 ≤ u p) {b : ℚ} (hb : b < 1)
      (hs : ∑ p ∈ s, u p ≤ b) : ∏ p ∈ s, (1+u p) ≤ 1/(1-b) := by
    have key : ∀ w : Finset ℕ, (∀ p ∈ w, 0 ≤ u p) →
        (∏ p ∈ w, (1+u p)) * (1-∑ p ∈ w, u p) ≤ 1 := by
      intro w
      induction w using Finset.induction_on with
      | empty => simp
      | @insert p w hp ih =>
          intro hw
          have htail : ∀ q ∈ w, 0 ≤ u q := fun q hq => hw q (Finset.mem_insert_of_mem hq)
          have hx : 0 ≤ u p := hw p (Finset.mem_insert_self _ _)
          have hy : 0 ≤ ∑ q ∈ w, u q := Finset.sum_nonneg htail
          have hz : 0 ≤ ∏ q ∈ w, (1+u q) :=
            Finset.prod_nonneg (fun q hq => by linarith [htail q hq])
          rw [Finset.prod_insert hp, Finset.sum_insert hp]
          calc
            _ = (∏ q ∈ w, (1+u q)) * ((1+u p)*(1-(u p+∑ q ∈ w,u q))) := by ring
            _ ≤ (∏ q ∈ w, (1+u q)) * (1-∑ q ∈ w,u q) := by
              apply mul_le_mul_of_nonneg_left _ hz
              nlinarith only [sq_nonneg (u p), mul_nonneg hx hy]
            _ ≤ 1 := ih htail
    apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
    refine (mul_le_mul_of_nonneg_left (by linarith only [hs]) ?_).trans (key s hu)
    exact Finset.prod_nonneg (fun q hq => by linarith [hu q hq])

  have sum_adjacent (f : ℕ → ℚ) (N : ℕ) :
      ∑ i ∈ Finset.range N, (f i-f (i+1)) = f 0-f N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring

  have sum_progression_upper (s : Finset ℕ) (u : ℕ → ℚ) (a b : ℕ)
      (hb : 0 < b) (hu : ∀ p : ℕ, 0 ≤ u (a+b*p))
      (h : ∀ p ∈ s, ∃ i : ℕ, p = a+b*i) :
      ∑ p ∈ s, u p ≤ ∑ i ∈ range (s.sup id+1), u (a+b*i) := by
    let t := (range (s.sup id+1)).image (fun i => a+b*i)
    have hsub : s ⊆ t := by
      intro p hp
      obtain ⟨i, rfl⟩ := h p hp
      have hbip : i ≤ a+b*i := (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_left _ _)
      have hi := hbip.trans (Finset.le_sup (f:=id) hp)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    calc
      _ ≤ ∑ p ∈ t, u p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
        exact hu i)
      _ = _ := by
        dsimp [t]
        apply Finset.sum_image
        intro i _ j _ he
        exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)

  have local_ratio_two {p : ℕ} (hp : 0 < p) :
      ratio p 2 = 1+1/(p:ℚ) := by
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [ratio,local_two]
    push_cast
    field_simp [hpq]
    ring

  have local_ratio_three {p : ℕ} (hp : 0 < p) :
      ratio p 3 = 1+1/(p:ℚ)^2 := by
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [ratio,local_three]
    push_cast
    field_simp [hpq]
    ring

  have local_ratio_four {p : ℕ} (hp : 0 < p) :
      ratio p 4 = 1+fourInc p := by
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [ratio,local_four,fourInc]
    push_cast
    field_simp [hpq]
    <;> ring

  have local_ratio_high {p a : ℕ} (hp : 5 ≤ p) (ha : 5 ≤ a) :
      ratio p a ≤ 1+highInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℚ) < p := by linarith
    have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
    have hsub : a.properDivisors ⊆ range (a/2+1) := by
      intro b hb
      obtain ⟨⟨d,hbd⟩,hlt⟩ := Nat.mem_properDivisors.mp hb
      have hd : 2 ≤ d := by by_contra! hd; interval_cases d <;> simp_all
      have ht := Nat.mul_le_mul_left b hd
      exact Finset.mem_range.mpr (by omega)
    have hsle : ∑ i ∈ a.properDivisors, (p:ℚ)^i ≤ ∑ i ∈ range (a/2+1), (p:ℚ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hpow : (p:ℚ)^(a/2+1) ≤ (p:ℚ)^(a-2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hs : (∑ i ∈ a.properDivisors, (p:ℚ)^i) ≤ (p:ℚ)^(a-2)/((p:ℚ)-1) := by
      apply (le_div_iff₀ hp1).mpr
      calc
        _ ≤ (∑ i ∈ range (a/2+1), (p:ℚ)^i)*((p:ℚ)-1) :=
          mul_le_mul_of_nonneg_right hsle hp1.le
        _ = (p:ℚ)^(a/2+1)-1 := geom_sum_mul _ _
        _ ≤ _ := by linarith
    have hexp : (p:ℚ)^a = (p:ℚ)^(a-2)*(p:ℚ)^2 := by rw [← pow_add]; congr 1; omega
    have hid : (p:ℚ)^a * highInc p = (p:ℚ)^(a-2)/((p:ℚ)-1) := by
      unfold highInc
      rw [hexp]
      field_simp [hp0.ne', hp1.ne']
    unfold ratio S
    rw [div_le_iff₀ (pow_pos hp0 _), mul_comm, mul_add, mul_one, hid,
      ← Nat.cons_self_properDivisors (by omega : a ≠ 0), Finset.sum_cons]
    push_cast
    linarith only [hs]

  have four_is_five_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
      (h3 : ¬3 ∣ S p 4) : p % 6 = 5 := by
    have hnot : p % 3 ≠ 0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hnot' : p % 3 ≠ 1 := by
      intro h
      apply h3
      have hm : p ≡ 1 [MOD 3] := by simpa [Nat.ModEq] using h
      have hh := (hm.add (hm.pow 2)).add (hm.pow 4)
      rw [local_four]
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hh)
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega

  let fullCharge (p a : ℕ) : ℕ :=
    if a=2 then (p+1).factorization 2 else if a=3 then 1 else 0

  let scaleBase (t : ℕ) : ℚ := 1+1/(t:ℚ)

  let correction (t p : ℕ) : ℚ :=
    max (1+highInc p)
      (max (if p%3=1 then (1+1/(p:ℚ))/(scaleBase t)^fullCharge p 2 else 1)
        (max ((1+1/(p:ℚ)^2)/scaleBase t) (if p%3=2 then 1+fourInc p else 1)))

  let tailInc (p : ℕ) : ℚ := 1/((p:ℚ)*((p:ℚ)-1))

  have scale_ge_one (t : ℕ) : 1 ≤ scaleBase t := by
    unfold scaleBase
    have h : 0 ≤ 1/(t:ℚ) := by positivity
    linarith

  have high_inc_nonneg {p : ℕ} (hp : 5 ≤ p) : 0 ≤ highInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    unfold highInc
    exact div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (by linarith))

  have correction_ge_one {t p : ℕ} (hp : 5 ≤ p) : 1 ≤ correction t p := by
    unfold correction
    exact (show (1:ℚ) ≤ 1+highInc p by linarith only [high_inc_nonneg hp]).trans (le_max_left _ _)

  have tail_inc_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ tailInc p := by
    have h : (3:ℚ) ≤ p := by exact_mod_cast hp
    unfold tailInc
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))

  have four_inc_le_tail {p : ℕ} (hp : 5 ≤ p) : fourInc p ≤ tailInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℚ) < p := by linarith
    have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
    unfold fourInc tailInc
    have heq : 1/(p:ℚ)^2+1/(p:ℚ)^3 = ((p:ℚ)+1)/(p:ℚ)^3 := by field_simp
    rw [heq, div_le_div_iff₀ (pow_pos hp0 _) (mul_pos hp0 hp1)]
    nlinarith only [hpq]

  have high_inc_le_tail {p : ℕ} (hp : 5 ≤ p) : highInc p ≤ tailInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℚ) < p := by linarith
    have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
    unfold highInc tailInc
    apply one_div_le_one_div_of_le (mul_pos hp0 hp1)
    apply mul_le_mul_of_nonneg_right _ hp1.le
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℚ) ≤ p by linarith)) hp0.le]

  have full_charge_dvd (p a : ℕ) (ho : Odd p) : 2^fullCharge p a ∣ S p a := by
    by_cases h2 : a=2
    · subst a
      unfold fullCharge
      rw [if_pos rfl, local_two, show p+p^2=p*(p+1) by ring]
      exact dvd_mul_of_dvd_right (Nat.ordProj_dvd (p+1) 2) p
    by_cases h3 : a=3
    · subst a
      have he : Even (p+p^3) := ho.add_odd (ho.pow)
      simpa [fullCharge, local_three] using (even_iff_two_dvd.mp he)
    · simp [fullCharge,h2,h3]

  have two_mod_three_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h3 : ¬3 ∣ S p 2) :
      p % 3 = 1 := by
    have hnot : p%3 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hnot' : p%3 ≠ 2 := by
      intro h
      apply h3
      rw [local_two, show p+p^2=p*(p+1) by ring]
      exact dvd_mul_of_dvd_right (by omega : 3 ∣ p+1) p
    omega

  have local_below_correction {t p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 0 < a)
      (h3 : ¬3 ∣ S p a) :
      ratio p a ≤ (scaleBase t)^fullCharge p a * correction t p := by
    have hb := scale_ge_one t
    have hb0 : 0 < scaleBase t := by linarith
    have h1 := correction_ge_one (t:=t) hp5
    by_cases hH : 5 ≤ a
    · have hR := local_ratio_high hp5 hH
      have hc : fullCharge p a = 0 := by unfold fullCharge; split_ifs <;> omega
      rw [hc,pow_zero,one_mul]
      exact hR.trans (le_max_left _ _)
    interval_cases a
    · simpa [ratio,local_one, hp.ne_zero, fullCharge] using h1
    · have hm := two_mod_three_one hp hp5 h3
      have hC : (1+1/(p:ℚ))/(scaleBase t)^fullCharge p 2 ≤ correction t p := by
        unfold correction
        rw [if_pos hm]
        exact (le_max_left _ _).trans (le_max_right _ _)
      rw [local_ratio_two hp.pos, mul_comm]
      exact (div_le_iff₀ (pow_pos hb0 _)).mp hC
    · have hC : (1+1/(p:ℚ)^2)/scaleBase t ≤ correction t p :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hT := (div_le_iff₀ hb0).mp hC
      rw [local_ratio_three hp.pos, mul_comm]
      simpa [fullCharge] using hT
    · have hm := four_is_five_mod_six hp hp5 h3
      have hm3 : p%3=2 := by omega
      rw [local_ratio_four hp.pos]
      simp only [fullCharge, show (4:ℕ) ≠ 2 by decide, show (4:ℕ) ≠ 3 by decide,
        if_false,pow_zero,one_mul]
      unfold correction
      rw [if_pos hm3]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

  have local_above_tail {t p a : ℕ} (ht : t ≤ p) (hp : p.Prime) (hp5 : 5 ≤ p)
      (ht0 : 3 ≤ t) (ha : 0 < a) :
      ratio p a ≤ (scaleBase t)^fullCharge p a * (1+tailInc p) := by
    have htail := tail_inc_nonneg (by omega : 3 ≤ p)
    have hOne : (1:ℚ) ≤ 1+tailInc p := by linarith only [htail]
    have hb := scale_ge_one t
    have htp : (t:ℚ) ≤ (p:ℚ) := by exact_mod_cast ht
    have htr : (0:ℚ) < (t:ℚ) := by exact_mod_cast (show 0 < t by omega)
    have hpr : (5:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp5
    by_cases hH : 5 ≤ a
    · have hR := local_ratio_high hp5 hH
      have hc : fullCharge p a = 0 := by unfold fullCharge; split_ifs <;> omega
      rw [hc,pow_zero,one_mul]
      exact hR.trans (by linarith only [high_inc_le_tail hp5])
    interval_cases a
    · simpa [ratio,local_one,hp.ne_zero,fullCharge] using hOne
    · have hcharge : 1 ≤ fullCharge p 2 := by
        simp only [fullCharge, if_pos rfl]
        apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
        exact even_iff_two_dvd.mp ((hp.odd_of_ne_two (by omega)).add_one)
      have hq : ratio p 2 ≤ scaleBase t := by
        rw [local_ratio_two hp.pos]
        unfold scaleBase
        exact add_le_add_right (one_div_le_one_div_of_le htr htp) _
      exact hq.trans ((by simpa using pow_le_pow_right₀ hb hcharge :
        scaleBase t ≤ (scaleBase t)^fullCharge p 2).trans
          (le_mul_of_one_le_right (by positivity) hOne))
    · have htp2 : (t:ℚ) ≤ (p:ℚ)^2 := htp.trans (by nlinarith [mul_nonneg (show (0:ℚ) ≤ p by linarith) (sub_nonneg.mpr (show (1:ℚ) ≤ p by linarith))])
      have hq : ratio p 3 ≤ scaleBase t := by
        rw [local_ratio_three hp.pos]
        unfold scaleBase
        exact add_le_add_right (one_div_le_one_div_of_le htr htp2) _
      simpa [fullCharge] using hq.trans (le_mul_of_one_le_right (by linarith : 0 ≤ scaleBase t) hOne)
    · rw [local_ratio_four hp.pos]
      simp [fullCharge]
      exact four_inc_le_tail hp5

  have tail_sum (t : ℕ) (ht : 3 ≤ t) (s : Finset ℕ) (hs : ∀ p ∈ s, t ≤ p) :
      ∑ p ∈ s, tailInc p ≤ 1/((t:ℚ)-1) := by
    let N := s.sup id+1
    let f := fun i : ℕ => (1:ℚ)/((t:ℚ)-1+i)
    have htr : (3:ℚ) ≤ t := by exact_mod_cast ht
    have hs' := sum_progression_upper s tailInc t 1 (by decide)
      (fun i => tail_inc_nonneg (by omega))
      (fun p hp => ⟨p-t, by have := hs p hp; omega⟩)
    have hformula (i : ℕ) : tailInc (t+1*i) = f i-f (i+1) := by
      unfold tailInc f
      push_cast
      simp only [one_mul]
      have hi : (0:ℚ) ≤ i := by positivity
      field_simp [show (t:ℚ)+i ≠ 0 by linarith, show (t:ℚ)+i-1 ≠ 0 by linarith,
        show (t:ℚ)-1+i ≠ 0 by linarith, show (t:ℚ)-1+(i+1) ≠ 0 by linarith]
      <;> ring
    calc
      _ ≤ ∑ i ∈ range N, tailInc (t+1*i) := hs'
      _ = f 0-f N := by simp_rw [hformula]; exact sum_adjacent f N
      _ ≤ _ := by
        have hfn : 0 ≤ f N := by
          unfold f
          exact div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg N : (0:ℚ) ≤ N)])
        have h0 : f 0 = 1/((t:ℚ)-1) := by simp [f]
        rw [h0]
        linarith only [hfn]

  have tail_product (t : ℕ) (ht : 3 ≤ t) (s : Finset ℕ) (hs : ∀ p ∈ s, t ≤ p) :
      ∏ p ∈ s, (1+tailInc p) ≤ ((t:ℚ)-1)/((t:ℚ)-2) := by
    have htr : (3:ℚ) ≤ t := by exact_mod_cast ht
    have h1 : 0 < (t:ℚ)-1 := by linarith
    have h2 : 0 < (t:ℚ)-2 := by linarith
    have hb : 1/((t:ℚ)-1) < 1 := (div_lt_iff₀ h1).mpr (by linarith)
    have hprod := prod_inc_bound (s:=s) (u:=tailInc)
      (fun p hp => tail_inc_nonneg (ht.trans (hs p hp))) hb (tail_sum t ht s hs)
    have heq : (1:ℚ)/(1-1/((t:ℚ)-1)) = ((t:ℚ)-1)/((t:ℚ)-2) := by
      have h3 : (1:ℚ)-1/((t:ℚ)-1) ≠ 0 := (sub_pos.mpr hb).ne'
      apply (div_eq_iff h3).mpr
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff h2.ne').mpr
      field_simp [h1.ne']
      <;> ring
    rwa [heq] at hprod

  let wheelPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}

  let wheel : ℕ := ∏ p ∈ wheelPrimes, p

  let candidate (p : ℕ) : Prop :=
    5 ≤ p ∧ (p ∈ wheelPrimes ∨ p.Coprime wheel)
  letI candidateDecidable (p : ℕ) : Decidable (candidate p) := by unfold candidate; infer_instance

  have wheel_small_primes :
      ∀ p : Fin 54, p.val.Prime → p.val ∈ wheelPrimes := by decide +kernel

  have wheel_mem_range (p : ℕ) (hp : p ∈ wheelPrimes) : 0 < p ∧ p≤53 := by
    have h : ∀ q ∈ wheelPrimes, 0 < q ∧ q≤53 := by decide +kernel
    exact h p hp

  have prime_is_candidate {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : candidate p := by
    refine ⟨h5,?_⟩
    by_cases h : p < 54
    · exact Or.inl (wheel_small_primes ⟨p,h⟩ hp)
    · right
      unfold wheel
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have hh := wheel_mem_range q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have := Nat.le_of_dvd hh.1 hd
      omega

  let scale : ℕ := 1000000000

  let correctionCeil (t p : ℕ) : ℕ := ⌈correction t p * ((Nat.cast (scale)) : ℚ)⌉₊

  let rescale (n : ℕ) : ℕ := (n+scale-1)/scale

  let correctionUpper (t n : ℕ) : ℕ :=
    Nat.rec scale (fun i acc => if candidate i then rescale (acc * correctionCeil t i) else acc) n

  have rescale_rounds_up (n : ℕ) : n ≤ scale*rescale n := by
    change n ≤ 1000000000 * ((n+1000000000-1)/1000000000)
    omega

  have correction_upper (t n : ℕ) :
      (∏ p ∈ range n, (if candidate p then correction t p else 1)) ≤
        ((Nat.cast (correctionUpper t n)) : ℚ)/((Nat.cast (scale)) : ℚ) := by
    have hscale : 0 < ((Nat.cast (scale)) : ℚ) := by norm_num [scale]
    induction n with
    | zero => norm_num [correctionUpper,scale]
    | succ n ih =>
        rw [Finset.prod_range_succ]
        change (∏ p ∈ range n, (if candidate p then correction t p else 1)) *
            (if candidate n then correction t n else 1) ≤
          (Nat.cast (if candidate n then rescale (correctionUpper t n * correctionCeil t n)
            else correctionUpper t n) : ℚ)/((Nat.cast (scale)) : ℚ)
        by_cases h : candidate n
        · rw [if_pos h, if_pos h]
          have hcorr0 : 0 ≤ correction t n := zero_le_one.trans (correction_ge_one h.1)
          have hceil : correction t n ≤ ((Nat.cast (correctionCeil t n)) : ℚ)/((Nat.cast (scale)) : ℚ) :=
            (le_div_iff₀ hscale).mpr (Nat.le_ceil _)
          have hh : ((Nat.cast (correctionUpper t n)) : ℚ)*((Nat.cast (correctionCeil t n)) : ℚ) ≤
              ((Nat.cast (scale)) : ℚ)*((Nat.cast (rescale (correctionUpper t n * correctionCeil t n))) : ℚ) := by
            exact_mod_cast rescale_rounds_up (correctionUpper t n * correctionCeil t n)
          calc
            _ ≤ (((Nat.cast (correctionUpper t n)) : ℚ)/((Nat.cast (scale)) : ℚ))*correction t n :=
              mul_le_mul_of_nonneg_right ih hcorr0
            _ ≤ (((Nat.cast (correctionUpper t n)) : ℚ)/((Nat.cast (scale)) : ℚ))*(((Nat.cast (correctionCeil t n)) : ℚ)/((Nat.cast (scale)) : ℚ)) :=
              mul_le_mul_of_nonneg_left hceil (by positivity)
            _ ≤ _ := by
              field_simp [hscale.ne']
              nlinarith only [hh]
        · simp only [if_neg h,mul_one]
          exact ih

  have full_ratio_budget (t : ℕ) (ht : 3 ≤ t) (s : Finset ℕ) (a : ℕ → ℕ) (b : ℕ)
      (hp : ∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ 0 < a p)
      (h3 : ∀ p ∈ s, ¬3 ∣ S p (a p))
      (hb : ∑ p ∈ s, fullCharge p (a p) ≤ b) :
      ∏ p ∈ s, ratio p (a p) ≤
        (scaleBase t)^b * (((Nat.cast (correctionUpper t t)) : ℚ)/((Nat.cast (scale)) : ℚ)) * (((t:ℚ)-1)/((t:ℚ)-2)) := by
    let lo := s.filter (· < t)
    let hi := s.filter (t ≤ ·)
    have hlo : lo ⊆ (range t).filter candidate := by
      intro p h
      obtain ⟨hm, hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr hlt, prime_is_candidate (hp p hm).1 (hp p hm).2.1⟩
    have hP : ∏ p ∈ lo, correction t p ≤ ((Nat.cast (correctionUpper t t)) : ℚ)/((Nat.cast (scale)) : ℚ) := by
      refine (Finset.prod_le_prod_of_subset_of_one_le hlo ?_ ?_).trans ?_
      · intro p hx
        exact zero_le_one.trans (correction_ge_one (hp p (mem_filter.mp hx).1).2.1)
      · intro p hx _
        exact correction_ge_one (mem_filter.mp hx).2.1
      · simpa only [Finset.prod_filter] using correction_upper t t
    have hT : ∏ p ∈ hi, (1+tailInc p) ≤ ((t:ℚ)-1)/((t:ℚ)-2) :=
      tail_product t ht hi (fun p h => (mem_filter.mp h).2)
    have hPow : (scaleBase t)^(∑ p ∈ s, fullCharge p (a p)) ≤ (scaleBase t)^b :=
      pow_le_pow_right₀ (scale_ge_one t) hb
    have hP0 : 0 ≤ ∏ p ∈ lo, correction t p :=
      prod_nonneg (fun p h => zero_le_one.trans (correction_ge_one (hp p (mem_filter.mp h).1).2.1))
    have hT0 : 0 ≤ ∏ p ∈ hi, (1+tailInc p) :=
      prod_nonneg (fun p h => add_nonneg zero_le_one (tail_inc_nonneg (ht.trans (mem_filter.mp h).2)))
    have hBase0 : 0 ≤ scaleBase t := zero_le_one.trans (scale_ge_one t)
    calc
      _ ≤ ∏ p ∈ s, (scaleBase t)^fullCharge p (a p) *
        (if p<t then correction t p else 1) * (if t≤p then 1+tailInc p else 1) := by
        apply Finset.prod_le_prod (fun p _ => by unfold ratio; positivity)
        intro p h
        obtain ⟨hprime, h5, ha⟩ := hp p h
        by_cases hlt : p<t
        · simpa [hlt, show ¬t≤p by omega] using local_below_correction (t:=t) hprime h5 ha (h3 p h)
        · simpa [hlt, show t≤p by omega] using local_above_tail (show t≤p by omega) hprime h5 ht ha
      _ = (scaleBase t)^(∑ p ∈ s, fullCharge p (a p)) *
          (∏ p ∈ lo, correction t p) * (∏ p ∈ hi, (1+tailInc p)) := by
        simp only [lo,hi,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_filter]
      _ ≤ _ := by gcongr

  let cutoff (a : ℕ) : ℕ := if a≤10 then 40 else if a≤47 then 300 else if a≤139 then 1000 else 3000

  let capScaled (t : ℕ) : ℕ := if t=40 then 1191846000 else if t=300 then 1511600000
    else if t=1000 then 1702164000 else 1869401000

  have cap_cert_40 : correctionUpper 40 40 ≤ capScaled 40 := by decide +kernel

  have cap_cert_300 : correctionUpper 300 300 ≤ capScaled 300 := by decide +kernel

  have cap_cert_1000 : correctionUpper 1000 1000 ≤ capScaled 1000 := by decide +kernel

  have cap_cert_3000 : correctionUpper 3000 3000 ≤ capScaled 3000 := by decide +kernel

  have cap_cert (a : ℕ) : correctionUpper (cutoff a) (cutoff a) ≤ capScaled (cutoff a) := by
    unfold cutoff
    split_ifs
    · exact cap_cert_40
    · exact cap_cert_300
    · exact cap_cert_1000
    · exact cap_cert_3000

  let capBound (a : ℕ) : ℚ :=
    (scaleBase (cutoff a))^a * (((Nat.cast (capScaled (cutoff a))) : ℚ)/((Nat.cast (scale)) : ℚ)) *
      ((((Nat.cast (cutoff a)) : ℚ)-1)/(((Nat.cast (cutoff a)) : ℚ)-2))

  have cutoff_ge_three (a : ℕ) : 3 ≤ cutoff a := by
    unfold cutoff
    split_ifs <;> decide

  have cap_bound (a : ℕ) :
      (scaleBase (cutoff a))^a * (((Nat.cast (correctionUpper (cutoff a) (cutoff a))) : ℚ)/((Nat.cast (scale)) : ℚ)) *
        ((((Nat.cast (cutoff a)) : ℚ)-1)/(((Nat.cast (cutoff a)) : ℚ)-2)) ≤ capBound a := by
    have ht : (3:ℚ) ≤ (Nat.cast (cutoff a) : ℚ) := by exact_mod_cast cutoff_ge_three a
    have hc : ((Nat.cast (correctionUpper (cutoff a) (cutoff a))) : ℚ) ≤ (Nat.cast (capScaled (cutoff a)) : ℚ) := by
      exact_mod_cast cap_cert a
    have hd : 0 ≤ (((Nat.cast (cutoff a)) : ℚ)-1)/(((Nat.cast (cutoff a)) : ℚ)-2) := div_nonneg (by linarith) (by linarith)
    have hg : (0:ℚ) ≤ scaleBase (cutoff a) := zero_le_one.trans (scale_ge_one _)
    unfold capBound
    gcongr

  have local_two_even {a : ℕ} : 2 ∣ S 2 a := by
    unfold S
    apply Finset.dvd_sum
    intro b hb
    exact dvd_pow_self 2 (Nat.pos_of_mem_divisors hb).ne'

  let numericCheck (a : ℕ) : Prop := ¬3 ∣ S 2 a → ratio 2 a * capBound a < 2

  have numeric_checks_40 : ∀ a : Fin 11, 2 ≤ a.val → numericCheck a.val := by decide +kernel

  have numeric_checks_300 : ∀ a : Fin 37, numericCheck (a.val+11) := by decide +kernel

  have numeric_checks_1000 : ∀ a : Fin 92, numericCheck (a.val+48) := by decide +kernel

  have numeric_checks_3000 : ∀ a : Fin 63, numericCheck (a.val+140) := by decide +kernel

  have numeric_checks (a : ℕ) (hlo : 2 ≤ a) (hhi : a ≤ 202) : numericCheck a := by
    by_cases h : a ≤ 10
    · exact numeric_checks_40 ⟨a,by omega⟩ hlo
    · by_cases h' : a ≤ 47
      · have e : a-11+11 = a := by omega
        simpa only [e] using numeric_checks_300 ⟨a-11,by omega⟩
      · by_cases h'' : a ≤ 139
        · have e : a-48+48 = a := by omega
          simpa only [e] using numeric_checks_1000 ⟨a-48,by omega⟩
        · have e : a-140+140 = a := by omega
          simpa only [e] using numeric_checks_3000 ⟨a-140,by omega⟩

  have three_dvd_of_two_exp_le_202 {k : ℕ} (hk : IsEPerfect k)
      (hlo : 2 ≤ k.factorization 2) (hhi : k.factorization 2 ≤ 202) : 3 ∣ k := by
    by_contra hNo
    obtain ⟨hk0, hprod⟩ := hk
    let F := k.primeFactors
    let a := k.factorization
    let O := F.erase 2
    have h2d : 2 ∣ k := (Nat.prime_two.dvd_iff_one_le_factorization hk0.ne').mpr (by omega)
    have h2F : 2 ∈ F := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2d,hk0.ne'⟩
    change ∏ p ∈ F, S p (a p) = 2*k at hprod
    have no3 : ∀ p ∈ F, ¬3 ∣ S p (a p) := by
      intro p hp hh
      have hD : 3 ∣ 2*k := by rw [← hprod]; exact hh.trans (Finset.dvd_prod_of_mem _ hp)
      exact hNo ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hD |>.resolve_left (by decide))
    have hpO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p ∧ 0 < a p := by
      intro p h
      obtain ⟨hnot2, hF⟩ := Finset.mem_erase.mp h
      obtain ⟨hp, hdvp, _⟩ := Nat.mem_primeFactors.mp hF
      have hp2 := hp.two_le
      have hnot3 : p ≠ 3 := fun e => hNo (e ▸ hdvp)
      have hnot4 : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
      exact ⟨hp,by omega, (hp.dvd_iff_one_le_factorization hk0.ne').mp hdvp⟩
    have hTab : ratio 2 (a 2) * capBound (a 2) < 2 :=
      numeric_checks (a 2) hlo hhi (no3 2 h2F)
    have hdivNat : (∏ p ∈ O, S p (a p)) ∣ k := by
      obtain ⟨v, hv⟩ := (local_two_even (a:=a 2))
      have hOuter : S 2 (a 2) * ∏ p ∈ O, S p (a p) = 2*k := by
        exact (Finset.mul_prod_erase F (fun p => S p (a p)) h2F).trans hprod
      change S 2 (a 2) = 2*v at hv
      rw [hv, Nat.mul_assoc] at hOuter
      exact ⟨v, by rw [Nat.mul_comm]; exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hOuter).symm⟩
    have hcharge : 2^(∑ p ∈ O, fullCharge p (a p)) ∣ k := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Dvd.dvd.trans _ hdivNat
      exact Finset.prod_dvd_prod_of_dvd _ _
        (fun p h => full_charge_dvd p (a p) ((hpO p h).1.odd_of_ne_two (Finset.mem_erase.mp h).1))
    have hb : ∑ p ∈ O, fullCharge p (a p) ≤ a 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hk0.ne').mp hcharge
    have hu := (full_ratio_budget (cutoff (a 2)) (cutoff_ge_three (a 2)) O a (a 2) hpO
      (fun p h => no3 p (Finset.mem_erase.mp h).2) hb).trans (cap_bound (a 2))
    have hrat : ∏ p ∈ F, ratio p (a p) = 2 := by
      have hdenNat : ∏ p ∈ F, p^(a p) = k := by
        simpa [F,a,Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk0.ne'
      have hden : ∏ p ∈ F, (p:ℚ)^(a p) = (k:ℚ) := by exact_mod_cast hdenNat
      have hnum : ∏ p ∈ F, ((Nat.cast (S p (a p))) : ℚ) = (2:ℚ)*(k:ℚ) := by exact_mod_cast hprod
      simp only [ratio,Finset.prod_div_distrib,hnum,hden]
      field_simp [show (k:ℚ) ≠ 0 by exact_mod_cast hk0.ne']
    have hrat' : ratio 2 (a 2) * ∏ p ∈ O, ratio p (a p) = 2 := by
      exact (Finset.mul_prod_erase F (fun p => ratio p (a p)) h2F).trans hrat
    have h0 : 0 ≤ ratio 2 (a 2) :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) _)
    have hlt := mul_le_mul_of_nonneg_left hu h0
    rw [hrat'] at hlt
    exact (not_lt_of_ge hlt) hTab


  exact three_dvd_of_two_exp_le_202 hk hlo hhi

-- Stripping a prime of exponent one also appears in the prior reduction by journeyseeker29-dotcom.
private theorem sigma_at_single_three (m : ℕ) (hm : m ≠ 0) (h3 : ¬ 3 ∣ m) :
    sigmaE (3 * m) = 3 * sigmaE m := by
  classical
  have hnot : 3 ∉ m.primeFactors := fun h => h3 (Nat.dvd_of_mem_primeFactors h)
  have hF : (3*m).primeFactors = insert 3 m.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hm, Nat.prime_three.primeFactors, Finset.insert_eq]
  have he (p : ℕ) :
      (3*m).factorization p = (Finsupp.single 3 1) p + m.factorization p := by
    rw [Nat.factorization_mul (by decide) hm, Nat.prime_three.factorization, Finsupp.add_apply]
  have h3e : (3*m).factorization 3 = 1 := by
    simp [he, Nat.factorization_eq_zero_of_not_dvd h3]
  unfold sigmaE
  rw [hF, Finset.prod_insert hnot, h3e, Nat.divisors_one, Finset.sum_singleton, pow_one]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : 3 ≠ p := fun h => hnot (h.symm ▸ hp)
  simp [he, hp3]

/-- The evenness entry point strengthened to divisibility by four, as proved by xor2k. -/
def H1 : Prop := ∀ k : ℕ, IsEPerfect k → 4 ∣ k

/-- The remaining three-divisibility question lies above the finite two-adic range. -/
def H2 : Prop := ∀ k : ℕ, IsEPerfect k → 203 ≤ k.factorization 2 → 3 ∣ k

theorem main : H1 → H2 → OMA.R_oeis_a054979_R1.H2 := by
  intro h4 hLarge
  have all_three (k : ℕ) (hk : IsEPerfect k) : 3 ∣ k := by
    by_cases hl : 203 ≤ k.factorization 2
    · exact hLarge k hk hl
    · apply three_dvd_of_two_exp_le_202 hk _ (by omega)
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hk.1.ne').mp (h4 k hk)
  intro k hk
  obtain ⟨m, rfl⟩ := all_three k hk
  by_cases hm3 : 3 ∣ m
  · obtain ⟨c, rfl⟩ := hm3
    exact ⟨c, by ring⟩
  · have hm : 0 < m := by have h := hk.1; omega
    have hE : sigmaE (3*m) = 2*(3*m) := hk.2
    rw [sigma_at_single_three m hm.ne' hm3] at hE
    exact (hm3 (all_three m ⟨hm, by omega⟩)).elim


end OMA.R_oeis_a054979_R1_H2_R2
