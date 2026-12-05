import OMAStatements.S_oeis_a380686

-- Problem: A380686, Hanna's conjecture: the power series solution F is integral iff p is prime.
-- Upstream: formal-conjectures statements/oeis-a380686.lean:0 (declaration OMA.S_oeis_a380686.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Reuse: this is the merged proof proofs/oeis-a380681.lean from main (by Vaios Laschos); the
-- statement of oeis-a380686 is textually identical to that of oeis-a380681 apart from the namespace,
-- so only the namespace references are changed.

namespace Hannaa380686

open OMA.S_oeis_a380686 Finset

theorem zero_layer (p k : ℕ) (hp : 0 < p) (F : PowerSeries ℚ) : layer p 0 k F = 0 := by
  simp [layer, weight, term, firstIndex, hp]

private theorem small_term {p d j : ℕ} (hd : 0 < d) (hp : d < p) (hj : j ≤ d) (u : ℕ) :
    term p d j u = if u = 0 ∧ j = d then (-1 : ℤ) ^ (d+1) * ((p+d-1).choose d : ℤ) else 0 := by
  have hfirst (n : ℕ) : n * (p*n+p-j) ≠ d := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hd.ne
    · have ha := Nat.le_mul_of_pos_right p hn
      have hb := Nat.le_mul_of_pos_left (p*n+p-j) hn
      omega
  simp only [term, if_neg (hfirst _), zero_add]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · by_cases h : j = d
    · subst j
      simp [Nat.add_comm]
    · simp [h]
  · have ha := Nat.le_mul_of_pos_right p hu
    have hb : p*u+j ≤ (u+1)*(p*u+j) := Nat.le_mul_of_pos_left _ (Nat.succ_pos u)
    have hc : (u+1)*(p*u+j) ≠ d := by omega
    simp [hc, Nat.ne_of_gt hu]

private theorem low_weight {p d j : ℕ} (hd : 0 < d) (hp : d < p) (hj : j ≤ d) :
    weight p d j = if j = d then (-1 : ℤ) ^ (d+1) * ((p+d-1).choose d : ℤ) else 0 := by
  simp only [weight, small_term hd hp hj]
  by_cases h : j = d <;> simp [h]

theorem low_layer {p d k : ℕ} (hd : 0 < d) (hp : d < p) (F : PowerSeries ℚ) :
    layer p d k F = ((-1 : ℚ)^(d+1) * ((p+d-1).choose d : ℚ)) * PowerSeries.coeff k (F^d) := by
  rw [layer, Finset.sum_eq_single d]
  · rw [low_weight hd hp le_rfl, if_pos rfl]
    push_cast
    rfl
  · intro j hj hne
    rw [low_weight hd hp (by simpa using hj), if_neg hne]
    simp
  · simp

theorem no_unit {F : PowerSeries ℚ} (h : satisfies 1 F) : False := by
  have hz := zero_layer 1 1 (by decide) F
  have h0 : weight 1 1 0 = 0 := by decide
  have h1 : weight 1 1 1 = 0 := by decide
  have h11 : layer 1 1 0 F = 0 := by simp [layer, Finset.sum_range_succ, h0, h1]
  have he := h.2 1
  norm_num [Finset.sum_range_succ, hz, h11] at he

end Hannaa380686

namespace Hannaa380686
open OMA.S_oeis_a380686

private lemma lucas (p n j : ℕ) (hp : p.Prime) :
    ((n.choose j : ℕ) : ZMod p) =
      (((n%p).choose (j%p) * (n/p).choose (j/p) : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).2
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private lemma top_pos (p u j : ℕ) (hp : p.Prime) (hj : j%p ≠ 0) :
    ((p*u).choose j : ZMod p) = 0 := by
  rw [lucas p (p*u) j hp]
  simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]

private lemma top_neg (p m j : ℕ) (hp : p.Prime) (hj : j%p ≠ 0) :
    (((p*m+j-1).choose j : ℕ) : ZMod p) = 0 := by
  have hjpos : 0<j := by
    by_contra h
    have : j=0 := by omega
    simp [this] at hj
  have heq : p*m+j-1 = p*m+(j-1) := by omega
  have hrem : (j-1)%p < j%p := by
    rw [← Nat.mod_sub_of_le (by omega : 1 ≤ j%p)]
    omega
  rw [lucas p _ j hp, heq]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]
  rw [Nat.choose_eq_zero_of_lt hrem]
  simp

private lemma lucas_pos_multiple (p n l : ℕ) (hp : p.Prime) :
    (((p*n).choose (p*l) : ℕ) : ZMod p) = ((n.choose l : ℕ) : ZMod p) := by
  rw [lucas p _ _ hp]
  simp [hp.pos]

private lemma lucas_neg_multiple (p u l : ℕ) (hp : p.Prime) :
    (((p*(u+1)+p*l-1).choose (p*l) : ℕ) : ZMod p) =
      (((u+l).choose l : ℕ) : ZMod p) := by
  have hp0 := hp.pos
  have hp1 : p-1<p := by omega
  have htop : p*(u+1)+p*l-1 = p*(u+l)+(p-1) := by
    have h : p*(u+1)+p*l = p*(u+l)+p := by ring
    rw [h]
    omega
  rw [lucas p _ _ hp, htop]
  simp [hp0, Nat.add_mod, Nat.add_div, Nat.mod_eq_of_lt hp1, Nat.div_eq_of_lt hp1, Nat.not_le.mpr hp1]

private lemma signs_cancel (p u l : ℕ) (hp : p.Prime) :
    (-1 : ZMod p)^(u+l) + (-1 : ZMod p)^(u+1+p*l) = 0 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h : (-1 : ZMod 2) = 1 := by decide
    simp only [h, one_pow]
    decide
  · have hpodd : (-1 : ZMod p)^p = -1 := by
      rw [neg_one_pow_eq_pow_mod_two, hodd]
      simp
    rw [pow_add, pow_add, pow_mul, hpodd]
    ring

private lemma term_zero (p d j u : ℕ) (hp : p.Prime) :
    (term p d j u : ZMod p) = 0 := by
  by_cases hj : j%p = 0
  · have hjdvd : p∣j := Nat.dvd_of_mod_eq_zero hj
    obtain ⟨l, rfl⟩ := hjdvd
    have hind : firstIndex p (p*l) = l := by simp [firstIndex, hp.pos]
    have hsub : p*(u+l)+p-p*l = p*(u+1) := by
      have h : p*(u+l)+p = p*(u+1)+p*l := by ring
      rw [h, Nat.add_sub_cancel]
    have hdeg : (u+l)*(p*(u+l)+p-p*l)=(u+1)*(p*u+p*l) := by
      rw [hsub]
      ring
    unfold term
    simp only [hind, hdeg]
    split_ifs with hd
    · push_cast
      rw [lucas_pos_multiple p (u+l) l hp, lucas_neg_multiple p u l hp]
      have hs := signs_cancel p u l hp
      calc
        _ = ((-1 : ZMod p)^(u+l) + (-1)^(u+1+p*l))*((u+l).choose l : ℕ) := by ring
        _ = 0 := by rw [hs]; simp
    · simp
  · have hpos := top_pos p (u+firstIndex p j) j hp hj
    have hneg := top_neg p (u+1) j hp hj
    unfold term
    dsimp only
    push_cast
    split_ifs <;> simp_all

theorem prime_dvd_weight {p : ℕ} (hp : p.Prime) (d j : ℕ) :
    (p : ℤ) ∣ OMA.S_oeis_a380686.weight p d j := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  simp only [weight, Int.cast_sum]
  apply Finset.sum_eq_zero
  intro u hu
  exact term_zero p d j u hp

end Hannaa380686

namespace Hannaa380686
open Finset OMA.S_oeis_a380686

lemma coeff_pow_integral {F : PowerSeries ℚ} {k : ℕ}
    (h : ∀ i ≤ k, ∃ z : ℤ, PowerSeries.coeff i F = (z : ℚ)) (j : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff k (F ^ j) = (z : ℚ) := by
  let R : Subring ℚ := (Int.castRingHom ℚ).range
  have hr : ∀ j k, (∀ i ≤ k, PowerSeries.coeff i F ∈ R) →
      PowerSeries.coeff k (F ^ j) ∈ R := by
    intro j
    induction j with
    | zero =>
      intro k h
      simp only [pow_zero, PowerSeries.coeff_one]
      split_ifs <;> simp [R]
    | succ j ih =>
      intro k h
      rw [pow_succ, PowerSeries.coeff_mul]
      apply R.sum_mem
      intro q hq
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      exact R.mul_mem (ih q.1 (fun i hi => h i (by omega))) (h q.2 (by omega))
  have hf : ∀ i ≤ k, PowerSeries.coeff i F ∈ R := by
    intro i hi
    obtain ⟨z, hz⟩ := h i hi
    exact ⟨z, hz.symm⟩
  obtain ⟨z, hz⟩ := hr j k hf
  exact ⟨z, hz.symm⟩

lemma sum_mul_int {α : Type} (s : Finset α) (p : ℕ) (f : α → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (p : ℚ) * (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = (p : ℚ) * (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := hf a (mem_insert_self _ _)
    obtain ⟨v, hv⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    refine ⟨u+v, ?_⟩
    simp only [sum_insert ha, hu, hv, Int.cast_add]
    ring

lemma layer_mul_int {p d k : ℕ} (hp : p.Prime) (F : PowerSeries ℚ)
    (hF : ∀ i ≤ k, ∃ z : ℤ, PowerSeries.coeff i F = (z : ℚ)) :
    ∃ z : ℤ, layer p d k F = (p : ℚ) * (z : ℚ) := by
  unfold layer
  apply sum_mul_int
  intro j hj
  obtain ⟨u, hu⟩ := prime_dvd_weight hp d j
  obtain ⟨v, hv⟩ := coeff_pow_integral hF j
  refine ⟨u*v, ?_⟩
  rw [hu, hv]
  push_cast
  ring

theorem prime_implies_integral {p : ℕ} (hp : p.Prime) {F : PowerSeries ℚ}
    (hf : satisfies p F) : integral F := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨1, by simpa using hf.1⟩
    · have hkpos : 0 < k := by omega
      have hlin : layer p 1 k F = (p : ℚ) * PowerSeries.coeff k F := by
        rw [low_layer (by omega) (by have := hp.two_le; omega) F]
        simp
      have heq := hf.2 (k+1)
      have hne : k+1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte] at heq
      rw [Finset.sum_range_succ'] at heq
      simp only [Nat.sub_zero, zero_layer p (k+1) hp.pos F] at heq
      rw [Finset.sum_range_succ'] at heq
      simp only [Nat.zero_add, show k+1-1 = k by omega, add_zero] at heq
      rw [hlin] at heq
      have hsum : ∃ z : ℤ,
          (∑ t ∈ range k, layer p (t+1+1) (k+1-(t+1+1)) F) = (p:ℚ)*(z:ℚ) := by
        apply sum_mul_int
        intro t ht
        apply layer_mul_int hp F
        intro i hi
        apply ih i
        have := mem_range.mp ht
        omega
      obtain ⟨z, hz⟩ := hsum
      rw [hz] at heq
      refine ⟨-z, ?_⟩
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      apply (mul_left_cancel₀ hpq)
      nlinarith

end Hannaa380686

namespace Hannaa380686
open Finset PowerSeries OMA.S_oeis_a380686
noncomputable section

/-- If all smaller binomial coefficients are multiples of p but the q-th is not,
then no integral solution can exist. -/
theorem integral_obstruction (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (hdiv : ∀ t : ℕ, 0 < t → t < q → p ∣ (p+t-1).choose t)
    (hbad : ¬ p ∣ (p+q-1).choose q)
    (low : ∀ d k : ℕ, 0 < d → d < p → ∀ F : PowerSeries ℚ,
      layer p d k F = ((-1:ℚ)^(d+1) * ((p+d-1).choose d : ℚ)) * coeff k (F^d))
    (zero : ∀ k : ℕ, ∀ F : PowerSeries ℚ, layer p 0 k F = 0)
    (F : PowerSeries ℚ) (hF : satisfies p F) : ¬ integral F := by
  intro hint
  have ht : ∀ t : ℕ, ∃ z : ℤ, t < q → layer p t (q-t) F = ((p:ℤ)*z : ℤ) := by
    intro t
    by_cases htq : t < q
    swap
    · exact ⟨0, by simp [htq]⟩
    by_cases ht0 : t = 0
    · subst t
      exact ⟨0, by simp [zero]⟩
    · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
      obtain ⟨u,hu⟩ := hdiv t htpos htq
      obtain ⟨v,hv⟩ := coeff_pow_integral (k := q-t) (fun i _ => hint i) t
      refine ⟨(-1:ℤ)^(t+1) * u * v, ?_⟩
      intro _
      rw [low t (q-t) htpos (lt_trans htq hqp) F, hv, hu]
      push_cast
      ring
  choose z hz using ht
  have hprefix : ∑ t ∈ range q, layer p t (q-t) F = ((p:ℤ) * ∑ t ∈ range q, z t : ℤ) := by
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t htq
    simpa only [Int.cast_mul, Int.cast_natCast] using hz t (mem_range.mp htq)
  have hqeq := hF.2 q
  rw [Finset.sum_range_succ] at hqeq
  have hq1 : q ≠ 1 := by omega
  simp only [hq1, ↓reduceIte] at hqeq
  rw [hprefix, low q (q-q) (by omega) hqp F] at hqeq
  have hf0 : constantCoeff F = 1 := by simpa only [← coeff_zero_eq_constantCoeff_apply] using hF.1
  simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, hf0, one_pow, mul_one] at hqeq
  have hdivq : (p : ℤ) ∣ ((p+q-1).choose q : ℤ) := by
    refine ⟨-((-1:ℤ)^(q+1) * ∑ t ∈ range q, z t), ?_⟩
    have hsign : (-1 : ℚ)^(q+1) * (-1:ℚ)^(q+1) = 1 := by
      rw [← pow_add]
      have he : q+1+(q+1) = 2*(q+1) := by omega
      rw [he, pow_mul]; norm_num
    have hcast : ((p:ℚ) * ((∑ t ∈ range q, z t : ℤ) : ℚ)) +
        (-1:ℚ)^(q+1) * ((p+q-1).choose q : ℚ) = 0 := by simpa using hqeq
    have hr : ((p+q-1).choose q : ℚ) = (p:ℚ) * (-((-1:ℚ)^(q+1) * ((∑ t ∈ range q, z t : ℤ) : ℚ))) := by
      linear_combination ((-1:ℚ)^(q+1)) * hcast - ((p+q-1).choose q : ℚ) * hsign
    exact_mod_cast hr
  exact hbad (by exact_mod_cast hdivq)
/-- Every smaller index is coprime to p, so the binomial coefficient is divisible by p. -/
theorem minfac_choose_dvd (p t : ℕ) (hp : 2 ≤ p) (ht : 0 < t) (hlt : t < p.minFac) :
    p ∣ (p+t-1).choose t := by
  have hp1 : p ≠ 1 := by omega
  have hc : p.Coprime t := ((Nat.coprime_factorial_iff hp1).2 hlt).coprime_dvd_right (Nat.dvd_factorial ht (le_refl t))
  have hid := Nat.choose_succ_right_eq (p+t-1) (t-1)
  have hs : t-1+1=t := by omega
  have hd : p+t-1-(t-1)=p := by omega
  rw [hs, hd] at hid
  apply hc.dvd_mul_right.mp
  rw [hid]
  exact dvd_mul_left p _

theorem composite_no_integral (p : ℕ) (hp : 2 ≤ p) (hnp : ¬ p.Prime)
    (hbad : ¬ p ∣ (p+p.minFac-1).choose p.minFac)
    (low : ∀ d k : ℕ, 0 < d → d < p → ∀ F : PowerSeries ℚ,
      layer p d k F = ((-1:ℚ)^(d+1) * ((p+d-1).choose d : ℚ)) * coeff k (F^d))
    (zero : ∀ k : ℕ, ∀ F : PowerSeries ℚ, layer p 0 k F = 0)
    (F : PowerSeries ℚ) (hF : satisfies p F) : ¬ integral F := by
  have hq : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hqp : p.minFac < p := (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp
  exact integral_obstruction p p.minFac hq hqp
    (fun t ht htq => minfac_choose_dvd p t hp ht htq) hbad low zero F hF

/-- At the least prime factor q, Lucas's theorem gives the penultimate binomial as 1 mod q. -/
theorem minfac_penultimate_mod (p : ℕ) (hp : 2 ≤ p) :
    (p+p.minFac-1).choose (p.minFac-1) % p.minFac = 1 := by
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq2 : 2 ≤ q := hq.two_le
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hmod : (p+q-1) % q = q-1 := by
    rw [show p+q-1 = p+(q-1) by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hqp,
      Nat.mod_eq_of_lt (by omega : q-1 < q)]
    simp [Nat.mod_eq_of_lt (by omega : q-1 < q)]
  have hrem : (q-1) % q = q-1 := Nat.mod_eq_of_lt (by omega)
  have hdiv : (q-1) / q = 0 := Nat.div_eq_of_lt (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p+q-1) (k := q-1) (p := q)
  change ((p+q-1).choose (q-1)) % q = _ at h
  rw [hmod, hrem, hdiv] at h
  simpa [Nat.mod_eq_of_lt (show 1 < q by omega)] using h

/-- The binomial at the first prime factor is not divisible by the composite parameter. -/
theorem minfac_choose_not_dvd (p : ℕ) (hp : 2 ≤ p) :
    ¬ p ∣ (p+p.minFac-1).choose p.minFac := by
  let q := p.minFac
  have hq : 2 ≤ q := (Nat.minFac_prime (by omega)).two_le
  have hprev := minfac_penultimate_mod p hp
  change (p+q-1).choose (q-1) % q = 1 at hprev
  have hid := Nat.choose_succ_right_eq (p+q-1) (q-1)
  rw [show q-1+1=q by omega, show p+q-1-(q-1)=p by omega] at hid
  intro h
  obtain ⟨v,hv⟩ := h
  rw [hv] at hid
  have hc : p * (v*q) = p * (p+q-1).choose (q-1) := by nlinarith [hid]
  have he := Nat.eq_of_mul_eq_mul_left (by omega : 0<p) hc
  have hzd : q ∣ (p+q-1).choose (q-1) := ⟨v, by nlinarith⟩
  have hz := Nat.mod_eq_zero_of_dvd hzd
  omega

end
end Hannaa380686

theorem OMA.solution : type_of% @OMA.S_oeis_a380686.main := by
  intro p hp F hF
  by_cases h1 : p = 1
  · subst p
    exact (Hannaa380686.no_unit hF).elim
  have hp2 : 2 ≤ p := by omega
  constructor
  · intro hi
    by_contra hnp
    exact Hannaa380686.composite_no_integral p hp2 hnp (Hannaa380686.minfac_choose_not_dvd p hp2)
      (fun _ _ hd hdp G => Hannaa380686.low_layer hd hdp G) (fun k G => Hannaa380686.zero_layer p k hp G) F hF hi
  · intro hprime
    exact Hannaa380686.prime_implies_integral hprime hF
