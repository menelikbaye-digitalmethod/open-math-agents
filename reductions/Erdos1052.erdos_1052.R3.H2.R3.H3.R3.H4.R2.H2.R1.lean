import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

/-!
On Fiorenzo Parascandolo's four-simple-prime branch, a repeated odd component below four
million supplies 5. His parent reduction bounds the product of the remaining
repeated components. Here their upper bound improves: the four components
67^3, 89^2, 149^2 and 251^2 together consume five factors of 17. Hence at
least one of them or 17^4 misses its most favorable admissible exponent.
This is enough to confine every low-simple-gain supplier to 38 squares.

The hypotheses concern a bound on the binary exponent. The conclusion is
conditional on the four specified simple primes and the parent's small supplier.
The larger first-power product in H1 is the threshold already used in the
parent reduction. The finite table uses that 5 and 13 divide n exactly once.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2
open FourCycle

private theorem small_table :
    ∀ (p : Fin 159) (e : Fin 7), 11 ≤ p.val → p.val.Prime → p.val ≠ 13 →
      3 ≤ e.val → p.val ^ e.val < 4000000 →
      5 ∣ 1 + p.val ^ e.val → ¬ 3 ∣ 1 + p.val ^ e.val →
      ¬ 7 ∣ 1 + p.val ^ e.val → ¬ 25 ∣ 1 + p.val ^ e.val →
      (p.val = 79 ∨ p.val = 109) ∧ e.val = 3 := by
  decide +kernel

private theorem classify {p e : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hp13 : p ≠ 13)
    (he : 2 ≤ e) (hsize : p ^ e < 4000000)
    (h5 : 5 ∣ 1 + p ^ e) (h3 : ¬ 3 ∣ 1 + p ^ e)
    (h7 : ¬ 7 ∣ 1 + p ^ e) (h25 : ¬ 25 ∣ 1 + p ^ e) :
    e = 2 ∨ (p = 79 ∨ p = 109) ∧ e = 3 := by
  by_cases htwo : e = 2
  · exact Or.inl htwo
  have he3 : 3 ≤ e := by omega
  have hpow := Nat.pow_le_pow_right (by omega : 0 < p) he3
  have hp159 : p < 159 := by
    by_contra! h
    have hlow := Nat.pow_le_pow_left h 3
    norm_num at hlow
    omega
  have he7 : e < 7 := by
    by_contra! h
    have hhigh := Nat.pow_le_pow_right (by omega : 0 < p) h
    have hlow := Nat.pow_le_pow_left hp11 7
    norm_num at hlow
    omega
  exact Or.inr (small_table ⟨p,hp159⟩ ⟨e,he7⟩ hp11 hp hp13 he3 hsize h5 h3 h7 h25)

private theorem exclude_second {n p r q : ℕ} (hn : 0 < n)
    (hb : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hexp : n.factorization q = 1)
    (hs : q ∣ 1 + r ^ n.factorization r) :
    ¬ q ∣ 1 + p ^ n.factorization p := by
  intro h
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hp
    · exact hr
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hpr,hb] at hd
  have hd2 : q ^ 2 ∣ 2 * n := by simpa [pow_two] using (Nat.mul_dvd_mul h hs).trans hd
  have hv := (hq.pow_dvd_iff_le_factorization (by omega : 2*n ≠ 0)).mp hd2
  have hqv : (2:ℕ).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply, hqv, hexp] at hv
  omega

private theorem classify_supplier {n p : ℕ} (hn : 0 < n)
    (hb : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (hpm : p ∈ n.primeFactors.erase 2) (he : 2 ≤ n.factorization p)
    (hsize : p ^ n.factorization p < 4000000) (h5 : 5 ∣ 1 + p ^ n.factorization p) :
    n.factorization p = 2 ∨ (p = 79 ∨ p = 109) ∧ n.factorization p = 3 := by
  have hsimple {q : ℕ} (hq : q ∈ ({3,5,7,13} : Finset ℕ)) :
      q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp (hcore hq)
    exact ⟨Finset.mem_of_mem_erase hm,he⟩
  have hpc : ∀ q ∈ ({3,5,7,13} : Finset ℕ), p ≠ q := by
    intro q hq h
    subst q
    have := (hsimple hq).2
    omega
  have h3 := hsimple (q := 3) (by decide)
  have hf := hsimple (q := 5) (by decide)
  have h7 := hsimple (q := 7) (by decide)
  have h13 := hsimple (q := 13) (by decide)
  obtain ⟨hp2,hp⟩ := Finset.mem_erase.mp hpm
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp11 : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at *
  refine classify hprime hp11 (hpc 13 (by decide)) he hsize h5 ?_ ?_ ?_
  · apply exclude_second hn hb hp hf.1 (hpc 5 (by decide)) (by decide) (by decide) h3.2
    rw [hf.2]
    decide
  · apply exclude_second hn hb hp h13.1 (hpc 13 (by decide)) (by decide) (by decide) h7.2
    rw [h13.2]
    decide
  · intro h25
    have hd := Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp
    rw [hb] at hd
    have h2 : 5 ^ 2 ∣ 2*n := h25.trans hd
    have hv := (Nat.Prime.pow_dvd_iff_le_factorization (p:=5) (by decide) (by omega : 2*n ≠ 0)).mp h2
    have hz : (2:ℕ).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply, hf.2, hz] at hv
    omega

private theorem layer_floor {x e : ℕ} (hx : x ∈ ({17,67,89,149,251} : Finset ℕ)) (he : 2 ≤ e)
    (h3 : ¬ 3 ∣ 1+x^e) (h5 : ¬ 5 ∣ 1+x^e) : (if x = 17 then 4 else if x = 67 then 3 else 2 : ℕ) ≤ e := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    (by_contra! hl; interval_cases e <;> norm_num at *)

private theorem layer_data {x : ℕ} (hx : x ∈ ({17,67,89,149,251} : Finset ℕ)) :
    let k := (if x = 17 then 4 else if x = 67 then 3 else 2 : ℕ)
    11 ≤ x ∧ x.Prime ∧ x ≠ 13 ∧ x ∉ ({29,31,41} : Finset ℕ) ∧ 2 ≤ k ∧
      ¬ 3 ∣ 1+x^k ∧ ¬ 5 ∣ 1+x^k ∧ ¬ 7 ∣ 1+x^k ∧
      ¬ 13 ∣ 1+x^k ∧ ¬ 29 ∣ 1+x^k ∧
      (1 + ((x:ℚ)^(k+1))⁻¹)*(1+325/100000000) ≤ 1+((x:ℚ)^k)⁻¹ := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_insert,Finset.mem_singleton]

private theorem missing_layer {n : ℕ} (hn : 0 < n)
    (hb : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2*n) :
    ∃ x, x ∈ ({17,67,89,149,251} : Finset ℕ) ∧ n.factorization x ≠ (if x = 17 then 4 else if x = 67 then 3 else 2 : ℕ) := by
  have hm {t : ℕ} (h : 0 < n.factorization t) : t ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  by_contra! hx
  have h17 : n.factorization 17=4 := hx 17 (by decide)
  have h67 : n.factorization 67=3 := hx 67 (by decide)
  have h89 : n.factorization 89=2 := hx 89 (by decide)
  have h149 : n.factorization 149=2 := hx 149 (by decide)
  have h251 : n.factorization 251=2 := hx 251 (by decide)
  have hs : ({67,89,149,251} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hm (by omega),hm (by omega),hm (by omega),hm (by omega)⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hs
  rw [hb] at hd
  rw [Finset.prod_insert (by decide : 67 ∉ ({89,149,251} : Finset ℕ)),
    Finset.prod_insert (by decide : 89 ∉ ({149,251} : Finset ℕ)),
    Finset.prod_pair (by decide : (149:ℕ) ≠ 251),h67,h89,h149,h251] at hd
  have hv : 17^5 ∣ 2*n :=
    (show 17^5 ∣ (1+67^3)*((1+89^2)*((1+149^2)*(1+251^2))) by decide).trans hd
  have hh := (Nat.Prime.pow_dvd_iff_le_factorization (p:=17) (by decide) (by omega : 2*n ≠ 0)).mp hv
  have hz : (2:ℕ).factorization 17=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,hz,h17] at hh
  omega

private theorem product_correction (t : Finset ℕ) (e : ℕ → ℕ) {x k : ℕ} {c : ℚ}
    (hx1 : 1 ≤ x) (hc : 0 ≤ c)
    (hn : (1 + ((x:ℚ)^(k+1))⁻¹)*(1+c) ≤ 1+((x:ℚ)^k)⁻¹)
    (hmiss : x ∈ t → k+1 ≤ e x) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) * (1 + c) ≤
      ∏ p ∈ insert x t, (1 + ((p : ℚ) ^ (if p = x then k else e p))⁻¹) := by
  classical
  have hrest :
      (∏ p ∈ t.erase x, (1 + ((p : ℚ) ^ (if p = x then k else e p))⁻¹)) =
      (∏ p ∈ t.erase x, (1 + ((p : ℚ) ^ e p)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_erase.mp hp).1]
  rw [show insert x t = insert x (t.erase x) by ext; simp; tauto,
    Finset.prod_insert (Finset.notMem_erase _ _),hrest]
  simp only [if_true]
  by_cases hxt : x ∈ t
  · rw [← Finset.mul_prod_erase t (fun p : ℕ => 1 + ((p : ℚ) ^ e p)⁻¹) hxt]
    have hq : (1:ℚ) ≤ x := by exact_mod_cast hx1
    have hle : 1 + ((x : ℚ) ^ e x)⁻¹ ≤ 1 + ((x : ℚ) ^ (k+1))⁻¹ :=
      add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq (hmiss hxt))) 1
    calc
      _ = ((1 + ((x:ℚ) ^ e x)⁻¹) * (1 + c)) *
          (∏ p ∈ t.erase x, (1 + ((p : ℚ) ^ e p)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hle (by linarith)).trans hn)
        (Finset.prod_nonneg (fun _ _ => by positivity))
  · rw [Finset.erase_eq_of_notMem hxt, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (by linarith : (0:ℚ) ≤ 1 + c)
        (le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ 1 + ((x:ℚ)^(k+1))⁻¹)).trans hn)
      (Finset.prod_nonneg (fun _ _ => by positivity))

private theorem corrected_bound {n x : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (hx : x ∈ ({17,67,89,149,251} : Finset ℕ)) (hmiss : n.factorization x ≠ (if x = 17 then 4 else if x = 67 then 3 else 2 : ℕ)) :
    (∏ p ∈ (((n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1)).filter (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) * (1 + 325 / 100000000) <
      (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 20)⁻¹) := by
  classical
  let allowed (p e : ℕ) : Prop :=
  p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e ∧ ¬ 3 ∣ 1 + p^e ∧ ¬ 5 ∣ 1 + p^e ∧ ¬ 7 ∣ 1 + p^e
  let extra (p e : ℕ) : Prop :=
  (p ≠ 31 → ¬ 13 ∣ 1 + p^e) ∧ (p ≠ 41 → ¬ 29 ∣ 1 + p^e)
  let g := (((n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1)).filter (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p))
  let k := (if x = 17 then 4 else if x = 67 then 3 else 2 : ℕ)
  let e (p : ℕ) := if p = x then k else n.factorization p
  have hadd : allowed x k ∧ extra x k ∧ x ∉ ({29,31,41} : Finset ℕ) := by
    obtain ⟨hx11,hpr,h13,hnm,hk,h3,h5,h7,h13',h29',_⟩ := layer_data hx
    exact ⟨⟨hpr,hx11,h13,hk,h3,h5,h7⟩,⟨fun _ => h13', fun _ => h29'⟩,hnm⟩
  have hc {p : ℕ} (hp : p ∈ ({3,5,7,13} : Finset ℕ)) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 :=
    ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (hcore hp)).1,
      (Finset.mem_filter.mp (hcore hp)).2⟩
  have hg {p : ℕ} (hp : p ∈ g) : p ∈ n.primeFactors ∧ allowed p (n.factorization p) := by
    obtain ⟨hpt,h5⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hpt
    obtain ⟨hp2,hpm⟩ := Finset.mem_erase.mp hm
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hnc (q : ℕ) (hq : q ∈ ({3,5,7,13} : Finset ℕ)) : p ≠ q := by
      intro heq
      exact he (heq ▸ (hc hq).2)
    have h11 : 11 ≤ p := by
      by_contra! hh
      interval_cases p <;> norm_num at *
    have hepos := hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpm)
    refine ⟨hpm,hpr,h11,hnc 13 (by decide),by omega,?_,h5,?_⟩
    · exact Partial1052.only_five_contributes_three hn hb (hc (by decide : 3 ∈ _)).2
        (hc (by decide : 5 ∈ _)).2 hpm (by omega)
    · apply component_exhausts hn hb (hc (p:=13) (by decide)).1 hpm (hnc 13 (by decide))
        (by decide) (by decide) (hc (p:=7) (by decide)).2
      rw [(hc (p:=13) (by decide)).2]; decide
  obtain ⟨hx11,_,_,_,_,_,_,_,_,_,hval⟩ := layer_data hx
  have gain := product_correction g n.factorization (by omega : 1 ≤ x)
    (by norm_num : (0 : ℚ) ≤ 325/100000000) hval (fun hp => by
      obtain ⟨_,_,_,_,he,h3,h5,_⟩ := hg hp
      have := layer_floor hx he h3 h5
      omega)
  apply lt_of_le_of_lt gain
  change (∏ p ∈ insert x g, (1 + ((p:ℚ)^e p)⁻¹)) < _
  have ha {p : ℕ} (hp : p ∈ insert x g) : allowed p (e p) := by
    by_cases h : p = x
    · subst p; simpa only [e,if_true] using hadd.1
    · simpa only [e,if_neg h] using (hg ((Finset.mem_insert.mp hp).resolve_left h)).2
  by_cases hf : ∀ m ∈ ({29,31,41} : Finset ℕ), n.factorization m = 2
  · have hm {q : ℕ} (hq : q ∈ ({29,31,41} : Finset ℕ)) : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,hf q hq]
      decide
    apply remainder_bound _ e true 0 (Or.inr ⟨rfl,rfl⟩)
    intro p hp
    obtain ⟨hpr,h11,h13,he,h3,h5,h7⟩ := ha hp
    refine ⟨hpr,h11,h13,he,by omega,h3,h5,h7,fun _ => ?_⟩
    by_cases h : p = x
    · subst p; simpa only [e,if_true,extra] using (show extra x ((if x = 17 then 4 else if x = 67 then 3 else 2 : ℕ)) from hadd.2.1)
    obtain ⟨hpm,_⟩ := hg ((Finset.mem_insert.mp hp).resolve_left h)
    simp only [e,if_neg h]
    constructor
    · intro hp31
      apply component_exhausts hn hb (hm (q:=31) (by decide)) hpm hp31
        (by decide) (by decide) (hc (p:=13) (by decide)).2
      rw [hf 31 (by decide)]; decide
    · intro hp41
      apply component_exhausts hn hb (hm (q:=41) (by decide)) hpm hp41
        (by decide) (by decide) (hf 29 (by decide))
      rw [hf 41 (by decide)]; decide
  · push Not at hf
    obtain ⟨m,hm,hf⟩ := hf
    have hmx : m ≠ x := fun h => hadd.2.2 (h ▸ hm)
    apply remainder_bound _ e false m (Or.inl ⟨rfl,hm⟩)
    intro p hp
    obtain ⟨hpr,h11,h13,he,h3,h5,h7⟩ := ha hp
    refine ⟨hpr,h11,h13,he,?_,h3,h5,h7,by simp⟩
    rintro rfl
    simpa [e,hmx] using hf


/-- The product decomposition follows the parent lemma `FourCycle.extra_or_small_source`. -/
private theorem tight_square_or_gain {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24 ≤ n.factorization 2) :
    (1 + 1 / 2000000 : ℚ) <
      (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) \
        {3,5,7,13}), (1 + (p : ℚ)⁻¹)) ∨
    ∃ p ∈ n.primeFactors.erase 2, n.factorization p = 2 ∧ p ^ 2 < 274419 ∧
      5 ∣ 1 + p ^ 2 := by
  classical
  let s := n.primeFactors.erase 2
  let simple := s.filter (fun p => n.factorization p = 1)
  let core : Finset ℕ := {3,5,7,13}
  let f := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let good := t.filter (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)
  let bad := t.filter (fun p => 5 ∣ 1 + p ^ n.factorization p)
  let P := ∏ p ∈ good, f p
  let V := ∏ p ∈ bad, f p
  let E := ∏ p ∈ simple \ core, (1 + (p : ℚ)⁻¹)
  change (1 + 1 / 2000000 : ℚ) < E ∨ _
  by_cases hE : (1 + 1 / 2000000 : ℚ) < E
  · exact Or.inl hE
  obtain hor | ⟨r, hr, hre, hrs, hr5⟩ := extra_or_small_source hn hb hcore h24
  · exact (hE hor).elim
  by_cases hsmall : r^n.factorization r < 274419
  · rcases classify_supplier hn hb hcore hr hre hrs hr5 with hsq | ⟨hcases,hcube⟩
    · exact Or.inr ⟨r,hr,hsq,hsq ▸ hsmall,hsq ▸ hr5⟩
    rw [hcube] at hsmall
    rcases hcases with rfl | rfl <;> norm_num at hsmall
  exfalso
  obtain ⟨x,hx,hmiss⟩ := missing_layer hn hb
  have hc := corrected_bound hn hb hcore hx hmiss
  change P * (1 + 325 / 100000000) < _ at hc
  have hP : P ≤ ((65/64:ℚ) / (1 + ((2:ℚ)^20)⁻¹)) / (1 + 325/100000000) :=
    (le_div_iff₀ (by norm_num)).mpr hc.le
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have hV0 : 0 ≤ V := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have hE0 : 0 ≤ E := Finset.prod_nonneg (fun p _ => by positivity)
  have h5simple : 5 ∈ simple := hcore (by decide)
  have hfive := (Finset.mem_filter.mp h5simple).2
  have hrb : r ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr,by omega⟩,hr5⟩
  have hsbad : bad = {r} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hrb, ?_⟩
    intro q hq
    by_contra hqr
    obtain ⟨hqt,hq5⟩ := Finset.mem_filter.mp hq
    have hqm := Finset.mem_of_mem_erase (Finset.mem_filter.mp hqt).1
    exact component_exhausts hn hb (Finset.mem_of_mem_erase hr) hqm hqr (by decide : Nat.Prime 5)
      (by decide) hfive (by simpa only [pow_one] using hr5) hq5
  have hV : V ≤ (1 + 1 / 274419 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    have hl : (274419 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast (Nat.le_of_not_lt hsmall)
    simpa only [one_div] using add_le_add_right (inv_anti₀ (by norm_num : (0:ℚ) < 274419) hl) 1
  have hpow : (2 : ℚ) ^ 24 ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) h24
  have h2 := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 24) hpow
  have hsplit := Finset.prod_filter_mul_prod_filter_not t
    (fun p => 5 ∣ 1 + p ^ n.factorization p) f
  change V * P = ∏ p ∈ t, f p at hsplit
  have hsimple : ∏ p ∈ simple, f p = (∏ p ∈ simple, (1 + (p : ℚ)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [f, (Finset.mem_filter.mp hp).2, pow_one]
  have hc : (∏ p ∈ core, (1 + (p : ℚ)⁻¹)) = 128 / 65 := by
    norm_num [core, Finset.prod_insert]
  have hsc : core ⊆ simple := hcore
  have hd := Finset.prod_sdiff (f := fun p : ℕ => 1 + (p : ℚ)⁻¹) hsc
  change E * _ = _ at hd
  rw [hc] at hd
  have hs := Finset.prod_filter_mul_prod_filter_not s (fun p => n.factorization p = 1) f
  change (∏ p ∈ simple, f p) * (∏ p ∈ t, f p) = ∏ p ∈ s, f p at hs
  rw [← hsplit] at hs
  rw [hsimple, ← hd] at hs
  have hbal := UnitaryPerfect1052.normalized_odd_balance hn (by omega) hb
  change (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (∏ p ∈ s, f p) = 2 at hbal
  rw [← hs] at hbal
  have hE' : E ≤ 1 + 1 / 2000000 := le_of_not_gt hE
  have hlim : (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (E * (128 / 65) * (V * P)) ≤
      (1 + ((2 : ℚ) ^ 24)⁻¹) * ((1 + 1 / 2000000) * (128 / 65) *
        ((1 + 1 / 274419) * (((65 / 64) / (1 + ((2 : ℚ) ^ 20)⁻¹)) / (1 + 325 / 100000000)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim

private theorem candidate_table : ∀ k : Fin 524,
    k.val.Prime → 11 ≤ k.val → k.val ≠ 13 → 5 ∣ 1 + k.val^2 →
    ¬25 ∣ 1 + k.val^2 → ¬169 ∣ 1 + k.val^2 → k.val ∈ ([17,23,37,47,53,67,73,83,97,103,113,127,137,163,167,173,197,223,227,233,263,277,283,313,317,337,347,353,367,373,383,397,433,463,467,487,503,523] : List ℕ) := by
  decide +kernel

private theorem square_candidates {n p : ℕ} (hn : 0 < n)
    (hb : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (hr : p ∈ n.primeFactors.erase 2) (hsq : n.factorization p = 2)
    (hpbound : p^2 < 274419) (hd : 5 ∣ 1+p^2) : p ∈ ([17,23,37,47,53,67,73,83,97,103,113,127,137,163,167,173,197,223,227,233,263,277,283,313,317,337,347,353,367,373,383,397,433,463,467,487,503,523] : List ℕ) := by
  have hcorepow {q : ℕ} (hq : q ∈ ({3,5,7,13} : Finset ℕ)) : n.factorization q = 1 :=
    (Finset.mem_filter.mp (hcore hq)).2
  obtain ⟨hp2,hp⟩ := Finset.mem_erase.mp hr
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hnc : ∀ q ∈ ({3,5,7,13} : Finset ℕ), p ≠ q := by
    intro q hq hpq
    subst q
    have := hcorepow hq
    omega
  have hp11 : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at *
  have hsmall : p < 524 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 2
    norm_num at hpow
    omega
  have no_double {q : ℕ} (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hqc : q ∈ ({3,5,7,13} : Finset ℕ)) :
      ¬ q^2 ∣ 1+p^2 := by
    intro h
    have he := Finset.dvd_prod_of_mem (fun s => 1+s^n.factorization s) hp
    rw [hb,hsq] at he
    have hl := (hq.pow_dvd_iff_le_factorization (n:=2*n) (by omega)).mp (h.trans he)
    rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2, hcorepow hqc] at hl
    omega
  exact candidate_table ⟨p,hsmall⟩ hpr hp11 (hnc 13 (by decide)) hd
    (no_double (q:=5) (by decide) (by decide) (by decide))
    (no_double (q:=13) (by decide) (by decide) (by decide))



/-- For the smaller squares, establish a uniform upper bound for the binary exponent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n →
    ({3,5,7,13} : Finset ℕ) ⊆ (n.primeFactors.erase 2).filter
      (fun q => n.factorization q = 1) → n.factorization 2 % 4 = 0 →
    (∃ p ∈ ([17,23,37,47,53,67,73,83,97,103,113,127,137,163,167,173,197,223,227,233,263,277,283,313,317,337,347,353,367,373,383,397,433,463,467,487,503,523] : List ℕ), n.factorization p = 2) → n.factorization 2 ≤ B

/-- All remaining suppliers have a larger contribution from the other simple odd primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n →
    ({3,5,7,13} : Finset ℕ) ⊆ (n.primeFactors.erase 2).filter
      (fun q => n.factorization q = 1) → n.factorization 2 % 4 = 0 →
    (1 + 1 / 2000000 : ℚ) < (∏ p ∈ (((n.primeFactors.erase 2).filter
      (fun q => n.factorization q = 1)) \ {3,5,7,13}), (1 + (p : ℚ)⁻¹)) →
    (∃ r ∈ n.primeFactors.erase 2, 5 ∣ 1+r^n.factorization r ∧
      (((r=79 ∨ r=109) ∧ n.factorization r=3) ∨
        (n.factorization r=2 ∧ 274419 ≤ r^2 ∧ r^2 < 4000000))) → n.factorization 2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 23 (max B C), ?_⟩
  intro n hn hb hcore hmod hsrc
  by_cases h24 : 24 ≤ n.factorization 2
  · obtain ⟨r,hr,hlo,hs,hd⟩ := hsrc
    by_cases hsmall : n.factorization r = 2 ∧ r^2 < 274419
    · obtain ⟨he,hp⟩ := hsmall
      have hh := square_candidates hn hb hcore hr he hp (he ▸ hd)
      exact (hB n hn hb hcore hmod ⟨r,hh,he⟩).trans (by omega)
    · rcases tight_square_or_gain hn hb hcore h24 with hgain | ⟨p,hp,he,hsize,hfive⟩
      · have hr' : ((r=79 ∨ r=109) ∧ n.factorization r=3) ∨
            (n.factorization r=2 ∧ 274419 ≤ r^2 ∧ r^2 < 4000000) := by
          rcases classify_supplier hn hb hcore hr hlo hs hd with hr2 | hcube
          · exact Or.inr ⟨hr2,by omega,hr2 ▸ hs⟩
          · exact Or.inl hcube
        exact (hC n hn hb hcore hmod hgain ⟨r,hr,hd,hr'⟩).trans (by omega)
      · have hh := square_candidates hn hb hcore hp he hsize hfive
        exact (hB n hn hb hcore hmod ⟨p,hh,he⟩).trans (by omega)
  · omega


end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2_H2_R1
