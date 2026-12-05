import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

-- Credit: @cbastean
/-!
The odd repeated primes in a unitary perfect number have three possible arithmetic
sources. Two distinct prime-power components can share a divisor of their unitary sums.
A collision inside one component instead comes either from a prime dividing its exponent
or from a Wieferich congruence for the component base modulo the square of the prime.
All three tests are sufficient as well as necessary in union, by a lift of Fermat's
congruence and the multiplicative order modulo a prime square. Primes up to the fixed
second repeated prime q are absorbed into the explicit q+1 term.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ p ∣ n.factorization r))).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ r^(p-1) ≡ 1 [MOD p^2]))).card ≤ B

def H3 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧ p ∣ Nat.gcd (1+r^n.factorization r) (1+s^n.factorization s)))).card ≤ B

open Finset

/-- A repeated prime in a product comes from a single square or a collision of two sources. -/
theorem square_dvd_prod_iff {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) :
    p^2 ∣ ∏ r ∈ T, f r ↔
    (∃ r ∈ T, p^2 ∣ f r) ∨
    (∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ p ∣ Nat.gcd (f r) (f s)) := by
  classical
  constructor
  · induction T using Finset.induction_on with
    | empty =>
      intro h
      simp only [prod_empty] at h
      exact False.elim (hp.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h))
    | @insert r T hr ih =>
      rw [prod_insert hr]
      intro h
      by_cases hx : p ∣ f r
      · by_cases hy : p ∣ ∏ s ∈ T, f s
        · obtain ⟨s, hs, hys⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hy
          exact Or.inr ⟨r, mem_insert_self _ _, s, mem_insert_of_mem hs,
            (by rintro rfl; exact hr hs), Nat.dvd_gcd hx hys⟩
        · exact Or.inl ⟨r, mem_insert_self _ _,
            ((hp.coprime_iff_not_dvd.mpr hy).pow_left 2).dvd_of_dvd_mul_right h⟩
      · have hrest := ((hp.coprime_iff_not_dvd.mpr hx).pow_left 2).dvd_of_dvd_mul_left h
        rcases ih hrest with ⟨s,hs,hd⟩ | ⟨s,hs,t,ht,hst,hd⟩
        · exact Or.inl ⟨s,mem_insert_of_mem hs,hd⟩
        · exact Or.inr ⟨s,mem_insert_of_mem hs,t,mem_insert_of_mem ht,hst,hd⟩
  · rintro (⟨r,hr,hd⟩ | ⟨r,hr,s,hs,hrs,hd⟩)
    · exact hd.trans (Finset.dvd_prod_of_mem f hr)
    · rw [← Finset.mul_prod_erase T f hr, pow_two]
      exact Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left _ _))
        ((hd.trans (Nat.gcd_dvd_right _ _)).trans (Finset.dvd_prod_of_mem f (mem_erase.mpr ⟨hrs.symm,hs⟩)))

/-- Away from two, unitary balance identifies the repeated support exactly. -/
theorem repeated_iff {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (h2 : p ≠ 2) :
    p^2 ∣ n ↔ (∃ r ∈ n.primeFactors, p^2 ∣ 1+r^n.factorization r) ∨
      (∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
        p ∣ Nat.gcd (1+r^n.factorization r) (1+s^n.factorization s)) := by
  rw [← square_dvd_prod_iff n.primeFactors (fun r => 1+r^n.factorization r) hp,
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  refine ⟨fun h => h.trans (dvd_mul_left _ _), ?_⟩
  exact ((hp.coprime_iff_not_dvd.mpr (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).pow_left 2).dvd_of_dvd_mul_left

/-- Unless the source exponent absorbs p, a single-source square is a base-r
Wieferich congruence. This holds at every odd prime and every positive exponent. -/
theorem exponent_or_wieferich {p r e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : e ≠ 0)
    (h : p^2 ∣ 1+r^e) : p ∣ e ∨ r^(p-1) ≡ 1 [MOD p^2] := by
  by_cases hpe : p ∣ e
  · exact Or.inl hpe
  right
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hzero := (ZMod.natCast_eq_zero_iff (1+r^e) (p^2)).mpr h
  push_cast at hzero
  have hneg : (r : ZMod (p^2))^e = -1 := by linear_combination hzero
  have hr := (isUnit_pow_iff he).mp (show IsUnit ((r : ZMod (p^2))^e) by rw [hneg]; exact isUnit_one.neg)
  obtain ⟨u,hu⟩ := hr
  have ho : orderOf u ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    push_cast
    rw [hu, Nat.mul_comm 2 e, pow_mul, hneg]
    norm_num
  have hoc : (orderOf u).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (hd.trans ho) with hd | hd
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · exact hpe hd
  have hcard := orderOf_dvd_card (x := u)
  have ht : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  rw [ZMod.card_units_eq_totient, ht] at hcard
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (hoc.dvd_of_dvd_mul_left hcard)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← hu]
  exact congrArg Units.val hpow

theorem lift_prime_power {p : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD p]) :
    x^p ≡ y^p [ZMOD (p : ℤ)^2] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [← geom_sum₂_mul y x p, pow_two]
  exact mul_dvd_mul (dvd_geom_sum₂_self h) h

/-- The two single-source tests using mod p are also sufficient: neither
arithmetic hypothesis strengthens the original bound. -/
theorem square_iff_source_test {p r e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : e ≠ 0) :
    p^2 ∣ 1+r^e ↔ p ∣ 1+r^e ∧ (p ∣ e ∨ r^(p-1) ≡ 1 [MOD p^2]) := by
  constructor
  · intro h
    exact ⟨(dvd_pow_self p (by decide : 2 ≠ 0)).trans h, exponent_or_wieferich hp h2 he h⟩
  rintro ⟨hd, hab⟩
  have hd' : (p : ℤ) ∣ 1+(r:ℤ)^e := by exact_mod_cast hd
  have hmod : (r:ℤ)^e ≡ -1 [ZMOD p] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -(1:ℤ) - (r:ℤ)^e = -(1+(r:ℤ)^e) by ring]
    exact hd'.neg_right
  have hodd := hp.odd_of_ne_two h2
  have hmod2 : (r:ℤ)^e ≡ -1 [ZMOD (p:ℤ)^2] := by
    rcases hab with ⟨k,rfl⟩ | hw
    · rw [Nat.mul_comm p k, pow_mul] at hmod ⊢
      have hbase := (Int.ModEq.pow_prime_eq_self hp ((r:ℤ)^k)).symm.trans hmod
      simpa only [hodd.neg_one_pow] using lift_prime_power hbase
    · have hw' : (r:ℤ)^(p-1) ≡ 1 [ZMOD (p:ℤ)^2] := by
        exact_mod_cast Int.natCast_modEq_iff.mpr hw
      have hh := (hw'.mul_right (r:ℤ)).pow e
      have hz : (r:ℤ)^(p-1)*(r:ℤ) = (r:ℤ)^p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      rw [hz, one_mul, pow_right_comm] at hh
      exact hh.symm.trans (by simpa only [hodd.neg_one_pow] using lift_prime_power hmod)
  have hdiv : (p:ℤ)^2 ∣ 1+(r:ℤ)^e := by
    rw [show (1:ℤ)+(r:ℤ)^e = -(-1-(r:ℤ)^e) by ring]
    exact hmod2.dvd.neg_right
  exact_mod_cast hdiv

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.H1 := by
  classical
  intro h₁ h₂ h₃ q
  obtain ⟨B₁,b₁⟩ := h₁ q
  obtain ⟨B₂,b₂⟩ := h₂ q
  obtain ⟨B₃,b₃⟩ := h₃ q
  refine ⟨q+1+B₁+B₂+B₃, ?_⟩
  intro n hn S hS hthree hq hq3 htable
  obtain ⟨hpq,hq2,hqdiv⟩ := (hS q).mp hq
  have h9 := ((hS 3).mp hthree).2.2
  let T1 := n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ p ∣ n.factorization r))
  let T2 := n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ r^(p-1) ≡ 1 [MOD p^2]))
  let T3 := n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧ p ∣ Nat.gcd (1+r^n.factorization r) (1+s^n.factorization s)))
  have hb₁ : T1.card ≤ B₁ := b₁ n hn h9 hpq hq2 hqdiv hq3 htable
  have hb₂ : T2.card ≤ B₂ := b₂ n hn h9 hpq hq2 hqdiv hq3 htable
  have hb₃ : T3.card ≤ B₃ := b₃ n hn h9 hpq hq2 hqdiv hq3 htable
  have cover : S ⊆ ((range (q+1) ∪ T1) ∪ T2) ∪ T3 := by
    intro p hpS
    obtain ⟨hp,hp2,hsq⟩ := (hS p).mp hpS
    by_cases hsmall : p ≤ q
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))))
    have hlarge : q < p := by omega
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq,hn.2.ne'⟩
    rcases (repeated_iff hn hp hp2).mp hsq with ⟨r,hr,hs⟩ | hc
    · have he : n.factorization r ≠ 0 := Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hr) hn.2.ne' (Nat.dvd_of_mem_primeFactors hr) |>.ne'
      obtain ⟨hd,ha | hw⟩ := (square_iff_source_test hp hp2 he).mp hs
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hmem,hlarge,r,hr,hd,ha⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hmem,hlarge,r,hr,hd,hw⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hmem,hlarge,hc⟩)
  have hh := card_le_card cover
  have ha := card_union_le (range (q+1)) T1
  have hb := card_union_le (range (q+1) ∪ T1) T2
  have hc := card_union_le ((range (q+1) ∪ T1) ∪ T2) T3
  rw [card_range] at ha
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1
