import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3

/-!
For an exceptional supplier of r, the order of its square gives a divisor
of both the component exponent and (r−1)/2. Half-orders greater than one
give the first family. Half-order one forces a shifted prime; its component
is either at least cubic or simple with a second odd divisor of the shift.
The second divisor may equal r. For simple components each unit of excess
odd multiplicity accounts for at most two distinct mixed targets, and
at most one when three divides the shift.
-/

-- Credit: @jacklarmer

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H1_R1

open Classical Finset

def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors, ∃ t k ℓ : ℕ,
      t = orderOf ((p : ZMod r)^2) ∧ 1 < t ∧ n.factorization p = t*(2*k+1) ∧
      2*t ∣ r-1 ∧ (p : ZMod r)^t = -1 ∧ ℓ.Prime ∧ ℓ ∣ t ∧
      2^((n.factorization p).factorization 2+1) ∣ r-1)).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors,
      Odd (n.factorization p) ∧ p^3 ∣ n ∧ r ∣ p+1 ∧ 2*r ≤ p+1)).card ≤ B

def H3 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    2*q < (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (if 3 ∣ p+1 then 1 else 2) *
      ((∑ r ∈ (p+1).primeFactors.erase 2, (p+1).factorization r) - 1)) →
    (S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors,
      p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ s : ℕ, s.Prime ∧ 3 ≤ s ∧
      2*r*s ∣ p+1 ∧ 6*r ≤ p+1 ∧ r*s ∣ n)).card ≤ B

theorem supplier_order {p r e : ℕ} (hr : r.Prime) (hr3 : 3 < r) (he : 0 < e)
    (hd : r ∣ 1+p^e) (hn : ¬r ∣ p+1) :
    ∃ t k ℓ : ℕ, t = orderOf ((p : ZMod r)^2) ∧ 1 < t ∧
      e = t*(2*k+1) ∧ 2*t ∣ r-1 ∧ (p : ZMod r)^t = -1 ∧
      ℓ.Prime ∧ ℓ ∣ t := by
  let : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := p
  have hneg : (-1 : ZMod r) ≠ 1 := by
    intro eq
    have zero : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -eq
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  have hx : x^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    dsimp [x]
    linear_combination h
  have hx0 : x ≠ 0 := by
    intro z
    rw [z, zero_pow he.ne'] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  let t := orderOf (x^2)
  have te : t ∣ e := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul,Nat.mul_comm,pow_mul,hx]
    norm_num)
  have hro : 2*((r-1)/2)=r-1 := by
    have := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    omega
  have tr : t ∣ (r-1)/2 := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul,hro]
    exact ZMod.pow_card_sub_one_eq_one hx0)
  have tpos : 0 < t := Nat.pos_of_dvd_of_pos te he
  have tsq : (x^t)^2=1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_orderOf_eq_one (x^2)
  obtain ⟨b, hb⟩ := te
  have xt : x^t = -1 := by
    apply (sq_eq_one_iff.mp tsq).resolve_left
    intro u
    rw [hb,pow_mul,u,one_pow] at hx
    exact hneg hx.symm
  have tlarge : 1 < t := by
    by_contra! ht
    have t1 : t = 1 := by omega
    rw [t1,pow_one] at xt
    apply hn
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change x+1=0
    rw [xt]
    ring
  have bo : Odd b := by
    rw [hb,pow_mul,xt] at hx
    exact (neg_one_pow_eq_neg_one_iff_odd hneg).mp hx
  obtain ⟨k,hk⟩ := bo
  obtain ⟨ℓ,hℓ,htℓ⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  exact ⟨t,k,ℓ,rfl,tlarge,hb.trans (congrArg (t*·) (by omega)),hro ▸ Nat.mul_dvd_mul_left 2 tr,
    xt,hℓ,htℓ⟩

theorem supplier_two_rank {t k r e : ℕ} (ht : 1 < t) (he : e=t*(2*k+1))
    (hd : 2*t ∣ r-1) : 2^(e.factorization 2+1) ∣ r-1 := by
  have hodd : ¬2 ∣ 2*k+1 := by omega
  have ve : e.factorization 2 = t.factorization 2 := by
    rw [he,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd,add_zero]
  have dt : 2^t.factorization 2 ∣ t :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : t ≠ 0)).mpr le_rfl
  rw [ve,pow_succ,Nat.mul_comm]
  exact (Nat.mul_dvd_mul_left 2 dt).trans hd

lemma exceptionalSimpleDonor {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ p + 1)
    (hex : ¬ ∃ a : ℕ, p + 1 = 2 ^ a * r) :
    ∃ s : ℕ, s.Prime ∧ 3 ≤ s ∧ 2 * r * s ∣ p + 1 ∧ 6 * r ≤ p + 1 := by
  obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
  have htwo : 2 ∣ p + 1 := ⟨u + 1, by omega⟩
  have hcop := (Nat.coprime_primes Nat.prime_two hr).2 (Ne.symm hr2)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hs : ∃ s : ℕ, s.Prime ∧ s ∣ k ∧ s ≠ 2 := by
    by_contra! h
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hk0 (fun {s} hs hd => h s hs hd)
    apply hex
    refine ⟨k.primeFactorsList.length + 1, ?_⟩
    calc p + 1 = (2 * r) * k := hk
         _ = 2 ^ (k.primeFactorsList.length + 1) * r := by
           conv_lhs => rw [hpow]
           rw [pow_succ]
           ac_rfl
  obtain ⟨s, hsprime, ⟨t, ht⟩, hs2⟩ := hs
  have hs3 : 3 ≤ s := by have := hsprime.two_le; omega
  have hds : 2 * r * s ∣ p + 1 := ⟨t, by rw [hk, ht]; ac_rfl⟩
  exact ⟨s, hsprime, hs3, hds, by
    have h := Nat.le_of_dvd (Nat.succ_pos p) hds
    nlinarith [Nat.mul_le_mul_left (2 * r) hs3]⟩

lemma shiftedExceptionalDonor {n p r : ℕ} (hp : p ∈ n.primeFactors) (hr : r.Prime)
    (hr3 : 3 < r) (hshift : r ∣ p + 1) (hpow : r ∣ 1 + p ^ n.factorization p)
    (hex : ¬ (p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p + 1 = 2 ^ a * r)) :
    p ≠ 2 ∧ Odd (n.factorization p) ∧
      ((p ^ 3 ∣ n ∧ 3 ≤ n.factorization p) ∨
       (n.factorization p = 1 ∧ ∃ s : ℕ, s.Prime ∧ 3 ≤ s ∧ 2 * r * s ∣ p + 1 ∧
        6 * r ≤ p + 1)) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (show 0 < 2 + 1 by decide) hshift
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hshift
  push_cast at hz
  have hneg : (p : ZMod r) = -1 := eq_neg_of_add_eq_zero_left hz
  have hodd : Odd (n.factorization p) := by
    by_contra h
    have hev := Nat.not_odd_iff_even.1 h
    have hz2 := (ZMod.natCast_eq_zero_iff _ _).2 hpow
    push_cast at hz2
    rw [hneg, hev.neg_one_pow] at hz2
    have hd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 (by convert hz2 using 1; norm_num)
    have := Nat.le_of_dvd (show 0 < 2 by decide) hd2
    omega
  refine ⟨hp2, hodd, ?_⟩
  by_cases he : n.factorization p = 1
  · exact Or.inr ⟨he, exceptionalSimpleDonor (Nat.prime_of_mem_primeFactors hp) hp2 hr
      (by omega) hshift (fun h => hex ⟨hp2, he, h⟩)⟩
  · have h3 : 3 ≤ n.factorization p := by obtain ⟨k, hk⟩ := hodd; omega
    exact Or.inl ⟨((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (Nat.mem_primeFactors.mp hp).2.2).2 h3, h3⟩

theorem small_odd_support (T : Finset ℕ) (q : ℕ)
    (h : ∀ r ∈ T, Odd r ∧ 3 < r ∧ r ≤ 2*q+1) :
    T.card ≤ q-1 := by
  calc
    T.card ≤ (Finset.range (q-1)).card := by
      apply Finset.card_le_card_of_injOn (fun r : ℕ => r/2-2)
      · intro r hr
        obtain ⟨⟨a, ha⟩, h3, hq⟩ := h r hr
        apply Finset.mem_range.mpr
        change r/2-2 < q-1
        omega
      · intro r hr s hs he
        obtain ⟨⟨a, ha⟩, h3, _⟩ := h r hr
        obtain ⟨⟨b, hb⟩, hs3, _⟩ := h s hs
        change r/2-2 = s/2-2 at he
        omega
    _ = q-1 := Finset.card_range _

theorem mixed_not_pure {p r s : ℕ} (hr : 0 < r) (hs : s.Prime) (hs3 : 3 ≤ s)
    (hd : 2*r*s ∣ p+1) : ¬ ∃ a : ℕ, p+1 = 2^a*r := by
  rintro ⟨a,ha⟩
  have d : r*s ∣ 2^a*r := by
    rw [← ha]
    exact dvd_trans (by use 2; ring) hd
  rw [Nat.mul_comm (2^a) r] at d
  have d' := Nat.dvd_of_mul_dvd_mul_left hr d
  have eq := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow d')
  omega

open Finset

/-- Every odd prime divisor consumes at least one unit of odd multiplicity. -/
private lemma odd_support_le_weight (x : ℕ) :
    (x.primeFactors.erase 2).card ≤ ∑ r ∈ x.primeFactors.erase 2, x.factorization r := by
  calc
    _ = ∑ _r ∈ x.primeFactors.erase 2, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun r hr => by
      obtain ⟨hrp, hrd, hx⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2
      exact hrp.factorization_pos_of_dvd hx hrd

/-- Two odd prime occurrences may also be two copies of the same prime. -/
private lemma odd_weight_of_pair {x r s : ℕ} (hx : x ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hs : s.Prime) (hs2 : s ≠ 2)
    (hd : r * s ∣ x) :
    2 ≤ ∑ t ∈ x.primeFactors.erase 2, x.factorization t := by
  have rm : r ∈ x.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, (dvd_mul_right r s).trans hd, hx⟩⟩
  by_cases h : r = s
  · subst s
    have hsquare : r ^ 2 ∣ x := by simpa only [pow_two] using hd
    have he := ((Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr.ne_zero) hx).2 hsquare) r
    have hv : 2 ≤ x.factorization r := by simpa [hr.factorization_pow] using he
    exact hv.trans (Finset.single_le_sum (f := fun t => x.factorization t) (fun _ _ => Nat.zero_le _) rm)
  · have sm : s ∈ x.primeFactors.erase 2 := Finset.mem_erase.mpr
        ⟨hs2, Nat.mem_primeFactors.mpr ⟨hs, (dvd_mul_left s r).trans hd, hx⟩⟩
    have hsub : ({r,s} : Finset ℕ) ⊆ x.primeFactors.erase 2 := by
      intro t ht
      rcases Finset.mem_insert.mp ht with htr | hts
      · simpa [htr] using rm
      · simpa [Finset.mem_singleton.mp hts] using sm
    calc
      2 = ({r,s} : Finset ℕ).card := (Finset.card_pair h).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := odd_support_le_weight x

/-- Distinct targets fed by mixed donors can be charged to their excess odd
prime multiplicity, with each unit paying for at most two targets. -/
theorem mixed_donor_card_le (T P : Finset ℕ)
    (primeP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (primeT : ∀ r ∈ T, r.Prime ∧ r ≠ 2)
    (feeds : ∀ r ∈ T, ∃ p ∈ P, r ∣ p + 1 ∧ ¬∃ a : ℕ, p+1 = 2^a*r) :
    T.card ≤ 2 * ∑ p ∈ P, ((∑ t ∈ (p+1).primeFactors.erase 2, (p+1).factorization t) - 1) := by
  classical
  let F : ℕ → Finset ℕ := fun p => T.filter (fun r => r ∣ p+1 ∧ ¬∃ a : ℕ, p+1 = 2^a*r)
  let W : ℕ → ℕ := fun p => ∑ t ∈ (p+1).primeFactors.erase 2, (p+1).factorization t
  have localBound (p : ℕ) (hp : p ∈ P) : (F p).card ≤ 2 * (W p - 1) := by
    by_cases hf : (F p).Nonempty
    · obtain ⟨r, hrf⟩ := hf
      obtain ⟨hrt, hd, hex⟩ := Finset.mem_filter.mp hrf
      obtain ⟨hr, hr2⟩ := primeT r hrt
      obtain ⟨hpp, hp2⟩ := primeP p hp
      obtain ⟨s, hs, low, div, _⟩ := exceptionalSimpleDonor hpp hp2 hr hr2 hd hex
      have hrs : r*s ∣ p+1 := (show r*s ∣ 2*r*s by
        refine ⟨2, ?_⟩
        ring).trans div
      have hw : 2 ≤ W p := odd_weight_of_pair (Nat.succ_ne_zero p) hr hr2 hs (by omega) hrs
      have sub : F p ⊆ (p+1).primeFactors.erase 2 := by
        intro t ht
        obtain ⟨htT, htd, _⟩ := Finset.mem_filter.mp ht
        obtain ⟨htp, ht2⟩ := primeT t htT
        exact Finset.mem_erase.mpr ⟨ht2, Nat.mem_primeFactors.mpr ⟨htp, htd, Nat.succ_ne_zero p⟩⟩
      have hc : (F p).card ≤ W p := (Finset.card_le_card sub).trans (odd_support_le_weight _)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hf]
  have covers : T ⊆ P.biUnion F := by
    intro r hr
    obtain ⟨p, hp, h⟩ := feeds r hr
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hr, h⟩⟩
  calc
    T.card ≤ (P.biUnion F).card := Finset.card_le_card covers
    _ ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, 2 * (W p - 1) := Finset.sum_le_sum localBound
    _ = _ := (Finset.mul_sum ..).symm


/-- A divisor outside the target set already absorbs one unit of multiplicity
at each source it divides. For targets above three, one can take b = 3. -/
theorem mixed_donor_card_with_reserved_prime (T P : Finset ℕ) {b : ℕ}
    (hb : b.Prime) (hb2 : b ≠ 2) (hbT : b ∉ T)
    (primeP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (primeT : ∀ r ∈ T, r.Prime ∧ r ≠ 2)
    (feeds : ∀ r ∈ T, ∃ p ∈ P, r ∣ p + 1 ∧ ¬∃ a : ℕ, p+1 = 2^a*r) :
    T.card ≤ ∑ p ∈ P, (if b ∣ p+1 then 1 else 2) *
      ((∑ t ∈ (p+1).primeFactors.erase 2, (p+1).factorization t) - 1) := by
  classical
  let F : ℕ → Finset ℕ := fun p => T.filter (fun r => r ∣ p+1 ∧ ¬∃ a : ℕ, p+1 = 2^a*r)
  let W : ℕ → ℕ := fun p => ∑ t ∈ (p+1).primeFactors.erase 2, (p+1).factorization t
  have localBound (p : ℕ) (hp : p ∈ P) : (F p).card ≤ (if b ∣ p+1 then 1 else 2) * (W p - 1) := by
    split_ifs with hdiv
    · rw [one_mul]
      have hnot : b ∉ F p := fun h => hbT (Finset.mem_filter.mp h).1
      have sub : insert b (F p) ⊆ (p+1).primeFactors.erase 2 := by
        refine Finset.insert_subset_iff.mpr ⟨?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨hb2,Nat.mem_primeFactors.mpr ⟨hb,hdiv,Nat.succ_ne_zero _⟩⟩
        · intro t ht
          obtain ⟨htT, htd, _⟩ := Finset.mem_filter.mp ht
          obtain ⟨htp, ht2⟩ := primeT t htT
          exact Finset.mem_erase.mpr ⟨ht2,Nat.mem_primeFactors.mpr ⟨htp,htd,Nat.succ_ne_zero _⟩⟩
      have hc : (insert b (F p)).card ≤ W p :=
        (Finset.card_le_card sub).trans (odd_support_le_weight _)
      rw [Finset.card_insert_of_notMem hnot] at hc
      omega
    · have hh := mixed_donor_card_le (F p) {p}
          (fun t ht => (Finset.mem_singleton.mp ht) ▸ primeP p hp)
          (fun t ht => primeT t (Finset.mem_filter.mp ht).1)
          (fun t ht => ⟨p, Finset.mem_singleton_self _, (Finset.mem_filter.mp ht).2⟩)
      simpa [W] using hh
  have covers : T ⊆ P.biUnion F := by
    intro r hr
    obtain ⟨p, hp, h⟩ := feeds r hr
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hr, h⟩⟩
  exact (Finset.card_le_card covers).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum localBound))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3.H1 := by
  classical
  intro bOrder bShift bMixed q
  obtain ⟨B₁, h₁⟩ := bOrder q
  obtain ⟨B₂, h₂⟩ := bShift q
  obtain ⟨B₃, h₃⟩ := bMixed q
  refine ⟨(q-1) + B₁ + B₂ + max B₃ (2*q), ?_⟩
  intro n hn S hS hthree hq hq3 htable
  let A := S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors, ∃ t k ℓ : ℕ,
      t = orderOf ((p : ZMod r)^2) ∧ 1 < t ∧ n.factorization p = t*(2*k+1) ∧
      2*t ∣ r-1 ∧ (p : ZMod r)^t = -1 ∧ ℓ.Prime ∧ ℓ ∣ t ∧
      2^((n.factorization p).factorization 2+1) ∣ r-1)
  let C := S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors,
      Odd (n.factorization p) ∧ p^3 ∣ n ∧ r ∣ p+1 ∧ 2*r ≤ p+1)
  let M := S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors,
      p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ s : ℕ, s.Prime ∧ 3 ≤ s ∧
      2*r*s ∣ p+1 ∧ 6*r ≤ p+1 ∧ r*s ∣ n)
  let F := S.filter (fun r => 3 < r ∧ ∃ p ∈ n.primeFactors, r ∣ 1+p^n.factorization p ∧
       ¬ (p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p+1 = 2^a*r))
  let L := F.filter (fun r => r ≤ 2*q+1)
  have hA : A.card ≤ B₁ := h₁ n hn S hS hthree hq hq3 htable
  have hC : C.card ≤ B₂ := h₂ n hn S hS hthree hq hq3 htable
  have hL : L.card ≤ q-1 := by
    apply small_odd_support
    intro r hr
    obtain ⟨hf, hsmall⟩ := Finset.mem_filter.mp hr
    obtain ⟨hs, h3, _⟩ := Finset.mem_filter.mp hf
    obtain ⟨pr, hne, _⟩ := (hS r).mp hs
    exact ⟨pr.odd_of_ne_two hne, h3, hsmall⟩
  have hM : M.card ≤ max B₃ (2*q) := by
    by_cases he : 2*q < (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (if 3 ∣ p+1 then 1 else 2) *
      ((∑ r ∈ (p+1).primeFactors.erase 2, (p+1).factorization r) - 1))
    · exact (h₃ n hn S hS hthree hq hq3 htable he).trans (le_max_left _ _)
    · have hb := mixed_donor_card_with_reserved_prime M (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
        (by decide : Nat.Prime 3) (by decide : (3:ℕ) ≠ 2)
        (by
          intro hm
          have hl := (Finset.mem_filter.mp hm).2.1
          have pq := ((hS q).mp hq).1.two_le
          omega)
        (by
          intro p hp
          obtain ⟨hp, hp2, _⟩ := Finset.mem_filter.mp hp
          exact ⟨Nat.prime_of_mem_primeFactors hp, hp2⟩)
        (by
          intro r hr
          obtain ⟨pr, hr2, _⟩ := (hS r).mp (Finset.mem_of_mem_filter r hr)
          exact ⟨pr, hr2⟩)
        (by
          intro r hr
          obtain ⟨hs, _, p, hp, hp2, ep, s, ps, hs3, hd, _⟩ := Finset.mem_filter.mp hr
          have rp := ((hS r).mp hs).1
          have dr : r ∣ p+1 := dvd_trans (by use 2*s; ring) hd
          exact ⟨p,Finset.mem_filter.mpr ⟨hp,hp2,ep⟩,dr,mixed_not_pure rp.pos ps hs3 hd⟩)
      exact hb.trans ((Nat.le_of_not_gt he).trans (le_max_right _ _))
  have cover : F ⊆ ((L ∪ A) ∪ C) ∪ M := by
    intro r hf
    obtain ⟨hs, h3, p, hp, hd, hex⟩ := Finset.mem_filter.mp hf
    obtain ⟨pr, hr2, _⟩ := (hS r).mp hs
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases hsmall : r ≤ 2*q+1
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hf, hsmall⟩)))
    have hlarge : 2*q+1 < r := Nat.lt_of_not_ge hsmall
    by_cases hshift : r ∣ p+1
    · obtain ⟨hp2, hodd, nonlinear | simple⟩ :=
        shiftedExceptionalDonor hp pr h3 hshift hd hex
      · have peven : 2 ∣ p+1 := by
          obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
          exact ⟨k+1, by omega⟩
        have both := ((Nat.coprime_primes Nat.prime_two pr).2 hr2.symm).mul_dvd_of_dvd_of_dvd peven hshift
        exact Or.inl (Or.inr (Finset.mem_filter.mpr
          ⟨hs,hlarge,p,hp,hodd,nonlinear.1,hshift,Nat.le_of_dvd (Nat.succ_pos _) both⟩))
      · obtain ⟨he,s,ps,hs3,hm,hsix⟩ := simple
        have hprod : p+1 ∣ 2*n := by
          rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
          simpa [he, Nat.add_comm] using
            (Finset.dvd_prod_of_mem (fun j => 1+j^n.factorization j) hp)
        have hrs : r*s ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
          (by simpa [Nat.mul_assoc] using hm.trans hprod)
        exact Or.inr (Finset.mem_filter.mpr ⟨hs,hlarge,p,hp,hp2,he,s,ps,hs3,hm,hsix,hrs⟩)
    · have ep : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      obtain ⟨t,k,ℓ,ht,hgt,he,htr,hpow,pl,hl⟩ := supplier_order pr h3 ep hd hshift
      exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr
        ⟨hs,hlarge,p,hp,t,k,ℓ,ht,hgt,he,htr,hpow,pl,hl,supplier_two_rank hgt he htr⟩)))
  change F.card ≤ _
  have a := Finset.card_le_card cover
  have b := Finset.card_union_le ((L ∪ A) ∪ C) M
  have c := Finset.card_union_le (L ∪ A) C
  have d := Finset.card_union_le L A
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H1_R1
