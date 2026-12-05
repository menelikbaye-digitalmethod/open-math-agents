import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1

/-! Outside a bounded set of exceptions at three, a seed supplier has successor
exactly twice a squarefree product of support primes congruent to one modulo
three. For a product of Mersenne primes the least factor controls an exact
dyadic residue, and an odd number of factors forces the seed exponent to be
two modulo four. -/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)

private theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1 + q))
    (fun q => 1 + q) (fun q _ => Nat.ordCompl_dvd (1 + q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q))
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
  rw [hbal, show 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
    rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1 + q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0))).symm
  exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm

/-- Residue of `2^v` modulo `3`. -/
private theorem two_pow_mod_three (v : ℕ) : 2 ^ v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma seed_avoid_seven (a q : ℕ) (hq : q.Prime) (h8 : q % 8 = 7) :
    ¬ q ∣ 2 ^ a + 1 := by
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr h8)
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).2 hd
  have he : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 (he ▸ hs.pow a)
  omega

private theorem fourthResidue {x q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ x^4+1) : q % 8 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hz
  have h4 : (x : ZMod q)^4 = -1 := eq_neg_of_add_eq_zero_left hz
  have h8 : (x : ZMod q)^8 = 1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,h4]; norm_num
  have hne : (x : ZMod q)^4 ≠ 1 := h4 ▸ ZMod.neg_one_ne_one
  have ho : orderOf (x : ZMod q) = 2^(2+1) := orderOf_eq_prime_pow (p := 2) (n := 2) hne h8
  have hnz : (x : ZMod q) ≠ 0 := by intro h; simp [h] at h8
  have hd8 := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hd8
  change 8 ∣ q-1 at hd8
  have := hq.two_le
  omega

private lemma exponent_of_five_mod_eight {a p : ℕ} (hp : p.Prime)
    (h5 : p % 8 = 5) (hd : p ∣ 2^a+1) : a % 4 = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have he : ¬ Odd a := by
    rintro ⟨k,rfl⟩
    have hz : (2 : ZMod p) ^ (2*k+1) + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ p).2 hd
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(2 : ZMod p)^(k+1), ?_⟩
      linear_combination (-2 : ZMod p)*hz
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mp hs
    omega
  have h4 : ¬ 4 ∣ a := by
    rintro ⟨m,rfl⟩
    have h := fourthResidue hp (by omega) (x := 2^m) (by
      rw [← pow_mul, Nat.mul_comm m 4]
      exact hd)
    omega
  have hh := Nat.even_or_odd a
  rcases hh.resolve_right he with ⟨k,hk⟩
  omega

private lemma power_shape {q : ℕ} (h : ordCompl[2] (1+q) = 1) :
    2^(1+q).factorization 2 = 1+q := by
  simpa only [h, mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2

/-- With distinct Mersenne children, every child larger than the least one
is minus one modulo twice the successor of the least child. -/
private lemma least_child_residue {T : Finset ℕ} {q : ℕ} (hq : q ∈ T)
    (least : ∀ r ∈ T, q ≤ r) (pure : ∀ r ∈ T, ordCompl[2] (1+r) = 1) :
    ((∏ r ∈ T, r : ℕ) : ℤ) ≡ (q : ℤ)*(-1)^((T.erase q).card)
      [ZMOD 2*((q : ℤ)+1)] := by
  have smaller := power_shape (pure q hq)
  have residue (r : ℕ) (hr : r ∈ T.erase q) :
      (r : ℤ) ≡ -1 [ZMOD 2*((q : ℤ)+1)] := by
    obtain ⟨hne,hrT⟩ := mem_erase.mp hr
    have larger := power_shape (pure r hrT)
    have hlt : (1+q).factorization 2 < (1+r).factorization 2 := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [smaller,larger] at hle
      have := least r hrT
      omega
    have hd := pow_dvd_pow (2 : ℕ) (show (1+q).factorization 2 + 1 ≤ _ from hlt)
    rw [pow_succ,smaller,larger] at hd
    have hz : ((1+(q : ℤ))*2) ∣ 1+(r : ℤ) := by exact_mod_cast hd
    rw [Int.modEq_iff_dvd]
    rw [show (-1 : ℤ) - (r : ℤ) = -(1+(r : ℤ)) by ring, dvd_neg]
    simpa [mul_comm, add_comm] using hz
  have hprod := Int.ModEq.prod residue
  rw [prod_const] at hprod
  have h := hprod.mul_left (q : ℤ)
  rw [Nat.cast_prod, ← mul_prod_erase T (fun r : ℕ => (r : ℤ)) hq]
  exact h

private lemma pure_parity {T : Finset ℕ} {p a : ℕ} (hp : p.Prime) (seed : p ∣ 2^a+1)
    (shape : 1+p = 2*∏ r ∈ T, r) (pure : ∀ r ∈ T, 3 < r ∧ ordCompl[2] (1+r) = 1) :
    (Even T.card ∧ p % 16 = 1) ∨ (Odd T.card ∧ p % 16 = 13 ∧ a % 4 = 2) := by
  have each (r : ℕ) (h : r ∈ T) : (r : ℤ) ≡ -1 [ZMOD 8] := by
    obtain ⟨hr,hm⟩ := pure r h
    have e := power_shape hm
    have ht : 3 ≤ (1+r).factorization 2 := by
      by_contra! hn
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show (1+r).factorization 2 ≤ 2 by omega)
      rw [e] at hle
      omega
    have hd := pow_dvd_pow (2 : ℕ) ht
    rw [e] at hd
    have hz : (8 : ℤ) ∣ 1+(r : ℤ) := by exact_mod_cast hd
    rw [Int.modEq_iff_dvd, show (-1 : ℤ) - (r : ℤ) = -(1+(r : ℤ)) by ring, dvd_neg]
    exact hz
  have h := Int.ModEq.prod each
  rw [prod_const, ← Nat.cast_prod] at h
  have hs : 1+(p : ℤ) = 2*((∏ r ∈ T, r : ℕ) : ℤ) := by exact_mod_cast shape
  rcases Nat.even_or_odd T.card with e | o
  · rw [e.neg_one_pow] at h
    change _ % 8 = 1 % 8 at h
    exact Or.inl ⟨e, by omega⟩
  · rw [o.neg_one_pow] at h
    change _ % 8 = (-1 : ℤ) % 8 at h
    have hh : p % 16 = 13 := by omega
    exact Or.inr ⟨o,hh,exponent_of_five_mod_eight hp (by omega) seed⟩


def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let branch := fun (S : Finset ℕ) (a p : ℕ) =>
        let d := ordCompl[2] (1+p)
        p ∣ 2^a+1 ∧ p % 3 = 1 ∧ 1+p = 2*d ∧ Squarefree d ∧
          2 ≤ d.primeFactors.card ∧ ∀ r ∈ d.primeFactors, r ∈ S ∧ r % 3 = 1
      (S.filter (fun p =>
        let d := ordCompl[2] (1+p)
        let T := d.primeFactors
        branch S a p ∧ (∀ r ∈ T, ordCompl[2] (1+r) = 1) ∧
          (∃ q ∈ T, (∀ r ∈ T, q ≤ r) ∧
            (d : ℤ) ≡ (q : ℤ)*(-1)^((T.erase q).card) [ZMOD 2*((q : ℤ)+1)]) ∧
          ((Even T.card ∧ p % 16 = 1) ∨ (Odd T.card ∧ p % 16 = 13 ∧ a % 4 = 2)))).card ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let branch := fun (S : Finset ℕ) (a p : ℕ) =>
        let d := ordCompl[2] (1+p)
        p ∣ 2^a+1 ∧ p % 3 = 1 ∧ 1+p = 2*d ∧ Squarefree d ∧
          2 ≤ d.primeFactors.card ∧ ∀ r ∈ d.primeFactors, r ∈ S ∧ r % 3 = 1
      (S.filter (fun p =>
        let T := (ordCompl[2] (1+p)).primeFactors
        branch S a p ∧ (∃ q ∈ T, 3 < q ∧ ordCompl[2] (1+q) = 1) ∧
          ∃ r ∈ T, ordCompl[2] (1+r) ≠ 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1.H2 := by
  classical
  intro first second c hc hpow
  obtain ⟨K,hK⟩ := first c hc hpow
  obtain ⟨L,hL⟩ := second c hc hpow
  refine ⟨K+L+2*(c.factorization 3+2), ?_⟩
  intro a S b u ha hcard hsub hp hbal
  let d := fun s : ℕ => ordCompl[2] (1+s)
  let Clean := fun s : ℕ => s % 3 = 1 ∧ (1+s).factorization 2 % 2 = 1 ∧
    Squarefree (d s) ∧ ∀ p ∈ (d s).primeFactors, p ∈ S ∧ p % 3 = 1
  let F := fun p : ℕ => S.filter (fun s => p ∣ d s)
  let U := S.filter (fun p => p % 3 ≠ 1)
  let X := c.primeFactors.biUnion F
  let Y := U.biUnion F
  let B := X ∪ Y ∪ U
  have prime (p) (h : p ∈ S) := (hp p h).1
  have outside (p) (h : p ∈ S) : ¬ p ∣ c :=
    fun hpc => (hp p h).2 (dvd_mul_of_dvd_right hpc _)
  have hdiv : (∏ s ∈ S, d s) ∣ c * ∏ p ∈ S, p := odd_demands_divide hbal
  have hd0 (s : ℕ) : d s ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+s ≠ 0)).ne'
  have budget (p : ℕ) (h : p.Prime) :
      (F p).card ≤ c.factorization p + (if p ∈ S then 1 else 0) :=
    demand_budget hc.pos.ne' prime (fun s _ => hd0 s) hdiv h
  have uBound : U.card ≤ c.factorization 3 + 2 := by
    have cover : U ⊆ insert 3 (F 3) := by
      intro p h
      obtain ⟨hs, hmod⟩ := mem_filter.mp h
      by_cases h3 : 3 ∣ p
      · exact mem_insert.mpr (Or.inl (((prime p hs).dvd_iff_eq (by decide)).mp h3))
      · have : 3 ∣ 1+p := by omega
        exact mem_insert_of_mem (mem_filter.mpr ⟨hs,
          Nat.dvd_ordCompl_of_dvd_not_dvd this (by decide : ¬ 2 ∣ 3)⟩)
    have h := budget 3 Nat.prime_three
    have hle := (card_le_card cover).trans (card_insert_le _ _)
    split_ifs at h <;> omega
  have yBound : Y.card ≤ U.card := by
    calc
      Y.card ≤ ∑ p ∈ U, (F p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ U, 1 := by
        apply sum_le_sum
        intro p h
        have hs : p ∈ S := (mem_filter.mp h).1
        simpa [hs, Nat.factorization_eq_zero_of_not_dvd (outside p hs)] using budget p (prime p hs)
      _ = U.card := by simp
  have clean (s : ℕ) (hs : s ∈ S) (hn : s ∉ B) : Clean s := by
    have hnX : s ∉ X := fun h => hn (mem_union_left _ (mem_union_left _ h))
    have hnY : s ∉ Y := fun h => hn (mem_union_left _ (mem_union_right _ h))
    have hsmod : s % 3 = 1 := by
      by_contra h
      exact hn (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩))
    have cop : (d s).Coprime c := Nat.coprime_of_dvd (by
      intro p hprime hps hpc
      exact hnX (mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hprime,hpc,hc.pos.ne'⟩,
        mem_filter.mpr ⟨hs,hps⟩⟩))
    have dvdS := cop.dvd_of_dvd_mul_left ((dvd_prod_of_mem d hs).trans hdiv)
    have good (p) (h : p ∈ (d s).primeFactors) : p ∈ S ∧ p % 3 = 1 := by
      obtain ⟨hprime,hps,-⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hprime.prime (fun x : ℕ => x)).mp (hps.trans dvdS)
      have hS : p ∈ S := ((prime r hr).dvd_iff_eq hprime.ne_one).mp hpr ▸ hr
      refine ⟨hS, ?_⟩
      by_contra hmod
      exact hnY (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hS,hmod⟩, mem_filter.mpr ⟨hs,hps⟩⟩)
    have sq : Squarefree (∏ p ∈ S, p) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp' r hr hne => ?_)
        (fun p h => (prime p h).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime _ hp') (prime _ hr)).mpr hne)
    have sqd := sq.squarefree_of_dvd dvdS
    have hm : d s ≡ 1 [MOD 3] := by
      rw [← Nat.prod_primeFactors_of_squarefree sqd]
      have prodOne (t : Finset ℕ) (ht : ∀ p ∈ t, p % 3 = 1) : (∏ p ∈ t, p) ≡ 1 [MOD 3] := by
        induction t using Finset.induction_on with
        | empty => simp only [prod_empty]; rfl
        | @insert p t h ih =>
          rw [prod_insert h, ← mul_one 1]
          exact Nat.ModEq.mul (ht p (mem_insert_self _ _))
            (ih (fun q hq => ht q (mem_insert_of_mem hq)))
      exact prodOne _ (fun p h => (good p h).2)
    have hdm : d s % 3 = 1 := hm
    have splitVal : 2 ^ (1+s).factorization 2 * d s = 1+s :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    have oddVal : (1+s).factorization 2 % 2 = 1 := by
      by_contra hn'
      have hz : (1+s).factorization 2 % 2 = 0 := by omega
      have hm' := congrArg (· % 3) splitVal
      change (2 ^ (1+s).factorization 2 * d s) % 3 = (1+s) % 3 at hm'
      rw [Nat.mul_mod, two_pow_mod_three, if_pos hz, hdm] at hm'
      omega
    exact ⟨hsmod,oddVal,sqd,good⟩
  let branch := fun (S : Finset ℕ) (a p : ℕ) =>
    let d := ordCompl[2] (1+p)
    p ∣ 2^a+1 ∧ p % 3 = 1 ∧ 1+p = 2*d ∧ Squarefree d ∧
      2 ≤ d.primeFactors.card ∧ ∀ r ∈ d.primeFactors, r ∈ S ∧ r % 3 = 1
  let pureBranch := fun (S : Finset ℕ) (a p : ℕ) =>
    let d := ordCompl[2] (1+p)
    let T := d.primeFactors
    branch S a p ∧ (∀ r ∈ T, ordCompl[2] (1+r) = 1) ∧
      (∃ q ∈ T, (∀ r ∈ T, q ≤ r) ∧
        (d : ℤ) ≡ (q : ℤ)*(-1)^((T.erase q).card) [ZMOD 2*((q : ℤ)+1)]) ∧
      ((Even T.card ∧ p % 16 = 1) ∨ (Odd T.card ∧ p % 16 = 13 ∧ a % 4 = 2))
  let mixedBranch := fun (S : Finset ℕ) (a p : ℕ) =>
    let T := (ordCompl[2] (1+p)).primeFactors
    branch S a p ∧ (∃ q ∈ T, 3 < q ∧ ordCompl[2] (1+q) = 1) ∧
      ∃ r ∈ T, ordCompl[2] (1+r) ≠ 1
  let P := S.filter (pureBranch S a)
  let M := S.filter (mixedBranch S a)
  have cover : (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          ∃ r ∈ S, r ≠ q ∧ q * r ∣ 1 + p)) ⊆ (P ∪ M) ∪ (Y ∪ U) := by
    intro p h
    obtain ⟨hs,seed,avoid,q,hq,q3,qM,r,hr,hrq,hqr⟩ := mem_filter.mp h
    by_cases bad : p ∈ Y ∪ U
    · exact mem_union_right _ bad
    have hn : p ∉ B := by
      intro hm
      rcases mem_union.mp hm with hxy | hu'
      · rcases mem_union.mp hxy with hx | hy
        · obtain ⟨z,hz,hzp⟩ := mem_biUnion.mp hx
          exact avoid z hz (((mem_filter.mp hzp).2).trans (Nat.ordCompl_dvd _ _))
        · exact bad (mem_union_left _ hy)
      · exact bad (mem_union_right _ hu')
    obtain ⟨p3,oddVal,sq,good⟩ := clean p hs hn
    have val : (1+p).factorization 2 = 1 := by
      by_contra hne
      have hd := pow_dvd_pow (2 : ℕ) (show 3 ≤ (1+p).factorization 2 by omega)
      have hbig := hd.trans (Nat.ordProj_dvd (1+p) 2)
      change 8 ∣ 1+p at hbig
      exact seed_avoid_seven a p (prime p hs) (by omega) seed
    have shape : 1+p = 2*(d p) := by
      have e := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
      change 2^(1+p).factorization 2 * d p = 1+p at e
      simpa [val] using e.symm
    let T := (d p).primeFactors
    have child (z : ℕ) (hz : z ∈ S) (hd : z ∣ 1+p) : z ∈ T := by
      have z3 := (mem_Icc.mp (hsub hz)).1
      have nz : ¬ 2 ∣ z := (Nat.prime_two.coprime_iff_not_dvd.mp
        ((Nat.coprime_primes Nat.prime_two (prime z hz)).mpr (by omega)))
      exact Nat.mem_primeFactors.mpr ⟨prime z hz, Nat.dvd_ordCompl_of_dvd_not_dvd hd nz, hd0 p⟩
    have qt := child q hq ((dvd_mul_right q r).trans hqr)
    have rt := child r hr ((dvd_mul_left r q).trans hqr)
    have count : 2 ≤ T.card := by
      have h := card_le_card (show ({r,q} : Finset ℕ) ⊆ T by simpa [insert_subset_iff] using And.intro rt qt)
      simpa [hrq] using h
    have br : branch S a p := ⟨seed,p3,shape,sq,count,good⟩
    apply mem_union_left
    by_cases pure : ∀ z ∈ T, ordCompl[2] (1+z) = 1
    · apply mem_union_left
      let m := T.min' ⟨q,qt⟩
      have hm : m ∈ T := min'_mem _ _
      have least (z : ℕ) (hz : z ∈ T) : m ≤ z := min'_le _ _ hz
      have prodEq : (∏ z ∈ T, z) = d p := Nat.prod_primeFactors_of_squarefree sq
      have large (z : ℕ) (hz : z ∈ T) : 3 < z := by
        have h3 := (good z hz).2
        have hle := (mem_Icc.mp (hsub (good z hz).1)).1
        omega
      have parity := pure_parity (T := T) (prime p hs) seed (by rwa [prodEq])
        (fun z hz => ⟨large z hz,pure z hz⟩)
      exact mem_filter.mpr ⟨hs,br,pure,⟨m,hm,least,by simpa only [prodEq] using least_child_residue hm least pure⟩,parity⟩
    · push Not at pure
      exact mem_union_right _ (mem_filter.mpr ⟨hs,br,⟨q,qt,q3,qM⟩,pure⟩)
  have hP : P.card ≤ K := hK a S ha hcard hsub hp hbal
  have hM : M.card ≤ L := hL a S ha hcard hsub hp hbal
  have hh := (card_le_card cover).trans (card_union_le _ _)
  have hpm := card_union_le P M
  have hyu := card_union_le Y U
  omega


end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1
