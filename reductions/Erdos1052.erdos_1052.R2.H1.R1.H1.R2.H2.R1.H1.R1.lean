import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

-- Credit: @CodeWhale44 (Jared Whalen, research direction). Codex developed and formalized the proof.
-- Builds on @ChristFollower873461's shared/fresh split (PR 45238) and the upstream LTE identity.
-- Desk note 238244 records an upper bound by the Fermat-supported part of the odd index.
-- Here the unitary balance forces equality for every admissible n, and separates depth
-- from fixed-prime multiplicity. The converse below proves both residual conditions necessary.
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2
  (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod factorization_ppart primeFactors_ppart)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2
  (fermat_dvd_seed quotient_factorization_of_dvd_fermat)

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
    K < a.factorization 2 → (2^(2^a.factorization 2)+1).Coprime (ordCompl[2] a)

def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
    p ∣ 2^(2^a.factorization 2)+1 → (ordCompl[2] a).factorization p ≤ b

theorem seed_divides {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2) :
    2 ^ n.factorization 2 + 1 ∣ n := by
  have mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have bal := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hd := Finset.dvd_prod_of_mem (fun p => 1+p ^ n.factorization p) mem
  rw [bal, Nat.add_comm 1] at hd
  have ho : Odd (2 ^ n.factorization 2 + 1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
  exact (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd

theorem valuation_supply {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hp : p.Prime)
    (hf : p ∣ 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1) :
    (2 ^ (2 ^ (n.factorization 2).factorization 2) + 1).factorization p +
      (ordCompl[2] (n.factorization 2)).factorization p ≤ n.factorization p := by
  let a := n.factorization 2
  let F := 2^(2^a.factorization 2)+1
  let seed := 2^a+1
  have fs : F ∣ seed := fermat_dvd_seed ha
  have fp : 0 < F := by dsimp [F]; positivity
  have sp : 0 < seed := by dsimp [seed]; positivity
  have eq : F * (seed/F) = seed := Nat.mul_div_cancel' fs
  have qp : seed/F ≠ 0 := by intro h; rw [h,mul_zero] at eq; omega
  have hq : (seed/F).factorization p = (ordCompl[2] a).factorization p :=
    quotient_factorization_of_dvd_fermat ha hp hf
  have val : seed.factorization p = F.factorization p + (seed/F).factorization p := by
    conv_lhs => rw [← eq]
    rw [Nat.factorization_mul fp.ne' qp, Finsupp.add_apply]
  have le := (Nat.factorization_le_iff_dvd sp.ne' hn.2.ne').mpr (seed_divides hn ha) p
  rw [val, hq] at le
  exact le

theorem saturation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2) :
    let a := n.factorization 2
    let u := ordCompl[2] a
    let F := 2^(2^a.factorization 2)+1
    let R := n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p ≠ 1
    let c := ∏ p ∈ R, p ^ n.factorization p
    (∏ p ∈ c.primeFactors.filter (fun p => p ∣ F), p ^ min (c.factorization p) (u.factorization p)) =
      ∏ p ∈ u.primeFactors.filter (fun p => p ∣ F), p ^ u.factorization p := by
  dsimp only
  let a := n.factorization 2
  let u := ordCompl[2] a
  let F := 2^(2^a.factorization 2)+1
  let R := n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p ≠ 1
  let c := ∏ p ∈ R, p ^ n.factorization p
  let U := u.primeFactors.filter fun p => p ∣ F
  let T := c.primeFactors.filter fun p => p ∣ F
  have sub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have pc : c.primeFactors = R := primeFactors_ppart sub
  have keep : U ⊆ T := by
    intro p h
    obtain ⟨pm, hf⟩ := Finset.mem_filter.mp h
    have pp := Nat.prime_of_mem_primeFactors pm
    have up : 1 ≤ u.factorization p := by
      have hpm : p ∈ u.primeFactors := pm
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpm
      omega
    have fp : 0 < F := by dsimp [F]; positivity
    have fv := (pp.dvd_iff_one_le_factorization fp.ne').mp hf
    have supply : F.factorization p + u.factorization p ≤ n.factorization p :=
      valuation_supply hn ha pp hf
    have pn : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have oddF : Odd F := (even_two.pow_of_ne_zero (Nat.two_pow_pos _).ne').add_odd odd_one
    have oddp := oddF.of_dvd_nat hf
    have pn2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) oddp
    apply Finset.mem_filter.mpr
    rw [pc]
    exact ⟨Finset.mem_filter.mpr ⟨pn,pn2,by omega⟩,hf⟩
  change (∏ p ∈ T, p ^ min (c.factorization p) (u.factorization p)) = ∏ p ∈ U, p ^ u.factorization p
  calc
    _ = ∏ p ∈ T, p ^ u.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨pm, hf⟩ := Finset.mem_filter.mp hp
      have pp := Nat.prime_of_mem_primeFactors pm
      have pr : p ∈ R := pc ▸ pm
      have cv : c.factorization p = n.factorization p := by
        change (∏ q ∈ R, q ^ n.factorization q).factorization p = _
        rw [factorization_ppart sub p, if_pos pr]
      have sup : F.factorization p + u.factorization p ≤ n.factorization p := valuation_supply hn ha pp hf
      rw [cv, min_eq_right (by omega)]
    _ = _ := (Finset.prod_subset keep (by
      intro p ht hu
      have hf := (Finset.mem_filter.mp ht).2
      have hnu : p ∉ u.primeFactors := fun hp => hu (Finset.mem_filter.mpr ⟨hp,hf⟩)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hnu
      simp [hnu])).symm

theorem depth_lt_prime {s p : ℕ} (hp : p.Prime) (hd : p ∣ 2^(2^s)+1) : s < p := by
  have ho : Odd (2^(2^s)+1) := (even_two.pow_of_ne_zero (Nat.two_pow_pos _).ne').add_odd odd_one
  have oddp := ho.of_dvd_nat hd
  have pn2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) oddp
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz
  have minus : (2 : ZMod p) ^ (2^s) = -1 := by linear_combination hz
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have zz : ((2:ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    exact pn2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff ..).mp zz))
  have top : (2 : ZMod p) ^ (2^(s+1)) = 1 := by rw [pow_succ 2 s,pow_mul,minus]; norm_num
  have ord := orderOf_eq_prime_pow (p := 2) (n := s) (x := (2 : ZMod p)) (by rwa [minus]) top
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))] at top
    exact zero_ne_one top
  have dd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at dd
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.two_le) dd
  have hlt := Nat.lt_two_pow_self (n := s+1)
  omega

-- Uniformity

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 := by
  rintro ⟨K,hK⟩ hfixed
  classical
  let bound (p : ℕ) := if hp : p.Prime then (hfixed p hp).choose else 0
  let limit := 2 ^ (2 ^ K) + 1
  let primes := (Finset.range (limit+1)).filter Nat.Prime
  let B := ∏ p ∈ primes, p ^ bound p
  refine ⟨max 1 B, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha hu
  rw [saturation hn (by omega)]
  let a := n.factorization 2
  let F := 2^(2^a.factorization 2)+1
  let u := ordCompl[2] a
  let U := u.primeFactors.filter (fun p => p ∣ F)
  change (∏ p ∈ U, p ^ u.factorization p) ≤ max 1 B
  by_cases low : a.factorization 2 ≤ K
  · have small : U ⊆ primes := by
      intro p hp
      obtain ⟨pm,hf⟩ := Finset.mem_filter.mp hp
      have fl : F ≤ limit := Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) low)) 1
      have ple := (Nat.le_of_dvd (by dsimp [F]; positivity) hf).trans fl
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors pm⟩
    calc
      _ ≤ ∏ p ∈ U, p ^ bound p := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨pm,hf⟩ := Finset.mem_filter.mp hp
        have pp := Nat.prime_of_mem_primeFactors pm
        apply Nat.pow_le_pow_right pp.pos
        simpa [bound, pp] using (hfixed p pp).choose_spec n hn hS hR ha hu hf
      _ ≤ B := Finset.prod_le_prod_of_subset_of_one_le' small (by
        intro p hp _
        exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos)
      _ ≤ _ := le_max_right _ _
  · have cop := hK n hn hS hR ha hu (lt_of_not_ge low)
    have empty : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨pm,hf⟩ := Finset.mem_filter.mp hp
      exact (Nat.prime_of_mem_primeFactors pm).not_dvd_one
        (cop.gcd_eq_one ▸ Nat.dvd_gcd hf (Nat.dvd_of_mem_primeFactors pm))
    rw [empty,Finset.prod_empty]
    exact le_max_left _ _

private theorem factor_le_product {u F p : ℕ} (hp : p ∈ u.primeFactors) (hf : p ∣ F) :
    p ^ u.factorization p ≤ ∏ q ∈ u.primeFactors.filter (fun q => q ∣ F), q ^ u.factorization q := by
  have pos : 0 < ∏ q ∈ u.primeFactors.filter (fun q => q ∣ F), q ^ u.factorization q :=
    Finset.prod_pos (fun q h => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos _)
  exact Nat.le_of_dvd pos (Finset.dvd_prod_of_mem (fun q => q ^ u.factorization q) (Finset.mem_filter.mpr ⟨hp,hf⟩))

theorem converse : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 → H1 ∧ H2 := by
  rintro ⟨B,hB⟩
  constructor
  · refine ⟨B, ?_⟩
    intro n hn
    dsimp only
    intro hS hR ha hu deep
    let a := n.factorization 2
    let u := ordCompl[2] a
    let F := 2^(2^a.factorization 2)+1
    have h := hB n hn hS hR ha hu
    rw [saturation hn (by omega)] at h
    apply Nat.coprime_of_dvd
    intro p pp pf pu
    have upos : 0 < u := lt_trans Nat.zero_lt_one hu
    have pm := Nat.mem_primeFactors.mpr ⟨pp,pu,upos.ne'⟩
    have le := (factor_le_product pm pf).trans h
    have one := (pp.dvd_iff_one_le_factorization upos.ne').mp pu
    have pw := Nat.pow_le_pow_right pp.pos one
    rw [pow_one] at pw
    have dp := depth_lt_prime pp pf
    exact (not_lt_of_ge (pw.trans le)) (deep.trans dp)
  · intro p pp
    refine ⟨B, ?_⟩
    intro n hn
    dsimp only
    intro hS hR ha hu hf
    let u := ordCompl[2] (n.factorization 2)
    change u.factorization p ≤ B
    by_cases pm : p ∈ u.primeFactors
    · have h := hB n hn hS hR ha hu
      rw [saturation hn (by omega)] at h
      have val := (factor_le_product pm hf).trans h
      have lt := Nat.lt_two_pow_self (n := u.factorization p)
      have le := Nat.pow_le_pow_left pp.two_le (u.factorization p)
      omega
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at pm
      simp [pm]

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1


