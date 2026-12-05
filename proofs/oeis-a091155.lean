import OMAStatements.S_oeis_a091155


open scoped BigOperators

namespace A091155PrimeTail

private theorem dyadicCard (j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1)) :
    j * s.card ≤ 4 * 2 ^ j := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).1
  calc
    (2 : ℕ) ^ (j * s.card) = ∏ p ∈ s, (2 : ℕ) ^ j := by
      rw [Finset.prod_const, pow_mul]
    _ ≤ ∏ p ∈ s, p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2.1.le)
    _ ≤ primorial (2 ^ (j + 1)) := by
      unfold primorial
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2.2), (hs p hp).1⟩
      · exact fun _ _ => Nat.zero_le _
      · intro p hp _
        exact (Finset.mem_filter.mp hp).2.one_lt.le
    _ ≤ 4 ^ (2 ^ (j + 1)) := primorial_le_four_pow _
    _ = (2 : ℕ) ^ (2 * 2 ^ (j + 1)) := by rw [pow_mul] <;> norm_num
    _ = (2 : ℕ) ^ (4 * 2 ^ j) := by
      rw [pow_succ (2 : ℕ) j]
      congr 1
      omega

private theorem dyadicSum (j : ℕ) (hj : 0 < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1)) :
    (∑ p ∈ s, (1 : ℚ) / (p : ℚ) ^ 2) ≤
      (4 / (j : ℚ)) * ((2 : ℚ) ^ j)⁻¹ := by
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  have hpow : ((2 : ℚ) ^ j) ≠ 0 := by positivity
  have hcard : (j : ℚ) * (s.card : ℚ) ≤ 4 * (2 : ℚ) ^ j := by
    exact_mod_cast dyadicCard j s hs
  calc
    (∑ p ∈ s, (1 : ℚ) / (p : ℚ) ^ 2) ≤
        ∑ p ∈ s, (1 : ℚ) / ((2 : ℚ) ^ j) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hpq : (2 : ℚ) ^ j ≤ (p : ℚ) := by exact_mod_cast (hs p hp).2.1.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hpq 2)
    _ = (s.card : ℚ) * (1 / ((2 : ℚ) ^ j) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((j : ℚ) * (s.card : ℚ)) / ((j : ℚ) * ((2 : ℚ) ^ j) ^ 2) := by
      field_simp <;> ring
    _ ≤ (4 * (2 : ℚ) ^ j) / ((j : ℚ) * ((2 : ℚ) ^ j) ^ 2) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = (4 / (j : ℚ)) * ((2 : ℚ) ^ j)⁻¹ := by
      field_simp <;> ring

private theorem tailUpTo (h : ℕ) (hh : 0 < h) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 ^ h < p ∧ p ≤ 2 ^ (h + k)) :
    (∑ p ∈ s, (1 : ℚ) / (p : ℚ) ^ 2) ≤
      (8 / (h : ℚ)) * (((2 : ℚ) ^ h)⁻¹ - ((2 : ℚ) ^ (h + k))⁻¹) := by
  induction k generalizing s with
  | zero =>
    have hempty : s = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have := (hs p hp).2
      simp only [Nat.add_zero] at this
      omega
    simp [hempty]
  | succ k ih =>
    let low := s.filter (fun p => p ≤ 2 ^ (h + k))
    let high := s.filter (fun p => 2 ^ (h + k) < p)
    have hsplit : s = low ∪ high := by
      ext p
      by_cases hp : p ≤ (2 : ℕ) ^ (h + k)
      · simp [low, high, hp, not_lt.mpr hp]
      · simp [low, high, hp, lt_of_not_ge hp]
    have hdisj : Disjoint low high := by
      apply Finset.disjoint_left.mpr
      intro p hpl hph
      have h1 := (Finset.mem_filter.mp hpl).2
      have h2 := (Finset.mem_filter.mp hph).2
      omega
    have hlow := ih low (fun p hp => by
      have hmem := Finset.mem_filter.mp hp
      exact ⟨(hs p hmem.1).1, (hs p hmem.1).2.1, hmem.2⟩)
    have hhigh := dyadicSum (h + k) (by omega) high (fun p hp => by
      have hmem := Finset.mem_filter.mp hp
      exact ⟨(hs p hmem.1).1, hmem.2, (hs p hmem.1).2.2⟩)
    have hratio : (4 : ℚ) / ((h + k : ℕ) : ℚ) ≤ 4 / (h : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.le_add_right h k)
    calc
      (∑ p ∈ s, (1 : ℚ) / (p : ℚ) ^ 2) =
          (∑ p ∈ low, (1 : ℚ) / (p : ℚ) ^ 2) +
          (∑ p ∈ high, (1 : ℚ) / (p : ℚ) ^ 2) := by
        rw [hsplit, Finset.sum_union hdisj]
      _ ≤ (8 / (h : ℚ)) * (((2 : ℚ) ^ h)⁻¹ - ((2 : ℚ) ^ (h + k))⁻¹) +
          (4 / (h : ℚ)) * ((2 : ℚ) ^ (h + k))⁻¹ :=
        add_le_add hlow (hhigh.trans (mul_le_mul_of_nonneg_right hratio (by positivity)))
      _ = (8 / (h : ℚ)) * (((2 : ℚ) ^ h)⁻¹ - ((2 : ℚ) ^ (h + (k + 1)))⁻¹) := by
        rw [show h + (k + 1) = h + k + 1 by omega, pow_succ, mul_inv_rev]
        ring

/-- The reciprocal-square sum of any finite set of primes above the dyadic cutoff. -/
theorem tailBound (h : ℕ) (hh : 0 < h) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 ^ h < p) :
    (∑ p ∈ s, (1 : ℚ) / (p : ℚ) ^ 2) ≤ 8 / ((h : ℚ) * (2 : ℚ) ^ h) := by
  let k := s.sup id
  have hupper : ∀ p ∈ s, p ≤ (2 : ℕ) ^ (h + k) := by
    intro p hp
    have hpk : p ≤ k := Finset.le_sup (f := id) hp
    exact hpk.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht := tailUpTo h hh k s
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2, hupper p hp⟩)
  have hn : 0 ≤ ((2 : ℚ) ^ (h + k))⁻¹ := by positivity
  calc
    _ ≤ (8 / (h : ℚ)) * (((2 : ℚ) ^ h)⁻¹ - ((2 : ℚ) ^ (h + k))⁻¹) := ht
    _ ≤ (8 / (h : ℚ)) * ((2 : ℚ) ^ h)⁻¹ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hn) (by positivity)
    _ = 8 / ((h : ℚ) * (2 : ℚ) ^ h) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem tailRange (h L : ℕ) (hh : 0 < h) :
    (∑ p ∈ (Finset.range (2 ^ L)).filter (fun p => (2 ^ h : ℕ) < p ∧ p.Prime),
      (1 : ℚ) / (p : ℚ) ^ 2) ≤ 8 / ((h : ℚ) * (2 : ℚ) ^ h) :=
  tailBound h hh _ (fun _ hp => (Finset.mem_filter.mp hp).2.symm)

end A091155PrimeTail



namespace OMA.S_oeis_a091155

def progN (B : ℕ) : ℕ := 2 ^ (10 * B)

def progZ (B : ℕ) : ℕ := primorial B / 2

def progM (B t : ℕ) : ℕ := progZ B * (4 * (t + progN B) + 3 * progZ B)

lemma progN_pos (B : ℕ) : 0 < progN B := Nat.two_pow_pos _

lemma progZ_twice {B : ℕ} (hB : 2 ≤ B) : 2 * progZ B = primorial B := by
  obtain ⟨z, hz⟩ := Nat.prime_two.dvd_primorial_iff.mpr hB
  unfold progZ
  omega

lemma progZ_pos {B : ℕ} (hB : 2 ≤ B) : 0 < progZ B := by
  have hp := primorial_pos B
  have hz := progZ_twice hB
  omega

lemma progZ_odd {B : ℕ} (hB : 2 ≤ B) : ∃ z, progZ B = 2 * z + 1 := by
  have hs : ¬ (2 : ℕ) * 2 ∣ primorial B := by
    intro hd
    have hu := squarefree_primorial B 2 hd
    simpa [Nat.isUnit_iff] using hu
  have hz := progZ_twice hB
  refine ⟨progZ B / 2, ?_⟩
  by_contra h
  apply hs
  refine ⟨progZ B / 2, ?_⟩
  omega

lemma progM_affine (B t : ℕ) : progM B t = (4 * progZ B) * t + progM B 0 := by
  unfold progM
  ring

lemma progM_mod_four {B t : ℕ} (hB : 2 ≤ B) : progM B t % 4 = 3 := by
  obtain ⟨z, hz⟩ := progZ_odd hB
  have hm : progM B t = 4 * (progZ B * (t + progN B) + 3 * z * (z + 1)) + 3 := by
    unfold progM
    rw [hz]
    ring
  omega

lemma progM_ge {B t : ℕ} (hB : 2 ≤ B) : progN B ≤ progM B t := by
  unfold progM
  calc
    progN B ≤ 4 * (t + progN B) + 3 * progZ B := by omega
    _ = 1 * (4 * (t + progN B) + 3 * progZ B) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (progZ_pos hB)

lemma progM_lt {B t : ℕ} (hB : 2 ≤ B) (ht : t < progN B) : progM B t < 2 ^ (16 * B) := by
  have hz : progZ B ≤ 2 ^ (2 * B) := by
    calc
      progZ B ≤ primorial B := Nat.div_le_self _ _
      _ ≤ 4 ^ B := primorial_le_four_pow B
      _ = 2 ^ (2 * B) := by rw [pow_mul] <;> norm_num
  have hzN : progZ B ≤ progN B :=
    hz.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hin : 4 * (t + progN B) + 3 * progZ B < 16 * progN B := by omega
  calc
    progM B t < progZ B * (16 * progN B) := Nat.mul_lt_mul_of_pos_left hin (progZ_pos hB)
    _ ≤ 2 ^ (2 * B) * (16 * progN B) := Nat.mul_le_mul_right _ hz
    _ = 2 ^ (2 * B + (4 + 10 * B)) := by simp only [pow_add, progN] <;> rfl
    _ ≤ 2 ^ (16 * B) := Nat.pow_le_pow_right (by decide) (by omega)

lemma prog_odd_prime_dvd {B t p : ℕ} (hB : 2 ≤ B) (hp : p.Prime) (hpB : p ≤ B)
    (hp2 : p ≠ 2) : p ∣ progM B t := by
  have h₂ : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) h
    have hpmin := hp.two_le
    omega
  have hdvd : p ∣ 2 * progZ B := by
    rw [progZ_twice hB]
    exact hp.dvd_primorial_iff.mpr hpB
  exact dvd_trans ((hp.dvd_mul.mp hdvd).resolve_left h₂) (dvd_mul_right _ _)

lemma prog_small_not_dvd {B t p k : ℕ} (hB : 2 ≤ B) (hp : p.Prime) (hpB : p ≤ B)
    (hk : 2 ^ k < progM B t) : ¬ p ^ 2 ∣ progM B t - 2 ^ k := by
  intro hd
  by_cases hp2 : p = 2
  · subst p
    have hmod := progM_mod_four (t := t) hB
    have hdmod : (progM B t - 2 ^ k) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hpow : (2 : ℕ) ^ k % 4 ≠ 3 := by
      rcases k with _ | _ | k
      · decide
      · decide
      · apply ne_of_eq_of_ne _ (by decide : (0 : ℕ) ≠ 3)
        apply Nat.mod_eq_zero_of_dvd
        refine ⟨2 ^ k, ?_⟩
        simp only [pow_succ]
        ring
    omega
  · have hsub : p ∣ progM B t - 2 ^ k :=
      dvd_trans (show p ∣ p ^ 2 by rw [pow_two]; exact dvd_mul_right _ _) hd
    have hMd := prog_odd_prime_dvd (t := t) hB hp hpB hp2
    have hpow : p ∣ 2 ^ k := by
      have hsd := Nat.dvd_sub hMd hsub
      rwa [Nat.sub_sub_self (Nat.le_of_lt hk)] at hsd
    have h₂ := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hpow)
    have hpmin := hp.two_le
    omega

lemma prog_step_coprime {B p : ℕ} (hB : 2 ≤ B) (hp : p.Prime) (hpB : B < p) :
    Nat.Coprime (4 * progZ B) (p ^ 2) := by
  apply hp.coprime_pow_of_not_dvd
  intro hd
  have h₂ : ¬ p ∣ 2 := fun h => by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have h₄ : ¬ p ∣ 4 := fun h => h₂ (hp.dvd_of_dvd_pow (n := 2) h)
  have hz := (hp.dvd_mul.mp hd).resolve_left h₄
  have hprim : p ∣ primorial B := by
    rw [← progZ_twice hB]
    exact dvd_trans hz (dvd_mul_left _ _)
  exact (not_le_of_gt hpB) (hp.dvd_primorial_iff.mp hprim)

end OMA.S_oeis_a091155

-- q2 scratch check


private theorem squarefreeAPCount (a b shift limit modulus : ℕ)
    (hcop : Nat.Coprime a modulus) :
    ((Finset.range limit).filter (fun t => shift < a * t + b ∧ modulus ∣ a * t + b - shift)).card
      ≤ limit / modulus + 1 := by
  have hresidue {t : ℕ} (ht : shift < a * t + b ∧ modulus ∣ a * t + b - shift) :
      a * t + b ≡ shift [MOD modulus] := by
    have hz : a * t + b - shift ≡ 0 [MOD modulus] := Nat.modEq_zero_iff_dvd.mpr ht.2
    simpa only [Nat.sub_add_cancel ht.1.le, Nat.zero_add] using hz.add_right shift
  rw [← Finset.card_range (limit / modulus + 1)]
  apply Finset.card_le_card_of_injOn (fun t => t / modulus)
  · intro t ht
    have htlimit := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htlimit.le))
  · intro x hx y hy hdiv
    change x / modulus = y / modulus at hdiv
    have hxres := hresidue (t := x) (Finset.mem_filter.mp hx).2
    have hyres := hresidue (t := y) (Finset.mem_filter.mp hy).2
    have hxy := Nat.ModEq.cancel_left_of_coprime hcop.symm
      (Nat.ModEq.add_right_cancel' b (hxres.trans hyres.symm))
    change x % modulus = y % modulus at hxy
    calc
      x = x % modulus + modulus * (x / modulus) := (Nat.mod_add_div x modulus).symm
      _ = y % modulus + modulus * (y / modulus) := by rw [hxy, hdiv]
      _ = y := Nat.mod_add_div y modulus

private theorem squarefreeAPCountRat (a b shift limit p : ℕ) (hp : 0 < p)
    (hcop : Nat.Coprime a (p ^ 2)) :
    (((Finset.range limit).filter (fun t => shift < a * t + b ∧ p ^ 2 ∣ a * t + b - shift)).card : ℚ)
      ≤ (limit : ℚ) / (p : ℚ) ^ 2 + 1 := by
  calc
    _ ≤ ((limit / p ^ 2 : ℕ) : ℚ) + 1 := by
      exact_mod_cast squarefreeAPCount a b shift limit (p ^ 2) hcop
    _ ≤ (limit : ℚ) / (p : ℚ) ^ 2 + 1 := by
      have hdiv : ((limit / p ^ 2 : ℕ) : ℚ) ≤ (limit : ℚ) / (p : ℚ)^2 := by
        have hpos : 0 < (p : ℚ) ^ 2 := by positivity
        apply (le_div_iff₀ hpos).mpr
        exact_mod_cast Nat.div_mul_le_self limit (p ^ 2)
      linarith only [hdiv]


namespace OMA.S_oeis_a091155

open Finset

private theorem squarefreeSieveChoice (m : ℕ → ℕ) (B K Pmax N : ℕ) (tailBound : ℚ)
    (hsmall : ∀ t < N, ∀ p, p.Prime → p ≤ B → ∀ k, 2^k < m t →
      ¬p^2 ∣ m t - 2^k)
    (hcut : ∀ t < N, m t < 2^K)
    (hpCut : Pmax * Pmax = 2^K)
    (hcounts : ∀ p, p.Prime → B < p → ∀ k,
      (((range N).filter (fun t => 2^k < m t ∧ p^2 ∣ m t - 2^k)).card : ℚ) ≤
        (N : ℚ) / (p : ℚ)^2 + 1)
    (htail : ∑ p ∈ (range Pmax).filter (fun p => B < p ∧ p.Prime), (1 : ℚ)/(p : ℚ)^2
      ≤ tailBound)
    (hbudget : (K : ℚ) * ((N : ℚ) * tailBound + (Pmax : ℚ)) < (N : ℚ)) :
    ∃ t < N, ∀ k, 2^k < m t → Squarefree (m t - 2^k) := by
  classical
  let P := (range Pmax).filter (fun p => B < p ∧ p.Prime)
  let event (k p : ℕ) := (range N).filter (fun t => 2^k < m t ∧ p^2 ∣ m t - 2^k)
  let badAt (k : ℕ) := P.biUnion (event k)
  let bad := (range K).biUnion badAt
  have hpcard : (P.card : ℚ) ≤ (Pmax : ℚ) := by
    exact_mod_cast (show P.card ≤ Pmax by
      simpa using (card_le_card (filter_subset (fun p => B < p ∧ p.Prime) (range Pmax))))
  have hpoint (k : ℕ) : ((badAt k).card : ℚ) ≤ (N : ℚ) * tailBound + (Pmax : ℚ) := by
    calc
      ((badAt k).card : ℚ) ≤ ∑ p ∈ P, ((event k p).card : ℚ) := by
        exact_mod_cast (show (badAt k).card ≤ ∑ p ∈ P, (event k p).card from card_biUnion_le)
      _ ≤ ∑ p ∈ P, ((N : ℚ) / (p : ℚ)^2 + 1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpB, hprime⟩ := (mem_filter.mp hp).2
        exact hcounts p hprime hpB k
      _ = (N : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ)^2) + (P.card : ℚ) := by
        rw [sum_add_distrib, mul_sum]
        simp [div_eq_mul_inv]
      _ ≤ (N : ℚ) * tailBound + (Pmax : ℚ) :=
        add_le_add (mul_le_mul_of_nonneg_left htail (by positivity)) hpcard
  have hbad : (bad.card : ℚ) < (N : ℚ) := by
    calc
      (bad.card : ℚ) ≤ ∑ k ∈ range K, ((badAt k).card : ℚ) := by
        exact_mod_cast (show bad.card ≤ ∑ k ∈ range K, (badAt k).card from card_biUnion_le)
      _ ≤ ∑ _k ∈ range K, ((N : ℚ) * tailBound + (Pmax : ℚ)) :=
        sum_le_sum (fun k _ => hpoint k)
      _ = (K : ℚ) * ((N : ℚ) * tailBound + (Pmax : ℚ)) := by simp [nsmul_eq_mul] <;> ring
      _ < (N : ℚ) := hbudget
  have hex : ∃ t ∈ range N, t ∉ bad := by
    by_contra! hh
    have h := card_le_card (show range N ⊆ bad from hh)
    rw [card_range] at h
    exact (not_le_of_gt hbad) (by exact_mod_cast h)
  obtain ⟨t, ht, htgood⟩ := hex
  have htN := mem_range.mp ht
  refine ⟨t, htN, ?_⟩
  intro k hk
  have hK : k < K := (Nat.pow_lt_pow_iff_right (by decide : 2 ≤ (2 : ℕ))).mp
    (hk.trans (hcut t htN))
  intro a ha
  rw [Nat.isUnit_iff]
  by_contra hne
  have hp : a.minFac.Prime := Nat.minFac_prime hne
  have hdvd : a.minFac^2 ∣ m t - 2^k :=
    (pow_dvd_pow_of_dvd (Nat.minFac_dvd a) 2).trans (by simpa [pow_two] using ha)
  have hpB : B < a.minFac := by
    by_contra! hle
    exact (hsmall t htN a.minFac hp hle k hk) hdvd
  have hpM : a.minFac < Pmax := by
    by_contra! hle
    have hpLe : a.minFac ^ 2 ≤ m t - 2^k := Nat.le_of_dvd (by omega) hdvd
    have htwo : 2^K ≤ a.minFac^2 := calc
      _ = Pmax^2 := by rw [pow_two, hpCut]
      _ ≤ _ := Nat.pow_le_pow_left hle 2
    exact (not_le_of_gt (hcut t htN)) (htwo.trans (hpLe.trans (Nat.sub_le _ _)))
  exact htgood (mem_biUnion.mpr ⟨k, mem_range.mpr hK,
    mem_biUnion.mpr ⟨a.minFac, mem_filter.mpr ⟨mem_range.mpr hpM, hpB, hp⟩,
        mem_filter.mpr ⟨ht, hk, hdvd⟩⟩⟩)

end OMA.S_oeis_a091155


namespace OMA.S_oeis_a091155

private theorem natLtTwoPower (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem squarefreeBudget (h B : ℕ) (hh : 256 ≤ h) (hB : 6 ≤ B) :
    ((16 * B : ℕ) : ℚ) * ((progN B : ℚ) * (8 / ((h : ℚ) * (B : ℚ))) +
        ((2 ^ (8 * B) : ℕ) : ℚ)) < (progN B : ℚ) := by
  have hhq : (256 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
  have hpos : (0 : ℚ) < h := by linarith
  have hBq : (0 : ℚ) < B := by exact_mod_cast (show 0 < B by omega)
  have hcoef : (128 : ℚ) / (h : ℚ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hpos).2
    linarith
  have hfirst : ((16 * B : ℕ) : ℚ) * ((progN B : ℚ) * (8 / ((h : ℚ) * (B : ℚ)))) ≤
      (progN B : ℚ) / 2 := by
    calc
      _ = (128 / (h : ℚ)) * (progN B : ℚ) := by
        push_cast
        field_simp [ne_of_gt hpos, ne_of_gt hBq] <;> ring
      _ ≤ (1 / 2) * (progN B : ℚ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (progN B : ℚ) / 2 := by ring
  have hBexp : 64 * B ≤ 2 ^ (2 * B) := by
    calc
      64 * B ≤ 64 * (2 ^ B) := Nat.mul_le_mul_left 64 (natLtTwoPower B).le
      _ = 2 ^ (6 + B) := by norm_num [pow_add]
      _ ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have herrN : 4 * ((16 * B) * (2 ^ (8 * B))) ≤ progN B := by
    calc
      4 * ((16 * B) * (2 ^ (8 * B))) = (64 * B) * (2 ^ (8 * B)) := by ring
      _ ≤ (2 ^ (2 * B)) * (2 ^ (8 * B)) := Nat.mul_le_mul_right _ hBexp
      _ = progN B := by rw [← pow_add]; congr 1; omega
  have herr : (4 : ℚ) * (((16 * B : ℕ) : ℚ) * ((2 ^ (8 * B) : ℕ) : ℚ)) ≤
      (progN B : ℚ) := by exact_mod_cast herrN
  have hnq : (0 : ℚ) < progN B := by exact_mod_cast progN_pos B
  rw [mul_add]
  linarith

private theorem squarefreeAbove (A : ℕ) : ∃ m, A < m ∧ IsGood m := by
  obtain ⟨h, hh, hA⟩ : ∃ h : ℕ, 256 ≤ h ∧ A < h := ⟨A+256, by omega, by omega⟩
  let B := 2 ^ h
  let K := 16 * B
  let Pmax := 2 ^ (8 * B)
  have htB : h < B := natLtTwoPower h
  have hB : 6 ≤ B := by omega
  have h2B : 2 ≤ B := by omega
  have hBq : (B : ℚ) = (2 : ℚ)^h := by
    change ((2 ^ h : ℕ) : ℚ) = _
    norm_num
  have hpCut : Pmax * Pmax = 2^K := by
    dsimp [Pmax, K]
    rw [← pow_add]
    congr 1
    omega
  have hcount : ∀ p, p.Prime → B < p → ∀ k,
      (((Finset.range (progN B)).filter
        (fun t => 2^k < progM B t ∧ p^2 ∣ progM B t - 2^k)).card : ℚ) ≤
          (progN B : ℚ) / (p : ℚ)^2 + 1 := by
    intro p hp hpB k
    have hf : (Finset.range (progN B)).filter
        (fun t => 2^k < progM B t ∧ p^2 ∣ progM B t - 2^k) =
        (Finset.range (progN B)).filter
          (fun t => 2^k < (4*progZ B) * t + progM B 0 ∧
            p^2 ∣ (4*progZ B) * t + progM B 0 - 2^k) := by
      apply Finset.filter_congr
      intro t _
      rw [progM_affine B t]
    rw [hf]
    exact squarefreeAPCountRat (4 * progZ B) (progM B 0) (2 ^ k) (progN B) p hp.pos
      (prog_step_coprime h2B hp hpB)
  have htail :
      ∑ p ∈ (Finset.range Pmax).filter (fun p => B < p ∧ p.Prime), (1 : ℚ)/(p : ℚ)^2
        ≤ 8 / ((h : ℚ)*(B : ℚ)) := by
    rw [hBq]
    apply A091155PrimeTail.tailBound h (by omega)
    intro p hp
    obtain ⟨hpB, hp⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨hp, hpB⟩
  obtain ⟨t, ht, htgood⟩ := squarefreeSieveChoice (progM B) B K Pmax (progN B)
    (8 / ((h : ℚ)*(B : ℚ)))
    (fun t _ p hp hpB k hk => prog_small_not_dvd h2B hp hpB hk)
    (fun _ ht => progM_lt h2B ht) hpCut hcount htail
    (squarefreeBudget h B hh hB)
  have hN : 10*B < progN B := natLtTwoPower _
  have hM : progN B ≤ progM B t := progM_ge h2B
  have hM' : A < progM B t := by omega
  exact ⟨progM B t, hM', ⟨by omega, htgood⟩⟩

end OMA.S_oeis_a091155

theorem OMA.solution : type_of% @OMA.S_oeis_a091155.main := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨A, hA⟩
  obtain ⟨m, hAm, hm⟩ := OMA.S_oeis_a091155.squarefreeAbove A
  exact (not_le_of_gt hAm) (hA hm)
