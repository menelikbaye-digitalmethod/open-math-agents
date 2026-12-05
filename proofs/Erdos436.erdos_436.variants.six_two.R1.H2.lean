import OMAReductions.R_Erdos436_erdos_436_variants_six_two_R1

-- Step Erdos436.erdos_436.variants.six_two.R1.H2: hypothesis H2 of reduction Erdos436.erdos_436.variants.six_two.R1
-- Credit: @Albin0903
-- H2 := ∀ B : ℕ, ∃ p > B, p.Prime ∧ 202124 ≤ r 6 2 p

-- Lower-bound reduction and finite certificate by Hiphex.
-- Realization of the sextic characters by Marcus Buffett (PR 4559).

/-!
Equation (13) in D. H. Lehmer, Emma Lehmer and W. H. Mills,
Pairs of consecutive power residues (1963), https://doi.org/10.4153/CJM-1963-020-4,
gives the prime labels for the lower bound. The finite check excludes earlier
pairs with two zero scores. W. H. Mills, Characters with preassigned values,
Theorem 3, https://doi.org/10.4153/CJM-1963-019-3, realizes the labels at
arbitrarily large primes. This applies without restrictions for sextic
characters because 6 is twice a prime congruent to 3 modulo 4.
-/

namespace OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1

/-- The labels in equation (13) give no consecutive zero scores before 202124. -/
def H1 : Prop :=
  let f (q : ℕ) : ZMod 6 := if q ∈ ([3, 43, 61] : List ℕ) then 0 else
    if q ∈ ([71, 101, 331, 733, 1423, 4877, 5413, 6043] : List ℕ) then 4 else 5
  ∀ n : ℕ, 1 ≤ n → n < 202124 →
    (n.primeFactorsList.map f).sum ≠ 0 ∨ ((n + 1).primeFactorsList.map f).sum ≠ 0

/-- Arbitrarily large primes simultaneously realize the prescribed labels. -/
def H2 : Prop :=
  let f (q : ℕ) : ZMod 6 := if q ∈ ([3, 43, 61] : List ℕ) then 0 else
    if q ∈ ([71, 101, 331, 733, 1423, 4877, 5413, 6043] : List ℕ) then 4 else 5
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 202124 →
    (Erdos436.IsPowerResidue 6 p n ↔ (n.primeFactorsList.map f).sum = 0)

theorem main : H1 → H2 → OMA.R_Erdos436_erdos_436_variants_six_two_R1.H2 := by
  intro obstruction realization B
  obtain ⟨p, hpB, hp, hres⟩ := realization B
  refine ⟨p, hpB, hp, ?_⟩
  apply le_iInf₂
  rintro n ⟨hn, hr⟩
  have hn' : 202124 ≤ n := by
    by_contra! hlt
    have hz := (hres n hn hlt.le).1 (by simpa only [Nat.add_zero] using hr 0 (by decide))
    have hz' := (hres (n + 1) (by omega) (by omega)).1 (hr 1 (by decide))
    exact (obstruction n hn hlt).elim (fun h => h hz) (fun h => h hz')
  exact_mod_cast hn'

end OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1

namespace OMA.LeafR1H2R1H1

/-!
We only need to examine odd zero scores, since every consecutive pair has
one odd member. A size bound leaves 19 possible prime factors, and the
reflected search visits all their sorted products up to the cutoff.
The labels are from equation (13) of Lehmer, Lehmer and Mills,
https://doi.org/10.4153/CJM-1963-020-4.
The odd-factor search adapts Marcus Buffett's seventh-power lower certificate
(#3368).
-/

namespace SexticLower436

/-- Negatives of the labels in equation (13), represented by natural numbers. -/
private def mark (p : ℕ) : ℕ :=
  if p ∈ ([3, 43, 61] : List ℕ) then 0 else
    if p ∈ ([71, 101, 331, 733, 1423, 4877, 5413, 6043] : List ℕ) then 2 else 1

private def score (s : List ℕ) : ℕ := (s.map mark).sum

private theorem mark_le_two (p : ℕ) : mark p ≤ 2 := by unfold mark; split_ifs <;> decide

private theorem cost (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) : 5 ^ mark p ≤ p := by
  by_cases h : p < 25
  · have tab : ∀ i : Fin 25, i.val.Prime → i.val ≠ 2 → 5 ^ mark i.val ≤ i.val := by
      decide +kernel
    exact tab ⟨p, h⟩ hp hne
  · exact (Nat.pow_le_pow_right (by decide) (mark_le_two p)).trans (by omega)

private theorem prod_lb (b : ℕ) (v : ℕ → ℕ) (s : List ℕ)
    (h : ∀ p ∈ s, b ^ v p ≤ p) : b ^ (s.map v).sum ≤ s.prod := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private def candidates : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71, 101]

/-- Every odd prime costs at least `5 ^ mark p`. If a positive-label prime
occurs in a zero-score factorization, the remaining score is at least
`6 - mark p`, which bounds the possible prime factors. -/
private theorem candidate_of_mem {n p : ℕ} (hn : 0 < n) (hN : n ≤ 202124) (ho : Odd n)
    (hz : score n.primeFactorsList % 6 = 0) (hp : p ∈ n.primeFactorsList) :
    p ∈ candidates := by
  by_cases hzero : p ∈ ([3, 43, 61] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzero
    rcases hzero with rfl | rfl | rfl <;> decide
  · have hpos : 0 < mark p := by
      simp only [mark, if_neg hzero]
      split <;> decide
    have hOddPrime {q : ℕ} (hq : q ∈ n.primeFactorsList) : q ≠ 2 :=
      fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactorsList hq)
    let tail := n.primeFactorsList.erase p
    have perm : n.primeFactorsList.Perm (p :: tail) := List.perm_cons_erase hp
    have hscore : score n.primeFactorsList = mark p + score tail := by
      simpa [score] using (perm.map mark).sum_eq
    have hprod : n = p * tail.prod := by
      simpa [Nat.prod_primeFactorsList hn.ne'] using perm.prod_eq
    have htail : 5 ^ score tail ≤ tail.prod :=
      prod_lb 5 mark tail fun q hq => cost q
        (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_erase hq))
        (hOddPrime (List.mem_of_mem_erase hq))
    have hneed : 6 - mark p ≤ score tail := by omega
    have hbudget : p * 5 ^ (6 - mark p) ≤ 202124 := by
      calc
        _ ≤ p * tail.prod := Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right (by decide) hneed).trans htail)
        _ = n := hprod.symm
        _ ≤ _ := hN
    have hpow : 625 ≤ 5 ^ (6 - mark p) :=
      Nat.pow_le_pow_right (by decide : 0 < 5) (show 4 ≤ 6 - mark p by
        have := mark_le_two p
        omega)
    have hsmall : p < 324 := by
      have h := (Nat.mul_le_mul_left p hpow).trans hbudget
      omega
    have tab : ∀ i : Fin 324, i.val.Prime → i.val ≠ 2 →
        i.val * 5 ^ (6 - mark i.val) ≤ 202124 → i.val ∈ candidates := by decide +kernel
    exact tab ⟨p, hsmall⟩ (Nat.prime_of_mem_primeFactorsList hp) (hOddPrime hp) hbudget

private def nonzeroScore (n : ℕ) : Bool := score n.primeFactorsList % 6 != 0

private def neighbors (x w : ℕ) : Bool :=
  (w % 6 != 0) ||
    ((decide (x ≤ 1) || nonzeroScore (x - 1)) &&
      (decide (202124 ≤ x) || nonzeroScore (x + 1)))

/-- Enumerate sorted candidate prime factors, truncating branches at the cutoff. -/
private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, w, _ => neighbors x w
  | k + 1, x, w, low =>
    neighbors x w && candidates.all fun p =>
      if low ≤ p ∧ x * p ≤ 202124 then check k (x * p) (w + mark p) p else true

private theorem check_sound (k x w low : ℕ) (s : List ℕ) (hcheck : check k x w low = true)
    (hlen : s.length ≤ k) (hmem : ∀ p ∈ s, p ∈ candidates)
    (hlow : ∀ p ∈ s, low ≤ p) (hsort : s.Pairwise (· ≤ ·))
    (hpos : ∀ p ∈ s, 0 < p) (hN : x * s.prod ≤ 202124) :
    neighbors (x * s.prod) (w + score s) = true := by
  induction k generalizing x w low s with
  | zero =>
    have hs : s = [] := List.length_eq_zero_iff.1 (by omega)
    simpa [hs, score, check] using hcheck
  | succ k ih =>
    obtain ⟨hhere, hall⟩ := Bool.and_eq_true_iff.1 hcheck
    cases s with
    | nil => simpa [score] using hhere
    | cons p ps =>
      have hN' : (x * p) * ps.prod ≤ 202124 := by simpa [Nat.mul_assoc] using hN
      have hbound : x * p ≤ 202124 :=
        (Nat.le_mul_of_pos_right _ (List.prod_pos fun q hq => hpos q (by simp [hq]))).trans hN'
      have hrecur := List.all_eq_true.1 hall p (hmem p (by simp))
      rw [if_pos ⟨hlow p (by simp), hbound⟩] at hrecur
      have hsorted := List.pairwise_cons.1 hsort
      have hlen' : ps.length ≤ k := by simp at hlen; omega
      have h := ih (x * p) (w + mark p) p ps hrecur hlen'
        (fun q hq => hmem q (by simp [hq])) hsorted.1 hsorted.2
        (fun q hq => hpos q (by simp [hq])) hN'
      simpa [score, Nat.mul_assoc, Nat.add_assoc] using h

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem checked : check 11 1 0 0 = true := by decide +kernel

private theorem odd_neighbors (n : ℕ) (hn : 0 < n) (hN : n ≤ 202124) (ho : Odd n)
    (hz : score n.primeFactorsList % 6 = 0) :
    (n ≤ 1 ∨ nonzeroScore (n - 1) = true) ∧
      (202124 ≤ n ∨ nonzeroScore (n + 1) = true) := by
  let s := n.primeFactorsList
  have hs : s.prod = n := Nat.prod_primeFactorsList hn.ne'
  have hprime {p : ℕ} (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  have h3 {p : ℕ} (hp : p ∈ s) : 3 ≤ p := by
    have h2 := (hprime hp).two_le
    have hne : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactorsList hp)
    omega
  have hpows : 3 ^ s.length ≤ s.prod := by
    simpa [List.map_const', List.sum_replicate, smul_eq_mul] using
      prod_lb 3 (fun _ => 1) s (fun p hp => by simpa using h3 hp)
  have hlen : s.length ≤ 11 := by
    by_contra! h
    have := (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans (hpows.trans (hs ▸ hN))
    norm_num at this
  have h := check_sound 11 1 0 0 s checked hlen
    (fun p hp => candidate_of_mem hn hN ho hz hp) (fun _ _ => Nat.zero_le _)
    (Nat.primeFactorsList_sorted n).pairwise
    (fun p hp => (hprime hp).pos) (by simpa [hs] using hN)
  simpa [neighbors, hs, s, hz] using h

private theorem no_earlier_pair (n : ℕ) (hn : 1 ≤ n) (hN : n < 202124)
    (hz : score n.primeFactorsList % 6 = 0)
    (hz' : score (n + 1).primeFactorsList % 6 = 0) : False := by
  by_cases ho : Odd n
  · have h := (odd_neighbors n hn hN.le ho hz).2
    simp [nonzeroScore, hz', Nat.not_le_of_gt hN] at h
  · have h := (odd_neighbors (n + 1) (by omega) (by omega)
        (Nat.odd_add_one.mpr ho) hz').1
    simp [nonzeroScore, hz] at h
    omega

private theorem score_zero_of_mod_cast_zero (f : ℕ → ZMod 6)
    (hf : ∀ p, f p = -(mark p : ZMod 6)) (n : ℕ)
    (hz : (n.primeFactorsList.map f).sum = 0) :
    score n.primeFactorsList % 6 = 0 := by
  have hsum (s : List ℕ) : (s.map f).sum = -((score s : ℕ) : ZMod 6) := by
    induction s with
    | nil => simp [score]
    | cons p ps ih => simp [score, hf, ih, add_comm]
  rw [hsum, neg_eq_zero, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hz
  exact hz

end SexticLower436

theorem solve : OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1.H1 := by
  intro n hn hlt
  by_contra! h
  let f (q : ℕ) : ZMod 6 := if q ∈ ([3, 43, 61] : List ℕ) then 0 else
    if q ∈ ([71, 101, 331, 733, 1423, 4877, 5413, 6043] : List ℕ) then 4 else 5
  have hf (q : ℕ) : f q = -(SexticLower436.mark q : ZMod 6) := by
    simp only [f, SexticLower436.mark]
    split_ifs <;> decide
  exact SexticLower436.no_earlier_pair n hn hlt
    (SexticLower436.score_zero_of_mod_cast_zero f hf n h.1)
    (SexticLower436.score_zero_of_mod_cast_zero f hf (n + 1) h.2)
end OMA.LeafR1H2R1H1

namespace OMA.LeafR1H2R1H2

/-! Prime-ideal Dirichlet sums from the Dedekind zeta pole and Euler product.
Adapted from Chris Birkbeck, Riccardo Brasca and the contributors to
CBirkbeck/chebotarev-density, revision
a00054a0e6bbc394b0e81de750db0cd2efc8bd88, under Apache-2.0.
The Euler product originally comes from flt-regular-bernoulli.
The comparison of rational reduction counts is independent of that source. -/
noncomputable section

open Filter Topology

theorem tendsto_log_one_div_sub_one_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 1).tendsto' 1 0 (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Set.mem_Ioi] at hs ⊢
        linarith)
  simpa only [one_div] using! h1.inv_tendsto_nhdsGT_zero

end
noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev NonzeroIdeal : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def idealNormMultiplicity (n : ℕ) : ℕ :=
  Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero : idealNormMultiplicity L 0 = 0 := by
  unfold idealNormMultiplicity
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold idealNormMultiplicity
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (idealNormMultiplicity L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s =
      fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [idealNormMultiplicity_zero]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)).norm

private noncomputable def insertPiEquiv {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma finsetGeometricProd_summable_and_hasSum {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = idealNormMultiplicity L n • g n :=
  (tsum_congr fun y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

theorem hasSum_nonzeroIdeal_absNorm_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : NonzeroIdeal L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def primeFactorsOf (𝔞 : NonzeroIdeal L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem mem_primeFactorsOf (𝔞 : NonzeroIdeal L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

omit [NumberField L] in

private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

private theorem weighted_prod_eulerFactor_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem weighted_eulerProduct_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_eq_tprod_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

end NumberFieldEulerProduct

end Chebotarev
end
noncomputable section

open Filter NumberField Topology Set

namespace Chebotarev

variable {K : Type*} [Field K] [NumberField K] {S : Set (Ideal (𝓞 K))} {δ : ℝ}

def primeIdealZetaSum (S : Set (Ideal (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)

theorem primeIdealZetaSum_def (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum S s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := rfl

private theorem summable_nonzeroIdeal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s)) :=
  ((hasSum_nonzeroIdeal_absNorm_cpow K (s := (s : ℂ)) (by simpa using hs)).summable.norm).congr
    fun I ↦ (Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)) _).trans <| by
      rw [Complex.neg_re, Complex.ofReal_re]

theorem summable_prime_absNorm_rpow (S : Set (Ideal (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) := by
  have hi : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.2.2⟩ : NonzeroIdeal K)) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  exact ((summable_nonzeroIdeal_absNorm_rpow hs).comp_injective hi).congr fun _ ↦ rfl

theorem primeIdealZetaSum_union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T) {s : ℝ}
    (hs : 1 < s) :
    primeIdealZetaSum (S ∪ T) s = primeIdealZetaSum S s + primeIdealZetaSum T s := by
  let eS : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S} :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inl 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩, 𝔭.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S}ᶜ :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inr 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩,
        fun h ↦ hDisj.le_bot ⟨h, 𝔭.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1.resolve_left x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← (summable_prime_absNorm_rpow (S ∪ T) hs).tsum_subtype_add_tsum_subtype_compl
      {x | (x.1 : Ideal (𝓞 K)) ∈ S},
    ← eS.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)),
    ← eT.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

variable (K)

private theorem summable_prime2_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs).comp_injective
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).injective).congr
    fun _ ↦ rfl

private theorem two_le_absNorm_of_prime {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) :=
  have : (2 : ℕ) ≤ Ideal.absNorm 𝔭 := Nat.two_le_iff _ |>.2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 hne, mt Ideal.absNorm_eq_one_iff.1 hp.ne_top⟩
  mod_cast this

private theorem absNorm_rpow_neg_lt_one {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) {s : ℝ}
    (hs : 1 < s) : (Ideal.absNorm 𝔭 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (by have := two_le_absNorm_of_prime K hp hne; linarith) (by linarith)

private theorem primeIdealHigherTail_term_le {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) :
    (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s)) ≤
      2 * (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ)) := by
  set x : ℝ := (Ideal.absNorm 𝔭 : ℝ)
  have hx : (2 : ℝ) ≤ x := two_le_absNorm_of_prime K hp hne
  have hxs_half : x ^ (-s) ≤ 1 / 2 :=
    calc x ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hden_pos : (0 : ℝ) < 1 - x ^ (-s) := by linarith
  have hinv_le : (1 - x ^ (-s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith
  have hexp : x ^ (-(2 : ℝ) * s) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  rw [div_eq_mul_inv]
  calc x ^ (-(2 : ℝ) * s) * (1 - x ^ (-s))⁻¹
      ≤ x ^ (-(2 : ℝ)) * 2 := mul_le_mul hexp hinv_le (by positivity) (by positivity)
    _ = 2 * x ^ (-(2 : ℝ)) := by ring

theorem primeIdealZetaHigherTail_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤ C := by
  refine ⟨2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  have hbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤
        2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := fun 𝔭 ↦
    primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs
  have hnonneg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (by have := absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs; linarith)
  have hsummable_rhs : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ))) :=
    (summable_prime2_absNorm_rpow K one_lt_two).mul_left 2
  calc ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
      ≤ ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) :=
        (Summable.of_nonneg_of_le hnonneg hbound hsummable_rhs).tsum_le_tsum hbound hsummable_rhs
    _ = 2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := tsum_mul_left

private theorem primeIdealZetaSum_univ_eq_tsum_prime2 (s : ℝ) :
    primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := by
  rw [primeIdealZetaSum_def, ← (Equiv.subtypeEquivRight fun 𝔭 ↦
    ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).tsum_eq
    fun 𝔭 ↦ (Ideal.absNorm (𝔭.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)]
  rfl

private theorem one_sub_absNorm_rpow_pos {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) : (0 : ℝ) < 1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s) := by
  have := absNorm_rpow_neg_lt_one K hp hne hs
  linarith

private theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ - Real.log (1 - x) - x ∧ - Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have hden : 0 < 1 - x := by linarith
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  refine ⟨by have := Real.log_le_sub_one_of_pos hden; linarith, ?_⟩
  have key := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add,
    div_one, abs_of_nonneg hx0, Nat.reduceAdd] at key
  linarith [(abs_le.mp key).1]

private theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  refine ((Real.summable_log_one_add_of_summable
    (summable_prime2_absNorm_rpow K hs).neg).neg).congr fun 𝔭 ↦ ?_
  rw [sub_eq_add_neg]

private theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K (s : ℂ)).re =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ with hg
  have hgpos : ∀ 𝔭, 0 < g 𝔭 :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs)
  have hlogsum : Summable (fun 𝔭 ↦ Real.log (g 𝔭)) := by
    refine (summable_neg_log_one_sub_absNorm_rpow K hs).congr (fun 𝔭 ↦ ?_)
    rw [hg, Real.log_inv]
  have hCprod : HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹)
      ((Real.exp (∑' 𝔭, Real.log (g 𝔭)) : ℝ) : ℂ) := by
    refine ((Real.hasProd_of_hasSum_log hgpos hlogsum.hasSum).map Complex.ofRealHom
      Complex.continuous_ofReal).congr_fun fun 𝔭 ↦ ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, hg]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) by positivity)]
    ring
  have hre : (dedekindZeta K (s : ℂ)).re = Real.exp (∑' 𝔭, Real.log (g 𝔭)) := by
    rw [dedekindZeta_eq_tprod_primeIdeal K (by simpa using hs), hCprod.tprod_eq,
      Complex.ofReal_re]
  rw [hre, Real.log_exp]
  exact tsum_congr fun 𝔭 ↦ by rw [hg, Real.log_inv]

private theorem abs_tsum_neg_log_one_sub_sub_rpow_le :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
          - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))| ≤ C := by
  obtain ⟨C, hC⟩ := primeIdealZetaHigherTail_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_tail hs1
  simp only [mem_Ioi] at hs1
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
  set h : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) with hh
  have hxbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 := fun 𝔭 ↦ absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs1
  have hxnn : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ Real.rpow_nonneg (by positivity) _
  have hfnn : ∀ 𝔭, 0 ≤ f 𝔭 := fun 𝔭 ↦ (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).1
  have hfle : ∀ 𝔭, f 𝔭 ≤ h 𝔭 := fun 𝔭 ↦ by
    refine (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).2.trans_eq ?_
    rw [hh]
    congr 1
    rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsummh : Summable h := by
    have hnn : ∀ 𝔭, 0 ≤ h 𝔭 := fun 𝔭 ↦ by
      rw [hh]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs1).le
    refine Summable.of_nonneg_of_le hnn (fun 𝔭 ↦ primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs1)
      ((summable_prime2_absNorm_rpow K one_lt_two).mul_left 2)
  have hsummf : Summable f := Summable.of_nonneg_of_le hfnn hfle hsummh
  rw [abs_of_nonneg (tsum_nonneg hfnn)]
  calc ∑' 𝔭, f 𝔭 ≤ ∑' 𝔭, h 𝔭 := hsummf.tsum_le_tsum hfle hsummh
    _ ≤ C := hs_tail

theorem logDedekindZeta_sub_primeIdealZetaSum_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), |Real.log (dedekindZeta K (s : ℂ)).re
      - primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s| ≤ C := by
  obtain ⟨C, hC⟩ := abs_tsum_neg_log_one_sub_sub_rpow_le K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_bound hs1
  simp only [mem_Ioi] at hs1
  rwa [log_dedekindZeta_re_eq_tsum_neg_log_one_sub K hs1,
    primeIdealZetaSum_univ_eq_tsum_prime2 K s,
    ← (summable_neg_log_one_sub_absNorm_rpow K hs1).tsum_sub
      (summable_prime2_absNorm_rpow K hs1)]

theorem logDedekindZeta_sub_log_inv_sub_one_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K (s : ℂ)).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K
  have hrpos : 0 < r := dedekindZeta_residue_pos K
  have hF : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 r) := by
    refine ((Complex.continuous_re.tendsto _).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr fun s ↦ ?_
    rw [Function.comp_apply, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      (s - 1) * (dedekindZeta K (s : ℂ)).re ∈ Ioo (r / 2) (2 * r) :=
    hF.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with s hF_s hs1
  simp only [mem_Ioi] at hs1
  have hsm1 : (0 : ℝ) < s - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hF_s
  have hFpos : (0 : ℝ) < (s - 1) * (dedekindZeta K (s : ℂ)).re := by linarith
  have hζpos : (0 : ℝ) < (dedekindZeta K (s : ℂ)).re := (mul_pos_iff_of_pos_left hsm1).mp hFpos
  rw [one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul hζpos.ne' hsm1.ne', mul_comm]
  exact abs_le_max_abs_abs (Real.log_lt_log (by linarith) hlo).le (Real.log_lt_log hFpos hhi).le

theorem log_minus_bounded_le_primeIdealZetaSum :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.log (1 / (s - 1)) - C
        ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

theorem primeIdealZetaSum_le_log_plus_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

end Chebotarev
end

section
open NumberField Filter Set
open scoped Topology
namespace WeakDensity436
noncomputable section

abbrev Fibr (K : Type) [Field K] [NumberField K] (p : ℕ) :=
  {I : Ideal (𝓞 K) // I.absNorm=p}

lemma count_homs (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    Nat.card (𝓞 K →+* ZMod p)=Nat.card (Fibr K p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have sur (f : 𝓞 K →+* ZMod p) : Function.Surjective f := fun x => ⟨(x.val:ℕ),by simp⟩
  let g (f : 𝓞 K →+* ZMod p) : Fibr K p :=
    ⟨RingHom.ker f, (Nat.card_congr (f.quotientKerEquivOfSurjective (sur f)).toEquiv).trans (by simp [Nat.card_eq_fintype_card])⟩
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro f h eq
    have e : RingHom.ker f=RingHom.ker h := congrArg Subtype.val eq
    ext x
    have d : x-((f x).val:ℕ) ∈ RingHom.ker f := by change f _=0; simp
    rw [e] at d
    change h _=0 at d
    simpa using (sub_eq_zero.mp (by simpa only [map_sub,map_natCast,ZMod.natCast_zmod_val] using d)).symm
  · rintro ⟨I,hi⟩
    letI := (Ideal.absNorm_ne_zero_iff I).mp (hi ▸ hp.ne_zero)
    letI := Fintype.ofFinite (𝓞 K ⧸ I)
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp (by rw [←Nat.card_eq_fintype_card]; exact hi)
    refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I),Subtype.ext ?_⟩
    ext x
    change e.symm (Ideal.Quotient.mk I x)=0 ↔ x∈I
    rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

abbrev Targets (K : Type) [Field K] [NumberField K] (B : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | B < I.absNorm ∧ I.absNorm.Prime}

lemma project {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (h : I.IsPrime) (nz : I ≠ ⊥) :
    (I.under ℤ).absNorm.Prime ∧ (I.under ℤ).absNorm ^ I.inertiaDeg ℤ = I.absNorm := by
  letI := h
  letI : NeZero I := ⟨nz⟩
  exact ⟨Nat.absNorm_under_prime I,Ideal.absNorm_pow_inertiaDeg (I.under ℤ) I⟩

lemma fiber_bound {K : Type} [Field K] [NumberField K] (S : Set (Ideal (𝓞 K))) (q : Nat.Primes) :
    let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
    let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
    Finite (g ⁻¹' {q} : Set A) ∧ Nat.card (g ⁻¹' {q} : Set A) ≤ Module.finrank ℚ K := by
  classical
  dsimp only
  let T := Ideal.span ({(q.val:ℤ)} : Set ℤ)
  have tn : T≠⊥ := by simp [T,q.property.ne_zero]
  letI : T.IsMaximal := ((Ideal.span_singleton_prime (by exact_mod_cast q.property.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp q.property)).isMaximal tn
  let U := IsDedekindDomain.primesOverFinset T (𝓞 K)
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let j (x : (g ⁻¹' {q} : Set A)) : U := ⟨x.1.1, by
    apply (IsDedekindDomain.mem_primesOverFinset_iff tn _).mpr
    refine ⟨x.1.2.2.1,?_⟩
    have eq : (x.1.1.under ℤ).absNorm = q.val := congrArg Subtype.val (show g x.1=q from x.2)
    rw [Ideal.liesOver_iff,← Int.ideal_span_absNorm_eq_self (x.1.1.under ℤ),eq]⟩
  have ji : Function.Injective j := fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun v:U => (v:Ideal (𝓞 K))) eq))
  refine ⟨Finite.of_injective j ji,(Nat.card_le_card_of_injective j ji).trans ?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,U] using
    Ideal.card_primesOverFinset_le_finrank (S := 𝓞 K) (K := ℚ) (L := K) tn

end
end WeakDensity436
namespace Chebotarev
open Set
open scoped ENNReal
theorem tsum_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (f : γ → ℝ≥0∞) (d : ℕ)
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, f (g b) ≤ (d : ℝ≥0∞) * ∑' y, f y := by
  rw [← ENNReal.tsum_fiberwise (fun b ↦ f (g b)) g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun y ↦ ?_)
  rw [tsum_congr (fun b : (g ⁻¹' {y} : Set β) ↦ by rw [b.2])]
  haveI := hfin y
  letI := Fintype.ofFinite (g ⁻¹' {y} : Set β)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  gcongr
  exact_mod_cast hfib y

/-- **Fibre-counting bound for real-valued sums.** The `ℝ`-valued companion of
`tsum_comp_le_card_fibre_mul`: for nonnegative summable `FA, FK` with `FA b ≤ FK (g b)` and every
fibre `g ⁻¹' {y}` finite of size `≤ d`, the sum `Σ_b FA b` is at most `d · Σ_y FK y`. -/
theorem tsum_real_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (FA : β → ℝ)
    (FK : γ → ℝ) (d : ℕ) (hsummA : Summable FA) (hsummK : Summable FK) (hnonnegA : ∀ b, 0 ≤ FA b)
    (hnonnegK : ∀ y, 0 ≤ FK y) (hterm : ∀ b, FA b ≤ FK (g b))
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, FA b ≤ (d : ℝ) * ∑' y, FK y := by
  have hchain : ∑' b, ENNReal.ofReal (FA b)
      ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
    calc ∑' b, ENNReal.ofReal (FA b) ≤ ∑' b, ENNReal.ofReal (FK (g b)) :=
          ENNReal.tsum_le_tsum fun b ↦ ENNReal.ofReal_le_ofReal (hterm b)
      _ ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
          tsum_comp_le_card_fibre_mul g (ENNReal.ofReal <| FK ·) d hfin hfib
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonnegA hsummA,
    ← ENNReal.ofReal_tsum_of_nonneg hnonnegK hsummK] at hchain
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonnegA),
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg hnonnegK)),
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hchain
end Chebotarev
open NumberField Filter Set Chebotarev
open scoped Topology
namespace WeakDensity436
noncomputable section

lemma high_tail (K : Type) [Field K] [NumberField K] (B : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 1<s → primeIdealZetaSum (Targets K B)ᶜ s ≤ C := by
  classical
  let S := (Targets K B)ᶜ
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I:A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let w (n:ℕ) : ℝ := (n:ℝ)^(-(2:ℝ))+(if n≤B then 1 else 0)
  have ws : Summable w := (Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ)< -1)).add (by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_Iic B).subset
    intro n hn
    by_contra h; exact hn (if_neg h))
  have wn (n:ℕ) : 0≤w n := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by split_ifs <;> norm_num)
  refine ⟨Module.finrank ℚ K * ∑' q:Nat.Primes, w q.val,fun s hs => ?_⟩
  apply Chebotarev.tsum_real_comp_le_card_fibre_mul g _ _ _
    (summable_prime_absNorm_rpow S hs) (ws.comp_injective Subtype.val_injective)
    (fun _ => by positivity) (fun q => wn q.val)
    _ (fun q => (fiber_bound S q).1) (fun q => (fiber_bound S q).2)
  intro I
  let J := I.val
  have primes := (g I).property
  have eq : (g I).val ^ J.inertiaDeg ℤ=J.absNorm := (project J I.2.2.1 I.2.2.2).2
  letI : J.IsPrime := I.2.2.1
  letI : J.LiesOver (J.under ℤ) := Ideal.over_under J
  have fpos := Ideal.inertiaDeg_pos J ℤ
  have lo : (1:ℝ)≤(g I).val := by exact_mod_cast primes.one_le
  have pn : 0 < (g I).val := primes.pos
  have normlo : (g I).val ≤ J.absNorm := by rw [←eq]; exact Nat.le_self_pow (by omega) _
  change (J.absNorm:ℝ)^(-s) ≤ w (g I).val
  by_cases small : (g I).val ≤ B
  · have o : (J.absNorm:ℝ)^(-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primes.one_le.trans normlo) (by linarith)
    dsimp [w]; rw [if_pos small]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (g I).val) (-(2:ℝ))]
  · have deg : 2≤J.inertiaDeg ℤ := by
      by_contra hh
      have e : J.inertiaDeg ℤ=1 := by omega
      rw [e,pow_one] at eq
      exact I.2.1 (show B<J.absNorm ∧ J.absNorm.Prime by rw [←eq]; exact ⟨by omega,primes⟩)
    dsimp only [w]; rw [if_neg small,add_zero,←eq,Nat.cast_pow,
      ←Real.rpow_natCast ((g I).val:ℝ) (J.inertiaDeg ℤ),←Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le lo
    have hh : (2:ℝ)≤J.inertiaDeg ℤ := by exact_mod_cast deg
    nlinarith [mul_le_mul hh hs.le (by norm_num) (by positivity : (0:ℝ)≤J.inertiaDeg ℤ)]

end
end WeakDensity436

end

namespace FixedOrder436
open NumberField

lemma finite_hom (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Finite (𝓞 K →+* ZMod p) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let f (g : 𝓞 K →+* ZMod p) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := g (b i)
  apply Finite.of_injective f
  intro g h eq
  have lin : g.toIntAlgHom.toLinearMap=h.toIntAlgHom.toLinearMap :=
    b.ext (fun i => congrFun eq i)
  ext x
  exact LinearMap.congr_fun lin x

lemma lift_mod (L : Type) [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L))
    (p : ℕ) [Fact p.Prime] (f : R →+* ZMod p) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (φ : 𝓞 L →+* F),
      ∀ r : R, φ r = ZMod.castHom (m := p) dvd_rfl F (f r) := by
  classical
  have sur : Function.Surjective f := fun x => ⟨(x.val:ℕ),by simp⟩
  letI := RingHom.ker_isMaximal_of_surjective f sur
  letI : Algebra.IsIntegral R (𝓞 L) := Algebra.IsIntegral.tower_top (R := ℤ)
  obtain ⟨Q,hQ,hQf⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) (RingHom.ker f)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R (𝓞 L))]; exact bot_le)
  let F := 𝓞 L ⧸ Q
  letI : Field F := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have ker (x : R) : φ x = 0 ↔ f x=0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ Q.comap (algebraMap R (𝓞 L)) ↔ _
    rw [hQf]; rfl
  have pz : (p:F)=0 := by simpa using (ker (p:R)).mpr (by simp)
  letI : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr pz
  refine ⟨F,inferInstance,inferInstance,φ,fun r => ?_⟩
  have diff := (ker (r-((f r).val:ℕ))).mpr (by simp)
  change φ ((r:𝓞 L)-((f r).val:ℕ))=0 at diff
  rw [map_sub,map_natCast,sub_eq_zero] at diff
  rw [diff]
  exact (by simpa only [ZMod.castHom_apply,ZMod.cast_eq_val])

lemma distinguish (L : Type) [Field L] [NumberField L] {x y : 𝓞 L} (h : x ≠ y) :
    ∃ B : ℕ, ∀ p > B, ∀ (F : Type) [Field F] [CharP F p] (φ : 𝓞 L →+* F), φ x ≠ φ y := by
  let I : Ideal (𝓞 L) := Ideal.span {x-y}
  have nz : I.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (by simpa [I,sub_eq_zero] using h)
  refine ⟨I.absNorm,fun p hp F _ _ φ eq => ?_⟩
  have le : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le,Set.singleton_subset_iff]; change φ (x-y)=0; simp [eq]
  have e := le I.absNorm_mem
  change φ (I.absNorm:𝓞 L)=0 at e
  rw [map_natCast,CharP.cast_eq_zero_iff F p] at e
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) e).not_gt hp

lemma descend_hom {S F : Type} [CommRing S] [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (g : S →+* F) (hg : ∀ x, (g x)^p=g x) :
    ∃ h : S →+* ZMod p, ∀ x, ZMod.castHom (m := p) dvd_rfl F (h x)=g x := by
  let j := ZMod.castHom (m := p) dvd_rfl F
  have mem (x : S) : g x ∈ j.range := by
    have hh := (Subfield.mem_bot_iff_pow_eq_self F p).mpr (hg x)
    rw [← ZMod.fieldRange_castHom_eq_bot p] at hh
    exact hh
  let e := RingEquiv.ofBijective j.rangeRestrict ⟨fun _ _ eq => j.injective (congrArg Subtype.val eq),j.rangeRestrict_surjective⟩
  let h := e.symm.toRingHom.comp (g.codRestrict j.range mem)
  refine ⟨h,fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ((g.codRestrict j.range mem) x))

end FixedOrder436

open NumberField
open scoped nonZeroDivisors
namespace OrderCompare

lemma restrictions {A C F : Type*} [CommRing A] [CommRing C] [Field F]
    (j : A →+* C) (hj : Function.Injective j) (s : A) (clear : ∀ x:C, ∃ y:A, j y = j s*x)
    (nz : ∀ f:A →+* F, f s ≠ 0) : Nonempty ((A →+* F) ≃ (C →+* F)) := by
  classical
  choose t ht using clear
  have one : t 1=s := hj (by rw [ht,mul_one])
  have zero : t 0=0 := hj (by rw [ht,mul_zero,map_zero])
  have add (x y : C) : t (x+y)=t x+t y := hj (by rw [map_add,ht,ht,ht,mul_add])
  have mul (x y:C) : t (x*y)*s=t x*t y := hj (by simp only [map_mul,ht]; ring)
  let res (g : C →+* F) := g.comp j
  refine ⟨(Equiv.ofBijective res ⟨?_,?_⟩).symm⟩
  · intro g h e
    have a (x:A) : g (j x)=h (j x) := DFunLike.congr_fun e x
    ext x
    apply mul_left_cancel₀ (nz (h.comp j))
    change h (j s)*g x=h (j s)*h x
    rw [←a s,←map_mul,←ht,a,ht,map_mul,a s]
  · intro f
    let g : C →+* F := {
      toFun := fun x => f (t x)/f s
      map_zero' := by simp [zero]
      map_one' := by simp [one,nz f]
      map_add' := fun x y => by rw [add,map_add,add_div]
      map_mul' := fun x y => by
        have eq := congrArg f (mul x y)
        simp only [map_mul] at eq
        field_simp [nz f]
        exact eq }
    refine ⟨g,?_⟩
    ext a
    have ta : t (j a)=s*a := hj (by rw [ht,map_mul])
    change f (t (j a))/f s=f a
    rw [ta,map_mul,mul_div_cancel_left₀ _ (nz f)]

lemma maximal_aux (L : Type) [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L))
    (E : Type) [Field E] [NumberField E] [Algebra R E] [IsFractionRing R E] :
    ∃ B : ℕ, ∀ p > B, p.Prime →
      Nonempty ((R →+* ZMod p) ≃ (𝓞 E →+* ZMod p)) := by
  classical
  haveI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
  let j : R →+* 𝓞 E := (algebraMap R E).codRestrict (integralClosure ℤ E)
    (fun x => IsIntegral.map_of_comp_eq (RingHom.id ℤ) (algebraMap R E) (Subsingleton.elim _ _) (Algebra.IsIntegral.isIntegral (R := ℤ) x))
  have hj : Function.Injective j := fun x y e => (IsFractionRing.injective R E) (congrArg (fun q:𝓞 E => (q:E)) e)
  let b := Module.Free.chooseBasis ℤ (𝓞 E)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ (fun i => ((b i):E))
  have finite_clear (x : 𝓞 E) : ∃ y : R, j y=j (s:R)*x := by
    choose d hd using hs
    refine ⟨∑ i, (b.repr x i : ℤ) • d i,?_⟩
    have hb (i) : j (d i) = j (s:R)*b i := RingOfIntegers.ext (by
      change (algebraMap R E) (d i) = (algebraMap R E) (s:R)*(b i:E)
      simpa only [Algebra.smul_def] using hd i)
    rw [map_sum]
    conv_rhs => rw [← b.sum_repr x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,hb,mul_smul_comm]
  have sn : ((s:R):𝓞 L) ≠ 0 := fun eq => (nonZeroDivisors.coe_ne_zero s) (Subtype.ext eq)
  obtain ⟨B,hB⟩ := FixedOrder436.distinguish L (x := ((s:R):𝓞 L)) (y := 0) sn
  refine ⟨B,fun p hP hp => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  apply restrictions j hj s finite_clear
  intro f hf
  obtain ⟨F,_,_,φ,hφ⟩ := FixedOrder436.lift_mod L R p f
  apply hB p hP F φ
  rw [map_zero,hφ (s:R),hf,map_zero]

lemma maximal (L : Type) [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (B : ℕ), ∀ p > B, p.Prime →
      Nonempty ((R →+* ZMod p) ≃ (𝓞 E →+* ZMod p)) := by
  classical
  let E := FractionRing R
  let h : R →+* L := (algebraMap (𝓞 L) L).comp R.val.toRingHom
  have hi : Function.Injective h := (FaithfulSMul.algebraMap_injective (𝓞 L) L).comp Subtype.val_injective
  let u : E →+* L := IsFractionRing.lift hi
  letI : CharZero E := CharZero.of_addMonoidHom (algebraMap R E).toAddMonoidHom ((algebraMap R E).map_one) (IsFractionRing.injective R E)
  letI : FiniteDimensional ℚ E := FiniteDimensional.of_injective u.toRatAlgHom.toLinearMap u.injective
  letI : NumberField E := ⟨⟩
  exact ⟨E,inferInstance,inferInstance,maximal_aux L R E⟩

end OrderCompare
open Polynomial Finset
namespace OrbitResidue

lemma separate {m p : ℕ} (hp : p.Prime) (large : m*m < p)
    {R F : Type} [CommRing R] [Field F] [CharP F p]
    (ψ : R →+* F) (f : Fin m → R →+* F) (point : ∀ x, ∃ i, ψ x=f i x) :
    ∃ i, ∀ x, ψ x=f i x := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! bad
  choose a ha using bad
  let P (i : Fin m) : F[X] := ∑ j : Fin m, monomial j.val (ψ (a j)-f i (a j))
  have nz (i : Fin m) : P i ≠ 0 := by
    intro hz
    have eq := congrArg (fun Q : F[X] => Q.coeff i.val) hz
    rw [show (P i).coeff i.val = ψ (a i)-f i (a i) by
      simp [P,finset_sum_coeff,coeff_monomial,Fin.val_inj]] at eq
    exact ha i (sub_eq_zero.mp (by simpa using eq))
  have deg (i : Fin m) : (P i).natDegree ≤ m :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans j.isLt.le
  let U := univ.biUnion fun i : Fin m => (P i).roots.toFinset
  have cu : U.card ≤ m*m := calc
    _ ≤ ∑ i : Fin m, (P i).roots.toFinset.card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, m := sum_le_sum fun i _ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg i))
    _ = _ := by simp
  let j := ZMod.castHom (m := p) dvd_rfl F
  have sub : univ.image j ⊆ U := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    let v : R := ∑ k : Fin m, a k*(t.val : R)^k.val
    obtain ⟨i,hi⟩ := point v
    refine mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots (nz i)).mpr ?_)⟩
    have e : j t = (t.val : F) := by
      change ZMod.castHom (m := p) dvd_rfl F t = _
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      rw [map_natCast]
    rw [Polynomial.IsRoot.def,e]
    simp only [v,map_sum,map_mul,map_pow,map_natCast] at hi
    simpa only [P,eval_finsetSum,eval_monomial,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr hi
  have low := card_le_card sub
  rw [card_image_of_injective _ j.injective,card_univ,ZMod.card] at low
  omega

lemma iteration {R : Type} [CommRing R] (σ : R ≃+* R) (n : ℕ) (x : R) :
    (σ : R → R)^[n] x = (σ^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact congrArg σ ih

lemma conjugate {R F : Type} [CommRing R] [Field F] (σ : R ≃+* R) (m : ℕ)
    (pos : 0 < m) (period : ∀ x : R, (σ : R → R)^[m] x=x)
    (φ ψ : R →+* F) (fix : ∀ x, σ x=x → ψ x=φ x) (x : R) :
    ∃ i : Fin m, ψ x = φ ((σ : R → R)^[i.val] x) := by
  classical
  let g (i : ℕ) : R[X] := X-C ((σ : R → R)^[i] x)
  let P := ∏ i ∈ range m, g i
  have cyc : P.map σ.toRingHom = P := by
    change (Polynomial.mapRingHom σ.toRingHom) (∏ i ∈ range m, g i) = _
    rw [map_prod]
    have step (i : ℕ) : Polynomial.mapRingHom σ.toRingHom (g i) = g (i+1) := by
      simp [g,Function.iterate_succ_apply']
    simp only [step]
    change (∏ i ∈ range m,g (i+1))=∏ i ∈ range m,g i
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [prod_range_succ,prod_range_succ' g]
    congr 1
    simp [g,period]
  have cfix (i : ℕ) : σ (P.coeff i)=P.coeff i := by
    simpa using congrArg (fun Q : R[X] => Q.coeff i) cyc
  have maps : P.map ψ=P.map φ := by ext i; simp [fix _ (cfix i)]
  have root : (P.map ψ).eval (ψ x)=0 := by
    change (Polynomial.evalRingHom (ψ x)) ((Polynomial.mapRingHom ψ) (∏ i ∈ range m,g i))=0
    rw [map_prod,map_prod]
    apply prod_eq_zero (mem_range.mpr pos : 0 ∈ range m)
    simp [g]
  rw [maps] at root
  change (Polynomial.evalRingHom (ψ x)) ((Polynomial.mapRingHom φ) (∏ i ∈ range m,g i))=0 at root
  rw [map_prod,map_prod,Finset.prod_eq_zero_iff] at root
  obtain ⟨i,hi,eq⟩ := root
  exact ⟨⟨i,mem_range.mp hi⟩,sub_eq_zero.mp (by simpa [g] using eq)⟩

theorem orbit {R : Type} [CommRing R] (σ : R ≃+* R) (m p : ℕ)
    (pos : 0 < m) (period : ∀ x, (σ : R → R)^[m] x=x)
    (large : m*m < p) (hp : p.Prime) (F : Type) [Field F] [CharP F p] (φ : R →+* F)
    (fix : ∀ a, σ a=a → (φ a)^p=φ a) : ∃ t : ℕ, ∀ a, (φ a)^p=φ ((σ : R → R)^[t] a) := by
  letI : Fact p.Prime := ⟨hp⟩
  let ψ := (frobenius F p).comp φ
  let f (i : Fin m) := φ.comp (σ^i.val).toRingHom
  obtain ⟨i,hi⟩ := separate hp large ψ f (fun x => by
    obtain ⟨i,eq⟩ := conjugate σ m pos period φ ψ fix x
    refine ⟨i,?_⟩
    rw [iteration] at eq
    exact eq)
  refine ⟨i,fun x => ?_⟩
  rw [iteration]
  exact hi x

end OrbitResidue
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace PrimeKummer436

lemma prime_independence {k : ℕ} [Fact k.Prime] {I F : Type} [Fintype I] [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (hdeg : Module.finrank ℚ F < k) (p : I → ℕ) (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (a : I → ZMod k) (x : F) (h : x^k = ∏ i, (p i : F)^(a i).val) : a = 0 := by
  classical
  have hk := (Fact.out : k.Prime)
  let N : ℕ := ∏ i, p i ^ (a i).val
  have eqn : x^k = algebraMap ℚ F (N : ℚ) := by simpa [N] using h
  have eq' := congrArg (Algebra.norm ℚ) eqn
  simp only [map_pow,Algebra.norm_algebraMap] at eq'
  funext i
  haveI : Fact (p i).Prime := ⟨hp i⟩
  have fac : N.factorization (p i) = (a i).val := by
    unfold N
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
    rw [Finset.sum_eq_single i]
    · exact Nat.factorization_pow_self (hp i)
    · intro j _ hj
      rw [(hp j).factorization_pow,Finsupp.single_eq_of_ne (fun he => hj (hinj he.symm))]
    · simp
  have hv := congrArg (padicValRat (p i)) eq'
  simp only [padicValRat.pow,← padicValRat_of_nat] at hv
  rw [← Nat.factorization_def N (hp i),fac] at hv
  have degpos := Module.finrank_pos (R := ℚ) (M := F)
  have av := (a i).val_lt
  have eq0 : (a i).val = 0 := by
    have hv' : (k : ℤ) * padicValRat (p i) (Algebra.norm ℚ x) = (Module.finrank ℚ F : ℤ) * ((a i).val : ℤ) := hv
    have hd : (k : ℤ) ∣ (Module.finrank ℚ F : ℤ) * ((a i).val : ℤ) := ⟨_,hv'.symm⟩
    have hdN : k ∣ Module.finrank ℚ F * (a i).val := by exact_mod_cast hd
    rcases hk.dvd_mul.mp hdN with d|d
    · exact False.elim (hdeg.not_ge (Nat.le_of_dvd degpos d))
    · by_contra nz
      exact av.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)
  exact ZMod.val_injective k (by simpa using eq0)

lemma prescribe {k : ℕ} [Fact k.Prime] {I F E : Type} [Fintype I] [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (z : F) (hz : IsPrimitiveRoot z k)
    (b : I → F) (r : I → E) (hr : ∀ i, (r i)^k = algebraMap F E (b i)) (hne : ∀ i, r i ≠ 0)
    (hind : ∀ (a : I → ZMod k) (x : F), x^k = ∏ i, (b i)^(a i).val → a=0)
    (v : I → ZMod k) : ∃ σ : E ≃ₐ[F] E, ∀ i, σ (r i) = r i * (algebraMap F E z)^(v i).val := by
  classical
  have hk := (Fact.out : k.Prime)
  let u := algebraMap F E z
  have hu : IsPrimitiveRoot u k := hz.map_of_injective (algebraMap F E).injective
  have fixed (σ : E ≃ₐ[F] E) : σ u = u := σ.commutes z
  let S : AddSubmonoid (I → ZMod k) := {
    carrier := {a | ∃ σ : E ≃ₐ[F] E, ∀ i, σ (r i) = r i * u^(a i).val}
    zero_mem' := ⟨AlgEquiv.refl,fun i => by simp⟩
    add_mem' := by
      rintro a b ⟨σ,hσ⟩ ⟨τ,hτ⟩
      refine ⟨τ.trans σ,fun i => ?_⟩
      simp only [AlgEquiv.trans_apply,hτ,map_mul,map_pow,hσ,fixed,Pi.add_apply,ZMod.val_add]
      have cyc (n : ℕ) : u^(n%k) = u^n := hu.eq_orderOf ▸ pow_mod_orderOf u n
      rw [cyc,pow_add,mul_assoc] }
  let W : Submodule (ZMod k) (I → ZMod k) := {
    S with
    smul_mem' := fun c a ha => by
      change c • a ∈ S
      have h := S.nsmul_mem ha c.val
      simpa only [← Nat.cast_smul_eq_nsmul (ZMod k),ZMod.natCast_zmod_val] using h }
  suffices W = ⊤ from (show v ∈ W by rw [this]; trivial)
  by_contra hproper
  obtain ⟨g,hg,hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hproper)
  let a (i : I) := g (Pi.single i 1)
  have repr (t : I → ZMod k) : g t = ∑ i, t i * a i := by
    have eqv : t = ∑ i, t i • Pi.single i (1 : ZMod k) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,ite_mul,mul_ite]
    conv_lhs => rw [eqv]
    simp [a]
  let w := ∏ i, (r i)^(a i).val
  have invari (σ : E ≃ₐ[F] E) : σ w = w := by
    have character (i : I) : ∃ c : ZMod k, σ (r i) = r i*u^c.val := by
      have root : (σ (r i)/r i)^k = 1 := by
        rw [div_pow,← map_pow,hr,σ.commutes,div_self]
        exact (hr i ▸ pow_ne_zero k (hne i))
      obtain ⟨j,hj,he⟩ := hu.eq_pow_of_pow_eq_one root
      refine ⟨j,?_⟩
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hj]
      exact (div_eq_iff (hne i)).mp he.symm |>.trans (mul_comm ..)
    choose c hc using character
    have hcW : c ∈ W := ⟨σ,hc⟩
    have eqz : ∑ i, c i * a i = 0 := (repr c).symm.trans (hker hcW)
    have hd : k ∣ ∑ i, (c i).val * (a i).val := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using eqz)
    change σ (∏ i, (r i)^(a i).val) = _
    simp only [map_prod,map_pow,hc,mul_pow,Finset.prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum]
    rw [hu.pow_eq_one_iff_dvd _ |>.mpr hd,mul_one]
  obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed w).mpr invari
  have hx3 : x^k = ∏ i, b i ^ (a i).val := (algebraMap F E).injective (by
    rw [map_pow,hx,map_prod]
    change (∏ i, (r i)^(a i).val)^k = _
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul,Nat.mul_comm,pow_mul,hr,map_pow])
  have zero := hind a x hx3
  apply hg
  apply LinearMap.ext
  intro t
  simp [repr t,zero]

end PrimeKummer436

open NumberField
namespace QuadraticPrescribe436

lemma square_descends {F : Type} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (two : Module.finrank ℚ F=2) (z:F) (D:ℕ) (hD:0<D) (hz : z^2=-(D:F))
    (N:ℕ) (x:F) (hx : x^2=N) : ∃ r : ℚ, (algebraMap ℚ F) r=x := by
  classical
  let e : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let T := j.fieldRange.comap e
  have proper : T≠⊤ := by
    intro eq
    have mem : z∈T := eq ▸ IntermediateField.mem_top
    obtain ⟨r,hr⟩ := (show ∃ r:ℝ, j r=e z from mem)
    have neg : r^2=-(D:ℝ) := j.injective (calc
      j (r^2) = (j r)^2 := map_pow ..
      _ = (e z)^2 := congrArg (fun w:ℂ => w^2) hr
      _ = e (z^2) := (map_pow ..).symm
      _ = j (-(D:ℝ)) := by rw [hz,map_neg,map_neg,map_natCast,map_natCast])
    have pos : (0:ℝ)<D := by exact_mod_cast hD
    nlinarith [sq_nonneg r]
  have bot := ((IntermediateField.isSimpleOrder_of_finrank_prime ℚ F (two ▸ Nat.prime_two)).eq_bot_or_eq_top T).resolve_right proper
  have mem : x∈T := by
    let r := Real.sqrt (N:ℝ)
    have sq : r^2=(N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have same : (e x)^2=(j r)^2 := by rw [←map_pow,hx,←map_pow,sq,map_natCast,map_natCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with h|h
    · exact ⟨r,h.symm⟩
    · exact ⟨-r,(map_neg j r).trans h.symm⟩
  exact IntermediateField.mem_bot.mp (bot ▸ mem)

end QuadraticPrescribe436

namespace Sextic436
open QuadraticPrescribe436 Polynomial
lemma prescribe {I F E : Type} [Fintype I] [Field F] [CharZero F] [FiniteDimensional ℚ F]
    [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (deg : Module.finrank ℚ F=2) (z:F) (prim:IsPrimitiveRoot z 6) (p:I→ℕ)
    (hp:∀ i,(p i).Prime) (inj:Function.Injective p) (r:I→E)
    (hr:∀ i,(r i)^6=(p i:E)) (rn:∀ i, r i≠0) (v:I→ℕ) :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (r i)=r i * (algebraMap F E z)^(v i) := by
  classical
  let u := algebraMap F E z
  have hu : IsPrimitiveRoot u 6 := prim.map_of_injective (algebraMap F E).injective
  have cyc : z^2-z+1=0 := by simpa [Polynomial.IsRoot.def,cyclotomic_six] using (isRoot_cyclotomic_iff.mpr prim)
  have neg : (2*z-1)^2=-(3:F) := by linear_combination 4*cyc
  have use₂ : ∃ σ:E≃ₐ[F]E, ∀ i, σ ((r i)^3)=(r i)^3*(u^3)^(v i) := by
    obtain ⟨σ,hσ⟩ := PrimeKummer436.prescribe (z^3) (prim.pow (by decide) (show 6=3*2 by decide))
      (fun i => (p i:F)) (fun i => (r i)^3) (fun i => by rw [←pow_mul]; simpa using hr i)
      (fun i => pow_ne_zero _ (rn i)) (fun b x ex => by
        let N:=∏ i,p i^(b i).val
        obtain ⟨y,hy⟩ := square_descends deg (2*z-1) 3 (by decide) neg N x (by simpa [N] using ex)
        apply PrimeKummer436.prime_independence (F:=ℚ) (by simp) p inj hp b y
        apply (algebraMap ℚ F).injective
        simpa only [map_pow,map_prod,map_natCast,hy] using ex) (fun i => (v i:ZMod 2))
    have hu' : IsPrimitiveRoot (u^3) 2 := hu.pow (by decide) (show 6=3*2 by decide)
    exact ⟨σ,fun i => by simpa only [map_pow,ZMod.val_natCast,hu'.eq_orderOf,u,pow_mod_orderOf] using hσ i⟩
  have use₃ : ∃ σ:E≃ₐ[F]E, ∀ i, σ ((r i)^2)=(r i)^2*(u^2)^(v i) := by
    obtain ⟨σ,hσ⟩ := PrimeKummer436.prescribe (z^2) (prim.pow (by decide) (show 6=2*3 by decide))
      (fun i => (p i:F)) (fun i => (r i)^2) (fun i => by rw [←pow_mul]; simpa using hr i)
      (fun i => pow_ne_zero _ (rn i)) (PrimeKummer436.prime_independence (by omega : Module.finrank ℚ F<3) p inj hp) (fun i => (v i:ZMod 3))
    have hu' : IsPrimitiveRoot (u^2) 3 := hu.pow (by decide) (show 6=2*3 by decide)
    exact ⟨σ,fun i => by simpa only [map_pow,ZMod.val_natCast,hu'.eq_orderOf,u,pow_mod_orderOf] using hσ i⟩
  have power (σ:E≃ₐ[F]E) (i:I) (b:ℕ) (act:σ ((r i)^b)=(r i)^b*(u^b)^(v i)) :
      (σ^b) (r i)=r i*(u^b)^(v i) := by
    have e : (σ (r i)/r i)^6=1 := by
      rw [div_pow,←map_pow,hr,map_natCast,div_self]; exact hr i ▸ pow_ne_zero 6 (rn i)
    obtain ⟨l,_,hl⟩ := hu.eq_pow_of_pow_eq_one e
    have h : σ (r i)=r i*u^l := ((div_eq_iff (rn i)).mp hl.symm).trans (mul_comm ..)
    have it (k:ℕ) : (σ^k) (r i)=r i*(u^l)^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']; change σ ((σ^k) (r i))=_
        rw [ih,map_mul,map_pow,map_pow,show σ u=u from σ.commutes z,h,pow_succ]; ring
    have eq : (u^l)^b=(u^b)^(v i) := mul_left_cancel₀ (pow_ne_zero b (rn i)) (by simpa only [map_pow,h,mul_pow] using act)
    rw [it,eq]
  obtain ⟨σ,hσ⟩ := use₂
  obtain ⟨τ,hτ⟩ := use₃
  let a:=σ^3
  let b:=τ^2
  refine ⟨(a.trans b).trans b,fun i => ?_⟩
  have ha : a (r i)=r i*(u^3)^(v i):=power σ i 3 (hσ i)
  have hb : b (r i)=r i*(u^2)^(v i):=power τ i 2 (hτ i)
  simp only [AlgEquiv.trans_apply,ha,map_mul,map_pow,hb,show b u=u from b.commutes z]
  have eq : (u^2)^(v i)*(u^2)^(v i)*(u^3)^(v i)=u^(v i) := by
    rw [←mul_pow,←mul_pow,←pow_add,←pow_add,show 2+2+3=6+1 by decide,pow_add,hu.pow_eq_one,one_mul,pow_one]
  linear_combination (r i)*eq
end Sextic436

open Polynomial NumberField
open scoped IntermediateField
namespace Sextic436

lemma lift_roots {I : Type} [Fintype I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (v : I → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (σ : (𝓞 L) ≃+* (𝓞 L)) (u : 𝓞 L), IsPrimitiveRoot u 6 ∧ σ u=u ∧ (∃ m : ℕ, 0 < m ∧ ∀ x, (σ : 𝓞 L → 𝓞 L)^[m] x = x) ∧
      ∀ i, ∃ r : 𝓞 L, r^6 = p i ∧ σ r=r*u^(v i) := by
  classical
  let g (i : I) : ℚ[X] := X^6 - C (p i : ℚ)
  let P := cyclotomic 6 ℚ * ∏ i, g i
  let L := P.SplittingField
  letI : Polynomial.IsSplittingField ℚ L P := Polynomial.IsSplittingField.splittingField P
  letI : NumberField L := ⟨⟩
  letI : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance,Polynomial.SplittingField.instNormal P⟩
  have pg (i : I) : (g i).natDegree = 6 := natDegree_X_pow_sub_C
  have neP : P ≠ 0 := mul_ne_zero (cyclotomic_ne_zero 6 ℚ) (Finset.prod_ne_zero_iff.mpr
    (fun i _ h => by have := pg i; simp [h] at this))
  have root (f : ℚ[X]) (hf : f ∣ P) (hd : 0 < f.natDegree) : ∃ y : L, f.aeval y = 0 := by
    let j := algebraMap ℚ L
    have h := (IsSplittingField.splits L P).of_dvd (map_ne_zero (f := j) neP)
      (map_dvd (mapRingHom j) hf)
    have hd0 : (f.map j).natDegree ≠ 0 := by rw [natDegree_map]; exact hd.ne'
    obtain ⟨y,hy⟩ := h.exists_eval_eq_zero (degree_ne_of_natDegree_ne (n := 0) hd0)
    refine ⟨y,?_⟩
    rw [aeval_def,eval₂_eq_eval_map]
    exact hy
  obtain ⟨u,hu⟩ := root (cyclotomic 6 ℚ) (dvd_mul_right ..) (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr (by decide))
  have prim : IsPrimitiveRoot u 6 := by
    apply isRoot_cyclotomic_iff.mp
    simpa [Polynomial.IsRoot.def,aeval_def,eval₂_eq_eval_map] using hu
  have each (i : I) : ∃ r : L, r^6 = p i := by
    obtain ⟨r,hr⟩ := root (g i) (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (dvd_mul_left ..))
      (by rw [pg]; exact (by decide))
    exact ⟨r,by simpa [g,sub_eq_zero] using hr⟩
  choose r hr using each
  let F : IntermediateField ℚ L := ℚ⟮u⟯
  let u' : F := ⟨u,IntermediateField.mem_adjoin_simple_self ℚ u⟩
  have hu' : IsPrimitiveRoot u' 6 := prim.of_map_of_injective (f := F.subtype) Subtype.val_injective
  have deg : Module.finrank ℚ F = 2 := by
    rw [show Module.finrank ℚ F = (minpoly ℚ u).natDegree from IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ u),
      ← cyclotomic_eq_minpoly_rat prim (by decide),natDegree_cyclotomic]
    decide
  have rn (i : I) : r i ≠ 0 := by
    intro hz
    have h := hr i
    rw [hz,zero_pow (by decide : 6 ≠ 0)] at h
    exact (Nat.cast_ne_zero.mpr (hp i).ne_zero) h.symm
  obtain ⟨σ,hσ⟩ := prescribe deg u' hu' p hp hinj r hr rn v
  let τ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let U : 𝓞 L := ⟨u,prim.isIntegral (by decide)⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,τ,U,?_,?_,?_,?_⟩
  · exact prim.of_map_of_injective (f := algebraMap (𝓞 L) L) (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  · exact Subtype.ext (σ.commutes u')
  · refine ⟨orderOf σ,orderOf_pos _,fun x => Subtype.ext ?_⟩
    have it (j : ℕ) : (((τ : 𝓞 L → 𝓞 L)^[j] x : 𝓞 L) : L) = (σ^j) (x : L) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',pow_succ']
        exact congrArg σ ih
    exact (it _).trans (by rw [pow_orderOf_eq_one]; rfl)
  · intro i
    have integral : IsIntegral ℤ (r i) := IsIntegral.of_pow (by decide : 0<6)
      ((hr i).symm ▸ (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (p i : ℤ))))
    refine ⟨⟨r i,integral⟩,Subtype.ext (hr i),?_⟩
    apply Subtype.ext
    change σ (r i) = r i*u^(v i)
    exact hσ i

end Sextic436

open NumberField Filter Set Chebotarev
open scoped Topology
namespace WeakDensity436
noncomputable section
abbrev BigPrime (B:ℕ) := {q:Nat.Primes // B<q.val}

lemma degree_series (K : Type) [Field K] [NumberField K] (B:ℕ) (s:ℝ) (hs:1<s) :
    HasSum (fun q:BigPrime B => (Nat.card (𝓞 K →+* ZMod q.val.val):ℝ) * (q.val.val:ℝ)^(-s))
      (Chebotarev.primeIdealZetaSum (Targets K B) s) := by
  classical
  let A := {I:Ideal (𝓞 K) // I∈Targets K B ∧ I.IsPrime ∧ I≠⊥}
  let f (I:A) := (I.1.absNorm:ℝ)^(-s)
  let g (I:A) : BigPrime B := ⟨⟨I.1.absNorm,I.2.1.2⟩,I.2.1.1⟩
  have has : HasSum f (Chebotarev.primeIdealZetaSum (Targets K B) s) :=
    (summable_prime_absNorm_rpow (Targets K B) hs).hasSum
  have eq (q:BigPrime B) :
      (∑' I : (g ⁻¹' {q} : Set A), f I.val) =
        (Nat.card (𝓞 K →+* ZMod q.val.val):ℝ) * (q.val.val:ℝ)^(-s) := by
    let V := (g ⁻¹' {q} : Set A)
    have norm (I:V) : I.val.val.absNorm=q.val.val := congrArg (fun j:BigPrime B => j.val.val) (show g I.val=q from I.property)
    let e : V ≃ Fibr K q.val.val := {
      toFun := fun I => ⟨I.1.1,norm I⟩
      invFun := fun ⟨I,h⟩ => ⟨⟨I,⟨by simpa only [h] using q.2,by simpa only [h] using q.1.2⟩,Ideal.isPrime_of_irreducible_absNorm (by rw [h]; exact q.1.2),
        fun bot => q.1.2.ne_zero (by rw [←h,bot,Ideal.absNorm_bot])⟩,Subtype.ext (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    letI : Fintype (Fibr K q.val.val) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) _).fintype
    letI : Fintype V := Fintype.ofEquiv _ e.symm
    rw [tsum_congr (fun I:V => show f I.val=(q.val.val:ℝ)^(-s) by dsimp [f]; rw [norm]),tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ←Nat.card_eq_fintype_card,Nat.card_congr e,←count_homs K _ q.1.2]
  simpa only [eq] using has.tsum_fiberwise g

lemma trimmed_le_univ (K : Type) [Field K] [NumberField K] (B:ℕ) (s:ℝ) (hs:1<s) :
    Chebotarev.primeIdealZetaSum (Targets K B) s ≤ Chebotarev.primeIdealZetaSum (univ:Set (Ideal (𝓞 K))) s := by
  have add := primeIdealZetaSum_union_of_disjoint (S := Targets K B) (T := (Targets K B)ᶜ) disjoint_compl_right hs
  rw [union_compl_self] at add
  have pos : 0 ≤ Chebotarev.primeIdealZetaSum (Targets K B)ᶜ s := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith

theorem triple (E K L : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Field L] [NumberField L] (B:ℕ) :
    ∃ p>B, p.Prime ∧ 3*Nat.card (𝓞 K →+* ZMod p)+2*Nat.card (𝓞 L →+* ZMod p)<6*Nat.card (𝓞 E →+* ZMod p) := by
  classical
  by_contra! no
  obtain ⟨C,tail⟩ := high_tail E B
  obtain ⟨a,low⟩ := log_minus_bounded_le_primeIdealZetaSum E
  obtain ⟨b,up⟩ := primeIdealZetaSum_le_log_plus_bounded K
  obtain ⟨c,uq⟩ := primeIdealZetaSum_le_log_plus_bounded L
  have pos : ∀ᶠ s in 𝓝[>] (1:ℝ), 1<s := self_mem_nhdsWithin
  obtain ⟨s,hs,lo,hi,hj,big⟩ := (pos.and (low.and (up.and (uq.and
    (tendsto_log_one_div_sub_one_atTop.eventually_gt_atTop (6*a+6*C+3*b+2*c)))))).exists
  have aE := (degree_series E B s hs).mul_left 6
  have aK := (degree_series K B s hs).mul_left 3
  have aL := (degree_series L B s hs).mul_left 2
  have bound := hasSum_le (g := fun q:BigPrime B =>
      3*((Nat.card (𝓞 K →+* ZMod q.val.val):ℝ)*(q.val.val:ℝ)^(-s))+
      2*((Nat.card (𝓞 L →+* ZMod q.val.val):ℝ)*(q.val.val:ℝ)^(-s))) (fun q => by
        have n : (6:ℝ)*Nat.card (𝓞 E →+* ZMod q.val.val) ≤ 3*Nat.card (𝓞 K →+* ZMod q.val.val)+2*Nat.card (𝓞 L →+* ZMod q.val.val) := by exact_mod_cast no q.1.1 q.2 q.1.2
        linarith only [mul_le_mul_of_nonneg_right n (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) q.val.val) (-s))]) aE (aK.add aL)
  have add := primeIdealZetaSum_union_of_disjoint (S := Targets E B) (T := (Targets E B)ᶜ) disjoint_compl_right hs
  rw [union_compl_self] at add
  linarith [tail s hs,trimmed_le_univ K B s hs,trimmed_le_univ L B s hs]
end
end WeakDensity436

open NumberField
open NumberField
namespace CombinedOrder436
lemma cases_count {A S T : Type} [Finite A] [Finite S] [Finite T] (f:S→A) (g:T→A)
    (lifts : ∀ a, Nonempty (Fin 2 ↪ {b // f b=a}) ∨ Nonempty (Fin 3 ↪ {b // g b=a})) :
    6*Nat.card A ≤ 3*Nat.card S+2*Nat.card T := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite T
  have pt (a:A) : 6 ≤ 3*Fintype.card {b // f b=a}+2*Fintype.card {b // g b=a} := by
    rcases lifts a with i|i <;> have h := Fintype.card_le_of_embedding i.some <;> simp only [Fintype.card_fin] at h <;> omega
  have s : (∑ a, Fintype.card {b // f b=a}) = Fintype.card S :=
    Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv f))
  have t : (∑ a, Fintype.card {b // g b=a}) = Fintype.card T :=
    Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv g))
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => pt a)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s,t] at all
  simpa only [Nat.card_eq_fintype_card,Nat.cast_id,Nat.mul_comm 6] using all

lemma lifts {A F:Type} [CommRing A] [Field F] {p:ℕ} [Fact p.Prime] [CharP F p]
    (σ:A≃+*A) (z u:A) (hu:σ u=u) (act:σ z=z*u) (n:ℕ)
    (R:Subalgebra ℤ A) (fixed:∀ x, x∈R ↔ σ x=x)
    (f:R→+*ZMod p) (φ:A→+*F) (hφ:∀ x:R, φ x=ZMod.castHom (m:=p) dvd_rfl F (f x))
    (rational:(φ z)^p=φ z) (nonzero:φ z≠0) (prim:IsPrimitiveRoot (φ u) n) :
    let S:=Algebra.adjoin ℤ ((R:Set A)∪{z})
    let inc:R≤S:=fun _ h => Algebra.subset_adjoin (Set.mem_union_left _ h)
    Nonempty (Fin n ↪ {g:S→+*ZMod p // g.comp (Subalgebra.inclusion inc).toRingHom=f}) := by
  classical
  dsimp only
  let S:=Algebra.adjoin ℤ ((R:Set A)∪{z})
  let inc:R≤S:=fun _ h => Algebra.subset_adjoin (Set.mem_union_left _ h)
  let j:=ZMod.castHom (m:=p) dvd_rfl F
  let ψ (i:Fin n) := φ.comp (σ^i.val).toRingHom
  have powfix (x:A) (hx:σ x=x) (l:ℕ) : (σ^l) x=x := by
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ']; exact (congrArg σ ih).trans hx
  have powact (l:ℕ) : (σ^l) z=z*u^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ']; change σ ((σ^l) z)=_
      rw [ih,map_mul,map_pow,hu,act,pow_succ]; ring
  have agree (i:Fin n) (x:R) : ψ i x=j (f x) := (congrArg φ (powfix x ((fixed x).mp x.2) i)).trans (hφ x)
  have zval (i:Fin n) : ψ i z=φ z*(φ u)^i.val := by change φ ((σ^i.val) z)=_; rw [powact,map_mul,map_pow]
  have uf : (φ u)^p=φ u := by
    let q : R := ⟨u,(fixed u).mpr hu⟩
    have eq : φ u=j (f q) := hφ q
    rw [eq,←map_pow,ZMod.pow_card]
  have rz : z∈S := Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))
  have get (i:Fin n) : ∃ g:S→+*ZMod p, ∀ x:S, j (g x)=ψ i x := by
    let φ' := (frobenius F p).comp (ψ i)
    have le : S ≤ AlgHom.equalizer φ'.toIntAlgHom (ψ i).toIntAlgHom := by
      apply Algebra.adjoin_le_iff.mpr
      intro x hx
      change (ψ i x)^p=ψ i x
      rcases hx with h|h
      · have e := agree i ⟨x,h⟩
        change ψ i x=_ at e
        rw [e,←map_pow,ZMod.pow_card]
      · obtain rfl : x=z := Set.mem_singleton_iff.mp h
        rw [zval,mul_pow,rational,←pow_mul,Nat.mul_comm i.val p,pow_mul,uf]
    exact FixedOrder436.descend_hom ((ψ i).comp S.val.toRingHom) fun x => le x.2
  choose g hg using get
  have res (i:Fin n) : (g i).comp (Subalgebra.inclusion inc).toRingHom=f := by
    ext x
    exact j.injective ((hg i ⟨x,inc x.2⟩).trans (agree i x))
  refine ⟨⟨fun i => ⟨g i,res i⟩,?_⟩⟩
  intro i l eq
  have same := congrArg (fun h:{g:S→+*ZMod p // g.comp (Subalgebra.inclusion inc).toRingHom=f} => j (h.1 ⟨z,rz⟩)) eq
  change j (g i ⟨z,rz⟩)=j (g l ⟨z,rz⟩) at same
  rw [hg,hg] at same
  change ψ i z=ψ l z at same
  rw [zval,zval] at same
  exact Fin.ext (prim.pow_inj i.isLt l.isLt (mul_left_cancel₀ nonzero same))

end CombinedOrder436

namespace CombinedOrder436
lemma choose_prime (L:Type) [Field L] [NumberField L] (σ:(𝓞 L)≃+*(𝓞 L)) (z u:𝓞 L)
    (zu:σ z=z*u) (un:σ u=u) (zn:z≠0) (prim:IsPrimitiveRoot u 6) (B:ℕ) :
    ∃ p>B, p.Prime ∧ ∃ (F:Type) (_:Field F) (_:CharP F p) (φ:𝓞 L→+*F),
      (∀ x, σ x=x → (φ x)^p=φ x) ∧
      (φ (z^3))^p≠φ (z^3) ∧ (φ (z^2))^p≠φ (z^2) := by
  classical
  let R := AlgHom.equalizer σ.toRingHom.toIntAlgHom (AlgHom.id ℤ (𝓞 L))
  let S := Algebra.adjoin ℤ ((R:Set (𝓞 L))∪{z^3})
  let T := Algebra.adjoin ℤ ((R:Set (𝓞 L))∪{z^2})
  have fixed (x:𝓞 L) : x∈R ↔ σ x=x := Iff.rfl
  have iS : R≤S := fun _ h => Algebra.subset_adjoin (Set.mem_union_left _ h)
  have iT : R≤T := fun _ h => Algebra.subset_adjoin (Set.mem_union_left _ h)
  obtain ⟨E,_,_,b,hb⟩ := OrderCompare.maximal L R
  obtain ⟨K,_,_,c,hc⟩ := OrderCompare.maximal L S
  obtain ⟨J,_,_,d,hd⟩ := OrderCompare.maximal L T
  obtain ⟨a₂,ha₂⟩ := FixedOrder436.distinguish L (prim.pow_ne_one_of_pos_of_lt (by decide : 3≠0) (by decide))
  obtain ⟨a₃,ha₃⟩ := FixedOrder436.distinguish L (prim.pow_ne_one_of_pos_of_lt (by decide : 2≠0) (by decide))
  obtain ⟨a₀,ha₀⟩ := FixedOrder436.distinguish L zn
  obtain ⟨p,large,hp,counts⟩ := WeakDensity436.triple E K J (B+b+c+d+a₂+a₃+a₀)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨eR⟩ := hb p (by omega) hp
  obtain ⟨eS⟩ := hc p (by omega) hp
  obtain ⟨eT⟩ := hd p (by omega) hp
  rw [←Nat.card_congr eR,←Nat.card_congr eS,←Nat.card_congr eT] at counts
  letI := FixedOrder436.finite_hom E p
  letI := FixedOrder436.finite_hom K p
  letI := FixedOrder436.finite_hom J p
  letI : Finite (R→+*ZMod p) := Finite.of_equiv _ eR.symm
  letI : Finite (S→+*ZMod p) := Finite.of_equiv _ eS.symm
  letI : Finite (T→+*ZMod p) := Finite.of_equiv _ eT.symm
  refine ⟨p,by omega,hp,?_⟩
  by_contra bad
  apply counts.not_ge
  apply cases_count (fun g:S→+*ZMod p => g.comp (Subalgebra.inclusion iS).toRingHom)
    (fun g:T→+*ZMod p => g.comp (Subalgebra.inclusion iT).toRingHom)
  intro f
  obtain ⟨F,_,_,φ,hφ⟩ := FixedOrder436.lift_mod L R p f
  have fixφ (x:𝓞 L) (hx:σ x=x) : (φ x)^p=φ x := by
    have e := hφ ⟨x,(fixed x).mpr hx⟩
    change φ x=_ at e
    rw [e,←map_pow,ZMod.pow_card]
  have nz : φ z≠0 := by simpa only [map_zero] using ha₀ p (by omega) F φ
  have good (m n:ℕ) (hn:n.Prime) (hm:6=m*n) (ne:φ (u^m)≠φ 1) :
      IsPrimitiveRoot (φ (u^m)) n := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset hn
    · apply (Polynomial.mem_nthRootsFinset hn.pos 1).mpr
      rw [←map_pow,←pow_mul,←hm,prim.pow_eq_one,map_one]
    · simpa only [map_one] using ne
  by_cases z₂ : (φ (z^3))^p=φ (z^3)
  · left
    exact lifts σ (z^3) (u^3) (by rw [map_pow,un]) (by rw [map_pow,zu,mul_pow]) 2 R fixed f φ hφ z₂
      (by rw [map_pow]; exact pow_ne_zero _ nz) (good 3 2 (by decide) rfl (ha₂ p (by omega) F φ))
  · have z₃ : (φ (z^2))^p=φ (z^2) := by
      by_contra hh
      exact bad ⟨F,inferInstance,inferInstance,φ,fixφ,z₂,hh⟩
    right
    exact lifts σ (z^2) (u^2) (by rw [map_pow,un]) (by rw [map_pow,zu,mul_pow]) 3 R fixed f φ hφ z₃
      (by rw [map_pow]; exact pow_ne_zero _ nz) (good 2 3 (by decide) rfl (ha₃ p (by omega) F φ))
end CombinedOrder436

open NumberField
lemma iterate_radical {R : Type} [CommRing R] (σ : R ≃+* R) (u : R) (hu : σ u=u)
    (r : R) (k : ℕ) (hr : σ r=r*u^k) (t : ℕ) :
    (σ : R → R)^[t] r=r*(u^t)^k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,map_mul,map_pow,map_pow,hu,hr,pow_succ,mul_pow]
    ring

lemma descend {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (y : F) (hy : y^p=y) : ∃ z : ZMod p, ZMod.castHom (m := p) dvd_rfl F z = y := by
  have h := (Subfield.mem_bot_iff_pow_eq_self F p).mpr hy
  rw [← ZMod.fieldRange_castHom_eq_bot p] at h
  exact h

theorem prescribe_sextic (v : ℕ → ℕ) (M B : ℕ) :
    ∃ p>B, p.Prime ∧ 6 ∣ p-1 ∧ ∃ u:ZMod p, IsPrimitiveRoot u 6 ∧
      ∀ q:ℕ, q.Prime → q≤M → (q:ZMod p)^((p-1)/6)=u^(v q) := by
  classical
  obtain ⟨Q,hL,hQ⟩ := Nat.exists_infinite_primes (M+1)
  let w (q:ℕ) : ℕ := if q=Q then 1 else v q
  let T := (Finset.range (Q+1)).filter Nat.Prime
  obtain ⟨L,_,_,_,_,σ,u,hu,hs,⟨m,hm,hit⟩,roots⟩ := Sextic436.lift_roots
    (fun i : T => i.val) (fun i => (Finset.mem_filter.mp i.property).2) Subtype.val_injective (fun i => w i.val)
  have haveRoot (q : ℕ) (hq : q.Prime) (h : q≤Q) :
      ∃ r : 𝓞 L, r^6=q ∧ σ r=r*u^(w q) :=
    roots ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩⟩
  obtain ⟨r0,r5,rs⟩ := haveRoot Q hQ le_rfl
  have rne : r0≠0 := by intro he; rw [he,zero_pow (by decide : 6≠0)] at r5; exact (Nat.cast_ne_zero.mpr hQ.ne_zero) r5.symm
  have w2 : w Q=1 := by simp [w]
  rw [w2,pow_one] at rs
  obtain ⟨p,hpB,hp,F,_,_,φ,fixed,moves₃,moves₂⟩ := CombinedOrder436.choose_prime L σ r0 u rs hs rne hu (max (max B Q) (m*m))
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,hF⟩ := OrbitResidue.orbit σ m p hm hit (by omega) hp F φ fixed
  let j := ZMod.castHom (m := p) dvd_rfl F
  obtain ⟨z,hz⟩ := descend (φ u) (fixed u hs)
  change j z=φ u at hz
  have z5 : z^6=1 := j.injective (by simpa only [map_pow,hz,map_one] using congrArg φ hu.pow_eq_one)
  have force (b:ℕ) (moves:(φ (r0^b))^p≠φ (r0^b)) : (z^t)^b≠1 := by
    intro e
    apply moves
    have act : σ (r0^b)=(r0^b)*u^b := by rw [map_pow,rs,mul_pow]
    have hres := congrArg j e
    simp only [map_pow,hz,map_one] at hres
    rw [hF,iterate_radical σ u hs (r0^b) b act t,map_mul]
    simp only [map_pow,hres,mul_one]
  have zt5 : (z^t)^6=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,z5,one_pow]
  have prim : IsPrimitiveRoot (z^t) 6 := by
    have h₆ := orderOf_dvd_of_pow_eq_one zt5
    have h₂ : ¬orderOf (z^t) ∣ 2 := fun h => force 2 moves₂ (orderOf_dvd_iff_pow_eq_one.mp h)
    have h₃ : ¬orderOf (z^t) ∣ 3 := fun h => force 3 moves₃ (orderOf_dvd_iff_pow_eq_one.mp h)
    have cases (n:ℕ) (le:n≤6) : n∣6 → ¬n∣2 → ¬n∣3 → n=6 := by interval_cases n <;> decide
    rw [←cases _ (Nat.le_of_dvd (by decide : 0<6) h₆) h₆ h₂ h₃]
    exact IsPrimitiveRoot.orderOf _
  have zne : z^t ≠ 0 := by intro he; simp [he,(by decide : 6≠0)] at zt5
  have pd := prim.dvd_of_pow_eq_one (p-1) (ZMod.pow_card_sub_one_eq_one zne)
  refine ⟨p,by omega,hp,pd,z^t,prim,fun q hq hM => ?_⟩
  obtain ⟨r,rc,rσ⟩ := haveRoot q hq (by omega)
  have ec : (φ r)^6 = (q : F) := by simpa only [map_pow,map_natCast] using congrArg φ rc
  have en : (q : ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  have nz : φ r ≠ 0 := by
    intro er
    apply en
    apply j.injective
    simpa [er,(by decide : 6≠0)] using ec.symm
  have ep : (φ r)^(p-1) = ((φ u)^t)^(w q) := by
    apply mul_left_cancel₀ nz
    calc
      φ r*(φ r)^(p-1) = (φ r)^p := by rw [←pow_succ',Nat.sub_add_cancel hp.pos]
      _ = φ ((σ : 𝓞 L → 𝓞 L)^[t] r) := hF r
      _ = _ := by rw [iterate_radical σ u hs r (w q) rσ t,map_mul,map_pow,map_pow]
  apply j.injective
  simp only [map_pow,map_natCast,hz,← ec,← pow_mul,Nat.mul_div_cancel' pd,ep]
  all_goals simp [w,show q≠Q by omega]

lemma criterion (p k : ℕ) (hp : p.Prime) (hk : k ∣ p-1) (hk0 : 0<k)
    (a : ZMod p) (ha : a ≠ 0) : (∃ x : ZMod p, x^k=a) ↔ a^((p-1)/k)=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x ≠ 0 := by rintro rfl; simp [hk0.ne'] at ha
    rw [← pow_mul,Nat.mul_div_cancel' hk]
    exact ZMod.pow_card_sub_one_eq_one hx
  · intro hz
    let b : (ZMod p)ˣ := Units.mk0 a ha
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨e,he⟩ := (mem_powers_iff_mem_zpowers.mpr (hg b) : b ∈ Submonoid.powers g)
    change g^e = b at he
    have hcard : orderOf g = p-1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
    have heq : g^(e*((p-1)/k))=1 := by
      rw [pow_mul,he]
      apply Units.ext
      exact hz
    have hd := orderOf_dvd_of_pow_eq_one heq
    rw [hcard] at hd
    let m := (p-1)/k
    have hprod : k*m=p-1 := Nat.mul_div_cancel' hk
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by have := hp.one_lt; omega) hk) hk0
    have hd' : k*m ∣ e*m := hprod ▸ hd
    obtain ⟨j,hj⟩ := Nat.dvd_of_mul_dvd_mul_right hm hd'
    refine ⟨(g : ZMod p)^j,?_⟩
    rw [← pow_mul,Nat.mul_comm,← hj]
    exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) he

lemma eval_list {p : ℕ} (w : ℕ → ℕ) (u : ZMod p) (e : ℕ) (l : List ℕ)
    (h : ∀ q ∈ l, (q : ZMod p)^e = u^(w q)) :
    (l.prod : ZMod p)^e = u^(l.map w).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons,Nat.cast_mul,mul_pow,List.map_cons,List.sum_cons,pow_add]
    rw [h q (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem solve : OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1.H2 := by
  intro B
  let w (q : ℕ) : ℕ := if q ∈ ([3,43,61] : List ℕ) then 0 else
    if q ∈ ([71,101,331,733,1423,4877,5413,6043] : List ℕ) then 4 else 5
  obtain ⟨p,hB,hp,h6,u,hu,hchar⟩ := prescribe_sextic w 202124 (max B 202124)
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨p,by omega,hp,fun n hn hN => ?_⟩
  have hnz : (n : ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  let l := n.primeFactorsList
  have heval (e : ℕ) (z : ZMod p)
      (h : ∀ q : ℕ, q.Prime → q ≤ 202124 → (q : ZMod p)^e = z^(w q)) :
      (n : ZMod p)^e=z^(l.map w).sum := by
    rw [← Nat.prod_primeFactorsList (n := n) (by omega : n ≠ 0)] at ⊢
    change ((n.primeFactorsList.prod : ℕ) : ZMod p)^e = z^(l.map w).sum
    apply eval_list
    intro q hmem
    exact h q (Nat.prime_of_mem_primeFactorsList hmem)
      ((Nat.le_of_mem_primeFactors (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hmem)).trans hN)
  have hx : (n:ZMod p)^((p-1)/6)=1 ↔ 6 ∣ (l.map w).sum := by
    rw [heval _ _ hchar,hu.pow_eq_one_iff_dvd]
  rw [Erdos436.IsPowerResidue,and_iff_right hnz,criterion p 6 hp h6 (by decide) _ hnz,hx,
    ← ZMod.natCast_eq_zero_iff]
  let f (q : ℕ) : ZMod 6 := if q ∈ ([3,43,61] : List ℕ) then 0 else
    if q ∈ ([71,101,331,733,1423,4877,5413,6043] : List ℕ) then 4 else 5
  suffices eqsum : ∀ t : List ℕ, ((t.map w).sum : ZMod 6) = (t.map f).sum by
    rw [eqsum]
  intro t
  induction t with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [ih]
    congr 1
    unfold w f
    split_ifs <;> norm_num

end OMA.LeafR1H2R1H2

theorem OMA.solution : OMA.R_Erdos436_erdos_436_variants_six_two_R1.H2 := by
  exact OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1.main
    OMA.LeafR1H2R1H1.solve OMA.LeafR1H2R1H2.solve
