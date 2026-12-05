import FormalConjectures.ErdosProblems.«1057»

-- Reduction Erdos1057.erdos_1057.variants.agp_infinite.R3 of Erdős Problem 1057 — agp infinite
-- Credit: @mucoucah
-- Source: W. R. Alford, A. Granville and C. Pomerance, There are infinitely many Carmichael
-- numbers, Ann. of Math. 139 (1994), 703-722; K. Prachar, Math. Ann. 1955. No new result is claimed.
-- Davenport bound adapted from PR 3735 (@marcusbuffett), Korselt from PR 3381 (@ivillar),
-- assembly from PR 3047 (@Dugongue).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Infinitely many Carmichael numbers: the two analytic steps of AGP

Everything combinatorial is proved below: the van Emde Boas-Kruyswijk / Meshulam bound for the
Davenport constant, Korselt's criterion, the exponent bound for `(ZMod L)ˣ` when `q - 1 ∣ W` for
all `q ∣ L`, the coprimality union-bound sieve, and the averaging pigeonhole that turns many primes
`d k + 1` (with `d ∣ L`) into a Carmichael number above any bound.

What remains are the two analytic steps of AGP, both resting on the prime number theorem in
arithmetic progressions uniformly for moduli up to `T` and `x ≥ exp (C (log T) ^ 2)`, with
Page's single exceptional modulus:

* `H1` (Prachar-type, AGP Section 3): arbitrarily large sets `Q` of primes, each `q ≥ |Q| ^ 2`,
  with a common multiple `W` of all `q - 1` such that `(1 + log W) ^ 3 ≤ |Q|`.
* `H2` (AGP Section 4): for every large such `Q`, taking `D` = products of a fixed number of
  primes of `Q` and large `X`, the primes `d k + 1` for `k ∈ (Y, X]` beat the threshold
  `B ≥ W (1 + log L)` after removing those `k` sharing a factor with `L`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3

namespace Mesh1057
open Finset Real
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]


theorem thin (f : ℕ → α → β) (R : Finset β) (hR : R.Nonempty)
    {e : ℕ} (he : 0 < e) (hc : R.card ≤ e) (hf : ∀ i x, f i x ∈ R)
    (U : Finset ℕ) (S : Finset α) : ∃ w : ℕ → β, (∀ i, w i ∈ R) ∧
    ((S.filter fun x => ∀ iv ∈ U, f iv x ≠ w iv)).card ≤ S.card - U.card ∧
    (((S.filter fun x => ∀ iv ∈ U, f iv x ≠ w iv)).card : ℝ) ≤ S.card * exp (-(U.card : ℝ) / e) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy⟩ := hR
    exact ⟨fun _ => y, fun _ => hy, by simp, by simp⟩
  | @insert i U hi ih =>
    obtain ⟨w, hw, hlin, hexp⟩ := ih
    let A := (S.filter fun x => ∀ iv ∈ U, f iv x ≠ w iv)
    let fiber (y : β) := A.filter fun x => f i x = y
    obtain ⟨y, hy, hm⟩ := exists_max_image R (fun b => (fiber b).card) hR
    have hsum : ∑ b ∈ R, (fiber b).card = A.card := by
      dsimp only [fiber]
      exact sum_card_fiberwise_eq_card_filter .. |>.trans
        (by rw [filter_eq_self.mpr (fun x _ => hf i x)])
    have hmul : A.card ≤ e * (fiber y).card := calc
      A.card = ∑ b ∈ R, (fiber b).card := hsum.symm
      _ ≤ ∑ _b ∈ R, (fiber y).card := sum_le_sum hm
      _ ≤ e * (fiber y).card := by simpa using Nat.mul_le_mul_right (fiber y).card hc
    let w' := Function.update w i y
    have eq : (S.filter fun x => ∀ iv ∈ (insert i U), f iv x ≠ w' iv) = A \ fiber y := by
      ext x
      simp only [mem_filter, Finset.forall_mem_insert, mem_sdiff, A, fiber]
      have H : (∀ j ∈ U, f j x ≠ w' j) ↔ (∀ j ∈ U, f j x ≠ w j) := by
        apply forall_congr'; intro j; apply forall_congr'; intro hj
        rw [show w' j = w j from Function.update_of_ne (show j ≠ i from fun E => hi (E ▸ hj)) ..]
      rw [H, show w' i = y from Function.update_self ..]
      tauto
    have hsize := card_sdiff_of_subset (filter_subset (fun x => f i x = y) A)
    have hle := card_le_card (filter_subset (fun x => f i x = y) A)
    change _ = A.card - (fiber y).card at hsize
    change (fiber y).card ≤ A.card at hle
    have hr : (0 : ℝ) < e := by exact_mod_cast he
    refine ⟨w', fun j => by by_cases h : j = i <;> simp [w', h, hw, hy], ?_, ?_⟩
    · rw [eq, hsize, card_insert_of_notMem hi]
      change A.card ≤ _ at hlin
      by_cases h : (fiber y).card = 0
      · have hzero : A.card = 0 := by simpa only [h, mul_zero, Nat.le_zero] using hmul
        simp [hzero]
      · omega
    · rw [eq, hsize, Nat.cast_sub hle, card_insert_of_notMem hi, Nat.cast_add_one]
      have hreal : (A.card : ℝ) ≤ (e : ℝ) * (fiber y).card := by exact_mod_cast hmul
      have hfrac := (div_le_iff₀ hr).mpr (mul_comm (e : ℝ) _ ▸ hreal)
      have hfac := Real.add_one_le_exp (-(1 : ℝ) / e)
      calc (A.card : ℝ) - (fiber y).card ≤ (A.card : ℝ) * (1 - 1 / e) := by
            rw [mul_sub, mul_one, mul_one_div]; linarith
        _ ≤ (A.card : ℝ) * exp (-1 / e) := mul_le_mul_of_nonneg_left
            (by simpa only [neg_div, sub_eq_add_neg, add_comm] using hfac) (by positivity)
        _ ≤ ((S.card : ℝ) * exp (-(U.card : ℝ) / e)) * exp (-1 / e) :=
            mul_le_mul_of_nonneg_right hexp (exp_pos _).le
        _ = (S.card : ℝ) * exp (-((U.card : ℝ) + 1) / e) := by
            rw [mul_assoc, ← exp_add]; congr 2; ring

theorem cover [Fintype α] [Nonempty α] (f : ℕ → α → β) (R : Finset β) (hR : R.Nonempty)
    {e : ℕ} (he : 0 < e) (hc : R.card ≤ e) (hf : ∀ i x, f i x ∈ R)
    (hn : e ≤ Fintype.card α) (T : Finset ℕ)
    (hT : (e : ℝ) * (1 + log ((Fintype.card α : ℝ) / e)) ≤ T.card) :
    ∃ w : ℕ → β, (∀ i, w i ∈ R) ∧ ∀ x, ∃ i ∈ T, f i x = w i := by
  classical
  let N := Fintype.card α
  let L := (e : ℝ) * log ((N : ℝ) / e)
  let k := ⌈L⌉₊
  have hpos : (0 : ℝ) < e := by exact_mod_cast he
  have hN : (0 : ℝ) < N := by exact_mod_cast he.trans_le hn
  have hL : 0 ≤ L := mul_nonneg hpos.le (log_nonneg ((one_le_div hpos).mpr (by exact_mod_cast hn)))
  have hTk : k + e ≤ T.card := by
    have h : L + (e : ℝ) ≤ T.card := by dsimp [L, N]; linarith
    simpa only [k, Nat.ceil_add_natCast hL] using (show ⌈L + (e : ℝ)⌉₊ ≤ T.card from Nat.ceil_le.mpr h)
  obtain ⟨U, hUT, hk⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
  obtain ⟨u, hu, _, hcount⟩ := thin f R hR he hc hf U univ
  let A := (univ.filter fun x => ∀ iv ∈ U, f iv x ≠ u iv)
  have hA : A.card ≤ e := by
    have hkl : L ≤ (k : ℝ) := Nat.le_ceil _
    have hx : -(k : ℝ) / e ≤ -log ((N : ℝ) / e) := by
      apply (div_le_iff₀ hpos).mpr; dsimp [L] at hkl; linarith
    have hc' : (A.card : ℝ) ≤ (N : ℝ) * exp (-(k : ℝ) / e) := by simpa [A, N, hk] using hcount
    have hend : (N : ℝ) * exp (-log ((N : ℝ) / e)) = e := by
      rw [exp_neg, exp_log (div_pos hN hpos)]; field_simp
    exact_mod_cast hc'.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) hN.le).trans_eq hend)
  obtain ⟨v, hv, hc', _⟩ := thin f R hR he hc hf (T \ U) A
  rw [card_sdiff_of_subset hUT, hk] at hc'
  have hem : (A.filter fun x => ∀ iv ∈ (T \ U), f iv x ≠ v iv) = ∅ := card_eq_zero.mp (by omega)
  refine ⟨fun i => if i ∈ U then u i else v i, fun i => by by_cases h : i ∈ U <;> simp [h, hu, hv], ?_⟩
  intro x
  by_contra! h
  have hx : x ∈ A := by
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i hi; simpa [hi] using h i (hUT hi)
  have hx' : x ∈ (A.filter fun x => ∀ iv ∈ (T \ U), f iv x ≠ v iv) := by
    apply mem_filter.mpr ⟨hx, ?_⟩
    intro i hi; obtain ⟨h1, h2⟩ := mem_sdiff.mp hi
    simpa [h2] using h i h1
  rw [hem] at hx'
  simp at hx'


theorem addChar_prod {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) (g : ℕ → G)
    (I : Finset ℕ) :
    (∏ i ∈ I, ψ (Additive.ofMul (g i))) = ψ (Additive.ofMul (∏ i ∈ I, g i)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, ofMul_mul, AddChar.map_add_eq_mul]

theorem davenport (G : Type) [CommGroup G] [Finite G] (T : Finset ℕ) (g : ℕ → G)
    (hT : (Monoid.exponent G : ℝ) * (1 + log ((Nat.card G : ℝ) / (Monoid.exponent G : ℝ))) ≤ T.card) :
    ∃ I ⊆ T, I.Nonempty ∧ ∏ i ∈ I, g i = 1 := by
  classical
  let _ := Fintype.ofFinite G
  let e := Monoid.exponent G
  have hd : e ∣ Fintype.card G := Group.exponent_dvd_card
  have he : 0 < e := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
  let R := Polynomial.nthRootsFinset e (1 : ℂ)
  have hR : R.Nonempty := ⟨1, (Polynomial.mem_nthRootsFinset he _).mpr (one_pow _)⟩
  have hcard : R.card ≤ e := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots e 1)
  let f (i : ℕ) (ψ : AddChar (Additive G) ℂ) := ψ (Additive.ofMul (g i))
  have hf (i : ℕ) (ψ : AddChar (Additive G) ℂ) : f i ψ ∈ R := by
    apply (Polynomial.mem_nthRootsFinset he _).mpr
    change (ψ (Additive.ofMul (g i))) ^ Monoid.exponent G = 1
    rw [← AddChar.map_nsmul_eq_pow, ← ofMul_pow, Monoid.pow_exponent_eq_one, ofMul_one,
      AddChar.map_zero_eq_one]
  have hdim : Fintype.card (AddChar (Additive G) ℂ) = Nat.card G := by
    rw [Nat.card_eq_fintype_card, AddChar.card_eq]
    exact Fintype.card_congr Additive.ofMul.symm
  have hle : e ≤ Fintype.card (AddChar (Additive G) ℂ) := by
    rw [hdim, Nat.card_eq_fintype_card]; exact Nat.le_of_dvd Fintype.card_pos hd
  obtain ⟨w, hw, hcover⟩ := cover f R hR he hcard hf hle T (by rwa [hdim])
  have hnz (i : ℕ) : w i ≠ 0 := by
    have eq := (Polynomial.mem_nthRootsFinset he _).mp (hw i)
    rintro hz
    simp [hz, zero_pow he.ne'] at eq
  let b (i : ℕ) := -(w i)⁻¹
  have kill (ψ : AddChar (Additive G) ℂ) : ∏ i ∈ T, (1 + b i * f i ψ) = 0 := by
    obtain ⟨i, hi, equal⟩ := hcover ψ
    exact prod_eq_zero hi (by simp [b, equal, hnz i])
  by_contra! hfree
  have orth (I : Finset ℕ) (hI : I ∈ T.powerset) :
      (∑ ψ : AddChar (Additive G) ℂ, ∏ i ∈ I, (b i * f i ψ)) = if I = ∅ then (Fintype.card G : ℂ) else 0 := by
    by_cases hi : I = ∅
    · simp [hi, hdim, Nat.card_eq_fintype_card]
    · have hg := hfree I (mem_powerset.mp hI) (nonempty_iff_ne_empty.mpr hi)
      have H (ψ : AddChar (Additive G) ℂ) : (∏ i ∈ I, f i ψ) = ψ (Additive.ofMul (∏ i ∈ I, g i)) :=
        addChar_prod ψ g I
      simp_rw [prod_mul_distrib, H]
      rw [← mul_sum, AddChar.sum_apply_eq_ite]
      have h0 : Additive.ofMul (∏ i ∈ I, g i) ≠ 0 := hg
      rw [if_neg h0, if_neg hi, mul_zero]
  have hall : (∑ ψ : AddChar (Additive G) ℂ, ∏ i ∈ T, (1 + b i * f i ψ)) = (Fintype.card G : ℂ) := by
    simp_rw [prod_one_add]
    rw [sum_comm, sum_congr rfl orth]
    simp
  simp only [kill, sum_const_zero] at hall
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hall.symm

end Mesh1057

namespace AGP1057
open Finset Filter

lemma korselt_sufficient (n : ℕ) (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)) : IsCarmichael n := by
  intro b hb hcop
  refine ⟨?_, hnp, hn⟩
  unfold Nat.ProbablePrime
  have hpow : 1 ≤ b ^ (n - 1) := Nat.one_le_pow _ _ hb
  have key : ∀ p ∈ n.primeFactors, p ∣ b ^ (n - 1) - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have := Fact.mk hpp
    obtain ⟨k, hk⟩ := hdvd p hpp hpn
    have hb0 : (b : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hpb
      have hg := Nat.dvd_gcd hpn hpb
      rw [Nat.Coprime.gcd_eq_one hcop] at hg
      exact hpp.not_dvd_one hg
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow, Nat.cast_pow, hk, pow_mul,
      ZMod.pow_card_sub_one_eq_one hb0, one_pow, Nat.cast_one, sub_self]
  have hprod := Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) key
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at hprod

lemma mem_of_prime_dvd_prod {I : Finset ℕ} (hI : ∀ q ∈ I, q.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ I, q) : p ∈ I := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hI q hq)).1 hpq]

lemma squarefree_prod_primes {I : Finset ℕ} (hI : ∀ q ∈ I, q.Prime) :
    Squarefree (∏ q ∈ I, q) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpI : p ∈ I := mem_of_prime_dvd_prod hI hp (dvd_trans (Dvd.intro p rfl) hpp)
  rw [← Finset.mul_prod_erase I (fun q => q) hpI] at hpp
  have h2 : p ∣ ∏ q ∈ I.erase p, q :=
    Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
  have hmem := mem_of_prime_dvd_prod (fun q hq => hI q (Finset.mem_of_mem_erase hq)) hp h2
  simp at hmem

lemma coprime_prod_primes {Q : Finset ℕ} (k : ℕ) (h : ∀ q ∈ Q, Nat.Coprime k q) :
    Nat.Coprime k (∏ q ∈ Q, q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    exact (h q (Finset.mem_insert_self q s)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

lemma exponent_zmod_units_dvd {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {W : ℕ} (hW : ∀ q ∈ Q, (q - 1) ∣ W) :
    Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ ∣ W := by
  set L := ∏ q ∈ Q, q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ q hq).pos
  have : NeZero L := ⟨hLpos.ne'⟩
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u => ?_
  let a : ℕ := (u : ZMod L).val + L
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hpow1 : 1 ≤ a ^ W := Nat.one_le_pow W a ha1
  have ha_cast : (a : ZMod L) = (u : ZMod L) := by
    dsimp [a]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hcop : Nat.Coprime (u : ZMod L).val L := ZMod.val_coe_unit_coprime u
  have hdvd_each : ∀ q ∈ Q, q ∣ a ^ W - 1 := by
    intro q hq
    have hqp : q.Prime := hQ q hq
    have : Fact q.Prime := ⟨hqp⟩
    have hqL : q ∣ L := Finset.dvd_prod_of_mem _ hq
    obtain ⟨m, hm⟩ := hW q hq
    have ha0 : (a : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hqa
      obtain ⟨c₁, hc₁⟩ : q ∣ (u : ZMod L).val + L := hqa
      have ⟨c₂, hc₂⟩ := hqL
      have hval_dvd : q ∣ (u : ZMod L).val := by
        refine ⟨c₁ - c₂, ?_⟩
        rw [Nat.mul_sub]
        omega
      have hg := Nat.dvd_gcd hval_dvd hqL
      rw [hcop.gcd_eq_one] at hg
      exact hqp.not_dvd_one hg
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow1, Nat.cast_pow, hm, pow_mul,
      ZMod.pow_card_sub_one_eq_one ha0, one_pow, Nat.cast_one, sub_self]
  have hL_dvd : L ∣ a ^ W - 1 :=
    Finset.prod_primes_dvd _ (fun q hq => (hQ q hq).prime) hdvd_each
  have hz : ((a ^ W - 1 : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hL_dvd
  rw [Nat.cast_sub hpow1, Nat.cast_pow, ha_cast, Nat.cast_one, sub_eq_zero] at hz
  apply Units.ext
  push_cast
  exact hz

lemma exponent_zmod_units_le {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {W : ℕ} (hWpos : 0 < W) (hW : ∀ q ∈ Q, (q - 1) ∣ W) :
    Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ ≤ W :=
  Nat.le_of_dvd hWpos (exponent_zmod_units_dvd hQ hW)

lemma davenport_threshold_zmod_le {L W : ℕ} (hL : 1 ≤ L)
    (hW : Monoid.exponent (ZMod L)ˣ ≤ W) :
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
        (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))
      ≤ (W : ℝ) * (1 + Real.log (L : ℝ)) := by
  have : NeZero L := ⟨by omega⟩
  set e := Monoid.exponent (ZMod L)ˣ
  have hcard_pos : 0 < Nat.card (ZMod L)ˣ := Nat.card_pos
  have hdvd : e ∣ Nat.card (ZMod L)ˣ := Group.exponent_dvd_nat_card
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hdvd hcard_pos
  have he_le_card : e ≤ Nat.card (ZMod L)ˣ := Nat.le_of_dvd hcard_pos hdvd
  have hcard_le_L : Nat.card (ZMod L)ˣ ≤ L := calc
    Nat.card (ZMod L)ˣ = Fintype.card (ZMod L)ˣ := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Fin L) := by
        refine Fintype.card_le_of_injective
          (fun u : (ZMod L)ˣ => ⟨(u : ZMod L).val, ZMod.val_lt (u : ZMod L)⟩) fun u₁ u₂ h => ?_
        have hv : (u₁ : ZMod L).val = (u₂ : ZMod L).val := Fin.mk.inj h
        apply Units.ext
        rw [← ZMod.natCast_zmod_val (u₁ : ZMod L), ← ZMod.natCast_zmod_val (u₂ : ZMod L), hv]
    _ = L := Fintype.card_fin L
  have heR_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have heR_one : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
  have hquot_ge_one : (1 : ℝ) ≤ (Nat.card (ZMod L)ˣ : ℝ) / (e : ℝ) :=
    (one_le_div heR_pos).mpr (by exact_mod_cast he_le_card)
  have hquot_le_L : (Nat.card (ZMod L)ˣ : ℝ) / (e : ℝ) ≤ (L : ℝ) :=
    (div_le_self (by positivity) heR_one).trans (by exact_mod_cast hcard_le_L)
  have hlog_nonneg : 0 ≤ Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (e : ℝ)) :=
    Real.log_nonneg hquot_ge_one
  have hlog_le : Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (e : ℝ)) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by linarith) hquot_le_L
  exact mul_le_mul (by exact_mod_cast hW) (by linarith) (by linarith) (by positivity)

lemma primesCongruentOneCount_split (d : ℕ) {Y X : ℕ} (hYX : Y ≤ X) :
    ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card =
      ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card +
        ((Finset.Ioc Y X).filter fun k => (d * k + 1).Prime).card := by
  classical
  have hunion : Finset.Ioc 0 X = Finset.Ioc 0 Y ∪ Finset.Ioc Y X := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime)
      ((Finset.Ioc Y X).filter fun k => (d * k + 1).Prime) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm1 hm2
    omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

lemma coprime_shifted_prime_sieve {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (d : ℕ) {Y X : ℕ} (hYX : Y ≤ X) :
    ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card ≤
      ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card +
        (((Finset.Ioc Y X).filter fun k => Nat.Coprime k (∏ q ∈ Q, q)).filter
          fun k => (d * k + 1).Prime).card +
        ∑ q ∈ Q, ((Finset.Ioc 0 (X / q)).filter fun m => ((d * q) * m + 1).Prime).card := by
  classical
  rw [primesCongruentOneCount_split d hYX, add_assoc]
  refine Nat.add_le_add_left ?_ _
  let A := (Finset.Ioc Y X).filter fun k => (d * k + 1).Prime
  let Good := ((Finset.Ioc Y X).filter fun k => Nat.Coprime k (∏ q ∈ Q, q)).filter
    fun k => (d * k + 1).Prime
  let Bad (q : ℕ) := ((Finset.Ioc 0 (X / q)).filter fun m => (d * q * m + 1).Prime).image
    fun m => q * m
  have hsub : A ⊆ Good ∪ Q.biUnion Bad := by
    intro k hk
    obtain ⟨hkIoc, hkp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkY, hkX⟩ := Finset.mem_Ioc.mp hkIoc
    by_cases hcop : Nat.Coprime k (∏ q ∈ Q, q)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkIoc, hcop⟩, hkp⟩)
    · refine Finset.mem_union_right _ ?_
      have hex : ∃ q ∈ Q, q ∣ k := by
        by_contra hnone
        apply hcop
        refine coprime_prod_primes k fun q hq => ?_
        have hndvd : ¬ q ∣ k := fun hd => hnone ⟨q, hq, hd⟩
        exact ((Nat.Prime.coprime_iff_not_dvd (hQ q hq)).mpr hndvd).symm
      obtain ⟨q, hqQ, m, rfl⟩ := hex
      have hqp : q.Prime := hQ q hqQ
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        simp [hm0'] at hkY
      have hm_le : m ≤ X / q :=
        (Nat.le_div_iff_mul_le hqp.pos).mpr (by rw [mul_comm]; exact hkX)
      refine Finset.mem_biUnion.mpr ⟨q, hqQ, Finset.mem_image.mpr ⟨m, ?_, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_pos, hm_le⟩, ?_⟩
      rwa [mul_assoc]
  calc A.card
    _ ≤ (Good ∪ Q.biUnion Bad).card := Finset.card_le_card hsub
    _ ≤ Good.card + (Q.biUnion Bad).card := Finset.card_union_le _ _
    _ ≤ Good.card + ∑ q ∈ Q, (Bad q).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ Good.card + ∑ q ∈ Q, ((Finset.Ioc 0 (X / q)).filter fun m => ((d * q) * m + 1).Prime).card := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun q _ => ?_) _
        exact Finset.card_image_le

lemma agp_pigeonhole_prime_set {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {W B : ℕ} (hWpos : 0 < W) (hW : ∀ q ∈ Q, (q - 1) ∣ W)
    {K D : Finset ℕ} (hKne : K.Nonempty)
    (hK : ∀ k ∈ K, 0 < k ∧ Nat.Coprime k (∏ q ∈ Q, q) ∧ ∀ q ∈ Q, q ≤ k)
    (hD : ∀ d ∈ D, 0 < d ∧ d < (∏ q ∈ Q, q) ∧ d ∣ (∏ q ∈ Q, q))
    (hB : (W : ℝ) * (1 + Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ (B : ℝ))
    (havg : K.card * B ≤ ∑ d ∈ D, (K.filter fun k => (d * k + 1).Prime).card) :
    ∃ k : ℕ, Nat.Coprime k (∏ q ∈ Q, q) ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ k * (∏ q ∈ Q, q) ∧ k ∣ p - 1 ∧
        (p - 1) ∣ k * (∏ q ∈ Q, q) ∧ ¬ (∏ q ∈ Q, q) ∣ p - 1) ∧
      (Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ : ℝ) *
          (1 + Real.log ((Nat.card (ZMod (∏ q ∈ Q, q))ˣ : ℝ) /
            (Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ : ℝ)))
        ≤ (T.card : ℝ) := by
  classical
  set L := ∏ q ∈ Q, q
  have hLpos : 1 ≤ L := Finset.prod_pos fun q hq => (hQ q hq).pos
  have : NeZero L := ⟨by omega⟩
  have hswap : (∑ d ∈ D, (K.filter fun k => (d * k + 1).Prime).card) =
      ∑ k ∈ K, (D.filter fun d => (d * k + 1).Prime).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap] at havg
  have hex_k : ∃ k ∈ K, B ≤ (D.filter fun d => (d * k + 1).Prime).card := by
    by_contra! hlt
    have hsum_lt : (∑ k ∈ K, (D.filter fun d => (d * k + 1).Prime).card) < ∑ _k ∈ K, B :=
      Finset.sum_lt_sum_of_nonempty hKne hlt
    rw [Finset.sum_const, smul_eq_mul] at hsum_lt
    omega
  obtain ⟨k, hkK, hkB⟩ := hex_k
  obtain ⟨hkpos, hkcop, hkQ⟩ := hK k hkK
  let Dk := D.filter fun d => (d * k + 1).Prime
  let T := Dk.image fun d => d * k + 1
  have hinj : Function.Injective (fun d : ℕ => d * k + 1) := by
    intro d₁ d₂ heq
    have hmul : d₁ * k = d₂ * k := by dsimp at heq; omega
    exact Nat.eq_of_mul_eq_mul_right hkpos hmul
  have hTcard : T.card = Dk.card := Finset.card_image_of_injective Dk hinj
  refine ⟨k, hkcop, T, ?_, ?_⟩
  · intro p hpT
    obtain ⟨d, hdDk, rfl⟩ := Finset.mem_image.mp hpT
    obtain ⟨hdD, hdp⟩ := Finset.mem_filter.mp hdDk
    obtain ⟨hdpos, hdlt, hdL⟩ := hD d hdD
    have hdk_gt : k < d * k + 1 := by
      have h1k : 1 * k ≤ d * k := Nat.mul_le_mul_right k hdpos
      omega
    refine ⟨hdp, ?_, ?_, ?_, ?_⟩
    · intro hdvd_kL
      rcases hdp.prime.dvd_mul.mp hdvd_kL with hpk | hpL
      · have hle := Nat.le_of_dvd hkpos hpk
        omega
      · have hpQ : d * k + 1 ∈ Q := mem_of_prime_dvd_prod hQ hdp hpL
        have hle := hkQ (d * k + 1) hpQ
        omega
    · refine ⟨d, ?_⟩
      rw [mul_comm]
      omega
    · obtain ⟨m, hm⟩ := hdL
      refine ⟨m, ?_⟩
      have hsub : d * k + 1 - 1 = d * k := by omega
      rw [hsub, hm]
      ring
    · intro hLdvd
      have hsub : d * k + 1 - 1 = d * k := by omega
      rw [hsub] at hLdvd
      let u : (ZMod L)ˣ := ZMod.unitOfCoprime k hkcop
      have hz : ((d * k : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hLdvd
      have hu_coe : (u : ZMod L) = (k : ZMod L) := ZMod.coe_unitOfCoprime k hkcop
      rw [Nat.cast_mul, ← hu_coe] at hz
      have hd0 : (d : ZMod L) = 0 := calc
        (d : ZMod L) = (d : ZMod L) * ((u : ZMod L) * (↑u⁻¹ : ZMod L)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ((d : ZMod L) * (u : ZMod L)) * (↑u⁻¹ : ZMod L) := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hz, zero_mul]
      have hLd : L ∣ d := (ZMod.natCast_eq_zero_iff _ _).mp hd0
      have hle := Nat.le_of_dvd hdpos hLd
      omega
  · have hexp_le : Monoid.exponent (ZMod L)ˣ ≤ W := exponent_zmod_units_le hQ hWpos hW
    have hdav_le := davenport_threshold_zmod_le hLpos hexp_le
    have hBT : (B : ℝ) ≤ (T.card : ℝ) := by
      rw [hTcard]
      exact_mod_cast hkB
    exact hdav_le.trans (hB.trans hBT)

lemma agp_prime_production
    (hin : ∀ M : ℕ, ∃ (Q D : Finset ℕ) (W B Y X : ℕ),
        (∀ q ∈ Q, q.Prime) ∧
        M < ∏ q ∈ Q, q ∧
        0 < W ∧ (∀ q ∈ Q, (q - 1) ∣ W) ∧
        (∀ d ∈ D, 0 < d ∧ d < ∏ q ∈ Q, q ∧ d ∣ ∏ q ∈ Q, q) ∧
        Y < X ∧
        (∀ q ∈ Q, q ≤ Y) ∧
        (W : ℝ) * (1 + Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ (B : ℝ) ∧
        (X - Y) * B +
            (∑ d ∈ D, ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card) +
            (∑ d ∈ D, ∑ q ∈ Q, ((Finset.Ioc 0 (X / q)).filter fun m => ((d * q) * m + 1).Prime).card)
          ≤ ∑ d ∈ D, ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card) (M : ℕ) :
    ∃ k L : ℕ, M < L ∧ Nat.Coprime k L ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ (p - 1) ∣ k * L ∧ ¬ L ∣ p - 1) ∧
      (Monoid.exponent (ZMod L)ˣ : ℝ) *
          (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))
        ≤ (T.card : ℝ) := by
  classical
  obtain ⟨Q, D, W, B, Y, X, hQ, hML, hWpos, hW, hD, hYltX, hqY, hB, hsieve⟩ :=
    hin M
  set L := ∏ q ∈ Q, q
  have hYX : Y ≤ X := by omega
  let K := (Finset.Ioc Y X).filter fun k => Nat.Coprime k L
  have hKcard : K.card ≤ X - Y :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hKprops : ∀ k ∈ K, 0 < k ∧ Nat.Coprime k L ∧ ∀ q ∈ Q, q ≤ k := by
    intro k hk
    obtain ⟨hkIoc, hkcop⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkY, _⟩ := Finset.mem_Ioc.mp hkIoc
    refine ⟨by omega, hkcop, fun q hq => (hqY q hq).trans (by omega)⟩
  have hsum_sieve : ∑ d ∈ D, ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card ≤
      (∑ d ∈ D, ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card) +
        (∑ d ∈ D, (K.filter fun k => (d * k + 1).Prime).card) +
        (∑ d ∈ D, ∑ q ∈ Q, ((Finset.Ioc 0 (X / q)).filter fun m => ((d * q) * m + 1).Prime).card) := by
    calc ∑ d ∈ D, ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card
      _ ≤ ∑ d ∈ D, (((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card +
            (K.filter fun k => (d * k + 1).Prime).card +
            ∑ q ∈ Q, ((Finset.Ioc 0 (X / q)).filter fun m => ((d * q) * m + 1).Prime).card) :=
          Finset.sum_le_sum fun d _ => coprime_shifted_prime_sieve hQ d hYX
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hKB : K.card * B ≤ (X - Y) * B := Nat.mul_le_mul_right B hKcard
  have havg : K.card * B ≤ ∑ d ∈ D, (K.filter fun k => (d * k + 1).Prime).card := by omega
  have hB1 : 1 ≤ B := by
    have hLpos : 1 ≤ L := Finset.prod_pos fun q hq => (hQ q hq).pos
    have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hLpos)
    have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
    have hreal : (1 : ℝ) ≤ (B : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hW1) hlog]
    exact_mod_cast hreal
  have hKne : K.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∑ d ∈ D, (K.filter fun k => (d * k + 1).Prime).card = 0 := by
      simp [hne]
    have hpos : 1 ≤ (X - Y) * B := Nat.mul_pos (by omega) hB1
    omega
  obtain ⟨k, hkcop, T, hT, hcard⟩ :=
    agp_pigeonhole_prime_set hQ hWpos hW hKne hKprops hD hB havg
  exact ⟨k, L, hML, hkcop, T, hT, hcard⟩

lemma exists_carmichael_gt
    (hin : ∀ M : ℕ, ∃ (Q D : Finset ℕ) (W B Y X : ℕ),
        (∀ q ∈ Q, q.Prime) ∧
        M < ∏ q ∈ Q, q ∧
        0 < W ∧ (∀ q ∈ Q, (q - 1) ∣ W) ∧
        (∀ d ∈ D, 0 < d ∧ d < ∏ q ∈ Q, q ∧ d ∣ ∏ q ∈ Q, q) ∧
        Y < X ∧
        (∀ q ∈ Q, q ≤ Y) ∧
        (W : ℝ) * (1 + Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ (B : ℝ) ∧
        (X - Y) * B +
            (∑ d ∈ D, ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card) +
            (∑ d ∈ D, ∑ q ∈ Q, ((Finset.Ioc 0 (X / q)).filter fun m => ((d * q) * m + 1).Prime).card)
          ≤ ∑ d ∈ D, ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card) (M : ℕ) : ∃ n, M < n ∧ IsCarmichael n := by
  obtain ⟨k, L, hML, hkL, T, hT, hcard⟩ := agp_prime_production hin M
  have : NeZero L := ⟨by omega⟩
  have hcop : ∀ p ∈ T, Nat.Coprime p L := by
    intro p hp
    obtain ⟨hpp, hndvd, -⟩ := hT p hp
    exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left k rfl)
      ((Nat.Prime.coprime_iff_not_dvd hpp).2 hndvd)
  classical
  let g : ℕ → (ZMod L)ˣ := fun p =>
    if h : Nat.Coprime p L then ZMod.unitOfCoprime p h else 1
  obtain ⟨I, hIT, hIne, hprod⟩ := Mesh1057.davenport (ZMod L)ˣ T g hcard
  have hIprime : ∀ q ∈ I, q.Prime := fun q hq => (hT q (hIT hq)).1
  set n := ∏ q ∈ I, q with hn
  have hnL : n ≡ 1 [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h1 : ((∏ q ∈ I, g q : (ZMod L)ˣ) : ZMod L) = 1 := by rw [hprod]; rfl
    rw [Units.coe_prod] at h1
    rw [hn, Nat.cast_prod, Nat.cast_one, ← h1]
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [g, dif_pos (hcop q (hIT hq)), ZMod.coe_unitOfCoprime]
  have hnk : n ≡ 1 [MOD k] := by
    rw [← ZMod.natCast_eq_natCast_iff, hn, Nat.cast_prod, Nat.cast_one]
    refine Finset.prod_eq_one fun q hq => ?_
    obtain ⟨hqp, -, hkq, -⟩ := hT q (hIT hq)
    have h1q : 1 ≤ q := hqp.one_lt.le
    have hz : ((q - 1 : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hkq
    rw [Nat.cast_sub h1q, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hnkL : n ≡ 1 [MOD k * L] := (Nat.modEq_and_modEq_iff_modEq_mul hkL).1 ⟨hnk, hnL⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun q hq => (hIprime q hq).ne_zero)
  have hdvd : k * L ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).1 hnkL.symm
  have hdvdL : L ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).1 hnL.symm
  obtain ⟨p, hpI⟩ := hIne
  have hnot_single : ∃ q ∈ I, q ≠ p := by
    by_contra! hcon
    have hIeq : I = {p} := by
      ext q; constructor
      · intro hq; simp [hcon q hq]
      · intro hq; rw [Finset.mem_singleton] at hq; rw [hq]; exact hpI
    have heq : n = p := by rw [hn, hIeq, Finset.prod_singleton]
    exact (hT p (hIT hpI)).2.2.2.2 (heq ▸ hdvdL)
  obtain ⟨q, hqI, hqp⟩ := hnot_single
  have hpn : p ∣ n := Finset.dvd_prod_of_mem _ hpI
  have hqn : q ∣ n := Finset.dvd_prod_of_mem _ hqI
  have hp1 : 1 < p := (hIprime p hpI).one_lt
  have hnpos : 0 < n := hn1
  have hn_gt : 1 < n := lt_of_lt_of_le hp1 (Nat.le_of_dvd hnpos hpn)
  have hnotprime : ¬ n.Prime := by
    intro hnp
    have e1 := (Nat.prime_dvd_prime_iff_eq (hIprime p hpI) hnp).1 hpn
    have e2 := (Nat.prime_dvd_prime_iff_eq (hIprime q hqI) hnp).1 hqn
    exact hqp (e2.trans e1.symm)
  refine ⟨n, ?_, korselt_sufficient n hn_gt hnotprime (squarefree_prod_primes hIprime) ?_⟩
  · have hpos : 0 < n - 1 := by omega
    have hle := Nat.le_of_dvd hpos hdvdL
    omega
  · intro r hr hrn
    have hrI := mem_of_prime_dvd_prod hIprime hr hrn
    exact dvd_trans (hT r (hIT hrI)).2.2.2.1 hdvd

lemma carmichael_infinite
    (hin : ∀ M : ℕ, ∃ (Q D : Finset ℕ) (W B Y X : ℕ),
        (∀ q ∈ Q, q.Prime) ∧
        M < ∏ q ∈ Q, q ∧
        0 < W ∧ (∀ q ∈ Q, (q - 1) ∣ W) ∧
        (∀ d ∈ D, 0 < d ∧ d < ∏ q ∈ Q, q ∧ d ∣ ∏ q ∈ Q, q) ∧
        Y < X ∧
        (∀ q ∈ Q, q ≤ Y) ∧
        (W : ℝ) * (1 + Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ (B : ℝ) ∧
        (X - Y) * B +
            (∑ d ∈ D, ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card) +
            (∑ d ∈ D, ∑ q ∈ Q, ((Finset.Ioc 0 (X / q)).filter fun m => ((d * q) * m + 1).Prime).card)
          ≤ ∑ d ∈ D, ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card) : {n : ℕ | IsCarmichael n}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, hc⟩ := exists_carmichael_gt hin B
  exact absurd (hB hc) (not_le.2 hn)

lemma reduce (h : {n : ℕ | IsCarmichael n}.Infinite) :
    Tendsto Erdos1057.carmichaelCounting atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨s, hs, hcard⟩ := h.exists_subset_card_eq (⌈b⌉₊)
  refine ⟨((s.sup id : ℕ) : ℝ), fun x hx => ?_⟩
  have hsub : (s : Set ℕ) ⊆ {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} := by
    intro n hn
    refine ⟨hs hn, le_trans ?_ hx⟩
    exact_mod_cast Finset.le_sup (f := id) hn
  have hfin : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.Finite := by
    apply (Set.finite_Iic ⌊x⌋₊).subset
    intro n hn
    exact Nat.le_floor hn.2
  have hnc := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hcard] at hnc
  unfold Erdos1057.carmichaelCounting
  calc b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    _ ≤ _ := by exact_mod_cast hnc

end AGP1057

/-- Prachar-type step (AGP Section 3): many primes `q` with `q - 1` dividing one small `W`. -/
def H1 : Prop :=
  ∀ M N : ℕ, ∃ (Q : Finset ℕ) (W : ℕ),
    (∀ q ∈ Q, q.Prime) ∧ M < ∏ q ∈ Q, q ∧ N ≤ Q.card ∧ 0 < W ∧ (∀ q ∈ Q, (q - 1) ∣ W) ∧
    (1 + Real.log W) ^ 3 ≤ (Q.card : ℝ) ∧ ∀ q ∈ Q, Q.card ^ 2 ≤ q

/-- Second AGP averaging step (AGP Section 4): for such `Q`, primes `d k + 1` with `d` a proper
divisor of `L = ∏ Q` are frequent enough, on average over `k`, beyond the coprimality sieve. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (Q : Finset ℕ) (W : ℕ), (∀ q ∈ Q, q.Prime) → N ≤ Q.card → 0 < W →
    (∀ q ∈ Q, (q - 1) ∣ W) → (1 + Real.log W) ^ 3 ≤ (Q.card : ℝ) → (∀ q ∈ Q, Q.card ^ 2 ≤ q) →
    ∃ (D : Finset ℕ) (B Y X : ℕ),
      (∀ d ∈ D, 0 < d ∧ d < ∏ q ∈ Q, q ∧ d ∣ ∏ q ∈ Q, q) ∧
      Y < X ∧
      (∀ q ∈ Q, q ≤ Y) ∧
      (W : ℝ) * (1 + Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ (B : ℝ) ∧
      (X - Y) * B +
          (∑ d ∈ D, ((Finset.Ioc 0 Y).filter fun m => (d * m + 1).Prime).card) +
          (∑ d ∈ D, ∑ q ∈ Q,
            ((Finset.Ioc 0 (X / q)).filter fun m => (d * q * m + 1).Prime).card)
        ≤ ∑ d ∈ D, ((Finset.Ioc 0 X).filter fun m => (d * m + 1).Prime).card

theorem main : H1 → H2 → type_of% @Erdos1057.erdos_1057.variants.agp_infinite := by
  intro h1 h2
  refine AGP1057.reduce (AGP1057.carmichael_infinite ?_)
  intro M
  obtain ⟨N, hN⟩ := h2
  obtain ⟨Q, W, hQ, hML, hNQ, hWpos, hW, hlog, hbig⟩ := h1 M N
  obtain ⟨D, B, Y, X, hD, hYX, hqY, hB, hineq⟩ := hN Q W hQ hNQ hWpos hW hlog hbig
  exact ⟨Q, D, W, B, Y, X, hQ, hML, hWpos, hW, hD, hYX, hqY, hB, hineq⟩

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3
