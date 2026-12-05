import OMAReductions.R_OeisA34693_exists_k_R2
import Mathlib

/-! Bounds for prime bases, using the distributions of square and cube roots of unity. -/

namespace OMA.A34693H2

private noncomputable def roots (e n : ℕ) : ℕ := Nat.card (rootsOfUnity e (ZMod n))

private lemma roots_one (e : ℕ) : roots e 1 = 1 := by
  unfold roots
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

private lemma roots_mul_le (e m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    roots e (m * n) ≤ roots e m * roots e n := by
  let E := ZMod.chineseRemainder h
  let f := RingHom.fst (ZMod m) (ZMod n) |>.comp E.toRingHom
  let g := RingHom.snd (ZMod m) (ZMod n) |>.comp E.toRingHom
  rw [roots, roots, roots, ← Nat.card_prod]
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  exact Nat.card_le_card_of_injective
    (fun x ↦ (restrictRootsOfUnity f e x, restrictRootsOfUnity g e x)) (by
      intro x y hxy
      apply rootsOfUnity.coe_injective
      apply E.injective
      exact Prod.ext
        (congrArg (fun a : rootsOfUnity e (ZMod m) × _ ↦ a.1.val.val) hxy)
        (congrArg (fun a : _ × rootsOfUnity e (ZMod n) ↦ a.2.val.val) hxy))

private lemma roots_eq_gcd (e n : ℕ) [NeZero n] [IsCyclic (ZMod n)ˣ] :
    roots e n = (Nat.totient n).gcd e := by
  rw [roots, rootsOfUnity_eq_ker, IsCyclic.card_powMonoidHom_ker,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private lemma roots_le_totient (e n : ℕ) [NeZero n] : roots e n ≤ n.totient := by
  rw [roots, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

private lemma roots_le_one_of_coprime (e n : ℕ) [NeZero n] (h : n.totient.Coprime e) :
    roots e n ≤ 1 := by
  unfold roots
  suffices Subsingleton (rootsOfUnity e (ZMod n)) from (Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨1⟩⟩).le
  refine ⟨fun x y ↦ ?_⟩
  have only_one (x : rootsOfUnity e (ZMod n)) : x = 1 := by
    apply Subtype.ext
    change x.val = 1
    apply orderOf_eq_one_iff.mp
    have h₁ := orderOf_dvd_natCard (x : (ZMod n)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h₁
    have h₂ := orderOf_dvd_of_pow_eq_one ((mem_rootsOfUnity _ _).mp x.prop)
    exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂)
  rw [only_one x, only_one y]

private lemma square_two_pow (k : ℕ) : roots 2 (2 ^ (k + 3)) ≤ 4 := by
  let : NeZero (2 ^ (k + 3)) := ⟨by positivity⟩
  let G := (ZMod (2 ^ (k + 3)))ˣ
  have hu : IsUnit (5 : ZMod (2 ^ (k + 3))) := by
    rw [show (5 : ZMod (2 ^ (k + 3))) = ((5 : ℕ) : ZMod (2 ^ (k + 3))) by norm_num,
      ZMod.isUnit_iff_coprime]
    exact (by decide : Nat.Coprime 5 2).pow_right _
  let u : G := hu.unit
  have ho : orderOf u = 2 ^ (k + 1) := by
    rw [← orderOf_injective _ Units.coeHom_injective u]
    change orderOf (↑hu.unit : ZMod (2 ^ (k + 3))) = _
    rw [IsUnit.unit_spec]
    exact ZMod.orderOf_five (k + 1)
  let f : G →* G := powMonoidHom 2
  have hmem : u ^ 2 ∈ f.range := ⟨u, rfl⟩
  let v : f.range := ⟨u ^ 2, hmem⟩
  have hv : orderOf v = 2 ^ k := by
    rw [← orderOf_injective f.range.subtype Subtype.val_injective v]
    change orderOf (u ^ 2) = _
    rw [orderOf_pow, ho, Nat.gcd_eq_right (dvd_pow_self _ (by omega)), pow_succ]
    simp
  have hr : 2 ^ k ≤ Nat.card f.range :=
    Nat.le_of_dvd (Nat.card_pos (α := f.range)) (hv ▸ orderOf_dvd_natCard v)
  have hc := f.ker.card_mul_index
  rw [Subgroup.index_ker, Nat.card_eq_fintype_card (α := G)] at hc
  have htot : Fintype.card G = 4 * 2 ^ k := by
    change Fintype.card (ZMod (2 ^ (k + 3)))ˣ = _
    rw [ZMod.card_units_eq_totient, show k + 3 = (k + 2) + 1 by omega,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp [pow_add, mul_comm]
  rw [htot] at hc
  rw [roots, rootsOfUnity_eq_ker]
  change Nat.card f.ker ≤ 4
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hr).trans hc.le) (by positivity)

private def squareFactor (p a : ℕ) : ℕ :=
  if a = 0 then 1 else
    if p = 2 then if a = 1 then 1 else if a = 2 then 2 else 4 else 2

private def cubeFactor (p a : ℕ) : ℕ :=
  if a = 0 then 1 else
    if p = 3 then if a = 1 then 1 else 3 else if p % 3 = 1 then 3 else 1

private lemma roots_square_le (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    roots 2 (p ^ a) ≤ squareFactor p a := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases h : p = 2
  · subst p
    rcases a with _ | _ | _ | a
    · omega
    · exact (roots_le_totient 2 (2 ^ 1)).trans (by decide)
    · exact (roots_le_totient 2 (2 ^ 2)).trans (by decide)
    · simpa [squareFactor] using square_two_pow a
  · let := ZMod.isCyclic_units_of_prime_pow p hp h a
    rw [roots_eq_gcd, squareFactor, if_neg ha.ne', if_neg h]
    exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)

private lemma roots_cube_le (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    roots 3 (p ^ a) ≤ cubeFactor p a := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases h : p = 3
  · subst p
    by_cases h₁ : a = 1
    · subst a
      let := ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) 1
      rw [roots_eq_gcd]
      decide
    · let := ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) a
      rw [roots_eq_gcd, cubeFactor, if_neg ha.ne', if_pos rfl, if_neg h₁]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)
  · by_cases h₁ : p % 3 = 1
    · have hp2 : p ≠ 2 := by omega
      let := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
      rw [roots_eq_gcd, cubeFactor, if_neg ha.ne', if_neg h, if_pos h₁]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)
    · rw [cubeFactor, if_neg ha.ne', if_neg h, if_neg h₁]
      apply roots_le_one_of_coprime
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [Nat.totient_prime_pow_succ hp]
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.pow_left
        exact hp.coprime_iff_not_dvd.mpr (by
          intro hd
          have he := (Nat.dvd_prime Nat.prime_three).mp hd
          exact he.elim hp.ne_one h)
      · rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
        have := hp.two_le
        omega

private def rootBound (F : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, F p (n.factorization p)

private lemma roots_le_bound (e n : ℕ) (hn : n ≠ 0) (F : ℕ → ℕ → ℕ)
    (hF : ∀ p a, p.Prime → 0 < a → roots e (p ^ a) ≤ F p a) :
    roots e n ≤ rootBound F n := by
  open Finset in
  have prod_bound (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      roots e (∏ p ∈ s, p ^ n.factorization p) ≤
        ∏ p ∈ s, F p (n.factorization p) := by
    induction s using Finset.induction_on with
    | empty => simp [roots_one]
    | @insert p s hp ih =>
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (hs (mem_insert_self ..))
      have hsub : s ⊆ n.primeFactors := fun q hq ↦ hs (mem_insert_of_mem hq)
      have hqprime (q : ℕ) (hq : q ∈ s) : q.Prime :=
        Nat.prime_of_mem_primeFactors (hsub hq)
      have hc : (p ^ n.factorization p).Coprime (∏ q ∈ s, q ^ n.factorization q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq ↦
          ((Nat.coprime_primes hprime (hqprime q hq)).mpr
            (fun he ↦ hp (he ▸ hq))).pow _ _
      rw [prod_insert hp, prod_insert hp]
      apply (roots_mul_le _ _ _ (pow_ne_zero _ hprime.ne_zero)
        (prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hqprime q hq).ne_zero) hc).trans
      exact Nat.mul_le_mul (hF _ _ hprime (hprime.factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors (hs (mem_insert_self ..))))) (ih hsub)
  unfold rootBound
  have h := prod_bound n.primeFactors (Finset.Subset.refl _)
  rwa [← Nat.prod_primeFactors_pow_factorization hn] at h

private def candidates (n : ℕ) : Finset ℕ :=
  (Finset.Ico 2 n).filter (fun p => p.Prime ∧
    (p^4 < n^2 ∨ p^2 ≡ 1 [MOD n] ∨ (p^3 < n^2 ∧ p^3 ≡ 1 [MOD n])))

private def smallPrimes (s : ℕ) : Finset ℕ := (Finset.Icc 2 s).filter Nat.Prime

private def residueRoots (e n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun p ↦ p ^ e ≡ 1 [MOD n])

-- adapted from `prime_modulus_root_bound` in reductions/OeisA34693.exists_k.R2.lean
private lemma residueRoots_le (e n : ℕ) [NeZero e] [NeZero n] :
    (residueRoots e n).card ≤ roots e n := by
  rw [roots, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let f (p : residueRoots e n) : rootsOfUnity e (ZMod n) :=
    rootsOfUnity.mkOfPowEq (p.val : ZMod n) (by
      simpa using (ZMod.natCast_eq_natCast_iff (p.val ^ e) 1 n).mpr
        (Finset.mem_filter.mp p.prop).2)
  apply Nat.card_le_card_of_injective f
  intro p q he
  apply Subtype.ext
  have hp := Finset.mem_range.mp (Finset.mem_filter.mp p.prop).1
  have hq := Finset.mem_range.mp (Finset.mem_filter.mp q.prop).1
  simpa [f, ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] using
    congrArg (fun x : rootsOfUnity e (ZMod n) ↦ x.val.val.val) he

-- adapted from `prime_power_base_bound_prime_modulus` in reductions/OeisA34693.exists_k.R2.lean
private lemma candidates_le (n : ℕ) (hn : n ≠ 0) :
    (candidates n).card ≤
      (smallPrimes n.sqrt).card + rootBound squareFactor n + rootBound cubeFactor n := by
  let : NeZero n := ⟨hn⟩
  have hsub : candidates n ⊆
      (smallPrimes n.sqrt ∪ residueRoots 2 n) ∪ residueRoots 3 n := by
    intro p hp
    obtain ⟨hi, hp, hP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    rcases hP with h₄ | h₂ | ⟨_, h₃⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, Nat.le_sqrt.mpr ?_⟩, hp⟩
      by_contra! hn'
      have := Nat.mul_self_lt_mul_self hn'
      nlinarith
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi, h₂⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi, h₃⟩)
  have h₂ := (residueRoots_le 2 n).trans (roots_le_bound 2 n hn _ roots_square_le)
  have h₃ := (residueRoots_le 3 n).trans (roots_le_bound 3 n hn _ roots_cube_le)
  have hu := Finset.card_union_le (smallPrimes n.sqrt) (residueRoots 2 n)
  have hv := Finset.card_union_le (smallPrimes n.sqrt ∪ residueRoots 2 n) (residueRoots 3 n)
  have hn' := Finset.card_le_card hsub
  omega

private lemma smallPrimes_le (s : ℕ) : (smallPrimes s).card ≤ s / 3 + 4 := by
  let S := Finset.range (s / 6 + 1)
  let A := S.image (fun a ↦ 6 * a + 1)
  let B := S.image (fun a ↦ 6 * a + 5)
  have hsub : smallPrimes s ⊆ ({2, 3} ∪ A) ∪ B := by
    intro p hp
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hp
    by_cases h : p = 2 ∨ p = 3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa))
    · have hp₂ : ¬ 2 ∣ p := fun hd ↦ h (Or.inl
        (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm)
      have hp₃ : ¬ 3 ∣ p := fun hd ↦ h (Or.inr
        (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm)
      rw [Nat.dvd_iff_mod_eq_zero] at hp₂ hp₃
      have hs := (Finset.mem_Icc.mp hi).2
      have hm : p / 6 ∈ S := Finset.mem_range.mpr (by omega)
      have hm₆ : p % 6 = 1 ∨ p % 6 = 5 := by omega
      rcases hm₆ with hm₆ | hm₆
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p / 6, hm, by omega⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p / 6, hm, by omega⟩)
  have h := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le ({2, 3} : Finset ℕ) A
  have h₂ := Finset.card_union_le (({2, 3} : Finset ℕ) ∪ A) B
  have hA : A.card ≤ s / 6 + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hB : B.card ≤ s / 6 + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hpair : ({2, 3} : Finset ℕ).card = 2 := by decide
  omega

private def trialMinFac (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d =>
    if n < d * d then n
    else if n % d = 0 then d
    else trialMinFac n fuel (d + 2)

private lemma trialMinFac_eq (n fuel d : ℕ) (h : n < (d + 2 * fuel) ^ 2) :
    trialMinFac n fuel d = Nat.minFacAux n d := by
  induction fuel generalizing d with
  | zero =>
    have hd : n < d * d := by simpa [pow_two] using h
    rw [trialMinFac, Nat.minFacAux, if_pos hd]
  | succ fuel ih =>
    rw [trialMinFac, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs with h₁ h₂
    · rfl
    · rfl
    · apply ih
      rwa [show d + 2 + 2 * fuel = d + 2 * (fuel + 1) by omega]

private def fastMinFac (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else trialMinFac n 128 3

private lemma fastMinFac_eq {n : ℕ} (hn : n < 65536) : fastMinFac n = n.minFac := by
  simp only [fastMinFac, Nat.minFac_eq, Nat.dvd_iff_mod_eq_zero]
  split_ifs
  · rfl
  · exact trialMinFac_eq _ _ _ (by norm_num; omega)

private def fastFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if n < 2 then []
    else
      let p := fastMinFac n
      p :: fastFactors fuel (n / p)

private lemma fastFactors_eq (fuel n : ℕ) (hn : n < 65536) (hf : n < 2 ^ fuel) :
    fastFactors fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    simp only [pow_zero] at hf
    obtain rfl : n = 0 := by omega
    simp [fastFactors]
  | succ fuel ih =>
    rw [fastFactors]
    split_ifs with ht
    · interval_cases n <;> simp
    have he : n.primeFactorsList = n.minFac :: (n / n.minFac).primeFactorsList := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact Nat.primeFactorsList_add_two k
    rw [he, fastMinFac_eq hn]
    dsimp only
    have hp : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hdiv : n / n.minFac ≤ n := Nat.div_le_self _ _
    congr 1
    refine ih _ (hdiv.trans_lt hn) ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
    rw [pow_succ] at hf
    exact hf.trans_le (Nat.mul_le_mul_left _ hp)

private def listBound (F : ℕ → ℕ → ℕ) (l : List ℕ) : ℕ :=
  (l.dedup.map fun p ↦ F p (l.count p)).prod

private lemma listBound_eq (F : ℕ → ℕ → ℕ) (n : ℕ) (hn : n < 65536) :
    listBound F (fastFactors 16 n) = rootBound F n := by
  rw [fastFactors_eq _ n hn (by simpa using hn)]
  unfold listBound rootBound
  rw [← List.prod_toFinset _ (List.nodup_dedup _), Nat.primeFactors]
  have he : n.primeFactorsList.dedup.toFinset = n.primeFactorsList.toFinset := by
    ext p
    simp
  rw [he]
  simp only [Nat.primeFactorsList_count_eq]

private def fastPrime (p : ℕ) : Bool := decide (2 ≤ p) && (fastMinFac p == p)

private lemma fastPrime_eq {p : ℕ} (hp : p < 65536) :
    fastPrime p = true ↔ p.Prime := by
  rw [fastPrime, fastMinFac_eq hp, Nat.prime_def_minFac]
  simp

private def primeResidue (p : ℕ) : Prop :=
  p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5

private instance (p : ℕ) : Decidable (primeResidue p) :=
  inferInstanceAs (Decidable (p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5))

private lemma primeResidue_of_prime {p : ℕ} (h : p.Prime) : primeResidue p := by
  unfold primeResidue
  by_cases h₂ : p = 2
  · exact Or.inl h₂
  by_cases h₃ : p = 3
  · exact Or.inr (Or.inl h₃)
  have hp₂ : ¬ 2 ∣ p := fun hd ↦ h₂
    (((Nat.dvd_prime h).mp hd).resolve_left (by decide)).symm
  have hp₃ : ¬ 3 ∣ p := fun hd ↦ h₃
    (((Nat.dvd_prime h).mp hd).resolve_left (by decide)).symm
  rw [Nat.dvd_iff_mod_eq_zero] at hp₂ hp₃
  omega

private def fastCandidate (n p : ℕ) : Bool :=
  decide (primeResidue p) &&
    ((decide (p * p < n) ||
      (p ^ 2 % n == 1 % n) ||
      (decide (p ^ 3 < n ^ 2) && (p ^ 3 % n == 1 % n))) && fastPrime p)

private def countCandidates (n : ℕ) : ℕ :=
  (List.range' 2 (n - 2)).countP (fastCandidate n)

private lemma countCandidates_eq (n : ℕ) (hn : n < 65536) :
    countCandidates n = (candidates n).card := by
  have he : candidates n = (Finset.Ico 2 n).filter (fun p ↦ fastCandidate n p = true) := by
    ext p
    simp only [candidates, Finset.mem_filter]
    refine and_congr_right fun h ↦ ?_
    have hp := (Finset.mem_Ico.mp h).2.trans hn
    simp only [fastCandidate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, fastPrime_eq hp, Nat.ModEq]
    have hsq : p ^ 4 < n ^ 2 ↔ p * p < n := by
      rw [show p ^ 4 = (p * p) ^ 2 by ring]
      constructor
      · intro h
        by_contra! hh
        exact (Nat.pow_le_pow_left hh 2).not_gt h
      · exact fun hh ↦ pow_lt_pow_left₀ hh (by positivity) (by decide)
    simp only [hsq, or_assoc]
    constructor
    · exact fun ⟨ha, hb⟩ ↦ ⟨primeResidue_of_prime ha, hb, ha⟩
    · exact fun ⟨_, hb, ha⟩ ↦ ⟨ha, hb⟩
  rw [he, Nat.Ico_eq_range']
  simp [countCandidates, Finset.card, Finset.filter, ← List.countP_eq_length_filter]

private def countSmall (s : ℕ) : ℕ :=
  (List.range' 2 (s + 1 - 2)).countP fastPrime

private lemma countSmall_eq (s : ℕ) (hs : s < 65536) :
    countSmall s = (smallPrimes s).card := by
  have he : smallPrimes s = (Finset.Ico 2 (s + 1)).filter (fun p ↦ fastPrime p = true) := by
    ext p
    simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    exact and_congr_right fun h ↦ (fastPrime_eq (h.2.trans_lt hs)).symm
  rw [he, Nat.Ico_eq_range']
  simp [countSmall, Finset.card, Finset.filter, ← List.countP_eq_length_filter]

private def exceptions : List ℕ :=
  [936, 1008, 1064, 1092, 1197, 1260, 1320, 1560, 1638, 1680, 1729, 1848, 1953, 2040,
    2184, 2223, 2280, 2331, 2394, 2457, 2520, 3192, 3276, 6552, 15561]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private lemma exception_count (n : ℕ) (h : n ∈ exceptions) : countCandidates n ≤ n.sqrt := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def checks (n : ℕ) : Bool :=
  let l := fastFactors 16 n
  let s := n.sqrt
  decide (countSmall s + listBound squareFactor l + listBound cubeFactor l ≤ s) ||
    decide (n ∈ exceptions)

private lemma checks_sound {n : ℕ} (hlo : 840 < n) (hhi : n < 65536)
    (h : checks n = true) : (candidates n).card ≤ n.sqrt := by
  have hs : n.sqrt < 65536 := (Nat.sqrt_le_self n).trans_lt hhi
  simp only [checks, Bool.or_eq_true, decide_eq_true_eq, countSmall_eq _ hs,
    listBound_eq _ n hhi] at h
  rcases h with h | h
  · exact (candidates_le n (by omega)).trans h
  · rw [← countCandidates_eq n hhi]
    exact exception_count n h

/-- The exponents of the six small primes, truncated once the root counts stabilize. -/
private structure Profile where
  a : Fin 4
  b : Fin 3
  c : Fin 2
  d : Fin 2
  e : Fin 2
  f : Fin 2

private def Profile.prod (P : Profile) (F : ℕ → ℕ → ℕ) : ℕ :=
  F 2 P.a * (F 3 P.b * (F 5 P.c * (F 7 P.d * (F 11 P.e * F 13 P.f))))

private def Profile.modulus (P : Profile) : ℕ := P.prod (· ^ ·)

private def Profile.bound (P : Profile) (k : ℕ) : ℕ :=
  P.prod squareFactor * 2 ^ k + P.prod cubeFactor * 3 ^ k

private def Profile.cutoff (P : Profile) (k : ℕ) : ℕ := (3 * (P.bound k + 4) + 1) / 2

private def corePrimes : Finset ℕ := {2, 3, 5, 7, 11, 13}

private def clip (p a : ℕ) : ℕ := min a (if p = 2 then 3 else if p = 3 then 2 else 1)

private def factorProfile (n : ℕ) : Profile where
  a := ⟨clip 2 (n.factorization 2), (min_le_right ..).trans_lt (by decide)⟩
  b := ⟨clip 3 (n.factorization 3), (min_le_right ..).trans_lt (by decide)⟩
  c := ⟨clip 5 (n.factorization 5), (min_le_right ..).trans_lt (by decide)⟩
  d := ⟨clip 7 (n.factorization 7), (min_le_right ..).trans_lt (by decide)⟩
  e := ⟨clip 11 (n.factorization 11), (min_le_right ..).trans_lt (by decide)⟩
  f := ⟨clip 13 (n.factorization 13), (min_le_right ..).trans_lt (by decide)⟩

private lemma clip_preserves (p a : ℕ) :
    squareFactor p a = squareFactor p (clip p a) ∧
    cubeFactor p a = cubeFactor p (clip p a) := by
  by_cases h₂ : p = 2
  · subst p
    by_cases ha : a ≤ 3
    · simp [clip, min_eq_left ha]
    · simp [clip, min_eq_right (by omega : 3 ≤ a), squareFactor, cubeFactor,
        show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega]
  by_cases h₃ : p = 3
  · subst p
    by_cases ha : a ≤ 2
    · simp [clip, min_eq_left ha]
    · simp [clip, min_eq_right (by omega : 2 ≤ a), squareFactor, cubeFactor,
        show a ≠ 0 by omega, show a ≠ 1 by omega]
  · by_cases ha : a = 0
    · simp [ha, clip]
    · simp [clip, h₂, h₃, min_eq_right (by omega : 1 ≤ a), squareFactor, cubeFactor, ha]

private lemma core_product (n : ℕ) (F : ℕ → ℕ → ℕ) (hF : ∀ p, F p 0 = 1) :
    (∏ p ∈ n.primeFactors ∩ corePrimes, F p (clip p (n.factorization p))) =
      (factorProfile n).prod F := by
  calc
    _ = ∏ p ∈ corePrimes, F p (clip p (n.factorization p)) := by
      apply Finset.prod_subset Finset.inter_subset_right
      intro p hp hnp
      have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (fun h ↦ hnp (Finset.mem_inter.mpr ⟨h, hp⟩))
      simp [hzero, clip, hF]
    _ = _ := by norm_num [corePrimes, Finset.prod_insert, Profile.prod, factorProfile]

private lemma tail_prime {p : ℕ} (hp : p.Prime) (h : p ∉ corePrimes) : 17 ≤ p := by
  by_contra! hlt
  have cert : ∀ p : Fin 17, p.val.Prime → p.val ∈ corePrimes := by decide +kernel
  exact h (cert ⟨p, hlt⟩ hp)

private lemma factor_profile_bounds (n : ℕ) (hn : n ≠ 0) :
    let P := factorProfile n
    let k := (n.primeFactors \ corePrimes).card
    P.modulus ∣ n ∧ P.modulus * 17 ^ k ≤ n ∧
      rootBound squareFactor n + rootBound cubeFactor n ≤ P.bound k := by
  let A := n.primeFactors ∩ corePrimes
  let T := n.primeFactors \ corePrimes
  let P := factorProfile n
  have he (p : ℕ) (hp : p ∈ T) : 0 < n.factorization p :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
  have hp (p : ℕ) (hp : p ∈ T) : 17 ≤ p :=
    tail_prime (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) (Finset.mem_sdiff.mp hp).2
  have hmod : P.modulus = ∏ p ∈ A, p ^ clip p (n.factorization p) :=
    (core_product n (· ^ ·) (by simp)).symm
  have hs : n = (∏ p ∈ A, p ^ n.factorization p) * ∏ p ∈ T, p ^ n.factorization p :=
    (Nat.prod_primeFactors_pow_factorization hn).trans
      (Finset.prod_inter_mul_prod_sdiff _ _ _).symm
  have hd : P.modulus ∣ (∏ p ∈ A, p ^ n.factorization p) := by
    rw [hmod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow _ (min_le_left ..)
  have hA : 0 < ∏ p ∈ A, p ^ n.factorization p :=
    Finset.prod_pos fun p h ↦ Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1).pos
  have hT : 17 ^ T.card ≤ ∏ p ∈ T, p ^ n.factorization p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p h ↦ (hp p h).trans (Nat.le_self_pow (he p h).ne' _)
  have root_product (F : ℕ → ℕ → ℕ) (c : ℕ)
      (h0 : ∀ p, F p 0 = 1)
      (hclip : ∀ p a, F p a = F p (clip p a))
      (ht : ∀ p ∈ T, F p (n.factorization p) ≤ c) :
      rootBound F n ≤ P.prod F * c ^ T.card := by
    unfold rootBound
    rw [← Finset.prod_inter_mul_prod_sdiff _ corePrimes]
    apply Nat.mul_le_mul
    · apply le_of_eq
      calc
        _ = ∏ p ∈ A, F p (clip p (n.factorization p)) :=
          Finset.prod_congr rfl fun p _ ↦ hclip p _
        _ = _ := core_product n F h0
    · rw [← Finset.prod_const]
      exact Finset.prod_le_prod' ht
  have h₂ := root_product squareFactor 2 (by simp [squareFactor])
    (fun p a ↦ (clip_preserves p a).1) (by
      intro p h
      simp [squareFactor, (he p h).ne', show p ≠ 2 by have := hp p h; omega])
  have h₃ := root_product cubeFactor 3 (by simp [cubeFactor])
    (fun p a ↦ (clip_preserves p a).2) (by
      intro p h
      simp only [cubeFactor, if_neg (he p h).ne', if_neg (show p ≠ 3 by have := hp p h; omega)]
      split_ifs <;> decide)
  refine ⟨hd.trans ?_, ?_, Nat.add_le_add h₂ h₃⟩
  · simpa only [← hs] using dvd_mul_right (∏ p ∈ A, p ^ n.factorization p)
      (∏ p ∈ T, p ^ n.factorization p)
  · calc
      _ ≤ (∏ p ∈ A, p ^ n.factorization p) * ∏ p ∈ T, p ^ n.factorization p :=
        Nat.mul_le_mul (Nat.le_of_dvd hA hd) hT
      _ = n := hs.symm

private lemma Profile.modulus_pos (P : Profile) : 0 < P.modulus := by
  unfold Profile.modulus Profile.prod
  positivity

set_option maxHeartbeats 0 in
private lemma profile_base (P : Profile) :
    (3 * (P.bound 3 + 4) + 1) ^ 2 ≤ 4 * (P.modulus * 17 ^ 3) := by
  obtain ⟨a, b, c, d, e, f⟩ := P
  have cert : ∀ (a : Fin 4) (b : Fin 3) (c d e f : Fin 2),
      (3 * ((Profile.mk a b c d e f).bound 3 + 4) + 1) ^ 2 ≤
        4 * ((Profile.mk a b c d e f).modulus * 17 ^ 3) := by decide +kernel
  exact cert a b c d e f

/-- Each additional prime multiplies the root bound by at most three and the modulus by at least seventeen. -/
private lemma profile_large (P : Profile) {k : ℕ} (hk : 3 ≤ k) :
    (P.cutoff k) ^ 2 ≤ P.modulus * 17 ^ k := by
  let A (k : ℕ) := 3 * (P.bound k + 4) + 1
  have hbound (k : ℕ) (hk : 3 ≤ k) : (A k) ^ 2 ≤ 4 * (P.modulus * 17 ^ k) := by
    induction k, hk using Nat.le_induction with
    | base => exact profile_base P
    | succ k _ ih =>
      have hle : A (k + 1) ≤ 3 * A k := by
        dsimp only [A, Profile.bound]
        simp only [pow_succ, ← mul_assoc]
        omega
      calc
        _ ≤ (3 * A k) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = 9 * (A k) ^ 2 := by ring
        _ ≤ 9 * (4 * (P.modulus * 17 ^ k)) := Nat.mul_le_mul_left _ ih
        _ ≤ 4 * (P.modulus * 17 ^ (k + 1)) := by rw [pow_succ, ← mul_assoc P.modulus]; omega
  have hcut : 2 * P.cutoff k ≤ A k := by
    change 2 * (A k / 2) ≤ A k
    omega
  have hh := (Nat.pow_le_pow_left hcut 2).trans (hbound k hk)
  rw [mul_pow] at hh
  norm_num at hh
  omega

private lemma candidates_of_cutoff (n : ℕ) (hn : n ≠ 0) (P : Profile) (k : ℕ)
    (h : P.cutoff k ^ 2 ≤ n)
    (hr : rootBound squareFactor n + rootBound cubeFactor n ≤ P.bound k) :
    (candidates n).card ≤ n.sqrt := by
  have hcut := Nat.le_sqrt'.mpr h
  have hc := candidates_le n hn
  have hs := smallPrimes_le n.sqrt
  unfold Profile.cutoff at hcut
  omega

private def scanLo (P : Profile) (k : ℕ) : ℕ := max (840 / P.modulus + 1) (17 ^ k)

private def scanHi (P : Profile) (k : ℕ) : ℕ := (P.cutoff k ^ 2 - 1) / P.modulus

/-- The remaining moduli are multiples of the truncated product below the square of the cutoff. -/
private def verifies (P : Profile) (k : ℕ) : Bool :=
  (List.range' (scanLo P k) (scanHi P k + 1 - scanLo P k)).all fun j ↦
    decide (P.modulus * j < 65536) && checks (P.modulus * j)

private lemma search_sound (P : Profile) (k : ℕ) (n : ℕ) (hn : 840 < n)
    (hd : P.modulus ∣ n) (hl : P.modulus * 17^k ≤ n) (hh : n < P.cutoff k ^ 2)
    (cert : verifies P k = true) : (candidates n).card ≤ n.sqrt := by
  obtain ⟨j, rfl⟩ := hd
  have hm := P.modulus_pos
  have h₁ : 840 / P.modulus < j := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hn)
  have h₂ : 17 ^ k ≤ j := Nat.le_of_mul_le_mul_left hl hm
  have h₃ : j ≤ scanHi P k := (Nat.le_div_iff_mul_le hm).mpr (by
    rw [mul_comm]
    omega)
  have h₀ : scanLo P k ≤ j := max_le (by omega) h₂
  have hj : j ∈ List.range' (scanLo P k) (scanHi P k + 1 - scanLo P k) :=
    List.mem_range'_1.mpr ⟨h₀, by omega⟩
  have h := List.all_eq_true.mp cert j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact checks_sound hn h.1 h.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private lemma verifies_small (P : Profile) {k : ℕ} (hk : k < 3) :
    verifies P k = true := by
  obtain ⟨a, b, c, d, e, f⟩ := P
  have cert (a : Fin 4) (b : Fin 3) : ∀ (c d e f : Fin 2) (k : Fin 3),
      verifies (Profile.mk a b c d e f) k = true := by
    fin_cases a <;> fin_cases b <;> decide +kernel
  exact cert a b c d e f ⟨k, hk⟩

private lemma candidates_bound (n : ℕ) (hn : 840 < n) : (candidates n).card ≤ n.sqrt := by
  let P := factorProfile n
  let k := (n.primeFactors \ corePrimes).card
  obtain ⟨hd, hl, hr⟩ := factor_profile_bounds n (by omega)
  change P.modulus ∣ n at hd
  change P.modulus * 17 ^ k ≤ n at hl
  change rootBound squareFactor n + rootBound cubeFactor n ≤ P.bound k at hr
  by_cases h : P.cutoff k ^ 2 ≤ n
  · exact candidates_of_cutoff n (by omega) P k h hr
  · have hk : k < 3 := by
      by_contra! hk
      exact h ((profile_large P hk).trans hl)
    exact search_sound P k n hn hd hl (Nat.lt_of_not_ge h) (verifies_small P hk)

end OMA.A34693H2

theorem OMA.solution : OMA.R_OeisA34693_exists_k_R2.H2 := by
  intro n hn _
  exact OMA.A34693H2.candidates_bound n hn
