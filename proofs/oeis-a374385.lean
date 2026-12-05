import OMAStatements.S_oeis_a374385
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a374385
open Finset Polynomial

private lemma sum_powerset_neg_one_pow (S : Finset ℕ) :
    ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [hS, ↓reduceIte]
    have h1 : ∏ _p ∈ S, ((-1 : ℂ) + 1) = 0 := by
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      exact Finset.prod_eq_zero ha (by ring)
    rw [Finset.prod_add] at h1
    simpa [Finset.prod_const] using h1

private lemma radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radical_dvd (n : ℕ) : radical n ∣ n := by
  unfold radical
  exact Nat.prod_primeFactors_dvd n

private lemma prime_dvd_prod_of_primes {T : Finset ℕ}
    (hT : ∀ p ∈ T, Nat.Prime p) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ T, q) ↔ p ∈ T := by
  constructor
  · intro h
    rw [hp.prime.dvd_finsetProd_iff] at h
    obtain ⟨q, hqT, hpq⟩ := h
    have hq := hT q hqT
    rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq]
  · intro h
    exact Finset.dvd_prod_of_mem _ h

private lemma prod_dvd_iff_subset {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) (k : ℕ) :
    (∏ p ∈ T, p) ∣ k ↔ ∀ p ∈ T, p ∣ k := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
  · intro h
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haP : a.Prime := hT a (Finset.mem_insert_self a s)
      have hsP : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        rw [Nat.Prime.coprime_iff_not_dvd haP]
        intro hdvd
        exact ha ((prime_dvd_prod_of_primes hsP haP).mp hdvd)
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
        (ih hsP fun p hp => h p (Finset.mem_insert_of_mem hp))

private lemma primeFactors_radical (n : ℕ) : (radical n).primeFactors = n.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, (radical_pos n).ne', not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hmem := (prime_dvd_prod_of_primes (fun q hq => Nat.prime_of_mem_primeFactors hq) hp).mp hdvd
    exact ⟨hp, Nat.dvd_of_mem_primeFactors hmem, (Nat.mem_primeFactors.mp hmem).2.2⟩
  · rintro ⟨hp, hdvd, hn⟩
    refine ⟨hp, Finset.dvd_prod_of_mem _ ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩

private lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, haP.squarefree, ih hsP⟩
    rw [Nat.Prime.coprime_iff_not_dvd haP]
    intro hdvd
    exact ha ((prime_dvd_prod_of_primes hsP haP).mp hdvd)

private lemma squarefree_radical (n : ℕ) : Squarefree (radical n) :=
  squarefree_prod_primes fun _ hp => Nat.prime_of_mem_primeFactors hp

private lemma primeFactors_gcd {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n.gcd k).primeFactors = n.primeFactors.filter (· ∣ k) := by
  ext p
  have hg : n.gcd k ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left k hn)
  simp only [Nat.mem_primeFactors, Finset.mem_filter, ne_eq, hg, not_false_eq_true, and_true,
    hn.ne', Nat.dvd_gcd_iff]
  tauto

private lemma weight_gcd_eq_sum_powerset {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (weight (n.gcd k) : ℂ) =
      ∑ T ∈ n.primeFactors.powerset with (∏ p ∈ T, p) ∣ k,
        (-1 : ℂ) ^ T.card * (∏ p ∈ T, (p : ℂ)) := by
  unfold weight
  push_cast
  have h1 : ∏ p ∈ (n.gcd k).primeFactors, (1 - (p : ℂ)) =
      ∑ T ∈ (n.gcd k).primeFactors.powerset, ∏ p ∈ T, (-(p : ℂ)) := by
    have := Finset.prod_add (f := fun p : ℕ => -(p : ℂ)) (g := fun _ => (1 : ℂ))
      (s := (n.gcd k).primeFactors)
    simpa [add_comm, sub_eq_add_neg] using this
  rw [h1]
  have hset : (n.gcd k).primeFactors.powerset =
      n.primeFactors.powerset.filter (fun T => (∏ p ∈ T, p) ∣ k) := by
    ext T
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, primeFactors_gcd hn k]
    constructor
    · intro hT
      have hsub : T ⊆ n.primeFactors := fun p hp => (Finset.mem_filter.mp (hT hp)).1
      refine ⟨hsub, (prod_dvd_iff_subset
        (fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)) k).mpr ?_⟩
      intro p hp
      exact (Finset.mem_filter.mp (hT hp)).2
    · rintro ⟨hsub, hdvd⟩ p hp
      exact Finset.mem_filter.mpr ⟨hsub hp,
        (prod_dvd_iff_subset
          (fun q hq => Nat.prime_of_mem_primeFactors (hsub hq)) k).mp hdvd p hp⟩
  rw [hset]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_neg]

private lemma sum_filter_dvd_pow {n e : ℕ} (he : 0 < e) (hdvd : e ∣ n)
    {ζ : ℂ} (hζ : ζ ^ n = 1) :
    ∑ j ∈ (range n).filter (fun j => e ∣ j + 1), ζ ^ (j + 1) =
      if ζ ^ e = 1 then ((n / e : ℕ) : ℂ) else 0 := by
  have hbij : ∑ j ∈ (range n).filter (fun j => e ∣ j + 1), ζ ^ (j + 1) =
      ∑ m ∈ range (n / e), (ζ ^ e) ^ (m + 1) := by
    symm
    refine Finset.sum_bij (fun m _ => e * (m + 1) - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_range] at hm
      have hpos : 1 ≤ e * (m + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hle : e * (m + 1) ≤ n := by
        calc e * (m + 1) ≤ e * (n / e) := Nat.mul_le_mul_left e hm
        _ = n := Nat.mul_div_cancel' hdvd
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hpos]
      exact dvd_mul_right e (m + 1)
    · intro m₁ _ m₂ _ h
      have h1 : 1 ≤ e * (m₁ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 : 1 ≤ e * (m₂ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h3 : e * (m₁ + 1) = e * (m₂ + 1) := by omega
      have h4 := Nat.eq_of_mul_eq_mul_left he h3
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨k, hk⟩ := hj.2
      have hkpos : 0 < k := by
        rcases k with _ | k
        · simp at hk
        · exact Nat.succ_pos k
      refine ⟨k - 1, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hlt : e * k ≤ n := by omega
        have hle : k ≤ n / e := (Nat.le_div_iff_mul_le he).mpr (by linarith)
        omega
      · rw [Nat.sub_add_cancel hkpos, ← hk]; omega
    · intro m _
      have hpos : 1 ≤ e * (m + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [Nat.sub_add_cancel hpos, pow_mul]
  rw [hbij]
  by_cases h1 : ζ ^ e = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    have hmul : (∑ m ∈ range (n / e), (ζ ^ e) ^ (m + 1)) * (ζ ^ e - 1) = 0 := by
      have hpow : (ζ ^ e) ^ (n / e) = 1 := by
        rw [← pow_mul, Nat.mul_div_cancel' hdvd, hζ]
      have hshift : ∑ m ∈ range (n / e), (ζ ^ e) ^ (m + 1) =
          ζ ^ e * ∑ m ∈ range (n / e), (ζ ^ e) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']
      rw [hshift, mul_assoc, geom_sum_mul, hpow, sub_self, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

private lemma eval_periodPoly_eq {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ^ n = 1) :
    (periodPoly n).eval ζ =
      (n : ℂ) * ∑ T ∈ n.primeFactors.powerset with ζ ^ (∏ p ∈ T, p) = 1,
        (-1 : ℂ) ^ T.card := by
  unfold periodPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have h1 : ∑ j ∈ range n, (weight (n.gcd (j + 1)) : ℂ) * ζ ^ (j + 1) =
      ∑ j ∈ range n, ∑ T ∈ n.primeFactors.powerset,
        if (∏ p ∈ T, p) ∣ (j + 1) then
          (-1 : ℂ) ^ T.card * (∏ p ∈ T, (p : ℂ)) * ζ ^ (j + 1)
        else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weight_gcd_eq_sum_powerset hn (j + 1), Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
  have hepos : 0 < ∏ p ∈ T, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hTsub hp)).pos
  have hedvd : (∏ p ∈ T, p) ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hTsub) (radical_dvd n)
  have hinner : ∑ j ∈ range n,
      (if (∏ p ∈ T, p) ∣ j + 1 then
        (-1 : ℂ) ^ T.card * (∏ p ∈ T, (p : ℂ)) * ζ ^ (j + 1) else 0) =
      (-1 : ℂ) ^ T.card * (∏ p ∈ T, (p : ℂ)) *
        ∑ j ∈ (range n).filter (fun j => (∏ p ∈ T, p) ∣ j + 1), ζ ^ (j + 1) := by
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hinner, sum_filter_dvd_pow hepos hedvd hζ]
  split_ifs with hze
  · have hcast : (∏ p ∈ T, (p : ℂ)) * ((n / ∏ p ∈ T, p : ℕ) : ℂ) = (n : ℂ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul, Nat.mul_div_cancel' hedvd]
    linear_combination (-1 : ℂ) ^ T.card * hcast
  · simp

private lemma eval_periodPoly_primitiveRoot {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    (periodPoly n).eval ζ = if d = radical n then (n : ℂ) * (parity n : ℂ) else 0 := by
  have hζn : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hd
  rw [eval_periodPoly_eq hn hζn]
  by_cases hdr : d ∣ radical n
  · have hdsq : Squarefree d := (squarefree_radical n).squarefree_of_dvd hdr
    have hdeq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hdsq
    have hdsub : d.primeFactors ⊆ n.primeFactors := by
      rw [← primeFactors_radical n]
      exact Nat.primeFactors_mono hdr (radical_pos n).ne'
    have hfilt : n.primeFactors.powerset.filter (fun T => ζ ^ (∏ p ∈ T, p) = 1) =
        n.primeFactors.powerset.filter (fun T => d.primeFactors ⊆ T) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine and_congr_right fun hTsub => ?_
      rw [hζ.pow_eq_one_iff_dvd]
      constructor
      · intro hdt p hp
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ ∏ q ∈ T, q := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdt
        exact (prime_dvd_prod_of_primes
          (fun q hq => Nat.prime_of_mem_primeFactors (hTsub hq)) hpP).mp hpd
      · intro hsub
        rw [← hdeq]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [hfilt]
    have hsum : ∑ T ∈ n.primeFactors.powerset with d.primeFactors ⊆ T, (-1 : ℂ) ^ T.card =
        (-1 : ℂ) ^ d.primeFactors.card *
          ∑ U ∈ (n.primeFactors \ d.primeFactors).powerset, (-1 : ℂ) ^ U.card := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun U _ => d.primeFactors ∪ U) ?_ ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_powerset] at hU
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hdsub (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · intro U₁ hU₁ U₂ hU₂ h
        rw [Finset.mem_powerset] at hU₁ hU₂
        have hd1 : Disjoint d.primeFactors U₁ :=
          Finset.disjoint_sdiff.mono_right hU₁
        have hd2 : Disjoint d.primeFactors U₂ :=
          Finset.disjoint_sdiff.mono_right hU₂
        have := congrArg (· \ d.primeFactors) h
        simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        refine ⟨T \ d.primeFactors, ?_, Finset.union_sdiff_of_subset hT.2⟩
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hT.1 Subset.rfl
      · intro U hU
        rw [Finset.mem_powerset] at hU
        have hdisj : Disjoint d.primeFactors U :=
          Finset.disjoint_sdiff.mono_right hU
        rw [Finset.card_union_of_disjoint hdisj, pow_add]
    rw [hsum, sum_powerset_neg_one_pow]
    by_cases hdiff : n.primeFactors \ d.primeFactors = ∅
    · have hpf : d.primeFactors = n.primeFactors :=
        Finset.Subset.antisymm hdsub (Finset.sdiff_eq_empty_iff_subset.mp hdiff)
      have hdeqr : d = radical n := by
        rw [← hdeq, hpf]; rfl
      rw [hdiff, if_pos rfl, if_pos hdeqr, hpf]
      simp [parity]
    · have hpf : d.primeFactors ≠ n.primeFactors := by
        intro heq; exact hdiff (by simp [heq])
      have hdner : d ≠ radical n := by
        intro heq; apply hpf; rw [heq, primeFactors_radical]
      rw [if_neg hdiff, if_neg hdner]
      simp
  · have hdner : d ≠ radical n := fun h => hdr (h ▸ dvd_refl _)
    simp only [hdner, ↓reduceIte]
    have hempty : n.primeFactors.powerset.filter (fun T => ζ ^ (∏ p ∈ T, p) = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hze
      rw [hζ.pow_eq_one_iff_dvd] at hze
      exact hdr (dvd_trans hze (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)))
    simp [hempty]

private lemma isCoprime_of_no_common_root {f g : ℂ[X]} (hg : g ≠ 0)
    (h : ∀ z : ℂ, f.eval z = 0 → g.eval z = 0 → False) :
    IsCoprime f g := by
  have hne : EuclideanDomain.gcd f g ≠ 0 := by
    intro h0
    exact hg (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right f g))
  have hdeg : (EuclideanDomain.gcd f g).natDegree = 0 := by
    by_contra hpos
    have hpos' : 0 < (EuclideanDomain.gcd f g).natDegree := Nat.pos_of_ne_zero hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd f g) (by
      rw [Polynomial.degree_eq_natDegree hne]; exact_mod_cast hpos'.ne')
    have hf : f.eval z = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left f g
      rw [hq, eval_mul, hz, zero_mul]
    have hgz : g.eval z = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right f g
      rw [hq, eval_mul, hz, zero_mul]
    exact h z hf hgz
  have hunit : IsUnit (EuclideanDomain.gcd f g) := by
    rw [Polynomial.isUnit_iff]
    refine ⟨(EuclideanDomain.gcd f g).coeff 0, isUnit_iff_ne_zero.mpr ?_, ?_⟩
    · intro hc
      apply hne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, map_zero]
    · exact (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm
  obtain ⟨u, hu⟩ := hunit
  refine ⟨EuclideanDomain.gcdA f g * ↑u⁻¹, EuclideanDomain.gcdB f g * ↑u⁻¹, ?_⟩
  have hab := EuclideanDomain.gcd_eq_gcd_ab f g
  calc EuclideanDomain.gcdA f g * ↑u⁻¹ * f + EuclideanDomain.gcdB f g * ↑u⁻¹ * g
      = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * ↑u⁻¹ := by ring
    _ = EuclideanDomain.gcd f g * ↑u⁻¹ := by rw [← hab]
    _ = ↑u * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

private lemma cyclotomic_dvd_periodPoly {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hne : d ≠ radical n) :
    cyclotomic d ℂ ∣ periodPoly n := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hprim : ∃ ζ : ℂ, IsPrimitiveRoot ζ d := ⟨Complex.exp (2 * Real.pi * Complex.I / d),
    Complex.isPrimitiveRoot_exp d hdpos.ne'⟩
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim.choose_spec]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro a _ b _ hab
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
  · intro ζ hζ
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have hζp : IsPrimitiveRoot ζ d := (mem_primitiveRoots hdpos).mp hζ
    rw [eval_periodPoly_primitiveRoot hn hd hζp]
    simp [hne]

private lemma denom_seriesRat_eq {n : ℕ} (hn : 0 < n) :
    (seriesRat n).denom = cyclotomic (radical n) ℂ := by
  set r := radical n
  have hr_mem : r ∈ n.divisors := Nat.mem_divisors.mpr ⟨radical_dvd n, hn.ne'⟩
  set Q : ℂ[X] := ∏ d ∈ n.divisors.erase r, cyclotomic d ℂ
  have hfac : X ^ n - 1 = cyclotomic r ℂ * Q := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn, ← Finset.mul_prod_erase _ _ hr_mem]
  have hden : periodDen n = cyclotomic r ℂ * (-Q) := by
    unfold periodDen
    rw [mul_neg, ← hfac]; ring
  have hQne : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun d _ => ?_
    exact (Polynomial.cyclotomic.monic d ℂ).ne_zero
  have hQdvd : Q ∣ periodPoly n := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro d₁ hd₁ d₂ hd₂ hne
      have : NeZero d₁ := ⟨(Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd₁)).ne'⟩
      have : NeZero d₂ := ⟨(Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd₂)).ne'⟩
      refine isCoprime_of_no_common_root (Polynomial.cyclotomic.monic d₂ ℂ).ne_zero ?_
      intro z hz1 hz2
      have hp1 : IsPrimitiveRoot z d₁ := (Polynomial.isRoot_cyclotomic_iff (n := d₁) (μ := z)).mp hz1
      have hp2 : IsPrimitiveRoot z d₂ := (Polynomial.isRoot_cyclotomic_iff (n := d₂) (μ := z)).mp hz2
      exact hne (hp1.unique hp2)
    · intro d hd
      exact cyclotomic_dvd_periodPoly hn (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))
        (Finset.ne_of_mem_erase hd)
  obtain ⟨A, hA⟩ := hQdvd
  have hcop : IsCoprime (-A) (cyclotomic r ℂ) := by
    have : NeZero r := ⟨(radical_pos n).ne'⟩
    refine isCoprime_of_no_common_root (Polynomial.cyclotomic.monic r ℂ).ne_zero ?_
    intro z hzA hzr
    have hpr : IsPrimitiveRoot z r := (Polynomial.isRoot_cyclotomic_iff (n := r) (μ := z)).mp hzr
    have hev : (periodPoly n).eval z = 0 := by
      have hzA' : A.eval z = 0 := by simpa using hzA
      rw [hA, eval_mul, hzA', mul_zero]
    rw [eval_periodPoly_primitiveRoot hn (radical_dvd n) hpr] at hev
    simp only [↓reduceIte, mul_eq_zero, Nat.cast_eq_zero, hn.ne', false_or] at hev
    unfold parity at hev
    push_cast at hev
    exact (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hev
  have hrat : seriesRat n =
      algebraMap ℂ[X] (RatFunc ℂ) (-A) / algebraMap ℂ[X] (RatFunc ℂ) (cyclotomic r ℂ) := by
    unfold seriesRat
    rw [hA, hden, map_mul, map_mul, map_neg, map_neg]
    have hQa : algebraMap ℂ[X] (RatFunc ℂ) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hQne
    have hca : algebraMap ℂ[X] (RatFunc ℂ) (cyclotomic r ℂ) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
        (Polynomial.cyclotomic.monic r ℂ).ne_zero
    field_simp [hQa, hca]
  have hnumden : algebraMap ℂ[X] (RatFunc ℂ) (seriesRat n).num /
      algebraMap ℂ[X] (RatFunc ℂ) (seriesRat n).denom =
      algebraMap ℂ[X] (RatFunc ℂ) (-A) / algebraMap ℂ[X] (RatFunc ℂ) (cyclotomic r ℂ) :=
    (RatFunc.num_div_denom (seriesRat n)).trans hrat
  have hca : algebraMap ℂ[X] (RatFunc ℂ) (cyclotomic r ℂ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
      (Polynomial.cyclotomic.monic r ℂ).ne_zero
  have hda : algebraMap ℂ[X] (RatFunc ℂ) (seriesRat n).denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
      (RatFunc.denom_ne_zero (seriesRat n))
  have heq_alg : algebraMap ℂ[X] (RatFunc ℂ) ((seriesRat n).num * cyclotomic r ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) (-A * (seriesRat n).denom) := by
    rw [map_mul, map_mul]
    rw [div_eq_div_iff hda hca] at hnumden
    exact hnumden
  have heq : (seriesRat n).num * cyclotomic r ℂ = -A * (seriesRat n).denom :=
    IsFractionRing.injective ℂ[X] (RatFunc ℂ) heq_alg
  have hdvd1 : cyclotomic r ℂ ∣ (seriesRat n).denom := by
    apply hcop.symm.dvd_of_dvd_mul_left
    exact ⟨(seriesRat n).num, heq.symm.trans (mul_comm _ _)⟩
  have hdvd2 : (seriesRat n).denom ∣ cyclotomic r ℂ := by
    apply (RatFunc.isCoprime_num_denom (seriesRat n)).symm.dvd_of_dvd_mul_left
    exact ⟨-A, heq.trans (mul_comm _ _)⟩
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom (seriesRat n))
    (Polynomial.cyclotomic.monic r ℂ) (associated_of_dvd_dvd hdvd2 hdvd1)

private lemma roots_prod_map_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ[X])
    (hF : ∀ i ∈ s, F i ≠ 0) (g : ℂ → ℂ) :
    ((∏ i ∈ s, F i).roots.map g).sum = ∑ i ∈ s, ((F i).roots.map g).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : F a ≠ 0 := hF a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, F i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Polynomial.roots_mul (mul_ne_zero ha0 hs0), Multiset.map_add, Multiset.sum_add]
    rw [ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma sum_roots_X_pow_sub_one {e : ℕ} (he : 0 < e) (k : ℕ) :
    (((X ^ e - 1 : ℂ[X]).roots).map (· ^ k)).sum = if e ∣ k then (e : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / e)
  have hω : IsPrimitiveRoot ω e := Complex.isPrimitiveRoot_exp e he.ne'
  have hfac : (X ^ e - 1 : ℂ[X]) = ∏ j ∈ range e, (X - C (ω ^ j)) := by
    have hsplit : (X ^ e - 1 : ℂ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 he.ne'
    have hprod_monic : (∏ j ∈ range e, (X - C (ω ^ j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hdeg1 : (X ^ e - 1 : ℂ[X]).natDegree = e := Polynomial.natDegree_X_pow_sub_C
    have hdeg2 : (∏ j ∈ range e, (X - C (ω ^ j))).natDegree = e := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    have hdvd : (∏ j ∈ range e, (X - C (ω ^ j))) ∣ (X ^ e - 1 : ℂ[X]) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i hi j hj hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_))
        intro heq
        exact hij (hω.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq)
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_one,
          ← pow_mul, mul_comm j e, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hqne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq
      exact hsplit.ne_zero hq
    have hqdeg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hprod_monic.ne_zero hqne, hdeg1, hdeg2] at this
      omega
    have hqmonic : q.Monic := by
      rw [Polynomial.Monic]
      calc q.leadingCoeff
          = (∏ j ∈ range e, (X - C (ω ^ j))).leadingCoeff * q.leadingCoeff := by
            rw [hprod_monic.leadingCoeff, one_mul]
        _ = ((∏ j ∈ range e, (X - C (ω ^ j))) * q).leadingCoeff :=
            (Polynomial.leadingCoeff_mul _ _).symm
        _ = (X ^ e - 1 : ℂ[X]).leadingCoeff := by rw [← hq]
        _ = 1 := hsplit.leadingCoeff
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqmonic hqdeg
    rw [hq, hq1, mul_one]
  rw [hfac, roots_prod_map_sum _ _ (fun j _ => Polynomial.X_sub_C_ne_zero _)]
  have hterm : ∑ j ∈ range e, (((X - C (ω ^ j)).roots).map (· ^ k)).sum =
      ∑ j ∈ range e, (ω ^ k) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton,
      ← pow_mul, mul_comm j k, pow_mul]
  rw [hterm]
  by_cases hdvd : e ∣ k
  · have h1 : ω ^ k = 1 := (hω.pow_eq_one_iff_dvd k).mpr hdvd
    simp [hdvd, h1]
  · simp only [hdvd, ↓reduceIte]
    have h1 : ω ^ k ≠ 1 := fun h => hdvd ((hω.pow_eq_one_iff_dvd k).mp h)
    have hmul : (∑ j ∈ range e, (ω ^ k) ^ j) * (ω ^ k - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm k e, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

private lemma sum_roots_cyclotomic_radical {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (((cyclotomic (radical n) ℂ).roots).map (· ^ k)).sum =
      (parity n : ℂ) * (weight (n.gcd k) : ℂ) := by
  set P := n.primeFactors
  let f : Finset ℕ → ℂ := fun T =>
    (((cyclotomic (∏ p ∈ T, p) ℂ).roots).map (· ^ k)).sum
  have hinv : ∑ U ∈ P.powerset, (-1 : ℂ) ^ (P.card - U.card) * (∑ T ∈ U.powerset, f T) = f P := by
    have hswap : ∑ U ∈ P.powerset, (-1 : ℂ) ^ (P.card - U.card) * (∑ T ∈ U.powerset, f T) =
        ∑ T ∈ P.powerset, f T *
          ∑ U ∈ P.powerset with T ⊆ U, (-1 : ℂ) ^ (P.card - U.card) := by
      calc ∑ U ∈ P.powerset, (-1 : ℂ) ^ (P.card - U.card) * (∑ T ∈ U.powerset, f T)
          = ∑ U ∈ P.powerset, ∑ T ∈ P.powerset,
              if T ⊆ U then (-1 : ℂ) ^ (P.card - U.card) * f T else 0 := by
            refine Finset.sum_congr rfl fun U hU => ?_
            rw [Finset.mul_sum]
            have hsub : U.powerset = P.powerset.filter (· ⊆ U) := by
              ext T
              simp only [Finset.mem_powerset, Finset.mem_filter]
              exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hU), h⟩, fun h => h.2⟩
            rw [hsub, Finset.sum_filter]
        _ = ∑ T ∈ P.powerset, ∑ U ∈ P.powerset,
              if T ⊆ U then (-1 : ℂ) ^ (P.card - U.card) * f T else 0 := Finset.sum_comm
        _ = ∑ T ∈ P.powerset, f T *
              ∑ U ∈ P.powerset with T ⊆ U, (-1 : ℂ) ^ (P.card - U.card) := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    rw [hswap]
    have hinner : ∀ T ∈ P.powerset,
        ∑ U ∈ P.powerset with T ⊆ U, (-1 : ℂ) ^ (P.card - U.card) =
          if T = P then 1 else 0 := by
      intro T hT
      have hTsub : T ⊆ P := Finset.mem_powerset.mp hT
      have hbij : ∑ U ∈ P.powerset with T ⊆ U, (-1 : ℂ) ^ (P.card - U.card) =
          ∑ W ∈ (P \ T).powerset, (-1 : ℂ) ^ W.card := by
        refine Finset.sum_bij (fun U _ => P \ U) ?_ ?_ ?_ ?_
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powerset] at hU
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff Subset.rfl hU.2
        · intro U₁ hU₁ U₂ hU₂ h
          rw [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
          have h1 := Finset.sdiff_sdiff_eq_self hU₁.1
          have h2 := Finset.sdiff_sdiff_eq_self hU₂.1
          rw [← h1, ← h2, h]
        · intro W hW
          rw [Finset.mem_powerset] at hW
          refine ⟨P \ W, ?_, Finset.sdiff_sdiff_eq_self (hW.trans Finset.sdiff_subset)⟩
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro x hxT
          exact Finset.mem_sdiff.mpr ⟨hTsub hxT, fun hxW => (Finset.mem_sdiff.mp (hW hxW)).2 hxT⟩
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powerset] at hU
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.1]
      rw [hbij, sum_powerset_neg_one_pow]
      have hiff : P \ T = ∅ ↔ T = P := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun h => Finset.Subset.antisymm hTsub h, fun h => h ▸ Subset.rfl⟩
      simp [hiff]
    rw [Finset.sum_congr rfl fun T hT => by rw [hinner T hT]]
    simp
  have hsum_U : ∀ U ∈ P.powerset,
      ∑ T ∈ U.powerset, f T = if (∏ p ∈ U, p) ∣ k then ((∏ p ∈ U, p : ℕ) : ℂ) else 0 := by
    intro U hU
    have hUsub : U ⊆ n.primeFactors := Finset.mem_powerset.mp hU
    have hUP : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hUsub hp)
    set e := ∏ p ∈ U, p
    have hepos : 0 < e := Finset.prod_pos fun p hp => (hUP p hp).pos
    have hdiv : U.powerset.image (fun T => ∏ p ∈ T, p) = e.divisors := by
      ext d
      simp only [Finset.mem_image, Finset.mem_powerset, Nat.mem_divisors, ne_eq, hepos.ne',
        not_false_eq_true, and_true]
      constructor
      · rintro ⟨T, hTU, rfl⟩
        exact Finset.prod_dvd_prod_of_subset _ _ _ hTU
      · intro hd
        have hdsq : Squarefree d := (squarefree_prod_primes hUP).squarefree_of_dvd hd
        refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hdsq⟩
        intro p hp
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
        exact (prime_dvd_prod_of_primes hUP hpP).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd)
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (U.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have h1 : ∀ p ∈ T₁, p.Prime := fun p hp => hUP p (Finset.mem_powerset.mp hT₁ hp)
      have h2 : ∀ p ∈ T₂, p.Prime := fun p hp => hUP p (Finset.mem_powerset.mp hT₂ hp)
      ext p
      constructor
      · intro hp
        have hpP := h1 p hp
        exact (prime_dvd_prod_of_primes h2 hpP).mp (heq ▸ Finset.dvd_prod_of_mem _ hp)
      · intro hp
        have hpP := h2 p hp
        exact (prime_dvd_prod_of_primes h1 hpP).mp (heq.symm ▸ Finset.dvd_prod_of_mem _ hp)
    have hprod : ∏ T ∈ U.powerset, cyclotomic (∏ p ∈ T, p) ℂ = X ^ e - 1 := by
      rw [← Finset.prod_image (f := fun d => cyclotomic d ℂ) hinj, hdiv,
        Polynomial.prod_cyclotomic_eq_X_pow_sub_one hepos]
    have hroots := roots_prod_map_sum U.powerset (fun T => cyclotomic (∏ p ∈ T, p) ℂ)
      (fun T _ => (Polynomial.cyclotomic.monic _ ℂ).ne_zero) (· ^ k)
    rw [hprod, sum_roots_X_pow_sub_one hepos k] at hroots
    exact hroots.symm
  rw [show (((cyclotomic (radical n) ℂ).roots).map (· ^ k)).sum = f P from rfl, ← hinv]
  rw [Finset.sum_congr rfl fun U hU => by rw [hsum_U U hU]]
  rw [weight_gcd_eq_sum_powerset hn k, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hle : U.card ≤ P.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
  split_ifs
  · unfold parity
    push_cast
    have hpow : (-1 : ℂ) ^ (P.card - U.card) = (-1 : ℂ) ^ P.card * (-1 : ℂ) ^ U.card := by
      have h1 : (-1 : ℂ) ^ (P.card - U.card) * (-1 : ℂ) ^ U.card = (-1 : ℂ) ^ P.card := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have h2 : (-1 : ℂ) ^ U.card * (-1 : ℂ) ^ U.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℂ) ^ (P.card - U.card)
          = (-1 : ℂ) ^ (P.card - U.card) * ((-1 : ℂ) ^ U.card * (-1 : ℂ) ^ U.card) := by
            rw [h2, mul_one]
        _ = ((-1 : ℂ) ^ (P.card - U.card) * (-1 : ℂ) ^ U.card) * (-1 : ℂ) ^ U.card := by ring
        _ = (-1 : ℂ) ^ P.card * (-1 : ℂ) ^ U.card := by rw [h1]
    rw [hpow]; ring
  · simp

private lemma eval_one_cyclotomic_radical {n : ℕ} (hn : 0 < n) :
    (cyclotomic (radical n) ℂ).eval 1 = (cyclotomic n ℂ).eval 1 := by
  by_cases hn1 : n = 1
  · subst hn1; simp [radical]
  · have hr1 : radical n ≠ 1 := by
      intro h
      have hpf : (radical n).primeFactors = ∅ := by simp [h]
      rw [primeFactors_radical] at hpf
      have := Nat.primeFactors_eq_empty.mp hpf
      omega
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hp' : p.Prime := hp.nat_prime
      have : Fact p.Prime := ⟨hp'⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hrad : radical (p ^ (m + 1)) = p := by
        unfold radical
        rw [Nat.primeFactors_pow p (Nat.succ_ne_zero m), hp'.primeFactors, Finset.prod_singleton]
      rw [hrad, Polynomial.eval_one_cyclotomic_prime_pow m, Polynomial.eval_one_cyclotomic_prime]
    · have hnotn : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ n := by
        intro p hp k heq
        rcases k with _ | m
        · exact hn1 (by simpa using heq.symm)
        · exact hpp ⟨p, m + 1, hp.prime, Nat.succ_pos m, heq⟩
      have hnotr : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ radical n := by
        intro p hp k heq
        rcases k with _ | m
        · exact hr1 (by simpa using heq.symm)
        · have hpf : n.primeFactors = {p} := by
            rw [← primeFactors_radical n, ← heq, Nat.primeFactors_pow p (Nat.succ_ne_zero m),
              hp.primeFactors]
          have hpow : n = p ^ (n.factorization p) := by
            conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
            rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton]
          have hfk : 0 < n.factorization p := by
            have hp_mem : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_singleton_self p
            exact Nat.Prime.factorization_pos_of_dvd hp hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
          exact hpp ⟨p, n.factorization p, hp.prime, hfk, hpow.symm⟩
      rw [Polynomial.eval_one_cyclotomic_not_prime_pow hnotn,
        Polynomial.eval_one_cyclotomic_not_prime_pow hnotr]

end OMA.S_oeis_a374385

theorem OMA.solution : type_of% @OMA.S_oeis_a374385.main := by
  open OMA.S_oeis_a374385 Polynomial in
  intro n hn
  have hden := denom_seriesRat_eq hn
  have hroots : (sourcePoly n).roots = (cyclotomic (radical n) ℂ).roots := by
    unfold sourcePoly
    split_ifs <;> simp [hden]
  have h1 : ∀ k : ℕ, ((sourcePoly n).roots.map (· ^ k)).sum =
      (parity n : ℂ) * (weight (n.gcd k) : ℂ) := by
    intro k
    rw [hroots]
    exact sum_roots_cyclotomic_radical hn k
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · by_cases hn1 : n = 1
    · subst hn1
      unfold sourcePoly
      simp [hden, radical, Polynomial.cyclotomic_one]
    · unfold sourcePoly
      simp only [hn1, ↓reduceIte, hden]
      exact eval_one_cyclotomic_radical hn
  · intro hn1 hsq
    unfold sourcePoly
    have hne : n ≠ 1 := Nat.ne_of_gt hn1
    simp only [hne, ↓reduceIte, hden]
    rw [show radical n = n from Nat.prod_primeFactors_of_squarefree hsq]
  · intro hn1
    unfold sourcePoly
    have hne : n ≠ 1 := Nat.ne_of_gt hn1
    simp only [hne, ↓reduceIte, hden]
  · have h0 := h1 0
    simpa [Nat.gcd_zero_right] using h0
