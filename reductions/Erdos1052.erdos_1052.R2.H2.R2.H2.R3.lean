import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
Four small primes and the distribution of shifted prime factors

For an odd powerful core c, four simple odd prime factors lie below
4096 times one plus the number of prime factors of c with multiplicity.
After fixing the finite prefix, two possible sources of unbounded supports
remain. A shift can be a power of two, or its nontrivial odd part can avoid
every prescribed bounded odd prime. All remaining shifts share a finite budget.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

/-- Bound the number of shifts that are powers of two in the presence of a large prime pair. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096*(Ω c+1)) → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096*(Ω c+1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S, q) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 1+q → M < min p r →
      (S.filter (fun t => ordCompl[2] (1+t) = 1)).card ≤ K

/-- Bound the number of remaining shifts whose odd part avoids every prime up to Y. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096*(Ω c+1)) → 4 ≤ A.card →
    ∃ Y M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096*(Ω c+1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S, q) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 1+q → M < min p r →
      (S.filter (fun t => ordCompl[2] (1+t) ≠ 1 ∧
        ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1+t)).card ≤ K

theorem omegaProd (T : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ q ∈ T, f q ≠ 0) :
    Ω (∏ q ∈ T, f q) = ∑ q ∈ T, Ω (f q) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, cardFactors_mul, ih]
    · exact fun p hp => hn p (Finset.mem_insert_of_mem hp)
    · exact hn q (Finset.mem_insert_self _ _)
    · exact Finset.prod_ne_zero_iff.mpr (fun p hp => hn p (Finset.mem_insert_of_mem hp))

theorem boundedBudget {c X : ℕ} (hc : c ≠ 0) (S T : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hf : ∀ q ∈ T, 0 < f q ∧ f q ≤ X)
    (hdiv : (∏ q ∈ T, f q) ∣ c * ∏ p ∈ S, p) :
    (∑ q ∈ T, Ω (f q)) ≤ Ω c + (S.filter (· ≤ X)).card := by
  let A := S.filter (· ≤ X)
  let B := S.filter (fun p => ¬p ≤ X)
  have ha (p) (hp : p ∈ A) := (Finset.mem_filter.mp hp).1
  have hsplit : (∏ p ∈ A, p) * (∏ p ∈ B, p) = ∏ p ∈ S, p :=
    Finset.prod_filter_mul_prod_filter_not S _ _
  have cop : (∏ q ∈ T, f q).Coprime (∏ p ∈ B, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hpS,hpX⟩ := Finset.mem_filter.mp hp
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact ((hS p hpS).coprime_iff_not_dvd.mpr (fun hd =>
      hpX ((Nat.le_of_dvd (hf q hq).1 hd).trans (hf q hq).2))).symm
  rw [← hsplit, ← Nat.mul_assoc] at hdiv
  have htr := cop.dvd_of_dvd_mul_right hdiv
  have hA : (∏ p ∈ A, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p (ha p hp)).ne_zero
  have hT : (∏ q ∈ T, f q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hf q hq).1.ne'
  obtain ⟨d,hd⟩ := htr
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd
    exact (mul_ne_zero hc hA) hd
  have h := congrArg (fun n : ℕ => Ω n) hd
  change Ω (c * _) = Ω (_ * d) at h
  rw [cardFactors_mul hc hA, cardFactors_mul hT hd0,
    omegaProd A (fun p => p) (by exact fun p hp => (hS p (ha p hp)).ne_zero),
    omegaProd T f (fun q hq => (hf q hq).1.ne')] at h
  have hsum : (∑ p ∈ A, Ω p) = A.card := by
    calc
      _ = ∑ _p ∈ A, (1 : ℕ) := Finset.sum_congr rfl fun p hp => cardFactors_apply_prime (hS p (ha p hp))
      _ = A.card := by simp
  rw [hsum] at h
  change _ ≤ Ω c + A.card
  omega


theorem layers (T : Finset ℕ) (f : ℕ → ℕ) :
    T.card + (T.filter (fun q => 2 ≤ f q)).card ≤
      (∑ q ∈ T, f q) + (T.filter (fun q => f q = 0)).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    by_cases h0 : f q = 0 <;> by_cases h2 : 2 ≤ f q <;>
      simp [Finset.filter_insert, h0, h2, hq, Finset.sum_insert] <;> omega

theorem dyadic {c : ℕ} (hc : c ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hd : (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ p ∈ S, p) (k : ℕ) :
    let T := S.filter (· ≤ 2^(k+1))
    T.card + (T.filter (fun q => 2 ≤ Ω (ordCompl[2] (1+q)))).card ≤
      (S.filter (· ≤ 2^k)).card + Ω c + (k+1) := by
  let T := S.filter (· ≤ 2^(k+1))
  let f (q : ℕ) := ordCompl[2] (1+q)
  have hbound (q) (hq : q ∈ T) : 1+q ≤ 2^(k+1) := by
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hq
    obtain ⟨j,hj⟩ := (hS q hs).1.odd_of_ne_two (hS q hs).2
    rw [pow_succ] at hb ⊢
    omega
  have hfac (q : ℕ) : 2^((1+q).factorization 2) * f q = 1+q :=
    Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  have hf (q) (hq : q ∈ T) : 0 < f q ∧ f q ≤ 2^k := by
    obtain ⟨hqs,-⟩ := Finset.mem_filter.mp hq
    have hodd := (hS q hqs).1.odd_of_ne_two (hS q hqs).2
    have he : 0 < (1+q).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) (by obtain ⟨j,hj⟩ := hodd; omega)
    have hpow : 2 ≤ 2^((1+q).factorization 2) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) he : 2^1 ≤ _)
    have h := (Nat.mul_le_mul_right (f q) hpow).trans ((hfac q).le.trans (hbound q hq))
    rw [pow_succ] at h
    exact ⟨Nat.ordCompl_pos 2 (by omega),by omega⟩
  have hbudget := boundedBudget hc S T f (fun p hp => (hS p hp).1) hf
    ((Finset.prod_dvd_prod_of_subset T S f (Finset.filter_subset _ _)).trans hd)
  have hleaves : (T.filter (fun q => Ω (f q) = 0)).card ≤ k+1 := by
    let E := Finset.Icc 1 (k+1)
    have hsub : T.filter (fun q => Ω (f q) = 0) ⊆ E.image (fun e => 2^e-1) := by
      intro q hq
      obtain ⟨hT,hz⟩ := Finset.mem_filter.mp hq
      have hpos := (hf q hT).1
      have hone : f q = 1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp hz).resolve_left hpos.ne'
      have hh := hfac q
      rw [hone,mul_one] at hh
      have hupper := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (hh.le.trans (hbound q hT))
      have hqp := (hS q (Finset.mem_filter.mp hT).1).1.two_le
      have hlower : 1 ≤ (1+q).factorization 2 := by
        by_contra! hz
        have : (1+q).factorization 2 = 0 := by omega
        rw [this,pow_zero] at hh
        omega
      exact Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨hlower,hupper⟩,by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [E]))
  have h := layers T (fun q => Ω (f q))
  change T.card + (T.filter (fun q => 2 ≤ Ω (f q))).card ≤ _
  omega


theorem shellCount {c : ℕ} (hc : c ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hd : (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ p ∈ S, p) (k : ℕ) :
    (S.filter (fun q => 2^k < q ∧ q ≤ 2^(k+1))).card ≤ Ω c + (k+1) := by
  have h := dyadic hc S hS hd k
  dsimp only at h
  let A := S.filter (· ≤ 2^(k+1))
  have hle : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit := Finset.card_filter_add_card_filter_not (s:=A) (fun q => q ≤ 2^k)
  have hlow : A.filter (· ≤ 2^k) = S.filter (· ≤ 2^k) := by
    ext q
    by_cases hq : q ∈ S <;> simp [A,hq] <;> omega
  have hhi : A.filter (fun q => ¬ q ≤ 2^k) = S.filter (fun q => 2^k < q ∧ q ≤ 2^(k+1)) := by
    ext q
    by_cases hq : q ∈ S <;> simp [A,hq] <;> omega
  rw [hlow,hhi] at hsplit
  change _ + _ = (S.filter (· ≤ 2^(k+1))).card at hsplit
  omega

theorem reciprocalTail {c : ℕ} (hc : c ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hd : (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ p ∈ S, p) (k : ℕ) :
    (∑ q ∈ S.filter (fun q => 2^k < q), (1 : ℚ) / q) ≤
      (2*(Ω c : ℚ)+2*k+4)/2^k := by
  let F (j : ℕ) : ℚ := (2*(Ω c : ℚ)+2*j+4)/2^j
  have hshell (j : ℕ) :
      (∑ q ∈ S.filter (fun q => 2^j < q ∧ q ≤ 2^(j+1)), (1 : ℚ)/q) ≤ F j - F (j+1) := by
    let V := S.filter (fun q => 2^j < q ∧ q ≤ 2^(j+1))
    have hcard : (V.card : ℚ) ≤ (Ω c : ℚ) + (j+1) := by exact_mod_cast shellCount hc S hS hd j
    calc
      _ ≤ ∑ _q ∈ V, (1:ℚ)/2^j := Finset.sum_le_sum fun q hq => by
        have hn := (Finset.mem_filter.mp hq).2.1.le
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      _ = V.card / (2:ℚ)^j := by simp [div_eq_mul_inv]
      _ ≤ ((Ω c : ℚ)+(j+1))/2^j := div_le_div_of_nonneg_right hcard (by positivity)
      _ = F j - F (j+1) := by dsimp [F]; push_cast; rw [pow_succ]; ring
  have part (j n : ℕ) :
      (∑ q ∈ S.filter (fun q => 2^j < q ∧ q ≤ 2^(j+n)), (1:ℚ)/q) ≤ F j - F (j+n) := by
    induction n with
    | zero => simp [show ∀ q : ℕ, ¬(2^j < q ∧ q ≤ 2^j) from fun q => by omega]
    | succ n ih =>
      let T := S.filter (fun q => 2^j < q ∧ q ≤ 2^(j+(n+1)))
      have h := Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ 2^(j+n)) (fun q => (1:ℚ)/q)
      have h1 : 2^j ≤ 2^(j+n) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2^(j+n) ≤ 2^(j+(n+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hlo : T.filter (· ≤ 2^(j+n)) = S.filter (fun q => 2^j < q ∧ q ≤ 2^(j+n)) := by
        ext q
        by_cases hq : q ∈ S <;> simp [T,hq] <;> omega
      have hhi : T.filter (fun q => ¬ q ≤ 2^(j+n)) =
          S.filter (fun q => 2^(j+n) < q ∧ q ≤ 2^(j+n+1)) := by
        ext q
        by_cases hq : q ∈ S <;> simp [T,hq,Nat.add_assoc] <;> omega
      rw [hlo,hhi] at h
      change (∑ q ∈ T, _) ≤ _
      rw [← h]
      rw [← Nat.add_assoc]
      linarith [hshell (j+n)]
  let n := S.sup id
  have hall : S.filter (fun q => 2^k < q ∧ q ≤ 2^(k+n)) = S.filter (fun q => 2^k < q) := by
    ext q
    simp only [Finset.mem_filter]
    have hh (hq : q ∈ S) : q ≤ n := Finset.le_sup (f:=id) hq
    have hbig := Nat.lt_two_pow_self (n:=k+n)
    by_cases hq : q ∈ S
    · specialize hh hq
      simp [hq]
      omega
    · simp [hq]
  have hh := part k n
  rw [hall] at hh
  have hpos : 0 ≤ F (k+n) := by dsimp [F]; positivity
  change _ ≤ F k
  linarith


theorem smallDivisorCount {c X : ℕ} (hc : c ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    (hd : (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ p ∈ S, p) :
    (S.filter (fun q => ∃ p ∈ Finset.Icc 3 X, p.Prime ∧ p ∣ 1+q)).card ≤
      Ω c + (S.filter (· ≤ X)).card := by
  classical
  let P (q : ℕ) := ∃ p ∈ Finset.Icc 3 X, p.Prime ∧ p ∣ 1+q
  let T := S.filter P
  let f (q : ℕ) := if h : P q then h.choose else 1
  have hf (q) (hq : q ∈ T) : f q ∈ Finset.Icc 3 X ∧ (f q).Prime ∧ f q ∣ 1+q := by
    have h := (Finset.mem_filter.mp hq).2
    simpa [f,h] using h.choose_spec
  have hdiv : (∏ q ∈ T, f q) ∣ ∏ q ∈ S, ordCompl[2] (1+q) := by
    apply Dvd.dvd.trans _ (Finset.prod_dvd_prod_of_subset T S (fun q => ordCompl[2] (1+q)) (Finset.filter_subset _ _))
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨hI,hpr,hdiv⟩ := hf q hq
    have h3 := (Finset.mem_Icc.mp hI).1
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hdiv (hpr.odd_of_ne_two (by omega) |>.not_two_dvd_nat)
  have h := boundedBudget hc S T f hS
    (fun q hq => ⟨(hf q hq).2.1.pos,(Finset.mem_Icc.mp (hf q hq).1).2⟩) (hdiv.trans hd)
  have hs : (∑ q ∈ T, Ω (f q)) = T.card := by
    calc
      _ = ∑ _q ∈ T, (1 : ℕ) := Finset.sum_congr rfl fun q hq => cardFactors_apply_prime (hf q hq).2.1
      _ = _ := by simp
  simpa only [hs] using h

theorem coreProduct {a c : ℕ} (ha : a ≠ 0) (hc : Odd c) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (1+2^a) * ∏ p ∈ c.primeFactors, (1+p^c.factorization p) := by
  have h2c : ¬ 2 ∣ c := by obtain ⟨z,hz⟩ := hc; omega
  have hn := (Nat.two_pow_pos a).ne'
  have hdis : Disjoint ({2} : Finset ℕ) c.primeFactors :=
    Finset.disjoint_singleton_left.mpr (fun h => h2c (Nat.dvd_of_mem_primeFactors h))
  rw [Nat.primeFactors_mul hn hc.pos.ne', Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.prod_union hdis, Finset.prod_singleton]
  have hfac := Nat.factorization_mul hn hc.pos.ne'
  rw [hfac]
  simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hne : 2 ≠ p := fun he => h2c (he ▸ Nat.dvd_of_mem_primeFactors hp)
  simp [Finsupp.single_eq_of_ne hne.symm]

-- Fixed-length product finiteness from the merged R1 reduction (Subbarao and Warren).
theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

theorem boundedCard {c : ℕ} (hc : Odd c) (K : ℕ) :
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 0 < a → S.card ≤ K →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) →
      (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
      ∀ q ∈ S, q ≤ L := by
  classical
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let r : ℝ := 2*c/D
  let good (j : ℕ) := {T : Finset ℕ | T.card = j ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}
  have hg (j) : (good j).Finite := finite_finsets_prod_one_add_inv j r
  let allT := (Finset.range (K+2)).biUnion (fun j => (hg j).toFinset)
  refine ⟨allT.sup (fun T => T.sup id),?_⟩
  intro a S ha hsize hS hbal q hq
  have hmem : 2^a ∉ S := fun h => (hS _ h).2 (dvd_mul_right _ _)
  let T := insert (2^a) S
  have hpos : ∀ q ∈ T, 0 < q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact Nat.two_pow_pos _
    · exact (hS q h).1.pos
  have hT : T ∈ good (S.card+1) := by
    refine ⟨Finset.card_insert_of_notMem hmem,hpos,?_⟩
    have hratio (p : ℕ) (hp : 0 < p) : 1+(p:ℝ)⁻¹ = (1+p)/p := by
      have hpn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      ring
    have hreal : (1+(2:ℝ)^a)*(D:ℝ)*(∏ p ∈ S, (1+(p:ℝ))) =
        2*((2:ℝ)^a*c)*(∏ p ∈ S, (p:ℝ)) := by
      rw [coreProduct ha.ne' hc] at hbal
      change (1+2^a)*D*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) at hbal
      have hh := congrArg (fun n : ℕ => (n : ℝ)) hbal
      push_cast at hh
      exact hh
    have hDn : (D:ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun p hp => by positivity) : D ≠ 0)
    have hspos : (∏ p ∈ S, (p:ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hS p hp).1.ne_zero
    rw [Finset.prod_congr rfl (fun p hp => hratio p (hpos p hp)), Finset.prod_div_distrib]
    simp only [T, Finset.prod_insert hmem, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [r]
    apply (div_eq_div_iff (mul_ne_zero (by positivity) hspos) hDn).2
    linarith only [show (1 + (2:ℝ)^a) * (∏ p ∈ S, (1+(p:ℝ))) * D =
      2*c*((2:ℝ)^a*(∏ p ∈ S,(p:ℝ))) by linear_combination hreal]
  have hall : T ∈ allT := Finset.mem_biUnion.mpr ⟨S.card+1,Finset.mem_range.mpr (by omega),
    (hg _).mem_toFinset.mpr hT⟩
  exact (Finset.le_sup (f:=id) (show q ∈ T from Finset.mem_insert_of_mem hq)).trans (Finset.le_sup (f:=fun U : Finset ℕ => U.sup id) hall)

open OMA.R_Erdos1052_erdos_1052_R2

theorem tailProduct (T : Finset ℕ) :
    (1 - ∑ q ∈ T, (1:ℚ)/q) * ∏ q ∈ T, (1+(q:ℚ)⁻¹) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    let s := ∑ p ∈ T, (1:ℚ)/p
    let x := (q:ℚ)⁻¹
    let P := ∏ p ∈ T, (1+(p:ℚ)⁻¹)
    have hs : 0 ≤ s := Finset.sum_nonneg fun p _ => by positivity
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hP : 0 ≤ P := Finset.prod_nonneg fun p _ => by positivity
    change (1-(1/(q:ℚ)+s))*((1+x)*P) ≤ 1
    rw [one_div]
    calc
      _ = ((1-s)-x*(s+x))*P := by dsimp only [x]; ring
      _ ≤ (1-s)*P := mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hx (add_nonneg hs hx))) hP
      _ ≤ _ := ih

theorem fourSmall {a c k : ℕ} (ha : 5 ≤ a) (hc : Odd c)
    (hcore : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q))
    (hk : 133*(2*Ω c+2*k+4) < 2^k) :
    4 ≤ (S.filter (· ≤ 2^k)).card := by
  let A := S.filter (· ≤ 2^k)
  let B := S.filter (fun q => ¬q ≤ 2^k)
  let f (p : ℕ) := 1 + (p:ℚ)⁻¹
  let e (p : ℕ) := if p ∈ c.primeFactors then c.factorization p else 1
  let g (p : ℕ) := 1 + ((p:ℚ)^c.factorization p)⁻¹
  have har : 0 < a := by omega
  have h2c : ¬ 2 ∣ c := by obtain ⟨j,hj⟩ := hc; omega
  have hS2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(hS p hp).1,
    by rintro rfl; exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 har.ne') _)⟩
  have hnA (p) (hp : p ∈ A) : p ∉ c.primeFactors := fun hm =>
    (hS p (Finset.mem_filter.mp hp).1).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hm) _)
  have hdis : Disjoint c.primeFactors A := Finset.disjoint_left.mpr fun _ hp hA => hnA _ hA hp
  have hprim (p) (hp : p ∈ c.primeFactors ∪ A) : p.Prime ∧ p ≠ 2 ∧ 0 < e p := by
    rcases Finset.mem_union.mp hp with hm | hA
    · have hv := hcore p hm
      refine ⟨Nat.prime_of_mem_primeFactors hm,fun he => h2c (he ▸ Nat.dvd_of_mem_primeFactors hm),?_⟩
      simpa only [e,if_pos hm] using (show 0 < c.factorization p by omega)
    · obtain ⟨hpr,hne⟩ := hS2 p (Finset.mem_filter.mp hA).1
      exact ⟨hpr,hne,by simp only [e,if_neg (hnA p hA)]; decide⟩
  by_contra! hl
  have hsmall : ((c.primeFactors ∪ A).filter (fun p => e p = 1)).card ≤ 3 := by
    have hs : (c.primeFactors ∪ A).filter (fun p => e p = 1) ⊆ A := by
      intro p hp
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp hs with hc' | hA
      · have hv := hcore p hc'
        simp only [e,if_pos hc'] at he
        omega
      · exact hA
    exact (Finset.card_le_card hs).trans (by dsimp [A]; omega)
  have hprefix := few_simple_odd_product hprim hsmall
  rw [Finset.prod_union hdis] at hprefix
  have hca : (∏ p ∈ c.primeFactors, (1 + ((p:ℚ)^e p)⁻¹)) = ∏ p ∈ c.primeFactors, g p :=
    Finset.prod_congr rfl fun p hp => by simp only [g,e,if_pos hp]
  have haa : (∏ p ∈ A, (1 + ((p:ℚ)^e p)⁻¹)) = ∏ p ∈ A, f p :=
    Finset.prod_congr rfl fun p hp => by simp only [f,e,if_neg (hnA p hp),pow_one]
  rw [hca,haa] at hprefix
  let C := ∏ p ∈ c.primeFactors, g p
  let L := ∏ p ∈ A, f p
  let U := ∏ p ∈ B, f p
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility har hc S hbal
  have htail := reciprocalTail hc.pos.ne' S hS2 ((dvd_mul_left _ _).trans hseed) k
  have hmass : (∑ q ∈ B, (1:ℚ)/q) < 1/133 := by
    have hcast : 133*(2*(Ω c:ℚ)+2*k+4) < (2:ℚ)^k := by exact_mod_cast hk
    have hratio : (2*(Ω c:ℚ)+2*k+4)/2^k < 1/133 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simpa [B,not_le] using htail.trans_lt hratio
  have heven : (1 : ℚ)+(2^a:ℚ)⁻¹ ≤ 33/32 := by
    have h := inv_anti₀ (by norm_num : (0:ℚ)<2^5) (pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) ha)
    norm_num at h
    linarith
  have hUpos : 0 < U := Finset.prod_pos fun q _ => by dsimp [f]; positivity
  have hUaux := tailProduct B
  change (1-_) * U ≤ 1 at hUaux
  have hU : U < 133/132 := by nlinarith only [hUaux, mul_pos (sub_pos.mpr hmass) hUpos]
  have hCpos : 0 ≤ C := Finset.prod_nonneg fun q _ => by dsimp [g]; positivity
  have hLpos : 0 ≤ L := Finset.prod_nonneg fun q _ => by dsimp [f]; positivity
  have htotal : (1+(2^a:ℚ)⁻¹) * (C*L) * U = 2 := by
    have hpq {x : ℚ} (hx : 0 < x) : 1+x⁻¹ = (1+x)/x := by field_simp; ring
    have hC : C = ((∏ p ∈ c.primeFactors, (1+p^c.factorization p) : ℕ):ℚ)/c := by
      dsimp [C,g]
      rw [Finset.prod_congr rfl (fun (p:ℕ) (hp : p ∈ c.primeFactors) => hpq (x:=(p:ℚ)^c.factorization p) (pow_pos
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _)), Finset.prod_div_distrib]
      norm_cast
      rw [prod_primeFactors_pow_self hc.pos.ne']
    have hLU : L*U = ((∏ q ∈ S,(1+q) : ℕ):ℚ)/((∏ q ∈ S,q : ℕ):ℚ) := by
      change (∏ q ∈ A, f q)*(∏ q ∈ B, f q) = _
      rw [Finset.prod_filter_mul_prod_filter_not S _ f,
        Finset.prod_congr rfl (fun (p:ℕ) (hp : p ∈ S) => hpq (x:=(p:ℚ)) (by exact_mod_cast (hS p hp).1.pos)),
        Finset.prod_div_distrib]
      push_cast
      rfl
    rw [mul_assoc, mul_assoc, hLU, hC, hpq (x:=(2:ℚ)^a) (by positivity)]
    have hcn : (c:ℚ) ≠ 0 := by exact_mod_cast hc.pos.ne'
    have hs : ((∏ q ∈ S, q : ℕ):ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).1.ne_zero) : (∏ q ∈ S,q) ≠ 0)
    rw [coreProduct har.ne' hc] at hbal
    have hh := congrArg (fun n : ℕ => (n:ℚ)) hbal
    push_cast at hh ⊢
    have hsn : (∏ p ∈ S, (p:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hS p hp).1.ne_zero
    field_simp [hsn,hcn]
    linear_combination hh
  have hpartial := mul_le_mul heven hprefix (mul_nonneg hCpos hLpos) (by norm_num : (0:ℚ) ≤ 33/32)
  change (1+(2^a:ℚ)⁻¹)*(C*L) ≤ _ at hpartial
  have hbound := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpartial hU hUpos.le
    (by norm_num : (0:ℚ) < 33/32 * (256/133))
  rw [htotal] at hbound
  norm_num at hbound

theorem fourSmallLinear {a c : ℕ} (ha : 5 ≤ a) (hc : Odd c)
    (hcore : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    4 ≤ (S.filter (· ≤ 4096*(Ω c+1))).card := by
  let j := Nat.log 2 (Ω c+1)
  have hlog : 2^j ≤ Ω c+1 := Nat.pow_log_le_self 2 (by omega)
  have hupper : Ω c+1 < 2^j*2 := by
    simpa only [j,Nat.pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) (Ω c+1)
  have hpow := Nat.lt_two_pow_self (n:=j)
  have h := fourSmall (k:=j+12) ha hc hcore S hS hbal (by
    rw [pow_add]
    norm_num
    omega)
  refine h.trans (Finset.card_le_card ?_)
  intro q hq
  obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hq
  rw [pow_add] at hb
  norm_num at hb
  exact Finset.mem_filter.mpr ⟨hs,by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H2 := by
  classical
  intro h1 h2 c hc hcore
  let X := 4096*(Ω c+1)
  let G := (Finset.Icc 3 X).powerset.filter (fun A => 4 ≤ A.card)
  have per (A : Finset ℕ) (hA : A ∈ G) :
      ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a → S.filter (· ≤ X) = A → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S, q) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 1+q → min p r ≤ V := by
    obtain ⟨hin,h4⟩ := Finset.mem_filter.mp hA
    have hsmall := Finset.mem_powerset.mp hin
    obtain ⟨M,K,hM⟩ := h1 c hc hcore A hsmall h4
    obtain ⟨Y,N,J,hN⟩ := h2 c hc hcore A hsmall h4
    obtain ⟨L,hL⟩ := boundedCard hc (K+J+Ω c+(Y+1))
    refine ⟨max (max M N) (L+1),?_⟩
    intro a S b u ha hprefix hsub hpr hbal q hq p r hp hr hdiv
    by_contra! hlarge
    have hM' : M < min p r := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlarge
    have hN' : N < min p r := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlarge
    have hm := hM a S ha hprefix hsub hpr hbal q hq p r hp hr hdiv hM'
    have hn := hN a S ha hprefix hsub hpr hbal q hq p r hp hr hdiv hN'
    have har : 0 < a := by omega
    have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility har hc S hbal
    have hcount := smallDivisorCount (X:=Y) hc.pos.ne' S (fun t ht => (hpr t ht).1)
      ((dvd_mul_left _ _).trans hseed)
    let leaf (q : ℕ) := ordCompl[2] (1+q) = 1
    let small (q : ℕ) := ∃ p ∈ Finset.Icc 3 Y, p.Prime ∧ p ∣ 1+q
    have cover : S ⊆ ((S.filter leaf ∪ S.filter (fun q => ¬leaf q ∧ ¬small q)) ∪ S.filter small) := by
      intro t ht
      by_cases hl : leaf t <;> by_cases hs : small t <;> simp [ht,hl,hs]
    have hcnt := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have hu := Finset.card_union_le (S.filter leaf) (S.filter (fun q => ¬leaf q ∧ ¬small q))
    have hY : (S.filter (· ≤ Y)).card ≤ Y+1 := by
      have hs : S.filter (· ≤ Y) ⊆ Finset.range (Y+1) := fun t ht =>
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; omega)
      simpa using Finset.card_le_card hs
    change (S.filter leaf).card ≤ K at hm
    change (S.filter (fun q => ¬leaf q ∧ ¬small q)).card ≤ J at hn
    change (S.filter small).card ≤ _ at hcount
    have hs : S.card ≤ K+J+Ω c+(Y+1) := by omega
    have hqL := hL a S har hs hpr hbal q hq
    have hpp := Nat.le_of_dvd (by omega : 0 < 1+q) ((dvd_mul_right p r).trans hdiv)
    omega
  let val (A : {T // T ∈ G}) := (per A.val A.property).choose
  refine ⟨G.attach.sup val,?_⟩
  intro a S b u ha _ hsub hpr hbal q hq p r hp hr hdiv
  let A := S.filter (· ≤ X)
  have h4 : 4 ≤ A.card := fourSmallLinear ha hc hcore S hpr hbal
  have hins : A ⊆ Finset.Icc 3 X := by
    intro t ht
    obtain ⟨hS,hX⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hS)).1,hX⟩
  have hA : A ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins,h4⟩
  exact ((per A hA).choose_spec a S ha rfl hsub hpr hbal q hq p r hp hr hdiv).trans
    (Finset.le_sup (f:=val) (Finset.mem_attach G ⟨A,hA⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3
