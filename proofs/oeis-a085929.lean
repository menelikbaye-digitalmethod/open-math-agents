import OMAStatements.S_oeis_a085929

open scoped BigOperators
open Finset Nat
open OMA.S_oeis_a085929

namespace OEA085929

/-! ### Module 1: primeSignature and prime-stripping helpers -/

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left t (Finset.mem_inter.mp hx).1)
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x :=
      sum_union_le_of_nonneg fun x hx => hf x (by simpa [Finset.biUnion_insert] using hx)
    have h2 : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x :=
      ih fun x hx => hf x (Finset.mem_biUnion.mpr (by
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩))
    linarith

lemma primeSignature_card (n : ℕ) : (primeSignature n).card = n.primeFactors.card := by
  simp [primeSignature, Nat.support_factorization]

lemma primeSignature_one : primeSignature 1 = 0 := by
  simp [primeSignature]

lemma primeSignature_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    primeSignature (a * b) = primeSignature a + primeSignature b := by
  unfold primeSignature
  have hfac : (a * b).factorization = a.factorization + b.factorization :=
    Nat.factorization_mul ha hb
  have hdisj : Disjoint a.factorization.support b.factorization.support := by
    rw [Nat.support_factorization, Nat.support_factorization]
    exact hcop.disjoint_primeFactors
  have hsupp : (a * b).factorization.support =
      a.factorization.support.disjUnion b.factorization.support hdisj := by
    rw [Finset.disjUnion_eq_union, Nat.support_factorization, Nat.support_factorization,
      Nat.support_factorization]
    exact Nat.primeFactors_mul ha hb
  rw [hsupp, Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hpb : p ∉ b.factorization.support := Finset.disjoint_left.mp hdisj hp
    have hb0 : b.factorization p = 0 := Finsupp.notMem_support_iff.mp hpb
    simp [hfac, hb0]
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hpa : p ∉ a.factorization.support := Finset.disjoint_right.mp hdisj hp
    have ha0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hpa
    simp [hfac, ha0]

lemma primeSignature_of_squarefree {n : ℕ} (hn : Squarefree n) :
    primeSignature n = Multiset.replicate n.primeFactors.card 1 := by
  unfold primeSignature
  have hval : ∀ p ∈ n.factorization.support.val, n.factorization p = 1 := by
    intro p hp
    have hpf : p ∈ n.primeFactors := by rwa [← Nat.support_factorization]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpos : 0 < n.factorization p := Finsupp.mem_support_iff.mp hp |> Nat.pos_of_ne_zero
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hsq : p ^ 2 ∣ n :=
        (pow_dvd_pow p hgt).trans (Nat.ordProj_dvd n p)
      have hu : IsUnit p := hn p (by simpa [sq] using hsq)
      exact hprime.ne_one (Nat.isUnit_iff.mp hu)
    omega
  calc n.factorization.support.val.map n.factorization
      = n.factorization.support.val.map (fun _ => 1) := Multiset.map_congr rfl hval
    _ = Multiset.replicate n.factorization.support.val.card 1 := Multiset.map_const' _ 1
    _ = Multiset.replicate n.primeFactors.card 1 := by
        simp [Nat.support_factorization]

lemma two_pow_primeFactors_card_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card
      = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpos : 1 ≤ n.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
        calc 2 ≤ p := hprime.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos hpos
    _ = n := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self hn

lemma primeFactors_card_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Nat.le_log_of_pow_le (by norm_num) (two_pow_primeFactors_card_le hn)

lemma two_pow_sum_factorization_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ (∑ p ∈ n.primeFactors, n.factorization p) ≤ n := by
  calc 2 ^ (∑ p ∈ n.primeFactors, n.factorization p)
      = ∏ p ∈ n.primeFactors, 2 ^ n.factorization p := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        exact Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = n := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self hn

lemma sum_factorization_le_log (n : ℕ) :
    (∑ p ∈ n.primeFactors, n.factorization p) ≤ Nat.log 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Nat.le_log_of_pow_le (by norm_num) (two_pow_sum_factorization_le hn)

def stripPrimes (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p

def keepPrimes (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors ∩ S, p ^ n.factorization p

lemma keepPrimes_mul_stripPrimes (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    keepPrimes S n * stripPrimes S n = n := by
  unfold keepPrimes stripPrimes
  have hdisj : Disjoint (n.primeFactors ∩ S) (n.primeFactors \ S) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 =>
      (Finset.mem_sdiff.mp hp2).2 (Finset.mem_inter.mp hp1).2
  rw [← Finset.prod_union hdisj]
  have hu : n.primeFactors ∩ S ∪ n.primeFactors \ S = n.primeFactors := by
    ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [hu, ← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

lemma stripPrimes_pos (S : Finset ℕ) (n : ℕ) : 0 < stripPrimes S n := by
  unfold stripPrimes
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _

lemma keepPrimes_pos (S : Finset ℕ) (n : ℕ) : 0 < keepPrimes S n := by
  unfold keepPrimes
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos _

lemma stripPrimes_dvd (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : stripPrimes S n ∣ n :=
  ⟨keepPrimes S n, by rw [mul_comm, keepPrimes_mul_stripPrimes S hn]⟩

lemma stripPrimes_le (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : stripPrimes S n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (stripPrimes_dvd S hn)

lemma factorization_stripPrimes (S : Finset ℕ) (n p : ℕ) :
    (stripPrimes S n).factorization p = if p ∈ S then 0 else n.factorization p := by
  unfold stripPrimes
  rw [Nat.factorization_prod (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ n.primeFactors \ S,
      (q ^ n.factorization q).factorization p = if q = p then n.factorization q else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    rw [hqp.factorization_pow]
    simp [Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hpS : p ∈ S
  · simp [hpS]
  · simp only [hpS, ↓reduceIte, Finset.mem_sdiff, not_false_eq_true, and_true]
    by_cases hpf : p ∈ n.primeFactors
    · simp [hpf]
    · simp only [hpf, ↓reduceIte]
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpf
      exact hpf.symm

lemma prime_dvd_stripPrimes_iff (S : Finset ℕ) {n p : ℕ} (hp : p.Prime) :
    p ∣ stripPrimes S n ↔ p ∉ S ∧ p ∣ n ∧ n ≠ 0 := by
  have hpos : stripPrimes S n ≠ 0 := (stripPrimes_pos S n).ne'
  rw [hp.dvd_iff_one_le_factorization hpos, factorization_stripPrimes]
  by_cases hpS : p ∈ S
  · simp [hpS]
  · simp only [hpS, ↓reduceIte, not_false_eq_true, true_and]
    by_cases hn : n = 0
    · simp [hn]
    · rw [← hp.dvd_iff_one_le_factorization hn]
      simp [hn]

lemma coprime_keepPrimes_stripPrimes (S : Finset ℕ) (n : ℕ) :
    Nat.Coprime (keepPrimes S n) (stripPrimes S n) := by
  refine Nat.coprime_of_dvd fun p hp hdk hds => ?_
  have h1 := (prime_dvd_stripPrimes_iff S hp).mp hds
  unfold keepPrimes at hdk
  rw [hp.prime.dvd_finsetProd_iff] at hdk
  rcases hdk with ⟨q, hq, hpq⟩
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1
  have hqeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  exact h1.1 (hqeq ▸ (Finset.mem_inter.mp hq).2)

/-! ### Module 2: Elementary Chebyshev and Prime Reciprocal Bounds -/

lemma prod_primes_Ioc_le_four_pow (X : ℕ) :
    (∏ p ∈ (Finset.Ioc X (2 * X)).filter Nat.Prime, p) ≤ 4 ^ X := by
  have h1 : primorial (X + X) ∣ primorial X * Nat.choose (X + X) X :=
    primorial_add_dvd le_rfl
  rw [primorial_add] at h1
  have h2 : (∏ p ∈ (Finset.Ico (X + 1) (X + X + 1)).filter Nat.Prime, p) ∣
      Nat.choose (X + X) X :=
    (Nat.mul_dvd_mul_iff_left (primorial_pos X)).mp h1
  have hset : (Finset.Ioc X (2 * X)).filter Nat.Prime =
      (Finset.Ico (X + 1) (X + X + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
  rw [hset]
  have hpos : 0 < Nat.choose (X + X) X := Nat.choose_pos (by omega)
  have hle : (∏ p ∈ (Finset.Ico (X + 1) (X + X + 1)).filter Nat.Prime, p) ≤
      Nat.choose (X + X) X := Nat.le_of_dvd hpos h2
  have hcb : Nat.choose (X + X) X ≤ 4 ^ X := by
    rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_le_four_pow X
  exact hle.trans hcb

lemma sum_inv_primes_Ioc_le (X : ℕ) (hX : 2 ≤ X) :
    ∑ p ∈ (Finset.Ioc X (2 * X)).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log 4 / Real.log X := by
  set S := (Finset.Ioc X (2 * X)).filter Nat.Prime
  have hXpos : (0 : ℝ) < X := by positivity
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpow : (X : ℕ) ^ S.card ≤ 4 ^ X := by
    calc (X : ℕ) ^ S.card
        = ∏ _p ∈ S, X := by simp
      _ ≤ ∏ p ∈ S, p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
      _ ≤ 4 ^ X := prod_primes_Ioc_le_four_pow X
  have hpowR : ((X : ℝ) ^ S.card) ≤ (4 : ℝ) ^ X := by exact_mod_cast hpow
  have hlog : (S.card : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) * Real.log 4 := by
    have h1 := Real.log_le_log (pow_pos hXpos _) hpowR
    rwa [Real.log_pow, Real.log_pow] at h1
  have hcard : (S.card : ℝ) / (X : ℝ) ≤ Real.log 4 / Real.log (X : ℝ) := by
    rw [div_le_div_iff₀ hXpos hlogX]
    linarith
  calc ∑ p ∈ S, (1 : ℝ) / p
      ≤ ∑ _p ∈ S, (1 : ℝ) / X := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hlt : X < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le hXpos (by exact_mod_cast hlt.le)
    _ = (S.card : ℝ) / (X : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ Real.log 4 / Real.log (X : ℝ) := hcard

lemma real_log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (Real.exp_pos 1).le
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h := Real.log_le_log (by norm_num) h4
  rwa [Real.log_exp] at h

lemma sum_inv_primes_Ioc_two_pow_mul_le (B K : ℕ) (hB : 2 ≤ B) :
    ∑ p ∈ (Finset.Ioc B (2 ^ K * B)).filter Nat.Prime, (1 : ℝ) / p ≤
      (K : ℝ) * (2 / Real.log B) := by
  induction K with
  | zero =>
    simp
  | succ k ih =>
    have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hdisj : Disjoint ((Finset.Ioc B (2 ^ k * B)).filter Nat.Prime)
        ((Finset.Ioc (2 ^ k * B) (2 * (2 ^ k * B))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    have hunion : (Finset.Ioc B (2 ^ (k + 1) * B)).filter Nat.Prime =
        (Finset.Ioc B (2 ^ k * B)).filter Nat.Prime ∪
        (Finset.Ioc (2 ^ k * B) (2 * (2 ^ k * B))).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
      have hB1 : B ≤ 2 ^ k * B := Nat.le_mul_of_pos_left B (pow_pos (by norm_num) k)
      have heq : 2 ^ (k + 1) * B = 2 * (2 ^ k * B) := by ring
      rw [heq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ 2 ^ k * B
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hunion, Finset.sum_union hdisj]
    have hstep : ∑ p ∈ (Finset.Ioc (2 ^ k * B) (2 * (2 ^ k * B))).filter Nat.Prime, (1 : ℝ) / p ≤
        2 / Real.log B := by
      have h2kB : 2 ≤ 2 ^ k * B := hB.trans (Nat.le_mul_of_pos_left B (pow_pos (by norm_num) k))
      have h1 := sum_inv_primes_Ioc_le (2 ^ k * B) h2kB
      have hlogle : Real.log (B : ℝ) ≤ Real.log ((2 ^ k * B : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast (Nat.le_mul_of_pos_left B (pow_pos (by norm_num) k))
      have h2 : Real.log 4 / Real.log ((2 ^ k * B : ℕ) : ℝ) ≤ 2 / Real.log (B : ℝ) := by
        calc Real.log 4 / Real.log ((2 ^ k * B : ℕ) : ℝ)
            ≤ 2 / Real.log ((2 ^ k * B : ℕ) : ℝ) := by
              gcongr; exact real_log_four_le_two
          _ ≤ 2 / Real.log (B : ℝ) := by
              gcongr
      exact h1.trans h2
    push_cast
    linarith

lemma harmonic_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / k ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / (m + 1 : ℕ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hdiff : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
            -Real.log ((m : ℝ) / (m + 1 : ℕ)) := by
          rw [Real.log_div hmpos.ne' hm1pos.ne']; ring
        rw [hdiff]
        have hle := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        have hcalc : (m : ℝ) / (m + 1 : ℕ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

lemma sum_inv_primes_le (Y : ℕ) (hY : 4 ≤ Y) :
    ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / p ≤
      2 * Real.log (Nat.log 2 Y + 1 : ℕ) + 5 := by
  set L := Nat.log 2 Y
  have hL : 2 ≤ L := by
    have : 2 ≤ Nat.log 2 4 := by decide
    exact this.trans (Nat.log_mono_right hY)
  have hYlt : Y < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) Y
  have hsub : (Finset.Icc 1 Y).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc 1 L).biUnion fun k =>
        (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hprime := hp.2
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      have hp3 : 3 ≤ p := by
        have := hprime.two_le; omega
      set k := Nat.log 2 (p - 1)
      refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · have : 1 ≤ Nat.log 2 2 := by decide
          exact this.trans (Nat.log_mono_right (by omega))
        · exact Nat.log_mono_right (by omega)
      · simp only [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hprime⟩
        · have h1 : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
          omega
        · have h2 : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
  calc ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / p
      ≤ ∑ p ∈ insert 2 ((Finset.Icc 1 L).biUnion fun k =>
          (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (1 : ℝ) / 2 + ∑ p ∈ (Finset.Icc 1 L).biUnion (fun k =>
          (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime), (1 : ℝ) / p := by
        by_cases h2 : 2 ∈ (Finset.Icc 1 L).biUnion (fun k =>
            (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime)
        · rw [Finset.insert_eq_of_mem h2]; linarith
        · rw [Finset.sum_insert h2]; norm_num
    _ ≤ (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 1 L,
          ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, (1 : ℝ) / p := by
        gcongr
        exact sum_biUnion_le_of_nonneg fun _ _ => by positivity
    _ ≤ (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 1 L, (2 : ℝ) / k := by
        gcongr with k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have h2k : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
        have hstep := sum_inv_primes_Ioc_le (2 ^ k) h2k
        have hlogeq : Real.log 4 / Real.log ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) / k := by
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, Real.log_pow]; norm_num
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, h4]
          field_simp [hlog2]
        rwa [hlogeq] at hstep
    _ = (1 : ℝ) / 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (1 : ℝ) / k := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (1 : ℝ) / 2 + 2 * (Real.log (L : ℝ) + 1) := by
        gcongr
        exact harmonic_le_log_add_one L (by omega)
    _ ≤ 2 * Real.log (L + 1 : ℕ) + 5 := by
        have hlogle : Real.log (L : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ L)
        linarith

lemma primeCounting_two_mul_ge (m : ℕ) (hm : 4 ≤ m) :
    2 * m ≤ (Nat.log 2 (2 * m) + 1) *
      (((Finset.Icc 1 (2 * m)).filter Nat.Prime).card + 1) := by
  set S := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  set b := Nat.log 2 (2 * m) + 1
  have h2mlt : 2 * m < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) (2 * m)
  have hcb_gt : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm
  have hcb_le : Nat.centralBinom m ≤ (2 * m) ^ S.card := by
    have hprod : ∏ p ∈ (Nat.centralBinom m).primeFactors,
        p ^ (Nat.centralBinom m).factorization p = Nat.centralBinom m := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self (Nat.centralBinom_ne_zero m)
    have hsub : (Nat.centralBinom m).primeFactors ⊆ S := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hprime := Nat.prime_of_mem_primeFactors hp
      refine ⟨⟨hprime.one_le, ?_⟩, hprime⟩
      have hpos : 0 < (Nat.centralBinom m).factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      exact Nat.le_two_mul_of_factorization_centralBinom_pos hpos
    calc Nat.centralBinom m
        = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
          hprod.symm
      _ ≤ ∏ p ∈ S, p ^ (Nat.centralBinom m).factorization p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
            Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
      _ ≤ ∏ _p ∈ S, (2 * m) := by
          refine Finset.prod_le_prod' fun p _ => ?_
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.pow_factorization_choose_le (by omega)
      _ = (2 * m) ^ S.card := by simp
  have hpow : 2 ^ (2 * m) ≤ 2 ^ (b * (S.card + 1)) := by
    calc 2 ^ (2 * m)
        = 4 ^ m := by rw [pow_mul]; norm_num
      _ ≤ m * Nat.centralBinom m := hcb_gt.le
      _ ≤ (2 * m) * (2 * m) ^ S.card := Nat.mul_le_mul (by omega) hcb_le
      _ = (2 * m) ^ (S.card + 1) := by rw [pow_succ, mul_comm]
      _ ≤ (2 ^ b) ^ (S.card + 1) := Nat.pow_le_pow_left h2mlt.le _
      _ = 2 ^ (b * (S.card + 1)) := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

lemma exists_many_primes_gt (Z K : ℕ) (hZ : 2 ≤ Z) (hK : 1 ≤ K) :
    let H := Z + K + 100
    let U := 2 * H * (Nat.log 2 H + 10)
    K ≤ ((Finset.Ioc Z U).filter Nat.Prime).card := by
  intro H U
  set m := H * (Nat.log 2 H + 10)
  have hH : 100 ≤ H := by omega
  have hm : 4 ≤ m := by
    dsimp [m]
    exact Nat.le_trans (by norm_num : 4 ≤ 100 * 10) (Nat.mul_le_mul hH (by omega))
  have hUeq : U = 2 * m := by dsimp [U, m]; ring
  have hlogH_le : Nat.log 2 H ≤ H / 4 := by
    have hpow : ∀ n : ℕ, 4 ≤ n → 2 ^ n ≥ 4 * n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 3 with rfl | hk
        · decide
        · have hk4 : 4 ≤ k := by omega
          have := ih hk4
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
    by_contra hgt
    push Not at hgt
    have h1 : 4 ≤ Nat.log 2 H := by omega
    have h2 := hpow (Nat.log 2 H) h1
    have h3 : 2 ^ Nat.log 2 H ≤ H := Nat.pow_log_le_self 2 (by omega)
    omega
  have h2m_le : 2 * m ≤ H ^ 2 := by
    have hfac : 2 * (Nat.log 2 H + 10) ≤ H := by omega
    calc 2 * m = H * (2 * (Nat.log 2 H + 10)) := by dsimp [m]; ring
      _ ≤ H * H := Nat.mul_le_mul_left H hfac
      _ = H ^ 2 := by ring
  have hlog2m : Nat.log 2 (2 * m) + 1 ≤ 2 * (Nat.log 2 H + 10) := by
    have h1 : Nat.log 2 (2 * m) ≤ Nat.log 2 (H ^ 2) := Nat.log_mono_right h2m_le
    have h2 : Nat.log 2 (H ^ 2) ≤ 2 * Nat.log 2 H + 1 := by
      have hlt : H < 2 ^ (Nat.log 2 H + 1) := Nat.lt_pow_succ_log_self (by norm_num) H
      have hsq : H ^ 2 < 2 ^ (2 * Nat.log 2 H + 2) := by
        calc H ^ 2 < (2 ^ (Nat.log 2 H + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
          _ = 2 ^ (2 * Nat.log 2 H + 2) := by rw [← pow_mul]; ring_nf
      have := Nat.log_lt_of_lt_pow (by positivity) hsq
      omega
    omega
  have hcheb := primeCounting_two_mul_ge m hm
  set S_all := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  have hSall : H ≤ S_all.card + 1 := by
    have h1 : 2 * m ≤ 2 * (Nat.log 2 H + 10) * (S_all.card + 1) :=
      hcheb.trans (Nat.mul_le_mul_right _ hlog2m)
    have h2 : 2 * m = 2 * (Nat.log 2 H + 10) * H := by
      dsimp [m]; ring
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hsplit : S_all.card ≤
      ((Finset.Icc 1 Z).filter Nat.Prime).card + ((Finset.Ioc Z U).filter Nat.Prime).card := by
    have hsub : S_all ⊆ (Finset.Icc 1 Z).filter Nat.Prime ∪ (Finset.Ioc Z U).filter Nat.Prime := by
      intro p hp
      simp only [S_all, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hp ⊢
      by_cases hle : p ≤ Z
      · exact Or.inl ⟨⟨hp.1.1, hle⟩, hp.2⟩
      · exact Or.inr ⟨⟨by omega, by rw [hUeq]; exact hp.1.2⟩, hp.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hZcard : ((Finset.Icc 1 Z).filter Nat.Prime).card ≤ Z := by
    calc ((Finset.Icc 1 Z).filter Nat.Prime).card
        ≤ (Finset.Icc 1 Z).card := Finset.card_filter_le _ _
      _ = Z := by simp
  omega

lemma nth_prime_le_two_mul_cube {N k : ℕ} (hN : 16 ≤ N) (hk : k < N) :
    Nat.nth Nat.Prime k ≤ 2 * N ^ 3 := by
  set m := N ^ 3
  have hm : 4 ≤ m := by
    have : 16 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hN 3
    omega
  have hcheb := primeCounting_two_mul_ge m hm
  set S := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  have hlog : Nat.log 2 (2 * m) + 1 ≤ N := by
    have hlt : 2 * m < 2 ^ (N - 1) := by
      have haux : ∀ n : ℕ, 16 ≤ n → 2 * n ^ 3 < 2 ^ (n - 1) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ih =>
          rcases eq_or_ne r 15 with rfl | hr
          · decide
          · have hr16 : 16 ≤ r := by omega
            have h1 := ih hr16
            have h2 : 2 ^ (r + 1 - 1) = 2 * 2 ^ (r - 1) := by
              have : r + 1 - 1 = (r - 1) + 1 := by omega
              rw [this, pow_succ, mul_comm]
            have hsq : 16 * r ≤ r ^ 2 := by nlinarith
            have h3 : 2 * (r + 1) ^ 3 ≤ 4 * r ^ 3 := by nlinarith
            omega
      exact haux N hN
    have := Nat.log_lt_of_lt_pow (by positivity) hlt
    omega
  have hScard : N < S.card := by
    have h1 : 2 * N ^ 3 ≤ N * (S.card + 1) :=
      hcheb.trans (Nat.mul_le_mul_right _ hlog)
    have h2 : 2 * N ^ 2 ≤ S.card + 1 := by
      have : N * (2 * N ^ 2) ≤ N * (S.card + 1) := by
        calc N * (2 * N ^ 2) = 2 * N ^ 3 := by ring
          _ ≤ N * (S.card + 1) := h1
      exact Nat.le_of_mul_le_mul_left this (by omega)
    nlinarith
  have hcount : k < Nat.count Nat.Prime (2 * m + 1) := by
    have hceq : Nat.count Nat.Prime (2 * m + 1) = S.card := by
      rw [Nat.count_eq_card_filter_range]
      dsimp [S]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    omega
  have hlt : Nat.nth Nat.Prime k < 2 * m + 1 := Nat.nth_lt_of_lt_count hcount
  omega

noncomputable def sumInvPrimesCoprime (P Y : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P), (1 : ℝ) / p

lemma sumInvPrimesCoprime_mono (P : ℕ) : Monotone (sumInvPrimesCoprime P) := by
  intro a b hab
  unfold sumInvPrimesCoprime
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, hp.2⟩

lemma sumInvPrimesCoprime_succ_le (P Y : ℕ) :
    sumInvPrimesCoprime P (Y + 1) ≤ sumInvPrimesCoprime P Y + 1 := by
  unfold sumInvPrimesCoprime
  have hsub : (Finset.Icc 1 (Y + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ P) ⊆
      insert (Y + 1) ((Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hp ⊢
    by_cases heq : p = Y + 1
    · exact Or.inl heq
    · exact Or.inr ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  calc ∑ p ∈ (Finset.Icc 1 (Y + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ P), (1 : ℝ) / p
      ≤ ∑ p ∈ insert (Y + 1) ((Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P)),
          (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (1 : ℝ) / (Y + 1 : ℕ) +
          ∑ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P), (1 : ℝ) / p := by
        by_cases hm : Y + 1 ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P)
        · rw [Finset.insert_eq_of_mem hm]; linarith [show (0 : ℝ) ≤ 1 / (Y + 1 : ℕ) by positivity]
        · rw [Finset.sum_insert hm]
    _ ≤ 1 + ∑ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P), (1 : ℝ) / p := by
        have h1 : (1 : ℝ) / (Y + 1 : ℕ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos Y
        linarith
    _ = (∑ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P), (1 : ℝ) / p) + 1 := by ring

lemma exists_sumInvPrimesCoprime_ge (P : ℕ) (hP : P ≠ 0) (M : ℝ) :
    ∃ Y : ℕ, M ≤ sumInvPrimesCoprime P Y := by
  set D : ℝ := ∑ p ∈ P.primeFactors, (1 : ℝ) / p
  have hnot := not_summable_one_div_on_primes
  have hne : ∀ B : ℝ, ∃ s : Finset ℕ, B < ∑ n ∈ s,
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := by
    intro B
    by_contra hall
    push Not at hall
    apply hnot
    exact summable_of_sum_le (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) hall
  obtain ⟨s, hs⟩ := hne (M + D)
  set Y := s.sup id
  refine ⟨Y, ?_⟩
  have hle1 : ∑ n ∈ s, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n ≤
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / p := by
    rw [← Finset.sum_filter_of_ne (p := fun n => n ∈ {p : ℕ | p.Prime})
      (fun n _ hne => by
        by_contra hmem
        exact hne (Set.indicator_of_notMem hmem _))]
    have hsub : s.filter (fun n => n ∈ {p : ℕ | p.Prime}) ⊆
        (Finset.Icc 1 Y).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨hp.2.one_le, ?_⟩, hp.2⟩
      exact Finset.le_sup (f := id) hp.1
    calc ∑ n ∈ s.filter (fun n => n ∈ {p : ℕ | p.Prime}),
          Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n
        = ∑ n ∈ s.filter (fun n => n ∈ {p : ℕ | p.Prime}), (1 : ℝ) / n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          exact Set.indicator_of_mem (Finset.mem_filter.mp hn).2 _
      _ ≤ ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 : ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / p ≤
      sumInvPrimesCoprime P Y + D := by
    have hsub : (Finset.Icc 1 Y).filter Nat.Prime ⊆
        (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P) ∪ P.primeFactors := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors] at hp ⊢
      by_cases hdvd : p ∣ P
      · exact Or.inr ⟨hp.2, hdvd, hP⟩
      · exact Or.inl ⟨hp.1, hp.2, hdvd⟩
    calc ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / p
        ≤ ∑ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P) ∪ P.primeFactors,
            (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ sumInvPrimesCoprime P Y + D :=
          sum_union_le_of_nonneg fun _ _ => by positivity
  linarith

lemma exists_Y_in_window (P Y₀ : ℕ) (hP : P ≠ 0) (target upper : ℝ)
    (hinit : sumInvPrimesCoprime P Y₀ ≤ upper) (hgap : target + 1 ≤ upper) :
    ∃ Y : ℕ, Y₀ ≤ Y ∧ target ≤ sumInvPrimesCoprime P Y ∧ sumInvPrimesCoprime P Y ≤ upper := by
  by_cases h0 : target ≤ sumInvPrimesCoprime P Y₀
  · exact ⟨Y₀, le_rfl, h0, hinit⟩
  · push Not at h0
    have hex : ∃ n : ℕ, target ≤ sumInvPrimesCoprime P (Y₀ + n) := by
      obtain ⟨Y₁, hY₁⟩ := exists_sumInvPrimesCoprime_ge P hP target
      exact ⟨Y₁, hY₁.trans (sumInvPrimesCoprime_mono P (Nat.le_add_left Y₁ Y₀))⟩
    classical
    let n := Nat.find hex
    have hn : target ≤ sumInvPrimesCoprime P (Y₀ + n) := Nat.find_spec hex
    have hn0 : n ≠ 0 := by
      intro hzero
      rw [hzero, add_zero] at hn
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm : sumInvPrimesCoprime P (Y₀ + m) < target :=
      lt_of_not_ge (Nat.find_min hex (by omega : m < n))
    rw [hm_eq] at hn
    refine ⟨Y₀ + (m + 1), Nat.le_add_right Y₀ (m + 1), hn, ?_⟩
    have hstep : sumInvPrimesCoprime P (Y₀ + (m + 1)) ≤ sumInvPrimesCoprime P (Y₀ + m) + 1 := by
      rw [← add_assoc]
      exact sumInvPrimesCoprime_succ_le P (Y₀ + m)
    linarith

/-! ### Module 3: Linear Congruence Counting, Squarefree Bound, Turan & Pigeonhole -/

def countDiv (T a c d : ℕ) : ℕ :=
  ((Finset.Icc 1 T).filter (fun t => d ∣ a * t + c)).card

lemma card_filter_dvd_block (s a c d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime a d) :
    ((Finset.Ico s (s + d)).filter (fun t => d ∣ a * t + c)).card = 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  have hunit : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr hcop
  let u := hunit.unit
  let r0 : ZMod d := -(u⁻¹ : ZMod d) * (c : ZMod d)
  let t0 : ℕ := s + (r0.val + d - s % d) % d
  have ht0_mem : t0 ∈ Finset.Ico s (s + d) := by
    rw [Finset.mem_Ico]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hd) s⟩
  have ht0_mod : (t0 : ZMod d) = r0 := by
    have h1 : t0 % d = r0.val := by
      have hsd : s % d < d := Nat.mod_lt s hd
      have hrd : r0.val < d := ZMod.val_lt r0
      dsimp [t0]
      rw [Nat.add_mod, Nat.mod_mod]
      have : s % d + (r0.val + d - s % d) % d ≡ s % d + (r0.val + d - s % d) [MOD d] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ d)
      rw [Nat.ModEq] at this
      rw [this]
      have hsum : s % d + (r0.val + d - s % d) = r0.val + d := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hrd]
    rw [← ZMod.natCast_zmod_val r0, ← h1, ZMod.natCast_mod]
  have hdvd_iff : ∀ t : ℕ, d ∣ a * t + c ↔ (t : ZMod d) = r0 := by
    intro t
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h
      have h1 : (u : ZMod d) * (t : ZMod d) = -(c : ZMod d) := by
        have hu : (u : ZMod d) = (a : ZMod d) := rfl
        rw [hu]; exact eq_neg_of_add_eq_zero_left h
      have h2 := congrArg (fun x => (u⁻¹ : ZMod d) * x) h1
      simpa [r0, mul_assoc] using h2
    · intro h
      rw [h]
      have hu : (u : ZMod d) = (a : ZMod d) := rfl
      rw [← hu]
      simp [r0]
  rw [Finset.card_eq_one]
  refine ⟨t0, ?_⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_singleton, hdvd_iff]
  constructor
  · rintro ⟨ht, hmod⟩
    rw [← ht0_mod] at hmod
    have hmeq : t ≡ t0 [MOD d] := (ZMod.natCast_eq_natCast_iff t t0 d).mp hmod
    rw [Finset.mem_Ico] at ht ht0_mem
    have hlt1 : t - s < d := by omega
    have hlt2 : t0 - s < d := by omega
    have hmeq2 : (t - s) % d = (t0 - s) % d := by
      have h1 : s + (t - s) = t := by omega
      have h2 : s + (t0 - s) = t0 := by omega
      have h3 : (s + (t - s)) ≡ (s + (t0 - s)) [MOD d] := by rwa [h1, h2]
      exact Nat.ModEq.add_left_cancel' s h3
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq2
    omega
  · rintro rfl
    exact ⟨ht0_mem, ht0_mod⟩

lemma countDiv_bounds (T a c d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime a d) :
    T / d ≤ countDiv T a c d ∧ countDiv T a c d ≤ T / d + 1 := by
  set q := T / d
  set r := T % d
  have hT : T = q * d + r := by
    dsimp [q, r]
    rw [mul_comm]
    exact (Nat.div_add_mod T d).symm
  have hr : r < d := Nat.mod_lt T hd
  have hblocks : ∀ m : ℕ,
      ((Finset.Icc 1 (m * d)).filter (fun t => d ∣ a * t + c)).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hdisj : Disjoint ((Finset.Icc 1 (k * d)).filter (fun t => d ∣ a * t + c))
          ((Finset.Ico (k * d + 1) (k * d + 1 + d)).filter (fun t => d ∣ a * t + c)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1).2
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht2).1).1
        omega
      have hunion : (Finset.Icc 1 ((k + 1) * d)).filter (fun t => d ∣ a * t + c) =
          (Finset.Icc 1 (k * d)).filter (fun t => d ∣ a * t + c) ∪
          (Finset.Ico (k * d + 1) (k * d + 1 + d)).filter (fun t => d ∣ a * t + c) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
        have heq : (k + 1) * d = k * d + d := by ring
        rw [heq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hdvd⟩
          by_cases hle : t ≤ k * d
          · exact Or.inl ⟨⟨h1, hle⟩, hdvd⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hdvd⟩
        · rintro (⟨⟨h1, h2⟩, hdvd⟩ | ⟨⟨h1, h2⟩, hdvd⟩)
          · exact ⟨⟨h1, by omega⟩, hdvd⟩
          · exact ⟨⟨by omega, by omega⟩, hdvd⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih,
        card_filter_dvd_block (k * d + 1) a c d hd hcop]
  have hsub1 : (Finset.Icc 1 (q * d)).filter (fun t => d ∣ a * t + c) ⊆
      (Finset.Icc 1 T).filter (fun t => d ∣ a * t + c) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    exact ⟨⟨ht.1.1, by omega⟩, ht.2⟩
  have hsub2 : (Finset.Icc 1 T).filter (fun t => d ∣ a * t + c) ⊆
      (Finset.Icc 1 ((q + 1) * d)).filter (fun t => d ∣ a * t + c) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    have : T ≤ (q + 1) * d := by nlinarith
    exact ⟨⟨ht.1.1, ht.1.2.trans this⟩, ht.2⟩
  constructor
  · calc q = ((Finset.Icc 1 (q * d)).filter (fun t => d ∣ a * t + c)).card := (hblocks q).symm
      _ ≤ countDiv T a c d := Finset.card_le_card hsub1
  · calc countDiv T a c d
        ≤ ((Finset.Icc 1 ((q + 1) * d)).filter (fun t => d ∣ a * t + c)).card :=
          Finset.card_le_card hsub2
      _ = q + 1 := hblocks (q + 1)

lemma countDiv_real_bounds (T a c d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime a d) :
    (T : ℝ) / d - 1 ≤ (countDiv T a c d : ℝ) ∧
      (countDiv T a c d : ℝ) ≤ (T : ℝ) / d + 1 := by
  obtain ⟨hlo, hhi⟩ := countDiv_bounds T a c d hd hcop
  have hdR : (0 : ℝ) < d := by positivity
  have hdiv1 : (T / d : ℕ) * d ≤ T := Nat.div_mul_le_self T d
  have hdiv2 : T < ((T / d : ℕ) + 1) * d := by
    have := Nat.div_add_mod T d
    have := Nat.mod_lt T hd
    nlinarith
  have hdiv1R : ((T / d : ℕ) : ℝ) ≤ (T : ℝ) / d := by
    rw [le_div_iff₀ hdR]; exact_mod_cast hdiv1
  have hdiv2R : (T : ℝ) / d < ((T / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]; exact_mod_cast hdiv2
  constructor
  · have : ((T / d : ℕ) : ℝ) ≤ (countDiv T a c d : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (countDiv T a c d : ℝ) ≤ ((T / d : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
    linarith

lemma sum_inv_sq_Ioc_le_sub (B M : ℕ) (hB : 1 ≤ B) (hBM : B ≤ M) :
    ∑ n ∈ Finset.Ioc B M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (B : ℝ) - 1 / (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hBM with rfl | hlt
    · simp
    · have hBk : B ≤ k := by omega
      have hk1 : 1 ≤ k := hB.trans hBk
      have hsplit : Finset.Ioc B (k + 1) = insert (k + 1) (Finset.Ioc B k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hterm : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hkpos hk1pos) (by push_cast; nlinarith)
      linarith [ih hBk]

lemma sum_inv_sq_Ioc_le (B M : ℕ) (hB : 1 ≤ B) :
    ∑ n ∈ Finset.Ioc B M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  by_cases hBM : B ≤ M
  · have h := sum_inv_sq_Ioc_le_sub B M hB hBM
    have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · have : Finset.Ioc B M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this]; simp

lemma card_not_squarefree_linear_le (T a c B U : ℕ) (hB : 1 ≤ B)
    (hcop_small : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ a ∧ ¬ p ∣ c)
    (hcop_dvd : ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ c)
    (hpos : ∀ t ∈ Finset.Icc 1 T, 0 < a * t + c)
    (hub : ∀ t ∈ Finset.Icc 1 T, a * t + c ≤ U) :
    (((Finset.Icc 1 T).filter (fun t => ¬ Squarefree (a * t + c))).card : ℝ) ≤
      (T : ℝ) / B + (Nat.sqrt U : ℝ) := by
  set bad := (Finset.Icc 1 T).filter (fun t => ¬ Squarefree (a * t + c))
  set Pset := (Finset.Ioc B (Nat.sqrt U)).filter (fun p => p.Prime ∧ ¬ p ∣ a)
  have hcover : bad ⊆ Pset.biUnion (fun p => (Finset.Icc 1 T).filter (fun t => p ^ 2 ∣ a * t + c)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have htIcc := ht.1
    have hnsq := ht.2
    have hex : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ a * t + c := by
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      obtain ⟨p, hp, hpp⟩ := hnsq
      exact ⟨p, hp, by simpa [sq] using hpp⟩
    obtain ⟨p, hp, hp2⟩ := hex
    have hp_not_dvd_a : ¬ p ∣ a := by
      intro hpa
      have hpc : p ∣ c := by
        have hp1 : p ∣ a * t + c := dvd_trans (dvd_pow_self p (by norm_num)) hp2
        have hpat : p ∣ a * t := dvd_mul_of_dvd_left hpa t
        exact (Nat.dvd_add_right hpat).mp hp1
      exact hcop_dvd p hp hpa hpc
    have hp_gt_B : B < p := by
      by_contra hle
      push Not at hle
      exact hp_not_dvd_a (hcop_small p hp hle).1
    have hp_le_sq : p ≤ Nat.sqrt U := by
      have hleU : p ^ 2 ≤ U := (Nat.le_of_dvd (hpos t htIcc) hp2).trans (hub t htIcc)
      exact Nat.le_sqrt.mpr (by simpa [sq] using hleU)
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_B, hp_le_sq⟩, hp, hp_not_dvd_a⟩,
      Finset.mem_filter.mpr ⟨htIcc, hp2⟩⟩
  have hcard_le : (bad.card : ℝ) ≤ ∑ p ∈ Pset, (countDiv T a c (p ^ 2) : ℝ) := by
    have h1 : bad.card ≤ ∑ p ∈ Pset, countDiv T a c (p ^ 2) :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast h1
  calc (bad.card : ℝ)
      ≤ ∑ p ∈ Pset, (countDiv T a c (p ^ 2) : ℝ) := hcard_le
    _ ≤ ∑ p ∈ Pset, ((T : ℝ) / ((p ^ 2 : ℕ) : ℝ) + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpm := (Finset.mem_filter.mp hp).2
        have hcop : Nat.Coprime a (p ^ 2) :=
          ((hpm.1.coprime_iff_not_dvd.mpr hpm.2).symm).pow_right 2
        exact (countDiv_real_bounds T a c (p ^ 2) (pow_pos hpm.1.pos 2) hcop).2
    _ = (T : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2) + (Pset.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp [div_eq_mul_inv]
    _ ≤ (T : ℝ) * (∑ n ∈ Finset.Ioc B (Nat.sqrt U), (1 : ℝ) / (n : ℝ) ^ 2) +
          (Nat.sqrt U : ℝ) := by
        have hsub : Pset ⊆ Finset.Ioc B (Nat.sqrt U) := Finset.filter_subset _ _
        have hsum_le : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 ≤
            ∑ n ∈ Finset.Ioc B (Nat.sqrt U), (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hPcard : (Pset.card : ℝ) ≤ (Nat.sqrt U : ℝ) := by
          have h1 : Pset.card ≤ (Finset.Ioc B (Nat.sqrt U)).card := Finset.card_le_card hsub
          have h2 : (Finset.Ioc B (Nat.sqrt U)).card ≤ Nat.sqrt U := by simp
          exact_mod_cast h1.trans h2
        gcongr
    _ ≤ (T : ℝ) * (1 / (B : ℝ)) + (Nat.sqrt U : ℝ) := by
        gcongr
        exact sum_inv_sq_Ioc_le B (Nat.sqrt U) hB
    _ = (T : ℝ) / B + (Nat.sqrt U : ℝ) := by ring

def omegaY (Y m : ℕ) : ℕ :=
  ((Finset.Icc 1 Y).filter (fun p => p.Prime ∧ p ∣ m)).card

lemma turan_second_moment_linear (A C P Y : ℕ) (hY : 100 ≤ Y)
    (hA : ∀ p : ℕ, p.Prime → (p ∣ A ↔ p ∣ P))
    (hC : ∀ p : ℕ, p.Prime → p ∣ P → ¬ p ∣ C)
    (hS1 : 1 ≤ sumInvPrimesCoprime P Y) :
    let T := Y ^ 4
    let S := sumInvPrimesCoprime P Y
    ∑ t ∈ Finset.Icc 1 T, ((omegaY Y (A * t + C) : ℝ) - S) ^ 2 ≤ 2 * (T : ℝ) * S := by
  intro T S
  set Q := (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ P)
  have hQcard : (Q.card : ℝ) ≤ (Y : ℝ) := by
    have h1 : Q.card ≤ (Finset.Icc 1 Y).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 Y).card = Y := by simp
    exact_mod_cast h1.trans_eq h2
  have hS_le_Y : S ≤ (Y : ℝ) := by
    calc S = ∑ p ∈ Q, (1 : ℝ) / p := rfl
      _ ≤ ∑ _p ∈ Q, (1 : ℝ) := Finset.sum_le_sum fun p hp => by
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          rw [div_le_one (by positivity)]; exact_mod_cast hp1
      _ = (Q.card : ℝ) := by simp
      _ ≤ (Y : ℝ) := hQcard
  have homega_eq : ∀ t : ℕ,
      (omegaY Y (A * t + C) : ℝ) = ∑ p ∈ Q, if p ∣ A * t + C then (1 : ℝ) else 0 := by
    intro t
    unfold omegaY
    rw [Finset.sum_boole]
    congr 2
    ext p
    simp only [Q, Finset.mem_filter]
    constructor
    · rintro ⟨hpI, hpp, hpd⟩
      refine ⟨⟨hpI, hpp, ?_⟩, hpd⟩
      intro hpP
      have hpA : p ∣ A := (hA p hpp).mpr hpP
      have hpC : p ∣ C := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA t)).mp hpd
      exact hC p hpp hpP hpC
    · rintro ⟨⟨hpI, hpp, _⟩, hpd⟩
      exact ⟨hpI, hpp, hpd⟩
  have hsum1 : ∑ t ∈ Finset.Icc 1 T, (omegaY Y (A * t + C) : ℝ) =
      ∑ p ∈ Q, (countDiv T A C p : ℝ) := by
    simp_rw [homega_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold countDiv
    rw [Finset.sum_boole]
  have hsum1_lo : (T : ℝ) * S - (Y : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, (omegaY Y (A * t + C) : ℝ) := by
    rw [hsum1]
    have hlo : ∑ p ∈ Q, ((T : ℝ) / p - 1) ≤ ∑ p ∈ Q, (countDiv T A C p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpm := (Finset.mem_filter.mp hp).2
      have hcop : Nat.Coprime A p :=
        (hpm.1.coprime_iff_not_dvd.mpr (mt (hA p hpm.1).mp hpm.2)).symm
      exact (countDiv_real_bounds T A C p hpm.1.pos hcop).1
    have hrw : ∑ p ∈ Q, ((T : ℝ) / p - 1) = (T : ℝ) * S - (Q.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      dsimp [S, sumInvPrimesCoprime]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hsum2 : ∑ t ∈ Finset.Icc 1 T, ((omegaY Y (A * t + C) : ℝ)) ^ 2 =
      ∑ p ∈ Q, ∑ q ∈ Q,
        (if p = q then (countDiv T A C p : ℝ) else (countDiv T A C (p * q) : ℝ)) := by
    have hsq : ∀ t : ℕ, ((omegaY Y (A * t + C) : ℝ)) ^ 2 =
        ∑ p ∈ Q, ∑ q ∈ Q,
          (if p ∣ A * t + C ∧ q ∣ A * t + C then (1 : ℝ) else 0) := by
      intro t
      rw [sq, homega_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_boole]
    split_ifs with hpq
    · subst hpq
      unfold countDiv
      congr 2; ext t; simp
    · unfold countDiv
      congr 2; ext t
      simp only [Finset.mem_filter]
      have hpp := (Finset.mem_filter.mp hp).2.1
      have hqp := (Finset.mem_filter.mp hq).2.1
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hpq
      exact ⟨fun ⟨ht, h1, h2⟩ => ⟨ht, hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩,
        fun ⟨ht, h12⟩ => ⟨ht, dvd_of_mul_right_dvd h12, dvd_of_mul_left_dvd h12⟩⟩
  have hsum2_hi : ∑ t ∈ Finset.Icc 1 T, ((omegaY Y (A * t + C) : ℝ)) ^ 2 ≤
      (T : ℝ) * S ^ 2 + (T : ℝ) * S + (Y : ℝ) ^ 2 + (Y : ℝ) := by
    rw [hsum2]
    have hle : ∑ p ∈ Q, ∑ q ∈ Q,
        (if p = q then (countDiv T A C p : ℝ) else (countDiv T A C (p * q) : ℝ)) ≤
        ∑ p ∈ Q, ∑ q ∈ Q,
          (if p = q then (T : ℝ) / p + 1 else (T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      have hpm := (Finset.mem_filter.mp hp).2
      have hqm := (Finset.mem_filter.mp hq).2
      have hcop_p : Nat.Coprime A p :=
        (hpm.1.coprime_iff_not_dvd.mpr (mt (hA p hpm.1).mp hpm.2)).symm
      have hcop_q : Nat.Coprime A q :=
        (hqm.1.coprime_iff_not_dvd.mpr (mt (hA q hqm.1).mp hqm.2)).symm
      split_ifs with hpq
      · exact (countDiv_real_bounds T A C p hpm.1.pos hcop_p).2
      · have h := (countDiv_real_bounds T A C (p * q) (mul_pos hpm.1.pos hqm.1.pos)
            (hcop_p.mul_right hcop_q)).2
        push_cast at h
        exact h
    have hsplit : ∑ p ∈ Q, ∑ q ∈ Q,
        (if p = q then (T : ℝ) / p + 1 else (T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) ≤
        ∑ p ∈ Q, ∑ q ∈ Q, ((T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) +
        ∑ p ∈ Q, ((T : ℝ) / p + 1) := by
      have hpt : ∀ p ∈ Q, ∀ q ∈ Q,
          (if p = q then (T : ℝ) / p + 1 else (T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) ≤
          ((T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) + (if p = q then (T : ℝ) / p + 1 else 0) := by
        intro p _ q _
        split_ifs
        · have hnn : (0 : ℝ) ≤ (T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by positivity
          linarith
        · linarith
      calc ∑ p ∈ Q, ∑ q ∈ Q,
            (if p = q then (T : ℝ) / p + 1 else (T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1)
          ≤ ∑ p ∈ Q, ∑ q ∈ Q,
            (((T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) +
              (if p = q then (T : ℝ) / p + 1 else 0)) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpt p hp q hq
        _ = ∑ p ∈ Q, ∑ q ∈ Q, ((T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) +
            ∑ p ∈ Q, ∑ q ∈ Q, (if p = q then (T : ℝ) / p + 1 else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = ∑ p ∈ Q, ∑ q ∈ Q, ((T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) +
            ∑ p ∈ Q, ((T : ℝ) / p + 1) := by
            congr 1
            refine Finset.sum_congr rfl fun p hp => ?_
            simp [hp]
    have hcalc1 : ∑ p ∈ Q, ∑ q ∈ Q, ((T : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) =
        (T : ℝ) * S ^ 2 + (Q.card : ℝ) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · have hS2 : S ^ 2 = ∑ p ∈ Q, ∑ q ∈ Q, (1 : ℝ) / ((p : ℝ) * (q : ℝ)) := by
          rw [sq]
          dsimp [S, sumInvPrimesCoprime]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hS2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      · simp [sq]
    have hcalc2 : ∑ p ∈ Q, ((T : ℝ) / p + 1) = (T : ℝ) * S + (Q.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      dsimp [S, sumInvPrimesCoprime]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hQsq : (Q.card : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 := by nlinarith
    linarith [hle.trans hsplit]
  have hexpand : ∑ t ∈ Finset.Icc 1 T, ((omegaY Y (A * t + C) : ℝ) - S) ^ 2 =
      ∑ t ∈ Finset.Icc 1 T, ((omegaY Y (A * t + C) : ℝ)) ^ 2 -
      2 * S * (∑ t ∈ Finset.Icc 1 T, (omegaY Y (A * t + C) : ℝ)) + (T : ℝ) * S ^ 2 := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        ((omegaY Y (A * t + C) : ℝ) - S) ^ 2 =
        ((omegaY Y (A * t + C) : ℝ)) ^ 2 - 2 * S * (omegaY Y (A * t + C) : ℝ) + S ^ 2 := by
      intro t _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have hYreal : (100 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hTreal : (T : ℝ) = (Y : ℝ) ^ 4 := by dsimp [T]; push_cast; ring
  have herr : (Y : ℝ) ^ 2 + (2 * S + 1) * (Y : ℝ) ≤ (T : ℝ) * S := by
    rw [hTreal]
    have h1 : (Y : ℝ) ^ 2 + (2 * S + 1) * (Y : ℝ) ≤ 4 * (Y : ℝ) ^ 2 := by nlinarith
    have hYsq : (4 : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith
    have h2 : 4 * (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ 4 := by
      have : (Y : ℝ) ^ 4 = (Y : ℝ) ^ 2 * (Y : ℝ) ^ 2 := by ring
      nlinarith
    have h3 : (Y : ℝ) ^ 4 ≤ (Y : ℝ) ^ 4 * S := le_mul_of_one_le_right (by positivity) hS1
    linarith
  have hSpos : (0 : ℝ) ≤ S := by linarith
  have hmid : -2 * S * (∑ t ∈ Finset.Icc 1 T, (omegaY Y (A * t + C) : ℝ)) ≤
      -2 * S * ((T : ℝ) * S - (Y : ℝ)) := by
    nlinarith
  linarith

lemma large_primeFactors_card_le_five {Y m : ℕ} (hY : 1 ≤ Y) (hm : 0 < m) (hle : m ≤ Y ^ 6) :
    (m.primeFactors.filter (fun p => Y < p)).card ≤ 5 := by
  by_contra hgt
  push Not at hgt
  set S := m.primeFactors.filter (fun p => Y < p)
  have hprod : ∏ p ∈ S, p ∣ m := by
    have h1 : ∏ p ∈ S, p ∣ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    exact h1.trans (Nat.prod_primeFactors_dvd m)
  have hle_m : ∏ p ∈ S, p ≤ m := Nat.le_of_dvd hm hprod
  have hgt_pow : Y ^ 6 < ∏ p ∈ S, p := by
    calc Y ^ 6 < (Y + 1) ^ 6 := Nat.pow_lt_pow_left (Nat.lt_succ_self Y) (by norm_num)
      _ ≤ (Y + 1) ^ S.card := Nat.pow_le_pow_right (by omega) hgt
      _ = ∏ _p ∈ S, (Y + 1) := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
  omega

lemma primeFactors_card_sub_omegaY_le_five {Y m : ℕ} (hY : 1 ≤ Y) (hm : 0 < m) (hle : m ≤ Y ^ 6) :
    omegaY Y m ≤ m.primeFactors.card ∧ m.primeFactors.card ≤ omegaY Y m + 5 := by
  have h1 : (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ p ∣ m) =
      m.primeFactors.filter (fun p => p ≤ Y) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hle⟩, hp, hd⟩; exact ⟨⟨hp, hd, hm.ne'⟩, hle⟩
    · rintro ⟨⟨hp, hd, _⟩, hle⟩; exact ⟨⟨hp.one_le, hle⟩, hp, hd⟩
  have hcard_eq : m.primeFactors.card =
      (m.primeFactors.filter (fun p => p ≤ Y)).card +
      (m.primeFactors.filter (fun p => Y < p)).card := by
    have h2 := Finset.card_filter_add_card_filter_not (s := m.primeFactors) (p := fun p => p ≤ Y)
    have h3 : m.primeFactors.filter (fun p => ¬ p ≤ Y) = m.primeFactors.filter (fun p => Y < p) := by
      congr 1; ext p; simp [not_le]
    rw [h3] at h2
    exact h2.symm
  have h5 := large_primeFactors_card_le_five hY hm hle
  unfold omegaY
  rw [h1]
  omega

lemma exists_good_t_and_pair {N P Y : ℕ} (A C : Fin N → ℕ)
    (hN : 100 ≤ N) (hP : 1 ≤ P) (hY : 10 * N * P ≤ Y)
    (hP_small : ∀ p : ℕ, p.Prime → p ≤ 10 * N → p ∣ P)
    (hA : ∀ i : Fin N, ∀ p : ℕ, p.Prime → (p ∣ A i ↔ p ∣ P))
    (hC : ∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ P → ¬ p ∣ C i)
    (hA_le : ∀ i : Fin N, A i ≤ P)
    (hC_le : ∀ i : Fin N, C i ≤ 2 * P)
    (hpos : ∀ i : Fin N, ∀ t ∈ Finset.Icc 1 (Y ^ 4), 0 < A i * t + C i)
    (hS_lo : 1 ≤ sumInvPrimesCoprime P Y)
    (hS_hi : sumInvPrimesCoprime P Y ≤ (N : ℝ) ^ 2 / 1000) :
    ∃ t ∈ Finset.Icc 1 (Y ^ 4), ∃ i j : Fin N, i < j ∧
      Squarefree (A i * t + C i) ∧ Squarefree (A j * t + C j) ∧
      (A i * t + C i).primeFactors.card = (A j * t + C j).primeFactors.card ∧
      sumInvPrimesCoprime P Y - 3 * Real.sqrt (sumInvPrimesCoprime P Y) ≤
        ((A i * t + C i).primeFactors.card : ℝ) := by
  set T := Y ^ 4
  set S := sumInvPrimesCoprime P Y
  have hY100 : 100 ≤ Y := by nlinarith
  have hPY : P ≤ Y := by nlinarith
  have hTpos : 0 < T := pow_pos (by omega) 4
  have hTreal : (0 : ℝ) < (T : ℝ) := by positivity
  have hub_val : ∀ i : Fin N, ∀ t ∈ Finset.Icc 1 T, A i * t + C i ≤ Y ^ 6 := by
    intro i t ht
    have ht_le : t ≤ Y ^ 4 := (Finset.mem_Icc.mp ht).2
    have hAi := hA_le i
    have hCi := hC_le i
    have h1 : A i * t ≤ P * Y ^ 4 := Nat.mul_le_mul hAi ht_le
    have h2 : P * Y ^ 4 ≤ Y * Y ^ 4 := Nat.mul_le_mul_right (Y ^ 4) hPY
    have h3 : 2 * P ≤ Y ^ 4 := by
      have : 2 * Y ≤ Y ^ 4 := by
        have hY2 : 2 ≤ Y ^ 3 := by
          calc 2 ≤ 100 ^ 3 := by norm_num
            _ ≤ Y ^ 3 := Nat.pow_le_pow_left hY100 3
        calc 2 * Y ≤ Y ^ 3 * Y := Nat.mul_le_mul_right Y hY2
          _ = Y ^ 4 := by ring
      omega
    have h4 : Y * Y ^ 4 + Y ^ 4 ≤ Y ^ 6 := by
      have hY2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      calc Y * Y ^ 4 + Y ^ 4 = (Y + 1) * Y ^ 4 := by ring
        _ ≤ Y ^ 2 * Y ^ 4 := Nat.mul_le_mul_right (Y ^ 4) hY2
        _ = Y ^ 6 := by ring
    omega
  -- 1. Count t where some A i * t + C i is not squarefree
  set badSqf := (Finset.Icc 1 T).filter (fun t => ∃ i : Fin N, ¬ Squarefree (A i * t + C i))
  have hbadSqf_le : (badSqf.card : ℝ) ≤ (T : ℝ) / 5 := by
    have hcover : badSqf ⊆ Finset.univ.biUnion
        (fun i : Fin N => (Finset.Icc 1 T).filter (fun t => ¬ Squarefree (A i * t + C i))) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨i, hi⟩ := ht.2
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨ht.1, hi⟩⟩
    have h1 : (badSqf.card : ℝ) ≤
        ∑ i : Fin N, (((Finset.Icc 1 T).filter (fun t => ¬ Squarefree (A i * t + C i))).card : ℝ) := by
      have := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      exact_mod_cast this
    have hsqrt_le : Nat.sqrt (Y ^ 6) ≤ Y ^ 3 := by
      have h : Y ^ 6 = Y ^ 3 * Y ^ 3 := by ring
      rw [h, Nat.sqrt_eq]
    have h2 : ∑ i : Fin N,
        (((Finset.Icc 1 T).filter (fun t => ¬ Squarefree (A i * t + C i))).card : ℝ) ≤
        ∑ _i : Fin N, ((T : ℝ) / (10 * N : ℕ) + (Y ^ 3 : ℕ)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsf := card_not_squarefree_linear_le T (A i) (C i) (10 * N) (Y ^ 6) (by omega)
        (fun p hp hpB => ⟨(hA i p hp).mpr (hP_small p hp hpB), hC i p hp (hP_small p hp hpB)⟩)
        (fun p hp hpA => hC i p hp ((hA i p hp).mp hpA))
        (hpos i) (hub_val i)
      have hsqR : (Nat.sqrt (Y ^ 6) : ℝ) ≤ ((Y ^ 3 : ℕ) : ℝ) := by exact_mod_cast hsqrt_le
      linarith
    have h3 : ∑ _i : Fin N, ((T : ℝ) / (10 * N : ℕ) + ((Y ^ 3 : ℕ) : ℝ)) =
        (T : ℝ) / 10 + (N : ℝ) * (Y : ℝ) ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    have h4 : (N : ℝ) * (Y : ℝ) ^ 3 ≤ (T : ℝ) / 10 := by
      have hNY : (10 * N : ℝ) ≤ (Y : ℝ) := by
        have : 10 * N ≤ Y := by nlinarith
        exact_mod_cast this
      have hTeq : (T : ℝ) = (Y : ℝ) * (Y : ℝ) ^ 3 := by
        dsimp [T]; push_cast; ring
      rw [hTeq]
      nlinarith [pow_pos (by positivity : (0 : ℝ) < Y) 3]
    linarith
  -- 2. Count t where at least N/2 indices i have |omegaY - S| > 3 sqrt S
  set isBad : Fin N → ℕ → Prop := fun i t =>
    3 * Real.sqrt S < |(omegaY Y (A i * t + C i) : ℝ) - S|
  classical
  have hbad_pair : ∑ i : Fin N,
      (((Finset.Icc 1 T).filter (fun t => isBad i t)).card : ℝ) ≤ (2 / 9 : ℝ) * (N : ℝ) * (T : ℝ) := by
    have heach : ∀ i : Fin N,
        (((Finset.Icc 1 T).filter (fun t => isBad i t)).card : ℝ) ≤ (2 / 9 : ℝ) * (T : ℝ) := by
      intro i
      have htur := turan_second_moment_linear (A i) (C i) P Y hY100 (hA i) (hC i) hS_lo
      set Bi := (Finset.Icc 1 T).filter (fun t => isBad i t)
      have hlow : (9 * S) * (Bi.card : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 T, ((omegaY Y (A i * t + C i) : ℝ) - S) ^ 2 := by
        calc (9 * S) * (Bi.card : ℝ)
            = ∑ _t ∈ Bi, (9 * S) := by simp [mul_comm]
          _ ≤ ∑ t ∈ Bi, ((omegaY Y (A i * t + C i) : ℝ) - S) ^ 2 := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hlt : 3 * Real.sqrt S < |(omegaY Y (A i * t + C i) : ℝ) - S| :=
                (Finset.mem_filter.mp ht).2
              have hsq : (3 * Real.sqrt S) ^ 2 ≤ (|(omegaY Y (A i * t + C i) : ℝ) - S|) ^ 2 :=
                sq_le_sq' (by linarith [Real.sqrt_nonneg S, abs_nonneg ((omegaY Y (A i * t + C i) : ℝ) - S)]) hlt.le
              rw [sq_abs, mul_pow, Real.sq_sqrt (by linarith)] at hsq
              linarith
          _ ≤ ∑ t ∈ Finset.Icc 1 T, ((omegaY Y (A i * t + C i) : ℝ) - S) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hSpos : (0 : ℝ) < S := by linarith
      nlinarith
    calc ∑ i : Fin N, (((Finset.Icc 1 T).filter (fun t => isBad i t)).card : ℝ)
        ≤ ∑ _i : Fin N, ((2 / 9 : ℝ) * (T : ℝ)) := Finset.sum_le_sum fun i _ => heach i
      _ = (2 / 9 : ℝ) * (N : ℝ) * (T : ℝ) := by simp; ring
  set badTur := (Finset.Icc 1 T).filter
    (fun t => (N : ℝ) / 2 ≤ ((Finset.univ.filter (fun i : Fin N => isBad i t)).card : ℝ))
  have hbadTur_le : (badTur.card : ℝ) ≤ (4 / 9 : ℝ) * (T : ℝ) := by
    have hswap : ∑ t ∈ Finset.Icc 1 T,
        ((Finset.univ.filter (fun i : Fin N => isBad i t)).card : ℝ) =
        ∑ i : Fin N, (((Finset.Icc 1 T).filter (fun t => isBad i t)).card : ℝ) := by
      simp_rw [← Finset.sum_boole]
      rw [Finset.sum_comm]
    have hlow : ((N : ℝ) / 2) * (badTur.card : ℝ) ≤
        ∑ t ∈ Finset.Icc 1 T,
          ((Finset.univ.filter (fun i : Fin N => isBad i t)).card : ℝ) := by
      calc ((N : ℝ) / 2) * (badTur.card : ℝ)
          = ∑ _t ∈ badTur, ((N : ℝ) / 2) := by simp [mul_comm]
        _ ≤ ∑ t ∈ badTur, ((Finset.univ.filter (fun i : Fin N => isBad i t)).card : ℝ) :=
            Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
        _ ≤ ∑ t ∈ Finset.Icc 1 T,
              ((Finset.univ.filter (fun i : Fin N => isBad i t)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    nlinarith
  -- 3. Combine badSqf and badTur to find a good t
  have hex_t : ∃ t ∈ Finset.Icc 1 T, t ∉ badSqf ∧ t ∉ badTur := by
    by_contra hall
    push Not at hall
    have hsub : Finset.Icc 1 T ⊆ badSqf ∪ badTur := by
      intro t ht
      rw [Finset.mem_union]
      by_cases h1 : t ∈ badSqf
      · exact Or.inl h1
      · exact Or.inr (hall t ht h1)
    have hcard : (T : ℝ) ≤ (badSqf.card : ℝ) + (badTur.card : ℝ) := by
      have h1 : T ≤ badSqf.card + badTur.card := by
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        simpa using this
      exact_mod_cast h1
    linarith
  obtain ⟨t, htIcc, ht_not_sqf, ht_not_tur⟩ := hex_t
  have hsqf_all : ∀ i : Fin N, Squarefree (A i * t + C i) := by
    intro i
    by_contra hnsq
    exact ht_not_sqf (Finset.mem_filter.mpr ⟨htIcc, i, hnsq⟩)
  set I := Finset.univ.filter (fun i : Fin N => ¬ isBad i t)
  have hI_card : (N : ℝ) / 2 < (I.card : ℝ) := by
    have hnot : ¬ ((N : ℝ) / 2 ≤ ((Finset.univ.filter (fun i : Fin N => isBad i t)).card : ℝ)) := by
      intro hle
      exact ht_not_tur (Finset.mem_filter.mpr ⟨htIcc, hle⟩)
    push Not at hnot
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i => isBad i t)
    have hsumR : ((Finset.univ.filter (fun i : Fin N => isBad i t)).card : ℝ) + (I.card : ℝ) = (N : ℝ) := by
      have : (Finset.univ.filter (fun i : Fin N => isBad i t)).card + I.card = N := by
        simpa [I] using hsum
      exact_mod_cast this
    linarith
  -- 4. Pigeonhole on (A i * t + C i).primeFactors.card for i ∈ I
  set lo : ℕ := Nat.floor (S - 3 * Real.sqrt S)
  set hi : ℕ := Nat.ceil (S + 3 * Real.sqrt S) + 5
  have hmaps : ∀ i ∈ I, (A i * t + C i).primeFactors.card ∈ Finset.Icc lo hi := by
    intro i hiI
    have hnotbad : |(omegaY Y (A i * t + C i) : ℝ) - S| ≤ 3 * Real.sqrt S :=
      not_lt.mp (Finset.mem_filter.mp hiI).2
    have h1 : S - 3 * Real.sqrt S ≤ (omegaY Y (A i * t + C i) : ℝ) := by
      linarith [(abs_le.mp hnotbad).1]
    have h2 : (omegaY Y (A i * t + C i) : ℝ) ≤ S + 3 * Real.sqrt S := by
      linarith [(abs_le.mp hnotbad).2]
    obtain ⟨hpf_lo, hpf_hi⟩ := primeFactors_card_sub_omegaY_le_five (by omega) (hpos i t htIcc) (hub_val i t htIcc)
    rw [Finset.mem_Icc]
    constructor
    · have hfl : (lo : ℝ) ≤ (omegaY Y (A i * t + C i) : ℝ) := by
        by_cases hnonneg : 0 ≤ S - 3 * Real.sqrt S
        · exact (Nat.floor_le hnonneg).trans h1
        · have hlt1 : S - 3 * Real.sqrt S < 1 := by linarith
          have hlo0 : lo = 0 := Nat.floor_eq_zero.mpr hlt1
          rw [hlo0]; simp
      have hflN : lo ≤ omegaY Y (A i * t + C i) := by exact_mod_cast hfl
      omega
    · have hcl : (omegaY Y (A i * t + C i) : ℝ) ≤ (Nat.ceil (S + 3 * Real.sqrt S) : ℝ) :=
        h2.trans (Nat.le_ceil _)
      have hclN : omegaY Y (A i * t + C i) ≤ Nat.ceil (S + 3 * Real.sqrt S) := by
        exact_mod_cast hcl
      omega
  have hbox_lt : (Finset.Icc lo hi).card < I.card := by
    have hsqrt_le : Real.sqrt S ≤ (N : ℝ) / 30 := by
      have h1 : S ≤ ((N : ℝ) / 30) ^ 2 := by linarith
      calc Real.sqrt S ≤ Real.sqrt (((N : ℝ) / 30) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (N : ℝ) / 30 := Real.sqrt_sq (by positivity)
    have hboxR : ((Finset.Icc lo hi).card : ℝ) ≤ 6 * Real.sqrt S + 8 := by
      have hcardN : (Finset.Icc lo hi).card ≤ hi - lo + 1 := by simp; omega
      have hhi_le : (Nat.ceil (S + 3 * Real.sqrt S) : ℝ) < S + 3 * Real.sqrt S + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hlo_gt : S - 3 * Real.sqrt S - 1 < (lo : ℝ) := by
        by_cases hnonneg : 0 ≤ S - 3 * Real.sqrt S
        · exact Nat.sub_one_lt_floor _
        · have h0 : (0 : ℝ) ≤ (lo : ℝ) := by positivity
          linarith
      by_cases hle : lo ≤ hi
      · have hcast : ((hi - lo + 1 : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hle]; simp
        have hhi_eq : (hi : ℝ) = (Nat.ceil (S + 3 * Real.sqrt S) : ℝ) + 5 := by
          dsimp [hi]; push_cast; ring
        have h1 : ((Finset.Icc lo hi).card : ℝ) ≤ ((hi - lo + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcardN
        linarith
      · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hle
        rw [hemp]; simp; positivity
    have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hltR : ((Finset.Icc lo hi).card : ℝ) < (I.card : ℝ) := by linarith
    exact_mod_cast hltR
  obtain ⟨i, hiI, j, hjI, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hbox_lt hmaps
  have hlow_pf : ∀ u ∈ I, S - 3 * Real.sqrt S ≤ ((A u * t + C u).primeFactors.card : ℝ) := by
    intro u huI
    have hnotbad : |(omegaY Y (A u * t + C u) : ℝ) - S| ≤ 3 * Real.sqrt S :=
      not_lt.mp (Finset.mem_filter.mp huI).2
    have h1 : S - 3 * Real.sqrt S ≤ (omegaY Y (A u * t + C u) : ℝ) := by
      linarith [(abs_le.mp hnotbad).1]
    have hpf_lo := (primeFactors_card_sub_omegaY_le_five (by omega) (hpos u t htIcc) (hub_val u t htIcc)).1
    have hpf_loR : (omegaY Y (A u * t + C u) : ℝ) ≤ ((A u * t + C u).primeFactors.card : ℝ) := by
      exact_mod_cast hpf_lo
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨t, htIcc, i, j, hlt, hsqf_all i, hsqf_all j, heq, hlow_pf i hiI⟩
  · exact ⟨t, htIcc, j, i, hgt, hsqf_all j, hsqf_all i, heq.symm, hlow_pf j hjI⟩

/-! ### Module 4: Heath-Brown (Fin r -> Bool) Key Lemma with Explicit Bound -/

def xorVec {r : ℕ} (u v : Fin r → Bool) : Fin r → Bool :=
  fun i => xor (u i) (v i)

lemma xorVec_comm {r : ℕ} (u v : Fin r → Bool) : xorVec u v = xorVec v u := by
  funext i; unfold xorVec; cases u i <;> cases v i <;> rfl

lemma xorVec_assoc {r : ℕ} (u v w : Fin r → Bool) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; unfold xorVec; cases u i <;> cases v i <;> cases w i <;> rfl

lemma xorVec_self_cancel {r : ℕ} (u v : Fin r → Bool) :
    xorVec u (xorVec u v) = v := by
  funext i; unfold xorVec; cases u i <;> cases v i <;> rfl

def toNat : ∀ {r : ℕ}, (Fin r → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * toNat (fun i => v i.succ)

def ofNat : ∀ {r : ℕ}, ℕ → (Fin r → Bool)
  | 0, _ => Fin.elim0
  | _ + 1, k => Fin.cases (decide (k % 2 = 1)) (ofNat (k / 2))

lemma toNat_lt : ∀ {r : ℕ} (v : Fin r → Bool), toNat v < 2 ^ r
  | 0, _ => by simp [toNat]
  | r + 1, v => by
    have ih := toNat_lt (fun i : Fin r => v i.succ)
    dsimp [toNat]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    cases v 0 <;> simp <;> omega

lemma ofNat_toNat : ∀ {r : ℕ} (v : Fin r → Bool), ofNat (toNat v) = v
  | 0, v => by funext i; exact Fin.elim0 i
  | r + 1, v => by
    funext i
    refine Fin.cases ?_ ?_ i
    · dsimp [ofNat, toNat]
      cases v 0 <;> simp
    · intro j
      dsimp [ofNat, toNat]
      have hdiv : ((if v 0 then 1 else 0) + 2 * toNat (fun k : Fin r => v k.succ)) / 2 =
          toNat (fun k : Fin r => v k.succ) := by
        cases v 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ofNat_toNat (fun k : Fin r => v k.succ)) j

lemma toNat_ofNat : ∀ {r : ℕ} {k : ℕ}, k < 2 ^ r → toNat (ofNat (r := r) k) = k
  | 0, k, hk => by simp at hk; simp [toNat, hk]
  | r + 1, k, hk => by
    dsimp [toNat, ofNat]
    have hdiv : k / 2 < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    have ih := toNat_ofNat (r := r) hdiv
    rw [ih]
    by_cases hmod : k % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

def idxXor (r : ℕ) (a b : Fin (2 ^ r)) : Fin (2 ^ r) :=
  ⟨toNat (xorVec (ofNat (r := r) a.val) (ofNat (r := r) b.val)), toNat_lt _⟩

lemma idxXor_comm (r : ℕ) (a b : Fin (2 ^ r)) : idxXor r a b = idxXor r b a := by
  ext; dsimp [idxXor]; rw [xorVec_comm]

lemma idxXor_invol_apply (r : ℕ) (a b j : Fin (2 ^ r)) :
    idxXor r a (idxXor r j (idxXor r a b)) = idxXor r b j := by
  ext
  dsimp [idxXor]
  rw [ofNat_toNat, ofNat_toNat]
  congr 1
  calc xorVec (ofNat a.val) (xorVec (ofNat j.val) (xorVec (ofNat a.val) (ofNat b.val)))
      = xorVec (ofNat a.val) (xorVec (ofNat a.val) (xorVec (ofNat b.val) (ofNat j.val))) := by
        congr 1
        rw [xorVec_comm (ofNat j.val), xorVec_assoc, xorVec_comm (ofNat b.val)]
    _ = xorVec (ofNat b.val) (ofNat j.val) := xorVec_self_cancel _ _

lemma idxXor_swap_equiv (r : ℕ) (a b : Fin (2 ^ r)) :
    ∃ σ : Fin (2 ^ r) ≃ Fin (2 ^ r),
      (∀ j, idxXor r a (σ j) = idxXor r b j) ∧
      (∀ j, idxXor r b (σ j) = idxXor r a j) := by
  let f : Fin (2 ^ r) → Fin (2 ^ r) := fun j => idxXor r j (idxXor r a b)
  have hf_inv : Function.Involutive f := by
    intro j
    ext
    dsimp [f, idxXor]
    rw [ofNat_toNat, ofNat_toNat]
    have hcancel : xorVec (xorVec (ofNat (r := r) j.val)
          (xorVec (ofNat (r := r) a.val) (ofNat (r := r) b.val)))
        (xorVec (ofNat (r := r) a.val) (ofNat (r := r) b.val)) = ofNat (r := r) j.val := by
      funext i
      simp only [xorVec]
      cases ofNat (r := r) j.val i <;> cases ofNat (r := r) a.val i <;>
        cases ofNat (r := r) b.val i <;> rfl
    rw [hcancel]
    exact toNat_ofNat j.isLt
  refine ⟨hf_inv.toPerm f, fun j => idxXor_invol_apply r a b j, fun j => ?_⟩
  have h1 : idxXor r b (idxXor r j (idxXor r b a)) = idxXor r a j := idxXor_invol_apply r b a j
  rwa [idxXor_comm r b a] at h1

lemma idxXor_ne_of_ne (r : ℕ) {a b : Fin (2 ^ r)} (hab : a ≠ b) (j : Fin (2 ^ r)) :
    idxXor r a j ≠ idxXor r b j := by
  intro heq
  apply hab
  have h1 : toNat (xorVec (ofNat (r := r) a.val) (ofNat (r := r) j.val)) =
      toNat (xorVec (ofNat (r := r) b.val) (ofNat (r := r) j.val)) :=
    congrArg Fin.val heq
  have h2 := congrArg (ofNat (r := r)) h1
  rw [ofNat_toNat, ofNat_toNat] at h2
  have h3 := congrArg (fun v => xorVec (ofNat (r := r) j.val) v) h2
  rw [xorVec_comm (ofNat a.val), xorVec_self_cancel,
    xorVec_comm (ofNat b.val), xorVec_self_cancel] at h3
  have h4 := congrArg toNat h3
  rw [toNat_ofNat a.isLt, toNat_ofNat b.isLt] at h4
  exact Fin.ext h4

lemma factorization_sub_of_ne {x y p : ℕ} (hx : 0 < x) (hxy : x < y) (hp : p.Prime)
    (hne : x.factorization p ≠ y.factorization p) :
    (y - x).factorization p = min (x.factorization p) (y.factorization p) := by
  set e := min (x.factorization p) (y.factorization p)
  have hsub_ne : y - x ≠ 0 := by omega
  have hdx : p ^ e ∣ x := (hp.pow_dvd_iff_le_factorization hx.ne').mpr (min_le_left _ _)
  have hdy : p ^ e ∣ y := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_right _ _)
  have hde : p ^ e ∣ y - x := Nat.dvd_sub hdy hdx
  have hge : e ≤ (y - x).factorization p := (hp.pow_dvd_iff_le_factorization hsub_ne).mp hde
  have hnot : ¬ p ^ (e + 1) ∣ y - x := by
    intro hd1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : e = x.factorization p := min_eq_left hlt.le
      have hdy1 : p ^ (e + 1) ∣ y :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have hsum : x + (y - x) = y := by omega
      have hdx1 : p ^ (e + 1) ∣ x := (Nat.dvd_add_left hd1).mp (by rwa [hsum])
      have hle := (hp.pow_dvd_iff_le_factorization hx.ne').mp hdx1
      omega
    · have heq : e = y.factorization p := min_eq_right hgt.le
      have hdx1 : p ^ (e + 1) ∣ x :=
        (hp.pow_dvd_iff_le_factorization hx.ne').mpr (by omega)
      have hsum : x + (y - x) = y := by omega
      have hdy1 : p ^ (e + 1) ∣ y := by rw [← hsum]; exact dvd_add hdx1 hd1
      have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hdy1
      omega
  have hle : (y - x).factorization p ≤ e := by
    by_contra hgt
    push Not at hgt
    exact hnot ((hp.pow_dvd_iff_le_factorization hsub_ne).mpr hgt)
  omega

lemma primeSignature_eq_filter_map {n : ℕ} {U : Finset ℕ} (hsub : n.primeFactors ⊆ U) :
    primeSignature n = (U.val.map n.factorization).filter (fun e => e ≠ 0) := by
  unfold primeSignature
  have hdisj : Disjoint n.primeFactors (U \ n.primeFactors) := Finset.disjoint_sdiff
  have hunion : U = n.primeFactors.disjUnion (U \ n.primeFactors) hdisj := by
    rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset hsub]
  rw [hunion, Finset.disjUnion_val, Multiset.map_add, Multiset.filter_add]
  have h1 : (n.primeFactors.val.map n.factorization).filter (fun e => e ≠ 0) =
      n.factorization.support.val.map n.factorization := by
    rw [Nat.support_factorization]
    refine Multiset.filter_eq_self.mpr fun e he => ?_
    rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  have h2 : ((U \ n.primeFactors).val.map n.factorization).filter (fun e => e ≠ 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro e he
    rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
    have hnot : p ∉ n.factorization.support := by
      rw [Nat.support_factorization]
      exact (Finset.mem_sdiff.mp hp).2
    simpa using Finsupp.notMem_support_iff.mp hnot
  rw [h1, h2, add_zero]

lemma primeSignature_pair_symmetry {r : ℕ} {a b : Fin (2 ^ r)} (hab : a ≠ b)
    {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hfx : ∀ j : Fin (2 ^ r), x.factorization (Nat.nth Nat.Prime j.val) = (idxXor r a j).val)
    (hfy : ∀ j : Fin (2 ^ r), y.factorization (Nat.nth Nat.Prime j.val) = (idxXor r b j).val)
    (hF : ∀ p : ℕ, p.Prime →
      p ∉ (Finset.range (2 ^ r)).image (Nat.nth Nat.Prime) →
      p ∣ y - x →
      x.factorization p = 1 ∧ y.factorization p = 1 ∧ (y - x).factorization p = 1) :
    (y - x) ∣ x ∧ (y - x) ∣ y ∧
      primeSignature y + primeSignature (x / (y - x)) =
        primeSignature x + primeSignature (y / (y - x)) := by
  let Pset := (Finset.range (2 ^ r)).image (Nat.nth Nat.Prime)
  set D := y - x
  have hDpos : 0 < D := by omega
  have hypos : 0 < y := by omega
  have hD_fac_P : ∀ j : Fin (2 ^ r),
      D.factorization (Nat.nth Nat.Prime j.val) =
        min (idxXor r a j).val (idxXor r b j).val := by
    intro j
    have hp : (Nat.nth Nat.Prime j.val).Prime := Nat.prime_nth_prime j.val
    have hne : x.factorization (Nat.nth Nat.Prime j.val) ≠
        y.factorization (Nat.nth Nat.Prime j.val) := by
      rw [hfx j, hfy j]
      intro heq
      exact idxXor_ne_of_ne r hab j (Fin.ext heq)
    rw [factorization_sub_of_ne hx hxy hp hne, hfx j, hfy j]
  have hDx : D ∣ x := by
    rw [← Nat.factorization_le_iff_dvd hDpos.ne' hx.ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hpP : p ∈ Pset
      · rcases Finset.mem_image.mp hpP with ⟨k, hk, rfl⟩
        have hklt : k < 2 ^ r := Finset.mem_range.mp hk
        let j : Fin (2 ^ r) := ⟨k, hklt⟩
        change D.factorization (Nat.nth Nat.Prime j.val) ≤ x.factorization (Nat.nth Nat.Prime j.val)
        rw [hD_fac_P j, hfx j]
        exact min_le_left _ _
      · by_cases hpd : p ∣ D
        · have h1 := hF p hp hpP hpd
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime D hp]; exact Nat.zero_le _
  have hDy : D ∣ y := by
    have hsum : x + D = y := by omega
    exact hsum ▸ dvd_add hDx dvd_rfl
  refine ⟨hDx, hDy, ?_⟩
  have hfac_xD : (x / D).factorization = x.factorization - D.factorization :=
    Nat.factorization_div hDx
  have hfac_yD : (y / D).factorization = y.factorization - D.factorization :=
    Nat.factorization_div hDy
  set U := Pset ∪ x.primeFactors ∪ y.primeFactors
  have hsub_x : x.primeFactors ⊆ U := by
    intro p hp; exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have hsub_y : y.primeFactors ⊆ U := by
    intro p hp; exact Finset.mem_union_right _ hp
  have hsub_xD : (x / D).primeFactors ⊆ U :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hDx) hx.ne').trans hsub_x
  have hsub_yD : (y / D).primeFactors ⊆ U :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hDy) hypos.ne').trans hsub_y
  rw [primeSignature_eq_filter_map hsub_y, primeSignature_eq_filter_map hsub_xD,
    primeSignature_eq_filter_map hsub_x, primeSignature_eq_filter_map hsub_yD]
  have hdisjPU : Disjoint Pset (U \ Pset) := Finset.disjoint_sdiff
  have hPsubU : Pset ⊆ U := by
    intro p hp; exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hUeq : U = Pset.disjUnion (U \ Pset) hdisjPU := by
    rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset hPsubU]
  have hsplit : ∀ f : ℕ → ℕ,
      (U.val.map f).filter (fun e => e ≠ 0) =
      (Pset.val.map f).filter (fun e => e ≠ 0) +
      ((U \ Pset).val.map f).filter (fun e => e ≠ 0) := by
    intro f
    conv_lhs => rw [hUeq]
    rw [Finset.disjUnion_val, Multiset.map_add, Multiset.filter_add]
  rw [hsplit y.factorization, hsplit (x / D).factorization,
    hsplit x.factorization, hsplit (y / D).factorization]
  -- Equal on Pset via involution σ
  have hP_eq :
      (Pset.val.map y.factorization).filter (fun e => e ≠ 0) +
        (Pset.val.map (x / D).factorization).filter (fun e => e ≠ 0) =
      (Pset.val.map x.factorization).filter (fun e => e ≠ 0) +
        (Pset.val.map (y / D).factorization).filter (fun e => e ≠ 0) := by
    obtain ⟨σ, hσa, hσb⟩ := idxXor_swap_equiv r a b
    have hP_map : ∀ f : ℕ → ℕ,
        Pset.val.map f =
          (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => f (Nat.nth Nat.Prime j.val)) := by
      intro f
      have hinj : Function.Injective (fun j : Fin (2 ^ r) => Nat.nth Nat.Prime j.val) := by
        intro j1 j2 heq
        exact Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime heq)
      have hPeq : Pset = (Finset.univ : Finset (Fin (2 ^ r))).map
          ⟨fun j => Nat.nth Nat.Prime j.val, hinj⟩ := by
        ext p
        simp only [Pset, Finset.mem_image, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
          Function.Embedding.coeFn_mk, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, rfl⟩
      rw [hPeq, Finset.map_val, Multiset.map_map]
      rfl
    have hperm : ∀ g : Fin (2 ^ r) → ℕ,
        (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => g (σ j)) =
        (Finset.univ : Finset (Fin (2 ^ r))).val.map g := by
      intro g
      have h1 : (Finset.univ : Finset (Fin (2 ^ r))).map σ.toEmbedding = Finset.univ := by
        ext j
        simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
        exact ⟨σ.symm j, by simp⟩
      calc (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => g (σ j))
          = ((Finset.univ : Finset (Fin (2 ^ r))).val.map σ).map g := by
            rw [Multiset.map_map]; rfl
        _ = ((Finset.univ : Finset (Fin (2 ^ r))).map σ.toEmbedding).val.map g := by
            rw [Finset.map_val]; rfl
        _ = (Finset.univ : Finset (Fin (2 ^ r))).val.map g := by rw [h1]
    have h1 : Pset.val.map y.factorization = Pset.val.map x.factorization := by
      rw [hP_map y.factorization, hP_map x.factorization]
      calc (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => y.factorization (Nat.nth Nat.Prime j.val))
          = (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => y.factorization (Nat.nth Nat.Prime (σ j).val)) :=
            (hperm _).symm
        _ = (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => x.factorization (Nat.nth Nat.Prime j.val)) := by
            refine Multiset.map_congr rfl fun j _ => ?_
            rw [hfy (σ j), hσb j, hfx j]
    have h2 : Pset.val.map (x / D).factorization = Pset.val.map (y / D).factorization := by
      rw [hP_map (x / D).factorization, hP_map (y / D).factorization]
      calc (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => (x / D).factorization (Nat.nth Nat.Prime j.val))
          = (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => (x / D).factorization (Nat.nth Nat.Prime (σ j).val)) :=
            (hperm _).symm
        _ = (Finset.univ : Finset (Fin (2 ^ r))).val.map (fun j => (y / D).factorization (Nat.nth Nat.Prime j.val)) := by
            refine Multiset.map_congr rfl fun j _ => ?_
            rw [hfac_xD, hfac_yD, Finsupp.tsub_apply, Finsupp.tsub_apply,
              hfx (σ j), hD_fac_P (σ j), hσa j, hσb j, hfy j, hD_fac_P j, min_comm]
    rw [h1, h2]
  -- Equal on U \ Pset pointwise at every p ∈ U \ Pset!
  have hQ_eq :
      ((U \ Pset).val.map y.factorization).filter (fun e => e ≠ 0) +
        ((U \ Pset).val.map (x / D).factorization).filter (fun e => e ≠ 0) =
      ((U \ Pset).val.map x.factorization).filter (fun e => e ≠ 0) +
        ((U \ Pset).val.map (y / D).factorization).filter (fun e => e ≠ 0) := by
    have hpair : ∀ s : Finset ℕ, (∀ p ∈ s, p ∉ Pset) →
        (s.val.map y.factorization).filter (fun e => e ≠ 0) +
          (s.val.map (x / D).factorization).filter (fun e => e ≠ 0) =
        (s.val.map x.factorization).filter (fun e => e ≠ 0) +
          (s.val.map (y / D).factorization).filter (fun e => e ≠ 0) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        have hps : p ∉ Pset := hs p (Finset.mem_insert_self p s)
        have ih' := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
        simp only [Finset.insert_val_of_notMem hp, Multiset.map_cons, Multiset.filter_cons]
        have hstep :
            (if y.factorization p ≠ 0 then ({y.factorization p} : Multiset ℕ) else 0) +
              (if (x / D).factorization p ≠ 0 then ({(x / D).factorization p} : Multiset ℕ) else 0) =
            (if x.factorization p ≠ 0 then ({x.factorization p} : Multiset ℕ) else 0) +
              (if (y / D).factorization p ≠ 0 then ({(y / D).factorization p} : Multiset ℕ) else 0) := by
          by_cases hpr : p.Prime
          · by_cases hpd : p ∣ D
            · obtain ⟨hx1, hy1, hD1⟩ := hF p hpr hps hpd
              have hxD0 : (x / D).factorization p = 0 := by
                rw [hfac_xD, Finsupp.tsub_apply, hx1, hD1]
              have hyD0 : (y / D).factorization p = 0 := by
                rw [hfac_yD, Finsupp.tsub_apply, hy1, hD1]
              simp [hx1, hy1, hxD0, hyD0]
            · have hD0 : D.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
              have hxDeq : (x / D).factorization p = x.factorization p := by
                rw [hfac_xD, Finsupp.tsub_apply, hD0, Nat.sub_zero]
              have hyDeq : (y / D).factorization p = y.factorization p := by
                rw [hfac_yD, Finsupp.tsub_apply, hD0, Nat.sub_zero]
              rw [hxDeq, hyDeq, add_comm]
          · have hx0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime x hpr
            have hy0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime y hpr
            have hxD0 : (x / D).factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hpr
            have hyD0 : (y / D).factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hpr
            simp [hx0, hy0, hxD0, hyD0]
        have hstep_ih :
            ((if y.factorization p ≠ 0 then ({y.factorization p} : Multiset ℕ) else 0) +
              (if (x / D).factorization p ≠ 0 then ({(x / D).factorization p} : Multiset ℕ) else 0)) +
            ((s.val.map y.factorization).filter (fun e => e ≠ 0) +
              (s.val.map (x / D).factorization).filter (fun e => e ≠ 0)) =
            ((if x.factorization p ≠ 0 then ({x.factorization p} : Multiset ℕ) else 0) +
              (if (y / D).factorization p ≠ 0 then ({(y / D).factorization p} : Multiset ℕ) else 0)) +
            ((s.val.map x.factorization).filter (fun e => e ≠ 0) +
              (s.val.map (y / D).factorization).filter (fun e => e ≠ 0)) := by
          rw [hstep, ih']
        have hL :
            ((if y.factorization p ≠ 0 then ({y.factorization p} : Multiset ℕ) else 0) +
              (s.val.map y.factorization).filter (fun e => e ≠ 0)) +
            ((if (x / D).factorization p ≠ 0 then ({(x / D).factorization p} : Multiset ℕ) else 0) +
              (s.val.map (x / D).factorization).filter (fun e => e ≠ 0)) =
            ((if y.factorization p ≠ 0 then ({y.factorization p} : Multiset ℕ) else 0) +
              (if (x / D).factorization p ≠ 0 then ({(x / D).factorization p} : Multiset ℕ) else 0)) +
            ((s.val.map y.factorization).filter (fun e => e ≠ 0) +
              (s.val.map (x / D).factorization).filter (fun e => e ≠ 0)) := by
          ac_rfl
        have hR :
            ((if x.factorization p ≠ 0 then ({x.factorization p} : Multiset ℕ) else 0) +
              (if (y / D).factorization p ≠ 0 then ({(y / D).factorization p} : Multiset ℕ) else 0)) +
            ((s.val.map x.factorization).filter (fun e => e ≠ 0) +
              (s.val.map (y / D).factorization).filter (fun e => e ≠ 0)) =
            ((if x.factorization p ≠ 0 then ({x.factorization p} : Multiset ℕ) else 0) +
              (s.val.map x.factorization).filter (fun e => e ≠ 0)) +
            ((if (y / D).factorization p ≠ 0 then ({(y / D).factorization p} : Multiset ℕ) else 0) +
              (s.val.map (y / D).factorization).filter (fun e => e ≠ 0)) := by
          ac_rfl
        exact hL.trans (hstep_ih.trans hR)
    exact hpair (U \ Pset) fun p hp => (Finset.mem_sdiff.mp hp).2
  calc ((Pset.val.map y.factorization).filter (fun e => e ≠ 0) +
          ((U \ Pset).val.map y.factorization).filter (fun e => e ≠ 0)) +
        ((Pset.val.map (x / D).factorization).filter (fun e => e ≠ 0) +
          ((U \ Pset).val.map (x / D).factorization).filter (fun e => e ≠ 0))
      = ((Pset.val.map y.factorization).filter (fun e => e ≠ 0) +
          (Pset.val.map (x / D).factorization).filter (fun e => e ≠ 0)) +
        (((U \ Pset).val.map y.factorization).filter (fun e => e ≠ 0) +
          ((U \ Pset).val.map (x / D).factorization).filter (fun e => e ≠ 0)) := by ac_rfl
    _ = ((Pset.val.map x.factorization).filter (fun e => e ≠ 0) +
          (Pset.val.map (y / D).factorization).filter (fun e => e ≠ 0)) +
        (((U \ Pset).val.map x.factorization).filter (fun e => e ≠ 0) +
          ((U \ Pset).val.map (y / D).factorization).filter (fun e => e ≠ 0)) := by
        rw [hP_eq, hQ_eq]
    _ = ((Pset.val.map x.factorization).filter (fun e => e ≠ 0) +
          ((U \ Pset).val.map x.factorization).filter (fun e => e ≠ 0)) +
        ((Pset.val.map (y / D).factorization).filter (fun e => e ≠ 0) +
          ((U \ Pset).val.map (y / D).factorization).filter (fun e => e ≠ 0)) := by ac_rfl

lemma countDiv_dist_le (T0 Q d_m yj d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime Q d) :
    (((Finset.Icc 1 T0).filter (fun t => d ∣ Nat.dist yj (d_m + t * Q))).card : ℝ) ≤
      (T0 : ℝ) / d + 1 := by
  set c := d_m + (d - yj % d)
  have hsub : (Finset.Icc 1 T0).filter (fun t => d ∣ Nat.dist yj (d_m + t * Q)) ⊆
      (Finset.Icc 1 T0).filter (fun t => d ∣ Q * t + c) := by
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    have hdvd := ht.2
    have hmod_lt : yj % d < d := Nat.mod_lt yj hd
    have hyj_eq : yj = d * (yj / d) + yj % d := (Nat.div_add_mod yj d).symm
    have hmul_comm : Q * t = t * Q := mul_comm Q t
    rcases le_total yj (d_m + t * Q) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at hdvd
      rcases hdvd with ⟨k, hk⟩
      refine ⟨yj / d + k + 1, ?_⟩
      have hexp : d * (yj / d + k + 1) = d * (yj / d) + d * k + d := by ring
      dsimp [c]; omega
    · rw [Nat.dist_eq_sub_of_le_right hle] at hdvd
      rcases hdvd with ⟨k, hk⟩
      have hsum : (Q * t + c) + d * k = d * (yj / d + 1) := by
        have hexp : d * (yj / d + 1) = d * (yj / d) + d := by ring
        dsimp [c]; omega
      exact (Nat.dvd_add_left ⟨k, rfl⟩).mp ⟨yj / d + 1, hsum⟩
  have hcard : (((Finset.Icc 1 T0).filter (fun t => d ∣ Nat.dist yj (d_m + t * Q))).card : ℝ) ≤
      (countDiv T0 Q c d : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (countDiv_real_bounds T0 Q c d hd hcop).2

lemma dvd_dist_of_dvd_dist_left {a b c p : ℕ} (h1 : p ∣ Nat.dist a c) (h2 : p ∣ Nat.dist b c) :
    p ∣ Nat.dist a b := by
  have h1Z : (p : ℤ) ∣ (a : ℤ) - (c : ℤ) := by
    rcases le_total a c with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at h1
      have : (p : ℤ) ∣ ((c - a : ℕ) : ℤ) := Int.ofNat_dvd.mpr h1
      rw [Nat.cast_sub hle] at this
      exact dvd_neg.mp (by simpa [neg_sub] using this)
    · rw [Nat.dist_eq_sub_of_le_right hle] at h1
      have : (p : ℤ) ∣ ((a - c : ℕ) : ℤ) := Int.ofNat_dvd.mpr h1
      rwa [Nat.cast_sub hle] at this
  have h2Z : (p : ℤ) ∣ (b : ℤ) - (c : ℤ) := by
    rcases le_total b c with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at h2
      have : (p : ℤ) ∣ ((c - b : ℕ) : ℤ) := Int.ofNat_dvd.mpr h2
      rw [Nat.cast_sub hle] at this
      exact dvd_neg.mp (by simpa [neg_sub] using this)
    · rw [Nat.dist_eq_sub_of_le_right hle] at h2
      have : (p : ℤ) ∣ ((b - c : ℕ) : ℤ) := Int.ofNat_dvd.mpr h2
      rwa [Nat.cast_sub hle] at this
  have hdiffZ : (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have : (a : ℤ) - (b : ℤ) = ((a : ℤ) - (c : ℤ)) - ((b : ℤ) - (c : ℤ)) := by ring
    rw [this]
    exact dvd_sub h1Z h2Z
  rcases le_total a b with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    have hneg : (p : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      have := dvd_neg.mpr hdiffZ
      simpa [neg_sub] using this
    rw [← Nat.cast_sub hle] at hneg
    exact Int.ofNat_dvd.mp hneg
  · rw [Nat.dist_eq_sub_of_le_right hle]
    rw [← Nat.cast_sub hle] at hdiffZ
    exact Int.ofNat_dvd.mp hdiffZ


private noncomputable def hbPset (r : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ r)).image (Nat.nth Nat.Prime)

private noncomputable def hbQ0 (r : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (2 ^ r), (Nat.nth Nat.Prime k) ^ (2 ^ r)

private noncomputable def hbC (r : ℕ) (k : Fin (2 ^ r)) : ℕ :=
  ∏ j : Fin (2 ^ r), (Nat.nth Nat.Prime j.val) ^ (idxXor r k j).val

private lemma hb_pMax_bounds (r : ℕ) (hr : 10 ≤ r) :
    let N := 2 ^ r
    let B := N ^ (100 * N)
    let pMax := Nat.nth Nat.Prime (N - 1)
    (∀ k < N, Nat.nth Nat.Prime k ≤ pMax) ∧
    N ≤ pMax ∧ pMax ≤ 2 * N ^ 3 ∧ 2 * pMax < B ∧ hbQ0 r ≤ 4 ^ B := by
  intro N B pMax
  have hN : 1024 ≤ N := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hN16 : 16 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hN3_le_B : N ^ 3 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hB_ge : 100 * N ^ 3 ≤ B := by
    have h1 : 100 * N ^ 3 ≤ N ^ 4 := by
      have : 100 ≤ N := by omega
      calc 100 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ this
        _ = N ^ 4 := by ring
    exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hp_le_max : ∀ k < N, Nat.nth Nat.Prime k ≤ pMax := by
    intro k hk
    have hle : k ≤ N - 1 := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hlt).le
  have hpMax_ge : N ≤ pMax := by
    have hge : ∀ k : ℕ, k + 2 ≤ Nat.nth Nat.Prime k := by
      intro k
      induction k with
      | zero => simp [Nat.nth_prime_zero_eq_two]
      | succ m ih =>
        have hlt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
          (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self m)
        omega
    have := hge (N - 1)
    omega
  have hpMax_le : pMax ≤ 2 * N ^ 3 := nth_prime_le_two_mul_cube hN16 (by omega)
  have hpMax_lt_B : 2 * pMax < B := by nlinarith
  have hQ0_le : hbQ0 r ≤ 4 ^ B := by
    have h2N3 : 2 * N ^ 3 ≤ 4 ^ N := by
      have haux : ∀ n : ℕ, 16 ≤ n → 2 * n ^ 3 ≤ 4 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          rcases eq_or_ne m 15 with rfl | hm
          · decide
          · have hm16 : 16 ≤ m := by omega
            have h1 := ih hm16
            have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
            have hsq : 16 * m ≤ m ^ 2 := by nlinarith
            have h3 : 2 * (m + 1) ^ 3 ≤ 8 * m ^ 3 := by nlinarith
            omega
      exact haux N hN16
    calc hbQ0 r ≤ ∏ _k ∈ Finset.range N, (2 * N ^ 3) ^ N := by
          refine Finset.prod_le_prod' fun k hk => ?_
          exact Nat.pow_le_pow_left ((hp_le_max k (Finset.mem_range.mp hk)).trans hpMax_le) N
      _ = ((2 * N ^ 3) ^ N) ^ N := by simp
      _ ≤ ((4 ^ N) ^ N) ^ N := Nat.pow_le_pow_left (Nat.pow_le_pow_left h2N3 N) N
      _ = 4 ^ (N ^ 3) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ 4 ^ B := Nat.pow_le_pow_right (by norm_num) hN3_le_B
  exact ⟨hp_le_max, hpMax_ge, hpMax_le, hpMax_lt_B, hQ0_le⟩

private lemma hb_extend_step (r : ℕ) (hr : 10 ≤ r)
    (Q T0 : ℕ) (d : Fin (2 ^ r) → ℕ)
    (hQ_pos : 0 < Q)
    (hT0_pos : 0 < T0)
    (hT0_ge_Q : 200 * (2 ^ r) ^ 2 * Q ≤ T0)
    (hT0_ge_NB : 100 * (2 ^ r) ^ 3 * (2 ^ r) ^ (100 * 2 ^ r) ≤ T0)
    (h2T0Q_le : 2 * T0 * Q ≤ 4 ^ (9 * (2 ^ r) ^ (100 * 2 ^ r)))
    (hcop_Q : ∀ p : ℕ, p.Prime → (2 ^ r) ^ (100 * 2 ^ r) < p → Nat.Coprime Q p)
    (hd_lt : ∀ i : Fin (2 ^ r), d i < Q)
    (hdist_no_small : ∀ (j m : Fin (2 ^ r)) (tj tm : ℕ), j ≠ m →
      ∀ p : ℕ, p.Prime → p ∣ stripPrimes (hbPset r) (Nat.dist (d j + tj * Q) (d m + tm * Q)) →
        (2 ^ r) ^ (100 * 2 ^ r) < p)
    (hdist_ne_zero : ∀ (j m : Fin (2 ^ r)) (tj tm : ℕ), j ≠ m →
      d j + tj * Q ≠ d m + tm * Q)
    {k : ℕ} (hkN : k < 2 ^ r)
    (t_prev : Fin k → ℕ)
    (ht_mem : ∀ i : Fin k, t_prev i ∈ Finset.Icc 1 T0)
    (hsqf_prev : ∀ i j : Fin k, i < j →
      Squarefree (stripPrimes (hbPset r) (Nat.dist
        (d ⟨i.val, lt_trans i.isLt hkN⟩ + t_prev i * Q)
        (d ⟨j.val, lt_trans j.isLt hkN⟩ + t_prev j * Q))))
    (hcop_prev : ∀ i₁ j₁ i₂ j₂ : Fin k, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      Nat.Coprime
        (stripPrimes (hbPset r) (Nat.dist
          (d ⟨i₁.val, lt_trans i₁.isLt hkN⟩ + t_prev i₁ * Q)
          (d ⟨j₁.val, lt_trans j₁.isLt hkN⟩ + t_prev j₁ * Q)))
        (stripPrimes (hbPset r) (Nat.dist
          (d ⟨i₂.val, lt_trans i₂.isLt hkN⟩ + t_prev i₂ * Q)
          (d ⟨j₂.val, lt_trans j₂.isLt hkN⟩ + t_prev j₂ * Q)))) :
    ∃ t_ext : Fin (k + 1) → ℕ,
      (∀ i : Fin (k + 1), t_ext i ∈ Finset.Icc 1 T0) ∧
      (∀ i j : Fin (k + 1), i < j →
        Squarefree (stripPrimes (hbPset r) (Nat.dist
          (d ⟨i.val, lt_of_lt_of_le i.isLt hkN⟩ + t_ext i * Q)
          (d ⟨j.val, lt_of_lt_of_le j.isLt hkN⟩ + t_ext j * Q)))) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (k + 1), i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
        Nat.Coprime
          (stripPrimes (hbPset r) (Nat.dist
            (d ⟨i₁.val, lt_of_lt_of_le i₁.isLt hkN⟩ + t_ext i₁ * Q)
            (d ⟨j₁.val, lt_of_lt_of_le j₁.isLt hkN⟩ + t_ext j₁ * Q)))
          (stripPrimes (hbPset r) (Nat.dist
            (d ⟨i₂.val, lt_of_lt_of_le i₂.isLt hkN⟩ + t_ext i₂ * Q)
            (d ⟨j₂.val, lt_of_lt_of_le j₂.isLt hkN⟩ + t_ext j₂ * Q)))) := by
  let N := 2 ^ r
  let B := N ^ (100 * N)
  let Pset := hbPset r
  have hN : 1024 ≤ N := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hNpos : 0 < N := by omega
  have hN3_le_B : N ^ 3 ≤ B := Nat.pow_le_pow_right hNpos (by omega)
  have hB2 : 2 ≤ B := by
    have h2 : 2 ≤ N ^ 3 := by
      calc 2 ≤ 2 ^ 3 := by norm_num
        _ ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h2.trans hN3_le_B
  have hB_ge : 10 * N ≤ B := by
    have h1 : 10 * N ≤ N ^ 3 := by
      have : 10 ≤ N ^ 2 := by nlinarith
      calc 10 * N ≤ N ^ 2 * N := Nat.mul_le_mul_right N this
        _ = N ^ 3 := by ring
    exact h1.trans hN3_le_B
  let kFin : Fin (2 ^ r) := ⟨k, hkN⟩
  let y_prev : Fin k → ℕ := fun i => d ⟨i.val, lt_trans i.isLt hkN⟩ + t_prev i * Q
  have h2TQ_eq : T0 * Q + T0 * Q = 2 * T0 * Q := by ring
  have hy_prev_le : ∀ i : Fin k, y_prev i ≤ 2 * T0 * Q := by
    intro i
    have hti : t_prev i ≤ T0 := (Finset.mem_Icc.mp (ht_mem i)).2
    have hdi : d ⟨i.val, lt_trans i.isLt hkN⟩ < Q := hd_lt _
    have h1 : Q ≤ T0 * Q := Nat.le_mul_of_pos_left Q hT0_pos
    have h2 : t_prev i * Q ≤ T0 * Q := Nat.mul_le_mul_right Q hti
    dsimp [y_prev]; omega
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 < e.2)
  let Rk : ℕ := ∏ e ∈ pairs, stripPrimes Pset (Nat.dist (y_prev e.1) (y_prev e.2))
  have hdvd_Rk_of_mem : ∀ e ∈ pairs, stripPrimes Pset (Nat.dist (y_prev e.1) (y_prev e.2)) ∣ Rk :=
    fun e he => Finset.dvd_prod_of_mem (fun x : Fin k × Fin k => stripPrimes Pset (Nat.dist (y_prev x.1) (y_prev x.2))) he
  have hRk_pos : 0 < Rk := Finset.prod_pos fun _ _ => stripPrimes_pos _ _
  have hRk_le : Rk ≤ 4 ^ (9 * N ^ 2 * B) := by
    have hpair_card : pairs.card ≤ N ^ 2 := by
      calc pairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
        _ = k * k := by simp
        _ ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
        _ = N ^ 2 := by ring
    calc Rk ≤ ∏ _e ∈ pairs, (4 ^ (9 * B)) := by
          refine Finset.prod_le_prod' fun e he => ?_
          have hlt := (Finset.mem_filter.mp he).2
          have hne : Nat.dist (y_prev e.1) (y_prev e.2) ≠ 0 := by
            intro h0
            have heq : y_prev e.1 = y_prev e.2 := Nat.eq_of_dist_eq_zero h0
            dsimp only [y_prev] at heq
            exact hdist_ne_zero ⟨e.1.val, lt_trans e.1.isLt hkN⟩ ⟨e.2.val, lt_trans e.2.isLt hkN⟩
              (t_prev e.1) (t_prev e.2)
              (by intro h; exact hlt.ne (Fin.ext (congrArg (Fin.val (n := 2 ^ r)) h))) heq
          have hdist_le : Nat.dist (y_prev e.1) (y_prev e.2) ≤ 2 * T0 * Q := by
            have h1 := hy_prev_le e.1
            have h2 := hy_prev_le e.2
            rcases le_total (y_prev e.1) (y_prev e.2) with hle | hle
            · rw [Nat.dist_eq_sub_of_le hle]; omega
            · rw [Nat.dist_eq_sub_of_le_right hle]; omega
          exact (stripPrimes_le Pset hne).trans (hdist_le.trans h2T0Q_le)
      _ = (4 ^ (9 * B)) ^ pairs.card := by simp
      _ ≤ (4 ^ (9 * B)) ^ (N ^ 2) := Nat.pow_le_pow_right (by positivity) hpair_card
      _ = 4 ^ (9 * N ^ 2 * B) := by rw [← pow_mul]; ring_nf
  have hRk_primes_gt_B : ∀ p ∈ Rk.primeFactors, B < p := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Rk := Nat.dvd_of_mem_primeFactors hp
    rw [hprime.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨e, he, hpe⟩
    have hlt := (Finset.mem_filter.mp he).2
    dsimp only [y_prev, Pset] at hpe
    exact hdist_no_small ⟨e.1.val, lt_trans e.1.isLt hkN⟩ ⟨e.2.val, lt_trans e.2.isLt hkN⟩
      (t_prev e.1) (t_prev e.2)
      (by intro h; exact hlt.ne (Fin.ext (congrArg (Fin.val (n := 2 ^ r)) h))) p hprime hpe
  have hRk_card_le : (Rk.primeFactors.card : ℝ) ≤ (18 * (N : ℝ) ^ 2 * (B : ℝ)) / Real.log (B : ℝ) := by
    have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hpow : B ^ Rk.primeFactors.card ≤ 4 ^ (9 * N ^ 2 * B) := by
      calc B ^ Rk.primeFactors.card
          = ∏ _p ∈ Rk.primeFactors, B := by simp
        _ ≤ ∏ p ∈ Rk.primeFactors, p :=
            Finset.prod_le_prod' fun p hp => (hRk_primes_gt_B p hp).le
        _ ≤ Rk := Nat.le_of_dvd hRk_pos (Nat.prod_primeFactors_dvd Rk)
        _ ≤ 4 ^ (9 * N ^ 2 * B) := hRk_le
    have hpowR : ((B : ℝ) ^ Rk.primeFactors.card) ≤ (4 : ℝ) ^ (9 * N ^ 2 * B) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (pow_pos (by positivity) _) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [le_div_iff₀ hlogB]
    have h4 : Real.log 4 ≤ 2 := real_log_four_le_two
    have h1 : ((9 * N ^ 2 * B : ℕ) : ℝ) * Real.log 4 ≤ ((9 * N ^ 2 * B : ℕ) : ℝ) * 2 := by
      gcongr
    have h2 : ((9 * N ^ 2 * B : ℕ) : ℝ) * 2 = 18 * (N : ℝ) ^ 2 * (B : ℝ) := by
      push_cast; ring
    linarith
  -- Bad set 1: non-squarefree
  classical
  set bad1 := (Finset.Icc 1 T0).filter (fun t =>
    ∃ j : Fin k, ¬ Squarefree (stripPrimes Pset (Nat.dist (y_prev j) (d kFin + t * Q))))
  have hbad1_le : (bad1.card : ℝ) ≤ (T0 : ℝ) / 5 := by
    have hcover : bad1 ⊆ Finset.univ.biUnion (fun j : Fin k =>
        (Finset.Ioc B (Nat.sqrt (2 * T0 * Q))).filter Nat.Prime |>.biUnion (fun p =>
          (Finset.Icc 1 T0).filter (fun t => p ^ 2 ∣ Nat.dist (y_prev j) (d kFin + t * Q)))) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨j, hj⟩ := ht.2
      rw [Nat.squarefree_iff_prime_squarefree] at hj
      push Not at hj
      obtain ⟨p, hp, hpp⟩ := hj
      have hp2 : p ^ 2 ∣ stripPrimes Pset (Nat.dist (y_prev j) (d kFin + t * Q)) := by
        simpa [sq] using hpp
      have hp1 : p ∣ stripPrimes Pset (Nat.dist (y_prev j) (d kFin + t * Q)) :=
        dvd_trans (dvd_pow_self p (by norm_num)) hp2
      have hp_gt_B : B < p := by
        dsimp only [y_prev, Pset] at hp1
        exact hdist_no_small ⟨j.val, lt_trans j.isLt hkN⟩ kFin (t_prev j) t
          (by intro h; have := congrArg Fin.val h; dsimp [kFin] at this; omega) p hp hp1
      have hdist_ne : Nat.dist (y_prev j) (d kFin + t * Q) ≠ 0 := by
        intro h0
        have heq := Nat.eq_of_dist_eq_zero h0
        dsimp only [y_prev] at heq
        exact hdist_ne_zero ⟨j.val, lt_trans j.isLt hkN⟩ kFin (t_prev j) t
          (by intro h; have := congrArg Fin.val h; dsimp [kFin] at this; omega) heq
      have hp2_dist : p ^ 2 ∣ Nat.dist (y_prev j) (d kFin + t * Q) :=
        hp2.trans (stripPrimes_dvd Pset hdist_ne)
      have hdist_le : Nat.dist (y_prev j) (d kFin + t * Q) ≤ 2 * T0 * Q := by
        have ht_le : t ≤ T0 := (Finset.mem_Icc.mp ht.1).2
        have hy1 := hy_prev_le j
        have hy2 : d kFin + t * Q ≤ 2 * T0 * Q := by
          have hdk := hd_lt kFin
          have h1 : Q ≤ T0 * Q := Nat.le_mul_of_pos_left Q hT0_pos
          have h2 : t * Q ≤ T0 * Q := Nat.mul_le_mul_right Q ht_le
          omega
        rcases le_total (y_prev j) (d kFin + t * Q) with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle]; omega
        · rw [Nat.dist_eq_sub_of_le_right hle]; omega
      have hp_le_sq : p ≤ Nat.sqrt (2 * T0 * Q) := by
        have hle : p ^ 2 ≤ 2 * T0 * Q :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hdist_ne) hp2_dist).trans hdist_le
        exact Nat.le_sqrt.mpr (by simpa [sq] using hle)
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_B, hp_le_sq⟩, hp⟩
      · exact Finset.mem_filter.mpr ⟨ht.1, hp2_dist⟩
    have h1 : (bad1.card : ℝ) ≤ ∑ j : Fin k,
        ∑ p ∈ (Finset.Ioc B (Nat.sqrt (2 * T0 * Q))).filter Nat.Prime,
          (((Finset.Icc 1 T0).filter (fun t => p ^ 2 ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card : ℝ) := by
      have hcard1 : bad1.card ≤ ∑ j : Fin k,
          ∑ p ∈ (Finset.Ioc B (Nat.sqrt (2 * T0 * Q))).filter Nat.Prime,
            ((Finset.Icc 1 T0).filter (fun t => p ^ 2 ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card := by
        calc bad1.card ≤ _ := Finset.card_le_card hcover
          _ ≤ ∑ j : Fin k, ((Finset.Ioc B (Nat.sqrt (2 * T0 * Q))).filter Nat.Prime |>.biUnion
                (fun p => (Finset.Icc 1 T0).filter (fun t => p ^ 2 ∣ Nat.dist (y_prev j) (d kFin + t * Q)))).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
      exact_mod_cast hcard1
    have h2 : ∀ j : Fin k,
        ∑ p ∈ (Finset.Ioc B (Nat.sqrt (2 * T0 * Q))).filter Nat.Prime,
          (((Finset.Icc 1 T0).filter (fun t => p ^ 2 ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card : ℝ) ≤
        (T0 : ℝ) / B + (Nat.sqrt (2 * T0 * Q) : ℝ) := by
      intro j
      set Psq := (Finset.Ioc B (Nat.sqrt (2 * T0 * Q))).filter Nat.Prime
      calc ∑ p ∈ Psq, (((Finset.Icc 1 T0).filter (fun t => p ^ 2 ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card : ℝ)
          ≤ ∑ p ∈ Psq, ((T0 : ℝ) / ((p ^ 2 : ℕ) : ℝ) + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpm := Finset.mem_filter.mp hp
            have hcop := (hcop_Q p hpm.2 (Finset.mem_Ioc.mp hpm.1).1).pow_right 2
            exact countDiv_dist_le T0 Q (d kFin) (y_prev j) (p ^ 2) (pow_pos hpm.2.pos 2) hcop
        _ = (T0 : ℝ) * (∑ p ∈ Psq, (1 : ℝ) / (p : ℝ) ^ 2) + (Psq.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [div_eq_mul_inv]
        _ ≤ (T0 : ℝ) * (1 / (B : ℝ)) + (Nat.sqrt (2 * T0 * Q) : ℝ) := by
            have hsub : Psq ⊆ Finset.Ioc B (Nat.sqrt (2 * T0 * Q)) := Finset.filter_subset _ _
            have hs1 : ∑ p ∈ Psq, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ) :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                (sum_inv_sq_Ioc_le B _ (by omega))
            have hc1 : (Psq.card : ℝ) ≤ (Nat.sqrt (2 * T0 * Q) : ℝ) := by
              have : Psq.card ≤ Nat.sqrt (2 * T0 * Q) :=
                (Finset.card_le_card hsub).trans (by simp)
              exact_mod_cast this
            gcongr
        _ = (T0 : ℝ) / B + (Nat.sqrt (2 * T0 * Q) : ℝ) := by ring
    have h3 : (bad1.card : ℝ) ≤ (N : ℝ) * ((T0 : ℝ) / B + (Nat.sqrt (2 * T0 * Q) : ℝ)) := by
      have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k ≤ N)
      have hnn : (0 : ℝ) ≤ (T0 : ℝ) / B + (Nat.sqrt (2 * T0 * Q) : ℝ) := by positivity
      calc (bad1.card : ℝ)
          ≤ ∑ _j : Fin k, ((T0 : ℝ) / B + (Nat.sqrt (2 * T0 * Q) : ℝ)) :=
            h1.trans (Finset.sum_le_sum fun j _ => h2 j)
        _ = (k : ℝ) * ((T0 : ℝ) / B + (Nat.sqrt (2 * T0 * Q) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((T0 : ℝ) / B + (Nat.sqrt (2 * T0 * Q) : ℝ)) := by gcongr
    have h4 : (N : ℝ) * ((T0 : ℝ) / B) ≤ (T0 : ℝ) / 10 := by
      have hNB : (10 * N : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
      have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 10)]
      nlinarith
    have h5 : (N : ℝ) * (Nat.sqrt (2 * T0 * Q) : ℝ) ≤ (T0 : ℝ) / 10 := by
      have hsq : (10 * N * Nat.sqrt (2 * T0 * Q)) ^ 2 ≤ T0 ^ 2 := by
        have hsq1 : (Nat.sqrt (2 * T0 * Q)) ^ 2 ≤ 2 * T0 * Q := by
          rw [sq]; exact Nat.sqrt_le (2 * T0 * Q)
        calc (10 * N * Nat.sqrt (2 * T0 * Q)) ^ 2
            = 100 * N ^ 2 * (Nat.sqrt (2 * T0 * Q)) ^ 2 := by ring
          _ ≤ 100 * N ^ 2 * (2 * T0 * Q) := Nat.mul_le_mul_left _ hsq1
          _ = (200 * N ^ 2 * Q) * T0 := by ring
          _ ≤ T0 * T0 := Nat.mul_le_mul_right T0 hT0_ge_Q
          _ = T0 ^ 2 := by ring
      have hlin : 10 * N * Nat.sqrt (2 * T0 * Q) ≤ T0 :=
        (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
      have hlinR : (10 : ℝ) * (N : ℝ) * (Nat.sqrt (2 * T0 * Q) : ℝ) ≤ (T0 : ℝ) := by
        exact_mod_cast hlin
      linarith
    linarith
  -- Bad set 2: shares a prime factor with Rk
  set bad2 := (Finset.Icc 1 T0).filter (fun t =>
    ∃ j : Fin k, ∃ p ∈ Rk.primeFactors,
      p ∣ stripPrimes Pset (Nat.dist (y_prev j) (d kFin + t * Q)))
  have hbad2_le : (bad2.card : ℝ) ≤ (T0 : ℝ) / 2 := by
    have hcover : bad2 ⊆ Finset.univ.biUnion (fun j : Fin k =>
        Rk.primeFactors.biUnion (fun p =>
          (Finset.Icc 1 T0).filter (fun t => p ∣ Nat.dist (y_prev j) (d kFin + t * Q)))) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨j, p, hpR, hpd⟩ := ht.2
      have hdist_ne : Nat.dist (y_prev j) (d kFin + t * Q) ≠ 0 := by
        intro h0
        have heq := Nat.eq_of_dist_eq_zero h0
        dsimp only [y_prev] at heq
        exact hdist_ne_zero ⟨j.val, lt_trans j.isLt hkN⟩ kFin (t_prev j) t
          (by intro h; have := congrArg Fin.val h; dsimp [kFin] at this; omega) heq
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨p, hpR,
        Finset.mem_filter.mpr ⟨ht.1, hpd.trans (stripPrimes_dvd Pset hdist_ne)⟩⟩⟩
    have h1 : (bad2.card : ℝ) ≤ (N : ℝ) *
        ((T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ)) := by
      have hcard : bad2.card ≤ ∑ j : Fin k, ∑ p ∈ Rk.primeFactors,
          ((Finset.Icc 1 T0).filter (fun t => p ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card := by
        calc bad2.card ≤ _ := Finset.card_le_card hcover
          _ ≤ ∑ j : Fin k, (Rk.primeFactors.biUnion (fun p =>
                (Finset.Icc 1 T0).filter (fun t => p ∣ Nat.dist (y_prev j) (d kFin + t * Q)))).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
      have hcardR : (bad2.card : ℝ) ≤ ∑ j : Fin k, ∑ p ∈ Rk.primeFactors,
          (((Finset.Icc 1 T0).filter (fun t => p ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card : ℝ) := by
        exact_mod_cast hcard
      have heach : ∀ j : Fin k, ∑ p ∈ Rk.primeFactors,
          (((Finset.Icc 1 T0).filter (fun t => p ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card : ℝ) ≤
          (T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ) := by
        intro j
        calc ∑ p ∈ Rk.primeFactors,
              (((Finset.Icc 1 T0).filter (fun t => p ∣ Nat.dist (y_prev j) (d kFin + t * Q))).card : ℝ)
            ≤ ∑ p ∈ Rk.primeFactors, ((T0 : ℝ) / p + 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact countDiv_dist_le T0 Q (d kFin) (y_prev j) p
                (Nat.prime_of_mem_primeFactors hp).pos
                (hcop_Q p (Nat.prime_of_mem_primeFactors hp) (hRk_primes_gt_B p hp))
          _ = (T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [div_eq_mul_inv]
      have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k ≤ N)
      have hnn : (0 : ℝ) ≤ (T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ) := by
        positivity
      calc (bad2.card : ℝ)
          ≤ ∑ _j : Fin k, ((T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ)) :=
            hcardR.trans (Finset.sum_le_sum fun j _ => heach j)
        _ = (k : ℝ) * ((T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ)) := by gcongr
    set Kdyad := 2 * r + 8
    have h2K : 200 * N ^ 2 ≤ 2 ^ Kdyad := by
      have : 2 ^ Kdyad = 256 * (2 ^ r) ^ 2 := by
        dsimp [Kdyad]; rw [pow_add, mul_comm 2 r, pow_mul]; ring
      dsimp [N] at *; omega
    have hsum_inv_Rk : (N : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) ≤ 1 / 4 := by
      have hlogB_eq : Real.log (B : ℝ) = (100 * N : ℝ) * Real.log (N : ℝ) := by
        dsimp [B]; rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
      have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
      have hlogN_ge : (r : ℝ) * (1 / 2) ≤ Real.log (N : ℝ) := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h2 : Real.exp (1 / 2) ≤ 2 := by
            have hexp1 : Real.exp 1 ≤ 4 := by
              have hlt := Real.exp_one_lt_d9
              linarith
            have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
              rw [sq, ← Real.exp_add]; norm_num; linarith
            nlinarith [Real.exp_pos (1 / 2)]
          have := Real.log_le_log (Real.exp_pos (1 / 2)) h2
          rwa [Real.log_exp] at this
        dsimp [N]
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        nlinarith
      set Rlo := Rk.primeFactors.filter (fun p => p ≤ 2 ^ Kdyad * B)
      set Rhi := Rk.primeFactors.filter (fun p => 2 ^ Kdyad * B < p)
      have hpart : ∑ p ∈ Rk.primeFactors, (1 : ℝ) / p =
          ∑ p ∈ Rlo, (1 : ℝ) / p + ∑ p ∈ Rhi, (1 : ℝ) / p := by
        have h := Finset.sum_filter_add_sum_filter_not Rk.primeFactors (fun p => p ≤ 2 ^ Kdyad * B)
          (fun p => (1 : ℝ) / p)
        have hnot : Rk.primeFactors.filter (fun p => ¬ p ≤ 2 ^ Kdyad * B) = Rhi := by
          congr 1; ext p; simp [not_le]
        rw [hnot] at h
        exact h.symm
      have hlo : ∑ p ∈ Rlo, (1 : ℝ) / p ≤ (Kdyad : ℝ) * (2 / Real.log (B : ℝ)) := by
        have hsub : Rlo ⊆ (Finset.Ioc B (2 ^ Kdyad * B)).filter Nat.Prime := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hRk_primes_gt_B p hp.1, hp.2⟩,
            Nat.prime_of_mem_primeFactors hp.1⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_inv_primes_Ioc_two_pow_mul_le B Kdyad hB2)
      have hhi : ∑ p ∈ Rhi, (1 : ℝ) / p ≤ 1 / Real.log (B : ℝ) := by
        have hB1_pos : (0 : ℝ) < (200 * N ^ 2 * B : ℕ) := by positivity
        calc ∑ p ∈ Rhi, (1 : ℝ) / p
            ≤ ∑ _p ∈ Rhi, (1 : ℝ) / (200 * N ^ 2 * B : ℕ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hgt : 2 ^ Kdyad * B < p := (Finset.mem_filter.mp hp).2
              have hle : 200 * N ^ 2 * B ≤ p :=
                (Nat.mul_le_mul_right B h2K).trans hgt.le
              exact one_div_le_one_div_of_le hB1_pos (by exact_mod_cast hle)
          _ = (Rhi.card : ℝ) / (200 * N ^ 2 * B : ℕ) := by simp [div_eq_mul_inv]
          _ ≤ (Rk.primeFactors.card : ℝ) / (200 * N ^ 2 * B : ℕ) := by
              gcongr; exact Finset.filter_subset _ _
          _ ≤ ((18 * (N : ℝ) ^ 2 * (B : ℝ)) / Real.log (B : ℝ)) / (200 * N ^ 2 * B : ℕ) := by
              gcongr
          _ ≤ 1 / Real.log (B : ℝ) := by
              have hcast : ((200 * N ^ 2 * B : ℕ) : ℝ) = 200 * (N : ℝ) ^ 2 * (B : ℝ) := by
                push_cast; ring
              rw [hcast, div_div]
              have hNBpos : (0 : ℝ) < (N : ℝ) ^ 2 * (B : ℝ) := by positivity
              rw [div_le_div_iff₀ (by positivity) hlogB_pos]
              nlinarith
      have htot : ∑ p ∈ Rk.primeFactors, (1 : ℝ) / p ≤ (2 * (Kdyad : ℝ) + 1) / Real.log (B : ℝ) := by
        have h := add_le_add hlo hhi
        rw [← hpart] at h
        have heq : (Kdyad : ℝ) * (2 / Real.log (B : ℝ)) + 1 / Real.log (B : ℝ) =
            (2 * (Kdyad : ℝ) + 1) / Real.log (B : ℝ) := by ring
        linarith
      have hK_le : 2 * (Kdyad : ℝ) + 1 ≤ 25 * Real.log (N : ℝ) := by
        have hrR : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hKeq : (Kdyad : ℝ) = 2 * (r : ℝ) + 8 := by dsimp [Kdyad]; push_cast; ring
        linarith
      calc (N : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p)
          ≤ (N : ℝ) * ((2 * (Kdyad : ℝ) + 1) / Real.log (B : ℝ)) := by gcongr
        _ ≤ (N : ℝ) * ((25 * Real.log (N : ℝ)) / ((100 * N : ℝ) * Real.log (N : ℝ))) := by
            rw [hlogB_eq]; gcongr
        _ = 1 / 4 := by
            have hNne : (N : ℝ) ≠ 0 := by positivity
            have hlogNne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
            field_simp [hNne, hlogNne]
            ring
    have hRk_term : (N : ℝ) * (Rk.primeFactors.card : ℝ) ≤ (T0 : ℝ) / 4 := by
      have hlogB1 : 1 ≤ Real.log (B : ℝ) := by
        have h3 : Real.exp 1 ≤ (B : ℝ) := by
          have hlt := Real.exp_one_lt_d9
          have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 3 ≤ B)
          linarith
        have := Real.log_le_log (Real.exp_pos 1) h3
        rwa [Real.log_exp] at this
      have h18 : (Rk.primeFactors.card : ℝ) ≤ 18 * (N : ℝ) ^ 2 * (B : ℝ) := by
        calc (Rk.primeFactors.card : ℝ)
            ≤ (18 * (N : ℝ) ^ 2 * (B : ℝ)) / Real.log (B : ℝ) := hRk_card_le
          _ ≤ (18 * (N : ℝ) ^ 2 * (B : ℝ)) / 1 := by gcongr
          _ = 18 * (N : ℝ) ^ 2 * (B : ℝ) := by ring
      have hT0_geR : 100 * (N : ℝ) ^ 3 * (B : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0_ge_NB
      nlinarith
    have hmul : (N : ℝ) * ((T0 : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p) + (Rk.primeFactors.card : ℝ)) =
        (T0 : ℝ) * ((N : ℝ) * (∑ p ∈ Rk.primeFactors, (1 : ℝ) / p)) +
          (N : ℝ) * (Rk.primeFactors.card : ℝ) := by ring
    rw [hmul] at h1
    have hT0pos : (0 : ℝ) ≤ (T0 : ℝ) := by positivity
    nlinarith
  -- Pick t_new outside bad1 ∪ bad2
  have hex_t : ∃ t ∈ Finset.Icc 1 T0, t ∉ bad1 ∧ t ∉ bad2 := by
    by_contra hall
    push Not at hall
    have hsub : Finset.Icc 1 T0 ⊆ bad1 ∪ bad2 := by
      intro t ht
      rw [Finset.mem_union]
      by_cases h1 : t ∈ bad1
      · exact Or.inl h1
      · exact Or.inr (hall t ht h1)
    have hcard : (T0 : ℝ) ≤ (bad1.card : ℝ) + (bad2.card : ℝ) := by
      have : T0 ≤ bad1.card + bad2.card := by
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        simpa using this
      exact_mod_cast this
    have hT0pos : (0 : ℝ) < (T0 : ℝ) := by positivity
    linarith
  obtain ⟨t_new, ht_new_mem, ht_not1, ht_not2⟩ := hex_t
  have hsqf_new : ∀ j : Fin k,
      Squarefree (stripPrimes Pset (Nat.dist (y_prev j) (d kFin + t_new * Q))) := by
    intro j
    by_contra hnsq
    exact ht_not1 (Finset.mem_filter.mpr ⟨ht_new_mem, j, hnsq⟩)
  have hcop_Rk_new : ∀ j : Fin k,
      Nat.Coprime Rk (stripPrimes Pset (Nat.dist (y_prev j) (d kFin + t_new * Q))) := by
    intro j
    refine Nat.coprime_of_dvd fun p hp hdR hdF => ?_
    exact ht_not2 (Finset.mem_filter.mpr ⟨ht_new_mem, j, p,
      Nat.mem_primeFactors.mpr ⟨hp, hdR, hRk_pos.ne'⟩, hdF⟩)
  let t_ext : Fin (k + 1) → ℕ := Fin.snoc t_prev t_new
  have ht_ext_cast : ∀ i : Fin k, t_ext i.castSucc = t_prev i := fun i => by simp [t_ext]
  have ht_ext_last : t_ext (Fin.last k) = t_new := by simp [t_ext]
  refine ⟨t_ext, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [ht_ext_last]; exact ht_new_mem
    · intro j; rw [ht_ext_cast]; exact ht_mem j
  · intro i j
    refine Fin.lastCases ?_ ?_ j
    · refine Fin.lastCases ?_ ?_ i
      · intro hij; exact absurd hij (lt_irrefl _)
      · intro i' _
        rw [ht_ext_cast, ht_ext_last]
        exact hsqf_new i'
    · intro j'
      refine Fin.lastCases ?_ ?_ i
      · intro hij; exfalso; exact not_lt_of_ge (Fin.le_last _) hij
      · intro i' hij
        have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
        rw [ht_ext_cast, ht_ext_cast]
        exact hsqf_prev i' j' hij'
  · intro i₁ j₁ i₂ j₂
    have hF_cop_prev : ∀ (r₁ s₁ : Fin k), r₁ < s₁ → ∀ j : Fin k,
        Nat.Coprime (stripPrimes Pset (Nat.dist (y_prev r₁) (y_prev s₁)))
          (stripPrimes Pset (Nat.dist (y_prev j) (d kFin + t_new * Q))) := by
      intro r₁ s₁ hrs j
      have hdvd : stripPrimes Pset (Nat.dist (y_prev r₁) (y_prev s₁)) ∣ Rk :=
        hdvd_Rk_of_mem (r₁, s₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ (r₁, s₁), hrs⟩)
      exact (hcop_Rk_new j).coprime_dvd_left hdvd
    have hF_cop_two_new : ∀ (r₁ r₂ : Fin k), r₁ ≠ r₂ →
        Nat.Coprime (stripPrimes Pset (Nat.dist (y_prev r₁) (d kFin + t_new * Q)))
          (stripPrimes Pset (Nat.dist (y_prev r₂) (d kFin + t_new * Q))) := by
      intro r₁ r₂ hr12
      refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
      have hinfo1 := (prime_dvd_stripPrimes_iff Pset hp).mp hd1
      have hinfo2 := (prime_dvd_stripPrimes_iff Pset hp).mp hd2
      have hdd := dvd_dist_of_dvd_dist_left hinfo1.2.1 hinfo2.2.1
      have hne_dist : Nat.dist (y_prev r₁) (y_prev r₂) ≠ 0 := by
        intro h0
        have heq := Nat.eq_of_dist_eq_zero h0
        dsimp only [y_prev] at heq
        exact hdist_ne_zero ⟨r₁.val, lt_trans r₁.isLt hkN⟩ ⟨r₂.val, lt_trans r₂.isLt hkN⟩
          (t_prev r₁) (t_prev r₂)
          (by intro h; exact hr12 (Fin.ext (congrArg (Fin.val (n := 2 ^ r)) h))) heq
      have hp_F12 : p ∣ stripPrimes Pset (Nat.dist (y_prev r₁) (y_prev r₂)) :=
        (prime_dvd_stripPrimes_iff Pset hp).mpr ⟨hinfo1.1, hdd, hne_dist⟩
      rcases lt_or_gt_of_ne hr12 with hlt | hgt
      · exact hp.not_dvd_one ((hF_cop_prev r₁ r₂ hlt r₁).gcd_eq_one ▸ Nat.dvd_gcd hp_F12 hd1)
      · rw [Nat.dist_comm] at hp_F12
        exact hp.not_dvd_one ((hF_cop_prev r₂ r₁ hgt r₁).gcd_eq_one ▸ Nat.dvd_gcd hp_F12 hd1)
    refine Fin.lastCases ?_ ?_ j₁
    · refine Fin.lastCases ?_ ?_ i₁
      · intro h1 _ _; exact absurd h1 (lt_irrefl _)
      · intro i₁'
        refine Fin.lastCases ?_ ?_ j₂
        · refine Fin.lastCases ?_ ?_ i₂
          · intro _ h2 _; exact absurd h2 (lt_irrefl _)
          · intro i₂' _ _ hne
            have hi12 : i₁' ≠ i₂' := by
              intro heq; subst heq; exact hne rfl
            simp only [ht_ext_cast, ht_ext_last]
            exact hF_cop_two_new i₁' i₂' hi12
        · intro j₂'
          refine Fin.lastCases ?_ ?_ i₂
          · intro _ h2 _; exfalso; exact not_lt_of_ge (Fin.le_last _) h2
          · intro i₂' _ h2 _
            have h2' : i₂' < j₂' := Fin.castSucc_lt_castSucc_iff.mp h2
            simp only [ht_ext_cast, ht_ext_last]
            exact (hF_cop_prev i₂' j₂' h2' i₁').symm
    · intro j₁'
      refine Fin.lastCases ?_ ?_ i₁
      · intro h1 _ _; exfalso; exact not_lt_of_ge (Fin.le_last _) h1
      · intro i₁'
        refine Fin.lastCases ?_ ?_ j₂
        · refine Fin.lastCases ?_ ?_ i₂
          · intro _ h2 _; exact absurd h2 (lt_irrefl _)
          · intro i₂' h1 _ _
            have h1' : i₁' < j₁' := Fin.castSucc_lt_castSucc_iff.mp h1
            simp only [ht_ext_cast, ht_ext_last]
            exact hF_cop_prev i₁' j₁' h1' i₂'
        · intro j₂'
          refine Fin.lastCases ?_ ?_ i₂
          · intro _ h2 _; exfalso; exact not_lt_of_ge (Fin.le_last _) h2
          · intro i₂' h1 h2 hne
            have h1' : i₁' < j₁' := Fin.castSucc_lt_castSucc_iff.mp h1
            have h2' : i₂' < j₂' := Fin.castSucc_lt_castSucc_iff.mp h2
            have hne' : (i₁', j₁') ≠ (i₂', j₂') := by
              intro heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hne rfl
            simp only [ht_ext_cast]
            exact hcop_prev i₁' j₁' i₂' j₂' h1' h2' hne'

private lemma hb_build_y (r : ℕ) (hr : 10 ≤ r) :
    let N := 2 ^ r
    let B := N ^ (100 * N)
    ∃ y : Fin N → ℕ,
      (∀ i : Fin N, y i ≤ 4 ^ (9 * B)) ∧
      Function.Injective y ∧
      (∀ i : Fin N, y i ≡ hbC r i [MOD hbQ0 r]) ∧
      (∀ i j : Fin N, i < j → Squarefree (stripPrimes (hbPset r) (Nat.dist (y i) (y j)))) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin N, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
        Nat.Coprime
          (stripPrimes (hbPset r) (Nat.dist (y i₁) (y j₁)))
          (stripPrimes (hbPset r) (Nat.dist (y i₂) (y j₂)))) ∧
      (∀ i j : Fin N, i ≠ j → ∀ p : ℕ, p.Prime →
        p ∣ stripPrimes (hbPset r) (Nat.dist (y i) (y j)) → B < p) := by
  intro N B
  have hN : 1024 ≤ N := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hNpos : 0 < N := by omega
  have hN3_le_B : N ^ 3 ≤ B := Nat.pow_le_pow_right hNpos (by omega)
  have hB2 : 2 ≤ B := by
    calc 2 ≤ 2 ^ 3 := by norm_num
      _ ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ B := hN3_le_B
  have hB_ge : 100 * N ^ 3 ≤ B := by
    have h1 : 100 * N ^ 3 ≤ N ^ 4 := by
      have : 100 ≤ N := by omega
      calc 100 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ this
        _ = N ^ 4 := by ring
    exact h1.trans (Nat.pow_le_pow_right hNpos (by omega))
  obtain ⟨hp_le_max, hpMax_ge, hpMax_le, hpMax_lt_B, hQ0_le⟩ := hb_pMax_bounds r hr
  let pMax := Nat.nth Nat.Prime (N - 1)
  let Q0 := hbQ0 r
  set Q1 : ℕ := ∏ p ∈ (Finset.Ioc pMax B).filter Nat.Prime, p
  set Q : ℕ := Q0 * Q1
  have hQ0_pos : 0 < Q0 :=
    Finset.prod_pos fun k _ => pow_pos (Nat.prime_nth_prime k).pos N
  have hQ1_pos : 0 < Q1 :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hQ_pos : 0 < Q := mul_pos hQ0_pos hQ1_pos
  have hcop_Q0_Q1 : Nat.Coprime Q0 Q1 := by
    refine Nat.coprime_of_dvd fun p hp hd0 hd1 => ?_
    dsimp only [Q0, hbQ0] at hd0
    rw [hp.prime.dvd_finsetProd_iff] at hd0 hd1
    rcases hd0 with ⟨k, hk, hpk⟩
    rcases hd1 with ⟨q, hq, hpq⟩
    have hpk_eq : p = Nat.nth Nat.Prime k :=
      (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k)).mp (hp.dvd_of_dvd_pow hpk)
    have hpq_eq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hq).2).mp hpq
    have hle : p ≤ pMax := hpk_eq ▸ hp_le_max k (Finset.mem_range.mp hk)
    have hgt : pMax < p := hpq_eq ▸ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    omega
  have hQ1_le : Q1 ≤ 4 ^ B := by
    have hsub : (Finset.Ioc pMax B).filter Nat.Prime ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    calc Q1 ≤ primorial B := Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
          (Finset.mem_filter.mp hp).2.one_le
      _ ≤ 4 ^ B := primorial_le_four_pow B
  have hQ_le : Q ≤ 4 ^ (2 * B) := by
    calc Q = Q0 * Q1 := rfl
      _ ≤ 4 ^ B * 4 ^ B := Nat.mul_le_mul hQ0_le hQ1_le
      _ = 4 ^ (2 * B) := by rw [← pow_add]; ring_nf
  have hcop_Q : ∀ p : ℕ, p.Prime → B < p → Nat.Coprime Q p := by
    intro p hp hpB
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpQ
    rcases hp.dvd_mul.mp hpQ with hp0 | hp1
    · dsimp only [Q0, hbQ0] at hp0
      rw [hp.prime.dvd_finsetProd_iff] at hp0
      rcases hp0 with ⟨idx, hidx, hpidx⟩
      have heq : p = Nat.nth Nat.Prime idx :=
        (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime idx)).mp (hp.dvd_of_dvd_pow hpidx)
      have hle : p ≤ pMax := heq ▸ hp_le_max idx (Finset.mem_range.mp hidx)
      have hlt : 2 * pMax < B := hpMax_lt_B
      omega
    · rw [hp.prime.dvd_finsetProd_iff] at hp1
      rcases hp1 with ⟨q, hq, hpq⟩
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hq).2).mp hpq
      have hle : p ≤ B := heq ▸ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      omega
  let d : Fin N → ℕ := fun k => (Nat.chineseRemainder hcop_Q0_Q1 (hbC r k) k.val).val
  have hd_lt : ∀ k : Fin N, d k < Q := fun k =>
    Nat.chineseRemainder_lt_mul hcop_Q0_Q1 (hbC r k) k.val hQ0_pos.ne' hQ1_pos.ne'
  have hd_mod0 : ∀ k : Fin N, d k ≡ hbC r k [MOD Q0] := fun k =>
    (Nat.chineseRemainder hcop_Q0_Q1 (hbC r k) k.val).prop.1
  have hd_mod1 : ∀ k : Fin N, d k ≡ k.val [MOD Q1] := fun k =>
    (Nat.chineseRemainder hcop_Q0_Q1 (hbC r k) k.val).prop.2
  set T0 : ℕ := (Q + 100 * N ^ 3 * B) ^ 2
  have hT0_pos : 0 < T0 := by positivity
  have h100_le : 100 * N ^ 3 * B ≤ 4 ^ B := by
    have h1 : 100 * N ^ 3 ≤ 2 ^ B := hB_ge.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    have h2 : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
    calc 100 * N ^ 3 * B ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul h1 h2
      _ = 4 ^ B := by rw [← mul_pow]; norm_num
  have hT0_le : T0 ≤ 4 ^ (6 * B) := by
    have hsum : Q + 100 * N ^ 3 * B ≤ 4 ^ (3 * B) := by
      have h1 : Q + 100 * N ^ 3 * B ≤ 2 * 4 ^ (2 * B) := by
        have : 4 ^ B ≤ 4 ^ (2 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h2 : 2 ≤ 4 ^ B := by
        calc 2 ≤ 4 ^ 1 := by norm_num
          _ ≤ 4 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc Q + 100 * N ^ 3 * B ≤ 2 * 4 ^ (2 * B) := h1
        _ ≤ 4 ^ B * 4 ^ (2 * B) := Nat.mul_le_mul_right _ h2
        _ = 4 ^ (3 * B) := by rw [← pow_add]; ring_nf
    calc T0 = (Q + 100 * N ^ 3 * B) ^ 2 := rfl
      _ ≤ (4 ^ (3 * B)) ^ 2 := Nat.pow_le_pow_left hsum 2
      _ = 4 ^ (6 * B) := by rw [← pow_mul]; ring_nf
  have h2T0Q_le : 2 * T0 * Q ≤ 4 ^ (9 * B) := by
    have h2 : 2 ≤ 4 ^ B := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * T0 * Q ≤ 4 ^ B * 4 ^ (6 * B) * 4 ^ (2 * B) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2 hT0_le) hQ_le
      _ = 4 ^ (9 * B) := by rw [← pow_add, ← pow_add]; ring_nf
  have hT0_ge_Q : 200 * N ^ 2 * Q ≤ T0 := by
    have h1 : 200 * N ^ 2 ≤ 2 * (100 * N ^ 3 * B) := by
      have hNB : 1 ≤ N * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 200 * N ^ 2 = 200 * N ^ 2 * 1 := by ring
        _ ≤ 200 * N ^ 2 * (N * B) := Nat.mul_le_mul_left _ hNB
        _ = 2 * (100 * N ^ 3 * B) := by ring
    calc 200 * N ^ 2 * Q ≤ 2 * (100 * N ^ 3 * B) * Q := Nat.mul_le_mul_right Q h1
      _ = 2 * Q * (100 * N ^ 3 * B) := by ring
      _ ≤ Q ^ 2 + 2 * Q * (100 * N ^ 3 * B) + (100 * N ^ 3 * B) ^ 2 := by omega
      _ = T0 := by dsimp [T0]; ring
  have hT0_ge_NB : 100 * N ^ 3 * B ≤ T0 := by
    calc 100 * N ^ 3 * B ≤ Q + 100 * N ^ 3 * B := by omega
      _ ≤ (Q + 100 * N ^ 3 * B) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hdist_no_small : ∀ (j k : Fin N) (tj tk : ℕ), j ≠ k →
      ∀ p : ℕ, p.Prime → p ∣ stripPrimes (hbPset r) (Nat.dist (d j + tj * Q) (d k + tk * Q)) → B < p := by
    intro j k tj tk hjk p hp hpd
    have hinfo := (prime_dvd_stripPrimes_iff (hbPset r) hp).mp hpd
    have hp_gt_max : pMax < p := by
      by_contra hle
      push Not at hle
      have hex : ∃ idx : ℕ, idx < N ∧ Nat.nth Nat.Prime idx = p := by
        have hcount := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (N - 1)
        have hlt : Nat.count Nat.Prime p < N := by
          have hle_cnt : Nat.count Nat.Prime p ≤ Nat.count Nat.Prime pMax :=
            Nat.count_monotone Nat.Prime hle
          dsimp [pMax] at hle_cnt
          rw [hcount] at hle_cnt
          omega
        exact ⟨Nat.count Nat.Prime p, hlt, Nat.nth_count hp⟩
      rcases hex with ⟨idx, hidx, rfl⟩
      exact hinfo.1 (Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩)
    by_contra hleB
    push Not at hleB
    have hp_dvd_Q1 : p ∣ Q1 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_max, hleB⟩, hp⟩)
    have hmod_j : d j + tj * Q ≡ j.val [MOD p] := by
      have h1 : d j ≡ j.val [MOD p] := (hd_mod1 j).of_dvd hp_dvd_Q1
      have h2 : tj * Q ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp_dvd_Q1 Q0) tj)
      simpa using h1.add h2
    have hmod_k : d k + tk * Q ≡ k.val [MOD p] := by
      have h1 : d k ≡ k.val [MOD p] := (hd_mod1 k).of_dvd hp_dvd_Q1
      have h2 : tk * Q ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp_dvd_Q1 Q0) tk)
      simpa using h1.add h2
    have hmod_eq : d j + tj * Q ≡ d k + tk * Q [MOD p] := by
      rcases le_total (d j + tj * Q) (d k + tk * Q) with hle | hle
      · rw [Nat.dist_eq_sub_of_le hle] at hinfo
        exact (Nat.modEq_iff_dvd' hle).mpr hinfo.2.1
      · rw [Nat.dist_eq_sub_of_le_right hle] at hinfo
        exact ((Nat.modEq_iff_dvd' hle).mpr hinfo.2.1).symm
    have hjk_mod : j.val ≡ k.val [MOD p] := (hmod_j.symm.trans hmod_eq).trans hmod_k
    have hj_lt : j.val < p := lt_of_lt_of_le j.isLt (hpMax_ge.trans hp_gt_max.le)
    have hk_lt : k.val < p := lt_of_lt_of_le k.isLt (hpMax_ge.trans hp_gt_max.le)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hk_lt] at hjk_mod
    exact hjk (Fin.ext hjk_mod)
  have hdist_ne_zero : ∀ (j k : Fin N) (tj tk : ℕ), j ≠ k →
      d j + tj * Q ≠ d k + tk * Q := by
    intro j k tj tk hjk heq
    have hpMax_ne : pMax ≠ 0 := by
      have : N ≤ pMax := hpMax_ge
      omega
    obtain ⟨p, hp, hgt, hle2⟩ := Nat.exists_prime_lt_and_le_two_mul pMax hpMax_ne
    have hp_dvd_Q1 : p ∣ Q1 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle2.trans hpMax_lt_B.le⟩, hp⟩)
    have hmod_j : d j + tj * Q ≡ j.val [MOD p] := by
      have h1 : d j ≡ j.val [MOD p] := (hd_mod1 j).of_dvd hp_dvd_Q1
      have h2 : tj * Q ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp_dvd_Q1 Q0) tj)
      simpa using h1.add h2
    have hmod_k : d k + tk * Q ≡ k.val [MOD p] := by
      have h1 : d k ≡ k.val [MOD p] := (hd_mod1 k).of_dvd hp_dvd_Q1
      have h2 : tk * Q ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp_dvd_Q1 Q0) tk)
      simpa using h1.add h2
    have hjk_mod : j.val ≡ k.val [MOD p] := hmod_j.symm.trans (heq ▸ hmod_k)
    have hj_lt : j.val < p := lt_of_lt_of_le j.isLt (hpMax_ge.trans hgt.le)
    have hk_lt : k.val < p := lt_of_lt_of_le k.isLt (hpMax_ge.trans hgt.le)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hk_lt] at hjk_mod
    exact hjk (Fin.ext hjk_mod)
  have hex_prefix : ∀ m : ℕ, ∀ hm : m ≤ N,
      ∃ t : Fin m → ℕ,
        (∀ i : Fin m, t i ∈ Finset.Icc 1 T0) ∧
        (∀ i j : Fin m, i < j →
          Squarefree (stripPrimes (hbPset r) (Nat.dist
            (d ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ + t i * Q)
            (d ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ + t j * Q)))) ∧
        (∀ i₁ j₁ i₂ j₂ : Fin m, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
          Nat.Coprime
            (stripPrimes (hbPset r) (Nat.dist
              (d ⟨i₁.val, lt_of_lt_of_le i₁.isLt hm⟩ + t i₁ * Q)
              (d ⟨j₁.val, lt_of_lt_of_le j₁.isLt hm⟩ + t j₁ * Q)))
            (stripPrimes (hbPset r) (Nat.dist
              (d ⟨i₂.val, lt_of_lt_of_le i₂.isLt hm⟩ + t i₂ * Q)
              (d ⟨j₂.val, lt_of_lt_of_le j₂.isLt hm⟩ + t j₂ * Q)))) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hm
      obtain ⟨t_prev, ht_mem, hsqf_prev, hcop_prev⟩ := ih (Nat.le_of_succ_le hm)
      exact hb_extend_step r hr Q T0 d hQ_pos hT0_pos hT0_ge_Q hT0_ge_NB h2T0Q_le
        hcop_Q hd_lt hdist_no_small hdist_ne_zero hm t_prev ht_mem hsqf_prev hcop_prev
  obtain ⟨t_all, ht_all_mem, hsqf_all, hcop_all⟩ := hex_prefix N le_rfl
  let y : Fin N → ℕ := fun i => d i + t_all i * Q
  have h2TQ_eq : T0 * Q + T0 * Q = 2 * T0 * Q := by ring
  refine ⟨y, ?_, ?_, ?_, hsqf_all, hcop_all, ?_⟩
  · intro i
    have hti : t_all i ≤ T0 := (Finset.mem_Icc.mp (ht_all_mem i)).2
    have hdi : d i < Q := hd_lt i
    have h1 : Q ≤ T0 * Q := Nat.le_mul_of_pos_left Q hT0_pos
    have h2 : t_all i * Q ≤ T0 * Q := Nat.mul_le_mul_right Q hti
    have h3 : y i ≤ 2 * T0 * Q := by dsimp [y]; omega
    exact h3.trans h2T0Q_le
  · intro i j heq
    by_contra hne
    exact hdist_ne_zero i j (t_all i) (t_all j) hne heq
  · intro i
    have hQ_dvd : Q0 ∣ t_all i * Q := dvd_mul_of_dvd_right (dvd_mul_right Q0 Q1) _
    have h2 : t_all i * Q ≡ 0 [MOD Q0] := Nat.modEq_zero_iff_dvd.mpr hQ_dvd
    simpa [y] using (hd_mod0 i).add h2
  · intro i j hij p hp hpd
    exact hdist_no_small i j (t_all i) (t_all j) hij p hp hpd

private lemma hb_shift_X_exact_fac {p X yu yv : ℕ} (hp : p.Prime) (hp_ge3 : 3 ≤ p)
    (hX_pos : 1 ≤ X) (hp_dvd_dist : p ∣ Nat.dist yu yv)
    (hX_modp : X ≡ (let r1 := (p ^ 2 - yu % p ^ 2 + p) % p ^ 2
      let r2 := (p ^ 2 - yu % p ^ 2 + 2 * p) % p ^ 2
      if p ^ 2 ∣ r1 + yv then r2 else r1) [MOD p ^ 2]) :
    (X + yu).factorization p = 1 ∧ (X + yv).factorization p = 1 := by
  set r1 := (p ^ 2 - yu % p ^ 2 + p) % p ^ 2
  set r2 := (p ^ 2 - yu % p ^ 2 + 2 * p) % p ^ 2
  have hr_mod : ∀ m : ℕ, ((p ^ 2 - yu % p ^ 2 + m * p) % p ^ 2) + yu ≡ m * p [MOD p ^ 2] := by
    intro m
    have hlt : yu % p ^ 2 < p ^ 2 := Nat.mod_lt _ (pow_pos hp.pos 2)
    have h1 : (p ^ 2 - yu % p ^ 2 + m * p) % p ^ 2 + yu ≡
        (p ^ 2 - yu % p ^ 2 + m * p) + yu [MOD p ^ 2] :=
      (Nat.mod_modEq _ _).add_right _
    have h2 : (p ^ 2 - yu % p ^ 2 + m * p) + yu =
        m * p + p ^ 2 * (yu / p ^ 2 + 1) := by
      have := Nat.div_add_mod yu (p ^ 2)
      have hmul : p ^ 2 * (yu / p ^ 2 + 1) = p ^ 2 * (yu / p ^ 2) + p ^ 2 := by ring
      omega
    rw [h2] at h1
    exact h1.trans (by
      have : p ^ 2 * (yu / p ^ 2 + 1) ≡ 0 [MOD p ^ 2] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using Nat.ModEq.add_left (m * p) this)
  have hr1_u : r1 + yu ≡ p [MOD p ^ 2] := by simpa [r1] using hr_mod 1
  have hr2_u : r2 + yu ≡ 2 * p [MOD p ^ 2] := by simpa [r2] using hr_mod 2
  have hnot_both_v : ¬ (p ^ 2 ∣ r1 + yv ∧ p ^ 2 ∣ r2 + yv) := by
    rintro ⟨h1, h2⟩
    have hdiff_r : r2 + yu ≡ (r1 + yu) + p [MOD p ^ 2] := by
      have : 2 * p = p + p := by ring
      exact hr2_u.trans (this ▸ hr1_u.symm.add_right p)
    have hdiff_v : r2 + yv ≡ (r1 + yv) + p [MOD p ^ 2] := by
      have h12 : (r2 + yu) + yv ≡ ((r1 + yu) + p) + yv [MOD p ^ 2] := hdiff_r.add_right yv
      have hl : (r2 + yu) + yv = (r2 + yv) + yu := by ring
      have hr' : ((r1 + yu) + p) + yv = ((r1 + yv) + p) + yu := by ring
      rw [hl, hr'] at h12
      exact Nat.ModEq.add_right_cancel' yu h12
    have hp2_dvd_p : p ^ 2 ∣ p := by
      have h0 : (r1 + yv) + p ≡ 0 [MOD p ^ 2] :=
        hdiff_v.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2)
      have h3 : p ≡ 0 [MOD p ^ 2] := by
        have h4 : r1 + yv ≡ 0 [MOD p ^ 2] := Nat.modEq_zero_iff_dvd.mpr h1
        have := h4.symm.add_right p
        simp only [zero_add] at this
        exact this.trans h0
      exact Nat.modEq_zero_iff_dvd.mp h3
    have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2_dvd_p
    nlinarith
  have hAu_mod : X + yu ≡ (if p ^ 2 ∣ r1 + yv then r2 else r1) + yu [MOD p ^ 2] :=
    hX_modp.add_right yu
  have hAv_mod : X + yv ≡ (if p ^ 2 ∣ r1 + yv then r2 else r1) + yv [MOD p ^ 2] :=
    hX_modp.add_right yv
  have hAu_exact : p ∣ X + yu ∧ ¬ p ^ 2 ∣ X + yu := by
    split_ifs at hAu_mod with hdv
    · have hm := hAu_mod.trans hr2_u
      refine ⟨?_, ?_⟩
      · exact (Nat.ModEq.dvd_iff (hm.of_dvd (dvd_pow_self p (by norm_num))) dvd_rfl).mpr
          (dvd_mul_left p 2)
      · intro hd2
        have hd2' := (Nat.ModEq.dvd_iff hm dvd_rfl).mp hd2
        have : p ^ 2 ≤ 2 * p := Nat.le_of_dvd (by omega) hd2'
        nlinarith
    · have hm := hAu_mod.trans hr1_u
      refine ⟨?_, ?_⟩
      · exact (Nat.ModEq.dvd_iff (hm.of_dvd (dvd_pow_self p (by norm_num))) dvd_rfl).mpr dvd_rfl
      · intro hd2
        have hd2' := (Nat.ModEq.dvd_iff hm dvd_rfl).mp hd2
        have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hd2'
        nlinarith
  have hAv_exact : p ∣ X + yv ∧ ¬ p ^ 2 ∣ X + yv := by
    have hp_dvd_Av : p ∣ X + yv := by
      rcases le_total yu yv with hle | hle
      · rw [Nat.dist_eq_sub_of_le hle] at hp_dvd_dist
        have hsum : (X + yu) + (yv - yu) = X + yv := by omega
        rw [← hsum]
        exact dvd_add hAu_exact.1 hp_dvd_dist
      · rw [Nat.dist_eq_sub_of_le_right hle] at hp_dvd_dist
        have hsum : (X + yv) + (yu - yv) = X + yu := by omega
        exact (Nat.dvd_add_left hp_dvd_dist).mp (hsum.symm ▸ hAu_exact.1)
    refine ⟨hp_dvd_Av, ?_⟩
    intro hd2
    have hd2' := (Nat.ModEq.dvd_iff hAv_mod dvd_rfl).mp hd2
    split_ifs at hd2' with h1
    · exact hnot_both_v ⟨h1, hd2'⟩
    · exact h1 hd2'
  have hfac1_of_exact : ∀ m : ℕ, m ≠ 0 → p ∣ m → ¬ p ^ 2 ∣ m → m.factorization p = 1 := by
    intro m hm hd1 hnd2
    have hge := (hp.dvd_iff_one_le_factorization hm).mp hd1
    have hle : m.factorization p ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hnd2 ((hp.pow_dvd_iff_le_factorization hm).mpr hgt)
    omega
  exact ⟨hfac1_of_exact (X + yu) (by omega) hAu_exact.1 hAu_exact.2,
    hfac1_of_exact (X + yv) (by omega) hAv_exact.1 hAv_exact.2⟩

private lemma hb_shift_X {N B Q0 : ℕ} {Pset : Finset ℕ} (y : Fin N → ℕ)
    (hB2 : 2 ≤ B) (hQ0_pos : 0 < Q0) (hQ0_le : Q0 ≤ 4 ^ B)
    (hQ0_cop : ∀ p : ℕ, p.Prime → B < p → Nat.Coprime Q0 p)
    (hy_le : ∀ i : Fin N, y i ≤ 4 ^ (9 * B))
    (hy_inj : Function.Injective y)
    (hsqf_all : ∀ i j : Fin N, i < j → Squarefree (stripPrimes Pset (Nat.dist (y i) (y j))))
    (hcop_all : ∀ i₁ j₁ i₂ j₂ : Fin N, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      Nat.Coprime
        (stripPrimes Pset (Nat.dist (y i₁) (y j₁)))
        (stripPrimes Pset (Nat.dist (y i₂) (y j₂))))
    (hy_primes_gt_B : ∀ i j : Fin N, i ≠ j → ∀ p : ℕ, p.Prime →
      p ∣ stripPrimes Pset (Nat.dist (y i) (y j)) → B < p) :
    ∃ X : ℕ,
      1 ≤ X ∧
      X ≤ 4 ^ (18 * N ^ 2 * B + 2 * B) ∧
      Q0 ∣ X ∧
      (∀ (i j : Fin N), i ≠ j → ∀ p : ℕ, p.Prime → p ∉ Pset →
        p ∣ Nat.dist (X + y i) (X + y j) →
        (X + y i).factorization p = 1 ∧ (X + y j).factorization p = 1 ∧
          (Nat.dist (X + y i) (X + y j)).factorization p = 1) := by
  let pairsN := (Finset.univ : Finset (Fin N × Fin N)).filter (fun e => e.1 < e.2)
  let RN : ℕ := ∏ e ∈ pairsN, stripPrimes Pset (Nat.dist (y e.1) (y e.2))
  have hdvd_RN_of_mem : ∀ e ∈ pairsN, stripPrimes Pset (Nat.dist (y e.1) (y e.2)) ∣ RN :=
    fun e he => Finset.dvd_prod_of_mem (fun x : Fin N × Fin N => stripPrimes Pset (Nat.dist (y x.1) (y x.2))) he
  have hRN_pos : 0 < RN := Finset.prod_pos fun _ _ => stripPrimes_pos _ _
  have hRN_le : RN ≤ 4 ^ (9 * N ^ 2 * B) := by
    have hpc : pairsN.card ≤ N ^ 2 := by
      calc pairsN.card ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
        _ = N * N := by simp
        _ = N ^ 2 := by ring
    calc RN ≤ ∏ _e ∈ pairsN, (4 ^ (9 * B)) := by
          refine Finset.prod_le_prod' fun e he => ?_
          have hlt := (Finset.mem_filter.mp he).2
          have hne : Nat.dist (y e.1) (y e.2) ≠ 0 :=
            fun h0 => hlt.ne (hy_inj (Nat.eq_of_dist_eq_zero h0))
          have hd_le : Nat.dist (y e.1) (y e.2) ≤ 4 ^ (9 * B) := by
            have h1 := hy_le e.1; have h2 := hy_le e.2
            rcases le_total (y e.1) (y e.2) with hle | hle
            · rw [Nat.dist_eq_sub_of_le hle]; omega
            · rw [Nat.dist_eq_sub_of_le_right hle]; omega
          exact (stripPrimes_le Pset hne).trans hd_le
      _ = (4 ^ (9 * B)) ^ pairsN.card := by simp
      _ ≤ (4 ^ (9 * B)) ^ (N ^ 2) := Nat.pow_le_pow_right (by positivity) hpc
      _ = 4 ^ (9 * N ^ 2 * B) := by rw [← pow_mul]; ring_nf
  have hRN_primes_gt_B : ∀ p ∈ RN.primeFactors, B < p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rw [hprime.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨e, he, hpe⟩
    have hlt := (Finset.mem_filter.mp he).2
    exact hy_primes_gt_B e.1 e.2 hlt.ne p hprime hpe
  classical
  have hex_pair_of_dvd : ∀ p : ℕ, p ∈ RN.primeFactors →
      ∃ e ∈ pairsN, p ∣ stripPrimes Pset (Nat.dist (y e.1) (y e.2)) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rwa [hprime.prime.dvd_finsetProd_iff] at hdvd
  let chooseResidue : ℕ → ℕ := fun p =>
    if hp : p ∈ RN.primeFactors then
      let e := Classical.choose (hex_pair_of_dvd p hp)
      let r1 := (p ^ 2 - y e.1 % p ^ 2 + p) % p ^ 2
      let r2 := (p ^ 2 - y e.1 % p ^ 2 + 2 * p) % p ^ 2
      if p ^ 2 ∣ r1 + y e.2 then r2 else r1
    else 0
  let modFn : ℕ → ℕ := fun p => if p = 0 then Q0 else p ^ 2
  let resFn : ℕ → ℕ := fun p => if p = 0 then 0 else chooseResidue p
  let crtList : List ℕ := 0 :: RN.primeFactors.toList
  have hcrt_pw : crtList.Pairwise (Function.onFun Nat.Coprime modFn) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpR : p ∈ RN.primeFactors := Finset.mem_toList.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hpR
      have hpB := hRN_primes_gt_B p hpR
      have hp0 : p ≠ 0 := hprime.ne_zero
      change Nat.Coprime (modFn 0) (modFn p)
      simp only [modFn, ↓reduceIte, hp0]
      exact (hQ0_cop p hprime hpB).pow_right 2
    · have hnd : RN.primeFactors.toList.Nodup := Finset.nodup_toList _
      have hpw : RN.primeFactors.toList.Pairwise (· ≠ ·) := hnd
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro p q hp hq hpq
      have hpR : p ∈ RN.primeFactors := Finset.mem_toList.mp hp
      have hqR : q ∈ RN.primeFactors := Finset.mem_toList.mp hq
      have hpp := Nat.prime_of_mem_primeFactors hpR
      have hqp := Nat.prime_of_mem_primeFactors hqR
      change Nat.Coprime (modFn p) (modFn q)
      simp only [modFn, hpp.ne_zero, hqp.ne_zero, ↓reduceIte]
      exact ((Nat.coprime_primes hpp hqp).mpr hpq).pow 2 2
  have hcrt_ne0 : ∀ x ∈ crtList, modFn x ≠ 0 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [modFn, hQ0_pos.ne']
    · have hp := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hx')
      simp [modFn, hp.ne_zero]
  let X0 := (Nat.chineseRemainderOfList resFn modFn crtList hcrt_pw).val
  have hX0_lt : X0 < (crtList.map modFn).prod :=
    Nat.chineseRemainderOfList_lt_prod resFn modFn crtList hcrt_pw hcrt_ne0
  have hprod_le : (crtList.map modFn).prod ≤ Q0 * RN ^ 2 := by
    have hmap : (crtList.map modFn).prod = Q0 * (RN.primeFactors.toList.map (fun p => p ^ 2)).prod := by
      dsimp [crtList]
      rw [List.map_cons, List.prod_cons]
      simp only [modFn, ↓reduceIte]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)
      simp [hpp.ne_zero]
    rw [hmap]
    refine Nat.mul_le_mul_left Q0 ?_
    have hlist_eq : (RN.primeFactors.toList.map (fun p => p ^ 2)).prod =
        ∏ p ∈ RN.primeFactors, p ^ 2 := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hlist_eq, Finset.prod_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_dvd hRN_pos (Nat.prod_primeFactors_dvd RN)) 2
  set X : ℕ := X0 + (crtList.map modFn).prod
  have hX_pos : 1 ≤ X := by
    have hmp : 0 < (crtList.map modFn).prod := List.prod_pos fun m hm => by
      rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
      exact Nat.pos_of_ne_zero (hcrt_ne0 x hx)
    omega
  have hX_le : X ≤ 2 * Q0 * RN ^ 2 := by
    calc X = X0 + (crtList.map modFn).prod := rfl
      _ ≤ 2 * (crtList.map modFn).prod := by omega
      _ ≤ 2 * (Q0 * RN ^ 2) := Nat.mul_le_mul_left 2 hprod_le
      _ = 2 * Q0 * RN ^ 2 := by ring
  have hX_bound : X ≤ 4 ^ (18 * N ^ 2 * B + 2 * B) := by
    have h2 : 2 ≤ 4 ^ B := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2Q0 : 2 * Q0 ≤ 4 ^ (2 * B) := by
      calc 2 * Q0 ≤ 4 ^ B * 4 ^ B := Nat.mul_le_mul h2 hQ0_le
        _ = 4 ^ (2 * B) := by rw [← pow_add]; ring_nf
    calc X ≤ (2 * Q0) * RN ^ 2 := hX_le
      _ ≤ 4 ^ (2 * B) * (4 ^ (9 * N ^ 2 * B)) ^ 2 :=
          Nat.mul_le_mul h2Q0 (Nat.pow_le_pow_left hRN_le 2)
      _ = 4 ^ (18 * N ^ 2 * B + 2 * B) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hX_mod : ∀ x ∈ crtList, X ≡ resFn x [MOD modFn x] := by
    intro x hx
    have h0 : X0 ≡ resFn x [MOD modFn x] :=
      (Nat.chineseRemainderOfList resFn modFn crtList hcrt_pw).prop x hx
    have hdvd : modFn x ∣ (crtList.map modFn).prod :=
      List.dvd_prod (List.mem_map_of_mem hx)
    have hadd : (crtList.map modFn).prod ≡ 0 [MOD modFn x] := Nat.modEq_zero_iff_dvd.mpr hdvd
    simpa [X] using h0.add hadd
  have hX_mod0 : Q0 ∣ X := by
    have h := hX_mod 0 List.mem_cons_self
    simpa [resFn, modFn] using Nat.modEq_zero_iff_dvd.mp h
  refine ⟨X, hX_pos, hX_bound, hX_mod0, ?_⟩
  intro i j hij p hp hpP hpd
  have hdist_eq : Nat.dist (X + y i) (X + y j) = Nat.dist (y i) (y j) := by
    rcases le_total (y i) (y j) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle, Nat.dist_eq_sub_of_le (Nat.add_le_add_left hle X)]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hle, Nat.dist_eq_sub_of_le_right (Nat.add_le_add_left hle X)]
      omega
  rw [hdist_eq] at hpd ⊢
  have hdist_ne : Nat.dist (y i) (y j) ≠ 0 := fun h0 => hij (hy_inj (Nat.eq_of_dist_eq_zero h0))
  have hpF : p ∣ stripPrimes Pset (Nat.dist (y i) (y j)) :=
    (prime_dvd_stripPrimes_iff Pset hp).mpr ⟨hpP, hpd, hdist_ne⟩
  have hpair_props : ∀ (u v : Fin N), u < v → p ∣ stripPrimes Pset (Nat.dist (y u) (y v)) →
      (X + y u).factorization p = 1 ∧ (X + y v).factorization p = 1 ∧
        (Nat.dist (y u) (y v)).factorization p = 1 := by
    intro u v huv hpFuv
    have he0_mem : (u, v) ∈ pairsN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    have hp_dvd_RN : p ∣ RN := hpFuv.trans (hdvd_RN_of_mem (u, v) he0_mem)
    have hpRN : p ∈ RN.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_RN, hRN_pos.ne'⟩
    set e := Classical.choose (hex_pair_of_dvd p hpRN)
    have he_spec := Classical.choose_spec (hex_pair_of_dvd p hpRN)
    have he_eq : e = (u, v) := by
      by_contra hne
      have he_lt : e.1 < e.2 := (Finset.mem_filter.mp he_spec.1).2
      have hcop := hcop_all e.1 e.2 u v he_lt huv
        (by intro h; exact hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd he_spec.2 hpFuv)
    have hX_modp : X ≡ chooseResidue p [MOD p ^ 2] := by
      have h := hX_mod p (List.mem_cons_of_mem 0 (Finset.mem_toList.mpr hpRN))
      simpa [resFn, modFn, hp.ne_zero] using h
    have hp_ge3 : 3 ≤ p := by
      have := hRN_primes_gt_B p hpRN; omega
    have hsqf_uv := hsqf_all u v huv
    have hDfac1 : (Nat.dist (y u) (y v)).factorization p = 1 := by
      have hFfac : (stripPrimes Pset (Nat.dist (y u) (y v))).factorization p =
          (Nat.dist (y u) (y v)).factorization p := by
        rw [factorization_stripPrimes, if_neg hpP]
      rw [← hFfac]
      have hge := (hp.dvd_iff_one_le_factorization (stripPrimes_pos Pset _).ne').mp hpFuv
      have hle : (stripPrimes Pset (Nat.dist (y u) (y v))).factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hsq : p ^ 2 ∣ stripPrimes Pset (Nat.dist (y u) (y v)) :=
          (hp.pow_dvd_iff_le_factorization (stripPrimes_pos Pset _).ne').mpr hgt
        exact hp.ne_one (Nat.isUnit_iff.mp (hsqf_uv p (by simpa [sq] using hsq)))
      omega
    have hcr_eq : chooseResidue p =
        (let r1 := (p ^ 2 - y u % p ^ 2 + p) % p ^ 2
        let r2 := (p ^ 2 - y u % p ^ 2 + 2 * p) % p ^ 2
        if p ^ 2 ∣ r1 + y v then r2 else r1) := by
      dsimp [chooseResidue]
      rw [dif_pos hpRN]
      change (if p ^ 2 ∣ ((p ^ 2 - y e.1 % p ^ 2 + p) % p ^ 2 + y e.2) then
          (p ^ 2 - y e.1 % p ^ 2 + 2 * p) % p ^ 2 else (p ^ 2 - y e.1 % p ^ 2 + p) % p ^ 2) = _
      rw [he_eq]
    rw [hcr_eq] at hX_modp
    have hp_dvd_dist : p ∣ Nat.dist (y u) (y v) :=
      ((prime_dvd_stripPrimes_iff Pset hp).mp hpFuv).2.1
    obtain ⟨hfu, hfv⟩ := hb_shift_X_exact_fac hp hp_ge3 hX_pos hp_dvd_dist hX_modp
    exact ⟨hfu, hfv, hDfac1⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hpair_props i j hlt hpF
  · rw [Nat.dist_comm] at hpF ⊢
    obtain ⟨h1, h2, h3⟩ := hpair_props j i hgt hpF
    exact ⟨h2, h1, h3⟩

lemma heath_brown_key_lemma (r : ℕ) (hr : 10 ≤ r) :
    let N := 2 ^ r
    let B := N ^ (100 * N)
    ∃ a : Fin N → ℕ,
      StrictMono a ∧
      (∀ i : Fin N, 1 ≤ a i) ∧
      (∀ i j : Fin N, i < j → (a j - a i) ∣ a i ∧ (a j - a i) ∣ a j) ∧
      (∀ i j : Fin N, i < j →
        primeSignature (a j) + primeSignature (a i / (a j - a i)) =
          primeSignature (a i) + primeSignature (a j / (a j - a i))) ∧
      (∀ i : Fin N, a i ≤ 4 ^ (20 * N ^ 2 * B)) := by
  intro N B
  have hN : 1024 ≤ N := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hNpos : 0 < N := by omega
  have hN3_le_B : N ^ 3 ≤ B := Nat.pow_le_pow_right hNpos (by omega)
  have hB2 : 2 ≤ B := by
    calc 2 ≤ 2 ^ 3 := by norm_num
      _ ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ B := hN3_le_B
  obtain ⟨hp_le_max, _, _, hpMax_lt_B, hQ0_le⟩ := hb_pMax_bounds r hr
  obtain ⟨y, hy_le, hy_inj, hy_mod0, hsqf_all, hcop_all, hy_primes_gt_B⟩ := hb_build_y r hr
  let Pset := hbPset r
  let Q0 := hbQ0 r
  let pMax := Nat.nth Nat.Prime (N - 1)
  have hQ0_pos : 0 < Q0 :=
    Finset.prod_pos fun k _ => pow_pos (Nat.prime_nth_prime k).pos N
  have hQ0_cop : ∀ p : ℕ, p.Prime → B < p → Nat.Coprime Q0 p := by
    intro p hp hpB
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd0
    dsimp only [Q0, hbQ0] at hd0
    rw [hp.prime.dvd_finsetProd_iff] at hd0
    rcases hd0 with ⟨idx, hidx, hpidx⟩
    have heq : p = Nat.nth Nat.Prime idx :=
      (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime idx)).mp (hp.dvd_of_dvd_pow hpidx)
    have hle : p ≤ pMax := heq ▸ hp_le_max idx (Finset.mem_range.mp hidx)
    have hlt : 2 * pMax < B := hpMax_lt_B
    omega
  obtain ⟨X, hX_pos, hX_bound, hX_mod0, hA_fac_F⟩ :=
    hb_shift_X y hB2 hQ0_pos hQ0_le hQ0_cop hy_le hy_inj hsqf_all hcop_all hy_primes_gt_B
  have hc_fac : ∀ k j : Fin N,
      (hbC r k).factorization (Nat.nth Nat.Prime j.val) = (idxXor r k j).val := by
    intro k j
    unfold hbC
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (Nat.prime_nth_prime i.val).ne_zero)]
    simp only [Finsupp.finsetSum_apply]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ((Nat.nth Nat.Prime i.val) ^ (idxXor r k i).val).factorization (Nat.nth Nat.Prime j.val) =
        if i = j then (idxXor r k i).val else 0 := by
      intro i _
      rw [(Nat.prime_nth_prime i.val).factorization_pow, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Nat.nth Nat.Prime i.val ≠ Nat.nth Nat.Prime j.val :=
          fun h => hij (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h))
        simp [hij, hne]
    rw [Finset.sum_congr rfl hterm]
    simp
  let A_raw : Fin N → ℕ := fun i => X + y i
  have hA_raw_pos : ∀ i : Fin N, 1 ≤ A_raw i := fun i => by dsimp [A_raw]; omega
  have hA_raw_inj : Function.Injective A_raw := fun i j heq => hy_inj (Nat.add_left_cancel heq)
  have hA_raw_le : ∀ i : Fin N, A_raw i ≤ 4 ^ (20 * N ^ 2 * B) := by
    intro i
    have h2 : 2 ≤ 4 ^ B := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hy_bound : y i ≤ 4 ^ (18 * N ^ 2 * B + 2 * B) := by
      have hexp : 9 * B ≤ 18 * N ^ 2 * B + 2 * B := by
        have h1 : 9 ≤ 18 * N ^ 2 := by nlinarith
        have h2' : 9 * B ≤ 18 * N ^ 2 * B := Nat.mul_le_mul_right B h1
        omega
      exact (hy_le i).trans (Nat.pow_le_pow_right (by norm_num) hexp)
    have hX' : X ≤ 4 ^ (18 * N ^ 2 * B + 2 * B) := hX_bound
    have hsum : A_raw i ≤ 2 * 4 ^ (18 * N ^ 2 * B + 2 * B) := by dsimp [A_raw]; omega
    have hexp2 : 18 * N ^ 2 * B + 3 * B ≤ 20 * N ^ 2 * B := by
      have h1 : 3 ≤ 2 * N ^ 2 := by nlinarith
      have h2' : 3 * B ≤ 2 * N ^ 2 * B := Nat.mul_le_mul_right B h1
      have hadd : 18 * N ^ 2 * B + 2 * N ^ 2 * B = 20 * N ^ 2 * B := by ring
      omega
    calc A_raw i ≤ 2 * 4 ^ (18 * N ^ 2 * B + 2 * B) := hsum
      _ ≤ 4 ^ B * 4 ^ (18 * N ^ 2 * B + 2 * B) := Nat.mul_le_mul_right _ h2
      _ = 4 ^ (18 * N ^ 2 * B + 3 * B) := by
          rw [← pow_add, show B + (18 * N ^ 2 * B + 2 * B) = 18 * N ^ 2 * B + 3 * B by ring]
      _ ≤ 4 ^ (20 * N ^ 2 * B) := Nat.pow_le_pow_right (by norm_num) hexp2
  have hA_fac_P : ∀ (i j : Fin N),
      (A_raw i).factorization (Nat.nth Nat.Prime j.val) = (idxXor r i j).val := by
    intro i j
    set p := Nat.nth Nat.Prime j.val
    have hp : p.Prime := Nat.prime_nth_prime j.val
    have hpN_dvd_Q0 : p ^ N ∣ Q0 :=
      Finset.dvd_prod_of_mem (f := fun k => (Nat.nth Nat.Prime k) ^ N) (Finset.mem_range.mpr j.isLt)
    have hA_mod_pN : A_raw i ≡ hbC r i [MOD p ^ N] := by
      have h1 : X ≡ 0 [MOD Q0] := Nat.modEq_zero_iff_dvd.mpr hX_mod0
      have h2 : y i ≡ hbC r i [MOD Q0] := hy_mod0 i
      have h3 : X + y i ≡ 0 + hbC r i [MOD Q0] := h1.add h2
      simp only [zero_add] at h3
      exact h3.of_dvd hpN_dvd_Q0
    set e := (idxXor r i j).val
    have he_lt : e < N := (idxXor r i j).isLt
    have hc_ne : hbC r i ≠ 0 :=
      (Finset.prod_pos fun u _ => pow_pos (Nat.prime_nth_prime u.val).pos _).ne'
    have hA_ne : A_raw i ≠ 0 := by have := hA_raw_pos i; omega
    have hpe_dvd_c : p ^ e ∣ hbC r i :=
      (hp.pow_dvd_iff_le_factorization hc_ne).mpr (by rw [hc_fac i j])
    have hpe1_not_c : ¬ p ^ (e + 1) ∣ hbC r i := by
      intro hd
      have := (hp.pow_dvd_iff_le_factorization hc_ne).mp hd
      rw [hc_fac i j] at this; omega
    have hpe_dvd_A : p ^ e ∣ A_raw i :=
      (Nat.ModEq.dvd_iff (hA_mod_pN.of_dvd (pow_dvd_pow p he_lt.le)) dvd_rfl).mpr hpe_dvd_c
    have hpe1_not_A : ¬ p ^ (e + 1) ∣ A_raw i := by
      intro hd
      exact hpe1_not_c ((Nat.ModEq.dvd_iff (hA_mod_pN.of_dvd (pow_dvd_pow p he_lt)) dvd_rfl).mp hd)
    have hge := (hp.pow_dvd_iff_le_factorization hA_ne).mp hpe_dvd_A
    have hle : (A_raw i).factorization p ≤ e := by
      by_contra hgt; push Not at hgt
      exact hpe1_not_A ((hp.pow_dvd_iff_le_factorization hA_ne).mpr hgt)
    omega
  set S_img := (Finset.univ : Finset (Fin N)).image A_raw
  have hS_card : S_img.card = N := by
    rw [Finset.card_image_of_injective _ hA_raw_inj]; simp
  let emb := S_img.orderEmbOfFin hS_card
  let a : Fin N → ℕ := fun i => emb i
  have ha_mem : ∀ i : Fin N, ∃ idx : Fin N, A_raw idx = a i := by
    intro i
    have hmem : a i ∈ S_img := Finset.orderEmbOfFin_mem S_img hS_card i
    rcases Finset.mem_image.mp hmem with ⟨idx, _, hidx⟩
    exact ⟨idx, hidx⟩
  refine ⟨a, emb.strictMono, ?_, ?_, ?_, ?_⟩
  · intro i; obtain ⟨idx, hidx⟩ := ha_mem i; rw [← hidx]; exact hA_raw_pos idx
  · intro i j hij
    obtain ⟨u, hu⟩ := ha_mem i
    obtain ⟨v, hv⟩ := ha_mem j
    have hlt : a i < a j := emb.strictMono hij
    have huv : u ≠ v := fun h => hlt.ne (by rw [← hu, ← hv, h])
    have hsym := primeSignature_pair_symmetry huv (lt_of_lt_of_le Nat.zero_lt_one (hA_raw_pos u))
      (by rw [hu, hv]; exact hlt) (hA_fac_P u) (hA_fac_P v) (fun p hp hpP hpd => by
        have hdist : Nat.dist (A_raw u) (A_raw v) = A_raw v - A_raw u :=
          Nat.dist_eq_sub_of_le (by rw [hu, hv]; exact hlt.le)
        rw [← hdist] at hpd ⊢
        exact hA_fac_F u v huv p hp hpP hpd)
    rw [hu, hv] at hsym
    exact ⟨hsym.1, hsym.2.1⟩
  · intro i j hij
    obtain ⟨u, hu⟩ := ha_mem i
    obtain ⟨v, hv⟩ := ha_mem j
    have hlt : a i < a j := emb.strictMono hij
    have huv : u ≠ v := fun h => hlt.ne (by rw [← hu, ← hv, h])
    have hsym := primeSignature_pair_symmetry huv (lt_of_lt_of_le Nat.zero_lt_one (hA_raw_pos u))
      (by rw [hu, hv]; exact hlt) (hA_fac_P u) (hA_fac_P v) (fun p hp hpP hpd => by
        have hdist : Nat.dist (A_raw u) (A_raw v) = A_raw v - A_raw u :=
          Nat.dist_eq_sub_of_le (by rw [hu, hv]; exact hlt.le)
        rw [← hdist] at hpd ⊢
        exact hA_fac_F u v huv p hp hpP hpd)
    rw [hu, hv] at hsym
    exact hsym.2.2
  · intro i; obtain ⟨idx, hidx⟩ := ha_mem i; rw [← hidx]; exact hA_raw_le idx

/-! ### Module 5: Companion Multipliers and Chinese Remainder Construction -/

lemma nat_le_four_pow (n : ℕ) : n ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    omega

lemma eq_of_mul_add_eq {a b c d M : ℕ} (hb : b < M) (hd : d < M)
    (h : a * M + b = c * M + d) : a = c ∧ b = d := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le b) hb
  have hq : (a * M + b) / M = (c * M + d) / M := congrArg (· / M) h
  have hr : (a * M + b) % M = (c * M + d) % M := congrArg (· % M) h
  rw [mul_comm a M, mul_comm c M, Nat.mul_add_div hM, Nat.mul_add_div hM,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd, add_zero, add_zero] at hq
  rw [mul_comm a M, mul_comm c M, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at hr
  exact ⟨hq, hr⟩

lemma primeSignature_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    primeSignature (p ^ k) = ({k} : Multiset ℕ) := by
  unfold primeSignature
  rw [hp.factorization_pow]
  have hsupp : (Finsupp.single p k).support = {p} :=
    Finsupp.support_single p (by omega)
  rw [hsupp]
  simp [Finsupp.single_eq_same]

lemma sum_singleton_multiset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∑ x ∈ s, ({f x} : Multiset ℕ) = s.val.map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, ih, Finset.insert_val_of_notMem hx, Multiset.map_cons]
    rfl

lemma primeSignature_prod_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ)
    (hne : ∀ x ∈ s, f x ≠ 0)
    (hcop : Set.Pairwise (s : Set ι) (fun x y => Nat.Coprime (f x) (f y))) :
    primeSignature (∏ x ∈ s, f x) = ∑ x ∈ s, primeSignature (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [primeSignature_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hfx : f x ≠ 0 := hne x (Finset.mem_insert_self x s)
    have hprod_ne : (∏ y ∈ s, f y) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y hy => hne y (Finset.mem_insert_of_mem hy)
    have hcop_x : Nat.Coprime (f x) (∏ y ∈ s, f y) := by
      refine Nat.coprime_prod_right_iff.mpr fun y hy => ?_
      exact hcop (Finset.mem_insert_self x s) (Finset.mem_insert_of_mem hy)
        (fun h => hx (h ▸ hy))
    rw [primeSignature_mul_of_coprime hfx hprod_ne hcop_x]
    congr 1
    exact ih (fun y hy => hne y (Finset.mem_insert_of_mem hy))
      (hcop.mono (by intro y hy; exact Finset.mem_insert_of_mem hy))

lemma primeSignature_prod_prime_pow {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℕ) (exp : ι → ℕ)
    (hq_prime : ∀ x ∈ s, (q x).Prime)
    (hq_inj : Set.InjOn q s)
    (hexp : ∀ x ∈ s, 1 ≤ exp x) :
    (∏ x ∈ s, (q x) ^ (exp x)) ≠ 0 ∧
    (∀ p : ℕ, p.Prime → (p ∣ ∏ x ∈ s, (q x) ^ (exp x) ↔ ∃ x ∈ s, q x = p)) ∧
    primeSignature (∏ x ∈ s, (q x) ^ (exp x)) = s.val.map exp := by
  have hne : ∀ x ∈ s, (q x) ^ (exp x) ≠ 0 :=
    fun x hx => pow_ne_zero _ (hq_prime x hx).ne_zero
  have hprod_ne : (∏ x ∈ s, (q x) ^ (exp x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  have hdvd : ∀ p : ℕ, p.Prime → (p ∣ ∏ x ∈ s, (q x) ^ (exp x) ↔ ∃ x ∈ s, q x = p) := by
    intro p hp
    rw [hp.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨x, hx, hpx⟩
      have h1 : p ∣ q x := hp.dvd_of_dvd_pow hpx
      exact ⟨x, hx, ((Nat.prime_dvd_prime_iff_eq hp (hq_prime x hx)).mp h1).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, dvd_pow_self (q x) (by have := hexp x hx; omega)⟩
  have hcop : Set.Pairwise (s : Set ι)
      (fun x y => Nat.Coprime ((q x) ^ (exp x)) ((q y) ^ (exp y))) := by
    intro x hx y hy hxy
    have hqne : q x ≠ q y := fun h => hxy (hq_inj hx hy h)
    have hc : Nat.Coprime (q x) (q y) :=
      (Nat.coprime_primes (hq_prime x hx) (hq_prime y hy)).mpr hqne
    exact hc.pow (exp x) (exp y)
  have hsig : primeSignature (∏ x ∈ s, (q x) ^ (exp x)) = s.val.map exp := by
    rw [primeSignature_prod_of_pairwise_coprime s (fun x => (q x) ^ (exp x)) hne hcop]
    have hcongr : ∑ x ∈ s, primeSignature ((q x) ^ (exp x)) = ∑ x ∈ s, ({exp x} : Multiset ℕ) :=
      Finset.sum_congr rfl fun x hx => primeSignature_prime_pow (hq_prime x hx) (hexp x hx)
    rw [hcongr, sum_singleton_multiset]
  exact ⟨hprod_ne, hdvd, hsig⟩

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_dvd {n : ℕ} (hn : n ≠ 0) : rad n ∣ n := by
  unfold rad
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn, Finsupp.prod]
  rw [Nat.support_factorization]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hge : 1 ≤ n.factorization p := by
    have hmem : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
    omega
  exact dvd_pow_self p (by omega)

lemma rad_le {n : ℕ} (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rad_dvd hn)

lemma prime_dvd_rad_iff {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ rad n ↔ p ∣ n := by
  unfold rad
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    rw [heq]
    exact Nat.dvd_of_mem_primeFactors hq
  · intro hpn
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, dvd_rfl⟩

lemma two_pow_ge_linear (r : ℕ) (hr : 25 ≤ r) :
    1000 * (402 * r + 5) ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h402 : 402000 ≤ 2 ^ k :=
      (by norm_num : 402000 ≤ 2 ^ 25).trans (Nat.pow_le_pow_right (by norm_num) hk)
    rw [pow_succ]
    linarith

private lemma exists_companion_multipliers {N B : ℕ} (hN1000 : 1000 ≤ N) (hBpos : 0 < B)
    (a : Fin N → ℕ) (_ha_mono : StrictMono a) (ha_le : ∀ i : Fin N, a i ≤ 4 ^ (20 * N ^ 2 * B)) :
    let lastIdx : Fin N := ⟨N - 1, by omega⟩
    let Z := max (a lastIdx) (10 * N)
    ∃ m : Fin N → ℕ,
      (∀ i : Fin N, m i ≠ 0) ∧
      (∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ m i → Z < p) ∧
      (∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → Nat.Coprime (m i₁) (m i₂)) ∧
      (∀ i : Fin N, primeSignature (m i) = ∑ j ∈ Finset.univ.erase i, primeSignature (a j)) ∧
      (∀ i : Fin N, m i ≤ 4 ^ (2000 * N ^ 5 * B ^ 2)) := by
  intro lastIdx Z
  have hNpos : 0 < N := by omega
  set W := 40 * N ^ 2 * B
  have hWpos : 0 < W := by positivity
  have ha_log_le : ∀ j : Fin N, Nat.log 2 (a j) ≤ W := by
    intro j
    have h1 : a j ≤ 2 ^ W := by
      have h4 : (4 : ℕ) ^ (20 * N ^ 2 * B) = 2 ^ W := by
        have : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [this, ← pow_mul]
        congr 1; dsimp [W]; ring
      exact (ha_le j).trans_eq h4
    calc Nat.log 2 (a j) ≤ Nat.log 2 (2 ^ W) := Nat.log_mono_right h1
      _ = W := Nat.log_pow (by norm_num) W
  have ha_pf_card_le : ∀ j : Fin N, (a j).primeFactors.card ≤ W :=
    fun j => (primeFactors_card_le_log (a j)).trans (ha_log_le j)
  have ha_sum_fac_le : ∀ j : Fin N,
      ∑ p ∈ (a j).primeFactors, (a j).factorization p ≤ W :=
    fun j => (sum_factorization_le_log (a j)).trans (ha_log_le j)
  have hZ2 : 2 ≤ Z := by
    have : 10 * N ≤ Z := le_max_right _ _
    omega
  set K_need := N * N * W
  have hKpos : 1 ≤ K_need := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set H := Z + K_need + 100
  have hHpos : 0 < H := by omega
  set U := 2 * H * (Nat.log 2 H + 10)
  have hUpos : 0 < U := mul_pos (mul_pos (by norm_num) hHpos) (by omega)
  set primePool := (Finset.Ioc Z U).filter Nat.Prime
  have hpool_card : K_need ≤ primePool.card := exists_many_primes_gt Z K_need hZ2 hKpos
  let poolEmb : Fin primePool.card ↪o ℕ := primePool.orderEmbOfFin rfl
  let q : Fin K_need → ℕ := fun idx => poolEmb ⟨idx.val, lt_of_lt_of_le idx.isLt hpool_card⟩
  have hq_inj : Function.Injective q := by
    intro x y hxy
    have hfin : (⟨x.val, lt_of_lt_of_le x.isLt hpool_card⟩ : Fin primePool.card) =
        ⟨y.val, lt_of_lt_of_le y.isLt hpool_card⟩ := poolEmb.injective hxy
    exact Fin.ext (congrArg (Fin.val (n := primePool.card)) hfin)
  have hq_mem : ∀ idx : Fin K_need, q idx ∈ primePool :=
    fun idx => primePool.orderEmbOfFin_mem rfl _
  have hq_prime : ∀ idx : Fin K_need, (q idx).Prime :=
    fun idx => (Finset.mem_filter.mp (hq_mem idx)).2
  have hq_gt_Z : ∀ idx : Fin K_need, Z < q idx :=
    fun idx => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hq_mem idx)).1).1
  have hq_le_U : ∀ idx : Fin K_need, q idx ≤ U :=
    fun idx => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hq_mem idx)).1).2
  have hZ_le : Z ≤ 4 ^ (20 * N ^ 2 * B) := by
    refine max_le (ha_le lastIdx) ?_
    have h1 : 10 * N ≤ 20 * N ^ 2 * B := by
      have hNB : 1 ≤ 2 * N * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 10 * N = 10 * N * 1 := by ring
        _ ≤ 10 * N * (2 * N * B) := Nat.mul_le_mul_left _ hNB
        _ = 20 * N ^ 2 * B := by ring
    exact h1.trans (nat_le_four_pow _)
  have hK_le : K_need + 100 ≤ 4 ^ (20 * N ^ 2 * B) := by
    have hsplit : 4 ^ (20 * N ^ 2 * B) = 4 ^ (10 * N ^ 2 * B) * 4 ^ (10 * N ^ 2 * B) := by
      rw [← pow_add]; congr 1; ring
    have h1 : 10 * N ^ 2 * B ≤ 4 ^ (10 * N ^ 2 * B) := nat_le_four_pow _
    have h2 : 10 * N ^ 2 ≤ 4 ^ (10 * N ^ 2 * B) :=
      (Nat.le_mul_of_pos_right (10 * N ^ 2) hBpos).trans h1
    have hmul : (10 * N ^ 2 * B) * (10 * N ^ 2) ≤ 4 ^ (20 * N ^ 2 * B) := by
      rw [hsplit]
      exact Nat.mul_le_mul h1 h2
    have hdom : K_need + 100 ≤ (10 * N ^ 2 * B) * (10 * N ^ 2) := by
      have hKeq : K_need = 40 * N ^ 4 * B := by dsimp [K_need, W]; ring
      have hrhs : (10 * N ^ 2 * B) * (10 * N ^ 2) = 100 * N ^ 4 * B := by ring
      rw [hKeq, hrhs]
      have h1' : 2 ≤ N ^ 4 * B := by
        have : 2 ≤ N ^ 4 := by
          calc 2 ≤ 2 ^ 4 := by norm_num
            _ ≤ N ^ 4 := Nat.pow_le_pow_left (by omega) 4
        exact this.trans (Nat.le_mul_of_pos_right _ hBpos)
      have h60 : 100 ≤ 60 * (N ^ 4 * B) := by omega
      have hadd : 40 * N ^ 4 * B + 60 * (N ^ 4 * B) = 100 * N ^ 4 * B := by ring
      omega
    exact hdom.trans hmul
  have hH_le : H ≤ 4 ^ (20 * N ^ 2 * B + 1) := by
    dsimp [H]
    rw [pow_succ]
    omega
  have hU_le : U ≤ 4 ^ (41 * N ^ 2 * B) := by
    have hH100 : 100 ≤ H := by omega
    have hlogH : Nat.log 2 H ≤ H :=
      le_of_lt (Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self)
    have hU1 : U ≤ 4 * H ^ 2 := by
      have hfac : Nat.log 2 H + 10 ≤ 2 * H := by omega
      calc U = 2 * H * (Nat.log 2 H + 10) := rfl
        _ ≤ 2 * H * (2 * H) := Nat.mul_le_mul_left (2 * H) hfac
        _ = 4 * H ^ 2 := by ring
    have hU2 : 4 * H ^ 2 ≤ 4 ^ (40 * N ^ 2 * B + 3) := by
      have hsq : H ^ 2 ≤ (4 ^ (20 * N ^ 2 * B + 1)) ^ 2 := Nat.pow_le_pow_left hH_le 2
      calc 4 * H ^ 2 ≤ 4 * (4 ^ (20 * N ^ 2 * B + 1)) ^ 2 := Nat.mul_le_mul_left 4 hsq
        _ = 4 ^ (40 * N ^ 2 * B + 3) := by
          rw [← pow_mul, ← _root_.pow_succ']
          congr 1; ring
    have hexp : 40 * N ^ 2 * B + 3 ≤ 41 * N ^ 2 * B := by
      have h3 : 3 ≤ N ^ 2 * B := by
        have : 3 ≤ N ^ 2 := by nlinarith
        exact this.trans (Nat.le_mul_of_pos_right _ hBpos)
      have hadd : 40 * N ^ 2 * B + N ^ 2 * B = 41 * N ^ 2 * B := by ring
      omega
    exact hU1.trans (hU2.trans (Nat.pow_le_pow_right (by norm_num) hexp))
  let e : ∀ j : Fin N, Fin (a j).primeFactors.card ↪o ℕ :=
    fun j => (a j).primeFactors.orderEmbOfFin rfl
  let idxMap : ∀ (i j : Fin N), Fin (a j).primeFactors.card → Fin K_need :=
    fun i j k => ⟨(i.val * N + j.val) * W + k.val, by
      have hkW : k.val < W := lt_of_lt_of_le k.isLt (ha_pf_card_le j)
      have hij : i.val * N + j.val + 1 ≤ N * N := by
        have hi : i.val + 1 ≤ N := i.isLt
        have hj : j.val + 1 ≤ N := j.isLt
        nlinarith
      calc (i.val * N + j.val) * W + k.val
          < (i.val * N + j.val) * W + W := by omega
        _ = (i.val * N + j.val + 1) * W := by ring
        _ ≤ N * N * W := Nat.mul_le_mul_right W hij⟩
  have hidxMap_inj : ∀ {i₁ i₂ j₁ j₂ : Fin N}
      {k₁ : Fin (a j₁).primeFactors.card} {k₂ : Fin (a j₂).primeFactors.card},
      idxMap i₁ j₁ k₁ = idxMap i₂ j₂ k₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ k₁.val = k₂.val := by
    intro i₁ i₂ j₁ j₂ k₁ k₂ h
    have hv : (i₁.val * N + j₁.val) * W + k₁.val = (i₂.val * N + j₂.val) * W + k₂.val :=
      congrArg Fin.val h
    have hk₁ : k₁.val < W := lt_of_lt_of_le k₁.isLt (ha_pf_card_le j₁)
    have hk₂ : k₂.val < W := lt_of_lt_of_le k₂.isLt (ha_pf_card_le j₂)
    obtain ⟨hij_eq, hk_eq⟩ := eq_of_mul_add_eq hk₁ hk₂ hv
    obtain ⟨hi_eq, hj_eq⟩ := eq_of_mul_add_eq j₁.isLt j₂.isLt hij_eq
    exact ⟨Fin.ext hi_eq, Fin.ext hj_eq, hk_eq⟩
  let blockProd : Fin N → Fin N → ℕ := fun i j =>
    ∏ k : Fin (a j).primeFactors.card,
      (q (idxMap i j k)) ^ ((a j).factorization (e j k))
  have hblock_props : ∀ i j : Fin N,
      blockProd i j ≠ 0 ∧
      (∀ p : ℕ, p.Prime →
        (p ∣ blockProd i j ↔ ∃ k : Fin (a j).primeFactors.card, q (idxMap i j k) = p)) ∧
      primeSignature (blockProd i j) = primeSignature (a j) := by
    intro i j
    have hpp := primeSignature_prod_prime_pow
      (s := (Finset.univ : Finset (Fin (a j).primeFactors.card)))
      (q := fun k => q (idxMap i j k))
      (exp := fun k => (a j).factorization (e j k))
      (fun k _ => hq_prime (idxMap i j k))
      (fun k₁ _ k₂ _ h => by
        have hidx := hq_inj h
        exact Fin.ext (hidxMap_inj hidx).2.2)
      (fun k _ => by
        have hmem : e j k ∈ (a j).primeFactors := (a j).primeFactors.orderEmbOfFin_mem rfl k
        have hmem' : e j k ∈ (a j).factorization.support := by
          rwa [Nat.support_factorization]
        have hne : (a j).factorization (e j k) ≠ 0 := Finsupp.mem_support_iff.mp hmem'
        omega)
    refine ⟨hpp.1, ?_, ?_⟩
    · intro p hp
      rw [hpp.2.1 p hp]
      simp
    · rw [hpp.2.2]
      unfold primeSignature
      rw [Nat.support_factorization]
      have hmap : (Finset.univ : Finset (Fin (a j).primeFactors.card)).val.map
          (fun k => (a j).factorization (e j k)) =
          ((Finset.univ : Finset (Fin (a j).primeFactors.card)).val.map (e j)).map
            (a j).factorization := by
        rw [Multiset.map_map]; rfl
      rw [hmap]
      have heval : (Finset.univ : Finset (Fin (a j).primeFactors.card)).val.map (e j) =
          (a j).primeFactors.val := by
        change (Finset.univ : Finset (Fin (a j).primeFactors.card)).val.map (e j).toEmbedding = _
        rw [← Finset.map_val, Finset.map_orderEmbOfFin_univ]
      rw [heval]
  have hblock_le : ∀ i j : Fin N, blockProd i j ≤ U ^ W := by
    intro i j
    calc blockProd i j
        ≤ ∏ k : Fin (a j).primeFactors.card, U ^ ((a j).factorization (e j k)) := by
          refine Finset.prod_le_prod' fun k _ => Nat.pow_le_pow_left (hq_le_U _) _
      _ = U ^ (∑ k : Fin (a j).primeFactors.card, (a j).factorization (e j k)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = U ^ (∑ p ∈ (a j).primeFactors, (a j).factorization p) := by
          congr 1
          have hfin := Finset.map_orderEmbOfFin_univ (a j).primeFactors rfl
          conv_rhs => rw [← hfin]
          rw [Finset.sum_map]
          rfl
      _ ≤ U ^ W := Nat.pow_le_pow_right hUpos (ha_sum_fac_le j)
  let m : Fin N → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, blockProd i j
  have hm_ne : ∀ i : Fin N, m i ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mpr fun j _ => (hblock_props i j).1
  have hm_prime_dvd : ∀ i : Fin N, ∀ p : ℕ, p.Prime →
      (p ∣ m i ↔ ∃ j ∈ Finset.univ.erase i,
        ∃ k : Fin (a j).primeFactors.card, q (idxMap i j k) = p) := by
    intro i p hp
    dsimp [m]
    rw [hp.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨j, hj, hpd⟩
      obtain ⟨k, hk⟩ := ((hblock_props i j).2.1 p hp).mp hpd
      exact ⟨j, hj, k, hk⟩
    · rintro ⟨j, hj, k, hk⟩
      exact ⟨j, hj, ((hblock_props i j).2.1 p hp).mpr ⟨k, hk⟩⟩
  refine ⟨m, hm_ne, ?_, ?_, ?_, ?_⟩
  · intro i p hp hpm
    obtain ⟨j, _, k, rfl⟩ := (hm_prime_dvd i p hp).mp hpm
    exact hq_gt_Z _
  · intro i₁ i₂ hne
    refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
    obtain ⟨j₁, _, k₁, hk₁⟩ := (hm_prime_dvd i₁ p hp).mp h1
    obtain ⟨j₂, _, k₂, hk₂⟩ := (hm_prime_dvd i₂ p hp).mp h2
    have hidx := hq_inj (hk₁.trans hk₂.symm)
    exact hne (hidxMap_inj hidx).1
  · intro i
    dsimp [m]
    have hcop_blocks : Set.Pairwise ((Finset.univ.erase i : Finset (Fin N)) : Set (Fin N))
        (fun j₁ j₂ => Nat.Coprime (blockProd i j₁) (blockProd i j₂)) := by
      intro j₁ _ j₂ _ hne
      refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
      obtain ⟨k₁, hk₁⟩ := ((hblock_props i j₁).2.1 p hp).mp h1
      obtain ⟨k₂, hk₂⟩ := ((hblock_props i j₂).2.1 p hp).mp h2
      exact hne (hidxMap_inj (hq_inj (hk₁.trans hk₂.symm))).2.1
    rw [primeSignature_prod_of_pairwise_coprime _ _ (fun j _ => (hblock_props i j).1) hcop_blocks]
    exact Finset.sum_congr rfl fun j _ => (hblock_props i j).2.2
  · intro i
    have hcard : (Finset.univ.erase i : Finset (Fin N)).card ≤ N := by
      calc (Finset.univ.erase i : Finset (Fin N)).card
          ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.erase_subset _ _)
        _ = N := Fintype.card_fin N
    calc m i = ∏ j ∈ Finset.univ.erase i, blockProd i j := rfl
      _ ≤ ∏ _j ∈ Finset.univ.erase i, U ^ W :=
          Finset.prod_le_prod' fun j _ => hblock_le i j
      _ = (U ^ W) ^ (Finset.univ.erase i : Finset (Fin N)).card := by rw [Finset.prod_const]
      _ ≤ (U ^ W) ^ N := Nat.pow_le_pow_right (pow_pos hUpos W) hcard
      _ = U ^ (W * N) := by rw [← pow_mul]
      _ ≤ (4 ^ (41 * N ^ 2 * B)) ^ (W * N) := Nat.pow_le_pow_left hU_le _
      _ = 4 ^ (41 * N ^ 2 * B * (W * N)) := by rw [← pow_mul]
      _ ≤ 4 ^ (2000 * N ^ 5 * B ^ 2) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hEq : 41 * N ^ 2 * B * (W * N) = 1640 * (N ^ 5 * B ^ 2) := by
            dsimp [W]; ring
          have hRhs : 2000 * N ^ 5 * B ^ 2 = 2000 * (N ^ 5 * B ^ 2) := by ring
          rw [hEq, hRhs]
          exact Nat.mul_le_mul_right _ (by norm_num)

/-! ### Module 6: CRT System, Final Assembly, and Infinitude of Consecutive Prime Signatures -/

private lemma exists_crt_system {N B : ℕ} (hN1000 : 1000 ≤ N) (hBpos : 0 < B)
    (a : Fin N → ℕ) (ha_mono : StrictMono a) (ha_pos : ∀ i : Fin N, 1 ≤ a i)
    (ha_le : ∀ i : Fin N, a i ≤ 4 ^ (20 * N ^ 2 * B))
    (m : Fin N → ℕ) (hm_ne : ∀ i : Fin N, m i ≠ 0)
    (hm_prime_gt_Z : ∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ m i →
      max (a ⟨N - 1, by omega⟩) (10 * N) < p)
    (hm_coprime : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → Nat.Coprime (m i₁) (m i₂))
    (hm_le : ∀ i : Fin N, m i ≤ 4 ^ (2000 * N ^ 5 * B ^ 2)) :
    ∃ P' n0 : ℕ, ∃ A C : Fin N → ℕ,
      1 ≤ P' ∧
      P' ≤ 4 ^ (5000 * N ^ 6 * B ^ 2) ∧
      (∀ p : ℕ, p.Prime → p ≤ 10 * N → p ∣ P') ∧
      (∀ i : Fin N, a i * m i * A i = P') ∧
      (∀ i : Fin N, a i * m i * C i = n0 + a i) ∧
      (∀ i : Fin N, 0 < A i) ∧
      (∀ i : Fin N, A i ≤ P') ∧
      (∀ i : Fin N, C i ≤ 2 * P') ∧
      (∀ i : Fin N, ∀ p : ℕ, p.Prime → (p ∣ A i ↔ p ∣ P')) ∧
      (∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ P' → ¬ p ∣ C i) ∧
      (∀ i : Fin N, Nat.Coprime (a i) (m i)) := by
  have hNpos : 0 < N := by omega
  have ha_ne : ∀ i : Fin N, a i ≠ 0 := fun i => by have := ha_pos i; omega
  have ha_gt0 : ∀ i : Fin N, 0 < a i := fun i => ha_pos i
  have hm_pos : ∀ i : Fin N, 0 < m i := fun i => Nat.pos_of_ne_zero (hm_ne i)
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  have ha_le_last : ∀ i : Fin N, a i ≤ a lastIdx :=
    fun i => ha_mono.monotone (by show i.val ≤ N - 1; omega)
  let Z := max (a lastIdx) (10 * N)
  let prodA := ∏ j : Fin N, a j
  have hprodA_ne : prodA ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => ha_ne j
  let F_A := ∏ p ∈ prodA.primeFactors,
    p ^ ((Finset.univ.sup fun j : Fin N => (a j).factorization p) + 1)
  have hFA_pos : 0 < F_A :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  let M' := primorial (10 * N) * F_A
  have hM'_pos : 0 < M' := mul_pos (primorial_pos _) hFA_pos
  have hM'_ne : M' ≠ 0 := hM'_pos.ne'
  let P' := M' * ∏ i : Fin N, (m i * rad (m i))
  have hP'_pos : 0 < P' :=
    mul_pos hM'_pos (Finset.prod_pos fun i _ => mul_pos (hm_pos i) (rad_pos (m i)))
  have hP'_ne : P' ≠ 0 := hP'_pos.ne'
  have hM'_prime_le_Z : ∀ p : ℕ, p.Prime → p ∣ M' → p ≤ Z := by
    intro p hp hpM
    rcases hp.dvd_mul.mp hpM with hp_prim | hp_FA
    · unfold primorial at hp_prim
      rw [hp.prime.dvd_finsetProd_iff] at hp_prim
      obtain ⟨q', hq', hpq'⟩ := hp_prim
      have hq'_mem := Finset.mem_filter.mp hq'
      have heq : p = q' := (Nat.prime_dvd_prime_iff_eq hp hq'_mem.2).mp hpq'
      have hle : q' ≤ 10 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq'_mem.1)
      have h10 : 10 * N ≤ Z := le_max_right _ _
      omega
    · dsimp only [F_A] at hp_FA
      rw [hp.prime.dvd_finsetProd_iff] at hp_FA
      obtain ⟨q', hq', hpq'⟩ := hp_FA
      have hq'_prime : q'.Prime := Nat.prime_of_mem_primeFactors hq'
      have heq : p = q' := (Nat.prime_dvd_prime_iff_eq hp hq'_prime).mp (hp.dvd_of_dvd_pow hpq')
      rw [heq]
      have hqdvd : q' ∣ prodA := Nat.dvd_of_mem_primeFactors hq'
      dsimp only [prodA] at hqdvd
      rw [hq'_prime.prime.dvd_finsetProd_iff] at hqdvd
      obtain ⟨j, _, hqj⟩ := hqdvd
      have hqle : q' ≤ a j := Nat.le_of_dvd (ha_gt0 j) hqj
      have hlast : a j ≤ Z := (ha_le_last j).trans (le_max_left _ _)
      omega
  have ha_pow_dvd_M' : ∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ M' →
      p ^ ((a i).factorization p + 1) ∣ M' := by
    intro i p hp hpM
    by_cases hpa : p ∣ a i
    · have hp_mem : p ∈ prodA.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hprodA_ne⟩
        exact hpa.trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i))
      have hsup : (a i).factorization p ≤ Finset.univ.sup (fun j : Fin N => (a j).factorization p) :=
        Finset.le_sup (f := fun j : Fin N => (a j).factorization p) (Finset.mem_univ i)
      have h1 : p ^ ((a i).factorization p + 1) ∣
          p ^ ((Finset.univ.sup fun j : Fin N => (a j).factorization p) + 1) :=
        Nat.pow_dvd_pow p (by omega)
      have h2 : p ^ ((Finset.univ.sup fun j : Fin N => (a j).factorization p) + 1) ∣ F_A :=
        Finset.dvd_prod_of_mem _ hp_mem
      exact h1.trans (h2.trans (dvd_mul_left F_A _))
    · have hzero : (a i).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
      rw [hzero, zero_add, pow_one]
      exact hpM
  have ha_dvd_M' : ∀ i : Fin N, a i ∣ M' := by
    intro i
    refine (Nat.factorization_le_iff_dvd (ha_ne i) hM'_ne).mp fun p => ?_
    by_cases hpa : p ∣ a i
    · by_cases hp : p.Prime
      · have hp_mem : p ∈ prodA.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hpa.trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)),
            hprodA_ne⟩
        have h1 : p ^ ((a i).factorization p + 1) ∣ F_A :=
          (Nat.pow_dvd_pow p (Nat.succ_le_succ
            (Finset.le_sup (f := fun j : Fin N => (a j).factorization p) (Finset.mem_univ i)))).trans
            (Finset.dvd_prod_of_mem _ hp_mem)
        have h2 : p ^ ((a i).factorization p + 1) ∣ M' := h1.trans (dvd_mul_left F_A _)
        have h3 := (hp.pow_dvd_iff_le_factorization hM'_ne).mp h2
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime (a i) hp]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; omega
  have ha_coprime_m : ∀ i j : Fin N, Nat.Coprime (a i) (m j) := by
    intro i j
    refine Nat.coprime_of_dvd fun p hp hpa hpm => ?_
    have hle : p ≤ Z :=
      (Nat.le_of_dvd (ha_gt0 i) hpa).trans ((ha_le_last i).trans (le_max_left _ _))
    have hgt : Z < p := hm_prime_gt_Z j p hp hpm
    omega
  have hM'_coprime_mrad : ∀ i : Fin N, Nat.Coprime M' (m i * rad (m i)) := by
    intro i
    refine Nat.coprime_of_dvd fun p hp hpM hpmr => ?_
    have hle : p ≤ Z := hM'_prime_le_Z p hp hpM
    have hpm : p ∣ m i := by
      rcases hp.dvd_mul.mp hpmr with h | h
      · exact h
      · exact (prime_dvd_rad_iff (hm_ne i) hp).mp h
    have hgt : Z < p := hm_prime_gt_Z i p hp hpm
    omega
  have hmrad_coprime : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ →
      Nat.Coprime (m i₁ * rad (m i₁)) (m i₂ * rad (m i₂)) := by
    intro i₁ i₂ hne
    refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
    have hp1 : p ∣ m i₁ := by
      rcases hp.dvd_mul.mp h1 with h | h
      · exact h
      · exact (prime_dvd_rad_iff (hm_ne i₁) hp).mp h
    have hp2 : p ∣ m i₂ := by
      rcases hp.dvd_mul.mp h2 with h | h
      · exact h
      · exact (prime_dvd_rad_iff (hm_ne i₂) hp).mp h
    exact (Nat.Prime.not_dvd_one hp) ((hm_coprime i₁ i₂ hne).gcd_eq_one ▸ Nat.dvd_gcd hp1 hp2)
  have hFA_le : F_A ≤ prodA ^ 2 := by
    have h1 : F_A ≤ ∏ p ∈ prodA.primeFactors, p ^ (2 * prodA.factorization p) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      refine Nat.pow_le_pow_right hp_pos ?_
      have hfac_eq : prodA.factorization p = ∑ j : Fin N, (a j).factorization p := by
        dsimp [prodA]
        rw [Nat.factorization_prod (fun j _ => ha_ne j), Finsupp.finsetSum_apply]
      have hsup_le : Finset.univ.sup (fun j : Fin N => (a j).factorization p) ≤
          ∑ j : Fin N, (a j).factorization p :=
        Finset.sup_le fun j _ =>
          Finset.single_le_sum (f := fun u : Fin N => (a u).factorization p)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hpos_fac : 1 ≤ prodA.factorization p := by
        have hmem : p ∈ prodA.factorization.support := by rwa [Nat.support_factorization]
        have hne : prodA.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
        omega
      omega
    have h2 : (∏ p ∈ prodA.primeFactors, p ^ (2 * prodA.factorization p)) = prodA ^ 2 := by
      have hpow : ∀ p ∈ prodA.primeFactors, p ^ (2 * prodA.factorization p) =
          (p ^ (prodA.factorization p)) ^ 2 := fun p _ => by rw [mul_comm, pow_mul]
      calc (∏ p ∈ prodA.primeFactors, p ^ (2 * prodA.factorization p))
          = ∏ p ∈ prodA.primeFactors, (p ^ (prodA.factorization p)) ^ 2 := Finset.prod_congr rfl hpow
        _ = (∏ p ∈ prodA.primeFactors, p ^ prodA.factorization p) ^ 2 := Finset.prod_pow _ _ _
        _ = prodA ^ 2 := congrArg (· ^ 2) (by
            simpa only [Finsupp.prod, Nat.support_factorization] using
              Nat.prod_factorization_pow_eq_self hprodA_ne)
    exact h1.trans_eq h2
  have hM'_le : M' ≤ 4 ^ (100 * N ^ 6 * B ^ 2) := by
    have hprim : primorial (10 * N) ≤ 4 ^ (10 * N) := primorial_le_four_pow (10 * N)
    have hprodA_le : prodA ≤ 4 ^ (20 * N ^ 3 * B) := by
      calc prodA = ∏ j : Fin N, a j := rfl
        _ ≤ ∏ _j : Fin N, 4 ^ (20 * N ^ 2 * B) := Finset.prod_le_prod' fun j _ => ha_le j
        _ = (4 ^ (20 * N ^ 2 * B)) ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = 4 ^ (20 * N ^ 3 * B) := by rw [← pow_mul]; congr 1; ring
    have hFA_le4 : F_A ≤ 4 ^ (40 * N ^ 3 * B) := by
      calc F_A ≤ prodA ^ 2 := hFA_le
        _ ≤ (4 ^ (20 * N ^ 3 * B)) ^ 2 := Nat.pow_le_pow_left hprodA_le 2
        _ = 4 ^ (40 * N ^ 3 * B) := by rw [← pow_mul]; congr 1; ring
    calc M' = primorial (10 * N) * F_A := rfl
      _ ≤ 4 ^ (10 * N) * 4 ^ (40 * N ^ 3 * B) := Nat.mul_le_mul hprim hFA_le4
      _ = 4 ^ (10 * N + 40 * N ^ 3 * B) := by rw [← pow_add]
      _ ≤ 4 ^ (100 * N ^ 6 * B ^ 2) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hN5 : 1 ≤ N ^ 5 * B ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
          have h1 : 10 * N ≤ 10 * (N ^ 6 * B ^ 2) := by
            calc 10 * N = 10 * N * 1 := by ring
              _ ≤ 10 * N * (N ^ 5 * B ^ 2) := Nat.mul_le_mul_left _ hN5
              _ = 10 * (N ^ 6 * B ^ 2) := by ring
          have h2 : 40 * N ^ 3 * B ≤ 40 * (N ^ 6 * B ^ 2) := by
            have hN3B : 1 ≤ N ^ 3 * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
            calc 40 * N ^ 3 * B = (40 * N ^ 3 * B) * 1 := by ring
              _ ≤ (40 * N ^ 3 * B) * (N ^ 3 * B) := Nat.mul_le_mul_left _ hN3B
              _ = 40 * (N ^ 6 * B ^ 2) := by ring
          have h3 : 100 * N ^ 6 * B ^ 2 = 100 * (N ^ 6 * B ^ 2) := by ring
          omega
  have hP'_le : P' ≤ 4 ^ (5000 * N ^ 6 * B ^ 2) := by
    have hprod_mrad : (∏ i : Fin N, (m i * rad (m i))) ≤ 4 ^ (4000 * N ^ 6 * B ^ 2) := by
      calc ∏ i : Fin N, (m i * rad (m i))
          ≤ ∏ i : Fin N, (m i * m i) :=
            Finset.prod_le_prod' fun i _ => Nat.mul_le_mul_left _ (rad_le (hm_ne i))
        _ ≤ ∏ _i : Fin N, (4 ^ (2000 * N ^ 5 * B ^ 2) * 4 ^ (2000 * N ^ 5 * B ^ 2)) :=
            Finset.prod_le_prod' fun i _ => Nat.mul_le_mul (hm_le i) (hm_le i)
        _ = (4 ^ (4000 * N ^ 5 * B ^ 2)) ^ N := by
            have h4 : 4 ^ (2000 * N ^ 5 * B ^ 2) * 4 ^ (2000 * N ^ 5 * B ^ 2) =
                4 ^ (4000 * N ^ 5 * B ^ 2) := by rw [← pow_add]; congr 1; ring
            simp only [h4, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = 4 ^ (4000 * N ^ 6 * B ^ 2) := by rw [← pow_mul]; congr 1; ring
    calc P' = M' * ∏ i : Fin N, (m i * rad (m i)) := rfl
      _ ≤ 4 ^ (100 * N ^ 6 * B ^ 2) * 4 ^ (4000 * N ^ 6 * B ^ 2) :=
          Nat.mul_le_mul hM'_le hprod_mrad
      _ = 4 ^ (4100 * N ^ 6 * B ^ 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ 4 ^ (5000 * N ^ 6 * B ^ 2) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h1 : 4100 * N ^ 6 * B ^ 2 = 4100 * (N ^ 6 * B ^ 2) := by ring
          have h2 : 5000 * N ^ 6 * B ^ 2 = 5000 * (N ^ 6 * B ^ 2) := by ring
          rw [h1, h2]
          exact Nat.mul_le_mul_right _ (by norm_num)
  let modFn : Option (Fin N) → ℕ
    | none => M'
    | some i => m i * rad (m i)
  let resFn : Option (Fin N) → ℕ
    | none => 0
    | some i => (m i * rad (m i) - a i % (m i * rad (m i)) + m i) % (m i * rad (m i))
  have hmod_ne : ∀ x ∈ (Finset.univ : Finset (Option (Fin N))), modFn x ≠ 0 := by
    intro x _
    cases x with
    | none => exact hM'_ne
    | some i => exact (mul_pos (hm_pos i) (rad_pos (m i))).ne'
  have hmod_cop : Set.Pairwise ((Finset.univ : Finset (Option (Fin N))) : Set (Option (Fin N)))
      (Function.onFun Nat.Coprime modFn) := by
    intro x _ y _ hxy
    cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some j => exact hM'_coprime_mrad j
    | some i =>
      cases y with
      | none => exact (hM'_coprime_mrad i).symm
      | some j =>
        exact hmrad_coprime i j (fun h => hxy (congrArg some h))
  have hprod_mod : (∏ x ∈ (Finset.univ : Finset (Option (Fin N))), modFn x) = P' := by
    rw [Fintype.prod_option]
  let n0_sub := Nat.chineseRemainderOfFinset resFn modFn Finset.univ hmod_ne hmod_cop
  set n0 : ℕ := n0_sub.val
  have hn0_lt : n0 < P' := by
    have := Nat.chineseRemainderOfFinset_lt_prod resFn modFn hmod_ne hmod_cop
    rwa [hprod_mod] at this
  have hn0_M' : M' ∣ n0 := by
    have hmod := n0_sub.prop none (Finset.mem_univ none)
    dsimp [resFn, modFn] at hmod
    exact Nat.modEq_zero_iff_dvd.mp hmod
  have hn0_cong : ∀ i : Fin N, n0 + a i ≡ m i [MOD m i * rad (m i)] := by
    intro i
    set D := m i * rad (m i)
    have hDpos : 0 < D := mul_pos (hm_pos i) (rad_pos (m i))
    have hmod : n0 ≡ (D - a i % D + m i) % D [MOD D] :=
      n0_sub.prop (some i) (Finset.mem_univ (some i))
    have h1 : (D - a i % D + m i) % D ≡ D - a i % D + m i [MOD D] := Nat.mod_modEq _ D
    have h2 : a i ≡ a i % D [MOD D] := (Nat.mod_modEq (a i) D).symm
    have h3 : n0 + a i ≡ (D - a i % D + m i) + a i % D [MOD D] :=
      (hmod.trans h1).add h2
    have hlt : a i % D < D := Nat.mod_lt _ hDpos
    have h4 : (D - a i % D + m i) + a i % D = D + m i := by omega
    rw [h4] at h3
    have h5 : D + m i ≡ m i [MOD D] := by
      change (D + m i) % D = m i % D
      rw [Nat.add_mod_left]
    exact h3.trans h5
  have ham_dvd_P' : ∀ i : Fin N, a i * m i ∣ P' := by
    intro i
    have h1 : a i ∣ M' := ha_dvd_M' i
    have h2 : m i ∣ ∏ j : Fin N, (m j * rad (m j)) :=
      (dvd_mul_right (m i) (rad (m i))).trans
        (Finset.dvd_prod_of_mem (fun j => m j * rad (m j)) (Finset.mem_univ i))
    exact mul_dvd_mul h1 h2
  have ham_dvd_n0_add : ∀ i : Fin N, a i * m i ∣ n0 + a i := by
    intro i
    have ha_div : a i ∣ n0 + a i := dvd_add ((ha_dvd_M' i).trans hn0_M') dvd_rfl
    have hm_div : m i ∣ n0 + a i := by
      have hcong := hn0_cong i
      have hdiv_iff : m i ∣ n0 + a i ↔ m i ∣ m i :=
        Nat.ModEq.dvd_iff (hcong.of_dvd (dvd_mul_right (m i) (rad (m i)))) dvd_rfl
      exact hdiv_iff.mpr dvd_rfl
    exact (ha_coprime_m i i).mul_dvd_of_dvd_of_dvd ha_div hm_div
  let A : Fin N → ℕ := fun i => P' / (a i * m i)
  let C : Fin N → ℕ := fun i => (n0 + a i) / (a i * m i)
  have hA_mul : ∀ i : Fin N, a i * m i * A i = P' :=
    fun i => Nat.mul_div_cancel' (ham_dvd_P' i)
  have hC_mul : ∀ i : Fin N, a i * m i * C i = n0 + a i :=
    fun i => Nat.mul_div_cancel' (ham_dvd_n0_add i)
  have hA_pos : ∀ i : Fin N, 0 < A i := by
    intro i
    by_contra h
    have hzero : A i = 0 := by omega
    have := hA_mul i
    rw [hzero, mul_zero] at this
    exact hP'_ne this.symm
  have hP'_small : ∀ p : ℕ, p.Prime → p ≤ 10 * N → p ∣ P' := by
    intro p hp hp10
    have hmem : p ∈ (Finset.range (10 * N + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have h1 : p ∣ primorial (10 * N) := Finset.dvd_prod_of_mem _ hmem
    exact h1.trans ((dvd_mul_right _ F_A).trans (dvd_mul_right M' _))
  have hA_iff : ∀ i : Fin N, ∀ p : ℕ, p.Prime → (p ∣ A i ↔ p ∣ P') := by
    intro i p hp
    constructor
    · intro hpA
      exact hpA.trans ⟨a i * m i, by rw [mul_comm, hA_mul i]⟩
    · intro hpP
      have hfac_sum : P'.factorization p = (a i * m i).factorization p + (A i).factorization p := by
        rw [← hA_mul i, Nat.factorization_mul (mul_ne_zero (ha_ne i) (hm_ne i)) (hA_pos i).ne',
          Finsupp.add_apply]
      suffices hlt : (a i * m i).factorization p < P'.factorization p by
        have hpos_fac : 1 ≤ (A i).factorization p := by omega
        exact (hp.dvd_iff_one_le_factorization (hA_pos i).ne').mpr hpos_fac
      rcases hp.dvd_mul.mp hpP with hpM | hp_mprod
      · have hleZ : p ≤ Z := hM'_prime_le_Z p hp hpM
        have hnot_m : ¬ p ∣ m i := fun h => absurd (hm_prime_gt_Z i p hp h) (not_lt.mpr hleZ)
        have hfac_am : (a i * m i).factorization p = (a i).factorization p := by
          rw [Nat.factorization_mul (ha_ne i) (hm_ne i), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnot_m, add_zero]
        rw [hfac_am]
        have hpow : p ^ ((a i).factorization p + 1) ∣ P' :=
          (ha_pow_dvd_M' i p hp hpM).trans (dvd_mul_right M' _)
        have hle := (hp.pow_dvd_iff_le_factorization hP'_ne).mp hpow
        omega
      · rw [hp.prime.dvd_finsetProd_iff] at hp_mprod
        obtain ⟨j, _, hpmr⟩ := hp_mprod
        have hpmj : p ∣ m j := by
          rcases hp.dvd_mul.mp hpmr with h | h
          · exact h
          · exact (prime_dvd_rad_iff (hm_ne j) hp).mp h
        have hgtZ : Z < p := hm_prime_gt_Z j p hp hpmj
        have hnot_a : ¬ p ∣ a i := fun h => by
          have : p ≤ Z := (Nat.le_of_dvd (ha_gt0 i) h).trans ((ha_le_last i).trans (le_max_left _ _))
          omega
        by_cases hji : j = i
        · subst hji
          have hfac_am : (a j * m j).factorization p = (m j).factorization p := by
            rw [Nat.factorization_mul (ha_ne j) (hm_ne j), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hnot_a, zero_add]
          rw [hfac_am]
          have hrad_dvd : p ∣ rad (m j) := (prime_dvd_rad_iff (hm_ne j) hp).mpr hpmj
          have h1 : 1 ≤ (rad (m j)).factorization p :=
            (hp.dvd_iff_one_le_factorization (rad_pos (m j)).ne').mp hrad_dvd
          have h2 : (m j * rad (m j)).factorization p =
              (m j).factorization p + (rad (m j)).factorization p := by
            rw [Nat.factorization_mul (hm_ne j) (rad_pos (m j)).ne', Finsupp.add_apply]
          have hdvd_P' : m j * rad (m j) ∣ P' :=
            (Finset.dvd_prod_of_mem (fun u => m u * rad (m u)) (Finset.mem_univ j)).trans
              (dvd_mul_left _ M')
          have h3 : (m j * rad (m j)).factorization p ≤ P'.factorization p :=
            (Nat.factorization_le_iff_dvd (mul_ne_zero (hm_ne j) (rad_pos (m j)).ne') hP'_ne).mpr
              hdvd_P' p
          omega
        · have hnot_mi : ¬ p ∣ m i := fun hpmi =>
            (Nat.Prime.not_dvd_one hp)
              ((hm_coprime j i hji).gcd_eq_one ▸ Nat.dvd_gcd hpmj hpmi)
          have hfac_am : (a i * m i).factorization p = 0 := by
            rw [Nat.factorization_mul (ha_ne i) (hm_ne i), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hnot_a,
              Nat.factorization_eq_zero_of_not_dvd hnot_mi]
          rw [hfac_am]
          have h1 : 1 ≤ P'.factorization p :=
            (hp.dvd_iff_one_le_factorization hP'_ne).mp hpP
          omega
  have hC_not_dvd : ∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ P' → ¬ p ∣ C i := by
    intro i p hp hpP hpC
    rcases hp.dvd_mul.mp hpP with hpM | hp_mprod
    · have hpow_n0 : p ^ ((a i).factorization p + 1) ∣ n0 :=
        (ha_pow_dvd_M' i p hp hpM).trans hn0_M'
      have hpow_a : p ^ ((a i).factorization p) ∣ a i := Nat.ordProj_dvd (a i) p
      have hpow_sum : p ^ ((a i).factorization p + 1) ∣ n0 + a i := by
        rw [← hC_mul i, pow_succ]
        have h1 : p ^ ((a i).factorization p) * p ∣ a i * C i := mul_dvd_mul hpow_a hpC
        exact h1.trans ⟨m i, by ring⟩
      have hpow_ai : p ^ ((a i).factorization p + 1) ∣ a i :=
        (Nat.dvd_add_right hpow_n0).mp hpow_sum
      have hle := (hp.pow_dvd_iff_le_factorization (ha_ne i)).mp hpow_ai
      omega
    · rw [hp.prime.dvd_finsetProd_iff] at hp_mprod
      obtain ⟨j, _, hpmr⟩ := hp_mprod
      have hpmj : p ∣ m j := by
        rcases hp.dvd_mul.mp hpmr with h | h
        · exact h
        · exact (prime_dvd_rad_iff (hm_ne j) hp).mp h
      by_cases hji : j = i
      · subst hji
        have hcong := hn0_cong j
        have heq_mul : n0 + a j = m j * (a j * C j) := by rw [← hC_mul j]; ring
        rw [heq_mul] at hcong
        have hcancel : a j * C j ≡ 1 [MOD rad (m j)] := by
          have h1 : m j * (a j * C j) ≡ m j * 1 [MOD m j * rad (m j)] := by
            simpa only [mul_one] using hcong
          exact Nat.ModEq.mul_left_cancel' (hm_ne j) h1
        have hrad_dvd : p ∣ rad (m j) := (prime_dvd_rad_iff (hm_ne j) hp).mpr hpmj
        have hmodp : a j * C j ≡ 1 [MOD p] := hcancel.of_dvd hrad_dvd
        have hzero : p ∣ a j * C j := dvd_mul_of_dvd_right hpC (a j)
        have hmod0 : a j * C j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hzero
        have h01 : 0 ≡ 1 [MOD p] := hmod0.symm.trans hmodp
        have hdvd1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp h01.symm
        exact hp.not_dvd_one hdvd1
      · have hp_ni : p ∣ n0 + a i := by
          rw [← hC_mul i]
          exact dvd_mul_of_dvd_right hpC (a i * m i)
        have hp_nj : p ∣ n0 + a j := by
          have hcong := (hn0_cong j).of_dvd (hpmj.trans (dvd_mul_right (m j) (rad (m j))))
          exact (Nat.ModEq.dvd_iff hcong dvd_rfl).mpr hpmj
        have hp_dist : p ∣ Nat.dist (a i) (a j) := by
          have h1 : p ∣ Nat.dist (n0 + a i) (n0 + a j) := by
            rcases le_total (a i) (a j) with hle | hle
            · rw [Nat.dist_eq_sub_of_le (Nat.add_le_add_left hle n0)]
              have : n0 + a j - (n0 + a i) = a j - a i := by omega
              rw [this]
              have : p ∣ (n0 + a i) + (a j - a i) := by
                have heq : (n0 + a i) + (a j - a i) = n0 + a j := by omega
                rwa [heq]
              exact (Nat.dvd_add_right hp_ni).mp this
            · rw [Nat.dist_eq_sub_of_le_right (Nat.add_le_add_left hle n0)]
              have : n0 + a i - (n0 + a j) = a i - a j := by omega
              rw [this]
              have : p ∣ (n0 + a j) + (a i - a j) := by
                have heq : (n0 + a j) + (a i - a j) = n0 + a i := by omega
                rwa [heq]
              exact (Nat.dvd_add_right hp_nj).mp this
          simpa [Nat.dist_add_add_left] using h1
        have hne_a : a i ≠ a j := fun h => hji (ha_mono.injective h).symm
        have hdist_pos : 0 < Nat.dist (a i) (a j) := Nat.dist_pos_of_ne hne_a
        have hdist_le_Z : Nat.dist (a i) (a j) ≤ Z := by
          have hle_max : Nat.dist (a i) (a j) ≤ max (a i) (a j) := by
            rcases le_total (a i) (a j) with hle | hle
            · rw [Nat.dist_eq_sub_of_le hle, max_eq_right hle]; omega
            · rw [Nat.dist_eq_sub_of_le_right hle, max_eq_left hle]; omega
          exact hle_max.trans (max_le ((ha_le_last i).trans (le_max_left _ _))
            ((ha_le_last j).trans (le_max_left _ _)))
        have hp_le : p ≤ Z := (Nat.le_of_dvd hdist_pos hp_dist).trans hdist_le_Z
        have hgtZ : Z < p := hm_prime_gt_Z j p hp hpmj
        omega
  refine ⟨P', n0, A, C, hP'_pos, hP'_le, hP'_small, hA_mul, hC_mul, hA_pos,
    fun u => Nat.div_le_self _ _, ?_, hA_iff, hC_not_dvd, fun u => ha_coprime_m u u⟩
  intro u
  calc C u ≤ n0 + a u := Nat.div_le_self _ _
    _ ≤ P' + P' := Nat.add_le_add hn0_lt.le
        (Nat.le_of_dvd hP'_pos ((ha_dvd_M' u).trans (dvd_mul_right M' _)))
    _ = 2 * P' := by ring

private lemma exists_pair_S0_bound (L₀ r N B P' : ℕ)
    (hr25 : 25 ≤ r) (hrL : L₀ + 25 ≤ r) (hN_eq : N = 2 ^ r) (hB_eq : B = N ^ (100 * N))
    (hN1000 : 1000 ≤ N) (hBpos : 0 < B) (hP'_pos : 0 < P')
    (hP'_le : P' ≤ 4 ^ (5000 * N ^ 6 * B ^ 2)) :
    sumInvPrimesCoprime P' (10 * N * P') ≤ (N : ℝ) ^ 2 / 1000 ∧
      (2 * L₀ + 100 : ℝ) + 1 ≤ (N : ℝ) ^ 2 / 1000 := by
  have hNpos : 0 < N := by omega
  set Y₀ := 10 * N * P'
  have hY₀4 : 4 ≤ Y₀ :=
    (by omega : 4 ≤ 10 * N).trans (Nat.le_mul_of_pos_right (10 * N) hP'_pos)
  have hY₀_le : Y₀ ≤ 2 ^ (12000 * N ^ 6 * B ^ 2) := by
    have h10 : 10 * N ≤ 4 ^ (1000 * N ^ 6 * B ^ 2) := by
      have h1 : 10 * N ≤ 1000 * N ^ 6 * B ^ 2 := by
        have hNB : 1 ≤ 100 * N ^ 5 * B ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc 10 * N = 10 * N * 1 := by ring
          _ ≤ 10 * N * (100 * N ^ 5 * B ^ 2) := Nat.mul_le_mul_left _ hNB
          _ = 1000 * N ^ 6 * B ^ 2 := by ring
      exact h1.trans (nat_le_four_pow _)
    calc Y₀ = 10 * N * P' := rfl
      _ ≤ 4 ^ (1000 * N ^ 6 * B ^ 2) * 4 ^ (5000 * N ^ 6 * B ^ 2) :=
          Nat.mul_le_mul h10 hP'_le
      _ = 4 ^ (6000 * N ^ 6 * B ^ 2) := by
          rw [← pow_add, show 1000 * N ^ 6 * B ^ 2 + 5000 * N ^ 6 * B ^ 2 = 6000 * N ^ 6 * B ^ 2 by ring]
      _ = 2 ^ (12000 * N ^ 6 * B ^ 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
            show 2 * (6000 * N ^ 6 * B ^ 2) = 12000 * N ^ 6 * B ^ 2 by ring]
  have hlogY₀_le : Nat.log 2 Y₀ + 1 ≤ N ^ (201 * N) := by
    have h1 : Nat.log 2 Y₀ ≤ 12000 * N ^ 6 * B ^ 2 := by
      calc Nat.log 2 Y₀ ≤ Nat.log 2 (2 ^ (12000 * N ^ 6 * B ^ 2)) := Nat.log_mono_right hY₀_le
        _ = 12000 * N ^ 6 * B ^ 2 := Nat.log_pow (by norm_num) _
    have h2 : 12000 * N ^ 6 + 1 ≤ N ^ 8 := by
      have hN2 : 12001 ≤ N ^ 2 := by nlinarith
      have hN6 : 1 ≤ N ^ 6 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 12000 * N ^ 6 + 1 ≤ 12000 * N ^ 6 + N ^ 6 := by omega
        _ = 12001 * N ^ 6 := by ring
        _ ≤ N ^ 2 * N ^ 6 := Nat.mul_le_mul_right (N ^ 6) hN2
        _ = N ^ 8 := by ring
    have hB2_eq : B ^ 2 = N ^ (200 * N) := by
      rw [hB_eq, ← pow_mul, show 100 * N * 2 = 200 * N by ring]
    have h3 : 12000 * N ^ 6 * B ^ 2 + 1 ≤ (12000 * N ^ 6 + 1) * B ^ 2 := by
      have hB2_ge1 : 1 ≤ B ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 12000 * N ^ 6 * B ^ 2 + 1 ≤ 12000 * N ^ 6 * B ^ 2 + B ^ 2 := by omega
        _ = (12000 * N ^ 6 + 1) * B ^ 2 := by ring
    calc Nat.log 2 Y₀ + 1 ≤ 12000 * N ^ 6 * B ^ 2 + 1 := by omega
      _ ≤ (12000 * N ^ 6 + 1) * B ^ 2 := h3
      _ ≤ N ^ 8 * N ^ (200 * N) := by rw [hB2_eq]; exact Nat.mul_le_mul_right _ h2
      _ = N ^ (200 * N + 8) := by rw [← pow_add, show 8 + 200 * N = 200 * N + 8 by ring]
      _ ≤ N ^ (201 * N) := Nat.pow_le_pow_right hNpos (by omega)
  have hlinN : (1000 : ℝ) * (402 * (r : ℝ) + 5) ≤ (N : ℝ) := by
    have hnat : 1000 * (402 * r + 5) ≤ N := hN_eq ▸ two_pow_ge_linear r hr25
    exact_mod_cast hnat
  refine ⟨?_, ?_⟩
  · have hsub_sum : sumInvPrimesCoprime P' Y₀ ≤
        ∑ p ∈ (Finset.Icc 1 Y₀).filter Nat.Prime, (1 : ℝ) / p := by
      unfold sumInvPrimesCoprime
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1⟩
    have hsum_le := sum_inv_primes_le Y₀ hY₀4
    have hlog_mono : Real.log ((Nat.log 2 Y₀ + 1 : ℕ) : ℝ) ≤
        Real.log ((N ^ (201 * N) : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_le.mpr hlogY₀_le)
    have hlog_pow : Real.log ((N ^ (201 * N) : ℕ) : ℝ) = (201 * N : ℝ) * Real.log (N : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
    have hlog2_le : Real.log 2 ≤ 1 := by
      have hlt := Real.log_two_lt_d9
      linarith
    have hlogN_le : Real.log (N : ℝ) ≤ (r : ℝ) := by
      rw [hN_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      nlinarith
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hcomb : 2 * ((201 * N : ℝ) * Real.log (N : ℝ)) + 5 ≤
        (N : ℝ) * (402 * (r : ℝ) + 5) := by
      have h1 : (5 : ℝ) ≤ (N : ℝ) * 5 := by nlinarith
      nlinarith
    nlinarith
  · have h1 : (2 * L₀ + 101 : ℝ) ≤ 402 * (r : ℝ) + 5 := by
      have hLr : (L₀ : ℝ) + 25 ≤ (r : ℝ) := by exact_mod_cast hrL
      have hr25R : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr25
      linarith
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    nlinarith

private lemma exists_pair_large_card_aux (L₀ r N B : ℕ)
    (hr25 : 25 ≤ r) (hrL : L₀ + 25 ≤ r)
    (hN_eq : N = 2 ^ r) (hB_eq : B = N ^ (100 * N))
    (hN1000 : 1000 ≤ N) (hBpos : 0 < B)
    (a : Fin N → ℕ)
    (ha_mono : StrictMono a)
    (ha_pos : ∀ i : Fin N, 1 ≤ a i)
    (ha_dvd : ∀ i j : Fin N, i < j → (a j - a i) ∣ a i ∧ (a j - a i) ∣ a j)
    (ha_sig : ∀ i j : Fin N, i < j →
      primeSignature (a j) + primeSignature (a i / (a j - a i)) =
        primeSignature (a i) + primeSignature (a j / (a j - a i)))
    (ha_le : ∀ i : Fin N, a i ≤ 4 ^ (20 * N ^ 2 * B)) :
    ∃ k : ℕ, 1 ≤ k ∧ primeSignature k = primeSignature (k + 1) ∧
      L₀ ≤ (primeSignature k).card := by
  have hN100 : 100 ≤ N := by omega
  obtain ⟨m, hm_ne, hm_prime_gt_Z, hm_coprime, hm_sig, hm_le⟩ :=
    exists_companion_multipliers hN1000 hBpos a ha_mono ha_le
  have hm_pos : ∀ i : Fin N, 0 < m i := fun i => Nat.pos_of_ne_zero (hm_ne i)
  obtain ⟨P', n0, A, C, hP'_pos, hP'_le, hP'_small, hA_mul, hC_mul, hA_pos,
    hA_le, hC_le, hA_iff, hC_not_dvd, ha_coprime_m⟩ :=
    exists_crt_system hN1000 hBpos a ha_mono ha_pos ha_le m hm_ne hm_prime_gt_Z hm_coprime hm_le
  have hP'_ne : P' ≠ 0 := by omega
  set Y₀ := 10 * N * P'
  obtain ⟨hS0_le, hgap⟩ :=
    exists_pair_S0_bound L₀ r N B P' hr25 hrL hN_eq hB_eq hN1000 hBpos hP'_pos hP'_le
  obtain ⟨Y, hY_ge, hS_lo_target, hS_hi⟩ :=
    exists_Y_in_window P' Y₀ hP'_ne (2 * L₀ + 100 : ℝ) ((N : ℝ) ^ 2 / 1000) hS0_le hgap
  have hS_lo_1 : 1 ≤ sumInvPrimesCoprime P' Y := by
    have hL0 : (0 : ℝ) ≤ (L₀ : ℝ) := Nat.cast_nonneg L₀
    linarith only [hS_lo_target, hL0]
  obtain ⟨t, ht_mem, i, j, hij, hsqi, hsqj, hcard_eq, hcard_ge⟩ :=
    exists_good_t_and_pair A C hN100 hP'_pos hY_ge hP'_small hA_iff hC_not_dvd hA_le hC_le
      (fun u t' ht' => by
        have ht1 : 1 ≤ t' := (Finset.mem_Icc.mp ht').1
        have hAu : 1 ≤ A u := hA_pos u
        nlinarith)
      hS_lo_1 hS_hi
  set d := a j - a i
  have hai_lt_aj : a i < a j := ha_mono hij
  have hd_pos : 0 < d := by omega
  have hd_dvd_ai : d ∣ a i := (ha_dvd i j hij).1
  have hd_dvd_aj : d ∣ a j := (ha_dvd i j hij).2
  set ui := A i * t + C i
  set uj := A j * t + C j
  have hui_pos : 0 < ui :=
    Nat.add_pos_left (Nat.mul_pos (hA_pos i) (Finset.mem_Icc.mp ht_mem).1) (C i)
  have huj_pos : 0 < uj :=
    Nat.add_pos_left (Nat.mul_pos (hA_pos j) (Finset.mem_Icc.mp ht_mem).1) (C j)
  have hni_eq : n0 + t * P' + a i = a i * m i * ui := by
    dsimp [ui]
    calc n0 + t * P' + a i = (n0 + a i) + P' * t := by ring
      _ = a i * m i * C i + (a i * m i * A i) * t := by rw [hC_mul i, hA_mul i]
      _ = a i * m i * (A i * t + C i) := by ring
  have hnj_eq : n0 + t * P' + a j = a j * m j * uj := by
    dsimp [uj]
    calc n0 + t * P' + a j = (n0 + a j) + P' * t := by ring
      _ = a j * m j * C j + (a j * m j * A j) * t := by rw [hC_mul j, hA_mul j]
      _ = a j * m j * (A j * t + C j) := by ring
  set k := (a i / d) * m i * ui
  have hk_eq_div : k * d = n0 + t * P' + a i := by
    dsimp [k]
    calc (a i / d) * m i * ui * d = (a i / d * d) * m i * ui := by ring
      _ = a i * m i * ui := by rw [Nat.div_mul_cancel hd_dvd_ai]
      _ = n0 + t * P' + a i := hni_eq.symm
  have hk1_eq : k + 1 = (a j / d) * m j * uj := by
    have hmul : (k + 1) * d = ((a j / d) * m j * uj) * d := by
      calc (k + 1) * d = k * d + d := by ring
        _ = (n0 + t * P' + a i) + (a j - a i) := by rw [hk_eq_div]
        _ = n0 + t * P' + a j := by omega
        _ = a j * m j * uj := hnj_eq
        _ = (a j / d * d) * m j * uj := by rw [Nat.div_mul_cancel hd_dvd_aj]
        _ = ((a j / d) * m j * uj) * d := by ring
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  have haid_pos : 0 < a i / d := Nat.div_pos (Nat.le_of_dvd (ha_pos i) hd_dvd_ai) hd_pos
  have hajd_pos : 0 < a j / d := Nat.div_pos (Nat.le_of_dvd (ha_pos j) hd_dvd_aj) hd_pos
  have hk_pos : 1 ≤ k := mul_pos (mul_pos haid_pos (hm_pos i)) hui_pos
  have hP'_cop_u : ∀ u : Fin N, Nat.Coprime P' (A u * t + C u) := by
    intro u
    refine Nat.coprime_of_dvd fun p hp hpP hpu => ?_
    have hpA : p ∣ A u := (hA_iff u p hp).mpr hpP
    have hpC : p ∣ C u := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA t)).mp hpu
    exact hC_not_dvd u p hp hpP hpC
  have hcop_div_m : ∀ u : Fin N, d ∣ a u → Nat.Coprime (a u / d) (m u) := by
    intro u hdu
    exact (ha_coprime_m u).coprime_dvd_left (Nat.div_dvd_of_dvd hdu)
  have hcop_am_u : ∀ u : Fin N, d ∣ a u → Nat.Coprime ((a u / d) * m u) (A u * t + C u) := by
    intro u hdu
    have ham_dvd : a u * m u ∣ P' := ⟨A u, (hA_mul u).symm⟩
    have hdvdP : (a u / d) * m u ∣ P' :=
      (mul_dvd_mul_right (Nat.div_dvd_of_dvd hdu) (m u)).trans ham_dvd
    exact (hP'_cop_u u).coprime_dvd_left hdvdP
  have hsig_k : primeSignature k =
      primeSignature (a i / d) + primeSignature (m i) + primeSignature ui := by
    dsimp [k]
    rw [primeSignature_mul_of_coprime (mul_ne_zero haid_pos.ne' (hm_ne i)) hui_pos.ne'
      (hcop_am_u i hd_dvd_ai)]
    rw [primeSignature_mul_of_coprime haid_pos.ne' (hm_ne i) (hcop_div_m i hd_dvd_ai)]
  have hsig_k1 : primeSignature (k + 1) =
      primeSignature (a j / d) + primeSignature (m j) + primeSignature uj := by
    rw [hk1_eq]
    rw [primeSignature_mul_of_coprime (mul_ne_zero hajd_pos.ne' (hm_ne j)) huj_pos.ne'
      (hcop_am_u j hd_dvd_aj)]
    rw [primeSignature_mul_of_coprime hajd_pos.ne' (hm_ne j) (hcop_div_m j hd_dvd_aj)]
  have hsig_u : primeSignature ui = primeSignature uj := by
    rw [primeSignature_of_squarefree hsqi, primeSignature_of_squarefree hsqj, hcard_eq]
  have hsig_am : primeSignature (a i / d) + primeSignature (m i) =
      primeSignature (a j / d) + primeSignature (m j) := by
    have hsum_i : primeSignature (a i) + primeSignature (m i) =
        ∑ u : Fin N, primeSignature (a u) := by
      rw [hm_sig i]
      exact Finset.add_sum_erase Finset.univ (fun u : Fin N => primeSignature (a u)) (Finset.mem_univ i)
    have hsum_j : primeSignature (a j) + primeSignature (m j) =
        ∑ u : Fin N, primeSignature (a u) := by
      rw [hm_sig j]
      exact Finset.add_sum_erase Finset.univ (fun u : Fin N => primeSignature (a u)) (Finset.mem_univ j)
    have hbase : primeSignature (a j) + primeSignature (a i / d) =
        primeSignature (a i) + primeSignature (a j / d) := ha_sig i j hij
    apply add_left_cancel (a := primeSignature (a i) + primeSignature (a j))
    calc primeSignature (a i) + primeSignature (a j) +
            (primeSignature (a i / d) + primeSignature (m i))
        = (primeSignature (a i) + primeSignature (m i)) +
            (primeSignature (a j) + primeSignature (a i / d)) := by ac_rfl
      _ = (∑ u : Fin N, primeSignature (a u)) +
            (primeSignature (a i) + primeSignature (a j / d)) := by rw [hsum_i, hbase]
      _ = (primeSignature (a j) + primeSignature (m j)) +
            (primeSignature (a i) + primeSignature (a j / d)) := by rw [← hsum_j]
      _ = primeSignature (a i) + primeSignature (a j) +
            (primeSignature (a j / d) + primeSignature (m j)) := by ac_rfl
  have hsig_eq : primeSignature k = primeSignature (k + 1) := by
    rw [hsig_k, hsig_k1, hsig_am, hsig_u]
  have hcard_L0 : L₀ ≤ (primeSignature k).card := by
    have hS100 : (100 : ℝ) ≤ sumInvPrimesCoprime P' Y := by
      have hL0 : (0 : ℝ) ≤ (L₀ : ℝ) := Nat.cast_nonneg L₀
      linarith only [hS_lo_target, hL0]
    have h3sqrt : 3 * Real.sqrt (sumInvPrimesCoprime P' Y) ≤ sumInvPrimesCoprime P' Y / 2 := by
      have hsq : Real.sqrt (sumInvPrimesCoprime P' Y) ^ 2 = sumInvPrimesCoprime P' Y :=
        Real.sq_sqrt (by linarith only [hS100])
      have hnn : 0 ≤ Real.sqrt (sumInvPrimesCoprime P' Y) := Real.sqrt_nonneg _
      nlinarith only [hS100, hsq, hnn]
    have hL0_le_R : (L₀ : ℝ) ≤ (ui.primeFactors.card : ℝ) := by
      linarith only [hS_lo_target, h3sqrt, hcard_ge]
    have hL0_le_ui : L₀ ≤ ui.primeFactors.card := by exact_mod_cast hL0_le_R
    have hui_le_k : ui.primeFactors.card ≤ (primeSignature k).card := by
      rw [hsig_k, Multiset.card_add, Multiset.card_add, primeSignature_card ui]
      exact Nat.le_add_left _ _
    exact hL0_le_ui.trans hui_le_k
  exact ⟨k, hk_pos, hsig_eq, hcard_L0⟩

lemma exists_pair_large_card (L₀ : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ primeSignature k = primeSignature (k + 1) ∧
      L₀ ≤ (primeSignature k).card := by
  let r := max 25 (L₀ + 25)
  have hr25 : 25 ≤ r := le_max_left 25 (L₀ + 25)
  have hr10 : 10 ≤ r := by omega
  have hrL : L₀ + 25 ≤ r := le_max_right 25 (L₀ + 25)
  let N := 2 ^ r
  let B := N ^ (100 * N)
  have hN1000 : 1000 ≤ N :=
    (by norm_num : 1000 ≤ 2 ^ 25).trans (Nat.pow_le_pow_right (by norm_num) hr25)
  have hNpos : 0 < N := by omega
  have hB_ge : N ^ 3 ≤ B := Nat.pow_le_pow_right hNpos (by omega)
  have hBpos : 0 < B := lt_of_lt_of_le (pow_pos hNpos 3) hB_ge
  obtain ⟨a, ha_mono, ha_pos, ha_dvd, ha_sig, ha_le⟩ := heath_brown_key_lemma r hr10
  exact exists_pair_large_card_aux L₀ r N B hr25 hrL rfl rfl hN1000 hBpos
    a ha_mono ha_pos ha_dvd ha_sig ha_le

theorem main_infinite :
    {s : Multiset ℕ | ∃ k : ℕ, 1 ≤ k ∧ primeSignature k = s ∧ primeSignature (k + 1) = s}.Infinite := by
  intro hfin
  let S_fin : Finset (Multiset ℕ) := hfin.toFinset
  let L₀ : ℕ := S_fin.sup Multiset.card + 1
  obtain ⟨k, hk1, hsig_eq, hcard⟩ := exists_pair_large_card L₀
  have hmem : primeSignature k ∈ S_fin := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨k, hk1, rfl, hsig_eq.symm⟩
  have hle : (primeSignature k).card ≤ S_fin.sup Multiset.card :=
    Finset.le_sup (f := Multiset.card) hmem
  omega

end OEA085929

theorem OMA.solution : type_of% @OMA.S_oeis_a085929.main :=
  OEA085929.main_infinite
