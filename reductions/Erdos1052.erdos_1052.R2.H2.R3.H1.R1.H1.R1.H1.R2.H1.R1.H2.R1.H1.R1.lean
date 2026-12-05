import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1

/-!
# The longer run keeps descending through every power of two

This is H1 of R1: the bottom half m + 1 is itself a prime of S. Write m = 2^s·o with o odd.
Since t = v₂(a) ≥ 28, s ≥ t - 27. The halves 2^e·o + 1 for e = s, …, s+29 are in S
(e = s is m + 1, and e = s+29 is q). The odd part of 1 + (2^(e+1)·o + 1) is 2^e·o + 1,
so follow the halves down to e = 1.

* Long run (H1): every half down to e = 1 is in S, a second-kind chain of length ≥ t + 2.
* Clean fork (H2): the first half missing from S (some k < s) is squarefree, and its primes
  are large primes of S that do not divide 2^a + 1.
* Exceptional (proved here): the parent of the first missing half lies in the budget set B
  of the parent reduction R2. Two seeds never share an element of B: the lower seed q would
  be the odd half of the next link of the higher seed's chain, and q ∣ 2^a + 1 would then be
  counted twice in the balance. So there are at most |B| of them.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

/-- The run descends through all powers of two in the coefficient. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          ∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S)).card ≤ K

/-- The first half missing from S is a clean squarefree fork. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k < s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          ∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)).card ≤ K

theorem odd_half {i y : ℕ} (h : Odd (2^i*y+1)) :
    ordCompl[2] (1 + (2^(i+1)*y+1)) = 2^i*y+1 := by
  have shift : 1 + (2^(i+1)*y+1) = 2^1*(2^i*y+1) := by ring
  rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
  right
  intro hd
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)

theorem fermat_dvd_pow {a : ℕ} (ha : a ≠ 0) : 2^(2^a.factorization 2)+1 ∣ 2^a+1 := by
  have e := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hodd : Odd (ordCompl[2] a) := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_ordCompl Nat.prime_two ha
    omega)
  have h := hodd.nat_add_dvd_pow_add_pow (2^(2^a.factorization 2)) 1
  rwa [one_pow, ← pow_mul, e] at h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  let Z := max c M
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨M, budget + (K₁ + K₂), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          ∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k < s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          ∀ p ∈ (2^k*o+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have pc : c ≤ Z := le_max_left ..
  have z2 : max c M₂ ≤ Z := max_le pc ((le_max_right M₁ M₂).trans (le_max_right ..))
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_left M₁ M₂))
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_right M₁ M₂))
  have prime (q) (h : q ∈ S) := (hp q h).1
  have odd (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  let d := fun r : ℕ => ordCompl[2] (1+r)
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  have ledger := odd_balance_eq (by omega : 0 < a) hc (fun p h => ⟨prime p h, odd p h⟩) bal
  change (2^a+1)*core*(∏ r ∈ S, d r) = c * ∏ p ∈ S, p at ledger
  have div : (∏ r ∈ S, d r) ∣ c * ∏ p ∈ S, p := ledger ▸ dvd_mul_left _ _
  have pos (r : ℕ) (_ : r ∈ S) : d r ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)).ne'
  have separate (w : ℕ) (hw : w ∈ S) : (2^a+1) * d w ∣ c * ∏ p ∈ S, p := by
    rw [← ledger, mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d hw).trans (dvd_mul_left _ _))
  have Fdvd : F ∣ 2^a+1 := fermat_dvd_pow (by omega)
  obtain ⟨B, hB, hclean⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  let rel := fun (q r : ℕ) => ∃ i : ℕ, q = 2^i*(r-1)+1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ i → 2^j*(r-1)+1 ∈ S
  let X := S.filter (fun q => q ∣ 2^a+1 ∧ Z < q ∧ ∃ r ∈ B, rel q r)
  -- two seeds never share an exceptional parent
  have lower (x y r i j : ℕ) (hx : x ∈ X) (hxi : x = 2^i*(r-1)+1)
      (hyj : ∀ l : ℕ, 1 ≤ l → l ≤ j → 2^l*(r-1)+1 ∈ S) (lt : i < j) : False := by
    obtain ⟨xs, xd, xz, -⟩ := Finset.mem_filter.mp hx
    have ws := hyj (i+1) (by omega) (by omega)
    have xo : Odd (2^i*(r-1)+1) := hxi ▸ (prime x xs).odd_of_ne_two (odd x xs)
    have hdw : d (2^(i+1)*(r-1)+1) = x := (odd_half xo).trans hxi.symm
    have sep := separate _ ws
    rw [hdw] at sep
    have big : ∀ p ∈ x.primeFactors, c ≤ Z ∧ Z < p := by
      intro p hp'
      rw [(prime x xs).primeFactors, Finset.mem_singleton] at hp'
      exact ⟨pc, hp' ▸ xz⟩
    have := (half_support (seed := 2^a+1) (h := x) hc.pos.ne' (by positivity)
      (prime x xs).ne_zero prime sep big).2 x
      (Nat.mem_primeFactors.mpr ⟨prime x xs, dvd_refl _, (prime x xs).ne_zero⟩)
    exact this.2.2 xd
  have hX : X.card ≤ B.card := by
    apply Finset.card_le_card_of_forall_subsingleton rel
    · intro q hq
      obtain ⟨-, -, -, r, rB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨r, rB, hr⟩
    · intro r _ x hx y hy
      obtain ⟨hxX, i, hxi, hxc⟩ := hx
      obtain ⟨hyX, j, hyj, hyc⟩ := hy
      rcases lt_trichotomy i j with h | h | h
      · exact (lower x y r i j hxX hxi hyc h).elim
      · rw [hxi, hyj, h]
      · exact (lower y x r j i hyX hyj hxc h).elim
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          (m+1).Prime ∧ max c M < m+1 ∧ m+1 ∈ S ∧ ¬ (m+1) ∣ 2^a+1) ⊆ X ∪ (A₁ ∪ A₂) := by
    intro q qh
    obtain ⟨qs, qf, m, qm, hdv, hlt, chain, six, -, -, ms, -⟩ := Finset.mem_filter.mp qh
    have m0 : m ≠ 0 := by omega
    set s := m.factorization 2 with hs_def
    set o := ordCompl[2] m with ho_def
    have hmo : 2^s * o = m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have oodd : Odd o := Nat.odd_iff.mpr (by
      have := Nat.not_dvd_ordCompl Nat.prime_two m0
      omega)
    have hs : t - 27 ≤ s := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two m0).mp hdv
    have six' : ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o := by
      intro l hl
      have hlm := six l hl
      rw [← hmo] at hlm
      have cop : Nat.Coprime l (2^s) := by
        apply Nat.Coprime.pow_right
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact cop.dvd_of_dvd_mul_left hlm
    have qo : q = 2^(s+29)*o+1 := by rw [qm, ← hmo]; ring
    have mem0 (e : ℕ) (lo : s < e) (hi : e ≤ s+29) : 2^e*o+1 ∈ S := by
      rcases hi.eq_or_lt with rfl | hlt'
      · exact qo ▸ qs
      · have h := chain (e - s - 1) (by omega)
        have ee : 2^(e-s-1+1)*m+1 = 2^e*o+1 := by
          rw [← hmo, ← mul_assoc, ← pow_add]
          congr 3
          omega
        exact ee ▸ h
    have mem (e : ℕ) (lo : s ≤ e) (hi : e ≤ s+29) : 2^e*o+1 ∈ S := by
      rcases lo.eq_or_lt with h | lt
      · rw [← h, hmo]; exact ms
      · exact mem0 e lt hi
    have mlt : max 29 (max c M) < 2^s*o := hmo ▸ hlt
    let A := (Finset.Icc 1 (s-1)).filter (fun e => 2^e*o+1 ∉ S)
    by_cases hA : A.Nonempty
    · let k := A.max' hA
      have km := Finset.mem_filter.mp (Finset.max'_mem A hA)
      have k1 : 1 ≤ k := (Finset.mem_Icc.mp km.1).1
      have ks : k < s := by have := (Finset.mem_Icc.mp km.1).2; omega
      have above (e : ℕ) (lo : k < e) (hi : e ≤ s+29) : 2^e*o+1 ∈ S := by
        by_cases es : e ≤ s-1
        · by_contra miss
          have em : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, es⟩, miss⟩
          exact (not_le_of_gt lo) (Finset.le_max' A e em)
        · exact mem e (by omega) hi
      have rs := above (k+1) (by omega) (by omega)
      have kodd : Odd (2^k*o+1) := by
        apply Even.add_one
        exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right o
      have half : d (2^(k+1)*o+1) = 2^k*o+1 := odd_half kodd
      by_cases rb : 2^(k+1)*o+1 ∈ B
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨qs, qf.trans Fdvd, ?_, 2^(k+1)*o+1, rb, s+28-k, ?_, ?_⟩
        · have : m < q := by
            rw [qm]
            have := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^29)
            omega
          have : Z ≤ max 29 (max c M) := le_max_right ..
          omega
        · rw [qo, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
          congr 3
          omega
        · intro j j1 ji
          rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
          exact above _ (by omega) (by omega)
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        have sep := separate _ rs
        rw [half] at sep
        obtain ⟨sf, supp⟩ := half_support (h := 2^k*o+1) (seed := 2^a+1) hc.pos.ne'
          (by positivity) (by omega) prime sep
          (fun p ph => ⟨pc, hclean _ rs rb p (half.symm ▸ ph)⟩)
        have np : ¬ (2^k*o+1).Prime := by
          intro pr
          exact km.2 (supp _ (Nat.mem_primeFactors.mpr ⟨pr, dvd_refl _, by omega⟩)).2.1
        exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt mlt, six',
          k1, ks, above, np, sf, fun p ph => ⟨z2.trans_lt (supp p ph).1, (supp p ph).2⟩⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs, m1.trans_lt mlt, six', ?_⟩
      intro e e1 he
      by_cases es : e ≤ s-1
      · by_contra miss
        exact hA ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨e1, es⟩, miss⟩⟩
      · exact mem e (by omega) (by omega)
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
