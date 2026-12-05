import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1

/-!
# Below the bottom of the long run

This is H1 of R1.H1.R1: every half 2^e·o + 1 for 1 ≤ e ≤ s + 29 is in S, with o odd. The bottom
prime 2o + 1 must have its odd half fed too, and that half is w = ordCompl₂(o + 1).

* Exceptional (proved here): 2o + 1 lies in the budget set B of R2 (`exceptional_parents`).
  Two seeds never share it: the lower one would be the odd half of a link of the higher one's
  chain while dividing 2^a + 1 (`half_support`). So there are at most |B| of them.
* Otherwise w is clean: squarefree, with large primes of S that do not divide 2^a + 1.
  H1: w = 1, so 2o + 1 is a Mersenne prime. H2: w is prime, so the chain continues.
  H3: w is composite, a fork.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1

/-- The bottom 2o + 1 is a Mersenne prime: o + 1 is a power of two. -/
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
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1)).card ≤ K

/-- The odd part of o + 1 is a prime: the chain goes on below the bottom. -/
def H2 : Prop :=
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
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          (ordCompl[2] (o+1)).Prime ∧ (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1))).card ≤ K

/-- The odd part of o + 1 is composite and squarefree: a clean fork below the bottom. -/
def H3 : Prop :=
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
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1))).card ≤ K

theorem bottom_half (o : ℕ) : ordCompl[2] (1 + (2^1*o+1)) = ordCompl[2] (o+1) := by
  have shift : 1 + (2^1*o+1) = 2^1*(o+1) := by ring
  rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  obtain ⟨M₃, K₃, hK₃⟩ := h3 c hc hpow
  let M := max M₁ (max M₂ M₃)
  let Z := max c M
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨M, budget + (K₁ + (K₂ + K₃)), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  specialize hK₃ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          (ordCompl[2] (o+1)).Prime ∧ (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1))
  let A₃ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₃) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₃ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1))
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  change A₃.card ≤ K₃ at hK₃
  have pc : c ≤ Z := le_max_left ..
  have l1 : M₁ ≤ M := le_max_left ..
  have l2 : M₂ ≤ M := (le_max_left M₂ M₃).trans (le_max_right ..)
  have l3 : M₃ ≤ M := (le_max_right M₂ M₃).trans (le_max_right ..)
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
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          ∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ⊆ X ∪ (A₁ ∪ (A₂ ∪ A₃)) := by
    intro q qh
    obtain ⟨qs, qf, s, o, oodd, qo, hs, mlt, six, run⟩ := Finset.mem_filter.mp qh
    have mem (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ s+29) : 2^e*o+1 ∈ S := by
      rcases hi.eq_or_lt with rfl | lt
      · exact qo ▸ qs
      · exact run e lo (by omega)
    have rs := mem 1 le_rfl (by omega)
    have half : d (2^1*o+1) = ordCompl[2] (o+1) := bottom_half o
    by_cases rb : 2^1*o+1 ∈ B
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨qs, qf.trans Fdvd, ?_, 2^1*o+1, rb, s+28, ?_, ?_⟩
      · have : 2^s*o < q := by
          rw [qo]
          have : 2^s*o ≤ 2^(s+29)*o :=
            Nat.mul_le_mul_right o (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        have : Z ≤ max 29 (max c M) := le_max_right ..
        omega
      · rw [qo, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
      · intro j j1 ji
        rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
        exact mem _ (by omega) (by omega)
    apply Finset.mem_union_right
    have sep := separate _ rs
    rw [half] at sep
    obtain ⟨sf, supp⟩ := half_support (h := ordCompl[2] (o+1)) (seed := 2^a+1) hc.pos.ne'
      (by positivity) (Nat.ordCompl_pos 2 (by omega)).ne' prime sep
      (fun p ph => ⟨pc, hclean _ rs rb p (half.symm ▸ ph)⟩)
    have mm (Mi : ℕ) (h : Mi ≤ M) : max 29 (max c Mi) < 2^s*o :=
      lt_of_le_of_lt (max_le_max_left 29 (max_le_max_left c h)) mlt
    have cl (Mi : ℕ) (h : Mi ≤ M) : ∀ p ∈ (ordCompl[2] (o+1)).primeFactors,
        max c Mi < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 := fun p ph =>
      ⟨lt_of_le_of_lt (max_le_max_left c h) (supp p ph).1, (supp p ph).2⟩
    by_cases w1 : ordCompl[2] (o+1) = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs,
        mm M₁ l1, six, run, w1⟩)
    apply Finset.mem_union_right
    by_cases wp : (ordCompl[2] (o+1)).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs,
        mm M₂ l2, six, run, wp, cl M₂ l2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs,
        mm M₃ l3, six, run, w1, wp, sf, cl M₃ l3⟩)
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁
      ((Finset.card_union_le ..).trans (Nat.add_le_add hK₂ hK₃))))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1
