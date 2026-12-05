import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# The composite fork below the bottom: one more generation of halves

This is H3 of the parent: the run reaches its bottom 2o + 1, and the odd half
w = ordCompl₂(o + 1) of the bottom is composite and squarefree, with large primes of S.
Each prime p of w is fed only by the bottom 2o + 1, since v_p(c·∏S) = 1. Go one generation
lower, to the odd halves ordCompl₂(1 + p).

* Exceptional (proved here): some prime of w lies in the budget set B of R2
  (`exceptional_parents`). Two seeds never share such a p. By `demand_budget`, p would force
  the same bottom r, and two seeds above the same r is impossible: the lower seed would be the
  odd half of a link of the higher seed's chain while dividing 2^a + 1 (`half_support`).
  So there are at most |B| of them.
* Otherwise every prime of w has a clean half: squarefree, with large primes of S that do not
  divide 2^a + 1. H1: all of these halves are prime. H2: some half is not prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-- Every prime of the bottom's half has a prime clean half. -/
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
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (ordCompl[2] (o+1)).primeFactors, (ordCompl[2] (1+p)).Prime)).card ≤ K

/-- Some prime of the bottom's half has a clean half that is not prime. -/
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
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (ordCompl[2] (o+1)).primeFactors, (ordCompl[2] (1+p)).Prime)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have pc : c ≤ Z := le_max_left ..
  have l1 : M₁ ≤ M := le_max_left ..
  have l2 : M₂ ≤ M := le_max_right ..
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
  let chainUp := fun (q r : ℕ) => ∃ i : ℕ, q = 2^i*(r-1)+1 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ i → 2^j*(r-1)+1 ∈ S
  let rel := fun (q p : ℕ) => p.Prime ∧ Z < p ∧ ∃ r ∈ S, p ∣ d r ∧ chainUp q r
  let X := S.filter (fun q => q ∣ 2^a+1 ∧ Z < q ∧ ∃ p ∈ B, rel q p)
  have lower (x r i j : ℕ) (xs : x ∈ S) (xd : x ∣ 2^a+1) (xz : Z < x) (hxi : x = 2^i*(r-1)+1)
      (hyj : ∀ l : ℕ, 1 ≤ l → l ≤ j → 2^l*(r-1)+1 ∈ S) (lt : i < j) : False := by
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
      obtain ⟨-, -, -, p, pB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨p, pB, hr⟩
    · intro p _ x hx y hy
      obtain ⟨hxX, pp, pz, rx, rxs, dx, i, hxi, hxc⟩ := hx
      obtain ⟨hyX, -, -, ry, rys, dy, j, hyj, hyc⟩ := hy
      obtain ⟨xs, xd, xz, -⟩ := Finset.mem_filter.mp hxX
      obtain ⟨ys, yd, yz, -⟩ := Finset.mem_filter.mp hyX
      have nc : ¬ p ∣ c := fun h => by
        have := Nat.le_of_dvd hc.pos h
        omega
      have one := demand_budget hc.pos.ne' prime pos div pp
      rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
      have le1 : (S.filter (fun r => p ∣ d r)).card ≤ 1 := by
        split at one <;> omega
      have rr : rx = ry := Finset.card_le_one.mp le1 _ (Finset.mem_filter.mpr ⟨rxs, dx⟩) _
        (Finset.mem_filter.mpr ⟨rys, dy⟩)
      subst rr
      rcases lt_trichotomy i j with h | h | h
      · exact (lower x rx i j xs xd xz hxi hyc h).elim
      · rw [hxi, hyj, h]
      · exact (lower y rx j i ys yd yz hyj hxc h).elim
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)) ⊆ X ∪ (A₁ ∪ A₂) := by
    intro q qh
    obtain ⟨qs, qf, s, o, oodd, qo, hs, mlt, six, run, w1, np, sf, fork⟩ :=
      Finset.mem_filter.mp qh
    have mem (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ s+29) : 2^e*o+1 ∈ S := by
      rcases hi.eq_or_lt with rfl | lt
      · exact qo ▸ qs
      · exact run e lo (by omega)
    have rs := mem 1 le_rfl (by omega)
    have half : d (2^1*o+1) = ordCompl[2] (o+1) := bottom_half o
    by_cases ex : ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, p ∈ B
    · apply Finset.mem_union_left
      obtain ⟨p, pf, pB⟩ := ex
      have qz : Z < q := by
        have : 2^s*o < q := by
          rw [qo]
          have : 2^s*o ≤ 2^(s+29)*o :=
            Nat.mul_le_mul_right o (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        have : Z ≤ max 29 (max c M) := le_max_right ..
        omega
      refine Finset.mem_filter.mpr ⟨qs, qf.trans Fdvd, qz, p, pB, Nat.prime_of_mem_primeFactors pf,
        (fork p pf).1, 2^1*o+1, rs, by rw [half]; exact Nat.dvd_of_mem_primeFactors pf,
        s+28, ?_, ?_⟩
      · rw [qo, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
      · intro j j1 ji
        rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
        exact mem _ (by omega) (by omega)
    apply Finset.mem_union_right
    push Not at ex
    have clean (p : ℕ) (pf : p ∈ (ordCompl[2] (o+1)).primeFactors) :
        Squarefree (d p) ∧ ∀ r ∈ (d p).primeFactors, Z < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1 := by
      have ps := (fork p pf).2.1
      exact half_support (seed := 2^a+1) (h := d p) hc.pos.ne' (by positivity) (pos p ps) prime
        (separate p ps) (fun r hr => ⟨pc, hclean p ps (ex p pf) r hr⟩)
    have mm (Mi : ℕ) (h : Mi ≤ M) : max 29 (max c Mi) < 2^s*o :=
      lt_of_le_of_lt (max_le_max_left 29 (max_le_max_left c h)) mlt
    have ext (Mi : ℕ) (h : Mi ≤ M) : ∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c Mi < p ∧ p ∈ S ∧
        ¬ p ∣ 2^a+1 ∧ Squarefree (ordCompl[2] (1+p)) ∧
        ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c Mi < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1 :=
      fun p pf => ⟨lt_of_le_of_lt (max_le_max_left c h) (fork p pf).1, (fork p pf).2.1,
        (fork p pf).2.2, (clean p pf).1,
        fun r hr => ⟨lt_of_le_of_lt (max_le_max_left c h) ((clean p pf).2 r hr).1,
          ((clean p pf).2 r hr).2⟩⟩
    by_cases allp : ∀ p ∈ (ordCompl[2] (o+1)).primeFactors, (ordCompl[2] (1+p)).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs,
        mm M₁ l1, six, run, w1, np, sf, ext M₁ l1, allp⟩)
    · push Not at allp
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs,
        mm M₂ l2, six, run, w1, np, sf, ext M₂ l2, allp⟩)
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
