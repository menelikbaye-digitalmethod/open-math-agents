import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Bounding the count of small simple primes suffices on the thin 19423 branch

Credit: @Rexarrior. The bounded-length separation and the small-component
argument are from @Pixelstorm44's PR #40674 (f384cd921). That result assumes
bounds on both the simple and repeated components below the moving cutoff.

Here every repeated odd prime is at least M+3, where M is their count. Each
repeated component is at least (M+3)^2, giving total reciprocal loss at
most M/(M+3)^2. If M is small, include these components in the bounded
count. If M is large, apply the separation bound to the simple primes and
estimate the repeated tail at its own cutoff. This handles unbounded M.
PR #42263 uses failure of the size or product conditions in a different branch.

Both hypotheses count simple p between 49468 and (v₂(n)+2)^2. H1 counts
terminal shifts, where every odd prime factor of p+1 repeats in n. H2 counts
shifts with exactly one odd simple child. Distinct parents have disjoint
sets of simple children below the cutoff, so the number of branching vertices
is at most the number of terminal vertices. The ten
specified simple primes absorb the entire lower range.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3

-- U and V are the numerator and denominator of the partial product.
private theorem tail_loss (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : ∀ p ∈ s, x ≤ f p) :
    x * (∏ p ∈ s, (f p+1)) ≤ x * (∏ p ∈ s, f p) + s.card * (∏ p ∈ s, (f p+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have hi := ih (fun z hz => hx z (Finset.mem_insert_of_mem hz))
    have hxy := hx y (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
    nlinarith only [Nat.mul_le_mul_right (f y) hi,
      Nat.mul_le_mul_right (∏ z ∈ s, (f z+1)) (show x ≤ f y+1 by omega),
      Nat.zero_le (s.card * ∏ z ∈ s, (f z+1))]

/-- Products of bounded length lying strictly below a fixed positive rational
have a uniform gap from it, even if the components are unbounded. -/
private theorem separation (k M : ℕ) : ∃ C : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ),
    s.card ≤ k → a ≤ M → b ≤ M →
    let U := ∏ p ∈ s, (f p+1)
    let V := ∏ p ∈ s, f p
    a*U < b*V → U ≤ C*(b*V-a*U) := by
  induction k generalizing M with
  | zero =>
    refine ⟨1, fun s f a b hk _ _ => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.prod_empty, mul_one, one_mul]
    omega
  | succ k ih =>
    let T := 2*(k+1)*M
    obtain ⟨C,hC⟩ := ih (M*(T+1))
    refine ⟨max 2 ((T+1)*C), fun s f a b hk ha hb => ?_⟩
    dsimp only
    intro h
    by_cases hex : ∃ p ∈ s, f p ≤ T
    · obtain ⟨p,hp,hpT⟩ := hex
      rw [← Finset.mul_prod_erase s (fun i => f i+1) hp,
          ← Finset.mul_prod_erase s f hp] at h ⊢
      have hrem := hC (s.erase p) f (a*(f p+1)) (b*f p)
        (by rw [Finset.card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
        (by simpa only [mul_assoc] using h)
      have hmul := Nat.mul_le_mul (show f p+1 ≤ T+1 by omega) hrem
      simp only [mul_assoc] at *
      exact hmul.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..))
    · let U := ∏ p ∈ s, (f p+1)
      let V := ∏ p ∈ s, f p
      change a*U < b*V at h
      change U ≤ _*(b*V-a*U)
      have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
      have hab : a < b := by
        by_contra! hba
        exact (not_lt_of_ge (Nat.mul_le_mul hba hVU)) h
      have hcut := Nat.mul_le_mul_left (2*(k+1)) hb
      have hg := tail_loss s f (2*b*(k+1)) (fun p hp => by
        have hn : ¬ f p ≤ T := fun h => hex ⟨p,hp,h⟩
        dsimp [T] at hn
        nlinarith only [hn,hcut])
      change 2*b*(k+1)*U ≤ 2*b*(k+1)*V+s.card*U at hg
      have hcancel : (k+1)*(2*b*U) ≤ (k+1)*(2*b*V+U) := by
        nlinarith only [hg,Nat.mul_le_mul_right U hk]
      have h2 := Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos k)
      have h3 := Nat.mul_le_mul_right U (show a+1 ≤ b from hab)
      have hd := Nat.sub_add_cancel (Nat.le_of_lt h)
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 2 ((T+1)*C)))
      nlinarith only [h2,h3,hd]

private theorem two_growth {m : ℕ} (h : 6 ≤ m) : (m+2)^2 ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul_right 2 ih]


open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_primeFactors_le)

/-- A count of the small odd components suffices because the large components
together change the reciprocal of the product by at most 1/(m+2). -/
private theorem bound_of_small_count (k : ℕ) : ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 6 ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ n.factorization p < (padicValNat 2 n+2)^2)).card ≤ k →
    padicValNat 2 n ≤ B := by
  obtain ⟨C,hC⟩ := separation k 2
  refine ⟨2*C, fun n h hm hk => ?_⟩
  let m := padicValNat 2 n
  let f := fun p : ℕ => p ^ n.factorization p
  let s := n.primeFactors.filter (fun p => p ≠ 2 ∧ f p < (m+2)^2)
  let t := n.primeFactors \ s
  let U := ∏ p ∈ s, (f p+1)
  let V := ∏ p ∈ s, f p
  let W := ∏ p ∈ t, (f p+1)
  let X := ∏ p ∈ t, f p
  have hn0 := h.2.ne'
  have hsub : s ⊆ n.primeFactors := Finset.filter_subset _ _
  have hf : ∀ p ∈ n.primeFactors, 0 < f p := fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have h2 : 2 ∣ n := by
    have ha : 1 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr ha
  have ht : t.Nonempty := ⟨2, Finset.mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩, by simp [s]⟩⟩
  have hXW : X < W := Finset.prod_lt_prod_of_nonempty
    (fun p hp => hf p (Finset.mem_sdiff.mp hp).1) (fun p _ => Nat.lt_succ_self (f p)) ht
  have hV : 0 < V := Finset.prod_pos (fun p hp => hf p (hsub hp))
  have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
  have E : W*U = 2*(X*V) := by
    dsimp only [W,U,X,V,t]
    rw [Finset.prod_sdiff hsub, Finset.prod_sdiff hsub]
    simpa only [f, Nat.add_comm 1, prod_primeFactors_pow_self hn0] using prod_eq_two_mul h
  have hd : 1*U < 2*V := by
    by_contra! hl
    have h1 := Nat.mul_le_mul_left W hl
    have h2' := Nat.mul_lt_mul_of_pos_left hXW (show 0 < 2*V by omega)
    nlinarith only [h1,h2',E]
  have hsep := hC s f 1 2 hk (by decide) (by decide) hd
  change U ≤ C*(2*V-1*U) at hsep
  simp only [one_mul] at hd hsep
  have hcut : ∀ p ∈ t, (m+2)^2 ≤ f p := by
    intro p hp
    obtain ⟨hpn,hps⟩ := Finset.mem_sdiff.mp hp
    by_cases heq : p = 2
    · subst p
      simpa only [f, Nat.factorization_def n Nat.prime_two, m] using two_growth hm
    · exact le_of_not_gt (fun hl => hps (Finset.mem_filter.mpr ⟨hpn, heq, hl⟩))
  have hg := tail_loss t f ((m+2)^2) hcut
  change (m+2)^2*W ≤ (m+2)^2*X+t.card*W at hg
  have hcard : t.card ≤ m+2 := (Finset.card_le_card Finset.sdiff_subset).trans (card_primeFactors_le h)
  have htail : (m+2)*W ≤ (m+2)*X+W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m+2 by omega)
    nlinarith only [hg,Nat.mul_le_mul_right W hcard]
  have hmul := Nat.mul_le_mul_left (2*V) htail
  have hweighted : ((m+2)*(2*V))*W ≤ ((m+2)*U+2*V)*W := by
    calc
      _ ≤ (m+2)*(2*(X*V))+2*V*W := by nlinarith only [hmul]
      _ = _ := by rw [← E]; ring
  have hsmall := Nat.le_of_mul_le_mul_right hweighted (show 0 < W by omega)
  have hfinal : (m+2)*(2*V-U) ≤ (2*C)*(2*V-U) := by
    calc
      _ ≤ 2*V := by rw [Nat.mul_sub]; omega
      _ ≤ 2*U := Nat.mul_le_mul_left 2 hVU
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 hsep
  have hresult := Nat.le_of_mul_le_mul_right hfinal (show 0 < 2*V-U by omega)
  change m ≤ 2*C
  omega

/-- Integer form of the union bound on the reciprocal abundance loss.
Weights allow two cutoffs in a single product. -/
private theorem weighted_loss (s : Finset ℕ) (f w : ℕ → ℕ) (L : ℕ)
    (hw : ∀ p ∈ s, L ≤ w p * (f p+1)) :
    L * (∏ p ∈ s, (f p+1)) ≤ L * (∏ p ∈ s, f p) +
      (∑ p ∈ s, w p) * (∏ p ∈ s, (f p+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have a := ih fun z hz => hw z (Finset.mem_insert_of_mem hz)
    have b := hw p (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hp, Finset.sum_insert hp]
    nlinarith only [Nat.mul_le_mul_left (f p) a,
      Nat.mul_le_mul_right (∏ z ∈ s, (f z+1)) b,
      Nat.zero_le ((∑ z ∈ s, w z) * (∏ z ∈ s, (f z+1)))]

private theorem simple_count_suffices (k : ℕ) : ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 6 ≤ padicValNat 2 n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, S.card+3 ≤ p) →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      p < (padicValNat 2 n+2)^2)).card ≤ k → padicValNat 2 n ≤ B := by
  obtain ⟨C,hC⟩ := separation k 2
  let D := 4*C+1
  obtain ⟨B,hB⟩ := bound_of_small_count (k+D)
  refine ⟨max B D, fun n h hm S hs hmin hk => ?_⟩
  let m := padicValNat 2 n
  let f := fun p : ℕ => p ^ n.factorization p
  let s := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p < (m+2)^2)
  change s.card ≤ k at hk
  have hn0 := h.2.ne'
  have repeat_mem {p : ℕ} (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (he : n.factorization p ≠ 1) :
      p ∈ S := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpr.factorization_pos_of_dvd hn0 hd
    exact (hs p).mpr ⟨hpr,h2,(hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  by_cases hsize : S.card ≤ D
  · apply le_trans _ (le_max_left B D)
    apply hB n h hm
    have cov : n.primeFactors.filter (fun p => p ≠ 2 ∧ f p < (m+2)^2) ⊆ s ∪ S := by
      intro p hp
      obtain ⟨hpn,h2,hf⟩ := Finset.mem_filter.mp hp
      by_cases he : n.factorization p = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpn,h2,he,by simpa [f,he] using hf⟩)
      · exact Finset.mem_union_right _ (repeat_mem hpn h2 he)
    exact (Finset.card_le_card cov).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hk hsize))
  by_cases hlow : m ≤ D
  · exact hlow.trans (le_max_right ..)
  exfalso
  let t := n.primeFactors \ s
  let U := ∏ p ∈ s, (f p+1)
  let V := ∏ p ∈ s, f p
  let W := ∏ p ∈ t, (f p+1)
  let X := ∏ p ∈ t, f p
  have hsub : s ⊆ n.primeFactors := Finset.filter_subset _ _
  have hf : ∀ p ∈ n.primeFactors, 0 < f p := fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have h2 : 2 ∣ n := by
    have ha : 1 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr ha
  have ht : t.Nonempty := ⟨2, Finset.mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩, by simp [s]⟩⟩
  have hXW : X < W := Finset.prod_lt_prod_of_nonempty
    (fun p hp => hf p (Finset.mem_sdiff.mp hp).1) (fun p _ => Nat.lt_succ_self (f p)) ht
  have hV : 0 < V := Finset.prod_pos (fun p hp => hf p (hsub hp))
  have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
  have E : W*U = 2*(X*V) := by
    dsimp only [W,U,X,V,t]
    rw [Finset.prod_sdiff hsub, Finset.prod_sdiff hsub]
    simpa only [f, Nat.add_comm 1, prod_primeFactors_pow_self hn0] using prod_eq_two_mul h
  have hd : 1*U < 2*V := by
    by_contra! hl
    have h1 := Nat.mul_le_mul_left W hl
    have h2' := Nat.mul_lt_mul_of_pos_left hXW (show 0 < 2*V by omega)
    nlinarith only [h1,h2',E]
  have hsep := hC s f 1 2 hk (by decide) (by decide) hd
  change U ≤ C*(2*V-1*U) at hsep
  simp only [one_mul] at hd hsep
  let a := m+2
  let b := S.card+1
  let w := fun p : ℕ => if p ∈ S then a^2 else b^2
  have hw (p : ℕ) (hp : p ∈ t) : a^2*b^2 ≤ w p * (f p+1) := by
    obtain ⟨hpn,hps⟩ := Finset.mem_sdiff.mp hp
    by_cases hr : p ∈ S
    · have hpr := ((hs p).mp hr).1
      have he := (hpr.pow_dvd_iff_le_factorization hn0).mp ((hs p).mp hr).2.2
      have hbp : b ≤ p := by have := hmin p hr; dsimp [b]; omega
      have hf : b^2 ≤ f p := (Nat.pow_le_pow_left hbp 2).trans
        (Nat.pow_le_pow_right hpr.pos he)
      simpa [w,hr] using Nat.mul_le_mul_left (a^2) (Nat.le_succ_of_le hf)
    · have hf : a^2 ≤ f p := by
        by_cases heq : p = 2
        · subst p
          simpa only [a,f,Nat.factorization_def n Nat.prime_two,m] using two_growth hm
        · have he : n.factorization p = 1 := by by_contra hh; exact hr (repeat_mem hpn heq hh)
          simp only [f,he,pow_one]
          exact le_of_not_gt fun hl => hps (Finset.mem_filter.mpr ⟨hpn,heq,he,hl⟩)
      simpa [w,hr,Nat.mul_comm] using Nat.mul_le_mul_left (b^2) (Nat.le_succ_of_le hf)
  have hcard : t.card ≤ a := (Finset.card_le_card Finset.sdiff_subset).trans (card_primeFactors_le h)
  have hwSum : ∑ p ∈ t, w p ≤ b*a^2+a*b^2 := by
    simp only [w,Finset.sum_ite,Finset.sum_const,smul_eq_mul]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_right
      exact (Finset.card_le_card (show (t.filter (· ∈ S)) ⊆ S from fun p hp => (Finset.mem_filter.mp hp).2)).trans (Nat.le_succ _)
    · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans hcard)
  have loss := weighted_loss t f w (a^2*b^2) hw
  change a^2*b^2*W ≤ a^2*b^2*X + (∑ p ∈ t, w p)*W at loss
  have ha : D ≤ a := by dsimp [a]; omega
  have hb : D ≤ b := by dsimp [b]; omega
  have budget : D*(b*a^2+a*b^2) ≤ 2*(a^2*b^2) := by
    nlinarith only [Nat.mul_le_mul_right (b*a^2) hb, Nat.mul_le_mul_right (a*b^2) ha]
  have htail : D*W ≤ D*X + 2*W := by
    apply Nat.le_of_mul_le_mul_left (c := a^2*b^2) _ (by dsimp [a,b]; positivity)
    nlinarith only [Nat.mul_le_mul_left D loss, Nat.mul_le_mul_right (D*W) hwSum, Nat.mul_le_mul_right W budget]
  have hwgt : (D*(2*V))*W ≤ (D*U+2*(2*V))*W := by
    calc
      _ ≤ D*(2*(X*V))+2*(2*V)*W := by nlinarith only [Nat.mul_le_mul_left (2*V) htail]
      _ = _ := by rw [← E]; ring
  have hsmall := Nat.le_of_mul_le_mul_right hwgt (show 0 < W by omega)
  have hfinal : D*(2*V-U) ≤ (4*C)*(2*V-U) := by
    calc
      _ ≤ 2*(2*V) := by rw [Nat.mul_sub]; omega
      _ ≤ 4*U := by omega
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left 4 hsep]
  have contra := Nat.le_of_mul_le_mul_right hfinal (show 0 < 2*V-U by omega)
  dsimp [D] at contra
  omega
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem forestChildren_card_zero_iff (S : Finset ℕ) (p : ℕ) :
    ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S)).card = 0 ↔ ¬ (∃ q ∈ (p + 1).primeFactors, q ≠ 2 ∧ q ∉ S) := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro hh ⟨q,hq,hq2,hqS⟩
    exact hh q (Finset.mem_filter.mpr ⟨hq,hq2,hqS⟩)
  · intro hh q hq
    exact hh ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩

/- All simple children of the small odd simple primes are small, and a child
has at most one supplier. Hence the number of branching vertices is at most
the number of terminal vertices. -/
set_option maxHeartbeats 900000 in
private theorem forest_small_simple_count {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h2 : 2 ∣ n) (X : ℕ) :
    let child := fun p : ℕ => ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S))
    let V := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p < X)
    V.card ≤ 2 * (V.filter (fun p => (child p).card = 0)).card +
      (V.filter (fun p => (child p).card = 1)).card := by
  classical
  let child := fun p : ℕ => ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S))
  let V := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p < X)
  change V.card ≤ 2 * (V.filter (fun p => (child p).card = 0)).card +
    (V.filter (fun p => (child p).card = 1)).card
  obtain ⟨K, K', P, pP, hK, -, -, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts pP hK E
  have hn0 := h.2.ne'
  have inP {p : ℕ} (hp : p ∈ V) : p ∈ P := by
    obtain ⟨hpf, hp2, he, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
    refine (hmem p).mpr ⟨hpr, hp2, hpn, ?_⟩
    intro hpS
    have hge := (hpr.pow_dvd_iff_le_factorization hn0).mp ((hS p).mp hpS).2.2
    clear * - he hge
    omega
  have child_mem {p q : ℕ} (hp : p ∈ V) (hq : q ∈ child p) : q ∈ V := by
    obtain ⟨hqpf, hq2, hqS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqpf
    have hpP := inP hp
    obtain ⟨_, _, hqn, _⟩ := (hmem q).mp (S1 q hqp hq2 hqS p hpP hqd)
    have hpos := hqp.factorization_pos_of_dvd hn0 hqn
    have hlt : ¬ 2 ≤ n.factorization q := fun he =>
      hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    have hpX := (Finset.mem_filter.mp hp).2.2.2
    have hle := two_mul_le hqp hq2 (pP p hpP).1 (pP p hpP).2 hqd
    have hqmin := hqp.two_le
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩,
      hq2, by omega, by omega⟩
  have disjoint : (V : Set ℕ).PairwiseDisjoint child := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro q hq hqr
    obtain ⟨hqpf, hq2, hqS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqpf
    have hqdr := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hqr).1
    exact hne (S2 q hqp hq2 hqS p (inP hp) r (inP hr) hqd hqdr)
  have edgeCount : (∑ p ∈ V, (child p).card) ≤ V.card := by
    rw [← Finset.card_biUnion disjoint]
    apply Finset.card_le_card
    intro q hq
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    exact child_mem hp hqp
  have arithmetic (s : Finset ℕ) :
      2 * s.card ≤ 2 * (s.filter (fun p => (child p).card = 0)).card +
        (s.filter (fun p => (child p).card = 1)).card +
        ∑ p ∈ s, (child p).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hnotZero : p ∉ s.filter (fun q => (child q).card = 0) :=
        fun hmem' => hp (Finset.mem_filter.mp hmem').1
      have hnotOne : p ∉ s.filter (fun q => (child q).card = 1) :=
        fun hmem' => hp (Finset.mem_filter.mp hmem').1
      simp only [Finset.filter_insert, Finset.sum_insert hp, Finset.card_insert_of_notMem hp]
      split_ifs <;> (try simp only [Finset.card_insert_of_notMem hnotZero, Finset.card_insert_of_notMem hnotOne]) <;> omega
  have hcount := arithmetic V
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < (padicValNat 2 n + 2)^2 ∧ ¬ (∃ q ∈ (p + 1).primeFactors, q ≠ 2 ∧ q ∉ S))).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < (padicValNat 2 n + 2)^2 ∧ ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S)).card = 1)).card ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨T,hT⟩
  obtain ⟨B,hB⟩ := simple_count_suffices (2 * (10+A) + (10+T))
  refine ⟨B, ?_⟩
  intro n h hns S hs hadm hprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 hm hthin hl h8191 h7933 h19423 hgap
  specialize hA n h hns S hs hadm hprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 hm hthin hl h8191 h7933 h19423 hgap
  specialize hT n h hns S hs hadm hprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 hm hthin hl h8191 h7933 h19423 hgap
  have h2 : 2 ∣ n := by
    have ha : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      exact (by decide : 1 ≤ 48).trans hm
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mpr ha
  clear hns hprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 hthin hl h8191 h7933 h19423
  apply hB n h (le_trans (by decide : 6 ≤ 48) hm) S hs (fun p hp => (hadm p hp).2)
  let X := (padicValNat 2 n+2)^2
  let child := fun p : ℕ => ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S))
  let V := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p < X)
  let big := n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < X)
  let core : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
  have coreCount : core.card = 10 := by decide
  have cov : V ⊆ core ∪ big := by
    intro p hp
    obtain ⟨hpn,hp2,he,hcut⟩ := Finset.mem_filter.mp hp
    by_cases hl : p < 49468
    · obtain ⟨hpr,hd,hn0⟩ := Nat.mem_primeFactors.mp hpn
      have hsq : ¬ p^2 ∣ n := by
        intro hsq
        have hge := (hpr.pow_dvd_iff_le_factorization hn0).mp hsq
        clear * - he hge
        omega
      apply Finset.mem_union_left
      simpa only [core, Finset.mem_insert, Finset.mem_singleton] using
        (hgap p hpr hd hsq hl).resolve_left hp2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpn,Nat.le_of_not_gt hl,he,hcut⟩)
  have filteredCount (w : ℕ → Prop) [DecidablePred w] :
      (V.filter w).card ≤ 10 + (big.filter w).card := by
    have included : V.filter w ⊆ core ∪ big.filter w := by
      intro p hp
      obtain ⟨hpV,hpw⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp (cov hpV) with hc | hb
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,hpw⟩)
    exact (Finset.card_le_card included).trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add_right coreCount.le _))
  have hleaf : (big.filter (fun p => (child p).card = 0)).card ≤ A := by
    simpa only [big, X, child, Finset.filter_filter, and_assoc, forestChildren_card_zero_iff] using hA
  have hunary : (big.filter (fun p => (child p).card = 1)).card ≤ T := by
    simpa only [big, X, child, Finset.filter_filter, and_assoc] using hT
  have hc0 := (filteredCount (fun p => (child p).card = 0)).trans
    (Nat.add_le_add_left hleaf 10)
  have hc1 := (filteredCount (fun p => (child p).card = 1)).trans
    (Nat.add_le_add_left hunary 10)
  have hforest := forest_small_simple_count h hs h2 X
  change V.card ≤ 2 * (V.filter (fun p => (child p).card = 0)).card +
    (V.filter (fun p => (child p).card = 1)).card at hforest
  change V.card ≤ 2 * (10+A) + (10+T)
  exact hforest.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hc0) hc1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3

