import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2
/-!
The common donor of 7 and 43 can be assigned only to the smaller prime.
The leaf weights below then give a strict rational upper bound below two
whenever the exponent of two is at least 20. The small exponents are ruled
out by the forced primes 13 or 31.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2

namespace CommonDonor11

def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def weight (p : ℕ) : ℚ :=
  if p=3 then 8/5 else if p=5 then 6/5 else if p=61 then 62/61
  else if p=31 then 64/61 else if p=7 then (8/7)*(602/600)
  else if p=43 then 44/43 else if p=127 then (128/127)*(16001/15999)
  else if p=241 then (242/241)*(16001/15999) else B p

theorem weight_bounds {p : ℕ} (hp : p.Prime) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ B p := by
  unfold weight
  split_ifs <;> first | subst p; norm_num [B] | exact ⟨one_add_le_B hp.two_le,le_rfl⟩

def compositeCert (n : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 229] : List ℕ).any fun d => decide (2 ≤ d ∧ d < n ∧ d ∣ n)

theorem not_prime_of_certificate {n : ℕ} (h : compositeCert n = true) : ¬n.Prime := by
  obtain ⟨d,_,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true ht
  exact Nat.not_prime_of_dvd_of_ne hc (by omega) (by omega)

theorem initial_exceptions (j K : ℕ) (E : Finset ℕ)
    (check : ∀ t : Fin K, t.val=0 ∨ 2^t.val*11^j-1 ∈ E ∨ compositeCert (2^t.val*11^j-1)=true)
    (k : Fin K) (h : 1 ≤ k.val) (hp : (2^k.val*11^j-1).Prime) : 2^k.val*11^j-1 ∈ E := by
  rcases check k with hh|hh|hh
  · omega
  · exact hh
  · exact (not_prime_of_certificate hh hp).elim

/- A parent assigned to 127 or 241 cannot have its prime value below 16000.
Its small multiplier would have an odd prime factor below the receiver. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem large_parent {c p : ℕ} (hc : c=127 ∨ c=241) (hp : p.Prime) (hd : c ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → c ≤ d) :
    16000 ≤ p := by
  by_contra! bad
  obtain ⟨k,he⟩ := hd
  have hk : k < 127 := by rcases hc with rfl|rfl <;> omega
  -- Product of the odd primes below 127 other than 11.
  let D : ℕ := 1436820665473527626733873013251984658785213045
  have finite_check (z : ℕ) (hz : z=127 ∨ z=241) : ∀ t : Fin 127,
      1 < Nat.gcd t.val D ∨ compositeCert (z*t.val-1)=true := by
    rcases hz with rfl|rfl <;> decide +kernel
  have pe : c*k-1=p := by omega
  have g := (finite_check c hc ⟨k,hk⟩).resolve_right (fun h => not_prime_of_certificate h (pe.symm ▸ hp))
  change 1 < k.gcd D at g
  obtain ⟨d,dp,dg⟩ := Nat.exists_prime_and_dvd (show k.gcd D ≠ 1 by omega)
  have hh := dg.trans (Nat.gcd_dvd_left k D)
  have dd := dg.trans (Nat.gcd_dvd_right k D)
  have hd2 : d≠2 := fun heq => (by decide : ¬2 ∣ D) (heq ▸ dd)
  have hd11 : d≠11 := fun heq => (by decide : ¬11 ∣ D) (heq ▸ dd)
  have hk0 : k ≠ 0 := by intro hz; simp [hz] at he
  have dl := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hh
  have low := hmin d dp hd2 (by simpa using hd11)
    (he.symm ▸ hh.trans (dvd_mul_left k c))
  rcases hc with rfl|rfl <;> omega

theorem finite_fiber {L : Finset ℕ} (j K : ℕ) (E : Finset ℕ)
    (hj : 3 ≤ 2^(K-1)*11^j) (hK : 1 ≤ K) (hE : ∀ q ∈ E, q.Prime)
    (hshort : ∀ k : Fin K, 1 ≤ k.val → (2^k.val*11^j-1).Prime → 2^k.val*11^j-1 ∈ E)
    (hprime : ∀ q ∈ L, q.Prime) (hf : ∀ q ∈ L, ∃ k, 1 ≤ k ∧ q+1=2^k*11^j) :
    ∏ q ∈ L, weight q ≤ (∏ q ∈ E, weight q) *
      ((2^(K-1)*11^j : ℕ):ℚ)/(((2^(K-1)*11^j : ℕ):ℚ)-2) := by
  classical
  rw [mul_div_assoc]
  have pos (q) (h : q ∈ L) : 0 ≤ weight q := by
    have z := (weight_bounds (hprime q h)).1
    have nz : 0 ≤ 1/(q:ℚ) := by positivity
    linarith
  apply split_estimate (fun q => q∈E) _ pos
  · intro T hT hs
    exact Finset.prod_le_prod_of_subset_of_one_le (fun q hq => hs q hq) (fun q hq => pos q (hT hq))
      (fun q hq _ => by
        have hb := (weight_bounds (hE q hq)).1
        have hn : 0 ≤ 1/(q:ℚ) := by positivity
        linarith)
  · intro T hT hs
    refine (Finset.prod_le_prod (fun q hq => pos q (hT hq))
      (fun q hq => (weight_bounds (hprime q (hT hq))).2)).trans (fiber_bound hj T ?_)
    intro q hq
    obtain ⟨k,hk,he⟩ := hf q (hT hq)
    have kge : K ≤ k := by
      by_contra! hk'
      have eq : 2^k*11^j-1=q := by omega
      exact hs q hq (eq ▸ hshort ⟨k,hk'⟩ hk (eq.symm ▸ hprime q (hT hq)))
    refine ⟨k-(K-1),by omega,?_⟩
    rw [he,←Nat.mul_assoc,←pow_add]
    congr 2
    omega
  · exact Finset.prod_nonneg fun q hq => by
      have hb := (weight_bounds (hE q hq)).1
      have hn : 0 ≤ 1/(q:ℚ) := by positivity
      linarith

def layer (j K : ℕ) (E : Finset ℕ) : ℚ :=
  (∏ q ∈ E, weight q) * ((2^(K-1)*11^j : ℕ):ℚ)/(((2^(K-1)*11^j : ℕ):ℚ)-2)

def leafCap : ℚ := layer 1 15 {43} * (layer 2 10 {241,967} *
    (layer 3 8 {5323} * (layer 4 3 ∅ * (161051/161048))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem leaf_bound {L : Finset ℕ} (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hL11 : ∀ q ∈ L, 11 ∣ q+1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=11) :
    ∏ q ∈ L, weight q ≤ leafCap := by
  classical
  have hkj : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 11 ^ j := fun q hq => by
    obtain ⟨k, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega) (hL11 q hq).2
    have hodd := Nat.odd_iff.mp ((hLp q hq).1.odd_of_ne_two (hLp q hq).2)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at heq
      have : ∀ t : ℕ, (11 ^ t) % 2 = 1 := fun t => by
        induction t with
        | zero => norm_num
        | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
      have := this j
      omega
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at heq
      have h11d : 11 ∣ 2 ^ k := heq ▸ (hL11 q hq).1
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h11d)
      norm_num at this
    exact ⟨k, j, hk1, hj1, heq⟩

  choose! k j hk hj he using hkj
  have pos (q : ℕ) (h : q ∈ L) : 0 ≤ weight q := by
    have hb := (weight_bounds (hLp q h).1).1
    have hn : 0 ≤ 1/(q:ℚ) := by positivity
    linarith
  have band (v K : ℕ) (E : Finset ℕ) (hv : 3 ≤ 2^(K-1)*11^v) (hK : 1 ≤ K)
      (hE : ∀ q ∈ E, q.Prime) (hc : ∀ t : Fin K, 1 ≤ t.val →
        (2^t.val*11^v-1).Prime → 2^t.val*11^v-1 ∈ E)
      (T : Finset ℕ) (hs : T ⊆ L) (hjv : ∀ q ∈ T, j q=v) :
      ∏ q ∈ T, weight q ≤ layer v K E :=
    finite_fiber v K E hv hK hE hc (fun q hq => (hLp q (hs hq)).1)
      (fun q hq => ⟨k q,hk q (hs hq),by rw [←hjv q hq]; exact he q (hs hq)⟩)
  unfold leafCap
  apply split_estimate (fun q => j q=1) (by norm_num [layer,weight]) pos
  · exact band 1 15 {43} (by decide) (by decide) (by intro q h; simp only [Finset.mem_singleton] at h; subst q; norm_num) (initial_exceptions _ _ _ (by decide +kernel))
  intro T hT h1
  apply split_estimate (fun q => j q=2) (by norm_num [layer,weight,B]) (fun q hq => pos q (hT hq))
  · exact fun U hU => band 2 10 {241,967} (by decide) (by decide)
      (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> norm_num) (initial_exceptions _ _ _ (by decide +kernel)) U (hU.trans hT)
  intro U hU h2
  apply split_estimate (fun q => j q=3) (by norm_num [layer,weight,B]) (fun q hq => pos q (hT (hU hq)))
  · exact fun V hV => band 3 8 {5323} (by decide) (by decide)
      (by intro q h; simp only [Finset.mem_singleton] at h; subst q; norm_num) (initial_exceptions _ _ _ (by decide +kernel)) V (hV.trans (hU.trans hT))
  intro V hV h3
  apply split_estimate (fun q => j q=4) (by norm_num [layer,weight,B])
    (fun q hq => pos q (hT (hU (hV hq))))
  · exact fun W hW => band 4 3 ∅ (by decide) (by decide) (by simp)
      (initial_exceptions _ _ _ (by decide +kernel)) W (hW.trans (hV.trans (hU.trans hT)))
  intro W hW h4
  let sub := hW.trans (hV.trans (hU.trans hT))
  refine (Finset.prod_le_prod (fun q hq => pos q (sub hq))
    (fun q hq => (weight_bounds (hLp q (sub hq)).1).2)).trans
      ((zleaf_bound (z:=11) (by decide) 5 (by decide) W ?_).trans (by norm_num))
  intro q hq
  refine ⟨k q,j q,hk q (sub hq),?_,he q (sub hq)⟩
  have := hj q (sub hq)
  have := h1 q (hU (hV (hW hq)))
  have := h2 q (hV (hW hq))
  have := h3 q (hW hq)
  have := h4 q hq
  omega

theorem no_shared {m e p₀ : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he6 : 6 ≤ e) (hm : 20 ≤ m) (he : e % 4 = 2) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h0 : p₀ ∈ P) (h601 : 601 ≤ p₀) (shared : 602 ∣ p₀+1) : False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 11) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 11 → c ∉ ({11} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, S2, S3, S4, _, _, _, S8⟩ := facts hP hK E
  obtain ⟨h61d, h61P, _⟩ := z11_61_31 hP he E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m

  have d7 := (show 7 ∣ 602 by decide).trans shared
  have d43 := (show 43 ∣ 602 by decide).trans shared
  have upper {p t : ℕ} (hp : p ∈ P) (ht : 2 ≤ t) (hle : t ≤ p) : weight p ≤ B t :=
    (weight_bounds (hP p hp).1).2.trans (B_anti ht hle)
  apply graham_contra_six (z:=11) hP (by decide) hm he6 E weight
    (fun p hp => weight_bounds (hP p hp).1) _ (by norm_num [weight,B]) (fun L hL hs _ => leaf_bound hL hs)
    (by norm_num [weight,leafCap,layer,B])
  intro p hp c _ hcd hmin hne
  unfold weight at hne
  split_ifs at hne with hc3 hc5 hc61 hc31 hc7 hc43 hc127 hc241
  · subst c
    have hpeq := S3 3 Nat.prime_three (by decide) (hnz (by decide)) p hp 5 h5P hcd (by decide)
    rw [hpeq]; norm_num [weight]
  · subst c
    exact absurd hcd (S4 5 (by decide) (by decide) (hnz (by decide)) h5m p hp)
  · subst c
    exact absurd hcd (S8 61 (by decide) (by decide) (hnz (by decide)) h61d p hp)
  · subst c
    have hpeq := S3 31 (by decide) (by decide) (hnz (by decide)) p hp 61 h61P hcd (by decide)
    rw [hpeq]; norm_num [weight]
  · subst c
    have eq := S3 7 (by decide) (by decide) (hnz (by decide)) p hp p₀ h0 hcd d7
    have hl := upper hp (by decide : 2 ≤ 601) (eq.symm ▸ h601)
    change (1+1/(7:ℚ))*weight p ≤ (8/7)*(602/600)
    norm_num [B] at hl ⊢
    linarith
  · subst c
    have eq := S3 43 (by decide) (by decide) (hnz (by decide)) p hp p₀ h0 hcd d43
    have := hmin 7 (by decide) (by decide) (hnz (by decide)) (eq.symm ▸ d7)
    omega
  · subst c
    have hl := upper hp (by decide : 2 ≤ 16000) (large_parent (Or.inl rfl) (hP p hp).1 hcd hmin)
    change (1+1/(127:ℚ))*weight p ≤ (128/127)*(16001/15999)
    norm_num [B] at hl ⊢
    linarith
  · subst c
    have hl := upper hp (by decide : 2 ≤ 16000) (large_parent (Or.inr rfl) (hP p hp).1 hcd hmin)
    change (1+1/(241:ℚ))*weight p ≤ (242/241)*(16001/15999)
    norm_num [B] at hl ⊢
    linarith
  · exact hne rfl |>.elim

end CommonDonor11


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2.H1 := by
  refine ⟨0,?_⟩
  intro n hn hu he6 he hm h20 h28 _ hn13 _ hex
  exfalso
  have hn0 := hn.2.ne'
  have h11pf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hs {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
      n.factorization p = 1 := by
    have hpr := (Nat.mem_primeFactors.mp hp).1
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    exact hp11 ((hu p).mp ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨hP,E⟩ := kernel_balance_one hn h11pf (by decide) (fun p hp h2 h11 => hs hp h2 h11)
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2^n.factorization 2+1)*(1+11^n.factorization 11)*(∏ p ∈ P, (p+1)) =
    2^(n.factorization 2+1)*11^n.factorization 11*(∏ p ∈ P, p) at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨p,hp,_,h601,hd⟩ := hex
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hp⟩,by simpa using (show p≠11 by omega)⟩
  by_cases big : 20 ≤ padicValNat 2 n
  · exact CommonDonor11.no_shared hP he6 big he hm E hpP h601 hd
  have hK := prime_dvd_prime_pow (e:=n.factorization 11) (z:=11) (by decide)
  obtain ⟨_,toP,_,_,_,_,_,_⟩ := facts hP hK E
  have h13 : 13 ∉ P := fun h => hn13 (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have exclude (hseed : 13 ∣ 2^padicValNat 2 n+1) : False :=
    h13 (toP 13 (by decide) (by decide) (by decide) hseed)
  have cases_m : padicValNat 2 n=2 ∨ padicValNat 2 n=6 ∨ padicValNat 2 n=18 := by omega
  rcases cases_m with h2|h6|h18
  · obtain ⟨_,_,h31⟩ := z11_61_31 hP he E
    have hd32 : 32 ∣ ∏ q ∈ P, (q+1) :=
      Finset.dvd_prod_of_mem (fun q : ℕ => q+1) h31
    have hfull := dvd_mul_of_dvd_right hd32 ((2^padicValNat 2 n+1)*(1+11^n.factorization 11))
    rw [E,h2,Nat.mul_assoc] at hfull
    change 32 ∣ 8*(11^n.factorization 11*∏ q ∈ P,q) at hfull
    have odd : ¬2 ∣ 11^n.factorization 11*∏ q ∈ P,q := by
      intro h
      rcases Nat.prime_two.dvd_mul.mp h with h|h
      · exact (by decide : ¬2 ∣ 11) (Nat.prime_two.dvd_of_dvd_pow h)
      · obtain ⟨q,hq,dq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
        exact (hP q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP q hq).1).mp dq).symm
    omega
  · exact exclude (by rw [h6]; decide)
  · exact exclude (by rw [h18]; decide)
