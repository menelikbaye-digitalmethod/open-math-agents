import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2

/-!
The 7-donor lies in a two-element set, and the simple primes 127 and 241
both need donors of their own. The Graham product bounds the cases excluded
from this reduction. The exponent restrictions also use the factorization
of 11^10 + 1 and the periods of 2 and 11 modulo 241.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R2.H2
-- Credit: @CBaquero

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    22 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    ¬3 ∣ n.factorization 11 → ¬5 ∣ n.factorization 11 → ¬7 ∣ n.factorization 11 →
    20 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬13 ∣ n → 43 ∣ n → 223 ∣ n → 127 ∣ n → 241 ∣ n →
    (∃ t ∈ n.primeFactors, n.factorization t=1 ∧ 3181 ≤ t ∧ 43 ∣ t+1 ∧ ¬7 ∣ t+1) →
    (∃ x ∈ n.primeFactors, n.factorization x=1 ∧ 127 ∣ x+1) →
    (∃ y ∈ n.primeFactors, n.factorization y=1 ∧ 241 ∣ y+1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    22 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    ¬3 ∣ n.factorization 11 → ¬5 ∣ n.factorization 11 → ¬7 ∣ n.factorization 11 →
    20 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬13 ∣ n → 43 ∣ n → 307 ∣ n → 127 ∣ n → 241 ∣ n →
    (∃ t ∈ n.primeFactors, n.factorization t=1 ∧ 3181 ≤ t ∧ 43 ∣ t+1 ∧ ¬7 ∣ t+1) →
    (∃ x ∈ n.primeFactors, n.factorization x=1 ∧ 127 ∣ x+1) →
    (∃ y ∈ n.primeFactors, n.factorization y=1 ∧ 241 ∣ y+1) →
    padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2

theorem lift_odd_power (x d e : ℕ) (h : e=d*(2*(e/(2*d))+1)) : x^d+1∣x^e+1 := by
  conv_rhs => rw [h,pow_mul]
  simpa using (show Odd (2*(e/(2*d))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (x:=x^d) (y:=1)

theorem prime212 : Nat.Prime 212601841 := by norm_num

theorem exponent_restrictions {e : ℕ} {P : Finset ℕ} (he : e%4=2) (he6 : 6≤e)
    (h13 : 13 ∉ P) (h29 : 29 ∉ P)
    (seed : ∀ q : ℕ, q.Prime → q≠2 → q≠11 → q∣11^e+1 → q∈P)
    (next : ∀ q : ℕ, q.Prime → q≠2 → q≠11 → ∀ p ∈ P, q∣p+1 → q∈P) :
    ¬3∣e ∧ ¬5∣e ∧ ¬7∣e ∧ 22≤e := by
  have h3 : ¬3∣e := by
    intro h
    have d := lift_odd_power 11 6 e (by omega)
    exact h13 (seed _ (by decide) (by decide) (by decide) ((by decide : 13∣11^6+1).trans d))
  have h5 : ¬5∣e := by
    intro h
    have d := lift_odd_power 11 10 e (by omega)
    have big := seed _ prime212 (by decide) (by decide) ((by decide : 212601841∣11^10+1).trans d)
    exact h29 (next _ (by decide) (by decide) (by decide) _ big (by decide))
  have h7 : ¬7∣e := by
    intro h
    have d := lift_odd_power 11 14 e (by omega)
    exact h29 (seed _ (by decide) (by decide) (by decide) ((by decide : 29∣11^14+1).trans d))
  refine ⟨h3,h5,h7,?_⟩
  by_contra! small
  interval_cases e <;> omega

theorem outside_seed_241 {e : ℕ} (he : e%4=2) : ¬241∣2^e+1 ∧ ¬241∣11^e+1 := by
  have period (x T : ℕ) (ht : 0<T) (h4 : 4∣T) (hp : x^T ≡ 1 [MOD 241])
      (hc : ∀ i : Fin T, i.val%4=2 → ¬241∣x^i.val+1) : ¬241∣x^e+1 := by
    have eqq := Nat.mod_add_div e T
    have eq : x^e ≡ x^(e%T) [MOD 241] := by
      calc x^e = x^(e%T)*(x^T)^(e/T) := by rw [←pow_mul,←pow_add,eqq]
           _ ≡ x^(e%T)*1^(e/T) [MOD 241] := (hp.pow _).mul_left _
           _ = x^(e%T) := by simp
    intro hd
    have hd' := Nat.modEq_zero_iff_dvd.mp ((eq.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact hc ⟨e%T,Nat.mod_lt _ ht⟩ (by simpa only [Nat.mod_mod_of_dvd _ h4] using he) hd'
  exact ⟨period 2 24 (by decide) (by decide) (by decide) (by decide +kernel),
    period 11 48 (by decide) (by decide) (by decide) (by decide +kernel)⟩

theorem not_prime_of_certificate {n : ℕ} (h : ([2,3,5,7,11,13,17,19,23,37,41,229] : List ℕ).any (fun d => decide (2 ≤ d ∧ d < n ∧ d ∣ n)) = true) : ¬n.Prime := by
  obtain ⟨d,_,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true ht
  exact Nat.not_prime_of_dvd_of_ne hc (by omega) (by omega)

theorem initial_exceptions (j K : ℕ) (E : Finset ℕ)
    (check : ∀ t : Fin K, t.val=0 ∨ 2^t.val*11^j-1 ∈ E ∨ ([2,3,5,7,11,13,17,19,23,37,41,229] : List ℕ).any (fun d => decide (2 ≤ d ∧ d < 2^t.val*11^j-1 ∧ d ∣ 2^t.val*11^j-1))=true)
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
  let D : ℕ := 1436820665473527626733873013251984658785213045
  have finite_check (z : ℕ) (hz : z=127 ∨ z=241) : ∀ t : Fin 127,
      1 < Nat.gcd t.val D ∨ ([2,3,5,7,11,13,17,19,23,37,41,229] : List ℕ).any (fun d => decide (2 ≤ d ∧ d < z*t.val-1 ∧ d ∣ z*t.val-1))=true := by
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

theorem parent_floor {c p : ℕ} (hp : p.Prime) (d : c ∣ p+1) (hc : c=223 ∨ c=643) :
    (c=223 → 1000 ≤ p) ∧ (c=643 → 4000 ≤ p) := by
  obtain ⟨k,hk⟩ := d
  have pos : k ≠ 0 := by intro z; simp [z] at hk
  constructor
  · rintro rfl
    by_contra! low
    have h : k < 5 := by omega
    have check : ∀ i : Fin 5, i.val=0 ∨ ([2,3,5,7,11,13,17,19,23,37,41,229] : List ℕ).any (fun d => decide (2 ≤ d ∧ d < 223*i.val-1 ∧ d ∣ 223*i.val-1))=true := by decide +kernel
    exact not_prime_of_certificate ((check ⟨k,h⟩).resolve_left pos) ((show 223*k-1=p by omega).symm ▸ hp)
  · rintro rfl
    by_contra! low
    have h : k < 7 := by omega
    have check : ∀ i : Fin 7, i.val=0 ∨ ([2,3,5,7,11,13,17,19,23,37,41,229] : List ℕ).any (fun d => decide (2 ≤ d ∧ d < 643*i.val-1 ∧ d ∣ 643*i.val-1))=true := by decide +kernel
    exact not_prime_of_certificate ((check ⟨k,h⟩).resolve_left pos) ((show 643*k-1=p by omega).symm ▸ hp)

theorem choices {p : ℕ} (hp : p.Prime) (lb : 223 ≤ p) (d : 7 ∣ p+1)
    (h3 : ¬3 ∣ p+1) (h5 : ¬5 ∣ p+1) (h13 : ¬13 ∣ p+1) (h31 : ¬31 ∣ p+1) (h43 : ¬43 ∣ p+1) :
    p=223 ∨ p=307 ∨ p=643 ∨ 811 ≤ p := by
  by_cases big : 811 ≤ p
  · exact Or.inr (Or.inr (Or.inr big))
  obtain ⟨k,hk⟩ := d
  have bound : k < 116 := by omega
  have check : ∀ i : Fin 116, let z:=7*i.val-1
    z<223 ∨ 3∣z+1 ∨ 5∣z+1 ∨ 13∣z+1 ∨ 31∣z+1 ∨ 43∣z+1 ∨
      z=223 ∨ z=307 ∨ z=643 ∨ ([2,3,5,7,11,13,17,19,23,37,41,229] : List ℕ).any (fun d => decide (2 ≤ d ∧ d < z ∧ d ∣ z))=true := by decide +kernel
  have hr := check ⟨k,bound⟩
  change 7*k-1<223 ∨ _ at hr
  simp only [show 7*k-1=p by omega] at hr
  rcases hr with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  · omega
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr (Or.inl hh))
  · exact (not_prime_of_certificate hh hp).elim

theorem finite_fiber (β : ℕ → ℚ) (bounds : ∀ q : ℕ, q.Prime → 1 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1)) {L : Finset ℕ} (j K : ℕ) (E : Finset ℕ)
    (hj : 3 ≤ 2^(K-1)*11^j) (hK : 1 ≤ K) (hE : ∀ q ∈ E, q.Prime)
    (hshort : ∀ k : Fin K, 1 ≤ k.val → (2^k.val*11^j-1).Prime → 2^k.val*11^j-1 ∈ E)
    (hprime : ∀ q ∈ L, q.Prime) (hf : ∀ q ∈ L, ∃ k, 1 ≤ k ∧ q+1=2^k*11^j) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ E, β q) *
      ((2^(K-1)*11^j : ℕ):ℚ)/(((2^(K-1)*11^j : ℕ):ℚ)-2) := by
  classical
  rw [mul_div_assoc]
  have pos (q) (h : q ∈ L) : 0 ≤ β q := by
    have z := (bounds q (hprime q h)).1
    have nz : 0 ≤ 1/(q:ℚ) := by positivity
    linarith
  apply split_estimate (fun q => q∈E) _ pos
  · intro T hT hs
    exact Finset.prod_le_prod_of_subset_of_one_le (fun q hq => hs q hq) (fun q hq => pos q (hT hq))
      (fun q hq _ => by
        have hb := (bounds q (hE q hq)).1
        have hn : 0 ≤ 1/(q:ℚ) := by positivity
        linarith)
  · intro T hT hs
    refine (Finset.prod_le_prod (fun q hq => pos q (hT hq))
      (fun q hq => (bounds q (hprime q (hT hq))).2)).trans (fiber_bound hj T ?_)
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
      have hb := (bounds q (hE q hq)).1
      have hn : 0 ≤ 1/(q:ℚ) := by positivity
      linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem leaf_bound (β : ℕ → ℚ) (bounds : ∀ q : ℕ, q.Prime → 1 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1)) {L : Finset ℕ} (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hL11 : ∀ q ∈ L, 11 ∣ q+1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=11) :
    let layer (j K : ℕ) (E : Finset ℕ) : ℚ :=
      (∏ q ∈ E, β q) * ((2^(K-1)*11^j : ℕ):ℚ)/(((2^(K-1)*11^j : ℕ):ℚ)-2)
    ∏ q ∈ L, β q ≤ layer 1 15 {43} * (layer 2 10 {241,967} *
    (layer 3 8 {5323} * (layer 4 3 ∅ * (161051/161048)))) := by
  intro layer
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
  have pos (q : ℕ) (h : q ∈ L) : 0 ≤ β q := by
    have hb := (bounds q (hLp q h).1).1
    have hn : 0 ≤ 1/(q:ℚ) := by positivity
    linarith
  have band (v K : ℕ) (E : Finset ℕ) (hv : 3 ≤ 2^(K-1)*11^v) (hK : 1 ≤ K)
      (hE : ∀ q ∈ E, q.Prime) (hc : ∀ t : Fin K, 1 ≤ t.val →
        (2^t.val*11^v-1).Prime → 2^t.val*11^v-1 ∈ E)
      (T : Finset ℕ) (hs : T ⊆ L) (hjv : ∀ q ∈ T, j q=v) :
      ∏ q ∈ T, β q ≤ layer v K E :=
    finite_fiber β bounds v K E hv hK hE hc (fun q hq => (hLp q (hs hq)).1)
      (fun q hq => ⟨k q,hk q (hs hq),by rw [←hjv q hq]; exact he q (hs hq)⟩)
  have h43 := (bounds 43 (by norm_num)).1
  have h241 := (bounds 241 (by norm_num)).1
  have h967 := (bounds 967 (by norm_num)).1
  have h5323 := (bounds 5323 (by norm_num)).1
  apply split_estimate (fun q => j q=1) (by dsimp [layer]; norm_num; positivity) pos
  · exact band 1 15 {43} (by decide) (by decide) (by intro q h; simp only [Finset.mem_singleton] at h; subst q; norm_num) (initial_exceptions _ _ _ (by decide +kernel))
  intro T hT h1
  apply split_estimate (fun q => j q=2) (by dsimp [layer]; norm_num; positivity) (fun q hq => pos q (hT hq))
  · exact fun U hU => band 2 10 {241,967} (by decide) (by decide)
      (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> norm_num) (initial_exceptions _ _ _ (by decide +kernel)) U (hU.trans hT)
  intro U hU h2
  apply split_estimate (fun q => j q=3) (by dsimp [layer]; norm_num; positivity) (fun q hq => pos q (hT (hU hq)))
  · exact fun V hV => band 3 8 {5323} (by decide) (by decide)
      (by intro q h; simp only [Finset.mem_singleton] at h; subst q; norm_num) (initial_exceptions _ _ _ (by decide +kernel)) V (hV.trans (hU.trans hT))
  intro V hV h3
  apply split_estimate (fun q => j q=4) (by dsimp [layer]; norm_num)
    (fun q hq => pos q (hT (hU (hV hq))))
  · exact fun W hW => band 4 3 ∅ (by decide) (by decide) (by simp)
      (initial_exceptions _ _ _ (by decide +kernel)) W (hW.trans (hV.trans (hU.trans hT)))
  intro W hW h4
  let sub := hW.trans (hV.trans (hU.trans hT))
  refine (Finset.prod_le_prod (fun q hq => pos q (sub hq))
    (fun q hq => (bounds q (hLp q (sub hq)).1).2)).trans
      ((zleaf_bound (z:=11) (by decide) 5 (by decide) W ?_).trans (by norm_num))
  intro q hq
  refine ⟨k q,j q,hk q (sub hq),?_,he q (sub hq)⟩
  have := hj q (sub hq)
  have := h1 q (hU (hV (hW hq)))
  have := h2 q (hV (hW hq))
  have := h3 q (hW hq)
  have := h4 q hq
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem restrictions {m e u t : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he6 : 6 ≤ e) (hm : 20 ≤ m) (he : e%4=2) (hm2 : m%4=2) (h13P : 13 ∉ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1)=2^(m+1)*11^e*∏ p ∈ P,p)
    (hu : u ∈ P) (ht : t ∈ P) (ne : u ≠ t) (umin : 223 ≤ u) (tmin : 3181 ≤ t)
    (d7 : 7∣u+1) (d43 : 43∣t+1) : (u=223 ∨ u=307) ∧ 127 ∈ P ∧ 241 ∈ P := by
  let B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

  let weight (wide keep127 keep241 : Bool) (p : ℕ) : ℚ :=
    if p=3 then 8/5 else if p=5 then 6/5 else if p=61 then 62/61
    else if p=31 then 64/61
    else if p=7 then (8/7)*(if wide then B 811 else B 307)
    else if p=43 then (44/43)*B 3181
    else if p=127 then (if keep127 then (128/127)*B 16000 else 1)
    else if p=241 then (if keep241 then (242/241)*B 16000 else 1)
    else if p=223 then (224/223)*B 1000
    else if p=643 then (644/643)*B 4000 else B p

  have weak_bounds (wide keep127 keep241 : Bool) {p : ℕ} (hp : p.Prime) :
      1 ≤ weight wide keep127 keep241 p ∧ weight wide keep127 keep241 p ≤ B p := by
    dsimp only [weight]
    split_ifs <;> first | subst p; norm_num [B] | skip
    have h := one_add_le_B hp.two_le
    have hn : 0 ≤ 1/(p:ℚ) := by positivity
    exact ⟨by dsimp [B]; linarith,le_rfl⟩

  have strong_bounds (wide keep127 keep241 : Bool) {p : ℕ} (hp : p.Prime)
      (k1 : p=127 → keep127=true) (k2 : p=241 → keep241=true) :
      1+1/(p:ℚ) ≤ weight wide keep127 keep241 p ∧ weight wide keep127 keep241 p ≤ B p := by
    refine ⟨?_,(weak_bounds _ _ _ hp).2⟩
    clear * - hp k1 k2
    dsimp only [weight]
    split_ifs <;> first | subst p; simp_all [B] <;> norm_num | exact one_add_le_B hp.two_le

  let layer (wide keep127 keep241 : Bool) (j K : ℕ) (E : Finset ℕ) : ℚ :=
    (∏ q ∈ E, weight wide keep127 keep241 q) * ((2^(K-1)*11^j : ℕ):ℚ)/(((2^(K-1)*11^j : ℕ):ℚ)-2)

  let leafCap (wide keep127 keep241 : Bool) : ℚ := layer wide keep127 keep241 1 15 {43} * (layer wide keep127 keep241 2 10 {241,967} *
      (layer wide keep127 keep241 3 8 {5323} * (layer wide keep127 keep241 4 3 ∅ * (161051/161048))))

  have sharp_product (wide a b : Bool) (h : wide=true ∨ a=false ∨ b=false) :
      (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*
        ((weight wide a b 3 * weight wide a b 7 * weight wide a b 31 * weight wide a b 127)*
        (2048/2047)*leafCap wide a b) < 2 := by
    clear * - h
    cases wide <;> cases a <;> cases b <;> norm_num [weight,B,leafCap,layer] at *

  classical
  let wide := decide (u≠223 ∧ u≠307)
  let a := decide (127 ∈ P)
  let b := decide (241 ∈ P)
  let W := weight wide a b
  have hK := prime_dvd_prime_pow (e:=e) (z:=11) (by decide)
  have nz : ∀ {c : ℕ}, c≠11 → c ∉ ({11} : Finset ℕ) := by simp
  obtain ⟨s1,s2,s3,s4,_,_,_,s8⟩ := facts hP hK E
  obtain ⟨d61,m61,_⟩ := z11_61_31 hP he E
  have d5 := five_dvd_two_pow_add_one hm2
  have m5 := s2 5 (by decide) (by decide) (nz (by decide)) d5
  have cand := choices (hP u hu).1 umin d7
    (fun d => (show u≠5 by omega) (s3 3 (by decide) (by decide) (nz (by decide)) u hu 5 m5 d (by decide)))
    (s4 5 (by decide) (by decide) (nz (by decide)) d5 u hu)
    (fun d => h13P (s1 13 (by decide) (by decide) (nz (by decide)) u hu d))
    (fun d => (show u≠61 by omega) (s3 31 (by decide) (by decide) (nz (by decide)) u hu 61 m61 d (by decide)))
    (fun d => ne (s3 43 (by decide) (by decide) (nz (by decide)) u hu t ht d d43))
  have hb {p : ℕ} (hp : p ∈ P) : 1+1/(p:ℚ) ≤ W p ∧ W p ≤ B p := by
    apply strong_bounds _ _ _ (hP p hp).1
    · rintro rfl; exact decide_eq_true hp
    · rintro rfl; exact decide_eq_true hp
  have bound {p k : ℕ} (hp : p ∈ P) (hk : 2 ≤ k) (hkp : k ≤ p) : W p ≤ B k :=
    (hb hp).2.trans (B_anti hk hkp)
  have wu : W u ≤ if wide then B 811 else B 307 := by
    rcases cand with rfl|rfl|rfl|h811
    · norm_num [W,weight,wide,B]
    · norm_num [W,weight,wide,B]
    · norm_num [W,weight,wide,B]
    · have hw : wide=true := decide_eq_true (by constructor <;> omega)
      simp only [hw,ite_true,eq_self]
      exact bound hu (by decide) h811
  by_contra hnot
  have trouble : wide=true ∨ a=false ∨ b=false := by
    by_cases hs : u=223 ∨ u=307
    · by_cases h127 : 127 ∈ P
      · exact Or.inr (Or.inr (decide_eq_false (fun h241 => hnot ⟨hs,h127,h241⟩)))
      · exact Or.inr (Or.inl (decide_eq_false h127))
    · exact Or.inl (decide_eq_true ⟨fun h => hs (Or.inl h),fun h => hs (Or.inr h)⟩)
  apply graham_contra_six (z:=11) hP (by decide) hm he6 E W (fun _ hp => hb hp) _
    (by exact ⟨(weak_bounds _ _ _ (by decide : Nat.Prime 3)).1,(weak_bounds _ _ _ (by decide : Nat.Prime 7)).1, (weak_bounds _ _ _ (by decide : Nat.Prime 31)).1,(weak_bounds _ _ _ (by decide : Nat.Prime 127)).1⟩) (fun L hL hs _ => leaf_bound W (fun q hq => weak_bounds wide a b hq) hL hs)
    (sharp_product _ _ _ trouble)
  intro p hp c hc hcd hmin hne
  by_cases small : c ∈ ({3,5,61,31,7,43,127,241,223,643} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [s3 3 (by decide) (by decide) (nz (by decide)) p hp 5 m5 hcd (by decide)]
      norm_num [W,weight]
    · exact absurd hcd (s4 5 (by decide) (by decide) (nz (by decide)) d5 p hp)
    · exact absurd hcd (s8 61 (by decide) (by decide) (nz (by decide)) d61 p hp)
    · rw [s3 31 (by decide) (by decide) (nz (by decide)) p hp 61 m61 hcd (by decide)]
      norm_num [W,weight]
    · rw [s3 7 (by decide) (by decide) (nz (by decide)) p hp u hu hcd d7]
      change (1+1/(7:ℚ))*W u ≤ (8/7)*(if wide then B 811 else B 307)
      rw [show (1+1/(7:ℚ))=8/7 by norm_num]
      exact mul_le_mul_of_nonneg_left wu (by norm_num)
    · rw [s3 43 (by decide) (by decide) (nz (by decide)) p hp t ht hcd d43]
      change (1+1/(43:ℚ))*W t ≤ (44/43)*B 3181
      have h := bound ht (by decide : 2 ≤ 3181) tmin
      rw [show (1+1/(43:ℚ))=44/43 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    · have h := bound hp (by decide : 2 ≤ 16000) (large_parent (Or.inl rfl) (hP p hp).1 hcd hmin)
      have ha : a=true := decide_eq_true hc
      change (1+1/(127:ℚ))*W p ≤ (if a then (128/127)*B 16000 else 1)
      simp only [ha,ite_true,eq_self]
      rw [show (1+1/(127:ℚ))=128/127 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    · have h := bound hp (by decide : 2 ≤ 16000) (large_parent (Or.inr rfl) (hP p hp).1 hcd hmin)
      have h'b : b=true := decide_eq_true hc
      change (1+1/(241:ℚ))*W p ≤ (if b then (242/241)*B 16000 else 1)
      simp only [h'b,ite_true,eq_self]
      rw [show (1+1/(241:ℚ))=242/241 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    · have h := bound hp (by decide : 2 ≤ 1000) ((parent_floor (hP p hp).1 hcd (Or.inl rfl)).1 rfl)
      change (1+1/(223:ℚ))*W p ≤ (224/223)*B 1000
      rw [show (1+1/(223:ℚ))=224/223 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    · have h := bound hp (by decide : 2 ≤ 4000) ((parent_floor (hP p hp).1 hcd (Or.inr rfl)).2 rfl)
      change (1+1/(643:ℚ))*W p ≤ (644/643)*B 4000
      rw [show (1+1/(643:ℚ))=644/643 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
  · have hw : W c=B c := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at small
      simp [W,weight,small.1,small.2.1,small.2.2.1,small.2.2.2.1,small.2.2.2.2.1,
        small.2.2.2.2.2.1,small.2.2.2.2.2.2.1,small.2.2.2.2.2.2.2.1,
        small.2.2.2.2.2.2.2.2.1,small.2.2.2.2.2.2.2.2.2]
    exact (hne hw).elim

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max 20 (max A B),?_⟩
  intro n hn hu he6 he hm h20 h28 hn7 hn13 hn43 hex
  by_cases hbig : 20 ≤ padicValNat 2 n
  swap
  · exact (show padicValNat 2 n ≤ 20 by omega).trans (le_max_left _ _)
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
  have pf {q : ℕ} (h : q ∈ P) : q ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  have ne11 {q : ℕ} (h : q ∈ P) : q ≠ 11 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp h).2
  have simple {q : ℕ} (h : q ∈ P) : n.factorization q=1 := hs (pf h) (hP q h).2 (ne11 h)
  have mem {q : ℕ} (hq : q ∈ n.primeFactors) (h : 11<q) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hq⟩,by simpa only [Finset.mem_singleton] using (show q≠11 by omega)⟩
  obtain ⟨p,hp,t,ht,hne,ep,et,pmin,tmin,d7,d43,not7⟩ := hex
  have h13 : 13 ∉ P := fun h => hn13 (Nat.dvd_of_mem_primeFactors (pf h))
  obtain ⟨hcases,m127,m241⟩ := restrictions hP he6 hbig he hm h13 E (mem hp (by omega)) (mem ht (by omega)) hne pmin tmin d7 d43
  have hK := prime_dvd_prime_pow (e:=n.factorization 11) (z:=11) (by decide)
  have nz : ∀ {c : ℕ}, c≠11 → c ∉ ({11} : Finset ℕ) := by simp
  obtain ⟨s1,s2,s3,_,_,_,s7,_⟩ := facts hP hK E
  have m5 := s2 5 (by decide) (by decide) (nz (by decide)) (five_dvd_two_pow_add_one hm)
  have h29 : 29 ∉ P := fun h => (by decide : 29≠5)
    (s3 3 (by decide) (by decide) (nz (by decide)) 29 h 5 m5 (by decide) (by decide))
  obtain ⟨e3,e5,e7,e22⟩ := exponent_restrictions he he6 h13 h29
    (fun q hq h2 h11 hd => s7 q hq h2 (nz h11) (by simpa only [Nat.add_comm] using hd))
    (fun q hq h2 h11 => s1 q hq h2 (nz h11))
  obtain ⟨x,hx,dx⟩ := simple_donor (by decide : Nat.Prime 127) (by decide) m127 hm he E
  have dy : ∃ y ∈ P, 241 ∣ y+1 := by
    have dv : 241 ∣ 2^(padicValNat 2 n+1)*11^n.factorization 11*∏ q ∈ P,q :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) m241) _
    rw [←E] at dv
    have pp : Nat.Prime 241 := by norm_num
    rcases pp.dvd_mul.mp dv with h|h
    · rcases pp.dvd_mul.mp h with h|h
      · exact False.elim ((outside_seed_241 hm).1 h)
      · exact False.elim ((outside_seed_241 he).2 (by simpa only [Nat.add_comm] using h))
    · exact (Prime.dvd_finsetProd_iff pp.prime _).mp h
  obtain ⟨y,hy,dy⟩ := dy
  have dv127 := Nat.dvd_of_mem_primeFactors (pf m127)
  have dv241 := Nat.dvd_of_mem_primeFactors (pf m241)
  have dp := Nat.dvd_of_mem_primeFactors hp
  rcases hcases with rfl|rfl
  · exact (ha n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 dp dv127 dv241
      ⟨t,ht,et,tmin,d43,not7⟩ ⟨x,pf hx,simple hx,dx⟩ ⟨y,pf hy,simple hy,dy⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 dp dv127 dv241
      ⟨t,ht,et,tmin,d43,not7⟩ ⟨x,pf hx,simple hx,dx⟩ ⟨y,pf hy,simple hy,dy⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1
