import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
# Small primes forced by the unitary abundancy
For the unique repeated odd prime 5, the simple primes supplying 3 determine
two residual cases. If one is below 5000, the binary exponent must be 2
modulo 4. Otherwise 3, 7, 13, 19, 31, 37 and 61 are compulsory for large
binary exponent. The bounds use up to three steps of a supplier chain and
two geometric estimates for the endpoints outside the finite table.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
open Finset


private def envelope (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

/-- The smooth endpoints outside a rectangle can be bounded one exponent at a time. -/
private theorem smoothStrip {L : Finset ℕ} {v J : ℕ} (hJ : 4 ≤ v * 5^J)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ J ≤ j ∧ q+1 = 2^k * (v * 5^j)) :
    ∏ q ∈ L, envelope q ≤ ((v : ℚ)*5^J) / ((v : ℚ)*5^J-3) := by
  classical
  choose! K I spec using form
  have big (q) (hq : q ∈ L) : 4 ≤ v * 5 ^ I q :=
    hJ.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide) (spec q hq).2.1))
  rw [← Finset.prod_fiberwise_of_maps_to (g := I) (t := L.image I)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have fiber (j) (hj : j ∈ L.image I) :
      ∏ q ∈ L.filter (fun q => I q = j), envelope q ≤
        ((v : ℚ)*5^j) / ((v : ℚ)*5^j-2) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have est := fiber_bound (u := v * 5^I q) (by have := big q hq; omega)
      (L.filter (fun p => I p = I q)) (fun p hp => by
        obtain ⟨hpL,he⟩ := Finset.mem_filter.mp hp
        exact ⟨K p,(spec p hpL).1, he ▸ (spec p hpL).2.2⟩)
    simpa [envelope] using est
  apply (Finset.prod_le_prod (fun j hj => Finset.prod_nonneg fun q hq => ?_) fiber).trans
  · have hg := geom_bound (z := 5) (c := 2) (v := v) (by decide) _ (L.image I) J rfl hJ
      (fun j hj => by obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj; exact (spec q hq).2.1)
    norm_num at hg ⊢
    exact hg
  · have hqL := (Finset.mem_filter.mp hq).1
    have h1 := spec q hqL
    have h2 := big q hqL
    have h3 : 1 ≤ 2^K q := Nat.one_le_pow _ _ (by decide)
    have h4 := Nat.mul_le_mul_right (v*5^I q) h3
    exact B_nonneg (by omega)

private def headPrimes : Finset ℕ :=
  {3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,12799,79999}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem smallSmooth {q k j : ℕ} (hq : q.Prime) (_h5 : q ≠ 5) (_hk : 1 ≤ k)
    (hk' : k ≤ 10) (hj : j < 5) (he : q+1 = 2^k*5^j) : q ∈ headPrimes := by
  let witnesses : List ℕ := [2,3,7,11,17,19,23,31]
  have cert : ∀ k : Fin 11, ∀ j : Fin 5,
      let p := 2^k.val*5^j.val-1
      p ∈ headPrimes ∨ p ≤ 1 ∨ witnesses.any (fun r => 1 < r && r < p && p % r == 0) := by
    decide +kernel
  have eq : 2^k*5^j-1 = q := by omega
  have h := cert ⟨k,by omega⟩ ⟨j,hj⟩
  change 2^k*5^j-1 ∈ headPrimes ∨ _ at h
  simp only [eq] at h
  rcases h with h|h|h
  · exact h
  · have := hq.two_le; omega
  · obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hr.2) with h | h <;> omega

private theorem leafTable {P L : Finset ℕ} (hLP : L ⊆ P)
    (hp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q+1 = 2^k * 5^j)
    (β : ℕ → ℚ) (hb : ∀ q ∈ L, 1 ≤ β q ∧ β q ≤ envelope q)
    (hall : ∀ q ∈ headPrimes, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ headPrimes.filter (· ∈ P), β q) * (1024/1021) * (3125/3122) := by
  classical
  choose! K I spec using form
  let A := L.filter (fun q => I q < 5)
  let B := A.filter (fun q => K q ≤ 10)
  have bh : B ⊆ headPrimes.filter (· ∈ P) := by
    intro q hq
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp (show q ∈ A.filter _ from hq)
    obtain ⟨hl,hj⟩ := Finset.mem_filter.mp (show q ∈ L.filter _ from ha)
    exact Finset.mem_filter.mpr ⟨smallSmooth (hp q hl).1 (hp q hl).2.2
      (spec q hl).1 hk hj (spec q hl).2,(hLP hl)⟩
  have bEst := Finset.prod_le_prod_of_subset_of_one_le (f := β) bh
    (fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp (bh hq)).1))
    (fun q hq _ => hall q (Finset.mem_filter.mp hq).1)
  have est {T : Finset ℕ} (hT : T ⊆ L) : ∏ q ∈ T, β q ≤ ∏ q ∈ T, envelope q :=
    Finset.prod_le_prod (fun q hq => (zero_le_one.trans (hb q (hT hq)).1)) (fun q hq => (hb q (hT hq)).2)
  have stripK : ∏ q ∈ A.filter (fun q => ¬ K q ≤ 10), β q ≤ 1024/1021 := by
    apply (est ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
    have h := smoothStrip (L := A.filter (fun q => ¬ K q ≤ 10)) (v:=1024) (J:=0) (by decide)
      (fun q hq => by
        obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hq
        have hl := (Finset.mem_filter.mp (show q ∈ L.filter _ from ha)).1
        refine ⟨K q-10,I q,by omega,Nat.zero_le _,?_⟩
        rw [(spec q hl).2]
        have ek : K q = (K q - 10) + 10 := by omega
        conv_lhs => rw [ek, pow_add]
        ring)
    norm_num at h ⊢
    exact h
  have stripJ : ∏ q ∈ L.filter (fun q => ¬ I q < 5), β q ≤ 3125/3122 := by
    apply (est (Finset.filter_subset _ _)).trans
    have h := smoothStrip (L := L.filter (fun q => ¬ I q < 5)) (v:=1) (J:=5) (by decide)
      (fun q hq => by
        obtain ⟨hl,hj⟩ := Finset.mem_filter.mp hq
        exact ⟨K q,I q,(spec q hl).1,by omega,by simpa using (spec q hl).2⟩)
    norm_num at h ⊢
    exact h
  have nn {T : Finset ℕ} (hT : T ⊆ L) : 0 ≤ ∏ q ∈ T, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hb q (hT hq)).1
  have headnn : 0 ≤ ∏ q ∈ headPrimes.filter (· ∈ P), β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1)
  have s1 := Finset.prod_filter_mul_prod_filter_not L (fun q => I q < 5) β
  have s2 := Finset.prod_filter_mul_prod_filter_not A (fun q => K q ≤ 10) β
  change (∏ q ∈ B, β q) * _ = ∏ q ∈ A, β q at s2
  change (∏ q ∈ A, β q) * _ = _ at s1
  rw [← s1, ← s2]
  exact mul_le_mul (mul_le_mul bEst stripK (nn ((Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))) headnn) stripJ (nn (Finset.filter_subset _ _)) (by positivity)

private def unitFactor (q : ℕ) : ℚ := 1 + 1/(q:ℚ)

private def eligible (o : Bool) (D : Finset ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 5 ∧ p ∉ D ∧ ¬ 9 ∣ p+1 ∧ (o = true → 3 ∣ p+1 → 5000 ≤ p)
private instance (o : Bool) (D : Finset ℕ) (p : ℕ) : Decidable (eligible o D p) := by
  unfold eligible
  infer_instance

/-- For multipliers below 14, inspect the possible supplying primes individually.
Above that threshold, the decreasing envelope bounds the entire remaining chain. -/
private def ceilingWeight (o : Bool) (D : Finset ℕ) (q : ℕ) (w : ℕ → ℚ) : ℚ :=
  max (envelope (14*q-1)) ((Finset.univ : Finset (Fin 14)).sup' Finset.univ_nonempty
    (fun i => let p := q*i.val-1; if 2 ≤ i.val ∧ eligible o D p then w p else 1))

private def chainWeight (o : Bool) (D : Finset ℕ) : ℕ → ℕ → ℚ
  | 0, q => envelope q
  | d+1, q =>
    if 350 < q then envelope q else
    if o = true ∧ q = 3 then unitFactor q * envelope 5000 else
    min (chainWeight o D d q) (unitFactor q * ceilingWeight o D q (chainWeight o D d))

private lemma basic (o : Bool) (D : Finset ℕ) (d q : ℕ) (hq : 2 ≤ q) :
    unitFactor q ≤ chainWeight o D d q ∧ chainWeight o D d q ≤ envelope q := by
  have upper := one_add_le_B hq
  change unitFactor q ≤ envelope q at upper
  induction d with
  | zero => exact ⟨upper,le_rfl⟩
  | succ d ih =>
    simp only [chainWeight]
    split
    · exact ⟨upper,le_rfl⟩
    split
    · obtain ⟨_,rfl⟩ := ‹o = true ∧ q = 3›
      decide +kernel
    · have t := one_add_le_B (p:=14*q-1) (by omega)
      have b : (1:ℚ) ≤ envelope (14*q-1) :=
        (le_add_of_nonneg_right (by positivity)).trans t
      have u : 0 ≤ unitFactor q := by unfold unitFactor; positivity
      exact ⟨le_min ih.1 (le_mul_of_one_le_right u (b.trans (le_max_left _ _))),
        (min_le_left _ _).trans ih.2⟩

private lemma decreases (o : Bool) (D : Finset ℕ) (d p : ℕ) (hp : 2 ≤ p) :
    chainWeight o D (d+1) p ≤ chainWeight o D d p := by
  simp only [chainWeight]
  split
  · rename_i h
    cases d <;> simp [chainWeight,h]
  split
  · obtain ⟨rfl,rfl⟩ := ‹o = true ∧ p = 3›
    cases d with
    | zero => change unitFactor 3 * envelope 5000 ≤ envelope 3; decide +kernel
    | succ d => simp [chainWeight]
  · exact min_le_left _ _

private lemma edgeWeight {o : Bool} {D : Finset ℕ} {p q : ℕ}
    (ep : eligible o D p) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p+1) (d : ℕ) :
    unitFactor q * chainWeight o D d p ≤ chainWeight o D d q := by
  have mult := two_mul_le hq hq2 ep.1 hp2 hd
  have u : 0 ≤ unitFactor q := by unfold unitFactor; positivity
  induction d with
  | zero => exact B_step hq.two_le mult
  | succ d ih =>
    have back := decreases o D d p ep.1.two_le
    have bounded := (basic o D (d+1) p ep.1.two_le).2
    change _ ≤ (if 350 < q then _ else if o = true ∧ q = 3 then _ else _) 
    split
    · exact (mul_le_mul_of_nonneg_left bounded u).trans (B_step hq.two_le mult)
    split
    · obtain ⟨ho,rfl⟩ := ‹o = true ∧ q = 3›
      exact mul_le_mul_of_nonneg_left (bounded.trans (B_anti (by decide) (ep.2.2.2.2 ho hd))) u
    · refine le_min ((mul_le_mul_of_nonneg_left back u).trans ih) (mul_le_mul_of_nonneg_left ?_ u)
      obtain ⟨i,hi⟩ := hd
      by_cases high : 14 ≤ i
      · have big : 14*q-1 ≤ p := by
          have := Nat.mul_le_mul_left q high
          rw [Nat.mul_comm 14 q]; omega
        exact (bounded.trans (B_anti (by have := hq.two_le; omega) big)).trans (le_max_left _ _)
      · have small : 2 ≤ i := by
          by_contra! hi'
          have := Nat.mul_le_mul_left q (show i ≤ 1 by omega)
          simp only [Nat.mul_one] at this
          have := hq.two_le
          omega
        have eq : q*i-1=p := by omega
        unfold ceilingWeight
        apply back.trans
        apply le_trans _ (le_max_right _ _)
        apply Finset.le_sup'_of_le _ (b:=(⟨i,by omega⟩ : Fin 14)) (Finset.mem_univ _)
        simp [eq,small,ep]

/-- Every simple odd prime supplying 3 is at least 5000. -/
private def Distant (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p+1 → 5000 ≤ p

private def testBound (o : Bool) (D : Finset ℕ) (depth : ℕ) : ℚ :=
  ((4097/4096)*(10001/10000)) *
    (((∏ q ∈ headPrimes \ D, chainWeight o D depth q)*(1024/1021))*(3125/3122))

/-- A finite upper bound below two certifies that at least one prime in D occurs. -/
private theorem certify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : 6 ≤ n.factorization 5) (hm : 12 ≤ padicValNat 2 n)
    (o : Bool) (ho : o=true → Distant n)
    (D : Finset ℕ) (depth : ℕ) (test : testBound o D depth < 2) :
    ∃ q ∈ D, q ∣ n := by
  classical
  by_contra! absent
  let P := (n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({5} : Finset ℕ)
  let m := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨hp,h5,E⟩ := setup hn hs
  change 5 ∉ P at h5
  have dvd {q} (h : q ∈ P) := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  obtain ⟨_,_,_,noBinary,_,noSquare,_,_⟩ := facts hp (hK5 e) E
  have allowed (p) (h : p ∈ P) : eligible o D p :=
    ⟨(hp p h).1,fun eq => h5 (eq ▸ h), fun hd => absent p hd (dvd h),
      noSquare 3 (by decide) (by decide) (by decide) p h,
      fun oo => ho oo p (hp p h).1 (hp p h).2 (fun eq => h5 (eq ▸ h)) (dvd h)⟩
  let w := chainWeight o D depth
  obtain ⟨L,sub,smooth,ineq⟩ := master_gen hp (hK5 e) (by positivity) E w
    (fun p h => basic o D depth p (hp p h).1.two_le)
    (fun p ph q qh hd _ _ => edgeWeight (allowed p ph) (hp p ph).2 (hp q qh).1 (hp q qh).2 hd depth)
  have form (q) (h : q ∈ L) : ∃ k j : ℕ, 1 ≤ k ∧ q+1=2^k*5^j := by
    obtain ⟨a,b,hab⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=5) (by omega)
      (fun c hc h2 hd => Finset.mem_singleton.mp (smooth q h c hc h2 hd))
    refine ⟨a,b,?_,hab⟩
    have oddq := (hp q (sub h)).1.odd_of_ne_two (hp q (sub h)).2
    by_contra! ha
    have : a = 0 := by omega
    rw [this,pow_zero,one_mul] at hab
    have odd5 := (show Odd (5:ℕ) by decide).pow (n:=b)
    rw [← hab] at odd5
    obtain ⟨x,hx⟩ := oddq
    obtain ⟨y,hy⟩ := odd5
    omega
  have w1 (q) (ql : 2 ≤ q) : 1 ≤ w q :=
    (le_add_of_nonneg_right (by positivity)).trans (basic o D depth q ql).1
  have head (q) (hq : q ∈ headPrimes) : 1 ≤ w q := by
    apply w1
    simp only [headPrimes,Finset.mem_insert,Finset.mem_singleton] at hq
    omega
  have tab := leafTable (P:=P) sub
    (fun q h => ⟨(hp q (sub h)).1,(hp q (sub h)).2,fun eq => h5 (eq ▸ sub h)⟩)
    form w (fun q h => ⟨w1 q (hp q (sub h)).1.two_le,(basic o D depth q (hp q (sub h)).1.two_le).2⟩) head
  have drop : ∏ q ∈ headPrimes.filter (· ∈ P), w q ≤ ∏ q ∈ headPrimes \ D, w q := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro q hq
      obtain ⟨qh,qp⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_sdiff.mpr ⟨qh,fun hd => absent q hd (dvd qp)⟩
    · exact fun q h => zero_le_one.trans (head _ (Finset.mem_filter.mp h).1)
    · exact fun q h _ => head _ (Finset.mem_sdiff.mp h).1
  have two : 1+1/(2:ℚ)^m ≤ 4097/4096 := by
    have lim : (4096:ℚ) ≤ 2^m := pow_le_pow_right₀ (a:=(2:ℚ)) (by norm_num) (show 12 ≤ m from hm)
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4096) lim
    linarith
  have five : ((1+5^e : ℕ) : ℚ) / ((5^e : ℕ) : ℚ) ≤ 10001/10000 := by
    have lim := Nat.pow_le_pow_right (by decide : 0<5) (show 6 ≤ e from he)
    have lim' : (10000:ℚ) ≤ (5^e : ℕ) := by exact_mod_cast (show 10000 ≤ 5^e by norm_num at lim; omega)
    push_cast at lim' ⊢
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have pre := mul_le_mul two five (by positivity) (by norm_num)
  have nn : 0 ≤ ∏ q ∈ L, w q := Finset.prod_nonneg fun q h => zero_le_one.trans (w1 q (hp q (sub h)).1.two_le)
  have need := ineq.trans (mul_le_mul pre tab nn (by norm_num))
  change ((4097/4096)*(10001/10000):ℚ)*(((∏ q ∈ headPrimes \ D, w q)*(1024/1021))*(3125/3122)) < 2 at test
  linarith
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma all_3 : testBound false {3} 1 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma all_7 : testBound false {7} 2 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma all_11_19 : testBound false {11,19} 2 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma all_13_19 : testBound false {13,19} 3 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma odd_13 : testBound true {13} 1 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma odd_19 : testBound true {19} 2 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma odd_31 : testBound true {31} 2 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma odd_37 : testBound true {37} 2 < 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma odd_61 : testBound true {61} 3 < 2 := by decide +kernel

/-- The sharpened list of compulsory factors applies whenever the simple primes
supplying 3 are at least 5000. -/
theorem forcedFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : 6 ≤ n.factorization 5) (hm : 12 ≤ padicValNat 2 n) :
    3 ∣ n ∧ 7 ∣ n ∧ (11 ∣ n ∨ 19 ∣ n) ∧ (13 ∣ n ∨ 19 ∣ n) ∧
      (Distant n → 13 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 37 ∣ n ∧ 61 ∣ n) := by
  have anyCase := certify hn hs he hm false (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [or_and_right,exists_or] using anyCase {3} 1 all_3
  · simpa [or_and_right,exists_or] using anyCase {7} 2 all_7
  · simpa [or_and_right,exists_or] using anyCase {11,19} 2 all_11_19
  · simpa [or_and_right,exists_or] using anyCase {13,19} 3 all_13_19
  · intro ho
    have oddCase := certify hn hs he hm true (fun _ => ho)
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa using oddCase {13} 1 odd_13
    · simpa using oddCase {19} 2 odd_19
    · simpa using oddCase {31} 2 odd_31
    · simpa using oddCase {37} 2 odd_37
    · simpa using oddCase {61} 3 odd_61


/-- When the binary exponent is a multiple of 2^20, a prime dividing the binary
numerator is 2 modulo 3 and 1 modulo 2^21. Its successor supplies the only
factor of 3. -/
theorem highBinaryPrime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (hm : 2^20 ∣ padicValNat 2 n) :
    Distant n ∧ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 2^padicValNat 2 n+1 ∧
      q%3=2 ∧ 2^21 ∣ q-1 ∧ ¬ 9 ∣ q+1 := by
  let m := padicValNat 2 n
  obtain ⟨k,hk⟩ := hm
  change m=2^20*k at hk
  have res : (2^m+1)%3=2 := by
    have even : m = 2*(2^19*k) := by rw [hk]; ring
    rw [even,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,qp,qd,qr⟩ := exists_prime_mod3 _ res
  have qt : q ≠ 2 := by
    intro h
    subst q
    by_cases h0 : m=0
    · have ha := one_le_padicValNat_of_dvd (p:=2) hn.2.ne'
          (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
      change 1 ≤ m at ha
      omega
    · have := dvd_pow_self 2 h0
      omega
  let : Fact q.Prime := ⟨qp⟩
  have nz : (2 : ZMod q) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    exact qt ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left qp.ne_one)
  have neg : (-1 : ZMod q) ≠ 1 := by
    intro h
    apply nz
    linear_combination -h
  have hpow : ((2:ZMod q)^k)^(2^20) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr qd
    change ((2^m+1:ℕ):ZMod q)=0 at h
    push_cast at h
    rw [←pow_mul,mul_comm,←hk]
    exact eq_neg_of_add_eq_zero_left h
  have order : orderOf ((2:ZMod q)^k)=2^(20+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=20) (by rw [hpow]; exact neg)
      (by rw [pow_succ,pow_mul,hpow]; norm_num)
  have nz' : (2:ZMod q)^k ≠ 0 := pow_ne_zero _ nz
  have period := ZMod.orderOf_dvd_card_sub_one nz'
  rw [order] at period
  have qlarge := Nat.le_of_dvd (show 0<q-1 by have := qp.two_le; omega) period
  have q5 : q ∉ ({5} : Finset ℕ) := by simp; omega
  obtain ⟨hp,_,E⟩ := setup hn hs
  obtain ⟨_,fromBinary,unique,_,_,noSquare,_,_⟩ := facts hp (hK5 (n.factorization 5)) E
  have qm := fromBinary q qp qt q5 qd
  have qn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp qm).1)
  refine ⟨?_,q,qp,qn,qd,qr,period,noSquare 3 (by decide) (by decide) (by decide) q qm⟩
  intro p pp p2 p5 pn supplies
  have elem : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩⟩,by simpa using p5⟩
  have eq := unique 3 (by decide) (by decide) (by decide) p elem q qm supplies (by omega)
  omega

private lemma liftSieve {m : ℕ} (four : 4 ∣ m) (sieve : (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      m % 2 ^ (r + 1) ≠ 2 ^ r)) : 2^20 ∣ m := by
  have advance {d : ℕ} (dp : 0 < d) (dm : d ∣ m) (mask : m % (2*d) ≠ d) : 2*d ∣ m := by
    obtain ⟨k,hk⟩ := dm
    rcases Nat.even_or_odd k with ⟨l,hl⟩ | ⟨l,hl⟩
    · exact ⟨l,by rw [hk,hl]; ring⟩
    · exfalso
      apply mask
      rw [hk,hl,show d*(2*l+1)=d+(2*d)*l by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have lift (j : ℕ) (hj : j ≤ 18) : 2^(j+2) ∣ m := by
    induction j with
    | zero => exact four
    | succ j ih =>
      have mem : ∀ i : Fin 18, i.val+2 ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ) := by decide +kernel
      have step := sieve (j+2) (mem ⟨j,by omega⟩)
      rw [pow_succ, mul_comm _ 2] at step ⊢
      exact advance (by positivity) (ih (by omega)) step
  exact lift 18 le_rfl

private lemma oddDistant {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (odd : padicValNat 2 n % 2=1) : Distant n := by
  obtain ⟨hp,_,E⟩ := setup hn hs
  obtain ⟨_,_,_,clash,_,_,_,_⟩ := facts hp (hK5 (n.factorization 5)) E
  intro p pp p2 p5 pn supplies
  have elem : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩⟩,by simpa using p5⟩
  exact (clash 3 (by decide) (by decide) (by decide) (three_dvd_two_pow_add_one odd) p elem supplies).elim

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p+1 → 5000 ≤ p) → 3 ∣ n → 7 ∣ n → 13 ∣ n → 19 ∣ n → 31 ∣ n → 37 ∣ n → 61 ∣ n →
    (4 ∣ padicValNat 2 n → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 2^padicValNat 2 n+1 ∧ q%3=2 ∧ 2^21 ∣ q-1 ∧ ¬ 9 ∣ q+1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ n ∧ 3 ∣ p+1 ∧ p < 5000) → padicValNat 2 n % 4 = 2 → 3 ∣ n → 7 ∣ n →
    (11 ∣ n ∨ 19 ∣ n) → (13 ∣ n ∨ 19 ∣ n) → padicValNat 2 n ≤ A

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A,distantBound⟩ ⟨B,nearBound⟩
  refine ⟨max 11 (max A B),?_⟩
  intro n hn hs he hev sieve oddA mod14 fermat core e4 d313 d157 d79 mod52
  by_cases big : 12 ≤ padicValNat 2 n
  · obtain ⟨th,sev,first,second,rest⟩ := forcedFactors hn hs ((by decide : 6 ≤ 284).trans he) big
    have high (h : 4 ∣ padicValNat 2 n) := highBinaryPrime hn hs (liftSieve h fermat)
    by_cases dist : Distant n
    · obtain ⟨a,b,c,d,e⟩ := rest dist
      have := distantBound n hn hs he hev sieve oddA mod14 fermat core e4 d313 d157 d79 mod52 dist th sev a b c d e
        (fun h => (high h).2)
      exact this.trans ((le_max_left A B).trans (le_max_right _ _))
    · have notOdd : padicValNat 2 n % 2 ≠ 1 := fun h => dist (oddDistant hn hs h)
      have notFour : ¬ 4 ∣ padicValNat 2 n := fun h => dist (high h).1
      unfold Distant at dist
      push Not at dist
      have mod4 : padicValNat 2 n % 4 = 2 := by
        clear * - notOdd notFour
        omega
      have := nearBound n hn hs he hev sieve oddA mod14 fermat core e4 d313 d157 d79 mod52 dist mod4 th sev first second
      exact this.trans ((le_max_right A B).trans (le_max_right _ _))
  · exact (Nat.le_of_lt_succ (lt_of_not_ge big)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3
