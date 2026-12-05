import OMAStatements.S_oeis_a256908

/-!
# Fixed points and row frequencies of the prime-index sieve

Michel Lagneau's OEIS A256908 assigns a(n) to the earliest row j for which p_j divides n−j, where p_j is the j-th prime. The open conjecture asks whether infinitely many labels occur at their own index.

* The fixed points have zero upper Banach density. For every D there is an additive C independent of the starting point such that D times the number of fixed points in ANY interval of X consecutive indices is at most X+C. Every prefix reappears periodically in arbitrarily distant fixed-point-free intervals.
* For each row j≥1 the exact number of occurrences in every sufficiently late block of length P_j=∏_{i≤j}p_i is ∏_{i<j}(p_i−1). The exact row frequencies and their uniform limiting version follow by the Chinese remainder theorem. Every row j≥2 occurs at 2q for arbitrarily large primes q, via Dirichlet's theorem.
* Despite these positive individual row frequencies, the mean row label tends to infinity uniformly over all long intervals. An elementary product estimate uses only that odd prime gaps are at least two.
* At every nonfixed positive n, a(n)≤π(n−a(n)). Chebyshev's bound forces a(n)/n to zero off the diagonal. Infinitely many spikes of any fixed positive proportional size are therefore equivalent to the original conjecture; H1 is discharged unconditionally and H2 is the remaining question.

The full infinitude statement remains open. Source: https://oeis.org/A256908 . Credit to Michel Lagneau for the sequence and conjecture. These are unconditional structural and distributional results for the registered sequence, without a claim of historical priority.
-/

namespace OMA.A256908
open OMA.S_oeis_a256908 Finset

/-- Rows are numbered from zero here; the label printed by row i is i+1. -/
private noncomputable abbrev primeAt (i : ℕ) := Nat.nth Nat.Prime i

private def marks (i n : ℕ) : Prop := n ≡ i+1 [MOD primeAt i]

private noncomputable def period (k : ℕ) := ∏ i ∈ range k, primeAt i

theorem prime_at (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

theorem period_pos (k : ℕ) : 0 < period k :=
  Finset.prod_pos (fun i _ => (prime_at i).pos)

theorem period_dvd {i k : ℕ} (h : i < k) : primeAt i ∣ period k :=
  Finset.dvd_prod_of_mem _ (mem_range.mpr h)

theorem mark_iff {i n : ℕ} (h : i < n) : marks i n ↔ primeAt i ∣ n-(i+1) := by
  constructor
  · exact fun e => (Nat.modEq_iff_dvd' (by omega)).mp e.symm
  · exact fun e => ((Nat.modEq_iff_dvd' (by omega)).mpr e).symm

theorem row_spec {n : ℕ} (hn : 0 < n) :
    1 ≤ a n ∧ a n ≤ n ∧ (primeAt (a n-1)) ∣ n-a n := by
  change a n ∈ {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ primeAt (j-1) ∣ n-j}
  apply Nat.sInf_mem
  exact ⟨n,hn,le_rfl,by simp⟩

theorem row_le {i n : ℕ} (hi : i < n) (hit : marks i n) : a n ≤ i+1 :=
  Nat.sInf_le ⟨by omega,by omega,by simpa using (mark_iff hi).mp hit⟩

theorem row_iff {i n : ℕ} (h : i < n) :
    a n=i+1 ↔ marks i n ∧ ∀ j < i, ¬marks j n := by
  obtain ⟨pos,le,dvd⟩ := row_spec (n:=n) (by omega)
  constructor
  · intro e
    rw [e] at dvd
    refine ⟨(mark_iff h).mpr (by simpa using dvd),?_⟩
    intro j hj hit
    have small := row_le (n:=n) (i:=j) (by omega) hit
    omega
  · rintro ⟨hit,avoid⟩
    have ub := row_le h hit
    by_contra neq
    have lt : a n-1 < i := by omega
    apply avoid _ lt
    apply (mark_iff (by omega)).mpr
    simpa [Nat.sub_add_cancel pos] using dvd

theorem miss_iff {k n : ℕ} (h : k≤n) (hn : 0 < n) :
    k < a n ↔ ∀ i < k, ¬ marks i n := by
  constructor
  · intro high i hi hm
    have := row_le (by omega) hm; omega
  · intro avoid
    obtain ⟨pos,le,dvd⟩ := row_spec hn
    by_contra! low
    apply avoid (a n-1) (by omega)
    apply (mark_iff (by omega)).mpr
    simpa [Nat.sub_add_cancel pos] using dvd

theorem transfer_mark {i k n m : ℕ} (h : i < k) (eq : n ≡ m [MOD period k]) :
    marks i n ↔ marks i m := by
  have e := eq.of_dvd (period_dvd h)
  exact ⟨fun hm => e.symm.trans hm,fun hm => e.trans hm⟩

theorem transport_row {i k n m : ℕ} (hi : i < k) (hn : i < n) (hm : i < m)
    (eq : n ≡ m [MOD period k]) : a n=i+1 ↔ a m=i+1 := by
  rw [row_iff hn,row_iff hm,transfer_mark hi eq]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj =>
    not_congr (transfer_mark (by omega) eq)

/-- Every finite prefix repeats at all positive multiples of the indicated period. -/
theorem repeated_prefix {k n : ℕ} (hn : 0 < n) (hnk : n≤k) (t : ℕ) :
    a (n+t*period k) = a n := by
  obtain ⟨pos,le,_⟩ := row_spec hn
  have eq : n+t*period k ≡ n [MOD period k] := by simp [Nat.ModEq]
  have tr := transport_row (i:=a n-1) (by omega : a n-1 < k) (n:=n+t*period k) (m:=n)
    (by omega) (by omega) eq
  simpa [Nat.sub_add_cancel pos] using tr.mpr (by omega)

/-- No positive fixed offset can recur beyond twice its size. -/
theorem proper_row_gap {n : ℕ} (hn : 0 < n) (notFixed : a n ≠ n) : a n < n-a n := by
  obtain ⟨pos,le,dvd⟩ := row_spec hn
  have bound := Nat.le_of_dvd (by omega) dvd
  have large := Nat.add_two_le_nth_prime (a n-1)
  change a n-1+2 ≤ primeAt (a n-1) at large
  omega

end OMA.A256908

namespace OMA.A256908
open Finset OMA.S_oeis_a256908

private noncomputable def survivors (k : ℕ) := ∏ i ∈ range k, (primeAt i-1)

theorem fresh_coprime (k : ℕ) : (period k).Coprime (primeAt k) := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  intro i hi
  exact (Nat.coprime_primes (prime_at k) (prime_at i)).mpr
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hi)).ne')

theorem join_masks {M p : ℕ} (hc : M.Coprime p) (U : Finset (ZMod M)) (V : Finset (ZMod p)) :
    ∃ W : Finset (ZMod (M*p)), W.card=U.card*V.card ∧
      ∀ n : ℕ, (n : ZMod (M*p)) ∈ W ↔ (n : ZMod M) ∈ U ∧ (n : ZMod p) ∈ V := by
  classical
  let e := ZMod.chineseRemainder hc
  refine ⟨(U ×ˢ V).map e.symm.toEquiv.toEmbedding,by simp,?_⟩
  intro n
  have img : e (n : ZMod (M*p)) = ((n:ZMod M),(n:ZMod p)) := by rw [map_natCast]; rfl
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := mem_map.mp h
    change e.symm x = _ at eq
    have id : x=e (n:ZMod (M*p)) := by rw [← eq,e.apply_symm_apply]
    rw [id,img] at hx
    exact mem_product.mp hx
  · intro h
    apply mem_map.mpr
    refine ⟨((n:ZMod M),(n:ZMod p)), mem_product.mpr h, ?_⟩
    change e.symm ((n:ZMod M),(n:ZMod p))=_
    rw [← img,e.symm_apply_apply]

theorem survivor_mask (k : ℕ) :
    ∃ U : Finset (ZMod (period k)), U.card=survivors k ∧
      ∀ n : ℕ, (n : ZMod (period k)) ∈ U ↔ ∀ j < k, ¬marks j n := by
  classical
  induction k with
  | zero =>
    simp only [period, survivors, range_zero, prod_empty]
    exact ⟨univ, by simp, fun n => ⟨fun _ j hj => by omega, fun _ => mem_univ _⟩⟩
  | succ k ih =>
    obtain ⟨old,card,cover⟩ := ih
    let p := primeAt k
    let : NeZero p := ⟨(prime_at k).ne_zero⟩
    let V := ({((k+1:ℕ):ZMod p)} : Finset (ZMod p))ᶜ
    have vc : V.card=p-1 := by simp [V,card_compl,ZMod.card]
    obtain ⟨U,uc,cov⟩ := join_masks (fresh_coprime k) old V
    have per : period (k+1)=period k*p := Finset.prod_range_succ ..
    rw [per]
    refine ⟨U,by rw [uc,vc,card];exact (Finset.prod_range_succ ..).symm,?_⟩
    intro n
    rw [cov,cover]
    have last : (n:ZMod p) ∈ V ↔ ¬marks k n := by
      simpa [V,marks,p] using not_congr (ZMod.natCast_eq_natCast_iff n (k+1) p)
    rw [last]
    constructor
    · rintro ⟨before,top⟩ j hj
      rcases Nat.lt_or_eq_of_le (by omega : j≤k) with l|rfl
      · exact before j l
      · exact top
    · intro all
      exact ⟨fun j hj => all j (by omega),all k (by omega)⟩

theorem row_mask (i : ℕ) : ∃ U : Finset (ZMod (period (i+1))),
    U.card=survivors i ∧ ∀ n : ℕ, i<n → ((n : ZMod (period (i+1))) ∈ U ↔ a n=i+1) := by
  classical
  obtain ⟨old,card,cover⟩ := survivor_mask i
  let p := primeAt i
  obtain ⟨U,uc,cov⟩ := join_masks (fresh_coprime i) old {((i+1:ℕ):ZMod p)}
  rw [show period (i+1)=period i*p from Finset.prod_range_succ ..]
  refine ⟨U,by simpa [card] using uc,?_⟩
  intro n hn
  rw [cov,cover,row_iff hn,mem_singleton,ZMod.natCast_eq_natCast_iff]
  exact and_comm

end OMA.A256908

namespace OMA.A256908
open Finset
open Classical in
private noncomputable def window (P : ℕ → Prop) (A N : ℕ) : ℕ :=
  ∑ t ∈ range N, if P (A+t) then 1 else 0

theorem window_add (P : ℕ → Prop) (A N L : ℕ) :
    window P A (N+L)=window P A N+window P (A+N) L := by
  classical
  simp only [window,Finset.sum_range_add,Nat.add_assoc]

theorem window_mono (P : ℕ → Prop) (A : ℕ) {X Y : ℕ} (h : X≤Y) :
    window P A X ≤ window P A Y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [window_add]; omega

theorem window_congr {P Q : ℕ → Prop} {A N : ℕ} (h : ∀ n, A≤n → n<A+N → (P n ↔ Q n)) :
    window P A N = window Q A N := by
  classical
  apply Finset.sum_congr rfl
  intro t ht
  have := h (A+t) (by omega) (by have := mem_range.mp ht;omega)
  simp only [this]

theorem count_one_period {M : ℕ} (hm : 0<M) (U : Finset (ZMod M)) (A : ℕ) :
    window (fun n : ℕ => (n:ZMod M) ∈ U) A M = U.card := by
  classical
  let : NeZero M := ⟨hm.ne'⟩
  have eqCount : window (fun n : ℕ => (n:ZMod M) ∈ U) A M = ((range M).filter (fun t : ℕ => ((A+t:ℕ):ZMod M) ∈ U)).card := by
    simp only [window,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : ((A+t:ℕ):ZMod M) ∈ U <;> simp_all only [if_pos]
  rw [eqCount]
  apply Finset.card_bij (fun t _ => ((A+t : ℕ):ZMod M))
  · intro t ht; exact (mem_filter.mp ht).2
  · intro t ht v hv eq
    push_cast at eq
    have e := (ZMod.natCast_eq_natCast_iff' t v M).mp (add_left_cancel eq)
    simpa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ht).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hv).1)] using e
  · intro y hy
    let t := (y-(A:ZMod M)).val
    have eq : ((A+t:ℕ):ZMod M)=y := by simp [t]
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),eq ▸ hy⟩,eq⟩

theorem count_periods {M : ℕ} (hm : 0<M) (U : Finset (ZMod M)) (A q : ℕ) :
    window (fun n : ℕ => (n:ZMod M) ∈ U) A (q*M)=q*U.card := by
  induction q with
  | zero => simp [window]
  | succ q ih => rw [Nat.succ_mul,window_add,ih,count_one_period hm,Nat.succ_mul]

theorem count_interval {M : ℕ} (hm : 0<M) (U : Finset (ZMod M)) (A X : ℕ) :
    X/M*U.card ≤ window (fun n : ℕ => (n:ZMod M) ∈ U) A X ∧
      window (fun n : ℕ => (n:ZMod M) ∈ U) A X ≤ (X/M+1)*U.card := by
  constructor
  · rw [← count_periods hm U A]
    exact window_mono _ _ (Nat.div_mul_le_self X M)
  · rw [← count_periods hm U A]
    apply window_mono
    have sum := Nat.mod_add_div X M
    have lt := Nat.mod_lt X hm
    rw [Nat.succ_mul,Nat.mul_comm (X/M) M];omega

end OMA.A256908

namespace OMA.A256908
open Finset OMA.S_oeis_a256908 Filter
open scoped Topology

theorem reciprocal_mass (D : ℝ) : ∃ k : ℕ, D < ∑ i ∈ range k, 1/(primeAt i:ℝ) := by
  classical
  by_contra! bound
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (fun p => by positivity) (c:=D)
  intro S
  let index (p : Nat.Primes) := p.val.primeCounting'
  have recover (p : Nat.Primes) : primeAt (index p)=p.val := Nat.nth_count p.prop
  let emb : Nat.Primes ↪ ℕ := ⟨index,fun p q h => Subtype.ext ((recover p).symm.trans ((congrArg primeAt h).trans (recover q)))⟩
  let k := S.sup index + 1
  have sub : S.map emb ⊆ range k := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=index) hp))
  calc
    _ = ∑ i ∈ S.map emb, 1/(primeAt i:ℝ) := by
      rw [sum_map]
      exact sum_congr rfl fun p _ => by change 1/(p.val:ℝ)=1/(primeAt (index p):ℝ);rw [recover]
    _ ≤ ∑ i ∈ range k, 1/(primeAt i:ℝ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ D := bound k

theorem fraction_bound (k : ℕ) :
    (1+∑ i ∈ range k, 1/(primeAt i:ℝ))*(survivors k:ℝ) ≤ period k := by
  induction k with
  | zero => simp [period,survivors]
  | succ k ih =>
    let p := primeAt k
    let S := ∑ i ∈ range k, 1/(primeAt i:ℝ)
    have nonneg : 0 ≤ S := by dsimp [S];positivity
    have hp : 0 < (p:ℝ) := by exact_mod_cast (prime_at k).pos
    have inv := one_div_mul_cancel hp.ne'
    have invp := one_div_pos.mpr hp
    have step : (1+(S+1/(p:ℝ)))*(p-1) ≤ p*(1+S) := by nlinarith
    simp only [survivors,period,prod_range_succ,Nat.cast_mul,sum_range_succ,Nat.cast_sub (prime_at k).pos,Nat.cast_one]
    change (1+(S+1/(p:ℝ)))*((survivors k:ℝ)*(p-1)) ≤ (period k:ℝ)*p
    change (1+S)*(survivors k:ℝ) ≤ _ at ih
    calc
      _ = ((1+(S+1/(p:ℝ)))*(p-1))*(survivors k:ℝ) := by ring
      _ ≤ (p*(1+S))*(survivors k:ℝ) := mul_le_mul_of_nonneg_right step (by positivity)
      _ = p*((1+S)*(survivors k:ℝ)) := by ring
      _ ≤ _ := by simpa only [mul_comm (period k:ℝ) p] using mul_le_mul_of_nonneg_left ih hp.le

theorem thin (D : ℕ) : ∃ k : ℕ, D*survivors k ≤ period k := by
  obtain ⟨k,h⟩ := reciprocal_mass D
  refine ⟨k,?_⟩
  have l : (D:ℝ) ≤ 1+∑ i ∈ range k, 1/(primeAt i:ℝ) := by linarith
  exact_mod_cast (mul_le_mul_of_nonneg_right l (show 0≤(survivors k:ℝ) by positivity)).trans (fraction_bound k)

theorem complete_row_blocks {i A : ℕ} (hA : i < A) (q : ℕ) :
    window (fun n => a n=i+1) A (q*period (i+1)) = q*survivors i := by
  obtain ⟨U,card,mask⟩ := row_mask i
  calc
    _ = window (fun n : ℕ => (n:ZMod (period (i+1)))∈U) A _ := window_congr fun n an _ => (mask n (by omega)).symm
    _ = _ := by rw [count_periods (period_pos _) U,card]

theorem row_windows {i A : ℕ} (hA : i < A) (X : ℕ) :
    X/period (i+1)*survivors i ≤ window (fun n => a n=i+1) A X ∧
    window (fun n => a n=i+1) A X ≤ (X/period (i+1)+1)*survivors i := by
  obtain ⟨U,card,mask⟩ := row_mask i
  have eqn : window (fun n => a n=i+1) A X=window (fun n : ℕ => (n:ZMod (period (i+1)))∈U) A X :=
    window_congr fun n an _ => (mask n (by omega)).symm
  simpa only [eqn,card] using count_interval (period_pos _) U A X

theorem window_le_length (P : ℕ → Prop) (A N : ℕ) : window P A N ≤ N := by
  classical
  calc
    _ ≤ ∑ _i ∈ range N, 1 := by apply sum_le_sum;intro i _;split <;> omega
    _ = N := by simp

theorem fixed_uniform (D : ℕ) : ∃ C : ℕ, ∀ A X,
    D*window (fun n => 0 < n ∧ a n=n) A X ≤ X+C := by
  classical
  obtain ⟨k,small⟩ := thin D
  obtain ⟨U,card,mask⟩ := survivor_mask k
  refine ⟨D*(k+1)+D*U.card,fun A X => ?_⟩
  let hit (n : ℕ) := 0 < n ∧ a n=n
  have skip : window hit A X ≤ (k+1)+window (fun n : ℕ => (n:ZMod (period k)) ∈ U) (A+(k+1)) X := by
    calc
      _ ≤ window hit A ((k+1)+X) := window_mono _ _ (by omega)
      _ = window hit A (k+1)+window hit (A+(k+1)) X := window_add ..
      _ ≤ _ := by
        apply Nat.add_le_add (window_le_length ..)
        apply sum_le_sum
        intro t ht
        by_cases ht' : hit (A+(k+1)+t)
        · have hu : ((A+(k+1)+t:ℕ):ZMod (period k)) ∈ U := by
            apply (mask _).2
            apply (miss_iff (by omega) (by omega)).1
            obtain ⟨_,eq⟩ := ht'
            rw [eq];omega
          simp only [ht',hu,if_true,Nat.le_refl]
        · simp only [ht',if_false,Nat.zero_le]
  have upper := (count_interval (period_pos _) U (A+(k+1)) X).2
  have mass : D*U.card ≤ period k := card ▸ small
  have z := Nat.mul_le_mul_left D (skip.trans (Nat.add_le_add_left upper _))
  have rate := Nat.mul_le_mul_left (X/period k) mass
  have rem := Nat.div_mul_le_self X (period k)
  change D*window hit A X ≤ _
  nlinarith

theorem fixed_density_uniform (starts : ℕ → ℕ) :
    Tendsto (fun X : ℕ => (window (fun n => 0 < n ∧ a n=n) (starts X) X:ℝ)/X)
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨D,hD⟩ := exists_nat_gt (2/ε)
  obtain ⟨C,estimate⟩ := fixed_uniform D
  refine ⟨max 1 C,fun X hX => ?_⟩
  have one : 1 ≤ X := (le_max_left ..).trans hX
  have pos : (0:ℝ)<X := by exact_mod_cast one
  have bound : (D:ℝ)*(window (fun n => 0 < n ∧ a n=n) (starts X) X:ℝ) ≤ 2*X := by
    exact_mod_cast (estimate (starts X) X).trans (show X+C ≤ 2*X by have := (le_max_right ..).trans hX;omega)
  have dp : 0<(D:ℝ) := (div_pos (by norm_num) he).trans hD
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ pos]
  nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hD) pos]

end OMA.A256908

namespace OMA.A256908
open Finset OMA.S_oeis_a256908

theorem two_prime_at_zero : primeAt 0 = 2 := Nat.nth_prime_zero_eq_two

theorem odd_prime_at {i : ℕ} (hi : 0 < i) : Odd (primeAt i) := by
  apply (prime_at i).odd_of_ne_two
  have := Nat.add_two_le_nth_prime i
  change i+2 ≤ primeAt i at this
  omega

theorem half_residue {i : ℕ} (hi : 0 < i) : ∃ r : ℕ, 0 < r ∧ r < primeAt i ∧
    2*r ≡ i+1 [MOD primeAt i] := by
  let p := primeAt i
  have hp : i+2 ≤ p := Nat.add_two_le_nth_prime _
  rcases Nat.even_or_odd (i+1) with e|o
  · obtain ⟨r,hr⟩ := e
    exact ⟨r,by omega,by omega,by rw [show 2*r=i+1 by omega]⟩
  · obtain ⟨v,hv⟩ := o
    obtain ⟨j,hj⟩ := odd_prime_at hi
    change p=2*j+1 at hj
    refine ⟨v+j+1,by omega,by change _ < p;omega,?_⟩
    change 2*(v+j+1) ≡ i+1 [MOD p]
    rw [show 2*(v+j+1)=i+1+p by omega]
    simp [Nat.ModEq]

/-- Every label at least two occurs at infinitely many indices of the form twice a prime. -/
theorem twice_a_prime (i B : ℕ) (hi : 0 < i) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ a (2*q)=i+1 := by
  classical
  obtain ⟨target,ht,htp,tmod⟩ := half_residue hi
  let r (j : ℕ) := if j=i then target else if j=1 then 2 else 1
  have pn (j : ℕ) : 0 < primeAt j := (prime_at j).pos
  obtain ⟨u,modu⟩ := Nat.chineseRemainderOfFinset r primeAt (range (i+1))
    (fun j _ => (pn j).ne') (fun j _ k _ h => (Nat.coprime_primes (prime_at j) (prime_at k)).mpr
      (fun e => h ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e)))
  have cop : u.Coprime (period (i+1)) := Nat.coprime_prod_right_iff.mpr (by
    intro j hj
    apply Nat.Coprime.symm
    apply (prime_at j).coprime_iff_not_dvd.mpr
    intro h
    have div := ((modu j hj).dvd_iff (dvd_refl _)).mp h
    by_cases eq : j=i
    · subst j
      have := Nat.le_of_dvd ht (by simpa [r] using div : primeAt i ∣ target)
      omega
    · by_cases one : j=1
      · subst j
        have hd : primeAt 1 ∣ 2 := by
          change primeAt 1 ∣ (if 1=i then target else if 1=1 then 2 else 1) at div
          rwa [if_neg eq,if_pos rfl] at div
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        have large : 1+2 ≤ primeAt 1 := Nat.add_two_le_nth_prime _
        omega
      · change primeAt j ∣ (if j=i then target else if j=1 then 2 else 1) at div
        rw [if_neg eq,if_neg one] at div
        exact (prime_at j).not_dvd_one div)
  obtain ⟨q,hq,prime,qmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max B (i+1)) (period_pos _).ne' cop
  have loc (j : ℕ) (hj : j ≤ i) : q ≡ r j [MOD primeAt j] :=
    (qmod.of_dvd (period_dvd (by omega : j < i+1))).trans (modu j (mem_range.mpr (by omega)))
  refine ⟨q,(le_max_left ..).trans_lt hq,prime,(row_iff (by have := le_max_right B (i+1);omega)).mpr ⟨?_,?_⟩⟩
  · exact ((loc i le_rfl).mul_left 2).trans (by simpa [r] using tmod)
  · intro j hj hit
    have eq : j≠i := by omega
    have curr := ((loc j hj.le).mul_left 2).symm.trans hit
    by_cases one : j=1
    · subst j
      have eq' : 4 ≡ 2 [MOD primeAt 1] := by simpa [r,eq] using curr
      have hd := (Nat.modEq_iff_dvd' (by decide : 2≤4)).mp eq'.symm
      have le := Nat.le_of_dvd (by decide : 0 < 4-2) hd
      have large : 1+2≤primeAt 1 := Nat.add_two_le_nth_prime _
      omega
    · have eq' : 2 ≡ j+1 [MOD primeAt j] := by simpa [r,eq,one] using curr
      rcases Nat.eq_zero_or_pos j with rfl|pos
      · change 2 % primeAt 0 = 1 % primeAt 0 at eq'; rw [two_prime_at_zero] at eq'; norm_num at eq'
      · have large : j+2 ≤ primeAt j := Nat.add_two_le_nth_prime _
        change 2 % primeAt j = (j+1) % primeAt j at eq'
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq'
        omega

end OMA.A256908

namespace OMA.A256908
open Finset OMA.S_oeis_a256908 Filter
open scoped Topology

theorem prime_linear_lower {k : ℕ} (hk : 1≤k) : 2*k+1 ≤ primeAt k := by
  induction k,hk using Nat.le_induction with
  | base => exact Nat.add_two_le_nth_prime 1
  | succ j hj ih =>
    have lt : primeAt j < primeAt (j+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    obtain ⟨v,hv⟩ := odd_prime_at (by omega : 0<j)
    obtain ⟨w,hw⟩ := odd_prime_at (by omega : 0<j+1)
    omega

theorem window_lower_weight {k : ℕ} (hk : 2≤k) :
    period k ^2 ≤ 9*(k-1)*survivors k^2 := by
  induction k,hk using Nat.le_induction with
  | base =>
    have two : primeAt 0=2 := two_prime_at_zero
    have three : primeAt 1=3 := Nat.nth_prime_one_eq_three
    simp [period,survivors,Finset.prod_range_succ,two,three]
  | succ i hi ih =>
    let p := primeAt i
    have large : 2*i+1 ≤ p := prime_linear_lower (by omega)
    have hp : p-1+1=p := by omega
    have hs : i-1+1=i := by omega
    have step : (i-1)*p^2 ≤ i*(p-1)^2 := by
      zify [show 1 ≤ p by omega,show 1 ≤ i by omega] at large ⊢
      nlinarith [mul_nonneg (show 0≤(p:ℤ) by positivity) (show 0≤(p:ℤ)-2*i by linarith)]
    have per : period (i+1)=period i*p := Finset.prod_range_succ ..
    have surv : survivors (i+1)=survivors i*(p-1) := Finset.prod_range_succ ..
    rw [per,surv,Nat.add_sub_cancel,mul_pow,mul_pow]
    calc
      _ ≤ 9*(i-1)*survivors i^2*p^2 := Nat.mul_le_mul_right _ ih
      _ = 9*survivors i^2*((i-1)*p^2) := by ring
      _ ≤ 9*survivors i^2*(i*(p-1)^2) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

/-- The mean of the labels grows without bound in long intervals, uniformly in their start. -/
theorem uniform_large_mean (D : ℕ) : ∃ B : ℕ, ∀ A X : ℕ, B≤X →
    D*X ≤ ∑ t ∈ range X, a (A+t) := by
  let k := 9*(4*D+1)^2+2
  have k2 : 2≤k := by dsimp [k];omega
  have hp := period_pos k
  have hs : 0<survivors k := Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (prime_at i).one_lt
  have wt := window_lower_weight k2
  have scale : 4*D*period k ≤ k*survivors k := by
    have lim : (4*D)^2*9*(k-1) ≤ k*k := by
      have l : (4*D)^2*9 ≤ k := by
        dsimp [k]
        rw [Nat.mul_comm _ 9]
        calc
          _ ≤ 9*(4*D+1)^2 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.le_succ (4*D)) 2)
          _ ≤ _ := Nat.le_add_right _ _
      exact Nat.mul_le_mul l (Nat.sub_le _ _)
    have pw := Nat.mul_le_mul_left ((4*D)^2) wt
    have bound := Nat.mul_le_mul_right (survivors k^2) lim
    nlinarith only [pw,bound,Nat.zero_le (4*D*period k),Nat.zero_le (k*survivors k)]
  obtain ⟨U,card,mask⟩ := survivor_mask k
  let offset := k+1
  refine ⟨2*(offset+period k),fun A X hX => ?_⟩
  let q := (X-offset)/period k
  have small : offset+q*period k ≤ X := by
    have h := Nat.div_mul_le_self (X-offset) (period k)
    dsimp [q];omega
  have cover : X ≤ 2*(q*period k) := by
    have eq := Nat.mod_add_div (X-offset) (period k)
    have lt := Nat.mod_lt (X-offset) hp
    change (X-offset)%(period k)+period k*q=X-offset at eq
    rw [Nat.mul_comm (period k) q] at eq;omega
  have term : k*window (fun n : ℕ => (n:ZMod (period k))∈U) (A+offset) (q*period k)
      ≤ ∑ t ∈ range (q*period k), a ((A+offset)+t) := by
    classical
    rw [window,Finset.mul_sum]
    apply sum_le_sum
    intro t ht
    split_ifs with h
    · simp only [mul_one]
      apply Nat.le_of_lt
      apply (miss_iff (by dsimp [offset];omega) (by dsimp [offset];omega)).2
      exact (mask _).1 h
    · simp
  rw [count_periods hp,card] at term
  have add : ∑ t ∈ range (q*period k), a ((A+offset)+t) ≤ ∑ t ∈ range X, a (A+t) := by
    calc
      _ ≤ ∑ t ∈ range (offset+q*period k), a (A+t) := by
        rw [Finset.sum_range_add];simpa only [Nat.add_assoc] using
          (Nat.le_add_left (∑ t ∈ range (q*period k), a (A+(offset+t))) (∑ t ∈ range offset, a (A+t)))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono small) (by intros;omega)
  have mulscale := Nat.mul_le_mul_left q scale
  have mc := Nat.mul_le_mul_left D cover
  nlinarith [term.trans add]

end OMA.A256908

namespace OMA.A256908
open OMA.S_oeis_a256908 Filter
open scoped Topology

/-- Every prefix occurs in an infinite progression of fresh intervals containing no fixed point. -/
theorem fixed_free_copy (L B : ℕ) : ∃ offset>B, ∀ n, 0<n → n≤L →
    a (offset+n)=a n ∧ a (offset+n)<offset+n := by
  let off := (B+1)*period L
  have large : B < off := by
    have p := period_pos L
    dsimp [off];nlinarith
  refine ⟨off,large,fun n hn nl => ?_⟩
  have copy : a (off+n)=a n := by simpa [off,add_comm] using repeated_prefix hn nl (B+1)
  refine ⟨copy,?_⟩
  rw [copy];have := (row_spec hn).2.1;omega

/-- An exact block frequency gives a uniform real limiting frequency for every row. -/
theorem row_frequency (i : ℕ) (A : ℕ → ℕ) (starts : ∀ X, i < A X) :
    Tendsto (fun X : ℕ => (window (fun n => a n=i+1) (A X) X:ℝ)/X) atTop
      (𝓝 ((survivors i:ℝ) / period (i+1))) := by
  let M := period (i+1)
  let W := survivors i
  have mp : 0 < M := period_pos _
  have diff (X : ℕ) :
      |(M:ℝ)*(window (fun n => a n=i+1) (A X) X:ℝ)-(W:ℝ)*X| ≤ (M:ℝ)*W := by
    obtain ⟨low,high⟩ := row_windows (starts X) X
    let c := window (fun n => a n=i+1) (A X) X
    change X/M*W ≤ c at low
    change c ≤ (X/M+1)*W at high
    have lt := Nat.mod_lt X mp
    have rem := Nat.mod_add_div X M
    have below : W*X ≤ M*c+M*W := by
      have r := Nat.mul_le_mul_left W lt.le
      have e := congrArg (· * W) rem
      have l := Nat.mul_le_mul_left M low
      nlinarith
    have above : M*c ≤ W*X+M*W := by
      have v := Nat.mul_le_mul_left M high
      have q := Nat.mul_le_mul_right W (Nat.div_mul_le_self X M)
      nlinarith
    apply abs_le.mpr
    constructor
    · have v : (W:ℝ)*X≤(M:ℝ)*c+(M:ℝ)*W := by exact_mod_cast below
      change _ ≤ (M:ℝ)*c-(W:ℝ)*X;linarith
    · have v : (M:ℝ)*c≤(W:ℝ)*X+(M:ℝ)*W := by exact_mod_cast above
      change (M:ℝ)*c-(W:ℝ)*X ≤ _;linarith
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨B,hB⟩ := exists_nat_gt ((W:ℝ)/ε)
  refine ⟨max B 1,fun X hX => ?_⟩
  have xp : (0:ℝ)<X := by exact_mod_cast (le_max_right ..).trans hX
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have wx : (W:ℝ) < ε*X := by
    have hh : (B:ℝ)≤X := by exact_mod_cast (le_max_left ..).trans hX
    linarith [(div_lt_iff₀ he).mp (hB.trans_le hh)]
  let c := (window (fun n => a n=i+1) (A X) X:ℝ)
  rw [Real.dist_eq]
  change |c/X-(W:ℝ)/M|<ε
  rw [show c/X-(W:ℝ)/M=((M:ℝ)*c-(W:ℝ)*X)/((M:ℝ)*X) by field_simp,
    abs_div,abs_of_pos (mul_pos mr xp),div_lt_iff₀ (mul_pos mr xp)]
  exact (diff X).trans_lt (by nlinarith [mul_lt_mul_of_pos_left wx mr])

end OMA.A256908

namespace OMA.A256908
open OMA.S_oeis_a256908 Filter
open scoped Topology

/-- Any nonfixed value is bounded by the number of primes below its distance from the diagonal. -/
theorem off_diagonal_bound {n : ℕ} (hn : 0<n) (off : a n≠n) :
    a n ≤ (n-a n).primeCounting := by
  obtain ⟨pos,le,dvd⟩ := row_spec hn
  let i := a n-1
  have small : primeAt i ≤ n-a n := Nat.le_of_dvd (by omega) dvd
  have count := Nat.monotone_primeCounting small
  have exactCount : (primeAt i).primeCounting=i+1 := by
    change Nat.count Nat.Prime (primeAt i+1)=_
    rw [Nat.count_succ];simp [primeAt,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

theorem pi_over_n_zero :
    Tendsto (fun n : ℕ => (n.primeCounting:ℝ)/n) atTop (𝓝 0) := by
  have est := tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  have lim : Tendsto (fun n : ℕ => (Real.log 4+1)*(Real.log (n:ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (Real.log 4+1)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  filter_upwards [est,eventually_ge_atTop 2] with n hn hl
  simp only [Nat.floor_natCast] at hn
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  apply (div_le_iff₀ pos).2
  simpa only [div_eq_mul_inv,mul_right_comm] using hn

theorem proper_ratio_zero (ε : ℝ) (he : 0<ε) : ∃ B : ℕ, ∀ n≥B, a n≠n → (a n:ℝ)/n<ε := by
  have lim := (Metric.tendsto_atTop.mp pi_over_n_zero) ε he
  obtain ⟨B,hB⟩ := lim
  refine ⟨max B 1,fun n hn off => ?_⟩
  have pos : 0<n := (le_max_right ..).trans hn
  have br := hB n ((le_max_left ..).trans hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at br
  have ub := (off_diagonal_bound pos off).trans (Nat.monotone_primeCounting (Nat.sub_le n _))
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast ub) (by positivity)) br

end OMA.A256908

namespace OMA.R_oeis_a256908_R1
open OMA.A256908 OMA.S_oeis_a256908

/-- The off-diagonal labels are eventually smaller than every positive proportion of the index. -/
def H1 : Prop := ∀ ε : ℝ, 0<ε → ∃ B : ℕ, ∀ n≥B, a n≠n → (a n:ℝ)/n<ε

/-- Some positive linear scale is attained arbitrarily far along the sequence. -/
def H2 : Prop := ∃ ε : ℝ, 0<ε ∧ ∀ B : ℕ, ∃ n≥B, ε ≤ (a n:ℝ)/n

theorem first_hypothesis : H1 := proper_ratio_zero

theorem necessary (h : type_of% @OMA.S_oeis_a256908.main) : H2 := by
  refine ⟨1,by norm_num,fun B => ?_⟩
  obtain ⟨n,mem,hn⟩ := h.exists_gt B
  obtain ⟨pos,eq⟩ := mem
  refine ⟨n,hn.le,?_⟩
  rw [eq,div_self (by exact_mod_cast (Nat.ne_of_gt pos))]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256908.main := by
  rintro small ⟨ε,he,large⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C,hC⟩ := small ε he
  obtain ⟨n,hn,scale⟩ := large (max (B+1) C)
  have gt : B<n := (le_max_left ..).trans hn
  have cn : C≤n := (le_max_right ..).trans hn
  exact ⟨n,⟨by omega,by by_contra off;exact (hC n cn off).not_ge scale⟩,gt⟩

end OMA.R_oeis_a256908_R1
