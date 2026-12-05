import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1

/-!
# Large simple prime divisors of a unitary perfect number

Write a for the binary valuation. If every odd prime below 128 has exponent
at most one and a ≥ 16, then the simple non-Mersenne primes in the interval
[128,10000(a+2)] contribute at least 1/4000 to the sum of 1/(p+1).
The finite prefix calculation uses the divisibility of products of prime
successors into 2n. A telescoping estimate handles the repeated primes.

It suffices to bound a for each fixed least prime in this interval satisfying
these conditions and to show that sufficiently high shells [4^j,4^(j+1))
contain at most 2^j such primes.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R3

private def smallPrimes : List ℕ :=
  [127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3]

private def support (L : List ℕ) (n : ℕ) := L.toFinset.filter (fun p => p ∣ n)
private def row (T : Finset ℕ) : ℕ × ℕ := (∏ p ∈ T, p, ∏ p ∈ T, (1+p))

-- A row stores the denominator and numerator of the small-component product.
-- At every prefix, each processed prime dividing the numerator must occur in
-- the denominator and may occur only once in the numerator.
private def rows : List ℕ → List (ℕ × ℕ)
  | [] => [(1,1)]
  | p::L =>
    let v := rows L
    (v ++ v.map (fun (d,b) => (p*d,(1+p)*b))).filter (fun (d,b) =>
      (p::L).all (fun r => decide (r ∣ b → r ∣ d ∧ ¬r^2 ∣ b)))

private lemma support_row {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (low : ∀ r ∈ smallPrimes, ¬r^2 ∣ n)
    (L : List ℕ) (incl : ∀ r ∈ L, r ∈ smallPrimes) (nd : L.Nodup) :
    row (support L n) ∈ rows L := by
  have props : ∀ r ∈ smallPrimes, r.Prime ∧ r ≠ 2 := by decide
  have single {r} (hr : r ∈ smallPrimes) (hd : r ∣ n) : n.factorization r = 1 := by
    have pr := (props r hr).1
    have a := pr.factorization_pos_of_dvd h.2.ne' hd
    have b := mt (pr.pow_dvd_iff_le_factorization h.2.ne').mpr (low r hr)
    omega
  induction L with
  | nil => simp [row,support,rows]
  | cons p L ih =>
    have sub : ∀ r ∈ L, r ∈ smallPrimes := fun r hr => incl _ (List.mem_cons_of_mem _ hr)
    have old := ih sub nd.of_cons
    let T := support (p::L) n
    have tb : T ⊆ n.primeFactors := by
      intro r hr
      obtain ⟨mem,hd⟩ := Finset.mem_filter.mp hr
      exact Nat.mem_primeFactors.mpr ⟨(props _ (incl _ (List.mem_toFinset.mp mem))).1,hd,h.2.ne'⟩
    have div : (row T).2 ∣ 2*n := by
      have a := Finset.prod_dvd_prod_of_subset T n.primeFactors (fun r => 1+r^n.factorization r) tb
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at a
      have eq : ∀ r ∈ T, 1+r^n.factorization r = 1+r := by
        intro r hr
        obtain ⟨m,d⟩ := Finset.mem_filter.mp hr
        rw [single (incl _ (List.mem_toFinset.mp m)) d,pow_one]
      simpa only [row,Finset.prod_congr rfl eq] using a
    change row T ∈ List.filter _ _
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_append.mpr
      by_cases hd : p ∣ n
      · right
        have eq : T = insert p (support L n) := by simp [T,support,Finset.filter_insert,hd]
        have out : p ∉ support L n := fun hm => (List.nodup_cons.mp nd).1
          (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
        exact List.mem_map.mpr ⟨_,old,by simp [eq,row,out]⟩
      · left
        simpa [T,support,Finset.filter_insert,hd] using old
    · apply List.all_eq_true.mpr
      intro r hr
      apply decide_eq_true
      intro d
      have pr := props r (incl _ hr)
      have cop := (Nat.coprime_primes pr.1 Nat.prime_two).mpr pr.2
      have dn := cop.dvd_of_dvd_mul_left (d.trans div)
      have mem : r ∈ T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,dn⟩
      exact ⟨Finset.dvd_prod_of_mem (fun x : ℕ => x) mem,
        fun ds => low _ (incl _ hr) ((cop.pow_left 2).dvd_of_dvd_mul_left (ds.trans div))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma small_table : (rows smallPrimes).all (fun (d,b) =>
    decide (b < 2*d → 1027*b ≤ 2048*d)) = true := by decide +kernel



private lemma square_tail (T : Finset ℕ) (lo : ∀ p ∈ T, 1024 ≤ p) :
    ∑ p ∈ T, (1:ℚ)/((p:ℚ)^2+1) ≤ 1/1023 := by
  let K := T.sup id
  have series (k : ℕ) : (∑ j ∈ Finset.range k,
      ((1:ℚ)/((j:ℚ)+1023) - 1/((j:ℚ)+1024))) = 1/1023 - 1/((k:ℚ)+1023) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      push_cast
      ring_nf
  let V := T.image (fun p => p-1024)
  have hV : V ⊆ Finset.range (K+1) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    have hk : p ≤ K := Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (by omega)
  let g := fun j : ℕ => (1:ℚ)/((j:ℚ)+1023) - 1/((j:ℚ)+1024)
  calc
    _ ≤ ∑ p ∈ T, g (p-1024) := by
      apply Finset.sum_le_sum
      intro p hp
      have le := lo p hp
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
      subst p
      simp only [g,Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_ofNat]
      have hj' : (0:ℚ) ≤ j := by positivity
      field_simp
      nlinarith
    _ = ∑ j ∈ V, g j := (Finset.sum_image (fun p hp q hq E => by
      have := lo p hp; have := lo q hq; omega)).symm
    _ ≤ ∑ j ∈ Finset.range (K+1), g j :=
      Finset.sum_le_sum_of_subset_of_nonneg hV (fun j _ _ => sub_nonneg.mpr
        (one_div_le_one_div_of_le (by positivity) (by linarith)))
    _ ≤ _ := by rw [show (∑ j ∈ Finset.range (K+1), g j) = _ from series (K+1)]; exact sub_le_self _ (by positivity)

private def lowBand := (Finset.range 1024).filter (fun p => 128 ≤ p ∧ p.Prime)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma lowBandSum : (∑ p ∈ lowBand, (1:ℚ)/((p:ℚ)^2+1)) ≤ 3/2500 := by decide +kernel

private lemma square_mass (S : Finset ℕ) (h : ∀ p ∈ S, 128 ≤ p ∧ p.Prime) :
    (∑ p ∈ S, (1:ℚ)/((p:ℚ)^2+1)) ≤ 1/450 := by
  let T := S.filter (fun p => p<1024)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have sm : T ⊆ lowBand := by
    intro p hp
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,h p m⟩
  have a := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℚ)/((p:ℚ)^2+1))
    sm (fun _ _ _ => by positivity)).trans lowBandSum
  have b := square_tail (S \ T) (fun p hp => by
    obtain ⟨m,t⟩ := Finset.mem_sdiff.mp hp
    exact le_of_not_gt (fun l => t (Finset.mem_filter.mpr ⟨m,l⟩)))
  have eq := Finset.sum_sdiff sub (f := fun p : ℕ => (1:ℚ)/((p:ℚ)^2+1))
  linarith

set_option maxRecDepth 16384 in
private lemma mersenne_mass (T : Finset ℕ)
    (ok : ∀ p ∈ T, 128 ≤ p ∧ p.Prime ∧ ∃ k : ℕ, p+1=2^k) :
    (∑ p ∈ T, (1:ℚ)/((p:ℚ)+1)) ≤ 1/4096 := by
  classical
  choose k hk using fun p : {p // p ∈ T} => (ok p p.property).2.2
  let v := fun p => if h : p ∈ T then k ⟨p,h⟩ else 0
  have ev {p} (m : p ∈ T) : p+1 = 2^(v p) := by simpa [v,m] using hk ⟨p,m⟩
  have big {p} (m : p ∈ T) : 13 ≤ v p := by
    have a := ev m
    obtain ⟨pl,pp,_⟩ := ok p m
    by_contra! lt
    have cert : ∀ i ∈ Finset.range 13, ¬ (128 ≤ 2^i-1 ∧ Nat.Prime (2^i-1)) := by decide +kernel
    apply cert (v p) (Finset.mem_range.mpr lt)
    rw [←a,Nat.add_sub_cancel]; exact ⟨pl,pp⟩
  let g := fun i : ℕ => (1:ℚ)/(2:ℚ)^(i+13)
  have series (l : ℕ) : (∑ i ∈ Finset.range l, g i) = 1/4096-1/(2:ℚ)^(l+12) := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [Finset.sum_range_succ,ih]
      change 1/4096-1/(2:ℚ)^(l+12)+1/(2:ℚ)^(l+12+1) = 1/4096-1/(2:ℚ)^(l+12+1)
      rw [pow_succ]
      ring
  have eq {p} (m : p ∈ T) : (1:ℚ)/((p:ℚ)+1) = g (v p-13) := by
    have h : (p:ℚ)+1 = (2:ℚ)^(v p) := by exact_mod_cast ev m
    simp [g,Nat.sub_add_cancel (big m),h]
  let K := T.sup v
  have sb : T.image (fun p => v p-13) ⊆ Finset.range (K+1) := by
    intro j hj
    obtain ⟨p,m,rfl⟩ := Finset.mem_image.mp hj
    have := Finset.le_sup (f := v) m
    exact Finset.mem_range.mpr (by dsimp [K]; omega)
  calc
    _ = ∑ p ∈ T, g (v p-13) := Finset.sum_congr rfl (fun p m => eq m)
    _ = ∑ i ∈ T.image (fun p => v p-13), g i := (Finset.sum_image (by
      intro p pm q qm e
      have hp := ev pm; have hq := ev qm; have := big pm; have := big qm
      change v p-13=v q-13 at e
      have h : v p = v q := by omega
      rw [h] at hp; omega)).symm
    _ ≤ ∑ i ∈ Finset.range (K+1), g i := Finset.sum_le_sum_of_subset_of_nonneg sb
      (fun _ _ _ => by dsimp [g]; positivity)
    _ ≤ _ := by rw [series]; exact sub_le_self _ (by positivity)

private def unitWeight (p : ℕ) : ℚ := (p:ℚ)/(p+1)
private lemma loss_nonneg (x : ℕ) : 0 ≤ unitWeight x := by unfold unitWeight; positivity
private lemma unit_le (x : ℕ) : unitWeight x ≤ 1 := by
  unfold unitWeight
  exact (div_le_one (by positivity)).mpr (by linarith)
private lemma unit_lt (x : ℕ) : unitWeight x < 1 := by
  unfold unitWeight
  exact (div_lt_one (by positivity)).mpr (by linarith)

private lemma product_loss (P : Finset ℕ) (f : ℕ → ℕ) :
    1 - ∏ p ∈ P, unitWeight (f p) ≤ ∑ p ∈ P, (1/((f p:ℚ)+1)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp,Finset.sum_insert hp]
    have U : ∏ q ∈ P, unitWeight (f q) ≤ 1 := Finset.prod_le_one (fun _ _ => loss_nonneg _) (fun _ _ => unit_le _)
    have one : 1-unitWeight (f p) = 1/((f p:ℚ)+1) := by
      unfold unitWeight
      field_simp
      ring
    nlinarith only [ih,one,mul_nonneg (sub_nonneg.mpr U) (sub_nonneg.mpr (unit_le (f p)))]


-- Simple odd primes in a linear window, omitting the Mersenne primes.
private def targets (n : ℕ) := n.primeFactors.filter (fun p =>
  128 ≤ p ∧ n.factorization p=1 ∧ ¬ (∃ k ≤ p+1, p+1=2^k) ∧
    p ≤ 10000*(padicValNat 2 n+2))

set_option maxRecDepth 16384 in
/-- Reciprocal mass carried by the simple non-Mersenne primes in a linear window. -/
theorem simple_prime_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (noSmallSquare : ∀ p : ℕ, p.Prime → 2 < p → p < 128 → ¬p^2 ∣ n)
    (ha : 16 ≤ padicValNat 2 n) :
    let P := n.primeFactors.filter (fun r => 128 ≤ r ∧ n.factorization r=1 ∧
      ¬ (∃ k ≤ r+1, r+1=2^k) ∧ r ≤ 10000*(padicValNat 2 n+2))
    (1:ℚ)/4000 ≤ ∑ p ∈ P, 1/((p:ℚ)+1) := by
  change (1:ℚ)/4000 ≤ ∑ p ∈ targets n, 1/((p:ℚ)+1)
  classical
  let f := fun p => p^n.factorization p
  let T := support smallPrimes n
  let O := n.primeFactors \ T
  let V := ∏ p ∈ O, unitWeight (f p)
  let D := (row T).1
  let B := (row T).2
  have props : ∀ r ∈ smallPrimes, r.Prime ∧ 2 < r ∧ r < 128 := by decide
  have low (p : ℕ) (m : p ∈ smallPrimes) :=
    noSmallSquare p (props p m).1 (props p m).2.1 (props p m).2.2
  have table := List.all_eq_true.mp small_table (row T)
    (support_row hn low smallPrimes (fun _ h => h) (by decide))
  have cert : B < 2*D → 1027*B ≤ 2048*D := of_decide_eq_true table
  have ts : T ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨(props r (List.mem_toFinset.mp hm)).1,hd,hn.2.ne'⟩
  have simple {p} (m : p ∈ T) : n.factorization p = 1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp (ts m)
    have := pr.factorization_pos_of_dvd hn.2.ne' d
    have := mt (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (low p (List.mem_toFinset.mp (Finset.mem_filter.mp m).1))
    omega
  have posD : 0 < D := Finset.prod_pos fun p m => (Nat.prime_of_mem_primeFactors (ts m)).pos
  have posB : 0 < B := by
    change 0 < ∏ p ∈ T, (1+p)
    exact Finset.prod_pos fun p _ => by omega
  have dp : (0:ℚ) < D := by exact_mod_cast posD
  have bp : (0:ℚ) < B := by exact_mod_cast posB
  have formula : V * ((D:ℚ)/B) = 1/2 := by
    have st : (∏ p ∈ T, unitWeight (f p)) = (D:ℚ)/B := by
      simp only [unitWeight,Finset.prod_div_distrib,D,B,row,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
      congr 1 <;> apply Finset.prod_congr rfl <;> intro p m <;> simp [f,simple m,add_comm]
    rw [←st]
    change (∏ p ∈ n.primeFactors \ T, _) * _ = _
    rw [Finset.prod_sdiff ts]
    simp only [unitWeight,Finset.prod_div_distrib]
    have top : (∏ p ∈ n.primeFactors, (f p:ℚ)) = n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
    have bot : (∏ p ∈ n.primeFactors, ((f p:ℚ)+1)) = 2*n := by
      exact_mod_cast (show (∏ p ∈ n.primeFactors, (f p+1)) = 2*n by
        simpa [f,Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [top,bot]
    have np : (0:ℚ) < n := by exact_mod_cast hn.2
    field_simp
  have eq : 2*V*D = (B:ℚ) := by field_simp at formula; linarith
  have twoexp := Nat.factorization_def n Nat.prime_two
  have two : 2 ∈ O := Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega : 0 < padicValNat 2 n),hn.2.ne'⟩,
    fun hm => by have := (props 2 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)).2.1; omega⟩
  have lt : V < 1 := by
    have e := Finset.prod_lt_prod_of_nonempty (s := O) (g := fun _ => (1:ℚ))
      (fun p hp => show 0 < unitWeight (f p) by
        have pos : 0 < f p := pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
        unfold unitWeight; positivity) (fun p _ => unit_lt (f p)) ⟨2,two⟩
    simpa [V] using e
  have bl : (B:ℚ) < 2*D := by nlinarith only [eq,mul_pos (sub_pos.mpr lt) dp]
  have bz := cert (by exact_mod_cast bl)
  have br : (1027:ℚ)*B ≤ 2048*D := by exact_mod_cast bz
  have vl : V ≤ 1024/1027 := by
    apply le_of_mul_le_mul_right (a := (D:ℚ)) _ dp
    linarith only [br,eq]
  let R := O.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  let M := O.filter (fun p => p ≠ 2 ∧ n.factorization p=1 ∧ ∃ k ≤ p+1, p+1=2^k)
  have large {p} (m : p ∈ O) (ne : p ≠ 2) : 128 ≤ p := by
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp m
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp mem
    by_contra! sm
    have lookup : ∀ r ∈ Finset.range 128, r.Prime → r ≠ 2 → r ∈ smallPrimes := by decide
    exact out (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (lookup p (Finset.mem_range.mpr sm) pr ne),d⟩)
  have rsmall := square_mass R (fun p hp =>
    let m := Finset.mem_filter.mp hp
    ⟨large m.1 m.2.1,Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp m.1).1⟩)
  have msmall := mersenne_mass M (fun p hp => by
    obtain ⟨m,ne,_,k,_,eqk⟩ := Finset.mem_filter.mp hp
    exact ⟨large m ne,Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp m).1,k,eqk⟩)
  let C := 10000*(padicValNat 2 n+2)
  have cp : 0 < C := by dsimp [C]; positivity
  have point (p : ℕ) (m : p ∈ O) :
      1/((f p:ℚ)+1) ≤ (if p=2 then (1:ℚ)/65536 else 0) +
      (if p ∈ R then 1/((p:ℚ)^2+1) else 0) +
      (if p ∈ M then 1/((p:ℚ)+1) else 0) +
      (if p ∈ targets n then 1/((p:ℚ)+1) else 0) + 1/(C:ℚ) := by
    have cp' : (0:ℚ) < C := by exact_mod_cast cp
    have nr : 0 ≤ (if p ∈ R then (1:ℚ)/((p:ℚ)^2+1) else 0) := by split <;> positivity
    have nm : 0 ≤ (if p ∈ M then (1:ℚ)/((p:ℚ)+1) else 0) := by split <;> positivity
    have ng : 0 ≤ (if p ∈ targets n then (1:ℚ)/((p:ℚ)+1) else 0) := by split <;> positivity
    have nc : (0:ℚ) ≤ 1/(C:ℚ) := by positivity
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp m
    have pr := Nat.prime_of_mem_primeFactors mem
    by_cases eq2 : p=2
    · subst p
      have e : 65536 ≤ f 2 := by
        simpa [f,twoexp] using (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
      have er : (65536:ℚ) ≤ f 2 := by exact_mod_cast e
      have cut := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<65536) (show (65536:ℚ) ≤ (f 2:ℚ)+1 by linarith)
      simp only [ite_true]
      linarith only [cut,nr,nm,ng,nc]
    by_cases re : 2 ≤ n.factorization p
    · have mr : p ∈ R := Finset.mem_filter.mpr ⟨m,eq2,re⟩
      have e : p^2 ≤ f p := Nat.pow_le_pow_right pr.pos re
      have er : (p:ℚ)^2 ≤ f p := by exact_mod_cast e
      have cut := one_div_le_one_div_of_le (by positivity : (0:ℚ)<(p:ℚ)^2+1)
        (show (p:ℚ)^2+1 ≤ (f p:ℚ)+1 by linarith)
      simp only [if_neg eq2,if_pos mr]
      linarith only [cut,nm,ng,nc]
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have e : n.factorization p=1 := by omega
    have fp : f p=p := by simp [f,e]
    rw [fp]
    by_cases me : ∃ k ≤ p+1, p+1=2^k
    · have mm : p ∈ M := Finset.mem_filter.mpr ⟨m,eq2,e,me⟩
      simp only [if_neg eq2,if_pos mm]
      linarith only [nr,ng,nc]
    by_cases ht : p ≤ C
    · have mt : p ∈ targets n := Finset.mem_filter.mpr ⟨mem,large m eq2,e,me,ht⟩
      simp only [if_neg eq2,if_pos mt]
      linarith only [nr,nm,nc]
    · have cr : (C:ℚ) ≤ (p:ℚ) := by exact_mod_cast (Nat.le_of_lt (not_le.mp ht))
      have cut := one_div_le_one_div_of_le cp' (show (C:ℚ) ≤ (p:ℚ)+1 by linarith)
      simp only [if_neg eq2]
      linarith only [cut,nr,nm,ng]
  have mass := (product_loss O f).trans (Finset.sum_le_sum point)
  change 1-V ≤ _ at mass
  have subR : R ⊆ O := Finset.filter_subset _ _
  have subM : M ⊆ O := Finset.filter_subset _ _
  have subG : targets n ⊆ O := by
    intro p hp
    obtain ⟨m,lo,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨m,fun t => (Nat.not_lt.mpr lo)
      (props p (List.mem_toFinset.mp (Finset.mem_filter.mp t).1)).2.2⟩
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr subR,Finset.inter_eq_right.mpr subM,Finset.inter_eq_right.mpr subG,
    Finset.sum_const, nsmul_eq_mul] at mass
  have binary : (O.filter (fun p => p=2)).card=1 := by simp [Finset.filter_eq',two]
  have oc := (Finset.card_le_card (show O ⊆ n.primeFactors from Finset.sdiff_subset)).trans
    (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn)
  have ct : (O.card:ℚ)*(1/(C:ℚ)) ≤ 1/10000 := by
    rw [mul_one_div,div_le_div_iff₀ (by exact_mod_cast cp) (by norm_num)]
    exact_mod_cast (by dsimp [C]; omega : O.card*10000 ≤ 1*C)
  rw [binary] at mass
  norm_num only [Nat.cast_one,one_mul] at mass
  linarith

private theorem sparse_tail (P : Finset ℕ) {k : ℕ}
    (lo : ∀ p ∈ P, 4^k ≤ p)
    (count : ∀ j ≥ k, (P.filter (fun p => 4^j ≤ p ∧ p < 4^(j+1))).card ≤ 2^j) :
    (∑ p ∈ P, (1:ℚ)/((p:ℚ)+1)) ≤ 2/(2:ℚ)^k := by
  let w := fun p : ℕ => (1:ℚ)/((p:ℚ)+1)
  let A := fun i : ℕ => P.filter (fun p => p < 4^i)
  have step (i : ℕ) (hi : k ≤ i) :
      (∑ p ∈ A (i+1), w p) ≤ (∑ p ∈ A i, w p) + 1/(2:ℚ)^i := by
    let B := P.filter (fun p => 4^i ≤ p ∧ p < 4^(i+1))
    have hsub : A i ⊆ A (i+1) := fun p m => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp m).1,((Finset.mem_filter.mp m).2).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ i))⟩
    have hdiff : A (i+1) \ A i = B := by
      ext p; simp only [A,B,Finset.mem_sdiff,Finset.mem_filter]; by_cases h : p ∈ P <;> simp [h,and_comm]
    have eq := Finset.sum_sdiff hsub (f := w)
    rw [hdiff] at eq
    have bound : (∑ p ∈ B, w p) ≤ ∑ _p ∈ B, (1:ℚ)/(4:ℚ)^i := by
      apply Finset.sum_le_sum
      intro p m
      have h : (4:ℚ)^i ≤ p := by exact_mod_cast (Finset.mem_filter.mp m).2.1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have card : (B.card:ℚ) ≤ (2:ℚ)^i := by exact_mod_cast count i hi
    have four : (4:ℚ)^i = (2:ℚ)^i*(2:ℚ)^i := by rw [←mul_pow]; norm_num
    have iden : (2:ℚ)^i*(1/(4:ℚ)^i) = 1/(2:ℚ)^i := by rw [four]; field_simp
    simp only [Finset.sum_const,nsmul_eq_mul] at bound
    linarith only [eq,bound,(mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ (1:ℚ)/(4:ℚ)^i)),iden]
  have cumBound (m : ℕ) : (∑ p ∈ A (k+m), w p) ≤ 2/(2:ℚ)^k - 2/(2:ℚ)^(k+m) := by
    induction m with
    | zero =>
      have emp : A k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p m =>
        (Nat.not_lt.mpr (lo p (Finset.mem_filter.mp m).1)) (Finset.mem_filter.mp m).2)
      simp [emp]
    | succ m ih =>
      have st := step (k+m) (by omega)
      change (∑ p ∈ A (k+m+1), w p) ≤ _
      rw [show k+(m+1)=k+m+1 by omega,pow_succ]
      rw [show 2/((2:ℚ)^(k+m)*2)=1/(2:ℚ)^(k+m) by field_simp]
      apply st.trans
      calc
        _ ≤ (2/(2:ℚ)^k - 2/(2:ℚ)^(k+m))+1/(2:ℚ)^(k+m) := add_le_add_left ih _
        _ = _ := by ring
  let m := P.sup id + 1
  have allp : A (k+m) = P := Finset.filter_true_of_mem (by
    intro p hp
    have le : p ≤ P.sup id := Finset.le_sup (f := id) hp
    have exp := (Nat.lt_two_pow_self (n := k+m)).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) (k+m))
    dsimp [m] at *; omega)
  have h := cumBound m
  rw [allp] at h
  exact h.trans (sub_le_self _ (by positivity))

/-- Bounds for a fixed least simple non-Mersenne prime in the window. -/
def H1 : Prop :=
  ∀ p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    16 ≤ padicValNat 2 n → 
    let P := n.primeFactors.filter (fun r => 128 ≤ r ∧ n.factorization r=1 ∧
      ¬ (∃ k ≤ r+1, r+1=2^k) ∧ r ≤ 10000*(padicValNat 2 n+2))
    p ∈ P → (∀ q ∈ P, p ≤ q) →
    padicValNat 2 n ≤ B

/-- A uniform upper bound on the population of the large shells. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    16 ≤ padicValNat 2 n →
    let P := n.primeFactors.filter (fun r => 128 ≤ r ∧ n.factorization r=1 ∧
      ¬ (∃ k ≤ r+1, r+1=2^k) ∧ r ≤ 10000*(padicValNat 2 n+2))
    ∀ j ≥ K,
    (P.filter (fun p => 4^j ≤ p ∧ p < 4^(j+1))).card ≤ 2^j

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1.H3 := by
  classical
  intro fixed sparse
  choose B hB using fixed
  obtain ⟨K,hK⟩ := sparse
  let J := max K 14
  let A := (Finset.range (4^J)).sup B
  refine ⟨max A 16,?_⟩
  intro n hn S spec card big heavy four mult bal seed
  by_cases ha : 16 ≤ padicValNat 2 n
  · have low (r : ℕ) (rp : r.Prime) (gt : 2 < r) (lt : r < 128) : ¬r^2 ∣ n := fun d =>
      (Nat.not_le.mpr lt) (big r ((spec r).mpr ⟨rp,by omega,d⟩)).1
    have mass : (1:ℚ)/4000 ≤ ∑ p ∈ targets n, 1/((p:ℚ)+1) := simple_prime_mass hn low ha
    have non : (targets n).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at mass
      norm_num at mass
    let p := (targets n).min' non
    have pm : p ∈ targets n := Finset.min'_mem _ _
    have least : ∀ q ∈ targets n, p ≤ q := fun q hq => Finset.min'_le _ _ hq
    have sm : p < 4^J := by
      by_contra! far
      have upper := sparse_tail (targets n) (k := J) (fun q hq => far.trans (least q hq))
        (fun j hj => hK n hn S spec card big heavy four mult bal seed ha j ((le_max_left K 14).trans hj))
      have jbig : 14 ≤ J := le_max_right _ _
      have exp : (16384:ℚ) ≤ (2:ℚ)^J := by exact_mod_cast
        (show 16384 ≤ 2^J from Nat.pow_le_pow_right (by decide : 0 < 2) jbig)
      have bound := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 2) (by norm_num : (0:ℚ)<16384) exp
      linarith
    exact (hB p n hn S spec card big heavy four mult bal seed ha pm least).trans
      ((Finset.le_sup (f := B) (Finset.mem_range.mpr sm)).trans (le_max_left A 16))
  · exact (by omega : padicValNat 2 n ≤ 16).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R3
