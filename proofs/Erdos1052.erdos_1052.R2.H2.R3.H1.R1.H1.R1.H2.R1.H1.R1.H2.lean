import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Coprime odd levels of an exponent give cyclotomic factors whose prime shifts
can be distributed across the simple denominator primes. The transport and
the odd-level Mersenne bound were established in PR 59324. For even levels,
a finite residue calculation restricts the possible Mersenne leaves and their
first two minimal ancestors. This strictly lowers the maximum reciprocal
mass below that required by a packet with pure power-of-two output.
-/
open Finset

/-- Distribute the exact shifted-prime balance over any factorization of its
numerator. Removing the largest remaining prime ensures no unprocessed shift
can still supply that prime. -/
theorem distribute_packets (I S : Finset ℕ) (B : ℕ → ℕ) (C : ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : (∏ i ∈ I, B i)*(∏ p ∈ S, (1+p)) = C*(∏ p ∈ S, p)) :
    ∃ M : ℕ → ℕ, ∃ T : ℕ → Finset ℕ, (∏ i ∈ I, M i) = C ∧
      ∀ i ∈ I, T i ⊆ S ∧ B i*(∏ p ∈ T i, (1+p)) = M i*(∏ p ∈ T i, p) := by
  classical
  induction S using Finset.induction_on_max generalizing B with
  | empty =>
    refine ⟨B,fun _ => ∅, by simpa using bal,?_⟩
    simp
  | insert p S smaller ih =>
    have off : p ∉ S := fun h => (smaller p h).false
    have pp := (primes p (mem_insert_self _ _)).1
    have lo := (primes p (mem_insert_self _ _)).2
    have rest (r : ℕ) (hr : r ∈ S) := primes r (mem_insert_of_mem hr)
    have notShift (r : ℕ) (hr : r ∈ insert p S) : ¬ p ∣ 1+r := by
      rcases mem_insert.mp hr with heq|hr
      · subst r
        intro h; have : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp h; exact pp.not_dvd_one this
      · have lt := smaller r hr
        have ro := (rest r hr).1.odd_of_ne_two (by have := (rest r hr).2; omega)
        have po := pp.odd_of_ne_two (by omega)
        obtain ⟨i,hi⟩ := ro
        obtain ⟨j,hj⟩ := po
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hit : p ∣ (∏ i ∈ I, B i)*(∏ r ∈ insert p S, (1+r)) := bal ▸
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t) (mem_insert_self p S)) C
    have into := (pp.dvd_mul.mp hit).resolve_right
      (fun h => by obtain ⟨r,hr,dh⟩ := (pp.prime.dvd_finsetProd_iff _).mp h; exact notShift r hr dh)
    obtain ⟨j,hj,dj⟩ := (pp.prime.dvd_finsetProd_iff _).mp into
    obtain ⟨z,hz⟩ := dj
    let B' := Function.update B j (z*(1+p))
    have bnew : (∏ i ∈ I, B' i) = z*(1+p)*∏ i ∈ I.erase j, B i := by
      simpa [B', Finset.sdiff_singleton_eq_erase] using Finset.prod_update_of_mem hj B (z*(1+p))
    have bold : (∏ i ∈ I, B i) = p*z*∏ i ∈ I.erase j, B i := by
      rw [← hz, Finset.mul_prod_erase _ _ hj]
    rw [bold, Finset.prod_insert off, Finset.prod_insert off] at bal
    have newBal : (∏ i ∈ I, B' i)*(∏ r ∈ S,(1+r)) = C*(∏ r ∈ S,r) := by
      rw [bnew]
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      linear_combination bal
    obtain ⟨M,T,product,tracks⟩ := ih B' rest newBal
    refine ⟨M,Function.update T j (insert p (T j)),product,?_⟩
    intro i hi
    obtain ⟨sub,track⟩ := tracks i hi
    by_cases eq : i=j
    · subst i
      rw [Function.update_self]
      have nf : p ∉ T j := fun h => off (sub h)
      refine ⟨insert_subset_insert _ sub,?_⟩
      simp only [B',Function.update_self] at track
      rw [hz,prod_insert nf,prod_insert nf]
      linear_combination p*track
    · rw [Function.update_of_ne eq]
      rw [show B' i = B i by simp [B',eq]] at track
      exact ⟨sub.trans (subset_insert _ _),track⟩

/-- In any distribution of a power of two times the fixed odd core, at most
log-two of the core many packets can still have a nontrivial odd part. -/
theorem pure_packet {n a c : ℕ} {M : ℕ → ℕ} (odd : Odd c) (large : c < 2^n)
    (eq : (∏ i ∈ range (n+1), M i) = 2^a*c) :
    ∃ i ∈ range n, ∃ k : ℕ, M i = 2^k := by
  classical
  let oddpart := fun m : ℕ => m / 2^(m.factorization 2)
  have multi (x y : ℕ) : oddpart (x*y) = oddpart x * oddpart y := Nat.ordCompl_mul x y 2
  have prod_rule (s : Finset ℕ) : oddpart (∏ i ∈ s, M i) = ∏ i ∈ s, oddpart (M i) := by
    induction s using Finset.induction_on with
    | empty => simp [oddpart]
    | @insert i s off ih => rw [prod_insert off, prod_insert off, multi, ih]
  have nz : ∀ i ∈ range (n+1), M i ≠ 0 := Finset.prod_ne_zero_iff.mp
    (eq ▸ (mul_ne_zero (by positivity) odd.pos.ne'))
  have positive (i : ℕ) (hi : i∈range (n+1)) : 0 < oddpart (M i) :=
    Nat.ordCompl_pos 2 (nz i hi)
  have endprod := congrArg oddpart eq
  rw [prod_rule,show oddpart (2^a*c)=c from Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two odd.not_two_dvd_nat,
    Finset.prod_range_succ] at endprod
  by_contra! none
  have two (i : ℕ) (hi : i∈range n) : 2 ≤ oddpart (M i) := by
    have pos := positive i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    by_contra! h
    have one : oddpart (M i)=1 := by omega
    have fac := Nat.ordProj_mul_ordCompl_eq_self (M i) 2
    change 2^((M i).factorization 2)*oddpart (M i)=M i at fac
    rw [one,mul_one] at fac
    exact none i hi _ fac.symm
  have low : 2^n ≤ ∏ i ∈ range n, oddpart (M i) := by
    simpa using Finset.prod_le_prod (s:=range n) (f:=fun _ : ℕ => 2) (g:=fun i => oddpart (M i))
      (fun _ _ => Nat.zero_le _) two
  have last := positive n (Finset.mem_range.mpr (by omega))
  nlinarith

theorem pure_series {q x n a c u : ℕ} {S : Finset ℕ} (oq : Odd q) (oc : Odd c)
    (large : c < 2^n) (top : 2^(x*q^n)+1 ∣ u)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : u*(∏ p ∈ S,(1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    ∃ j < n, ∃ F k : ℕ, ∃ T : Finset ℕ, T ⊆ S ∧
      F*(2^(x*q^j)+1) = (2^(x*q^j))^q+1 ∧
      F*(∏ p ∈ T,(1+p)) = 2^k*(∏ p ∈ T,p) := by
  classical
  let N : ℕ → ℕ := fun j => 2^(x*q^j)+1
  let block : ℕ → ℕ := fun j => N (j+1) / N j
  have step (j : ℕ) : N j ∣ N (j+1) := by
    have h := oq.nat_add_dvd_pow_add_pow ((2:ℕ)^(x*q^j)) 1
    simpa [N,pow_succ q,← mul_assoc, pow_mul] using h
  have identity (j : ℕ) : block j*N j = N (j+1) := Nat.div_mul_cancel (step j)
  have telescope (t : ℕ) : (∏ j ∈ range t, block j)*N 0 = N t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ]
      calc
        _ = block t * ((∏ j ∈ range t,block j)*N 0) := by ring
        _ = N (t+1) := by rw [ih,identity]
  have ud : (∏ j ∈ range n,block j) ∣ u :=
    ((dvd_mul_right _ (N 0)).trans (show (∏ j ∈ range n,block j)*N 0 ∣ N n from (telescope n) ▸ dvd_refl _)).trans
      top
  obtain ⟨z,hz⟩ := ud
  let B := fun i : ℕ => if i = n then z else block i
  have prodB : (∏ i ∈ range (n+1), B i) = u := by
    rw [prod_range_succ, hz]
    apply congrArg₂ (·*·)
    · exact prod_congr rfl (fun i hi => if_neg (Nat.ne_of_lt (mem_range.mp hi)))
    · simp [B]
  have eqB : (∏ i ∈ range (n+1),B i)*(∏ p ∈ S,(1+p)) = (2^(a+1)*c)*(∏ p ∈ S,p) := by
    rw [prodB,bal,pow_succ]; ring
  obtain ⟨M,T,prodM,hT⟩ := distribute_packets _ _ _ _ primes eqB
  obtain ⟨j,hj,k,hk⟩ := pure_packet oc large prodM
  have lt := mem_range.mp hj
  have jf : j ∈ range (n+1) := mem_range.mpr (by omega)
  obtain ⟨sub,track⟩ := hT j jf
  refine ⟨j,lt,block j,k,T j,sub,?_,?_⟩
  · change block j*N j = _
    rw [identity]; simp [N,pow_succ q,← mul_assoc,pow_mul]
  · simpa [B, Nat.ne_of_lt lt, hk] using track

/-- Odd factors of shifts in a packet with pure power-of-two output occur
in its own denominator, with a single copy in the complete product. -/
theorem packet_forest {F k : ℕ} {T : Finset ℕ}
    (primes : ∀ p ∈ T, p.Prime ∧ 3 ≤ p)
    (eq : F*(∏ p ∈ T,(1+p))=2^k*(∏ p ∈ T,p)) :
    ∃ L ⊆ T, (∀ p ∈ L, ∃ j : ℕ, p+1=2^j) ∧
      ∃ child : ℕ → ℕ, (∀ p∈T\L,child p∈T ∧ child p ∣ 1+p) ∧ Set.InjOn child ↑(T\L) := by
  classical
  let L := T.filter (fun p => ∃ j : ℕ, p+1=2^j)
  let N := T \ L
  have sub : L ⊆ T := filter_subset _ _
  have tpos : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).1.ne_zero)
  have spos : (∏ p ∈ T, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have fpos : F≠0 := by rintro rfl; simp [tpos] at eq
  have one (r : ℕ) (hr : r ∈ T) : (∑ p ∈ T,(1+p).factorization r) ≤ 1 := by
    have pr := (primes r hr).1
    have r2 : r ≠ 2 := by have := (primes r hr).2; omega
    have not2 : ¬ r ∣ 2^k := fun dv => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    have val : (∏ p ∈ T,p).factorization r=1 := by
      rw [Nat.factorization_prod (fun p hp => (primes p hp).1.ne_zero), Finsupp.finsetSum_apply]
      rw [sum_congr rfl (fun p hp => by rw [(primes p hp).1.factorization,Finsupp.single_apply])]
      simp [hr]
    have factor := congrArg (fun m : ℕ => m.factorization r) eq
    simp only [Nat.factorization_mul fpos spos, Nat.factorization_mul (by positivity : 2^k ≠ 0) tpos,
      Finsupp.add_apply, val, Nat.factorization_eq_zero_of_not_dvd not2, zero_add,
      Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] at factor
    omega
  have child (p : ℕ) (hp : p ∈ N) : ∃ r ∈ T, r ∣ 1+p ∧ 2*r ≤ 1+p := by
    obtain ⟨ht,notleaf⟩ := mem_sdiff.mp hp
    have nz : 1+p ≠ 0 := by omega
    let j := (1+p) / 2^((1+p).factorization 2)
    have notone : j ≠ 1 := by
      intro hj
      have fac := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
      change 2^((1+p).factorization 2)*j = 1+p at fac
      rw [hj,mul_one] at fac
      exact notleaf (mem_filter.mpr ⟨ht,_,by simpa [Nat.add_comm] using fac.symm⟩)
    obtain ⟨r,prime,dvdj⟩ := Nat.exists_prime_and_dvd notone
    have dvd : r ∣ 1+p := dvdj.trans (Nat.ordCompl_dvd _ _)
    have r2 : r≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz dvdj
    have notpow : ¬r ∣ 2^k := fun h => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
    have rhs : r ∣ 2^k*(∏ p ∈ T,p) := eq ▸ dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem _ ht)) _
    obtain ⟨s,hs,ds⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((prime.dvd_mul.mp rhs).resolve_left notpow)
    have rt : r ∈ T := (Nat.prime_dvd_prime_iff_eq prime (primes s hs).1).mp ds ▸ hs
    have op := (primes p ht).1.odd_of_ne_two (by have := (primes p ht).2; omega)
    obtain ⟨v,hv⟩ := op
    have d2 : 2 ∣ 1+p := by omega
    have both := ((Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm r2)).mul_dvd_of_dvd_of_dvd d2 dvd
    exact ⟨r,rt,dvd,Nat.le_of_dvd (by omega) both⟩
  let successor := fun p : ℕ => if hp : p ∈ N then (child p hp).choose else 0
  have good (p : ℕ) (hp : p ∈ N) : successor p ∈ T ∧ successor p ∣ 1+p ∧ 2*successor p ≤ 1+p := by
    simpa [successor,hp] using (child p hp).choose_spec
  have inject : Set.InjOn successor N := by
    intro p hp s hs same
    by_contra different
    let r := successor p
    have rp := good p hp
    have rs := good s hs
    rw [← same] at rs
    have pr := (primes r rp.1).1
    have pair : ({p,s} : Finset ℕ) ⊆ T := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (mem_sdiff.mp hp).1
      · exact (mem_sdiff.mp hs).1
    have sumle := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair different] at sumle
    have first := pr.factorization_pos_of_dvd (by omega : 1+p ≠ 0) rp.2.1
    have second := pr.factorization_pos_of_dvd (by omega : 1+s ≠ 0) rs.2.1
    have total := one r rp.1
    omega
  exact ⟨L,sub,fun p hp => (mem_filter.mp hp).2,successor,
    fun p hp => ⟨(good p hp).1,(good p hp).2.1⟩,inject⟩

theorem ratio_budget {b u : ℕ} {S T : Finset ℕ} (bnz : 0 < b)
    (bu : b ≤ u) (pr : ∀ p ∈ S, p.Prime) (sub : T ⊆ S)
    (eq : u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)) :
    (∏ p ∈ T, (1+1/(p:ℝ))) ≤ 2 := by
  have subset := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℝ)) sub
    (fun _ _ => by positivity) (fun p _ _ => by linarith [show 0 ≤ 1/(p:ℝ) by positivity])
  apply subset.trans
  have den0 : (0:ℝ) < ∏ p ∈ S,(p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).pos)
  have eqr := congrArg (fun n : ℕ => (n : ℝ)) eq
  push_cast at eqr
  have mono : (b:ℝ) ≤ u := by exact_mod_cast bu
  have upos : (0:ℝ) < u := by exact_mod_cast bnz.trans_le bu
  have prod : (∏ p ∈ S, (1+1/(p:ℝ))) =
      (∏ p ∈ S, (1+(p:ℝ))) / ∏ p ∈ S,(p:ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have non : (p:ℝ) ≠ 0 := by exact_mod_cast (pr p hp).ne_zero
    field_simp
    <;> ring
  rw [prod]
  apply (div_le_iff₀ den0).mpr
  apply le_of_mul_le_mul_left (a:= (u:ℝ)) _ upos
  rw [eqr]
  nlinarith [mul_nonneg (sub_nonneg.mpr mono) den0.le]

namespace ForestBound

lemma leaf_weights (L : Finset ℕ) (i : ℕ → ℕ) (X : ℝ) (hX : 8 ≤ X)
    (shape : ∀ p ∈ L, (p : ℝ) + 1 = 4 * X * 4 ^ i p) :
    X * (∑ p ∈ L, 1 / ((p : ℝ) - 1)) ≤ 16 / 45 := by
  classical
  have inj : Set.InjOn i ↑L := by
    intro a ha b hb he
    have hab := shape a ha
    rw [he, ← shape b hb] at hab
    exact_mod_cast (show (a : ℝ) = b by linarith)
  have single (p : ℕ) (hp : p ∈ L) : X * (1 / ((p : ℝ)-1)) ≤
      (4/15 : ℝ) * (1/4 : ℝ) ^ i p := by
    have pows : 1 ≤ (4:ℝ)^i p := one_le_pow₀ (by norm_num)
    have prod : 8 ≤ X * 4 ^ i p := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr pows)]
    have form := shape p hp
    have pos : 0 < (p : ℝ)-1 := by nlinarith
    rw [div_pow, one_pow, mul_one_div, mul_one_div]
    apply (div_le_div_iff₀ pos (by positivity)).mpr
    nlinarith
  have series := hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)
  have hs := series.summable.sum_le_tsum (L.image i) (fun n _ => by positivity)
  rw [series.tsum_eq, Finset.sum_image inj] at hs
  norm_num only [show (1-(1/4:ℝ))⁻¹ = 4/3 by norm_num] at hs
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ L, (4/15 : ℝ) * (1/4 : ℝ)^i p := Finset.sum_le_sum single
    _ ≤ 16/45 := by rw [← Finset.mul_sum]; linarith

lemma reciprocal_product (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
    1 - (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤
      ∏ p ∈ T, (1 + 1 / (p : ℝ))⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T ht ih =>
    have p2 : 2 ≤ p := hp p (by simp)
    have pr : (2 : ℝ) ≤ p := by exact_mod_cast p2
    have sub : ∀ k ∈ T, 2 ≤ k := fun k hk => hp k (by simp [hk])
    have acc := ih sub
    have sumNonneg : 0 ≤ ∑ k ∈ T, 1 / ((k : ℝ)-1) := by
      apply Finset.sum_nonneg
      intro k hk
      have bound : (2:ℝ) ≤ k := by exact_mod_cast sub k hk
      exact one_div_nonneg.mpr (by linarith)
    have pos : 0 < (p:ℝ) := by linarith
    have den : 0 < (p:ℝ)-1 := by linarith
    have scal : (1 + 1 / (p:ℝ))⁻¹ = (p:ℝ) / (p + 1) := by field_simp
    rw [Finset.sum_insert ht, Finset.prod_insert ht, scal]
    apply le_trans _ (mul_le_mul_of_nonneg_left acc (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hdiv : 1 ≤ (1 / ((p:ℝ)-1)) * (p+1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ den]; linarith
    linarith

lemma forest_impossible (T L : Finset ℕ) (i : ℕ → ℕ) (X : ℝ) (q : ℕ)
    (hX : 8 ≤ X) (hq : 2 ≤ q) (hp : ∀ p ∈ T, 2 ≤ p)
    (shape : ∀ p ∈ L, (p : ℝ)+1 = 4*X*4^i p)
    (tree : (∑ p ∈ T, 1/((p:ℝ)-1)) ≤ 2 * ∑ p ∈ L, 1/((p:ℝ)-1))
    (ratio : (∏ p ∈ T, (1 + 1/(p:ℝ))⁻¹) = (1 + 1 / X^q) / (1 + 1/X)) : False := by
  have b := leaf_weights L i X hX shape
  have a := reciprocal_product T hp
  rw [ratio] at a
  have xp : 0 < X := by linarith
  have havePow : X^2 ≤ X^q := pow_le_pow_right₀ (by linarith) hq
  have hi : 1/X^q ≤ 1/X^2 := one_div_le_one_div_of_le (by positivity) havePow
  have scaled := mul_le_mul_of_nonneg_left tree xp.le
  have cut : (1 - 32/(45*X)) ≤ (1+1/X^2)/(1+1/X) := by
    apply le_trans _ (a.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    have : (∑ p ∈ T, 1/((p:ℝ)-1)) ≤ 32/(45*X) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    linarith
  field_simp [ne_of_gt xp] at cut
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) xp.le]

end ForestBound

namespace ForestBound

lemma pure_packet_impossible (x q : ℕ) (T L : Finset ℕ) (ox : Odd x) (hx : 3 ≤ x)
    (hq : 2 ≤ q) (sub : L ⊆ T) (ps : ∀ p ∈ T, p.Prime ∧ 2^x < p)
    (leaves : ∀ p ∈ L, ∃ k : ℕ, p+1 = 2^k)
    (tree : (∑ p ∈ T, 1/((p:ℝ)-1)) ≤ 2 * ∑ p ∈ L, 1/((p:ℝ)-1))
    (ratio : (∏ p ∈ T, (1 + 1/(p:ℝ))) =
        (1 + 1/(2:ℝ)^x) / (1 + 1/((2:ℝ)^x)^q)) : False := by
  classical
  have lift (p : ℕ) (hp : p ∈ L) : ∃ i : ℕ, (p:ℝ)+1 = 4*(2:ℝ)^x*4^i := by
    obtain ⟨k, hk⟩ := leaves p hp
    obtain ⟨pp, g⟩ := ps p (sub hp)
    have xk : x < k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have mm : mersenne k = p := by unfold mersenne; omega
    have oddk := (Nat.Prime.of_mersenne (mm ▸ pp)).odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := oddk
    obtain ⟨v,hv⟩ := ox
    let i := (k-x-2)/2
    have ki : k = x + 2 + 2*i := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    have realHK : (p:ℝ)+1 = 2^k := by exact_mod_cast hk
    rw [realHK, ki, pow_add, pow_add, pow_mul]
    ring
  let i : ℕ → ℕ := fun p => if hp : p∈L then (lift p hp).choose else 0
  have shape (p : ℕ) (hp : p∈L) : (p:ℝ)+1 = 4*(2:ℝ)^x*4^(i p) := by
    simpa [i,hp] using (lift p hp).choose_spec
  apply forest_impossible T L i ((2:ℝ)^x) q _ hq (fun p h => (ps p h).1.two_le) shape tree
  · rw [Finset.prod_inv_distrib, ratio, inv_div]
  · calc
      (8:ℝ) = 2^3 := by norm_num
      _ ≤ 2^x := pow_le_pow_right₀ (by norm_num) hx

end ForestBound

namespace ForestBound

lemma packet_ratio (x q F k : ℕ) (T : Finset ℕ) (hx : 3 ≤ x) (hq : 2 ≤ q)
    (ps : ∀ p ∈ T, p.Prime)
    (block : F * (2^x+1) = (2^x)^q + 1)
    (track : F * (∏ p ∈ T, (1+p)) = 2^k * (∏ p ∈ T, p))
    (budget : (∏ p ∈ T, (1 + 1/(p:ℝ))) ≤ 2) :
    (∀ p ∈ T, 2^x < p) ∧ (∏ p ∈ T, (1 + 1/(p:ℝ))) =
        (1 + 1/(2:ℝ)^x) / (1 + 1/((2:ℝ)^x)^q) := by
  classical
  let X : ℕ := 2^x
  let w := x*(q-1)
  let W : ℕ := 2^w
  let P := ∏ p ∈ T, (1+1/(p:ℝ))
  have xbig : 8 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  have ab : X^q = W*X := by
    have : q = (q-1)+1 := by omega
    conv_lhs => rw [this, pow_succ]
    simp [X,W,w,pow_mul]
  have wbig : 2 ≤ W := by
    have : 1 ≤ w := by dsimp [w]; exact Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) this
  have bc : F*(X+1) = W*X + 1 := by simpa only [← ab] using block
  have fw : F < W := by
    by_contra! bad
    have := Nat.mul_le_mul_right (X+1) bad
    nlinarith
  have wf : W < 2*F := by
    by_contra! bad
    have := Nat.mul_le_mul_right X bad
    nlinarith [Nat.mul_le_mul_left F (by omega : 1 ≤ X)]
  have ft : 0 < F := by omega
  have scale : (F:ℝ)*P = 2^k := by
    have nz : (∏ p ∈ T, (p:ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (ps p hp).ne_zero)
    have z : (F:ℝ) * (∏ p ∈ T, (1+(p:ℝ))) = (2:ℝ)^k * (∏ p ∈ T, (p:ℝ)) := by
      have eq := congrArg (Nat.castRingHom ℝ) track
      simpa using eq
    apply mul_right_cancel₀ nz
    dsimp [P]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    convert z using 2
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p:ℝ) ≠ 0 := by exact_mod_cast (ps p hp).ne_zero
    field_simp
    <;> ring
  have p1 : 1 ≤ P := Finset.one_le_prod (fun p _ => by linarith [show 0 ≤ 1/(p:ℝ) by positivity])
  have sk1 : F ≤ 2^k := by
    exact_mod_cast (show (F:ℝ) ≤ (2:ℝ)^k by nlinarith [show 0 ≤ (F:ℝ) by positivity])
  have sk2 : 2^k ≤ 2*F := by
    change P ≤ 2 at budget
    exact_mod_cast (show (2:ℝ)^k ≤ 2*F by nlinarith [mul_nonneg (show 0 ≤ (F:ℝ) by positivity) (sub_nonneg.mpr budget)])
  have kw : k = w := by
    rcases lt_trichotomy k w with h|h|h
    · have a : 2^(k+1) ≤ W := Nat.pow_le_pow_right (by decide) h
      rw [pow_succ] at a
      omega
    · exact h
    · have a := Nat.pow_le_pow_right (by decide : 0<2) (show w+1 ≤ k by omega)
      rw [pow_succ] at a
      change W*2 ≤ 2^k at a
      omega
  have wb : (W:ℝ) > 0 := by exact_mod_cast (show 0<W by omega)
  have xb : (X:ℝ) > 0 := by exact_mod_cast (show 0<X by omega)
  have fb : (F:ℝ) > 0 := by exact_mod_cast ft
  have sr : (F:ℝ)*P = W := by simpa [W,kw] using scale
  have br : (F:ℝ)*((X:ℝ)+1) = (W:ℝ)*X + 1 := by exact_mod_cast bc
  have wr : (X:ℝ)^q = (W:ℝ)*X := by exact_mod_cast ab
  have key : P = (1+1/(X:ℝ))/(1+1/(X:ℝ)^q) := by
    rw [wr]
    apply (eq_div_iff (by positivity)).mpr
    field_simp
    linear_combination ((X:ℝ)+1)*sr - P*br
  have small : P < 1+1/(X:ℝ) := by
    rw [key]
    apply div_lt_self (by positivity) (by linarith [show 0 < 1/(X:ℝ)^q by positivity])
  refine ⟨?_, by simpa [X,P] using key⟩
  intro p hp
  have pn : 0 < (p:ℝ) := by exact_mod_cast (ps p hp).pos
  have term : 1+1/(p:ℝ) ≤ P := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f:=fun r : ℕ => 1+1/(r:ℝ))
      (Finset.singleton_subset_iff.mpr hp)
      (fun _ _ => by positivity) (fun r _ _ => by linarith [show 0 ≤ 1/(r:ℝ) by positivity])
    simpa [P] using h
  have lt : 1/(p:ℝ) < 1/(X:ℝ) := by linarith
  exact_mod_cast (lt_of_not_ge (fun h => (not_lt_of_ge (one_div_le_one_div_of_le pn h)) lt) : (X:ℝ)<p)

end ForestBound

namespace ForestDiscount
open Finset

/-- Dyadic saving forced by a composite among the next H minimal ancestors. -/
noncomputable def discount : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h+1,p => if (2*p-1).Prime then discount h (2*p-1)/2 else 1/2

lemma discount_bounds (H p : ℕ) : 0 ≤ discount H p ∧ discount H p ≤ 1/2 := by
  induction H generalizing p with
  | zero => norm_num [discount]
  | succ h ih =>
    have := ih (2*p-1)
    simp only [discount]
    split <;> constructor <;> linarith

lemma discount_next (H p : ℕ) : discount H p ≤ discount (H+1) p := by
  induction H generalizing p with
  | zero => exact (discount_bounds _ _).1
  | succ h ih =>
    have := ih (2*p-1)
    conv_lhs => rw [discount]
    conv_rhs => rw [discount]
    split <;> linarith

lemma discount_mono (p : ℕ) : Monotone (fun h => discount h p) :=
  monotone_nat_of_le_succ (fun h => discount_next h p)

lemma minimal (H r p : ℕ) (same : p=2*r-1) (prime : p.Prime) :
    2*discount H r ≤ discount H p := by
  subst p
  cases H with
  | zero => simp [discount]
  | succ h =>
    rw [discount, if_pos prime]
    linarith [discount_next h (2*r-1)]

noncomputable def capacity (H p : ℕ) : ℝ := (2-discount H p)/((p:ℝ)-1)
noncomputable def weight (p : ℕ) : ℝ := 1/((p:ℝ)-1)

lemma capacity_ge (H p : ℕ) (hp : 2 ≤ p) : weight p ≤ capacity H p := by
  have pr : (2:ℝ) ≤ p := by exact_mod_cast hp
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ (p:ℝ)-1)
  linarith [(discount_bounds H p).2]

lemma edge (H p r : ℕ) (hp : p.Prime) (rp : 2 ≤ r) (pp : 2 ≤ p)
    (either : p = 2*r-1 ∨ 4*r ≤ 1+p) : capacity H p ≤ capacity H r - weight r := by
  have pr : (2:ℝ) ≤ p := by exact_mod_cast pp
  have rr : (2:ℝ) ≤ r := by exact_mod_cast rp
  have full := discount_bounds H r
  have dp := discount_bounds H p
  dsimp [capacity,weight]
  rw [← sub_div]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  rcases either with eq|large
  · have natEq : p+1=2*r := by omega
    have realEq : (p:ℝ)+1=2*r := by exact_mod_cast natEq
    have m := minimal H r p eq hp
    nlinarith [mul_nonneg (sub_nonneg.mpr m) (show 0 ≤ (r:ℝ)-1 by linarith)]
  · have big : 4*(r:ℝ) ≤ 1+p := by exact_mod_cast large
    have mul1 := mul_nonneg (show 0 ≤ 1-discount H r by linarith)
      (show 0 ≤ ((p:ℝ)-1)-4*((r:ℝ)-1) by linarith)
    have mul2 := mul_nonneg (show 0 ≤ 4*(1-discount H r)-(2-discount H p) by linarith)
      (show 0 ≤ (r:ℝ)-1 by linarith)
    nlinarith

lemma sum_le_leaves (H : ℕ) (T L : Finset ℕ) (sub : L ⊆ T) (s : ℕ → ℕ)
    (primes : ∀ p∈T, p.Prime ∧ 3 ≤ p)
    (good : ∀ p∈T\L, s p ∈ T ∧ s p ∣ 1+p)
    (inject : Set.InjOn s ↑(T\L)) :
    (∑ p∈T, weight p) ≤ ∑ p∈L, capacity H p := by
  classical
  let N := T\L
  have per (p : ℕ) (hp : p∈N) : capacity H p ≤ capacity H (s p)-weight (s p) := by
    have ps := primes p (mem_sdiff.mp hp).1
    obtain ⟨st,dv⟩ := good p hp
    have rs := primes (s p) st
    have two : 2 ∣ 1+p := by
      obtain ⟨z,hz⟩ := ps.1.odd_of_ne_two (by omega)
      exact ⟨z+1,by omega⟩
    have cp := (Nat.coprime_primes Nat.prime_two rs.1).mpr (by omega)
    obtain ⟨k,eq⟩ := cp.mul_dvd_of_dvd_of_dvd two dv
    apply edge H _ _ ps.1 (by omega) (by omega)
    by_cases one : k=1
    · left; simpa [one] using (show p = 2*s p*k-1 by omega)
    · right
      have nz : k≠0 := by rintro rfl; simp at eq
      have h := Nat.mul_le_mul_left (2*s p) (by omega : 2 ≤ k)
      omega
  have e := Finset.sum_le_sum per
  have injN : Set.InjOn s ↑N := inject
  have e2 : (∑ p∈N, capacity H p) ≤ ∑ r∈N.image s, (capacity H r-weight r) := by
    rw [sum_image injN]
    exact e
  have inside : N.image s ⊆ T := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact (good p hp).1
  have all := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => capacity H p - weight p)
    inside (fun p hp _ => sub_nonneg.mpr (capacity_ge H p (by have := (primes p hp).2; omega)))
  have split : (∑p∈N, capacity H p) + (∑p∈L, capacity H p) = ∑p∈T, capacity H p :=
    Finset.sum_sdiff sub
  have bound := e2.trans all
  rw [Finset.sum_sub_distrib] at bound
  linarith only [bound,split]

lemma composite_saving (p h H : ℕ) (pp : 2 ≤ p) (hi : 0<h) (depth : h ≤ H)
    (bad : ¬ (1+2^h*(p-1)).Prime) : (1/2:ℝ)^h ≤ discount H p := by
  apply le_trans _ (discount_mono p depth)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  clear depth hi H
  induction a generalizing p with
  | zero =>
    have eq : 1+2^(0+1)*(p-1) = 2*p-1 := by simp; omega
    simp [discount,eq ▸ bad]
  | succ a ih =>
    change (1/2:ℝ)^(a+1+1) ≤ (if (2*p-1).Prime then discount (a+1) (2*p-1)/2 else 1/2)
    by_cases prime : (2*p-1).Prime
    · rw [if_pos prime,pow_succ]
      have eq : 1+2^(a+1)*((2*p-1)-1) = 1+2^(a+1+1)*(p-1) := by
        rw [show (2*p-1)-1 = 2*(p-1) by omega,pow_succ (n:=a+1)]
        ring
      have h : (1/2:ℝ)^(a+1) ≤ discount (a+1) (2*p-1) := ih (2*p-1) (by omega) (eq ▸ bad)
      linarith
    · rw [if_neg prime]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1≤a+1+1 by omega)).trans_eq (pow_one _)

end ForestDiscount

namespace ForestDiscount
open Finset

lemma incompatible (T L : Finset ℕ) (d : ℕ → ℕ) (H q : ℕ) (X : ℝ)
    (hx : 1024 ≤ X) (hq : 2 ≤ q)
    (indices : ∀ p∈L, 1 ≤ d p) (shape : ∀ p∈L, (p:ℝ)+1 = 2^(d p)*X)
    (coeff : (∑ p∈L, (2-discount H p)/(2:ℝ)^(d p)) ≤ 99/100)
    (forest : (∑ p∈T, weight p) ≤ ∑ p∈L, capacity H p)
    (recip : 1 - (∑p∈T,weight p) ≤ (1+1/X^q)/(1+1/X)) : False := by
  have xp : 0 < X := by linarith
  have xm : 0 < X-1 := by linarith
  have point (p : ℕ) (hp : p∈L) :
      (X-1)*capacity H p ≤ (2-discount H p)/(2:ℝ)^(d p) := by
    have base : (2:ℝ) ≤ 2^(d p) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (indices p hp)
    have id := shape p hp
    have pp : 0 < (p:ℝ)-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr base) xp.le]
    have den := (discount_bounds H p).2
    dsimp [capacity]
    rw [mul_div_assoc', div_le_div_iff₀ pp (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 2-discount H p by linarith) (sub_nonneg.mpr base),
      congrArg (fun t : ℝ => t*(2-discount H p)) id]
  have sums := Finset.sum_le_sum point
  rw [←Finset.mul_sum] at sums
  have overall := (mul_le_mul_of_nonneg_left forest xm.le).trans (sums.trans coeff)
  have sqle : X^2 ≤ X^q := pow_le_pow_right₀ (by linarith) hq
  have invle := one_div_le_one_div_of_le (by positivity) sqle
  have h : 1-(99/100)/(X-1) ≤ (1+1/X^2)/(1+1/X) := by
    have step : (∑ p∈T,weight p) ≤ (99/100)/(X-1) := by
      rw [le_div_iff₀ xm, mul_comm]; exact overall
    apply le_trans (by linarith : 1-(99/100)/(X-1) ≤ 1-(∑p∈T,weight p))
    exact recip.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  field_simp at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) xp.le]

end ForestDiscount

namespace ForestDiscount
open Finset

lemma table_bound (L : Finset ℕ) (d w : ℕ → ℕ)
    (inj : Set.InjOn d ↑L) (index : ∀ p∈L, 0 < d p ∧ Odd (d p))
    (point : ∀ p∈L, d p ≤ 9 → 4*(2-discount 2 p) ≤ (w (d p):ℝ))
    (budget : 256*w 1 + 64*w 3 + 16*w 5 + 4*w 7 + w 9 ≤ 2012) :
    (∑p∈L, (2-discount 2 p)/(2:ℝ)^d p) ≤ 99/100 := by
  classical
  let S := L.filter (fun p => d p ≤ 9)
  let C := L\S
  let A : Finset ℕ := {1,3,5,7,9}
  have sl : S ⊆ L := filter_subset _ _
  have cl : C ⊆ L := sdiff_subset
  have sub : S.image d ⊆ A := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    have small := (Finset.mem_filter.mp hp).2
    obtain ⟨pos,k,eq⟩ := index p (sl hp)
    simp [A]
    omega
  have linked := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun j => (w j:ℝ)/(4*(2:ℝ)^j)) sub (fun _ _ _ => by positivity)
  rw [Finset.sum_image (inj.mono sl)] at linked
  have low : (∑p∈S, (2-discount 2 p)/(2:ℝ)^d p) ≤ 2012/2048 := by
    apply (Finset.sum_le_sum (g:=fun p => (w (d p):ℝ)/(4*(2:ℝ)^d p)) ?_).trans
    · apply linked.trans
      have rb : 256*(w 1:ℝ)+64*(w 3:ℝ)+16*(w 5:ℝ)+4*(w 7:ℝ)+w 9 ≤ 2012 := by exact_mod_cast budget
      norm_num [A]
      linarith
    · intro p hp
      have h := point p (sl hp) (Finset.mem_filter.mp hp).2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (2:ℝ)^d p by positivity)]
  have big (p : ℕ) (hp : p∈C) : 10 ≤ d p := by
    obtain ⟨hl,hs⟩ := Finset.mem_sdiff.mp hp
    by_contra! fail
    exact hs (Finset.mem_filter.mpr ⟨hl,by omega⟩)
  let f := fun p => d p-10
  have injF : Set.InjOn f ↑C := by
    intro a ha b hb eq
    have a10 := big a ha
    have b10 := big b hb
    dsimp [f] at eq
    exact inj (cl ha) (cl hb) (by omega)
  have series := hasSum_geometric_two.summable.sum_le_tsum (C.image f) (fun n _ => by positivity)
  rw [Finset.sum_image injF,tsum_geometric_two] at series
  have high : (∑p∈C, (2-discount 2 p)/(2:ℝ)^d p) ≤ 1/256 := by
    calc
      _ ≤ ∑ p∈C, (1/512:ℝ)*(1/2:ℝ)^(f p) := by
        apply Finset.sum_le_sum
        intro p hp
        have e : d p = 10 + f p := by have := big p hp; dsimp [f]; omega
        rw [e, pow_add, div_pow,one_pow,mul_one_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        norm_num
        nlinarith [mul_nonneg (discount_bounds 2 p).1 (show 0 ≤ (2:ℝ)^(f p) by positivity)]
      _ ≤ 1/256 := by rw [←Finset.mul_sum]; linarith
  have join : (∑p∈C, (2-discount 2 p)/(2:ℝ)^d p) + (∑p∈S, (2-discount 2 p)/(2:ℝ)^d p)
      = ∑p∈L, (2-discount 2 p)/(2:ℝ)^d p := Finset.sum_sdiff sl
  linarith

/-- Distinct odd offsets from an even exponent index the Mersenne leaves. -/
lemma even_leaf_indices (x : ℕ) (L : Finset ℕ) (ex : Even x) (hx : 3 ≤ x)
    (ps : ∀ p∈L, p.Prime ∧ 2^x < p) (leaves : ∀ p∈L, ∃ k : ℕ, p+1=2^k) :
    ∃ d : ℕ → ℕ, Set.InjOn d ↑L ∧ ∀ p∈L, 0<d p ∧ Odd (d p) ∧ p+1=2^(x+d p) := by
  classical
  have one (p : ℕ) (hp : p∈L) : ∃ d : ℕ, 0<d ∧ Odd d ∧ p+1=2^(x+d) := by
    obtain ⟨k,ek⟩ := leaves p hp
    obtain ⟨pp,gt⟩ := ps p hp
    have xk : x<k := by
      by_contra! low
      have := Nat.pow_le_pow_right (by decide : 0<2) low
      omega
    have mm : mersenne k = p := by unfold mersenne; omega
    obtain ⟨v,hv⟩ := (Nat.Prime.of_mersenne (mm ▸ pp)).odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := ex
    refine ⟨k-x, by omega, ⟨v-u,by omega⟩, ?_⟩
    rwa [show x+(k-x)=k by omega]
  let d : ℕ → ℕ := fun p => if h : p∈L then (one p h).choose else 0
  have spec (p : ℕ) (hp : p∈L) : 0<d p ∧ Odd (d p) ∧ p+1=2^(x+d p) := by
    simpa [d,hp] using (one p hp).choose_spec
  refine ⟨d, ?_, spec⟩
  intro a ha b hb e
  have a1 := (spec a ha).2.2
  rw [e,← (spec b hb).2.2] at a1
  omega
end ForestDiscount

namespace PacketSieve

/-- Four times the allowed normalized weight of a leaf at offset d.
Residues are computed modulo 3*5*11, including the exponent primality test. -/
def code (z d : ℕ) : ℕ :=
  let a := 2^(z%20) % 165
  let l := (2^d*a + 164)%165
  if (z+d).gcd 165 ≠ 1 ∨ l.gcd 165 ≠ 1 then 0
  else if (2*l+164).gcd 165 ≠ 1 then 6
  else if (4*l+162).gcd 165 ≠ 1 then 7 else 8

def score (z : ℕ) : ℕ :=
  256*code z 1 + 64*code z 3 + 16*code z 5 + 4*code z 7 + code z 9

theorem score_tables :
    (∀ s : Fin 22, score ((2^(s:ℕ))%660) ≤ 2012) ∧
    (∀ s : Fin 22, ∀ q ∈ ([3,5,11] : List ℕ), ∃ t : Fin 12,
        score ((2^(s:ℕ)*q^(160+(t:ℕ)))%660) ≤ 2012) := by
  decide +kernel

theorem power_repeat {b m start period : ℕ}
    (same : b^(start+period) ≡ b^start [MOD m]) (offset i : ℕ) :
    b^(start+offset+period*i) ≡ b^(start+offset) [MOD m] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have shift := same.mul_right (b^(offset+period*i))
    rw [← pow_add,← pow_add] at shift
    rw [show start+offset+period*(i+1)=(start+period)+(offset+period*i) by ring]
    exact shift.trans (by simpa [Nat.add_assoc] using ih)

theorem reduce_two (v : ℕ) : ∃ s : Fin 22, 2^v ≡ 2^(s:ℕ) [MOD 660] := by
  by_cases sm : v < 2
  · exact ⟨⟨v,by omega⟩,Nat.ModEq.refl _⟩
  · let r := (v-2)%20
    let i := (v-2)/20
    have decomp : v=2+r+20*i := by dsimp [r,i]; omega
    refine ⟨⟨2+r,by dsimp [r];omega⟩,?_⟩
    change 2^v ≡ 2^(2+r) [MOD 660]
    conv_lhs => rw [decomp]
    exact power_repeat (by decide : (2:ℕ)^(2+20) ≡ 2^2 [MOD 660]) r i

/- A fixed residue progression, with uniformly bounded starting offset,
gives the required sieve at every selected level. -/
set_option maxRecDepth 10000 in
theorem good_progression {q : ℕ} (pq : q.Prime) (qo : q ≠ 2) (v : ℕ) :
    ∃ t < 12, ∀ i : ℕ, score ((2^v*q^(160+t+160*i))%660) ≤ 2012 := by
  obtain ⟨s,repr⟩ := reduce_two v
  by_cases special : q ∈ ([3,5,11] : List ℕ)
  · obtain ⟨t,small⟩ := score_tables.2 s q special
    have period : q^(160+160) ≡ q^160 [MOD 660] := by
      simp at special
      rcases special with h|h|h <;> subst q <;> decide +kernel
    refine ⟨t,t.isLt,?_⟩
    intro i
    exact ((repr.mul (power_repeat period (t:ℕ) i)).symm ▸ small)
  · have cop : q.Coprime 660 := by
      apply pq.coprime_iff_not_dvd.mpr
      intro dvd
      have qr := (Nat.mem_primeFactors.mpr ⟨pq,dvd,by decide⟩ : q∈(660:ℕ).primeFactors)
      have vals : (660:ℕ).primeFactors = {2,3,5,11} := by decide +kernel
      rw [vals] at qr
      simp [qo] at qr
      exact special (by simpa using qr)
    have phi : Nat.totient 660=160 := by decide +kernel
    have powone := Nat.ModEq.pow_totient cop
    rw [phi] at powone
    refine ⟨0,by decide,?_⟩
    intro i
    have eq : q^(160+0+160*i) ≡ 1 [MOD 660] := by
      simpa [pow_add,pow_mul] using powone.mul (powone.pow i)
    have total : 2^v*q^(160+0+160*i) ≡ 2^(s:ℕ) [MOD 660] := by
      simpa using repr.mul eq
    exact total.symm ▸ score_tables.1 s


theorem gcd_congr {A B : ℕ} (con : A ≡ B [MOD 165]) : A.gcd 165 = B.gcd 165 := by
  calc
    A.gcd 165 = (A%165).gcd 165 := by rw [Nat.gcd_comm A 165, Nat.gcd_rec]
    _ = (B%165).gcd 165 := congrArg (fun n : ℕ => n.gcd 165) con
    _ = B.gcd 165 := by rw [Nat.gcd_comm B 165, Nat.gcd_rec 165 B]

theorem large_coprime {n : ℕ} (prime : n.Prime) (big : 165<n) : n.gcd 165 = 1 :=
  prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) big)

theorem coefficient_cases {x d p : ℕ} (large : 165<x) (prime : p.Prime)
    (shape : p+1=2^(x+d)) :
    code (x%660) d = 8 ∨
    (code (x%660) d = 6 ∧ ¬(2*p-1).Prime) ∨
    (code (x%660) d = 7 ∧ ¬(4*p-3).Prime) := by
  let z := x%660
  let a := 2^(z%20)%165
  let l := (2^d*a+164)%165
  have lower : x+d ≤ p := by have := (x+d).lt_two_pow_self; omega
  have mp : mersenne (x+d) = p := by unfold mersenne; omega
  have ep := Nat.Prime.of_mersenne (mp ▸ prime)
  have z165 : z ≡ x [MOD 165] := (Nat.mod_mod_of_dvd x (by decide : 165∣660))
  have z20 : z%20=x%20 := Nat.mod_mod_of_dvd x (by decide)
  have twoper : (2:ℕ)^20 ≡ 1 [MOD 165] := by decide
  have base : a ≡ 2^x [MOD 165] := by
    change ((2^(z%20))%165)%165 = (2^x)%165
    rw [Nat.mod_mod, z20]
    have h := (twoper.pow (x/20)).mul_left ((2:ℕ)^(x%20))
    simp only [one_pow,mul_one,← pow_mul,← pow_add] at h
    have dec : x%20+20*(x/20)=x := by omega
    rw [dec] at h
    exact h.symm
  have whole : 2^d*a ≡ p+1 [MOD 165] := by
    have h := base.mul_left ((2:ℕ)^d)
    rw [← pow_add, Nat.add_comm d x, ← shape] at h
    exact h
  have leaf : l ≡ p [MOD 165] := by
    have h := whole.add_right 164
    change (2^d*a+164)%165 = (p+1+164)%165 at h
    change ((2^d*a+164)%165)%165=p%165
    omega
  have clean : (z+d).gcd 165=1 ∧ l.gcd 165=1 :=
    ⟨(gcd_congr (z165.add_right d)).trans (large_coprime ep (by omega)),
     (gcd_congr leaf).trans (large_coprime prime (by omega))⟩
  have lift (h t f : ℕ) (rel : h*p+f=t+165) : (h*l+f) ≡ t [MOD 165] := by
    have congr := (leaf.mul_left h).add_right f
    rw [rel] at congr
    exact congr.trans (by simp [Nat.ModEq])
  have con1 := lift 2 (2*p-1) 164 (by omega)
  have con2 := lift 4 (4*p-3) 162 (by omega)
  change (if (z+d).gcd 165 ≠ 1 ∨ l.gcd 165 ≠ 1 then 0 else if (2*l+164).gcd 165 ≠ 1 then 6
    else if (4*l+162).gcd 165 ≠ 1 then 7 else 8) = 8 ∨ _
  have unroll : code z d = (if (2*l+164).gcd 165 ≠ 1 then 6 else if (4*l+162).gcd 165 ≠ 1 then 7 else 8) := by
    simp only [code]; change (if (z+d).gcd 165 ≠ 1 ∨ l.gcd 165 ≠ 1 then 0 else _) = _
    rw [if_neg (by simp [clean.1,clean.2])]
  by_cases bad1 : (2*l+164).gcd 165 ≠ 1
  · right; left
    refine ⟨unroll.trans (if_pos bad1),fun pp => bad1 ((gcd_congr con1).trans (large_coprime pp (by omega)))⟩
  by_cases bad2 : (4*l+162).gcd 165 ≠ 1
  · right; right
    refine ⟨unroll.trans (by rw [if_neg bad1,if_pos bad2]),fun pp => bad2 ((gcd_congr con2).trans (large_coprime pp (by omega)))⟩
  · left; simp [clean.1,clean.2,bad1,bad2]

end PacketSieve

private theorem numerator_factor {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2^a + 1 ∣ ∏ q ∈ (2^a*c).primeFactors, (1 + q^(2^a*c).factorization q) := by
  have hc0 := hc.pos.ne'
  have hpow : (2:ℕ)^a ≠ 0 := by positivity
  have h2c : ¬ 2 ∣ c := by
    obtain ⟨j,hj⟩ := hc
    omega
  have hv : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2c,
      add_zero]
  have hm : 2 ∈ (2^a*c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c, mul_ne_zero hpow hc0⟩
  simpa [hv, Nat.add_comm] using Finset.dvd_prod_of_mem
    (fun q : ℕ => 1+q^(2^a*c).factorization q) hm



theorem forbidden_layer {x q F k : ℕ} {T : Finset ℕ}
    (large : 165 < x) (qlo : 2 ≤ q) (sieve : PacketSieve.score (x%660) ≤ 2012)
    (pr : ∀ p ∈ T, p.Prime ∧ 3 ≤ p)
    (block : F*(2^x+1)=(2^x)^q+1) (track : F*(∏ p ∈ T,(1+p))=2^k*(∏ p ∈ T,p))
    (budget : (∏ p ∈ T, (1+1/(p:ℝ))) ≤ 2) : False := by
  classical
  have hx : 3 ≤ x := by omega
  obtain ⟨bigger,ratio⟩ := ForestBound.packet_ratio x q F k T hx qlo (fun p hp => (pr p hp).1) block track budget
  obtain ⟨L,sub,leaves,s,good,inj⟩ := packet_forest pr track
  have primes (p : ℕ) (hp : p∈T) : p.Prime ∧ 2^x < p := ⟨(pr p hp).1,bigger p hp⟩
  rcases Nat.even_or_odd x with even|odd
  · obtain ⟨d,distinct,indices⟩ := ForestDiscount.even_leaf_indices x L even hx
      (fun p hp => primes p (sub hp)) leaves
    let w := PacketSieve.code (x%660)
    have point (p : ℕ) (hp : p∈L) (_ : d p≤9) : 4*(2-ForestDiscount.discount 2 p) ≤ (w (d p):ℝ) := by
      obtain h|⟨h,bad⟩|⟨h,bad⟩ := PacketSieve.coefficient_cases large (pr p (sub hp)).1 (indices p hp).2.2
      · change w (d p)=8 at h
        rw [h]; norm_num
        linarith [(ForestDiscount.discount_bounds 2 p).1]
      · change w (d p)=6 at h
        have nd : ¬(1+2^1*(p-1)).Prime := by
          convert bad using 2
          have := (pr p (sub hp)).2
          simp; omega
        have save := ForestDiscount.composite_saving p 1 2 (pr p (sub hp)).1.two_le (by decide) (by decide) nd
        rw [h]; norm_num at save ⊢; linarith
      · change w (d p)=7 at h
        have nd : ¬(1+2^2*(p-1)).Prime := by
          convert bad using 2
          have := (pr p (sub hp)).2
          norm_num; omega
        have save := ForestDiscount.composite_saving p 2 2 (pr p (sub hp)).1.two_le (by decide) (by decide) nd
        rw [h]; norm_num at save ⊢; linarith
    have coeff := ForestDiscount.table_bound L d w distinct (fun p hp => ⟨(indices p hp).1,(indices p hp).2.1⟩) point sieve
    have forest := ForestDiscount.sum_le_leaves 2 T L sub s pr good inj
    have reciprocal := ForestBound.reciprocal_product T (fun p hp => (pr p hp).1.two_le)
    rw [Finset.prod_inv_distrib,ratio,inv_div] at reciprocal
    refine ForestDiscount.incompatible T L d 2 q ((2:ℝ)^x) ?_ qlo (fun p hp => (indices p hp).1) ?_ coeff forest reciprocal
    · calc
        (1024:ℝ) = 2^10 := by norm_num
        _ ≤ 2^x := pow_le_pow_right₀ (by norm_num) (by omega)
    · intro p hp
      have e : (p:ℝ)+1=2^(x+d p) := by exact_mod_cast (indices p hp).2.2
      rw [e,pow_add,mul_comm]
  · have forest := ForestDiscount.sum_le_leaves 0 T L sub s pr good inj
    have mass : (∑ p ∈ T, (1:ℝ)/((p:ℝ)-1)) ≤ 2*(∑ p ∈ L, (1:ℝ)/((p:ℝ)-1)) := by
      calc
        _ ≤ ∑ p ∈ L, (2:ℝ)/((p:ℝ)-1) := by simpa [ForestDiscount.weight,ForestDiscount.capacity,ForestDiscount.discount] using forest
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    exact ForestBound.pure_packet_impossible x q T L odd hx qlo sub primes leaves mass ratio

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro c oc _
  refine ⟨160*(c+2),?_⟩
  intro a S b u ha _ _ _ domain primes balance q member _
  let v := a.factorization 2
  let m := a / 2^v
  change q ∈ m.primeFactors at member
  change m.factorization q ≤ 160*(c+2)
  by_contra! large
  have apos : a≠0 := by omega
  have mpos : 0 < m := Nat.ordCompl_pos 2 apos
  have hw : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two apos
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have details := Nat.mem_primeFactors.mp member
  have pq := details.1
  have q2 : q≠2 := by rintro rfl; exact hw details.2.1
  have oq := pq.odd_of_ne_two q2
  obtain ⟨t,small,sieve⟩ := PacketSieve.good_progression pq q2 v
  let Q := q^160
  let start := 2^v*q^(160+t)
  have algebra (i : ℕ) : start*Q^i = 2^v*q^(160+t+160*i) := by
    simp only [start,Q,pow_add,pow_mul]; ring
  have Qodd : Odd Q := oq.pow
  have Qbig : 2 ≤ Q := pq.two_le.trans (by simpa [Q] using Nat.pow_le_pow_right pq.pos (by decide : 1≤160))
  have aeq : 2^v*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have div : q^(160+t+160*c) ∣ m := (pq.pow_dvd_iff_le_factorization mpos.ne').mpr (by omega)
  obtain ⟨h,fac⟩ := div
  have oh : Odd h := (Nat.odd_mul.mp (fac ▸ om)).2
  have expansion : a=start*Q^c*h := by rw [← aeq,fac,algebra]; ring
  have sd := numerator_factor (show 0<a by omega) oc
  have top : 2^(start*Q^c)+1 ∣ u := by
    apply Dvd.dvd.trans _ sd
    rw [expansion,pow_mul (2:ℕ) (start*Q^c) h]
    simpa using oh.nat_add_dvd_pow_add_pow ((2:ℕ)^(start*Q^c)) 1
  have ps (p : ℕ) (hp : p∈S) : p.Prime ∧ 3≤p := ⟨(primes p hp).1,(mem_Icc.mp (domain hp)).1⟩
  obtain ⟨j,_,F,k,T,sub,block,track⟩ := pure_series Qodd oc c.lt_two_pow_self top ps balance
  let x := start*Q^j
  have bigx : 165 < x := by
    have bigpower : 2^8 ≤ q^(160+t+160*j) :=
      (Nat.pow_le_pow_left pq.two_le 8).trans (Nat.pow_le_pow_right pq.pos (by omega))
    change 165 < start*Q^j
    rw [algebra]
    have pos : 0 < (2:ℕ)^v := by positivity
    have : (256:ℕ) ≤ q^(160+t+160*j) := bigpower
    nlinarith
  have table : PacketSieve.score (x%660) ≤ 2012 := by simpa [x,algebra] using sieve j
  have nz : b≠0 := mul_ne_zero (by positivity) oc.pos.ne'
  have base : b≤u := by
    calc
      b = ∏ p ∈ b.primeFactors,p^b.factorization p := (Nat.prod_factorization_pow_eq_self nz).symm
      _ ≤ u := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  exact forbidden_layer bigx Qbig table (fun p hp => ps p (sub hp)) block track
    (ratio_budget (Nat.pos_of_ne_zero nz) base (fun p hp => (ps p hp).1) sub balance)
