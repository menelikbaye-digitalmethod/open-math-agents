import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1

/-!
Split the seed at the successive levels of a fixed prime power divisor of
the exponent. Shift each simple prime, in decreasing order, into a packet
it divides. The odd core can absorb only finitely many packets. A packet
with pure power-of-two output would have a prescribed abundancy ratio.
Its denominator primes must all exceed the lower-level power of two;
the reciprocal sum along its disjoint descending chains is too small
to realize that ratio. The factor of the seed in the numerator and the
odd-index lemma are from the parent reduction by @sarrazola.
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

theorem inherited_seed {a n : ℕ} (oa : Odd a) (h : n ∣ a) :
    2^n+1 ∣ 2^a+1 := by
  obtain ⟨k,rfl⟩ := h
  simpa [pow_mul] using (Nat.odd_mul.mp oa).2.nat_add_dvd_pow_add_pow (2^n) 1

theorem get_pure_level {q n a c u : ℕ} {S : Finset ℕ} (oq : Odd q) (oa : Odd a) (oc : Odd c)
    (large : c < 2^n) (tower : q^(n+1) ∣ a) (seed : 2^a+1 ∣ u)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : u*(∏ p ∈ S,(1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    ∃ j < n, ∃ F k : ℕ, ∃ T : Finset ℕ, T ⊆ S ∧
      F*(2^(q^(j+1))+1) = (2^(q^(j+1)))^q+1 ∧
      F*(∏ p ∈ T,(1+p)) = 2^k*(∏ p ∈ T,p) := by
  classical
  let N : ℕ → ℕ := fun j => 2^(q^(j+1))+1
  let block : ℕ → ℕ := fun j => N (j+1) / N j
  have step (j : ℕ) : N j ∣ N (j+1) :=
    inherited_seed (show Odd (q^(j+1+1)) from oq.pow) (Nat.pow_dvd_pow q (by omega))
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
      ((inherited_seed oa tower).trans seed)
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
    rw [identity]; simp [N, pow_succ (n:=j+1), pow_mul]
  · simpa [B, Nat.ne_of_lt lt, hk] using track

/-- Odd factors of shifts in a packet with pure power-of-two output occur
in its own denominator, with a single copy in the complete product. -/
theorem pure_leaf_estimate {F k : ℕ} {T : Finset ℕ}
    (primes : ∀ p ∈ T, p.Prime ∧ 3 ≤ p)
    (eq : F*(∏ p ∈ T,(1+p))=2^k*(∏ p ∈ T,p)) :
    ∃ L ⊆ T, (∀ p ∈ L, ∃ j : ℕ, p+1=2^j) ∧
      (∑ p ∈ T, (1:ℝ)/((p:ℝ)-1)) ≤ 2*(∑ p ∈ L, (1:ℝ)/((p:ℝ)-1)) := by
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
  let w := fun p : ℕ => (1:ℝ)/((p:ℝ)-1)
  have contract (p : ℕ) (hp : p∈N) : 2*w p ≤ w (successor p) := by
    obtain ⟨hit,_,bound⟩ := good p hp
    have pbound := (primes p (mem_sdiff.mp hp).1).2
    have sbound := (primes _ hit).2
    have preal : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have sreal : (1:ℝ) < successor p := by exact_mod_cast (by omega : 1 < successor p)
    have chain : 2*(successor p:ℝ) ≤ 1+p := by exact_mod_cast bound
    dsimp [w]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have shrink := sum_le_sum contract
  rw [← mul_sum,← sum_image inject] at shrink
  have inside : N.image successor ⊆ T := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (good p hp).1
  have cost := sum_le_sum_of_subset_of_nonneg (f:=w) inside (fun p hp _ => by
    have h := (primes p hp).2
    have : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact div_nonneg (by norm_num) (by linarith))
  have split : (∑ p ∈ N,w p)+(∑ p ∈ L,w p) = ∑ p ∈ T,w p := sum_sdiff sub
  refine ⟨L,sub,fun p hp => (mem_filter.mp hp).2,?_⟩
  change (∑ p ∈ T,w p) ≤ 2*(∑ p ∈ L,w p)
  linarith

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



/-- Any odd prime power dividing the odd exponent has multiplicity at most
the fixed odd core. Distinct cyclotomic layers move through disjoint simple
prime shifts; a layer absorbed only at two would violate the Mersenne tail bound. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.H2 := by
  classical
  intro c oc _ m L
  refine ⟨c,?_⟩
  intro a S b u ha _ domain primes bal parity _ _ p r pm _ hit d big _ q hq _ qm _ _
  by_contra! large
  have pc := (Nat.mem_primeFactors.mp hq).1
  have qlo : 3 ≤ q := by have := pc.two_le; omega
  have oq := pc.odd_of_ne_two (by omega)
  have oa := Nat.odd_iff.mpr parity
  have ps (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 3 ≤ z :=
    ⟨(primes z hz).1, (Finset.mem_Icc.mp (domain hz)).1⟩
  have idx := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
    oa (ps p pm).1 (by have := (ps p pm).2; omega) ((dvd_mul_right p r).trans hit)
  have da : d ∣ a := idx.1
  have tower : q^(c+1) ∣ a := ((pc.pow_dvd_iff_le_factorization (by omega : d≠0)).mpr large).trans da
  have seed : 2^a+1 ∣ u := numerator_factor (by omega) oc
  obtain ⟨j,_,F,k,T,sub,block,track⟩ := get_pure_level oq oa oc c.lt_two_pow_self tower seed ps bal
  let x := q^(j+1)
  have ox : Odd x := oq.pow
  have hx : 3 ≤ x := by
    exact qlo.trans (by simpa using Nat.pow_le_pow_right pc.pos (show 1≤j+1 by omega))
  have nz : b≠0 := mul_ne_zero (by positivity) oc.pos.ne'
  have base : b ≤ u := by
    calc
      b = ∏ t ∈ b.primeFactors,t^b.factorization t := (Nat.prod_factorization_pow_eq_self nz).symm
      _ ≤ u := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have budget := ratio_budget (Nat.pos_of_ne_zero nz) base (fun z hz => (ps z hz).1) sub bal
  have tp (t : ℕ) (ht : t∈T) := ps t (sub ht)
  obtain ⟨minimum,ratio⟩ := ForestBound.packet_ratio x q F k T hx pc.two_le (fun t ht => (tp t ht).1)
    block track budget
  obtain ⟨leaves,leafsub,shape,mass⟩ := pure_leaf_estimate tp track
  exact ForestBound.pure_packet_impossible x q T leaves ox hx pc.two_le leafsub
    (fun t ht => ⟨(tp t ht).1,minimum t ht⟩) shape mass ratio
