import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3

/-!
After the eight forced odd primes are stripped, the remaining product has limit
41553/32768 along any unbounded sequence of binary exponents. In each dyadic
interval, charge every ordinary non-Mersenne parent below the upper endpoint
to a prime below the midpoint. Seven factors of 3 and one factor of 19 are
the only extra charges. The resulting summable majorant allows passage to a
coordinatewise limit of the prime supports. A finite limit is impossible by
parity. The two remaining hypotheses concern infinite prime sets only.

The normalization uses the project's kernel balance and the six compulsory
primes from E1052Strip.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R2

open Finset Filter Topology
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

private def removed : Finset ℕ := {2,3,5,7,17,19,67,83,331,661}

private def Bal (a : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ∉ removed) ∧
  (2^a+1)*32768*(∏ p ∈ Q,(p+1)) = 2^a*41553*(∏ p ∈ Q,p)

set_option maxHeartbeats 800000 in
private theorem strip {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (h5 : 5∣n) (h19 : 19∣n) :
    ∃ Q, Bal (padicValNat 2 n) Q := by
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r=1 := by
    intro r hr r2 r3
    have pp := Nat.prime_of_mem_primeFactors hr
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have h : ¬ 2 ≤ n.factorization r := fun h =>
      r3 ((hs r).mp ⟨pp,r2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have mem3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0),hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem3 (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
  obtain ⟨step,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have six := E1052Strip.forced_fixed step seed
  let F : Finset ℕ := {5,7,17,19,67,83,331,661}
  have incl : F ⊆ P := by
    have five : 5 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩⟩,by decide⟩
    have nin : 19 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide,h19,hn.2.ne'⟩⟩,by decide⟩
    change ({7,17,67,83,331,661} : Finset ℕ) ⊆ P at six
    simpa only [F,insert_subset_iff,singleton_subset_iff] using
      (show 5∈P ∧ 7∈P ∧ 17∈P ∧ 19∈P ∧ 67∈P ∧ 83∈P ∧ 331∈P ∧ 661∈P from
        ⟨five,six (by decide),six (by decide),nin,six (by decide),six (by decide),six (by decide),six (by decide)⟩)
  refine ⟨P \ F,fun p hp => ?_,?_⟩
  · obtain ⟨pm,out⟩ := mem_sdiff.mp hp
    have p2 := (hP p pm).2
    have p3 := (mem_filter.mp pm).2
    simp only [F,mem_insert,mem_singleton] at out
    simp only [mem_singleton] at p3
    refine ⟨(hP p pm).1,?_⟩
    simp only [removed,mem_insert,mem_singleton]
    tauto
  · change (2^_+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(_+1)*3^11*(∏ p ∈ P,p) at E
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) incl,← prod_sdiff (f:=fun p : ℕ => p) incl] at E
    have num : (∏ p ∈ F,(p+1)) = 21693419274240 := by decide
    have den : (∏ p ∈ F,p) = 13754756770055 := by decide
    rw [num,den,pow_succ 2 (padicValNat 2 n)] at E
    nlinarith only [E]

private theorem ledger {a Q} (b : Bal a Q) {r : ℕ} (pr : r.Prime) (r2 : r≠2) :
    (∑ q ∈ Q, (q+1).factorization r) ≤ (41553:ℕ).factorization r + (if r∈Q then 1 else 0) := by
  have nn : ∀ p ∈ Q, p ≠ 0 := fun p h => (b.1 p h).1.ne_zero
  have ns : ∀ p ∈ Q, p+1 ≠ 0 := fun _ _ => by omega
  have dv : (∏ p ∈ Q,(p+1)) ∣ 2^a*41553*(∏ p ∈ Q,p) := b.2 ▸ dvd_mul_left _ _
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr ns) (by exact Nat.mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr nn))).mpr dv r
  have z : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)))
  rw [Nat.factorization_prod_apply ns,Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nn),
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply nn,z,zero_add] at v
  convert v using 2
  symm
  calc ∑ q ∈ Q, q.factorization r = ∑ q ∈ Q, if q=r then 1 else 0 := by
         apply sum_congr rfl
         intro q h
         rw [(b.1 q h).1.factorization]
         simp [Finsupp.single_apply,eq_comm]
       _ = _ := by simp

private def mers (p : ℕ) : Prop := ∃ e : ℕ, p+1=2^e

/-- Counting odd children below the midpoint pays for every non-Mersenne parent.
The only extra children available are seven threes and one nineteen. -/
theorem shell_count {a Q} (b : Bal a Q) (k : ℕ) :
    (Q.filter fun p => 2^k ≤ p ∧ p < 2^(k+1)).card ≤
      ((Q.filter fun p => p < 2^(k+1)).filter fun p => 2^((p+1).factorization 2)=p+1).card + 8 := by
  classical
  let U := Q.filter fun p => p<2^(k+1)
  let V := Q.filter fun p => p<2^k
  let M := U.filter fun p => 2^((p+1).factorization 2)=p+1
  let D (r : ℕ) := Q.filter fun p => r∣p+1
  have count (r : ℕ) (pr : r.Prime) (r2 : r≠2) :
      (D r).card ≤ (41553:ℕ).factorization r + (if r∈Q then 1 else 0) := by
    apply le_trans _ (ledger b pr r2)
    have lo (p : ℕ) (_ : p∈Q) : (if r∣p+1 then 1 else 0) ≤ (p+1).factorization r := by
      split_ifs with dv
      · exact pr.factorization_pos_of_dvd (by omega) dv
      · omega
    simpa [D] using sum_le_sum lo
  have bound (r : ℕ) (pr : r.Prime) (r2 : r≠2) (r3 : r≠3) (r19 : r≠19) :
      (D r).card ≤ if r∈Q then 1 else 0 := by
    have no : ¬ r∣41553 := by
      rw [show (41553:ℕ)=3^7*19 by decide]
      intro dv
      rcases pr.dvd_mul.mp dv with h|h
      · exact r3 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow h))
      · exact r19 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
    simpa [Nat.factorization_eq_zero_of_not_dvd no] using count r pr r2
  have c3 : (D 3).card ≤ 7 := by
    have h : 3∉Q := fun h => (b.1 _ h).2 (by decide)
    simpa [h,show (41553:ℕ).factorization 3=7 by decide +kernel] using count 3 (by decide) (by decide)
  have c19 : (D 19).card ≤ 1 := by
    have h : 19∉Q := fun h => (b.1 _ h).2 (by decide)
    simpa [h,show (41553:ℕ).factorization 19=1 by decide +kernel] using count 19 (by decide) (by decide)
  have incl : U ⊆ ((M ∪ D 3) ∪ D 19) ∪ V.biUnion D := by
    intro p h
    obtain ⟨pq,lt⟩ := mem_filter.mp h
    by_cases m : p∈M
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ m))
    have ex : ∃ r, r.Prime ∧ r≠2 ∧ r∣p+1 := by
      by_contra! no
      obtain ⟨e,eq⟩ := two_pow_of_no_odd_prime (M:=p+1) no
      apply m
      refine mem_filter.mpr ⟨h,?_⟩
      rw [eq,Nat.factorization_pow_self Nat.prime_two]
    obtain ⟨r,pr,r2,dv⟩ := ex
    have pd : p∈D r := mem_filter.mpr ⟨pq,dv⟩
    by_cases r3 : r=3
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (r3 ▸ pd)))
    by_cases r19 : r=19
    · exact mem_union_left _ (mem_union_right _ (r19 ▸ pd))
    have rm : r∈Q := by
      by_contra out
      have := bound r pr r2 r3 r19
      have := card_pos.mpr ⟨p,pd⟩
      simp_all
    have p2 : p≠2 := fun e => (b.1 _ pq).2 (e ▸ (by decide : 2∈removed))
    have even := (b.1 _ pq).1.odd_of_ne_two p2
    have rd : r∣(p+1)/2 := by
      have eq : p+1=2*((p+1)/2) := by obtain ⟨j,hj⟩ := even; omega
      rw [eq] at dv
      exact (pr.dvd_mul.mp dv).resolve_left (fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    have rl := Nat.le_of_dvd (show 0<(p+1)/2 by have := (b.1 _ pq).1.two_le; omega) rd
    have ne : r≠2^k := fun eq => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
      (pr.dvd_of_dvd_pow (eq ▸ dvd_refl _ : r∣2^k)))
    rw [pow_succ] at lt
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨rm,by omega⟩,pd⟩)
  have cv : (V.biUnion D).card ≤ V.card := by
    apply (card_biUnion_le ..).trans
    calc ∑ r ∈ V,(D r).card ≤ ∑ _r ∈ V, 1 := by
           apply sum_le_sum
           intro r h
           have rm := (mem_filter.mp h).1
           have bad := (b.1 r rm).2
           simpa [rm] using bound r (b.1 r rm).1 (fun e => bad (by simp [removed,e]))
             (fun e => bad (by simp [removed,e])) (fun e => bad (by simp [removed,e]))
         _ = _ := by simp
  have hcard := (card_le_card incl).trans (card_union_le ..)
  have hu := card_union_le (M ∪ D 3) (D 19)
  have hv := card_union_le M (D 3)
  have split := card_filter_add_card_filter_not (s:=U) (fun p => p<2^k)
  have lo : U.filter (fun p => p<2^k) = V := by
    ext p
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ k)
    simp [U,V]; omega
  have hi : U.filter (fun p => ¬p<2^k) = Q.filter (fun p => 2^k ≤ p ∧ p<2^(k+1)) := by
    ext p
    simp [U]; tauto
  rw [lo,hi] at split
  change _ ≤ M.card+8
  omega

private def below (s : ℕ → Bool) (t : ℕ) := (range t).filter (fun p => s p = true)
private def shell (s : ℕ → Bool) (k : ℕ) := (below s (2^(k+1))).filter fun p => 2^k ≤ p
private noncomputable def gain (p : ℕ) : ℝ := Real.log (1+1/(p:ℝ))
private noncomputable def mass (s : ℕ → Bool) (k : ℕ) : ℝ := ∑ p ∈ shell s k, gain p
private def flag (Q : Finset ℕ) (p : ℕ) : Bool := decide (p∈Q)

private theorem shell_flag (Q : Finset ℕ) (k : ℕ) :
    shell (flag Q) k = Q.filter (fun p => 2^k ≤ p ∧ p<2^(k+1)) := by
  ext p
  simp [shell,below,flag]; tauto

private theorem major {a Q} (b : Bal a Q) (k : ℕ) :
    ‖mass (flag Q) k‖ ≤ ((k:ℝ)+10)*(1/2:ℝ)^k := by
  let M := (Q.filter fun p => p<2^(k+1)).filter (fun p => 2^((p+1).factorization 2)=p+1)
  have cardM : M.card ≤ k+2 := by
    apply le_trans (b:=(range (k+2)).card) _ (by simp)
    apply card_le_card_of_injOn (fun p : ℕ => (p+1).factorization 2)
    · intro p h
      have e := (mem_filter.mp h).2
      have l := (mem_filter.mp (mem_filter.mp h).1).2
      apply mem_range.mpr
      change (p+1).factorization 2 < k+2
      change 2^((p+1).factorization 2)=p+1 at e
      have hpow : 2^((p+1).factorization 2) ≤ 2^(k+1) := by omega
      have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
      omega
    · intro x hx y hy eq
      have h := (mem_filter.mp hx).2
      have h' := (mem_filter.mp hy).2
      change 2^((x+1).factorization 2)=x+1 at h
      change 2^((y+1).factorization 2)=y+1 at h'
      dsimp only at eq
      rw [eq] at h
      omega
  have c := shell_count b k
  have cnt : (shell (flag Q) k).card ≤ k+10 := by rw [shell_flag]; change _ ≤ M.card+8 at c; omega
  have pos (p : ℕ) : 0 ≤ gain p := Real.log_nonneg (by exact le_add_of_nonneg_right (by positivity) : 1 ≤ 1+1/(p:ℝ))
  have nonneg : 0 ≤ mass (flag Q) k := sum_nonneg (fun p _ => pos p)
  rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
  calc mass (flag Q) k ≤ ∑ _p ∈ shell (flag Q) k, (1/2:ℝ)^k := by
         apply sum_le_sum
         intro p h
         have low : (2:ℝ)^k ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp h).2
         have sz := Real.log_le_sub_one_of_pos (by positivity : 0<1+1/(p:ℝ))
         have dv := one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^k) low
         rw [one_div_pow] 
         dsimp [gain]; linarith
       _ ≤ _ := by
         simp only [sum_const,nsmul_eq_mul]
         gcongr
         exact_mod_cast cnt

private theorem fiber {Q : Finset ℕ} (nz : ∀ p∈Q, p≠0) (k : ℕ) :
    shell (flag Q) k = Q.filter (fun p => Nat.log 2 p=k) := by
  rw [shell_flag]
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨h,(Nat.log_eq_iff (Or.inr ⟨by decide,nz _ h⟩)).mpr t⟩
  · rintro ⟨h,t⟩
    exact ⟨h,(Nat.log_eq_iff (Or.inr ⟨by decide,nz _ h⟩)).mp t⟩

private theorem total {Q : Finset ℕ} (nz : ∀ p∈Q, p≠0) :
    ∑' k, mass (flag Q) k = ∑ p ∈ Q,gain p := by
  let K := Q.image (Nat.log 2)
  rw [tsum_eq_sum (s:=K) (fun k hk => by
    unfold mass
    rw [fiber nz]
    apply sum_eq_zero
    intro p hp
    exact (hk ((mem_filter.mp hp).2 ▸ mem_image_of_mem _ (mem_filter.mp hp).1)).elim)]
  simp only [mass,fiber nz]
  exact sum_fiberwise_of_maps_to (fun p hp => (mem_image_of_mem (Nat.log 2) hp : Nat.log 2 p ∈ K)) _

private theorem prod_gain {Q : Finset ℕ} (pos : ∀ p∈Q,0<p) :
    ∑ p ∈ Q,gain p = Real.log ((∏ p ∈ Q,((p:ℝ)+1))/(∏ p ∈ Q,(p:ℝ))) := by
  rw [← prod_div_distrib,Real.log_prod]
  · apply sum_congr rfl
    intro p h
    have hp : (p:ℝ)≠0 := by exact_mod_cast (pos p h).ne'
    unfold gain
    congr 1
    field_simp
  · intro p h
    have : (0:ℝ)<p := by exact_mod_cast pos p h
    positivity

private theorem log_balance {a Q} (b : Bal a Q) :
    (∑' k, mass (flag Q) k) =
      Real.log (41553/32768:ℝ) - Real.log (1+(1/2:ℝ)^a) := by
  have pos (p : ℕ) (h : p∈Q) := (b.1 p h).1.pos
  rw [total (fun p h => (pos p h).ne'),prod_gain pos]
  have Y : 0 < ∏ p ∈ Q,(p:ℝ) := prod_pos (fun p h => by exact_mod_cast pos p h)
  have E := congrArg (fun x : ℕ => (x:ℝ)) b.2
  push_cast at E
  rw [← Real.log_div (by norm_num) (by positivity)]
  congr 1
  rw [one_div_pow]
  field_simp [Y.ne',show (2:ℝ)^a+1≠0 by positivity]
  linarith

/-- Conditions on an infinite support only. Each prefix obeys the odd-prime
valuation budgets, including the single available factor of nineteen. -/
private def Compatible (s : ℕ → Bool) : Prop :=
  (∀ p, s p=true → p.Prime ∧ p∉removed) ∧
  (∀ r t : ℕ, r.Prime → r≠2 →
    (∑ p ∈ below s t,(p+1).factorization r) ≤
      (41553:ℕ).factorization r + (if s r=true then 1 else 0)) ∧
  (∀ k, (shell s k).card ≤
    ((below s (2^(k+1))).filter (fun p => 2^((p+1).factorization 2)=p+1)).card+8)

private theorem finite_impossible {s : ℕ → Bool}
    (pr : ∀ p, s p=true → p.Prime ∧ p∉removed)
    (value : ∑' k, mass s k = Real.log (41553/32768 : ℝ)) :
    Set.Infinite {p | s p=true} := by
  intro hf
  let Q := hf.toFinset
  have eq : s=flag Q := by
    funext p
    simp only [flag]
    have mem : p∈Q ↔ s p=true := hf.mem_toFinset
    cases h : s p <;> simp_all
  have pos (p : ℕ) (h : p∈Q) := (pr p (hf.mem_toFinset.mp h)).1.pos
  have oddY : Odd (∏ p ∈ Q,p) := Finset.prod_induction (fun p : ℕ => p) Odd
    (fun _ _ hx hy => hx.mul hy) odd_one (fun p h => (pr p (hf.mem_toFinset.mp h)).1.odd_of_ne_two
      (fun e => (pr p (hf.mem_toFinset.mp h)).2 (by simp [removed,e])))
  rw [eq,total (fun p h => (pos p h).ne'),prod_gain pos] at value
  have Y : (0:ℝ)<∏ p ∈ Q,(p:ℝ) := prod_pos (fun p h => by exact_mod_cast pos p h)
  have X : (0:ℝ)<∏ p ∈ Q,((p:ℝ)+1) := prod_pos (fun p _ => by positivity)
  have rat := Real.log_injOn_pos (div_pos X Y) (by norm_num : (0:ℝ)<41553/32768) value
  have oddEq : (∏ p ∈ Q,(p+1))*32768 = 41553*(∏ p ∈ Q,p) := by
    apply Nat.cast_injective (R:=ℝ)
    push_cast
    exact (div_eq_div_iff Y.ne' (by norm_num)).mp rat
  obtain ⟨j,h⟩ := oddY
  omega

private theorem extract_support (a : ℕ → ℕ) (Q : ℕ → Finset ℕ)
    (bal : ∀ i, Bal (a i) (Q i)) (growth : ∀ i, i ≤ a i) :
    ∃ s, Compatible s ∧ Set.Infinite {p | s p=true} ∧
      ∑' k, mass s k = Real.log (41553/32768:ℝ) := by
  obtain ⟨s,u,inc,con⟩ := CompactSpace.tendsto_subseq (fun i => flag (Q i))
  have coord (p : ℕ) : ∀ᶠ i in atTop, flag (Q (u i)) p = s p := by
    have h := tendsto_pi_nhds.mp con p
    simpa [Function.comp_def,nhds_discrete,tendsto_pure] using h
  have initial (t : ℕ) : ∀ᶠ i in atTop, below (flag (Q (u i))) t = below s t := by
    filter_upwards [(eventually_all_finset (range t)).mpr (fun p _ => coord p)] with i hi
    exact filter_congr (fun p h => by rw [hi p h])
  have block (k : ℕ) : ∀ᶠ i in atTop, shell (flag (Q (u i))) k = shell s k := by
    filter_upwards [initial (2^(k+1))] with i hi
    unfold shell; rw [hi]
  have pp (p : ℕ) (hp : s p=true) : p.Prime ∧ p∉removed := by
    obtain ⟨i,hi⟩ := (coord p).exists
    exact (bal (u i)).1 p (by simpa [flag,hp] using hi)
  have conn : Compatible s := by
    refine ⟨pp,?_,?_⟩
    · intro r t pr ne
      obtain ⟨i,hr,ht⟩ := ((coord r).and (initial t)).exists
      rw [← ht,← hr]
      have sub : below (flag (Q (u i))) t ⊆ Q (u i) := by
        intro p h
        simpa [flag] using (mem_filter.mp h).2
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
        (by simpa [flag] using ledger (bal (u i)) pr ne)
    · intro k
      obtain ⟨i,hb,ht⟩ := ((block k).and (initial (2^(k+1)))).exists
      rw [← hb,← ht,shell_flag]
      have belowEq (t : ℕ) : below (flag (Q (u i))) t = (Q (u i)).filter (fun p => p<t) := by
        ext p
        simp [below,flag,and_comm]
      rw [belowEq]
      exact shell_count (bal (u i)) k
  have sumBound : Summable (fun k : ℕ => ((k:ℝ)+10)*(1/2:ℝ)^k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1/2:ℝ)‖<1)
    have g := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left 10
    simpa [add_mul] using h.add g
  have lim := tendsto_tsum_of_dominated_convergence (f:=fun i k => mass (flag (Q (u i))) k)
    (g:=mass s) sumBound (fun k => tendsto_const_nhds.congr' (by
      filter_upwards [block k] with i hi
      simp only [mass,hi])) (Eventually.of_forall fun i k => major (bal (u i)) k)
  have unb : Tendsto (fun i => a (u i)) atTop atTop :=
    tendsto_atTop_mono (fun i => growth (u i)) inc.tendsto_atTop
  have pw := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).comp unb
  have loglim : Tendsto (fun i => Real.log (1+(1/2:ℝ)^(a (u i)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,add_zero,Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1:ℝ)+0≠0)).tendsto.comp (pw.const_add 1)
  have obs : Tendsto (fun i => ∑' k, mass (flag (Q (u i))) k) atTop
      (𝓝 (Real.log (41553/32768:ℝ))) := by
    simp_rw [log_balance (bal _)]
    simpa only [sub_zero] using (tendsto_const_nhds (x:=Real.log (41553/32768:ℝ))).sub loglim
  have value := tendsto_nhds_unique lim obs
  exact ⟨s,conn,finite_impossible pp value,value⟩

/-- Exclude an infinite support with boundedly many primes per dyadic interval
and only finitely many Mersenne primes. -/
def H1 : Prop :=
  ∀ s : ℕ → Bool,
    let B (t : ℕ) := (Finset.range t).filter (fun p => s p=true)
    let I (k : ℕ) := (B (2^(k+1))).filter (fun p => 2^k ≤ p)
    ((∀ p, s p=true → p.Prime ∧ p∉({2,3,5,7,17,19,67,83,331,661}:Finset ℕ)) ∧
     (∀ r t : ℕ, r.Prime → r≠2 → (∑ p ∈ B t,(p+1).factorization r) ≤
       (41553:ℕ).factorization r + (if s r=true then 1 else 0)) ∧
     (∀ k, (I k).card ≤ ((B (2^(k+1))).filter
       (fun p => 2^((p+1).factorization 2)=p+1)).card+8)) →
    Set.Infinite {p | s p=true} →
    Set.Finite {p | s p=true ∧ ∃ e : ℕ, p+1=2^e} →
    (∃ C : ℕ, ∀ k, (I k).card ≤ C) →
    (∑' k, ∑ p ∈ I k, Real.log (1+1/(p:ℝ))) ≠ Real.log (41553/32768:ℝ)

/-- Exclude an infinite Mersenne subfamily in a support with this exact product. -/
def H2 : Prop :=
  ∀ s : ℕ → Bool,
    let B (t : ℕ) := (Finset.range t).filter (fun p => s p=true)
    let I (k : ℕ) := (B (2^(k+1))).filter (fun p => 2^k ≤ p)
    ((∀ p, s p=true → p.Prime ∧ p∉({2,3,5,7,17,19,67,83,331,661}:Finset ℕ)) ∧
     (∀ r t : ℕ, r.Prime → r≠2 → (∑ p ∈ B t,(p+1).factorization r) ≤
       (41553:ℕ).factorization r + (if s r=true then 1 else 0)) ∧
     (∀ k, (I k).card ≤ ((B (2^(k+1))).filter
       (fun p => 2^((p+1).factorization 2)=p+1)).card+8)) →
    Set.Infinite {p | s p=true ∧ ∃ e : ℕ, p+1=2^e} →
    (∑' k, ∑ p ∈ I k, Real.log (1+1/(p:ℝ))) ≠ Real.log (41553/32768:ℝ)


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H2 := by
  intro finiteCase infiniteCase
  by_contra! fail
  have unbounded (i : ℕ) : ∃ a Q, i≤a ∧ Bal a Q := by
    by_contra! no
    apply fail
    refine ⟨i,?_⟩
    intro n hn hs he _ _ _ five _ _ _ nin
    obtain ⟨Q,b⟩ := strip hn hs he five nin
    by_contra! lt
    exact no _ Q lt.le b
  choose a Q growth bal using unbounded
  obtain ⟨s,comp,inf,val⟩ := extract_support a Q bal growth
  by_cases fm : Set.Finite {p | s p=true ∧ mers p}
  · apply finiteCase s comp inf fm _ val
    refine ⟨fm.toFinset.card+8,fun k => (comp.2.2 k).trans (Nat.add_le_add_right (card_le_card ?_) _)⟩
    intro p hp
    obtain ⟨hb,hm⟩ := mem_filter.mp hp
    exact fm.mem_toFinset.mpr ⟨(mem_filter.mp hb).2,_,hm.symm⟩
  · exact infiniteCase s comp fm val

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R2
