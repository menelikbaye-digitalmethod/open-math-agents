import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1

/-! Trace each of the two seeds separately until reaching 2, 257, 19, 31 or 223. The three latter stops compress the six forced simple primes into three disjoint chains. Their allocation confines the 257 count to eight explicit multiplicative intervals. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1 (base_facts)

private def stops : Finset ℕ := {2,19,31,223,257}

/-- Count a marked prime at every visit. Stop at the five distinguished primes. At each other
odd prime factor p, open p+1 as one 2 and the factors of (p+1)/2. -/
private def node (r : ℕ) (p : ℕ) : ℕ :=
  (if r = p then 1 else 0) +
  (if h : 2 < p ∧ p ∉ stops then
    (if r = 2 then 1 else 0) +
    ((((p+1)/2).primeFactorsList.attach).map (fun q =>
      node r q.val)).sum else 0)
termination_by p
decreasing_by
  have := Nat.le_of_mem_primeFactorsList q.property
  omega

private def visits (r x : ℕ) : ℕ := (x.primeFactorsList.map (node r)).sum

private theorem vp {p : ℕ} (r : ℕ) (hp : p.Prime) : visits r p = node r p := by
  simp [visits,Nat.primeFactorsList_prime hp]

private theorem vm (r x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    visits r (x*y) = visits r x + visits r y := by
  simpa [visits] using ((Nat.perm_primeFactorsList_mul hx hy).map (node r)).sum_eq

private theorem terminal (r p : ℕ) (hp : p ∈ stops) :
    visits r p = if r = p then 1 else 0 := by
  have prime : p.Prime := by
    simp only [stops,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [vp r prime,node]; simp [hp]

private theorem vtwo (r : ℕ) : visits r 2 = if r = 2 then 1 else 0 :=
  terminal r 2 (by decide)

private theorem step (r p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ∉ stops) :
    visits r p = visits r (p+1) + (if r = p then 1 else 0) := by
  have hh := hp.eq_two_or_odd.resolve_left h2
  have hgt : 2 < p := by have := hp.two_le; omega
  have he : p+1 = 2*((p+1)/2) := by omega
  conv_rhs => rw [he,vm _ _ _ (by decide) (by omega),vtwo]
  rw [vp r hp,node]
  simp [hgt,hz,visits,List.map_subtype,add_comm]

private def mass (x : ℕ) := ∏ r ∈ stops, r^(visits r x)

private theorem mm (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    mass (x*y) = mass x * mass y := by simp [mass,vm _ _ _ hx hy,pow_add,Finset.prod_mul_distrib]

private theorem lift_mass (x : ℕ) (hx : x ≠ 0)
    (h : ∀ p, p.Prime → p ∣ x → p ≤ mass p) : x ≤ mass x := by
  induction x using Nat.recOnMul with
  | zero => contradiction
  | one => simp [mass,visits]
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    have za : a ≠ 0 := left_ne_zero_of_mul hx
    have zb : b ≠ 0 := right_ne_zero_of_mul hx
    rw [mm _ _ za zb]
    exact Nat.mul_le_mul (ha za (fun p hp hd => h p hp (hd.mul_right b)))
      (hb zb (fun p hp hd => h p hp (hd.mul_left a)))

theorem mass_ge (x : ℕ) (hx : x ≠ 0) : x ≤ mass x := by
  apply lift_mass _ hx
  suffices hp : ∀ p, p.Prime → p ≤ mass p by exact fun p h _ => hp p h
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hz : p ∈ stops
    · have eq : mass p = p := by
        classical
        simp [mass,terminal _ _ hz,apply_ite,hz]
      omega
    have h2 : p ≠ 2 := fun h => hz (h ▸ (by decide : 2 ∈ stops))
    have half : (p+1)/2 < p := by have := hp.two_le; omega
    have nz : (p+1)/2 ≠ 0 := by have := hp.two_le; omega
    have bound := lift_mass _ nz (fun q hq hd => ih q ((Nat.le_of_dvd (by omega) hd).trans_lt half) hq)
    have odd := hp.eq_two_or_odd.resolve_left h2
    have he : p+1 = 2*((p+1)/2) := by omega
    have eq : mass p = mass (p+1) := by
      apply Finset.prod_congr rfl
      intro r hr
      have ne : r ≠ p := fun eq => hz (eq ▸ hr)
      simp [step _ p hp h2 hz,ne]
    rw [eq,he,mm _ _ (by decide) nz,show mass 2 = 2 by simp [mass,vtwo,apply_ite,stops]]
    omega

private theorem visits_pow (r x : ℕ) (hx : x ≠ 0) (k : ℕ) :
    visits r (x^k) = k * visits r x := by
  induction k with
  | zero => simp [visits]
  | succ k ih => rw [pow_succ,vm _ _ _ (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem visits_prod (r : ℕ) (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ P, f p ≠ 0) :
    visits r (∏ p ∈ P,f p) = ∑ p ∈ P, visits r (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [visits]
  | insert p P h ih =>
    have h' : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (mem_insert_of_mem hq)
    rw [prod_insert h,sum_insert h,vm _ _ _ (hf p (mem_insert_self ..))
      (prod_ne_zero_iff.mpr h'),ih h']

private def heads : Finset ℕ := {19,31,223}

private theorem successors (r : ℕ) (hr : r ∈ stops) :
    visits r 20 + visits r 32 + visits r 224 = 18 * visits r 2 := by
  have h3 := step r 3 (by decide) (by decide) (by decide)
  have h5 := step r 5 (by decide) (by decide) (by decide)
  have h7 := step r 7 (by decide) (by decide) (by decide)
  have n3 : r ≠ 3 := fun h => by subst r; revert hr; decide
  have n5 : r ≠ 5 := fun h => by subst r; revert hr; decide
  have n7 : r ≠ 7 := fun h => by subst r; revert hr; decide
  simp only [n3,n5,n7,if_false,add_zero] at h3 h5 h7
  rw [show 3+1=2^2 by decide,visits_pow _ _ (by decide)] at h3
  rw [show 5+1=2*3 by decide,vm _ _ _ (by decide) (by decide),h3] at h5
  rw [show 7+1=2^3 by decide,visits_pow _ _ (by decide)] at h7
  rw [show 20=2^2*5 by decide,show 32=2^5 by decide,show 224=2^5*7 by decide,
      vm _ _ _ (by decide) (by decide),vm _ _ _ (by decide) (by decide),
      visits_pow _ _ (by decide),visits_pow _ _ (by decide),h5,h7]
  omega

private theorem ledger {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (sub : heads ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p))
    (r : ℕ) (hr : r ∈ stops) :
    visits r (2^a+1) + visits r (1+257^e) + 18 * visits r 2 =
      (a+1)*visits r 2 + e*visits r 257 + (if r ∈ heads then 1 else 0) := by
  classical
  have pos : ∀ p ∈ P, p ≠ 0 := fun p h => (hp p h).1.ne_zero
  have pos' : ∀ p ∈ P, p+1 ≠ 0 := by intros; omega
  have eqn := congrArg (visits r) bal
  rw [vm _ _ _ (by positivity) (prod_ne_zero_iff.mpr pos'),vm _ _ _ (by positivity) (by positivity),
    vm _ _ _ (by positivity) (prod_ne_zero_iff.mpr pos),vm _ _ _ (by positivity) (by positivity),
    visits_pow _ _ (by decide),visits_pow _ _ (by decide),visits_prod r _ _ pos',visits_prod r _ _ pos,
    ← sum_sdiff sub,← sum_sdiff (f:=fun p => visits r p) sub] at eqn
  have eq : (∑ p ∈ P \ heads,visits r p) = ∑ p ∈ P \ heads, visits r (p+1) := by
    apply sum_congr rfl
    intro p h
    obtain ⟨pr,two,z⟩ := hp p (mem_sdiff.mp h).1
    have nh := (mem_sdiff.mp h).2
    have ns : p ∉ stops := by
      simp only [stops,heads,mem_insert,mem_singleton] at nh ⊢
      tauto
    have nr : r ≠ p := fun he => ns (he ▸ hr)
    simp [step _ _ pr two ns,nr]
  rw [eq] at eqn
  have hs : (∑ p ∈ heads, visits r (p+1)) = 18 * visits r 2 := by
    simpa [heads,add_assoc] using successors r hr
  have ht : (∑ p ∈ heads, visits r p) = if r ∈ heads then 1 else 0 := by
    calc _ = ∑ p ∈ heads, if p=r then 1 else 0 := by
               apply sum_congr rfl
               intro p h
               have hs : heads ⊆ stops := by decide
               simp [terminal r p (hs h),eq_comm]
         _ = _ := by simp
  omega

/-- The part of the terminal product contributed by 19, 31 and 223. -/
private def headValue (x : ℕ) := 19^(visits 19 x) * 31^(visits 31 x) * 223^(visits 223 x)

private theorem mass_formula (x : ℕ) : mass x = 2^(visits 2 x) * 257^(visits 257 x) * headValue x := by
  simp [mass,stops,headValue]; ring

private def allocations : Finset ℕ := {1,19,31,223,589,4237,6913,131347}

private theorem value_mem (x : ℕ) (h : ∀ r ∈ heads, visits r x ≤ 1) : headValue x ∈ allocations := by
  have i := h 19 (by decide)
  have j := h 31 (by decide)
  have k := h 223 (by decide)
  unfold headValue
  interval_cases (visits 19 x) <;> interval_cases (visits 31 x) <;> interval_cases (visits 223 x) <;> decide

/-- A repeat seed with c terminal twos and the complementary allocation
forces the binary seed's count d into this short interval between powers of two. -/
private def Window (d c u : ℕ) : Prop :=
  2^(c+17) < 257^d*u ∧ 257^d < 2^c*(131347/u)

private theorem within (d c u : ℕ) (w : Window d c u) :
    17 ≤ Nat.log2 (257^d*u) ∧ 257^d < 2^(Nat.log2 (257^d*u)-17)*(131347/u) := by
  have pos : 257^d*u ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt w.1)
  have ub := (Nat.le_log2 pos).mpr w.1.le
  refine ⟨by omega,w.2.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

private def possible (d u : ℕ) : Bool :=
  decide (17 ≤ Nat.log2 (257^d*u) ∧ 257^d < 2^(Nat.log2 (257^d*u)-17)*(131347/u))

theorem first_window {d c u : ℕ} (hu : u ∈ allocations) (w : Window d c u) :
    44 ≤ d ∧ (d = 44 → u = 6913 ∧ c = 348) := by
  have hp : possible d u = true := decide_eq_true (within d c u w)
  have tab : ∀ j : Fin 45, ∀ v ∈ allocations, possible j.val v = true → j.val = 44 ∧ v = 6913 := by decide
  by_cases h : d < 45
  · obtain ⟨hd,he⟩ := tab ⟨d,h⟩ u hu hp
    change d = 44 at hd
    subst d u
    refine ⟨by decide,fun _ => ⟨rfl,?_⟩⟩
    have hi := (Nat.le_log2 (by decide : 257^44*6913 ≠ 0)).mpr w.1.le
    have t : Nat.log2 (257^44*6913) = 365 := by decide
    have lo : ¬ c ≤ 347 := by
      intro hc
      exact (by decide : ¬ 257^44 < 2^347*(131347/6913))
        (w.2.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)))
    omega
  · omega

set_option maxRecDepth 16384 in
private theorem binary_coprime {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p))
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (ha : a%16=8) : ¬ 257 ∣ a := by
  intro hd
  have eq : a = 2056*(2*(a/4112)+1) := by omega
  have hdiv := Odd.nat_add_dvd_pow_add_pow (2^2056 : ℕ) 1 (n:=2*(a/4112)+1) ⟨_,rfl⟩
  rw [one_pow,← pow_mul,← eq] at hdiv
  let C : ℕ := (2^2056+1)/(257^2)
  obtain ⟨p,hp,hpc,hmod⟩ := exists_prime_mod3 C (by decide)
  have hm : p ∣ 2^a+1 := hpc.trans ((show C ∣ 2^2056+1 from ⟨257^2,by decide⟩).trans hdiv)
  have ne (q : ℕ) (h : ¬ q ∣ C) : p ≠ q := by rintro rfl; exact h hpc
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ, q.Prime → q ∣ 257^e → q ∈ ({257} : Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have mem := (facts hP hk E).2.1 p hp (ne 2 (by decide)) (by simpa using ne 257 (by decide)) hm
  have bad := (base_facts hP E h5 h19).2.2.1 p mem (ne 3 (by decide)) (ne 5 (by decide))
  omega

theorem single_direct {a : ℕ} (ha : a % 16 = 8) (cop : ¬ 257 ∣ a) :
    padicValNat 257 (2^a+1) = 1 := by
  let j := 2*(a/16)+1
  have eq : a = 8*j := by dsimp [j]; omega
  have nd : ¬ 257 ∣ j := fun hd => cop (eq ▸ hd.mul_left 8)
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have h := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) (n:=j) ⟨a/16,rfl⟩
  rw [one_pow,padicValNat.eq_zero_of_not_dvd nd,add_zero] at h
  rw [eq,pow_mul]
  exact h.trans (padicValNat.self (by decide))

theorem cofactor_count {a : ℕ} (ha : a % 16 = 8) (cop : ¬ 257 ∣ a) :
    visits 257 ((2^a+1)/257) + 1 = visits 257 (2^a+1) ∧ ¬ 257 ∣ (2^a+1)/257 := by
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have nz : 2^a+1 ≠ 0 := by positivity
  have val := single_direct ha cop
  have d : 257 ∣ 2^a+1 := by
    by_contra nd
    rw [padicValNat.eq_zero_of_not_dvd nd] at val
    exact Nat.zero_ne_one val
  have mul := Nat.div_mul_cancel d
  have non : (2^a+1)/257 ≠ 0 := by intro h; rw [h,zero_mul] at mul; exact nz mul.symm
  refine ⟨?_,?_⟩
  · conv_rhs => rw [← mul,vm _ _ _ non (by decide),terminal _ 257 (by decide)]
    rfl
  · intro h
    have dd : 257^2 ∣ 2^a+1 := by
      rw [← mul,pow_two]
      exact mul_dvd_mul_right h 257
    have bad := (padicValNat_dvd_iff_le (p:=257) nz).mp dd
    omega

/-- First possible 257 count for each of the eight head allocations, using the interval alone. -/
private def firstCount (u : ℕ) : ℕ :=
  if u = 1 then 178 else
  if u = 19 then 134 else
  if u = 31 then 186 else
  if u = 223 then 391 else
  if u = 589 then 142 else
  if u = 4237 then 347 else
  if u = 6913 then 44 else
  533


/-- Throughout a block of exponents the two endpoints straddle no dyadic
power. It suffices to check the endpoints because (257/256)^d increases. -/
private theorem exclude_block {d c u l h k : ℕ} (lo : l ≤ d) (hi : d ≤ h)
    (A : 2^k*(131347/u)*256^l ≤ 2^17*257^l)
    (B : 257^h*u ≤ 2^(k+1)*256^h) (w : Window d c u) : False := by
  have mono (i j : ℕ) (ij : i ≤ j) : 257^i*256^j ≤ 257^j*256^i := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ij
    have le := Nat.pow_le_pow_left (by decide : 256 ≤ 257) t
    simp only [pow_add]
    nlinarith only [Nat.mul_le_mul_left (257^i*256^i) le]
  have scale : 256^d = 2^(8*d) := by rw [pow_mul]; rfl
  have low : 2^k*(131347/u)*256^d ≤ 2^17*257^d := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 256^l)
    nlinarith only [Nat.mul_le_mul_right (256^d) A,Nat.mul_le_mul_left (2^17) (mono l d lo)]
  have high : 257^d*u ≤ 2^(k+1)*256^d := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 256^h)
    nlinarith only [Nat.mul_le_mul_right u (mono d h hi),Nat.mul_le_mul_right (256^d) B]
  have lim := w.1.trans_le high
  rw [scale,← pow_add] at lim
  have lim' : c+17 < k+1+8*d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lim
  have cap : c+17 ≤ k+8*d := by omega
  have pw := Nat.pow_le_pow_right (by decide : 0 < 2) cap
  rw [pow_add,pow_add,← scale] at pw
  have lower := Nat.mul_lt_mul_of_pos_left w.2 (by decide : 0 < 2^17)
  nlinarith only [low,lower,Nat.mul_le_mul_right (131347/u) pw]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem allocation_cutoff {d c u : ℕ} (hu : u ∈ allocations) (w : Window d c u) : firstCount u ≤ d := by
  simp only [allocations,mem_insert,mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 178 ≤ d
    by_contra! small
    by_cases zero : d=0
    · subst d; exact (by decide : possible 0 1 ≠ true) (decide_eq_true (within 0 c 1 w))
    exact exclude_block (l:=1) (h:=177) (k:=0) (by omega) (by omega) (by decide) (by decide) w
  · change 134 ≤ d
    by_contra! small
    exact exclude_block (l:=0) (h:=133) (k:=4) (by omega) (by omega) (by decide) (by decide) w
  · change 186 ≤ d
    by_contra! small
    by_cases b8 : d ≤ 8
    · exact exclude_block (l:=0) (h:=8) (k:=4) (by omega) (by omega) (by decide) (by decide) w
    exact exclude_block (l:=9) (h:=185) (k:=5) (by omega) (by omega) (by decide) (by decide) w
  · change 391 ≤ d
    by_contra! small
    by_cases b35 : d ≤ 35
    · exact exclude_block (l:=0) (h:=35) (k:=7) (by omega) (by omega) (by decide) (by decide) w
    by_cases b213 : d ≤ 213
    · exact exclude_block (l:=36) (h:=213) (k:=8) (by omega) (by omega) (by decide) (by decide) w
    exact exclude_block (l:=214) (h:=390) (k:=9) (by omega) (by omega) (by decide) (by decide) w
  · change 142 ≤ d
    by_contra! small
    exact exclude_block (l:=0) (h:=141) (k:=9) (by omega) (by omega) (by decide) (by decide) w
  · change 347 ≤ d
    by_contra! small
    by_cases b169 : d ≤ 169
    · exact exclude_block (l:=0) (h:=169) (k:=12) (by omega) (by omega) (by decide) (by decide) w
    exact exclude_block (l:=170) (h:=346) (k:=13) (by omega) (by omega) (by decide) (by decide) w
  · change 44 ≤ d
    by_contra! small
    exact exclude_block (l:=0) (h:=43) (k:=12) (by omega) (by omega) (by decide) (by decide) w
  · change 533 ≤ d
    by_contra! small
    by_cases b177 : d ≤ 177
    · exact exclude_block (l:=0) (h:=177) (k:=17) (by omega) (by omega) (by decide) (by decide) w
    by_cases b355 : d ≤ 355
    · exact exclude_block (l:=178) (h:=355) (k:=18) (by omega) (by omega) (by decide) (by decide) w
    exact exclude_block (l:=356) (h:=532) (k:=19) (by omega) (by omega) (by decide) (by decide) w

private def Binary (a d c u : ℕ) : Prop :=
  a % 16 = 8 ∧ 24 ≤ a ∧ ¬ 257 ∣ a ∧
    visits 257 (2^a+1) = d ∧ visits 2 (2^a+1) + c + 17 = a ∧ headValue (2^a+1) = u ∧
    visits 257 ((2^a+1)/257) + 1 = d ∧ ¬ 257 ∣ (2^a+1)/257 ∧ firstCount u ≤ d

private def Repeat (e d c u : ℕ) : Prop :=
  e % 32 = 0 ∧ visits 257 (1+257^e) + d = e ∧
    visits 2 (1+257^e) = c ∧ headValue (1+257^e) = 131347/u

private theorem profiles {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (sub : heads ⊆ P) (res : a % 16 = 8) (large : 24 ≤ a) (cop : ¬ 257 ∣ a)
    (er : e % 32 = 0)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)) :
    ∃ d c u, u ∈ allocations ∧ 44 ≤ d ∧ Window d c u ∧ Binary a d c u ∧ Repeat e d c u := by
  let B := 2^a+1
  let T := 1+257^e
  have count (r : ℕ) (hr : r ∈ stops) := ledger hp sub bal r hr
  have z2 := count 2 (by decide)
  have z257 := count 257 (by decide)
  simp only [terminal _ 257 (by decide),vtwo] at z2 z257
  norm_num [heads] at z2 z257
  have two : visits 2 B + visits 2 T + 17 = a := by dsimp [B,T]; omega
  have z : visits 257 T + visits 257 B = e := by dsimp [B,T]; omega
  have nh (r : ℕ) (hr : r ∈ heads) : visits r B + visits r T = 1 := by
    have hs : heads ⊆ stops := by decide
    have h := count r (hs hr)
    have nr2 : r ≠ 2 := fun he => by subst r; revert hr; decide
    have nrz : r ≠ 257 := fun he => by subst r; revert hr; decide
    simpa [B,T,vtwo,terminal _ 257 (by decide),nr2,nrz,hr] using h
  have u := value_mem B (fun r hr => Nat.le_trans (Nat.le_add_right ..) (nh r hr).le)
  have pair : headValue B * headValue T = 131347 := by
    calc _ = (19^(visits 19 B + visits 19 T) * 31^(visits 31 B + visits 31 T) *
          223^(visits 223 B + visits 223 T)) := by simp [headValue,pow_add]; ring
         _ = 131347 := by rw [nh 19 (by decide),nh 31 (by decide),nh 223 (by decide)]; decide
  have upos : 0 < headValue B := by unfold headValue; positivity
  have comp : headValue T = 131347/headValue B := by rw [← pair,Nat.mul_div_cancel_left _ upos]
  have lb := mass_ge B (by dsimp [B]; positivity)
  have lt := mass_ge T (by dsimp [T]; positivity)
  rw [mass_formula] at lb lt
  have lower : 2^a < 2^(visits 2 B)*(257^(visits 257 B)*headValue B) := by
    rw [← mul_assoc]; exact lt_of_lt_of_le (Nat.lt_succ_self _) lb
  conv_lhs at lower => rw [← two,Nat.add_assoc,pow_add]
  have lower' := (Nat.mul_lt_mul_left (by positivity : 0 < 2^(visits 2 B))).mp lower
  have upper : 257^e < 257^(visits 257 T)*(2^(visits 2 T)*headValue T) := by
    calc 257^e < T := by dsimp [T]; omega
         _ ≤ _ := lt.trans_eq (by ring)
  conv_lhs at upper => rw [← z,pow_add]
  have upper' := (Nat.mul_lt_mul_left (by positivity : 0 < 257^(visits 257 T))).mp upper
  rw [comp] at upper'
  have w : Window (visits 257 B) (visits 2 T) (headValue B) := ⟨lower',upper'⟩
  obtain ⟨coCount,coFree⟩ := cofactor_count res cop
  exact ⟨_,_,_,u,(first_window u w).1,w,
    ⟨res,large,cop,rfl,two,rfl,coCount,coFree,allocation_cutoff u w⟩,⟨er,z,rfl,comp⟩⟩

/-- Bound the 257 count shared by the two arithmetic profiles. -/
def H1 : Prop :=
  ∀ v : ℕ → ℕ → ℕ,
  (∀ r x y, x ≠ 0 → y ≠ 0 → v r (x*y) = v r x + v r y) →
  (∀ r p, p ∈ ({2,19,31,223,257} : Finset ℕ) → v r p = if r=p then 1 else 0) →
  (∀ r p : ℕ, p.Prime → p ∉ ({2,19,31,223,257} : Finset ℕ) →
    v r p = v r (p+1) + (if r=p then 1 else 0)) →
  let h (x : ℕ) := 19^(v 19 x) * 31^(v 31 x) * 223^(v 223 x)
  let B (a d c u : ℕ) := a % 16 = 8 ∧ 24 ≤ a ∧ ¬ 257 ∣ a ∧
    v 257 (2^a+1) = d ∧ v 2 (2^a+1) + c + 17 = a ∧ h (2^a+1) = u ∧
    v 257 ((2^a+1)/257) + 1 = d ∧ ¬ 257 ∣ (2^a+1)/257 ∧
    (if u=1 then 178 else if u=19 then 134 else if u=31 then 186 else if u=223 then 391
      else if u=589 then 142 else if u=4237 then 347 else if u=6913 then 44 else 533) ≤ d
  let T (e d c u : ℕ) := e % 32 = 0 ∧ v 257 (1+257^e) + d = e ∧
    v 2 (1+257^e) = c ∧ h (1+257^e) = 131347/u
  let W (d c u : ℕ) := 2^(c+17) < 257^d*u ∧ 257^d < 2^c*(131347/u)
  ∃ D : ℕ, ∀ a e d c u : ℕ, u ∈ ({1,19,31,223,589,4237,6913,131347} : Finset ℕ) →
    44 ≤ d → W d c u → B a d c u → T e d c u → d ≤ D

/-- Bound the binary exponents on each fixed-count fiber realized by a repeat seed. -/
def H2 : Prop :=
  ∀ v : ℕ → ℕ → ℕ,
  (∀ r x y, x ≠ 0 → y ≠ 0 → v r (x*y) = v r x + v r y) →
  (∀ r p, p ∈ ({2,19,31,223,257} : Finset ℕ) → v r p = if r=p then 1 else 0) →
  (∀ r p : ℕ, p.Prime → p ∉ ({2,19,31,223,257} : Finset ℕ) →
    v r p = v r (p+1) + (if r=p then 1 else 0)) →
  let h (x : ℕ) := 19^(v 19 x) * 31^(v 31 x) * 223^(v 223 x)
  let B (a d c u : ℕ) := a % 16 = 8 ∧ 24 ≤ a ∧ ¬ 257 ∣ a ∧
    v 257 (2^a+1) = d ∧ v 2 (2^a+1) + c + 17 = a ∧ h (2^a+1) = u ∧
    v 257 ((2^a+1)/257) + 1 = d ∧ ¬ 257 ∣ (2^a+1)/257 ∧
    (if u=1 then 178 else if u=19 then 134 else if u=31 then 186 else if u=223 then 391
      else if u=589 then 142 else if u=4237 then 347 else if u=6913 then 44 else 533) ≤ d
  let T (e d c u : ℕ) := e % 32 = 0 ∧ v 257 (1+257^e) + d = e ∧
    v 2 (1+257^e) = c ∧ h (1+257^e) = 131347/u
  let W (d c u : ℕ) := 2^(c+17) < 257^d*u ∧ 257^d < 2^c*(131347/u)
  ∀ d : ℕ, 44 ≤ d → ∃ A : ℕ, ∀ c u : ℕ, u ∈ ({1,19,31,223,589,4237,6913,131347} : Finset ℕ) →
    W d c u → (∃ e, T e d c u) → ∀ a, B a d c u → a ≤ A


set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1.H2 := by
  classical
  intro upper fiber
  have rule (r p : ℕ) (pr : p.Prime) (hn : p ∉ stops) :=
    step r p pr (fun h => hn (h ▸ (by decide : 2 ∈ stops))) hn
  obtain ⟨D,hD⟩ := upper visits vm terminal rule
  have hb := fiber visits vm terminal rule
  have bounded (d : ℕ) : ∃ A : ℕ, ∀ c u : ℕ,
      u ∈ allocations → Window d c u → (∃ e, Repeat e d c u) →
      ∀ a, 44 ≤ d → Binary a d c u → a ≤ A := by
    by_cases h : 44 ≤ d
    · obtain ⟨A,b⟩ := hb d h
      exact ⟨A,fun c u hu hw he a _ ha => b c u hu hw he a ha⟩
    · exact ⟨0,fun _ _ _ _ _ _ hd _ => (h hd).elim⟩
  choose cap hcap using bounded
  refine ⟨(range (D+1)).sup cap,?_⟩
  intro n hn hs he ha hmin h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223 h1783
  obtain ⟨h257, simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : Nat.Prime 257 := by norm_num
  have hm := Nat.mem_primeFactors.mpr ⟨hz,h257,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hm (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p h
    exact ⟨(hP p h).1,(hP p h).2,by simpa using (mem_filter.mp h).2⟩
  have mem {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 257) (hd : q ∣ n) : q ∈ P := by
    simp only [P,mem_filter,mem_erase,mem_singleton]
    exact ⟨⟨h2,Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩⟩,hz⟩
  have sub : heads ⊆ P := by
    intro q h
    simp only [heads,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact mem (q:=19) (by norm_num) (by decide) (by decide) h19
    · exact mem (q:=31) (by norm_num) (by decide) (by decide) h31
    · exact mem (q:=223) (by norm_num) (by decide) (by decide) h223
  have cop := binary_coprime hP E (mem (q:=5) (by norm_num) (by decide) (by decide) h5) (sub (by decide : 19 ∈ heads)) ha
  obtain ⟨d,c,u,hu,hd,hw,hb,hr⟩ := profiles hp sub ha hmin cop he E
  have dle : d ≤ D := hD (padicValNat 2 n) (n.factorization 257) d c u hu hd hw hb hr
  have fin : d ∈ range (D+1) := mem_range.mpr (Nat.lt_succ_of_le dle)
  have bound := hcap d c u hu hw ⟨n.factorization 257,hr⟩ (padicValNat 2 n) hd hb
  exact bound.trans (le_sup (f:=cap) fin)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R2
