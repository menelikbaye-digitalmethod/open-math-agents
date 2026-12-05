import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! A thin-product constraint and a common prime floor jointly control the
reciprocal sum without a separate bound on the number of primes. -/
namespace OMA.UnitaryThinReciprocal1052
open Finset

theorem one_add_sum_le_prod (s : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ x∈s, 0≤f x) :
    1+∑x∈s,f x ≤ ∏x∈s,(1+f x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx,prod_insert hx]
    have nz := nn x (mem_insert_self _ _)
    have sn := sum_nonneg (fun i hi => nn i (mem_insert_of_mem hi))
    have h := ih (fun i hi => nn i (mem_insert_of_mem hi))
    nlinarith [mul_nonneg nz sn,mul_nonneg nz (sub_nonneg.mpr h)]

theorem sum_bound {S : Finset ℕ} (floor : ∀ z∈S, 6500000≤z)
    (denom : ∀ z∈S, S.card+3≤z)
    (thin : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097) :
    ∑z∈S, 1/(z:ℚ) ≤ 1/58500 := by
  by_cases short : S.card≤111
  · calc
      _ ≤ ∑z∈S, (1:ℚ)/6500000 := sum_le_sum fun z hz =>
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast floor z hz)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have c : (S.card:ℚ)≤111 := by exact_mod_cast short
        linarith
  let k:ℚ:=S.card
  let f (z:ℕ):ℚ:=(k+3)/((z:ℚ)-2-k)
  have get (z) (hz:z∈S): (0:ℚ)<(z:ℚ)-2-k := by
    have lim : (k+3)≤(z:ℚ) := by dsimp [k]; exact_mod_cast denom z hz
    linarith
  have kne : 0≤k := by dsimp [k]; positivity
  have feq : ∏ z∈S, (1+f z)=∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by
    apply prod_congr rfl
    intro z hz
    change 1+(k+3)/((z:ℚ)-2-k)=((z:ℚ)+1)/((z:ℚ)-2-k)
    field_simp [(get z hz).ne']; ring
  have lin := (one_add_sum_le_prod S f (fun z hz=>div_nonneg (by linarith) (get z hz).le)).trans (feq ▸ thin)
  have each : (k+3)*(∑z∈S,1/(z:ℚ))≤∑z∈S,f z := by
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    unfold f
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by linarith) (get z hz)
    linarith
  have kl : 112≤k := by dsimp [k]; exact_mod_cast (show 112≤S.card by omega)
  by_contra! big
  have scale := mul_lt_mul_of_pos_left big (show 0<k+3 by linarith)
  have fbig: (4:ℚ)/2097 < (k+3)*(1/58500) := by linarith
  linarith

end OMA.UnitaryThinReciprocal1052

/-! A solution in the 19423 branch must contain an additional odd prime
below 6.5 million. This bound is uniform in the two-adic exponent. -/
namespace OMA.Erdos1052Case19423Bound
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

private def budget : ℕ := 6500000

private def forced : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}

private def successor (p : ℕ) :=
  if p=3 then 5 else if p=5 then 19 else if p=19 then 607 else if p=607 then 19423
  else if p=7 then 223 else if p=31 then 3967 else 0

private def chain (p : ℕ) : List ℕ :=
  if p=3 then [3,5,19,607,19423] else if p=5 then [5,19,607,19423]
  else if p=19 then [19,607,19423] else if p=607 then [607,19423]
  else if p=7 then [7,223] else if p=31 then [31,3967] else [p]

private def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

private def β (p : ℕ) : ℚ :=
  if p∈forced then cap budget * ((chain p).map (fun t=>1+1/(t:ℚ))).prod
  else if p<budget then 1 else cap p

private theorem hard : ∀ c∈forced,
    c.Prime ∧ c≠2 ∧ c<budget ∧
    1+1/(c:ℚ)≤β c ∧ β c≤cap c ∧
    (if successor c=0 then (1+1/(c:ℚ))*cap budget=β c
      else successor c∈forced ∧ c∣successor c+1 ∧ (1+1/(c:ℚ))*β (successor c)=β c) := by
  intro c hc
  simp only [forced,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [β,forced,budget,chain,successor,cap,List.prod_cons,List.prod_nil]

private theorem forced_edges : ∀ c∈forced, ∀ p∈forced, c∣p+1 → p=successor c := by
  decide +kernel

private theorem leaf_budget {N : Finset ℕ} (hN : ∀ z∈N,z.Prime ∧ N.card+3≤z)
    (floor : ∀ z∈N,budget≤z)
    (thin : ∏ z∈N, (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ)))≤2101/2097) :
    ∀ U : Finset ℕ, (∀ u∈U,u≠0 ∧ u≠1 ∧ ∀ r:ℕ,r.Prime → r∣u → r∈N) →
      ∑u∈U,(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 1/43800 := by
  have sum := OMA.UnitaryThinReciprocal1052.sum_bound floor (fun z hz=>(hN z hz).2) thin
  have sharper (z) (hz:z∈N) : 1/((z:ℚ)-1)≤(1000001/1000000)*(1/(z:ℚ)) := by
    have large : (6500000:ℚ)≤z := by exact_mod_cast floor z hz
    rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  let s:=∑z∈N,1/((z:ℚ)-1)
  have up : s≤1000001/58500000000 := by
    have h := Finset.sum_le_sum (s:=N) sharper
    rw [←Finset.mul_sum] at h
    dsimp [s]; linarith
  have nn (z) (hz:z∈N): (0:ℚ)≤1/((z:ℚ)-1) := by
    have p : (2:ℚ)≤z := by exact_mod_cast (hN z hz).1.two_le
    apply div_nonneg (by norm_num); linarith
  have product := prod_one_add_le_inv_one_sub N (fun z=>1/((z:ℚ)-1)) nn (show s<1 by linarith)
  have equiv : ∏z∈N,((z:ℚ)/((z:ℚ)-1))=∏z∈N,(1+1/((z:ℚ)-1)) := by
    refine prod_congr rfl fun z hz=>?_
    have p : (2:ℚ)≤z := by exact_mod_cast (hN z hz).1.two_le
    field_simp [show (z:ℚ)-1≠0 by linarith]; ring
  have prodBound : ∏z∈N,((z:ℚ)/((z:ℚ)-1))≤1+1/58490 := by
    rw [equiv]; apply product.trans
    change 1/(1-s)≤_
    rw [div_le_iff₀ (by linarith : 0<1-s)]; linarith
  intro U ok
  have h1 : 1∉U := fun hu=>(ok 1 hu).2.1 rfl
  have hs := smooth_recip N (fun z hz=>(hN z hz).1) (insert 1 U) (fun u hu=>by
    rcases mem_insert.mp hu with rfl|h
    · refine ⟨one_ne_zero,fun r hr hd=>?_⟩
      have := Nat.le_of_dvd one_pos hd; have := hr.two_le; omega
    · exact ⟨(ok u h).1,(ok u h).2.2⟩)
  simp only [sum_insert h1,Nat.cast_one,div_one] at hs
  have rare : ∑u∈U,1/(u:ℚ)≤1/58490 := by linarith
  have compare : ∑u∈U,(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤
      ∑u∈U, (1334/1000)*(1/(u:ℚ)) := by
    refine Finset.sum_le_sum fun u hu=>?_
    obtain ⟨nz,notone,h⟩:=ok u hu
    have small:=h _ (Nat.minFac_prime notone) (Nat.minFac_dvd u)
    have large := (floor _ small).trans (Nat.minFac_le (Nat.pos_of_ne_zero nz))
    have hu2 : 25000≤u := by unfold budget at large;omega
    refine (xw_le (c:=25000) (by decide) hu2).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [←Finset.mul_sum] at compare
  linarith


theorem extra_prime {n : ℕ} {N : Finset ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z, z∈N ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (admissible : ∀ z∈N,128≤z ∧ N.card+3≤z)
    (thin : ∏ z∈N, (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ)))≤2101/2097)
    (tiny : ∏ z∈N,(1+5/(z:ℚ))≤5001/5000)
    (wide : 48≤padicValNat 2 n) (forced_dvd : ∀ p∈forced,p∣n) :
    ∃ p, p.Prime ∧ p≠2 ∧ p∣n ∧ p∉forced ∧ p<budget := by
  by_contra! absent
  have nested (p) (pr:p.Prime) (odd:p≠2) (div:p∣n) (small:p<budget) : p∈forced := by
    by_contra miss
    exact (absent p pr odd div miss).not_gt small
  obtain ⟨K,K',P,pP,kP,_,ratio,eqn,mem⟩ := setup7 unitary hN
    (dvd_of_one_le_padicValNat (by omega))
  have nInfo : ∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z := fun z hz=>
    ⟨((hN z).mp hz).1,admissible z hz⟩
  have nf : ∀ z∈N,25000≤z := ge_25000 (fun z hz=>(nInfo z hz).1.ne_zero) tiny
  have smallN (z) (small:z<25000) : z∉N := fun hz=>(nf z hz).not_gt small
  have floors (z) (hz:z∈N) : budget≤z := by
    obtain ⟨pr,odd,dv⟩ := (hN z).mp hz
    by_contra! small
    have fp := nested z pr odd ((dvd_pow_self _ (by decide : 2≠0)).trans dv) small
    have below : ∀ p∈forced,p<25000 := by decide +kernel
    exact (smallN z (below z fp)) hz
  have fp (p) (hp:p∈forced) : p∈P := by
    obtain ⟨prime,odd,_,_⟩ := hard p hp
    have below : ∀ q∈forced,q<25000 := by decide +kernel
    exact (mem p).mpr ⟨prime,odd,forced_dvd p hp,smallN p (below p hp)⟩
  have large (p) (hp:p∈P) (out:p∉forced) : budget≤p := by
    obtain ⟨pr,odd,dv,_⟩ := (mem p).mp hp
    exact absent p pr odd dv out
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pP kP eqn
  have chain_bound (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤cap p := by
    by_cases h:p∈forced
    · exact ⟨(hard p h).2.2.2.1,(hard p h).2.2.2.2.1⟩
    · rw [β,if_neg h,if_neg (large p hp h).not_gt]
      have pos : (2:ℚ)≤p := by exact_mod_cast (pP p hp).1.two_le
      refine ⟨?_,le_rfl⟩
      unfold cap
      have nz : (0:ℚ)<(p:ℚ)-1 := by linarith
      have eql : ((p:ℚ)+1)/((p:ℚ)-1)=1+2/((p:ℚ)-1) := by field_simp [nz.ne']; ring
      rw [eql,add_le_add_iff_left,div_le_div_iff₀ (by linarith) nz]
      linarith
  have next_le (p) (hp:p∈P) (c) (hc:c∈P) (edge:c∣p+1) (special:β c≠cap c) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cf : c∈forced := by
      by_contra cf
      exact special (by simp only [β,if_neg cf,if_neg (large c hc cf).not_gt])
    obtain ⟨pr,odd,_,_,_,data⟩ := hard c cf
    by_cases e:successor c=0
    · rw [if_pos e] at data
      have notForced : p∉forced := fun pf=>by
        have eq := (forced_edges c cf p pf edge).trans e
        exact (pP p hp).1.ne_zero eq
      unfold cap at data
      exact step_ge (by decide : 2≤budget) (large p hp notForced) (chain_bound p hp).2 data.le
    · rw [if_neg e] at data
      have h := unique c pr odd ((mem c).mp hc).2.2.2 p hp _ (fp _ data.1) edge data.2.1
      rw [h,data.2.2]
  have t3 : ∀ p∈P, 3∣p+1 → p=5 := fun p hp div=>
    unique 3 (by decide) (by decide) (smallN 3 (by decide)) p hp 5 (fp 5 (by decide)) div (by decide)
  exact masterU_48 pP nInfo kP (ratio.trans (kk_bound_25000 nf tiny))
    (fun p hp => (show 2100≤25000 by decide).trans (nf p hp))
    (1/43800) (by norm_num) (leaf_budget (fun z hz=>⟨(nInfo z hz).1,(nInfo z hz).2.2⟩) floors thin)
    eqn wide t3 β chain_bound (fun p hp c hc dv _=>next_le p hp c hc dv)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.Erdos1052Case19423Bound

/-! Split the 19423 case into a bounded repeating prime and a bounded simple
prime. The latter also has no small repeating prime. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R4

open Nat Finset OMA.Erdos1052Case19423Bound

/-- At least one repeated odd prime lies between 25,000 and 6,499,999. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ p∈S, 25000≤p ∧ p<6500000) → padicValNat 2 n≤A

/-- No repeated odd prime is below 6.5 million, but a simple extra prime is. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ p∈S,6500000≤p) →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ ¬p^2∣n ∧ 41351≤p ∧ p<6500000) →
    padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨A,first⟩:=h1
  obtain ⟨B,second⟩:=h2
  refine ⟨max A B,?_⟩
  intro n perfect sq S rep adm thin four three five seven nineteen witness sixteen no32 thirtyone
    d223 d607 d3967 wide tiny floor d8191 no7933 no16381 d19423 gap
  have simple : ∀ p:ℕ,p.Prime → p∣n → ¬p^2∣n → p<41348 → p=2 ∨ p∈forced := by
    intro p pp dv ns lo
    simpa only [forced,mem_insert,mem_singleton] using gap p pp dv ns lo
  by_cases h : ∃ p∈S,25000≤p ∧ p<6500000
  · exact (first n perfect sq S rep adm thin four three five seven nineteen witness sixteen no32 thirtyone
      d223 d607 d3967 wide tiny floor d8191 no7933 no16381 d19423 gap h).trans (le_max_left _ _)
  have hfloor : ∀ p∈S,6500000≤p := by
    intro p hp
    by_contra! bad
    exact h ⟨p,hp,floor p hp,bad⟩
  have fd : ∀ p∈forced,p∣n := by
    intro p hp
    simp only [forced,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨p,pp,odd,dv,out,small⟩ := extra_prime perfect rep adm thin tiny wide fd
  have bound : p<6500000 := small
  have no_sq : ¬p^2∣n := fun hh=>(hfloor p ((rep p).mpr ⟨pp,odd,hh⟩)).not_gt bound
  have lower : 41351≤p := by
    by_contra! bad
    by_cases v : p<41348
    · exact (simple p pp dv no_sq v).elim odd out
    interval_cases p <;> norm_num at pp
  exact (second n perfect sq S rep adm thin four three five seven nineteen witness sixteen no32 thirtyone
    d223 d607 d3967 wide tiny floor d8191 no7933 no16381 d19423 gap hfloor
    ⟨p,pp,dv,no_sq,lower,bound⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R4
