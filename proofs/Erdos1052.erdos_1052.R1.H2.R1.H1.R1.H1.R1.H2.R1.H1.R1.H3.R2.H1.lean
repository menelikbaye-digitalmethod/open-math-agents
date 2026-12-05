import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2

/-! Finite rational path weights force 5 and at least two of 19, 23, 31 in
the normalized exponent-eleven balance. The proof applies the Graham path
inequality formalized by Dugongue and adammcarter. -/

/- Graham's path bound after the nine known prime factors have been removed.
The 257 in the denominator comes entirely from the component of 2. Thus
the successors of the remaining primes have no further factor 257. -/

namespace OMA.E1052.Eight

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem master_contradiction {a : ℕ} {R : Finset ℕ} (ha : 8 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2) (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*∏ p∈R,(p+1) = 2^(a+1)*(3^6*257)*∏ p∈R,p)
    (budget : ∑ p∈R,(p+1).factorization 3 ≤ 6)
    (w : ℕ → ℚ) (cap : ℚ)
    (hb : ∀ p∈R, 1+1/(p:ℚ) ≤ w p ∧ w p ≤ ((p:ℚ)+1)/(p-1))
    (step : ∀ p∈R, ∀ c∈R, c ∣ p+1 →
      (∀ r∈({5,7,11,13,43}:Finset ℕ), r∣p+1 → c≤r) →
      w c ≠ ((c:ℚ)+1)/(c-1) → (1+1/(c:ℚ))*w p ≤ w c)
    (small : 1 ≤ w 3 ∧ 1 ≤ w 7 ∧ 1 ≤ w 31 ∧ 1 ≤ w 127)
    (three : ∀ T⊆R, (∀ q∈T, 3 ∣ q+1 ∧ ∀ r∈(q+1).primeFactors, r=2 ∨ r=3) →
      (∑ q∈T,(q+1).factorization 3)≤6 → ∏ q∈T,w q ≤ cap)
    (numeric : (257/256:ℚ)*(2^18/(3^6*257))*(cap*((w 3*w 7*w 31*w 127)*(2048/2047))) < 2) :
    False := by
  classical
  have bk (c : ℕ) (prime : c.Prime) (hd : c ∣ 3^6*257) : c ∈ ({3,257} : Finset ℕ) := by
    rcases prime.dvd_mul.mp hd with h | h
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp
        (prime.dvd_of_dvd_pow h)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h)))
  obtain ⟨L,subL,roots,main⟩ := master_gen hR bk (by decide) E w hb (by
    intro p hp c hc hd minimum change
    apply step p hp c hc hd _ change
    intro r hr hdiv
    have props := (by decide +kernel : ∀ r∈({5,7,11,13,43}:Finset ℕ),
      r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,257}:Finset ℕ)) r hr
    exact minimum r props.1 props.2.1 props.2.2 hdiv)
  have root23 (q : ℕ) (hq : q ∈ L) (r : ℕ) (pr : r.Prime) (n2 : r ≠ 2)
      (dvd : r ∣ q+1) : r=3 := by
    rcases mem_insert.mp (roots q hq r pr n2 dvd) with h | h
    · exact h
    · exact False.elim (no257 q (subL hq) ((mem_singleton.mp h) ▸ dvd))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have subT : T ⊆ R := (filter_subset _ _).trans subL
  have tb := three T subT (fun q hq => by
    obtain ⟨inL,dvd⟩ := mem_filter.mp hq
    refine ⟨dvd, fun r hr => or_iff_not_imp_left.mpr fun h2 => ?_⟩
    exact root23 q inL r (Nat.prime_of_mem_primeFactors hr) h2 (Nat.dvd_of_mem_primeFactors hr))
    ((sum_le_sum_of_subset_of_nonneg subT (fun _ _ _ => Nat.zero_le _)).trans budget)
  have powers (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨inL,nd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro r pr n2 dvd
    exact nd (root23 q inL r pr n2 dvd ▸ dvd)
  have pos (q : ℕ) (hq : q ∈ R) : 0 < w q :=
    lt_of_lt_of_le (by positivity : (0:ℚ)<1+1/(q:ℚ)) (hb q hq).1
  have mb := mersenne_bound w M (fun q hq => (hR q (subL (mem_filter.mp hq).1)).1)
    powers (fun q hq => ⟨pos q (subL (mem_filter.mp hq).1), (hb q (subL (mem_filter.mp hq).1)).2⟩) small
  have mpos : 0 ≤ ∏ q∈M,w q := prod_nonneg fun q h => (pos q (subL (mem_filter.mp h).1)).le
  have tpos : 0 ≤ ∏ q∈T,w q := prod_nonneg fun q h => (pos q (subT h)).le
  have split : (∏ q∈T,w q)*(∏ q∈M,w q)=∏ q∈L,w q := prod_filter_mul_prod_filter_not _ _ _
  have lbound : (∏ q∈L,w q) ≤ cap*((w 3*w 7*w 31*w 127)*(2048/2047)) := by
    rw [←split]
    exact mul_le_mul tb mb mpos (tpos.trans tb)
  have lb : (2:ℚ)^8 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ab : 1+1/(2:ℚ)^a ≤ 257/256 := by
    norm_num at lb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have lr : 0 ≤ ∏ q∈L,w q := prod_nonneg fun q h => (pos q (subL h)).le
  have bound := calc
    (1+1/(2:ℚ)^a)*(2^18/(3^6*257))*(∏ q∈L,w q) ≤
      (257/256)*(2^18/(3^6*257))*(cap*((w 3*w 7*w 31*w 127)*(2048/2047))) := by gcongr
    _ < 2 := numeric
  push_cast at main
  norm_num at main bound
  exact (not_lt_of_ge main) bound

end OMA.E1052.Eight

/- Finite Graham path certificates for the stripped residue-eight balance. -/

namespace OMA.E1052.Eight

def missed : Fin 4 → Finset ℕ
  | 0 => {5}
  | 1 => {19,31}
  | 2 => {23,31}
  | _ => {19,23}

def unavailable (t : Fin 4) : Finset ℕ := {2,3,7,11,17} ∪ missed t

/-- Each exceptional prime is paired with a cutoff and its reduced path weight. -/
private def pathTable : Fin 4 → List (ℕ × ℕ × ℚ)
  | 0 => []
  | 1 => [(5,44,54/43), (23,183,96/91), (29,173,45/43), (47,281,36/35),
    (53,211,36/35), (71,283,48/47), (127,761,96/95), (137,547,92/91)]
  | 2 => [(5,22,5184/3941), (19,50,4320/3941), (37,145,4104/3941),
    (47,281,36/35), (53,211,36/35), (71,283,48/47), (73,7883,3996/3941), (127,761,96/95)]
  | _ => [(5,44,54/43), (29,173,45/43), (31,99,256/243), (47,281,36/35),
    (53,211,36/35), (61,487,248/243), (71,283,48/47), (127,761,96/95), (191,4583,2304/2291)]

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)

def weight (t : Fin 4) (p : ℕ) : ℚ :=
  if p ∈ unavailable t then 1 else ((pathTable t).lookup p).elim (B p) Prod.snd

private theorem lookup_mem {l : List (ℕ × ℕ × ℚ)} {p : ℕ} {a : ℕ × ℚ}
    (h : l.lookup p = some a) : (p,a) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨q,b⟩ := x
    by_cases he : p=q
    · subst q
      have hb : b = a := by simpa using h
      exact hb ▸ List.mem_cons_self
    · have hbeq : (p == q) = false := beq_eq_false_iff_ne.mpr he
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,hbeq] using h))

theorem weight_bounds (t : Fin 4) {p : ℕ} (hp : p.Prime) (ha : p ∉ unavailable t) :
    1+1/(p:ℚ) ≤ weight t p ∧ weight t p ≤ ((p:ℚ)+1)/(p-1) := by
  have finite : ∀ t : Fin 4, ∀ a ∈ pathTable t,
      1+1/(a.1:ℚ) ≤ a.2.2 ∧ a.2.2 ≤ B a.1 := by decide +kernel
  cases h : (pathTable t).lookup p with
  | none => simpa [weight,ha,h,B] using
      And.intro (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hp.two_le) (le_refl (B p))
  | some a => simpa [weight,ha,h,B] using finite t (p,a) (lookup_mem h)

private theorem B_decreasing {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) : B p ≤ B k := by
  have h₁ : (2:ℚ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℚ) ≤ p := by exact_mod_cast hkp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

private def smallWitness : Finset ℕ := {5,7,11,13,43}

private abbrev passesTrial (p : ℕ) : Prop :=
  if p ≤ 89 then p.Prime else p.Coprime 23768741896345550770650537601358310

private theorem trial_of_prime {p : ℕ} (hp : p.Prime) : passesTrial p := by
  by_cases h : p ≤ 89
  · simp [passesTrial,h,hp]
  · simp only [passesTrial,if_neg h]
    exact hp.coprime_iff_not_dvd.mpr fun hd => h (hp.dvd_factorial.mp (hd.trans
      (by decide +kernel : 23768741896345550770650537601358310 ∣ Nat.factorial 89)))

private def rowCheck (t : Fin 4) (a : ℕ × ℕ × ℚ) : Prop :=
    0 < a.1 ∧ 2 ≤ a.2.1 ∧ (1+1/(a.1:ℚ))*B a.2.1 ≤ weight t a.1 ∧
    ∀ j : Fin (a.2.1/a.1+1), let p := a.1*j.val-1
      passesTrial p → p ∉ unavailable t → (∀ r ∈ smallWitness, r ∣ p+1 → a.1 ≤ r) →
      (1+1/(a.1:ℚ))*weight t p ≤ weight t a.1

private instance (t : Fin 4) (a : ℕ × ℕ × ℚ) : Decidable (rowCheck t a) := by
  unfold rowCheck
  infer_instance

set_option maxRecDepth 8192 in
private theorem path_finite : ∀ t : Fin 4, ∀ a ∈ pathTable t, rowCheck t a := by
  intro t
  fin_cases t
  · simp [pathTable]
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem weight_step (t : Fin 4) {p c : ℕ} (hp : p.Prime) (hap : p ∉ unavailable t)
    (hac : c ∉ unavailable t) (hd : c ∣ p+1)
    (hmin : ∀ r ∈ ({5,7,11,13,43} : Finset ℕ), r ∣ p+1 → c ≤ r)
    (changed : weight t c ≠ ((c:ℚ)+1)/(c-1)) :
    (1+1/(c:ℚ))*weight t p ≤ weight t c := by
  cases h : (pathTable t).lookup c with
  | none => exact False.elim (changed (by simp [weight,hac,h,B]))
  | some a =>
    obtain ⟨hc,hk,hbound,hfin⟩ := path_finite t (c,a) (lookup_mem h)
    by_cases large : a.1 ≤ p
    · exact (mul_le_mul_of_nonneg_left ((weight_bounds t hp hap).2.trans (B_decreasing hk large))
        (by positivity : (0:ℚ) ≤ 1+1/(c:ℚ))).trans hbound
    · obtain ⟨j,hj⟩ := hd
      have hj' : j ≤ a.1/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm,← hj]; omega)
      have he : c*j-1 = p := by omega
      simpa only [he] using hfin ⟨j,show j < a.1/c+1 by omega⟩ (by simpa only [he] using trial_of_prime hp)
        (by simpa only [he] using hap) (by simpa only [he,smallWitness] using hmin)

def threeCap : Fin 4 → ℚ
  | 0 => 373248/312455
  | 1 => 859963392/611504075
  | 2 => 644972544/458633875
  | _ => 161243136/120678425

theorem abundance_lt (t : Fin 4) : (257/256:ℚ)*(2^18/(3^6*257))*
    (threeCap t*((weight t 3*weight t 7*weight t 31*weight t 127)*(2048/2047))) < 2 :=
  (by decide +kernel : ∀ t : Fin 4, (257/256:ℚ)*(2^18/(3^6*257))*
    (threeCap t*((weight t 3*weight t 7*weight t 31*weight t 127)*(2048/2047))) < 2) t

end OMA.E1052.Eight

namespace OMA.E1052.Eight

private def candidates : Finset ℕ := {5,23,47,53,71,107,191,383}

private def cost : ℕ → ℕ
  | 53 | 107 => 3
  | 71 => 2
  | _ => 1

private theorem leaves_small {q : ℕ} (h : q ≤ 400) (hp : q.Prime) (h2 : q ≠ 2)
    (h11 : q ≠ 11) (h17 : q ≠ 17) (hd : 3 ∣ q+1)
    (hfac : ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3) : q ∈ candidates := by
  have cert : ∀ q : Fin 401, q.val.Prime → q.val ≠ 2 → q.val ≠ 11 → q.val ≠ 17 → 3 ∣ q.val+1 →
      (∀ r ∈ (q.val+1).primeFactors, r=2 ∨ r=3) → q.val ∈ candidates := by decide +kernel
  exact cert ⟨q,by omega⟩ hp h2 h11 h17 hd hfac

private theorem cost_eq {q : ℕ} (h : q ∈ candidates) : cost q = (q+1).factorization 3 :=
  (by decide +kernel : ∀ p ∈ candidates, cost p = (p+1).factorization 3) q h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem table_product : ∀ t : Fin 4, ∀ S ∈ candidates.powerset,
    (∑ q ∈ S, cost q ≤ 6) →
    (∏ q ∈ S, weight t q)*(201/200:ℚ)^(6-∑ q ∈ S, cost q) ≤ threeCap t := by decide +kernel

theorem three_bound (t : Fin 4) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ q ∉ unavailable t ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (hcost : ∑ q ∈ T, (q+1).factorization 3 ≤ 6) : ∏ q ∈ T, weight t q ≤ threeCap t := by
  let S := T.filter (· ≤ 400)
  let R := T \ S
  have sub : S ⊆ T := Finset.filter_subset _ _
  have small : S ⊆ candidates := by
    intro q h
    obtain ⟨hp,ha,hd,hfac⟩ := hT q (sub h)
    have haf : q ∉ ({2,3,7,11,17} : Finset ℕ) := fun h => ha (Finset.mem_union_left _ h)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at haf
    exact leaves_small (Finset.mem_filter.mp h).2 hp haf.1 haf.2.2.2.1 haf.2.2.2.2 hd hfac
  have rest {q} (h : q ∈ R) : q ∈ T ∧ 400 < q := by
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp h
    exact ⟨ht, lt_of_not_ge fun hle => hn (Finset.mem_filter.mpr ⟨ht,hle⟩)⟩
  have sumeq : ∑ q ∈ S, cost q = ∑ q ∈ S, (q+1).factorization 3 :=
    Finset.sum_congr rfl fun i hi => cost_eq (small hi)
  have nonneg (q : ℕ) (h : q ∈ T) : 0 ≤ weight t q :=
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (weight_bounds t (hT q h).1 (hT q h).2.1).1
  have rc : R.card ≤ ∑ q ∈ R, (q+1).factorization 3 := by
    simpa using Finset.sum_le_sum (s := R) (f := fun _ => 1) (g := fun q => (q+1).factorization 3)
      (fun q h => Nat.prime_three.factorization_pos_of_dvd (by omega) (hT q (rest h).1).2.2.1)
  have sumsplit := Finset.sum_sdiff (f := fun q => (q+1).factorization 3) sub
  change (∑ q ∈ R, _) + _ = _ at sumsplit
  have sumcost : R.card + (∑ q ∈ S, cost q) ≤ 6 := by omega
  have big (q : ℕ) (h : q ∈ R) : weight t q ≤ 201/200 := by
    obtain ⟨hp,ha,_⟩ := hT q (rest h).1
    have hq : (401:ℚ) ≤ q := by exact_mod_cast (rest h).2
    exact (weight_bounds t hp ha).2.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
  have rhs : (∏ q ∈ R, weight t q) ≤ (201/200 : ℚ)^R.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod (fun q h => nonneg q (rest h).1) big
  have large := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 201/200)
    (show R.card ≤ 6 - ∑ q ∈ S, cost q by omega))
  rw [← Finset.prod_sdiff (f := weight t) sub, mul_comm]
  exact (mul_le_mul_of_nonneg_left (rhs.trans large) (Finset.prod_nonneg fun q h => nonneg q (sub h))).trans
    (table_product t S (Finset.mem_powerset.mpr small) (by omega))

end OMA.E1052.Eight

open Finset OMA.E1052.Eight in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2.H1 := by
  intro a R ha prime no257 E budget
  have hit (t : Fin 4) : ∃ p ∈ missed t, p ∈ R := by
    by_contra! absent
    have ok (p : ℕ) (hp : p ∈ R) : p ∉ unavailable t := by
      intro blocked
      rcases mem_union.mp blocked with base | empty
      · rcases mem_insert.mp base with two | rest
        · exact (prime p hp).2.1 two
        · exact (prime p hp).2.2
            ((by decide : ({3,7,11,17} : Finset ℕ) ⊆ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) rest)
      · exact absent p empty hp
    apply master_contradiction (a:=a) ha
      (fun p hp => ⟨(prime p hp).1,(prime p hp).2.1⟩) no257 E budget (weight t) (threeCap t)
      (fun p hp => weight_bounds t (prime p hp).1 (ok p hp))
      (fun p hp c hc => weight_step t (prime p hp).1 (ok p hp) (ok c hc)) _ _ (abundance_lt t)
    · exact (by decide +kernel : ∀ v : Fin 4, 1 ≤ weight v 3 ∧ 1 ≤ weight v 7 ∧
        1 ≤ weight v 31 ∧ 1 ≤ weight v 127) t
    · intro T subset roots cost
      exact three_bound t (fun q hq => ⟨(prime q (subset hq)).1, ok q (subset hq), roots q hq⟩) cost
  exact ⟨by simpa [missed] using hit 0, by simpa [missed] using hit 1,
    by simpa [missed] using hit 2, by simpa [missed] using hit 3⟩

