import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! In the unitary-perfect branch where 11 is the sole repeated odd prime,
the count of simple prime factors is at most the binary exponent plus one.
For binary exponent at least 16 a finite abundancy argument forces 241
and 967. The source of seven is either 223, or 307 with 613 present as well.
We split according to whether 241 and 967 share their incoming simple prime.
When they do, there are three potential values below 164065087. When their
sources are distinct, each has at most two candidates below its own cutoff.

The 47-prime sieve and the disjoint-path estimates come from @AlfredMelson's
PR 42452, building on @CBaquero's note 195682. @labachevskij's note 217027
proposed 241 and 967 by numerical calculation. @NonEstSpes had already
proved the presence of those factors in note 224857. @jakubkrcmar's notes
202150 and 202776 gave earlier individual source bounds. The new source
tables use occupied factors, closure of the simple support, and exclusion
of square divisors. Each row is checked by the kernel. -/

namespace ElevenDonorBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem telescope (t : ℚ) (ht : 5 < t) (F : ℕ → ℚ) (h0 : ∀ j, 0 ≤ F j)
    (hF : ∀ j, F j ≤ (t*11^j)/(t*11^j-4)) (k : ℕ) :
    ∏ j ∈ Finset.range k, F j ≤ t/(t-5) := by
  have hgt (j : ℕ) : 5 < t*11^j := by
    have hpow : (1:ℚ) ≤ 11^j := one_le_pow₀ (by norm_num)
    calc 5 < t := ht
         _ ≤ t*11^j := le_mul_of_one_le_right (by linarith) hpow
  have bound (n : ℕ) : (∏ j ∈ Finset.range n, F j) * (t*11^n/(t*11^n-5)) ≤ t/(t-5) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let x := t*(11:ℚ)^n
      have hx : 5 < x := hgt n
      have h11 : t*11^(n+1) = 11*x := by dsimp [x]; ring
      have hstep : x/(x-4) * ((11*x)/(11*x-5)) ≤ x/(x-5) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      rw [Finset.prod_range_succ, h11, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => h0 j)) ih
      exact (mul_le_mul_of_nonneg_right (hF n) (div_nonneg (by linarith) (by linarith))).trans hstep
  have hone : 1 ≤ t*11^k/(t*11^k-5) := by
    rw [le_div_iff₀ (by linarith [hgt k])]
    linarith
  exact (le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => h0 j) hone).trans (bound k)

theorem smooth_tail (Q : Finset ℕ) (N J : ℕ) (hN : 5 ≤ N) (hJ : 5 < 11^J)
    (hge : ∀ q ∈ Q, N ≤ q)
    (hsm : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*11^j) :
    ∏ q ∈ Q, ((q:ℚ)+1)/((q:ℚ)-1) ≤
    (((N:ℚ)+1)/((N:ℚ)-3))^J * ((11:ℚ)^J/(11^J-5)) := by
  classical
  have hw : ∀ q : ℕ, ∃ i j : ℕ, q ∈ Q → q+1=2^i*11^j := by
    intro q
    by_cases h : q ∈ Q
    · obtain ⟨i,j,eq⟩ := hsm q h
      exact ⟨i,j,fun _ => eq⟩
    · exact ⟨0,0,fun hm => (h hm).elim⟩
  choose I V hIV using hw
  let F := fun j : ℕ => ∏ q ∈ Q.filter (fun q => V q=j), ((q:ℚ)+1)/((q:ℚ)-1)
  have h0 (j : ℕ) : 0 ≤ F j := by
    apply Finset.prod_nonneg
    intro q hq
    apply B_nonneg
    have := hge q (Finset.mem_filter.mp hq).1
    omega
  have fiber (j a : ℕ) (ha : 4 ≤ a)
      (hqa : ∀ q ∈ Q.filter (fun q => V q=j), a ≤ q) :
      F j ≤ ((a:ℚ)+1)/((a:ℚ)-3) := by
    apply tail_bound _ _ _ rfl ha hqa
    intro q hq r hr hqr
    obtain ⟨hqQ,hqj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrQ,hrj⟩ := Finset.mem_filter.mp hr
    have eq := hIV q hqQ
    have er := hIV r hrQ
    rw [hqj] at eq
    rw [hrj] at er
    have hle : I q < I r := by
      by_contra! h
      have h' := Nat.mul_le_mul_right (11^j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      omega
    have h' := Nat.mul_le_mul_right (11^j) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hle))
    rw [pow_succ] at h'
    nlinarith only [eq, er, h']
  have hhigh (k : ℕ) : F (J+k) ≤ ((11:ℚ)^J*11^k)/((11:ℚ)^J*11^k-4) := by
    have hbig : 5 < (11:ℕ)^(J+k) := lt_of_lt_of_le hJ (Nat.pow_le_pow_right (by decide) (by omega))
    have H := fiber (J+k) (11^(J+k)-1) (by omega) (by
      intro q hq
      obtain ⟨hqQ,hqj⟩ := Finset.mem_filter.mp hq
      have eq := hIV q hqQ
      rw [hqj] at eq
      have hmul : 11^(J+k) ≤ 2^(I q)*11^(J+k) := by
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega)
    rw [Nat.cast_sub (by omega : 1 ≤ (11:ℕ)^(J+k))] at H
    push_cast at H
    rw [← pow_add]
    convert H using 1; ring
  let K := Q.sup V+1
  have hmap : ∀ q ∈ Q, V q ∈ Finset.range (J+K) := by
    intro q hq
    apply Finset.mem_range.mpr
    have := Finset.le_sup (f:=V) hq
    dsimp [K]; omega
  have eq := Finset.prod_fiberwise_of_maps_to hmap (fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1))
  change ∏ j ∈ Finset.range (J+K), F j = _ at eq
  rw [← eq, Finset.prod_range_add]
  have low : ∏ j ∈ Finset.range J, F j ≤ (((N:ℚ)+1)/((N:ℚ)-3))^J := by
    rw [← Finset.card_range J, ← Finset.prod_const]
    simpa using Finset.prod_le_prod (s:=Finset.range J) (fun j _ => h0 j)
      (fun j _ => fiber j N (by omega) (fun q hq => hge q (Finset.mem_filter.mp hq).1))
  have hi := telescope ((11:ℚ)^J) (by exact_mod_cast hJ) (fun k => F (J+k)) (fun k => h0 _) hhigh K
  have hNq : (5:ℚ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul low hi (Finset.prod_nonneg fun k _ => h0 _)
    (pow_nonneg (div_nonneg (by positivity) (by linarith)) _)

theorem source_rules {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (hm4 : m%4=2) (he4 : e%4=2) :
    ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠11 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 5) ∧ (q = 31 → p = 61) ∧ q ≠ 5 ∧ q ≠ 61) ∧ ¬q*q ∣ p+1 := by
  have hns : ∀ {q : ℕ}, q ≠ 11 → q ∉ ({11} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  obtain ⟨s1,s2,s3,s4,_,s6,s7,s8⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have hd5 := five_dvd_two_pow_add_one hm4
  have hd61 : 61 ∣ 1+11^e := (show 61 ∣ 1+11^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) he4)
  have a5 := s2 5 (by decide) (by decide) (by decide) hd5
  have a61 := s7 61 (by decide) (by decide) (by decide) hd61
  intro p hp q hq hq2 hq11 hd
  refine ⟨s1 q hq hq2 (hns hq11) p hp hd, ?_, s6 q hq hq2 (hns hq11) p hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact s3 _ hq hq2 (hns hq11) p hp 5 a5 hd (by decide)
  · rintro rfl; exact s3 _ hq hq2 (hns hq11) p hp 61 a61 hd (by decide)
  · rintro rfl; exact s4 5 hq hq2 (hns hq11) hd5 p hp hd
  · rintro rfl; exact s8 61 hq hq2 (hns hq11) hd61 p hp hd

theorem balance_q {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) :
    (1 + 1 / (2 : ℚ) ^ m) * (1+1/(11:ℚ)^e) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * (1+11^e) * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 11^e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linear_combination hcast


theorem upper_tail {P : Finset ℕ} {X : List ℕ} {N J : ℕ} (hN5 : 5 ≤ N) (hJ : 5 < 11^J)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hcl : ∀ p ∈ P, p < N → p ∈ X) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p:ℚ)) ≤
    (((N : ℚ)+1) / ((N:ℚ)-1)) ^ X.length * ((((N:ℚ)+1)/((N:ℚ)-3))^J * ((11:ℚ)^J/(11^J-5))) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({11} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({11} : Finset ℕ) → c ≠ 11 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 11 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    exact hcX
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ X.length := by
    refine (Finset.card_le_card_of_injOn g (t := X.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)

  have hsmooth := smooth_tail (R.filter (fun q => ¬ g q ≠ 1)) N J hN5 hJ
    (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp hq).1))
    (fun q hq => two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc hc2 hd)))
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul (hprodA.trans (pow_le_pow_right₀ hBN1 hcardA)) hsmooth
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
    (pow_nonneg (zero_le_one.trans hBN1) _)


theorem reduced_prefix {P : Finset ℕ} (U : List ℕ) (M L : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠11 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 5) ∧ (q = 31 → p = 61) ∧ q ≠ 5 ∧ q ≠ 61) ∧ ¬q*q ∣ p+1)
    (tiny : 3∈U ∧ 5∈U)
    (mult : ∀ r∈2::11::U, r∣M)
    (table : ∀ k : ℕ, k<L → ∃ q : ℕ, let p := 6*k+1; (1 < q ∧ q < p ∧ q ∣ p) ∨ (q=0 ∧ (p ≤ 2 ∨ p = 11 ∨ p = 13 ∨ p ∈ U)) ∨
      (1 < q ∧ q < p ∧ q ∣ p+1 ∧ Nat.gcd q M=1) ∨
      (q∈([3,5,7,31,43,61,127]:List ℕ) ∧ q∣p+1 ∧
        (¬((q = 3 → p = 5) ∧ (q = 31 → p = 61) ∧ q ≠ 5 ∧ q ≠ 61) ∨ q*q ∣ p+1))) :
    ∀ p∈P, p/6<L → p∈U := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hN
    obtain ⟨hpp,hp2⟩ := hP p hp
    have oddp : ¬2∣p := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hd).symm
    by_cases hd3 : 3∣p
    · have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hd3
      exact e ▸ tiny.1
    by_cases hd3next : 3∣p+1
    · have e := (rules p hp 3 (by decide) (by decide) (by decide) hd3next).2.1.1 rfl
      exact e ▸ tiny.2
    have hres : 6*(p/6)+1=p := by
      have hh := Nat.mod_add_div p 6
      have hb := Nat.mod_lt p (by decide : 0<6)
      interval_cases h : p%6
      · exact (oddp ⟨3*(p/6),by omega⟩).elim
      · omega
      · exact (oddp ⟨3*(p/6)+1,by omega⟩).elim
      · exact (hd3 ⟨2*(p/6)+1,by omega⟩).elim
      · exact (oddp ⟨3*(p/6)+2,by omega⟩).elim
      · exact (hd3next ⟨2*(p/6)+2,by omega⟩).elim
    obtain ⟨q,row⟩ := table (p/6) hN
    rw [hres] at row
    rcases row with ⟨hlo,hhi,hd⟩ | ⟨_,hlow | rfl | rfl | hin⟩ | ⟨hq,hlt,hd,rough⟩ | ⟨hq,hd,hfail⟩
    · rcases (Nat.dvd_prime hpp).mp hd with he | he <;> omega
    · have := hpp.two_le; omega
    · exact (no11 hp).elim
    · exact (no13 hp).elim
    · exact hin
    · let r := q.minFac
      have hqr : r∣q := Nat.minFac_dvd _
      have hrp : r.Prime := Nat.minFac_prime (by omega)
      have hnot : r ∉ (2::11::U) := by
        intro hr
        have hd1 := Nat.dvd_gcd hqr (mult r hr)
        rw [rough] at hd1
        exact hrp.ne_one (Nat.dvd_one.mp hd1)
      have hr2 : r≠2 := fun eq => hnot (eq ▸ List.mem_cons_self)
      have hr11 : r≠11 := fun eq => hnot (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hrP := (rules p hp r hrp hr2 hr11 (hqr.trans hd)).1
      have hrlt : r<p := (Nat.minFac_le (by omega)).trans_lt hlt
      exact (hnot (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih r hrlt hrP (by omega))))).elim
    · have minor : ∀ r∈([3,5,7,31,43,61,127]:List ℕ), r.Prime ∧ r≠2 ∧ r≠11 := by decide
      obtain ⟨hpr,h2,h11⟩ := minor _ hq
      obtain ⟨_,allowed,hsq⟩ := rules p hp _ hpr h2 h11 hd
      rcases hfail with h | h
      · exact (h allowed).elim
      · exact (hsq h).elim

theorem check_block (T : ℕ → ℕ → Prop) [DecidableRel T] (W : List ℕ) (start p : ℕ)
    (ck : (W.zipIdx start).all (fun t => decide (T t.2 t.1)) = true)
    (lo : start ≤ p) (hi : p < start+W.length) : ∃ q, T p q := by
  have hp : p-start < (W.zipIdx start).length := by rw [List.length_zipIdx]; omega
  have row := List.all_eq_true.mp ck _ (List.getElem_mem (l:=W.zipIdx start) (n:=p-start) hp)
  rw [List.getElem_zipIdx] at row
  simp only [decide_eq_true_eq, Nat.add_sub_of_le lo] at row
  exact ⟨_,row⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem global_candidates {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠11 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 5) ∧ (q = 31 → p = 61) ∧ q ≠ 5 ∧ q ≠ 61) ∧ ¬q*q ∣ p+1) :
    ∀ p∈P, p<43999 → p∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) := by
  let U : List ℕ := [3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461]
  let M : ℕ := 161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770
  let T := fun k q : ℕ => let p := 6*k+1; (1 < q ∧ q < p ∧ q ∣ p) ∨ (q=0 ∧ (p ≤ 2 ∨ p = 11 ∨ p = 13 ∨ p ∈ U)) ∨
      (1 < q ∧ q < p ∧ q ∣ p+1 ∧ Nat.gcd q M=1) ∨
      (q∈([3,5,7,31,43,61,127]:List ℕ) ∧ q∣p+1 ∧
        (¬((q = 3 → p = 5) ∧ (q = 31 → p = 61) ∧ q ≠ 5 ∧ q ≠ 61) ∨ q*q ∣ p+1))
  let _ : DecidableRel T := fun k q => by dsimp [T]; infer_instance
  have cert : ∀ k : ℕ, k<7334 → ∃ q, T k q := by
    intro k hk
    by_cases h3667 : k<3667
    ·
      by_cases h1833 : k<1833
      ·
        by_cases h916 : k<916
        ·
          by_cases h458 : k<458
          ·
            by_cases h229 : k<229
            ·
              exact check_block T [0, 0, 0, 5, 5, 0, 19, 0, 7, 5, 0, 17, 37, 5, 5, 7, 7, 13, 5, 5, 11, 0, 7, 5, 5, 19, 79, 41, 13, 5, 13, 11, 97, 5, 5, 53, 7, 0, 5, 5, 0, 13, 11, 7, 5, 17, 139, 71, 17, 5, 7, 0, 157, 11, 5, 83, 13, 7, 5, 5, 19, 23, 17, 5, 5, 17, 199, 13, 5, 5, 211, 7, 31, 5, 5, 11, 229, 29, 7, 5, 13, 61, 17, 5, 5, 7, 11, 131, 23, 5, 271, 137, 7, 13, 5, 13, 17, 11, 19, 5, 0, 19, 0, 5, 5, 79, 7, 23, 11, 5, 331, 23, 337, 7, 5, 173, 17, 19, 5, 5, 7, 13, 367, 5, 5, 47, 379, 7, 5, 5, 11, 197, 13, 17, 5, 29, 19, 103, 5, 5, 29, 7, 61, 5, 5, 13, 439, 13, 7, 5, 17, 227, 11, 5, 5, 7, 67, 23, 13, 5, 31, 0, 7, 11, 5, 31, 499, 17, 5, 5, 73, 13, 47, 5, 5, 263, 7, 19, 5, 5, 23, 17, 547, 7, 5, 11, 13, 281, 5, 5, 7, 31, 577, 19, 5, 293, 11, 7, 29, 5, 0, 17, 607, 23, 5, 0, 619, 11, 5, 5, 13, 7, 19, 5, 5, 17, 59, 163, 7, 5, 661, 83, 31, 13, 5, 7, 23, 29, 37] 0 k (by decide +kernel) (by omega) (by change k<229; omega)
            ·
              exact check_block T [5, 691, 19, 7, 5, 5, 17, 13, 89, 5, 5, 11, 181, 727, 5, 5, 23, 7, 53, 5, 5, 19, 11, 17, 7, 5, 383, 29, 193, 5, 5, 7, 7, 11, 5, 5, 37, 17, 7, 5, 5, 811, 37, 23, 11, 5, 13, 829, 13, 5, 5, 41, 7, 0, 5, 5, 29, 17, 431, 7, 5, 13, 19, 877, 5, 5, 7, 0, 0, 5, 5, 17, 13, 7, 17, 5, 229, 11, 19, 43, 5, 7, 467, 937, 5, 5, 31, 7, 11, 23, 5, 17, 41, 0, 7, 5, 61, 19, 13, 11, 5, 7, 71, 997, 5, 5, 503, 1009, 7, 5, 5, 13, 23, 13, 29, 5, 19, 31, 521, 5, 5, 11, 7, 151, 13, 5, 13, 1069, 67, 7, 5, 23, 11, 41, 5, 5, 7, 13, 19, 47, 5, 101, 17, 7, 5, 5, 563, 37, 31, 5, 5, 163, 13, 31, 11, 5, 17, 7, 23, 17, 5, 1171, 587, 13, 7, 5, 593, 29, 149, 5, 5, 7, 29, 19, 41, 5, 11, 23, 7, 31, 5, 23, 617, 1237, 37, 5, 47, 11, 313, 13, 5, 13, 7, 17, 5, 5, 29, 1279, 11, 7, 5, 29, 13, 1297, 23, 5, 7, 17, 43, 11, 5, 19, 331, 7, 5, 5, 167, 13, 61, 5, 5, 37, 677, 23, 5, 5, 683, 7, 13] 229 k (by decide +kernel) (by omega) (by change k<458; omega)
          ·
            by_cases h687 : k<687
            ·
              exact check_block T [5, 5, 11, 173, 47, 7, 5, 349, 1399, 701, 53, 5, 7, 11, 13, 17, 5, 23, 1429, 7, 19, 5, 43, 19, 11, 13, 5, 41, 1459, 37, 29, 5, 17, 7, 211, 11, 5, 743, 13, 19, 7, 5, 19, 31, 23, 5, 5, 7, 7, 17, 5, 5, 1531, 13, 7, 5, 5, 11, 19, 29, 5, 5, 0, 53, 13, 43, 5, 23, 7, 113, 5, 5, 37, 797, 31, 7, 5, 13, 1609, 11, 5, 5, 7, 17, 1627, 5, 5, 409, 29, 7, 11, 5, 13, 827, 1657, 5, 5, 7, 47, 19, 17, 5, 41, 7, 0, 31, 5, 53, 43, 41, 7, 5, 11, 23, 17, 19, 5, 7, 13, 433, 5, 5, 59, 11, 7, 5, 5, 439, 1759, 13, 5, 5, 23, 887, 11, 5, 5, 19, 7, 0, 37, 5, 13, 41, 13, 7, 5, 227, 17, 911, 41, 5, 7, 19, 167, 13, 5, 13, 43, 7, 5, 5, 61, 233, 1867, 5, 5, 11, 13, 53, 5, 5, 19, 7, 271, 29, 5, 37, 11, 239, 7, 5, 23, 13, 41, 17, 5, 7, 277, 11, 5, 5, 47, 977, 7, 5, 5, 983, 31, 17, 11, 5, 17, 31, 29, 23, 5, 13, 7, 13, 19, 5, 2011, 19, 37, 7, 5, 1013, 2029, 17, 13, 5, 7, 61, 23, 5, 5, 257, 23] 458 k (by decide +kernel) (by omega) (by change k<687; omega)
            ·
              exact check_block T [7, 5, 5, 41, 11, 31, 5, 5, 43, 2089, 47, 59, 5, 191, 7, 11, 5, 5, 23, 19, 1061, 7, 5, 2131, 17, 2137, 11, 5, 7, 0, 13, 31, 5, 29, 541, 7, 5, 5, 19, 2179, 1091, 17, 5, 13, 41, 23, 53, 5, 11, 7, 79, 43, 5, 2221, 139, 61, 7, 5, 17, 11, 19, 67, 5, 7, 7, 37, 5, 5, 23, 13, 7, 5, 5, 2281, 571, 17, 19, 5, 41, 19, 1151, 11, 5, 2311, 7, 41, 5, 5, 1163, 17, 53, 7, 5, 31, 43, 13, 37, 5, 7, 53, 1181, 5, 5, 11, 47, 7, 5, 5, 13, 17, 13, 5, 5, 7, 11, 29, 61, 5, 151, 7, 29, 13, 5, 13, 31, 11, 7, 5, 67, 59, 0, 5, 5, 7, 13, 2467, 11, 5, 619, 37, 7, 5, 5, 17, 29, 227, 5, 5, 179, 29, 157, 47, 5, 71, 7, 31, 5, 5, 11, 2539, 13, 7, 5, 2551, 1277, 2557, 5, 5, 7, 11, 37, 19, 5, 13, 17, 7, 5, 5, 29, 23, 11, 5, 5, 23, 1307, 2617, 13, 5, 59, 7, 19, 11, 5, 19, 17, 67, 7, 5, 47, 13, 0, 73, 5, 7, 191, 53, 23, 5, 41, 19, 7, 17, 5, 11, 13, 2707, 5, 5, 97, 2719, 1361, 5, 5, 43, 7, 13, 5, 5, 17] 687 k (by decide +kernel) (by omega) (by change k<916; omega)
        ·
          by_cases h1374 : k<1374
          ·
            by_cases h1145 : k<1145
            ·
              exact check_block T [23, 0, 7, 5, 251, 691, 11, 29, 5, 7, 397, 13, 5, 5, 2791, 37, 7, 11, 5, 31, 41, 19, 13, 5, 13, 353, 257, 5, 5, 53, 7, 7, 5, 5, 2851, 13, 29, 7, 5, 11, 19, 359, 5, 5, 7, 73, 23, 5, 5, 181, 11, 7, 37, 5, 41, 31, 19, 5, 5, 19, 29, 11, 5, 5, 17, 7, 71, 17, 5, 23, 61, 1481, 7, 5, 13, 19, 13, 59, 5, 7, 43, 31, 53, 5, 17, 751, 7, 13, 5, 37, 3019, 1511, 23, 5, 11, 37, 3037, 5, 5, 1523, 7, 17, 41, 5, 3061, 11, 3067, 7, 5, 769, 47, 23, 31, 5, 7, 23, 11, 5, 5, 1553, 3109, 7, 5, 5, 79, 71, 13, 11, 5, 7, 73, 61, 19, 5, 23, 7, 59, 71, 5, 13, 3169, 13, 7, 5, 3181, 199, 3187, 5, 5, 7, 457, 19, 13, 5, 13, 1607, 7, 47, 5, 1613, 11, 23, 5, 5, 463, 13, 43, 67, 5, 17, 7, 11, 5, 5, 31, 1637, 29, 7, 5, 31, 13, 29, 11, 5, 7, 59, 17, 5, 5, 19, 3319, 7, 61, 5, 3331, 59, 47, 5, 5, 239, 37, 419, 5, 5, 11, 7, 13, 23, 5, 43, 29, 19, 7, 5, 3391, 11, 79, 13, 5, 7, 17, 853, 5, 5, 311, 41, 7, 19, 5] 916 k (by decide +kernel) (by omega) (by change k<1145; omega)
            ·
              exact check_block T [859, 13, 1721, 83, 5, 67, 157, 31, 11, 5, 29, 7, 53, 5, 5, 59, 13, 19, 7, 5, 19, 3499, 47, 43, 5, 7, 251, 13, 5, 5, 11, 3529, 7, 5, 5, 73, 19, 41, 31, 5, 13, 11, 17, 5, 5, 37, 7, 23, 5, 5, 71, 37, 11, 7, 5, 19, 17, 3607, 5, 5, 7, 47, 1811, 11, 5, 53, 13, 7, 29, 5, 23, 41, 67, 5, 5, 523, 17, 19, 41, 5, 919, 7, 37, 5, 5, 11, 83, 3697, 7, 5, 17, 3709, 13, 17, 5, 7, 11, 29, 5, 5, 31, 3739, 7, 5, 5, 13, 1877, 11, 73, 5, 17, 3769, 19, 5, 5, 19, 7, 541, 11, 5, 13, 71, 1901, 7, 5, 37, 29, 17, 5, 5, 7, 13, 79, 5, 5, 23, 31, 7, 5, 5, 11, 17, 1931, 59, 5, 7, 61, 3877, 5, 5, 19, 7, 43, 5, 5, 29, 37, 13, 7, 5, 41, 17, 11, 47, 5, 7, 281, 31, 5, 5, 13, 53, 7, 11, 5, 89, 991, 3967, 17, 5, 71, 73, 181, 13, 5, 23, 7, 571, 19, 5, 2003, 19, 71, 7, 5, 11, 13, 4027, 5, 5, 7, 41, 59, 5, 5, 4051, 11, 7, 23, 5, 47, 79, 17, 29, 5, 53, 1021, 11, 5, 5, 0, 7, 13, 5, 5, 4111, 19, 23, 7] 1145 k (by decide +kernel) (by omega) (by change k<1374; omega)
          ·
            by_cases h1603 : k<1603
            ·
              exact check_block T [5, 37, 23, 1033, 5, 5, 7, 37, 13, 43, 5, 1039, 4159, 7, 5, 5, 19, 17, 4177, 13, 5, 11, 59, 83, 5, 5, 31, 7, 47, 5, 5, 17, 11, 2111, 7, 5, 4231, 29, 37, 61, 5, 7, 29, 11, 67, 5, 4261, 13, 7, 5, 5, 17, 43, 2141, 11, 5, 0, 31, 13, 5, 5, 79, 7, 7, 5, 5, 29, 23, 17, 7, 5, 13, 4339, 19, 5, 5, 7, 311, 4357, 5, 5, 37, 17, 7, 13, 5, 13, 11, 31, 5, 5, 59, 19, 31, 23, 5, 401, 7, 11, 5, 5, 53, 17, 277, 7, 5, 83, 101, 4447, 11, 5, 7, 37, 23, 5, 5, 17, 23, 7, 17, 5, 2243, 47, 13, 89, 5, 643, 563, 4507, 29, 5, 11, 7, 17, 5, 5, 13, 2267, 43, 7, 5, 2273, 11, 569, 5, 5, 7, 163, 4567, 13, 5, 13, 19, 7, 53, 5, 4591, 2297, 29, 5, 5, 61, 13, 23, 11, 5, 4621, 7, 19, 47, 5, 73, 4639, 211, 7, 5, 71, 41, 67, 5, 5, 7, 23, 73, 5, 5, 11, 17, 7, 83, 5, 587, 37, 2351, 97, 5, 673, 11, 53, 5, 5, 13, 7, 13, 17, 5, 19, 53, 11, 7, 5, 29, 31, 89, 13, 5, 7, 31, 41, 11, 5, 17, 61, 7, 43, 5, 4801, 13, 19] 1374 k (by decide +kernel) (by omega) (by change k<1603; omega)
            ·
              exact check_block T [5, 5, 0, 23, 2411, 5, 5, 4831, 7, 17, 5, 5, 11, 13, 31, 7, 5, 4861, 71, 31, 5, 5, 7, 11, 13, 5, 5, 67, 2447, 7, 41, 5, 0, 4909, 11, 5, 5, 13, 43, 59, 5, 5, 617, 7, 353, 11, 5, 4951, 2477, 23, 7, 5, 13, 19, 61, 5, 5, 7, 89, 4987, 17, 5, 97, 13, 7, 5, 5, 11, 37, 79, 5, 5, 19, 89, 29, 5, 5, 17, 7, 7, 5, 5, 79, 67, 53, 7, 5, 461, 73, 11, 5, 5, 7, 727, 17, 23, 5, 101, 59, 7, 11, 5, 13, 29, 13, 37, 5, 31, 17, 467, 19, 5, 41, 7, 23, 13, 5, 13, 23, 5167, 7, 5, 11, 5179, 43, 5, 5, 7, 13, 19, 5, 5, 29, 11, 7, 5, 5, 53, 31, 5227, 5, 5, 37, 13, 11, 17, 5, 59, 7, 751, 67, 5, 2633, 41, 13, 7, 5, 59, 1321, 97, 71, 5, 7, 757, 23, 103, 5, 13, 2657, 7, 5, 5, 2663, 73, 31, 47, 5, 11, 167, 17, 13, 5, 13, 7, 383, 5, 5, 23, 11, 19, 7, 5, 2693, 13, 41, 5, 5, 7, 101, 11, 31, 5, 677, 5419, 7, 19, 5, 5431, 13, 83, 11, 5, 389, 17, 29, 5, 5, 67, 7, 13, 5, 5, 47, 5479, 19, 7, 5, 79, 41, 23] 1603 k (by decide +kernel) (by omega) (by change k<1833; omega)
      ·
        by_cases h2750 : k<2750
        ·
          by_cases h2291 : k<2291
          ·
            by_cases h2062 : k<2062
            ·
              exact check_block T [17, 5, 7, 23, 73, 41, 5, 61, 1381, 7, 5, 5, 173, 11, 17, 13, 5, 17, 29, 5557, 5, 5, 23, 7, 11, 5, 5, 5581, 13, 37, 7, 5, 19, 509, 17, 11, 5, 7, 103, 47, 5, 5, 29, 13, 7, 59, 5, 29, 17, 23, 5, 5, 101, 5659, 13, 5, 5, 11, 7, 811, 37, 5, 83, 31, 1423, 7, 5, 13, 11, 101, 19, 5, 7, 19, 2861, 107, 5, 73, 47, 7, 13, 5, 13, 5749, 719, 17, 5, 41, 131, 19, 11, 5, 19, 7, 31, 23, 5, 37, 2897, 17, 7, 5, 17, 37, 59, 29, 5, 7, 19, 43, 89, 5, 11, 5839, 7, 5, 5, 5851, 23, 13, 5, 5, 419, 11, 367, 31, 5, 19, 7, 61, 5, 5, 13, 47, 11, 7, 5, 23, 2957, 61, 5, 5, 7, 71, 1483, 11, 5, 109, 743, 7, 73, 5, 43, 17, 271, 79, 5, 853, 13, 139, 5, 5, 41, 7, 23, 19, 5, 11, 19, 41, 7, 5, 53, 13, 3011, 5, 5, 7, 11, 6037, 47, 5, 107, 23, 7, 5, 5, 17, 67, 11, 61, 5, 29, 6079, 3041, 43, 5, 13, 7, 89, 11, 5, 71, 19, 17, 7, 5, 6121, 37, 557, 13, 5, 7, 877, 71, 5, 5, 6151, 31, 7, 97, 5, 11, 13, 1543, 53, 5, 47, 83] 1833 k (by decide +kernel) (by omega) (by change k<2062; omega)
            ·
              exact check_block T [23, 5, 5, 1549, 7, 79, 5, 5, 6211, 17, 6217, 7, 5, 283, 6229, 11, 37, 5, 7, 0, 13, 29, 5, 17, 569, 7, 11, 5, 6271, 3137, 6277, 19, 5, 13, 19, 13, 5, 5, 6301, 7, 17, 5, 5, 17, 71, 47, 7, 5, 11, 53, 19, 31, 5, 7, 907, 397, 71, 5, 6361, 11, 7, 5, 5, 41, 6379, 3191, 113, 5, 83, 19, 11, 5, 5, 23, 7, 229, 5, 5, 6421, 29, 6427, 7, 5, 61, 79, 13, 5, 5, 7, 461, 37, 5, 5, 67, 17, 7, 23, 5, 13, 1621, 13, 5, 5, 11, 41, 3251, 5, 5, 29, 7, 7, 13, 5, 31, 11, 23, 7, 5, 103, 23, 6547, 5, 5, 7, 13, 11, 19, 5, 17, 19, 7, 5, 5, 37, 599, 103, 11, 5, 43, 47, 73, 5, 5, 101, 7, 17, 5, 5, 89, 31, 13, 7, 5, 3323, 61, 53, 5, 5, 7, 7, 67, 5, 5, 13, 19, 7, 29, 5, 6691, 11, 59, 5, 5, 479, 6709, 31, 13, 5, 13, 7, 11, 43, 5, 19, 23, 97, 7, 5, 23, 13, 29, 11, 5, 7, 0, 29, 17, 5, 71, 53, 7, 37, 5, 1699, 13, 61, 31, 5, 53, 3407, 17, 23, 5, 11, 7, 13, 5, 5, 6841, 29, 41, 7, 5, 857, 11, 47, 5, 5, 7] 2062 k (by decide +kernel) (by omega) (by change k<2291; omega)
          ·
            by_cases h2520 : k<2520
            ·
              exact check_block T [59, 17, 5, 5, 47, 23, 7, 5, 5, 37, 863, 19, 13, 5, 13, 101, 109, 11, 5, 83, 7, 991, 5, 5, 29, 13, 79, 7, 5, 6961, 19, 6967, 53, 5, 7, 17, 3491, 61, 5, 11, 71, 7, 5, 5, 31, 107, 37, 5, 5, 19, 11, 13, 17, 5, 1759, 7, 503, 73, 5, 59, 3527, 11, 7, 5, 13, 67, 13, 5, 5, 7, 31, 19, 11, 5, 23, 31, 7, 13, 5, 13, 41, 43, 29, 5, 509, 53, 17, 19, 5, 37, 7, 1021, 79, 5, 11, 103, 3581, 7, 5, 71, 17, 31, 83, 5, 7, 11, 19, 5, 5, 19, 1801, 7, 5, 5, 41, 7219, 11, 5, 5, 1033, 17, 41, 5, 5, 43, 7, 7, 11, 5, 13, 73, 13, 7, 5, 17, 29, 331, 17, 5, 7, 29, 7297, 13, 5, 19, 47, 7, 5, 5, 11, 97, 17, 107, 5, 17, 13, 3671, 37, 5, 61, 7, 1051, 41, 5, 29, 7369, 23, 7, 5, 29, 13, 11, 5, 5, 7, 7, 113, 59, 5, 7411, 337, 7, 11, 5, 47, 83, 89, 5, 5, 23, 1861, 53, 47, 5, 13, 7, 13, 5, 5, 67, 37, 19, 7, 5, 11, 17, 1873, 13, 5, 7, 43, 7507, 23, 5, 1879, 11, 7, 101, 5, 17, 13, 7537, 17, 5, 7, 31, 11, 29, 5] 2291 k (by decide +kernel) (by omega) (by change k<2520; omega)
            ·
              exact check_block T [7561, 7, 37, 5, 5, 109, 23, 59, 7, 5, 17, 3797, 71, 5, 5, 7, 1087, 13, 97, 5, 7621, 79, 7, 5, 5, 23, 7639, 17, 5, 5, 11, 89, 13, 5, 5, 3833, 7, 67, 5, 5, 7681, 11, 7687, 7, 5, 13, 89, 73, 19, 5, 7, 19, 11, 5, 5, 3863, 13, 7, 31, 5, 113, 17, 61, 11, 5, 277, 59, 19, 53, 5, 19, 7, 103, 5, 5, 23, 37, 487, 7, 5, 29, 1951, 13, 5, 5, 7, 19, 3911, 5, 5, 41, 3917, 7, 5, 5, 13, 11, 41, 23, 5, 79, 983, 7867, 5, 5, 19, 7, 11, 13, 5, 43, 3947, 17, 7, 5, 97, 719, 23, 11, 5, 7, 13, 83, 5, 5, 59, 17, 7, 5, 5, 7951, 41, 73, 5, 5, 89, 13, 107, 41, 5, 11, 7, 7, 19, 5, 1999, 17, 13, 7, 5, 37, 11, 8017, 43, 5, 7, 31, 251, 5, 5, 13, 2011, 7, 17, 5, 19, 71, 23, 127, 5, 1153, 67, 29, 11, 5, 103, 7, 17, 5, 5, 17, 19, 31, 7, 5, 2029, 13, 37, 5, 5, 7, 7, 79, 73, 5, 11, 43, 7, 47, 5, 19, 29, 8167, 5, 5, 83, 11, 4091, 5, 5, 0, 7, 13, 23, 5, 373, 8209, 11, 7, 5, 41, 257, 19, 109, 5, 7, 107, 53, 11, 5] 2520 k (by decide +kernel) (by omega) (by change k<2750; omega)
        ·
          by_cases h3208 : k<3208
          ·
            by_cases h2979 : k<2979
            ·
              exact check_block T [29, 17, 7, 5, 5, 61, 23, 71, 13, 5, 7, 19, 8287, 59, 5, 47, 7, 593, 17, 5, 11, 13, 8317, 7, 5, 23, 8329, 19, 79, 5, 7, 11, 17, 5, 5, 17, 73, 7, 5, 5, 761, 53, 11, 5, 5, 31, 19, 13, 103, 5, 53, 7, 17, 11, 5, 263, 113, 4211, 7, 5, 13, 101, 47, 5, 5, 7, 61, 2113, 37, 5, 8461, 23, 7, 13, 5, 11, 31, 4241, 71, 5, 1213, 31, 29, 89, 5, 4253, 7, 29, 5, 5, 8521, 2131, 8527, 7, 5, 43, 8539, 11, 23, 5, 7, 13, 109, 17, 5, 37, 19, 7, 11, 5, 131, 29, 13, 41, 5, 0, 29, 17, 5, 5, 17, 7, 19, 5, 5, 13, 8629, 61, 7, 5, 11, 59, 8647, 5, 5, 7, 1237, 17, 13, 5, 13, 11, 7, 5, 5, 29, 8689, 41, 5, 5, 113, 13, 11, 5, 5, 2179, 7, 7, 5, 5, 19, 397, 101, 7, 5, 4373, 13, 23, 5, 5, 7, 17, 89, 5, 5, 1097, 97, 7, 5, 5, 59, 43, 73, 5, 5, 11, 79, 2203, 17, 5, 13, 7, 127, 5, 5, 41, 11, 4421, 7, 5, 31, 19, 17, 13, 5, 7, 7, 11, 5, 5, 83, 109, 7, 23, 5, 139, 13, 19, 11, 5, 71, 4457, 17, 5, 5, 4463, 7, 29, 107] 2750 k (by decide +kernel) (by omega) (by change k<2979; omega)
            ·
              exact check_block T [5, 8941, 31, 29, 7, 5, 2239, 19, 4481, 5, 5, 7, 131, 13, 5, 5, 4493, 89, 7, 5, 5, 47, 11, 9007, 37, 5, 13, 17, 13, 5, 5, 821, 7, 11, 101, 5, 79, 9049, 43, 7, 5, 13, 103, 9067, 11, 5, 7, 67, 41, 5, 5, 9091, 13, 7, 5, 5, 29, 9109, 17, 5, 5, 17, 71, 9127, 19, 5, 11, 7, 47, 5, 5, 9151, 23, 9157, 7, 5, 23, 11, 13, 59, 5, 7, 41, 19, 5, 5, 53, 9199, 7, 41, 5, 13, 17, 13, 5, 5, 659, 839, 37, 11, 5, 9241, 7, 1321, 13, 5, 107, 47, 421, 7, 5, 73, 17, 9277, 67, 5, 7, 13, 23, 29, 5, 11, 23, 7, 43, 5, 31, 9319, 103, 17, 5, 31, 11, 71, 5, 5, 4673, 7, 59, 53, 5, 97, 61, 11, 7, 5, 17, 83, 29, 137, 5, 7, 61, 9397, 11, 5, 13, 31, 7, 19, 5, 83, 47, 17, 5, 5, 113, 43, 23, 13, 5, 41, 7, 7, 5, 5, 11, 29, 19, 7, 5, 67, 13, 53, 5, 5, 7, 11, 31, 5, 5, 23, 53, 7, 79, 5, 433, 17, 11, 5, 5, 29, 1193, 61, 71, 5, 29, 7, 13, 11, 5, 17, 41, 107, 7, 5, 19, 127, 109, 31, 5, 7, 7, 13, 5, 5, 0, 9619, 7] 2979 k (by decide +kernel) (by omega) (by change k<3208; omega)
          ·
            by_cases h3437 : k<3437
            ·
              exact check_block T [5, 5, 11, 4817, 23, 13, 5, 101, 23, 97, 5, 5, 139, 7, 1381, 83, 5, 37, 13, 17, 7, 5, 881, 37, 11, 19, 5, 7, 19, 607, 5, 5, 9721, 13, 7, 11, 5, 1217, 9739, 4871, 5, 5, 7, 4877, 13, 131, 5, 19, 7, 349, 113, 5, 31, 17, 23, 7, 5, 11, 41, 13, 5, 5, 7, 19, 29, 41, 5, 43, 11, 7, 13, 5, 13, 23, 47, 5, 5, 23, 9859, 11, 109, 5, 19, 7, 17, 5, 5, 17, 29, 73, 7, 5, 9901, 29, 9907, 5, 5, 7, 83, 41, 23, 5, 9931, 4967, 7, 103, 5, 4973, 101, 13, 43, 5, 11, 47, 31, 127, 5, 71, 7, 23, 19, 5, 13, 11, 13, 7, 5, 5003, 37, 2503, 5, 5, 7, 179, 11, 13, 5, 13, 17, 7, 5, 5, 19, 457, 89, 11, 5, 41, 13, 1259, 5, 5, 17, 7, 131, 17, 5, 61, 19, 89, 7, 5, 73, 113, 67, 37, 5, 7, 47, 23, 5, 5, 17, 317, 7, 53, 5, 19, 11, 5081, 29, 5, 1453, 5087, 10177, 5, 5, 13, 7, 11, 5, 5, 23, 2551, 137, 7, 5, 1277, 107, 19, 11, 5, 7, 97, 59, 5, 5, 31, 103, 7, 5, 5, 31, 13, 10267, 19, 5, 367, 61, 53, 67, 5, 11, 7, 1471, 5, 5, 5153, 53] 3208 k (by decide +kernel) (by omega) (by change k<3437; omega)
            ·
              exact check_block T [41, 7, 5, 10321, 11, 19, 73, 5, 7, 23, 13, 17, 5, 127, 31, 7, 5, 5, 71, 89, 2593, 5, 5, 13, 19, 13, 11, 5, 17, 7, 71, 5, 5, 47, 59, 83, 7, 5, 29, 10429, 31, 41, 5, 7, 373, 17, 5, 5, 11, 13, 7, 5, 5, 43, 5237, 23, 5, 5, 67, 11, 61, 139, 5, 10501, 7, 19, 5, 5, 239, 109, 11, 7, 5, 10531, 23, 13, 107, 5, 7, 17, 47, 11, 5, 59, 37, 7, 5, 5, 13, 71, 13, 5, 5, 59, 5297, 10597, 17, 5, 5303, 7, 19, 13, 5, 11, 83, 53, 7, 5, 89, 10639, 17, 61, 5, 7, 11, 10657, 5, 5, 83, 19, 7, 37, 5, 41, 23, 11, 5, 5, 191, 13, 17, 79, 5, 31, 7, 1531, 11, 5, 19, 43, 13, 7, 5, 23, 17, 977, 5, 5, 7, 29, 5381, 5, 5, 13, 29, 7, 5, 5, 11, 10789, 113, 5, 5, 1543, 17, 101, 13, 5, 97, 7, 23, 5, 5, 10831, 47, 10837, 7, 5, 109, 13, 11, 17, 5, 7, 97, 103, 5, 5, 2719, 23, 7, 11, 5, 23, 13, 19, 5, 5, 17, 10909, 139, 83, 5, 67, 7, 13, 5, 5, 1367, 131, 79, 7, 5, 11, 19, 17, 23, 5, 7, 1567, 13, 47, 5, 79, 11, 7, 31, 5, 2749, 17] 3437 k (by decide +kernel) (by omega) (by change k<3667; omega)
    ·
      by_cases h5500 : k<5500
      ·
        by_cases h4583 : k<4583
        ·
          by_cases h4125 : k<4125
          ·
            by_cases h3896 : k<3896
            ·
              exact check_block T [5501, 13, 5, 19, 5507, 11, 5, 5, 37, 7, 197, 29, 5, 71, 13, 11047, 7, 5, 691, 17, 5531, 5, 5, 7, 7, 19, 5, 5, 23, 67, 7, 5, 5, 149, 53, 97, 17, 5, 11, 37, 13, 19, 5, 113, 7, 37, 5, 5, 5573, 11, 17, 7, 5, 13, 83, 23, 89, 5, 7, 79, 11, 5, 5, 19, 61, 7, 13, 5, 73, 29, 17, 11, 5, 7, 23, 103, 37, 5, 23, 7, 73, 43, 5, 11251, 71, 47, 7, 5, 131, 31, 1409, 5, 5, 7, 13, 11287, 67, 5, 19, 59, 7, 23, 5, 11311, 11, 13, 5, 5, 809, 139, 131, 5, 5, 37, 7, 11, 5, 5, 13, 37, 31, 7, 5, 83, 23, 61, 11, 5, 7, 1627, 89, 13, 5, 151, 2851, 7, 19, 5, 17, 41, 53, 73, 5, 23, 13, 89, 137, 5, 11, 7, 37, 31, 5, 73, 101, 17, 7, 5, 59, 11, 5741, 103, 5, 7, 127, 11497, 109, 5, 523, 17, 7, 5, 5, 41, 19, 11527, 5, 5, 103, 47, 41, 11, 5, 13, 7, 29, 61, 5, 5783, 17, 263, 7, 5, 19, 181, 11587, 13, 5, 7, 1657, 5801, 5, 5, 11, 5807, 7, 17, 5, 5813, 13, 43, 5, 5, 31, 11, 19, 23, 5, 31, 7, 83, 41, 5, 17, 37, 11, 7, 5, 5843] 3667 k (by decide +kernel) (by omega) (by change k<3896; omega)
            ·
              exact check_block T [97, 67, 19, 5, 7, 89, 13, 11, 5, 29, 23, 7, 131, 5, 29, 31, 97, 53, 5, 13, 31, 19, 5, 5, 43, 7, 101, 5, 5, 11, 11779, 137, 7, 5, 13, 103, 47, 5, 5, 7, 11, 2953, 5, 5, 47, 13, 7, 59, 5, 269, 11839, 11, 5, 5, 137, 151, 23, 5, 5, 19, 7, 53, 11, 5, 109, 2971, 11887, 7, 5, 37, 53, 13, 29, 5, 7, 23, 17, 31, 5, 17, 79, 7, 5, 5, 11, 1493, 13, 5, 5, 7, 11959, 47, 5, 5, 89, 7, 17, 13, 5, 13, 19, 29, 7, 5, 1091, 3001, 11, 5, 5, 7, 13, 6011, 5, 5, 53, 41, 7, 11, 5, 19, 12049, 23, 5, 5, 1723, 23, 1097, 101, 5, 3019, 7, 73, 5, 5, 107, 19, 13, 7, 5, 11, 61, 757, 5, 5, 7, 433, 79, 17, 5, 13, 11, 7, 107, 5, 19, 109, 41, 83, 5, 29, 283, 11, 13, 5, 17, 7, 1741, 5, 5, 3049, 31, 23, 7, 5, 12211, 13, 53, 5, 5, 7, 37, 17, 5, 5, 12241, 47, 7, 5, 5, 127, 13, 137, 19, 5, 11, 17, 43, 41, 5, 6143, 7, 13, 67, 5, 73, 11, 151, 7, 5, 3079, 71, 19, 157, 5, 7, 17, 11, 23, 5, 6173, 53, 7, 5, 5, 59, 79, 83, 11, 5] 3896 k (by decide +kernel) (by omega) (by change k<4125; omega)
          ·
            by_cases h4354 : k<4354
            ·
              exact check_block T [53, 19, 41, 17, 5, 12391, 7, 7, 5, 5, 43, 13, 103, 7, 5, 12421, 1553, 29, 5, 5, 7, 0, 149, 5, 5, 37, 13, 7, 5, 5, 107, 11, 1559, 61, 5, 109, 0, 13, 5, 5, 67, 7, 11, 89, 5, 131, 29, 12517, 7, 5, 13, 17, 71, 11, 5, 7, 7, 23, 19, 5, 73, 19, 7, 13, 5, 31, 6287, 12577, 139, 5, 29, 17, 787, 5, 5, 11, 7, 19, 5, 5, 23, 12619, 6311, 7, 5, 17, 11, 127, 17, 5, 7, 41, 3163, 5, 5, 1151, 19, 7, 5, 5, 101, 31, 13, 23, 5, 17, 53, 67, 11, 5, 6353, 7, 227, 59, 5, 13, 3181, 13, 7, 5, 199, 73, 17, 71, 5, 7, 23, 31, 13, 5, 11, 113, 7, 29, 5, 12781, 37, 107, 5, 5, 157, 11, 37, 5, 5, 23, 7, 1831, 5, 5, 113, 12829, 11, 7, 5, 61, 17, 29, 31, 5, 7, 167, 29, 11, 5, 61, 41, 7, 5, 5, 17, 149, 19, 17, 5, 19, 131, 83, 5, 5, 13, 7, 43, 5, 5, 11, 29, 17, 7, 5, 17, 19, 1619, 13, 5, 7, 11, 12967, 5, 5, 811, 101, 7, 5, 5, 1181, 13, 11, 5, 5, 19, 13009, 53, 5, 5, 29, 7, 1861, 11, 5, 29, 89, 6521, 7, 5, 43, 61, 1187, 5] 4125 k (by decide +kernel) (by omega) (by change k<4354; omega)
            ·
              exact check_block T [5, 7, 59, 13, 79, 5, 103, 137, 7, 47, 5, 11, 17, 6551, 5, 5, 13, 79, 37, 19, 5, 6563, 7, 7, 109, 5, 41, 97, 13147, 7, 5, 83, 13159, 11, 113, 5, 7, 941, 19, 43, 5, 19, 13, 7, 11, 5, 17, 3301, 61, 29, 5, 59, 13219, 31, 5, 5, 47, 7, 23, 5, 5, 59, 13249, 17, 7, 5, 11, 41, 13, 5, 5, 7, 7, 101, 163, 5, 19, 11, 7, 67, 5, 13, 43, 79, 31, 5, 173, 3331, 11, 53, 5, 149, 7, 953, 13, 5, 13, 17, 19, 7, 5, 41, 29, 47, 23, 5, 7, 13, 41, 61, 5, 73, 127, 7, 17, 5, 13411, 139, 13417, 5, 5, 11, 107, 23, 97, 5, 13441, 7, 17, 37, 5, 17, 11, 13, 7, 5, 29, 6737, 13477, 5, 5, 7, 53, 11, 137, 5, 13, 113, 7, 41, 5, 31, 19, 6761, 11, 5, 0, 67, 0, 13, 5, 13, 7, 0, 5, 5, 37, 3391, 43, 7, 5, 19, 13, 23, 101, 5, 7, 31, 71, 59, 5, 6803, 17, 7, 73, 5, 53, 11, 13627, 5, 5, 487, 23, 19, 29, 5, 23, 7, 11, 17, 5, 151, 13669, 37, 7, 5, 13681, 311, 31, 11, 5, 7, 19, 67, 5, 5, 17, 6857, 7, 23, 5, 97, 13729, 29, 13, 5, 13, 859, 19] 4354 k (by decide +kernel) (by omega) (by change k<4583; omega)
        ·
          by_cases h5041 : k<5041
          ·
            by_cases h4812 : k<4812
            ·
              exact check_block T [107, 5, 11, 7, 17, 5, 5, 47, 13, 59, 7, 5, 79, 11, 431, 47, 5, 7, 19, 53, 71, 5, 157, 29, 7, 43, 5, 139, 73, 101, 89, 5, 23, 1259, 13, 11, 5, 19, 7, 7, 5, 5, 3469, 41, 631, 7, 5, 13, 37, 13, 5, 5, 7, 1987, 37, 17, 5, 11, 59, 7, 13, 5, 47, 61, 6971, 167, 5, 1993, 11, 103, 5, 5, 17, 7, 499, 19, 5, 31, 19, 11, 7, 5, 23, 13999, 41, 37, 5, 7, 7, 17, 11, 5, 7013, 14029, 7, 5, 5, 19, 3511, 13, 5, 5, 251, 31, 79, 23, 5, 107, 7, 47, 29, 5, 11, 19, 13, 7, 5, 59, 67, 89, 5, 5, 7, 11, 61, 13, 5, 59, 23, 7, 5, 5, 19, 14149, 11, 5, 5, 127, 13, 29, 17, 5, 443, 7, 113, 11, 5, 101, 47, 14197, 7, 5, 7103, 157, 43, 5, 5, 7, 0, 37, 149, 5, 71, 29, 7, 31, 5, 11, 29, 53, 19, 5, 103, 19, 17, 5, 5, 13, 7, 13, 5, 5, 1787, 79, 7151, 7, 5, 1301, 17, 11, 13, 5, 7, 23, 0, 5, 5, 23, 163, 7, 11, 5, 37, 13, 167, 5, 5, 41, 17, 1307, 5, 5, 7193, 7, 107, 5, 5, 83, 13, 14407, 7, 5, 11, 14419, 7211, 17, 5, 7, 1031] 4583 k (by decide +kernel) (by omega) (by change k<4812; omega)
            ·
              exact check_block T [13, 5, 5, 167, 11, 7, 5, 5, 14461, 113, 17, 43, 5, 13, 23, 11, 59, 5, 73, 7, 79, 47, 5, 67, 1319, 907, 7, 5, 113, 31, 17, 5, 5, 7, 31, 127, 19, 5, 14551, 13, 7, 37, 5, 7283, 17, 151, 103, 5, 11, 1823, 29, 5, 5, 41, 7, 19, 5, 5, 19, 11, 23, 7, 5, 71, 17, 13, 5, 5, 7, 523, 11, 83, 5, 229, 19, 7, 139, 5, 13, 23, 149, 11, 5, 23, 29, 3673, 5, 5, 61, 7, 67, 13, 5, 19, 41, 17, 7, 5, 17, 79, 14737, 41, 5, 7, 13, 163, 23, 5, 53, 3691, 7, 109, 5, 29, 11, 17, 5, 5, 2113, 13, 101, 5, 5, 673, 7, 11, 5, 5, 14821, 23, 13, 7, 5, 3709, 59, 41, 11, 5, 7, 61, 43, 113, 5, 13, 131, 7, 71, 5, 23, 17, 19, 97, 5, 31, 83, 7451, 13, 5, 11, 7, 2131, 53, 5, 17, 73, 3733, 7, 5, 67, 11, 167, 29, 5, 7, 2137, 23, 173, 5, 79, 7487, 7, 5, 5, 17, 31, 937, 5, 5, 19, 37, 349, 11, 5, 59, 7, 13, 151, 5, 23, 107, 17, 7, 5, 7523, 101, 53, 5, 5, 7, 47, 13, 5, 5, 11, 53, 7, 5, 5, 15091, 7547, 109, 13, 5, 13, 11, 1889, 19, 5, 15121] 4812 k (by decide +kernel) (by omega) (by change k<5041; omega)
          ·
            by_cases h5270 : k<5270
            ·
              exact check_block T [7, 2161, 5, 5, 0, 13, 11, 7, 5, 157, 7577, 23, 5, 5, 7, 23, 19, 11, 5, 97, 13, 7, 17, 5, 29, 113, 691, 47, 5, 29, 7607, 13, 61, 5, 37, 7, 41, 5, 5, 11, 43, 79, 7, 5, 13, 15259, 131, 5, 5, 7, 11, 15277, 5, 5, 19, 15289, 7, 13, 5, 71, 127, 11, 67, 5, 547, 15319, 47, 5, 5, 15331, 7, 37, 11, 5, 47, 15349, 19, 7, 5, 31, 23, 73, 59, 5, 7, 13, 7691, 29, 5, 15391, 17, 7, 19, 5, 11, 19, 13, 5, 5, 2203, 109, 15427, 5, 5, 17, 7, 89, 17, 5, 13, 31, 19, 7, 5, 19, 31, 11, 5, 5, 7, 173, 47, 13, 5, 17, 139, 7, 11, 5, 67, 19, 59, 5, 5, 1109, 13, 353, 5, 5, 15541, 7, 17, 137, 5, 53, 29, 31, 7, 5, 11, 13, 37, 5, 5, 7, 17, 1949, 5, 5, 41, 11, 7, 5, 5, 61, 15619, 157, 5, 5, 43, 7817, 11, 31, 5, 13, 7, 23, 131, 5, 15661, 89, 15667, 7, 5, 107, 15679, 79, 13, 5, 7, 19, 1427, 17, 5, 101, 89, 7, 53, 5, 23, 13, 71, 163, 5, 11, 15739, 19, 5, 5, 17, 7, 2251, 43, 5, 7883, 11, 3943, 7, 5, 37, 1973, 15787, 23, 5, 7, 19, 11, 73, 5] 5041 k (by decide +kernel) (by omega) (by change k<5270; omega)
            ·
              exact check_block T [103, 7907, 7, 29, 5, 31, 1439, 1979, 11, 5, 13, 17, 41, 5, 5, 19, 7, 103, 5, 5, 59, 53, 113, 7, 5, 13, 43, 37, 83, 5, 7, 17, 29, 47, 5, 139, 13, 7, 5, 5, 151, 11, 15937, 71, 5, 17, 167, 61, 17, 5, 137, 7, 11, 19, 5, 89, 19, 61, 7, 5, 15991, 29, 13, 11, 5, 7, 101, 31, 5, 5, 179, 73, 7, 5, 5, 13, 373, 13, 5, 5, 47, 97, 17, 5, 5, 11, 7, 7, 13, 5, 29, 19, 16087, 7, 5, 503, 11, 83, 31, 5, 7, 13, 71, 103, 5, 733, 127, 7, 23, 5, 19, 83, 43, 5, 5, 79, 17, 8081, 11, 5, 103, 7, 2311, 5, 5, 8093, 16189, 13, 7, 5, 17, 23, 19, 17, 5, 7, 163, 8111, 37, 5, 11, 8117, 7, 5, 5, 8123, 16249, 17, 19, 5, 17, 11, 16267, 13, 5, 43, 7, 1163, 5, 5, 31, 8147, 11, 7, 5, 31, 13, 17, 67, 5, 7, 53, 29, 11, 5, 37, 41, 7, 97, 5, 53, 13, 1487, 5, 5, 71, 19, 137, 5, 5, 181, 7, 13, 5, 5, 11, 23, 59, 7, 5, 23, 17, 16417, 5, 5, 7, 11, 59, 5, 5, 131, 4111, 7, 167, 5, 17, 109, 11, 13, 5, 13, 47, 31, 23, 5, 8243, 7, 19, 11, 5] 5270 k (by decide +kernel) (by omega) (by change k<5500; omega)
      ·
        by_cases h6417 : k<6417
        ·
          by_cases h5958 : k<5958
          ·
            by_cases h5729 : k<5729
            ·
              exact check_block T [61, 13, 17, 7, 5, 17, 16519, 173, 5, 5, 7, 43, 23, 19, 5, 8273, 23, 7, 113, 5, 11, 157, 17, 31, 5, 37, 71, 13, 41, 5, 47, 7, 19, 5, 5, 19, 59, 4153, 7, 5, 13, 1039, 11, 79, 5, 7, 107, 83, 5, 5, 16651, 19, 7, 11, 5, 13, 17, 521, 5, 5, 73, 61, 23, 29, 5, 2087, 7, 1193, 5, 5, 19, 61, 67, 7, 5, 11, 16729, 109, 5, 5, 7, 13, 16747, 139, 5, 23, 11, 7, 5, 5, 17, 8387, 13, 37, 5, 59, 103, 11, 5, 5, 53, 7, 7, 5, 5, 13, 139, 17, 7, 5, 41, 131, 151, 5, 5, 7, 31, 383, 13, 5, 13, 29, 7, 5, 5, 4219, 16879, 19, 5, 5, 11, 13, 47, 73, 5, 79, 7, 149, 5, 5, 43, 11, 97, 7, 5, 29, 19, 31, 5, 5, 7, 41, 11, 107, 5, 17, 71, 7, 17, 5, 16981, 193, 53, 11, 5, 19, 89, 37, 71, 5, 13, 7, 13, 5, 5, 17, 17029, 23, 7, 5, 173, 89, 103, 13, 5, 7, 109, 19, 5, 5, 397, 8537, 7, 5, 5, 8543, 11, 4273, 179, 5, 23, 79, 17107, 19, 5, 389, 7, 11, 29, 5, 37, 13, 17137, 7, 5, 53, 1559, 67, 11, 5, 7, 0, 13, 23, 5, 19, 17, 7, 5] 5500 k (by decide +kernel) (by omega) (by change k<5729; omega)
            ·
              exact check_block T [5, 0, 137, 163, 41, 5, 13, 127, 29, 5, 5, 11, 7, 131, 17, 5, 31, 23, 37, 7, 5, 13, 11, 17257, 5, 5, 7, 2467, 17, 5, 5, 17, 13, 7, 151, 5, 23, 29, 41, 53, 5, 89, 31, 59, 11, 5, 8663, 7, 17, 37, 5, 79, 271, 19, 7, 5, 103, 149, 13, 5, 5, 7, 17, 23, 5, 5, 11, 83, 7, 19, 5, 13, 19, 31, 5, 5, 61, 11, 31, 5, 5, 71, 7, 43, 13, 5, 23, 17449, 11, 7, 5, 47, 53, 181, 5, 5, 7, 13, 8741, 11, 5, 17491, 59, 7, 31, 5, 157, 19, 199, 23, 5, 67, 101, 17, 5, 5, 17, 7, 7, 5, 5, 11, 67, 13, 7, 5, 19, 41, 113, 5, 5, 7, 11, 17, 127, 5, 13, 61, 7, 137, 5, 1601, 8807, 11, 131, 5, 1259, 17, 179, 13, 5, 13, 7, 29, 11, 5, 2207, 17659, 8831, 7, 5, 59, 13, 1607, 19, 5, 7, 17, 41, 43, 5, 31, 2213, 7, 5, 5, 11, 13, 23, 5, 5, 17, 29, 19, 17, 5, 19, 7, 13, 5, 5, 17761, 4441, 109, 7, 5, 73, 31, 11, 5, 5, 7, 19, 13, 97, 5, 149, 1619, 7, 11, 5, 29, 43, 101, 13, 5, 7, 17839, 17, 89, 5, 19, 7, 71, 23, 5, 8933, 13, 31] 5729 k (by decide +kernel) (by omega) (by change k<5958; omega)
          ·
            by_cases h6187 : k<6187
            ·
              exact check_block T [7, 5, 11, 47, 83, 37, 5, 7, 2557, 8951, 5, 5, 113, 11, 7, 5, 5, 8963, 23, 4483, 5, 5, 53, 17, 11, 5, 5, 67, 7, 1283, 19, 5, 127, 103, 157, 7, 5, 13, 17989, 13, 17, 5, 7, 643, 1637, 181, 5, 137, 37, 7, 13, 5, 13, 71, 17, 109, 5, 11, 18049, 79, 5, 5, 41, 7, 23, 71, 5, 4519, 11, 29, 7, 5, 97, 83, 17, 53, 5, 7, 13, 11, 5, 5, 18121, 67, 7, 101, 5, 19, 17, 13, 11, 5, 31, 29, 67, 5, 5, 47, 7, 59, 163, 5, 13, 41, 13, 7, 5, 151, 17, 59, 23, 5, 7, 73, 18217, 13, 5, 13, 18229, 7, 5, 5, 191, 11, 71, 17, 5, 29, 13, 23, 5, 5, 151, 7, 11, 5, 5, 41, 79, 17, 7, 5, 17, 13, 19, 11, 5, 7, 2617, 9161, 67, 5, 61, 37, 7, 43, 5, 9173, 59, 17, 5, 5, 61, 19, 109, 5, 5, 11, 7, 97, 83, 5, 53, 17, 18397, 7, 5, 131, 11, 23, 13, 5, 7, 7, 137, 29, 5, 419, 18439, 7, 37, 5, 18451, 13, 18457, 5, 5, 1319, 43, 2309, 11, 5, 23, 7, 19, 5, 5, 71, 13, 29, 7, 5, 107, 61, 29, 5, 5, 7, 2647, 13, 19, 5, 11, 19, 7, 23, 5, 17, 67] 5958 k (by decide +kernel) (by omega) (by change k<6187; omega)
            ·
              exact check_block T [9281, 107, 5, 13, 11, 53, 5, 5, 9293, 7, 19, 5, 5, 19, 29, 11, 7, 5, 31, 23, 9311, 193, 5, 7, 83, 18637, 11, 5, 89, 13, 7, 5, 5, 18661, 163, 37, 5, 5, 41, 18679, 9341, 5, 5, 29, 7, 61, 149, 5, 11, 17, 2339, 7, 5, 97, 31, 13, 47, 5, 7, 11, 9371, 5, 5, 17, 9377, 7, 17, 5, 13, 137, 11, 5, 5, 2683, 587, 18787, 5, 5, 37, 7, 31, 11, 5, 17, 191, 31, 7, 5, 23, 19, 107, 139, 5, 7, 13, 47, 5, 5, 43, 18859, 7, 29, 5, 11, 9437, 19, 61, 5, 107, 37, 4723, 23, 5, 103, 7, 37, 59, 5, 4729, 157, 13, 7, 5, 1721, 19, 11, 5, 5, 7, 2707, 29, 167, 5, 13, 17, 7, 11, 5, 593, 18979, 9491, 43, 5, 19, 9497, 157, 13, 5, 13, 7, 47, 17, 5, 109, 29, 53, 7, 5, 11, 13, 9521, 41, 5, 7, 53, 17, 5, 5, 17, 11, 7, 5, 5, 31, 13, 59, 73, 5, 181, 71, 11, 19, 5, 37, 7, 13, 5, 5, 29, 67, 83, 7, 5, 19141, 2393, 149, 5, 5, 7, 7, 19, 5, 5, 23, 31, 7, 89, 5, 53, 31, 131, 13, 5, 11, 193, 107, 103, 5, 0, 7, 37, 5, 5, 0, 11, 79, 7, 5, 61, 137] 6187 k (by decide +kernel) (by omega) (by change k<6417; omega)
        ·
          by_cases h6875 : k<6875
          ·
            by_cases h6646 : k<6646
            ·
              exact check_block T [139, 97, 5, 7, 59, 11, 17, 5, 19, 13, 7, 5, 5, 41, 47, 23, 11, 5, 7, 23, 13, 5, 5, 17, 7, 251, 67, 5, 2417, 83, 101, 7, 5, 13, 9677, 13, 31, 5, 7, 2767, 17, 5, 5, 83, 2423, 7, 13, 5, 13, 11, 89, 197, 5, 47, 41, 19417, 5, 5, 883, 7, 11, 47, 5, 59, 37, 19, 7, 5, 167, 29, 37, 11, 5, 7, 17, 19477, 5, 5, 9743, 19489, 7, 127, 5, 43, 19, 13, 5, 5, 23, 103, 227, 17, 5, 11, 7, 41, 5, 5, 13, 113, 13, 7, 5, 19, 11, 17, 5, 5, 7, 2797, 9791, 13, 5, 13, 149, 7, 5, 5, 113, 19609, 61, 5, 5, 2803, 13, 17, 11, 5, 173, 7, 163, 101, 5, 457, 23, 1787, 7, 5, 37, 139, 2459, 19, 5, 7, 19, 19687, 53, 5, 11, 19699, 7, 5, 5, 79, 89, 47, 5, 5, 1409, 11, 19, 29, 5, 13, 7, 73, 5, 5, 449, 43, 11, 7, 5, 17, 71, 37, 13, 5, 7, 19, 23, 11, 5, 199, 4951, 7, 5, 5, 2477, 13, 29, 31, 5, 17, 47, 97, 5, 5, 19, 7, 709, 5, 5, 11, 13, 19867, 7, 5, 127, 83, 17, 5, 5, 7, 11, 13, 5, 5, 41, 29, 7, 5, 5, 1811, 17, 11, 23, 5, 13] 6417 k (by decide +kernel) (by omega) (by change k<6646; omega)
            ·
              exact check_block T [157, 13, 113, 5, 71, 7, 167, 11, 5, 73, 19, 59, 7, 5, 89, 17, 71, 5, 5, 7, 23, 109, 5, 5, 31, 13, 7, 5, 5, 11, 41, 313, 17, 5, 149, 5011, 20047, 5, 5, 23, 7, 1433, 5, 5, 137, 19, 17, 7, 5, 17, 20089, 11, 5, 5, 7, 31, 20107, 37, 5, 47, 31, 7, 11, 5, 13, 67, 17, 47, 5, 43, 59, 41, 173, 5, 61, 7, 53, 13, 5, 13, 17, 181, 7, 5, 11, 23, 31, 71, 5, 7, 13, 31, 5, 5, 37, 11, 7, 5, 5, 5059, 17, 29, 19, 5, 101, 13, 11, 5, 5, 10133, 7, 181, 23, 5, 47, 113, 13, 7, 5, 59, 53, 19, 5, 5, 7, 1451, 179, 5, 5, 13, 109, 7, 67, 5, 17, 23, 20347, 5, 5, 11, 19, 193, 13, 5, 131, 7, 83, 5, 5, 10193, 11, 17, 7, 5, 23, 13, 20407, 5, 5, 7, 97, 11, 5, 5, 29, 17, 7, 5, 5, 103, 13, 5113, 11, 5, 151, 1279, 97, 5, 5, 31, 7, 13, 53, 5, 107, 17, 103, 7, 5, 10253, 20509, 641, 89, 5, 7, 733, 61, 19, 5, 67, 19, 7, 17, 5, 23, 11, 61, 13, 5, 13, 31, 37, 5, 5, 1871, 7, 11, 5, 5, 17, 13, 10301, 7, 5, 20611, 937, 53, 11, 5] 6646 k (by decide +kernel) (by omega) (by change k<6875; omega)
          ·
            by_cases h7104 : k<7104
            ·
              exact check_block T [7, 7, 2579, 5, 5, 20641, 19, 7, 5, 5, 109, 79, 31, 37, 5, 2953, 173, 13, 59, 5, 11, 7, 29, 5, 5, 19, 47, 20707, 7, 5, 13, 11, 13, 181, 5, 7, 1481, 67, 5, 5, 23, 17, 7, 13, 5, 13, 131, 41, 5, 5, 37, 29, 89, 11, 5, 43, 7, 2971, 17, 5, 101, 20809, 107, 7, 5, 47, 19, 23, 5, 5, 7, 71, 73, 47, 5, 11, 179, 7, 5, 5, 29, 41, 13, 83, 5, 19, 11, 37, 41, 5, 23, 7, 17, 5, 5, 13, 151, 11, 7, 5, 10463, 19, 5233, 149, 5, 7, 17, 20947, 11, 5, 13, 167, 7, 23, 5, 67, 10487, 1907, 5, 5, 19, 13, 41, 199, 5, 97, 7, 3001, 5, 5, 11, 127, 23, 7, 5, 21031, 23, 109, 29, 5, 7, 11, 71, 17, 5, 73, 103, 7, 5, 5, 61, 107, 11, 5, 5, 23, 53, 17, 19, 5, 13, 7, 13, 11, 5, 53, 83, 29, 7, 5, 41, 67, 31, 13, 5, 7, 1511, 17, 101, 5, 19, 21169, 7, 5, 5, 11, 13, 21187, 5, 5, 757, 17, 10601, 5, 5, 59, 7, 7, 31, 5, 10613, 13, 1327, 7, 5, 23, 47, 11, 5, 5, 7, 17, 13, 71, 5, 19, 157, 7, 11, 5, 29, 61, 97, 5, 5, 13, 137, 43, 17] 6875 k (by decide +kernel) (by omega) (by change k<7104; omega)
            ·
              exact check_block T [5, 89, 7, 1523, 5, 5, 37, 10667, 139, 7, 5, 11, 37, 17, 5, 5, 7, 7, 151, 79, 5, 167, 11, 7, 19, 5, 179, 19, 21397, 127, 5, 31, 47, 11, 5, 5, 31, 7, 3061, 5, 5, 43, 53, 19, 7, 5, 19, 107, 13, 167, 5, 7, 3067, 61, 29, 5, 21481, 41, 7, 5, 5, 13, 19, 13, 41, 5, 11, 17, 23, 193, 5, 47, 7, 769, 13, 5, 67, 11, 29, 7, 5, 19, 21559, 29, 17, 5, 7, 13, 11, 5, 5, 23, 21589, 7, 5, 5, 21601, 491, 79, 11, 5, 17, 13, 83, 61, 5, 97, 7, 109, 113, 5, 79, 29, 13, 7, 5, 21661, 37, 17, 19, 5, 7, 191, 103, 31, 5, 13, 43, 7, 5, 5, 10853, 11, 173, 137, 5, 29, 23, 19, 13, 5, 29, 7, 11, 157, 5, 41, 139, 53, 7, 5, 101, 13, 5443, 11, 5, 7, 19, 21787, 5, 5, 5449, 21799, 7, 5, 5, 181, 13, 21817, 17, 5, 1559, 149, 47, 5, 5, 11, 7, 13, 89, 5, 683, 21859, 23, 7, 5, 17, 11, 131, 5, 5, 7, 53, 13, 5, 5, 181, 71, 7, 29, 5, 53, 59, 17, 13, 5, 23, 997, 73, 11, 5, 10973, 7, 43, 19, 5, 167, 13, 1997, 7, 5, 41, 113, 29, 5, 5, 7, 1571, 29, 23] 7104 k (by decide +kernel) (by omega) (by change k<7334; omega)
  intro p hp hN
  exact reduced_prefix U M 7334 hP no11 no13 rules (by decide) (by decide +kernel) cert p hp (by omega)

theorem shrink_quick {P : Finset ℕ} {U V : List ℕ} {N y : ℕ} {b : Bool}
    (known : ∀ q∈U, q.Prime) (cl : ∀ p∈P, p<N → p∈U)
    (s1 : ∀ q : ℕ, q.Prime → q≠2 → q≠11 → ∀ p∈P, q∣p+1 → q∈P)
    (s7 : ∀ p∈P, p<N → 7∣p+1 → p=y)
    (flag : 127∈P → b=true) (check : U.all (fun p => V.contains p || decide (7∣p+1 ∧ p≠y) || (!b && (p==127)) ||
        U.any (fun q => decide (q∣p+1 ∧ q<p ∧ q∉V ∧ q≠2 ∧ q≠11))) = true) :
    ∀ p∈P, p<N → p∈V := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hN
    have row := List.all_eq_true.mp check p (cl p hp hN)
    simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq,List.any_eq_true,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at row
    rcases row with ((hm | ⟨hd,hy⟩) | ⟨hb,rfl⟩) | ⟨q,hqU,hd,hlt,hm,h2,h11⟩
    · exact hm
    · exact (hy (s7 p hp hN hd)).elim
    · have := flag hp; simp_all
    · exact (hm (ih q hlt (s1 q (known q hqU) h2 h11 p hp hd) (by omega))).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem refined_envelope {P : Finset ℕ}
    (cl : ∀ p∈P, p<43999 → p∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ))
    (s1 : ∀ q : ℕ, q.Prime → q≠2 → q≠11 → ∀ p∈P, q∣p+1 → q∈P)
    (uniq : ∀ p∈P, ∀ q∈P, 7∣p+1 → 7∣q+1 → p=q) :
    (127∈P ∧ (223∈P ∨ 307∈P)) ∨
    ∃ V : List ℕ, (∀ p∈P, p<43999 → p∈V) ∧ (1+1/(2:ℚ)^12)*(1+1/(11:ℚ)^6) * (∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *
        ((44000:ℚ)/43998)^V.length * ((44000:ℚ)/43996)^4 * ((11:ℚ)^4/(11^4-5)) < 2 := by
  let U : List ℕ := [3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461]
  have known : ∀ q∈U, q.Prime := by
    simp only [U,List.forall_mem_cons]
    norm_num
  let Y := 0 :: U.filter (fun p => decide (7∣p+1))
  let rows : List (Bool × ℕ × List ℕ) := [
    (false, 0, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 223, [3, 5, 7, 31, 43, 61, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]),
    (false, 307, [3, 5, 7, 31, 43, 61, 241, 307, 613, 967, 1933, 4903, 5323, 5503, 8191, 16381, 30271]),
    (false, 601, [3, 5, 7, 31, 43, 61, 241, 601, 967, 1201, 1933, 5323, 5503, 8191, 16381, 19231, 30271, 38431, 38461]),
    (false, 1231, [3, 5, 7, 31, 43, 61, 241, 967, 1231, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 1693, [3, 5, 7, 31, 43, 61, 241, 967, 1693, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 1777, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 3121, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 3373, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 3373, 5323, 5503, 8191, 16381, 30271]),
    (false, 3583, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 3583, 5323, 5503, 8191, 16381, 28663, 30271]),
    (false, 4297, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 8581, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 9631, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 9631, 16381, 30271]),
    (false, 12487, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 13537, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 13537, 16381, 27073, 30271]),
    (false, 17191, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 24877, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 27061, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 27061, 30271]),
    (false, 27103, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 27103, 30271]),
    (false, 28447, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (false, 34327, [3, 5, 7, 31, 43, 61, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 0, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 601, [3, 5, 7, 31, 43, 61, 127, 241, 601, 967, 1201, 1933, 5323, 5503, 8191, 16381, 19231, 30271, 38431, 38461]),
    (true, 1231, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1231, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 1693, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1693, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 1777, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1777, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 3121, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 3373, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 3373, 5323, 5503, 8191, 16381, 30271]),
    (true, 3583, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 3583, 5323, 5503, 8191, 16381, 28663, 30271]),
    (true, 4297, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 8581, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 9631, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 9631, 16381, 30271]),
    (true, 12487, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 13537, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 13537, 16381, 27073, 30271]),
    (true, 17191, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 24877, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271]),
    (true, 27061, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 27061, 30271]),
    (true, 27103, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 27103, 30271]),
    (true, 28447, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 28447, 30271]),
    (true, 34327, [3, 5, 7, 31, 43, 61, 127, 241, 967, 1933, 5323, 5503, 8191, 16381, 30271])
  ]
  have table : ∀ b : Bool, Y.all (fun y => (b && ([223,307]:List ℕ).contains y) ||
      rows.any (fun t =>
        let V := t.2.2
        (t.1 == b) && (t.2.1 == y) && U.all (fun p => V.contains p || decide (7∣p+1 ∧ p≠y) || (!b && (p==127)) ||
        U.any (fun q => decide (q∣p+1 ∧ q<p ∧ q∉V ∧ q≠2 ∧ q≠11))) && decide ((1+1/(2:ℚ)^12)*(1+1/(11:ℚ)^6) * (∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *
        ((44000:ℚ)/43998)^V.length * ((44000:ℚ)/43996)^4 * ((11:ℚ)^4/(11^4-5)) < 2))) = true := by
    intro b
    cases b <;> decide +kernel
  obtain ⟨y,hy,hyP,h7⟩ : ∃ y∈Y, (y=0 ∨ y∈P) ∧ ∀ p∈P, p<43999 → 7∣p+1 → p=y := by
    by_cases h : ∃ p∈P, p<43999 ∧ 7∣p+1
    · obtain ⟨p,hp,hN,h7⟩ := h
      exact ⟨p,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨cl p hp hN,decide_eq_true h7⟩),
        Or.inr hp,fun q hq _ hd => uniq q hq p hp hd h7⟩
    · exact ⟨0,List.mem_cons_self,Or.inl rfl,fun q hq hN hd => (h ⟨q,hq,hN,hd⟩).elim⟩
  let b := decide (127∈P)
  have rc := List.all_eq_true.mp (table b) y hy
  simp only [Bool.or_eq_true] at rc
  rcases rc with yes | hr
  · simp only [Bool.and_eq_true] at yes
    obtain ⟨hb,hy⟩ := yes
    have h127 : 127∈P := of_decide_eq_true hb
    have hin := List.contains_iff_mem.mp hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hin
    rcases hyP with rfl | hyP
    · omega
    · rcases hin with rfl | rfl
      · exact Or.inl ⟨h127,Or.inl hyP⟩
      · exact Or.inl ⟨h127,Or.inr hyP⟩
  · obtain ⟨t,_,hrow⟩ := List.any_eq_true.mp hr
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hrow
    exact Or.inr ⟨t.2.2,shrink_quick known cl s1 h7 (fun h => decide_eq_true h) hrow.1.2,hrow.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem must_primes {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (hm : 12 ≤ m) (he : 6 ≤ e) (h4 : m%4=2) (he4 : e%4=2) : 127 ∈ P ∧ (223∈P ∨ 307∈P) := by
  classical
  have hcl := global_candidates hP no11 no13 (source_rules hP E h4 he4)
  obtain ⟨s1,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have hns : ∀ {q : ℕ}, q ≠ 11 → q ∉ ({11}:Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  rcases refined_envelope hcl (fun c hc hc2 h11 => s1 c hc hc2 (hns h11))
    (s3 7 (by decide) (by decide) (by decide)) with solved | ⟨V,cl,num⟩
  · exact solved
  exfalso
  have tail := upper_tail (X:=V) (N:=43999) (J:=4) (by decide) (by decide) hP
    (fun c hc hc2 h11 => s1 c hc hc2 (hns h11)) (fun c hc hc2 h11 => s3 c hc hc2 (hns h11)) cl
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have small : ∏ p ∈ P.filter (fun p => p ∈ V), W p ≤ ∏ p ∈ V.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have hbal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at hbal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at hbal
  have hm12 : (1:ℚ)/2^m ≤ 1/2^12 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have he6 : (1:ℚ)/11^e ≤ 1/11^6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have ht : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
      ((44000:ℚ)/43998)^V.length * (((44000:ℚ)/43996)^4 * ((11:ℚ)^4/(11^4-5))) := by
    convert tail using 1; norm_num
  have low : (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e) ≤ (1+1/(2:ℚ)^12)*(1+1/(11:ℚ)^6) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have le := mul_le_mul low (mul_le_mul small ht (Finset.prod_nonneg fun p _ => pos p)
      (Finset.prod_nonneg fun p _ => pos p))
      (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
      (by norm_num)
  rw [hbal] at le
  exact (not_lt_of_ge le) (by simpa only [W,mul_assoc] using num)


end ElevenDonorBounds

namespace ElevenForest
open ElevenDonorBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem upper_tail_free {P : Finset ℕ} {X Y : List ℕ} {N J : ℕ} (hN5 : 5 ≤ N) (hJ : 5 < 11^J)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (free : ∀ p ∈ P, N ≤ p → ∀ c ∈ X, c ∣ p+1 → c ∈ Y) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p:ℚ)) ≤
    (((N : ℚ)+1) / ((N:ℚ)-1)) ^ Y.length * ((((N:ℚ)+1)/((N:ℚ)-3))^J * ((11:ℚ)^J/(11^J-5))) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({11} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({11} : Finset ℕ) → c ≠ 11 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 11 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ Y := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    exact free q hqP (hQN q (hRQ q hq)) (g q) hcX (hg q).1
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ Y.length := by
    refine (Finset.card_le_card_of_injOn g (t := Y.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)

  have hsmooth := smooth_tail (R.filter (fun q => ¬ g q ≠ 1)) N J hN5 hJ
    (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp hq).1))
    (fun q hq => two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc hc2 hd)))
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul (hprodA.trans (pow_le_pow_right₀ hBN1 hcardA)) hsmooth
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
    (pow_nonneg (zero_le_one.trans hBN1) _)








set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem prune {P : Finset ℕ} {V : List ℕ} {y t a b : ℕ}
    (cl : ∀ p∈P, p<43999 → p∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ))
    (s1 : ∀ q : ℕ, q.Prime → q≠2 → q≠11 → ∀ p∈P, q∣p+1 → q∈P)
    (s7 : ∀ p∈P, 7∣p+1 → p=y)
    (t0 : t∉P) (a0 : a∉P) (b0 : b∉P) (check : (fun (y t a b : ℕ) (V : List ℕ) => ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ).all fun p => V.contains p || decide (7∣p+1 ∧ p≠y) ||     ([t,a,b] : List ℕ).contains p ||     ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ).any (fun q => decide (q∣p+1 ∧ q<p ∧ q∉V ∧ q≠2 ∧ q≠11))) y t a b V = true) :
    ∀ p∈P, p<43999 → p∈V := by
  have prime : ∀ q∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ), Nat.Prime q := by
    simp only [List.forall_mem_cons]
    norm_num
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hN
    have observed := List.all_eq_true.mp check p (cl p hp hN)
    simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq,List.any_eq_true,
      List.mem_cons,List.not_mem_nil,or_false] at observed
    rcases observed with ((hm | ⟨hd,hy⟩) | (rfl | rfl | rfl)) | ⟨q,hq,hd,hlt,hm,h2,h11⟩
    · exact hm
    · exact (hy (s7 p hp hd)).elim
    · exact (t0 hp).elim
    · exact (a0 hp).elim
    · exact (b0 hp).elim
    · exact (hm (ih q hlt (s1 q (prime q (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hq)) h2 h11 p hp hd) (by omega))).elim



set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked {y t a b : ℕ} (hy : y=223 ∨ y=307)
    (ht : t=241 ∨ t=967 ∨ (y=307 ∧ t=613)) (ha : a=5503 ∨ a=30271)
    (hb : b=1783 ∨ b=9811) : ∃ V, (fun (y t a b : ℕ) (V : List ℕ) => ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ).all fun p => V.contains p || decide (7∣p+1 ∧ p≠y) ||     ([t,a,b] : List ℕ).contains p ||     ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ).any (fun q => decide (q∣p+1 ∧ q<p ∧ q∉V ∧ q≠2 ∧ q≠11))) y t a b V=true ∧ (fun (V : List ℕ) => (1+1/(2:ℚ)^16)*(1+1/(11:ℚ)^6) * (∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *   ((44000:ℚ)/43998)^((fun (V : List ℕ) => V.filter (fun q => !([3,5,7,31,61] : List ℕ).contains q)) V).length * ((44000:ℚ)/43996)^5 * ((11:ℚ)^5/(11^5-5))) V<2 := by
  rcases hy with rfl|rfl <;> rcases ht with rfl|rfl|⟨hy,rfl⟩ <;> rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 967, 1933, 5323, 8191, 9811, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 967, 1783, 1933, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 967, 1933, 5323, 5503, 8191, 9811, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 967, 1783, 1933, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 241, 5323, 8191, 9811, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 241, 1783, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 241, 5323, 5503, 8191, 9811, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 223, 241, 1783, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 307, 613, 967, 1933, 4903, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 307, 613, 967, 1933, 4903, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 307, 613, 967, 1933, 4903, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 307, 613, 967, 1933, 4903, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 613, 4903, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 613, 4903, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 613, 4903, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 613, 4903, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 967, 1933, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 967, 1933, 5323, 8191, 16381, 30271], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 967, 1933, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 5, 7, 31, 43, 61, 127, 241, 307, 967, 1933, 5323, 5503, 8191, 16381], by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 10000 in
theorem support {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (hm : 16 ≤ m) (he : 6 ≤ e) (h4 : m%4=2) (he4 : e%4=2) :
    241∈P ∧ 967∈P ∧ (223∈P ∨ (307∈P ∧ 613∈P)) := by
  classical
  have rules := source_rules hP E h4 he4
  have cl := global_candidates hP no11 no13 rules
  obtain ⟨s1,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have hns : ∀ {q : ℕ}, q ≠ 11 → q ∉ ({11}:Finset ℕ) :=
    fun h x => h (Finset.mem_singleton.mp x)
  have step := fun c hc hc2 h11 => s1 c hc hc2 (hns h11)
  have unique := fun c hc hc2 h11 => s3 c hc hc2 (hns h11)
  obtain ⟨_,ys⟩ := must_primes hP no11 no13 E (by omega) he h4 he4
  obtain ⟨y,hyP,hy,hd⟩ : ∃ y∈P, (y=223 ∨ y=307) ∧ 7∣y+1 := by
    rcases ys with h|h
    · exact ⟨223,h,Or.inl rfl,by decide⟩
    · exact ⟨307,h,Or.inr rfl,by decide⟩
  have s7 : ∀ p∈P, 7∣p+1 → p=y := fun p hp d =>
    unique 7 (by decide) (by decide) (by decide) p hp y hyP d hd
  have forbid {u v q : ℕ} (pr : q.Prime) (n2 : q≠2) (n11 : q≠11) (ne : u≠v)
      (d : q∣u+1) (d' : q∣v+1) : u∉P ∨ v∉P := by
    by_cases h : u∈P
    · exact Or.inr (fun hv => ne (unique q pr n2 n11 u h v hv d d'))
    · exact Or.inl h
  have ea : 5503∉P ∨ 30271∉P :=
    forbid (q:=43) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eb : 1783∉P ∨ 9811∉P :=
    forbid (q:=223) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a,ha,ea⟩ : ∃ a, (a=5503 ∨ a=30271) ∧ a∉P :=
    ea.elim (fun h => ⟨_,Or.inl rfl,h⟩) (fun h => ⟨_,Or.inr rfl,h⟩)
  obtain ⟨b,hb,eb⟩ : ∃ b, (b=1783 ∨ b=9811) ∧ b∉P :=
    eb.elim (fun h => ⟨_,Or.inl rfl,h⟩) (fun h => ⟨_,Or.inr rfl,h⟩)
  have force (t : ℕ) (ht : t=241 ∨ t=967 ∨ (y=307 ∧ t=613)) : t∈P := by
    by_contra et
    obtain ⟨V,hV,hnum⟩ := checked hy ht ha hb
    have hcl := prune cl step s7 et ea eb hV
    have free (p : ℕ) (hp : p∈P) (hpN : 43999≤p) (c : ℕ) (hc : c∈V)
        (dvd : c∣p+1) : c∈(fun (V : List ℕ) => V.filter (fun q => !([3,5,7,31,61] : List ℕ).contains q)) V := by
      have no : c ∉ ([3,5,7,31,61] : List ℕ) := by
        intro small
        simp only [List.mem_cons,List.not_mem_nil,or_false] at small
        rcases small with rfl|rfl|rfl|rfl|rfl
        · have eq := (rules p hp 3 (by decide) (by decide) (by decide) dvd).2.1.1 rfl
          omega
        · exact (rules p hp 5 (by decide) (by decide) (by decide) dvd).2.1.2.2.1 rfl
        · have eq := s7 p hp dvd
          omega
        · have eq := (rules p hp 31 (by decide) (by decide) (by decide) dvd).2.1.2.1 rfl
          omega
        · exact (rules p hp 61 (by decide) (by decide) (by decide) dvd).2.1.2.2.2 rfl
      simpa [hc] using no
    have tail := upper_tail_free (X:=V) (Y:=(fun (V : List ℕ) => V.filter (fun q => !([3,5,7,31,61] : List ℕ).contains q)) V) (N:=43999) (J:=5)
      (by decide) (by decide) hP step unique hcl free
    let W := fun p : ℕ => 1+1/(p:ℚ)
    have small : ∏ p ∈ P.filter (fun p => p ∈ V), W p ≤ ∏ p ∈ V.toFinset, W p :=
      Finset.prod_le_prod_of_subset_of_one_le
        (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
        (fun p _ => by dsimp [W]; positivity)
        (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
    have hbal := balance_q hP E
    change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at hbal
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at hbal
    have hm16 : (1:ℚ)/2^m ≤ 1/2^16 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    have he6 : (1:ℚ)/11^e ≤ 1/11^6 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
    have ht' : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
        ((44000:ℚ)/43998)^((fun (V : List ℕ) => V.filter (fun q => !([3,5,7,31,61] : List ℕ).contains q)) V).length *
          (((44000:ℚ)/43996)^5 * ((11:ℚ)^5/(11^5-5))) := by
      convert tail using 1; norm_num
    have low : (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e) ≤ (1+1/(2:ℚ)^16)*(1+1/(11:ℚ)^6) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
    have le := mul_le_mul low (mul_le_mul small ht' (Finset.prod_nonneg fun p _ => pos p)
        (Finset.prod_nonneg fun p _ => pos p))
        (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
        (by norm_num)
    rw [hbal] at le
    exact (not_lt_of_ge le) (by simpa only [W,mul_assoc] using hnum)
  refine ⟨force _ (Or.inl rfl),force _ (Or.inr (Or.inl rfl)),?_⟩
  rcases hy with rfl|rfl
  · exact Or.inl hyP
  · exact Or.inr ⟨hyP,force _ (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩

theorem forced_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : 16 ≤ padicValNat 2 n) (h13 : ¬13∣n) :
    241∣n ∧ 967∣n ∧ (223∣n ∨ (307∣n ∧ 613∣n)) := by
  classical
  let m := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  have hzn : 11 ∣ n := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 11 → n.factorization r = 1 := by
    intro r hr hr2 hr11
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr11 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self _)
  have mem {p : ℕ} (hp : p∈P) : p∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have no13 : 13 ∉ P := fun hp => h13 (mem hp)
  obtain ⟨h241,h967,donors⟩ := support hP no11 no13 E hm h6 h4 he4
  exact ⟨mem h241,mem h967,donors.imp mem (fun h => ⟨mem h.1,mem h.2⟩)⟩

end ElevenForest



namespace ElevenDonors
open ElevenForest
open ElevenDonorBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1






set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem table241 (k : ℕ) (hk : k<1784) : ∃ w, (fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903] k w := by
  by_cases h0 : k<120
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [0, 2, 13, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 7, 2, 3, 2, 3, 2, 61, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 29, 2, 23, 2, 3, 2, 43, 2, 5, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 67, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 13, 2, 3, 2, 31, 2, 5, 2, 3, 2, 23, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, 47, 2, 71, 2, 3, 2, 17, 2, 7, 2, 3, 2, 83, 2, 5, 2, 3, 2] 0 k (by decide +kernel) (by omega) (by change k<120; omega)
  by_cases h120 : k<240
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [11, 2, 61, 2, 3, 2, 5, 2, 109, 2, 3, 2, 13, 2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 53, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 47, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 157, 2, 3, 2, 211, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 107, 2, 3, 2, 7, 2, 37, 2, 3, 2, 23, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2] 120 k (by decide +kernel) (by omega) (by change k<240; omega)
  by_cases h240 : k<360
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [3, 2, 0, 2, 3, 2, 5, 2, 59, 2, 3, 2, 11, 2, 41, 2, 3, 2, 97, 2, 5, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 71, 2, 3, 2, 13, 2, 47, 2, 3, 2, 3, 2, 5, 2, 3, 2, 197, 2, 73, 2, 3, 2, 5, 2, 199, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 113, 2, 5, 2, 3, 2, 67, 2, 29, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2] 240 k (by decide +kernel) (by omega) (by change k<360; omega)
  by_cases h360 : k<480
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [101, 2, 7, 2, 3, 2, 5, 2, 131, 2, 3, 2, 37, 2, 173, 2, 3, 2, 3, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 199, 2, 3, 2, 19, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 17, 2, 5, 2, 3, 2, 127, 2, 211, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 7, 2, 3, 2, 3, 2, 19, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 97, 2, 3, 2, 5, 2, 23, 2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2] 360 k (by decide +kernel) (by omega) (by change k<480; omega)
  by_cases h480 : k<600
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [3, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 41, 2, 3, 2, 23, 2, 5, 2, 3, 2, 89, 2, 163, 2, 3, 2, 5, 2, 31, 2, 3, 2, 13, 2, 293, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 181, 2, 271, 2, 3, 2, 5, 2, 13, 2, 3, 2, 151, 2, 19, 2, 3, 2, 7, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 37, 2, 5, 2, 3, 2] 480 k (by decide +kernel) (by omega) (by change k<600; omega)
  by_cases h600 : k<720
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [7, 2, 59, 2, 3, 2, 5, 2, 19, 2, 3, 2, 83, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 79, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2, 7, 2, 3, 2, 11, 2, 43, 2, 3, 2, 277, 2, 5, 2, 3, 2, 3, 2, 331, 2, 3, 2, 5, 2, 19, 2, 3, 2, 71, 2, 127, 2, 3, 2, 13, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 139, 2, 3, 2, 11, 2, 5, 2, 3, 2] 600 k (by decide +kernel) (by omega) (by change k<720; omega)
  by_cases h720 : k<840
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [17, 2, 191, 2, 3, 2, 5, 2, 7, 2, 3, 2, 67, 2, 23, 2, 3, 2, 29, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 3, 2, 61, 2, 3, 2, 5, 2, 11, 2, 3, 2, 409, 2, 101, 2, 3, 2, 7, 2, 5, 2, 3, 2, 103, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 397, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 7, 2, 3, 2, 5, 2, 409, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 13, 2, 5, 2, 3, 2] 720 k (by decide +kernel) (by omega) (by change k<840; omega)
  by_cases h840 : k<960
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [97, 2, 421, 2, 3, 2, 5, 2, 53, 2, 3, 2, 7, 2, 29, 2, 3, 2, 19, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 23, 2, 3, 2, 5, 2, 439, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 181, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 167, 2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 5, 2, 3, 2, 3, 2, 233, 2, 3, 2, 5, 2, 13, 2, 3, 2, 379, 2, 83, 2, 3, 2, 47, 2, 7, 2, 3, 2, 223, 2, 5, 2, 3, 2] 840 k (by decide +kernel) (by omega) (by change k<960; omega)
  by_cases h960 : k<1080
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [3, 2, 13, 2, 3, 2, 5, 2, 79, 2, 3, 2, 19, 2, 487, 2, 3, 2, 7, 2, 103, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 499, 2, 3, 2, 113, 2, 251, 2, 3, 2, 3, 2, 19, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 29, 2, 3, 2, 73, 2, 7, 2, 3, 2, 37, 2, 263, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 263, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 41, 2, 5, 2, 3, 2] 960 k (by decide +kernel) (by omega) (by change k<1080; omega)
  by_cases h1080 : k<1200
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [43, 2, 541, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 13, 2, 3, 2, 71, 2, 179, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 317, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 67, 2, 5, 2, 3, 2, 3, 2, 157, 2, 3, 2, 5, 2, 23, 2, 3, 2, 313, 2, 11, 2, 3, 2, 149, 2, 7, 2, 3, 2, 163, 2, 5, 2, 3, 2, 457, 2, 13, 2, 3, 2, 5, 2, 73, 2, 3, 2, 127, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 5, 2, 3, 2] 1080 k (by decide +kernel) (by omega) (by change k<1200; omega)
  by_cases h1200 : k<1320
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [19, 2, 7, 2, 3, 2, 5, 2, 277, 2, 3, 2, 3, 2, 607, 2, 3, 2, 109, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 7, 2, 3, 2, 167, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 29, 2, 31, 2, 3, 2, 5, 2, 67, 2, 3, 2, 7, 2, 7, 2, 3, 2, 479, 2, 251, 2, 3, 2, 79, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 163, 2, 3, 2, 11, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2] 1200 k (by decide +kernel) (by omega) (by change k<1320; omega)
  by_cases h1320 : k<1440
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [41, 2, 661, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 37, 2, 3, 2, 43, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 61, 2, 271, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 71, 2, 3, 2, 5, 2, 347, 2, 3, 2, 103, 2, 17, 2, 3, 2, 7, 2, 17, 2, 3, 2, 563, 2, 5, 2, 3, 2, 419, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 97, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 17, 2, 5, 2, 3, 2] 1320 k (by decide +kernel) (by omega) (by change k<1440; omega)
  by_cases h1440 : k<1560
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [7, 2, 53, 2, 3, 2, 5, 2, 31, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 389, 2, 5, 2, 3, 2, 23, 2, 23, 2, 3, 2, 5, 2, 739, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 163, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 227, 2, 3, 2, 47, 2, 757, 2, 3, 2, 3, 2, 337, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 383, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 139, 2, 3, 2, 53, 2, 11, 2, 3, 2, 239, 2, 5, 2, 3, 2] 1440 k (by decide +kernel) (by omega) (by change k<1560; omega)
  by_cases h1560 : k<1680
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [397, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 787, 2, 3, 2, 89, 2, 7, 2, 3, 2, 229, 2, 5, 2, 3, 2, 137, 2, 593, 2, 3, 2, 5, 2, 103, 2, 3, 2, 233, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 3, 2, 31, 2, 3, 2, 11, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 359, 2, 3, 2, 5, 2, 829, 2, 3, 2, 269, 2, 7, 2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 5, 2, 3, 2] 1560 k (by decide +kernel) (by omega) (by change k<1680; omega)
  exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 241 [58321, 82903]) [113, 2, 11, 2, 3, 2, 5, 2, 211, 2, 3, 2, 7, 2, 19, 2, 3, 2, 3, 2, 23, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 107, 2, 3, 2, 5, 2, 13, 2, 3, 2, 613, 2, 29, 2, 3, 2, 61, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 149, 2, 3, 2, 31, 2, 53, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 509, 2, 3, 2, 5, 2, 37, 2, 3, 2, 29, 2] 1680 k (by decide +kernel) (by omega) (by change k<1784; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem table967 (k : ℕ) (hk : k<1784) : ∃ w, (fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767] k w := by
  by_cases h0 : k<120
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [0, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 83, 2, 3, 2, 23, 2, 31, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 157, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 167, 2, 3, 2, 19, 2, 5, 2, 3, 2, 3, 2, 163, 2, 3, 2, 5, 2, 5, 2, 3, 2, 43, 2, 13, 2, 3, 2, 29, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 53, 2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 23, 2, 3, 2] 0 k (by decide +kernel) (by omega) (by change k<120; omega)
  by_cases h120 : k<240
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [7, 2, 61, 2, 3, 2, 37, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 331, 2, 3, 2, 17, 2, 73, 2, 3, 2, 31, 2, 19, 2, 3, 2, 251, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 43, 2, 3, 2, 113, 2, 7, 2, 3, 2, 19, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 401, 2, 97, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 29, 2, 3, 2, 61, 2, 17, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 71, 2, 59, 2, 3, 2] 120 k (by decide +kernel) (by omega) (by change k<240; omega)
  by_cases h240 : k<360
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [3, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, 7, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 71, 2, 3, 2, 5, 2, 193, 2, 3, 2, 13, 2, 11, 2, 3, 2, 23, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 239, 2, 3, 2, 7, 2, 19, 2, 3, 2, 31, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 151, 2, 89, 2, 3, 2] 240 k (by decide +kernel) (by omega) (by change k<360; omega)
  by_cases h360 : k<480
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [491, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 503, 2, 3, 2, 5, 2, 29, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 167, 2, 5, 2, 3, 2, 241, 2, 227, 2, 3, 2, 5, 2, 211, 2, 3, 2, 7, 2, 17, 2, 3, 2, 53, 2, 37, 2, 3, 2, 3, 2, 5, 2, 3, 2, 419, 2, 73, 2, 3, 2, 5, 2, 139, 2, 3, 2, 3, 2, 19, 2, 3, 2, 11, 2, 113, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2] 360 k (by decide +kernel) (by omega) (by change k<480; omega)
  by_cases h480 : k<600
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [173, 2, 89, 2, 3, 2, 233, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 41, 2, 67, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 23, 2, 3, 2, 3, 2, 67, 2, 3, 2, 7, 2, 271, 2, 3, 2, 3, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 283, 2, 3, 2, 37, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 5, 2, 3, 2, 307, 2, 7, 2, 3, 2] 480 k (by decide +kernel) (by omega) (by change k<600; omega)
  by_cases h600 : k<720
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [43, 2, 757, 2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 97, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 3, 2, 37, 2, 3, 2, 5, 2, 349, 2, 3, 2, 17, 2, 151, 2, 3, 2, 71, 2, 331, 2, 3, 2, 7, 2, 5, 2, 3, 2, 157, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 43, 2, 3, 2, 3, 2, 11, 2, 3, 2, 229, 2, 5, 2, 3, 2, 3, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 179, 2, 3, 2] 600 k (by decide +kernel) (by omega) (by change k<720; omega)
  by_cases h720 : k<840
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [3, 2, 7, 2, 3, 2, 59, 2, 5, 2, 3, 2, 199, 2, 367, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 373, 2, 3, 2, 7, 2, 47, 2, 3, 2, 17, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 67, 2, 107, 2, 3, 2, 11, 2, 223, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 149, 2, 3, 2, 5, 2, 5, 2, 3, 2, 239, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 641, 2, 5, 2, 3, 2, 599, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 433, 2, 3, 2] 720 k (by decide +kernel) (by omega) (by change k<840; omega)
  by_cases h840 : k<960
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [13, 2, 421, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 523, 2, 3, 2, 5, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 3, 2, 73, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 241, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 7, 2, 3, 2, 47, 2, 19, 2, 3, 2, 421, 2, 5, 2, 3, 2, 11, 2, 41, 2, 3, 2, 5, 2, 5, 2, 3, 2, 647, 2, 17, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 61, 2, 13, 2, 3, 2, 5, 2, 53, 2, 3, 2, 3, 2, 11, 2, 3, 2] 840 k (by decide +kernel) (by omega) (by change k<960; omega)
  by_cases h960 : k<1080
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [7, 2, 59, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 587, 2, 157, 2, 3, 2, 23, 2, 31, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 251, 2, 3, 2, 5, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 773, 2, 691, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 577, 2, 3, 2, 3, 2, 79, 2, 3, 2, 53, 2, 5, 2, 3, 2, 17, 2, 61, 2, 3, 2, 5, 2, 853, 2, 3, 2, 13, 2, 29, 2, 3, 2] 960 k (by decide +kernel) (by omega) (by change k<1080; omega)
  by_cases h1080 : k<1200
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [31, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 547, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 139, 2, 3, 2, 43, 2, 5, 2, 3, 2, 941, 2, 131, 2, 3, 2, 5, 2, 17, 2, 3, 2, 29, 2, 71, 2, 3, 2, 1039, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 41, 2, 3, 2, 17, 2, 179, 2, 3, 2, 7, 2, 173, 2, 3, 2, 11, 2, 5, 2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 89, 2, 97, 2, 3, 2] 1080 k (by decide +kernel) (by omega) (by change k<1200; omega)
  by_cases h1200 : k<1320
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [127, 2, 43, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 607, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2, 13, 2, 3, 2, 151, 2, 631, 2, 3, 2, 17, 2, 5, 2, 3, 2, 3, 2, 139, 2, 3, 2, 5, 2, 991, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 113, 2, 3, 2, 5, 2, 7, 2, 3, 2, 883, 2, 59, 2, 3, 2] 1200 k (by decide +kernel) (by omega) (by change k<1320; omega)
  by_cases h1320 : k<1440
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [19, 2, 661, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 181, 2, 3, 2, 3, 2, 673, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 593, 2, 31, 2, 3, 2, 5, 2, 47, 2, 3, 2, 11, 2, 859, 2, 3, 2, 7, 2, 691, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 827, 2, 3, 2, 23, 2, 41, 2, 3, 2, 3, 2, 13, 2, 3, 2, 541, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 61, 2, 3, 2, 19, 2, 7, 2, 3, 2] 1320 k (by decide +kernel) (by omega) (by change k<1440; omega)
  by_cases h1440 : k<1560
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [11, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 31, 2, 127, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 1093, 2, 3, 2, 17, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 29, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 751, 2, 3, 2, 7, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 179, 2, 79, 2, 3, 2, 113, 2, 37, 2, 3, 2, 673, 2, 5, 2, 3, 2, 13, 2, 191, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 389, 2, 3, 2] 1440 k (by decide +kernel) (by omega) (by change k<1560; omega)
  by_cases h1560 : k<1680
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 787, 2, 3, 2, 5, 2, 5, 2, 3, 2, 97, 2, 19, 2, 3, 2, 7, 2, 199, 2, 3, 2, 109, 2, 5, 2, 3, 2, 73, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 157, 2, 11, 2, 3, 2, 13, 2, 743, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 7, 2, 3, 2, 479, 2, 41, 2, 3, 2, 29, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 211, 2, 3, 2] 1560 k (by decide +kernel) (by omega) (by change k<1680; omega)
  exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 967 [1933, 680767]) [23, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 1033, 2, 3, 2, 283, 2, 67, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 41, 2, 7, 2, 3, 2, 257, 2, 17, 2, 3, 2, 47, 2, 5, 2, 3, 2, 947, 2, 37, 2, 3, 2, 5, 2, 239, 2, 3, 2, 137, 2, 227, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2] 1680 k (by decide +kernel) (by omega) (by change k<1784; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem table233047 (k : ℕ) (hk : k<704) : ∃ w, (fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 233047 [7457503, 20042041, 80168167] k w := by
  by_cases h0 : k<120
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 233047 [7457503, 20042041, 80168167]) [0, 2, 89, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 1951, 2, 3, 2, 3, 2, 7, 2, 3, 2, 37, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 53, 2, 3, 2, 3, 2, 5, 2, 3, 2, 163, 2, 607, 2, 3, 2, 5, 2, 2069, 2, 3, 2, 19, 2, 0, 2, 3, 2, 23, 2, 191, 2, 3, 2, 7, 2, 5, 2, 3, 2, 113, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 17, 2, 3, 2] 0 k (by decide +kernel) (by omega) (by change k<120; omega)
  by_cases h120 : k<240
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 233047 [7457503, 20042041, 80168167]) [13, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 677, 2, 67, 2, 3, 2, 5, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, 7, 2, 3, 2, 503, 2, 5, 2, 3, 2, 43, 2, 41, 2, 3, 2, 5, 2, 5, 2, 3, 2, 61, 2, 5231, 2, 3, 2, 7, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 3, 2, 139, 2, 3, 2, 11, 2, 53, 2, 3, 2, 59, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 5, 2, 3, 2, 727, 2, 7, 2, 3, 2] 120 k (by decide +kernel) (by omega) (by change k<240; omega)
  by_cases h240 : k<360
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 233047 [7457503, 20042041, 80168167]) [109, 2, 29, 2, 3, 2, 197, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 7, 2, 3, 2, 631, 2, 1523, 2, 3, 2, 11, 2, 5, 2, 3, 2, 103, 2, 67, 2, 3, 2, 5, 2, 523, 2, 3, 2, 6571, 2, 61, 2, 3, 2, 29, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 1487, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 37, 2, 3, 2, 3, 2, 1109, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 89, 2, 3, 2] 240 k (by decide +kernel) (by omega) (by change k<360; omega)
  by_cases h360 : k<480
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 233047 [7457503, 20042041, 80168167]) [6163, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 547, 2, 1747, 2, 3, 2, 5, 2, 13, 2, 3, 2, 193, 2, 11, 2, 3, 2, 7, 2, 1627, 2, 3, 2, 271, 2, 5, 2, 3, 2, 239, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 821, 2, 29, 2, 3, 2, 43, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 5, 2, 1033, 2, 3, 2, 7, 2, 619, 2, 3, 2] 360 k (by decide +kernel) (by omega) (by change k<480; omega)
  by_cases h480 : k<600
  · exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 233047 [7457503, 20042041, 80168167]) [71, 2, 241, 2, 3, 2, 53, 2, 5, 2, 3, 2, 3, 2, 4049, 2, 3, 2, 5, 2, 79, 2, 3, 2, 23, 2, 41, 2, 3, 2, 13, 2, 839, 2, 3, 2, 7, 2, 5, 2, 3, 2, 10631, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1091, 2, 13, 2, 3, 2, 11, 2, 271, 2, 3, 2, 397, 2, 5, 2, 3, 2, 67, 2, 113, 2, 3, 2, 5, 2, 5, 2, 3, 2, 1117, 2, 911, 2, 3, 2, 59, 2, 7, 2, 3, 2, 859, 2, 5, 2, 3, 2, 433, 2, 11, 2, 3, 2, 5, 2, 29, 2, 3, 2, 2671, 2, 23, 2, 3, 2] 480 k (by decide +kernel) (by omega) (by change k<600; omega)
  exact check_block ((fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) 233047 [7457503, 20042041, 80168167]) [7, 2, 179, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 79, 2, 3, 2, 157, 2, 5, 2, 3, 2, 7, 2, 137, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 7, 2, 3, 2, 17, 2, 61, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 5801, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 73, 2, 13, 2, 3, 2, 31, 2, 5, 2, 3, 2, 3, 2] 600 k (by decide +kernel) (by omega) (by change k<704; omega)

/- The period proof for 241 is from @CBaquero’s registered R2.H2.R1 sibling. -/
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






set_option maxRecDepth 8000 in
theorem finite_source {P : Finset ℕ} {p d K : ℕ} {A : List ℕ}
    (prime : p.Prime) (hd : d∣p+1) (bound : p<d*K-1)
    (table : ∀ k<K, ∃ w, (fun (d : ℕ) (allowed : List ℕ) (k w : ℕ) => let p:=d*k-1;   p<2 ∨ p∈allowed ∨ (1<w ∧ w<p ∧ w∣p) ∨     (307<p ∧ w∈([3,5,7,31,61] : List ℕ) ∧ w∣p+1) ∨     (1<w ∧ w<43999 ∧ w∣p+1 ∧ Nat.gcd w (161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ)=1) ∨     (w∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ) ∧ w*w∣p+1)) d A k w)
    (occ : 307<p → ∀ w∈([3,5,7,31,61] : List ℕ), ¬w∣p+1)
    (close : ∀ q : ℕ, q.Prime → q≠2 → q≠11 → q∣p+1 → q∈P ∧ ¬q*q∣p+1)
    (cl : ∀ q ∈ P, q<43999 → q∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ)) : p∈A := by
  obtain ⟨k,hk⟩ := hd
  have hklt : k<K := by
    by_contra! con
    have := Nat.mul_le_mul_left d con
    omega
  obtain ⟨w,hw⟩ := table k hklt
  have hpr : ∀ q∈([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ), Nat.Prime q ∧ q≠2 ∧ q≠11 := by
    simp only [List.forall_mem_cons]
    norm_num
  have mult : ∀ q∈(2::11::([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ)), q∣(161529955355963888061424730684799035532844653898016165694938978068651898506097531027715370676400749657881613753566459726272458895584647841198751202543025842654770 : ℕ) := by
    decide +kernel
  dsimp only at hw
  rw [show d*k-1=p by omega] at hw
  rcases hw with low|h|⟨h1,h2,hw⟩|⟨hp,hmem,wdiv⟩|⟨h1,hlo,wdiv,g⟩|⟨hmem,wdiv⟩
  · have := prime.two_le; omega
  · exact h
  · rcases (Nat.dvd_prime prime).mp hw with hh|hh <;> omega
  · exact (occ hp _ hmem wdiv).elim
  · let q:=w.minFac
    have qd : q∣w := Nat.minFac_dvd _
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have qx : q∉(2::11::([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ)) := by
      intro mem
      have hh := Nat.dvd_gcd qd (mult q mem)
      rw [g] at hh
      exact qp.ne_one (Nat.dvd_one.mp hh)
    have q2 : q≠2 := fun h => qx (h ▸ List.mem_cons_self)
    have q11 : q≠11 := fun h => qx (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have qP := (close q qp q2 q11 (qd.trans wdiv)).1
    have qlo : q<43999 := (Nat.minFac_le (by omega)).trans_lt hlo
    exact (qx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cl _ qP qlo)))).elim
  · obtain ⟨pr,h2,h11⟩ := hpr w hmem
    have hdw : w∣p+1 := (dvd_mul_right w w).trans wdiv
    exact ((close w pr h2 h11 hdw).2 wdiv).elim

theorem spectra {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (hm : 12 ≤ m) (he : 6 ≤ e) (h4 : m%4=2) (he4 : e%4=2) :
    ∀ p∈P, (241∣p+1 → (fun (p : ℕ) => p=58321 ∨ p=82903 ∨ 429943≤p) p) ∧ (967∣p+1 → (fun (p : ℕ) => p=1933 ∨ p=680767 ∨ 1725127≤p) p) ∧
      (241∣p+1 → 967∣p+1 → (fun (p : ℕ) => p=7457503 ∨ p=20042041 ∨ p=80168167 ∨ 164065087≤p) p) := by
  have rules := source_rules hP E h4 he4
  have cl := global_candidates hP no11 no13 rules
  obtain ⟨_,ys⟩ := must_primes hP no11 no13 E hm he h4 he4
  obtain ⟨_,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have uniq := s3 7 (by decide) (by decide) (by decide)
  intro p hp
  have occupied' (size : 307<p) (w : ℕ) (hw : w∈([3,5,7,31,61] : List ℕ)) (d : w∣p+1) : False := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · have := (rules p hp 3 (by decide) (by decide) (by decide) d).2.1.1 rfl; omega
    · exact (rules p hp 5 (by decide) (by decide) (by decide) d).2.1.2.2.1 rfl
    · rcases ys with hy|hy
      · have := uniq p hp 223 hy d (by decide); omega
      · have := uniq p hp 307 hy d (by decide); omega
    · have := (rules p hp 31 (by decide) (by decide) (by decide) d).2.1.2.1 rfl; omega
    · exact (rules p hp 61 (by decide) (by decide) (by decide) d).2.1.2.2.2 rfl
  have close (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h11 : q≠11) (d : q∣p+1) :=
    And.intro (rules p hp q hq h2 h11 d).1 (rules p hp q hq h2 h11 d).2.2
  refine ⟨?_,?_,?_⟩
  · intro h
    by_cases lb : 429943≤p
    · exact Or.inr (Or.inr lb)
    · have sm := finite_source (hP p hp).1 h (by omega : p<241*1784-1) table241 occupied' close cl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
      exact sm.imp_right Or.inl
  · intro h
    by_cases lb : 1725127≤p
    · exact Or.inr (Or.inr lb)
    · have sm := finite_source (hP p hp).1 h (by omega : p<967*1784-1) table967 occupied' close cl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
      exact sm.imp_right Or.inl
  · intro h1 h2
    have cop : Nat.Coprime 241 967 := by decide
    have d := cop.mul_dvd_of_dvd_of_dvd h1 h2
    change 233047∣p+1 at d
    by_cases lb : 164065087≤p
    · exact Or.inr (Or.inr (Or.inr lb))
    · have sm := finite_source (hP p hp).1 d (by omega : p<233047*704-1) table233047 occupied' close cl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
      exact sm.imp_right (fun x => x.imp_right Or.inl)

theorem no_seed967 (b t : ℕ) (ht : t%4=2) : ¬967∣b^t+1 := by
  let _ : Fact (Nat.Prime 967) := ⟨by norm_num⟩
  intro hd
  have eq : t=t/2*2 := by omega
  rw [eq,pow_mul] at hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz) (by decide)

theorem has_supplier {P : Finset ℕ} {m e c : ℕ} (hc : c∈P) (prime : c.Prime)
    (hb : ¬c∣2^m+1) (hz : ¬c∣11^e+1)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) :
    ∃ p∈P, c∣p+1 := by
  have hd : c ∣ (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) := E ▸
    (Finset.dvd_prod_of_mem (fun p : ℕ => p) hc).mul_left _
  rcases prime.dvd_mul.mp hd with h|h
  · rcases prime.dvd_mul.mp h with h|h
    · exact (hb h).elim
    · exact (hz (by simpa only [add_comm] using h)).elim
  · exact (Prime.dvd_finsetProd_iff prime.prime _).mp h





private theorem two_le_of_pos_ne_one {a : ℕ} (hp : 0<a) (hn : a≠1) : 2≤a := by omega

theorem donor_spectrum_of_present {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : 12 ≤ padicValNat 2 n) (h13 : ¬13∣n)
    (h241 : 241∣n) (h967 : 967∣n) : (fun (n : ℕ) => (∃ p, (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n 241 p) ∧ (∃ p, (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n 967 p) ∧   (∀ p, (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n 241 p → (fun (p : ℕ) => p=58321 ∨ p=82903 ∨ 429943≤p) p) ∧ (∀ p, (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n 967 p → (fun (p : ℕ) => p=1933 ∨ p=680767 ∨ 1725127≤p) p) ∧   (∀ p, (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n 241 p → (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n 967 p → (fun (p : ℕ) => p=7457503 ∨ p=20042041 ∨ p=80168167 ∨ 164065087≤p) p)) n := by
  classical
  let m := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  have hzn : 11 ∣ n := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 11 → n.factorization r = 1 := by
    intro r hr hr2 hr11
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (two_le_of_pos_ne_one hpos hne)
    exact hr11 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self _)
  have mem {p : ℕ} (hp : p∈P) : p∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have no13 : 13 ∉ P := fun hp => h13 (mem hp)
  have mem' {p : ℕ} (pp : p.Prime) (d : p∣n) (n2 : p≠2) (n11 : p≠11) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pp,d,h.2.ne'⟩⟩,
      fun hx => n11 (Finset.mem_singleton.mp hx)⟩
  have dm {c p : ℕ} (d : (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n c p) : p∈P := by
    obtain ⟨pp,pd,p1,_⟩ := d
    apply mem' pp pd
    · rintro rfl
      rw [Nat.factorization_def n Nat.prime_two] at p1
      exact (Nat.ne_of_gt ((by decide : 1<12).trans_le hm)) p1
    · rintro rfl
      exact (Nat.ne_of_gt ((by decide : 1<6).trans_le h6)) p1
  have mk {c p : ℕ} (hp : p∈P) (dvd : c∣p+1) : (fun (n c p : ℕ) => p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ c∣p+1) n c p :=
    ⟨(hP p hp).1,mem hp,hs p (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
      (hP p hp).2 (fun eq => no11 (eq ▸ hp)),dvd⟩
  have pr1 : Nat.Prime 241 := by norm_num
  have pr2 : Nat.Prime 967 := by norm_num
  obtain ⟨p,hp,hp'⟩ := has_supplier (mem' pr1 h241 (by decide) (by decide)) pr1
    (outside_seed_241 h4).1 (outside_seed_241 he4).2 E
  obtain ⟨q,hq,hq'⟩ := has_supplier (mem' pr2 h967 (by decide) (by decide)) pr2
    (no_seed967 _ _ h4) (no_seed967 _ _ he4) E
  have sp := spectra hP no11 no13 E hm h6 h4 he4
  exact ⟨⟨p,mk hp hp'⟩,⟨q,mk hq hq'⟩,fun r d => (sp r (dm d)).1 d.2.2.2,
    fun r d => (sp r (dm d)).2.1 d.2.2.2,
    fun r d d' => (sp r (dm d)).2.2 d.2.2.2 d'.2.2.2⟩

end ElevenDonors

namespace ElevenSupport
open Finset

/-- Each distinct simple prime above 11 contributes at least one factor of 2
to the unitary divisor product. Thus a bounded binary exponent controls their
number without restrictions on the exponent of 11. -/
theorem small_binary {n : ℕ} (hn : n≠0)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) :
    (n.primeFactors.filter fun p => 11<p ∧ n.factorization p=1).card ≤ padicValNat 2 n + 1 := by
  let P := n.primeFactors.filter fun p => 11<p ∧ n.factorization p=1
  let cost (p : ℕ) := (1+p^n.factorization p).factorization 2
  have pay (p : ℕ) (hp : p∈P) : 1 ≤ cost p := by
    obtain ⟨hmem,hbig,he⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hmem
    have hd : 2 ∣ 1+p^n.factorization p := by
      obtain ⟨a,ha⟩ := pr.odd_of_ne_two (by omega)
      rw [he,pow_one]; exact ⟨a+1,by omega⟩
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) hd
  have allcost : ∑ p ∈ n.primeFactors, cost p = (2*n).factorization 2 := by
    unfold cost
    rw [←Nat.factorization_prod_apply (by intros; omega),balance]
  calc P.card = ∑ _p ∈ P, 1 := by simp
       _ ≤ ∑ p ∈ P, cost p := sum_le_sum pay
       _ ≤ ∑ p ∈ n.primeFactors, cost p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
       _ = (2*n).factorization 2 := allcost
       _ = padicValNat 2 n + 1 := by
           rw [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
             Nat.prime_two.factorization,Finsupp.single_eq_same,Nat.factorization_def n Nat.prime_two]
           omega

end ElevenSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    16 ≤ padicValNat 2 n → 241 ∣ n → 967 ∣ n → (223 ∣ n ∨ (307 ∣ n ∧ 613 ∣ n)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 241 ∣ p+1 ∧ 967 ∣ p+1 ∧
      (p=7457503 ∨ p=20042041 ∨ p=80168167 ∨ 164065087≤p)) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    16 ≤ padicValNat 2 n → 241 ∣ n → 967 ∣ n → (223 ∣ n ∨ (307 ∣ n ∧ 613 ∣ n)) →
    (∃ p q : ℕ, p≠q ∧ p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧
      (p=58321 ∨ p=82903 ∨ 429943≤p) ∧
      q.Prime ∧ q ∣ n ∧ n.factorization q=1 ∧ 967 ∣ q+1 ∧
      (q=1933 ∨ q=680767 ∨ 1725127≤q)) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨b₁,h₁⟩ ⟨b₂,h₂⟩
  refine ⟨max 16 (max b₁ b₂), ?_⟩
  intro n hn unique he he4 hm4 hm20 hm28 h7 h13 avoid
  by_cases large : 16 ≤ padicValNat 2 n
  · obtain ⟨h241,h967,cases⟩ := ElevenForest.forced_support hn unique he he4 hm4 large h13
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩,sp,sq,spq⟩ :=
      ElevenDonors.donor_spectrum_of_present hn unique he he4 hm4 ((by decide : 12≤16).trans large) h13 h241 h967
    by_cases same : p=q
    · subst q
      apply (h₁ n hn unique he he4 hm4 hm20 hm28 h7 h13 avoid large h241 h967 cases ?_).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      exact ⟨p,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hq.2.2.2,spq p hp hq⟩
    · apply (h₂ n hn unique he he4 hm4 hm20 hm28 h7 h13 avoid large h241 h967 cases ?_).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      exact ⟨p,q,same,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,sp p hp,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,sq q hq⟩
  · have small := ElevenSupport.small_binary hn.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    exact small.trans ((show padicValNat 2 n+1≤16 by omega).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3
