import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3

/-! Composite-exponent exclusion by @ryansolves. Divisor forest from @wtho704, commit 6828895afecb0787ff4acc0b1ff3f6c0f678aed1, building on @CataP97 (#50118), @ChristFollower873461, and @studer. Finite prime-window bounds adapt @aroth01 (#42246). -/

/-!
Odd binary exponents in the exponent-eleven branch of Erdős 1052.

For a unitary perfect number with 3 its sole repeated odd prime, v₃(n)=11 and
odd a=v₂(n), the total length of the prime factorization of a is at most three.
The proof also works directly for the stripped balance, with no lower cutoff,
sieve hypothesis or assumption on the number of roots. It bounds B-smooth
exponents by B³ and eliminates the saturated case in proposal #50118.

For consecutive divisor prefixes d and dr, let e=dr-d. A stage with no
ternary charge and exactly e twos would have gain
2^e*(2^d+1)/(2^(d+e)+1). All vertices would exceed 2^d. The only possible
leaves are Mersenne primes with distinct odd exponents at least d+2. The tail
product bound 3*2^d/(3*2^d-2) is strictly smaller than the required gain.

Writing alpha and beta for the two charges, every stage satisfies
8e + 2 + 2[5 occurs in the stage] ≤ 8 alpha + 13 beta. The exact total
charges are a-12 and 8. The required vertex 5 occurs in precisely one stage. With three prime factors
the inequality is an equality at every stage; its ternary charge equals two
or four according as it omits or contains 5.

The divisor-prefix decomposition and charge allowance are adapted from @CataP97
in PR #50118. The exact ternary ledger is due to @ChristFollower873461. The
mandatory-five estimate is reproduced from @studer's merged sibling reduction.
The path inequality and normalized support use the existing reduction chain.
-/
-- uses note #240556
-- uses note #229452
-- Credit: @wtho704

namespace E1052ForestStages
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound two_mul_le B_step one_add_le_B two_pow_of_no_odd_prime)


/-- A finite product over distinct Mersenne leaves, keeping the gap between odd exponents. -/
theorem tail_product (L : Finset ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hL : ∀ q ∈ L, ∃ k : ℕ, Odd k ∧ d+2 ≤ k ∧ q+1=2^k) :
    ∏ q ∈ L, (((q:ℚ)+1)/(q-1)) ≤ 3*2^d/(3*2^d-2) := by
  classical
  induction L using Finset.strongInduction generalizing d with
  | H L ih =>
    have hX : (2:ℚ) ≤ 2^d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd
    by_cases hn : L.Nonempty
    · let l := L.min' hn
      have hl : l ∈ L := Finset.min'_mem _ _
      obtain ⟨k,hko,hdk,hlk⟩ := hL l hl
      have hTail : ∀ t ∈ L.erase l, ∃ j : ℕ, Odd j ∧ k+2 ≤ j ∧ t+1=2^j := by
        intro t ht
        obtain ⟨htl,htL⟩ := Finset.mem_erase.mp ht
        obtain ⟨j,hjo,_,htj⟩ := hL t htL
        have hlt : l < t := lt_of_le_of_ne (Finset.min'_le _ _ htL) (Ne.symm htl)
        have hp : (2:ℕ)^k < 2^j := by omega
        have hkj : k < j := by_contra fun hh => (not_le_of_gt hp) (Nat.pow_le_pow_right (by decide) (by omega))
        obtain ⟨u,hu⟩ := hko
        obtain ⟨v,hv⟩ := hjo
        exact ⟨j,⟨v,hv⟩,by omega,htj⟩
      have hT := ih (L.erase l) (Finset.erase_ssubset hl) k (by omega) hTail
      have hlq : (l:ℚ)+1 = 2^k := by exact_mod_cast hlk
      have hY : 4*(2:ℚ)^d ≤ 2^k := by
        calc
          _ = (2:ℚ)^(d+2) := by rw [pow_add]; ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hdk
      have pos : 0 < (l:ℚ)-1 := by linarith
      rw [← Finset.mul_prod_erase L (fun q : ℕ => ((q:ℚ)+1)/(q-1)) hl]
      calc
        _ ≤ (((l:ℚ)+1)/(l-1))*(3*2^k/(3*2^k-2)) := by
          exact mul_le_mul_of_nonneg_left hT (div_nonneg (by positivity) pos.le)
        _ = ((2:ℚ)^k/(2^k-2))*(3*2^k/(3*2^k-2)) := by
          rw [← hlq]; ring
        _ ≤ _ := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (show 0 ≤ (2:ℚ)^k by positivity) (sub_nonneg.mpr hY)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty, le_div_iff₀ (by linarith)]
      linarith

/-- If the descendants never use a factor of three, their entire weight is bounded by the
Mersenne leaves. The threshold arises from a hypothetical zero-charge divisor stage. -/
theorem pure_upper (C : Finset ℕ) (d : ℕ) (hd : 5 ≤ d) (ho : Odd d)
    (pr : ∀ p ∈ C, Nat.Prime p ∧ 3 < p)
    (closed : ∀ p ∈ C, (p+1).primeFactors.filter (3 < ·) ⊆ C)
    (unique : ∀ p ∈ C, ∀ t ∈ C, ∀ z ∈ (p+1).primeFactors.filter (3 < ·),
      z ∈ (t+1).primeFactors.filter (3 < ·) → p=t)
    (pure : ∀ p ∈ C, ¬3 ∣ p+1)
    (large : ∀ p ∈ C, 2^d < p) :
    ∏ p ∈ C, (1+1/(p:ℚ)) ≤ 3*2^d/(3*2^d-2) := by
  classical
  let kids (p : ℕ) := (p+1).primeFactors.filter (3 < ·)
  let g (p : ℕ) := if h : (kids p).Nonempty then (kids p).min' h else 1
  have gm {p : ℕ} (h : g p ∈ C) : g p ∈ kids p := by
    by_cases n : (kids p).Nonempty
    · simpa [g,n] using min'_mem (kids p) n
    · have := (pr _ h).2
      simp [g,n] at this
  have half {p : ℕ} (hp : p ∈ C) (h : g p ∈ C) : 2*g p ≤ p+1 := by
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp (gm h)
    have cp := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    exact two_mul_le cp (by omega) (pr p hp).1 (by have := (pr p hp).2; omega) dv
  refine (path_bound g (fun p => ((p:ℚ)+1)/(p-1)) C.card C rfl
    (fun p hp => (pr p hp).1.pos) (fun p hp h => by have := half hp h; have := (pr _ h).2; omega)
    (fun p hp t ht hg eq => unique p hp t ht _ (gm hg) (eq ▸ gm (eq ▸ hg)))
    (fun p hp => one_add_le_B (pr p hp).1.two_le)
    (fun p hp hg => B_step (pr _ hg).1.two_le (half hp hg))).trans ?_
  apply tail_product _ d (by omega)
  intro q hq
  obtain ⟨hq,hl⟩ := mem_filter.mp hq
  have empty : ¬(kids q).Nonempty := by
    intro hh
    apply hl
    apply closed q hq
    change g q ∈ kids q
    simpa only [g,dif_pos hh] using min'_mem (kids q) hh
  have hpow : ∃ k : ℕ, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro t ht ht2 hdiv
    by_cases h3 : t=3
    · exact pure q hq (h3 ▸ hdiv)
    · apply empty
      have := ht.two_le
      exact ⟨t, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht,hdiv,Nat.succ_ne_zero _⟩, by omega⟩⟩
  obtain ⟨k,hk⟩ := hpow
  have hm : mersenne k = q := by unfold mersenne; omega
  have pk : k.Prime := Nat.Prime.of_mersenne (hm ▸ (pr q hq).1)
  have lt : d < k := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    have := large q hq
    omega
  have ko := pk.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := ko
  exact ⟨k,⟨v,hv⟩,by omega,hk⟩

end E1052ForestStages


namespace E1052ForestStages
open Finset

theorem balance_ratio {C : Finset ℕ} {x B : ℕ} (pr : ∀ p ∈ C, 0 < p)
    (h : x*(∏ p ∈ C, (p+1))=B*(∏ p ∈ C, p)) :
    (∏ p ∈ C, (1+1/(p:ℚ)))*(x:ℚ) = B := by
  have hP : 0 < ∏ p ∈ C, (p:ℚ) := prod_pos fun p hp => by exact_mod_cast pr p hp
  have hc : (x:ℚ)*(∏ p ∈ C, ((p:ℚ)+1))=(B:ℚ)*(∏ p ∈ C, (p:ℚ)) := by
    have eq := congrArg (fun v : ℕ => (v:ℚ)) h
    push_cast at eq
    exact eq
  have hG : (∏ p ∈ C, (1+1/(p:ℚ))) = (∏ p ∈ C, ((p:ℚ)+1))/(∏ p ∈ C, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hq : 0 < (p:ℚ) := by exact_mod_cast pr p hp
    field_simp
  rw [hG,div_mul_eq_mul_div,div_eq_iff hP.ne']
  linarith

theorem factor_le_gain {C : Finset ℕ} {q : ℕ} (hq : q ∈ C) :
    1+1/(q:ℚ) ≤ ∏ p ∈ C, (1+1/(p:ℚ)) := by
  rw [← Finset.mul_prod_erase C (fun p : ℕ => 1+1/(p:ℚ)) hq]
  have h : (1:ℚ) ≤ ∏ p ∈ C.erase q, (1+1/(p:ℚ)) :=
    Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
  exact le_mul_of_one_le_right (by positivity) h

/-- The quotient of two odd binary seeds cannot support a zero ternary charge at the
dyadic exponent that the quotient straddles. -/
theorem no_free_stage {C : Finset ℕ} {d e x : ℕ} (hd : 5 ≤ d) (ho : Odd d) (he : 3 ≤ e)
    (pr : ∀ p ∈ C, Nat.Prime p ∧ 3 < p)
    (closed : ∀ p ∈ C, (p+1).primeFactors.filter (3 < ·) ⊆ C)
    (unique : ∀ p ∈ C, ∀ t ∈ C, ∀ z ∈ (p+1).primeFactors.filter (3 < ·),
      z ∈ (t+1).primeFactors.filter (3 < ·) → p=t)
    (pure : ∀ p ∈ C, ¬3 ∣ p+1)
    (hx : (2^d+1)*x=2^(d+e)+1)
    (bal : x*(∏ p ∈ C, (p+1))=2^e*(∏ p ∈ C, p)) : False := by
  let X : ℚ := 2^d
  let Z : ℚ := 2^e
  let G : ℚ := ∏ p ∈ C, (1+1/(p:ℚ))
  have hX : 32 ≤ X := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd
  have hZ : 8 ≤ Z := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) he
  have hqx : (X+1)*(x:ℚ)=X*Z+1 := by
    dsimp only [X,Z]
    rw [← pow_add]
    exact_mod_cast hx
  have hbal : G*(x:ℚ)=Z := by
    simpa only [G,Z,Nat.cast_pow,Nat.cast_ofNat] using
      (balance_ratio (fun p hp => (pr p hp).1.pos) bal)
  have eq : G*(X*Z+1)=Z*(X+1) := by
    rw [← hqx,← hbal]; ring
  have den : 0 < X*Z+1 := by nlinarith [mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ Z by linarith)]
  have exactG := (eq_div_iff den.ne').mpr eq
  have strict : G < (X+1)/X := by
    rw [exactG,div_lt_div_iff₀ den (by linarith)]
    nlinarith
  have large (p : ℕ) (hp : p ∈ C) : 2^d < p := by
    by_contra! hn
    have small : (p:ℚ) ≤ X := by dsimp only [X]; exact_mod_cast hn
    have pos : 0 < (p:ℚ) := by exact_mod_cast (pr p hp).1.pos
    have g := factor_le_gain hp
    change 1+1/(p:ℚ) ≤ G at g
    have h := (one_div_le_one_div_of_le pos small)
    have xx : (X+1)/X=1+1/X := by field_simp [show X ≠ 0 by linarith]
    rw [xx] at strict
    linarith
  have upper := pure_upper C d hd ho pr closed unique pure large
  change G ≤ 3*X/(3*X-2) at upper
  rw [exactG,div_le_div_iff₀ den (by linarith)] at upper
  nlinarith [mul_nonneg (show 0 ≤ X-2 by linarith) (show 0 ≤ Z-8 by linarith)]

/-- Every divisor stage of total gain below two needs at least one factor of three:
a forest with only Mersenne leaves cannot balance an odd binary seed quotient at
any dyadic power. -/
theorem positive_ternary_stage {C : Finset ℕ} {d e x alpha : ℕ}
    (hd : 5 ≤ d) (ho : Odd d) (he : 3 ≤ e)
    (pr : ∀ p ∈ C, Nat.Prime p ∧ 3 < p)
    (closed : ∀ p ∈ C, (p+1).primeFactors.filter (3 < ·) ⊆ C)
    (unique : ∀ p ∈ C, ∀ t ∈ C, ∀ z ∈ (p+1).primeFactors.filter (3 < ·),
      z ∈ (t+1).primeFactors.filter (3 < ·) → p=t)
    (hx : (2^d+1)*x=2^(d+e)+1)
    (bal : x*(∏ p ∈ C,(p+1))=2^alpha*(∏ p ∈ C,p))
    (cap : (∏ p ∈ C,(1+1/(p:ℚ))) < 2) :
    ∃ p ∈ C, 3 ∣ p+1 := by
  by_contra! pure
  let X : ℚ := 2^d
  let Z : ℚ := 2^e
  let A : ℚ := 2^alpha
  let G : ℚ := ∏ p ∈ C,(1+1/(p:ℚ))
  have hX : 32 ≤ X := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd
  have hZ : 8 ≤ Z := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) he
  have hqx : (X+1)*(x:ℚ)=X*Z+1 := by
    dsimp only [X,Z]
    rw [← pow_add]
    exact_mod_cast hx
  have hg : G*(x:ℚ)=A := by
    simpa only [G,A,Nat.cast_pow,Nat.cast_ofNat] using (balance_ratio (fun p hp => (pr p hp).1.pos) bal)
  have xx : 0 ≤ (x:ℚ) := by positivity
  have lo : Z < 2*(x:ℚ) := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_left bad (show 0 ≤ X by linarith),
      mul_nonneg (show 0 ≤ X-1 by linarith) xx]
  have hi : (x:ℚ) < Z := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_left bad (show 0 ≤ X by linarith)]
  have one : 1 ≤ G := Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
  have lower : (x:ℚ) ≤ A := by rw [← hg]; exact le_mul_of_one_le_left xx one
  have upper : A < 2*(x:ℚ) := by
    rw [← hg]
    exact mul_lt_mul_of_pos_right cap (by linarith)
  have eq : alpha=e := by
    rcases lt_trichotomy alpha e with lt | same | gt
    · have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show alpha+1 ≤ e by omega)
      rw [pow_succ] at pw
      change A*2 ≤ Z at pw
      linarith
    · exact same
    · have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show e+1 ≤ alpha by omega)
      rw [pow_succ] at pw
      change Z*2 ≤ A at pw
      linarith
  rw [eq] at bal
  exact no_free_stage hd ho he pr closed unique pure hx bal

end E1052ForestStages


namespace E1052DivisorForestFive

open Finset

private lemma small_roots : ∀ q : Fin 139, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 17 →
    3 ∣ q.val + 1 → (∀ r ∈ (q.val+1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 11 ∨ q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

private lemma regular_leaf {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h17 : q ≠ 17)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
    (a : q ≠ 11) (b : q ≠ 23) (c : q ≠ 47) :
    ((q:ℚ)+1)/(q-1:ℚ) ≤ (70/69:ℚ)^((q+1).factorization 3) := by
  by_cases hbig : 139 ≤ q
  · have hq' : (139:ℚ) ≤ q := by exact_mod_cast hbig
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    calc _ ≤ 70/69 := by apply (div_le_iff₀ (by linarith : (0:ℚ) < q-1)).mpr; linarith
         _ = (70/69:ℚ)^1 := by ring
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have h := small_roots ⟨q,by omega⟩ hq h2 h5 h17 h3 hs
    change q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 at h
    rcases h with h | h | h | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · decide +kernel
    · decide +kernel
    · decide +kernel

/-- The eight available factors of three pay for all non-Mersenne leaves. The
three small leaves have individual corrections to the common per-factor charge. -/
theorem three_leaf_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ S, (((q:ℚ)+1)/(q-1:ℚ)) ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
  let t : ℚ := 70/69
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := (((p:ℚ)+1)/(p-1:ℚ))/t
  have hunit : 1 ≤ t := by norm_num [t]
  have hfix : ∀ p ∈ ({11,23,47} : Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [correction,t]
  have hq (q : ℕ) (hq : q ∈ S) : (((q:ℚ)+1)/(q-1:ℚ)) ≤
      t^(v q)*(if q=11 then correction 11 else 1)*(if q=23 then correction 23 else 1)*
        (if q=47 then correction 47 else 1) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q hq
    by_cases a : q=11
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c] using regular_leaf hp h2 h5 h17 h3 hs a b c
  have factor (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 11 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S, t^(v q)) ≤ t^8 := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hunit budget
  have posB (q : ℕ) (h : q ∈ S) : 0 ≤ (((q:ℚ)+1)/(q-1:ℚ)) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bound := Finset.prod_le_prod posB hq
  simp only [prod_mul_distrib] at bound
  have pos (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) : 0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact (zero_le_one.trans (hfix p hp)) | norm_num
  have p11 := pos 11 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, t^(v q) := prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc _ ≤ _ := bound
       _ ≤ t^8*correction 11*correction 23*correction 47 := by gcongr
       _ = _ := by norm_num [t,correction]

end E1052DivisorForestFive

/- Graham's leaf products after stripping the forced factors of the exponent-eleven balance. -/

namespace E1052DivisorForestFive

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

/-- The stripped factor 8192 guarantees that the two-adic exponent is at least twelve. -/
theorem twelve_after_strip {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 12 ≤ a := by
  have dn : 8192 ∣ 2^(a+1)*6561*∏ p ∈ Q,p := by
    rw [← E]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 8192 ≠ 0) (by positivity)).mpr dn 2
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp h).symm)
  have hz : ∑ q ∈ Q, q.factorization 2 = 0 := sum_eq_zero hq0
  have hu : Nat.factorization 8192 2 = 13 := by decide +kernel
  have hv : Nat.factorization 6561 2 = 0 := by decide +kernel
  rw [hu,Nat.factorization_mul (by positivity) hnp,Nat.factorization_mul (by positivity)
    (by decide),Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    hv,Nat.factorization_prod_apply hnq,hz] at v
  omega

/-- Every admissible balanced kernel after stripping the six forced primes must contain five. -/
theorem five_after_strip {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 5 ∈ Q := by
  classical
  by_contra h5
  let β (p : ℕ) : ℚ := if p = 3 ∨ p = 7 then 1 else ((p:ℚ)+1)/(p-1:ℚ)
  have eqB (p : ℕ) (hp : p ∈ Q) : β p = ((p:ℚ)+1)/(p-1:ℚ) := by
    simp [β,(hQ p hp).2.2.1,(hQ p hp).2.2.2.1]
  have hb (p : ℕ) (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1:ℚ) := by
    rw [eqB p hp]
    exact ⟨one_add_le_B (hQ p hp).1.two_le,le_rfl⟩
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩) bk (by decide) E β hb
    (fun _ _ c hc _ _ hbad => False.elim (hbad (eqB c hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound β M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [β])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have bound := three_leaf_bound T (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,fun he => h5 (he ▸ sub h),p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have tB : ∏ q ∈ T, β q ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
    rwa [prod_congr rfl (fun q hq => eqB q (sub hq))]
  have eq : (∏ q ∈ T, β q)*(∏ q ∈ M, β q) = ∏ q ∈ L, β q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, β q := prod_nonneg (fun q h => by
    have p := hb q (hL (mem_filter.mp h).1)
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans p.1)
  have tpos : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, β q)*(∏ q ∈ M, β q)) ≤
        (1025/1024)*(8192/6561)*(((12/10)*(24/22)*(48/46)*(70/69)^5)*
          ((β 3*β 7*β 31*β 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [β]
  exact (not_lt_of_ge main) upper

end E1052DivisorForestFive


namespace E1052DivisorForest

open Finset Function Relation

private theorem odd_dvd_of_odd {a p : ℕ} (ha : Odd a) (hp : p ∣ a) : Odd p := by
  obtain ⟨k,hk⟩ := hp
  exact (Nat.odd_mul.mp (hk ▸ ha)).1

private theorem product_of_threes (L : List ℕ) (h : ∀ p ∈ L, p = 3) : L.prod = 3^L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p List.mem_cons_self
    have hL := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.prod_cons,List.length_cons,hp,hL,pow_succ,Nat.mul_comm 3]

theorem exists_large_prime_of_not_dvd_27 {a : ℕ} (hOdd : Odd a) (hLarge : 10 ≤ a)
    (hNot : ¬27 ∣ a) : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ a := by
  by_contra! hNone
  have hEvery (p : ℕ) (hp : p ∈ a.primeFactorsList) : p = 3 := by
    obtain ⟨hP,hDvd⟩ := (Nat.mem_primeFactorsList hOdd.pos.ne').mp hp
    have hpOdd := odd_dvd_of_odd hOdd hDvd
    have hP2 := hP.two_le
    have hPsmall : p < 5 := by
      by_contra! hg
      exact hNone p hP hg hDvd
    have hParity := Nat.odd_iff.mp hpOdd
    omega
  have hPow := product_of_threes a.primeFactorsList hEvery
  rw [Nat.prod_primeFactorsList hOdd.pos.ne'] at hPow
  let len := a.primeFactorsList.length
  change a=3^len at hPow
  have hLength : len < 3 := by
    by_contra! hg
    apply hNot
    rw [hPow]
    exact pow_dvd_pow 3 hg
  interval_cases len <;> omega

set_option maxHeartbeats 2500000 in
theorem prime_factor_profile {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
    (hFive : 5 ≤ p) (hDvd : p ∣ a)
    (hBalance :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      let Q := (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
      (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q))
    (hFiveMem :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      5 ∈ (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun S : Finset ℕ => S ∪ S.biUnion
      (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
    a.primeFactorsList.length ≤ 3 ∧ (a.primeFactorsList.length=3 →
      ∃ T ⊆ Q,
        (5 ∉ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-3)*9*(∏ q ∈ T,q)) ∨
        (5 ∈ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-6)*81*(∏ q ∈ T,q))) := by
  classical
  let binaryAllowance (b : ℕ) : ℕ :=
    3*b/2 + if b = 7 then 1 else 0

  have allowance_gap {b : ℕ} (hb : b ≤ 8) :
      33*3^b < 32*2^(binaryAllowance b+1) := by
    interval_cases b <;> decide

  have seed_quotient_near_binary {d e x : ℕ} (hd : 5 ≤ d)
      (hx : (2^d+1)*x = 2^(d+e)+1) : 32*2^e ≤ 33*x := by
    have hdPow : 32 ≤ (2:ℕ)^d := by
      calc
        32 = (2:ℕ)^5 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
    have hSmall : 32*((2:ℕ)^d+1) ≤ 33*2^d := by omega
    apply Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℕ)^d+1)
    calc
      _ = (32*((2:ℕ)^d+1))*2^e := by ac_rfl
      _ ≤ (33*2^d)*2^e := Nat.mul_le_mul_right _ hSmall
      _ = 33*2^(d+e) := by
        rw [pow_add]
        ac_rfl
      _ ≤ 33*(2^(d+e)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = _ := by rw [← hx]; ac_rfl

  have seed_stage_allowance {e alpha beta x : ℕ} (hb : beta ≤ 8)
      (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta) :
      e ≤ alpha+binaryAllowance beta := by
    by_contra! hn
    have hPow : (2:ℕ)^(alpha+(binaryAllowance beta+1)) ≤ 2^e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hGap : 33*(2^alpha*3^beta) < 32*2^e := by
      calc
        _ = 2^alpha*(33*3^beta) := by ac_rfl
        _ < 2^alpha*(32*2^(binaryAllowance beta+1)) :=
          Nat.mul_lt_mul_of_pos_left (allowance_gap hb) (by positivity)
        _ = 32*2^(alpha+(binaryAllowance beta+1)) := by
          rw [pow_add (2:ℕ) alpha (binaryAllowance beta+1)]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hPow
    exact (not_lt_of_ge (hNear.trans (Nat.mul_le_mul_left _ hCost))) hGap


  -- The affine allowance is tight at beta = 2 or 4. A group containing five
  -- then has weight at least 6/5, which makes its binary allowance smaller.
  have charge_price {e alpha beta x : ℕ} {S : Finset ℕ}
      (hEight : beta ≤ 8) (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta)
      (hMarked : 5 ∈ S → 6*x ≤ 5*(2^alpha*3^beta))
      (hZero : beta=0 → alpha≠e) :
      8*e+2+2*(if 5 ∈ S then 1 else 0) ≤ 8*alpha+13*beta := by
    have hBound := seed_stage_allowance hEight hNear hCost
    by_cases zero : beta=0
    · subst beta
      have hv : binaryAllowance 0=0 := by decide
      rw [hv] at hBound
      have := hZero rfl
      split <;> omega
    by_cases two : beta=2
    · subst beta
      have hv : binaryAllowance 2=3 := by decide
      rw [hv] at hBound
      by_cases mem : 5 ∈ S
      · have h6 := hMarked mem
        have short : e < alpha+3 := by
          by_contra! far
          have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) far
          rw [pow_add] at power
          norm_num at power h6
          have pos : 0 < (2:ℕ)^alpha := by positivity
          omega
        rw [if_pos mem]
        omega
      · rw [if_neg mem]
        omega
    by_cases seven : beta=7
    · subst beta
      have hv : binaryAllowance 7=11 := by decide
      rw [hv] at hBound
      by_cases mem : 5 ∈ S
      · have h6 := hMarked mem
        have short : e < alpha+11 := by
          by_contra! far
          have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) far
          rw [pow_add] at power
          norm_num at power h6
          have pos : 0 < (2:ℕ)^alpha := by positivity
          omega
        rw [if_pos mem]
        omega
      · rw [if_neg mem]
        omega
    have slack : 8*binaryAllowance beta+4 ≤ 13*beta := by
      interval_cases beta <;> first | contradiction | decide
    split <;> omega
  let RootPath (children : ℕ → Finset ℕ) :=
    ReflTransGen (fun p q => q ∈ children p)

  let RootedSupport (Q roots : Finset ℕ) (children : ℕ → Finset ℕ) : Prop :=
    roots ⊆ Q ∧
    (∀ {p q : ℕ}, p ∈ Q → q ∈ children p → q ∈ Q) ∧
    (∀ {p r : ℕ}, p ∈ Q → r ∈ roots → r ∉ children p) ∧
    (∀ {p q t : ℕ}, p ∈ Q → q ∈ Q → t ∈ children p → t ∈ children q → p = q) ∧
    (∀ {p : ℕ}, p ∈ Q → ∃ r ∈ roots, RootPath children r p)

  have iterate_from_roots (roots : Finset ℕ) (children : ℕ → Finset ℕ) (n : ℕ) :
      ∀ p ∈ (fun S : Finset ℕ => S ∪ S.biUnion children)^[n] roots,
        ∃ r ∈ roots, RootPath children r p := by
    induction n with
    | zero =>
      intro p hp
      exact ⟨p,hp,.refl⟩
    | succ n ih =>
      intro p hp
      rw [iterate_succ_apply'] at hp
      rcases mem_union.mp hp with hOld | hNew
      · exact ih p hOld
      · obtain ⟨q,hq,hEdge⟩ := mem_biUnion.mp hNew
        obtain ⟨r,hr,hPath⟩ := ih q hq
        exact ⟨r,hr,hPath.tail hEdge⟩

  have path_mem {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r p : ℕ} (hr : r ∈ roots) (hPath : RootPath children r p) : p ∈ Q := by
    induction hPath with
    | refl => exact forest.1 hr
    | tail _ edge ih => exact forest.2.1 ih edge

  have root_unique {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r s p : ℕ} (hr : r ∈ roots) (hs : s ∈ roots)
      (hR : RootPath children r p) (hS : RootPath children s p) : r = s := by
    induction hR with
    | refl =>
      rcases hS.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact hEq
      · exact (forest.2.2.1 ((path_mem forest) hs hPrev) hr hEdge).elim
    | @tail prev t hPrev hEdge ih =>
      rcases hS.cases_tail with hEq | ⟨other,hOther,hLast⟩
      · subst t
        exact (forest.2.2.1 ((path_mem forest) hr hPrev) hs hEdge).elim
      · have hEq := forest.2.2.2.1 ((path_mem forest) hr hPrev)
          ((path_mem forest) hs hOther) hEdge hLast
        subst other
        exact ih hOther

  let rootOf {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (p : ℕ) : ℕ :=
    if hp : p ∈ Q then Classical.choose (forest.2.2.2.2 hp) else p

  have root_spec {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p : ℕ} (hp : p ∈ Q) :
      (rootOf forest) p ∈ roots ∧ RootPath children ((rootOf forest) p) p := by
    simp only [rootOf, dif_pos hp]
    exact Classical.choose_spec (forest.2.2.2.2 hp)

  have root_self {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r : ℕ} (hr : r ∈ roots) : (rootOf forest) r = r := by
    obtain ⟨hRoot,hPath⟩ := (root_spec forest) (forest.1 hr)
    exact (root_unique forest) hRoot hr hPath .refl

  have root_edge {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p t : ℕ} (hp : p ∈ Q) (hEdge : t ∈ children p) :
      (rootOf forest) t = (rootOf forest) p := by
    obtain ⟨hRootP,hPathP⟩ := (root_spec forest) hp
    obtain ⟨hRootT,hPathT⟩ := (root_spec forest) (forest.2.1 hp hEdge)
    exact (root_unique forest) hRootT hRootP hPathT (hPathP.tail hEdge)

  let region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R : Finset ℕ) : Finset ℕ :=
    Q.filter (fun p => (rootOf forest) p ∈ R)

  have region_mono {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R S : Finset ℕ} (hRS : R ⊆ S) : (region forest) R ⊆ (region forest) S := by
    intro p hp
    obtain ⟨hpQ,hpR⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpQ,hRS hpR⟩

  have region_all {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) : (region forest) roots = Q := by
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).1, fun hp => mem_filter.mpr ⟨hp,((root_spec forest) hp).1⟩⟩

  have region_sdiff {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R S : Finset ℕ) :
      (region forest) (R \ S) = (region forest) R \ (region forest) S := by
    ext p
    by_cases hp : p ∈ Q <;> simp [region,hp]

  have root_in_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) : R ⊆ (region forest) R := by
    intro r hr
    exact mem_filter.mpr ⟨forest.1 (hR hr),by rwa [(root_self forest) (hR hr)]⟩

  have children_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) :
      ((region forest) R).biUnion children = (region forest) R \ R := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,hChild⟩ := mem_biUnion.mp ht
      obtain ⟨hpQ,hpRoot⟩ := mem_filter.mp hp
      have htRoot : (rootOf forest) t ∈ R := by rwa [(root_edge forest) hpQ hChild]
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨forest.2.1 hpQ hChild,htRoot⟩,
        fun htr => forest.2.2.1 hpQ (hR htr) hChild⟩
    · intro ht
      obtain ⟨htRegion,htNotRoot⟩ := mem_sdiff.mp ht
      obtain ⟨htQ,htRoot⟩ := mem_filter.mp htRegion
      rcases ((root_spec forest) htQ).2.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact (htNotRoot (hEq ▸ htRoot)).elim
      · have hp := (path_mem forest) (hR htRoot) hPrev
        have hpRoot : (rootOf forest) prev ∈ R := by
          rwa [← (root_edge forest) hp hEdge]
        exact mem_biUnion.mpr ⟨prev,mem_filter.mpr ⟨hp,hpRoot⟩,hEdge⟩

  let largePrimeFactors (x : ℕ) := x.primeFactors.filter (3 < ·)

  let seed (a : ℕ) : ℕ := 2^a+1

  let children (p : ℕ) := largePrimeFactors (p+1)

  let support (a : ℕ) :=
    (fun S : Finset ℕ => S ∪ S.biUnion children)^[a+1] (largePrimeFactors (seed a))

  let Balanced (a : ℕ) (Q : Finset ℕ) : Prop :=
    seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)

  let SimpleAboveThree (x : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → 3 < p → ¬ p*p ∣ x

  let shiftCharge (S : Finset ℕ) (p : ℕ) : ℕ :=
    ∑ q ∈ S, (q+1).factorization p

  have mem_largePrimeFactors {x p : ℕ} (hx : x ≠ 0) :
      p ∈ largePrimeFactors x ↔ p.Prime ∧ 3 < p ∧ p ∣ x := by
    simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp,hd,_⟩,hl⟩ => ⟨hp,hl,hd⟩, fun ⟨hp,hl,hd⟩ => ⟨⟨hp,hd,hx⟩,hl⟩⟩

  have balance_forest {a : ℕ} (hBalance : Balanced a (support a)) :
      RootedSupport (support a) (largePrimeFactors (seed a)) children ∧
      SimpleAboveThree (seed a) ∧ ∀ p ∈ support a, SimpleAboveThree (p+1) := by
    have hPrime (p : ℕ) (hp : p ∈ support a) : p.Prime ∧ p ≠ 2 :=
      ⟨(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1, by
        have hLarge := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).2
        omega⟩
    have hK : ∀ p : ℕ, p.Prime → p ∣ 6561 → p ∈ ({3} : Finset ℕ) := by
      intro p hp hd
      have hThree : p ∣ 3 := hp.dvd_of_dvd_pow (n := 8) hd
      exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hThree)
    obtain ⟨hClosed,hRoot,hUnique,hNoParent,hSimple,hSimpleShift,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (m := a) (K := 6561) (K' := 8192) hPrime hK (by
        dsimp only [Balanced,seed] at hBalance
        exact hBalance)
    have hSmall (p : ℕ) (hp : 3 < p) : p ≠ 2 ∧ p ∉ ({3} : Finset ℕ) := by simp; omega
    have hFacts (p : ℕ) (hp : p ∈ largePrimeFactors (seed a)) := 
      (mem_largePrimeFactors (Nat.succ_ne_zero _)).mp hp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hRoot r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd
    · intro p q hp hq
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hq
      exact hClosed q hP (hSmall q hLarge).1 (hSmall q hLarge).2 p hp hDvd
    · intro p r hp hr hChild
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hNoParent r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd p hp
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hChild).2.2
    · intro p q t hp hq ht ht'
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht
      exact hUnique t hP (hSmall t hLarge).1 (hSmall t hLarge).2 p hp q hq hDvd
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht').2.2
    · intro p hp
      exact iterate_from_roots _ _ _ p hp
    · intro r hr hl
      exact hSimple r hr (hSmall r hl).1 (hSmall r hl).2
    · intro p hp r hr hl
      exact hSimpleShift r hr (hSmall r hl).1 (hSmall r hl).2 p hp

  have odd_simple_factorization {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x) :
      x = 3^(x.factorization 3) * ∏ r ∈ largePrimeFactors x, r := by
    have hPred : x-1+1 = x := Nat.sub_add_cancel hOdd.pos
    have hTwo : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hOdd.not_two_dvd_nat
    have hFactor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := x-1) (fun r hr => by
      obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
      rw [hPred]
      exact hSimple r hP hLarge)
    rw [hPred,hTwo,pow_zero,one_mul] at hFactor
    simpa only [largePrimeFactors,hPred] using hFactor

  have region_balance {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x * (∏ p ∈ S, (p+1)) =
        2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) * ∏ p ∈ S, p := by
    intro S
    let R := largePrimeFactors x
    have hSub : S ⊆ Q := filter_subset _ _
    have hRSub : R ⊆ S := (root_in_region forest) hRoots
    have hDisjoint : (S : Set ℕ).PairwiseDisjoint children := by
      intro p hp q hq hn
      exact disjoint_left.mpr (fun t ht ht' => hn (forest.2.2.2.1
        (hSub hp) (hSub hq) ht ht'))
    have hChildProduct : (∏ p ∈ S, ∏ q ∈ children p, q) = ∏ p ∈ S \ R, p := by
      rw [← prod_biUnion hDisjoint, (children_region forest) hRoots]
    have hTerms := prod_congr (s₁ := S) (s₂ := S) rfl (fun p hp =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := p) (fun r hr => by
        obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
        exact hSimpleShift p (hSub hp) r hP hLarge))
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hChildProduct] at hTerms
    calc
      _ = (3^(x.factorization 3) * ∏ r ∈ R, r) *
          (2^(shiftCharge S 2) * 3^(shiftCharge S 3) * ∏ p ∈ S \ R, p) := by
        exact congrArg₂ Nat.mul (odd_simple_factorization hOdd hSimple) hTerms
      _ = 2^(shiftCharge S 2) * (3^(x.factorization 3)*3^(shiftCharge S 3)) *
          ((∏ p ∈ S \ R, p)*(∏ r ∈ R, r)) := by ac_rfl
      _ = _ := by rw [← pow_add, prod_sdiff hRSub]

  have region_cost {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x ≤ 2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) := by
    intro S
    have hSub : S ⊆ Q := filter_subset _ _
    have hPositive : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hPrimes p (hSub hp)).pos
    apply Nat.le_of_mul_le_mul_right ?_ hPositive
    calc
      _ ≤ x*(∏ p ∈ S, (p+1)) := Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => Nat.le_succ p)
      _ = _ := region_balance forest hSimpleShift hOdd hSimple hRoots


  have marked_cost {Q roots : Finset ℕ} (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      5 ∈ S → 6*x ≤ 5*(2^(shiftCharge S 2)*3^(x.factorization 3+shiftCharge S 3)) := by
    intro S h5
    let B := 2^(shiftCharge S 2)*3^(x.factorization 3+shiftCharge S 3)
    have eq : x*(∏ p ∈ S, (p+1))=B*(∏ p ∈ S,p) :=
      region_balance forest hSimpleShift hOdd hSimple hRoots
    have rg := E1052ForestStages.balance_ratio
      (fun p (hp : p ∈ S) => (hPrimes p (mem_filter.mp hp).1).pos) eq
    have gg := E1052ForestStages.factor_le_gain h5
    have ge : (6:ℚ)/5 ≤ ∏ p ∈ S, (1+1/(p:ℚ)) := by norm_num at gg ⊢; exact gg
    have le := mul_le_mul_of_nonneg_right ge (show 0 ≤ (x:ℚ) by positivity)
    rw [rg] at le
    change 6*x ≤ 5*B
    exact_mod_cast (show (6:ℚ)*x ≤ 5*B by linarith)
  have seedOdd {a : ℕ} (ha : a ≠ 0) : Odd (seed a) :=
    (Even.pow_of_ne_zero (by decide : Even 2) ha).add_one

  have total_charges {a : ℕ} (ha : a ≠ 0) (hBalance : Balanced a (support a)) :
      shiftCharge (support a) 2+12 = a ∧
        (seed a).factorization 3+shiftCharge (support a) 3 = 8 := by
    let Q := support a
    change seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) at hBalance
    obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
    have hProduct := region_balance forest hSimpleShift (seedOdd ha) hSimple (Subset.refl _)
    dsimp only at hProduct
    rw [(region_all forest)] at hProduct
    have hPos : 0 < ∏ p ∈ Q, p :=
      prod_pos fun p hp => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1.pos
    have hEq : 2^(shiftCharge Q 2+13)*3^((seed a).factorization 3+shiftCharge Q 3) =
        2^(a+1)*3^8 := by
      apply Nat.eq_of_mul_eq_mul_right hPos
      rw [pow_add (2:ℕ) (shiftCharge Q 2) 13, show (2:ℕ)^13 = 8192 by decide]
      calc
        _ = (2^(shiftCharge Q 2)*3^((seed a).factorization 3+shiftCharge Q 3)*
            ∏ p ∈ Q, p)*8192 := by ac_rfl
        _ = (seed a*8192)*(∏ p ∈ Q, (p+1)) := by rw [← hProduct]; ac_rfl
        _ = _ := hBalance
    have hTwo := congrArg (padicValNat 2) hEq
    have hThree := congrArg (padicValNat 3) hEq
    rw [padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3),
        padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3)] at hTwo
    rw [padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2),
        padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2)] at hThree
    change shiftCharge (support a) 2+13 = a+1 at hTwo
    exact ⟨by omega,hThree⟩

  have seed_dvd_of_odd {d a : ℕ} (hOdd : Odd a) (hDiv : d ∣ a) : seed d ∣ seed a := by
    obtain ⟨k,hk⟩ := hDiv
    have hProd : Odd (d*k) := hk ▸ hOdd
    rw [hk]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (Nat.odd_mul.mp hProd).2

  have large_factors_mono {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hDiv : m ∣ n) :
      largePrimeFactors m ⊆ largePrimeFactors n := by
    intro p hp
    obtain ⟨hP,hLarge,hDvd⟩ := (mem_largePrimeFactors hm).mp hp
    exact (mem_largePrimeFactors hn).mpr ⟨hP,hLarge,hDvd.trans hDiv⟩

  have large_factors_quotient {y x z : ℕ} (hy : y ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
      (hProd : z = y*x) (hSimple : SimpleAboveThree z) :
      largePrimeFactors x = largePrimeFactors z \ largePrimeFactors y := by
    ext p
    rw [mem_sdiff,mem_largePrimeFactors hx,mem_largePrimeFactors hy,mem_largePrimeFactors hz]
    constructor
    · intro h
      refine ⟨⟨h.1,h.2.1,?_⟩,?_⟩
      · rw [hProd]
        exact h.2.2.mul_left _
      · intro hp
        apply hSimple p h.1 h.2.1
        rw [hProd]
        exact Nat.mul_dvd_mul hp.2.2 h.2.2
    · rintro ⟨⟨hP,hLarge,hDvd⟩,hn⟩
      rw [hProd] at hDvd
      exact ⟨hP,hLarge,(hP.dvd_mul.mp hDvd).resolve_left (fun hp => hn ⟨hP,hLarge,hp⟩)⟩

  let SeedForest (a : ℕ) :=
    RootedSupport (support a) (largePrimeFactors (seed a)) children

  let prefixSupport {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (region forest) (largePrimeFactors (seed d))

  let prefixAlpha {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    shiftCharge (prefixSupport forest d) 2

  let prefixBeta {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3

  have prefixBeta_le_eight {a d : ℕ} (forest : SeedForest a)
      (hSeedDiv : seed d ∣ seed a)
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) :
      prefixBeta forest d ≤ 8 := by
    have hSeed : (seed d).factorization 3 ≤ (seed a).factorization 3 :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).mpr hSeedDiv 3
    have hShift : shiftCharge (prefixSupport forest d) 3 ≤ shiftCharge (support a) 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [← hTotal]
    exact Nat.add_le_add hSeed hShift

  have is_seed_divisible_by_three {d : ℕ} (hd : Odd d) : 3 ∣ seed d := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd
    change 2^d%3=2 at h
    change 3 ∣ 2^d+1
    omega

  have initial_prefix {a d : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hDvd : d ∣ a) :
      8*d+2+2*(if 5 ∈ prefixSupport forest d then 1 else 0) ≤
        8*prefixAlpha forest d+13*prefixBeta forest d := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hRoots := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hSimpleD : SimpleAboveThree (seed d) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    have hCost := region_cost forest hPrimes hSimpleShift (seedOdd hOddD.pos.ne') hSimpleD hRoots
    have hNear : 32*2^d ≤ 33*seed d := by
      change 32*2^d ≤ 33*(2^d+1)
      omega
    have hBeta := prefixBeta_le_eight forest hDiv hTotal
    have hCharge := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _)
      (is_seed_divisible_by_three hOddD)
    have hBetaPos : 0 < prefixBeta forest d := Nat.lt_of_lt_of_le hCharge (Nat.le_add_right _ _)
    exact charge_price hBeta hNear hCost
      (marked_cost forest hPrimes hSimpleShift (seedOdd hOddD.pos.ne') hSimpleD hRoots)
      (fun zero => by omega)

  have extend_prefix {a d r : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hOddR : Odd r) (hFive : 5 ≤ d) (hR : 3 ≤ r) (hDvd : d*r ∣ a) :
      8*(d*r)+2+2*(if 5 ∈ prefixSupport forest (d*r) then 1 else 0)+
          8*prefixAlpha forest d+13*prefixBeta forest d ≤
        8*d+2*(if 5 ∈ prefixSupport forest d then 1 else 0)+
          8*prefixAlpha forest (d*r)+13*prefixBeta forest (d*r) := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hSimpleNew : SimpleAboveThree (seed (d*r)) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    obtain ⟨x,hX⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (d := d) hOddR
    change seed (d*r) = seed d*x at hX
    have hProductOdd : Odd (seed d*x) := hX ▸ seedOdd (Nat.mul_ne_zero hOddD.pos.ne' hOddR.pos.ne')
    have hOddX := (Nat.odd_mul.mp hProductOdd).2
    have hXpos := hOddX.pos
    have hXdiv : x ∣ seed (d*r) := by rw [hX]; exact dvd_mul_left _ _
    have hDividend : seed d ∣ seed (d*r) := ⟨x,hX⟩
    have hSimpleX : SimpleAboveThree x :=
      fun p hp hLarge hSq => hSimpleNew p hp hLarge (hSq.trans hXdiv)
    have hRootsNew := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hRootsX := large_factors_mono hXpos.ne' (Nat.succ_ne_zero _) (hXdiv.trans hDiv)
    have hRootsOld := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDividend
    let S := (region forest) (largePrimeFactors x)
    let alpha := shiftCharge S 2
    let beta := x.factorization 3 + shiftCharge S 3
    have hXroots : largePrimeFactors x = largePrimeFactors (seed (d*r)) \ largePrimeFactors (seed d) :=
      large_factors_quotient (Nat.succ_ne_zero _) hXpos.ne' (Nat.succ_ne_zero _) hX hSimpleNew
    have hSupport : S = prefixSupport forest (d*r) \ prefixSupport forest d := by
      change (region forest) (largePrimeFactors x) = _
      rw [hXroots,(region_sdiff forest)]
    have hSub : prefixSupport forest d ⊆ prefixSupport forest (d*r) := (region_mono forest) hRootsOld
    have hSum (p : ℕ) :
        shiftCharge S p + shiftCharge (prefixSupport forest d) p =
          shiftCharge (prefixSupport forest (d*r)) p := by
      dsimp only [shiftCharge]
      rw [hSupport, sum_sdiff hSub]
    have hFact : (seed (d*r)).factorization 3 = (seed d).factorization 3 + x.factorization 3 := by
      rw [hX, Nat.factorization_mul (Nat.succ_ne_zero _) hXpos.ne', Finsupp.add_apply]
    have hA : prefixAlpha forest d+alpha = prefixAlpha forest (d*r) := by
      have := hSum 2
      change alpha + prefixAlpha forest d = prefixAlpha forest (d*r) at this
      omega
    have hB : prefixBeta forest d+beta = prefixBeta forest (d*r) := by
      have := hSum 3
      change (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3 +
        (x.factorization 3 + shiftCharge S 3) =
        (seed (d*r)).factorization 3 + shiftCharge (prefixSupport forest (d*r)) 3
      omega
    have hStageBeta : beta ≤ 8 := by
      have := prefixBeta_le_eight forest hDiv hTotal
      omega
    have hLe : d ≤ d*r := Nat.le_mul_of_pos_right _ hOddR.pos
    let e := d*r-d
    have hE : d+e=d*r := by dsimp [e]; omega
    have hNear : 32*2^e ≤ 33*x := seed_quotient_near_binary hFive (by
      rw [hE]
      exact hX.symm)
    have hCost : x ≤ 2^alpha*3^beta :=
      region_cost forest hPrimes hSimpleShift hOddX hSimpleX hRootsX

    have vacuous (hz : beta=0) (eq : alpha=e) : False := by
      have hSubQ : S ⊆ support a := filter_subset _ _
      have hpr (q : ℕ) (hq : q ∈ S) :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q (hSubQ hq)
      have hcl (q : ℕ) (hq : q ∈ S) : children q ⊆ S := by
        intro z hz
        have hz' : z ∈ S.biUnion children := mem_biUnion.mpr ⟨q,hq,hz⟩
        have sc : S.biUnion children ⊆ S := by
          change ((region forest) (largePrimeFactors x)).biUnion children ⊆ S
          rw [children_region forest hRootsX]
          exact sdiff_subset
        exact sc hz'
      have hu (q : ℕ) (hq : q ∈ S) (t : ℕ) (ht : t ∈ S)
          (z : ℕ) (hz : z ∈ children q) (hz' : z ∈ children t) :=
        forest.2.2.2.1 (hSubQ hq) (hSubQ ht) hz hz'
      have hPure (q : ℕ) (hq : q ∈ S) (dv : 3 ∣ q+1) : False := by
        have v : 0 < (q+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
        have v' : (q+1).factorization 3 ≤ shiftCharge S 3 :=
          single_le_sum (fun t _ => Nat.zero_le ((t+1).factorization 3)) hq
        change x.factorization 3 + shiftCharge S 3 = 0 at hz
        omega
      have he3 : 3 ≤ e := by
        have := Nat.mul_le_mul_left d hR
        omega
      have ex : x*(∏ q ∈ S,(q+1))=2^alpha*3^beta*(∏ q ∈ S,q) :=
        region_balance forest hSimpleShift hOddX hSimpleX hRootsX
      rw [hz,eq,pow_zero,mul_one] at ex
      exact E1052ForestStages.no_free_stage hFive hOddD he3 hpr hcl hu hPure
        (by rw [hE]; exact hX.symm) ex
    have price := charge_price hStageBeta hNear hCost
      (marked_cost forest hPrimes hSimpleShift hOddX hSimpleX hRootsX) vacuous
    change 8*e+2+2*(if 5 ∈ S then 1 else 0) ≤ 8*alpha+13*beta at price
    have mark : (if 5 ∈ S then 1 else 0 : ℕ) + (if 5 ∈ prefixSupport forest d then 1 else 0) =
        (if 5 ∈ prefixSupport forest (d*r) then 1 else 0) := by
      rw [hSupport]
      by_cases old : 5 ∈ prefixSupport forest d
      · simp [old,hSub old]
      · by_cases new : 5 ∈ prefixSupport forest (d*r) <;> simp [old,new]
    rw [← mark,← hA,← hB]
    omega

  have prefix_chain {a : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) (hOddA : Odd a)
      (L : List ℕ) :
      ∀ d, Odd d → 5 ≤ d → (∀ p ∈ L, Odd p ∧ 3 ≤ p) → a = d*L.prod →
        8*a+2*L.length+2*(if 5 ∈ prefixSupport forest a then 1 else 0)+
          8*prefixAlpha forest d+13*prefixBeta forest d ≤
        8*d+2*(if 5 ∈ prefixSupport forest d then 1 else 0)+
          8*prefixAlpha forest a+13*prefixBeta forest a := by
    induction L with
    | nil =>
      intro d _ _ _ hProd
      simp only [List.prod_nil,Nat.mul_one] at hProd
      subst d
      simp
    | cons p L ih =>
      intro d hd hFive hOdd hProd
      obtain ⟨hp,ht⟩ := hOdd p List.mem_cons_self
      have hNewProd : a = (d*p)*L.prod := by simpa [List.prod_cons,Nat.mul_assoc] using hProd
      have hDvd : d*p ∣ a := ⟨L.prod,hNewProd⟩
      have hInc := extend_prefix forest hPrimes hSimple hSimpleShift hTotal hOddA hd hp hFive ht hDvd
      have hFiveNew := hFive.trans (Nat.le_mul_of_pos_right d hp.pos)
      have hNext := ih (d*p) (Nat.odd_mul.mpr ⟨hd,hp⟩) hFiveNew
        (fun q hq => hOdd q (List.mem_cons_of_mem _ hq)) hNewProd
      simp only [List.length_cons]
      omega

  obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
  obtain ⟨hTwo,hThree⟩ := total_charges hOdd.pos.ne' hBalance
  have hPrimes (q : ℕ) (hq : q ∈ support a) := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q hq).1
  let L := a.primeFactorsList.erase p
  have hMem := (Nat.mem_primeFactorsList_iff_dvd hOdd.pos.ne' hp).mpr hDvd
  have hPerm : (p::L).Perm a.primeFactorsList := (List.perm_cons_erase hMem).symm
  have hProd : a = p*L.prod := by
    have hEq := hPerm.prod_eq
    rw [Nat.prod_primeFactorsList hOdd.pos.ne',List.prod_cons] at hEq
    exact hEq.symm
  have hOddL (q : ℕ) (hq : q ∈ L) : Odd q ∧ 3 ≤ q := by
    have hm := List.mem_of_mem_erase hq
    have ho := odd_dvd_of_odd hOdd (Nat.dvd_of_mem_primeFactorsList hm)
    have pr := Nat.prime_of_mem_primeFactorsList hm
    have := pr.two_le
    have := Nat.odd_iff.mp ho
    exact ⟨ho,by omega⟩
  have hStart := initial_prefix forest hPrimes hSimple hSimpleShift hThree hOdd
    (odd_dvd_of_odd hOdd hDvd) hDvd
  have hChain := prefix_chain forest hPrimes hSimple hSimpleShift hThree hOdd L p
    (odd_dvd_of_odd hOdd hDvd) hFive hOddL hProd
  have hFullA : prefixAlpha forest a = shiftCharge (support a) 2 := by
    change shiftCharge ((region forest) (largePrimeFactors (seed a))) 2 = _
    rw [(region_all forest)]
  have hFullB : prefixBeta forest a = 8 := by
    change (seed a).factorization 3+shiftCharge ((region forest) (largePrimeFactors (seed a))) 3 = _
    rw [(region_all forest),hThree]
  have hFullMark : 5 ∈ prefixSupport forest a := by
    change 5 ∈ (region forest) (largePrimeFactors (seed a))
    rw [region_all forest]
    exact hFiveMem
  rw [hFullA,hFullB,if_pos hFullMark] at hChain
  have hlen := hPerm.length_eq
  simp only [List.length_cons] at hlen
  refine ⟨by omega,?_⟩
  intro length3
  let T := prefixSupport forest p
  let A := prefixAlpha forest p
  let b := prefixBeta forest p
  have tight : 8*p+2+2*(if 5 ∈ T then 1 else 0) = 8*A+13*b := by
    change 8*p+2+2*(if 5 ∈ prefixSupport forest p then 1 else 0) =
      8*prefixAlpha forest p+13*prefixBeta forest p
    omega
  have sd := seed_dvd_of_odd hOdd hDvd
  have b8 : b ≤ 8 := prefixBeta_le_eight forest sd hThree
  have ps : SimpleAboveThree (seed p) := fun t ht hl dv => hSimple t ht hl (dv.trans sd)
  have rr := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) sd
  have eq : (2^p+1)*(∏ q ∈ T,(q+1))=2^A*3^b*(∏ q ∈ T,q) :=
    region_balance forest hSimpleShift (seedOdd hp.ne_zero) ps rr
  refine ⟨T,filter_subset _ _,?_⟩
  by_cases mem : 5 ∈ T
  · rw [if_pos mem] at tight
    have b4 : b=4 := by omega
    have ab : A=p-6 := by omega
    exact Or.inr ⟨mem,by simpa only [b4,ab,show (3:ℕ)^4=81 by decide] using eq⟩
  · rw [if_neg mem] at tight
    have b2 : b=2 := by omega
    have ab : A=p-3 := by omega
    exact Or.inl ⟨mem,by simpa only [b2,ab,show (3:ℕ)^2=9 by decide] using eq⟩

theorem all_prime_factors {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
    (hFive : 5 ≤ p) (hDvd : p ∣ a)
    (hBalance :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      let Q := (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
      (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q))
    (hFiveMem :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      5 ∈ (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots) :
    a.primeFactorsList.length ≤ 3 :=
  (prime_factor_profile hOdd hp hFive hDvd hBalance hFiveMem).1

end E1052DivisorForest


namespace E1052DivisorForest
open Finset Function
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3
  (old_seed primes_in_support unitary_support)

/-- When 27 divides the odd exponent, the prime 5 would divide both 19+1 and 79+1. -/
theorem no_divisor_27 {a : ℕ} {Q : Finset ℕ} (ho : Odd a)
    (pr : ∀ p ∈ Q, Nat.Prime p ∧ 3 < p)
    (bal : (2^a+1)*8192*(∏ q ∈ Q,(q+1))=2^(a+1)*6561*(∏ q ∈ Q,q)) : ¬27 ∣ a := by
  rintro ⟨k,hk⟩
  have ko := (Nat.odd_mul.mp (hk ▸ ho)).2
  have sd : (2:ℕ)^27+1 ∣ 2^a+1 := by rw [hk]; exact old_seed ko
  have bk := prime_dvd_prime_pow (e:=8) Nat.prime_three
  change ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨cl,rt,un,_⟩ := facts (fun p hp => ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩) bk bal
  have r19 := rt 19 (by norm_num) (by decide) (by decide) ((by decide : 19 ∣ (2:ℕ)^27+1).trans sd)
  have r87 := rt 87211 (by norm_num) (by decide) (by decide) ((by decide : 87211 ∣ (2:ℕ)^27+1).trans sd)
  have s21 := cl 21803 (by norm_num) (by decide) (by decide) 87211 r87 (by decide)
  have s79 := cl 79 (by norm_num) (by decide) (by decide) 21803 s21 (by decide)
  have eq := un 5 (by norm_num) (by decide) (by decide) 19 r19 79 s79 (by decide) (by decide)
  omega

/-- Five is forced in every stripped support by the existing Graham estimate. -/
theorem five_of_stripped {a : ℕ} {Q : Finset ℕ}
    (pp : ∀ p ∈ Q, Nat.Prime p ∧ 3 < p) (dis : Disjoint Q {7,17,67,83,331,661})
    (bal : (2^a+1)*8192*(∏ q ∈ Q,(q+1))=2^(a+1)*6561*(∏ q ∈ Q,q)) : 5 ∈ Q := by
  have twelve := E1052DivisorForestFive.twelve_after_strip
    (fun q (hq : q ∈ Q) => ⟨(pp q hq).1,by have := (pp q hq).2; omega⟩) bal
  exact E1052DivisorForestFive.five_after_strip (by omega) (fun q hq => by
    obtain ⟨pq,gt⟩ := pp q hq
    have hx : q ∉ ({7,17,67,83,331,661} : Finset ℕ) := fun h => Finset.disjoint_left.mp dis hq h
    refine ⟨pq,by omega,by omega,?_,?_⟩
    · rintro rfl; exact hx (by decide)
    · rintro rfl; exact hx (by decide)) bal

/-- The three-factor bound for the stripped balance needs neither a root-count assumption
nor a sieve on the exponent. -/
theorem stripped_omega {a : ℕ} (ho : Odd a) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏ p ∈ Q,(p+1))=2^(a+1)*6561*(∏ p ∈ Q,p) →
    a.primeFactorsList.length ≤ 3 := by
  intro roots Q dis bal
  have pp (p : ℕ) (hp : p ∈ Q) := primes_in_support a p hp
  have twelve := E1052DivisorForestFive.twelve_after_strip
    (fun q (hq : q ∈ Q) => ⟨(pp q hq).1,by have := (pp q hq).2; omega⟩) bal
  have p5 := five_of_stripped pp dis bal
  obtain ⟨p,pr,gt,dv⟩ := exists_large_prime_of_not_dvd_27 ho (by omega) (no_divisor_27 ho pp bal)
  exact all_prime_factors ho pr gt dv bal p5

/-- At the three-factor boundary each prime divisor p≥5 has a set of successor primes
for its own binary seed. Whether it contains 5 fixes its exact two- and three-adic balance. -/
theorem three_factor_seed {a p : ℕ} (ho : Odd a) (pr : p.Prime) (large : 5 ≤ p) (dv : p ∣ a)
    (three : a.primeFactorsList.length = 3) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏ q ∈ Q,(q+1))=2^(a+1)*6561*(∏ q ∈ Q,q) →
    ∃ T ⊆ Q, (5 ∉ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-3)*9*(∏ q ∈ T,q)) ∨
      (5 ∈ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-6)*81*(∏ q ∈ T,q)) := by
  intro roots Q dis bal
  have five := five_of_stripped (primes_in_support a) dis bal
  exact (prime_factor_profile ho pr large dv bal five).2 three

/-- If 3 is the sole repeated odd prime and occurs eleven times, the odd two-adic exponent
of a unitary perfect number has at most three prime factors, counted with multiplicity. -/
theorem unitary_omega {n : ℕ} (hp : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (e : n.factorization 3=11)
    (ho : Odd (padicValNat 2 n)) : (padicValNat 2 n).primeFactorsList.length ≤ 3 := by
  obtain ⟨_,dis,bal⟩ := unitary_support hp rep e
  exact stripped_omega ho dis bal

/-- For every smoothness bound B≥1 the exponents in this family are at most B cubed. -/
theorem smooth_cube {a B : ℕ} (ha : 0 < a) (hB : 1 ≤ B) (h : a.primeFactorsList.length ≤ 3)
    (smooth : ∀ p ∈ a.primeFactorsList, p ≤ B) : a ≤ B^3 := by
  have aux (L : List ℕ) (hyp : ∀ p ∈ L, p ≤ B) : L.prod ≤ B^L.length := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.prod_cons,List.length_cons,pow_succ]
      rw [Nat.mul_comm _ B]
      exact Nat.mul_le_mul (hyp _ List.mem_cons_self) (ih (fun p hp => hyp _ (List.mem_cons_of_mem _ hp)))
  have le := aux a.primeFactorsList smooth
  rw [Nat.prod_primeFactorsList ha.ne'] at le
  exact le.trans (Nat.pow_le_pow_right (by omega) h)

end E1052DivisorForest


namespace E1052DivisorForest

/-- The previously proposed saturated ternary-ledger case is empty. -/
theorem saturated_impossible {a : ℕ} (h : a.primeFactorsList.length ≤ 3)
    (sat : padicValNat 3 a + (a.primeFactorsList.filter (fun q => q%3=2)).length = 4) : False := by
  have counted (L : List ℕ) :
      L.count 3+(L.filter (fun q => q%3=2)).length ≤ L.length := by
    induction L with
    | nil => simp
    | cons q L ih =>
      by_cases hq : q=3
      · subst q
        simp [List.count_cons] at *
        omega
      · by_cases hr : q%3=2 <;> simp [List.count_cons,hq,hr] at * <;> omega
  have le := counted a.primeFactorsList
  rw [Nat.primeFactorsList_count_eq,Nat.factorization_def _ Nat.prime_three] at le
  omega
end E1052DivisorForest


/-! A finite prime-window checker for one of the two components.
The path bound and enumeration adapt @aroth01's #42246. -/
namespace OddStageSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))


def divisorOffset (i : ℕ) : ℕ :=
  let page := i/64
  let digits : ℕ := (if Nat.blt page 12 then (if Nat.blt page 6 then (if Nat.blt page 3 then (if Nat.blt page 1 then 2037036099707834513810915756182385079002863004003901609898338823782076294077365295457042432 else (if Nat.blt page 2 then 199693184997781235633916938298506909738843131407579236162934536619780344314360417078086729728 else 66884039250912562421895624290842069684481629044175425507758504560244385685703044519029872001025)) else (if Nat.blt page 4 then 63781705247643387834279416302717452208038322347779709166232686621630281753615853324107776 else (if Nat.blt page 5 then 130370302546184061320063156551963838476673858432420920050877483748956014414897711632795828320 else 66749594872528440369752405594088190407680248260083015458951416053694112735939766403225168642112))) else (if Nat.blt page 9 then (if Nat.blt page 7 then 4172358938527229699222985052556176374783750878702264731024382375124290564773441375683924199456 else (if Nat.blt page 8 then 67010335481384592078340069568792724546515324298376373165318854151555645315792295311299101034624 else 2355322849533887129082376811354875235417215407629397344301436317378684425808516109962314784)) else (if Nat.blt page 10 then 200249166563773553694619874126607649458489909291370256694109577521449360903597832362234459914240 else (if Nat.blt page 11 then 2151110115340026409553317059296415835796686568424958962833033610244519818107512060546590474242 else 190972122781359879956448096090076637213095815893963419773934202095907799015946800200679456)))) else (if Nat.blt page 18 then (if Nat.blt page 15 then (if Nat.blt page 13 then 66751635889162354936100176405704875876633899675298732044490040393522183483234256195670274736290 else (if Nat.blt page 14 then 65189258105452149195461872272877763970145637246339766099790674062779328353434721743494250592 else 66751699544768825930248448619946305869340126243030308230861710603368161518304874140298113974272)) else (if Nat.blt page 16 then 6174765303738253244328792772215304770823265759935131060668339173825290918311496180394167328 else (if Nat.blt page 17 then 2155184063096583337872952454467579661884000111077915356713900574026000701830226003182176206880 else 4080041836791445587718001736596770391183091619751124511003239855806299011882247963895922688))) else (if Nat.blt page 21 then (if Nat.blt page 19 then 60886375326747208026388249960729352194891732644312516045494064740241695049827486722 else (if Nat.blt page 20 then 4237289460272780338788906402923849257064564863309693975038747400074813549126497584982855254016 else 267000426472554828539217109941194014637181832945509427314231033223441187040363420004711642726400)) else (if Nat.blt page 23 then (if Nat.blt page 22 then 66751765193074803128649951274172931275434561674633116581391571414965434738723805963669817262176 else 71678333576154057370867944544647485803446897185411885800210836575098705018625639718764676097) else (if Nat.blt page 24 then 10431661361082383153079111611429456459030996625719091457598342436860609917279703518485245068288 else 100728832)))))
  (digits >>> (5*(i%64)))%32
def divisorAt (i : ℕ) : ℕ :=
  let page := i/64
  let digits : ℕ := (if Nat.blt page 38 then (if Nat.blt page 19 then (if Nat.blt page 9 then (if Nat.blt page 4 then (if Nat.blt page 2 then (if Nat.blt page 1 then 1658854409481636463666387566261646354305219959051997803761052864709763027060678093599178512599978909986313501093973772150658827898946591523122485806059013947106952037511311913623240738055997659240619642629734463361540303061237165295620631308649130432504825860508615187245035879257470479083779982454699820956440970191934992371871624684413747764615192127489815501020324352950510756014009129898701 else 377179549596389013923946706765665436776009630744383716265294074613653365531500782265335769474578559628838537352133490824465097539385280597389783779226512001948536485212408445462888797017445280908487118946653909464217918078752654670190884839474928059266929814377667627566398331996986602887955791070305707681663429993787205109020748026118595248357458480086069182061766275588597743635) else (if Nat.blt page 3 then 27647846578932479040684551973879258522364239861040618314311839696605734028878992149510773707557099807354455959294915633240798062837274395962856648793727894634244529120769486208076271033990214430085240014803993346300743771915068215353680755543132320866948203675483152347241628613403327456411428831295017909251832509762028918686598099512138468277502013532396212647369140540214632531560966643201047789568 else 1315796840232977470315557132365597529076715381003440433089709968598244941095752210363244318758692944655417558697701442484855996121831067543878872103925418581440408574999071415431811456263464678741400850185178213270192281175744377644843804431482508360072838306897742816520772048942931925296105843187196417775544804222153964956558585165001958682814983792857980022029782941171712)) else (if Nat.blt page 6 then (if Nat.blt page 5 then 56211202628150665886994999331743435516698508176861692063997101533902693149341586274031057082534166752130510968206713785393906068526611141507304705819822373491835619655110910151992949087193000724602939956489247125886093840556631624731044021321437262912393713438433002877238408983367409640866592005193172511225124471560649115260995094452737130503082271616822538529908343670729898214286425137346292744215 else 67197075476114468947365547505034636826257738750470970754947609445804257257980078197603572494851461924655202214263485919116379784667995452093130434634116393352058674524375824910089902551040939627589202067251166367949563570689890632628857327801406123558401820697009139785092972634723563626542049751924558580410224205477715372986051230146204094343342469669890265567357883678397402520832800455347058769957) else (if Nat.blt page 7 then 23253481497290324676833429224021125249070971863250809939874610935331019994436225918339414250672304017090613022877838708701652868728788871201977300662763088417558626731397095174044648303238634407985285885279062854123339382372089338017092130369829108816778529296691048401616396894515177002752826886269881442343916124209340227010443885526483170729877346890772008717827059481446223518222739512935185383485 else (if Nat.blt page 8 then 16295746876052069900124809384526840789872091530151791574976714804092410564039939712969271768043371709447856680150508401603842589405298169836962606982478322278909902009428528242529882958965768607604202442023423870118983578066376675502479046046520998692015277316299945665286599833355996654143189729542777031838519790791001743508548728089281056768686583784195550624615391789027113257235608812177110073344 else 3478877176429007318405617590127005452736849277916260249084514916761015795331715558122137537061949993358238755012084358480401147168458406727744763196128978655686742710464550773162523931246543090543198920745267572202284855118149014466807534158210261727712808359988042092401810572415481812590918106099072274924442608484398006616387160704982276357249999051891910387613365083491977942975825995960533647360)))) else (if Nat.blt page 14 then (if Nat.blt page 11 then (if Nat.blt page 10 then 15170737218226073229064033642363020248665681808373318164508957533439763316584462791679633817139374144418795970206726248706878413071756998422184262155449127108773485973376155169566682626782284683186376548872308622364079756570125785647516568383794104846804391025244712323531284505232154772545905244027808014775183276354040373006391676950755285942665235 else 43760503382430631523580388778205080019976180281315470428640242813060296649795288008772677518096725310894364670247360406384994907894759887485075092021294948028052778676142785933355567085684799061791930029445450421470178183964164468310562568749532106239870269142721150983405077279923959935786999679427675282913393362800637278372861276138396390182359846478697672265068287454423267209840406479665950097425) else (if Nat.blt page 12 then 51450653298229902612611460102731213807707833337829695377187734007912913818541968205696580350824809272576369563438597782923565193826632400688405037255451664921549512078605599399584976962305678370990816878379673410173342209018230727848402174149559920533823968684804845576386136070356242485480346649193612546868867747477284258065715579616968615034838300559734738517397107871584242081649433433943404707877 else (if Nat.blt page 13 then 54214597365624377999821769485830535933561695105592273015172339437525596183628242014380283432301989230296479840833615060373602034432255310675383237992468550316926710146683175267594485638417513074594327691973598867757512589110241719932214965259013032515039618733461313897018126460787875788482890914494306443046895940966005726179500579391936211928034281136629927105890863134874051543731 else 5676058625896962222461412619378828737343920308206247728417701511046620697293412632787186382363958463814105698483883830240698014413584330586839599775318762168866479615323528350572673114780944554172352109574601311533147372121167555869492686616854770303262325947215466672696012541779497819230581122391776609302687222452743835304740898785080809841489419230656875465229885042997873404113947419559042482176))) else (if Nat.blt page 16 then (if Nat.blt page 15 then 8035031468211311901941849815088680864997940314814307051734352937262378932493270535446424770319686063390724594172714815375530043996813582217228981459564128308704954346180429388410154126362385021845370050912795127241422682726415649657014471157427403967019710365288538790092806826488681936715856506187877541917480984577136275598572381685250534725182351698228004871256350932104349017373147136 else 2008104897264584348535591743826058221818789673637984561672785734035119511627090053598818774914581621442674329965646649781727461728814017752924483583707657694337542341443462003454843575884385535034993424606239204682625397261544599827839129248736512460951215293678571043960658285773362188102269825585573552161391858058711705897063908288091541340527901907902850782984601978492782805648518366101545) else (if Nat.blt page 17 then 6774636341730303208516659069920036523395904359506364515898197460224887132539376667006816713767597341919866124329409877517379439546280495233769118059461158133497826319175794021964312527450066497191167956959911162181683239029589523151394790621203817498565008157231246740062410169600306598582268621203731552498844236197066246694622067726070711886782185855331219820633048396979913990847113108088483217427 else (if Nat.blt page 18 then 4211264532122850988193599571158362587181026041017089342387997852787618712509406649069171598452007887702889886642961542386035480338307333407306095348751709471769214976687302244211845083432351988128138687718789574534016371146729927195053908135454510806568994605774692463567803125601531300441862283463645653362342789780772120096225893642093615733090618594247895061972736771248515475758254680290296332288 else 842801380567052558991848287606483685789678555506342500429736859209249105072933844096279223014879574392520370218180168717099088198056317936236725420512732328884364997444642076902680953222021968198693070409499039937206863892267487928977588278250532275878828573715422682745776192636499556126553429439126485311655624178411989034791135404651158280636694533052017148385716802213674809320747560942968716132423))))) else (if Nat.blt page 28 then (if Nat.blt page 23 then (if Nat.blt page 21 then (if Nat.blt page 20 then 9704372865680355840610335284230272973085060104934914048654095934586465596662837484936650186384918294471431745138749168805054772512224371437658718735118639130703498577475445948913656856935746541597512754898789447979274822324440859319086555348090661260676577538790701825893940136339368936243037488552978657605496913786368701686200998856456360677769229448995796260739594076931064653267795782606931361839 else 5676046664702993364789423923619516878339572389290979481198865371724073662209982140705356100834768707035298938260507659818066214281741183300982182935281209803311430368300689573427683733064042209448672941984532910237415790935544758938343461142034795627193355931627227147921765902558277387581986295934044519631567758658642381885337776284227951041643051354160899568632412706873066795526489455093870494357) else (if Nat.blt page 22 then 3478890272641537171213834657586114320108953149097186238325662054544001884539283204056491217427573399710194511099003844992264603958527028642800601762021261758570118033272021606064412516473864404921105233365464819420444368720359183095782547063565667241288749251613306944932352879963390726117565778296743152788441873561050074545792027079845110923198317133865231418922314802425142807015559212762688126993 else 791002846794494330226326209055629695285985586970773496761585085039952064407031210184460567249275307611566183816384922759270859545119186542035734024401608317062502289479989918328882460827230582747367348319462778249772186902564266726608979113139524184570079245868219198357935125198049955908109284570455275295433815822034822054311859286925999135347888437724710385837336238209459681191002131)) else (if Nat.blt page 25 then (if Nat.blt page 24 then 9704208813828760734048215824883627416745020048676672094401043286547572562857587161331392016901778129409426921827074704365824236493950429165130759030772653866563944751655509038223116315493479247320069699308747766781391386078700760267680814524599130560808909515576126236518684450450463156326837335081751269642075481706793779670497790974630585006794729398232832153190828548026034099462483952632288247808 else 10802798490865978922554648917832485817531046549759045087627558790826253617685625386939437008339770197429122467764093433801411506271623868331854027542012015008062737294960492771088524716881502502657208654333720071017901043004018882494788682731653132013860210128476119716453444763195012602231785499907404125713223416704331544752482422325491963954237745188944752113771921788893856258825494743813617352704) else (if Nat.blt page 26 then 5676048672777749257400547920357629540885123898434784399656085039244906941609943519772521019004705848910504958857053625382802625095195560153657869904962885968071448948397254030713041866915593077420718820228406363810089938583703908485230513511600900430885707014165622492713828480241677272423387048062234278692188985958609911897359373934418360468859211506304379472084623486486617951945843773057655636015 else (if Nat.blt page 27 then 14464764081873756282700333499392462585507761518299146768924458224579879639742473178540562895275033411119143895372999474903937983483457320557146652828816713349380438254653739348592028745985433777802207781866627522185194466227141190728987164888014403337267042590810132565967962818336596301987223403222835257404378386468672677684196503775895856235205096565734206112648408856089955742494263573234113839104 else 14464764080990039574268089228962131010324022974973364383354580799780562819134409723507872515288741475418167121282540520979267454197404543876986437341158991323471315116929183605026836175525746665209784310307831307297348932694075469770491147926031049455659319373197074775697898749563775614196339603412857922869727029814591378310514272072410920251693807649886792441066346614970426510455541377885498507301)))) else (if Nat.blt page 33 then (if Nat.blt page 30 then (if Nat.blt page 29 then 5309850105679887944984488451138099275320997292650733565295098119169103598880009891502838773160965330997559244727692634332384396328150882798702876710262880697398535824268617480804210485873726046091553970904215667650059672700024044415682914667169037063880894618887811230151535010995038271008821063507879413661245263140634860723979487271577061802052929895991131012730717495027737856315653290449776410775 else 3478867310617857619127768456494451967868388408490369678017748056008344232555900559547919510462500474482035223815467867489838220318244894339634877093598710475444705422465430038875055715876628899016155706455997526823650388375849825749358246895398807981747256376138141878965059498737757364449735774649732372671660519502883425239365730175125099180500104107663237305009844239905929908719588042166400712727) else (if Nat.blt page 31 then 48154847510131397729618392680975385856565706170431097289585986482143884989886362412020730266880711452726169556003911581713007864354392577220218162711691331625834485749889307602320542426299999552922291267000190626068937728278617130387707486154313057577320315127952940172799807090561254558542626557181871525800798844571142927992868026264859688499947219753095348635529742097286748200695387482203199897600 else (if Nat.blt page 32 then 4627328061136067634972367477675661003306861774975106205772916674326409043156909408100122220026289545804655033032400198892703345632441345413160939712710776732015881665433400694402164453590813484202900919728635468730722554028114484820837242850546046455234471287377222320427580430085160136026849507668047518445372946344983479150012702729997177605389355476409183006443237959522281367324001350713344 else 4211833431462629127372190953833222701323496929029793742727463645327478037342004562641090271602762709583672577421150674268115066194020561885607780149170856841126809771376615247566479941698626140264232280335804155338439355172784820303975111002526774408042112148601395941354127839562269494592113464085923206383627826619360216287936817774846158807207502621724479362232039277700760680289415247175304085523))) else (if Nat.blt page 35 then (if Nat.blt page 34 then 320474246084982492084054073513092146006244451795191628049930743991518063999848015184107832258941490133594662686716382466585724243596490480733005047446291046467813365044828345031876613311402777512679713748302914252894063109662419967827909077052938467823102824662483506421791290718547911678819705178582246008836678297180992275631662182312623568998782980678735876556062720 else 163528004964015588941142866121253361561005448747700003316639381007411931405567591473825519341063026807533619121440783701137531491768375481538627059304637149222535127972244830561014284941409516391479110430645118385330673342179332949950039955053733379004002840877427470415373957255572477431704706081878915630220347869500830947941121490964039135068376907481093700086023512365851736489529469181100032) else (if Nat.blt page 36 then 377186658531630466545469809255321966953792731597959456866669860461538387854113156605239933027100502345787931022876985520638515270839029164040440203407972583100587028808291040674481870421591320380978761492743767302752333010438354821268005577875082101150722200625122954934452292098393326322915695807882753956004628264384802825990999208732264961564799895943802897410928710451237748777 else (if Nat.blt page 37 then 691015020684610947081259810982861586079150504637286244413525055673561595098257641927565835301043665855750202056109629857999630993059522402210917272935675851574154449180381443534563455159097605329673249490009613007282014074879308697166238707881318028795086732139069142357832557813423952871681035866452846236013154505792277313699638995773812464985728479557722416992294331744256 else 48059134061336163647493185039909931770228421043584134420466981334246584299463408330661728057679105095681765912258190624077623200460158087738697029372236665067020268668713871390133757603700587604128890708113473889445191846314765510739580634374470854111095043035532402494081701095181979790638412895714999540438429584437937794256888473614801881190383827316410130270682550659710976)))))) else (if Nat.blt page 57 then (if Nat.blt page 47 then (if Nat.blt page 42 then (if Nat.blt page 40 then (if Nat.blt page 39 then 9341978964810984750838378548097467017079654329406701629194044886675806014842616858760398397006985483284260595734323867943986640441938576889017471350250707095287773200368588190686055492023607273242650592872903743607571907399391367736825576102340655428372049104750389707120470216070279911890895811798269180532509052637078432031229075801045467306747010958821294631172000465506795607457580114247680 else 30577412677535906455246729496698030535699880767611415200017631608356059403566454639749349969801121521763858268912850259757800019668972742239846396440593526992238552448310073828048859873614730858800049225340960121321761215886647559080976883549576171857605071883083716648966719695695069951352290424390476056284102827177498330681566943182968696020578550427787501488567316988724768489243905037191184646144) else (if Nat.blt page 41 then 3478870541017406008374216051513021502247455999046172781270245521770984991781946163642990367036711530516590056046403482609264037593160476949682846389816891164327496657326981892443699957461265692782732128633611710602208462506869825068678531462458702896965309873507523157033618907349307356955267137897690691389652487945778523710414877204695348251900598731810651560494530714156057794858073448732965208064 else 9704733622597086430866029800990213969135147794810260417982631608744351758643739431295812238484932988264360798974518422403706730527473755088650048216030224701118675590633151308710616318741602460165129566310633666491261205882851840133984901998846205601606652604763009848062179907870243521625725516494468213479025810548955639034894905129486167767674620454268761332254184440728723140625656181045363474461)) else (if Nat.blt page 44 then (if Nat.blt page 43 then 81807670814142528940710028895078769012671325663729581056589805947546923313948290921540154938389188224924339080078545411431532226532511502053822356761346262959960334648436049341036084988979692527300617703563153891598660086345538518026005728895820533669038878456903950515249941998078634406439527034677440841177815748719710639351483068322377775972267413983811458543243855486304709490656232087748637 else 1484241613484561299812864051453509951673399150492961063722040783976408681993957792914660212189630769886978469258483703329824415268014970636187168462464555215708381012634646379864707357590358306078404152621196775992135159863239241247183659732503779549378200445880936920426185236885386023684164795071580145730649144626833825936804566902612827746779232380789313400396379959636859459224447324521367) else (if Nat.blt page 45 then 2955928635780379116636630237594025519744678881721807754545943874908683819775344763664041611181267099380929279056612372080676072792428607823724352624896168481103096740810848586021932839400569581025823667955643133408845021060354517223544732311921725816343655212506624430093705759429865509388155212911582583350947150699522085861654156144587973981578990734517156389224829984308081407016566851 else (if Nat.blt page 46 then 707758069553037719668857192994534574994873693652086853715188693127876196347359029088669130180753708357434687330765250016615350905879853088820190697570767209101209248632057855252223595579792204143505493865698545230612691340115300119023051489138940256321673343994774568266539720699094976798452044981145325228162306779896315030388090684055181036961839560006350010467376630204371066096189440 else 121027962753600204539129202282834176907881278555223236416493452041170478542146982669499482162353443219191877798768482048877404808417451638460686826036695815404729547170911731803085284247835448732374538279297942275708018170503281113266614455223072177620927588068341773698530416632865568221298827273153604144351318627105707432492789485609750959479341096561469607616319961581303701295527569054721852309504)))) else (if Nat.blt page 52 then (if Nat.blt page 49 then (if Nat.blt page 48 then 3050600434852854179666808042399055161996144662356151876370960249165463009887162633630279815003758913568051923913869239231069662045405898876904880498591735296361582929575829774150228174160661152203462755567141684331994574547361028224002577873505303373377489213740537239884430645829971550772804901815424517588307820359064900828568281405167636003735157891200861293190335218890373541128005452621444865327135 else 23253786289736666361937001249156162494186342446651933330426667318248125981218262131526246821877185130331770544839529419120480002285182451408489266326144212313361424730338604036491366303990902951280929279193325642758551648872092145712339667726863928140003296592623990264443374348370316106029095194245649922351364968669508514131634525191557236552968673646163435713572807203774299853709940868504088477733) else (if Nat.blt page 50 then 1658853202161144553446892686804973640903111070197610540720611316372238713666752385743753611256853060445266616298710565135103982612327194615385623307571929276220512901736521350830066321298267878448446299521739423493539614277609426012446359536424324130796258881662976784745975154494024056940955890194428003979807111366331496162285693252216451113465359922684592989742076035048854023238644112818205 else (if Nat.blt page 51 then 5151175733027109064640122827502596980958545143005652888368356301405519074094266830598762288529691508547931272181261479445691774104325954873860739862067405778930135635332597436500257534706534578958711613999416101147186943229453038771508694772817197655563213402123652181009892657820404793971832994974215249801795301132529339996469163953355262995134878132504766578942408601529403630860130475573248 else 27647847102777111812309189552714932539525320436298403193603927559464876133247139110577586144461091988758523861659976867698589007520847023396898925092741397657075414119572571768793833091801223883100380151396846915921117913154971145989956600999097879140052175901284336302995143509978925676941403586070598291250077644197405695893736692728612529485346398186115023313943253310611658133313404318371335372800))) else (if Nat.blt page 54 then (if Nat.blt page 53 then 7770418921758050470490046516075472384477184759988096705000860639812477080326154078229383439136363739843904454720807455673620532796839528911598868021603291045064027156560101031476002882611913149863005663285106575290324675193699497482248028492691574345212252327683425143298394438910321062105799844575518578866058101882220698360604135189105836489504282163648771463659286368561542439665130669081169 else 372349618244341857119674059154259214702657231160773237229277315641160993309976708260527932354243024521336553578450071697918407826175984496247682092111368926168987131012226535004979195463181382894503134495030255188237556421903751767850717240704150648421921007147123336621858461143285159074831022721420652833346795385924480016727542949747667338879776389408103596032) else (if Nat.blt page 55 then 6198874032658937629834341995266614427768221424252011457734086997223194140571129320132159447334670254506236850104462791214150729213292112503930914822222476923553721262170883741684190868405460223768636437786657894754192636644689504835969197387876551099329783038453801738320023041054348640959153465870193407831714087175552305072342941124663366435944312319633873029000412597721498400301245041475584 else (if Nat.blt page 56 then 3478867310617857644756126112863908138277719512825549282654276882343898517084319819559521321264737248606912804301589611213823696503766715624161311309687799311988674108536503399278855570761167112225587714133847151093715439964614701183930510645685448940685124007644609775823791986500430676981041607195738105625960273949375446512447193495319653031952211422963368459756661637000410709612863619633600528384 else 3112678522023082734648144440463185668516776431654759090662934040314856497207115290078460787948773950457667840158051190668747349500258460491190324248217008969154374083662614201941593512684710089342209670258033177134724610666804268238810148813293107559893486102478691568121958789965440116407992443891664618187310405413439979430625127650509325295209607335811633193189797370976997280127199234571307581519))))) else (if Nat.blt page 66 then (if Nat.blt page 61 then (if Nat.blt page 59 then (if Nat.blt page 58 then 3683388098342865303132471501417284635578767224068599505585951971768266751761359167348060698813114094906673401013393707310139836839875544086357507808464009498869513610870767793131631232256341054714880602755552663482460339313607755386501769396072492589677110427733004791264250566045758153949767470014377848539085393609384429125790829803373934443850696939703952047086779737054097707894195843080146036720055 else 672083567224289554892172231864590357807094883856148548649962132952956399292873719818422082726635660330690619468823333779499418497516032630929330458310099176840998941068520746135096881508307722012371122893917357978089219226451838647176848977294419811059941084921767967365874640094603300977985126725870187209844421383984526013555614732247771366528939297649121893464513408139264) else (if Nat.blt page 60 then 5151175733027109064819976052064112173367748857436848270146990543606253604805442693055875036446951762517181923570147443953656723141923134036558184778411102123479310730917142911719647407758936307118485291816517629783221948469385365439585855187857423347876822197028077010280280281809102363176703332910668228322751928311467689182197832133856993384372663246419304974624168563249005917305984801308672 else 9704212917308692023367878049816938081083018674940294450620864472404388499234612122329526399774838103468881463038521282150050828007352892054562351855915206695696336470090752446514021189160884181698767405778635515879316882022454792726002964213954074615355392083423025766354529030975617666076655619755224191911186754937528726493060113629169007540548804002102642505691174109079793888959511650619835285504)) else (if Nat.blt page 63 then (if Nat.blt page 62 then 40423633294759752491029546013147804981424124208241581027424404201708700173801588814604766905538296862593994883836587833531739067403383068829219408703524885536505417524895481839862072473160865744647614350098385750456930680108976852334481785677147003430441273483594184860550237225819343776971318841826863385410981911758419100717595976193446951502433844537411038357638413113471766294741274670923819 else 391463146082899928574503103771845101323247485865972333444565660219461243606701232710036510504747762948109664498209343889299747032245272010222381004179086668923318654877170628068285174604862817692703357267414962947043947819246334027614390741840200236134045790566653473716629709991918118968952109342970193597041868764156601283458682744303007354135039367360954498586604842276874697207749541888) else (if Nat.blt page 64 then 3112673283539286430917152425551249018866317841251751511939322913866981678544167217384195230426932377128358562481961113308681050502244123304185255893624291353189397103931167846108034136533744668933192575550015624223994978162804872789390693280990563970709292587075705093652046951042083331309871141129237853553761991287493049969202363671568845619582845118992170973071497484652881843005582516624803495936 else (if Nat.blt page 65 then 7507029459755032075402113164653190966369259810161980133266148147108989960941978579059110572051170211739799176315874147624484408014285387967800468612286967173997321987574657305841883956930093526337176934670806079487966567055843057843312779705861616013672921586042276876673581714126699872022776818786952635004743527725093379181467450904272478848145156688862460565899806098781422060157919452384469188637 else 5309850105681594845864413412587715563709120141803237024941188701225251800499263049792019726958219448518124192237400846359185594813098006013608395182437241131366119729829501699501190110433628777276697337544324008586213609737549762111172594580422574082302316260268033014520275430579415404915497456206013749086088953803759352676096092486709944759505725517462429424666948343358161301030465912739018572389)))) else (if Nat.blt page 71 then (if Nat.blt page 68 then (if Nat.blt page 67 then 8605620795644744692869937046624878489185133984638727977378772163036750350203767858040455612087465535124774230329091826351517586918628530773277186520005692111502349327328484974824193212004270913100353579725267022524374090014110158030067243728448577853598839385627745783422188089170117651690658968775924152910972712578796084321204301433723496476739481991955588162742845627189025020455928899255108894720 else 4211333680109295040902022380244201573273094000881820076841893792534322213938371566369405753938877889866221908103468624069923064689606717391008056716025781028645677273213704688338981875538568889377214242236430691323047745420677730572208482571079421925666811351040293417654624753938231288760322997991751477321292365110361847665861913267116384430579748940570502928273602652495876367596991854036050247861) else (if Nat.blt page 69 then 428071434220750812675001807397272149380182441253498238669393619461011536476082696839697705609520394757576679965084652020314474679299978737264947903396307929843420319603653351268413705733258790992546298215585147395630739229834257191805656876778607822795570740158660576747752439299357378482189103622108610450961381580744280320576810652546056958519370320367792435119700759989429581495964093844029457 else (if Nat.blt page 70 then 19566649592250357358606316329351813647659487353306771880460660661261759079484040355010554658844426455519741841700526417913263083931343262502505919157289465670077427950315186088865079610682087288051460998233679558959679638449180948133835047010835723043177335732756896775032336316169085551308534831404946221846561168568041870892457860791787185130484484401987753869312 else 92098434591620125390593024175150941956071258478084858542176067902364491696275336068507005526930608185103775898853810048073909762936172614231106915837799080840220087479577789048553325262589835858122872960977820224096310083807560906998719338032376542300107429792385089049971965736578457819964159168776159658475779689335651580885409868012052564840423244776618652192204045676912065056264893650131421757440))) else (if Nat.blt page 73 then (if Nat.blt page 72 then 1290583592138385486158730035194929200044144689829097066721163888103735001447507912477778580225081304452413677915182020375674687698437684860050533841529700605144041709453497471426416082036332751622240813092922710790079724132435276747266768541904448574756984886957524847233235105052758508824507880638741410337921014299517702429003004134637161183514578666016550069511045264366851706039828480 else 40830916329883276266604871973627429221226828742419322476392012823895259299852218499020008021627951840482130006527658482019474116964803494228893177418761013488688860951115311322640391793687350665235200336906978140943735008356671481871195095873421895567486581724091091747624380829549104583210945955278896811868429891883831077009168282618407015305458193384711743271877661331502570109577655327938664464401) else (if Nat.blt page 74 then 19941598087824226107087037662080265136478351290142235366859883712209349715414606563278732220657510327532421407977990251116029392995641514339453966372963607696559678915003120414982381513740942512307078864800784539742650440184376581566977943089192819669995591997182276005976274871587128927914713851648592908479760607293011199374391754944471008465779975211303487294155698154432410932062715935 else (if Nat.blt page 75 then 785674612559109958969239256456183443977890319576324170206291912250370755272657025777077645102275850888862844522858444650101127079452753680888153605574830259150300590061288637896951948333261617273377035159326913868505721413763071728847937225815481442756649194613800360201948409422206866691799434780381161937285963114046030365013110249324144423029899351304276978270221975426189 else 5863033549572161411886327821638809225333676554875923317992794101639020875)))))))
  (digits >>> (21*(i%64)))%2097152
def hint (p : ℕ) := if p%3 == 0 then 3 else if p%5 == 0 then 5 else if p%7 == 0 then 7 else if p%11 == 0 then 11 else if p%13 == 0 then 13 else divisorAt ((p+divisorOffset (p%1543))%4813)
def comp (p : ℕ) : Bool :=
  let d := hint p
  Nat.blt 1 d && Nat.blt d p && (p % d == 0)
/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 2 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 2 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 4 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) (_ : ℕ) (l : List ℕ) : Option (ℕ × List ℕ) :=
  let live := l.filter (fun p => !dead X Y p)
  (minOpt live).map (fun v => (v,live.filter (fun p => p != v)))

structure Spec where
  charge : ℕ
  scale : ℕ
  base : Bool
  deriving DecidableEq

def weight (P : Finset ℕ) : ℚ := ∏p∈P,(1+1/(p:ℚ))
def padding (m : Spec) := 3^(5-m.charge)
def upOkA (m : Spec) (Pi S : ℕ) := Nat.blt (3^(m.charge+1)*340282366920938463463374607431768211457*Pi) (340282366920938463463374607431768211456*m.scale*S)
def upOk (m : Spec) (X : List ℕ) := upOkA m X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/

def ledgerLeft (m : Spec) (X : List ℕ) := ledgerLeftA (padding m * succProd X)
def lowOkA (m : Spec) (O : List ℕ) (S Pi N : ℕ) :=
  Nat.ble 5 N && Nat.blt
    (340282366920938463463374607431768211457*m.scale*S*(N+1)^(O.length+ledgerLeftA (padding m*S)+1))
    (3^(m.charge+1)*340282366920938463463374607431768211456*Pi*(N-1)^(O.length+ledgerLeftA (padding m*S))*(N-3))
def lowOk (m : Spec) (X : List ℕ) (N : ℕ) := lowOkA m (opens X) (succProd X) X.prod N
structure Ctx (P : Finset ℕ) (m : Spec) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1

  led : ¬ 3^4 ∣ ∏ p∈P,(p+1)
  cap : ¬ 3^6 ∣ padding m * ∏ p∈P,(p+1)
  root : m.base=true → ∃r∈P,1048576≤r ∧ 3∣r+1
  lower : (3:ℚ)^(m.charge+1)*340282366920938463463374607431768211456 ≤ 340282366920938463463374607431768211457*(m.scale:ℚ)*weight P
  upper : 340282366920938463463374607431768211456*(m.scale:ℚ)*weight P ≤ (3:ℚ)^(m.charge+1)*340282366920938463463374607431768211457
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)


theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p≠2) : comp p=false  := by
  by_contra h
  unfold comp at h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega
theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ)
    (h : firstLive X Y f l = some (y,r)) :
    y∈l ∧ dead X Y y=false ∧ (∀v∈l, dead X Y v=false → y≤v) ∧
      (∀v∈l,dead X Y v=false → v≠y → v∈r) ∧ ∀ v∈r,v∈l := by
  let live := l.filter (fun p => !dead X Y p)
  change (minOpt live).map _ = some (y,r) at h
  cases hn : minOpt live with
  | none => simp [hn] at h
  | some v =>
    rw [hn] at h
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨mem,least⟩:=minOpt_some live v hn
    have iff (p : ℕ) : p∈live ↔ p∈l ∧ dead X Y p=false := by simp [live]
    refine ⟨((iff _).mp mem).1,((iff _).mp mem).2,fun p hp hd => least p ((iff _).mpr ⟨hp,hd⟩),?_,?_⟩
    · intro p hp hd diff
      exact List.mem_filter.mpr ⟨(iff _).mpr ⟨hp,hd⟩,by simpa using diff⟩
    · intro p hp; exact ((iff _).mp (List.mem_filter.mp hp).1).1

theorem firstLive_none (X Y : List ℕ) (f : ℕ) (l : List ℕ) (_ : l.length < f)
    (h : firstLive X Y f l=none) : ∀v∈l,dead X Y v=true := by
  have hn : minOpt (l.filter (fun p => !dead X Y p))=none := by simpa [firstLive] using h
  have empty:=minOpt_none _ hn
  intro v hv
  by_contra! hd
  have mem : v∈l.filter (fun p => !dead X Y p) := by simp [hv,hd]
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 2)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 2 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 2 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.


def reserveOk (m : Spec) (X : List ℕ) (S : ℕ) : Bool :=
  ((padding m*S)%729 == 0) ||
    (m.base && (padding m*S)%243 == 0 && !(X.any (fun x => Nat.ble 1048576 x)))

theorem reserve_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk m X (succProd X) = true) : False := by
  simp only [reserveOk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with full | ⟨⟨base,used⟩,outside⟩
  · have d := prod_mul_dvd h.1 h.2.1 (T:=∅) (Finset.empty_subset _) (by simp)
    simp only [Finset.prod_empty,one_mul] at d
    exact C.cap ((Nat.dvd_of_mod_eq_zero full).trans (Nat.mul_dvd_mul_left _ d))
  · obtain ⟨r,hr,big,d3⟩ := C.root base
    have nr : r ∉ X := by
      intro hin
      have hit : X.any (fun x => Nat.ble 1048576 x) = true :=
        List.any_eq_true.mpr ⟨r,hin,Nat.ble_eq.mpr big⟩
      simp [hit] at outside
    have d := prod_mul_dvd h.1 h.2.1 (T:={r}) (Finset.singleton_subset_iff.mpr hr)
      (fun x hx => (Finset.mem_singleton.mp hx) ▸ nr)
    rw [Finset.prod_singleton] at d
    have d' := Nat.mul_dvd_mul d3 (Nat.dvd_of_mod_eq_zero used)
    rw [mul_left_comm (r+1)] at d'
    exact C.cap (d'.trans (Nat.mul_dvd_mul_left _ d))
theorem cand_mem {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX hc2 fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 4 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp


theorem partial_weight {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) : (succProd X:ℚ)/X.prod ≤ weight P := by
  have pos : ∀x∈X,0<x := fun x hx => (C.hP x (h.1 x hx)).1.pos
  have sub : X.toFinset ⊆ P := fun x hx => h.1 x (List.mem_toFinset.mp hx)
  unfold weight
  rw [←weight_list X pos,←List.prod_toFinset _ h.2.1]
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p hp; positivity
  · intro p hp _; have : (0:ℚ) ≤ 1 / (p:ℚ) := by positivity
    linarith

theorem up_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (chk : upOk m X = true) : False := by
  have pos : (0:ℚ)<X.prod := by exact_mod_cast List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have lim := (mul_le_mul_of_nonneg_left (partial_weight C h)
      (by positivity : 0≤340282366920938463463374607431768211456*(m.scale:ℚ))).trans C.upper
  rw [←mul_div_assoc,div_le_iff₀ pos] at lim
  have v := Nat.blt_eq.mp chk
  exact (not_lt_of_ge lim) (by exact_mod_cast v)
theorem final_ineq {S Pi N E F G : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : F * S * (N + 1) ^ (E + 1) < G * Pi * (N - 1) ^ E * (N - 3)) :
    (F : ℚ) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < G := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (F : ℚ) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      ((F : ℚ) * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        ((Pi : ℚ) * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk m X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change 340282366920938463463374607431768211457 * m.scale * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft m X + 1) <
    3^(m.charge+1) * 340282366920938463463374607431768211456 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft m X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX hc2
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * (padding m * succProd X) :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      rw [mul_left_comm] at hd
      exact C.cap (hd.trans (Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul_right h2 _).trans h1)))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft m X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP

  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have lim := final_ineq hN5 hPipos hnum
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at lim
  have hQle := hpath.trans hRbound
  have hs := C.lower
  unfold weight at hs
  rw [←hsplitP] at hs
  have cmp := mul_le_mul_of_nonneg_left hQle
    (by positivity : 0 ≤ (340282366920938463463374607431768211457:ℚ)*m.scale*((succProd X:ℚ)/X.prod))
  linarith only [hs,cmp,lim]
def search (m : Spec) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA m Pi S || lowOkA m O S Pi N || reserveOk m X S || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search m holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        lowOkA m O S Pi y || (search m holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search m holes f X (y :: Y) N O S Pi r)

theorem sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search m holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · exact reserve_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        rw [Bool.or_eq_true] at h
        rcases h with lo|h
        · exact low_kill C hs' lo
        rw [Bool.and_eq_true] at h
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search m holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h


end OddStageSearch

namespace OddStageTwoParts
open OddStageSearch
def x0 : List ℕ := []
def y0 : List ℕ := [3,7,17,67,83,331,661,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0 {P : Finset ℕ} (C : Ctx P ⟨1,8,false⟩) : St P x0 y0 5 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp
end OddStageTwoParts
namespace OddStageTwoNoSmall
open OddStageSearch
theorem cleared {P : Finset ℕ} (C : Ctx P ⟨1,8,false⟩)
    (h : St P [] [3,7,17,67,83,331,661,5] 5) : False := OddStageTwoParts.d0 C h
end OddStageTwoNoSmall

namespace OddStageFourParts
open OddStageSearch
def x0 : List ℕ := [607,19,5]
def y0 : List ℕ := [1213,1151,383,227,191,151,127,113,71,47,37,31,23,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x0 y0 4849 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x1 : List ℕ := [367,127,23,5]
def y1 : List ℕ := [2539,1523,1279,761,733,479,383,239,229,191,137,79,59,47,31,29,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x1 y1 2929 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x2 : List ℕ := [10159,8191,383,127,23,5]
def y2 : List ℕ := [94207,16381,5119,2539,1531,1471,1279,919,367,239,229,191,137,79,59,47,31,29,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x2 y2 81265 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x3 : List ℕ := [8191,383,127,23,5]
def y3 : List ℕ := [15319,10159,5119,2539,1531,1471,1279,919,367,239,229,191,137,79,59,47,31,29,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x3 y3 16381 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x4 : List ℕ := [1279,127,23,5]
def y4 : List ℕ := [1103,919,761,479,383,367,239,229,191,137,79,59,47,31,29,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x4 y4 1279 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x5 : List ℕ := [127,23,5]
def y5 : List ℕ := [367,239,229,191,137,79,59,47,31,29,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x5 y5 253 → False := by
  apply chunk_sound C [(x2,y2,81265),(x3,y3,16381),(x4,y4,1279)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d2 C
  · exact d3 C
  · exact d4 C

def x6 : List ℕ := [6143,3967,47,31,5]
def y6 : List ℕ := [24571,20479,8191,7933,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x6 y6 49137 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x7 : List ℕ := [20479,7933,3967,47,31,5]
def y7 : List ℕ := [63463,18047,15359,11279,8191,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x7 y7 81913 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x8 : List ℕ := [327619,16381,8191,3967,47,31,5]
def y8 : List ℕ := [288767,245759,238019,144383,131071,126943,120319,90239,81919,45119,23801,20479,18047,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x8 y8 327619 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x9 : List ℕ := [16381,8191,3967,47,31,5]
def y9 : List ℕ := [360959,327619,288767,245759,238019,144383,131071,126943,120319,90239,81919,45119,23801,20479,18047,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x9 y9 262081 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x10 : List ℕ := [1048447,524287,131071,18047,8191,3967,47,31,5]
def y10 : List ℕ := [288751,262111,163819,126943,81919,20479,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x10 y10 1048447 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x11 : List ℕ := [131071,18047,8191,3967,47,31,5]
def y11 : List ℕ := [163819,126943,81919,20479,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x11 y11 131071 → False := by
  apply chunk_sound C [(x10,y10,1048447)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d10 C

def x12 : List ℕ := [18047,8191,3967,47,31,5]
def y12 : List ℕ := [20479,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x12 y12 72185 → False := by
  apply chunk_sound C [(x11,y11,131071)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d11 C

def x13 : List ℕ := [1048447,524287,131071,126943,20479,8191,3967,47,31,5]
def y13 : List ℕ := [1155071,1048573,786431,770047,288767,262111,245747,196583,144383,23801,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x13 y13 1048447 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x14 : List ℕ := [524287,131071,126943,20479,8191,3967,47,31,5]
def y14 : List ℕ := [288767,262111,245747,196583,144383,23801,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x14 y14 524287 → False := by
  apply chunk_sound C [(x13,y13,1048447)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d13 C

def x15 : List ℕ := [126943,20479,8191,3967,47,31,5]
def y15 : List ℕ := [131071,23801,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x15 y15 126943 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x16 : List ℕ := [262111,131071,20479,8191,3967,47,31,5]
def y16 : List ℕ := [245747,196583,144383,126943,23801,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x16 y16 262111 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x17 : List ℕ := [131071,20479,8191,3967,47,31,5]
def y17 : List ℕ := [196583,144383,126943,23801,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x17 y17 131071 → False := by
  apply chunk_sound C [(x16,y16,262111)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d16 C

def x18 : List ℕ := [131071,20479,8191,3967,47,31,5]
def y18 : List ℕ := [126943,23801,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x18 y18 131071 → False := by
  apply chunk_sound C [(x17,y17,131071)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d17 C

def x19 : List ℕ := [20479,8191,3967,47,31,5]
def y19 : List ℕ := [23801,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x19 y19 81913 → False := by
  apply chunk_sound C [(x14,y14,524287),(x15,y15,126943),(x18,y18,131071)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d14 C
  · exact d15 C
  · exact d18 C

def x20 : List ℕ := [131071,81919,23801,8191,3967,47,31,5]
def y20 : List ℕ := [262111,95203,20479,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x20 y20 524281 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x21 : List ℕ := [81919,23801,8191,3967,47,31,5]
def y21 : List ℕ := [20479,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x21 y21 81919 → False := by
  apply chunk_sound C [(x20,y20,524281)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d20 C

def x22 : List ℕ := [262111,131071,95203,23801,8191,3967,47,31,5]
def y22 : List ℕ := [163819,120319,81919,20479,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x22 y22 524221 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x23 : List ℕ := [95203,23801,8191,3967,47,31,5]
def y23 : List ℕ := [120319,81919,20479,18047,16381,15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x23 y23 95203 → False := by
  apply chunk_sound C [(x22,y22,524221)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d22 C

def x24 : List ℕ := [8191,3967,47,31,5]
def y24 : List ℕ := [15359,11279,7933,6143,5639,5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x24 y24 16381 → False := by
  apply chunk_sound C [(x8,y8,327619),(x9,y9,262081),(x12,y12,72185),(x19,y19,81913),(x21,y21,81919),(x23,y23,95203)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d8 C
  · exact d9 C
  · exact d12 C
  · exact d19 C
  · exact d21 C
  · exact d23 C

def x25 : List ℕ := [3967,47,31,5]
def y25 : List ℕ := [5119,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d25 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x25 y25 3967 → False := by
  apply chunk_sound C [(x6,y6,49137),(x7,y7,81913),(x24,y24,16381)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d6 C
  · exact d7 C
  · exact d24 C

def x26 : List ℕ := [16381,8191,5119,47,31,5]
def y26 : List ℕ := [11903,8741,6143,5827,3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x26 y26 16381 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x27 : List ℕ := [5119,47,31,5]
def y27 : List ℕ := [3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x27 y27 5119 → False := by
  apply chunk_sound C [(x26,y26,16381)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d26 C

def x28 : List ℕ := [131071,24571,23311,16381,8191,6143,47,31,5]
def y28 : List ℕ := [81919,49141,20479,5827,5639,5119,3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x28 y28 262141 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x29 : List ℕ := [524287,131071,49141,39679,24571,16381,8191,6143,47,31,5]
def y29 : List ℕ := [1048573,770047,317431,79357,23311,20479,5827,5639,5119,3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d29 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x29 y29 1048573 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x30 : List ℕ := [49141,24571,16381,8191,6143,47,31,5]
def y30 : List ℕ := [39679,23311,20479,5827,5639,5119,3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d30 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x30 y30 49141 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x31 : List ℕ := [16381,8191,6143,47,31,5]
def y31 : List ℕ := [20479,5827,5639,5119,3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d31 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x31 y31 16381 → False := by
  apply chunk_sound C [(x28,y28,262141),(x29,y29,1048573),(x30,y30,49141)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d28 C
  · exact d29 C
  · exact d30 C

def x32 : List ℕ := [8191,6143,47,31,5]
def y32 : List ℕ := [16381,5827,5639,5119,3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d32 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x32 y32 16381 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x33 : List ℕ := [47,31,5]
def y33 : List ℕ := [5827,5639,5119,3967,3719,2819,1879,1487,1409,1279,991,929,751,743,619,563,479,383,281,239,191,127,79,61,59,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d33 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x33 y33 5889 → False := by
  apply chunk_sound C [(x31,y31,16381),(x32,y32,16381)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d31 C
  · exact d32 C

def x34 : List ℕ := [499711,131071,191,61,31,5]
def y34 : List ℕ := [488959,374783,349529,245759,234239,117119,81919,78079,36671,31231,30559,20479,15359,14639,8191,7639,6143,5119,4583,3659,2927,1951,1279,487,479,383,239,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d34 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x34 y34 499711 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x35 : List ℕ := [131071,191,61,31,5]
def y35 : List ℕ := [349529,245759,234239,117119,81919,78079,36671,31231,30559,20479,15359,14639,8191,7639,6143,5119,4583,3659,2927,1951,1279,487,479,383,239,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d35 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x35 y35 262141 → False := by
  apply chunk_sound C [(x34,y34,499711)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d34 C

def x36 : List ℕ := [8191,6143,487,383,61,31,5]
def y36 : List ℕ := [5843,5119,2297,1531,1279,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d36 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x36 y36 8191 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x37 : List ℕ := [487,383,61,31,5]
def y37 : List ℕ := [2297,1531,1279,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d37 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x37 y37 3889 → False := by
  apply chunk_sound C [(x36,y36,8191)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d36 C

def x38 : List ℕ := [131071,48991,15607,5113,2557,1951,1531,1279,383,61,31,5]
def y38 : List ℕ := [40903,30677,18371,8191,6143,3061,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d38 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x38 y38 262141 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x39 : List ℕ := [5113,2557,1951,1531,1279,383,61,31,5]
def y39 : List ℕ := [8191,6143,3061,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d39 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x39 y39 10225 → False := by
  apply chunk_sound C [(x38,y38,262141)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d38 C

def x40 : List ℕ := [6143,2557,1951,1531,1279,383,61,31,5]
def y40 : List ℕ := [5113,3061,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d40 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x40 y40 6143 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x41 : List ℕ := [499423,15607,8191,6121,3061,1951,1531,1279,383,61,31,5]
def y41 : List ℕ := [262111,196583,131071,40927,16381,12241,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d41 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x41 y41 499423 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x42 : List ℕ := [524287,15607,8191,6121,3061,1951,1531,1279,383,61,31,5]
def y42 : List ℕ := [783487,499423,262111,196583,131071,40927,16381,12241,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d42 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x42 y42 524287 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x43 : List ℕ := [67108351,33548287,131071,16381,8191,6121,3061,1951,1531,1279,383,61,31,5]
def y43 : List ℕ := [479103167,383582207,286609703,255721471,250520287,143304851,95895551,75214847,31432703,15657517,14971973,12535807,10477567,4194271,3995647,2619391,2350463,982271,786431,783487,749183,524287,393143,249727,40927,15607,12241,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d43 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x43 y43 536866801 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x44 : List ℕ := [131071,16381,8191,6121,3061,1951,1531,1279,383,61,31,5]
def y44 : List ℕ := [15657517,14971973,12535807,10477567,4194271,3995647,2619391,2350463,982271,786431,783487,749183,524287,393143,249727,40927,15607,12241,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d44 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x44 y44 16776961 → False := by
  apply chunk_sound C [(x43,y43,536866801)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d43 C

def x45 : List ℕ := [524287,249727,16381,8191,6121,3061,1951,1531,1279,383,61,31,5]
def y45 : List ℕ := [393143,131071,40927,15607,12241,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d45 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x45 y45 524287 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x46 : List ℕ := [8191,6121,3061,1951,1531,1279,383,61,31,5]
def y46 : List ℕ := [15607,12241,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d46 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x46 y46 16381 → False := by
  apply chunk_sound C [(x44,y44,16776961),(x45,y45,524287)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d44 C
  · exact d45 C

def x47 : List ℕ := [40927,15607,12241,6121,3061,1951,1531,1279,383,61,31,5]
def y47 : List ℕ := [81853,24481,8191,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d47 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x47 y47 81853 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x48 : List ℕ := [15607,12241,6121,3061,1951,1531,1279,383,61,31,5]
def y48 : List ℕ := [8191,7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d48 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x48 y48 15607 → False := by
  apply chunk_sound C [(x47,y47,81853)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d47 C

def x49 : List ℕ := [6121,3061,1951,1531,1279,383,61,31,5]
def y49 : List ℕ := [7673,6143,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d49 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x49 y49 6121 → False := by
  apply chunk_sound C [(x41,y41,499423),(x42,y42,524287),(x46,y46,16381),(x48,y48,15607)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d41 C
  · exact d42 C
  · exact d46 C
  · exact d48 C

def x50 : List ℕ := [131071,16381,8191,6143,3061,1951,1531,1279,383,61,31,5]
def y50 : List ℕ := [1572607,524287,249727,40927,24571,15607,6121,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d50 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x50 y50 2097121 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x51 : List ℕ := [131071,49141,24571,8191,6143,3061,1951,1531,1279,383,61,31,5]
def y51 : List ℕ := [2619391,1572511,1048447,524287,262111,249727,40927,16381,15607,6121,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d51 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x51 y51 2097121 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x52 : List ℕ := [49141,24571,8191,6143,3061,1951,1531,1279,383,61,31,5]
def y52 : List ℕ := [249727,131071,40927,16381,15607,6121,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d52 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x52 y52 196561 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x53 : List ℕ := [49141,24571,8191,6143,3061,1951,1531,1279,383,61,31,5]
def y53 : List ℕ := [40927,16381,15607,6121,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d53 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x53 y53 98281 → False := by
  apply chunk_sound C [(x51,y51,2097121),(x52,y52,196561)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d51 C
  · exact d52 C

def x54 : List ℕ := [8191,6143,3061,1951,1531,1279,383,61,31,5]
def y54 : List ℕ := [15607,6121,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d54 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x54 y54 16381 → False := by
  apply chunk_sound C [(x50,y50,2097121),(x53,y53,98281)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d50 C
  · exact d53 C

def x55 : List ℕ := [6143,3061,1951,1531,1279,383,61,31,5]
def y55 : List ℕ := [6121,2557,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d55 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x55 y55 6143 → False := by
  apply chunk_sound C [(x54,y54,16381)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d54 C

def x56 : List ℕ := [1951,1531,1279,383,61,31,5]
def y56 : List ℕ := [487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d56 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x56 y56 1951 → False := by
  apply chunk_sound C [(x39,y39,10225),(x40,y40,6143),(x49,y49,6121),(x55,y55,6143)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d39 C
  · exact d40 C
  · exact d49 C
  · exact d55 C

def x57 : List ℕ := [524287,131071,40903,12241,6121,5113,3061,2557,1531,1279,383,61,31,5]
def y57 : List ℕ := [786431,499711,391711,374783,245417,146891,97927,31231,30677,24481,8191,6143,2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d57 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x57 y57 1048573 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x58 : List ℕ := [40903,12241,6121,5113,3061,2557,1531,1279,383,61,31,5]
def y58 : List ℕ := [97927,31231,30677,24481,8191,6143,2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d58 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x58 y58 81805 → False := by
  apply chunk_sound C [(x57,y57,1048573)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d57 C

def x59 : List ℕ := [5113,3061,2557,1531,1279,383,61,31,5]
def y59 : List ℕ := [2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d59 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x59 y59 5113 → False := by
  apply chunk_sound C [(x58,y58,81805)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d58 C

def x60 : List ℕ := [391711,49141,24571,12241,6143,6121,3061,2557,1531,1279,383,61,31,5]
def y60 : List ℕ := [131071,97927,31231,24481,8191,5113,2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d60 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x60 y60 391711 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x61 : List ℕ := [524287,391711,131071,31231,16381,12241,8191,6121,3061,2557,1531,1279,383,61,31,5]
def y61 : List ℕ := [393143,374771,245471,146891,97927,24481,6143,5113,2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d61 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x61 y61 524287 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x62 : List ℕ := [31231,16381,12241,8191,6121,3061,2557,1531,1279,383,61,31,5]
def y62 : List ℕ := [97927,24481,6143,5113,2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d62 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x62 y62 124921 → False := by
  apply chunk_sound C [(x61,y61,524287)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d61 C

def x63 : List ℕ := [16381,12241,8191,6121,3061,2557,1531,1279,383,61,31,5]
def y63 : List ℕ := [6143,5113,2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d63 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x63 y63 16381 → False := by
  apply chunk_sound C [(x62,y62,124921)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d62 C

def x64 : List ℕ := [6121,3061,2557,1531,1279,383,61,31,5]
def y64 : List ℕ := [5113,2927,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d64 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x64 y64 6121 → False := by
  apply chunk_sound C [(x60,y60,391711),(x63,y63,16381)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d60 C
  · exact d63 C

def x65 : List ℕ := [2557,1531,1279,383,61,31,5]
def y65 : List ℕ := [1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d65 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x65 y65 2557 → False := by
  apply chunk_sound C [(x59,y59,5113),(x64,y64,6121)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d59 C
  · exact d64 C

def x66 : List ℕ := [1531,1279,383,61,31,5]
def y66 : List ℕ := [2557,1951,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d66 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x66 y66 1531 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x67 : List ℕ := [131071,15607,9187,8191,5113,2557,2297,1951,1279,383,61,31,5]
def y67 : List ℕ := [40903,16381,1531,487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d67 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x67 y67 131071 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x68 : List ℕ := [383,61,31,5]
def y68 : List ℕ := [487,479,359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d68 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x68 y68 765 → False := by
  apply chunk_sound C [(x56,y56,1951),(x65,y65,2557),(x66,y66,1531),(x67,y67,131071)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d56 C
  · exact d65 C
  · exact d66 C
  · exact d67 C

def x69 : List ℕ := [383,61,31,5]
def y69 : List ℕ := [359,239,191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d69 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x69 y69 383 → False := by
  apply chunk_sound C [(x37,y37,3889),(x68,y68,765)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d37 C
  · exact d68 C

def x70 : List ℕ := [61,31,5]
def y70 : List ℕ := [191,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d70 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x70 y70 121 → False := by
  apply chunk_sound C [(x69,y69,383)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d69 C

def x71 : List ℕ := [947,127,79,31,5]
def y71 : List ℕ := [95231,90911,63487,60607,48767,22727,11903,8191,7873,6143,3967,1523,1487,991,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d71 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x71 y71 60545 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x72 : List ℕ := [991,127,79,31,5]
def y72 : List ℕ := [10111,8191,7927,7583,6143,2843,1523,1151,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d72 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x72 y72 15841 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x73 : List ℕ := [16381,8191,1151,127,79,31,5]
def y73 : List ℕ := [63487,10111,7873,4603,3967,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d73 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x73 y73 65521 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x74 : List ℕ := [1487,127,79,31,5]
def y74 : List ℕ := [1523,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d74 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x74 y74 5945 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x75 : List ℕ := [126943,36551,8191,3967,1523,127,79,31,5]
def y75 : List ℕ := [23801,16381,10111,9137,7933,7583,6143,6091,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d75 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x75 y75 126943 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x76 : List ℕ := [524221,262111,131071,36551,8191,3967,1523,127,79,31,5]
def y76 : List ℕ := [146203,126943,23801,16381,10111,9137,7933,7583,6143,6091,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d76 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x76 y76 524221 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x77 : List ℕ := [131071,36551,8191,3967,1523,127,79,31,5]
def y77 : List ℕ := [126943,23801,16381,10111,9137,7933,7583,6143,6091,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d77 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x77 y77 131071 → False := by
  apply chunk_sound C [(x76,y76,524221)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d76 C

def x78 : List ℕ := [3967,1523,127,79,31,5]
def y78 : List ℕ := [7933,7583,6143,6091,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d78 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x78 y78 7933 → False := by
  apply chunk_sound C [(x75,y75,126943),(x77,y77,131071)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d75 C
  · exact d77 C

def x79 : List ℕ := [3967,1523,127,79,31,5]
def y79 : List ℕ := [6143,6091,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d79 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x79 y79 3967 → False := by
  apply chunk_sound C [(x78,y78,7933)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d78 C

def x80 : List ℕ := [49141,24571,6143,6091,1523,127,79,31,5]
def y80 : List ℕ := [10111,8191,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d80 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x80 y80 49141 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x81 : List ℕ := [1048447,524287,194911,131071,63487,10111,8191,6091,1523,127,79,31,5]
def y81 : List ℕ := [786431,262111,196583,73091,16381,11903,7583,6143,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d81 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x81 y81 1048447 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x82 : List ℕ := [131071,63487,10111,8191,6091,1523,127,79,31,5]
def y82 : List ℕ := [196583,194911,73091,16381,11903,7583,6143,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d82 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x82 y82 131071 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x83 : List ℕ := [63487,10111,8191,6091,1523,127,79,31,5]
def y83 : List ℕ := [16381,11903,7583,6143,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d83 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x83 y83 63487 → False := by
  apply chunk_sound C [(x81,y81,1048447),(x82,y82,131071)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d81 C
  · exact d82 C

def x84 : List ℕ := [253951,131071,73091,10111,8191,6091,1523,127,79,31,5]
def y84 : List ℕ := [63487,16381,11903,7583,6143,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d84 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x84 y84 253951 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x85 : List ℕ := [10111,8191,6091,1523,127,79,31,5]
def y85 : List ℕ := [95231,73091,63487,16381,11903,7583,6143,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d85 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x85 y85 80881 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x86 : List ℕ := [8191,6091,1523,127,79,31,5]
def y86 : List ℕ := [7583,6143,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d86 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x86 y86 8191 → False := by
  apply chunk_sound C [(x83,y83,63487),(x84,y84,253951),(x85,y85,80881)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d83 C
  · exact d84 C
  · exact d85 C

def x87 : List ℕ := [1048573,524287,131071,49141,24571,16381,8191,6143,1523,127,79,31,5]
def y87 : List ℕ := [30801151,24952831,20709217,16249951,8126401,6290047,4194271,2588671,1925071,1572511,1253887,313471,253951,78367,63487,10111,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d87 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x87 y87 16777153 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x88 : List ℕ := [4194271,1572511,524287,131071,49141,24571,16381,8191,6143,1523,127,79,31,5]
def y88 : List ℕ := [16777183,16249951,2588671,1925071,1253887,1048573,313471,253951,78367,63487,10111,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d88 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x88 y88 16777081 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x89 : List ℕ := [4194271,1572511,524287,131071,49141,24571,16381,8191,6143,1523,127,79,31,5]
def y89 : List ℕ := [2588671,1925071,1253887,1048573,313471,253951,78367,63487,10111,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d89 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x89 y89 8388541 → False := by
  apply chunk_sound C [(x88,y88,16777081)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d88 C

def x90 : List ℕ := [6290047,4194271,2588671,524287,131071,49141,24571,16381,8191,6143,1523,127,79,31,5]
def y90 : List ℕ := [1925071,1572511,1253887,1048573,313471,253951,78367,63487,10111,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d90 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x90 y90 12580093 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x91 : List ℕ := [524287,131071,49141,24571,16381,8191,6143,1523,127,79,31,5]
def y91 : List ℕ := [1925071,1572511,1253887,1048573,313471,253951,78367,63487,10111,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d91 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x91 y91 2097145 → False := by
  apply chunk_sound C [(x90,y90,12580093)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d90 C

def x92 : List ℕ := [524287,131071,49141,24571,16381,8191,6143,1523,127,79,31,5]
def y92 : List ℕ := [1253887,1048573,313471,253951,78367,63487,10111,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d92 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x92 y92 1048573 → False := by
  apply chunk_sound C [(x89,y89,8388541),(x91,y91,2097145)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d89 C
  · exact d91 C

def x93 : List ℕ := [24571,16381,8191,6143,1523,127,79,31,5]
def y93 : List ℕ := [10111,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d93 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x93 y93 49141 → False := by
  apply chunk_sound C [(x87,y87,16777153),(x92,y92,1048573)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d87 C
  · exact d92 C

def x94 : List ℕ := [8191,1523,127,79,31,5]
def y94 : List ℕ := [7583,6143,6091,3967,1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d94 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x94 y94 8191 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x95 : List ℕ := [1523,127,79,31,5]
def y95 : List ℕ := [1487,1151,991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d95 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x95 y95 3045 → False := by
  apply chunk_sound C [(x79,y79,3967),(x80,y80,49141),(x86,y86,8191),(x93,y93,49141),(x94,y94,8191)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d79 C
  · exact d80 C
  · exact d86 C
  · exact d93 C
  · exact d94 C

def x96 : List ℕ := [127,79,31,5]
def y96 : List ℕ := [991,947,761,743,631,557,383,191,157,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d96 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x96 y96 1009 → False := by
  apply chunk_sound C [(x73,y73,65521),(x74,y74,5945),(x95,y95,3045)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d73 C
  · exact d74 C
  · exact d95 C

def x97 : List ℕ := [157,79,31,5]
def y97 : List ℕ := [743,557,383,313,191,127,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d97 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x97 y97 625 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x98 : List ℕ := [79,31,5]
def y98 : List ℕ := [157,127,71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d98 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x98 y98 157 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x99 : List ℕ := [79,31,5]
def y99 : List ℕ := [71,61,59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d99 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x99 y99 79 → False := by
  apply chunk_sound C [(x71,y71,60545),(x72,y72,15841),(x96,y96,1009),(x97,y97,625),(x98,y98,157)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d71 C
  · exact d72 C
  · exact d96 C
  · exact d97 C
  · exact d98 C

def x100 : List ℕ := [31,5]
def y100 : List ℕ := [59,47,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d100 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x100 y100 61 → False := by
  apply chunk_sound C [(x35,y35,262141),(x70,y70,121),(x99,y99,79)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d35 C
  · exact d70 C
  · exact d99 C

def x101 : List ℕ := [31,5]
def y101 : List ℕ := [29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d101 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x101 y101 31 → False := by
  apply chunk_sound C [(x25,y25,3967),(x27,y27,5119),(x33,y33,5889),(x100,y100,61)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d25 C
  · exact d27 C
  · exact d33 C
  · exact d100 C

def x102 : List ℕ := [2503,751,313,157,127,79,47,5]
def y102 : List ℕ := [1877,1523,761,563,383,281,191,59,31,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d102 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x102 y102 5005 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x103 : List ℕ := [8191,6121,5023,3061,1531,751,383,157,127,79,47,5]
def y103 : List ℕ := [16381,12241,6007,313,281,191,59,31,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d103 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x103 y103 131041 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x104 : List ℕ := [3061,1531,751,383,157,127,79,47,5]
def y104 : List ℕ := [313,281,191,59,31,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d104 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x104 y104 3061 → False := by
  apply chunk_sound C [(x103,y103,131041)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d103 C

def x105 : List ℕ := [157,127,79,47,5]
def y105 : List ℕ := [281,191,59,31,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d105 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x105 y105 313 → False := by
  apply chunk_sound C [(x102,y102,5005),(x104,y104,3061)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d102 C
  · exact d104 C

def x106 : List ℕ := [127,79,47,5]
def y106 : List ℕ := [59,31,29,23,19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d106 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x106 y106 127 → False := by
  apply chunk_sound C [(x105,y105,313)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d105 C

def x107 : List ℕ := [5]
def y107 : List ℕ := [19,11,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d107 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x107 y107 17 → False := by
  apply chunk_sound C [(x1,y1,2929),(x5,y5,253),(x101,y101,31),(x106,y106,127)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d1 C
  · exact d5 C
  · exact d101 C
  · exact d106 C

def x108 : List ℕ := [5]
def y108 : List ℕ := [3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d108 {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩) : St P x108 y108 5 → False := by
  apply chunk_sound C [(x0,y0,4849),(x107,y107,17)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d0 C
  · exact d107 C
end OddStageFourParts
namespace OddStageFourNoSmall
open OddStageSearch
theorem cleared {P : Finset ℕ} (C : Ctx P ⟨3,64,false⟩)
    (h : St P [5] [3,7,17,67,83,331,661] 5) : False := OddStageFourParts.d108 C h
end OddStageFourNoSmall

/-! Transfer both prime-stage identities to the certified finite forest search. -/
namespace OddStageContext
open Finset OddStageSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow three_dvd_two_pow_add_one)

theorem squeeze {D V K M : ℚ} (big : K≤D) (kp : 0<K) (vp : 0≤V) (mp : 0≤M)
    (eqn : (D+1)*V=D*M) : M*K≤(K+1)*V ∧ K*V≤M*(K+1) := by
  have dp : 0<D := kp.trans_le big
  have le : V≤M := by
    apply (mul_le_mul_iff_of_pos_left dp).mp
    linarith only [eqn,vp]
  constructor
  · have h := mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr le)
    linarith only [eqn,h]
  · nlinarith only [mul_nonneg kp.le (sub_nonneg.mpr le),mp]

theorem make {a b k : ℕ} {T : Finset ℕ} (form : (b=2 ∧ k=3) ∨ (b=4 ∧ k=6))
    (large : 128≤a) (odd : Odd a) (qp : ∀q∈T,q.Prime ∧ 3<q)
    (E : (2^a+1)*(∏q∈T,(q+1))=2^(a-k)*3^b*(∏q∈T,q)) :
    Ctx T ⟨b-1,2^k,false⟩ := by
  have ka : k≤a := by omega
  have pw : 2^(a-k)*2^k=2^a := by rw [←pow_add,Nat.sub_add_cancel ka]
  have base : (2^a+1)*2^k*(∏q∈T,(q+1))=2^a*3^b*(∏q∈T,q) := by
    calc
      _ = ((2^a+1)*(∏q∈T,(q+1)))*2^k := by ac_rfl
      _ = (2^(a-k)*2^k)*3^b*(∏q∈T,q) := by rw [E]; ac_rfl
      _ = _ := by rw [pw]
  have normed : (2^a+1)*(2^k*2)*(∏q∈T,(q+1))=2^(a+1)*3^b*(∏q∈T,q) := by
    rw [pow_succ]
    linear_combination 2*base
  have pair (q : ℕ) (hq : q∈T) := And.intro (qp q hq).1 (by have := (qp q hq).2; omega : q≠2)
  obtain ⟨close,_,unique,_,_,sq,_,_⟩ := facts pair (prime_dvd_prime_pow (e:=b) Nat.prime_three) normed
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  have strict : ¬3^b∣∏q∈T,(q+1) := by
    intro dv
    have three := three_dvd_two_pow_add_one (Nat.odd_iff.mp odd)
    have both := Nat.mul_dvd_mul (three.mul_right (2^k)) dv
    rw [base] at both
    have d : 3^b*3 ∣ 3^b*(2^a*(∏q∈T,q)) := by
      convert both using 1 <;> ac_rfl
    have d' := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^b) d
    rcases Nat.prime_three.dvd_mul.mp d' with h|h
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    · obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (qp q hq).1).mp hd
      have := (qp q hq).2
      omega
  have posP : (0:ℚ)<∏q∈T,(q:ℚ) := Finset.prod_pos (fun q h => by exact_mod_cast (qp q h).1.pos)
  have ratio : weight T=(∏q∈T,((q:ℚ)+1))/(∏q∈T,(q:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q h
    have q0 : (q:ℚ)≠0 := by exact_mod_cast (qp q h).1.ne_zero
    rw [add_div,div_self q0]
  have eqn : ((2:ℚ)^a+1)*(2^k*weight T)=2^a*3^b := by
    have cast := congrArg (fun x : ℕ => (x:ℚ)) base
    push_cast at cast
    rw [ratio,mul_div_assoc',mul_div_assoc',div_eq_iff posP.ne']
    linarith only [cast]
  have bounds := squeeze (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large)
      (by positivity) (by exact mul_nonneg (by positivity) (Finset.prod_nonneg (s:=T)
      (f:=fun q : ℕ => 1+1/(q:ℚ)) (fun q _ => by positivity))) (by positivity) eqn
  refine ⟨pair,fun c pc c2 c3 => close c pc c2 (off c3),
    fun c pc c2 c3 => unique c pc c2 (off c3),fun c pc c2 c3 => sq c pc c2 (off c3),?_,?_,by simp,?_,?_⟩
  · exact fun h => strict ((pow_dvd_pow 3 (by omega : b≤4)).trans h)
  · intro d
    rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact strict (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<81)
        (show 81*9 ∣ 81*(∏q∈T,(q+1)) from d))
    · exact strict (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<9)
        (show 9*81 ∣ 9*(∏q∈T,(q+1)) from d))
  · rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at bounds ⊢ <;> linarith only [bounds.1]
  · rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at bounds ⊢ <;> linarith only [bounds.2]

end OddStageContext

/-! The remaining search certificate gives a single bound for each prime-stage identity. -/
namespace OddStageBridge
open OddStageSearch Finset

theorem bounded
    (four : ∀ {P : Finset ℕ}, Ctx P ⟨3,64,false⟩ → St P [5] [3,7,17,67,83,331,661] 5 → False)
    {p : ℕ} {Q T : Finset ℕ} (odd : Odd p) (qp : ∀q∈Q,q.Prime ∧ 3<q)
    (dis : Disjoint Q {7,17,67,83,331,661}) (sub : T⊆Q)
    (stage : (5∉T ∧ (2^p+1)*(∏q∈T,(q+1))=2^(p-3)*9*(∏q∈T,q)) ∨
             (5∈T ∧ (2^p+1)*(∏q∈T,(q+1))=2^(p-6)*81*(∏q∈T,q))) : p≤127 := by
  by_contra! big
  have tp (q : ℕ) (hq : q∈T) := qp q (sub hq)
  have excluded (y : ℕ) (hy : y∈[3,7,17,67,83,331,661]) : y∉T := by
    intro mem
    have bound := (tp y mem).2
    apply Finset.disjoint_left.mp dis (sub mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have bottom (q : ℕ) (hq : q∈T) (lt : q<5) : False := by
    have info := tp q hq
    have eq : q=4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (eq ▸ info.1)
  rcases stage with ⟨absent,E⟩|⟨inside,E⟩
  · have ctx:=OddStageContext.make (a:=p) (b:=2) (k:=3) (Or.inl ⟨rfl,rfl⟩) big odd tp E
    apply OddStageTwoNoSmall.cleared ctx
    refine ⟨by simp,by decide,?_,fun q h lt => (bottom q h lt).elim⟩
    intro y hy
    by_cases eq : y=5
    · simpa [eq] using absent
    · apply excluded
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
      omega
  · have ctx:=OddStageContext.make (a:=p) (b:=4) (k:=6) (Or.inr ⟨rfl,rfl⟩) big odd tp E
    apply four ctx
    exact ⟨by simpa using inside,by decide,excluded,fun q h lt => (bottom q h lt).elim⟩

end OddStageBridge

/-! Uniform bound on the exponent in both exact single-prime stages. -/
namespace OddStageBound
theorem prime_bound {p : ℕ} {Q T : Finset ℕ} (odd : Odd p) (qp : ∀q∈Q,q.Prime ∧ 3<q)
    (dis : Disjoint Q {7,17,67,83,331,661}) (sub : T⊆Q)
    (stage : (5∉T ∧ (2^p+1)*(∏q∈T,(q+1))=2^(p-3)*9*(∏q∈T,q)) ∨
             (5∈T ∧ (2^p+1)*(∏q∈T,(q+1))=2^(p-6)*81*(∏q∈T,q))) : p≤127 :=
  OddStageBridge.bounded OddStageFourNoSmall.cleared odd qp dis sub stage
end OddStageBound

/-! Once each prime divisor is below 128, the registered small-divisor sieve rules out three factors. -/
namespace OddStageSieve
def allowed : Finset ℕ := {1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}

theorem midpoint {a d : ℕ} (odd : Odd a) (pos : 0<d) (dvd : d∣a) : a%(2*d)=d := by
  obtain ⟨k,hk⟩ := dvd
  obtain ⟨_,ko⟩ := Nat.odd_mul.mp (hk ▸ odd)
  rw [hk,Nat.mul_comm 2 d,Nat.mul_mod_mul_left,Nat.odd_iff.mp ko,Nat.mul_one]

theorem impossible {a : ℕ} (large : 262≤a) (odd : Odd a)
    (sieve : ∀ d : ℕ, 1≤d → d≤400 → d∉allowed → a%(2*d)≠d)
    (len : a.primeFactorsList.length=3) (upper : ∀ p∈a.primeFactorsList,p≤127) : False := by
  have ban (d : ℕ) (lo : 14≤d) (hi : d≤169) : ¬d∣a := by
    intro dv
    apply sieve d (by omega) (by omega) _ (midpoint odd (by omega) dv)
    simp only [allowed,Finset.mem_insert,Finset.mem_singleton]
    omega
  have small (q : ℕ) (hq : q∈a.primeFactorsList) : q≤13 := by
    by_contra! h
    have hi:=upper q hq
    exact ban q (by omega) (by omega) ((Nat.mem_primeFactorsList odd.pos.ne').mp hq).2
  have product := Nat.prod_primeFactorsList odd.pos.ne'
  generalize hL : a.primeFactorsList=L at small product len
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, L=[x,y,z] := by
    cases L with
    | nil => simp at len
    | cons x tail =>
      cases tail with
      | nil => simp at len
      | cons y tail =>
        cases tail with
        | nil => simp at len
        | cons z tail =>
          cases tail with
          | nil => exact ⟨x,y,z,rfl⟩
          | cons u us => simp at len
  have hx:=small x (by simp)
  have hy:=small y (by simp)
  have hz:=small z (by simp)
  simp only [List.prod_cons,List.prod_nil,mul_one,←Nat.mul_assoc] at product
  have le : x*y≤169 := Nat.mul_le_mul hx hy
  have lo : 14≤x*y := by
    by_contra! h
    have bound := Nat.mul_le_mul (by omega : x*y≤13) hz
    omega
  exact ban (x*y) lo le ⟨z,product.symm⟩

end OddStageSieve

/-! The complementary stages of a two-prime exponent have small exact ternary budgets. -/
namespace OddSemiLeaves
open OddStageSearch

private def composites : List ℕ := [703,8083,10921,88063,123943,174751,186181,
  258343,495553,516601,1398013,2017207,4034431,17612521,22544383,23831263,33062527,70450087]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem composite {q : ℕ} (hq : q∈composites) : ¬q.Prime := by
  simp only [composites,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first81 {T : Finset ℕ} (ctx : Ctx T ⟨3,64,false⟩) :
    St T [] [3,7,17,67,83,331,661,5] 5 → False := by
  intro state
  apply chunk_sound ctx [] (by simp) 1024 [] ([3,7,17,67,83,331,661,5]++composites) 5 (by decide) (by decide +kernel)
  refine ⟨state.1,state.2.1,?_,state.2.2.2⟩
  intro q hq mem
  rcases List.mem_append.mp hq with known|comp
  · exact state.2.2.1 q known mem
  · exact composite comp (ctx.hP q mem).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second9 {T : Finset ℕ} (ctx : Ctx T ⟨2,24,false⟩) :
    St T [] [3,7,17,67,83,331,661,5] 5 → False :=
  chunk_sound ctx [] (by simp) 1024 _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second3 {T : Finset ℕ} (ctx : Ctx T ⟨1,6,false⟩) :
    St T [5] [3,7,17,67,83,331,661] 5 → False :=
  chunk_sound ctx [] (by simp) 1024 _ _ _ (by decide) (by decide +kernel)

end OddSemiLeaves

/-! After removing the prime stage, the remaining ordinary primes also obey a narrow product bound. -/
namespace OddSemiContext
open Finset OddStageSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

theorem complement {a p k b : ℕ} {Q T : Finset ℕ} (sub : T⊆Q)
    (hpk : k≤p) (hp : p≤a) (hb : b≤8) (hk : k≤12) (gap : 12-k≤a-p)
    (full : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (stage : (2^p+1)*(∏q∈T,(q+1))=2^(p-k)*3^b*(∏q∈T,q))
    (pos : ∀q∈T,0<q) (x : ℕ) (seed : (2^p+1)*x=2^a+1) :
    x*(∏q∈Q\T,(q+1))=2^((a-p)-(12-k))*3^(8-b)*(∏q∈Q\T,q) := by
  have eqpow : 2^(p-k)*2^((a-p)-(12-k))*8192=2^(a+1) := by
    change 2^(p-k)*2^((a-p)-(12-k))*2^13=_
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have eq3 : 3^b*3^(8-b)=6561 := by rw [←pow_add]; rw [show b+(8-b)=8 by omega]; decide
  have pp : 0<∏q∈T,q := Finset.prod_pos pos
  apply Nat.eq_of_mul_eq_mul_left (show 0<8192*(2^(p-k)*3^b*(∏q∈T,q)) by positivity)
  calc
    _ = ((2^p+1)*x)*8192*((∏q∈Q\T,(q+1))*(∏q∈T,(q+1))) := by rw [←stage]; ac_rfl
    _ = 2^(a+1)*6561*((∏q∈Q\T,q)*(∏q∈T,q)) := by
      rw [seed,Finset.prod_sdiff sub,Finset.prod_sdiff sub,full]
    _ = _ := by rw [←eqpow,←eq3]; ac_rfl

theorem make {p e b k : ℕ} {T : Finset ℕ} (form : (b=2 ∧ k=3) ∨ (b=1 ∧ k=1))
    (large : 128≤p) (ek : k≤e) (qp : ∀q∈T,q.Prime ∧ 3<q)
    (x : ℕ) (seed : (2^p+1)*x=2^(p+e)+1)
    (stage : x*(∏q∈T,(q+1))=2^(e-k)*3^b*(∏q∈T,q)) :
    Ctx T ⟨b,3*2^k,false⟩ := by
  have pair (q : ℕ) (hq : q∈T) := And.intro (qp q hq).1 (by have := (qp q hq).2; omega : q≠2)
  have eq : (2^0+1)*x*(∏q∈T,(q+1))=2^(0+1)*(2^(e-k)*3^b)*(∏q∈T,q) := by
    norm_num only [pow_zero,pow_one,Nat.reduceAdd]
    linear_combination 2*stage
  have supp (c : ℕ) (pc : c.Prime) (dv : c∣2^(e-k)*3^b) : c∈({2,3}:Finset ℕ) := by
    rcases pc.dvd_mul.mp dv with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp (pc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq pc Nat.prime_three).mp (pc.dvd_of_dvd_pow h)]
  obtain ⟨close,_,unique,_,_,sq,_,_⟩ := facts pair supp eq
  have off {q : ℕ} (q2 : q≠2) (q3 : q≠3) : q∉({2,3}:Finset ℕ) := by simp [q2,q3]
  have strict : ¬3^(b+1)∣∏q∈T,(q+1) := by
    intro dv
    have dd := dv.trans (dvd_mul_left _ x)
    rw [stage,pow_succ] at dd
    have d : 3^b*3 ∣ 3^b*(2^(e-k)*(∏q∈T,q)) := by convert dd using 1 <;> ac_rfl
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^b) d) with h|h
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    · obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (qp q hq).1).mp hd
      have := (qp q hq).2
      omega
  have pw : 2^(e-k)*2^k=2^e := by rw [←pow_add,Nat.sub_add_cancel ek]
  have scaled : x*2^k*(∏q∈T,(q+1))=2^e*3^b*(∏q∈T,q) := by
    calc
      _ = (x*(∏q∈T,(q+1)))*2^k := by ac_rfl
      _ = (2^(e-k)*2^k)*3^b*(∏q∈T,q) := by rw [stage]; ac_rfl
      _ = _ := by rw [pw]
  have pp : (0:ℚ)<∏q∈T,(q:ℚ) := Finset.prod_pos (fun q h => by exact_mod_cast (qp q h).1.pos)
  have ratio : weight T=(∏q∈T,((q:ℚ)+1))/(∏q∈T,(q:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q h
    have q0 : (q:ℚ)≠0 := by exact_mod_cast (qp q h).1.ne_zero
    rw [add_div,div_self q0]
  have mass : (x:ℚ)*(2^k*weight T)=2^e*3^b := by
    have cast := congrArg (fun u : ℕ => (u:ℚ)) scaled
    push_cast at cast
    rw [ratio,mul_div_assoc',mul_div_assoc',div_eq_iff pp.ne']
    linarith only [cast]
  have se : ((2:ℚ)^p+1)*x=2^p*2^e+1 := by exact_mod_cast (show _ from (pow_add 2 p e ▸ seed))
  have ep : (1:ℚ)≤2^e := one_le_pow₀ (by norm_num)
  have xp : (0:ℚ)<x := by
    have positive : 0<(2^p+1)*x := seed.symm ▸ Nat.zero_lt_succ _
    exact_mod_cast Nat.pos_of_mul_pos_left positive
  let K : ℚ := 2^128
  have Kpos : 0<K := by norm_num [K]
  have high : K≤(2:ℚ)^p := pow_le_pow_right₀ (by norm_num) large
  have xe : (x:ℚ)≤2^e := by
    apply (mul_le_mul_iff_of_pos_left (show (0:ℚ)<2^p+1 by positivity)).mp
    linarith only [se,ep]
  have slack : K*(2^e-x)≤x := by
    have t:=mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr xe)
    linarith only [se,t]
  have mq : (0:ℚ)≤3^b := by positivity
  have vw : (0:ℚ)≤2^k*weight T := mul_nonneg (by positivity) (Finset.prod_nonneg fun q _ => by positivity)
  have lo : (3:ℚ)^b≤2^k*weight T := by
    apply (mul_le_mul_iff_of_pos_left xp).mp
    rw [mass]
    exact mul_le_mul_of_nonneg_right xe mq
  have hi : K*(2^k*weight T)≤(K+1)*3^b := by
    apply (mul_le_mul_iff_of_pos_left xp).mp
    have prod:=mul_le_mul_of_nonneg_right slack mq
    linear_combination (norm := ring_nf) K*mass + prod
    exact le_rfl
  refine ⟨pair,fun c pc c2 c3 => close c pc c2 (off c2 c3),
    fun c pc c2 c3 => unique c pc c2 (off c2 c3),fun c pc c2 c3 => sq c pc c2 (off c2 c3),?_,?_,by simp,?_,?_⟩
  · exact fun h => strict ((pow_dvd_pow 3 (by omega : b+1≤4)).trans h)
  · intro d
    rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact strict (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<27) (show 27*27 ∣ 27*(∏q∈T,(q+1)) from d))
    · exact strict (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<81) (show 81*9 ∣ 81*(∏q∈T,(q+1)) from d))
  · have t:=mul_le_mul_of_nonneg_left lo Kpos.le
    rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [K] at t vw ⊢ <;> linarith
  · rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [K] at hi ⊢ <;> linarith

end OddSemiContext

/-! Exclude all six binary and ternary allocations of the two-stage forest. -/
namespace OddSemiFinish
open Finset OddStageSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem state {Q T : Finset ℕ} (qp : ∀q∈Q,q.Prime ∧ 3<q)
    (dis : Disjoint Q {7,17,67,83,331,661}) (sub : T⊆Q) :
    (5∈T → St T [5] [3,7,17,67,83,331,661] 5) ∧
    (5∉T → St T [] [3,7,17,67,83,331,661,5] 5) := by
  have exc (q : ℕ) (hq : q∈[3,7,17,67,83,331,661]) : q∉T := by
    intro mem
    have lo:=(qp q (sub mem)).2
    apply Finset.disjoint_left.mp dis (sub mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have bot (q : ℕ) (mem : q∈T) (lt : q<5) : False := by
    have data:=qp q (sub mem)
    have eq : q=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (eq ▸ data.1)
  constructor
  · intro h
    exact ⟨by simpa using h,by decide,exc,fun q mem lt => (bot q mem lt).elim⟩
  · intro h
    refine ⟨by simp,by decide,?_,fun q mem lt => (bot q mem lt).elim⟩
    intro q hq
    by_cases eq : q=5
    · simpa [eq] using h
    · apply exc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
      omega

theorem bound {a p A b : ℕ} {Q T : Finset ℕ} (ha : Odd a) (dv : p∣a)
    (pr : p.Prime) (gap : p+12≤a) (qp : ∀q∈Q,q.Prime ∧ 3<q) (m5 : 5∈Q)
    (dis : Disjoint Q {7,17,67,83,331,661}) (sub : T⊆Q) (b8 : b≤8)
    (full : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (stage : (2^p+1)*(∏q∈T,(q+1))=2^A*3^b*(∏q∈T,q))
    (lo : 8*p+2+2*(if 5∈T then 1 else 0)≤8*A+13*b)
    (hi : 8*A+13*b≤8*p+4+2*(if 5∈T then 1 else 0)) : p≤127 := by
  by_contra! big
  have po:=pr.odd_of_ne_two (by omega)
  have tp (q : ℕ) (h : q∈T) := qp q (sub h)
  let U:=Q\T
  have us : U⊆Q := sdiff_subset
  have up (q : ℕ) (h : q∈U) := qp q (us h)
  have disj:=one_add_pow_dvd_of_odd_mul (z:=2) (OddStageSieve.midpoint ha pr.pos dv)
  have sd : 2^p+1∣2^a+1 := by simpa only [Nat.add_comm 1] using disj
  obtain ⟨x,hx⟩:=sd
  have seed : (2^p+1)*x=2^(p+(a-p))+1 := by rw [show p+(a-p)=a by omega]; exact hx.symm
  have rest (k : ℕ) (kl : k≤12) (eqA : A=p-k) :
      x*(∏q∈U,(q+1))=2^((a-p)-(12-k))*3^(8-b)*(∏q∈U,q) := by
    apply OddSemiContext.complement sub (by omega) (by omega) b8 kl (by omega) full
      (eqA ▸ stage) (fun q h => (tp q h).1.pos) x hx.symm
  by_cases mark : 5∈T
  · rw [if_pos mark] at lo hi
    have cases_b : (b=1 ∧ A=p-1) ∨ (b=4 ∧ A=p-6) ∨ (b=6 ∧ A=p-9) := by interval_cases b <;> omega
    rcases cases_b with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, a9⟩
    · have s3:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
      have five : 3∣∏q∈T,(q+1) := (by decide : 3∣5+1).trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) mark)
      have both:=Nat.mul_dvd_mul s3 five
      rw [stage,pow_one] at both
      have divided : 3*3∣3*(2^(p-1)*(∏q∈T,q)) := by convert both using 1 <;> ac_rfl
      rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) divided) with h|h
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
      · obtain ⟨q,hq,d⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (tp q hq).1).mp d
        have := (tp q hq).2
        omega
    · have bnd:=OddStageBound.prime_bound po qp dis sub (Or.inr ⟨mark,stage⟩)
      omega
    · have no : 5∉U := fun h => (Finset.mem_sdiff.mp h).2 mark
      have ctx:=OddSemiContext.make (b:=2) (k:=3) (Or.inl ⟨rfl,rfl⟩) big (by omega : 3≤a-p)
        up x seed (rest 9 (by decide) a9)
      exact OddSemiLeaves.second9 ctx ((state qp dis us).2 no)
  · rw [if_neg mark] at lo hi
    have cases_b : (b=2 ∧ A=p-3) ∨ (b=4 ∧ A=p-6) ∨ (b=7 ∧ A=p-11) := by interval_cases b <;> omega
    rcases cases_b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,a11⟩
    · have bnd:=OddStageBound.prime_bound po qp dis sub (Or.inl ⟨mark,stage⟩)
      omega
    · have ctx:=OddStageContext.make (b:=4) (k:=6) (Or.inr ⟨rfl,rfl⟩) big po tp stage
      exact OddSemiLeaves.first81 ctx ((state qp dis sub).2 mark)
    · have yes : 5∈U := Finset.mem_sdiff.mpr ⟨m5,mark⟩
      have ctx:=OddSemiContext.make (b:=1) (k:=1) (Or.inr ⟨rfl,rfl⟩) big (by omega : 1≤a-p)
        up x seed (rest 11 (by decide) a11)
      exact OddSemiLeaves.second3 ctx ((state qp dis us).1 yes)

end OddSemiFinish

/-! Two-stage specialization of the divisor forest proof by wtho704 and CataP97. -/
namespace OddSemiStages
open Finset Function Relation E1052DivisorForest
private theorem odd_dvd_of_odd {a p : ℕ} (ha : Odd a) (hp : p ∣ a) : Odd p := by
  obtain ⟨k,hk⟩ := hp
  exact (Nat.odd_mul.mp (hk ▸ ha)).1

set_option maxHeartbeats 2500000 in
theorem profile {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
    (hFive : 5 ≤ p) (hDvd : p ∣ a)
    (hBalance :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      let Q := (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
      (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q))
    (hFiveMem :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      5 ∈ (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun S : Finset ℕ => S ∪ S.biUnion
      (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
    a.primeFactorsList.length=2 →
    ∃ T ⊆ Q, ∃ A b : ℕ, b≤8 ∧
      (2^p+1)*(∏q∈T,(q+1))=2^A*3^b*(∏q∈T,q) ∧
      8*p+2+2*(if 5∈T then 1 else 0) ≤ 8*A+13*b ∧
      8*A+13*b ≤ 8*p+4+2*(if 5∈T then 1 else 0) := by
  classical
  let binaryAllowance (b : ℕ) : ℕ :=
    3*b/2 + if b = 7 then 1 else 0

  have allowance_gap {b : ℕ} (hb : b ≤ 8) :
      33*3^b < 32*2^(binaryAllowance b+1) := by
    interval_cases b <;> decide

  have seed_quotient_near_binary {d e x : ℕ} (hd : 5 ≤ d)
      (hx : (2^d+1)*x = 2^(d+e)+1) : 32*2^e ≤ 33*x := by
    have hdPow : 32 ≤ (2:ℕ)^d := by
      calc
        32 = (2:ℕ)^5 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
    have hSmall : 32*((2:ℕ)^d+1) ≤ 33*2^d := by omega
    apply Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℕ)^d+1)
    calc
      _ = (32*((2:ℕ)^d+1))*2^e := by ac_rfl
      _ ≤ (33*2^d)*2^e := Nat.mul_le_mul_right _ hSmall
      _ = 33*2^(d+e) := by
        rw [pow_add]
        ac_rfl
      _ ≤ 33*(2^(d+e)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = _ := by rw [← hx]; ac_rfl

  have seed_stage_allowance {e alpha beta x : ℕ} (hb : beta ≤ 8)
      (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta) :
      e ≤ alpha+binaryAllowance beta := by
    by_contra! hn
    have hPow : (2:ℕ)^(alpha+(binaryAllowance beta+1)) ≤ 2^e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hGap : 33*(2^alpha*3^beta) < 32*2^e := by
      calc
        _ = 2^alpha*(33*3^beta) := by ac_rfl
        _ < 2^alpha*(32*2^(binaryAllowance beta+1)) :=
          Nat.mul_lt_mul_of_pos_left (allowance_gap hb) (by positivity)
        _ = 32*2^(alpha+(binaryAllowance beta+1)) := by
          rw [pow_add (2:ℕ) alpha (binaryAllowance beta+1)]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hPow
    exact (not_lt_of_ge (hNear.trans (Nat.mul_le_mul_left _ hCost))) hGap


  -- The affine allowance is tight at beta = 2 or 4. A group containing five
  -- then has weight at least 6/5, which makes its binary allowance smaller.
  have charge_price {e alpha beta x : ℕ} {S : Finset ℕ}
      (hEight : beta ≤ 8) (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta)
      (hMarked : 5 ∈ S → 6*x ≤ 5*(2^alpha*3^beta))
      (hZero : beta=0 → alpha≠e) :
      8*e+2+2*(if 5 ∈ S then 1 else 0) ≤ 8*alpha+13*beta := by
    have hBound := seed_stage_allowance hEight hNear hCost
    by_cases zero : beta=0
    · subst beta
      have hv : binaryAllowance 0=0 := by decide
      rw [hv] at hBound
      have := hZero rfl
      split <;> omega
    by_cases two : beta=2
    · subst beta
      have hv : binaryAllowance 2=3 := by decide
      rw [hv] at hBound
      by_cases mem : 5 ∈ S
      · have h6 := hMarked mem
        have short : e < alpha+3 := by
          by_contra! far
          have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) far
          rw [pow_add] at power
          norm_num at power h6
          have pos : 0 < (2:ℕ)^alpha := by positivity
          omega
        rw [if_pos mem]
        omega
      · rw [if_neg mem]
        omega
    by_cases seven : beta=7
    · subst beta
      have hv : binaryAllowance 7=11 := by decide
      rw [hv] at hBound
      by_cases mem : 5 ∈ S
      · have h6 := hMarked mem
        have short : e < alpha+11 := by
          by_contra! far
          have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) far
          rw [pow_add] at power
          norm_num at power h6
          have pos : 0 < (2:ℕ)^alpha := by positivity
          omega
        rw [if_pos mem]
        omega
      · rw [if_neg mem]
        omega
    have slack : 8*binaryAllowance beta+4 ≤ 13*beta := by
      interval_cases beta <;> first | contradiction | decide
    split <;> omega
  let RootPath (children : ℕ → Finset ℕ) :=
    ReflTransGen (fun p q => q ∈ children p)

  let RootedSupport (Q roots : Finset ℕ) (children : ℕ → Finset ℕ) : Prop :=
    roots ⊆ Q ∧
    (∀ {p q : ℕ}, p ∈ Q → q ∈ children p → q ∈ Q) ∧
    (∀ {p r : ℕ}, p ∈ Q → r ∈ roots → r ∉ children p) ∧
    (∀ {p q t : ℕ}, p ∈ Q → q ∈ Q → t ∈ children p → t ∈ children q → p = q) ∧
    (∀ {p : ℕ}, p ∈ Q → ∃ r ∈ roots, RootPath children r p)

  have iterate_from_roots (roots : Finset ℕ) (children : ℕ → Finset ℕ) (n : ℕ) :
      ∀ p ∈ (fun S : Finset ℕ => S ∪ S.biUnion children)^[n] roots,
        ∃ r ∈ roots, RootPath children r p := by
    induction n with
    | zero =>
      intro p hp
      exact ⟨p,hp,.refl⟩
    | succ n ih =>
      intro p hp
      rw [iterate_succ_apply'] at hp
      rcases mem_union.mp hp with hOld | hNew
      · exact ih p hOld
      · obtain ⟨q,hq,hEdge⟩ := mem_biUnion.mp hNew
        obtain ⟨r,hr,hPath⟩ := ih q hq
        exact ⟨r,hr,hPath.tail hEdge⟩

  have path_mem {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r p : ℕ} (hr : r ∈ roots) (hPath : RootPath children r p) : p ∈ Q := by
    induction hPath with
    | refl => exact forest.1 hr
    | tail _ edge ih => exact forest.2.1 ih edge

  have root_unique {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r s p : ℕ} (hr : r ∈ roots) (hs : s ∈ roots)
      (hR : RootPath children r p) (hS : RootPath children s p) : r = s := by
    induction hR with
    | refl =>
      rcases hS.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact hEq
      · exact (forest.2.2.1 ((path_mem forest) hs hPrev) hr hEdge).elim
    | @tail prev t hPrev hEdge ih =>
      rcases hS.cases_tail with hEq | ⟨other,hOther,hLast⟩
      · subst t
        exact (forest.2.2.1 ((path_mem forest) hr hPrev) hs hEdge).elim
      · have hEq := forest.2.2.2.1 ((path_mem forest) hr hPrev)
          ((path_mem forest) hs hOther) hEdge hLast
        subst other
        exact ih hOther

  let rootOf {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (p : ℕ) : ℕ :=
    if hp : p ∈ Q then Classical.choose (forest.2.2.2.2 hp) else p

  have root_spec {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p : ℕ} (hp : p ∈ Q) :
      (rootOf forest) p ∈ roots ∧ RootPath children ((rootOf forest) p) p := by
    simp only [rootOf, dif_pos hp]
    exact Classical.choose_spec (forest.2.2.2.2 hp)

  have root_self {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r : ℕ} (hr : r ∈ roots) : (rootOf forest) r = r := by
    obtain ⟨hRoot,hPath⟩ := (root_spec forest) (forest.1 hr)
    exact (root_unique forest) hRoot hr hPath .refl

  have root_edge {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p t : ℕ} (hp : p ∈ Q) (hEdge : t ∈ children p) :
      (rootOf forest) t = (rootOf forest) p := by
    obtain ⟨hRootP,hPathP⟩ := (root_spec forest) hp
    obtain ⟨hRootT,hPathT⟩ := (root_spec forest) (forest.2.1 hp hEdge)
    exact (root_unique forest) hRootT hRootP hPathT (hPathP.tail hEdge)

  let region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R : Finset ℕ) : Finset ℕ :=
    Q.filter (fun p => (rootOf forest) p ∈ R)

  have region_mono {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R S : Finset ℕ} (hRS : R ⊆ S) : (region forest) R ⊆ (region forest) S := by
    intro p hp
    obtain ⟨hpQ,hpR⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpQ,hRS hpR⟩

  have region_all {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) : (region forest) roots = Q := by
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).1, fun hp => mem_filter.mpr ⟨hp,((root_spec forest) hp).1⟩⟩

  have region_sdiff {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R S : Finset ℕ) :
      (region forest) (R \ S) = (region forest) R \ (region forest) S := by
    ext p
    by_cases hp : p ∈ Q <;> simp [region,hp]

  have root_in_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) : R ⊆ (region forest) R := by
    intro r hr
    exact mem_filter.mpr ⟨forest.1 (hR hr),by rwa [(root_self forest) (hR hr)]⟩

  have children_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) :
      ((region forest) R).biUnion children = (region forest) R \ R := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,hChild⟩ := mem_biUnion.mp ht
      obtain ⟨hpQ,hpRoot⟩ := mem_filter.mp hp
      have htRoot : (rootOf forest) t ∈ R := by rwa [(root_edge forest) hpQ hChild]
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨forest.2.1 hpQ hChild,htRoot⟩,
        fun htr => forest.2.2.1 hpQ (hR htr) hChild⟩
    · intro ht
      obtain ⟨htRegion,htNotRoot⟩ := mem_sdiff.mp ht
      obtain ⟨htQ,htRoot⟩ := mem_filter.mp htRegion
      rcases ((root_spec forest) htQ).2.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact (htNotRoot (hEq ▸ htRoot)).elim
      · have hp := (path_mem forest) (hR htRoot) hPrev
        have hpRoot : (rootOf forest) prev ∈ R := by
          rwa [← (root_edge forest) hp hEdge]
        exact mem_biUnion.mpr ⟨prev,mem_filter.mpr ⟨hp,hpRoot⟩,hEdge⟩

  let largePrimeFactors (x : ℕ) := x.primeFactors.filter (3 < ·)

  let seed (a : ℕ) : ℕ := 2^a+1

  let children (p : ℕ) := largePrimeFactors (p+1)

  let support (a : ℕ) :=
    (fun S : Finset ℕ => S ∪ S.biUnion children)^[a+1] (largePrimeFactors (seed a))

  let Balanced (a : ℕ) (Q : Finset ℕ) : Prop :=
    seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)

  let SimpleAboveThree (x : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → 3 < p → ¬ p*p ∣ x

  let shiftCharge (S : Finset ℕ) (p : ℕ) : ℕ :=
    ∑ q ∈ S, (q+1).factorization p

  have mem_largePrimeFactors {x p : ℕ} (hx : x ≠ 0) :
      p ∈ largePrimeFactors x ↔ p.Prime ∧ 3 < p ∧ p ∣ x := by
    simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp,hd,_⟩,hl⟩ => ⟨hp,hl,hd⟩, fun ⟨hp,hl,hd⟩ => ⟨⟨hp,hd,hx⟩,hl⟩⟩

  have balance_forest {a : ℕ} (hBalance : Balanced a (support a)) :
      RootedSupport (support a) (largePrimeFactors (seed a)) children ∧
      SimpleAboveThree (seed a) ∧ ∀ p ∈ support a, SimpleAboveThree (p+1) := by
    have hPrime (p : ℕ) (hp : p ∈ support a) : p.Prime ∧ p ≠ 2 :=
      ⟨(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1, by
        have hLarge := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).2
        omega⟩
    have hK : ∀ p : ℕ, p.Prime → p ∣ 6561 → p ∈ ({3} : Finset ℕ) := by
      intro p hp hd
      have hThree : p ∣ 3 := hp.dvd_of_dvd_pow (n := 8) hd
      exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hThree)
    obtain ⟨hClosed,hRoot,hUnique,hNoParent,hSimple,hSimpleShift,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (m := a) (K := 6561) (K' := 8192) hPrime hK (by
        dsimp only [Balanced,seed] at hBalance
        exact hBalance)
    have hSmall (p : ℕ) (hp : 3 < p) : p ≠ 2 ∧ p ∉ ({3} : Finset ℕ) := by simp; omega
    have hFacts (p : ℕ) (hp : p ∈ largePrimeFactors (seed a)) := 
      (mem_largePrimeFactors (Nat.succ_ne_zero _)).mp hp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hRoot r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd
    · intro p q hp hq
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hq
      exact hClosed q hP (hSmall q hLarge).1 (hSmall q hLarge).2 p hp hDvd
    · intro p r hp hr hChild
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hNoParent r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd p hp
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hChild).2.2
    · intro p q t hp hq ht ht'
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht
      exact hUnique t hP (hSmall t hLarge).1 (hSmall t hLarge).2 p hp q hq hDvd
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht').2.2
    · intro p hp
      exact iterate_from_roots _ _ _ p hp
    · intro r hr hl
      exact hSimple r hr (hSmall r hl).1 (hSmall r hl).2
    · intro p hp r hr hl
      exact hSimpleShift r hr (hSmall r hl).1 (hSmall r hl).2 p hp

  have odd_simple_factorization {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x) :
      x = 3^(x.factorization 3) * ∏ r ∈ largePrimeFactors x, r := by
    have hPred : x-1+1 = x := Nat.sub_add_cancel hOdd.pos
    have hTwo : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hOdd.not_two_dvd_nat
    have hFactor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := x-1) (fun r hr => by
      obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
      rw [hPred]
      exact hSimple r hP hLarge)
    rw [hPred,hTwo,pow_zero,one_mul] at hFactor
    simpa only [largePrimeFactors,hPred] using hFactor

  have region_balance {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x * (∏ p ∈ S, (p+1)) =
        2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) * ∏ p ∈ S, p := by
    intro S
    let R := largePrimeFactors x
    have hSub : S ⊆ Q := filter_subset _ _
    have hRSub : R ⊆ S := (root_in_region forest) hRoots
    have hDisjoint : (S : Set ℕ).PairwiseDisjoint children := by
      intro p hp q hq hn
      exact disjoint_left.mpr (fun t ht ht' => hn (forest.2.2.2.1
        (hSub hp) (hSub hq) ht ht'))
    have hChildProduct : (∏ p ∈ S, ∏ q ∈ children p, q) = ∏ p ∈ S \ R, p := by
      rw [← prod_biUnion hDisjoint, (children_region forest) hRoots]
    have hTerms := prod_congr (s₁ := S) (s₂ := S) rfl (fun p hp =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := p) (fun r hr => by
        obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
        exact hSimpleShift p (hSub hp) r hP hLarge))
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hChildProduct] at hTerms
    calc
      _ = (3^(x.factorization 3) * ∏ r ∈ R, r) *
          (2^(shiftCharge S 2) * 3^(shiftCharge S 3) * ∏ p ∈ S \ R, p) := by
        exact congrArg₂ Nat.mul (odd_simple_factorization hOdd hSimple) hTerms
      _ = 2^(shiftCharge S 2) * (3^(x.factorization 3)*3^(shiftCharge S 3)) *
          ((∏ p ∈ S \ R, p)*(∏ r ∈ R, r)) := by ac_rfl
      _ = _ := by rw [← pow_add, prod_sdiff hRSub]

  have region_cost {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x ≤ 2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) := by
    intro S
    have hSub : S ⊆ Q := filter_subset _ _
    have hPositive : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hPrimes p (hSub hp)).pos
    apply Nat.le_of_mul_le_mul_right ?_ hPositive
    calc
      _ ≤ x*(∏ p ∈ S, (p+1)) := Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => Nat.le_succ p)
      _ = _ := region_balance forest hSimpleShift hOdd hSimple hRoots


  have marked_cost {Q roots : Finset ℕ} (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      5 ∈ S → 6*x ≤ 5*(2^(shiftCharge S 2)*3^(x.factorization 3+shiftCharge S 3)) := by
    intro S h5
    let B := 2^(shiftCharge S 2)*3^(x.factorization 3+shiftCharge S 3)
    have eq : x*(∏ p ∈ S, (p+1))=B*(∏ p ∈ S,p) :=
      region_balance forest hSimpleShift hOdd hSimple hRoots
    have rg := E1052ForestStages.balance_ratio
      (fun p (hp : p ∈ S) => (hPrimes p (mem_filter.mp hp).1).pos) eq
    have gg := E1052ForestStages.factor_le_gain h5
    have ge : (6:ℚ)/5 ≤ ∏ p ∈ S, (1+1/(p:ℚ)) := by norm_num at gg ⊢; exact gg
    have le := mul_le_mul_of_nonneg_right ge (show 0 ≤ (x:ℚ) by positivity)
    rw [rg] at le
    change 6*x ≤ 5*B
    exact_mod_cast (show (6:ℚ)*x ≤ 5*B by linarith)
  have seedOdd {a : ℕ} (ha : a ≠ 0) : Odd (seed a) :=
    (Even.pow_of_ne_zero (by decide : Even 2) ha).add_one

  have total_charges {a : ℕ} (ha : a ≠ 0) (hBalance : Balanced a (support a)) :
      shiftCharge (support a) 2+12 = a ∧
        (seed a).factorization 3+shiftCharge (support a) 3 = 8 := by
    let Q := support a
    change seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) at hBalance
    obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
    have hProduct := region_balance forest hSimpleShift (seedOdd ha) hSimple (Subset.refl _)
    dsimp only at hProduct
    rw [(region_all forest)] at hProduct
    have hPos : 0 < ∏ p ∈ Q, p :=
      prod_pos fun p hp => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1.pos
    have hEq : 2^(shiftCharge Q 2+13)*3^((seed a).factorization 3+shiftCharge Q 3) =
        2^(a+1)*3^8 := by
      apply Nat.eq_of_mul_eq_mul_right hPos
      rw [pow_add (2:ℕ) (shiftCharge Q 2) 13, show (2:ℕ)^13 = 8192 by decide]
      calc
        _ = (2^(shiftCharge Q 2)*3^((seed a).factorization 3+shiftCharge Q 3)*
            ∏ p ∈ Q, p)*8192 := by ac_rfl
        _ = (seed a*8192)*(∏ p ∈ Q, (p+1)) := by rw [← hProduct]; ac_rfl
        _ = _ := hBalance
    have hTwo := congrArg (padicValNat 2) hEq
    have hThree := congrArg (padicValNat 3) hEq
    rw [padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3),
        padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3)] at hTwo
    rw [padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2),
        padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2)] at hThree
    change shiftCharge (support a) 2+13 = a+1 at hTwo
    exact ⟨by omega,hThree⟩

  have seed_dvd_of_odd {d a : ℕ} (hOdd : Odd a) (hDiv : d ∣ a) : seed d ∣ seed a := by
    obtain ⟨k,hk⟩ := hDiv
    have hProd : Odd (d*k) := hk ▸ hOdd
    rw [hk]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (Nat.odd_mul.mp hProd).2

  have large_factors_mono {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hDiv : m ∣ n) :
      largePrimeFactors m ⊆ largePrimeFactors n := by
    intro p hp
    obtain ⟨hP,hLarge,hDvd⟩ := (mem_largePrimeFactors hm).mp hp
    exact (mem_largePrimeFactors hn).mpr ⟨hP,hLarge,hDvd.trans hDiv⟩

  have large_factors_quotient {y x z : ℕ} (hy : y ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
      (hProd : z = y*x) (hSimple : SimpleAboveThree z) :
      largePrimeFactors x = largePrimeFactors z \ largePrimeFactors y := by
    ext p
    rw [mem_sdiff,mem_largePrimeFactors hx,mem_largePrimeFactors hy,mem_largePrimeFactors hz]
    constructor
    · intro h
      refine ⟨⟨h.1,h.2.1,?_⟩,?_⟩
      · rw [hProd]
        exact h.2.2.mul_left _
      · intro hp
        apply hSimple p h.1 h.2.1
        rw [hProd]
        exact Nat.mul_dvd_mul hp.2.2 h.2.2
    · rintro ⟨⟨hP,hLarge,hDvd⟩,hn⟩
      rw [hProd] at hDvd
      exact ⟨hP,hLarge,(hP.dvd_mul.mp hDvd).resolve_left (fun hp => hn ⟨hP,hLarge,hp⟩)⟩

  let SeedForest (a : ℕ) :=
    RootedSupport (support a) (largePrimeFactors (seed a)) children

  let prefixSupport {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (region forest) (largePrimeFactors (seed d))

  let prefixAlpha {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    shiftCharge (prefixSupport forest d) 2

  let prefixBeta {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3

  have prefixBeta_le_eight {a d : ℕ} (forest : SeedForest a)
      (hSeedDiv : seed d ∣ seed a)
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) :
      prefixBeta forest d ≤ 8 := by
    have hSeed : (seed d).factorization 3 ≤ (seed a).factorization 3 :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).mpr hSeedDiv 3
    have hShift : shiftCharge (prefixSupport forest d) 3 ≤ shiftCharge (support a) 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [← hTotal]
    exact Nat.add_le_add hSeed hShift

  have is_seed_divisible_by_three {d : ℕ} (hd : Odd d) : 3 ∣ seed d := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd
    change 2^d%3=2 at h
    change 3 ∣ 2^d+1
    omega

  have initial_prefix {a d : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hDvd : d ∣ a) :
      8*d+2+2*(if 5 ∈ prefixSupport forest d then 1 else 0) ≤
        8*prefixAlpha forest d+13*prefixBeta forest d := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hRoots := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hSimpleD : SimpleAboveThree (seed d) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    have hCost := region_cost forest hPrimes hSimpleShift (seedOdd hOddD.pos.ne') hSimpleD hRoots
    have hNear : 32*2^d ≤ 33*seed d := by
      change 32*2^d ≤ 33*(2^d+1)
      omega
    have hBeta := prefixBeta_le_eight forest hDiv hTotal
    have hCharge := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _)
      (is_seed_divisible_by_three hOddD)
    have hBetaPos : 0 < prefixBeta forest d := Nat.lt_of_lt_of_le hCharge (Nat.le_add_right _ _)
    exact charge_price hBeta hNear hCost
      (marked_cost forest hPrimes hSimpleShift (seedOdd hOddD.pos.ne') hSimpleD hRoots)
      (fun zero => by omega)

  have extend_prefix {a d r : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hOddR : Odd r) (hFive : 5 ≤ d) (hR : 3 ≤ r) (hDvd : d*r ∣ a) :
      8*(d*r)+2+2*(if 5 ∈ prefixSupport forest (d*r) then 1 else 0)+
          8*prefixAlpha forest d+13*prefixBeta forest d ≤
        8*d+2*(if 5 ∈ prefixSupport forest d then 1 else 0)+
          8*prefixAlpha forest (d*r)+13*prefixBeta forest (d*r) := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hSimpleNew : SimpleAboveThree (seed (d*r)) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    obtain ⟨x,hX⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (d := d) hOddR
    change seed (d*r) = seed d*x at hX
    have hProductOdd : Odd (seed d*x) := hX ▸ seedOdd (Nat.mul_ne_zero hOddD.pos.ne' hOddR.pos.ne')
    have hOddX := (Nat.odd_mul.mp hProductOdd).2
    have hXpos := hOddX.pos
    have hXdiv : x ∣ seed (d*r) := by rw [hX]; exact dvd_mul_left _ _
    have hDividend : seed d ∣ seed (d*r) := ⟨x,hX⟩
    have hSimpleX : SimpleAboveThree x :=
      fun p hp hLarge hSq => hSimpleNew p hp hLarge (hSq.trans hXdiv)
    have hRootsNew := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hRootsX := large_factors_mono hXpos.ne' (Nat.succ_ne_zero _) (hXdiv.trans hDiv)
    have hRootsOld := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDividend
    let S := (region forest) (largePrimeFactors x)
    let alpha := shiftCharge S 2
    let beta := x.factorization 3 + shiftCharge S 3
    have hXroots : largePrimeFactors x = largePrimeFactors (seed (d*r)) \ largePrimeFactors (seed d) :=
      large_factors_quotient (Nat.succ_ne_zero _) hXpos.ne' (Nat.succ_ne_zero _) hX hSimpleNew
    have hSupport : S = prefixSupport forest (d*r) \ prefixSupport forest d := by
      change (region forest) (largePrimeFactors x) = _
      rw [hXroots,(region_sdiff forest)]
    have hSub : prefixSupport forest d ⊆ prefixSupport forest (d*r) := (region_mono forest) hRootsOld
    have hSum (p : ℕ) :
        shiftCharge S p + shiftCharge (prefixSupport forest d) p =
          shiftCharge (prefixSupport forest (d*r)) p := by
      dsimp only [shiftCharge]
      rw [hSupport, sum_sdiff hSub]
    have hFact : (seed (d*r)).factorization 3 = (seed d).factorization 3 + x.factorization 3 := by
      rw [hX, Nat.factorization_mul (Nat.succ_ne_zero _) hXpos.ne', Finsupp.add_apply]
    have hA : prefixAlpha forest d+alpha = prefixAlpha forest (d*r) := by
      have := hSum 2
      change alpha + prefixAlpha forest d = prefixAlpha forest (d*r) at this
      omega
    have hB : prefixBeta forest d+beta = prefixBeta forest (d*r) := by
      have := hSum 3
      change (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3 +
        (x.factorization 3 + shiftCharge S 3) =
        (seed (d*r)).factorization 3 + shiftCharge (prefixSupport forest (d*r)) 3
      omega
    have hStageBeta : beta ≤ 8 := by
      have := prefixBeta_le_eight forest hDiv hTotal
      omega
    have hLe : d ≤ d*r := Nat.le_mul_of_pos_right _ hOddR.pos
    let e := d*r-d
    have hE : d+e=d*r := by dsimp [e]; omega
    have hNear : 32*2^e ≤ 33*x := seed_quotient_near_binary hFive (by
      rw [hE]
      exact hX.symm)
    have hCost : x ≤ 2^alpha*3^beta :=
      region_cost forest hPrimes hSimpleShift hOddX hSimpleX hRootsX

    have vacuous (hz : beta=0) (eq : alpha=e) : False := by
      have hSubQ : S ⊆ support a := filter_subset _ _
      have hpr (q : ℕ) (hq : q ∈ S) :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q (hSubQ hq)
      have hcl (q : ℕ) (hq : q ∈ S) : children q ⊆ S := by
        intro z hz
        have hz' : z ∈ S.biUnion children := mem_biUnion.mpr ⟨q,hq,hz⟩
        have sc : S.biUnion children ⊆ S := by
          change ((region forest) (largePrimeFactors x)).biUnion children ⊆ S
          rw [children_region forest hRootsX]
          exact sdiff_subset
        exact sc hz'
      have hu (q : ℕ) (hq : q ∈ S) (t : ℕ) (ht : t ∈ S)
          (z : ℕ) (hz : z ∈ children q) (hz' : z ∈ children t) :=
        forest.2.2.2.1 (hSubQ hq) (hSubQ ht) hz hz'
      have hPure (q : ℕ) (hq : q ∈ S) (dv : 3 ∣ q+1) : False := by
        have v : 0 < (q+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
        have v' : (q+1).factorization 3 ≤ shiftCharge S 3 :=
          single_le_sum (fun t _ => Nat.zero_le ((t+1).factorization 3)) hq
        change x.factorization 3 + shiftCharge S 3 = 0 at hz
        omega
      have he3 : 3 ≤ e := by
        have := Nat.mul_le_mul_left d hR
        omega
      have ex : x*(∏ q ∈ S,(q+1))=2^alpha*3^beta*(∏ q ∈ S,q) :=
        region_balance forest hSimpleShift hOddX hSimpleX hRootsX
      rw [hz,eq,pow_zero,mul_one] at ex
      exact E1052ForestStages.no_free_stage hFive hOddD he3 hpr hcl hu hPure
        (by rw [hE]; exact hX.symm) ex
    have price := charge_price hStageBeta hNear hCost
      (marked_cost forest hPrimes hSimpleShift hOddX hSimpleX hRootsX) vacuous
    change 8*e+2+2*(if 5 ∈ S then 1 else 0) ≤ 8*alpha+13*beta at price
    have mark : (if 5 ∈ S then 1 else 0 : ℕ) + (if 5 ∈ prefixSupport forest d then 1 else 0) =
        (if 5 ∈ prefixSupport forest (d*r) then 1 else 0) := by
      rw [hSupport]
      by_cases old : 5 ∈ prefixSupport forest d
      · simp [old,hSub old]
      · by_cases new : 5 ∈ prefixSupport forest (d*r) <;> simp [old,new]
    rw [← mark,← hA,← hB]
    omega

  have prefix_chain {a : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) (hOddA : Odd a)
      (L : List ℕ) :
      ∀ d, Odd d → 5 ≤ d → (∀ p ∈ L, Odd p ∧ 3 ≤ p) → a = d*L.prod →
        8*a+2*L.length+2*(if 5 ∈ prefixSupport forest a then 1 else 0)+
          8*prefixAlpha forest d+13*prefixBeta forest d ≤
        8*d+2*(if 5 ∈ prefixSupport forest d then 1 else 0)+
          8*prefixAlpha forest a+13*prefixBeta forest a := by
    induction L with
    | nil =>
      intro d _ _ _ hProd
      simp only [List.prod_nil,Nat.mul_one] at hProd
      subst d
      simp
    | cons p L ih =>
      intro d hd hFive hOdd hProd
      obtain ⟨hp,ht⟩ := hOdd p List.mem_cons_self
      have hNewProd : a = (d*p)*L.prod := by simpa [List.prod_cons,Nat.mul_assoc] using hProd
      have hDvd : d*p ∣ a := ⟨L.prod,hNewProd⟩
      have hInc := extend_prefix forest hPrimes hSimple hSimpleShift hTotal hOddA hd hp hFive ht hDvd
      have hFiveNew := hFive.trans (Nat.le_mul_of_pos_right d hp.pos)
      have hNext := ih (d*p) (Nat.odd_mul.mpr ⟨hd,hp⟩) hFiveNew
        (fun q hq => hOdd q (List.mem_cons_of_mem _ hq)) hNewProd
      simp only [List.length_cons]
      omega

  obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
  obtain ⟨hTwo,hThree⟩ := total_charges hOdd.pos.ne' hBalance
  have hPrimes (q : ℕ) (hq : q ∈ support a) := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q hq).1
  let L := a.primeFactorsList.erase p
  have hMem := (Nat.mem_primeFactorsList_iff_dvd hOdd.pos.ne' hp).mpr hDvd
  have hPerm : (p::L).Perm a.primeFactorsList := (List.perm_cons_erase hMem).symm
  have hProd : a = p*L.prod := by
    have hEq := hPerm.prod_eq
    rw [Nat.prod_primeFactorsList hOdd.pos.ne',List.prod_cons] at hEq
    exact hEq.symm
  have hOddL (q : ℕ) (hq : q ∈ L) : Odd q ∧ 3 ≤ q := by
    have hm := List.mem_of_mem_erase hq
    have ho := odd_dvd_of_odd hOdd (Nat.dvd_of_mem_primeFactorsList hm)
    have pr := Nat.prime_of_mem_primeFactorsList hm
    have := pr.two_le
    have := Nat.odd_iff.mp ho
    exact ⟨ho,by omega⟩
  have hStart := initial_prefix forest hPrimes hSimple hSimpleShift hThree hOdd
    (odd_dvd_of_odd hOdd hDvd) hDvd
  have hChain := prefix_chain forest hPrimes hSimple hSimpleShift hThree hOdd L p
    (odd_dvd_of_odd hOdd hDvd) hFive hOddL hProd
  have hFullA : prefixAlpha forest a = shiftCharge (support a) 2 := by
    change shiftCharge ((region forest) (largePrimeFactors (seed a))) 2 = _
    rw [(region_all forest)]
  have hFullB : prefixBeta forest a = 8 := by
    change (seed a).factorization 3+shiftCharge ((region forest) (largePrimeFactors (seed a))) 3 = _
    rw [(region_all forest),hThree]
  have hFullMark : 5 ∈ prefixSupport forest a := by
    change 5 ∈ (region forest) (largePrimeFactors (seed a))
    rw [region_all forest]
    exact hFiveMem
  rw [hFullA,hFullB,if_pos hFullMark] at hChain
  have hlen := hPerm.length_eq
  simp only [List.length_cons] at hlen
  dsimp only
  intro length2
  let T := prefixSupport forest p
  let A := prefixAlpha forest p
  let b := prefixBeta forest p
  have sd := seed_dvd_of_odd hOdd hDvd
  have b8 : b ≤ 8 := prefixBeta_le_eight forest sd hThree
  have ps : SimpleAboveThree (seed p) := fun t ht hl dv => hSimple t ht hl (dv.trans sd)
  have rr := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) sd
  have eqn : (2^p+1)*(∏ q ∈ T,(q+1))=2^A*3^b*(∏ q ∈ T,q) :=
    region_balance forest hSimpleShift (seedOdd hp.ne_zero) ps rr
  refine ⟨T,filter_subset _ _,A,b,b8,eqn,hStart,?_⟩
  change 8*prefixAlpha forest p+13*prefixBeta forest p ≤ 8*p+4+2*(if 5∈prefixSupport forest p then 1 else 0)
  omega

end OddSemiStages

/-! Eliminate the three-prime-factor boundary in the stripped odd-exponent problem. -/
namespace OddStageThree
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3 (primes_in_support)
abbrev Q (a : ℕ) :=
  (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1]
    ((2^a+1).primeFactors.filter (3 < ·))

theorem impossible {a : ℕ} (large : 262≤a) (ho : Odd a)
    (dis : Disjoint (Q a) {7,17,67,83,331,661})
    (E : (2^a+1)*8192*(∏q∈Q a,(q+1))=2^(a+1)*6561*(∏q∈Q a,q))
    (sieve : ∀ d : ℕ, 1≤d → d≤400 → d∉OddStageSieve.allowed → a%(2*d)≠d)
    (three : a.primeFactorsList.length=3) : False := by
  apply OddStageSieve.impossible large ho sieve three
  intro p mem
  by_cases small : p<5
  · omega
  obtain ⟨pr,dvd⟩ := (Nat.mem_primeFactorsList ho.pos.ne').mp mem
  obtain ⟨T,sub,stage⟩ := E1052DivisorForest.three_factor_seed ho pr (by omega) dvd three dis E
  exact OddStageBound.prime_bound (pr.odd_of_ne_two (by omega)) (primes_in_support a) dis sub stage

end OddStageThree

/-! The stripped odd exponent in the registered range must be prime. -/
namespace OddComposite
open Finset OddStageThree
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3 (primes_in_support)

theorem prime {a : ℕ} (large : 262≤a) (ho : Odd a) (dis : Disjoint (Q a) {7,17,67,83,331,661})
    (E : (2^a+1)*8192*(∏q∈Q a,(q+1))=2^(a+1)*6561*(∏q∈Q a,q))
    (sieve : ∀ d : ℕ, 1≤d → d≤400 → d∉OddStageSieve.allowed → a%(2*d)≠d) : a.Prime := by
  have len : a.primeFactorsList.length≤3 := E1052DivisorForest.stripped_omega ho dis E
  have no3 : a.primeFactorsList.length≠3 := OddStageThree.impossible large ho dis E sieve
  by_cases two : a.primeFactorsList.length=2
  · exfalso
    have qp:=primes_in_support a
    have five:=E1052DivisorForest.five_of_stripped qp dis E
    have sm (p : ℕ) (mem : p∈a.primeFactorsList) : p≤13 := by
      obtain ⟨pr,dv⟩ := (Nat.mem_primeFactorsList ho.pos.ne').mp mem
      have pk : p≤127 := by
        by_contra! big
        obtain ⟨u,hu⟩ := dv
        have du : 2≤u := by
          by_contra! no
          interval_cases u
          · simp at hu; omega
          · have eq : a=p := by simpa using hu
            rw [eq,Nat.primeFactorsList_prime pr] at two
            simp at two
        have gap : p+12≤a := by
          have h:=Nat.mul_le_mul_left p du
          omega
        obtain ⟨T,sub,A,b,b8,stage,lo,hi⟩ := OddSemiStages.profile ho pr (by omega) ⟨u,hu⟩ E five two
        have up:=OddSemiFinish.bound ho ⟨u,hu⟩ pr gap qp five dis sub b8 E stage lo hi
        omega
      by_contra! bad
      apply sieve p pr.one_le (by omega) _ (OddStageSieve.midpoint ho pr.pos dv)
      simp only [OddStageSieve.allowed,Finset.mem_insert,Finset.mem_singleton]
      omega
    have prod:=Nat.prod_primeFactorsList ho.pos.ne'
    generalize hL : a.primeFactorsList=L at sm prod two
    obtain ⟨x,y,rfl⟩ : ∃x y,L=[x,y] := by
      cases L with
      | nil => simp at two
      | cons x tail =>
        cases tail with
        | nil => simp at two
        | cons y tail =>
          cases tail with
          | nil => exact ⟨x,y,rfl⟩
          | cons z zs => simp at two
    have bound:=Nat.mul_le_mul (sm x (by simp)) (sm y (by simp))
    simp only [List.prod_cons,List.prod_nil,mul_one] at prod
    omega
  have one : a.primeFactorsList.length=1 := by
    have positive : a.primeFactorsList≠[] := by
      intro empty
      have prod:=Nat.prod_primeFactorsList ho.pos.ne'
      rw [empty,List.prod_nil] at prod
      omega
    have h : 0<a.primeFactorsList.length := List.length_pos_iff.mpr positive
    rcases (show a.primeFactorsList.length=1 ∨ a.primeFactorsList.length=2 ∨ a.primeFactorsList.length=3 by omega) with eq|eq|eq
    · exact eq
    · exact (two eq).elim
    · exact (no3 eq).elim
  obtain ⟨p,hp⟩:=List.length_eq_one_iff.mp one
  have pr:=Nat.prime_of_mem_primeFactorsList (p:=p) (n:=a) (by rw [hp]; simp)
  have prod:=Nat.prod_primeFactorsList ho.pos.ne'
  rw [hp,List.prod_singleton] at prod
  exact prod ▸ pr

end OddComposite

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3.H1 := by
  intro a large odd roots Q dis balance sieve
  exact OddComposite.prime large odd dis balance sieve
