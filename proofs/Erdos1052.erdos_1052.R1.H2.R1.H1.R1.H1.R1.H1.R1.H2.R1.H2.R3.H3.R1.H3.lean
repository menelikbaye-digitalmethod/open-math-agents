import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

/-!
Credit: @epowell40. This proof uses the prime-supplier lemmas from @adammcarter
and the starting conditions in @CelestiaDominance's reduction. @7fff-zip
independently enumerated this case with a different certificate before our
search. @AlfredMelson independently replayed a search after our four-prime
membership result, and @dongbei-vb gave a complementary tail bound.

For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
The starting set is {5,7,11,23,43,137,257,547}. With f available suppliers
and b remaining factors of 3, any unknown part starting above K contributes
at most K/(K-2(f+b)-4) to the product. The exact balance specifies an
interval for the full product. It forces a new prime at or below an explicit
K, or already contradicts the product of the known primes. The reflected
search checks 5,659 states in 216 blocks. Its greatest cutoff is
11,796,680,057,175. The prime sieve discards a number only after checking
a proper divisor. The four additional prime-membership results mentioned
above are independent corroboration and are not needed as hypotheses.
-/

namespace OMA.NoThirteen.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,23,43,137,257,547}

def cost (p : ℕ) : ℕ :=
  if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

def parents (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)

def supplier (p : ℕ) : ℕ :=
  if h : (parents p).Nonempty then (parents p).min' h else 1

theorem parent_spec (p : ℕ) (hne : supplier p ≠ 1) :
    (supplier p).Prime ∧ 3 < supplier p ∧ supplier p ∣ p+1 := by
  by_cases h : (parents p).Nonempty
  · simp only [supplier, dif_pos h]
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp (Finset.min'_mem (parents p) h)
    exact ⟨Nat.prime_of_mem_primeFactors hm, hlt, Nat.dvd_of_mem_primeFactors hm⟩
  · simp [supplier,h] at hne

theorem no_supplier (p : ℕ) (h : supplier p = 1) :
    ∀ q, q.Prime → 3 < q → ¬ q ∣ p+1 := by
  intro q hq hq3 hdiv
  have hmem : q ∈ parents p := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩,hq3⟩
  have hne : (parents p).Nonempty := ⟨q,hmem⟩
  have hlt := (Finset.mem_filter.mp (Finset.min'_mem (parents p) hne)).2
  simp only [supplier, dif_pos hne] at h
  omega

structure Conditions (a : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  fixed : core ⊆ P
  closedEnds : ∀ p ∈ P, ¬257 ∣ p+1 ∧ ¬547 ∣ p+1
  balance : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)
  noThirteen : 13 ∉ P

theorem budget {a P} (C : Conditions a P) : ∑ p ∈ P \ core, cost p ≤ 2 := by
  have divcost (p : ℕ) : 3^(cost p) ∣ p+1 := by
    unfold cost
    split <;> (first | assumption | skip)
    split <;> (first | assumption | skip)
    split <;> simp_all
  have hd : 3^(∑ p ∈ P, cost p) ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => divcost p)
  have h7 : ∑ p ∈ P, cost p ≤ 7 := by
    by_contra! h
    have hm : 3^8 ∣ 2^(a+1)*2187*(∏ p ∈ P, p) :=
      C.balance ▸ (((Nat.pow_dvd_pow 3 h).trans hd).mul_left ((2^a+1)*2188))
    have hd' : 2187*3 ∣ 2187*(2^(a+1)*(∏ p ∈ P, p)) := by
      convert hm using 1 <;> ring
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2187) hd'
    rcases Nat.prime_three.dvd_mul.mp h3 with h2 | hp
    · have := Nat.prime_three.dvd_of_dvd_pow h2
      norm_num at this
    · obtain ⟨p,hpP,hdiv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hp
      exact (C.primes p hpP).2.2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (C.primes p hpP).1).mp hdiv).symm
  have hs := Finset.sum_sdiff (f := cost) C.fixed
  have hc : ∑ p ∈ core, cost p = 5 := by decide
  omega

def ab (p : ℕ) : ℚ := ((p:ℚ)+1)/p
def loss (p : ℕ) : ℚ := 1/((p:ℚ)+1)
def pathWeight (p : ℕ) : ℚ := 1/((p:ℚ)-1)
def upper : ℚ := 4374/2188
def lower : ℚ := upper*((2:ℚ)^64/((2:ℚ)^64+1))

structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3<p
  step : ∀ q, q.Prime → 3<q → ∀ p ∈ P, q∣p+1 → q∈P
  single : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ∀ r ∈ P, q∣p+1 → q∣r+1 → p=r
  sq : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ¬q*q∣p+1

theorem divisors {a P} (C : Conditions a P) : Divisors P := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(C.primes p hp).1,(C.primes p hp).2.1⟩
  have eqn : (2^a+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^7*(∏ p ∈ P, p) := C.balance
  obtain ⟨step,_,single,_,_,sq,_,_⟩ := facts hP
    (prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three) eqn
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    have pr := C.primes p hp
    have := pr.1.two_le
    exact ⟨pr.1,by omega⟩
  all_goals intro q pr gt
  · exact step q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact single q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact sq q pr (by omega) (by simpa using (show q ≠ 3 by omega))

theorem mass_interval {a P} (C : Conditions a P) (ha : 64 ≤ a) :
    lower ≤ ∏ p ∈ P, ab p ∧ (∏ p ∈ P, ab p) < upper := by
  have pos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (C.primes p hp).1.pos
  have castBal : ((2:ℚ)^a+1)*2188*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^(a+1)*2187*(∏ p ∈ P, (p:ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.balance
    push_cast at h
    exact h
  have mass : (∏ p ∈ P, ab p) = upper*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    simp only [ab,Finset.prod_div_distrib,upper]
    rw [pow_succ] at castBal
    have hp : 0 < (2:ℚ)^a+1 := by positivity
    field_simp
    linarith
  have grow : (2:ℚ)^64 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have hp : 0 < (2:ℚ)^a+1 := by positivity
  rw [mass]
  constructor
  · unfold lower
    apply mul_le_mul_of_nonneg_left _ (by norm_num [upper])
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith
  · have lt : (2:ℚ)^a/((2:ℚ)^a+1) < 1 := by
      apply (div_lt_iff₀ hp).2; linarith
    simpa using mul_lt_mul_of_pos_left lt (by norm_num [upper] : 0 < upper)

theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 4/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2*K<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤e by omega)
        rw [pow_succ,← hj,← he] at le
        exact ⟨by omega,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4/(2*(K:ℚ)) = 2/K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

structure Prefix (P Q : Finset ℕ) (F : List ℕ) (x b : ℕ) : Prop where
  sub : Q ⊆ P
  init : core ⊆ Q
  free : F.toFinset ⊆ Q
  cut : ∀ p ∈ P \ Q, x < p
  available : ∀ p ∈ P \ Q, ∀ s ∈ Q, s.Prime → 3<s → s∣p+1 → s∈F
  remaining : ∑ p ∈ P \ Q, cost p ≤ b
  two : b ≤ 2

theorem charged_sum {T F : Finset ℕ} (g : ℕ → ℕ) (v w r : ℕ → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : w 1=0)
    (hparent : ∀ p ∈ T, g p ≠ 1 → g p ∈ T ∪ F)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, g p ≠ 1 → g p = g q → p = q)
    (hlocal : ∀ p ∈ T, v p + w p ≤ r p + w (g p)) :
    (∑ p ∈ T, v p) ≤ (∑ p ∈ T, r p) + ∑ s ∈ F, w s := by
  classical
  let S := T.filter (fun p => g p ≠ 1)
  have hST : S⊆T := Finset.filter_subset _ _
  have hfilter : ∑ p ∈ T, w (g p) = ∑ p ∈ S, w (g p) := by
    symm
    apply Finset.sum_subset hST
    intro p hp hn
    have eq : g p=1 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [eq,hw1]
  have hsub : S.image g ⊆ T ∪ F := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hparent p (hST hp) (Finset.mem_filter.mp hp).2
  have himage : ∑ p ∈ S.image g, w p = ∑ p ∈ S, w (g p) := by
    apply Finset.sum_image
    intro p hp q hq eq
    exact hinj p (hST hp) q (hST hq) (Finset.mem_filter.mp hp).2 eq
  have hmass : ∑ p ∈ T, w (g p) ≤ (∑ p ∈ T, w p) + ∑ s ∈ F, w s := by
    rw [hfilter,←himage]
    calc
      _ ≤ ∑ p ∈ T ∪ F, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ _ := by
        rw [← Finset.union_sdiff_self_eq_union,Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p _ _ => hw p))
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib] at h
  linarith

theorem loss_sum {P Q F x b K} (D : Divisors P) (S : Prefix P Q F x b)
    (hk : 0<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∑ p ∈ P \ Q, loss p) ≤ (2*((F.length:ℚ)+b)+4)/K := by
  classical
  let T := P \ Q
  let w (p : ℕ) : ℚ := if p=1 then 0 else if p∈T then pathWeight p else 2/(K:ℚ)
  let pure (p : ℕ) : Prop := supplier p=1 ∧ cost p=0
  let r (p : ℕ) : ℚ := (p |> cost : ℚ) * (2/(K:ℚ)) + if pure p then 2*pathWeight p else 0
  have kpos : 0 < (K:ℚ) := by exact_mod_cast hk
  have ps {p : ℕ} (hp : p∈T) := D.prime p (Finset.mem_sdiff.mp hp).1
  have wk (p : ℕ) : 0 ≤ w p := by
    dsimp only [w]
    split
    · rfl
    · split
      · rename_i h
        have gt : 3<(p:ℚ) := by exact_mod_cast (ps h).2
        unfold pathWeight
        exact one_div_nonneg.mpr (by linarith)
      · positivity
  have inside {p : ℕ} (hp : p∈T) : w p=pathWeight p := by
    have g := (ps hp).2
    simp [w,hp,show p≠1 by omega]
  have pospath {p : ℕ} (hp : p∈T) : 0 ≤ pathWeight p := inside hp ▸ wk p
  have rootpos (p : ℕ) (hp : p∈T) : 0≤r p := by
    dsimp only [r]
    split <;> have := pospath hp <;> positivity
  have ht (p : ℕ) (hp : p∈T) (hne : supplier p≠1) :
      supplier p ∈ T ∪ F.toFinset := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hne
    by_cases qin : supplier p∈Q
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (S.available p hp _ qin pr gt dv))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨D.step _ pr gt p (Finset.mem_sdiff.mp hp).1 dv,qin⟩)
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : supplier p≠1)
      (he : supplier p=supplier q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hn
    exact D.single _ pr gt p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 dv
      (he ▸ (parent_spec q (he ▸ hn)).2.2)
  have edge (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (supplier p) := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (ps hp).2
    have pk : (K:ℚ)+1 ≤ p := by exact_mod_cast (show K+1≤p from cut p hp)
    have one : loss p ≤ pathWeight p := by
      unfold loss pathWeight
      apply one_div_le_one_div_of_le (by linarith) (by linarith)
    have kk : 2*pathWeight p ≤ 2/(K:ℚ) := by
      rw [pathWeight,mul_one_div]
      apply (div_le_div_iff₀ (by linarith) kpos).2
      linarith
    rw [inside hp]
    by_cases hs : supplier p=1
    · by_cases hz : cost p=0
      · simp [w,r,pure,hs,hz]
        linarith
      · have c1 : 1 ≤ (cost p:ℚ) := by exact_mod_cast (show 1≤cost p by omega)
        have c := le_mul_of_one_le_left (by positivity : 0≤2/(K:ℚ)) c1
        simp [w,r,pure,hs,hz]
        linarith
    · have non := rootpos p hp
      have bound : 2*pathWeight p ≤ w (supplier p) := by
        by_cases hT : supplier p∈T
        · rw [inside hT]
          obtain ⟨pr,hq,dv⟩ := parent_spec p hs
          have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
            (ps hp).1 (by have := (ps hp).2; omega) dv
          have le : 2*(supplier p : ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast two
          have gq : 3 < (supplier p:ℚ) := by exact_mod_cast hq
          rw [pathWeight,pathWeight,mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).2
          linarith
        · simpa [w,hs,hT] using kk
      linarith
  have charge := charged_sum (T := T) (F := F.toFinset) supplier loss w r wk (by simp [w]) ht inj edge
  have free (p : ℕ) (hp : p∈F.toFinset) : w p ≤ 2/(K:ℚ) := by
    have ht : p∉T := fun h => (Finset.mem_sdiff.mp h).2 (S.free hp)
    by_cases h : p=1 <;> simp [w,h,ht] <;> positivity
  have fsum := Finset.sum_le_sum free
  simp only [Finset.sum_const,nsmul_eq_mul] at fsum
  have card : (F.toFinset.card:ℚ) ≤ F.length := by exact_mod_cast List.toFinset_card_le F
  have fbound := fsum.trans (mul_le_mul_of_nonneg_right card (by positivity))
  let R := T.filter pure
  have hR (p : ℕ) (hp : p∈R) : K<p ∧ ∃ j : ℕ, p+1=2^j := by
    obtain ⟨hT,hs,hz⟩ := Finset.mem_filter.mp hp
    refine ⟨cut p hT,two_pow_of_no_odd_prime ?_⟩
    intro q hq hn hd
    by_cases h3 : q=3
    · subst q
      by_cases h27 : 27 ∣ p+1 <;> by_cases h9 : 9 ∣ p+1 <;> simp [cost,h27,h9,hd] at hz
    · have := hq.two_le
      exact no_supplier p hs q hq (by omega) hd
  have ms := mersenne_sum R K hk hR
  have rs : ∑ p ∈ T, r p =
      ((∑ p ∈ T, cost p):ℚ) * (2/(K:ℚ)) + ∑ p ∈ R, 2*pathWeight p := by
    simp only [r,Finset.sum_add_distrib,←Finset.sum_mul, Nat.cast_sum,Finset.sum_filter,R]
  have ncost : ((∑ p ∈ T, cost p):ℚ) ≤ b := by exact_mod_cast S.remaining
  have cbound := mul_le_mul_of_nonneg_right ncost (by positivity : 0≤2/(K:ℚ))
  rw [rs] at charge
  change (∑ p ∈ T, loss p) ≤ _
  refine (charge.trans (add_le_add (add_le_add cbound ms) fbound)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

theorem loss_product (T : Finset ℕ) :
    1-(∑ p ∈ T, loss p) ≤ ∏ p ∈ T, (1-loss p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq,Finset.prod_insert hq]
    have lo (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity
    have hi : loss q ≤ 1 := by
      unfold loss
      apply (div_le_iff₀ (by positivity)).2
      simp
    have sum := Finset.sum_nonneg (s := T) (fun p _ => lo p)
    have bound := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg (lo q) sum]

def allowance (F : List ℕ) (b : ℕ) : ℕ := 2*(F.length+b)+4

theorem tail_bound {P Q F x b K} (D : Divisors P) (S : Prefix P Q F x b)
    (hk : allowance F b<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∏ p ∈ P \ Q, ab p) ≤ (K:ℚ)/((K:ℚ)-(allowance F b:ℚ)) := by
  have kpos : 0<(K:ℚ) := by exact_mod_cast (show 0<K by omega)
  have slack : 0<(K:ℚ)-(allowance F b:ℚ) := by exact_mod_cast (sub_pos.mpr (show (allowance F b:ℚ)<K by exact_mod_cast hk))
  have sum : (∑ p ∈ P \ Q, loss p) ≤ (allowance F b:ℚ)/K := by
    simpa [allowance] using loss_sum D S (by omega : 0<K) cut
  have prodPos : 0 < ∏ p ∈ P \ Q, ab p := Finset.prod_pos fun p hp => by
    have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab
    positivity
  have inv : (∏ p ∈ P \ Q, (1-loss p)) = (∏ p ∈ P \ Q, ab p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold loss ab
    field_simp
    ring
  have lo := (sub_le_sub_left sum 1).trans (loss_product (P \ Q))
  rw [inv,← one_div,le_div_iff₀ prodPos] at lo
  apply (le_div_iff₀ slack).2
  field_simp at lo
  linarith

def subsetProducts : List ℕ → List ℕ
  | [] => [1]
  | s::ss => let rest := subsetProducts ss; rest ++ rest.map (s*·)

theorem subset_complete (F : List ℕ) (U : Finset ℕ) (h : U ⊆ F.toFinset) :
    (∏ s ∈ U, s) ∈ subsetProducts F := by
  classical
  induction F generalizing U with
  | nil =>
    have : U=∅ := Finset.subset_empty.mp (by simpa using h)
    simp [this,subsetProducts]
  | cons s ss ih =>
    simp only [subsetProducts,List.mem_append,List.mem_map]
    by_cases hs : s∈U
    · right
      have sub : U.erase s ⊆ ss.toFinset := by
        intro r hr
        obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
        simpa [hne] using h hr
      exact ⟨_,ih _ sub,by
        rw [mul_comm,Finset.prod_erase_mul U (fun x => x) hs]⟩
    · left
      apply ih
      intro r hr
      have hne : r≠s := fun he => hs (he ▸ hr)
      simpa [hne] using h hr

def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | u,t+1 => if cap<u then [] else u :: doubles cap (2*u) t

theorem doubles_complete {cap u e t : ℕ} (he : e<t) (hc : 2^e*u≤cap) :
    2^e*u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤cap := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hc
    rw [doubles,if_neg (by omega : ¬cap<u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2^(e+1)*u = 2^e*(2*u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢
      exact ih (by omega) hc

def shifts (F : List ℕ) (b K : ℕ) : List (ℕ×ℕ) :=
  (subsetProducts F).flatMap fun d =>
    (List.range (b+1)).flatMap fun v =>
      (doubles (K+1) (2*3^v*d) ((K+1).log2+1)).map fun y => (y-1,v)

theorem exact_three {p : ℕ} (h : cost p≤2) :
    (p+1).factorization 3 = cost p := by
  have nz : p+1 ≠ 0 := by omega
  have no27 : ¬27∣p+1 := by
    intro hd
    simp [cost,hd] at h
  have not3 : ¬3≤(p+1).factorization 3 := fun hh =>
    no27 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
  by_cases h9 : 9∣p+1
  · have ge : 2≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h9
    simp [cost,no27,h9]; omega
  · have lt : ¬2≤(p+1).factorization 3 := fun hh =>
      h9 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
    by_cases h3 : 3∣p+1
    · have ge : 1≤(p+1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp (by simpa using h3)
      simp [cost,no27,h9,h3]; omega
    · simp [cost,no27,h9,h3,Nat.factorization_eq_zero_of_not_dvd h3]

theorem shift_complete {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) (lim : p≤K) :
    (p,cost p) ∈ shifts F b K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  have hcost : cost p≤b := (Finset.single_le_sum (f := cost)
    (fun i _ => Nat.zero_le (cost i)) hp).trans S.remaining
  have nz : p+1≠0 := by omega
  let U := parents p
  have sub : U⊆F.toFinset := by
    intro q hq
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have inP := D.step q pr gt p pP dv
    have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega) prime (by omega) dv
    have inQ : q∈Q := by
      by_contra hn
      have := least q (Finset.mem_sdiff.mpr ⟨inP,hn⟩)
      omega
    exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)
  have ones (q : ℕ) (hq : q∈U) : (p+1).factorization q=1 := by
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have ge : 1≤(p+1).factorization q := (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using dv)
    have lt : ¬2≤(p+1).factorization q := fun hh =>
      D.sq q pr gt p pP (by simpa [pow_two] using (pr.pow_dvd_iff_le_factorization nz).mpr hh)
    omega
  have not2 : 2∉U := by simp [U,parents]
  have not3 : 3∉U := by simp [U,parents]
  have ext : (p+1).primeFactors ⊆ insert 2 (insert 3 U) := by
    intro q hq
    have gt := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases e2 : q=2
    · simp [e2]
    by_cases e3 : q=3
    · simp [e3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,by omega⟩))
  have big := Finset.prod_subset (f := fun q => q^(p+1).factorization q) ext (by
    intro q _ hq
    have z : (p+1).factorization q=0 := Finsupp.notMem_support_iff.mp hq
    simp [z])
  have fac := (Nat.prod_primeFactors_pow_factorization nz).trans big
  rw [Finset.prod_insert (by simp [not2]),Finset.prod_insert not3] at fac
  have expo : (∏ q ∈ U, q^(p+1).factorization q) = ∏ q ∈ U, q :=
    Finset.prod_congr rfl fun q hq => by rw [ones q hq,pow_one]
  rw [expo,exact_three (hcost.trans S.two)] at fac
  have even : 2 ∣ p+1 := by
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨k+1,by omega⟩
  have epos : 1 ≤ (p+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even)
  obtain ⟨e,ee⟩ : ∃ e, (p+1).factorization 2=e+1 := ⟨(p+1).factorization 2-1,by omega⟩
  rw [ee,pow_succ] at fac
  let u := 2*3^(cost p)*(∏ q ∈ U, q)
  have eq : 2^e*u=p+1 := by dsimp [u]; rw [fac]; ring
  have nonzero : u≠0 := by intro z; rw [z,mul_zero] at eq; omega
  have ell : e≤(K+1).log2 := (Nat.le_log2 (by omega)).mpr
    ((Nat.le_mul_of_pos_right (2^e) (by omega : 0<u)).trans (by omega))
  apply List.mem_flatMap.mpr
  refine ⟨_,subset_complete F U sub,List.mem_flatMap.mpr ⟨cost p,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨_,doubles_complete (by omega : e<(K+1).log2+1) (by omega : 2^e*u≤K+1),by
    change (2^e*u-1,cost p) = (p,cost p)
    simp [eq]⟩

structure State where
  cut : ℕ
  free : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  deriving DecidableEq

def advance (s : State) (z : ℕ × ℕ) : State :=
  ⟨z.1, (s.free.filter (fun i => !(decide (i ∣ z.1+1)))) ++ [z.1],
    s.budget-z.2,s.num*(z.1+1),s.den*z.1⟩

structure Fits {a P} (_C : Conditions a P) (Q : Finset ℕ) (s : State) : Prop where
  pref : Prefix P Q s.free s.cut s.budget
  positive : 0<s.den
  ratio : (∏ q ∈ Q, ab q) = (s.num:ℚ)/s.den

theorem can_advance {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) :
    Fits C (insert p Q) (advance s (p,cost p)) := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have pg := (D.prime p pP).2
  have old {r : ℕ} (hr : r ∈ P \ insert p Q) : r∈P\Q ∧ r≠p := by
    rw [Finset.sdiff_insert] at hr
    exact ⟨(Finset.mem_erase.mp hr).2,(Finset.mem_erase.mp hr).1⟩
  have costLe : cost p≤ s.budget :=
    (Finset.single_le_sum (f := cost) (fun i _ => Nat.zero_le (cost i)) hp).trans H.pref.remaining
  constructor
  · constructor
    · exact Finset.insert_subset pP H.pref.sub
    · exact H.pref.init.trans (Finset.subset_insert _ _)
    · intro q hq
      simp only [advance,List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton] at hq
      rcases hq with h|eq
      · exact Finset.mem_insert_of_mem (H.pref.free (List.mem_toFinset.mpr h.1))
      · exact eq ▸ Finset.mem_insert_self _ _
    · intro q hq
      exact lt_of_le_of_ne (least q (old hq).1) (old hq).2.symm
    · intro r hr q hq pr gt dv
      simp only [advance,List.mem_append,List.mem_filter,List.mem_singleton]
      rcases Finset.mem_insert.mp hq with eq|qin
      · exact Or.inr eq
      · left
        refine ⟨H.pref.available r (old hr).1 q qin pr gt dv,?_⟩
        have no : ¬q∣p+1 := fun hd => (old hr).2
          (D.single q pr gt r (Finset.mem_sdiff.mp (old hr).1).1 p pP dv hd)
        simp [no]
    · change ∑ r ∈ P \ insert p Q, cost r ≤ s.budget-cost p
      rw [Finset.sdiff_insert]
      have eq := Finset.sum_erase_add (P \ Q) cost hp
      have := H.pref.remaining
      omega
    · exact (Nat.sub_le _ _).trans H.pref.two
  · exact Nat.mul_pos H.positive (by omega)
  · rw [Finset.prod_insert pQ,H.ratio]
    change ab p * ((s.num:ℚ)/s.den) = ((s.num*(p+1):ℕ):ℚ)/((s.den*p:ℕ):ℚ)
    push_cast
    have pp : 0 < (p:ℚ) := by exact_mod_cast (show 0<p by omega)
    have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    unfold ab
    field_simp

def lowNum : ℕ := 4374*2^64
def lowDen : ℕ := 2188*(2^64+1)
def above (s : State) : Bool := decide (4374*s.den ≤ 2188*s.num)
def threshold (s : State) : ℕ := max s.cut
  (allowance s.free s.budget*lowNum*s.den/(lowNum*s.den-lowDen*s.num)+1)
def adequate (s : State) (k : ℕ) : Bool := decide
  (allowance s.free s.budget<k ∧ s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget))

theorem impossible_above {a P Q s} {C : Conditions a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (high : above s = true) : False := by
  have test : 4374*s.den ≤ 2188*s.num := of_decide_eq_true high
  have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
  have qt : upper ≤ (s.num:ℚ)/s.den := by
    unfold upper
    apply (div_le_div_iff₀ (by norm_num) den).2
    exact_mod_cast (by simpa [Nat.mul_comm] using test : 4374*s.den≤ s.num*2188)
  have mass := (mass_interval C ha).2
  have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
    (fun p h => by unfold ab; positivity)
    (fun p hp _ => by
      have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p hp).1.pos
      unfold ab
      apply (le_div_iff₀ pos).2; linarith)
  rw [H.ratio] at hq
  exact (not_lt_of_ge (qt.trans hq)) mass

theorem least_below {a P Q s k} {C : Conditions a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (valid : adequate s k=true) :
    ∃ p ∈ P \ Q, (∀ r ∈ P \ Q, p≤r) ∧ p≤k := by
  have facts := of_decide_eq_true valid
  change allowance s.free s.budget<k ∧
    s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget) at facts
  obtain ⟨hk,num⟩ := facts
  have existsSmall : ∃p∈P\Q, p≤k := by
    by_contra! no
    have bd := tail_bound D H.pref hk no
    have eq := Finset.prod_sdiff (f := ab) H.pref.sub
    rw [H.ratio] at eq
    have pos : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    have ck : (allowance s.free s.budget:ℚ) < k := by exact_mod_cast hk
    have cross : (s.num:ℚ)*lowDen*k < (lowNum:ℚ)*s.den*((k:ℚ)-allowance s.free s.budget) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast num
    have marker : lower = (lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
    have rat : (k:ℚ)/((k:ℚ)-allowance s.free s.budget)*((s.num:ℚ)/s.den) < lower := by
      rw [marker,div_mul_div_comm]
      apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr ck) pos) (by norm_num [lowDen])).2
      linarith
    have h := (mul_le_mul_of_nonneg_right bd (by positivity : 0≤(s.num:ℚ)/s.den)).trans_lt rat
    rw [eq] at h
    exact (not_lt_of_ge (mass_interval C ha).1) h
  obtain ⟨p,hp,lim⟩ := existsSmall
  let q := (P\Q).min' ⟨p,hp⟩
  exact ⟨q,Finset.min'_mem _ _,fun r hr => Finset.min'_le _ r hr,(Finset.min'_le _ p hp).trans lim⟩

def properFactor (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ d∣q)

def smallFactors : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]

def keep (factor : ℕ → ℕ) (s : State) (q : ℕ) : Bool :=
  decide (s.cut<q ∧ q≠13 ∧ q∉core) && !(smallFactors.any (properFactor q)) &&
    !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have h : s.cut<p ∧ p≠13 ∧ p∉core :=
    ⟨H.pref.cut p hp,fun eq => C.noThirteen (eq ▸ pP),fun pc => pQ (H.pref.init pc)⟩
  simp [keep,h,no]

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget k).filter (fun z => keep factor s z.1)).map (advance s)

def impossible (s : State) : Prop :=
  ∀ {a P}, ∀ C : Conditions a P, 64≤a → ∀ Q, ¬ Fits C Q s

theorem branch_sound {s : State} {k : ℕ} (factor : ℕ → ℕ) (valid : adequate s k=true)
    (next : ∀ t ∈ branches factor s k, impossible t) : impossible s := by
  intro a P C ha Q fit
  obtain ⟨p,hp,least,lim⟩ := least_below (divisors C) ha fit valid
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance (divisors C) fit hp least)
  apply List.mem_map.mpr
  refine ⟨(p,cost p),List.mem_filter.mpr ⟨?_,keep_prime (divisors C) fit hp factor⟩,rfl⟩
  exact shift_complete (divisors C) fit.pref hp least lim

def walk (factor : ℕ → ℕ) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    (let k := threshold s; adequate s k && (branches factor s k).all (walk factor stop d))

theorem walk_sound (factor : ℕ → ℕ) (stop : State → Bool)
    (saved : ∀s, stop s=true → impossible s) (d : ℕ) (s : State) :
    walk factor stop d s=true → impossible s := by
  induction d generalizing s with
  | zero =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with hs|ha
    · exact saved s hs
    · intro a P C h64 Q fit
      exact impossible_above (divisors C) h64 fit ha
  | succ d ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with hs|ha
      · exact saved s hs
      · intro a P C h64 Q fit
        exact impossible_above (divisors C) h64 fit ha
    · obtain ⟨valid,cont⟩ := Bool.and_eq_true_iff.mp h
      exact branch_sound factor valid (fun t ht => ih t (List.all_eq_true.mp cont t ht))

def initial : State := ⟨3,[5,7],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

theorem start {a P} (C : Conditions a P) : Fits C core initial := by
  let D := divisors C
  constructor
  · constructor
    · exact C.fixed
    · exact Finset.Subset.rfl
    · decide
    · intro p hp
      exact (D.prime p (Finset.mem_sdiff.mp hp).1).2
    · intro p hp q hq pr gt dv
      obtain ⟨pP,pc⟩ := Finset.mem_sdiff.mp hp
      have fixed (s t : ℕ) (hs : s.Prime) (hg : 3<s) (ht : t∈core) (hd : s∣t+1) (h : s∣p+1) : False :=
        pc ((D.single s hs hg p pP t (C.fixed ht) h hd) ▸ ht)
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

/- Any returned value is checked for proper divisibility before skipping a number. -/

private def factorBlock0 (n : ℕ) : ℕ :=
  (if n < 1045783 then (if n < 495553 then (if n < 278527 then 331 else (if n < 296671 then 223 else 241)) else (if n < 577663 then (if n < 527767 then 277 else 311) else (if n < 998911 then 239 else 967))) else (if n < 1186687 then (if n < 1056031 then 317 else (if n < 1104721 then 739 else 751)) else (if n < 1269613 then (if n < 1195903 then 523 else 331) else (if n < 1998847 then 593 else 991))))

private def factorBlock1 (n : ℕ) : ℕ :=
  (if n < 4586221 then (if n < 3958081 then (if n < 2278621 then 233 else (if n < 3823111 then 349 else 569)) else (if n < 4165087 then (if n < 3997687 then 1249 else 317) else (if n < 4388863 then 1487 else 223))) else (if n < 7246111 then (if n < 6933151 then 809 else (if n < 6950017 then 239 else 757)) else (if n < 7991293 then (if n < 7971967 then 1453 else 757) else (if n < 8411461 then 2647 else 1913))))

private def factorBlock2 (n : ℕ) : ℕ :=
  (if n < 15990661 then (if n < 9172447 then (if n < 8880127 then 881 else (if n < 8911807 then 241 else 937)) else (if n < 10086847 then (if n < 9566503 then 457 else 541) else (if n < 14500351 then 1997 else 313))) else (if n < 16775071 then (if n < 16594327 then 223 else (if n < 16732543 then 491 else 947)) else (if n < 16883953 then (if n < 16775167 then 1447 else 1531) else (if n < 17727103 then 1811 else 937))))

private def factorBlock3 (n : ℕ) : ℕ :=
  (if n < 29121607 then (if n < 19246321 then (if n < 17823583 then 457 else (if n < 18230143 then 2671 else 227)) else (if n < 27801727 then (if n < 19246333 then 1571 else 1259) else (if n < 27829063 then 937 else 1123))) else (if n < 33288223 then (if n < 31887607 then 349 else (if n < 31981561 then 3527 else 467)) else (if n < 33550207 then (if n < 33339391 then 887 else 491) else (if n < 35169853 then 761 else 241))))

private def factorBlock4 (n : ℕ) : ℕ :=
  (if n < 63930367 then (if n < 40596991 then (if n < 37969951 then 5441 else (if n < 40431463 then 257 else 2131)) else (if n < 62111743 then (if n < 55654561 then 251 else 1493) else (if n < 63430657 then 509 else 2143))) else (if n < 67096573 then (if n < 63963127 then 3109 else (if n < 66911743 then 619 else 827)) else (if n < 71294191 then (if n < 70846207 then 397 else 1291) else (if n < 75943927 then 401 else 439))))

private def factorBlock5 (n : ℕ) : ℕ :=
  (if n < 151879807 then (if n < 134193151 then (if n < 81246727 then 4987 else (if n < 127663153 then 5623 else 349)) else (if n < 134574787 then (if n < 134216671 then 1381 else 229) else (if n < 142588111 then 2411 else 281))) else (if n < 255852031 then (if n < 231874567 then 313 else (if n < 244542013 then 463 else 449)) else (if n < 282724333 then (if n < 271286263 then 9013 else 521) else (if n < 284948353 then 239 else 10271))))

private def factorBlock6 (n : ℕ) : ℕ :=
  (if n < 536803327 then (if n < 307953661 then (if n < 285210427 then 2371 else (if n < 306146377 then 271 else 14447)) else (if n < 324986911 then (if n < 322779007 then 10771 else 2591) else (if n < 467606023 then 2617 else 3347))) else (if n < 562835551 then (if n < 536870911 then 5197 else (if n < 540434431 then 233 else 337)) else (if n < 570355711 then (if n < 570355693 then 661 else 349) else (if n < 570425311 then 5657 else 613))))

private def factorBlock7 (n : ℕ) : ℕ :=
  (if n < 1022885887 then (if n < 945258751 then (if n < 645523387 then 389 else (if n < 889659391 then 1151 else 5639)) else (if n < 993787903 then (if n < 992317951 then 439 else 1229) else (if n < 1015414783 then 257 else 2137))) else (if n < 1085144113 then (if n < 1073545183 then 7417 else (if n < 1073733631 then 1483 else 8941)) else (if n < 1224727423 then (if n < 1214954647 then 13499 else 27827) else (if n < 1283698981 then 359 else 25561))))

private def factorBlock8 (n : ℕ) : ℕ :=
  (if n < 2117051137 then (if n < 1984627207 then (if n < 1299947647 then 3329 else (if n < 1890526207 then 797 else 24967)) else (if n < 2045767873 then (if n < 2029789183 then 15137 else 353) else (if n < 2045771263 then 307 else 659))) else (if n < 2279597701 then (if n < 2267078383 then 643 else (if n < 2269101151 then 14479 else 4271)) else (if n < 2311543543 then (if n < 2281419583 then 9059 else 257) else (if n < 3558620671 then 1319 else 46049))))

private def factorBlock9 (n : ℕ) : ℕ :=
  (if n < 4538138623 then (if n < 4261404481 then (if n < 4084737823 then 59021 else (if n < 4093632511 then 23789 else 53281)) else (if n < 4294443007 then (if n < 4294436863 then 3931 else 21407) else (if n < 4294967293 then 33601 else 9241))) else (if n < 4898422783 then (if n < 4562828287 then 2543 else (if n < 4860408823 then 14437 else 36979)) else (if n < 7950288067 then (if n < 7562104831 then 1129 else 397) else (if n < 8169460063 then 6481 else 3371))))

private def factorBlock10 (n : ℕ) : ℕ :=
  (if n < 9005368831 then (if n < 8521773151 then (if n < 8467743511 then 14303 else (if n < 8521264897 then 563 else 3079)) else (if n < 8589868927 then (if n < 8588869633 then 2267 else 1447) else (if n < 8918171623 then 761 else 223))) else (if n < 9796826881 then (if n < 9720823711 then 3719 else (if n < 9720823807 then 14071 else 3011)) else (if n < 14232747127 then (if n < 9854517247 then 1511 else 26489) else (if n < 16340883703 then 337 else 15017))))

private def factorBlock11 (n : ℕ) : ℕ :=
  (if n < 19441647487 then (if n < 17362305823 then (if n < 17043505663 then 3109 else (if n < 17225564227 then 251 else 63499)) else (if n < 18253611007 then (if n < 18253575103 then 11311 else 33409) else (if n < 19439274367 then 1109 else 5209))) else (if n < 29930553343 then (if n < 20539187743 then 3911 else (if n < 28468883341 then 919 else 227)) else (if n < 32476626943 then (if n < 31801184383 then 439 else 397) else (if n < 32493207301 then 110321 else 1583))))

private def factorBlock12 (n : ℕ) : ℕ :=
  (if n < 37866099847 then (if n < 34720205203 then (if n < 34087092607 then 2953 else (if n < 34359670783 then 182803 else 33773)) else (if n < 36188715007 then (if n < 34722397183 then 94343 else 4159) else (if n < 36502713343 then 337 else 821))) else (if n < 62602755583 then (if n < 56938201087 then 53171 else (if n < 59860649983 then 2633 else 115831)) else (if n < 64986537793 then (if n < 64849182721 then 809 else 277) else (if n < 65355805183 then 967 else 5743))))

private def factorBlock13 (n : ℕ) : ℕ :=
  (if n < 77765997151 then (if n < 72444014623 then (if n < 68719345663 then 1787 else (if n < 72042950653 then 20897 else 6581)) else (if n < 73014444031 then (if n < 72610217983 then 307 else 5879) else (if n < 77757097471 then 38197 else 2087))) else (if n < 119707142143 then (if n < 77766589951 then 317 else (if n < 82626950143 then 5333 else 8363)) else (if n < 120221333503 then (if n < 119721985021 then 4903 else 883) else (if n < 124227343111 then 983 else 4073))))

private def factorBlock14 (n : ℕ) : ℕ :=
  (if n < 137438953471 then (if n < 136340238367 then (if n < 130996237303 then 84913 else (if n < 130996477951 then 15641 else 48121)) else (if n < 137421651967 then (if n < 137421127807 then 210437 else 619) else (if n < 137421914143 then 28627 else 7817))) else (if n < 158913789877 then (if n < 146028879847 then 223 else (if n < 158913335221 then 283 else 367)) else (if n < 311028389887 then (if n < 274827567103 then 198571 else 677) else (if n < 311063988607 then 460987 else 227))))

private def factorBlock15 (n : ℕ) : ℕ :=
  (if n < 2199023255551 then (if n < 584115519487 then (if n < 522878449663 then 572963 else (if n < 549751611391 then 679961 else 18583)) else (if n < 1168231038847 then (if n < 1099371118591 then 590027 else 1423) else (if n < 2198738044927 then 653 else 3833))) else (if n < 4397509640191 then (if n < 3644028091903 then 13367 else (if n < 4189740596863 then 227 else 251)) else (if n < 7634054677471 then (if n < 4398012956671 then 503 else 311) else (if n < 8796093022207 then 304933 else 431))))

def witness (n : ℕ) : ℕ :=
  (if n < 1291116031 then (if n < 36460141 then (if n < 8863741 then (if n < 2096767 then factorBlock0 n else factorBlock1 n) else (if n < 17727487 then factorBlock2 n else factorBlock3 n)) else (if n < 285176767 then (if n < 76545463 then factorBlock4 n else factorBlock5 n) else (if n < 607551481 then factorBlock6 n else factorBlock7 n))) else (if n < 32749121407 then (if n < 8187280351 then (if n < 3974651203 then factorBlock8 n else factorBlock9 n) else (if n < 16366108663 then factorBlock10 n else factorBlock11 n)) else (if n < 128867959711 then (if n < 67745636407 then factorBlock12 n else factorBlock13 n) else (if n < 328626939391 then factorBlock14 n else factorBlock15 n))))

def savedStates : List State → Prop
  | [] => True
  | s::ss => impossible s ∧ savedStates ss

theorem saved_mem (front : List State) (saved : savedStates front) (t : State) (hm : t∈front) :
    impossible t := by
  induction front with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with eq|hr
    · subst t; exact @saved.1
    · exact @ih saved.2 hr

theorem rp (front : List State) (saved : savedStates front) (s : State)
    (completed : walk witness (fun t => front.contains t) 30 s = true) : impossible s := by
  intro a P C h Q fit
  exact walk_sound witness (fun t => front.contains t)
    (fun t ht => @saved_mem front saved t (List.contains_iff_mem.mp ht)) 30 s completed C h Q fit


private def state0 : State := ⟨33777151,[127,2143,499711,1048573,33777151],0,22289065415946901356736910697464618736123843526006847569920,11149628547953552803124472403388537415574601216557768139635⟩

private def state1 : State := ⟨127926013,[37,127,1048573,122271007,127926013],0,660206917439391932225761610630009597441900099610697988855867244649025372160,330254397928898010031234073649709912004594270148947186889823755483439650745⟩

private def state2 : State := ⟨127926013,[37,127,1783,2143,1048573,127926013],0,5399537701033690114223656442171553844079702848370220263955517931520,2701003337029014654563481869824707602224902508155078716983362666535⟩

private def state3 : State := ⟨63963007,[37,127,1783,2143,1048573,63963007],0,42208285337755385032348904751863478245165231587456639303680,21113792837653860552689013061203647472581690700820002238195⟩

private def state4 : State := ⟨499711,[37,127,1783,2143,499711],0,1200327698955358867182716083511576494080,600440010176178136083146546346512281135⟩

private def state5 : State := ⟨524287,[37,61,127,1783,2143,524287],0,1259360208740048647535964415487555665920,629969905836049049215695978964589301295⟩

private def state6 : State := ⟨2143,[37,61,127,1783,2143],0,2402038972358796401092461424803840,1201574530430945358583554387128785⟩

private def state7 : State := ⟨16381,[67,127,1783,4513,16381],0,678693497647954749627731744928363718901760,339524573877140709958843395311708451871885⟩

private def state8 : State := ⟨8191,[61,127,1783,4957,8191],0,45504226292365039022295589231483944960,22765877145922861690717069754318991565⟩

private def state9 : State := ⟨16381,[61,67,1783,9397,16381],0,1413017609857217265618392321408232660664320,706960430029579271323565562983408890370065⟩

private def state10 : State := ⟨8191,[37,61,67,127,1783,8191],0,9177939954087341472830897384325120,4592672411927145791954220244970545⟩

private def state11 : State := ⟨1783,[37,61,67,127,1783],0,1120353998301677425882677903360,560697401041038431443562476495⟩

private def state12 : State := ⟨249727,[223,2143,75181,131071,249727],0,243137241283436614720874868548124209776136525268910080,121624405440360424912455794285217617968522608332984515⟩

private def state13 : State := ⟨955777,[1951,75181,131071,524287,955777],0,487877953107506083613656299895146280747781045676743369687040,244051170482876523895974046166600214820957379805178257391555⟩

private def state14 : State := ⟨524287,[223,1951,2143,75181,131071,524287],0,510451122653488659096208847551571893000028297027911680,255343213409484141066351299692920225974215093902843715⟩

private def state15 : State := ⟨37591,[223,1951,2143,37591],0,98800796268764562025146841305018531840,49424299117420796560447325113715627695⟩

private def state16 : State := ⟨15607,[67,223,8191,9397,15607],0,1473034343319763375845723605099681666826240,737021322454001581535013598597567604499835⟩

private def state17 : State := ⟨8191,[37,67,127,223,1951,8191],0,10042230263665073181034703864463360,5025408791738565025295952718977865⟩

private def state18 : State := ⟨1951,[37,67,127,223,1951],0,1225858186482552878544275374080,613528115216526068281766905015⟩

private def state19 : State := ⟨2143,[37,61,127,223,2143],0,1346434401546410538728958197760,673906074274226224668286251895⟩

private def state20 : State := ⟨223,[37,61,67,127,223],0,628001120124258646795223040,314468536758854981179788265⟩

private def state21 : State := ⟨127,[7,37,61,67,127],0,2803576429126154673192960,1410172810577825027712055⟩

private def state22 : State := ⟨262111,[17,73,127,223,15583,262111],0,11159862271005778758320835149526373194792960,5582483684358357009259250349300326397327235⟩

private def state23 : State := ⟨1048573,[17,73,127,223,15583,1048447,1048573],0,24540749854844100973905861979310846894631725540919214080,12275988035331368698793222576330025456604848937071226345⟩

private def state24 : State := ⟨1114111,[73,127,223,15583,524287,1048447,1114111],0,26074596454117755183935714314386935262052979575923671040,13043262897319563361235904412699565019777816951351370915⟩

private def state25 : State := ⟨17825791,[127,524287,1994623,2096893,8334847,17825791],0,14543628748221797943915132870196796141920819870934499004269222782663204536320,7275139420640444142559435061069987924180104111420143272066415148620252678295⟩

private def state26 : State := ⟨17825791,[73,127,223,1994623,2096893,16777183,17825791],0,29274815273968616694135977590441933084262089531269717425253770214133790146560,14644101494676352017139334458831381453283993291820249797228075704613915131255⟩

private def state27 : State := ⟨2096893,[17,73,127,223,524287,1994623,2096893],0,97887280039933178564889288899905334909069693957565094318571520,48966028184455756903643224012633273042397462744183618482973335⟩

private def state28 : State := ⟨1994623,[17,73,127,223,524287,1048447,1994623],0,46682035448588807333555863529537179709164933448026030080,23351705682863053529027577474212214472744895778746754595⟩

private def state29 : State := ⟨2096893,[17,73,127,223,15583,524287,2096893],0,49075555112107935412834343164378516907983506644643348480,24549014116680574175492423386591487735976905281942311145⟩

private def state30 : State := ⟨1048447,[17,73,127,223,15583,524287,1048447],0,23403927481364310934570056075499532598206445649920,11707327992740008276765873788787261789694040316765⟩

private def state31 : State := ⟨1048573,[17,73,127,223,8191,15583,1048573],0,23406740109995060292838425920323036425871121448960,11708734953060449120263802153404059009759052138135⟩

private def state32 : State := ⟨2228221,[73,127,223,8191,524287,1994623,2228221],0,110532552283982018319010502766370391196928744324376582097469440,55291561116126263267074504823314010455276815276446836473446935⟩

private def state33 : State := ⟨1114111,[73,127,223,8191,15583,524287,1114111],0,24869708802074833643571940920662670215454633492480,12440555314021179288257684377655298760717343796445⟩

private def state34 : State := ⟨524287,[17,73,127,223,8191,15583,524287],0,22322449450391732288649562091300219560919040,11166351749530503951812417593628730674696995⟩

private def state35 : State := ⟨1114111,[73,127,223,15583,1048447,1114111],0,49733345897899160735961369160436506771188697006080,24878097105820978512219270004214418857949590494045⟩

private def state36 : State := ⟨15583,[17,73,127,223,8191,15583],0,42576693440230812623309253866768302080,21298166365998973752567615816582769885⟩

private def state37 : State := ⟨524287,[17,73,127,16381,217201,524287],0,5096753738617423182040158696129292743554724003840,2549543724287727914531789232894836883027242161465⟩

private def state38 : State := ⟨2228221,[127,223,16381,284407,524287,2228221],0,16567575119506498462799028051309873646227350159115378795479040,8287578412251863264972435418055877879730758376048976968355405⟩

private def state39 : State := ⟨524287,[17,127,223,16381,284407,524287],0,6673776195857791789935992552779163592457306767360,3338419629713950824297505906326038431642252390255⟩

private def state40 : State := ⟨16381,[17,73,127,223,487,16381],0,44756891166443863731715361707225251840,22388838044114046656023237803468032695⟩

private def state41 : State := ⟨9126804991,[8191,18541,131071,217201,16777183,9126804991],0,2063858437022231037120884864328365028049444576671205343443531164701401420922880,1032401065581812671459929124161087420564235002221442096750189524752208782529545⟩

private def state42 : State := ⟨17825791,[8191,18541,131071,217201,16777183,17825791],0,226131536592628343638536334833126784971790112360845470274679356784640,113117467350279739472076677370643671788761570814791839431577214549495⟩

private def state43 : State := ⟨536866807,[217201,16777183,35647231,303775741,536866807],0,751722289643933779599055618150068243640476850809437988187858512417024047201353867746657094375267368960,376033006966348328841932340549421361317079311508814378419603266710488855421847105162654326934422269965⟩

private def state44 : State := ⟨151887871,[217201,16777183,35647231,67108351,151887871],0,4609329799403838172154516166325734583374241893270318305585339260903958483429606031360,2305718717379798571023863346306641120537398346823468003241556664953833647802870952695⟩

private def state45 : State := ⟨35647231,[18541,131071,217201,16777183,35647231],0,452207865290580752622864042631382201099592971276290343510717434429440,226207324475552293167856358685222304409502328326285375899018543490295⟩

private def state46 : State := ⟨524287,[17,8191,18541,131071,217201,524287],0,756124362908823228591630419609240974581588518900858880,378235093251821703173703568346644263477888008719899415⟩

private def state47 : State := ⟨67108351,[18541,1048447,1114111,6950431,67108351],0,785755508228449402782280692532839630411466458528097991231587711265160560640,393057401608004427552059205607490758107356381860117350994120600060600123465⟩

private def state48 : State := ⟨1114111,[18541,131071,217201,1048447,1114111],0,1684608786591438529787180176629247647800999303862206343413760,842689679656895360499122160924510447416281670558171861244265⟩

private def state49 : State := ⟨4194271,[17,18541,217201,2096893,4194271],0,13298518989275252961513106867934221315902231764785588776188132720640,6652302207302453892537385320024224668463023259169831802139694719845⟩

private def state50 : State := ⟨2096893,[17,18541,131071,217201,2096893],0,3170638191627832663573823268480017823331970784151716621189120,1586044918724244068286809631524578328024827975867518289147195⟩

private def state51 : State := ⟨2373247,[17,131071,217201,1048447,2373247],0,3588503160867631178858468250790772132109182915086071669719040,1795073160732357856280442587002203232711415851568802116828905⟩

private def state52 : State := ⟨2228221,[8191,18541,131071,217201,2228221],0,3580227497860025813125162323290402053586289707119907847536640,1790933486093972358227659081038310561861834275125781525278395⟩

private def state53 : State := ⟨2373247,[8191,131071,217201,1114111,2373247],0,3813250093052357682918338133913182839443087302271904262389760,1907498189395065218955712755196601874772256705209867256220265⟩

private def state54 : State := ⟨217201,[17,8191,18541,131071,217201],0,1442192769830366570647488440721971463359047925760,721427564009448456997223979130980290333134349545⟩

private def state55 : State := ⟨1114111,[223,487,18541,131071,524221,1114111],0,1016460469199796835390667634912359762370437952999113191587840,508462625092570919699858137580879762321468865320595455177845⟩

private def state56 : State := ⟨607551103,[17,223,487,524221,33554167,607551103],0,878746445422796543037360719143168711200930201437338186765696292734844244248156743202242560,439574126127977061600562065846715405507652803569677658258344644661154990709055073825584695⟩

private def state57 : State := ⟨33554167,[17,223,487,524221,4746493,33554167],0,1446374534812460061034405953681171668483924278141609938981686539301958447676784640,723517945992400019724039684356750160500741949224438587281018638297419057947221065⟩

private def state58 : State := ⟨4194271,[17,223,487,524221,2373247,4194271],0,9081578808928307033544263798710149936822021440937700633679411281920,4542866780493599911511587415717985248373263237198372162683273803115⟩

private def state59 : State := ⟨151887871,[223,487,131071,262111,524287,1114111,151887871],0,154407455222887302632825737808888991641374202339530627315146864721920,77239028862830095746057785275978838680702101202231937459798624106265⟩

private def state60 : State := ⟨1114111,[223,487,18541,131071,262111,524287,1114111],0,1016588442445801746651804680026651447466287514644557185679360,508526641095852187868627016807542444786141621553388798634215⟩

private def state61 : State := ⟨33554167,[17,223,487,262111,524287,4746493,33554167],0,1446556634608534286007849019391773202433510405779056185526037580104507614361026560,723609037696920629164145644665794524443798501649177033369139005909795574068903555⟩

private def state62 : State := ⟨4746493,[17,223,487,262111,524287,4194271,4746493],0,43111086366633626141701651472680628005245440917475771878058117254002769920,21565400139330552570837048187362080079168661872880856597308435816922398165⟩

private def state63 : State := ⟨4194271,[17,223,487,262111,524287,2373247,4194271],0,9082722187499578876893482109675189309255513841895886074660184391680,4543438732413711043255946693139983579280252150984075315671683454905⟩

private def state64 : State := ⟨524287,[17,223,487,18541,131071,262111,524287],0,912465212156230025932585485145704783241081250937569280,456441630228812199025615057034301290253970763733047065⟩

private def state65 : State := ⟨1114111,[223,487,18541,131071,262111,1114111],0,1938988575831988805106744155934622664387297658242334720,969939443655578314679988282767916131405397466565809945⟩

private def state66 : State := ⟨262111,[17,223,487,18541,131071,262111],0,1740389274895153095116778345385942045671617986560,870594979903778272254728911901880630749896075495⟩

private def state67 : State := ⟨2373247,[223,487,131071,1048573,2096893,2228221,2373247],0,47280526341304916729364741047884179779671988235929511312849927107856389134863921315840,23651086049917639379830654910924064377279010028345177731547008420473096873991698258365⟩

private def state68 : State := ⟨2096893,[223,487,18541,131071,1048573,1114111,2096893],0,8940889370338782198791325151526388323985512302882107688613694346509680640,4472495215855362220787753600573117270365264558645122299386873595308104895⟩

private def state69 : State := ⟨1114111,[223,487,18541,131071,1048447,1048573,1114111],0,4263872837796656482774677762217064059502059857523607625666196930560,2132915325605723430231181848846420523300552082841195187063371185515⟩

private def state70 : State := ⟨2096893,[223,487,18541,131071,524287,1114111,2096893],0,8526712821735788030974757290879221041133493966932336381231743631360,4265316020778107218846712246618134617585294069793063810900026603115⟩

private def state71 : State := ⟨1048447,[17,223,487,18541,131071,524287,1048447],0,3649860848624920103730341940582819132964325003750277120,1825771745132815729335316067248005939708386467273872505⟩

private def state72 : State := ⟨1048573,[17,223,487,8191,18541,131071,1048573],0,3650299480266095192941318568021197989341325584561602560,1825991162270626925115261309901638644793529785624610795⟩

private def state73 : State := ⟨524287,[17,223,487,8191,18541,131071,524287],0,3481203501389596912512916177609971246036355645440,1741405855644410951946370266926230834470780561415⟩

private def state74 : State := ⟨131071,[17,223,487,8191,18541,131071],0,6639868738917535614991981845111792079994880,3321474413144729798652971114916507245975545⟩

private def state75 : State := ⟨1048573,[17,18541,217201,524221,1048573],0,831159814520298815129304753178387670744274737513764733622618685440,415770374514706908806415284692583364663666266598658981608460576495⟩

private def state76 : State := ⟨2228221,[18541,217201,524221,524287,2228221],0,1967762873954254681441297616206919413944307467221766247495197219713187840,984331979836533311568614916434729941070095388267707599200810529667029265⟩

private def state77 : State := ⟨1114111,[18541,217201,524221,524287,1114111],0,883108987324537088962095166552937460425535457069253533757048094720,441756890288949485517197314106064856704113006864089154173132076965⟩

private def state78 : State := ⟨524287,[17,18541,217201,262111,524287],0,1512064125143108170262217960698069536815867079667220480,756380728973825166822276598201793490127127311560769015⟩

private def state79 : State := ⟨1048447,[17,18541,217201,524287,1048447],0,6048256500572432681048871842792278147263468318668881920,3025531573075605658210893219112802512459668798424917655⟩

private def state80 : State := ⟨217201,[17,8191,18541,217201],0,11003057631152088704280765081191798884270080,5504097504478095513097664465297283841071895⟩

private def state81 : State := ⟨262111,[17,223,487,18541,262111],0,13278116416131233941015459788405929913876480,6642163254295597594088157654262808941336345⟩

private def state82 : State := ⟨217201,[8191,34543,131071,149503,217201],0,401691067795312340189303660417409267746468900666081280,200941452790140674915990982041766380649298159641404605⟩

private def state83 : State := ⟨131071,[73,223,487,8191,34543,131071],0,12370166417709381419711089464865804423004160,6188106933458734773467967273747959106722035⟩

private def state84 : State := ⟨34543,[73,223,487,8191,34543],0,94376880017924357755364146918226657280,47211869394898450255723747234307811085⟩

private def state85 : State := ⟨8191,[17,73,127,223,487,8191],0,2732077351144174321310912080773120,1366756488866006144681230560006595⟩

private def state86 : State := ⟨15583,[17,127,223,9343,15583],0,48564040955263270648462117691782594560,24293586663109316538913348135066880605⟩

private def state87 : State := ⟨487,[17,73,127,223,487],0,333505536028341591956898447360,166860760452448558745114218045⟩

private def state88 : State := ⟨33554167,[9343,249727,2096893,16777183,17670271,29212543,33554167],0,2080061010671861066081835046791981543729266852873686997773094877339934598876691582892705029268278913012439785144320,1040506069292396057116042162220388398619099070713415549263229697476135531608878717219606363302570251754957019102305⟩

private def state89 : State := ⟨17670271,[9343,228223,249727,2096893,4194271,16777183,17670271],0,2122072509699774932299686845291437148507654427377000258285654156834607371902985829468416804609064960,1061521491861369200679358266408796436093418396951313078815743986410423902580272695319629404304826905⟩

private def state90 : State := ⟨4194271,[127,1087,9343,228223,249727,524287,2096893,4194271],0,7158102567999516762093580806083639568430509981648331057285922615490304316288815595520,3580688484991991444839330352786702700170419349033546534060480859754160819567407390585⟩

private def state91 : State := ⟨1048447,[127,1087,9343,131071,228223,249727,524287,1048447],0,813888381548018413480445370662053927180042954510120966494329502317936640,407130634525915625089519124599968350292042375967159562752160476531630195⟩

private def state92 : State := ⟨249727,[127,1087,8191,9343,131071,228223,249727],0,1480635083292248421734318533142190510144519673669941052047360,740658841385912632077023723978513097269033561543166819968755⟩

private def state93 : State := ⟨141362167,[1951,9343,228223,524221,16777183,67108351,141362167],0,1201226583590520787160998711445382902343373327001532223816650754499148434535671856844037090759430635520,600887923658395610146677961193246208099575849675999991881660057576236948684426195904254963844905420705⟩

private def state94 : State := ⟨67108351,[1951,9343,228223,524221,16777183,17670271,67108351],0,8497511042632854832567357848143520990307486844723067799983449281134033219805116860149153136640,4250698305002608018499588798700618448354543473261838097612496684323160868667400917136867064615⟩

private def state95 : State := ⟨29212543,[127,1087,1951,9343,131071,524221,16777183,29212543],0,209334740612250715756424540840214292942855881441537499909051797643408061890871049584640,104715234353971013042617607821491057152286343707370629595921800706879622499206290115545⟩

private def state96 : State := ⟨16777183,[127,1087,1951,9343,131071,228223,524221,16777183],0,7165919565658188337052210887220719049421230874022389145876914987048305751490560,3584598381386071491366486232352009106235165617295646927962478333600728375451815⟩

private def state97 : State := ⟨67108351,[1951,9343,524221,524287,17670271,29212543,67108351],0,14795922559077741988285195781523164152236813578541773513481148647883716083165008365065852682240,7401344255165828604990720627197078350349422811805223539943699530972974591256696788137803945415⟩

private def state98 : State := ⟨524287,[127,1087,1951,9343,131071,228223,524221,524287],0,427122904872366443442010941003014513604978694518841132449695669252259840,213659133442489808412204017346178384430518855119816415423404413816117305⟩

private def state99 : State := ⟨524287,[127,1087,1951,9343,131071,228223,262111,524287],0,814774856591990499143513513364594606111492258086919534948353310720,407574540971250309339389336455766526771187829407475884070658012205⟩

private def state100 : State := ⟨524287,[127,1087,1951,8191,9343,131071,228223,524287],0,3108498872970297045322280221296982229396182769529512326594560,1554969234298638017249903042816846781597063188524998508535155⟩

private def state101 : State := ⟨524287,[127,1087,1783,9343,131071,249727,524221,524287],0,467367800003357785280630031349905393181891998320952916101714105839124480,233790873037304094615154794388861286586716422676533013650861280629285945⟩

private def state102 : State := ⟨249727,[127,1087,1783,8191,9343,131071,249727],0,6487639701750247220863355883439912148347762170805616640,3245329530266067101374636754308343581799527486463532685⟩

private def state103 : State := ⟨524221,[127,1087,1783,1951,9343,131071,524221],0,3569617080811884949482187127330019322970199425492948688568320,1785636124966889397280235389590327220533763183969126774757305⟩

private def state104 : State := ⟨131071,[127,1087,1783,1951,8191,9343,131071],0,25978823767259767510504852813620868097881543802880,12995509217129373681558809236920091066642883975155⟩

private def state105 : State := ⟨228223,[127,1087,1951,8191,9343,228223],0,45234612086937661592998195865904304510276164648960,22627996277291826946665518081632198911295701638515⟩

private def state106 : State := ⟨9343,[127,1087,1783,1951,8191,9343],0,198202695978239193042792150982825226576855040,99148623395940930347359898352191492142753805⟩

private def state107 : State := ⟨16381,[73,127,1087,1783,15607,16381],0,5423640632980110198881094182319053273404759080960,2713064886315092913087203215029158999610462848545⟩

private def state108 : State := ⟨131071,[1087,1783,8191,15607,18541,131071],0,804619377072540426806295114450067229336099409855774720,402494117083760757992786667380659800913906398780126895⟩

private def state109 : State := ⟨524287,[1087,8191,18541,228223,499423,524287],0,366843813950956172748369210879658905757730106933097473738937466880,183505870575880664028395750277137531830623533789536564022105317135⟩

private def state110 : State := ⟨1048573,[1087,15607,18541,228223,1048447,1048573],0,807528338326164679280662943126762299978275357520408473571723573450506240,403949035414718518551515084989336540225900645940013100047456980307876595⟩

private def state111 : State := ⟨524287,[1087,8191,15607,18541,228223,524287],0,734533810852013865469759584801008573392007806859697318789120,367435762021133716365477261313831224894775638666093800289745⟩

private def state112 : State := ⟨228223,[1087,8191,15607,18541,228223],0,1401012059883144122066039247133271357330337156028170240,700829435063493308751651788645972959266156968732953135⟩

private def state113 : State := ⟨499423,[1087,1783,18541,262111,499423],0,803594348560949960715542654291883078456277281902108218490880,401982096247637316467178738174300729717564007495453690851985⟩

private def state114 : State := ⟨262111,[1087,1783,15607,18541,262111],0,1609042313867475252922451973256958172727536686066565120,804893039062352587820702567111047608375192987698711695⟩

private def state115 : State := ⟨499423,[1087,1783,8191,18541,499423],0,3065843412590609970987755823052294738341919797270282240,1533633064799406802717851361348057615733654854223797135⟩

private def state116 : State := ⟨15607,[73,127,1087,1783,8191,15607],0,331073167682829337008979012472167822818017280,165622665668463031138953862098111165350739445⟩

private def state117 : State := ⟨2373247,[1087,1783,1951,16381,131071,1048573,2373247],0,1101849498855380071869308874175403024635735954718186350262960092222586880,551177166128255779872602794461492169929358924514067386790716044470792145⟩

private def state118 : State := ⟨524287,[1087,1783,1951,16381,18541,131071,524287],0,442771919268386307623735241495982954658168194854953617981440,221487696395924259317520499414514402445626601368413487200795⟩

private def state119 : State := ⟨131071,[1087,1783,1951,16381,18541,131071],0,844520414864323249099226458541837605778061284742266880,422455060674638622200284385106848734463426713552717285⟩

private def state120 : State := ⟨228223,[1087,1951,16381,18541,228223],0,1470488183303797219867110132402437940529573506538536960,735585761246561407744012811546721538139227097124015205⟩

private def state121 : State := ⟨16381,[73,127,1087,1783,1951,16381],0,347491070795752831809398653403322224077701120,173836412271102256236765759917290895086208935⟩

private def state122 : State := ⟨1783,[61,73,127,1087,1783],0,1326499133989186072245090637578240,664058201044887172738479493617235⟩

private def state123 : State := ⟨1087,[61,73,127,223,1087],0,743553326227122237805544079360,372438699408237337486528039045⟩

private def state124 : State := ⟨8191,[73,271,487,1777,8191],0,5898555001120272359710259182389166080,2951501444276842964465050031796842755⟩

private def state125 : State := ⟨8191,[73,127,271,487,3583,8191],0,11890000632179446646345089375524618240,5951170329118699123060368184540285645⟩

private def state126 : State := ⟨487,[7,73,127,271,487],0,404971008034414790233376686080,202776977948939728340475125965⟩

private def state127 : State := ⟨216661,[73,541,131071,216661],0,10908221357791724155901621147029014388408320,5456615314502735605220285110325720453789785⟩

private def state128 : State := ⟨853,[73,127,541,853],0,384115001120642428536357786746880,192148049989796844469125416436235⟩

private def state129 : State := ⟨15493,[541,8167,15493],0,58174622545162479200235921196637780705280,29101191363497145726183205535645743368745⟩

private def state130 : State := ⟨2090623,[61,127,69247,131071,2090623],0,1163739207879746351053517692114384725489830660891234795520,582136070413025801932402196802549338397167791889227994095⟩

private def state131 : State := ⟨2215903,[61,127,16333,131071,2215903],0,1233475921876703538410012545549574467121690806568532049920,617020412019017830368945441192103734916481499318966633295⟩

private def state132 : State := ⟨69247,[61,127,16333,69247],0,4246878227935268952410787667362762540806307840,2124428764578797038836879284067696204757583215⟩

private def state133 : State := ⟨131071,[61,127,541,16333,131071],0,8038453429585425891439272775193103219566837760,4021127306628554402030248308837018343809568495⟩

private def state134 : State := ⟨8167,[61,127,541,8167],0,3754654869314733393586931792735109120,1878344501613447732923462566039226965⟩

private def state135 : State := ⟨524287,[1021,8191,15493,69247,524287],0,2118287683402810859371906643839058448240921469255680,1059632308309883684879837221085743608328742136309265⟩

private def state136 : State := ⟨69247,[1021,8191,15493,69247],0,4040313116841909140342534339597813507539599360,2021092089466043760153956174930417134753946095⟩

private def state137 : State := ⟨1048573,[541,15493,130687,131071,1048447,1048573],0,576062128595114589294632990578907066253752169940461190211526218219520,288163109551080805194250416527023470174121885795683878930929319871565⟩

private def state138 : State := ⟨1048447,[541,15493,130687,131071,524287,1048447],0,549376704548381506021161110783699639943153434989291352075796480,274814542765339947904676561886510019020251223134377748550581905⟩

private def state139 : State := ⟨131071,[541,8191,15493,130687,131071],0,999432405154468524685174068095969813148789658091520,499947200184513700879852691061781288530138687600145⟩

private def state140 : State := ⟨131071,[541,1021,8191,15493,131071],0,7647468820048271644567015090107506528134103040,3825531232521319648318904642862574613619860335⟩

private def state141 : State := ⟨15493,[541,1021,8191,15493],0,58345556793581174046074028702602436280320,29186709741447914857740496699213209738385⟩

private def state142 : State := ⟨33548287,[127,1021,138493,524287,15990781,33548287],0,1330451649750539438863817331163324106195348744253202657327894450685570942238720,665529998719192933771124038901206713513732652944815876750702809144208761688305⟩

private def state143 : State := ⟨33548287,[127,1021,138493,7995391,16777183,33548287],0,1395881210247776141596765830921591113009664307005431227270750957128347434352640,698259739815188855515251451217089643929740875791536690143651295557513031105115⟩

private def state144 : State := ⟨7995391,[127,1021,16381,138493,524287,7995391],0,2480041973500536447902248259025452853658874552070468358027345920,1240588099668418027010782556990800533939592667873197263417496315⟩

private def state145 : State := ⟨524287,[61,127,1021,16381,138493,524287],0,310183912621236888435519891835879073053438099354036469760,155162905687591517039101972247611221757584171665050184965⟩

private def state146 : State := ⟨69247,[61,127,1021,16381,69247],0,4271873594946699079456008619548946745870254080,2136933422677548753313235403184351841761078615⟩

private def state147 : State := ⟨124561,[127,541,16381,124561],0,7684165878202269101420970218176061468332523520,3843900299827258224348345994137595127032242745⟩

private def state148 : State := ⟨131071,[61,127,541,16381,130687,131071],0,1056712382937943937743160035081204174454851696066560,528602277559060151946870646891050105687226608247465⟩

private def state149 : State := ⟨130687,[61,127,541,16381,130687],0,8062075675490905286736755638742097278250516480,4032946094552266725262419962394809726691843415⟩

private def state150 : State := ⟨131071,[61,127,541,1021,16381,131071],0,8085764438494306575532260307612054469077893120,4044796173751483712587102365889875088472660695⟩

private def state151 : State := ⟨131071,[127,8191,31231,69247,130687,131071],0,139507291095960463919166354882539273314625282506626170880,69787151669633351788949655459526100787781802709121640605⟩

private def state152 : State := ⟨69247,[127,1021,8191,31231,69247],0,8144253211901801101792825125488505967953838080,4074144907126703199726857632430895083941166365⟩

private def state153 : State := ⟨31231,[127,541,1021,8191,31231],0,117609941253202996502322451558001761320960,58834966238634210864396401756478910045795⟩

private def state154 : State := ⟨8191,[61,127,541,1021,8191],0,3765687155904296763009812101626593280,1883864309136249587409830032867308445⟩

private def state155 : State := ⟨9343,[541,1777,1951,9343],0,14586389198395293511518507175650609070080,7296557282066448473883651257998825703695⟩

private def state156 : State := ⟨131071,[73,1777,15607,69247,131071],0,221146151023056720175224200670483895147583357583360,110626367897571748412547084898140725780683830630535⟩

private def state157 : State := ⟨1777,[61,73,541,1777],0,799714838398714564329794080604160,400289665688005853014813440805615⟩

private def state158 : State := ⟨127860223,[127,8191,524287,2526967,58701823,127860223],0,7941255309786353579994314866780750034860434896217406813500727603050558167848058880,3972443220531214594100732738711019232685895894776472888151768557125701880465583895⟩

private def state159 : State := ⟨524287,[73,127,4327,8191,28663,249727,524287],0,418699420194677018201698499042566878016267031234440499036160,209445523139070702789534721555772906244477213707845305495265⟩

private def state160 : State := ⟨249727,[73,127,4327,8191,28663,249727],0,798605766667703663257023809514173275024923384159928320,399486394167833081479294206333120802622375175634424095⟩

private def state161 : State := ⟨2147483647,[127,1951,524221,5053933,58701823,2147483647],0,707421280579841089633537916346243711641197255303757052870775501361816295818993323569315840,353872373585984539835228354125833727971910762114891072155711570137952977927011495623749185⟩

private def state162 : State := ⟨58701823,[127,1951,524221,5053933,58701823],0,329418704183698207900644241062106430363467547718322394821222639345478404229038080,164784665103428626870111087800909213615963224196273040190331922065599309277073855⟩

private def state163 : State := ⟨524221,[73,127,1951,4327,28663,524221],0,439407383360520796448428200800115207415905321515925802844160,219804284959734778921292613650025525102548866718934811652035⟩

private def state164 : State := ⟨2147483647,[127,1951,262111,524287,5053933,58701823,2147483647],0,707510345526596986013155356099781052853447635903674736534355952359847435060620064834191360,353916926506712009699329801933861840210920924070058039543058274988825233896427415166673195⟩

private def state165 : State := ⟨58701823,[127,1951,262111,524287,5053933,58701823],0,329460178281458553864227308006855218137357214420882396648803703654486422920888320,164805411673857561020733491962121488607042661252012802658170032150575549363625685⟩

private def state166 : State := ⟨3995647,[73,127,4327,28663,262111,524287,3995647],0,1755938278817074921518137551696724632489596545454746689333855518720,878370905727457787184925660239450064321492554204878955082054802815⟩

private def state167 : State := ⟨524287,[73,127,1951,4327,28663,262111,524287],0,439462705127447393143274270330300525093701083142145326448640,219831958560768202792920811132577543592187336420078889622145⟩

private def state168 : State := ⟨1048573,[73,127,1951,4327,28663,1048447,1048573],0,1843236666265232091271262698949298171198410078218767574142224957440,922042063443840422975205804922429820674030631012023901815020766045⟩

private def state169 : State := ⟨1048447,[73,127,1951,4327,28663,524287,1048447],0,1757850820509789572573097081321202100374804332568581305794560,879330350336924966573815847749684400298339391737174142205665⟩

private def state170 : State := ⟨524287,[73,127,1951,4327,8191,28663,524287],0,1676621845346445004972203753854461165813473183761694720,838697950718467377534406458075309863348685619527905695⟩

private def state171 : State := ⟨28663,[73,127,1951,4327,8191,28663],0,3197902384465112695640952594479486781718202941440,1599692440816704166867396021788276007890116709985⟩

private def state172 : State := ⟨131071,[1951,3583,4327,8191,74167,131071],0,1084563293902239159998416201645597925499351792258908160,542540513709039491959150225147308923715085081679064415⟩

private def state173 : State := ⟨149503,[127,1951,3583,4327,8191,131071,149503],0,2186206324716324605981059430088764322266409911954964480,1093632402834718016993660740089232758803461983985669735⟩

private def state174 : State := ⟨8191,[73,127,1951,3583,4327,8191],0,111565112491805494545107193499842547506216960,55810363214482230292272128590457244806549095⟩

private def state175 : State := ⟨9343,[127,1951,3583,4327,9343],0,127253956435965642215512892585757905749278720,63659653706862102016933035944407525116296935⟩

private def state176 : State := ⟨2373247,[4327,28663,131071,499423,2373247],0,17550987255568563022389744493361922134914311464495673398132839683194880,8779509305346482794181707172271644766513880149810480369330003518948395⟩

private def state177 : State := ⟨2373247,[4327,15607,28663,131071,524287,2373247],0,18424769346782555043175086421428957023030440125219267825655695865282560,9216601148069254769430211880968204947912416292609045481275230726135755⟩

private def state178 : State := ⟨131071,[4327,15607,18541,28663,131071],0,14807748125552561324111735476011800865512129389093390909440,7407280038197294336046770476431518790625270268215056766795⟩

private def state179 : State := ⟨15607,[73,127,3583,4327,15607],0,212562045382336445173343881365422666195927040,106340170759177654519776719681512174300550815⟩

private def state180 : State := ⟨524287,[127,541,9343,16381,28663,499423,524287],0,462236551843197884914452590610246542921985843299120357063688600944640,231224269094980327494627010732016370935983111414320786729808745199955⟩

private def state181 : State := ⟨69247,[127,3583,9343,15607,16381,69247],0,4264767874416627242144746527333147066375464253148668887040,2133413831388700372789685218288879770132166606955626346395⟩

private def state182 : State := ⟨16381,[127,541,3583,9343,15607,16381],0,61586874341737338871082869214029965722843464838676480,30808754623141802140015960522316920157294418631213285⟩

private def state183 : State := ⟨28663,[127,541,8191,9343,15607,28663],0,107760112692684597814718554703391218256597794905128960,53908267734760605258487117785920876776053349687227055⟩

private def state184 : State := ⟨16381,[127,541,1951,3583,9343,16381],0,3945853045985221608859743030114682580910011842560,1974034383490856803999228584757924018536196490755⟩

private def state185 : State := ⟨28663,[73,127,541,15607,16381,28663],0,188926173601408292101960548282422403411770663113850880,94516893263738999758030341052249800114366897273516685⟩

private def state186 : State := ⟨16381,[73,127,541,3583,15607,16381],0,6591061038285246026442944051159028865886500945920,3297522703964658261801986569872302275210790819995⟩

private def state187 : State := ⟨8191,[73,127,541,1951,3583,8191],0,25777521370565040329276153766137372344320,12898165753289168082336983727861623481985⟩

private def state188 : State := ⟨3583,[73,127,541,1951,3583],0,3146670089180302774569842989030440960,1574675345292292526228419451576318335⟩

private def state189 : State := ⟨9343,[7,127,1951,4327,8191,9343],0,290866186139350039349743754481732355998351360,145530623363915009104297654875981590350987495⟩

private def state190 : State := ⟨4327,[7,73,127,1951,4327],0,3799885085371749555897957716663992320,1901652307864847826120672890586304615⟩

private def state191 : State := ⟨7573,[73,127,1951,7573],0,6649798899400561722821426004161986560,3328221152637044739360262491428260885⟩

private def state192 : State := ⟨8191,[7,73,127,541,1951,8191],0,7192388775269263484731069689212436480,3599822984451344706206247202863975295⟩

private def state193 : State := ⟨8191,[61,73,127,3583,4327,8191],0,57154258448670847615321308145411141140480,28606029325721286669539789128886337676345⟩

private def state194 : State := ⟨3583,[61,73,127,541,3583],0,1612023611260401011562419564052480,807111914552687096990476397527585⟩

private def state195 : State := ⟨541,[7,61,73,127,541],0,449783373677567246529692958720,225261488850875550374121238495⟩

private def state196 : State := ⟨127,[7,17,61,73,127],0,3050950819931403614945280,1536456942868376522731045⟩

private def state197 : State := ⟨73,[7,17,61,73],0,23835553280714090741760,12098086164317925375835⟩

private def state198 : State := ⟨61,[7,17,37,61],0,322102071361001226240,165727207730382539395⟩

private def state199 : State := ⟨127,[7,31,67,73,127],0,3346204125086055577681920,1687583855281659459393115⟩

private def state200 : State := ⟨37,[7,17,31,37],0,5195194699370987520,2716839470989877695⟩

private def state201 : State := ⟨61,[7,17,19,61],0,8476370298973716480,4479113722442771335⟩

private def state202 : State := ⟨19,[7,17,19],0,4272364061982720,2368648187436685⟩

private def state203 : State := ⟨31,[5,7,17,31],0,6835782499172352,3864636516344065⟩

private def state204 : State := ⟨61,[37,41,47,61],0,36075431992432137338880,18785666429202773730245⟩

private def state205 : State := ⟨61,[37,41,61],1,751571499842336194560,399695030408569653835⟩

private def state206 : State := ⟨41,[31,37,41],1,12122120965198970880,6552377547681469735⟩

private def state207 : State := ⟨73,[7,47,61,73],1,63561475415237575311360,33447649983702499568485⟩

private def state208 : State := ⟨47,[7,31,37,47],1,13853852531655966720,7511262066854367745⟩

private def state209 : State := ⟨61,[7,37,61],2,17894559520055623680,9748659278257796435⟩

private def state210 : State := ⟨37,[7,31,37],2,288621927742832640,159814086528816335⟩

private def state211 : State := ⟨41,[19,31,41],1,319003183294709760,177091285072472155⟩

private def state212 : State := ⟨47,[7,19,31,47],1,364575066622525440,203007082887955885⟩

private def state213 : State := ⟨19,[7,19],2,237353558999040,139332246319805⟩

private def state214 : State := ⟨31,[5,7,31],2,379765694398464,227331559784945⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 60000000 in
theorem checkedInitial : impossible initial := by
  let Q := impossible
  have c0 : Q state0 := rp [] ⟨⟩ state0 (by decide +kernel)
  have c1 : Q state1 := rp [] ⟨⟩ state1 (by decide +kernel)
  have c2 : Q state2 := rp [] ⟨⟩ state2 (by decide +kernel)
  have c3 : Q state3 := rp [state1,state2] ⟨c1,c2,⟨⟩⟩ state3 (by decide +kernel)
  have c4 : Q state4 := rp [state0,state3] ⟨c0,c3,⟨⟩⟩ state4 (by decide +kernel)
  have c5 : Q state5 := rp [] ⟨⟩ state5 (by decide +kernel)
  have c6 : Q state6 := rp [state4,state5] ⟨c4,c5,⟨⟩⟩ state6 (by decide +kernel)
  have c7 : Q state7 := rp [] ⟨⟩ state7 (by decide +kernel)
  have c8 : Q state8 := rp [] ⟨⟩ state8 (by decide +kernel)
  have c9 : Q state9 := rp [] ⟨⟩ state9 (by decide +kernel)
  have c10 : Q state10 := rp [state9] ⟨c9,⟨⟩⟩ state10 (by decide +kernel)
  have c11 : Q state11 := rp [state6,state7,state8,state10] ⟨c6,c7,c8,c10,⟨⟩⟩ state11 (by decide +kernel)
  have c12 : Q state12 := rp [] ⟨⟩ state12 (by decide +kernel)
  have c13 : Q state13 := rp [] ⟨⟩ state13 (by decide +kernel)
  have c14 : Q state14 := rp [state13] ⟨c13,⟨⟩⟩ state14 (by decide +kernel)
  have c15 : Q state15 := rp [state12,state14] ⟨c12,c14,⟨⟩⟩ state15 (by decide +kernel)
  have c16 : Q state16 := rp [] ⟨⟩ state16 (by decide +kernel)
  have c17 : Q state17 := rp [state16] ⟨c16,⟨⟩⟩ state17 (by decide +kernel)
  have c18 : Q state18 := rp [state15,state17] ⟨c15,c17,⟨⟩⟩ state18 (by decide +kernel)
  have c19 : Q state19 := rp [] ⟨⟩ state19 (by decide +kernel)
  have c20 : Q state20 := rp [state11,state18,state19] ⟨c11,c18,c19,⟨⟩⟩ state20 (by decide +kernel)
  have c21 : Q state21 := rp [state20] ⟨c20,⟨⟩⟩ state21 (by decide +kernel)
  have c22 : Q state22 := rp [] ⟨⟩ state22 (by decide +kernel)
  have c23 : Q state23 := rp [] ⟨⟩ state23 (by decide +kernel)
  have c24 : Q state24 := rp [] ⟨⟩ state24 (by decide +kernel)
  have c25 : Q state25 := rp [] ⟨⟩ state25 (by decide +kernel)
  have c26 : Q state26 := rp [] ⟨⟩ state26 (by decide +kernel)
  have c27 : Q state27 := rp [state25,state26] ⟨c25,c26,⟨⟩⟩ state27 (by decide +kernel)
  have c28 : Q state28 := rp [state27] ⟨c27,⟨⟩⟩ state28 (by decide +kernel)
  have c29 : Q state29 := rp [] ⟨⟩ state29 (by decide +kernel)
  have c30 : Q state30 := rp [state23,state24,state28,state29] ⟨c23,c24,c28,c29,⟨⟩⟩ state30 (by decide +kernel)
  have c31 : Q state31 := rp [] ⟨⟩ state31 (by decide +kernel)
  have c32 : Q state32 := rp [] ⟨⟩ state32 (by decide +kernel)
  have c33 : Q state33 := rp [state32] ⟨c32,⟨⟩⟩ state33 (by decide +kernel)
  have c34 : Q state34 := rp [state30,state31,state33] ⟨c30,c31,c33,⟨⟩⟩ state34 (by decide +kernel)
  have c35 : Q state35 := rp [] ⟨⟩ state35 (by decide +kernel)
  have c36 : Q state36 := rp [state22,state34,state35] ⟨c22,c34,c35,⟨⟩⟩ state36 (by decide +kernel)
  have c37 : Q state37 := rp [] ⟨⟩ state37 (by decide +kernel)
  have c38 : Q state38 := rp [] ⟨⟩ state38 (by decide +kernel)
  have c39 : Q state39 := rp [state38] ⟨c38,⟨⟩⟩ state39 (by decide +kernel)
  have c40 : Q state40 := rp [state37,state39] ⟨c37,c39,⟨⟩⟩ state40 (by decide +kernel)
  have c41 : Q state41 := rp [] ⟨⟩ state41 (by decide +kernel)
  have c42 : Q state42 := rp [state41] ⟨c41,⟨⟩⟩ state42 (by decide +kernel)
  have c43 : Q state43 := rp [] ⟨⟩ state43 (by decide +kernel)
  have c44 : Q state44 := rp [state43] ⟨c43,⟨⟩⟩ state44 (by decide +kernel)
  have c45 : Q state45 := rp [state44] ⟨c44,⟨⟩⟩ state45 (by decide +kernel)
  have c46 : Q state46 := rp [state42,state45] ⟨c42,c45,⟨⟩⟩ state46 (by decide +kernel)
  have c47 : Q state47 := rp [] ⟨⟩ state47 (by decide +kernel)
  have c48 : Q state48 := rp [state47] ⟨c47,⟨⟩⟩ state48 (by decide +kernel)
  have c49 : Q state49 := rp [] ⟨⟩ state49 (by decide +kernel)
  have c50 : Q state50 := rp [state49] ⟨c49,⟨⟩⟩ state50 (by decide +kernel)
  have c51 : Q state51 := rp [] ⟨⟩ state51 (by decide +kernel)
  have c52 : Q state52 := rp [] ⟨⟩ state52 (by decide +kernel)
  have c53 : Q state53 := rp [] ⟨⟩ state53 (by decide +kernel)
  have c54 : Q state54 := rp [state46,state48,state50,state51,state52,state53] ⟨c46,c48,c50,c51,c52,c53,⟨⟩⟩ state54 (by decide +kernel)
  have c55 : Q state55 := rp [] ⟨⟩ state55 (by decide +kernel)
  have c56 : Q state56 := rp [] ⟨⟩ state56 (by decide +kernel)
  have c57 : Q state57 := rp [state56] ⟨c56,⟨⟩⟩ state57 (by decide +kernel)
  have c58 : Q state58 := rp [state57] ⟨c57,⟨⟩⟩ state58 (by decide +kernel)
  have c59 : Q state59 := rp [] ⟨⟩ state59 (by decide +kernel)
  have c60 : Q state60 := rp [state59] ⟨c59,⟨⟩⟩ state60 (by decide +kernel)
  have c61 : Q state61 := rp [] ⟨⟩ state61 (by decide +kernel)
  have c62 : Q state62 := rp [state61] ⟨c61,⟨⟩⟩ state62 (by decide +kernel)
  have c63 : Q state63 := rp [state62] ⟨c62,⟨⟩⟩ state63 (by decide +kernel)
  have c64 : Q state64 := rp [state60,state63] ⟨c60,c63,⟨⟩⟩ state64 (by decide +kernel)
  have c65 : Q state65 := rp [] ⟨⟩ state65 (by decide +kernel)
  have c66 : Q state66 := rp [state55,state58,state64,state65] ⟨c55,c58,c64,c65,⟨⟩⟩ state66 (by decide +kernel)
  have c67 : Q state67 := rp [] ⟨⟩ state67 (by decide +kernel)
  have c68 : Q state68 := rp [state67] ⟨c67,⟨⟩⟩ state68 (by decide +kernel)
  have c69 : Q state69 := rp [state68] ⟨c68,⟨⟩⟩ state69 (by decide +kernel)
  have c70 : Q state70 := rp [] ⟨⟩ state70 (by decide +kernel)
  have c71 : Q state71 := rp [state69,state70] ⟨c69,c70,⟨⟩⟩ state71 (by decide +kernel)
  have c72 : Q state72 := rp [] ⟨⟩ state72 (by decide +kernel)
  have c73 : Q state73 := rp [state71,state72] ⟨c71,c72,⟨⟩⟩ state73 (by decide +kernel)
  have c74 : Q state74 := rp [state54,state66,state73] ⟨c54,c66,c73,⟨⟩⟩ state74 (by decide +kernel)
  have c75 : Q state75 := rp [] ⟨⟩ state75 (by decide +kernel)
  have c76 : Q state76 := rp [] ⟨⟩ state76 (by decide +kernel)
  have c77 : Q state77 := rp [state76] ⟨c76,⟨⟩⟩ state77 (by decide +kernel)
  have c78 : Q state78 := rp [] ⟨⟩ state78 (by decide +kernel)
  have c79 : Q state79 := rp [] ⟨⟩ state79 (by decide +kernel)
  have c80 : Q state80 := rp [state75,state77,state78,state79] ⟨c75,c77,c78,c79,⟨⟩⟩ state80 (by decide +kernel)
  have c81 : Q state81 := rp [] ⟨⟩ state81 (by decide +kernel)
  have c82 : Q state82 := rp [] ⟨⟩ state82 (by decide +kernel)
  have c83 : Q state83 := rp [state82] ⟨c82,⟨⟩⟩ state83 (by decide +kernel)
  have c84 : Q state84 := rp [state83] ⟨c83,⟨⟩⟩ state84 (by decide +kernel)
  have c85 : Q state85 := rp [state36,state40,state74,state80,state81,state84] ⟨c36,c40,c74,c80,c81,c84,⟨⟩⟩ state85 (by decide +kernel)
  have c86 : Q state86 := rp [] ⟨⟩ state86 (by decide +kernel)
  have c87 : Q state87 := rp [state85,state86] ⟨c85,c86,⟨⟩⟩ state87 (by decide +kernel)
  have c88 : Q state88 := rp [] ⟨⟩ state88 (by decide +kernel)
  have c89 : Q state89 := rp [state88] ⟨c88,⟨⟩⟩ state89 (by decide +kernel)
  have c90 : Q state90 := rp [state89] ⟨c89,⟨⟩⟩ state90 (by decide +kernel)
  have c91 : Q state91 := rp [state90] ⟨c90,⟨⟩⟩ state91 (by decide +kernel)
  have c92 : Q state92 := rp [state91] ⟨c91,⟨⟩⟩ state92 (by decide +kernel)
  have c93 : Q state93 := rp [] ⟨⟩ state93 (by decide +kernel)
  have c94 : Q state94 := rp [state93] ⟨c93,⟨⟩⟩ state94 (by decide +kernel)
  have c95 : Q state95 := rp [] ⟨⟩ state95 (by decide +kernel)
  have c96 : Q state96 := rp [state94,state95] ⟨c94,c95,⟨⟩⟩ state96 (by decide +kernel)
  have c97 : Q state97 := rp [] ⟨⟩ state97 (by decide +kernel)
  have c98 : Q state98 := rp [state96,state97] ⟨c96,c97,⟨⟩⟩ state98 (by decide +kernel)
  have c99 : Q state99 := rp [] ⟨⟩ state99 (by decide +kernel)
  have c100 : Q state100 := rp [] ⟨⟩ state100 (by decide +kernel)
  have c101 : Q state101 := rp [] ⟨⟩ state101 (by decide +kernel)
  have c102 : Q state102 := rp [state101] ⟨c101,⟨⟩⟩ state102 (by decide +kernel)
  have c103 : Q state103 := rp [] ⟨⟩ state103 (by decide +kernel)
  have c104 : Q state104 := rp [state92,state98,state99,state100,state102,state103] ⟨c92,c98,c99,c100,c102,c103,⟨⟩⟩ state104 (by decide +kernel)
  have c105 : Q state105 := rp [] ⟨⟩ state105 (by decide +kernel)
  have c106 : Q state106 := rp [state104,state105] ⟨c104,c105,⟨⟩⟩ state106 (by decide +kernel)
  have c107 : Q state107 := rp [] ⟨⟩ state107 (by decide +kernel)
  have c108 : Q state108 := rp [] ⟨⟩ state108 (by decide +kernel)
  have c109 : Q state109 := rp [] ⟨⟩ state109 (by decide +kernel)
  have c110 : Q state110 := rp [] ⟨⟩ state110 (by decide +kernel)
  have c111 : Q state111 := rp [state110] ⟨c110,⟨⟩⟩ state111 (by decide +kernel)
  have c112 : Q state112 := rp [state109,state111] ⟨c109,c111,⟨⟩⟩ state112 (by decide +kernel)
  have c113 : Q state113 := rp [] ⟨⟩ state113 (by decide +kernel)
  have c114 : Q state114 := rp [state113] ⟨c113,⟨⟩⟩ state114 (by decide +kernel)
  have c115 : Q state115 := rp [] ⟨⟩ state115 (by decide +kernel)
  have c116 : Q state116 := rp [state107,state108,state112,state114,state115] ⟨c107,c108,c112,c114,c115,⟨⟩⟩ state116 (by decide +kernel)
  have c117 : Q state117 := rp [] ⟨⟩ state117 (by decide +kernel)
  have c118 : Q state118 := rp [state117] ⟨c117,⟨⟩⟩ state118 (by decide +kernel)
  have c119 : Q state119 := rp [state118] ⟨c118,⟨⟩⟩ state119 (by decide +kernel)
  have c120 : Q state120 := rp [] ⟨⟩ state120 (by decide +kernel)
  have c121 : Q state121 := rp [state119,state120] ⟨c119,c120,⟨⟩⟩ state121 (by decide +kernel)
  have c122 : Q state122 := rp [state106,state116,state121] ⟨c106,c116,c121,⟨⟩⟩ state122 (by decide +kernel)
  have c123 : Q state123 := rp [state122] ⟨c122,⟨⟩⟩ state123 (by decide +kernel)
  have c124 : Q state124 := rp [] ⟨⟩ state124 (by decide +kernel)
  have c125 : Q state125 := rp [] ⟨⟩ state125 (by decide +kernel)
  have c126 : Q state126 := rp [state124,state125] ⟨c124,c125,⟨⟩⟩ state126 (by decide +kernel)
  have c127 : Q state127 := rp [] ⟨⟩ state127 (by decide +kernel)
  have c128 : Q state128 := rp [state127] ⟨c127,⟨⟩⟩ state128 (by decide +kernel)
  have c129 : Q state129 := rp [] ⟨⟩ state129 (by decide +kernel)
  have c130 : Q state130 := rp [] ⟨⟩ state130 (by decide +kernel)
  have c131 : Q state131 := rp [] ⟨⟩ state131 (by decide +kernel)
  have c132 : Q state132 := rp [state130,state131] ⟨c130,c131,⟨⟩⟩ state132 (by decide +kernel)
  have c133 : Q state133 := rp [] ⟨⟩ state133 (by decide +kernel)
  have c134 : Q state134 := rp [state129,state132,state133] ⟨c129,c132,c133,⟨⟩⟩ state134 (by decide +kernel)
  have c135 : Q state135 := rp [] ⟨⟩ state135 (by decide +kernel)
  have c136 : Q state136 := rp [state135] ⟨c135,⟨⟩⟩ state136 (by decide +kernel)
  have c137 : Q state137 := rp [] ⟨⟩ state137 (by decide +kernel)
  have c138 : Q state138 := rp [state137] ⟨c137,⟨⟩⟩ state138 (by decide +kernel)
  have c139 : Q state139 := rp [state138] ⟨c138,⟨⟩⟩ state139 (by decide +kernel)
  have c140 : Q state140 := rp [] ⟨⟩ state140 (by decide +kernel)
  have c141 : Q state141 := rp [state136,state139,state140] ⟨c136,c139,c140,⟨⟩⟩ state141 (by decide +kernel)
  have c142 : Q state142 := rp [] ⟨⟩ state142 (by decide +kernel)
  have c143 : Q state143 := rp [] ⟨⟩ state143 (by decide +kernel)
  have c144 : Q state144 := rp [state142,state143] ⟨c142,c143,⟨⟩⟩ state144 (by decide +kernel)
  have c145 : Q state145 := rp [state144] ⟨c144,⟨⟩⟩ state145 (by decide +kernel)
  have c146 : Q state146 := rp [state145] ⟨c145,⟨⟩⟩ state146 (by decide +kernel)
  have c147 : Q state147 := rp [] ⟨⟩ state147 (by decide +kernel)
  have c148 : Q state148 := rp [] ⟨⟩ state148 (by decide +kernel)
  have c149 : Q state149 := rp [state148] ⟨c148,⟨⟩⟩ state149 (by decide +kernel)
  have c150 : Q state150 := rp [] ⟨⟩ state150 (by decide +kernel)
  have c151 : Q state151 := rp [] ⟨⟩ state151 (by decide +kernel)
  have c152 : Q state152 := rp [state151] ⟨c151,⟨⟩⟩ state152 (by decide +kernel)
  have c153 : Q state153 := rp [state152] ⟨c152,⟨⟩⟩ state153 (by decide +kernel)
  have c154 : Q state154 := rp [state141,state146,state147,state149,state150,state153] ⟨c141,c146,c147,c149,c150,c153,⟨⟩⟩ state154 (by decide +kernel)
  have c155 : Q state155 := rp [] ⟨⟩ state155 (by decide +kernel)
  have c156 : Q state156 := rp [] ⟨⟩ state156 (by decide +kernel)
  have c157 : Q state157 := rp [state155,state156] ⟨c155,c156,⟨⟩⟩ state157 (by decide +kernel)
  have c158 : Q state158 := rp [] ⟨⟩ state158 (by decide +kernel)
  have c159 : Q state159 := rp [state158] ⟨c158,⟨⟩⟩ state159 (by decide +kernel)
  have c160 : Q state160 := rp [state159] ⟨c159,⟨⟩⟩ state160 (by decide +kernel)
  have c161 : Q state161 := rp [] ⟨⟩ state161 (by decide +kernel)
  have c162 : Q state162 := rp [state161] ⟨c161,⟨⟩⟩ state162 (by decide +kernel)
  have c163 : Q state163 := rp [state162] ⟨c162,⟨⟩⟩ state163 (by decide +kernel)
  have c164 : Q state164 := rp [] ⟨⟩ state164 (by decide +kernel)
  have c165 : Q state165 := rp [state164] ⟨c164,⟨⟩⟩ state165 (by decide +kernel)
  have c166 : Q state166 := rp [] ⟨⟩ state166 (by decide +kernel)
  have c167 : Q state167 := rp [state165,state166] ⟨c165,c166,⟨⟩⟩ state167 (by decide +kernel)
  have c168 : Q state168 := rp [] ⟨⟩ state168 (by decide +kernel)
  have c169 : Q state169 := rp [state168] ⟨c168,⟨⟩⟩ state169 (by decide +kernel)
  have c170 : Q state170 := rp [state169] ⟨c169,⟨⟩⟩ state170 (by decide +kernel)
  have c171 : Q state171 := rp [state160,state163,state167,state170] ⟨c160,c163,c167,c170,⟨⟩⟩ state171 (by decide +kernel)
  have c172 : Q state172 := rp [] ⟨⟩ state172 (by decide +kernel)
  have c173 : Q state173 := rp [] ⟨⟩ state173 (by decide +kernel)
  have c174 : Q state174 := rp [state171,state172,state173] ⟨c171,c172,c173,⟨⟩⟩ state174 (by decide +kernel)
  have c175 : Q state175 := rp [] ⟨⟩ state175 (by decide +kernel)
  have c176 : Q state176 := rp [] ⟨⟩ state176 (by decide +kernel)
  have c177 : Q state177 := rp [] ⟨⟩ state177 (by decide +kernel)
  have c178 : Q state178 := rp [state176,state177] ⟨c176,c177,⟨⟩⟩ state178 (by decide +kernel)
  have c179 : Q state179 := rp [state178] ⟨c178,⟨⟩⟩ state179 (by decide +kernel)
  have c180 : Q state180 := rp [] ⟨⟩ state180 (by decide +kernel)
  have c181 : Q state181 := rp [] ⟨⟩ state181 (by decide +kernel)
  have c182 : Q state182 := rp [state180,state181] ⟨c180,c181,⟨⟩⟩ state182 (by decide +kernel)
  have c183 : Q state183 := rp [] ⟨⟩ state183 (by decide +kernel)
  have c184 : Q state184 := rp [] ⟨⟩ state184 (by decide +kernel)
  have c185 : Q state185 := rp [] ⟨⟩ state185 (by decide +kernel)
  have c186 : Q state186 := rp [state185] ⟨c185,⟨⟩⟩ state186 (by decide +kernel)
  have c187 : Q state187 := rp [state182,state183,state184,state186] ⟨c182,c183,c184,c186,⟨⟩⟩ state187 (by decide +kernel)
  have c188 : Q state188 := rp [state174,state175,state179,state187] ⟨c174,c175,c179,c187,⟨⟩⟩ state188 (by decide +kernel)
  have c189 : Q state189 := rp [] ⟨⟩ state189 (by decide +kernel)
  have c190 : Q state190 := rp [state189] ⟨c189,⟨⟩⟩ state190 (by decide +kernel)
  have c191 : Q state191 := rp [] ⟨⟩ state191 (by decide +kernel)
  have c192 : Q state192 := rp [] ⟨⟩ state192 (by decide +kernel)
  have c193 : Q state193 := rp [] ⟨⟩ state193 (by decide +kernel)
  have c194 : Q state194 := rp [state193] ⟨c193,⟨⟩⟩ state194 (by decide +kernel)
  have c195 : Q state195 := rp [state128,state134,state154,state157,state188,state190,state191,state192,state194] ⟨c128,c134,c154,c157,c188,c190,c191,c192,c194,⟨⟩⟩ state195 (by decide +kernel)
  have c196 : Q state196 := rp [state87,state123,state126,state195] ⟨c87,c123,c126,c195,⟨⟩⟩ state196 (by decide +kernel)
  have c197 : Q state197 := rp [state196] ⟨c196,⟨⟩⟩ state197 (by decide +kernel)
  have c198 : Q state198 := rp [state21,state197] ⟨c21,c197,⟨⟩⟩ state198 (by decide +kernel)
  have c199 : Q state199 := rp [] ⟨⟩ state199 (by decide +kernel)
  have c200 : Q state200 := rp [state198,state199] ⟨c198,c199,⟨⟩⟩ state200 (by decide +kernel)
  have c201 : Q state201 := rp [] ⟨⟩ state201 (by decide +kernel)
  have c202 : Q state202 := rp [state200,state201] ⟨c200,c201,⟨⟩⟩ state202 (by decide +kernel)
  have c203 : Q state203 := rp [] ⟨⟩ state203 (by decide +kernel)
  have c204 : Q state204 := rp [] ⟨⟩ state204 (by decide +kernel)
  have c205 : Q state205 := rp [] ⟨⟩ state205 (by decide +kernel)
  have c206 : Q state206 := rp [state204,state205] ⟨c204,c205,⟨⟩⟩ state206 (by decide +kernel)
  have c207 : Q state207 := rp [] ⟨⟩ state207 (by decide +kernel)
  have c208 : Q state208 := rp [state207] ⟨c207,⟨⟩⟩ state208 (by decide +kernel)
  have c209 : Q state209 := rp [] ⟨⟩ state209 (by decide +kernel)
  have c210 : Q state210 := rp [state206,state208,state209] ⟨c206,c208,c209,⟨⟩⟩ state210 (by decide +kernel)
  have c211 : Q state211 := rp [] ⟨⟩ state211 (by decide +kernel)
  have c212 : Q state212 := rp [] ⟨⟩ state212 (by decide +kernel)
  have c213 : Q state213 := rp [state210,state211,state212] ⟨c210,c211,c212,⟨⟩⟩ state213 (by decide +kernel)
  have c214 : Q state214 := rp [] ⟨⟩ state214 (by decide +kernel)
  intro a P C ha Q fit
  exact rp [state202,state203,state213,state214] ⟨c202,c203,c213,c214,⟨⟩⟩ initial (by decide +kernel) C ha Q fit

end OMA.NoThirteen.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1.H3 := by
  intro a P ha _ _ _ pr fixed ends eqn five seven missing
  have sub : OMA.NoThirteen.Search.core ⊆ P := by
    intro q hq
    simp only [OMA.NoThirteen.Search.core, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|h
    · exact five
    · exact seven
    · exact fixed (by simpa only [Finset.mem_insert, Finset.mem_singleton] using h)
  let C : OMA.NoThirteen.Search.Conditions a P := ⟨pr,sub,ends,eqn,missing⟩
  exact OMA.NoThirteen.Search.checkedInitial C ha OMA.NoThirteen.Search.core
    (OMA.NoThirteen.Search.start C)
