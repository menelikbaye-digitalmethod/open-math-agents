import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-!
Credit: @epowell40. The normalization in the 17 branch follows @Saevarl
and @aroth01. @LeviathOfNoesia identified the starting ledger in this case.
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT4003.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,13,17,23,103,137,547}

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
  closedEnds : ∀ p ∈ P, ¬17 ∣ p+1 ∧ ¬547 ∣ p+1
  balance : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)
  hasThirteen : 13 ∈ P
  no19 : 19∉P
  no47 : 47∉P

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

def aboveDoubles (x K u : ℕ) : List ℕ :=
  if K+1<u then []
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    doubles (K+1) (2^j*u) ((K+1).log2+1-j)

theorem above_complete {x K u e : ℕ} (hu : 0<u) (hlo : x+1<2^e*u) (hhi : 2^e*u≤K+1) :
    2^e*u ∈ aboveDoubles x K u := by
  let j := if x+1<u then 0 else ((x+1)/u).log2+1
  have hj : j≤e := by
    dsimp only [j]
    split
    · omega
    · rename_i h
      have hd : 0<(x+1)/u := Nat.div_pos (by omega) hu
      by_contra! bad
      have bound := (Nat.le_log2 hd.ne').mp (show e≤((x+1)/u).log2 by omega)
      have := (Nat.le_div_iff_mul_le hu).mp bound
      omega
  have el : e≤(K+1).log2 := (Nat.le_log2 (by omega)).mpr ((Nat.le_mul_of_pos_right _ hu).trans hhi)
  have heq : 2^(e-j)*(2^j*u)=2^e*u := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  have block := doubles_complete (by omega : e-j<(K+1).log2+1-j)
    (heq ▸ hhi : 2^(e-j)*(2^j*u)≤K+1)
  have us : u≤K+1 := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hhi
  dsimp only [aboveDoubles]
  rw [if_neg (by omega : ¬K+1<u)]
  rw [←heq]
  exact block


/-- A large factor rules out its whole branch of subset products. -/
def limitedProducts : List ℕ → ℕ → List ℕ
  | [],_ => [1]
  | s::ss,cap =>
    let without := limitedProducts ss cap
    if s=0 ∨ cap<s then without else without ++ (limitedProducts ss (cap/s)).map (s*·)

theorem limited_complete (F : List ℕ) (U : Finset ℕ) (sub : U ⊆ F.toFinset)
    {cap : ℕ} (positive : 0<∏q∈U,q) (limit : (∏q∈U,q)≤cap) :
    (∏ q∈U,q) ∈ limitedProducts F cap := by
  classical
  induction F generalizing U cap with
  | nil =>
    have := Finset.subset_empty.mp (by simpa using sub : U⊆∅)
    simp [this,limitedProducts]
  | cons s tail ih =>
    by_cases mem : s∈U
    · let V := U.erase s
      have sv : V⊆tail.toFinset := by
        intro r hr
        obtain ⟨neq,hin⟩ := Finset.mem_erase.mp hr
        simpa [neq] using sub hin
      have eq : s*(∏r∈V,r) = ∏q∈U,q := by
        rw [mul_comm]; exact Finset.prod_erase_mul U (fun r => r) mem
      have prodPos : 0<s*(∏r∈V,r) := eq ▸ positive
      have posS : 0<s := Nat.pos_of_mul_pos_right prodPos
      have posV : 0<∏r∈V,r := Nat.pos_of_mul_pos_left prodPos
      have fits : s*(∏r∈V,r)≤cap := eq ▸ limit
      have sc : s≤cap := (Nat.le_mul_of_pos_right s posV).trans fits
      have div : (∏r∈V,r)≤cap/s := (Nat.le_div_iff_mul_le posS).mpr (by rwa [mul_comm])
      rw [limitedProducts,if_neg (by omega : ¬(s=0 ∨ cap<s))]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih _ sv posV div,eq⟩
    · have st : U⊆tail.toFinset := by
        intro r hr
        have ne : r≠s := fun e => mem (e ▸ hr)
        simpa [ne] using sub hr
      have keep := ih _ st positive limit
      rw [limitedProducts]
      split
      · exact keep
      · exact List.mem_append_left _ keep


def shifts (F : List ℕ) (b x K : ℕ) : List (ℕ×ℕ) :=
  (limitedProducts F.reverse ((K+1)/2)).flatMap fun d =>
    (List.range (b+1)).flatMap fun v =>
      (aboveDoubles x K (2*3^v*d)).map fun y => (y-1,v)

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

theorem shift_available {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (available : parents p ⊆ F.toFinset) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  have hcost : cost p≤b := (Finset.single_le_sum (f := cost)
    (fun i _ => Nat.zero_le (cost i)) hp).trans S.remaining
  have nz : p+1≠0 := by omega
  let U := parents p
  have sub : U⊆F.toFinset := available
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
  have low := S.cut p hp
  apply List.mem_flatMap.mpr
  have pU : 0 < ∏q∈U,q := Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos)
  have fU : (∏q∈U,q) ≤ (K+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have base : 2*(∏q∈U,q) ≤ u := by
      dsimp only [u]
      have := Nat.one_le_pow (cost p) 3 (by decide)
      nlinarith
    have ue : u≤2^e*u := Nat.le_mul_of_pos_left _ (by positivity)
    rw [eq] at ue
    omega
  refine ⟨_,limited_complete F.reverse U (by simpa using sub) pU fU,List.mem_flatMap.mpr ⟨cost p,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨_,above_complete (by omega : 0<u) (by omega : x+1<2^e*u) (by omega : 2^e*u≤K+1),by
    change (2^e*u-1,cost p) = (p,cost p)
    simp [eq]⟩

theorem shift_complete {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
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
  exact shift_available D S hp sub lim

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
  (decide (547<q) || decide (q∉core ∧ q≠19 ∧ q≠47)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  have n19 : p≠19 := fun h => C.no19 (h ▸ pP)
  have n47 : p≠47 := fun h => C.no47 (h ▸ pP)
  simp [keep,pc,no,n19,n47]

def massCut (s : State) : ℕ :=
  max s.cut (2188*s.num/(4374*s.den-2188*s.num))

theorem mass_prefix {a P Q s p} {C : Conditions a P} (D : Divisors P)
    (H : Fits C Q s) (ha : 64≤a) (hp : p∈P\Q) (least : ∀ r∈P\Q,p≤r) :
    Prefix P Q s.free (massCut s) s.budget := by
  have nxt := can_advance D H hp least
  have good : 2188*(s.num*(p+1)) < 4374*(s.den*p) := by
    by_contra! bad
    exact impossible_above D ha nxt (decide_eq_true bad)
  let X := 2188*s.num
  let Y := 4374*s.den
  have bound : X*(p+1)<Y*p := by simpa only [X,Y,Nat.mul_assoc] using good
  have xy : X<Y := by
    by_contra! bad
    have lo := Nat.mul_le_mul_right p bad
    rw [Nat.mul_succ] at bound
    omega
  have split : Y=(Y-X)+X := (Nat.sub_add_cancel xy.le).symm
  have limit : X<(Y-X)*p := by
    have expanded : X*(p+1)<((Y-X)+X)*p := by rwa [←split]
    simp only [Nat.add_mul,Nat.mul_succ] at expanded
    omega
  have low : X/(Y-X)<p := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt xy)).mpr
    (by simpa only [Nat.mul_comm] using limit)
  exact {H.pref with cut := fun r hr => (max_lt (H.pref.cut r hr) (low.trans_le (least r hr)))}

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget (massCut s) k).filter (fun z => keep factor s z.1)).map (advance s)

def impossible (s : State) : Prop :=
  ∀ {a P}, ∀ C : Conditions a P, 64≤a → ∀ Q, ¬ Fits C Q s

theorem branch_sound {s : State} {k : ℕ} (factor : ℕ → ℕ) (valid : adequate s k=true)
    (next : ∀ t ∈ branches factor s k, impossible t) : impossible s := by
  intro a P C ha Q fit
  obtain ⟨p,hp,least,lim⟩ := least_below (divisors C) ha fit valid
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance (divisors C) fit hp least)
  apply List.mem_map.mpr
  refine ⟨(p,cost p),List.mem_filter.mpr ⟨?_,keep_prime (divisors C) fit hp factor⟩,rfl⟩
  exact shift_complete (divisors C) (mass_prefix (divisors C) fit ha hp least) hp least lim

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

def initial : State := ⟨3,[5,103],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 13 103 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersT4003.Search

namespace OMA.SuppliersT4003.Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime)

/-- Each unknown prime follows an unknown factor of its successor if one exists. -/
def inner (T : Finset ℕ) (p : ℕ) : ℕ :=
  if h : (parents p ∩ T).Nonempty then (parents p ∩ T).min' h else 1

theorem inner_mem {T : Finset ℕ} {p : ℕ} (h : inner T p ≠ 1) :
    inner T p ∈ parents p ∩ T := by
  by_cases ne : (parents p ∩ T).Nonempty
  · simpa [inner,ne] using Finset.min'_mem (parents p ∩ T) ne
  · simp [inner,ne] at h

theorem inner_empty {T : Finset ℕ} {p : ℕ} (h : inner T p = 1) :
    ∀ q ∈ parents p, q ∉ T := by
  intro q hp hT
  have ne : (parents p ∩ T).Nonempty := ⟨q,Finset.mem_inter.mpr ⟨hp,hT⟩⟩
  have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.min'_mem _ ne)).1).2
  simp only [inner,dif_pos ne] at h
  omega

theorem parent_divides {p q : ℕ} (hm : q∈parents p) : q.Prime ∧ 3<q ∧ q∣p+1 := by
  obtain ⟨hf,gt⟩ := Finset.mem_filter.mp hm
  exact ⟨Nat.prime_of_mem_primeFactors hf,gt,Nat.dvd_of_mem_primeFactors hf⟩

theorem root_available {P Q F x b} (D : Divisors P) (S : Prefix P Q F x b)
    {p : ℕ} (hp : p ∈ P\Q) (root : inner (P\Q) p=1) : parents p ⊆ F.toFinset := by
  intro q hq
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  have inP := D.step q pr gt p (Finset.mem_sdiff.mp hp).1 dv
  have inQ : q ∈ Q := by
    by_contra miss
    exact inner_empty root q hq (Finset.mem_sdiff.mpr ⟨inP,miss⟩)
  exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)

/-- No known prime can be charged by two different roots. -/
theorem total_parent_prices {P R F : Finset ℕ} (D : Divisors P) (Rsub : R ⊆ P)
    (avail : ∀ p ∈ R, parents p ⊆ F) (price : ℕ → ℚ) (pos : ∀ q, 0≤price q) :
    (∑ p ∈ R, ∑ q ∈ parents p, price q) ≤ ∑ q ∈ F, price q := by
  classical
  have expand (p : ℕ) (hp : p∈R) :
      (∑ q ∈ parents p, price q) = ∑ q ∈ F, if q ∈ parents p then price q else 0 := by
    rw [← Finset.sum_filter]
    have eq : F.filter (· ∈ parents p) = parents p := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨avail p hp h,h⟩⟩
    rw [eq]
  calc
    _ = ∑ p ∈ R, ∑ q ∈ F, if q ∈ parents p then price q else 0 := Finset.sum_congr rfl expand
    _ = ∑ q ∈ F, ∑ p ∈ R, if q ∈ parents p then price q else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ F, price q := by
      apply Finset.sum_le_sum
      intro q _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have unique : (R.filter (fun p => q∈parents p)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp t ht
        obtain ⟨pR,pq⟩ := Finset.mem_filter.mp hp
        obtain ⟨tR,tq⟩ := Finset.mem_filter.mp ht
        obtain ⟨pr,gt,dv⟩ := parent_divides pq
        exact D.single q pr gt p (Rsub pR) t (Rsub tR) dv (parent_divides tq).2.2
      have k : ((R.filter (fun p => q∈parents p)).card:ℚ) ≤ 1 := by exact_mod_cast unique
      simpa using mul_le_mul_of_nonneg_right k (pos q)

def roots (T : Finset ℕ) : Finset ℕ := T.filter (fun p => inner T p=1)

/-- The unknown primes decompose into paths starting at roots. A potential
for the unused part of each path cancels once along each internal edge. -/
theorem forest_loss {P T : Finset ℕ} (D : Divisors P) (sub : T ⊆ P)
    (weight : ℕ → ℚ) (nonneg : ∀ p∈T, 0≤weight p)
    (edge : ∀ p ∈ T, ∀ q ∈ parents p, q∈T → loss p+weight p ≤ weight q) :
    (∑ p∈T, loss p) ≤ ∑ p∈roots T, (loss p+weight p) := by
  classical
  let g := inner T
  let w (p : ℕ) := if p∈T then weight p else 0
  let r (p : ℕ) := if g p=1 then loss p+weight p else 0
  have one : 1∉T := by
    intro h
    have := (D.prime 1 (sub h)).2
    omega
  have wp (p : ℕ) : 0≤w p := by
    by_cases hp : p∈T <;> simp [w,hp,nonneg p]
  have parent (p : ℕ) (_ : p∈T) (hn : g p≠1) : g p∈T∪(∅:Finset ℕ) := by
    exact Finset.mem_union_left _ (Finset.mem_inter.mp (inner_mem hn)).2
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : g p≠1) (eq : g p=g q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_divides (Finset.mem_inter.mp (inner_mem hn)).1
    have hnq : g q ≠ 1 := eq ▸ hn
    have dvq := (parent_divides (Finset.mem_inter.mp (inner_mem hnq)).1).2.2
    change g q ∣ q+1 at dvq
    have same : g p ∣ q+1 := eq ▸ dvq
    exact D.single _ pr gt p (sub hp) q (sub hq) dv same
  have local_bound (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (g p) := by
    by_cases hn : g p=1
    · simp [w,r,hp,hn,one]
    · obtain ⟨hm,ht⟩ := Finset.mem_inter.mp (inner_mem hn)
      have ht' : g p ∈ T := ht
      simpa [w,r,hp,hn,ht'] using edge p hp (g p) hm ht
  have bound := charged_sum g loss w r wp (by simp [w,one]) parent inj local_bound
  simpa [roots,r,g,Finset.sum_filter] using bound

abbrev bare (p : ℕ) : Prop := parents p=∅ ∧ cost p=0

theorem bare_power {p : ℕ} (hp : bare p) : ∃ j : ℕ, p+1=2^j := by
  apply two_pow_of_no_odd_prime
  intro q pr odd dv
  by_cases eq : q=3
  · subst q
    obtain ⟨_,hz⟩ := hp
    by_cases h : 27∣p+1 <;> by_cases k : 9∣p+1 <;> simp [cost,h,k,dv] at hz
  · have := pr.two_le
    have hm : q ∈ parents p := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,by omega⟩
    simpa [hp.1] using hm

/-- A separate price for each available odd prime, a common price for a factor
of three, and a geometric estimate for roots of the form 2^j-1. -/
theorem priced_loss {P Q F x b M} (D : Divisors P) (S : Prefix P Q F x b)
    (weight price : ℕ → ℚ) (price3 : ℚ) (wpos : ∀ p∈P\Q, 0≤weight p)
    (upos : ∀ q, 0≤price q) (tpos : 0≤price3) (mpos : 0<M)
    (edge : ∀ p ∈ P\Q, ∀ q ∈ parents p, q∈P\Q → loss p+weight p ≤ weight q)
    (barebound : ∀ p ∈ roots (P\Q), bare p → M<p ∧ loss p+weight p ≤ 2*pathWeight p)
    (rootbound : ∀ p ∈ roots (P\Q), ¬bare p → loss p+weight p ≤
      (cost p:ℚ)*price3 + ∑ q ∈ parents p, price q) :
    (∑ p∈P\Q, loss p) ≤ (b:ℚ)*price3 + (∑ q∈F.toFinset, price q) + 4/(M:ℚ) := by
  classical
  let T := P\Q
  let R := roots T
  let B := R.filter bare
  have rt : R⊆T := Finset.filter_subset _ _
  have sub : T⊆P := Finset.sdiff_subset
  have sp := total_parent_prices D (rt.trans sub)
    (fun p hp => root_available D S (rt hp) (Finset.mem_filter.mp hp).2) price upos
  have sb : (∑ p∈R, cost p) ≤ b := (Finset.sum_le_sum_of_subset_of_nonneg rt
    (fun p _ _ => Nat.zero_le (cost p))).trans S.remaining
  have sc : ((∑ p∈R, cost p):ℚ)*price3 ≤ (b:ℚ)*price3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast sb) tpos
  have bm := mersenne_sum B M mpos (fun p hp =>
    ⟨(barebound p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1,
      bare_power (Finset.mem_filter.mp hp).2⟩)
  have point (p : ℕ) (hp : p∈R) : loss p+weight p ≤
      (cost p:ℚ)*price3 + (∑ q∈parents p,price q) + (if bare p then 2*pathWeight p else 0) := by
    by_cases hb : bare p
    · rw [if_pos hb]
      have non : 0 ≤ ∑ q∈parents p,price q := Finset.sum_nonneg (fun q _ => upos q)
      have nc : 0≤(cost p:ℚ)*price3 := mul_nonneg (by positivity) tpos
      linarith [(barebound p hp hb).2]
    · simpa [hb] using rootbound p hp hb
  have sums := Finset.sum_le_sum point
  have exactSum : (∑ p∈R, ((cost p:ℚ)*price3+(∑ q∈parents p,price q)+
      (if bare p then 2*pathWeight p else 0))) =
      ((∑ p∈R,cost p):ℚ)*price3 + (∑ p∈R,∑ q∈parents p,price q) +
      (∑ p∈B,2*pathWeight p) := by
    simp only [Finset.sum_add_distrib,Finset.sum_mul,Nat.cast_sum,B,Finset.sum_filter]
  exact (((forest_loss D sub weight wpos edge).trans sums).trans_eq exactSum).trans
    (add_le_add (add_le_add sc sp) bm)

theorem ordinary_edge {P : Finset ℕ} (D : Divisors P) {p q : ℕ} (hp : p∈P)
    (hq : q∈parents p) : loss p+pathWeight p ≤ pathWeight q := by
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  obtain ⟨pp,pg⟩ := D.prime p hp
  have tw := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
    pp (by omega) dv
  have h : 2*(q:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast tw
  have qp : 3<(q:ℚ) := by exact_mod_cast gt
  have pq : 3<(p:ℚ) := by exact_mod_cast pg
  have first : loss p ≤ pathWeight p :=
    one_div_le_one_div_of_le (by linarith : 0<(p:ℚ)-1) (by linarith)
  have second : 2*pathWeight p ≤ pathWeight q := by
    rw [pathWeight,pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  linarith

end OMA.SuppliersT4003.Search


namespace OMA.SuppliersT4003.Search

def unit : ℕ := 2^128

structure Offer where
  k : ℕ
  h : ℕ
  m : ℕ
  three : ℕ
  tickets : List (ℕ × ℕ)
  deriving Inhabited

def Offer.ticket (o : Offer) (p : ℕ) : ℕ := (o.tickets.lookup p).getD 0

def users (s : State) (p : ℕ) : Finset ℕ := s.free.toFinset.filter (fun q => q∣p+1)

def payment (s : State) (o : Offer) (p v : ℕ) : ℕ :=
  v*o.three + ∑ q∈users s p, o.ticket q

def pool (s : State) (o : Offer) : ℕ := s.budget*o.three + ∑ q∈s.free.toFinset, o.ticket q

def auditRow (factor : ℕ → ℕ) (s : State) (o : Offer) (z : ℕ × ℕ) : Bool :=
  !keep factor s z.1 ||
  if z.2=0 ∧ users s z.1=∅ then decide (o.m<z.1)
  else decide (2*unit≤(z.1-1)*payment s o z.1 z.2)

def affordable (s : State) (o : Offer) : Bool := decide
  ((pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit)

def offerOK (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m≤o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
  (shifts s.free s.budget o.k o.h).all (auditRow factor s o)

theorem all_users {P Q F x b} (D : Divisors P) (S : Prefix P Q F x b)
    {p : ℕ} (hp : p∈P\Q) (root : inner (P\Q) p=1) :
    F.toFinset.filter (fun q => q∣p+1) = parents p := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hf,dv⟩
    obtain ⟨pr,gt⟩ := D.prime q (S.sub (S.free hf))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,gt⟩
  · intro hq
    exact ⟨root_available D S hp root hq,(parent_divides hq).2.2⟩

theorem payment_quotient (s : State) (o : Offer) (p v : ℕ) :
    ((payment s o p v:ℕ):ℚ)/(unit:ℚ) =
      (v:ℚ)*((o.three:ℚ)/unit) + ∑ q∈users s p,(o.ticket q:ℚ)/unit := by
  simp only [payment,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]

theorem ordinary_price {p credit : ℕ} (g : 3<p) (ok : 2*unit≤(p-1)*credit) :
    loss p+pathWeight p ≤ (credit:ℚ)/unit := by
  have gt : 3<(p:ℚ) := by exact_mod_cast g
  have one : loss p ≤ pathWeight p := one_div_le_one_div_of_le
    (by linarith : 0<(p:ℚ)-1) (by linarith)
  have converted : (2:ℚ)*unit ≤ ((p:ℚ)-1)*credit := by
    rw [←Nat.cast_pred (show 0<p by omega)]
    exact_mod_cast ok
  have hi : 2*pathWeight p ≤ (credit:ℚ)/unit := by
    rw [pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by norm_num [unit])).2
    linarith
  linarith

theorem far_payment (s : State) (o : Offer) {p : ℕ} (far : o.h<p)
    (t : 2*unit≤o.h*o.three) (tickets : ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q)
    (nonempty : ¬(cost p=0 ∧ users s p=∅)) :
    2*unit≤(p-1)*payment s o p (cost p) := by
  have hh : o.h≤p-1 := by omega
  by_cases hz : cost p=0
  · have hn : (users s p).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => nonempty ⟨hz,e⟩)
    obtain ⟨q,hq⟩ := hn
    have pay : o.ticket q ≤ payment s o p (cost p) := by
      have le := Finset.single_le_sum (f := o.ticket) (fun i _ => Nat.zero_le (o.ticket i)) hq
      simp only [payment,hz,Nat.zero_mul,Nat.zero_add]
      exact le
    exact (tickets q (Finset.mem_filter.mp hq).1).trans (Nat.mul_le_mul hh pay)
  · have small := Nat.le_mul_of_pos_left o.three (show 0<cost p by omega)
    have pay : o.three ≤ payment s o p (cost p) := small.trans (Nat.le_add_right _ _)
    exact t.trans (Nat.mul_le_mul hh pay)

theorem gap_lower {a P Q s} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) : 1 - ((s.num:ℚ)/s.den)/lower ≤ ∑ p∈P\Q,loss p := by
  have lp : 0<lower := by norm_num [lower,upper]
  have positive (V : Finset ℕ) (sub : V⊆P) : 0<∏ p∈V,ab p := by
    apply Finset.prod_pos
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (sub hp)).1.pos
    unfold ab
    positivity
  have totalP := positive P Finset.Subset.rfl
  have tailP := positive (P\Q) Finset.sdiff_subset
  have prefP := positive Q H.pref.sub
  have inverse : (∏ p∈P\Q, (1-loss p)) = (∏ p∈P\Q,ab p)⁻¹ := by
    rw [←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pp : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab loss
    field_simp
    ring
  have product := Finset.prod_sdiff (f:=ab) H.pref.sub
  have ratio : (∏ p∈P\Q,ab p)⁻¹ = (∏ p∈Q,ab p)/(∏ p∈P,ab p) := by
    rw [←one_div]
    apply (div_eq_div_iff tailP.ne' totalP.ne').2
    simpa [mul_comm] using product.symm
  have low := (mass_interval C ha).1
  have divided := div_le_div_of_nonneg_left prefP.le lp low
  have lossbd := loss_product (P\Q)
  rw [inverse,ratio] at lossbd
  rw [←H.ratio]
  linarith

theorem affordable_bound (s : State) (o : Offer) (hd : 0<s.den) (hm : 0<o.m)
    (enough : affordable s o=true) :
    (pool s o:ℚ)/unit + 4/(o.m:ℚ) < 1-((s.num:ℚ)/s.den)/lower := by
  have n := of_decide_eq_true enough
  change (pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit at n
  have casted : ((pool s o:ℚ)*o.m+4*unit)*lowNum*s.den+(s.num:ℚ)*lowDen*o.m*unit <
      (lowNum:ℚ)*s.den*o.m*unit := by exact_mod_cast n
  have mpos : 0<(o.m:ℚ) := by exact_mod_cast hm
  have dpos : 0<(s.den:ℚ) := by exact_mod_cast hd
  have upos : 0<(unit:ℚ) := by norm_num [unit]
  have lpos : 0<(lowNum:ℚ) := by norm_num [lowNum]
  have zpos : 0<(lowDen:ℚ) := by norm_num [lowDen]
  have mark : lower=(lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
  rw [mark]
  field_simp
  linarith

theorem useful_offer {a P Q s} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) (factor : ℕ → ℕ) (o : Offer) (ok : offerOK factor s o=true)
    (cut : ∀ p∈P\Q, o.k<p) : False := by
  obtain ⟨h,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fallback,afford⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨mpos,mh,nthree,ntick⟩ := of_decide_eq_true fallback
  let S : Prefix P Q s.free o.k s.budget := {H.pref with cut := cut}
  let R := roots (P\Q)
  have facts {p : ℕ} (hp : p∈R) : p∈P\Q ∧ inner (P\Q) p=1 := Finset.mem_filter.mp hp
  have shape {p : ℕ} (hp : p∈R) := all_users D S (facts hp).1 (facts hp).2
  have checked {p : ℕ} (hp : p∈R) (small : p≤o.h) :
      (if cost p=0 ∧ users s p=∅ then decide (o.m<p)
       else decide (2*unit≤(p-1)*payment s o p (cost p)))=true := by
    have mem := shift_available D S (facts hp).1 (root_available D S (facts hp).1 (facts hp).2) small
    have row := List.all_eq_true.mp rows (p,cost p) mem
    have keep := keep_prime D H (facts hp).1 factor
    simpa [auditRow,keep] using row
  have barebound (p : ℕ) (hp : p∈R) (hb : bare p) :
      o.m<p ∧ loss p+pathWeight p≤2*pathWeight p := by
    have gp : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have less : loss p≤pathWeight p := one_div_le_one_div_of_le
      (by linarith : 0<(p:ℚ)-1) (by linarith)
    refine ⟨?_,by linarith⟩
    by_cases small : p≤o.h
    · have sub : users s p = parents p := shape hp
      have z : cost p=0 ∧ users s p=∅ := ⟨hb.2,sub.trans hb.1⟩
      simpa only [if_pos z,decide_eq_true_eq] using checked hp small
    · omega
  have rootbound (p : ℕ) (hp : p∈R) (hb : ¬bare p) : loss p+pathWeight p ≤
      (cost p:ℚ)*((o.three:ℚ)/unit)+∑q∈parents p,(o.ticket q:ℚ)/unit := by
    have sub : users s p = parents p := shape hp
    have nz : ¬(cost p=0 ∧ users s p=∅) := fun h => hb ⟨sub.symm.trans h.2,h.1⟩
    have pay : 2*unit ≤ (p-1)*payment s o p (cost p) := by
      by_cases small : p≤o.h
      · simpa only [if_neg nz,decide_eq_true_eq] using checked hp small
      · exact far_payment s o (by omega) nthree ntick nz
    have bound := ordinary_price (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2 pay
    rwa [payment_quotient,sub] at bound
  have ppos (p : ℕ) (hp : p∈P\Q) : 0≤pathWeight p := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).2
    unfold pathWeight
    exact one_div_nonneg.mpr (by linarith)
  have upperBound := priced_loss D S pathWeight (fun q => (o.ticket q:ℚ)/unit) ((o.three:ℚ)/unit)
    ppos (fun _ => by positivity) (by positivity) mpos
    (fun p hp _ hq _ => ordinary_edge D (Finset.mem_sdiff.mp hp).1 hq) barebound rootbound
  have funds : (s.budget:ℚ)*((o.three:ℚ)/unit)+(∑q∈s.free.toFinset,(o.ticket q:ℚ)/unit) =
      (pool s o:ℚ)/unit := by
    simp only [pool,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]
  rw [funds] at upperBound
  exact (not_lt_of_ge (gap_lower D H ha)) (upperBound.trans_lt (affordable_bound s o H.positive mpos afford))

end OMA.SuppliersT4003.Search


namespace OMA.SuppliersT4003.Search

theorem offered_branch {s : State} (o : Offer) (factor : ℕ → ℕ)
    (good : offerOK factor s o=true) (next : ∀ t∈branches factor s o.k, impossible t) : impossible s := by
  intro a P C ha Q fit
  let D := divisors C
  have found : ∃ p∈P\Q, p≤o.k := by
    by_contra! none
    exact useful_offer D fit ha factor o good none
  obtain ⟨r,hr,rk⟩ := found
  let p := (P\Q).min' ⟨r,hr⟩
  have hp : p∈P\Q := Finset.min'_mem _ _
  have least : ∀ t∈P\Q, p≤t := fun t ht => Finset.min'_le _ t ht
  have pk := (least r hr).trans rk
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance D fit hp least)
  exact List.mem_map.mpr ⟨(p,cost p),List.mem_filter.mpr
    ⟨shift_complete D (mass_prefix D fit ha hp least) hp least pk,keep_prime D fit hp factor⟩,rfl⟩

def smartWalk (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    match pick s with
    | none => let k := threshold s
              adequate s k && (branches factor s k).all (smartWalk factor pick stop d)
    | some o => offerOK factor s o && (branches factor s o.k).all (smartWalk factor pick stop d)

theorem smart_sound (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool)
    (saved : ∀s, stop s=true → impossible s) (d : ℕ) (s : State) :
    smartWalk factor pick stop d s=true → impossible s := by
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
    · cases e : pick s with
      | none =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact branch_sound factor ok (fun t ht => ih t (List.all_eq_true.mp cont t ht))
      | some o =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact offered_branch o factor ok (fun t ht => ih t (List.all_eq_true.mp cont t ht))

end OMA.SuppliersT4003.Search

namespace OMA.SuppliersT4003.Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
theorem finish (bounded : impossible initial) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H3 := by
  refine ⟨63, fun n h hS he hcls d5 d7 d13 d19 d47 d103 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h5P : 5∈P := by simp [P,Nat.mem_primeFactors,d5,hn0,show Nat.Prime 5 by decide]
  have h7P : 7∈P := by simp [P,Nat.mem_primeFactors,d7,hn0,show Nat.Prime 7 by decide]
  have h13P : 13∈P := by simp [P,Nat.mem_primeFactors,d13,hn0,show Nat.Prime 13 by decide]
  have h103P : 103∈P := by simp [P,Nat.mem_primeFactors,d103,hn0,show Nat.Prime 103 by decide]
  have n19P : 19∉P := fun hp => d19 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  have n47P : 47∉P := fun hp => d47 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ (padicValNat 2 n) + 1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.seventeen_dvd hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have sub : core⊆P := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p hp
    refine ⟨(hP p hp).1,(hP p hp).2,?_⟩
    rintro rfl
    exact h3P hp
  have ends : ∀ p∈P, ¬17∣p+1 ∧ ¬547∣p+1 := fun p hp =>
    ⟨S4 17 (by decide) (by decide) (hn3 (by decide)) hqm p hp,
     S8 547 (by norm_num) (by decide) (hn3 (by decide)) hKd p hp⟩
  let C : Conditions (padicValNat 2 n) P := ⟨pr,sub,ends,E,h13P,n19P,n47P⟩
  exact bounded C hm core (start C)

end OMA.SuppliersT4003.Search

namespace OMA.SuppliersT4003.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,59,41,89,17,263,47] else [41,317,19,353,47,1175857]) else (if r < 3 then [] else (if r < 4 then [31,61,71,23,17,37,113] else [991,61,17,97,263,733,131,23]))) else (if r < 7 then (if r < 6 then [2357,29,32251] else [83,43,37,103,53,73,181]) else (if r < 8 then [17,23,827] else (if r < 9 then [2621,1361,19,17,109,277] else [37,29,43,63977,2029])))) else (if r < 15 then (if r < 12 then (if r < 11 then [1069,233,4861,61,97,19,24391] else [61,23,89,17,53281]) else (if r < 13 then [59,31,53791,23] else (if r < 14 then [19,37,211,23,143333,83] else [17,5779,167,467,31,29]))) else (if r < 17 then (if r < 16 then [89,839,37,36277,29,43] else [17,41,967,15443,1123,27031,28927,10267,97,947,983]) else (if r < 18 then [17,29,37,439,1033,67,163,1987,227,3911,7321] else (if r < 19 then [17,61,31,71,107,29,41,2143] else [317,29587,17,19,121421,31])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [157,661,26321,59] else [1493,3797,4547,101,41,67,19,37]) else (if r < 23 then [223,29,8819,149,53,1013,137,31,23,101,66529] else (if r < 24 then [29,1109,97,103,71,17] else [97,1531,1607,37,29,283,53,17,5689,71,271]))) else (if r < 27 then (if r < 26 then [691,173,863,67,5479] else [17,31,37,101,827,23,373,47]) else (if r < 28 then [17,107,5801,7019,131,61,199,22447,23,149] else (if r < 29 then [6133,593,37,23,281,19] else [17,1213])))) else (if r < 35 then (if r < 32 then (if r < 31 then [197,53,89,19,41,12973,73,479,761,82549,239,389] else [37,31,110321]) else (if r < 33 then [41,3833,1471,42667,211] else (if r < 34 then [31,59,23,17,1447] else [17,6131,19,89,19081,37,67,1423]))) else (if r < 37 then (if r < 36 then [41,23,4517,353,139,151,29,557] else [20509,97,2297,79]) else (if r < 38 then [433,31,23,17,337,167,3607] else (if r < 39 then [379,6421,149,113,59] else [23,37,31,1609,61,67559])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [43,107,31,12037] else [17,29,131,4021,89,59,467,401,103,41]) else (if r < 43 then [29,107,359,23,37,47] else (if r < 44 then [23,17,6761,877,47,239] else [1301,17,47,19,116741]))) else (if r < 47 then (if r < 46 then [73,2819,227,2129,31,47,19] else [53,1201,19,3167,18199,13367,211]) else (if r < 48 then [127,23,31] else (if r < 49 then [89,31,83,53,41,23,17,367,8093,79] else [23,79,1483,479,17,73,97,37])))) else (if r < 55 then (if r < 52 then (if r < 51 then [15443,947,29,346793,557,17] else [13901]) else (if r < 53 then [17,29,61] else (if r < 54 then [53,241,71,251,61,199,73613] else [227,1531,2243,47,61,17,97,34483,53]))) else (if r < 57 then (if r < 56 then [47,53,19,41,251,223,17,70841,277] else [101,181,23,17,1801,47,229,111581]) else (if r < 58 then [659,211,241,31,3907,17] else (if r < 59 then [479,47,17,8971] else [29,19,7433,17,37])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [71,17,61,149,181,59] else [19,47,12781,31,97]) else (if r < 63 then [37,181,31,67,263,863,59] else (if r < 64 then [42323,95929,11681] else [1249,11393,31,11311,193,17]))) else (if r < 67 then (if r < 66 then [761,29,83,89,17,331,23,81049] else [89,197,233,6043,37,19,17,607,53,22787,97]) else (if r < 68 then [1609,41,67,23,17,619,74381,92809,101] else (if r < 69 then [97,19,3463,467,3109,43,37,337] else [17,109,29,13291,1103])))) else (if r < 75 then (if r < 72 then (if r < 71 then [487,107,491,31,83,1447,17,2111,131143] else [37,881,17,283,19,173,61,73]) else (if r < 73 then [29,17,19,31,37,28081] else (if r < 74 then [83,31,337,911,467,811,73,193,463,29,17,151] else [53,13963,19,3767,677,17,23]))) else (if r < 77 then (if r < 76 then [199,37,19927,197] else [19,107,37,31,83,43,28627,2459,1289]) else (if r < 78 then [29,3089,89,3391,479,149,3259,1319] else (if r < 79 then [19,29,6829,71,67,31,19301,181] else [127,2267,29,41])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [31,181,241,457,257,97,7127,29429,137,23] else [431,241,71,14303,193789,37,23]) else (if r < 83 then [17,29,67,41,199,4421] else (if r < 84 then [149,191,16631,2081,71] else [43,2297,41]))) else (if r < 87 then (if r < 86 then [17,331,2333,167,131,9391] else [37,19,41,61,2039,17,89,23,137]) else (if r < 88 then [29,6079,73,439,67,193,41] else (if r < 89 then [23,211,29,227,907,173,157,99089] else [23,691,379,47])))) else (if r < 95 then (if r < 92 then (if r < 91 then [269,1009,619,607] else [23,373,73,41,59,293,229,89]) else (if r < 93 then [59,67,17,67931,47] else (if r < 94 then [29,23,31,1531,67] else [89,17,37,43,31,269,29,263,661,149,433]))) else (if r < 97 then (if r < 96 then [2143,5897,71,17,1511] else [23,337,67,193,53,3547,4649,73,283]) else (if r < 98 then [17,1249,1091,14657,73,47,269] else (if r < 99 then [1453,37,743,23,269,16063,1759] else [257,449,2719,25097,1039,499])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [71,73,263,53,349,41,79,521] else [19,233,47279,29,1861,109]) else (if r < 103 then [71,149,17,229,47] else (if r < 104 then [23,797,53,31,17,1772597] else [2477,101,50909,23,4157]))) else (if r < 107 then (if r < 106 then [29,593,79,823] else [97,31]) else (if r < 108 then [37,47,233,163,263,80527,2099,59,67] else (if r < 109 then [31,199,239,83,449,2377,461,17,271,71] else [139,379,31,79,58099,59,193,89519,47,37,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [47,1069,199,11047,109,157,71,337,29311,29,6337,107] else [37,31,1579,757,29]) else (if r < 113 then [17,41,19,31,541] else (if r < 114 then [31,5927,23,19,29,2153,2663,487,17] else [19,281,233,109,24023]))) else (if r < 117 then (if r < 116 then [719,37,17,41] else [829,23,41,43,29,647,37,16649,191]) else (if r < 118 then [29,113,47,503,139,7817] else (if r < 119 then [19,29,11351,89,61,17,47287,5471] else [19,53,103,421,4093,31])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [17,6229,23,37,401,19,103] else [17,269,19,113,6163,199,1013]) else (if r < 123 then [23,71,17,53,113,503] else (if r < 124 then [19,31,107,29,23,733,139,43271,10321,447107] else [19,701,2447,29,281,10597]))) else (if r < 127 then (if r < 126 then [53,79,73,29,3461,23,61,43,113,402559] else [79,443,116381,29,53]) else (if r < 128 then [131,43,37,7907,9013] else (if r < 129 then [157,457,1879,37,311,29,929,53,37273,41,85751] else [53,131,17,73351,2833])))) else (if r < 135 then (if r < 132 then (if r < 131 then [29,17,31,347,3631,809,213481] else [19,43,37,137573,79]) else (if r < 133 then [17,1109,887,19,151,109,47,41,218117] else (if r < 134 then [421,31,23,397,547,587,83,53] else [181,1657,659,23,13679,40763,221623,5323,67]))) else (if r < 137 then (if r < 136 then [37,103,7331] else [599,41,103]) else (if r < 138 then [19,31,59,50857,101] else (if r < 139 then [1213,6449,3257,9007,47,787,131,107,521] else [17,29,5683,1499,31,349,41,23,199,53])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [2213,23,53,461] else [263,6091]) else (if r < 143 then [61,40169,67,241,163] else (if r < 144 then [17,349,887,367,3835241] else [43,17,113,569,39503,313]))) else (if r < 147 then (if r < 146 then [151,443,2137,317,37,79,23,181] else [19,47,2801,43]) else (if r < 148 then [37,19,47,17,1949] else (if r < 149 then [17,83,653,19,29,751,60133,5558753] else [53,19,29,43,31])))) else (if r < 155 then (if r < 152 then (if r < 151 then [19,29,79,15259,2819,43] else [41,19,619,61]) else (if r < 153 then [97,101,5437,73,17,20509] else (if r < 154 then [23,17,41,67,173,19,647,59,29] else [19,59,1531,229,47,127,128237]))) else (if r < 157 then (if r < 156 then [19,17,211,11981,827,1993,137] else [23,17,89,1091,31,15241,4519,61]) else (if r < 158 then [17,22643,19] else (if r < 159 then [73,821,31,23911,71,17] else [89,41,75617,29])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [17,1621,8167,9041,229] else [19,29,2099,79,103,223,1489,23,47]) else (if r < 163 then [367,31,37,4733,2999,47,23,146833,859] else (if r < 164 then [23,37,137,307,7247,6577,277,37831,929,31] else [37,41,67,97,23]))) else (if r < 167 then (if r < 166 then [17,31,23,29,181,307,61,59,263] else [3301,41,661,23]) else (if r < 168 then [1873,139,8941,29,37,701,10903,124693,17] else (if r < 169 then [149,163,1489,53,641,487,1511,147977,2311] else [89,683,5953,61,67,17])))) else (if r < 175 then (if r < 172 then (if r < 171 then [181,311,19,59,5981] else [71,17,173,61,1613]) else (if r < 173 then [37,53,127,709,36787,227,2659,967,71563,11839] else (if r < 174 then [1951,2153,53,17] else [4639,863,7523,439,43,31]))) else (if r < 177 then (if r < 176 then [17,37,3049,29,23,277,149,43,31] else [23,263,107,40699,44699,17,59,63689,5563,2153,93407,773]) else (if r < 178 then [257,163,59] else (if r < 179 then [11161,19,937] else [59,149,23,1187])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [31,307,157,1973,47,19,17] else [19,227,73,31,4079,41,43,293,367,6047,29,1889,401]) else (if r < 183 then [19,17,29,679961,2113] else (if r < 184 then [23,1619,71,29,1409,491,19] else [29,73,19,809,89]))) else (if r < 187 then (if r < 186 then [181,1213,2239,61,67,743,43,661,17,701] else [29,17,73,7753,5399,619,79]) else (if r < 188 then [41,269,191,29,1597,107,1429,227,431] else (if r < 189 then [17,83,79,29,53,157,107] else [251,179,3461,27617,23,479])))) else (if r < 195 then (if r < 192 then (if r < 191 then [23,227,37,1753,19,193] else [563,251,7043,17,31,73,2221]) else (if r < 193 then [37,137,31,139,83,23,17,113,88721,257,577,3224453] else (if r < 194 then [17,397,1931,19,139,53] else [19,31,41,42017,739]))) else (if r < 197 then (if r < 196 then [23,227,1699,17] else [31,233,73,43,5233,23,29,1033]) else (if r < 198 then [31,619,79,71,29,26627,2927,761,43,17,181,151,1153] else (if r < 199 then [37,103,10651,17,181,947] else [37,127,683,27337,457,1301])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [19,43,53,769,293,149,1598827] else [23,19,53,593,103,43,199,17,853]) else (if r < 203 then [233,349,593,3229] else (if r < 204 then [2971,443,691,701] else [17,43,32261]))) else (if r < 207 then (if r < 206 then [53,31,17,19,3079,4909,129959] else [9649,29,3307]) else (if r < 208 then [19,113,101,67,17,1009,29] else (if r < 209 then [59,19,37,211,17,179] else [857,31,2269,239])))) else (if r < 215 then (if r < 212 then (if r < 211 then [131,3511,2157709] else [739,23,19,29,13913,151,4001,53]) else (if r < 213 then [23,17,463,31,53,137,1129,47,1753,79] else (if r < 214 then [137,271,83,4799,23,2371,73,43,61,17] else [31,59,1103,6607,271,37,349,10789,401]))) else (if r < 217 then (if r < 216 then [349,419,307,61,103,29] else [43,23,113,281,61,569,17]) else (if r < 218 then [29,53,31,4073] else (if r < 219 then [109,19,1231,229,47,17,1907,8719,24821,31] else [17,19,29,107,303469,2393,193])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [113,4057,5197,19] else [113,1297,37,103,199,101,19,34883,10709]) else (if r < 223 then [17,103,89,1381,2579,79] else (if r < 224 then [31,359,37] else [97,4451,29,503,859,1987,19,191]))) else (if r < 227 then (if r < 226 then [19,239,643,139,41,61,4049,277] else [13147,149,151]) else (if r < 228 then [137,107,163,23,97,12437,1151] else (if r < 229 then [17,37,7873,47,1429,491,353] else [23,37,79,97,61,59621,67])))) else (if r < 235 then (if r < 232 then (if r < 231 then [71,2903,19,457,17] else [10289,101,43]) else (if r < 233 then [67,61,73,17,338777,29] else (if r < 234 then [43,283,29,127,17,19,67] else [41,131,17,19,349313,56687,3203]))) else (if r < 237 then (if r < 236 then [1051,2459,19571,139,87151,23431] else [41,47,139,4789,37,29,379,43,173,17]) else (if r < 238 then [17,131,3463,383,73,31,79,61] else (if r < 239 then [17,1801,31,62143,467,29,19,73523] else [557,107])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [89,31,37,1697,12347,19,23,79,227,643] else [19,23,41,17,210437,67,21163]) else (if r < 243 then [487,97,41,4021,563,251,53] else (if r < 244 then [19,17,89,17749,23,461,37,65537] else [23,73,29,17,271,3469,43,19]))) else (if r < 247 then (if r < 246 then [31,109,191,67,18719,229,41,17,37] else [17,37,727]) else (if r < 248 then [19,269,47,107,191] else (if r < 249 then [17,31,19,479,23,127,59,61] else [137,53,17,41,269,104891,61])))) else (if r < 255 then (if r < 252 then (if r < 251 then [199,463,2053,17,59,37,27197,2423,3491] else [89,167,823,33889,37,587,19,29]) else (if r < 253 then [19,17,37,181,1801,5333,53,61] else (if r < 254 then [967,71,8287,23,271] else [53,19,43,641,16253]))) else (if r < 257 then (if r < 256 then [1901,31] else [23,31,41,7069,43,6257,10501,659,5119]) else (if r < 258 then [37,271,36389,23] else (if r < 259 then [29,23,46309,431,54493] else [557,2459,19,251,277])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [23,157,47,19,13553,5437] else [29,173,211,74887,100673,17]) else (if r < 263 then [83,17,19,5099,74713,73,167,12739,16561,37,43,149,105337] else (if r < 264 then [29,71,10711,18919,97,17,81547] else [41,8147,53,19,1019,29]))) else (if r < 267 then (if r < 266 then [47,71,131,10333,701,17,41,43,3251,227,31,761] else [53,547,23,157,21433,281,47]) else (if r < 268 then [23,277,19,37] else (if r < 269 then [191,29,41] else [19,67,41,4283,23])))) else (if r < 275 then (if r < 272 then (if r < 271 then [20549,16189,227,401] else [31,373,593,19,2447]) else (if r < 273 then [19,101,47,127,37,461,14879] else (if r < 274 then [6043,557,6997,17] else [17,257,12007]))) else (if r < 277 then (if r < 276 then [43,337,727,149,173] else [331,73,17,293]) else (if r < 278 then [157,79,31643] else (if r < 279 then [19,17,5527,114769,113,491,23] else [17,79,563,4133,149,59,2281])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [59,19,59393,17,24169] else [101,41,71,61,29,8807]) else (if r < 283 then [347,1031,2029,2711,17,3089,541,809,1571,53] else (if r < 284 then [577,41,137] else [23,29,7253,19,61,67,149]))) else (if r < 287 then (if r < 286 then [37,10331] else [31,4751,163,43,103]) else (if r < 288 then [23,47,19,31] else (if r < 289 then [397,83,47,20117,1123,10459,31511,1237,128291,372497] else [79,157,83,17,239,149])))) else (if r < 295 then (if r < 292 then (if r < 291 then [17,31,53,23,19] else [19,73,89,29,277,2633,77863,23]) else (if r < 293 then [17,149,2531,23,113,37,503,229,19,61,59,9137,29] else (if r < 294 then [31,79,44221,17] else [251,31,331]))) else (if r < 297 then (if r < 296 then [53,71,6661,19,379,43,37,193,181,941,227,2551] else [269,277,367,29,4789,103]) else (if r < 298 then [29,71,173,17,19] else (if r < 299 then [23,347,19979,241,227] else [173,1307,3643,23,43,233,19])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [41,137,3137,18367,2797,21407,97,54773,857] else [29,347,647,953,19,23,373]) else (if r < 303 then [31,227,383,89,17,191,13691] else (if r < 304 then [587,104087,17] else [113,1091,17,19,59,71]))) else (if r < 307 then (if r < 306 then [23,47,31,19,41,320941] else [131,1777,10771,59,127,137,31,421,5779]) else (if r < 308 then [67,53,17,13337,29] else (if r < 309 then [23,151,131] else [29,31,149,17,47,599])))) else (if r < 315 then (if r < 312 then (if r < 311 then [73,719,1021,107] else [263,2221,31,8501,17,59,673]) else (if r < 313 then [281,397,193] else (if r < 314 then [17,613,23,41,37,43,19,83,59] else [37,29,1079779]))) else (if r < 317 then (if r < 316 then [19,31,23,373,25793] else [113,311,17,31,1447,19,23,29,43]) else (if r < 318 then [19,29,967] else (if r < 319 then [757,5281,179,167,95723] else [8123,330427,101])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [107,23,59,17,61409,47,83,5171,19,37] else [103,577,2803,23,173,193]) else (if r < 323 then [83,48487] else (if r < 324 then [3613,118691,107057,409] else [211,59,73,31,20117,433,151,276487,127]))) else (if r < 327 then (if r < 326 then [887,673,19,17,491] else [19,109,71,287219,4133]) else (if r < 328 then [19,137,45707,107,2953,29,17,1723] else (if r < 329 then [113,59791,277,79,101,137,769] else [53,47,1613,1787])))) else (if r < 335 then (if r < 332 then (if r < 331 then [19,347,20897] else [47,17,5431,191,16361,19]) else (if r < 333 then [19,479,239,47,3697,31,53,22303,773] else (if r < 334 then [149,29,17,59,19,23,37,31] else [2027,83,257]))) else (if r < 337 then (if r < 336 then [41,83,19] else [19,31,337,17,33601,2089,251]) else (if r < 338 then [23] else (if r < 339 then [47,131,739,113,73] else [17,47,101,37])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [61,53,17,69427,73,2689,16661,103,151] else [41,71,109,4481,281,17,7253,557]) else (if r < 343 then [19,79,59,1523,97,4517,17] else (if r < 344 then [19,31,59,8243,1747,613441] else [37,41,29,31,73,9007,17,46817,23]))) else (if r < 347 then (if r < 346 then [17,109,29,61,9871] else [23,179,31,1523,37,857]) else (if r < 348 then [241,129229,31] else (if r < 349 then [1117,19,2239,101,47,131,41,251] else [71,241,17])))) else (if r < 355 then (if r < 352 then (if r < 351 then [19,59,617,349,53,71,277,1249,41] else [59,41,1217,1039,19,10837,617]) else (if r < 353 then [17,71,887,9241] else (if r < 354 then [23,4289,29389,17,88883,1373,1999] else [89,31,349,1103,41]))) else (if r < 357 then (if r < 356 then [613,179,17,277,84869,107,29] else [5281,661,19,103,104681,626599,20333]) else (if r < 358 then [349,283,19,83,1171,3449,15641,31,97] else (if r < 359 then [19,61,10099,37,31,397,101] else [97,19,29,61,89,239,37])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [397,17,881,4337] else [17,331,9791,239,103,89527,23]) else (if r < 363 then [19,311,113,17,137] else (if r < 364 then [67,19,22031,2423,1693,29,2383,59,43,23] else [43,31,379,17]))) else (if r < 367 then (if r < 366 then [4787,29,257,24061,27793,5059,1721,41,17,23] else [53,2953,37,373,27647,1291,23,47,4507,1187,269]) else (if r < 368 then [17,367,97,29,53] else (if r < 369 then [31,73,29] else [29,19697,1249,1721,65539,1451])))) else (if r < 375 then (if r < 372 then (if r < 371 then [73,23,23117,17,409] else [37,23,19]) else (if r < 373 then [61,617,27791,22147,442271,43] else (if r < 374 then [17,271,37,181,359783,107,43] else [313,31,59,607,71,61,383,17]))) else (if r < 377 then (if r < 376 then [17,59,4283,19,53,49921,23] else [23,19,4339,47513,61,37061,89,217337,73,181,67]) else (if r < 378 then [37,2087,2417,29] else (if r < 379 then [29,3967,373,43,19,1571,37,251,93481] else [29,19,3389,1033,31,1607,23])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [41,6257,29,461] else [677,2069,14557,53,263,101]) else (if r < 383 then [19,859,28229,182603,37] else (if r < 384 then [31,17,59,103,23,1637,2897] else [109,71,23,19,367]))) else (if r < 387 then (if r < 386 then [17,19,61,109,23,88747,2267,83,47,9689] else [223,29207,31,61,83,67,75979]) else (if r < 388 then [29,71,43,19,251,233,17359] else (if r < 389 then [359,131,67,43] else [31,71,41,23447,19,101,23,137])))) else (if r < 395 then (if r < 392 then (if r < 391 then [23,15193,41,17,101] else [19,151,37,5881,1381,191,113,3697,89]) else (if r < 393 then [19,587] else (if r < 394 then [17,101,47,131,6563] else [31,23,79,29,179,1279,233,127]))) else (if r < 397 then (if r < 396 then [17,53,157,37,30091,77359,28409] else [41,43,1993,37]) else (if r < 398 then [17,227,2339,9221,31,19] else (if r < 399 then [523,4057,97,43,107] else [31,19,71,53,251])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [131,17,19,1129,47,43,23,31] else [4813]) else (if r < 403 then [29,139,83,23,4451,367,34757] else (if r < 404 then [17,61,563,2039,109] else [17,31,29,193,151,3623821,398059]))) else (if r < 407 then (if r < 406 then [709,6257,67,17,329101,1627] else [19,139,191,43,53,59,42043,61,3593,42643]) else (if r < 408 then [181,97,29,33773,24517] else (if r < 409 then [17,2879,19,2203,317,107,23,37,43] else [757,47,89])))) else (if r < 415 then (if r < 412 then (if r < 411 then [17,29851,1879] else [19,29,23,157,37]) else (if r < 413 then [107,811,23,59,19,541,587] else (if r < 414 then [19,157,23,4211,37,29] else [17,43,163,59]))) else (if r < 417 then (if r < 416 then [37,271,719,383,43,1997,704303,19] else [23,83,17,89,211969,24001]) else (if r < 418 then [19,17,631,83,180751] else (if r < 419 then [19,1013,17,137,571,251,223] else [17,19,167,41,151])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [37,23,61,101,179,41,43,31,71,1439,19,2077021] else [151,37,41,31,29,40699]) else (if r < 423 then [43,151,2287,173,17,29,269,359,6257] else (if r < 424 then [19,31,349] else [17,29,1307,7583,41,347,97,463]))) else (if r < 427 then (if r < 426 then [17,18217,347,41] else [23,53,223,109,17,19,139,47,21227,401,83]) else (if r < 428 then [17,863,1429,929,677,1847,59,231241] else (if r < 429 then [10369,43,8233,153001,3677] else [17,223,191,43,47,66697,29,37])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,151,2027,167,67,331,47,109,59,317,17] else [61,67,587,233]) else (if r < 433 then [67,73,397,10663] else (if r < 434 then [19,113,31] else [17,23,71,1987,33359]))) else (if r < 437 then (if r < 436 then [29,17,379,3259,191,167] else [457,43,41,9601,79,23,349,193,113,19]) else (if r < 438 then [19,6581,43,23,67] else (if r < 439 then [1483,2851,53,41,22037,23,757] else [1933,109,31,43,23])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [409,17,31,89,23,11593,19,809,147449] else [313,19,137,271,23039,17,31]) else (if r < 443 then [23,17,211,6832003] else (if r < 444 then [2423,23,101,21617,9623,40241,17,29] else [1153,47,179,37]))) else (if r < 447 then (if r < 446 then [29,67,653,23,149,5563,17] else [19,811,37,163,81839,42773,3833]) else (if r < 448 then [83,71,4447,17,23,42499,19,881,2371] else (if r < 449 then [17,37,2341,2003] else [23,17,571,53,17327,89,127,29,45823,283,193,19])))) else (if r < 455 then (if r < 452 then (if r < 451 then [17,823,752299] else [19,2351,5381]) else (if r < 453 then [311,4397,17,19,137,401,23,3797,587,59] else (if r < 454 then [19,29,47,1699,23] else [23,163,19,1709]))) else (if r < 457 then (if r < 456 then [17,53,67,41,29,197,631,18583,61] else [37,491,43,17,607,197,101,51907,109,59,26627,367,409]) else (if r < 458 then [17,37,59,173,23,7703,233,1657,43,5416303] else (if r < 459 then [29,173,5647,53,109537] else [17,19,23,31,449,11813,857,89])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [37,907,7951,2339,17,53,14923,23,31,797,419] else [37,107,103,251,29]) else (if r < 463 then [17,19,211,55823,2351] else (if r < 464 then [67,29,3907,19] else [67,23,41,349,59,19,47,17]))) else (if r < 467 then (if r < 466 then [19,47,41,15809,8039,23,251,4003,613,3917] else [67,1613,61,7253,2053,71129,17,43]) else (if r < 468 then [1447,3217,43,821,19,31,73] else (if r < 469 then [41,5563,13297,101,1657,311] else [521,191089])))) else (if r < 475 then (if r < 472 then (if r < 471 then [17,31,40433,431,19,29] else [127,19,53,31,70663]) else (if r < 473 then [1741,47,7883,43,17,127,211] else (if r < 474 then [239,37,559201] else [29,211,71,59,61,761]))) else (if r < 477 then (if r < 476 then [29,23,19,857,373,17,97,40151,6563] else [73,103,17,29,6983,3109,139,10607,19,193]) else (if r < 478 then [17,101,2659,157,1039,337] else (if r < 479 then [61,1321,49009,17] else [17,383,2111,353,73,89,23,179,59])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [101] else [17,2251,53,431,19,953,37,4651]) else (if r < 483 then [1871,71,31,146647,797,149] else (if r < 484 then [37,31,17,29,19,739,59,53] else [19,37,73,233,89]))) else (if r < 487 then (if r < 486 then [1559,1567,1543] else [109,307,17,487,107,1049,41,29]) else (if r < 488 then [97,41,613,29,19,233,2999] else (if r < 489 then [17,53,7727,353,1487,53353,126041,857] else [103,197,859,113,173,157,421,809])))) else (if r < 495 then (if r < 492 then (if r < 491 then [761,17] else [71,157,73,3931,41]) else (if r < 493 then [31,47,101,626323,49171,2050261,149] else (if r < 494 then [19,8623,805061] else [31,12823,9067,23761,107,41,449,67,503,345551]))) else (if r < 497 then (if r < 496 then [5821,23,31,19] else [17,631,787,53,41,37]) else (if r < 498 then [17,37,29,4703,229,149,23,3863,53] else (if r < 499 then [17,31,19,4327,5683,1877,47,37] else [19,229,29,971,223,659,47123,25033,17,503,59])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [43,17,29,433,19,31,167,103,281] else [59,29,2731,193,23,101,83,12697,17,877,571]) else (if r < 503 then [31,2647,41,127,15173,37,139] else [2137,23,73,443867,17,10243])) else (if r < 506 then (if r < 505 then [17,73,23,167] else [19,71,23,11779,17,7417,9227,227]) else (if r < 507 then [17,19,349,4211,2953,67,347] else (if r < 508 then [3947,47,127997] else []))))
private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else 
  let r := q%509
  tryFactors q (if r < 260 then (if r < 120 then (if r < 60 then (if r < 20 then divisors0 r else (if r < 40 then divisors1 r else divisors2 r)) else (if r < 80 then divisors3 r else (if r < 100 then divisors4 r else divisors5 r))) else (if r < 180 then (if r < 140 then divisors6 r else (if r < 160 then divisors7 r else divisors8 r)) else (if r < 220 then (if r < 200 then divisors9 r else divisors10 r) else (if r < 240 then divisors11 r else divisors12 r)))) else (if r < 380 then (if r < 320 then (if r < 280 then divisors13 r else (if r < 300 then divisors14 r else divisors15 r)) else (if r < 340 then divisors16 r else (if r < 360 then divisors17 r else divisors18 r))) else (if r < 440 then (if r < 400 then divisors19 r else (if r < 420 then divisors20 r else divisors21 r)) else (if r < 480 then (if r < 460 then divisors22 r else divisors23 r) else (if r < 500 then divisors24 r else divisors25 r)))))

/-- Reconstruct a search boundary from its increasing prime prefix. -/
private def follow : State → List ℕ → State
  | s,[] => s
  | s,p::ps => follow (advance s (p,cost p)) ps

/-- Expand small rational upper approximations. Zero denotes the common
fallback price. All expanded prices are checked independently by offerOK. -/
private def quoteOffer (s : State) (k h cutoff scale three : ℕ)
    (overrides : List (ℕ×ℕ)) : Offer :=
  let fallback := (2*unit+h-1)/h
  let denom := h*scale
  let expand := fun a => if a=0 then fallback else (a*unit+denom-1)/denom
  ⟨k,h,if cutoff=0 then h else cutoff,expand three,
    s.free.map fun p => (p,expand ((overrides.lookup p).getD 0))⟩


private def proofsFor : List State → Prop
  | [] => True
  | s::ss => impossible s ∧ proofsFor ss

private theorem fromFront (front : List State) (proved : proofsFor front) (t : State) (mem : t∈front) : impossible t := by
  induction front with
  | nil => simp at mem
  | cons s rest ih =>
    rcases List.mem_cons.mp mem with eq|h
    · subst t; exact @proved.1
    · exact @ih proved.2 h

private theorem replay (front : List State) (proved : proofsFor front) (pick : State → Option Offer) (s : State)
    (done : smartWalk witness pick (fun t => front.contains t) 37 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 37 s done C ha Q fit

private def state0 : State := follow initial [11,29,31,43,127,3967,4987,7933,8191]
private def pick0 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2075 then some (quoteOffer s 524287 8920057 0 256 0 [(7933,4498),(8191,4357),(131071,1089),(524287,4356)]) else none
private def state1 : State := follow initial [11,29,31,43,127,3967,4987,8191,9973,13183,524287]
private def state2 : State := follow initial [11,29,31,43,127,3967,4987,8191,9973,26161,52321,126943,131071,262111]
private def state3 : State := follow initial [11,29,31,43,127,3967,4987,8191,9973]
private def pick3 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=27483 then some (quoteOffer s 1048573 12766781 0 2 0 [(9973,41),(52321,31),(131071,13),(1048447,25)]) else 
  if tag=260 then some (quoteOffer s 524287 3940141 0 2 0 [(3967,8),(9973,13),(52321,10),(524287,16)]) else 
  if tag=16542 then some (quoteOffer s 16248703 126943141 0 2 0 [(103,10),(16381,16),(4194271,16)]) else none
private def state4 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,14731,524287]
private def state5 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,16381,131071,524287,942847,1015423]
private def state6 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,16381,131071,524287,1015423,1048573,1397761,2795521,8123383]
private def state7 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,16381,131071,524287,1015423,1048573]
private def pick7 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2420 then some (quoteOffer s 33548287 254282907 0 4 0 [(103,38),(29,9),(131071,31),(1048573,9),(2795521,23)]) else 
  if tag=1676 then some (quoteOffer s 8123383 276000433 0 2 0 [(103,21),(29,5),(16381,33),(1048573,5),(1397761,25),(4194271,33)]) else 
  if tag=3433 then some (quoteOffer s 8123383 244624321 0 2 0 [(103,35),(127,8),(5503,20),(16381,30),(4194271,30)]) else 
  if tag=1599 then some (quoteOffer s 33548287 1932595009 0 2 0 [(103,144),(29,33),(131071,116),(1015423,7),(1048573,31),(2795521,87)]) else none
private def state8 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,16381,131071,524287,1015423,1397761]
private def pick8 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1285 then some (quoteOffer s 8123383 653228245 0 2 0 [(103,49),(16381,78),(524287,156),(2795521,30),(4194271,78)]) else 
  if tag=1442 then some (quoteOffer s 16777183 1040642605 0 2 0 [(103,78),(16381,125),(524287,20),(2795521,47),(4194271,125)]) else none
private def state9 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,16381,131071,524287]
private def pick9 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1838 then some (quoteOffer s 1900543 18446839 0 16 0 [(103,114),(29,80),(5503,66),(131071,141),(524287,36),(1015423,73)]) else 
  if tag=1239 then some (quoteOffer s 1900543 29535145 0 2 0 [(103,20),(29,20),(131071,29),(524287,8),(1397761,43)]) else 
  if tag=884 then some (quoteOffer s 16777183 149794593 0 16 0 [(103,89),(127,37),(16381,143),(4194271,143)]) else none
private def state10 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,16381]
private def pick10 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=7887 then some (quoteOffer s 524287 3338723 0 2 0 [(29,13),(127,6),(5503,9),(7933,14),(524287,13)]) else 
  if tag=32179 then some (quoteOffer s 1015423 17665517 0 2 0 [(103,14),(29,38),(127,24),(5503,28),(131071,17),(1015423,9)]) else none
private def state11 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,26161,52321,131071,262111,524221,524287]
private def pick11 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=328 then some (quoteOffer s 6697087 390179981 0 4 0 [(29,41),(5503,36),(52321,117),(131071,47),(1048573,13)]) else none
private def state12 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,26161,52321,131071,262111,524287]
private def state13 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191,26161,52321,131071]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=750 then some (quoteOffer s 638347 3649521 0 2 0 [(29,8),(7933,15),(8191,14),(52321,9)]) else 
  if tag=740 then some (quoteOffer s 1015423 31482553 0 2 0 [(29,67),(8191,121),(52321,76),(131071,31),(524287,121)]) else 
  if tag=2040 then some (quoteOffer s 638347 3887947 0 4 0 [(7933,31),(8191,30),(52321,19)]) else 
  if tag=3658 then some (quoteOffer s 1048573 14627153 0 2 0 [(29,31),(52321,35),(131071,14),(1015423,8),(1048447,28)]) else none
private def state14 : State := follow initial [11,29,31,43,127,3967,5503,7933,8191]
private def pick14 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=955 then some (quoteOffer s 524287 9568261 0 16 0 [(103,34),(5503,34),(7933,302),(8191,293),(14731,163)]) else 
  if tag=1085 then some (quoteOffer s 262111 1707569 524286 4 0 [(29,11),(5503,11),(7933,14),(8191,14),(52321,9)]) else 
  if tag=2055 then some (quoteOffer s 191161 3375305 524286 2 0 [(127,5),(5503,5),(8191,52)]) else 
  if tag=3734 then some (quoteOffer s 524287 3523739 0 2 0 [(29,13),(5503,10),(8191,14),(524287,14)]) else 
  if tag=3347 then some (quoteOffer s 524287 21898837 0 2 0 [(29,90),(5503,48),(7933,87),(52321,53),(524287,84)]) else none
private def state15 : State := follow initial [11,29,31,43,127,3967]
private def state16 : State := follow initial [11,29,31]
private def state17 : State := follow initial [11,31,43,59,61,127,823,5503,8191,16381,131071,524287,1397761]
private def state18 : State := follow initial [11,31,43,59,61,127,823,5503,8191,16381,131071,524287,1685503,4194271]
private def state19 : State := follow initial [11,31,43,59,61,127,823,5503,8191,16381,131071,524287,1685503,7995391,16777183,33548287,67108351,255852511,511705021,536866807]
private def state20 : State := follow initial [11,31,43,59,61,127,823,5503,8191,16381,131071,524287,1685503,7995391,16777183,33548287,67108351,255852511]
private def pick20 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2366 then some (quoteOffer s 536866807 14452055837 2147483646 2 0 [(59,20),(127,17),(5503,25),(1685503,19)]) else none
private def state21 : State := follow initial [11,31,43,59,61,127,823,5503,8191,16381,131071,524287,1685503,7995391]
private def pick21 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2039 then some (quoteOffer s 1431308287 51611607433 2147483646 2 0 [(59,72),(127,49),(5503,72),(524287,14),(1685503,59)]) else none
private def state22 : State := follow initial [11,31,43,59,61,127,823,5503,8191,16381,131071,524287]
private def pick22 (s : State) : Option Offer :=
  let tag := s.den%65521
  if tag=48919 then some (quoteOffer s 4194271 48069755 0 2 0 [(59,8),(61,25),(823,8),(16381,6),(524287,12)]) else 
  if tag=53395 then some (quoteOffer s 16777183 1004899381 0 2 0 [(59,31),(61,126),(127,52),(5503,46),(16381,120),(131071,69),(524287,17)]) else 
  if tag=45536 then some (quoteOffer s 7995391 70541557 0 2 0 [(61,9),(127,5),(16381,9),(131071,5),(524287,17)]) else 
  if tag=536 then some (quoteOffer s 4194271 139494165 0 4 0 [(61,140),(127,13),(5503,13),(16381,34),(131071,21),(524287,67)]) else 
  if tag=7381 then some (quoteOffer s 7995391 67373661 0 4 0 [(59,22),(61,17),(823,22),(16381,17),(524287,33),(4194271,17)]) else 
  if tag=16348 then some (quoteOffer s 16777183 264786533 0 2 0 [(61,34),(127,11),(5503,12),(16381,32),(4194271,32)]) else 
  if tag=38225 then some (quoteOffer s 16777183 119374345 0 2 0 [(61,15),(5503,6),(16381,15),(4194271,15)]) else 
  if tag=8153 then some (quoteOffer s 7995391 560652337 0 2 0 [(127,26),(16381,67),(131071,42),(524287,134),(7995391,141)]) else 
  if tag=28623 then some (quoteOffer s 33292033 1339097893 0 2 0 [(59,32),(61,60),(127,57),(5503,65),(16381,160),(131071,80)]) else 
  if tag=2523 then some (quoteOffer s 12430591 170709697 0 2 0 [(59,7),(127,6),(823,7),(5503,5),(16381,21),(524287,41),(4194271,21),(7995391,43)]) else 
  if tag=57407 then some (quoteOffer s 31981567 339122901 0 2 0 [(61,18),(127,14),(5503,14),(16381,41),(4194271,41)]) else 
  if tag=434 then some (quoteOffer s 16777183 290406809 0 2 0 [(61,37),(127,12),(5503,13),(16381,35),(4194271,35)]) else none
private def state23 : State := follow initial [11,31,43,59,61,127,823,5503,8191,16381,131071]
private def pick23 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=920 then some (quoteOffer s 2795521 15809941 0 2 0 [(59,17),(61,8),(131071,16)]) else 
  if tag=3924 then some (quoteOffer s 33548287 248231889 0 2 0 [(59,6),(127,8),(5503,6),(16381,8),(131071,15),(499711,16)]) else 
  if tag=4027 then some (quoteOffer s 33548287 624902849 0 2 0 [(59,16),(5503,16),(131071,38),(499711,40)]) else 
  if tag=1902 then some (quoteOffer s 5591041 483463921 0 2 0 [(61,242),(16381,58),(4194271,58)]) else none
private def state24 : State := follow initial [11,31,43,59,61,127,823,5503,8191]
private def pick24 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2763 then some (quoteOffer s 1048447 38687761 0 2 0 [(59,42),(823,92),(15493,79),(524287,148)]) else 
  if tag=1474 then some (quoteOffer s 1048573 47891965 0 2 0 [(59,52),(823,114),(15493,97),(524287,12),(1048447,92)]) else 
  if tag=2035 then some (quoteOffer s 1685503 20946861 0 2 0 [(59,23),(823,5),(15493,43),(1048447,40)]) else none
private def state25 : State := follow initial [11,31,43,61,79,127,191,1951,13183,131071]
private def state26 : State := follow initial [11,31,43,61,79,127,191,1951,13183,249727,524287]
private def state27 : State := follow initial [11,31,43,61,79,127,191,1951,15607,131071,210943,388111,499423,524287,3104887]
private def state28 : State := follow initial [11,31,43,61,79,127,191,1951,15607,131071,210943,388111,524287,776221,1048573,4194271]
private def state29 : State := follow initial [11,31,43,61,79,127,191,1951,15607,131071,210943]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3116 then some (quoteOffer s 1048573 28092361 0 2 0 [(79,44),(131071,27),(388111,37),(524287,7)]) else 
  if tag=235 then some (quoteOffer s 16777183 206456761 0 2 0 [(43,6),(131071,13),(210943,6),(388111,5),(499423,13),(2588671,10)]) else none
private def state30 : State := follow initial [11,31,43,61,79,127,191,1951,15607]
private def pick30 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=6752 then some (quoteOffer s 388111 1648063 524286 4 0 [(103,11),(43,13),(127,10),(15607,27)]) else 
  if tag=1509 then some (quoteOffer s 776221 6790839 0 4 0 [(79,21),(131071,13),(388111,18),(524287,52)]) else 
  if tag=1721 then some (quoteOffer s 1048573 24771145 0 2 0 [(79,39),(131071,24),(388111,32)]) else none
private def state31 : State := follow initial [11,31,43,61,79,127,191,1951,16273,130183]
private def pick31 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1905 then some (quoteOffer s 1048573 28516937 0 2 0 [(43,6),(1951,29),(131071,28),(388111,37),(524287,7)]) else none
private def state32 : State := follow initial [11,31,43,61,79,127,191,1951]
private def pick32 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2287 then some (quoteOffer s 1048573 10151089 0 2 0 [(43,5),(79,16),(1951,11),(13183,5),(388111,14)]) else 
  if tag=1844 then some (quoteOffer s 2588671 14554073 0 2 0 [(43,7),(1951,15),(13183,7),(388111,19)]) else 
  if tag=3051 then some (quoteOffer s 2588671 35312301 0 65536 0 [(43,552529),(1951,1158375),(13183,468090),(388111,1490701)]) else none
private def state33 : State := follow initial [11,31,43,61,79,127,191,5503,8191]
private def state34 : State := follow initial [11,31,43,61,79,127,257,631,4111]
private def state35 : State := follow initial [11,31,43,61,79,127,257,631,8191]
private def state36 : State := follow initial [11,31,43,61,79,127,257,823,1951,8191,15607,80263]
private def pick36 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=916 then some (quoteOffer s 524287 9029913 0 2 0 [(823,22),(8191,35),(524287,35)]) else none
private def state37 : State := follow initial [11,31,43,61,79,127,257,823,1951,8191,15607,131071,262111,263167]
private def pick37 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2593 then some (quoteOffer s 524287 17113837 0 2 0 [(79,39),(127,15),(823,41),(131071,17)]) else 
  if tag=3808 then some (quoteOffer s 1048573 18595657 0 2 0 [(79,43),(127,16),(823,45),(131071,18),(524287,5)]) else none
private def state38 : State := follow initial [11,31,43,61,79,127,257,823,1951,8191,15607,131071]
private def pick38 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1763 then some (quoteOffer s 499423 5208193 524286 2 0 [(79,12),(127,6),(823,13),(8191,20),(131071,5)]) else 
  if tag=1844 then some (quoteOffer s 524287 4487509 0 2 0 [(79,10),(127,5),(823,11),(8191,18),(131071,5)]) else 
  if tag=2021 then some (quoteOffer s 524287 4937105 0 2 0 [(79,10),(127,6),(823,12),(131071,5),(524287,19)]) else 
  if tag=2315 then some (quoteOffer s 524287 9855585 0 2 0 [(79,24),(127,7),(823,24),(8191,38),(131071,10),(524287,38)]) else 
  if tag=1999 then some (quoteOffer s 524287 4072993 0 2 0 [(823,10),(8191,16),(524287,16)]) else 
  if tag=3347 then some (quoteOffer s 524287 4034389 0 2 0 [(79,8),(127,5),(823,10),(8191,16),(524287,16)]) else 
  if tag=83 then some (quoteOffer s 524287 13115565 0 2 0 [(79,29),(127,13),(823,32),(131071,13),(524287,51)]) else 
  if tag=2256 then some (quoteOffer s 1048447 39248185 0 2 0 [(79,103),(127,21),(823,94),(8191,36),(131071,38),(524287,150)]) else 
  if tag=2149 then some (quoteOffer s 524287 12915017 0 2 0 [(79,29),(127,12),(823,31),(131071,13),(524287,50)]) else 
  if tag=2482 then some (quoteOffer s 524287 10531829 0 2 0 [(823,25),(8191,41),(131071,11),(524287,41)]) else 
  if tag=1753 then some (quoteOffer s 1048573 19083777 0 2 0 [(79,44),(127,17),(257,5),(823,46),(131071,19),(524287,5)]) else 
  if tag=848 then some (quoteOffer s 1048573 15500433 0 2 0 [(79,35),(127,14),(823,37),(131071,15),(1048447,30)]) else 
  if tag=2634 then some (quoteOffer s 1284223 24703789 0 2 0 [(79,41),(127,5),(257,7),(823,59),(131071,24)]) else 
  if tag=2026 then some (quoteOffer s 1284223 19013781 0 2 0 [(79,31),(823,46),(131071,19),(1048447,37)]) else none
private def state39 : State := follow initial [11,31,43,61,79,127,257,823,1951,8191,16381,80263,131071]
private def state40 : State := follow initial [11,31,43,61,79,127,257,823,1951,8191,16447,80263]
private def pick40 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1892 then some (quoteOffer s 524287 10070109 0 2 0 [(823,24),(8191,39),(524287,39)]) else 
  if tag=4075 then some (quoteOffer s 1048447 17372625 0 2 0 [(823,42),(1951,18),(131071,17),(1048447,34)]) else none
private def state41 : State := follow initial [11,31,43,61,79,127,257,823,1951,8191]
private def pick41 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1652 then some (quoteOffer s 263167 3625269 524286 2 0 [(79,7),(127,5),(823,9),(8191,14),(15607,30)]) else 
  if tag=2781 then some (quoteOffer s 524287 3576239 0 2 0 [(79,7),(127,5),(823,9),(8191,14),(524287,14)]) else 
  if tag=1900 then some (quoteOffer s 524287 5602117 0 4 0 [(79,23),(127,13),(823,27),(131071,11),(524287,43)]) else 
  if tag=135 then some (quoteOffer s 524287 5427553 0 2 0 [(79,11),(127,7),(823,13),(131071,6),(524287,21)]) else 
  if tag=1865 then some (quoteOffer s 524287 43938121 0 2 0 [(79,104),(127,34),(823,105),(131071,42),(524287,168)]) else none
private def state42 : State := follow initial [11,31,43,61,79,127,257,823,4111,8191,8221,10111,15493,16381]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1221 then some (quoteOffer s 524287 28626265 0 2 0 [(823,68),(8221,109),(10111,6),(15493,58),(524287,110)]) else none
private def state43 : State := follow initial [11,31,43,61,79,127,257]
private def pick43 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1985 then some (quoteOffer s 8191 30303 0 4 0 [(103,19),(79,24),(1951,16),(4111,30),(8191,15)]) else 
  if tag=3596 then some (quoteOffer s 10111 64139 0 256 0 [(61,1330),(127,791),(257,1997),(8191,2005)]) else none
private def state44 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061,6121,131071,210943,524287,783487]
private def pick44 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=78 then some (quoteOffer s 33292033 327175877 0 256 0 [(43,1227),(127,657),(487,657),(131071,2497),(210943,1083),(2588671,2023)]) else none
private def state45 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061,6121,131071,210943,524287,1048573]
private def state46 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061,6121,131071,210943,524287]
private def state47 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061,6121,131071,401287,524287,699007]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2827 then some (quoteOffer s 204504093 13088262073 2147483646 2 0 [(6121,17),(1048573,25),(82837471,20)]) else none
private def state48 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061,6121,131071,401287,524287]
private def state49 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061,6121,131071]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=286 then some (quoteOffer s 783487 12259625 0 2 0 [(103,17),(43,5),(79,21),(127,18),(487,15),(6121,16),(131071,12),(524287,47)]) else 
  if tag=1603 then some (quoteOffer s 783487 14131797 0 2 0 [(103,20),(79,22),(487,17),(6121,5),(131071,14),(524287,54)]) else 
  if tag=797 then some (quoteOffer s 1048573 9427651 0 2 0 [(103,13),(79,15),(487,12),(131071,9)]) else 
  if tag=3545 then some (quoteOffer s 1048573 18624245 0 2 0 [(103,26),(43,8),(79,41),(127,18),(487,22),(131071,18)]) else none
private def state50 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061,10111,15583,131071]
private def pick50 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2181 then some (quoteOffer s 4194271 530968873 0 2 0 [(10111,103),(524287,127),(699007,95),(4194271,64)]) else none
private def state51 : State := follow initial [11,31,43,61,79,127,383,487,1531,3061]
private def pick51 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3579 then some (quoteOffer s 524287 2543303 0 2 0 [(103,8),(43,11),(127,8),(6121,13),(524287,10)]) else 
  if tag=2890 then some (quoteOffer s 131071 966339 524286 2 0 [(103,19),(487,5),(8191,15)]) else 
  if tag=2961 then some (quoteOffer s 524287 7647957 0 2 0 [(43,19),(79,13),(127,26),(6121,40),(524287,30)]) else 
  if tag=1124 then some (quoteOffer s 524287 5487497 0 2 0 [(43,14),(79,10),(127,18),(6121,29),(401287,28),(524287,21)]) else none
private def state52 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,10111,13183,48991,262111]
private def pick52 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=144 then some (quoteOffer s 3348481 545079337 0 2 0 [(127,82),(487,56),(10111,106),(13183,115),(48991,87)]) else 
  if tag=2745 then some (quoteOffer s 2795521 53054333 0 2 0 [(487,9),(10111,11),(13183,9),(48991,9),(524287,13),(1397761,5)]) else none
private def state53 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,10111,15583,48991,131071,210943,524287,1048447]
private def pick53 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3738 then some (quoteOffer s 1994623 28051969 0 2 0 [(10111,6),(48991,5),(131071,27),(524287,7),(1048447,54),(1397761,41)]) else none
private def state54 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,10111,15583,48991,131071]
private def pick54 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2716 then some (quoteOffer s 524287 6222385 0 256 0 [(127,1140),(5503,1140),(8191,3039),(15583,1598),(131071,760)]) else 
  if tag=3457 then some (quoteOffer s 524287 4750781 0 2 0 [(127,7),(5503,7),(8191,19),(15583,10),(131071,5),(524287,19)]) else 
  if tag=606 then some (quoteOffer s 1048573 9732223 0 2 0 [(127,14),(5503,14),(15583,20),(131071,10)]) else 
  if tag=1201 then some (quoteOffer s 524287 48471541 0 2 0 [(103,23),(127,62),(5503,78),(10111,10),(15583,98),(48991,8),(131071,47),(524287,185)]) else 
  if tag=2215 then some (quoteOffer s 4194271 62331391 0 2 0 [(10111,13),(48991,10),(524287,15)]) else 
  if tag=68 then some (quoteOffer s 1048573 74599165 0 16 0 [(103,290),(127,753),(5503,956),(10111,116),(15583,1197),(48991,96),(131071,570),(524287,143)]) else 
  if tag=1081 then some (quoteOffer s 1048573 24667885 0 2 0 [(127,36),(5503,36),(10111,5),(15583,50),(131071,24)]) else 
  if tag=2493 then some (quoteOffer s 4194271 188241709 0 2 0 [(10111,37),(48991,31),(524287,45),(4194271,23)]) else none
private def state55 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,10111]
private def pick55 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2932 then some (quoteOffer s 195967 4020389 524286 2 0 [(127,6),(1531,6),(5503,6),(8191,62)]) else 
  if tag=1045 then some (quoteOffer s 195967 2533233 524286 2 0 [(103,49),(8191,39),(15583,6)]) else 
  if tag=4035 then some (quoteOffer s 131071 11998273 524286 2 0 [(8191,184),(52321,29),(131071,12)]) else 
  if tag=2973 then some (quoteOffer s 210943 3680361 524286 2 0 [(127,6),(5503,6),(8191,57),(15583,8)]) else 
  if tag=2221 then some (quoteOffer s 524287 6223051 0 2 0 [(127,9),(5503,9),(15583,13),(524287,24)]) else none
private def state56 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,13183,15583,16381]
private def pick56 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2920 then some (quoteOffer s 1431308287 17928198469 2147483646 2 0 [(127,17),(5503,25),(1994623,18)]) else none
private def state57 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,15583,16273,16381,131071,195967,524287,1048573]
private def pick57 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2135 then some (quoteOffer s 2132544103 15538940773 2147483646 2 0 [(127,15),(5503,22),(15583,5),(16273,5),(195967,6),(1048573,29)]) else 
  if tag=1452 then some (quoteOffer s 2132544103 15386480861 2147483646 2 0 [(127,15),(5503,22),(15583,6),(195967,6),(1048573,29)]) else 
  if tag=103 then some (quoteOffer s 2147483647 14184225807 0 2 0 [(127,14),(5503,20),(15583,5),(16273,5),(195967,5)]) else 
  if tag=3602 then some (quoteOffer s 2147483647 15602641017 0 2 0 [(127,15),(5503,22),(15583,5),(16273,5),(195967,6)]) else 
  if tag=3949 then some (quoteOffer s 2147483647 18688629237 0 2 0 [(127,18),(5503,26),(15583,6),(16273,7),(195967,7)]) else none
private def state58 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,15583,16273,16381]
private def pick58 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2063 then some (quoteOffer s 524287 11951097 0 2 0 [(127,18),(1531,16),(5503,18),(15583,24),(524287,46)]) else 
  if tag=1740 then some (quoteOffer s 524287 13165273 0 16 0 [(127,151),(1531,135),(5503,151),(15583,212),(131071,101),(524287,402)]) else 
  if tag=311 then some (quoteOffer s 16777183 278749369 0 2 0 [(16273,34),(16381,34),(131071,17),(1397761,25)]) else 
  if tag=1937 then some (quoteOffer s 4194271 84677885 0 2 0 [(127,5),(16273,11),(16381,11),(131071,6),(524287,21)]) else 
  if tag=809 then some (quoteOffer s 16777183 341941689 0 4 0 [(127,21),(16273,83),(16381,82),(1994623,11),(4194271,82)]) else 
  if tag=1251 then some (quoteOffer s 1078411903 16115106121 2147483646 2 0 [(127,19),(1531,21),(5503,27)]) else 
  if tag=2759 then some (quoteOffer s 2147483647 13025639811 0 2 0 [(127,13),(1531,17),(5503,19)]) else none
private def state59 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191,15583]
private def pick59 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1588 then some (quoteOffer s 1048573 7863801 0 2 0 [(79,13),(15583,16),(52321,19),(131071,8)]) else 
  if tag=3292 then some (quoteOffer s 1048573 19356745 0 2 0 [(79,30),(15583,39),(52321,47),(131071,19)]) else none
private def state60 : State := follow initial [11,31,43,61,79,127,383,487,1531,5503,8191]
private def state61 : State := follow initial [11,31,43,61,79,127,383,487,1531]
private def state62 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,210943,3995647,50145301]
private def state63 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,210943,3995647]
private def state64 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,210943,4194271,33554167,50145301,255721471]
private def state65 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,210943,4194271,33554167,50145301,290257567]
private def state66 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,210943,4194271,33554167,72564391]
private def state67 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,210943,4194271,33554167]
private def pick67 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3283 then some (quoteOffer s 200581207 1345236569 0 2 0 [(43,10),(127,6),(631,6),(1951,22),(210943,10),(33554167,6)]) else none
private def state68 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,210943]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3914 then some (quoteOffer s 72564391 1343699913 0 2 0 [(43,10),(127,6),(631,65),(1951,25),(3061,14),(8191,14),(210943,10)]) else 
  if tag=2173 then some (quoteOffer s 7928863 209502041 0 2 0 [(43,9),(631,11),(3061,9),(8191,11),(131071,13),(210943,6)]) else 
  if tag=2547 then some (quoteOffer s 82706431 2479256297 2147483646 2 0 [(127,12),(631,18),(1951,45),(50145301,25),(72564391,5)]) else 
  if tag=1152 then some (quoteOffer s 82706431 1308895837 0 16 0 [(43,73),(1951,164),(210943,73),(50145301,105)]) else none
private def state69 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,519943,524287]
private def pick69 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2617 then some (quoteOffer s 2147205121 20109783493 2147483646 2 0 [(127,19),(131071,5),(1048573,38)]) else none
private def state70 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,524287,566911]
private def state71 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,524287,699007,1048447,2096893,4194271]
private def pick71 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1971 then some (quoteOffer s 68149969981 713848704923 0 2 0 [(103,14),(631,9),(3061,9),(699007,9),(4091543551,22)]) else none
private def state72 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,524287,699007,1048447]
private def pick72 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=518 then some (quoteOffer s 16777183 296377549 0 2 0 [(103,22),(631,15),(1951,13),(3061,13),(131071,18),(524287,6),(699007,53)]) else 
  if tag=4002 then some (quoteOffer s 9848647 78677991 0 2 0 [(103,6),(524287,19),(699007,15),(4194271,10)]) else 
  if tag=1871 then some (quoteOffer s 16777183 309922353 0 4 0 [(103,50),(631,30),(3061,12),(524287,11),(699007,111),(4194271,74)]) else 
  if tag=3940 then some (quoteOffer s 22368223 190185267 0 2 0 [(103,15),(631,10),(1951,8),(3061,8),(131071,12)]) else 
  if tag=961 then some (quoteOffer s 9848647 176963021 0 2 0 [(103,14),(3061,5),(524287,43),(699007,32),(4194271,22)]) else 
  if tag=119 then some (quoteOffer s 22368223 201486543 0 2 0 [(103,16),(631,10),(3061,5),(4194271,25)]) else 
  if tag=3366 then some (quoteOffer s 22368223 483048129 0 2 0 [(103,36),(631,24),(1951,22),(3061,19),(131071,29)]) else 
  if tag=1475 then some (quoteOffer s 22368223 1560283945 0 2 0 [(103,134),(631,76),(3061,22),(4194271,187)]) else none
private def state73 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,524287,699007,1048573]
private def pick73 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10642 then some (quoteOffer s 22368223 154892403 0 2 0 [(103,12),(631,8),(3061,7),(8191,7),(4194271,19)]) else 
  if tag=14517 then some (quoteOffer s 22368223 374641429 0 2 0 [(103,28),(631,19),(3061,15),(8191,15),(4194271,45)]) else none
private def state74 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,524287,1048447,1048573,2096893]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3236 then some (quoteOffer s 9848647 98306199 0 2 0 [(103,8),(43,18),(127,18),(4194271,12)]) else 
  if tag=75 then some (quoteOffer s 22368253 474090801 0 2 0 [(103,40),(631,23),(3061,8),(4194271,57)]) else none
private def state75 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071,524287,1048447]
private def pick75 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2946 then some (quoteOffer s 2522263 20207409 0 2 0 [(103,6),(43,6),(127,7),(631,5),(1951,21),(131071,20),(524287,5)]) else 
  if tag=575 then some (quoteOffer s 3995647 25874373 0 2 0 [(103,7),(43,8),(127,9),(631,6),(1951,7),(131071,25),(524287,7)]) else 
  if tag=3157 then some (quoteOffer s 2522263 22459913 0 4 0 [(43,9),(127,11),(631,9),(1951,45),(131071,43),(524287,11)]) else none
private def state76 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,131071]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2429 then some (quoteOffer s 699007 7938793 0 4 0 [(103,13),(1951,16),(3061,13),(8191,61),(131071,16)]) else 
  if tag=1196 then some (quoteOffer s 1048573 14052087 0 2 0 [(103,12),(43,5),(127,5),(1951,15),(3061,12),(8191,5),(131071,14)]) else 
  if tag=2457 then some (quoteOffer s 566911 65961973 0 2 0 [(127,12),(631,14),(1951,67),(8191,252),(131071,63)]) else 
  if tag=2713 then some (quoteOffer s 54001663 2984797441 2147483646 2 0 [(103,25),(43,6),(127,12),(631,145),(131071,178),(249727,94)]) else 
  if tag=2201 then some (quoteOffer s 2522263 20206345 0 2 0 [(103,7),(43,5),(127,7),(631,5),(1951,21),(8191,6),(131071,20)]) else 
  if tag=1243 then some (quoteOffer s 2522263 22458469 0 4 0 [(43,9),(127,11),(631,9),(1951,45),(131071,43)]) else none
private def state77 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,210943]
private def pick77 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2708 then some (quoteOffer s 699007 13289013 0 2 0 [(1951,14),(8191,51),(524287,51)]) else none
private def state78 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061,8191,249727]
private def pick78 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=766 then some (quoteOffer s 699007 5920447 0 2 0 [(103,5),(3061,5),(8191,23),(524287,23)]) else 
  if tag=1136 then some (quoteOffer s 54001663 501037085 0 2 0 [(103,8),(631,25),(249727,16)]) else none
private def state79 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,3061]
private def pick79 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3804 then some (quoteOffer s 524287 7434549 0 2 0 [(103,19),(43,34),(127,22),(1951,8),(3061,6),(8191,29),(524287,29)]) else 
  if tag=2782 then some (quoteOffer s 524287 8147277 0 2 0 [(43,24),(127,24),(1951,9),(8191,32),(524287,32)]) else none
private def state80 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,195967,499423,524287,1048447,16777183,63926143,199102471,398204941,137422045183]
private def state81 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,195967,499423,524287,1048447,16777183,63926143]
private def pick81 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1121 then some (quoteOffer s 2885156863 26667786519 0 4 0 [(127,51),(1048447,25),(63926143,27)]) else 
  if tag=976 then some (quoteOffer s 2885156863 255251084233 0 65536 0 [(127,7850981),(13183,548950),(1048447,3895302),(63926143,4088736)]) else none
private def state82 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,195967,499423,524287,1048447]
private def pick82 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2590 then some (quoteOffer s 63926143 1062888313 0 2 0 [(127,9),(631,52),(131071,64),(195967,13)]) else none
private def state83 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,195967,499423,524287]
private def pick83 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3216 then some (quoteOffer s 63926143 1061418989 0 2 0 [(127,9),(631,52),(131071,64),(195967,13)]) else 
  if tag=100 then some (quoteOffer s 428605663 6763567723 2147483646 2 0 [(5503,10),(8191,7),(131071,7),(195967,5),(1048573,13)]) else none
private def state84 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,195967,524287,1048447]
private def state85 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,195967]
private def pick85 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=877 then some (quoteOffer s 524287 16173933 0 2 0 [(127,26),(5503,21),(8191,62),(13183,10),(131071,16)]) else none
private def state86 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524221,524287,3135487,16777183,63926143,82706431,100335583,2147483647]
private def pick86 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=783 then some (quoteOffer s 274842779647 9672197720561 0 4 0 [(127,22),(5503,64),(13183,67),(131071,71),(524221,35),(16777183,42),(63926143,19),(82706431,29)]) else 
  if tag=1907 then some (quoteOffer s 884583096703 56929664616781 0 2 0 [(127,5),(5503,95),(13183,91),(131071,208),(524221,5),(16777183,17),(63926143,45),(82706431,85)]) else 
  if tag=2643 then some (quoteOffer s 877784465407 15269818551585 0 2 0 [(5503,25),(13183,23),(131071,56),(16777183,5),(63926143,14),(82706431,23)]) else 
  if tag=2192 then some (quoteOffer s 877784465407 17839055989169 0 2 0 [(13183,22),(131071,65),(63926143,22),(82706431,27),(738598704391,13)]) else 
  if tag=1500 then some (quoteOffer s 1099503239167 31479645201953 0 2 0 [(13183,38),(63926143,38),(82706431,47),(738598704391,22)]) else none
private def state87 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524221,524287,3135487,16777183,63926143,82706431,100335583,2885156863,8182546303]
private def state88 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524221,524287,3135487,16777183,63926143,82706431,100335583]
private def pick88 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3802 then some (quoteOffer s 738598704391 6452917104977 0 2 0 [(5503,10),(13183,9),(131071,24),(63926143,7),(82706431,10)]) else none
private def state89 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524221,524287,3135487,16777183]
private def pick89 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1365 then some (quoteOffer s 796413697 7626754593 2147483646 2 0 [(127,10),(5503,12),(524221,6)]) else none
private def state90 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524221,524287,4194271,13393927]
private def state91 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524221,524287]
private def pick91 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3226 then some (quoteOffer s 63926143 899971209 0 2 0 [(631,44),(131071,54),(3135487,36)]) else 
  if tag=2733 then some (quoteOffer s 30913951 493577493 0 4 0 [(127,18),(631,48),(1531,37),(5503,23),(13183,13),(499423,62),(4194271,118)]) else 
  if tag=4085 then some (quoteOffer s 13393927 116942029 0 2 0 [(631,9),(1531,7),(131071,7),(499423,8),(524287,28)]) else 
  if tag=3989 then some (quoteOffer s 33554167 741456053 0 2 0 [(127,13),(631,36),(1531,29),(5503,16),(13183,10),(499423,47)]) else none
private def state92 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524287,1048573,1397761,2795521,4194271,33554167,63926143,82706431]
private def pick92 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1047 then some (quoteOffer s 2147483647 157589593585 0 2 0 [(1531,219),(13183,26),(2795521,111),(63926143,78)]) else none
private def state93 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524287,1048573,1397761,2795521,4194271,33554167]
private def pick93 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3696 then some (quoteOffer s 167017422 40084181605 2147483646 2 0 [(1531,55),(13183,9),(1048573,75),(33554167,150)]) else 
  if tag=1367 then some (quoteOffer s 357826687 9702688933 2147483646 2 0 [(1048573,19),(2795521,7),(33554167,37),(63926143,5),(161465383,31)]) else 
  if tag=176 then some (quoteOffer s 357826687 4402017475 2147483646 4 0 [(1048573,17),(33554167,33),(161465383,28)]) else none
private def state94 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423,524287,1048573,1397761]
private def pick94 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=594 then some (quoteOffer s 44728351 817621013 0 2 0 [(631,40),(499423,52),(3135487,33)]) else 
  if tag=2031 then some (quoteOffer s 30913951 674409013 0 2 0 [(631,33),(1531,9),(13183,9),(131071,41),(499423,43)]) else none
private def state95 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,499423]
private def pick95 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=360 then some (quoteOffer s 524287 9452595 0 2 0 [(127,15),(631,6),(1531,14),(5503,13),(13183,6),(131071,10)]) else none
private def state96 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607,131071,262111,524221,524287,1048573]
private def pick96 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1276 then some (quoteOffer s 5193107 415448665 0 2 0 [(631,21),(1397761,38),(3135487,17),(4194271,50)]) else none
private def state97 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,15607]
private def pick97 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1077 then some (quoteOffer s 262111 4072769 524286 2 0 [(127,6),(1531,6),(5503,6),(8191,16),(15607,33)]) else 
  if tag=3323 then some (quoteOffer s 524287 4970929 0 2 0 [(127,8),(1531,7),(5503,8),(8191,19),(131071,5)]) else 
  if tag=263 then some (quoteOffer s 524287 10808493 0 2 0 [(127,17),(631,7),(1531,17),(5503,15),(8191,42),(13183,7),(131071,11),(524287,42)]) else 
  if tag=3502 then some (quoteOffer s 524287 9245649 0 2 0 [(127,14),(631,6),(1531,14),(5503,13),(13183,6),(131071,9)]) else 
  if tag=887 then some (quoteOffer s 1048573 10169649 0 16 0 [(127,125),(631,49),(1531,121),(5503,109),(13183,49),(131071,78)]) else 
  if tag=3879 then some (quoteOffer s 1048447 14333529 0 2 0 [(127,23),(631,8),(1531,22),(5503,19),(13183,9),(131071,14),(524287,55)]) else 
  if tag=2369 then some (quoteOffer s 524287 4615757 0 2 0 [(127,7),(5503,7),(8191,18),(524287,18)]) else 
  if tag=3210 then some (quoteOffer s 1048573 78270289 0 16 0 [(127,1068),(631,270),(1531,1028),(5503,725),(13183,373),(131071,598)]) else 
  if tag=2416 then some (quoteOffer s 1048573 8484929 0 16 0 [(127,102),(631,43),(1531,98),(5503,93),(13183,41),(131071,65),(1048447,130)]) else 
  if tag=2297 then some (quoteOffer s 1397761 10396991 0 2 0 [(127,7),(631,7),(1531,16),(13183,7),(131071,10),(1048447,20)]) else 
  if tag=1399 then some (quoteOffer s 1397761 68248369 0 2 0 [(631,30),(1531,112),(131071,66),(499423,5),(1048447,131),(1397761,98)]) else none
private def state98 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,16381,131071,195967,249727,524287,1048573,1397761,2795521,67108351]
private def state99 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,16381,131071,195967,249727,524287,1048573,1397761]
private def pick99 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2519 then some (quoteOffer s 33548287 1555500325 0 4 0 [(631,151),(195967,20),(249727,98),(1397761,279),(4194271,371)]) else none
private def state100 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,13183,16381]
private def pick100 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1923 then some (quoteOffer s 524287 7253349 0 16 0 [(127,85),(1951,59),(5503,82),(13183,35),(131071,56),(524287,222)]) else 
  if tag=3637 then some (quoteOffer s 524287 6141241 0 2 0 [(127,9),(631,5),(1531,9),(5503,9),(131071,6),(524287,24)]) else 
  if tag=2190 then some (quoteOffer s 802668511 17998903921 2147483646 2 0 [(127,22),(631,5),(5503,29),(16381,5)]) else none
private def state101 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,16381,48991,131071,499423,524287,4194271,4534471,16777183,63926143,2147483647,2321649151]
private def state102 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,16381,48991,131071,499423,524287,4194271,4534471,25083391,63926143]
private def state103 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,16381,48991,131071,499423,524287,4194271,4534471,25083391]
private def pick103 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3531 then some (quoteOffer s 802668511 5661824139 2147483646 2 0 [(127,6),(4534471,10),(33554167,22)]) else 
  if tag=2016 then some (quoteOffer s 802668511 13748027461 2147483646 16 0 [(127,104),(631,33),(16381,33),(4534471,190),(33554167,410)]) else none
private def state104 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,16381,48991,131071,499423,524287,4194271,4534471,33548287,33554167,63926143]
private def pick104 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=466 then some (quoteOffer s 42337938193 1046947336897 0 16 0 [(127,221),(631,181),(48991,438),(524287,110),(4534471,263)]) else 
  if tag=1816 then some (quoteOffer s 8182546303 1159011971737 0 2 0 [(631,82),(48991,46),(33548287,29),(33554167,53),(2321649151,250)]) else none
private def state105 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,16381,48991,131071,499423,524287,4194271,4534471]
private def pick105 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1469 then some (quoteOffer s 4643298301 75765132121 0 2 0 [(127,17),(631,12),(16381,27),(48991,22),(63926143,38),(2321649151,17)]) else none
private def state106 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,16381,48991,131071,524287,1048573,1397761,2795521,4194271,5591041,25083391]
private def state107 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,16381,48991,131071]
private def pick107 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1688 then some (quoteOffer s 4534471 82137429 0 256 0 [(103,1293),(127,575),(5503,1026),(16381,1254),(48991,1677),(131071,689),(499423,658),(524287,2507)]) else 
  if tag=3078 then some (quoteOffer s 4194271 255925553 0 2 0 [(127,8),(16381,31),(48991,41),(499423,17),(4194271,31)]) else 
  if tag=1303 then some (quoteOffer s 25083391 148014957 0 16 0 [(103,88),(127,36),(631,58),(16381,142),(499423,75),(4194271,142)]) else 
  if tag=1649 then some (quoteOffer s 4194271 637805953 0 2 0 [(127,20),(16381,77),(48991,102),(524287,153),(4194271,77)]) else 
  if tag=2817 then some (quoteOffer s 16777183 253843501 0 2 0 [(127,12),(631,13),(16381,31),(48991,41),(131071,20),(499423,16),(4534471,7)]) else 
  if tag=1472 then some (quoteOffer s 33548287 185136477 0 16 0 [(103,110),(127,45),(631,72),(16381,45),(499423,93),(4194271,177)]) else 
  if tag=1230 then some (quoteOffer s 25083391 330395485 0 2 0 [(127,10),(631,16),(16381,40),(499423,21),(4194271,40)]) else 
  if tag=1973 then some (quoteOffer s 25083391 156525101 0 2 0 [(127,8),(631,8),(16381,19),(131071,12),(499423,10),(4534471,5)]) else 
  if tag=1572 then some (quoteOffer s 25083391 1025640025 0 2 0 [(103,76),(127,31),(631,50),(16381,123),(499423,65),(524287,14),(4194271,123),(25083391,6)]) else 
  if tag=3647 then some (quoteOffer s 25083391 146651925 0 16 0 [(103,87),(631,57),(16381,140),(2795521,53),(4194271,140)]) else 
  if tag=343 then some (quoteOffer s 5591041 120366803 0 2 0 [(103,9),(631,6),(16381,15),(48991,20),(131071,8)]) else 
  if tag=3224 then some (quoteOffer s 33548287 438285769 0 2 0 [(127,14),(631,22),(16381,14),(499423,28),(4194271,53)]) else 
  if tag=3202 then some (quoteOffer s 33548287 1334711833 0 2 0 [(103,99),(127,41),(631,65),(16381,41),(499423,84),(4194271,160),(25083391,7)]) else 
  if tag=3532 then some (quoteOffer s 25083391 1186550149 0 2 0 [(127,36),(631,58),(16381,142),(499423,75),(4194271,142),(25083391,6)]) else 
  if tag=3263 then some (quoteOffer s 25083391 370914621 0 2 0 [(127,17),(631,18),(16381,45),(131071,28),(499423,24),(4534471,11)]) else 
  if tag=2028 then some (quoteOffer s 33548287 423372597 0 2 0 [(103,32),(631,21),(499423,27),(4194271,51)]) else 
  if tag=3957 then some (quoteOffer s 25083391 343513229 0 4 0 [(103,51),(631,34),(16381,82),(2795521,31),(4194271,82)]) else 
  if tag=3188 then some (quoteOffer s 33548287 1571543353 0 2 0 [(103,117),(127,5),(631,77),(499423,99),(4194271,188),(25083391,8)]) else none
private def state108 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,26161,48991,52321,131071,262111,499423,524287,4194271]
private def state109 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,26161,48991,52321,131071,262111,499423]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=515 then some (quoteOffer s 16777183 364705425 0 2 0 [(631,18),(48991,59),(131071,22),(499423,23),(6697087,7)]) else none
private def state110 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,26161,48991,52321,131071,262111,524221,524287,4194271,6697087,16777183]
private def state111 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607,26161,48991,52321]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=757 then some (quoteOffer s 524287 38426209 0 2 0 [(8191,147),(48991,7),(52321,92),(131071,37),(524287,147)]) else 
  if tag=371 then some (quoteOffer s 1048573 24318685 0 2 0 [(52321,59),(131071,24),(524287,6),(1048447,47)]) else 
  if tag=3319 then some (quoteOffer s 16777183 281119841 0 2 0 [(631,14),(48991,45),(52321,42),(4194271,34)]) else none
private def state112 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503,8191,15607]
private def pick112 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3602 then some (quoteOffer s 131071 1320359 524286 4 0 [(8191,41),(15607,22)]) else 
  if tag=1620 then some (quoteOffer s 195967 1260311 524286 2 0 [(8191,20),(15607,11)]) else 
  if tag=3409 then some (quoteOffer s 210943 4049821 524286 2 0 [(103,16),(127,6),(631,16),(5503,6),(15607,33)]) else 
  if tag=1181 then some (quoteOffer s 195967 3068841 524286 2 0 [(8191,47),(15607,25),(52321,8)]) else none
private def state113 : State := follow initial [11,31,43,61,79,127,383,631,1531,1951,5503]
private def state114 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,499711,524287]
private def pick114 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3422 then some (quoteOffer s 16777183 390674021 0 2 0 [(631,19),(97927,32),(499711,25),(4194271,47)]) else 
  if tag=3825 then some (quoteOffer s 33554167 551079745 0 2 0 [(631,27),(97927,44),(499711,35)]) else 
  if tag=708 then some (quoteOffer s 33554167 2080317613 0 2 0 [(631,101),(97927,166),(499711,131),(3348481,5),(33554167,8)]) else none
private def state115 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447,1048573,2096893,3348481]
private def pick115 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=784 then some (quoteOffer s 536866807 5890715585 2147483646 2 0 [(5503,9),(1048573,11),(3348481,14)]) else none
private def state116 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447,1048573,2096893,4194271,13393927,33554167]
private def state117 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447,1048573,2096893]
private def pick117 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2056 then some (quoteOffer s 42967423 732063921 0 2 0 [(61,24),(127,24),(631,36),(97927,59)]) else 
  if tag=913 then some (quoteOffer s 15990781 514558433 0 2 0 [(127,18),(631,25),(97927,42),(131071,45)]) else none
private def state118 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447,1397761,2096893,2795521,5591041]
private def state119 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447,1397761,2096893,2795521,7995391]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3821 then some (quoteOffer s 50138623 701210605 0 2 0 [(631,34),(131071,42),(2795521,32),(7995391,11)]) else 
  if tag=2435 then some (quoteOffer s 82706431 1468330385 0 2 0 [(631,18),(131071,18),(2795521,66),(7995391,23)]) else 
  if tag=2731 then some (quoteOffer s 50138623 2549294209 2147483646 2 0 [(631,124),(131071,152),(524287,8),(2795521,114),(7995391,40)]) else 
  if tag=4037 then some (quoteOffer s 89456671 2316225737 2147483646 2 0 [(631,29),(131071,29),(2795521,26),(7995391,37)]) else 
  if tag=917 then some (quoteOffer s 82706431 6063304441 2147483646 2 0 [(631,6),(13183,5),(97927,7),(2795521,272),(7995391,95),(67108351,46)]) else 
  if tag=897 then some (quoteOffer s 89456671 1781896721 0 2 0 [(2795521,20),(7995391,28)]) else 
  if tag=1172 then some (quoteOffer s 89456671 1454999473 0 2 0 [(2795521,17),(7995391,23),(67108351,11)]) else 
  if tag=162 then some (quoteOffer s 89456671 4904117433 2147483646 2 0 [(7995391,77),(67108351,37)]) else none
private def state120 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447,1397761,2096893,2795521]
private def pick120 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1677 then some (quoteOffer s 16777183 167251747 0 16 0 [(61,168),(631,65),(97927,107),(131071,80),(2795521,60)]) else 
  if tag=682 then some (quoteOffer s 31981567 222772117 0 2 0 [(631,11),(97927,18),(131071,14),(2795521,10)]) else 
  if tag=3600 then some (quoteOffer s 31981567 539491889 0 2 0 [(631,27),(97927,44),(131071,33),(2795521,25)]) else none
private def state121 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447,1397761,2795521,4194271]
private def pick121 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2822 then some (quoteOffer s 16777183 133878497 0 2 0 [(61,17),(631,7),(97927,11),(4194271,16)]) else 
  if tag=1853 then some (quoteOffer s 16777183 334485029 0 2 0 [(61,42),(631,17),(97927,27),(4194271,40)]) else 
  if tag=1193 then some (quoteOffer s 15990781 827506729 0 2 0 [(631,41),(97927,67),(524287,198),(2795521,38),(4194271,99)]) else none
private def state122 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071,524287,1048447]
private def pick122 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=8736 then some (quoteOffer s 2096893 49184013 0 2 0 [(61,25),(127,30),(13183,30),(131071,47),(524287,12)]) else 
  if tag=409 then some (quoteOffer s 2795521 223511389 0 2 0 [(61,124),(631,11),(13183,16),(97927,18),(131071,214),(524287,54),(1397761,20)]) else 
  if tag=10854 then some (quoteOffer s 3348481 67057625 0 2 0 [(61,34),(127,11),(13183,10),(97927,6),(131071,64),(524287,16)]) else 
  if tag=11777 then some (quoteOffer s 44728351 666140333 0 2 0 [(61,6),(631,33),(97927,54),(131071,40)]) else 
  if tag=1982 then some (quoteOffer s 6433303 134031349 0 2 0 [(61,68),(631,7),(97927,11),(131071,8),(524287,32),(1397761,12)]) else 
  if tag=7051 then some (quoteOffer s 5591041 55861543 0 2 0 [(61,30),(13183,6),(97927,5),(524287,14)]) else 
  if tag=7817 then some (quoteOffer s 4194271 442134145 0 2 0 [(61,222),(127,71),(631,22),(5503,16),(13183,62),(97927,36),(4194271,53)]) else 
  if tag=15242 then some (quoteOffer s 16777183 111590027 0 2 0 [(61,14),(631,6),(97927,9),(1397761,10),(4194271,14)]) else 
  if tag=7125 then some (quoteOffer s 7995391 134020793 0 2 0 [(61,17),(631,7),(5503,7),(97927,11),(4194271,16)]) else 
  if tag=13777 then some (quoteOffer s 6433303 148920689 0 2 0 [(61,75),(631,8),(97927,12),(131071,9),(524287,36)]) else 
  if tag=7007 then some (quoteOffer s 50138623 409258937 0 2 0 [(631,20),(131071,25)]) else 
  if tag=422 then some (quoteOffer s 16777183 354655541 0 2 0 [(631,18),(97927,29),(1397761,32),(4194271,43)]) else 
  if tag=4505 then some (quoteOffer s 16777183 342784229 0 2 0 [(631,17),(97927,28),(1397761,31),(4194271,41),(7995391,6)]) else 
  if tag=11351 then some (quoteOffer s 16777183 267692609 0 2 0 [(61,34),(631,13),(97927,22),(1397761,24),(4194271,32)]) else 
  if tag=6801 then some (quoteOffer s 33554167 234127681 0 2 0 [(631,12),(97927,19),(1397761,21)]) else none
private def state123 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,97927,131071]
private def pick123 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3059 then some (quoteOffer s 524287 51609229 0 2 0 [(61,26),(127,88),(5503,61),(8191,197),(13183,31),(97927,5),(131071,50)]) else 
  if tag=999 then some (quoteOffer s 1048573 96245401 0 2 0 [(61,49),(127,165),(631,5),(5503,111),(13183,58),(97927,8),(131071,92),(524287,23)]) else 
  if tag=3064 then some (quoteOffer s 44728351 601288781 0 2 0 [(61,5),(631,30),(97927,48),(131071,36)]) else 
  if tag=2676 then some (quoteOffer s 4194271 134059081 0 4 0 [(61,135),(127,41),(631,13),(5503,13),(13183,40),(97927,22),(4194271,32)]) else 
  if tag=2389 then some (quoteOffer s 50138623 495334785 0 2 0 [(631,24),(131071,30),(499711,31),(2795521,23)]) else 
  if tag=1641 then some (quoteOffer s 4194271 136028311 0 4 0 [(631,14),(97927,22),(499711,18),(1397761,25),(4194271,33)]) else 
  if tag=223 then some (quoteOffer s 5591041 502354297 0 2 0 [(61,280),(631,25),(13183,33),(97927,41),(2795521,23),(4194271,60)]) else 
  if tag=2668 then some (quoteOffer s 5591041 351263741 0 2 0 [(631,17),(97927,29),(499711,22),(4194271,42)]) else 
  if tag=135 then some (quoteOffer s 50138623 574109869 0 16 0 [(631,223),(131071,274),(499711,288),(2795521,206)]) else none
private def state124 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,131071,262111,391711,499711,524221,524287,783421,1048573,4194271,6267367,33554167,63963007]
private def pick124 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1372 then some (quoteOffer s 2130434143 61807631245 2147483646 16 0 [(127,465),(631,95),(5503,686),(1048573,922),(33554167,85)]) else none
private def state125 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,131071,262111,391711,499711,524221,524287,783421,1048573,4194271,6267367,33554167,82706431,200555743]
private def state126 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,131071,262111,391711,499711,524221,524287,783421,1397761]
private def pick126 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3837 then some (quoteOffer s 33554167 2672710669 2147483646 2 0 [(631,130),(499711,168),(524287,9),(2795521,120)]) else 
  if tag=3519 then some (quoteOffer s 16777183 267810499 0 2 0 [(631,13),(131071,16),(499711,17)]) else 
  if tag=6 then some (quoteOffer s 16777183 237163149 0 2 0 [(631,12),(131071,15),(499711,15),(2795521,11),(6267367,5)]) else 
  if tag=3949 then some (quoteOffer s 63963007 733571329 0 2 0 [(631,36),(131071,44),(2795521,33),(6267367,15)]) else 
  if tag=2214 then some (quoteOffer s 16777183 175169637 0 256 0 [(631,1085),(499711,1403),(1397761,2006),(4194271,2673)]) else 
  if tag=1356 then some (quoteOffer s 67108351 856334097 0 2 0 [(631,42),(131071,11),(2795521,39),(6267367,18),(63963007,27)]) else 
  if tag=3975 then some (quoteOffer s 82706431 509423001 0 2 0 [(2795521,23),(6267367,11),(63963007,16)]) else none
private def state127 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183,131071,262111,391711,499711,524221]
private def pick127 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3549 then some (quoteOffer s 783421 24178637 0 2 0 [(127,40),(5503,30),(13183,15),(131071,24),(783421,16)]) else 
  if tag=391 then some (quoteOffer s 3348481 62796117 0 2 0 [(127,10),(13183,10),(131071,60),(524287,15),(783421,41)]) else 
  if tag=1706 then some (quoteOffer s 6709511 268380515 0 2 0 [(631,13),(131071,16),(499711,17)]) else 
  if tag=3622 then some (quoteOffer s 13393927 1783010245 0 2 0 [(631,87),(499711,112),(4194271,213),(13393927,17)]) else 
  if tag=2696 then some (quoteOffer s 200555743 11261267497 2147483646 2 0 [(127,15),(5503,17),(524221,8),(1048573,21),(33554167,42)]) else 
  if tag=4007 then some (quoteOffer s 200555743 4793157249 2147483646 2 0 [(127,6),(5503,8),(524221,5),(1048573,9),(200555743,12)]) else none
private def state128 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,13183]
private def pick128 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15833 then some (quoteOffer s 262111 3201261 524286 2 0 [(61,26),(127,5),(5503,5),(8191,13),(12241,33)]) else 
  if tag=3777 then some (quoteOffer s 499711 5382905 524286 2 0 [(127,8),(5503,8),(8191,21),(12241,14),(131071,6)]) else 
  if tag=15977 then some (quoteOffer s 524287 4778275 0 2 0 [(127,7),(5503,7),(8191,19),(524287,19)]) else 
  if tag=6942 then some (quoteOffer s 524287 3880531 0 2 0 [(127,6),(5503,6),(8191,15),(391711,20)]) else 
  if tag=1314 then some (quoteOffer s 524287 8460177 0 2 0 [(61,5),(127,13),(5503,12),(8191,33),(13183,6),(131071,9),(391711,44),(524287,33)]) else 
  if tag=13806 then some (quoteOffer s 524287 4017015 0 2 0 [(127,6),(5503,6),(8191,16),(12241,11),(524287,16)]) else 
  if tag=10518 then some (quoteOffer s 524287 6163953 0 2 0 [(127,9),(5503,9),(12241,16),(131071,6),(524287,24)]) else 
  if tag=6357 then some (quoteOffer s 524287 6084207 0 2 0 [(127,9),(5503,9),(12241,16),(131071,6),(524287,24)]) else 
  if tag=4250 then some (quoteOffer s 783421 5237761 0 2 0 [(127,8),(5503,8),(8191,20),(131071,5),(524287,20)]) else 
  if tag=14607 then some (quoteOffer s 783421 57574129 0 2 0 [(127,98),(5503,68),(13183,35),(131071,55),(524287,220)]) else 
  if tag=14636 then some (quoteOffer s 783421 56422837 0 2 0 [(61,29),(127,96),(5503,66),(13183,34),(131071,54),(524287,216)]) else 
  if tag=10164 then some (quoteOffer s 1048573 8411879 0 2 0 [(127,13),(5503,12),(12241,22),(13183,6),(131071,9)]) else 
  if tag=5880 then some (quoteOffer s 783421 16572217 0 2 0 [(61,9),(127,27),(5503,21),(13183,10),(131071,16),(524287,64),(783421,11)]) else 
  if tag=2714 then some (quoteOffer s 783421 12352445 0 2 0 [(127,20),(5503,16),(8191,48),(13183,8),(131071,12),(524287,48),(783421,8)]) else 
  if tag=7948 then some (quoteOffer s 1048573 26594569 0 2 0 [(127,44),(5503,33),(13183,16),(131071,26),(524287,7),(783421,17)]) else 
  if tag=6710 then some (quoteOffer s 1048573 25863261 0 2 0 [(61,13),(127,43),(5503,32),(13183,16),(131071,25),(524287,7),(783421,17)]) else 
  if tag=4419 then some (quoteOffer s 1048573 20575041 0 2 0 [(127,37),(5503,23),(12241,53),(13183,13),(131071,20)]) else 
  if tag=6853 then some (quoteOffer s 1397761 17967717 0 2 0 [(61,9),(127,11),(13183,11),(131071,18),(783421,12)]) else 
  if tag=7482 then some (quoteOffer s 1397761 146355337 0 4 0 [(631,15),(131071,280),(499711,19),(783421,187),(1397761,419)]) else 
  if tag=859 then some (quoteOffer s 2795521 23075925 0 2 0 [(61,12),(131071,23),(783421,15)]) else 
  if tag=12606 then some (quoteOffer s 4194271 58152469 0 2 0 [(61,31),(13183,6),(783421,38),(2795521,42)]) else 
  if tag=10145 then some (quoteOffer s 4194271 211030957 0 2 0 [(61,117),(631,11),(13183,15),(783421,135),(2795521,151),(4194271,26)]) else none
private def state129 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,16381,31231,391711]
private def state130 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,16381]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1760 then some (quoteOffer s 210943 1348189 524286 2 0 [(103,6),(61,11),(631,6),(12241,14)]) else 
  if tag=3476 then some (quoteOffer s 210943 4111405 524286 2 0 [(103,16),(61,33),(127,6),(631,16),(5503,6)]) else 
  if tag=22 then some (quoteOffer s 210943 1604561 524286 2 0 [(61,13),(12241,17)]) else 
  if tag=2838 then some (quoteOffer s 1397761 15196699 0 2 0 [(131071,15),(783421,10),(1397761,22)]) else none
private def state131 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,24481,26161,52321]
private def state132 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,24481]
private def pick132 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3881 then some (quoteOffer s 210943 1413023 524286 2 0 [(103,6),(631,6),(8191,22)]) else 
  if tag=325 then some (quoteOffer s 262111 2241139 524286 65536 0 [(103,282484),(631,282484),(8191,280178)]) else 
  if tag=202 then some (quoteOffer s 210943 3472085 524286 2 0 [(127,5),(5503,5),(8191,53)]) else 
  if tag=2818 then some (quoteOffer s 262111 6103353 524286 2 0 [(127,9),(5503,9),(8191,24),(131071,6)]) else none
private def state133 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241,26161,31231,52321]
private def pick133 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3508 then some (quoteOffer s 524287 30505237 0 2 0 [(8191,117),(12241,78),(52321,73),(524287,117)]) else none
private def state134 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,12241]
private def pick134 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=273 then some (quoteOffer s 131071 5680477 524286 2 0 [(103,108),(631,22),(8191,87),(12241,59),(15493,12)]) else 
  if tag=2553 then some (quoteOffer s 131071 1138779 524286 2 0 [(8191,18),(12241,12)]) else 
  if tag=2688 then some (quoteOffer s 210943 1356585 524286 16 0 [(103,42),(631,42),(8191,166)]) else 
  if tag=1377 then some (quoteOffer s 210943 8253469 524286 2 0 [(103,33),(631,32),(8191,126),(12241,85),(15493,17),(131071,8)]) else 
  if tag=1048 then some (quoteOffer s 262111 1758579 524286 2 0 [(8191,7),(12241,18)]) else 
  if tag=1 then some (quoteOffer s 131071 1078585 524286 2 0 [(61,9),(8191,17),(12241,12)]) else 
  if tag=580 then some (quoteOffer s 262111 1679863 524286 2 0 [(8191,7),(12241,18)]) else 
  if tag=3788 then some (quoteOffer s 131071 3108037 524286 4 0 [(61,50),(8191,95),(52321,15)]) else 
  if tag=2822 then some (quoteOffer s 524287 4295747 0 2 0 [(8191,17),(15493,9),(131071,5),(524287,17)]) else none
private def state135 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,13183,16381,31231,131071,524287,1397761,2795521,4194271,5591041]
private def state136 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121,8191,13183,16381,31231,131071,524287]
private def pick136 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=9671 then some (quoteOffer s 13393927 867869581 0 2 0 [(127,40),(631,42),(16381,104),(131071,65),(524287,207)]) else 
  if tag=31579 then some (quoteOffer s 661650193 14413403745 2147483646 2 0 [(5503,29),(16381,7),(31231,13),(131071,7),(3348481,34)]) else 
  if tag=27828 then some (quoteOffer s 4194271 63827665 0 2 0 [(6121,21),(16381,8),(524287,16),(1397761,6),(4194271,8)]) else 
  if tag=30238 then some (quoteOffer s 656482303 7133552285 2147483646 2 0 [(127,10),(5503,13),(31231,8)]) else 
  if tag=19172 then some (quoteOffer s 16777183 1268490937 0 2 0 [(631,62),(16381,152),(2795521,57),(4194271,152)]) else 
  if tag=27481 then some (quoteOffer s 16777183 382102481 0 2 0 [(631,19),(16381,46),(2795521,18),(4194271,46)]) else 
  if tag=4893 then some (quoteOffer s 1073733343 7140009133 2147483646 2 0 [(127,10),(5503,13),(31231,8)]) else 
  if tag=26686 then some (quoteOffer s 1073733343 17200289629 2147483646 16 0 [(127,191),(5503,256),(31231,146),(783487,38),(33554167,33)]) else 
  if tag=26126 then some (quoteOffer s 1073733343 16822378237 2147483646 2 0 [(127,24),(5503,32),(31231,18),(783487,5)]) else 
  if tag=9813 then some (quoteOffer s 2030764543 21506795413 2147483646 2 0 [(127,22),(5503,30),(783487,6)]) else none
private def state137 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,5503,6121]
private def state138 : State := follow initial [11,31,43,61,79,127,383,631,1531,3061,6121,8191]
private def pick138 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=704 then some (quoteOffer s 15493 199081 131070 2 0 [(103,18),(43,9),(61,30),(127,14),(8191,49)]) else 
  if tag=1899 then some (quoteOffer s 20983 257141 131070 2 0 [(103,23),(61,33),(127,17),(12241,43)]) else none
private def state139 : State := follow initial [11,31,43,61,79,127,383,631]
private def pick139 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3573 then some (quoteOffer s 5503 32879 8190 4 0 [(103,20),(61,9),(127,9)]) else 
  if tag=2720 then some (quoteOffer s 15607 106119 0 4 0 [(103,17),(127,17),(1531,18),(8191,52)]) else 
  if tag=2285 then some (quoteOffer s 8191 137157 131070 2 0 [(103,42),(43,7),(61,23),(127,13),(8191,34)]) else 
  if tag=659 then some (quoteOffer s 15493 209713 131070 2 0 [(103,19),(61,27),(127,14),(8191,52)]) else 
  if tag=2017 then some (quoteOffer s 13183 79595 0 2 0 [(103,7),(43,5),(61,13),(127,8),(12241,14)]) else 
  if tag=2801 then some (quoteOffer s 1048573 7267627 0 16 0 [(127,84),(383,149),(823,138),(5503,84),(131071,56)]) else 
  if tag=2126 then some (quoteOffer s 1048573 51758869 0 2 0 [(127,75),(383,132),(631,25),(823,123),(5503,75),(16381,7),(131071,50)]) else none
private def state140 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,391711,524287]
private def pick140 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2469 then some (quoteOffer s 61890337 485022253 0 2 0 [(79,8),(127,6),(823,5),(5503,5),(15607,6),(131071,29),(1048573,6)]) else none
private def state141 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,391711,783421,1397761]
private def state142 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,391711]
private def state143 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,499423,524287,1048573,1685503,63926143,67108351,165674533]
private def pick143 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1741 then some (quoteOffer s 2147483647 14702619559 0 2 0 [(127,14),(5503,21),(12241,10),(63926143,8)]) else none
private def state144 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,499423,524287,1048573,1685503,67108351,78908833,100278271]
private def state145 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,499423,524287,1048573,1685503]
private def pick145 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1775 then some (quoteOffer s 536866807 5824794613 2147483646 16 0 [(5503,65),(12241,117),(1048573,87)]) else 
  if tag=2754 then some (quoteOffer s 536866807 5435125129 2147483646 2 0 [(79,6),(127,7),(5503,9),(12241,14),(1048573,11)]) else none
private def state146 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,499423,524287,1397761,2080543,2795521]
private def state147 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,499423,524287,1397761]
private def pick147 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2650 then some (quoteOffer s 63926143 565617733 0 2 0 [(12241,23),(131071,34),(2588671,28),(2795521,26)]) else 
  if tag=3256 then some (quoteOffer s 16777183 145991907 0 2 0 [(12241,6),(499423,10),(1397761,14),(2588671,8),(4194271,18)]) else 
  if tag=3419 then some (quoteOffer s 20709217 207517887 0 2 0 [(79,6),(131071,13),(499423,13),(1397761,19)]) else 
  if tag=446 then some (quoteOffer s 16777183 329657209 0 4 0 [(79,53),(12241,27),(131071,75),(499423,42),(1397761,59)]) else 
  if tag=3716 then some (quoteOffer s 16777183 1155177409 0 16 0 [(12241,369),(499423,579),(1397761,827),(2588671,447),(4194271,1102)]) else 
  if tag=2410 then some (quoteOffer s 63926143 1934592793 0 2 0 [(12241,78),(131071,116),(2588671,94),(2795521,87)]) else 
  if tag=2284 then some (quoteOffer s 5301590143 35487627405 0 2 0 [(79,7),(12241,23),(4194271,7),(63926143,18)]) else none
private def state148 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,499423,524287]
private def pick148 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3004 then some (quoteOffer s 33292033 620589725 0 16 0 [(127,47),(823,47),(131071,296),(499423,311),(1934077,321)]) else none
private def state149 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071,524287,1048573,1397761]
private def state150 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607,131071]
private def pick150 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3812 then some (quoteOffer s 524287 39298585 0 2 0 [(79,67),(127,67),(823,94),(5503,46),(12241,101),(131071,38)]) else 
  if tag=2921 then some (quoteOffer s 1566847 61818817 0 2 0 [(79,106),(127,40),(823,147),(12241,40),(131071,59)]) else 
  if tag=2888 then some (quoteOffer s 1566847 66870265 0 2 0 [(79,114),(127,44),(823,159),(12241,44),(131071,64),(524287,16)]) else 
  if tag=3193 then some (quoteOffer s 1685503 30356317 0 2 0 [(79,51),(127,20),(823,8),(12241,20),(131071,29)]) else 
  if tag=2335 then some (quoteOffer s 1685503 23032733 0 2 0 [(79,41),(823,7),(12241,7),(131071,22),(1397761,33)]) else 
  if tag=239 then some (quoteOffer s 1685503 25055573 0 2 0 [(79,45),(823,7),(12241,8),(131071,24),(524287,6),(1397761,36)]) else 
  if tag=2393 then some (quoteOffer s 2080543 89701525 0 2 0 [(79,139),(131071,86),(499423,6),(1397761,129)]) else 
  if tag=3770 then some (quoteOffer s 2080543 96627445 0 2 0 [(79,150),(131071,93),(524287,24),(1397761,139)]) else 
  if tag=797 then some (quoteOffer s 1934077 87857329 0 2 0 [(79,136),(131071,84),(499423,6),(1397761,126)]) else 
  if tag=2157 then some (quoteOffer s 1934077 94723573 0 2 0 [(79,147),(131071,91),(524287,23),(1397761,136)]) else none
private def state151 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121,12241,15607]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2296 then some (quoteOffer s 524287 8308781 0 16 0 [(79,108),(127,100),(823,158),(5503,96),(391711,340),(524287,254)]) else 
  if tag=3978 then some (quoteOffer s 524287 3906201 0 2 0 [(79,7),(127,6),(823,10),(5503,6),(12241,10),(524287,15)]) else 
  if tag=793 then some (quoteOffer s 783421 10805557 0 2 0 [(79,18),(127,17),(823,26),(5503,16),(524287,42)]) else 
  if tag=941 then some (quoteOffer s 1048573 6683011 0 2 0 [(79,11),(127,11),(823,16),(5503,10),(783421,5)]) else 
  if tag=3590 then some (quoteOffer s 1048573 16241373 0 2 0 [(79,27),(127,24),(823,39),(5503,24),(783421,11)]) else none
private def state152 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,5503,6121]
private def pick152 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=716 then some (quoteOffer s 249727 1314177 524286 4 0 [(6121,14),(8191,41)]) else 
  if tag=3484 then some (quoteOffer s 249727 1370837 524286 2 0 [(6121,7),(8191,21)]) else 
  if tag=1827 then some (quoteOffer s 249727 9436933 524286 2 0 [(823,23),(6121,49),(8191,145)]) else 
  if tag=3951 then some (quoteOffer s 249727 3177753 524286 2 0 [(79,6),(127,5),(823,8),(5503,5),(6121,17),(8191,49)]) else 
  if tag=982 then some (quoteOffer s 524287 3700625 0 256 0 [(823,1125),(6121,2419),(8191,1808),(524287,1807)]) else none
private def state153 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,6793,8191,15607]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1741 then some (quoteOffer s 524287 8839305 0 4 0 [(127,23),(823,42),(6121,91),(8191,68)]) else 
  if tag=3081 then some (quoteOffer s 783487 12218189 0 2 0 [(127,16),(823,29),(6121,16),(8191,47)]) else none
private def state154 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,6793,8191,16381,131071,524287,1685503]
private def state155 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,6793,8191,16381,131071,524287]
private def pick155 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=2768 then some (quoteOffer s 7928863 109449381 0 2 0 [(127,9),(823,25),(1951,18),(6121,35),(6793,15),(16381,14),(131071,8),(524287,27)]) else 
  if tag=24114 then some (quoteOffer s 11181277 499314133 0 2 0 [(127,44),(823,5),(6121,160),(6793,29),(16381,60),(131071,37),(524287,120)]) else 
  if tag=25134 then some (quoteOffer s 12535807 487298533 0 2 0 [(127,40),(823,72),(1951,81),(6793,31),(16381,59),(524287,117),(4194271,59)]) else 
  if tag=22944 then some (quoteOffer s 7928863 119045629 0 4 0 [(823,43),(6121,76),(6793,43),(16381,29),(131071,15),(524287,57)]) else 
  if tag=5744 then some (quoteOffer s 33548287 1242944665 0 4 0 [(823,9),(1951,40),(131071,149),(1554733,50)]) else 
  if tag=20791 then some (quoteOffer s 12845383 193826725 0 2 0 [(127,15),(1951,6),(6793,14),(16381,24),(524287,47),(4194271,24)]) else 
  if tag=7392 then some (quoteOffer s 12535807 222700205 0 2 0 [(127,7),(1951,6),(16381,27),(524287,54),(4194271,27)]) else 
  if tag=961 then some (quoteOffer s 12845383 644986297 0 2 0 [(127,53),(6793,41),(16381,77),(524287,154),(4194271,77)]) else none
private def state156 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,6793]
private def pick156 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1834 then some (quoteOffer s 524287 8612113 0 2 0 [(127,12),(823,21),(1951,9),(6121,44),(524287,33)]) else none
private def state157 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,10111]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=768 then some (quoteOffer s 131071 1898521 524286 65536 0 [(43,454662),(127,177998),(823,424301),(1951,996464),(8191,949384),(12241,635274)]) else 
  if tag=3154 then some (quoteOffer s 249727 2598057 524286 2 0 [(43,19),(127,8),(823,18),(8191,40)]) else 
  if tag=3379 then some (quoteOffer s 249727 7922053 524286 2 0 [(43,57),(127,22),(823,55),(1951,8),(8191,121),(12241,81),(131071,8)]) else 
  if tag=841 then some (quoteOffer s 262111 3983309 524286 16 0 [(43,233),(127,90),(823,218),(8191,122)]) else 
  if tag=2374 then some (quoteOffer s 262111 3042877 524286 2 0 [(43,23),(127,9),(823,21),(8191,12),(12241,32)]) else 
  if tag=391 then some (quoteOffer s 283111 4975277 524286 2 0 [(43,15),(127,14),(823,13),(8191,19),(131071,5)]) else 
  if tag=956 then some (quoteOffer s 283111 1809619 524286 2 0 [(43,6),(127,6),(823,5),(262111,14)]) else 
  if tag=910 then some (quoteOffer s 283111 3559377 524286 16 0 [(43,82),(127,82),(823,69),(12241,291),(262111,218)]) else 
  if tag=1218 then some (quoteOffer s 283111 11402173 524286 2 0 [(127,8),(12241,117),(131071,11),(262111,88),(283111,6)]) else none
private def state158 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,283111,2588671,9059551]
private def pick158 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=947 then some (quoteOffer s 2147483647 28458093613 0 2 0 [(127,27),(12241,24),(131071,13),(82837471,43)]) else 
  if tag=1259 then some (quoteOffer s 2147483647 116257966081 0 2 0 [(127,110),(12241,95),(131071,51),(82837471,176),(289905631,13)]) else none
private def state159 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,391711,699007]
private def state160 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,391711,783421,6267367]
private def pick160 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2266 then some (quoteOffer s 66572383 455541421 0 2 0 [(79,6),(127,5),(823,5),(15607,6),(131071,28),(6267367,10)]) else none
private def state161 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,391711,783421]
private def pick161 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=959 then some (quoteOffer s 20709217 323409777 0 4 0 [(43,61),(79,9),(127,30),(15607,61),(16381,78),(131071,49)]) else none
private def state162 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,391711]
private def pick162 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=202 then some (quoteOffer s 4194271 282935905 0 2 0 [(127,13),(16381,34),(131071,22),(1132447,32),(2588671,14)]) else none
private def state163 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,499423,524287,11184127,22368253]
private def state164 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,499423,524287,11184127]
private def pick164 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1777 then some (quoteOffer s 2147483647 22791379529 0 2 0 [(12241,17),(16381,11),(131071,13),(63926143,12)]) else none
private def state165 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,499423,524287,16777183]
private def pick165 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=95 then some (quoteOffer s 66572383 818972693 0 2 0 [(43,5),(79,22),(127,9),(823,8),(12241,33),(16381,5),(131071,49),(499423,21)]) else 
  if tag=3021 then some (quoteOffer s 66572383 479257727 0 2 0 [(127,5),(823,5),(12241,20),(131071,29)]) else none
private def state166 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,499423,699007,1685503]
private def state167 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,499423,699007]
private def pick167 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1679 then some (quoteOffer s 22368223 169171137 0 16 0 [(12241,54),(16381,162),(131071,81),(499423,85),(2588671,66)]) else none
private def state168 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,499423]
private def pick168 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1872 then some (quoteOffer s 33548287 263384037 0 2 0 [(79,7),(127,8),(12241,11),(16381,8),(131071,16),(499423,17)]) else 
  if tag=2496 then some (quoteOffer s 33548287 336788865 0 4 0 [(127,21),(12241,27),(16381,21),(499423,43)]) else 
  if tag=2935 then some (quoteOffer s 33548287 641171989 0 2 0 [(79,17),(127,6),(823,6),(12241,26),(131071,39),(499423,41)]) else 
  if tag=3675 then some (quoteOffer s 36238303 215774283 0 2 0 [(127,7),(16381,7),(131071,13),(499423,14),(2588671,11)]) else 
  if tag=1645 then some (quoteOffer s 33548287 1101785065 0 2 0 [(12241,44),(499423,69),(1132447,122),(4194271,132)]) else 
  if tag=1293 then some (quoteOffer s 4194271 114387727 0 2 0 [(16381,14),(499423,8),(1132447,13),(4194271,14)]) else 
  if tag=3257 then some (quoteOffer s 11184127 1100063653 0 2 0 [(43,18),(127,34),(16381,132),(499423,69),(1685503,14),(2588671,54),(4194271,132)]) else 
  if tag=1826 then some (quoteOffer s 4194271 783609409 0 2 0 [(16381,94),(499423,50),(1132447,87),(2588671,38),(4194271,94)]) else 
  if tag=2961 then some (quoteOffer s 36238303 262709987 0 2 0 [(131071,16),(499423,17),(2588671,13)]) else 
  if tag=1140 then some (quoteOffer s 36238303 517070853 0 2 0 [(127,16),(16381,16),(131071,31),(499423,33),(2588671,25)]) else none
private def state169 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,524287,699007,1685503]
private def state170 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,524287,699007]
private def pick170 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1482 then some (quoteOffer s 16777183 974188885 0 16 0 [(16381,930),(131071,465),(699007,1394),(1934077,504)]) else 
  if tag=72 then some (quoteOffer s 4194271 79944879 0 2 0 [(16381,10),(524287,20),(699007,15),(4194271,10)]) else none
private def state171 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,524287,1048573,1132447,4194271]
private def pick171 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=136 then some (quoteOffer s 1073733343 5698403709 2147483646 2 0 [(79,7),(127,6),(12241,15),(15607,5),(1048573,11)]) else 
  if tag=1379 then some (quoteOffer s 1073733343 13140216481 2147483646 2 0 [(79,15),(127,13),(12241,33),(15607,10),(1048573,25)]) else none
private def state172 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,524287,1048573,1566847]
private def pick172 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3277 then some (quoteOffer s 4194271 76195207 0 2 0 [(43,16),(79,7),(127,13),(15607,8),(16381,10),(131071,8)]) else 
  if tag=834 then some (quoteOffer s 21475231 460333453 0 2 0 [(127,21),(823,5),(16381,55),(131071,35),(2588671,23)]) else 
  if tag=534 then some (quoteOffer s 11184127 129776729 0 2 0 [(43,13),(15607,13),(16381,16),(4194271,16)]) else none
private def state173 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,524287,1048573,1685503]
private def pick173 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=710 then some (quoteOffer s 4194271 70694793 0 2 0 [(43,14),(79,7),(127,12),(15607,7),(16381,9),(131071,8)]) else 
  if tag=2946 then some (quoteOffer s 21475231 186365311 0 2 0 [(127,9),(12241,8),(16381,23),(131071,14),(2588671,9)]) else 
  if tag=978 then some (quoteOffer s 22368253 1636181077 0 2 0 [(12241,66),(16381,196),(131071,98),(2588671,80)]) else 
  if tag=1529 then some (quoteOffer s 21475231 422096365 0 4 0 [(127,39),(12241,34),(16381,101),(131071,64),(2588671,41)]) else none
private def state174 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,524287,1048573]
private def pick174 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2386 then some (quoteOffer s 4194271 120248195 0 4 0 [(79,19),(127,12),(12241,10),(16381,29),(131071,29),(1132447,27)]) else none
private def state175 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071,524287]
private def pick175 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=5990 then some (quoteOffer s 16777183 305577709 0 2 0 [(127,14),(16381,37),(131071,23),(1132447,34),(2588671,15)]) else 
  if tag=30442 then some (quoteOffer s 16777183 133719213 0 256 0 [(12241,683),(16381,2041),(1132447,1890),(4194271,2041)]) else 
  if tag=18403 then some (quoteOffer s 4194271 159551025 0 2 0 [(43,33),(127,25),(15607,15),(16381,20),(131071,12),(524287,39),(2588671,8)]) else 
  if tag=31631 then some (quoteOffer s 4194271 195275669 0 2 0 [(127,6),(16381,24),(524287,47),(1132447,22),(4194271,24)]) else 
  if tag=12101 then some (quoteOffer s 4194271 77815003 0 2 0 [(43,8),(15607,8),(16381,10),(524287,19),(4194271,10)]) else 
  if tag=6903 then some (quoteOffer s 4194271 71560277 0 2 0 [(43,7),(15607,7),(16381,9),(524287,18),(4194271,9)]) else 
  if tag=8626 then some (quoteOffer s 4194271 62908755 0 2 0 [(43,13),(127,11),(15607,6),(16381,8),(524287,15),(4194271,8)]) else 
  if tag=3145 then some (quoteOffer s 16777183 281035789 0 2 0 [(43,27),(127,9),(15607,27),(16381,34),(2588671,14),(4194271,34)]) else 
  if tag=3783 then some (quoteOffer s 4194271 635334841 0 2 0 [(16381,76),(524287,152),(1132447,71),(2588671,31),(4194271,76)]) else 
  if tag=9073 then some (quoteOffer s 33292033 1186976161 0 2 0 [(127,36),(16381,142),(131071,71),(1132447,132),(2588671,58)]) else 
  if tag=1456 then some (quoteOffer s 21475231 173554523 0 2 0 [(127,6),(16381,21),(2588671,9),(4194271,21)]) else 
  if tag=9861 then some (quoteOffer s 21475231 386553029 0 2 0 [(127,12),(16381,47),(2588671,19),(4194271,47)]) else none
private def state176 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,131071]
private def pick176 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=470 then some (quoteOffer s 1566847 19623685 0 2 0 [(79,33),(127,13),(823,47),(12241,13),(131071,19)]) else 
  if tag=2612 then some (quoteOffer s 33292033 1365017125 0 2 0 [(127,42),(12241,55),(16381,163),(131071,82),(283111,10),(2588671,66)]) else none
private def state177 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,283111,391711,499423,524287,783421]
private def pick177 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=925 then some (quoteOffer s 16777183 166828791 0 2 0 [(79,8),(127,6),(16381,20),(283111,8),(499423,11)]) else none
private def state178 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381,391711]
private def pick178 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3673 then some (quoteOffer s 524287 7866105 0 2 0 [(43,22),(79,17),(127,24),(823,22),(391711,41)]) else 
  if tag=404 then some (quoteOffer s 699007 10068657 0 2 0 [(43,8),(79,22),(127,10),(823,28),(391711,52)]) else 
  if tag=2860 then some (quoteOffer s 783421 5520393 0 4 0 [(43,11),(79,22),(127,13),(823,29),(524287,43)]) else 
  if tag=3291 then some (quoteOffer s 1048573 7628397 0 2 0 [(43,7),(79,16),(127,8),(823,21)]) else 
  if tag=2186 then some (quoteOffer s 783421 40204921 0 2 0 [(43,27),(79,93),(127,33),(823,116),(16381,5),(524287,154),(783421,26)]) else none
private def state179 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,16381]
private def pick179 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1464 then some (quoteOffer s 524287 8164317 0 2 0 [(43,23),(79,17),(127,25),(823,23),(12241,21),(524287,32)]) else 
  if tag=952 then some (quoteOffer s 524287 11489501 0 2 0 [(79,24),(127,13),(12241,30),(283111,6),(524287,44)]) else 
  if tag=2217 then some (quoteOffer s 699007 10261085 0 2 0 [(43,8),(79,21),(127,12),(823,29),(12241,27),(524287,40)]) else 
  if tag=2766 then some (quoteOffer s 699007 11310337 0 2 0 [(79,19),(823,27),(12241,29),(524287,44)]) else 
  if tag=1486 then some (quoteOffer s 4441258 284240621 0 2 0 [(127,9),(16381,34),(97927,23),(1132447,32),(2588671,14)]) else none
private def state180 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,24481,80263,131071,262111]
private def state181 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241,15607,24481]
private def pick181 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=580 then some (quoteOffer s 131071 1128425 524286 16 0 [(43,64),(823,64),(8191,138),(15607,73)]) else 
  if tag=1891 then some (quoteOffer s 262111 3295749 524286 16 0 [(43,193),(79,48),(127,77),(823,181),(8191,101),(15607,212)]) else 
  if tag=1880 then some (quoteOffer s 499423 1955167 524286 2 0 [(43,6),(127,6),(823,5),(262111,15)]) else 
  if tag=643 then some (quoteOffer s 524287 4037285 0 2 0 [(43,5),(823,10),(8191,16),(524287,16)]) else 
  if tag=1505 then some (quoteOffer s 499423 4334549 524286 2 0 [(43,12),(79,9),(127,13),(823,11),(131071,5),(262111,34)]) else 
  if tag=395 then some (quoteOffer s 524287 10119717 0 2 0 [(43,8),(823,28),(8191,39),(131071,10),(524287,39)]) else none
private def state182 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951,3061,6121,8191,12241]
private def state183 : State := follow initial [11,31,43,61,79,127,383,823,1531,1951]
private def pick183 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1154 then some (quoteOffer s 131071 1352775 524286 2 0 [(8191,21),(15607,11)]) else none
private def state184 : State := follow initial [11,31,43,61,79,127,383]
private def pick184 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3663 then some (quoteOffer s 5503 55253 8190 4 0 [(103,34),(43,15),(79,51),(127,9),(487,29)]) else 
  if tag=658 then some (quoteOffer s 3061 47689 8190 2 0 [(43,35),(61,8),(79,22),(127,6)]) else 
  if tag=382 then some (quoteOffer s 6121 63005 8190 2 0 [(43,9),(61,11),(79,30),(127,7)]) else 
  if tag=453 then some (quoteOffer s 5503 18641 8190 2 0 [(103,6),(79,8),(1951,5),(3061,13)]) else 
  if tag=1413 then some (quoteOffer s 8191 42113 0 2 0 [(103,13),(79,17),(487,11),(8191,11)]) else 
  if tag=222 then some (quoteOffer s 5503 20843 8190 4 0 [(103,13),(79,17),(1951,11),(3061,28)]) else 
  if tag=1985 then some (quoteOffer s 8191 47685 0 4 0 [(61,15),(79,38),(127,11),(6121,32)]) else 
  if tag=1502 then some (quoteOffer s 8191 98541 0 2 0 [(43,6),(61,18),(79,39),(127,8),(6121,33),(8191,25)]) else 
  if tag=1739 then some (quoteOffer s 10111 131129 131070 2 0 [(61,24),(127,11),(6121,43),(8191,33)]) else 
  if tag=3330 then some (quoteOffer s 8191 54837 0 2 0 [(61,9),(127,6),(6121,18),(8191,14)]) else none
private def state185 : State := follow initial [11,31,43,61,79,127,487,631,823,1523,6091,8191]
private def pick185 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3856 then some (quoteOffer s 283111 5400917 524286 2 0 [(43,6),(823,14),(8191,21),(131071,6)]) else none
private def state186 : State := follow initial [11,31,43,61,79,127,487,631,823]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3339 then some (quoteOffer s 524287 10836229 0 2 0 [(823,26),(8191,42),(524287,42)]) else none
private def state187 : State := follow initial [11,31,43,61,79,127,487]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4029 then some (quoteOffer s 2467 16091 8190 16 0 [(43,94),(79,51),(487,34),(2467,105)]) else 
  if tag=1491 then some (quoteOffer s 131071 2514409 524286 16 0 [(43,185),(127,62),(2467,195),(8191,307)]) else none
private def state188 : State := follow initial [11,31,43,61,79,127]
private def pick188 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2141 then some (quoteOffer s 8191 107433 0 2 0 [(103,33),(43,6),(61,18),(79,43),(127,11)]) else 
  if tag=2519 then some (quoteOffer s 13183 151989 131070 2 0 [(103,24),(43,7),(61,26),(79,15),(127,14),(8191,38)]) else 
  if tag=2963 then some (quoteOffer s 13183 192069 131070 2 0 [(103,17),(43,9),(61,33),(127,17),(191,5),(8191,47)]) else none
private def state189 : State := follow initial [11,31,43,61,79,157,191]
private def pick189 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=93 then some (quoteOffer s 131071 2096861 524286 2 0 [(43,15),(823,16),(1951,34),(8191,32)]) else none
private def state190 : State := follow initial [11,31,43,61,79,157,257,313,8191,13183,40063,131071,262111,499711]
private def state191 : State := follow initial [11,31,43,61,79,157,257,313,8191,13183,40063,131071,262111,524221,524287]
private def state192 : State := follow initial [11,31,43,61,79,157,257,313,8191,13183,40063,131071,263167]
private def pick192 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=207 then some (quoteOffer s 1048573 162092425 0 2 0 [(61,89),(13183,12),(40063,127),(131071,155)]) else 
  if tag=305 then some (quoteOffer s 4194271 65811225 0 2 0 [(61,35),(13183,6),(40063,52),(524287,16),(4194271,8)]) else 
  if tag=650 then some (quoteOffer s 5128063 116666677 0 2 0 [(61,64),(13183,10),(40063,7),(524287,28),(4194271,14)]) else none
private def state193 : State := follow initial [11,31,43,61,79,157,257,313,8191,13183,40063]
private def pick193 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=736 then some (quoteOffer s 4194271 66738105 0 2 0 [(61,36),(257,16),(13183,7),(40063,53),(4194271,8)]) else none
private def state194 : State := follow initial [11,31,43,61,79,157,257,313,8191,16381]
private def state195 : State := follow initial [11,31,43,61,79,157,257,313,8191,16447]
private def pick195 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1405 then some (quoteOffer s 210943 2777049 524286 2 0 [(61,23),(8191,43)]) else none
private def state196 : State := follow initial [11,31,43,61,79,157,257]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3571 then some (quoteOffer s 8191 68941 0 2 0 [(103,21),(487,18),(4111,34),(8191,17)]) else 
  if tag=1765 then some (quoteOffer s 131071 5820121 524286 2 0 [(157,51),(257,89),(487,12),(823,40),(8191,89),(131071,6)]) else 
  if tag=710 then some (quoteOffer s 131071 1942145 524286 2 0 [(61,16),(257,30),(8191,30)]) else none
private def state197 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063,131071,195967,249727,524287,1048447,2096893]
private def state198 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063,131071,195967,249727,524287]
private def state199 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063,131071,195967]
private def pick199 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1298 then some (quoteOffer s 524287 60139189 0 2 0 [(103,36),(5503,18),(8191,230),(40063,47),(131071,58)]) else 
  if tag=3649 then some (quoteOffer s 3995647 19217661 0 2 0 [(103,9),(5503,9),(40063,15),(131071,19)]) else 
  if tag=2919 then some (quoteOffer s 1048573 10578615 0 2 0 [(103,5),(1951,11),(5503,5),(40063,9),(131071,11),(1048447,21)]) else none
private def state200 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063,131071,210943,249727,524287]
private def state201 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063,131071,210943,262111,524221,524287,4194271,16777183,33554167]
private def pick201 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3387 then some (quoteOffer s 6420658807 104770587159 0 2 0 [(1531,9),(1951,26),(5503,12),(40063,8)]) else 
  if tag=3400 then some (quoteOffer s 28219736191 568732517705 0 2 0 [(1951,9),(5503,8),(210943,8),(524221,9),(3210739711,23)]) else 
  if tag=314 then some (quoteOffer s 28219736191 2118814303117 0 2 0 [(1531,165),(524221,31),(4091543551,65),(28219736191,151)]) else 
  if tag=1766 then some (quoteOffer s 148584874111 8755632661453 0 2 0 [(1951,134),(40063,7),(524221,128),(148584874111,118)]) else none
private def state202 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063,131071,210943,262111,524221,524287]
private def state203 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063,131071,249727,262111,524221,524287]
private def pick203 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3779 then some (quoteOffer s 54001663 722190653 0 2 0 [(103,12),(1531,22),(5503,22),(40063,11),(131071,44),(249727,23)]) else none
private def state204 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,40063]
private def pick204 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=225 then some (quoteOffer s 524287 54628945 0 2 0 [(1531,70),(8191,209),(40063,43),(131071,53)]) else 
  if tag=2278 then some (quoteOffer s 524287 39663181 0 2 0 [(1531,51),(1951,40),(8191,152),(40063,31),(131071,38),(524287,152)]) else 
  if tag=1388 then some (quoteOffer s 524287 11786917 0 2 0 [(103,6),(1531,16),(5503,6),(8191,45),(40063,10),(131071,12),(524287,45)]) else 
  if tag=3316 then some (quoteOffer s 524287 96620197 0 2 0 [(1531,124),(1951,97),(40063,76),(131071,93)]) else 
  if tag=2018 then some (quoteOffer s 1048573 107344249 0 2 0 [(1531,137),(1951,108),(40063,84),(131071,103),(524287,26)]) else 
  if tag=3763 then some (quoteOffer s 1048573 13458785 0 2 0 [(103,6),(1531,18),(5503,6),(40063,11),(131071,13)]) else 
  if tag=1701 then some (quoteOffer s 524287 15782825 0 2 0 [(103,7),(1531,21),(1951,16),(5503,7),(40063,13),(131071,16),(524287,61)]) else 
  if tag=1316 then some (quoteOffer s 3135487 19818047 0 2 0 [(103,10),(5503,9),(40063,16),(131071,19)]) else none
private def state205 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,5503,8191,48991]
private def pick205 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=641 then some (quoteOffer s 524287 12129937 0 2 0 [(313,8),(5503,8),(8191,47),(131071,12),(524287,47)]) else 
  if tag=1702 then some (quoteOffer s 4194271 63081985 0 2 0 [(313,10),(5503,10),(48991,11),(524287,16),(4194271,8)]) else none
private def state206 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,8191,13183,15607,16381]
private def state207 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951,8191]
private def state208 : State := follow initial [11,31,43,61,79,157,313,383,1531,1951]
private def pick208 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1080 then some (quoteOffer s 131071 4239565 524286 2 0 [(103,81),(1531,87),(1951,68),(8191,65)]) else 
  if tag=275 then some (quoteOffer s 195967 1911917 524286 2 0 [(103,37),(1951,31),(8191,30)]) else 
  if tag=2487 then some (quoteOffer s 210943 1105793 524286 2 0 [(1951,18),(8191,17)]) else 
  if tag=3956 then some (quoteOffer s 1048573 8870457 0 2 0 [(103,8),(1951,9),(3061,8),(107671,11),(131071,9)]) else 
  if tag=3152 then some (quoteOffer s 210943 2588497 524286 2 0 [(1951,42),(8191,40)]) else 
  if tag=1613 then some (quoteOffer s 1048573 24116293 0 2 0 [(103,20),(1951,25),(3061,20),(107671,28),(131071,23)]) else none
private def state209 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,210943,1048447]
private def state210 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,499711,524287,566911,63963007]
private def state211 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,499711,524287,566911]
private def state212 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,499711,524287,1048447,2096893,4194271,16777183,33554167]
private def state213 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,499711,524287]
private def pick213 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1796 then some (quoteOffer s 33554167 1810878565 0 2 0 [(103,155),(43,24),(2503,108),(3061,25),(499711,114),(524287,33)]) else 
  if tag=3070 then some (quoteOffer s 16777183 169046625 0 2 0 [(43,5),(2503,9),(499711,11),(4194271,21)]) else 
  if tag=3733 then some (quoteOffer s 4693212 168955697 0 4 0 [(43,16),(2503,17),(8191,15),(499711,22),(4194271,41)]) else 
  if tag=4087 then some (quoteOffer s 16777183 469501169 0 2 0 [(43,8),(2503,27),(499711,30),(4194271,56)]) else 
  if tag=2525 then some (quoteOffer s 54001663 778741893 0 2 0 [(103,15),(43,12),(2503,46),(499711,49),(524287,15)]) else none
private def state214 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,524287,566911,1048447]
private def pick214 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3139 then some (quoteOffer s 2096893 66355837 0 16 0 [(61,295),(3061,61),(131071,507),(524287,127)]) else none
private def state215 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,524287,861031,1048447]
private def pick215 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1872 then some (quoteOffer s 2522263 59469289 0 2 0 [(103,8),(61,33),(3061,8),(131071,57),(524287,15)]) else 
  if tag=2295 then some (quoteOffer s 5975071 145305261 0 2 0 [(103,19),(61,73),(4194271,18)]) else none
private def state216 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071,524287]
private def pick216 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3934 then some (quoteOffer s 2522263 21330569 0 2 0 [(103,7),(61,11),(8191,7),(131071,21)]) else 
  if tag=1494 then some (quoteOffer s 2522263 28200197 0 2 0 [(103,5),(43,5),(61,15),(3061,5),(131071,27)]) else none
private def state217 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,131071]
private def pick217 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3354 then some (quoteOffer s 861031 12609177 0 2 0 [(103,10),(61,22),(2503,20),(3061,10),(8191,49),(131071,13)]) else 
  if tag=403 then some (quoteOffer s 861031 19412329 0 16 0 [(103,131),(3061,117),(8191,593),(131071,149)]) else none
private def state218 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191,210943,262111,524221,524287,1048573]
private def state219 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,8191]
private def pick219 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1286 then some (quoteOffer s 524287 3149015 0 16 0 [(103,78),(43,100),(61,42),(2503,64),(8191,97),(524287,97)]) else 
  if tag=937 then some (quoteOffer s 861031 10759777 0 2 0 [(61,19),(2503,17),(8191,42),(524287,42)]) else 
  if tag=2788 then some (quoteOffer s 566911 3817193 0 2 0 [(43,9),(2503,9),(8191,15),(524287,15)]) else none
private def state220 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,3061,13183,20023]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2545 then some (quoteOffer s 2562943 19949867 0 2 0 [(43,9),(61,10),(13183,9),(131071,20)]) else 
  if tag=2743 then some (quoteOffer s 4534951 46171157 0 4 0 [(61,51),(3061,12),(13183,10),(524287,23)]) else none
private def state221 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,13183,20023,48991,131071,524287,1048447,1048573,2096893,7995391,67108351,255852511]
private def pick221 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2681 then some (quoteOffer s 32749121311 800860629725 0 2 0 [(13183,12),(20023,43),(48991,32),(1048573,35),(1023410041,25),(2885156863,9)]) else none
private def state222 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,13183,20023,48991,131071,524287,1048447,1048573]
private def pick222 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1030 then some (quoteOffer s 7995391 103570387 0 2 0 [(61,13),(5503,5),(20023,11),(48991,17),(4194271,13)]) else 
  if tag=2447 then some (quoteOffer s 143270205 11461616489 2147483646 4 0 [(5503,32),(1048447,11),(1048573,43),(25083391,115)]) else none
private def state223 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,13183,20023,48991,131071]
private def pick223 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=8264 then some (quoteOffer s 524287 16218265 0 2 0 [(61,9),(8191,62),(20023,26),(131071,16)]) else 
  if tag=9773 then some (quoteOffer s 7995391 93298387 0 2 0 [(61,12),(5503,5),(20023,10),(48991,15),(4194271,12)]) else 
  if tag=11835 then some (quoteOffer s 16777183 273481889 0 2 0 [(20023,27),(48991,44),(499711,18),(4194271,33)]) else 
  if tag=26567 then some (quoteOffer s 2562943 217902253 0 2 0 [(61,121),(5503,11),(13183,16),(20023,22),(48991,35),(131071,208),(524287,52)]) else 
  if tag=11960 then some (quoteOffer s 2562943 67332657 0 2 0 [(61,36),(13183,7),(48991,11),(131071,65),(524287,17)]) else 
  if tag=16319 then some (quoteOffer s 4194271 112480357 0 2 0 [(61,62),(5503,6),(13183,9),(48991,18),(131071,7),(524287,27)]) else 
  if tag=20578 then some (quoteOffer s 16777183 1030400257 0 2 0 [(20023,101),(48991,165),(499711,65),(4194271,123)]) else 
  if tag=14226 then some (quoteOffer s 7995391 84599683 0 4 0 [(61,22),(48991,27),(524287,41),(4194271,21)]) else none
private def state224 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,13183,20023,48991,160183]
private def state225 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,13183,20023]
private def pick225 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2762 then some (quoteOffer s 160183 5911333 524286 2 0 [(61,48),(1531,121),(8191,91),(20023,10)]) else 
  if tag=438 then some (quoteOffer s 195967 2897289 524286 2 0 [(61,24),(8191,45),(20023,5)]) else 
  if tag=797 then some (quoteOffer s 195967 1219635 524286 2 0 [(61,10),(8191,19)]) else 
  if tag=687 then some (quoteOffer s 499711 5331229 524286 2 0 [(8191,21),(131071,6),(160183,17)]) else 
  if tag=1013 then some (quoteOffer s 524287 4168025 0 2 0 [(8191,16),(160183,14),(524287,16)]) else none
private def state226 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,16381,20023,31231,131071,160183,1281463,3135487]
private def state227 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,16381,20023,31231,131071,195967]
private def pick227 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3217 then some (quoteOffer s 18137887 166871827 0 2 0 [(103,13),(16381,20),(131071,10),(195967,5)]) else 
  if tag=1680 then some (quoteOffer s 16777183 102181361 0 2 0 [(103,14),(5503,10),(16381,13),(20023,10),(4194271,13)]) else 
  if tag=559 then some (quoteOffer s 18137887 444197213 0 2 0 [(103,36),(16381,53),(131071,27),(195967,9)]) else 
  if tag=610 then some (quoteOffer s 16777183 241068349 0 2 0 [(103,35),(5503,20),(16381,29),(20023,24),(195967,6),(4194271,29)]) else none
private def state228 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,16381,20023,31231,131071,210943,524287]
private def pick228 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3506 then some (quoteOffer s 4194271 91993739 0 2 0 [(16381,11),(20023,9),(524287,22),(4194271,11)]) else none
private def state229 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,16381,20023,31231]
private def pick229 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1835 then some (quoteOffer s 524287 6977453 0 2 0 [(1531,9),(20023,11),(131071,7),(524287,27)]) else none
private def state230 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191,16381,20023]
private def state231 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503,5503,8191]
private def pick231 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=892 then some (quoteOffer s 48991 838677 131070 2 0 [(103,16),(1531,18),(8191,13),(20023,21)]) else none
private def state232 : State := follow initial [11,31,43,61,79,157,313,383,1531,2503]
private def state233 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,5503,6121,8191,16381,210943]
private def state234 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,5503,6121,8191,31231,40063,131071,524287,1048447]
private def state235 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,5503,6121,8191,31231,40063,131071,524287,1048573]
private def pick235 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1679 then some (quoteOffer s 528190591 9754551089 2147483646 256 0 [(5503,2426),(31231,1207),(1048573,2326),(528190591,4728)]) else 
  if tag=2832 then some (quoteOffer s 2147483647 16372565297 0 2 0 [(5503,23),(6121,21),(8191,6),(31231,5)]) else none
private def state236 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,5503,6121,8191,31231,40063]
private def pick236 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13959 then some (quoteOffer s 524287 8151781 0 2 0 [(6121,42),(8191,32),(40063,7),(524287,32)]) else 
  if tag=9818 then some (quoteOffer s 4534471 66498001 0 2 0 [(103,27),(5503,7),(6121,22),(8191,13),(40063,52),(524287,16)]) else 
  if tag=4175 then some (quoteOffer s 1048447 39257413 0 2 0 [(103,23),(5503,13),(8191,9),(40063,31),(131071,38)]) else 
  if tag=13778 then some (quoteOffer s 2096893 42864637 0 2 0 [(103,22),(5503,16),(6121,14),(40063,34),(131071,41)]) else 
  if tag=8590 then some (quoteOffer s 5128063 41466955 0 16 0 [(103,124),(5503,37),(6121,106),(8191,73),(40063,79),(524287,80),(4194271,40)]) else none
private def state237 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,5503,6121,8191]
private def pick237 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3778 then some (quoteOffer s 131071 2049609 524286 2 0 [(103,39),(61,17),(6121,11),(8191,32)]) else 
  if tag=1212 then some (quoteOffer s 210943 3086173 524286 2 0 [(6121,16),(8191,48)]) else none
private def state238 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,5503,6121,12241,24481,31231,40063,131071]
private def pick238 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1814 then some (quoteOffer s 5128063 48367461 0 16 0 [(103,101),(5503,40),(24481,124),(40063,87),(524287,93)]) else 
  if tag=3568 then some (quoteOffer s 8252977 142325745 0 256 0 [(103,2866),(5503,1153),(24481,5814),(524287,4344),(4194271,2172)]) else none
private def state239 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,5503,6121,12241]
private def state240 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183,16381,40063,391711,524287]
private def pick240 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1679 then some (quoteOffer s 5128063 156113441 0 16 0 [(61,685),(13183,92),(16381,149),(40063,66)]) else none
private def state241 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183,16381,97927]
private def pick241 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3553 then some (quoteOffer s 7995391 113474179 0 4 0 [(61,29),(16381,28),(97927,19),(4194271,28)]) else none
private def state242 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183,16381]
private def pick242 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3589 then some (quoteOffer s 131071 1299441 524286 4 0 [(61,21),(12241,27)]) else 
  if tag=1631 then some (quoteOffer s 131071 3102673 524286 2 0 [(43,9),(61,29),(12241,32)]) else 
  if tag=3289 then some (quoteOffer s 783421 15641987 0 2 0 [(43,7),(61,8),(13183,7),(40063,13),(783421,10)]) else none
private def state243 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183,20983,40063,131071,167863,391711]
private def state244 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183,20983,40063,131071]
private def state245 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183,20983,40063]
private def state246 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183,24481,31231]
private def pick246 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3108 then some (quoteOffer s 524287 4220733 0 2 0 [(43,5),(313,5),(8191,17),(131071,5),(524287,17)]) else none
private def state247 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,13183]
private def pick247 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3899 then some (quoteOffer s 131071 2454737 524286 2 0 [(43,7),(61,23),(8191,38)]) else 
  if tag=2008 then some (quoteOffer s 131071 1748953 524286 2 0 [(8191,27),(12241,18),(20983,42)]) else 
  if tag=2035 then some (quoteOffer s 262111 3903957 524286 2 0 [(43,10),(61,37),(8191,15)]) else 
  if tag=1980 then some (quoteOffer s 131071 2640185 524286 2 0 [(8191,41),(12241,27)]) else none
private def state248 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,16381,20983]
private def state249 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191,12241,16381]
private def state250 : State := follow initial [11,31,43,61,79,157,313,383,1531,3061,6121,8191]
private def state251 : State := follow initial [11,31,43,61,79,157,313,383,1531]
private def pick251 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3553 then some (quoteOffer s 13183 96631 0 256 0 [(43,643),(61,1716),(313,1235),(12241,2022)]) else none
private def state252 : State := follow initial [11,31,43,61,79,157,313,383,1951]
private def state253 : State := follow initial [11,31,43,61,79,157,313,383]
private def state254 : State := follow initial [11,31,43,61,79,157,313,487,617]
private def pick254 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2839 then some (quoteOffer s 524287 11190477 0 2 0 [(313,7),(5503,7),(15583,23),(131071,11),(157951,36),(524287,43)]) else none
private def state255 : State := follow initial [11,31,43,61,79,157,313,487,823,1877,7507,8191,15583]
private def state256 : State := follow initial [11,31,43,61,79,157,313,487,823,1877]
private def pick256 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2841 then some (quoteOffer s 524287 3441319 0 2 0 [(823,9),(1877,8),(8191,14),(524287,14)]) else none
private def state257 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,4937,8191,15583,20023,131071,160183,524287,1048447]
private def state258 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,4937,8191,15583,20023,131071,160183,524287]
private def pick258 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=843 then some (quoteOffer s 536866807 6330414505 2147483646 2 0 [(43,8),(1048573,12),(1994623,7),(5055487,8)]) else none
private def state259 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,4937,8191,15583,20023,131071,262111,315967,524287]
private def state260 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,4937,8191,15583,20023,131071]
private def pick260 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1311 then some (quoteOffer s 524287 4136661 0 2 0 [(8191,16),(15583,9),(20023,7),(524287,16)]) else 
  if tag=3799 then some (quoteOffer s 524287 44194117 0 2 0 [(4937,35),(15583,89),(20023,69),(131071,43),(524287,169)]) else 
  if tag=2581 then some (quoteOffer s 1281463 18749501 0 2 0 [(4937,15),(15583,38),(131071,18),(1048447,36)]) else 
  if tag=941 then some (quoteOffer s 1048573 72484525 0 2 0 [(4937,58),(15583,146),(20023,114),(131071,70),(524287,18)]) else 
  if tag=3736 then some (quoteOffer s 1048573 7853357 0 2 0 [(15583,16),(20023,13),(131071,8),(1048447,15)]) else 
  if tag=1126 then some (quoteOffer s 1048573 59498317 0 2 0 [(43,5),(15583,120),(20023,93),(131071,57),(315967,24),(1048447,114)]) else none
private def state261 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,4937,8191,15583]
private def pick261 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1391 then some (quoteOffer s 524287 27728089 0 2 0 [(8191,106),(15583,56),(160183,87),(315967,11),(524287,106)]) else none
private def state262 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,4937]
private def state263 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5503,8191,15017,15583,131071,240271]
private def pick263 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1905 then some (quoteOffer s 524287 4127425 0 2 0 [(823,10),(8191,16),(15583,9),(524287,16)]) else 
  if tag=2539 then some (quoteOffer s 1048573 15210025 0 2 0 [(823,37),(15583,31),(131071,15),(1048447,30)]) else none
private def state264 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5503,8191,15583,20023,39503]
private def pick264 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3747 then some (quoteOffer s 524287 5224557 0 2 0 [(8191,20),(15583,11),(20023,9),(131071,5)]) else none
private def state265 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5503,8191,15583,20023,93497]
private def pick265 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1980 then some (quoteOffer s 524287 3629197 0 2 0 [(823,9),(8191,14),(160183,12),(524287,14)]) else none
private def state266 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5503,8191,15583]
private def pick266 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3285 then some (quoteOffer s 132071 819091 524286 16 43 [(823,41),(8191,100),(20023,164)]) else 
  if tag=1007 then some (quoteOffer s 160183 1145089 524286 2 9 [(823,7),(8191,18)]) else 
  if tag=3244 then some (quoteOffer s 160183 8572801 524286 2 66 [(823,43),(8191,131),(15583,18),(131071,9),(160183,29)]) else 
  if tag=3871 then some (quoteOffer s 524287 3601985 0 2 0 [(823,9),(15583,8),(160183,12),(524287,14)]) else none
private def state267 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5503,8191,16381,20023]
private def state268 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5503,8191]
private def pick268 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1996 then some (quoteOffer s 524287 3969599 0 2 0 [(823,10),(15017,17),(15583,8),(524287,16)]) else 
  if tag=2410 then some (quoteOffer s 524287 30161881 0 2 0 [(823,72),(15017,126),(15583,61),(131071,29),(524287,116)]) else none
private def state269 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5503]
private def state270 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,5843,8191,16381,20023,23371]
private def pick270 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=21548 then some (quoteOffer s 524287 7928405 0 2 0 [(43,7),(823,22),(20023,13),(23371,43),(524287,31)]) else 
  if tag=786 then some (quoteOffer s 16777183 1056586009 0 2 0 [(43,28),(16381,126),(20023,127),(4194271,126)]) else none
private def state271 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,16381]
private def state272 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,160183,524287]
private def state273 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,160183,786271]
private def state274 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,160183]
private def state275 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,262111,283111]
private def state276 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,262111,524221,524287,786271]
private def state277 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,262111,524221,524287]
private def state278 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,262111,524287]
private def pick278 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4082 then some (quoteOffer s 1132447 60790885 0 2 0 [(823,145),(15583,122),(20023,95),(131071,58),(524287,15)]) else none
private def state279 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,283111,524287,786271,1048447]
private def state280 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,131071,283111]
private def pick280 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3633 then some (quoteOffer s 786271 13151209 0 16 0 [(8191,402),(15583,211),(20023,165),(131071,101),(283111,47)]) else none
private def state281 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571,160183,262111]
private def pick281 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3201 then some (quoteOffer s 524287 26512477 0 2 0 [(43,18),(823,77),(15583,54),(24571,135),(160183,83)]) else 
  if tag=3746 then some (quoteOffer s 786271 11997833 0 2 0 [(43,9),(823,34),(15583,25),(160183,38)]) else 
  if tag=2176 then some (quoteOffer s 1048573 13496957 0 2 0 [(43,10),(823,38),(15583,28),(160183,43)]) else none
private def state282 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,15583,20023,24571]
private def pick282 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=868 then some (quoteOffer s 283111 1849739 524286 2 0 [(823,5),(8191,8),(24571,10)]) else 
  if tag=600 then some (quoteOffer s 524287 3722685 0 16 0 [(43,34),(823,72),(8191,114),(15583,60),(20023,47),(24571,152)]) else 
  if tag=3727 then some (quoteOffer s 524287 2894093 0 2 0 [(823,7),(8191,12),(15583,6),(24571,15),(160183,10)]) else 
  if tag=3855 then some (quoteOffer s 524287 22325989 0 2 0 [(8191,86),(15583,45),(24571,114),(160183,70),(283111,10)]) else 
  if tag=592 then some (quoteOffer s 1048447 5152577 0 2 0 [(43,5),(823,14),(15583,11),(20023,9),(131071,5),(524287,20)]) else 
  if tag=3077 then some (quoteOffer s 786271 7869129 0 2 0 [(43,7),(823,22),(8191,31),(15583,16),(160183,25),(524287,31)]) else 
  if tag=2716 then some (quoteOffer s 1132447 54715129 0 2 0 [(823,130),(15583,110),(20023,86),(131071,53)]) else 
  if tag=3504 then some (quoteOffer s 786271 15708581 0 4 0 [(43,23),(823,89),(15583,64),(20023,50),(131071,30)]) else 
  if tag=100 then some (quoteOffer s 1048447 36972613 0 2 0 [(43,24),(823,108),(15583,75),(20023,58),(131071,36),(524287,142)]) else 
  if tag=4032 then some (quoteOffer s 1048447 9139533 0 2 0 [(43,8),(823,25),(15583,19),(160183,29),(524287,35)]) else 
  if tag=1859 then some (quoteOffer s 524287 3722951 0 16 0 [(43,34),(823,72),(15583,60),(20023,47),(24571,152),(524287,114)]) else 
  if tag=1732 then some (quoteOffer s 1048573 5874301 0 2 0 [(43,6),(823,16),(15583,12),(20023,10),(131071,6),(1048447,12)]) else 
  if tag=2505 then some (quoteOffer s 1048573 14446937 0 256 0 [(43,1328),(823,5205),(15583,3709),(20023,2887),(131071,1764),(1048447,3528)]) else 
  if tag=1951 then some (quoteOffer s 1048573 5199247 0 4 0 [(43,11),(823,27),(15583,21),(160183,33),(1048447,20)]) else 
  if tag=2941 then some (quoteOffer s 1048573 13662013 0 2 0 [(43,10),(823,39),(15583,28),(20023,22),(131071,14),(1048447,27)]) else 
  if tag=801 then some (quoteOffer s 1685503 17452637 0 2 0 [(15583,35),(20023,28),(131071,17),(1048447,34)]) else 
  if tag=2663 then some (quoteOffer s 1048573 12059473 0 16 0 [(43,72),(823,269),(15583,194),(160183,302),(1048447,185)]) else 
  if tag=3480 then some (quoteOffer s 1132447 58365841 0 2 0 [(15583,118),(20023,92),(131071,56),(1048447,112),(1132447,7)]) else 
  if tag=3667 then some (quoteOffer s 1685503 20047401 0 2 0 [(15583,41),(20023,32),(131071,20),(1048447,39)]) else none
private def state283 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,16381,20023,24571,131071,160183,283111,524287]
private def state284 : State := follow initial [11,31,43,61,79,157,313,487,823,2503,6143,8191,16381,20023,24571]
private def pick284 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=180 then some (quoteOffer s 524287 3673419 0 2 0 [(43,5),(823,9),(20023,6),(24571,19),(524287,15)]) else 
  if tag=2346 then some (quoteOffer s 524287 2932645 0 2 0 [(823,7),(24571,15),(160183,10),(524287,12)]) else 
  if tag=1848 then some (quoteOffer s 1048573 17218177 0 2 0 [(43,12),(823,49),(131071,17),(160183,54),(524287,5)]) else none
private def state285 : State := follow initial [11,31,43,61,79,157,313,487,823,2503]
private def pick285 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=6089 then some (quoteOffer s 8191 61291 0 2 7 [(487,16),(823,7),(2503,13)]) else none
private def state286 : State := follow initial [11,31,43,61,79,157,313,487,823]
private def state287 : State := follow initial [11,31,43,61,79,157,313]
private def pick287 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3007 then some (quoteOffer s 2503 16769 8190 2 11 [(103,6),(43,13),(487,5)]) else 
  if tag=894 then some (quoteOffer s 8191 96625 0 4 0 [(103,59),(487,50),(1031,12),(2503,39),(8191,48)]) else none
private def state288 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,5023,6121,12241,131071,391711,524287,783421,1048573]
private def state289 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,5023,6121,12241,131071,391711,524287,783421]
private def pick289 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=126 then some (quoteOffer s 6267367 72478729 0 2 0 [(487,8),(5023,8),(524287,18),(1132447,9),(4194271,9)]) else 
  if tag=2123 then some (quoteOffer s 16777183 226988761 0 2 0 [(487,24),(5023,24),(1132447,26),(4194271,28),(6267367,5)]) else none
private def state290 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,5023,6121,12241,131071]
private def pick290 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3380 then some (quoteOffer s 1048573 6676177 0 4 0 [(43,16),(823,32),(5023,16),(12241,35),(131071,13)]) else 
  if tag=3017 then some (quoteOffer s 1132447 48663589 0 2 0 [(43,52),(487,17),(823,116),(5023,61),(12241,125),(131071,47)]) else none
private def state291 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,5023,8191,15583,16381]
private def pick291 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2095 then some (quoteOffer s 524287 7121691 0 4 0 [(43,17),(823,34),(5023,17),(15583,29),(131071,14)]) else none
private def state292 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,5023]
private def state293 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,6121,8191,12241,15583,97927,131071,262111,283111,524287]
private def state294 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,6121,8191,12241,15583,97927,131071,262111,524221,524287]
private def state295 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,6121,8191,12241,15583,97927,131071,262111]
private def pick295 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3921 then some (quoteOffer s 1033687 17218845 0 2 0 [(43,15),(157,10),(823,46),(15583,35),(131071,17)]) else 
  if tag=1574 then some (quoteOffer s 1048573 19130949 0 2 0 [(43,17),(157,12),(823,51),(15583,39),(131071,19),(524287,5)]) else 
  if tag=1845 then some (quoteOffer s 1685503 30363525 0 2 0 [(43,18),(157,18),(15583,61),(131071,29)]) else none
private def state296 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,6121,8191,12241,15583,97927,131071]
private def pick296 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2331 then some (quoteOffer s 524287 3634829 0 2 0 [(43,5),(157,5),(823,10),(8191,14),(15583,8)]) else 
  if tag=499 then some (quoteOffer s 524287 30011809 0 2 0 [(43,27),(157,27),(823,90),(8191,115),(15583,61),(131071,29),(524287,115)]) else none
private def state297 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,6121,8191,12241,15583,131071]
private def pick297 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3978 then some (quoteOffer s 283111 3579301 524286 2 0 [(43,5),(157,5),(823,10),(8191,14),(12241,37),(15583,8)]) else 
  if tag=2050 then some (quoteOffer s 283111 11577745 524286 16 0 [(8191,354),(12241,946),(15583,186),(131071,89),(283111,41)]) else 
  if tag=3436 then some (quoteOffer s 524221 2501217 524286 16 0 [(823,48),(12241,52),(15583,41)]) else 
  if tag=2107 then some (quoteOffer s 524287 3378271 0 2 0 [(157,5),(823,9),(15583,7),(391711,18),(524287,13)]) else 
  if tag=760 then some (quoteOffer s 524287 4027059 0 256 0 [(43,555),(157,621),(823,1375),(15583,1034),(391711,2632),(524287,1967)]) else none
private def state298 : State := follow initial [11,31,43,61,79,157,383,487,823,1531,3061,6121,8191,12241]
private def pick298 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=48 then some (quoteOffer s 283111 1548951 524286 2 0 [(157,6),(487,6),(12241,16)]) else 
  if tag=2551 then some (quoteOffer s 258421 2345517 524286 2 0 [(8191,36),(12241,24),(15583,5)]) else 
  if tag=2608 then some (quoteOffer s 283111 1337245 524286 2 0 [(12241,14),(262111,11)]) else 
  if tag=568 then some (quoteOffer s 283111 1623587 524286 256 0 [(157,680),(487,680),(12241,2123)]) else 
  if tag=846 then some (quoteOffer s 283111 2745405 524286 2 0 [(12241,29),(15583,6),(262111,21)]) else 
  if tag=290 then some (quoteOffer s 524287 3596223 0 2 0 [(43,5),(157,13),(487,12),(823,10),(524287,14)]) else none
private def state299 : State := follow initial [11,31,43,61,79,157,383,487,823,1531]
private def state300 : State := follow initial [11,31,43,61,79]
private def pick300 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1951 then some (quoteOffer s 383 4129 0 2 11 [(103,21),(43,9),(61,34),(79,27)]) else 
  if tag=4016 then some (quoteOffer s 1951 12061 8190 2 0 [(43,9),(157,10),(1531,16)]) else 
  if tag=886 then some (quoteOffer s 5503 21677 8190 16 0 [(103,53),(487,45),(3061,114)]) else none
private def state301 : State := follow initial [11,31,43]
private def pick301 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4069 then some (quoteOffer s 191 10537 8190 16 1049 [(5,368),(103,411),(43,287),(61,694),(127,174)]) else 
  if tag=488 then some (quoteOffer s 313 2053 0 2 22 [(103,10),(31,9),(127,6),(157,5)]) else 
  if tag=1303 then some (quoteOffer s 383 2569 0 2 8 [(103,13),(31,11),(43,5),(127,7),(313,5)]) else none
private def state302 : State := follow initial [11]
private def pick302 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3948 then some (quoteOffer s 127 4681 0 2 115 [(103,23),(11,30),(61,39),(79,121)]) else 
  if tag=302 then some (quoteOffer s 127 729 0 2 17 [(11,6),(79,19)]) else 
  if tag=2596 then some (quoteOffer s 191 8653 8190 4 215 [(103,85),(11,50),(61,143),(127,33),(157,222)]) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state183,state79,state208,state43,state196,state239,state33] := by
  have checked33 : impossible state33 := replay [] True.intro (fun _ => none) state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro (fun _ => none) state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro pick37 state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state37] ⟨checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro (fun _ => none) state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [state36,state38,state39,state40] ⟨checked36,checked38,checked39,checked40,True.intro⟩ pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state34,state35,state41,state42] ⟨checked34,checked35,checked41,checked42,True.intro⟩ pick43 state43 (by decide +kernel)
  have checked62 : impossible state62 := replay [] True.intro (fun _ => none) state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [state62] ⟨checked62,True.intro⟩ (fun _ => none) state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro (fun _ => none) state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro (fun _ => none) state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro (fun _ => none) state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state64,state65,state66] ⟨checked64,checked65,checked66,True.intro⟩ pick67 state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [state63,state67] ⟨checked63,checked67,True.intro⟩ pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro pick69 state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro (fun _ => none) state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro pick71 state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [state71] ⟨checked71,True.intro⟩ pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [] True.intro pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [state74] ⟨checked74,True.intro⟩ pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [state68,state69,state70,state72,state73,state75] ⟨checked68,checked69,checked70,checked72,checked73,checked75,True.intro⟩ pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro pick77 state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [state76,state77,state78] ⟨checked76,checked77,checked78,True.intro⟩ pick79 state79 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [] True.intro (fun _ => none) state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [state140,state141] ⟨checked140,checked141,True.intro⟩ (fun _ => none) state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro (fun _ => none) state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [state143,state144] ⟨checked143,checked144,True.intro⟩ pick145 state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro (fun _ => none) state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [state146] ⟨checked146,True.intro⟩ pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [state145,state147] ⟨checked145,checked147,True.intro⟩ pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro (fun _ => none) state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [state142,state148,state149] ⟨checked142,checked148,checked149,True.intro⟩ pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state150] ⟨checked150,True.intro⟩ pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [state151] ⟨checked151,True.intro⟩ pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [] True.intro pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro (fun _ => none) state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [state154] ⟨checked154,True.intro⟩ pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [state153,state155] ⟨checked153,checked155,True.intro⟩ pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [] True.intro pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro pick158 state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [] True.intro (fun _ => none) state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [state160] ⟨checked160,True.intro⟩ pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [state159,state161] ⟨checked159,checked161,True.intro⟩ pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [] True.intro (fun _ => none) state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [state163] ⟨checked163,True.intro⟩ pick164 state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro pick165 state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro (fun _ => none) state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state166] ⟨checked166,True.intro⟩ pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state164,state165,state167] ⟨checked164,checked165,checked167,True.intro⟩ pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [state169] ⟨checked169,True.intro⟩ pick170 state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro pick171 state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro pick172 state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [state171,state172,state173] ⟨checked171,checked172,checked173,True.intro⟩ pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state170,state174] ⟨checked170,checked174,True.intro⟩ pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state158,state162,state168,state175] ⟨checked158,checked162,checked168,checked175,True.intro⟩ pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state176,state177,state178] ⟨checked176,checked177,checked178,True.intro⟩ pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro (fun _ => none) state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state179,state181] ⟨checked179,checked181,True.intro⟩ (fun _ => none) state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [state152,state156,state157,state182] ⟨checked152,checked156,checked157,checked182,True.intro⟩ pick183 state183 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro (fun _ => none) state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [] True.intro (fun _ => none) state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [] True.intro pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [state190,state191,state192] ⟨checked190,checked191,checked192,True.intro⟩ pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [] True.intro (fun _ => none) state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro pick195 state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state193,state194,state195] ⟨checked193,checked194,checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [] True.intro (fun _ => none) state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state197] ⟨checked197,True.intro⟩ (fun _ => none) state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state198] ⟨checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [] True.intro (fun _ => none) state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro pick201 state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [state201] ⟨checked201,True.intro⟩ (fun _ => none) state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [] True.intro pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [state199,state200,state202,state203] ⟨checked199,checked200,checked202,checked203,True.intro⟩ pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [] True.intro (fun _ => none) state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [state206] ⟨checked206,True.intro⟩ (fun _ => none) state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state204,state205,state207] ⟨checked204,checked205,checked207,True.intro⟩ pick208 state208 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [state238] ⟨checked238,True.intro⟩ (fun _ => none) state239 (by decide +kernel)
  exact ⟨checked183,checked79,checked208,checked43,checked196,checked239,checked33,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state113,state232,state16,state250,state32,state187,state254,state189,state138] := by
  have checked0 : impossible state0 := replay [] True.intro pick0 state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [] True.intro (fun _ => none) state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro (fun _ => none) state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state1,state2] ⟨checked1,checked2,True.intro⟩ pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro (fun _ => none) state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro (fun _ => none) state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state6] ⟨checked6,True.intro⟩ pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro pick8 state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state5,state7,state8] ⟨checked5,checked7,checked8,True.intro⟩ pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state9] ⟨checked9,True.intro⟩ pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro (fun _ => none) state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state11,state12] ⟨checked11,checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [state4,state10,state13] ⟨checked4,checked10,checked13,True.intro⟩ pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state0,state3,state14] ⟨checked0,checked3,checked14,True.intro⟩ (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [state15] ⟨checked15,True.intro⟩ (fun _ => none) state16 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro (fun _ => none) state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [] True.intro (fun _ => none) state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state27,state28] ⟨checked27,checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state29] ⟨checked29,True.intro⟩ pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro pick31 state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state25,state26,state30,state31] ⟨checked25,checked26,checked30,checked31,True.intro⟩ pick32 state32 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro (fun _ => none) state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [state80] ⟨checked80,True.intro⟩ pick81 state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state81] ⟨checked81,True.intro⟩ pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [state82] ⟨checked82,True.intro⟩ pick83 state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [state83,state84] ⟨checked83,checked84,True.intro⟩ pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro (fun _ => none) state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state86,state87] ⟨checked86,checked87,True.intro⟩ pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [state88] ⟨checked88,True.intro⟩ pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro (fun _ => none) state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [state89,state90] ⟨checked89,checked90,True.intro⟩ pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [] True.intro pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [state92] ⟨checked92,True.intro⟩ pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [state93] ⟨checked93,True.intro⟩ pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state91,state94] ⟨checked91,checked94,True.intro⟩ pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [] True.intro pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [state85,state95,state96] ⟨checked85,checked95,checked96,True.intro⟩ pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro (fun _ => none) state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state98] ⟨checked98,True.intro⟩ pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state99] ⟨checked99,True.intro⟩ pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro (fun _ => none) state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro (fun _ => none) state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [state102] ⟨checked102,True.intro⟩ pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [] True.intro pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state101,state103,state104] ⟨checked101,checked103,checked104,True.intro⟩ pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro (fun _ => none) state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state105,state106] ⟨checked105,checked106,True.intro⟩ pick107 state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro (fun _ => none) state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [state108] ⟨checked108,True.intro⟩ pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro (fun _ => none) state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state109,state110] ⟨checked109,checked110,True.intro⟩ pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [state107,state111] ⟨checked107,checked111,True.intro⟩ pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [state97,state100,state112] ⟨checked97,checked100,checked112,True.intro⟩ (fun _ => none) state113 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro pick138 state138 (by decide +kernel)
  have checked185 : impossible state185 := replay [] True.intro pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state185] ⟨checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state186] ⟨checked186,True.intro⟩ pick187 state187 (by decide +kernel)
  have checked189 : impossible state189 := replay [] True.intro pick189 state189 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro (fun _ => none) state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [] True.intro (fun _ => none) state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [state210] ⟨checked210,True.intro⟩ (fun _ => none) state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [state211,state212] ⟨checked211,checked212,True.intro⟩ pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [] True.intro pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [state214,state215] ⟨checked214,checked215,True.intro⟩ pick216 state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [state209,state213,state216] ⟨checked209,checked213,checked216,True.intro⟩ pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro (fun _ => none) state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state217,state218] ⟨checked217,checked218,True.intro⟩ pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [] True.intro pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [state221] ⟨checked221,True.intro⟩ pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [state222] ⟨checked222,True.intro⟩ pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [] True.intro (fun _ => none) state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [state223,state224] ⟨checked223,checked224,True.intro⟩ pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [] True.intro (fun _ => none) state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [] True.intro pick228 state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [state226,state227,state228] ⟨checked226,checked227,checked228,True.intro⟩ pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state229] ⟨checked229,True.intro⟩ (fun _ => none) state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [state225,state230] ⟨checked225,checked230,True.intro⟩ pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [state219,state220,state231] ⟨checked219,checked220,checked231,True.intro⟩ (fun _ => none) state232 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [] True.intro pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [state240,state241] ⟨checked240,checked241,True.intro⟩ pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro (fun _ => none) state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [state243] ⟨checked243,True.intro⟩ (fun _ => none) state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [state244] ⟨checked244,True.intro⟩ (fun _ => none) state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [] True.intro pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [state242,state245,state246] ⟨checked242,checked245,checked246,True.intro⟩ pick247 state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [] True.intro (fun _ => none) state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [state248] ⟨checked248,True.intro⟩ (fun _ => none) state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [state247,state249] ⟨checked247,checked249,True.intro⟩ (fun _ => none) state250 (by decide +kernel)
  have checked254 : impossible state254 := replay [] True.intro pick254 state254 (by decide +kernel)
  exact ⟨checked113,checked232,checked16,checked250,checked32,checked187,checked254,checked189,checked138,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state286,state137,state61,state299,state24,state237,state252] := by
  have checked17 : impossible state17 := replay [] True.intro (fun _ => none) state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [] True.intro (fun _ => none) state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro (fun _ => none) state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [state19] ⟨checked19,True.intro⟩ pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state20] ⟨checked20,True.intro⟩ pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [state17,state18,state21] ⟨checked17,checked18,checked21,True.intro⟩ pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state22] ⟨checked22,True.intro⟩ pick23 state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state23] ⟨checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro (fun _ => none) state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state44,state45] ⟨checked44,checked45,True.intro⟩ (fun _ => none) state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [] True.intro pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [state47] ⟨checked47,True.intro⟩ (fun _ => none) state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state46,state48] ⟨checked46,checked48,True.intro⟩ pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro pick50 state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state49,state50] ⟨checked49,checked50,True.intro⟩ pick51 state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state53] ⟨checked53,True.intro⟩ pick54 state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state52,state54] ⟨checked52,checked54,True.intro⟩ pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state57] ⟨checked57,True.intro⟩ pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state58] ⟨checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state55,state56,state59] ⟨checked55,checked56,checked59,True.intro⟩ (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state51,state60] ⟨checked51,checked60,True.intro⟩ (fun _ => none) state61 (by decide +kernel)
  have checked114 : impossible state114 := replay [] True.intro pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro (fun _ => none) state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state115,state116] ⟨checked115,checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro (fun _ => none) state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [] True.intro pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state118,state119] ⟨checked118,checked119,True.intro⟩ pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [] True.intro pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [state117,state120,state121] ⟨checked117,checked120,checked121,True.intro⟩ pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [state114,state122] ⟨checked114,checked122,True.intro⟩ pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [] True.intro (fun _ => none) state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [state124,state125,state126] ⟨checked124,checked125,checked126,True.intro⟩ pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state123,state127] ⟨checked123,checked127,True.intro⟩ pick128 state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro (fun _ => none) state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state129] ⟨checked129,True.intro⟩ pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro (fun _ => none) state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state131] ⟨checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro pick133 state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [state128,state130,state132,state133] ⟨checked128,checked130,checked132,checked133,True.intro⟩ pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro (fun _ => none) state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [state135] ⟨checked135,True.intro⟩ pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state134,state136] ⟨checked134,checked136,True.intro⟩ (fun _ => none) state137 (by decide +kernel)
  have checked233 : impossible state233 := replay [] True.intro (fun _ => none) state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [] True.intro (fun _ => none) state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro pick235 state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state234,state235] ⟨checked234,checked235,True.intro⟩ pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [state233,state236] ⟨checked233,checked236,True.intro⟩ pick237 state237 (by decide +kernel)
  have checked252 : impossible state252 := replay [] True.intro (fun _ => none) state252 (by decide +kernel)
  have checked255 : impossible state255 := replay [] True.intro (fun _ => none) state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [state255] ⟨checked255,True.intro⟩ pick256 state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [] True.intro (fun _ => none) state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [state257] ⟨checked257,True.intro⟩ pick258 state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [] True.intro (fun _ => none) state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [state258,state259] ⟨checked258,checked259,True.intro⟩ pick260 state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [state260] ⟨checked260,True.intro⟩ pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [state261] ⟨checked261,True.intro⟩ (fun _ => none) state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [] True.intro pick263 state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro pick264 state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [] True.intro pick265 state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [state264,state265] ⟨checked264,checked265,True.intro⟩ pick266 state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [] True.intro (fun _ => none) state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [state263,state266,state267] ⟨checked263,checked266,checked267,True.intro⟩ pick268 state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [state268] ⟨checked268,True.intro⟩ (fun _ => none) state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [] True.intro pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [] True.intro (fun _ => none) state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [] True.intro (fun _ => none) state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro (fun _ => none) state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [state272,state273] ⟨checked272,checked273,True.intro⟩ (fun _ => none) state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [] True.intro (fun _ => none) state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [] True.intro (fun _ => none) state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [state276] ⟨checked276,True.intro⟩ (fun _ => none) state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [] True.intro pick278 state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [] True.intro (fun _ => none) state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [state279] ⟨checked279,True.intro⟩ pick280 state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [] True.intro pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state274,state275,state277,state278,state280,state281] ⟨checked274,checked275,checked277,checked278,checked280,checked281,True.intro⟩ pick282 state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [] True.intro (fun _ => none) state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [state283] ⟨checked283,True.intro⟩ pick284 state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [state262,state269,state270,state271,state282,state284] ⟨checked262,checked269,checked270,checked271,checked282,checked284,True.intro⟩ pick285 state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [state256,state285] ⟨checked256,checked285,True.intro⟩ (fun _ => none) state286 (by decide +kernel)
  have checked288 : impossible state288 := replay [] True.intro (fun _ => none) state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [state288] ⟨checked288,True.intro⟩ pick289 state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [state289] ⟨checked289,True.intro⟩ pick290 state290 (by decide +kernel)
  have checked291 : impossible state291 := replay [] True.intro pick291 state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [state290,state291] ⟨checked290,checked291,True.intro⟩ (fun _ => none) state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [] True.intro (fun _ => none) state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [] True.intro (fun _ => none) state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [state293,state294] ⟨checked293,checked294,True.intro⟩ pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [state295] ⟨checked295,True.intro⟩ pick296 state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [] True.intro pick297 state297 (by decide +kernel)
  have checked298 : impossible state298 := replay [state296,state297] ⟨checked296,checked297,True.intro⟩ pick298 state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [state292,state298] ⟨checked292,checked298,True.intro⟩ (fun _ => none) state299 (by decide +kernel)
  exact ⟨checked286,checked137,checked61,checked299,checked24,checked237,checked252,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked183 : impossible state183 := @group0.1
  have checked79 : impossible state79 := @group0.2.1
  have checked208 : impossible state208 := @group0.2.2.1
  have checked43 : impossible state43 := @group0.2.2.2.1
  have checked196 : impossible state196 := @group0.2.2.2.2.1
  have checked239 : impossible state239 := @group0.2.2.2.2.2.1
  have checked33 : impossible state33 := @group0.2.2.2.2.2.2.1
  have checked113 : impossible state113 := @group1.1
  have checked232 : impossible state232 := @group1.2.1
  have checked16 : impossible state16 := @group1.2.2.1
  have checked250 : impossible state250 := @group1.2.2.2.1
  have checked32 : impossible state32 := @group1.2.2.2.2.1
  have checked187 : impossible state187 := @group1.2.2.2.2.2.1
  have checked254 : impossible state254 := @group1.2.2.2.2.2.2.1
  have checked189 : impossible state189 := @group1.2.2.2.2.2.2.2.1
  have checked138 : impossible state138 := @group1.2.2.2.2.2.2.2.2.1
  have checked286 : impossible state286 := @group2.1
  have checked137 : impossible state137 := @group2.2.1
  have checked61 : impossible state61 := @group2.2.2.1
  have checked299 : impossible state299 := @group2.2.2.2.1
  have checked24 : impossible state24 := @group2.2.2.2.2.1
  have checked237 : impossible state237 := @group2.2.2.2.2.2.1
  have checked252 : impossible state252 := @group2.2.2.2.2.2.2.1
  have checked139 : impossible state139 := replay [state79,state113,state137,state138] ⟨checked79,checked113,checked137,checked138,True.intro⟩ pick139 state139 (by decide +kernel)
  have checked184 : impossible state184 := replay [state61,state139,state183] ⟨checked61,checked139,checked183,True.intro⟩ pick184 state184 (by decide +kernel)
  have checked188 : impossible state188 := replay [state32,state33,state43,state184,state187] ⟨checked32,checked33,checked43,checked184,checked187,True.intro⟩ pick188 state188 (by decide +kernel)
  have checked251 : impossible state251 := replay [state208,state232,state237,state239,state250] ⟨checked208,checked232,checked237,checked239,checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked253 : impossible state253 := replay [state251,state252] ⟨checked251,checked252,True.intro⟩ (fun _ => none) state253 (by decide +kernel)
  have checked287 : impossible state287 := replay [state253,state254,state286] ⟨checked253,checked254,checked286,True.intro⟩ pick287 state287 (by decide +kernel)
  have checked300 : impossible state300 := replay [state188,state189,state196,state287,state299] ⟨checked188,checked189,checked196,checked287,checked299,True.intro⟩ pick300 state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [state24,state300] ⟨checked24,checked300,True.intro⟩ pick301 state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [state16,state301] ⟨checked16,checked301,True.intro⟩ pick302 state302 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state302] ⟨checked302,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT4003.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H3 := by
  exact OMA.SuppliersT4003.Search.finish (fun C h64 Q hfit => OMA.SuppliersT4003.Search.checkedInitial C h64 Q hfit)
