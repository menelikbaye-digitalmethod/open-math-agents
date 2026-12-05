import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1
-- Credit: @sarrazola


/-!
Write the residual odd exponent as k and put g = 2^(2^r*d). Mark a prime of k
if it is 2 modulo 3 and divides g^k+1. Removing marked primes in decreasing
order preserves all smaller marked seed divisors: their multiplicative orders
divide t-1. In the opposite direction, every copy of a marked prime forces
a fresh residue-two seed divisor by ExponentDescent.successor. Hence the sum
of all marked valuations is at most 44. Rebuilding in increasing prime order
also bounds the *size* of each next prime in terms of the previous exponent.
This proves uniform boundedness whenever the unmarked part is bounded, in
particular when k consists entirely of marked primes. The two remaining
hypotheses concern only the complementary prime powers.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.SeedBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

theorem odd_lift {x y : ℕ} (odd : Odd y) : x+1 ∣ x^y+1 := by
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1

theorem strip_power {t q g u k v : ℕ} (pt : t.Prime) (pq : q.Prime) (le : t ≤ q)
    (split : q^v*k = u) (odd : Odd u) (hit : t ∣ g^u+1) : t ∣ g^k+1 := by
  have ko : Odd k := by
    have ou : Odd (q^v*k) := split ▸ odd
    exact (Nat.odd_mul.mp ou).2
  let : Fact t.Prime := ⟨pt⟩
  let y := -(g : ZMod t)
  have yu : y^u=1 := by
    have h := (ZMod.natCast_eq_zero_iff _ t).mpr hit
    push_cast at h
    dsimp [y]
    rw [odd.neg_pow]
    linear_combination -h
  have yn : y ≠ 0 := fun z => by simpa [z,zero_pow odd.pos.ne'] using yu
  have dvd := orderOf_dvd_of_pow_eq_one yu
  have limit := Nat.le_of_dvd (Nat.sub_pos_of_lt pt.one_lt) (ZMod.orderOf_dvd_card_sub_one yn)
  have op : 0 < orderOf y := Nat.pos_of_dvd_of_pos dvd odd.pos
  have cq : Nat.Coprime (orderOf y) q := (pq.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd op h; omega)).symm
  rw [←split] at dvd
  have yk := orderOf_dvd_iff_pow_eq_one.mp (cq.pow_right v |>.dvd_of_dvd_mul_left dvd)
  apply (ZMod.natCast_eq_zero_iff _ t).mp
  change ((g^k+1 : ℕ) : ZMod t) = 0
  push_cast
  dsimp [y] at yk
  rw [ko.neg_pow] at yk
  linear_combination -yk

theorem strip_large_prime {t q g u : ℕ} (pt : t.Prime) (pq : q.Prime) (le : t ≤ q)
    (odd : Odd u) (hit : t ∣ g^u+1) :
    t ∣ g^(u/q^u.factorization q)+1 :=
  strip_power pt pq le (Nat.mul_div_cancel' (Nat.ordProj_dvd u q)) odd hit

theorem count_growth {g q k : ℕ} (eg : Even g) (mg : g%3=1) (hq : q.Prime)
    (oq : Odd q) (qm : q%3=2) (ok : Odd k) (base : q ∣ g^k+1) (v : ℕ) :
    v+((g^k+1).primeFactors.filter (fun t => t%3=2)).card ≤
      ((g^(q^v*k)+1).primeFactors.filter (fun t => t%3=2)).card := by
  induction v with
  | zero => simp
  | succ v ih =>
    let e := q^v*k
    let x := g^e
    have eo : Odd e := (oq.pow (n:=v)).mul ok
    have ex : Even x := eg.pow_of_ne_zero eo.pos.ne'
    have mx : x%3=1 := by
      simpa only [x,Nat.ModEq,one_pow,Nat.one_mod] using
        (show g ≡ 1 [MOD 3] from mg).pow e
    have bx : q ∣ x+1 := by
      have := base.trans (odd_lift (x:=g^k) (oq.pow (n:=v)))
      simpa only [x,e,←pow_mul,Nat.mul_comm k] using this
    obtain ⟨s,ps,sm,ds,ns,_,_⟩ := ExponentDescent.successor ex mx hq oq qm bx
    have de : x^q=g^(q^(v+1)*k) := by
      dsimp [x,e]; rw [←pow_mul,pow_succ]; congr 1; ring
    have div : x+1 ∣ x^q+1 := odd_lift oq
    have sub : (x+1).primeFactors.filter (fun t => t%3=2) ⊆
        (x^q+1).primeFactors.filter (fun t => t%3=2) := by
      intro t ht
      obtain ⟨hm,cm⟩ := mem_filter.mp ht
      obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp hm
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨tp,td.trans div,by omega⟩,cm⟩
    have inside : s ∈ (x^q+1).primeFactors.filter (fun t => t%3=2) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ps,ds,by omega⟩,sm⟩
    have outside : s ∉ (x+1).primeFactors.filter (fun t => t%3=2) :=
      fun h => ns (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    have increase := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun h => outside (h ▸ inside)⟩)
    rw [de] at increase
    change v+_ ≤ ((x+1).primeFactors.filter (fun t => t%3=2)).card at ih
    omega

theorem simultaneous (g : ℕ) (eg : Even g) (mg : g%3=1) (T : Finset ℕ) (u : ℕ)
    (odd : Odd u) (marked : ∀ q ∈ T, q.Prime ∧ Odd q ∧ q%3=2 ∧ q ∣ g^u+1) :
    ((g+1).primeFactors.filter (fun t => t%3=2)).card + ∑ q ∈ T, u.factorization q ≤
      ((g^u+1).primeFactors.filter (fun t => t%3=2)).card := by
  classical
  induction T using Finset.induction_on_max generalizing u with
  | empty =>
    simp only [sum_empty,add_zero]
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hm,cm⟩ := mem_filter.mp ht
    obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp hm
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨tp,td.trans (odd_lift odd),by omega⟩,cm⟩
  | insert q T largest ih =>
    obtain ⟨pq,oq,qm,qhit⟩ := marked q (mem_insert_self ..)
    let v := u.factorization q
    let k := u/q^v
    have split : q^v*k=u := Nat.mul_div_cancel' (Nat.ordProj_dvd u q)
    have ok : Odd k := (Nat.odd_mul.mp (split ▸ odd)).2
    have mt (t : ℕ) (ht : t ∈ T) : t.Prime ∧ Odd t ∧ t%3=2 ∧ t ∣ g^k+1 := by
      obtain ⟨tp,ot,tm,td⟩ := marked t (mem_insert_of_mem ht)
      exact ⟨tp,ot,tm,strip_large_prime tp pq (largest t ht).le odd td⟩
    have base := strip_large_prime pq pq (le_refl q) odd qhit
    have rise := count_growth eg mg pq oq qm ok base v
    rw [split] at rise
    have first := ih k ok mt
    have terms : ∑ t ∈ T, k.factorization t = ∑ t ∈ T, u.factorization t := by
      apply Finset.sum_congr rfl
      intro t ht
      have diff := (largest t ht).ne
      have nz := pow_ne_zero v pq.ne_zero
      have h := congrArg (fun n : ℕ => n.factorization t) split
      rw [Nat.factorization_mul nz ok.pos.ne',Finsupp.add_apply,Nat.factorization_pow,
          Finsupp.smul_apply,Nat.factorization_eq_zero_of_not_dvd
            (fun h => diff ((Nat.prime_dvd_prime_iff_eq (mt t ht).1 pq).mp h)),smul_zero,zero_add] at h
      exact h
    rw [terms] at first
    rw [Finset.sum_insert (fun h => (largest q h).false)]
    change _ + (v+_) ≤ _
    omega


theorem rebuild (g U M D : ℕ) (hg : 1 ≤ g) :
    ∃ K : ℕ, ∀ (T : Finset ℕ) (e : ℕ → ℕ) (w : ℕ),
      T.card ≤ D → w ≤ U → Odd (w*∏ q ∈ T, q^e q) →
      (∀ q ∈ T, q.Prime ∧ e q ≤ M ∧ q ∣ g^(w*∏ p ∈ T, p^e p)+1) →
      w*∏ q ∈ T, q^e q ≤ K := by
  classical
  induction D with
  | zero =>
    refine ⟨U,?_⟩
    intro T e w size hw _ _
    have emp : T=∅ := Finset.card_eq_zero.mp (by omega)
    simpa [emp] using hw
  | succ D ih =>
    obtain ⟨K,bound⟩ := ih
    refine ⟨max U ((g^K+1)^M*K),?_⟩
    intro T e w size hw odd marks
    by_cases non : T.Nonempty
    · let q := T.max' non
      let T' := T.erase q
      let v := w*∏ p ∈ T', p^e p
      have member : q ∈ T := T.max'_mem non
      have decomp : q^e q*v = w*∏ p ∈ T, p^e p := by
        dsimp [v,T']
        rw [←Finset.mul_prod_erase T (fun t => t^e t) member]
        ring
      have small : T'.card ≤ D := by
        dsimp [T']; rw [Finset.card_erase_of_mem member]
        omega
      have ov : Odd v := (Nat.odd_mul.mp (decomp ▸ odd)).2
      obtain ⟨pq,eq,root⟩ := marks q member
      have sub (p : ℕ) (pm : p∈T') : p.Prime ∧ e p ≤ M ∧ p ∣ g^v+1 := by
        have hm : p∈T := Finset.mem_of_mem_erase pm
        obtain ⟨pp,ep,dp⟩ := marks p hm
        exact ⟨pp,ep,strip_power pp pq (T.le_max' p hm) decomp odd dp⟩
      have vk : v ≤ K := bound T' e w small hw ov sub
      have qr := strip_power pq pq (le_refl q) decomp odd root
      have qk : q ≤ g^K+1 := (Nat.le_of_dvd (by omega) qr).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right hg vk) 1)
      have qp : q^e q ≤ (g^K+1)^M :=
        (Nat.pow_le_pow_left qk (e q)).trans (Nat.pow_le_pow_right (by positivity) eq)
      rw [←decomp]
      exact (Nat.mul_le_mul qp vk).trans (le_max_right ..)
    · have emp := Finset.not_nonempty_iff_eq_empty.mp non
      simp [emp]
      exact Or.inl hw

theorem bounded_unmarked (g U D : ℕ) (hg : 1 ≤ g) :
    ∃ K : ℕ, ∀ k : ℕ, Even g → g%3=1 → Odd k →
    ((g^k+1).primeFactors.filter (fun t => t%3=2)).card ≤ D →
    (∏ q ∈ k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ g^k+1)), q^k.factorization q) ≤ U →
    k ≤ K := by
  classical
  obtain ⟨K,bound⟩ := rebuild g U D D hg
  refine ⟨K,?_⟩
  intro k eg mg ok count small
  let T := k.primeFactors.filter (fun q => q%3=2 ∧ q ∣ g^k+1)
  let w := ∏ q ∈ k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ g^k+1)), q^k.factorization q
  have split : w * ∏ q ∈ T, q^k.factorization q = k := by
    rw [mul_comm]
    exact (prod_filter_mul_prod_filter_not k.primeFactors _ _).trans
      (Nat.prod_primeFactors_pow_factorization ok.pos.ne').symm
  have marked (q : ℕ) (hq : q ∈ T) : q.Prime ∧ Odd q ∧ q%3=2 ∧ q ∣ g^k+1 := by
    obtain ⟨hm,cm,hit⟩ := mem_filter.mp hq
    obtain ⟨pq,dv,_⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨b,hb⟩ := dv
    exact ⟨pq,(Nat.odd_mul.mp (hb ▸ ok)).1,cm,hit⟩
  have budget := simultaneous g eg mg T k ok marked
  have sumle : ∑ q ∈ T, k.factorization q ≤ D := by omega
  have tc : T.card ≤ D := calc
    T.card = ∑ _q ∈ T, 1 := by simp
    _ ≤ ∑ q ∈ T, k.factorization q := Finset.sum_le_sum (fun q hq =>
      (marked q hq).1.factorization_pos_of_dvd ok.pos.ne'
        (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1))
    _ ≤ D := sumle
  rw [←split]
  apply bound T (fun q => k.factorization q) w tc small (by rw [split]; exact ok)
  intro q hq
  exact ⟨(marked q hq).1,(Finset.single_le_sum (fun t (_ : t ∈ T) =>
    Nat.zero_le (k.factorization t)) hq).trans sumle,by rw [split]; exact (marked q hq).2.2.2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.SeedBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.SeedBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

theorem seed_subset {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (low : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (h16 : 16 ∣ padicValNat 2 n)
    (pos : 0 < padicValNat 2 n) :
    ((2^(padicValNat 2 n)+1).primeFactors.filter (fun t => t%3=2)) ⊆ S := by
  let a := padicValNat 2 n
  have small {p : ℕ} (hp : p.Prime) (pn : p ≠ 2) (sm : p < 128) : ¬ p^2 ∣ n :=
    fun sq => (not_le_of_gt sm) (low p ((hS p).mpr ⟨hp,pn,sq⟩))
  have f5 : n.factorization 5 = 1 := by
    have lo := (by decide : Nat.Prime 5).factorization_pos_of_dvd h.2.ne' h5
    have hi : ¬ 2 ≤ n.factorization 5 := fun he => small (by decide : Nat.Prime 5) (by decide) (by decide)
      (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization h.2.ne').mpr he)
    omega
  intro q hq
  obtain ⟨hm,cm⟩ := Finset.mem_filter.mp hq
  obtain ⟨pq,hit,_⟩ := Nat.mem_primeFactors.mp hm
  have ne2 : q ≠ 2 := fun he => by
    have even := (show Even (2:ℕ) by decide).pow_of_ne_zero pos.ne'
    exact even.add_one.not_two_dvd_nat (he ▸ hit)
  have ne5 : q ≠ 5 := fun he => by
    obtain ⟨i,hi⟩ := h16
    have mod5 : (2:ℕ)^(padicValNat 2 n)%5=1 := by
      rw [hi,pow_mul]
      simpa only [Nat.ModEq,one_pow,Nat.one_mod] using
        (show (2:ℕ)^16 ≡ 1 [MOD 5] by decide).pow i
    subst q
    omega
  exact (hS q).mpr ⟨pq,ne2,FermatCore.repeated_of_seed h (dvd_of_one_le_padicValNat pos) h5 f5
    (small (by decide : Nat.Prime 3) (by decide) (by decide)) pq ne2 ne5 cm hit⟩
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.SeedBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2^a+1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    1 < d → Odd d → d ∣ p-1 → d ∣ a/2^r →
      let k := (a/2^r)/d
      let T := k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3=1), q^k.factorization q) ≤ K

def H2 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2^a+1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    1 < d → Odd d → d ∣ p-1 → d ∣ a/2^r →
      let k := (a/2^r)/d
      let T := k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3≠1), q^k.factorization q) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  classical
  intro h₁ h₂ z r p
  obtain ⟨L,lim₁⟩ := h₁ z r p
  obtain ⟨B,lim₂⟩ := h₂ z r p
  let d := orderOf (-((2 : ZMod p)^(2^r)))
  let g : ℕ := 2^(2^r*d)
  obtain ⟨K,bound⟩ := SeedBudget.bounded_unmarked g (L*B) 44 (Nat.one_le_pow _ _ (by decide))
  refine ⟨K,?_⟩
  intro n hn
  intro a
  intro S hS ns low rat h3 h5 h7 h19 h31 h223 h607 exclusion h16 rem age rank mass card
  intro zin zm zlo zhi pin phi nf hit rh actualD dg od dp da
  let k := (a/2^r)/d
  have pos : 0<a := lt_of_lt_of_le (by decide : 0 < 48) age
  have hr : 0<r := by
    have lower := (padicValNat_dvd_iff_le pos.ne').mp (show 2^4 ∣ a from h16)
    change padicValNat 2 a = r at rank
    exact lt_of_lt_of_le (by decide : 0 < 4) (rank ▸ lower)
  have apos : 2^r*(a/2^r)=a := Nat.mul_div_cancel' (by rw [←rank]; exact pow_padicValNat_dvd)
  have dk : d*k = a/2^r := Nat.mul_div_cancel' da
  have full : (2^r*d)*k=a := by rw [Nat.mul_assoc,dk,apos]
  have seed : g^k=2^a := by dsimp [g]; rw [←pow_mul,full]
  have oe : Odd (a/2^r) := Nat.not_even_iff_odd.mp (fun e => by
    have no := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
    rw [Nat.factorization_def a Nat.prime_two,rank] at no
    exact no (even_iff_two_dvd.mp e))
  have ok := (Nat.odd_mul.mp (dk ▸ oe)).2
  have dpos : 0<d := lt_trans Nat.zero_lt_one dg
  have eg : Even g := (show Even (2:ℕ) by decide).pow_of_ne_zero (Nat.mul_pos (by positivity) dpos).ne'
  have mg : g%3=1 := by
    obtain ⟨j,hj⟩ := ((show Even (2:ℕ) by decide).pow_of_ne_zero hr.ne').mul_right d
    have eq : 2^r*d=2*j := hj.trans (two_mul j).symm
    dsimp [g]; rw [eq,pow_mul]
    simpa only [Nat.ModEq,one_pow,Nat.one_mod] using
      (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
  apply bound k eg mg ok
  · rw [seed]
    exact (Finset.card_le_card (SeedBudget.seed_subset hn hS (fun q hq => (low q hq).1)
      h5 h16 pos)).trans card
  · rw [seed]
    have l := lim₁ n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 exclusion h16 rem age rank mass card
      zin zm zlo zhi pin phi nf hit rh dg od dp da
    have b := lim₂ n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 exclusion h16 rem age rank mass card
      zin zm zlo zhi pin phi nf hit rh dg od dp da
    rw [←Finset.prod_filter_mul_prod_filter_not _ (fun q : ℕ => q%3=1)]
    exact Nat.mul_le_mul l b

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1
