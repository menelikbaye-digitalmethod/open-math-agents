import OMAStatements.S_oeis_a396456

/-! Power-of-two differences force one member of a prime-complete pair to be
a power of two. The seven normalized pairs come from odd factors of
the forms 2^m - 1 and 2^m + 1. H2 is a consequence of Dusart's explicit
prime-interval bound. Only (32,36) among those seven families shares its
next prime. H3 concerns differences with an odd prime factor. -/

namespace OMA.R_oeis_a396456_R1
open OMA.S_oeis_a396456

def H1 : Prop :=
  ∀ b m : ℕ, 0 < b → PrimeComplete (2^b*(2^m-1)) → m=1 ∨ m=2 ∨ m=4

def H2 : Prop :=
  ∀ x : ℕ, 396738 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 15*p ≤ 16*x

def H3 : Prop :=
  ∀ x y : ℕ, PrimeComplete x → PrimeComplete y → x < y →
    (∀ a : ℕ, y ≠ x + 2^a) → nextPrime x = nextPrime y →
    (x,y) ∈ ([(90,96),(480,486),(4608,4620)] : List (ℕ × ℕ))

theorem pure_power_of_three_missing {x : ℕ} (hx : PrimeComplete x) (h3 : ¬3 ∣ x) :
    ∃ k : ℕ, x = 2^k := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by have := hx.1; omega) ?_⟩
  intro p hp hd
  have hle := hp.two_le
  by_contra hn
  exact h3 (hx.2 3 p (by decide) hp hd (by omega))

theorem dyadic_forces_power {x y a : ℕ} (hx : PrimeComplete x) (hy : PrimeComplete y)
    (he : y = x + 2^a) : (∃ k : ℕ, x = 2^k) ∨ ∃ k : ℕ, y = 2^k := by
  by_cases h3 : 3 ∣ x
  · right
    apply pure_power_of_three_missing hy
    intro h
    rw [he] at h
    have hd := (Nat.dvd_add_right h3).mp h
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  · exact Or.inl (pure_power_of_three_missing hx h3)

private theorem pow_period (a d n p : ℕ) (h : a^d ≡ 1 [MOD p]) :
    a^n ≡ a^(n%d) [MOD p] := by
  calc
    a^n = a^(n%d)*(a^d)^(n/d) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ a^(n%d)*1^(n/d) [MOD p] := (h.pow (n/d)).mul_left _
    _ = _ := by simp

/-- A Fermat-type odd part with initial prime support can only be 3 or 9. -/
theorem plus_exponents {b m : ℕ} (hc : PrimeComplete (2^b*(2^m+1))) :
    m=0 ∨ m=1 ∨ m=3 := by
  by_cases hm : m=0
  · exact Or.inl hm
  have nodvd15 : ¬ 15 ∣ 2^m+1 := by
    have h := pow_period 2 4 m 15 (by decide)
    change 2^m%15 = (2^(m%4))%15 at h
    have ht : m%4 < 4 := Nat.mod_lt _ (by decide)
    generalize m%4 = t at h ht
    interval_cases t <;> norm_num at h <;> omega
  have odd : ¬2 ∣ 2^m+1 := by
    have h : 2 ∣ 2^m := dvd_pow_self 2 hm
    omega
  have eq_three {q : ℕ} (hq : q.Prime) (hqv : q ∣ 2^m+1) : q=3 := by
    by_contra hne
    have hq2 : q ≠ 2 := by rintro rfl; exact odd hqv
    have hlarge : 5 ≤ q := by
      have := hq.two_le
      have hq4 : q≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hq
      omega
    have hqprod := dvd_mul_of_dvd_right hqv (2^b)
    have h3 := hc.2 3 q (by decide) hq hqprod (by omega)
    have h5 := hc.2 5 q (by decide) hq hqprod hlarge
    have p3 := (Nat.prime_three.dvd_mul.mp h3).resolve_left
      (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
    have p5 := (Nat.prime_five.dvd_mul.mp h5).resolve_left
      (fun h => (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h))
    exact nodvd15 ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd p3 p5)
  obtain ⟨e,he⟩ : ∃ e : ℕ, 2^m+1=3^e :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by positivity) eq_three⟩
  by_cases h4 : 4 ≤ m
  · have h16 : 16 ∣ 2^m := (show 2^4 ∣ 2^m from pow_dvd_pow 2 h4)
    have hh := pow_period 3 4 e 16 (by decide)
    change 3^e%16 = (3^(e%4))%16 at hh
    have he0 : e%4=0 := by
      have hlt : e%4<4 := Nat.mod_lt _ (by decide)
      rw [←he] at hh
      generalize e%4 = t at hh hlt ⊢
      interval_cases t <;> norm_num at hh ⊢ <;> omega
    have h5 := pow_period 3 4 e 5 (by decide)
    change 3^e%5 = 3^(e%4)%5 at h5
    rw [he0,←he] at h5
    norm_num at h5
    have hd : 5 ∣ 2^m := by omega
    exact False.elim ((by decide : ¬5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hd))
  · have hn2 : m≠2 := by
      rintro rfl
      have hh : 5 ∣ 3^e := he ▸ (by decide : 5 ∣ 2^2+1)
      exact (by decide : ¬5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow hh)
    omega

private theorem even_complete {x : ℕ} (hx : PrimeComplete x) : 2 ∣ x := by
  have hp := Nat.minFac_prime (show x≠1 by have := hx.1; omega)
  exact hx.2 2 x.minFac Nat.prime_two hp (Nat.minFac_dvd x) hp.two_le

private theorem normalized {x y a : ℕ} (hx : PrimeComplete x) (hy : PrimeComplete y)
    (hd : y=x+2^a) (h1 : H1) :
    ∃ b u v : ℕ, 0 < b ∧
      (u,v) ∈ ([(1,2),(1,3),(1,9),(2,3),(3,4),(8,9),(15,16)] : List (ℕ × ℕ)) ∧
      x = 2^b*u ∧ y = 2^b*v := by
  have ha : 0 < a := by
    by_contra! hz
    have hai : a=0 := by omega
    rw [hai,pow_zero] at hd
    have h := even_complete hx
    have h' := even_complete hy
    omega
  rcases dyadic_forces_power hx hy hd with ⟨k,rfl⟩|⟨k,ey⟩
  · have hk : 0 < k := by
      by_contra! h
      have h0 : k=0 := by omega
      have he := hx.1
      simp [h0] at he
    by_cases hka : k≤a
    · let m := a-k
      have em : a=k+m := by dsimp [m]; omega
      have ehd : y=2^k*(2^m+1) := by rw [hd,em,pow_add]; ring
      rcases plus_exponents (ehd ▸ hy) with h|h|h
      · exact ⟨k,1,2,hk,by decide,by simp,by simpa [h] using ehd⟩
      · exact ⟨k,1,3,hk,by decide,by simp,by simpa [h] using ehd⟩
      · exact ⟨k,1,9,hk,by decide,by simp,by simpa [h] using ehd⟩
    · let m := k-a
      have em : k=a+m := by dsimp [m]; omega
      have ehd : y=2^a*(2^m+1) := by rw [hd,em,pow_add]; ring
      have hm : m≠0 := by dsimp [m]; omega
      rcases plus_exponents (ehd ▸ hy) with h|h|h
      · exact (hm h).elim
      · exact ⟨a,2,3,ha,by decide,by rw [em,pow_add,h]; simp,by simpa [h] using ehd⟩
      · exact ⟨a,8,9,ha,by decide,by rw [em,pow_add,h]; norm_num,by simpa [h] using ehd⟩
  · have hak : a<k := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0<2) h
      have := hx.1
      omega
    let m := k-a
    have em : k=a+m := by dsimp [m]; omega
    have ey' : y=2^a*2^m := by rw [ey,em,pow_add]
    have ex : x=2^a*(2^m-1) := by
      rw [Nat.mul_sub_left_distrib,Nat.mul_one,←ey']
      omega
    rcases h1 a m ha (ex ▸ hx) with h|h|h
    · exact ⟨a,1,2,ha,by decide,by simpa [h] using ex,by simpa [h] using ey'⟩
    · exact ⟨a,3,4,ha,by decide,by simpa [h] using ex,by simpa [h] using ey'⟩
    · exact ⟨a,15,16,ha,by decide,by simpa [h] using ex,by simpa [h] using ey'⟩

private theorem next_spec (x : ℕ) : x < nextPrime x ∧ (nextPrime x).Prime := by
  obtain ⟨p,hp,hh⟩ := Nat.exists_infinite_primes (x+1)
  exact Nat.sInf_mem (show ({q : ℕ | q.Prime ∧ x < q}).Nonempty from ⟨p,hh,hp⟩) |>.symm

private theorem next_le {x p : ℕ} (hp : p.Prime) (hx : x < p) : nextPrime x ≤ p :=
  Nat.sInf_le (show p ∈ {q : ℕ | q.Prime ∧ x < q} from ⟨hp,hx⟩)

private theorem different_next {x y p : ℕ} (hp : p.Prime) (hx : x < p) (hy : p ≤ y) :
    nextPrime x ≠ nextPrime y := by
  have h := next_le hp hx
  have h' := (next_spec y).1
  omega

private theorem next_eq {x p : ℕ} (hp : p.Prime) (hx : x < p)
    (hgap : ∀ i ∈ Finset.Ioo x p, ¬ i.Prime) : nextPrime x = p := by
  have hl := next_le hp hx
  have hs := next_spec x
  by_contra h
  exact hgap _ (Finset.mem_Ioo.mpr ⟨hs.1,by omega⟩) hs.2

private theorem complete_test {x : ℕ} (h : 2 ≤ x)
    (hc : ∀ q ∈ x.primeFactors, ∀ p ∈ Finset.Icc 2 q, p.Prime → p ∣ x) :
    PrimeComplete x := by
  refine ⟨h, fun p q hp hq hd hpq => ?_⟩
  exact hc q (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩) p (Finset.mem_Icc.mpr ⟨hp.two_le,hpq⟩) hp

set_option maxRecDepth 20000 in
private theorem dyadic_collision {x y a : ℕ} (hx : PrimeComplete x) (hy : PrimeComplete y)
    (hd : y=x+2^a) (hn : nextPrime x=nextPrime y) (h1 : H1) (h2 : H2) :
    x=32 ∧ y=36 := by
  obtain ⟨b,u,v,hb,hu,ex,ey⟩ := normalized hx hy hd h1
  have prop : 0 < u ∧ 16*u ≤ 15*v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hu
    omega
  by_cases large : 396738 ≤ x
  · obtain ⟨p,hp,hl,hr⟩ := h2 x large
    have hratio : 16*x ≤ 15*y := by
      rw [ex,ey]
      nlinarith only [Nat.mul_le_mul_left (2^b) prop.2]
    exact ((different_next hp hl (by omega)) hn).elim
  have small : b < 19 := by
    by_contra! hh
    have hpow : (2:ℕ)^19 ≤ 2^b := Nat.pow_le_pow_right (by decide) hh
    have hm : 2^b ≤ x := ex ▸ Nat.le_mul_of_pos_right _ prop.1
    norm_num at hpow
    omega
  let forms : List (ℕ×ℕ) := [(1,2),(1,3),(1,9),(2,3),(3,4),(8,9),(15,16)]
  let primes : List ℕ := [3,5,7,11,13,17,29,31,37,53,61,67,97,127,131,193,241,257,389,487,521,769,967,1031,1543,1931,2053,3079,3847,4099,6151,7681,8209,12289,15361,16411,24593,30727,32771,49157,61441,65537,98317,122887,131101,196613,245771,262147,393241,491527,524309,786433,983063,1048583,1966123,2097169,3932167]
  have certificate : ∀ k : Fin 19, k.val = 0 ∨ forms.all (fun z =>
      let lo := 2^k.val*z.1
      let hi := 2^k.val*z.2
      decide (lo = 32 ∧ hi = 36) ||
        primes.any (fun p => decide (lo < p ∧ p ≤ hi))) = true := by decide +kernel
  have primes_ok (p : ℕ) (hp : p∈primes) : p.Prime := by
    simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
  rcases certificate ⟨b,small⟩ with h|h
  · change b = 0 at h
    omega
  have hw := List.all_eq_true.mp h (u,v) hu
  change (decide (2^b*u=32 ∧ 2^b*v=36) ||
      primes.any (fun p => decide (2^b*u<p ∧ p≤2^b*v))) = true at hw
  rw [←ex,←ey] at hw
  rcases Bool.or_eq_true_iff.mp hw with hgood|hprime
  · exact of_decide_eq_true hgood
  obtain ⟨p,hp,hh⟩ := List.any_eq_true.mp hprime
  have pr := primes_ok p hp
  obtain ⟨hl,hr⟩ := of_decide_eq_true hh
  exact ((different_next pr hl hr) hn).elim

private theorem all_pairs (h1 : H1) (h2 : H2) (h3 : H3) {x y : ℕ}
    (hx : PrimeComplete x) (hy : PrimeComplete y) (hlt : x<y) (hn : nextPrime x=nextPrime y) :
    (x,y) ∈ ([(32,36),(90,96),(480,486),(4608,4620)] : List (ℕ×ℕ)) := by
  by_cases hd : ∃ a : ℕ, y=x+2^a
  · obtain ⟨a,ha⟩ := hd
    obtain ⟨rfl,rfl⟩ := dyadic_collision hx hy ha hn h1 h2
    simp
  · exact List.mem_cons_of_mem _ (h3 x y hx hy hlt (by simpa using hd) hn)

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a396456.main := by
  intro h1 h2 h3
  have forms := @all_pairs h1 h2 h3
  have c32 : PrimeComplete 32 := complete_test (by decide) (by decide +kernel)
  have p32 : nextPrime 32=37 := next_eq (by decide) (by decide) (by decide +kernel)
  have c36 : PrimeComplete 36 := complete_test (by decide) (by decide +kernel)
  have p36 : nextPrime 36=37 := next_eq (by decide) (by decide) (by decide +kernel)
  have c90 : PrimeComplete 90 := complete_test (by decide) (by decide +kernel)
  have p90 : nextPrime 90=97 := next_eq (by decide) (by decide) (by decide +kernel)
  have c96 : PrimeComplete 96 := complete_test (by decide) (by decide +kernel)
  have p96 : nextPrime 96=97 := next_eq (by decide) (by decide) (by decide +kernel)
  have c480 : PrimeComplete 480 := complete_test (by decide) (by decide +kernel)
  have p480 : nextPrime 480=487 := next_eq (by decide) (by decide) (by decide +kernel)
  have c486 : PrimeComplete 486 := complete_test (by decide) (by decide +kernel)
  have p486 : nextPrime 486=487 := next_eq (by decide) (by decide) (by decide +kernel)
  have c4608 : PrimeComplete 4608 := complete_test (by decide) (by decide +kernel)
  have p4608 : nextPrime 4608=4621 := next_eq (by decide) (by decide) (by decide +kernel)
  have c4620 : PrimeComplete 4620 := complete_test (by decide) (by decide +kernel)
  have p4620 : nextPrime 4620=4621 := next_eq (by decide) (by decide) (by decide +kernel)
  constructor
  · ext q
    change (∃ x y, x≠y ∧ PrimeComplete x ∧ PrimeComplete y ∧ nextPrime x=q ∧ nextPrime y=q) ↔ _
    constructor
    · rintro ⟨x,y,hne,hx,hy,ex,ey⟩
      have ordered (a b : ℕ) (ha : PrimeComplete a) (hb : PrimeComplete b)
          (hlt : a<b) (he : nextPrime a=q) (hf : nextPrime b=q) : q ∈ ({37,97,487,4621} : Set ℕ) := by
        have h := forms ha hb hlt (he.trans hf.symm)
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          simp_all
      rcases lt_or_gt_of_ne hne with h|h
      · exact ordered x y hx hy h ex ey
      · exact ordered y x hy hx h ey ex
    · intro h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact ⟨32,36,by decide,c32,c36,p32,p36⟩
      · exact ⟨90,96,by decide,c90,c96,p90,p96⟩
      · exact ⟨480,486,by decide,c480,c486,p480,p486⟩
      · exact ⟨4608,4620,by decide,c4608,c4620,p4608,p4620⟩
  · intro x y z hx hy hz hxy hyz he
    have p := forms hx hy hxy he.1
    have q := forms hy hz hyz he.2
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p q
    omega

end OMA.R_oeis_a396456_R1
