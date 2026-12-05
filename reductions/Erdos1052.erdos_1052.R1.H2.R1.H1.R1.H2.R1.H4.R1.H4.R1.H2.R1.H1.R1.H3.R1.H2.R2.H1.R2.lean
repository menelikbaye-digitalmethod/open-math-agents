import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2
import Mathlib

/-!
# Coprime Aurifeuillean factors in the repeated-11 branch

For a unitary perfect number in this branch, write `a = v₂(n)` and `e = v₁₁(n)`.
Freeze the primes 2, 3, 5, 7, 11, 13. Recursively replace each other prime by the prime
factors of its successor. The resulting multiplicative map T satisfies

    128 T(2^a + 1) T(11^e + 1) = 65 · 2^(a+1) · 11^e.

For each odd q > 50 dividing a/2, remove 5 from the 5-bearing Aurifeuillean half of
4^q + 1. Pairwise coprime indices give coprime residual factors. Their T-images can use
only e copies of 11 in total, and only one image can contain 13. Every other image
uses at least 106 copies of 11 and has q ≥ 369. If 3 divides a/2, the complementary
part of the seed takes the factor 13. In particular, 81 never divides a/2.
`number_budget` states the resulting inequalities directly for n.

H1 asks for a uniform bound on the prime-power index of the exceptional half. H2 asks
for a uniform bound on the indices of the other halves. In both cases the base prime is
at least 11. A bound on these indices bounds a/2 by a factorial. The converse is proved.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R2

open Finset

private theorem mapped_prod_ge (l : List ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ l, p ≤ f p) :
    l.prod ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h _ (by simp)) (ih (fun p hp => h p (by simp [hp])))

/-- Fix the primes in F and recursively replace every other prime by its successor factors. -/
theorem terminal_map (F : Finset ℕ) (h2 : 2 ∈ F) : ∃ T : ℕ →* ℕ,
    (∀ p ∈ F, p.Prime → T p = p) ∧ (∀ p, p.Prime → p ∉ F → T p = T (p+1)) ∧ (∀ x, x ≤ T x) := by
  let step (p : ℕ) (prev : ∀ q, q < p → ℕ) :=
    if h : 2 < p ∧ p ∉ F then 2 * (((p+1)/2).primeFactorsList.attach.map (fun r =>
      prev r.val (by have := Nat.le_of_mem_primeFactorsList r.property; omega))).prod else p
  let w (p : ℕ) : ℕ := Nat.strongRecOn p step
  have rule (p : ℕ) : w p = step p (fun q _ => w q) := Nat.strongRecOn_eq step p
  let f (m : ℕ) := if m = 0 then 0 else (m.primeFactorsList.map w).prod
  have fmul (x y : ℕ) : f (x*y) = f x*f y := by
    by_cases hx : x = 0
    · simp [hx, f]
    by_cases hy : y = 0
    · simp [hy, f]
    simpa [f, hx, hy] using ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  let T : ℕ →* ℕ := {toFun := f, map_one' := by simp [f], map_mul' := fmul}
  have pr {p : ℕ} (hp : p.Prime) : T p = w p := by simp [T, f, hp.ne_zero, Nat.primeFactorsList_prime hp]
  have fix (p : ℕ) (hp : p ∈ F) (pp : p.Prime) : T p = p := by rw [pr pp, rule]; simp [step, hp]
  have large {p : ℕ} (hp : 2<p) (hf : p ∉ F) : w p = 2*T ((p+1)/2) := by
    rw [rule]; simp [step, hp, hf, T, f, show (p+1)/2 ≠ 0 by omega, List.map_subtype]
  refine ⟨T, fix,?_,?_⟩
  · intro p pp hf
    have odd := pp.eq_two_or_odd
    have bound := pp.two_le
    have ne : p ≠ 2 := fun e => hf (e ▸ h2)
    have even : p+1 = 2*((p+1)/2) := by omega
    conv_rhs => rw [even, map_mul, fix _ h2 Nat.prime_two]
    rw [pr pp, large (by omega) hf]
  · intro m
    have primes (p : ℕ) : p.Prime → p ≤ w p := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        intro pp
        by_cases h : 2<p ∧ p ∉ F
        · have od := pp.eq_two_or_odd
          have pos : (p+1)/2 ≠ 0 := by omega
          have ge := mapped_prod_ge ((p+1)/2).primeFactorsList w (fun r hr => ih r
            (by have := Nat.le_of_mem_primeFactorsList hr; omega) (Nat.prime_of_mem_primeFactorsList hr))
          rw [Nat.prod_primeFactorsList pos] at ge
          have Tge : (p+1)/2 ≤ T ((p+1)/2) := by simpa [T, f, pos] using ge
          rw [large h.1 h.2]; omega
        · rw [rule]; simp [step, h]
    by_cases hz : m = 0
    · simp [hz]
    have ge := mapped_prod_ge m.primeFactorsList w (fun p hp => primes p (Nat.prime_of_mem_primeFactorsList hp))
    simpa [T, f, hz, Nat.prod_primeFactorsList hz] using ge


private theorem core_simple {p : ℕ} (h : p ∈ ({3, 5, 7, 13} : Finset ℕ)) : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> norm_num

/-- Cancellation of all simple primes outside the frozen set. -/
theorem frozen_balance {a e : ℕ} {P : Finset ℕ} (T : ℕ →* ℕ)
    (fix : ∀ p ∈ ({2, 11, 3, 5, 7, 13} : Finset ℕ), p.Prime → T p = p)
    (next : ∀ p, p.Prime → p ∉ ({2, 11, 3, 5, 7, 13} : Finset ℕ) → T p = T (p+1)) (ge : ∀ x, x ≤ T x)
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 11) (incl : ({3, 5, 7, 13} : Finset ℕ) ⊆ P)
    (bal : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) :
    T (2^a+1) * T (11^e+1) * 128 = 2^(a+1)*11^e*65 := by
  have t2 := fix 2 (by decide) (by decide)
  have t11 := fix 11 (by decide) (by decide)
  have keep (p : ℕ) (hp : p ∈ ({3, 5, 7, 13} : Finset ℕ)) : T p = p := fix p (by simp [hp]) (core_simple hp).1
  have tc : (∏ p ∈ ({3, 5, 7, 13} : Finset ℕ), T p) = 1365 := by
    rw [prod_congr rfl keep]; decide
  have ts : (∏ p ∈ ({3, 5, 7, 13} : Finset ℕ), T (p+1)) = 2688 := by
    rw [←map_prod, show (∏ p ∈ ({3, 5, 7, 13} : Finset ℕ),(p+1)) = 2^7*(3*7) by decide]
    simp only [map_mul, map_pow, t2, keep 3 (by decide),keep 7 (by decide)]
    decide
  have diff : ∀ p ∈ P\({3, 5, 7, 13} : Finset ℕ),T (p+1) = T p := by
    intro p hp
    obtain ⟨inP, out⟩ := mem_sdiff.mp hp
    obtain ⟨pp, p2, p11⟩ := primes p inP
    exact (next p pp (by simp [p2, p11, out])).symm
  have split (g : ℕ → ℕ) : (∏ p ∈ P, g p) = (∏ p ∈ ({3, 5, 7, 13} : Finset ℕ),g p)*∏ p ∈ P\({3, 5, 7, 13} : Finset ℕ),g p := by
    rw [←prod_union disjoint_sdiff, union_sdiff_of_subset incl]
  have z := congrArg T bal
  simp only [map_mul, map_pow, map_prod, t2, t11] at z
  rw [split (fun p => T (p+1)),split (fun p => T p),tc, ts, prod_congr rfl diff, Nat.add_comm 1] at z
  have nz := Finset.prod_pos (fun p (hp : p ∈ P\({3, 5, 7, 13} : Finset ℕ)) => ((primes p (mem_sdiff.mp hp).1).1.pos).trans_le (ge p))
  rw [←mul_assoc,←mul_assoc] at z
  have z' := Nat.eq_of_mul_eq_mul_right nz z
  apply Nat.eq_of_mul_eq_mul_right (show 0<21 by decide)
  simpa only [mul_assoc, show 128*21 = 2688 by decide,
    show 65*21 = 1365 by decide] using z'

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts five_dvd_two_pow_add_one)

theorem number_balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) (amod : padicValNat 2 n % 4 = 2)
    (thirteen : 13 ∣ n)
    (T : ℕ →* ℕ) (fix : ∀ p ∈ ({2, 11, 3, 5, 7, 13} : Finset ℕ), p.Prime → T p = p)
    (next : ∀ p, p.Prime → p ∉ ({2, 11, 3, 5, 7, 13} : Finset ℕ) → T p = T (p+1)) (ge : ∀ x, x ≤ T x) :
    T (2^(padicValNat 2 n)+1)*T (11^(n.factorization 11)+1)*128 =
      2^(padicValNat 2 n+1)*11^(n.factorization 11)*65 := by
  have hn := perfect.2.ne'
  have d11 : 11 ∣ n := (show 11 ∣ 11^2 by decide).trans ((rep 11).mpr rfl).2.2
  have m11 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11),d11, hn⟩
  have simple (p : ℕ) (mem : p ∈ n.primeFactors) (p2 : p ≠ 2) (p11 : p ≠ 11) : n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬2 ≤ n.factorization p := fun h => p11 ((rep p).mp ⟨pp, p2, (pp.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({11} : Finset ℕ))
  obtain ⟨hP, bal⟩ := kernel_balance_one perfect m11 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨closed, seed, _⟩ := facts hP (prime_dvd_prime_pow (e:=n.factorization 11) (by decide : Nat.Prime 11)) bal
  have m5 : 5 ∈ P := seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one amod)
  have m3 : 3 ∈ P := closed 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
  have m13 : 13 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, thirteen, hn⟩⟩,by decide⟩
  have m7 : 7 ∈ P := closed 7 (by decide) (by decide) (by decide) 13 m13 (by decide)
  apply frozen_balance T fix next ge (P:=P) _ _ bal
  · intro p hp
    exact ⟨(hP p hp).1, (hP p hp).2, by simpa using (mem_filter.mp hp).2⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m13

theorem seed_divisor_window {a e m : ℕ} (T : ℕ →* ℕ) (fix5 : T 5 = 5) (ge : ∀ x, x ≤ T x)
    (bal : T (2^a+1)*T (11^e+1)*128 = 2^(a+1)*11^e*65)
    (div : 5*m ∣ 2^a+1) :
    ∃ i j d : ℕ, i ≤ a+1 ∧ j ≤ e ∧ d ∣ 13 ∧ T m = 2^i*11^j*d ∧
      m ≤ T m ∧ 128*T m < 130*m := by
  obtain ⟨k, hk⟩ := div
  have eqn : T m * (T k*T (11^e+1)*128) = 2^(a+1)*11^e*13 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc
      _ = T (2^a+1)*T (11^e+1)*128 := by rw [hk, map_mul, map_mul, fix5]; ring
      _ = _ := by rw [bal, show 65 = 5*13 by decide]; ring
  have dvd : T m ∣ 2^(a+1)*11^e*13 := Dvd.intro _ eqn
  obtain ⟨s, d, ds, dd, hs⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨v, w, dv, dw, hv⟩ := exists_dvd_and_dvd_of_dvd_mul ds
  obtain ⟨i, hi, vi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  obtain ⟨j, hj, wj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp dw
  refine ⟨i, j, d, hi, hj, dd,?_, ge m,?_⟩
  · rw [hs, hv, vi, wj]
  · by_contra! bad
    have low := Nat.mul_le_mul bad (Nat.mul_le_mul (ge k) (ge (11^e+1)))
    have bound : 2*13*(2^a+1)*(11^e+1) ≤ 2^(a+1)*11^e*13 := calc
      _ = (130*m)*(k*(11^e+1)) := by rw [hk]; ring
      _ ≤ _ := low
      _ = _ := by rw [←eqn]; ring
    rw [pow_succ] at bound
    nlinarith [Nat.zero_le (11^e),Nat.zero_le (2^a)]


/-- Each odd divisor q of a/2 gives a 5-bearing Aurifeuillean half of size 2^q(1+O(2^(-q/2))). -/
theorem five_half {a q : ℕ} (amod : a%4 = 2) (odd : Odd q) (qdiv : q ∣ a/2) (large : 50<q) :
    ∃ m : ℕ, 5*m ∣ 2^a+1 ∧
      16777215*2^q ≤ 16777216*(5*m) ∧ 16777216*(5*m) ≤ 16777217*2^q ∧
      (5*m = 2^q+1-2^((q+1)/2) ∨ 5*m = 2^q+1+2^((q+1)/2)) ∧ 5*m ∣ 4^q+1 := by
  let x := 2^q
  let y := 2^((q+1)/2)
  have ypos : 0<y := by dsimp [y]; positivity
  have small : 16777216*(y+1) ≤ x := calc
    _ ≤ 2^25*y := by norm_num; omega
    _ = 2^(25+(q+1)/2) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have ys : y^2 = 2*x := by
    obtain ⟨t, ht⟩ := odd
    have he : ((q+1)/2)*2 = q+1 := by omega
    dsimp [x, y]; rw [←pow_mul, he, pow_succ']
  have yf : y ≤ x+1 := by omega
  have factor : (x+1-y)*(x+1+y) = x^2+1 := by
    nlinarith [Nat.sub_add_cancel yf, congrArg (fun z => z*(x+1+y)) (Nat.sub_add_cancel yf)]
  obtain ⟨t, ht⟩ := qdiv
  have aqt : a = 2*q*t := by rw [mul_assoc,←ht]; omega
  have aodd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have todd := (Nat.odd_mul.mp (ht ▸ aodd)).2
  have lifts : x^2+1 ∣ 2^a+1 := by
    have h := todd.nat_add_dvd_pow_add_pow (x^2) 1
    simpa [aqt, x, pow_mul, Nat.mul_comm 2 q] using h
  have div5 : 5 ∣ x^2+1 := by
    have hm : (q*2)%4 = 2 := by obtain ⟨t, ht⟩ := odd; omega
    simpa only [x,←pow_mul] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one hm
  have fourth : 4^q+1 = (x+1-y)*(x+1+y) := by
    rw [factor]; dsimp [x]; rw [←pow_mul, Nat.mul_comm, pow_mul]; rfl
  rw [←factor] at lifts div5
  rcases (show Nat.Prime 5 by decide).dvd_mul.mp div5 with h | h
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, hm ▸ (dvd_mul_right (x+1-y) (x+1+y)).trans lifts, by dsimp [x] at *; omega, by dsimp [x] at *; omega, Or.inl hm.symm, by rw [fourth,←hm]; exact dvd_mul_right _ _⟩
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, hm ▸ (dvd_mul_left (x+1+y) (x+1-y)).trans lifts, by dsimp [x] at *; omega, by dsimp [x] at *; omega, Or.inr hm.symm, by rw [fourth,←hm]; exact dvd_mul_left _ _⟩


theorem common_prime {p r s : ℕ} (prime : p.Prime) (cop : r.Coprime s) (ro : Odd r) (so : Odd s)
    (dr : p ∣ 4^r+1) (ds : p ∣ 4^s+1) : p = 5 := by
  let u := -(4 : ZMod p)
  have root (t : ℕ) (odd : Odd t) (dvd : p ∣ 4^t+1) : u^t = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr dvd
    push_cast at h
    dsimp [u]; rw [odd.neg_pow]; linear_combination -h
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (root r ro dr)) (orderOf_dvd_of_pow_eq_one (root s so ds))
  rw [cop.gcd_eq_one] at d
  have eq := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d)
  have five : (5 : ZMod p) = 0 := by dsimp [u] at eq; linear_combination -eq
  exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp ((ZMod.natCast_eq_zero_iff 5 p).mp (by exact_mod_cast five))

theorem no_five {r m : ℕ} (odd : Odd r) (no : ¬5 ∣ r) (dvd : 5*m ∣ 4^r+1) : ¬5 ∣ m := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have lte := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide) (by decide) (by decide) odd
  rw [one_pow, show 4+1 = 5 by decide, padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd no, add_zero] at lte
  intro h
  have sq : 5^2 ∣ 4^r+1 := (Nat.mul_dvd_mul_left 5 h).trans dvd
  have ge := (padicValNat_dvd_iff_le (p:=5) (by positivity : 4^r+1 ≠ 0)).mp sq
  omega

theorem primitive_coprime {r s m w : ℕ} (cop : r.Coprime s) (ro : Odd r) (so : Odd s)
    (no : ¬5 ∣ r) (mr : 5*m ∣ 4^r+1) (ms : 5*w ∣ 4^s+1) : m.Coprime w := by
  by_contra h
  obtain ⟨p, pp, pm, pw⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have eq := common_prime pp cop ro so ((pm.trans (dvd_mul_left _ _)).trans mr) ((pw.trans (dvd_mul_left _ _)).trans ms)
  exact no_five ro no mr (eq ▸ pm)

theorem three_reserves_thirteen {a : ℕ} (mod4 : a%4 = 2) (three : 3 ∣ a/2) : 13 ∣ 2^a+1 := by
  obtain ⟨t, ht⟩ := three
  have odd : Odd t := Nat.odd_iff.mpr (by omega)
  have h := odd.nat_add_dvd_pow_add_pow (2^6) 1
  have e : a = 6*t := by omega
  have small : 13 ∣ 2^6+1 := by decide
  exact small.trans (by simpa only [e, pow_mul, one_pow] using h)


theorem valuation_test {j k : ℕ} (low : 16777215*2^k ≤ 16777216*(5*11^j))
    (up : 100000*(5*11^j) ≤ 101563*2^k) : 106 ≤ j ∧ 369 ≤ k := by
  have cutoff : 106 ≤ j := by
    by_contra! short
    let t : Fin 106 := ⟨j, short⟩
    have scan : ∀ t : Fin 106,
        let v := 5*11^t.val
        let b := 2^(v.log2/2) * 2^((v.log2+1)/2)
        101563*b < 100000*v ∧ 16777216*v < 16777215*(2*b) := by decide
    obtain ⟨small, big⟩ := scan t
    have bits (a : ℕ) : 2^(a/2)*2^((a+1)/2) = 2^a := by rw [←pow_add, show a/2+(a+1)/2 = a by omega]
    rw [bits] at small big
    change 101563*2^(5*11^j).log2 < 100000*(5*11^j) at small
    change 16777216*(5*11^j) < 16777215*(2*2^(5*11^j).log2) at big
    by_cases le : k ≤ (5*11^j).log2
    · exact (not_lt_of_ge (up.trans (Nat.mul_le_mul_left 101563 (Nat.pow_le_pow_right (by decide) le)))) small
    · have exp := Nat.pow_le_pow_right (by decide : 0<2) (show (5*11^j).log2+1 ≤ k by omega)
      rw [pow_succ'] at exp
      exact (not_lt_of_ge ((Nat.mul_le_mul_left 16777215 exp).trans low)) big
  refine ⟨cutoff,?_⟩
  by_contra! short
  have a := Nat.pow_le_pow_right (by decide : 0<11) cutoff
  have compare (v : ℕ) (h : k ≤ v*2) : 2^k ≤ (2^v)^2 := by
    rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) h
  have b := compare 184 (by omega)
  have impossible : 101563*(2^184)^2 < 100000*(5*11^106) := by decide
  have chain := (Nat.mul_le_mul_left 100000 (Nat.mul_le_mul_left 5 a)).trans (up.trans (Nat.mul_le_mul_left 101563 b))
  exact (not_lt_of_ge chain) impossible

theorem half_cost {q m i j z : ℕ} (val : z = 2^i*11^j) (ge : m ≤ z) (ratio : 128*z<130*m)
    (lo : 16777215*2^q ≤ 16777216*(5*m)) (hi : 16777216*(5*m) ≤ 16777217*2^q) : 106 ≤ j ∧ 369 ≤ q := by
  have L : 16777215*2^q ≤ 16777216*(5*z) := by omega
  have U : 100000*(5*z) ≤ 101563*2^q := by omega
  have iq : i ≤ q := by
    by_contra! h
    have hb := Nat.pow_le_pow_right (by decide : 0<2) (show q + 1 ≤ i by omega)
    have hz : 2^i ≤ z := by rw [val]; exact Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ'] at hb; omega
  obtain ⟨jbound, kbound⟩ := valuation_test (j:=j) (k:=q-i) (by
    apply (Nat.mul_le_mul_left_iff (pow_pos (by decide : 0<2) i)).mp
    calc
      2^i*(16777215*2^(q-i)) = 16777215*2^q := by rw [mul_left_comm,←pow_add, Nat.add_sub_of_le iq]
      _ ≤ _ := L
      _ = _ := by rw [val]; ring) (by
    apply (Nat.mul_le_mul_left_iff (pow_pos (by decide : 0<2) i)).mp
    calc
      2^i*(100000*(5*11^j)) = 100000*(5*z) := by rw [val]; ring
      _ ≤ _ := U
      _ = _ := by rw [mul_left_comm (2^i),←pow_add, Nat.add_sub_of_le iq])
  exact ⟨jbound, kbound.trans (Nat.sub_le ..)⟩


theorem split_valuations {z i j d : ℕ} (val : z = 2^i*11^j*d) (dd : d ∣ 13) :
    z.factorization 11 = j ∧ z.factorization 13 ≤ 1 := by
  have two := Nat.prime_two.factorization
  have eleven := (show Nat.Prime 11 by decide).factorization
  have thirteen := (show Nat.Prime 13 by decide).factorization
  obtain rfl|rfl := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp dd
  all_goals
    rw [val]
    simp [Nat.factorization_pow, two, eleven, thirteen]


theorem single_cost {a e q m : ℕ} (T : ℕ →* ℕ) (fix5 : T 5 = 5) (ge : ∀ x, x ≤ T x)
    (bal : T (2^a+1)*T (11^e+1)*128 = 2^(a+1)*11^e*65)
    (div : 5*m ∣ 2^a+1) (lo : 16777215*2^q ≤ 16777216*(5*m))
    (hi : 16777216*(5*m) ≤ 16777217*2^q) (no : ¬13 ∣ T m) :
    106 ≤ (T m).factorization 11 ∧ 369 ≤ q := by
  obtain ⟨i, j, d, _, _, dd, val, grow, ratio⟩ := seed_divisor_window T fix5 ge bal div
  have v := (split_valuations val dd).1
  obtain rfl|rfl := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp dd
  · rw [mul_one] at val
    simpa only [v] using half_cost val grow ratio lo hi
  · exact (no (by rw [val]; exact dvd_mul_left _ _)).elim

/-- Disjoint indices give a joint valuation bound. At most one terminal factor can use 13. -/
theorem sum_cost {a e : ℕ} (S : Finset ℕ) (m : ℕ → ℕ) (T : ℕ →* ℕ) (fix5 : T 5 = 5)
    (ge : ∀ x, x ≤ T x) (mod4 : a%4 = 2) (mod20 : a%20 ≠ 10)
    (bal : T (2^a+1)*T (11^e+1)*128 = 2^(a+1)*11^e*65)
    (indices : (S : Set ℕ).Pairwise Nat.Coprime)
    (data : ∀ q ∈ S, Odd q ∧ q ∣ a/2 ∧ 5*m q ∣ 2^a+1 ∧ 5*m q ∣ 4^q+1 ∧
      16777215*2^q ≤ 16777216*(5*m q) ∧ 16777216*(5*m q) ≤ 16777217*2^q) :
    (∑ q ∈ S, (T (m q)).factorization 11) ≤ e ∧
    (S.filter (fun q => 13 ∣ T (m q))).card ≤ 1 ∧
    106*(S.filter (fun q => ¬13 ∣ T (m q))).card ≤ e ∧
    (∀ q ∈ S, ¬13 ∣ T (m q) → 369 ≤ q) := by
  have five : 5 ∣ 2^a+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one mod4
  have no5 : ¬5 ∣ a/2 := by omega
  have total : 5*(∏ q ∈ S, m q) ∣ 2^a+1 := by
    apply (Nat.dvd_div_iff_mul_dvd five).mp
    apply Finset.prod_dvd_of_isRelPrime
    · intro r hr s hs ne
      have dr := data r hr
      have ds := data s hs
      exact Nat.coprime_iff_isRelPrime.mp (primitive_coprime (indices hr hs ne) dr.1 ds.1
        (fun h => no5 (h.trans dr.2.1)) dr.2.2.2.1 ds.2.2.2.1)
    · intro r hr
      exact (Nat.dvd_div_iff_mul_dvd five).mpr (data r hr).2.2.1
  obtain ⟨i, j, d, _, jb, dd, val, _, _⟩ := seed_divisor_window T fix5 ge bal total
  have ev := split_valuations val dd
  have nz (r : ℕ) (hr : r ∈ S) : T (m r) ≠ 0 := by
    have h := Nat.pos_of_dvd_of_pos (data r hr).2.2.1 (by positivity)
    have g := ge (m r)
    omega
  rw [map_prod, Nat.factorization_prod_apply nz, Nat.factorization_prod_apply nz] at ev
  have count : (S.filter (fun q => 13 ∣ T (m q))).card ≤ ∑ q ∈ S, (T (m q)).factorization 13 := calc
    _ = ∑ q ∈ S, if 13 ∣ T (m q) then 1 else 0 := by simp
    _ ≤ _ := Finset.sum_le_sum fun q hq => by
      split_ifs with h
      · exact Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 13) (nz q hq) h
      · exact Nat.zero_le _
  have each (q : ℕ) (hq : q ∈ S) (no : ¬13 ∣ T (m q)) := single_cost T fix5 ge bal
    (data q hq).2.2.1 (data q hq).2.2.2.2.1 (data q hq).2.2.2.2.2 no
  refine ⟨ev.1.le.trans jb, count.trans ev.2,?_, fun q hq no => (each q hq no).2⟩
  calc
    _ = ∑ q ∈ S, if ¬13 ∣ T (m q) then 106 else 0 := by
      rw [← Finset.sum_filter]; simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ S, (T (m q)).factorization 11 := Finset.sum_le_sum fun q hq => by
      by_cases h : 13 ∣ T (m q)
      · simp [h]
      · simpa [h] using (each q hq h).1
    _ ≤ _ := ev.1.le.trans jb


/-- No odd index can place 5 and 13 in the same Aurifeuillean half. The powers of 2 modulo 65
have period 12, so the two signs are checked together over twelve residues. -/
theorem half_avoids_thirteen {q m : ℕ} (odd : Odd q)
    (shape : 5*m = 2^q+1-2^((q+1)/2) ∨ 5*m = 2^q+1+2^((q+1)/2)) : ¬13 ∣ m := by
  obtain ⟨t, ht⟩ := odd
  have half : (q+1)/2 = t+1 := by omega
  have le : 2^((q+1)/2) ≤ 2^q+1 := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show (q+1)/2 ≤ q by omega)
    omega
  have period : (2 : ZMod 65)^12 = 1 := by decide
  have reduce : (2 : ZMod 65)^t = 2^(t%12) := calc
    _ = (2 : ZMod 65)^(t%12+12*(t/12)) := by rw [Nat.mod_add_div]
    _ = (2 : ZMod 65)^(t%12) := by rw [pow_add, pow_mul, period, one_pow, mul_one]
  have table : ∀ k : Fin 12,
      let x : ZMod 65 := 2^k.val
      2*x^2+1 ≠ 2*x ∧ 2*x^2+1+2*x ≠ 0 := by decide
  have test := table ⟨t%12, Nat.mod_lt _ (by decide)⟩
  change 2*((2 : ZMod 65)^(t%12))^2+1 ≠ 2*2^(t%12) ∧
    2*((2 : ZMod 65)^(t%12))^2+1+2*2^(t%12) ≠ 0 at test
  rw [←reduce] at test
  have xeq : (2 : ZMod 65)^q = 2*(2^t)^2 := by rw [ht, pow_succ',pow_mul']
  have yeq : (2 : ZMod 65)^((q+1)/2) = 2*2^t := by rw [half, pow_succ']
  intro dv
  have zero := (ZMod.natCast_eq_zero_iff (5*m) 65).mpr (Nat.mul_dvd_mul_left 5 dv)
  rcases shape with smaller|larger
  · have eq : 2^q+1 = 5*m+2^((q+1)/2) := by omega
    have h := congrArg (Nat.cast : ℕ → ZMod 65) eq
    push_cast only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    rw [xeq, yeq, zero, zero_add] at h
    exact test.1 h
  · rw [larger] at zero
    push_cast at zero
    rw [xeq, yeq] at zero
    exact test.2 zero

/-- When 3 divides a/2, the complementary part of the seed takes the sole available factor 13. -/
theorem reserved {a e q m : ℕ} (mod4 : a%4 = 2) (three : 3 ∣ a/2) (odd : Odd q)
    (T : ℕ →* ℕ) (fix5 : T 5 = 5) (fix13 : T 13 = 13) (ge : ∀ x, x ≤ T x)
    (bal : T (2^a+1)*T (11^e+1)*128 = 2^(a+1)*11^e*65) (div : 5*m ∣ 2^a+1)
    (shape : 5*m = 2^q+1-2^((q+1)/2) ∨ 5*m = 2^q+1+2^((q+1)/2)) : ¬13 ∣ T m := by
  have no := half_avoids_thirteen odd shape
  have cop : Nat.Coprime 13 (5*m) := (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr
    (fun d => ((show Nat.Prime 13 by decide).dvd_mul.mp d).elim (by decide) no)
  have both := cop.mul_dvd_of_dvd_of_dvd (three_reserves_thirteen mod4 three) div
  have together : 5*(13*m) ∣ 2^a+1 := by simpa [Nat.mul_left_comm] using both
  obtain ⟨i, j, d, _, _, dd, val, _, _⟩ := seed_divisor_window T fix5 ge bal together
  have atmost := (split_valuations val dd).2
  have pos := Nat.pos_of_dvd_of_pos div (by positivity)
  have grow := ge m
  have nz : T m ≠ 0 := by omega
  rw [map_mul, fix13, Nat.factorization_mul (by decide) nz, Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 13)] at atmost
  intro h
  have more := (show Nat.Prime 13 by decide).factorization_pos_of_dvd nz h
  omega

/-- The index 81 is always excluded, including when it is part of a larger prime power. -/
theorem no_eighty_one {a e : ℕ} (mod4 : a%4 = 2) (T : ℕ →* ℕ) (fix5 : T 5 = 5) (fix13 : T 13 = 13)
    (ge : ∀ x, x ≤ T x) (bal : T (2^a+1)*T (11^e+1)*128 = 2^(a+1)*11^e*65) : ¬81 ∣ a/2 := by
  intro dvd
  have three := dvd_trans (show 3 ∣ 81 by decide) dvd
  obtain ⟨m, div, lo, hi, shape, _⟩ := five_half mod4 (by decide : Odd 81) dvd (by decide)
  have no := reserved mod4 three (by decide : Odd 81) T fix5 fix13 ge bal div shape
  have impossible := (single_cost T fix5 ge bal div lo hi no).2
  omega


/-- Every index coprime to the exceptional one must meet the 13-free cutoff. -/
theorem exceptional_neighbors {a e q m : ℕ} (T : ℕ →* ℕ) (fix5 : T 5 = 5) (ge : ∀ x, x ≤ T x)
    (mod4 : a%4 = 2) (mod20 : a%20 ≠ 10) (bal : T (2^a+1)*T (11^e+1)*128 = 2^(a+1)*11^e*65)
    (oq : Odd q) (dq : q ∣ a/2) (lq : 50<q) (div : 5*m ∣ 2^a+1) (localDiv : 5*m ∣ 4^q+1)
    (lo : 16777215*2^q ≤ 16777216*(5*m)) (hi : 16777216*(5*m) ≤ 16777217*2^q)
    (ex : 13 ∣ T m) : ∀ s, s ∣ a/2 → Odd s → 50<s → q.Coprime s → 369 ≤ s := by
  intro s ds os ls cop
  obtain ⟨w, dw, wl, wh, _, ws⟩ := five_half mod4 os ds ls
  have ne : s ≠ q := by rintro rfl; simp at cop; omega
  let f (x : ℕ) := if x = q then m else w
  have pair : (({q, s} : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy different
    have hx' : x = q ∨ x = s := by simpa using hx
    have hy' : y = q ∨ y = s := by simpa using hy
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
    all_goals first | exact (different rfl).elim | exact cop | exact cop.symm
  have budget := sum_cost {q, s} f T fix5 ge mod4 mod20 bal pair (by
    intro x hx
    rcases (show x = q ∨ x = s by simpa using hx) with rfl|rfl
    · simpa [f] using And.intro oq ⟨dq, div, localDiv, lo, hi⟩
    · simpa [f, ne] using And.intro os ⟨ds, dw, ws, wl, wh⟩)
  by_cases extra : 13 ∣ T w
  · have bound := budget.2.1
    have both : ({q, s} : Finset ℕ).filter (fun x => 13 ∣ T (f x)) = {q, s} := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      rcases (show x = q ∨ x = s by simpa using hx) with rfl|rfl
      · simpa [f] using ex
      · simpa [f, ne] using extra
    rw [both, Finset.card_pair ne.symm] at bound
    omega
  · exact (single_cost T fix5 ge bal dw wl wh extra).2

theorem large_base {a r k : ℕ} (mod4 : a%4 = 2) (mod20 : a%20 ≠ 10) (mod28 : a%28 ≠ 14)
    (no81 : ¬81 ∣ a/2) (pr : r.Prime) (dv : r^k ∣ a/2) (large : 50<r^k) : 11 ≤ r := by
  have hk : k ≠ 0 := by rintro rfl; simp at large
  have rd := (dvd_pow_self r hk).trans dv
  by_contra! h
  have scan : ∀ p : Fin 11, p.val.Prime → p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 := by decide
  rcases scan ⟨r, h⟩ pr with rfl|rfl|rfl|rfl
  · omega
  · have kbound : 4 ≤ k := by
      by_contra! h
      have b := Nat.pow_le_pow_right (by decide : 0<3) (show k ≤ 3 by omega)
      omega
    exact no81 ((pow_dvd_pow 3 kbound).trans dv)
  · omega
  · omega


/-- A bound on the number of large pairwise coprime indices, directly in terms of n.
If 3 divides the half exponent, every index costs at least 106 and none lies below 369. -/
theorem number_budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (mod4 : padicValNat 2 n % 4 = 2) (mod20 : padicValNat 2 n % 20 ≠ 10) (thirteen : 13 ∣ n)
    (S : Finset ℕ) (pair : (S : Set ℕ).Pairwise Nat.Coprime)
    (eligible : ∀ q ∈ S, q ∣ padicValNat 2 n / 2 ∧ 50 < q) :
    ¬81 ∣ padicValNat 2 n / 2 ∧
    106*(S.card-1) ≤ n.factorization 11 ∧ (S.filter (fun q => q < 369)).card ≤ 1 ∧
    (3 ∣ padicValNat 2 n / 2 → 106*S.card ≤ n.factorization 11 ∧ ∀ q ∈ S, 369 ≤ q) := by
  classical
  let a := padicValNat 2 n
  change a % 4 = 2 at mod4
  obtain ⟨T, fix, next, ge⟩ := terminal_map (({2, 11, 3, 5, 7, 13} : Finset ℕ)) (by decide)
  have fix5 := fix 5 (by decide) (by decide)
  have fix13 := fix 13 (by decide) (by decide)
  have bal := number_balance perfect repeated mod4 thirteen T fix next ge
  have odd (q : ℕ) (hq : q ∈ S) : Odd q := by
    obtain ⟨t, ht⟩ := (eligible q hq).1
    have oh : Odd (a/2) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp (ht ▸ oh)).1
  choose! m hm using fun q (hq : q ∈ S) => five_half mod4 (odd q hq) (eligible q hq).1 (eligible q hq).2
  obtain ⟨_, count, cost, cutoff⟩ := sum_cost S m T fix5 ge mod4 mod20 bal pair (by
    intro q hq
    obtain ⟨div, lo, hi, _, localDiv⟩ := hm q hq
    exact ⟨odd q hq, (eligible q hq).1, div, localDiv, lo, hi⟩)
  have partition := Finset.card_filter_add_card_filter_not (s := S) (fun q => 13 ∣ T (m q))
  have sub : S.filter (fun q => q < 369) ⊆ S.filter (fun q => 13 ∣ T (m q)) := by
    intro q hq
    obtain ⟨mem, small⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨mem, by by_contra no; exact (not_lt_of_ge (cutoff q mem no)) small⟩
  refine ⟨no_eighty_one mod4 T fix5 fix13 ge bal, by omega, (Finset.card_le_card sub).trans count,?_⟩
  intro three
  have allFree (q : ℕ) (hq : q ∈ S) : ¬13 ∣ T (m q) := by
    obtain ⟨div, _, _, shape, _⟩ := hm q hq
    exact reserved mod4 three (odd q hq) T fix5 fix13 ge bal div shape
  rw [Finset.filter_eq_self.mpr allFree] at cost
  exact ⟨cost, fun q hq => cutoff q hq (allFree q hq)⟩


/-- Bound the prime-power index of a terminal half that uses 13. Its existence excludes 3
from a/2 and all coprime indices between 51 and 368. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 11
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ∣ e → a % 4 = 2 → a % 20 ≠ 10 → a % 28 ≠ 14 → 13 ∣ n → ¬31 ∣ n →
    ∀ T : ℕ →* ℕ,
    (∀ p ∈ ({2, 11, 3, 5, 7, 13} : Finset ℕ), p.Prime → T p = p) →
    (∀ p, p.Prime → p ∉ ({2, 11, 3, 5, 7, 13} : Finset ℕ) → T p = T (p+1)) →
    (∀ x, x ≤ T x) → ∀ r k m i j : ℕ,
    let q := r ^ k
    r.Prime → 11 ≤ r → 50 < q → q ∣ a/2 →
    (5*m = 2^q+1-2^((q+1)/2) ∨ 5*m = 2^q+1+2^((q+1)/2)) →
    5*m ∣ 2^a+1 → i ≤ a+1 → j ≤ e → m ≤ T m → 128*T m < 130*m →
    T m = 2^i*11^j*13 → ¬3 ∣ a/2 →
    (∀ s, s ∣ a/2 → Odd s → 50 < s → q.Coprime s → 369 ≤ s) → q ≤ B

/-- Bound the prime-power index of a terminal half supported on 2 and 11. The cost and
index cutoffs are proved below by exact integer comparisons. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 11
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ∣ e → a % 4 = 2 → a % 20 ≠ 10 → a % 28 ≠ 14 → 13 ∣ n → ¬31 ∣ n →
    ∀ T : ℕ →* ℕ,
    (∀ p ∈ ({2, 11, 3, 5, 7, 13} : Finset ℕ), p.Prime → T p = p) →
    (∀ p, p.Prime → p ∉ ({2, 11, 3, 5, 7, 13} : Finset ℕ) → T p = T (p+1)) →
    (∀ x, x ≤ T x) → ∀ r k m i j : ℕ,
    let q := r ^ k
    r.Prime → 11 ≤ r → 50 < q → q ∣ a/2 →
    (5*m = 2^q+1-2^((q+1)/2) ∨ 5*m = 2^q+1+2^((q+1)/2)) →
    5*m ∣ 2^a+1 → i ≤ a+1 → j ≤ e → m ≤ T m → 128*T m < 130*m →
    T m = 2^i*11^j → 106 ≤ j → 369 ≤ q → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A, exceptional⟩ ⟨B, ordinary⟩
  let M := max 50 (max A B)
  refine ⟨2*M.factorial,?_⟩
  intro n perfect repeated exponent mod4 mod20 mod28 thirteen no31
  let a := padicValNat 2 n
  let e := n.factorization 11
  change a % 4 = 2 at mod4
  change a % 20 ≠ 10 at mod20
  change a % 28 ≠ 14 at mod28
  obtain ⟨T, fix, next, ge⟩ := terminal_map (({2, 11, 3, 5, 7, 13} : Finset ℕ)) (by decide)
  have fix5 := fix 5 (by decide) (by decide)
  have fix13 := fix 13 (by decide) (by decide)
  have bal : T (2^a+1)*T (11^e+1)*128 = 2^(a+1)*11^e*65 :=
    number_balance perfect repeated mod4 thirteen T fix next ge
  have no81 := no_eighty_one mod4 T fix5 fix13 ge bal
  have component (r k : ℕ) (pr : r.Prime) (divides : r^k ∣ a/2) : r^k ≤ M := by
    by_cases large : 50 < r^k
    · have base := large_base mod4 mod20 mod28 no81 pr divides large
      have odd := (pr.eq_two_or_odd'.resolve_left (by omega)).pow (n:=k)
      obtain ⟨m, div, lo, hi, shape, localDiv⟩ := five_half mod4 odd divides large
      obtain ⟨i, j, d, ib, jb, dd, val, grow, ratio⟩ := seed_divisor_window T fix5 ge bal div
      obtain rfl|rfl := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp dd
      · rw [mul_one] at val
        obtain ⟨cost, cutoff⟩ := half_cost val grow ratio lo hi
        have b := ordinary n perfect repeated exponent mod4 mod20 mod28 thirteen no31
          T fix next ge r k m i j pr base large divides shape div ib jb grow ratio val cost cutoff
        exact b.trans ((le_max_right A B).trans (le_max_right 50 (max A B)))
      · have ex : 13 ∣ T m := by rw [val]; exact dvd_mul_left _ _
        have no3 : ¬3 ∣ a/2 := fun h => reserved mod4 h odd T fix5 fix13 ge bal div shape ex
        have near := exceptional_neighbors T fix5 ge mod4 mod20 bal odd divides large div localDiv lo hi ex
        have b := exceptional n perfect repeated exponent mod4 mod20 mod28 thirteen no31
          T fix next ge r k m i j pr base large divides shape div ib jb grow ratio val no3 near
        exact b.trans ((le_max_left A B).trans (le_max_right 50 (max A B)))
    · exact (Nat.le_of_not_gt large).trans (le_max_left 50 (max A B))
  have divides : a/2 ∣ M.factorial := (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k prime dvd =>
    Nat.dvd_factorial (pow_pos prime.pos k) (component p k prime dvd)
  have bound := Nat.le_of_dvd (Nat.factorial_pos M) divides
  change a ≤ 2*M.factorial
  omega

theorem converse (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2.H1) : H1 ∧ H2 := by
  obtain ⟨A, bound⟩ := h
  constructor <;> refine ⟨A,?_⟩ <;>
    intro n a e perfect repeated exponent mod4 mod20 mod28 thirteen no31 T fix next ge r k m i j q pr base large divides
  all_goals
    change padicValNat 2 n % 4 = 2 at mod4
    have positive : 0 < padicValNat 2 n / 2 := by omega
    have upper := (Nat.le_of_dvd positive divides).trans ((Nat.div_le_self _ 2).trans
      (bound n perfect repeated exponent mod4 mod20 mod28 thirteen no31))
    intros
    exact upper

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R2
