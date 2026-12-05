import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3

/-!
# Dyadic rounding of the simple seed primes

Give a prime p weight ceil(log₂ p), extended additively with multiplicity.
Rounding each prime factor up to a power of two bounds an integer from above.
In the balance, shifting a simple prime p to p+1 cannot decrease its weight.
Write W for this weight and V for the unitary divisor sum of the odd core c.
The balance forces W(V) ≤ W(c). With B = W(c) - W(V), at most B simple
shifts increase the weight. Every divisor d of the seed satisfies
2^W(d) < d * 2^(1+B), and fewer than m*(1+B) distinct seed primes satisfy
(m+1)*p ≤ m*2^ceil(log₂ p). A prime-square core p² is impossible whenever
p+1 = 2^k with k congruent to 3 modulo 4.

For each fixed positive width parameter m, all but boundedly many seed
primes satisfy m * 2^ceil(log₂ p) < (m+1)*p and have no weight increase at
their shift. The two outstanding bounds distinguish prime and composite
odd halves of these shifts. Each bound may choose its own width parameter.

The unitary-product factorization is from the merged ancestor reduction
R2.H2.R3.H1.R1. The residue-class target is from PR #43056.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2

open Finset
open scoped BigOperators

/-- Seeds close to a dyadic endpoint whose odd shift half is prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2^a+1 ∧ p % 12 = 1 ∧
        m * 2^(Nat.clog 2 p) < (m+1)*p ∧
        ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1+p)/2).Prime)).card ≤ K

/-- Seeds close to a dyadic endpoint whose odd shift half is composite. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2^a+1 ∧ p % 12 = 1 ∧
        m * 2^(Nat.clog 2 p) < (m+1)*p ∧
        ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ¬ ((1+p)/2).Prime)).card ≤ K
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = a+1+w c+(∑ p ∈ S, Nat.clog 2 p) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 p :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega

theorem seed_budget (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) ≤ a+1+(w c - w V) ∧
    (S.filter (fun p => Nat.clog 2 p < w (1+p))).card ≤ w c - w V := by
  have h := weight_balance shape hc hV hp bal
  have inc : (∑ p ∈ S, Nat.clog 2 p) ≤ ∑ p ∈ S, w (1+p) :=
    sum_le_sum (fun p _ => shift_bound shape p)
  have seed : a+1 ≤ w (2^a+1) := by
    have hm := le_weight_power shape (show 2^a+1 ≠ 0 by positivity)
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w (2^a+1) ≤ a by omega)
    omega
  have cost : (∑ p ∈ S, Nat.clog 2 p) + (S.filter (fun p => Nat.clog 2 p < w (1+p))).card ≤
      ∑ p ∈ S, w (1+p) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro p _
    split <;> have := shift_bound shape p <;> omega
  exact ⟨by omega, by omega⟩

/-- The rounding bound holds for every divisor of the seed with its
multiplicities, before imposing any restriction on residue classes. -/
theorem divisor_mass (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {a B d : ℕ} (cap : w (2^a+1) ≤ a+1+B) (hd : d ∣ 2^a+1) :
    2^(w d) < d*2^(1+B) := by
  obtain ⟨t, ht⟩ := hd
  have nonzero : d*t ≠ 0 := ht ▸ (by positivity : 2^a+1 ≠ 0)
  obtain ⟨dn,tn⟩ := mul_ne_zero_iff.mp nonzero
  have total : 2^(w (2^a+1)) ≤ 2^(a+1+B) := Nat.pow_le_pow_right (by decide) cap
  have h : 2^(w d)*2^a < (d*2^(1+B))*2^a := calc
    _ < 2^(w d)*(2^a+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = d*(2^(w d)*t) := by rw [ht]; ring
    _ ≤ d*(2^(w d)*2^(w t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_weight_power shape tn))
    _ = d*2^(w (2^a+1)) := by rw [ht,weight_mul shape dn tn,pow_add]
    _ ≤ d*2^(a+1+B) := Nat.mul_le_mul_left _ total
    _ = _ := by rw [show a+1+B=(1+B)+a by omega,pow_add]; ring
  exact Nat.lt_of_mul_lt_mul_right h

/-- At relative distance at least 1/m from its dyadic endpoint, every
m prime factors consume at least one bit of the rounding budget. -/
theorem separated_card (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {a B m : ℕ} (hm : 0 < m) (cap : w (2^a+1) ≤ a+1+B)
    (D : Finset ℕ) (hp : ∀ p ∈ D, p.Prime ∧ p ∣ 2^a+1)
    (far : ∀ p ∈ D, (m+1)*p ≤ m*2^(Nat.clog 2 p)) :
    D.card < m*(1+B) := by
  let P := ∏ p ∈ D,p
  have pos : 0 < P := prod_pos (fun p h => (hp p h).1.pos)
  have sub : D ⊆ (2^a+1).primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨(hp p h).1,(hp p h).2, by positivity⟩
  have hd : P ∣ 2^a+1 := (prod_dvd_prod_of_subset D _ (fun p => p) sub).trans
    (Nat.prod_primeFactors_dvd _)
  have wp : w P = ∑ p ∈ D, Nat.clog 2 p := by
    rw [show P = ∏ p ∈ D,p from rfl,weight_prod shape D (fun p => p)
      (fun p h => (hp p h).1.ne_zero)]
    exact sum_congr rfl (fun p h => weight_prime shape (hp p h).1)
  let z : ℚ := 1+1/(m:ℚ)
  have mq : (0:ℚ) < m := by exact_mod_cast hm
  have z1 : 1 ≤ z := by
    dsimp [z]
    have nn : (0:ℚ) ≤ 1/m := by positivity
    linarith
  have term (p : ℕ) (hs : p∈D) : z*(p:ℚ) ≤ 2^(Nat.clog 2 p) := by
    have hh : ((m:ℚ)+1)*p ≤ m*(2:ℚ)^(Nat.clog 2 p) := by exact_mod_cast far p hs
    apply (le_of_mul_le_mul_left _ mq)
    dsimp [z]
    calc
      (m:ℚ)*((1+1/m)*p) = (m+1)*p := by field_simp
      _ ≤ _ := hh
  have prodBound : z^D.card*(P:ℚ) ≤ (2:ℚ)^w P := by
    have v := Finset.prod_le_prod (fun p hp => mul_nonneg (by linarith : 0 ≤ z) (Nat.cast_nonneg p)) term
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum] at v
    rw [wp]
    simpa [P] using v
  have mass : (2:ℚ)^(w P) < (P:ℚ)*(2:ℚ)^(1+B) := by exact_mod_cast divisor_mass shape cap hd
  have small : z^D.card < (2:ℚ)^(1+B) :=
    (lt_of_mul_lt_mul_right (by simpa [mul_comm] using prodBound.trans_lt mass)
      (by exact_mod_cast pos.le : (0:ℚ) ≤ P))
  have step : (2:ℚ) ≤ z^m := by
    have nn : (0:ℚ) ≤ 1/m := by positivity
    have hh := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/m by linarith) m
    have cancel : (m:ℚ)*(1/m)=1 := by field_simp
    rw [cancel] at hh
    change (2:ℚ) ≤ (1+1/m)^m
    norm_num at hh ⊢
    exact hh
  by_contra! many
  have low : (2:ℚ)^(1+B) ≤ z^D.card := calc
    _ ≤ (z^m)^(1+B) := pow_le_pow_left₀ (by norm_num) step _
    _ = z^(m*(1+B)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ z1 many
  exact (not_lt_of_ge low) small

/-- A balance can exist only if the core pays the entire rounding cost of
its unitary divisor sum. This test is independent of the variable exponent. -/
theorem core_feasible (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w V ≤ w c := by
  have eq := weight_balance shape hc hV hp bal
  have inc := sum_le_sum (s := S) (fun p _ => shift_bound shape p)
  have powBound := le_weight_power shape (by positivity : 2^a+1 ≠ 0)
  have large : a < w (2^a+1) := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  omega

/-- If p+1 is a power of two with exponent 3 modulo 4, the factor 5
in 1+p² alone puts its rounding weight strictly above that of p². -/
theorem mersenne_square_cost (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p k : ℕ} (hp : p.Prime) (hk : k%4=3) (hm : p+1=2^k) :
    w (p*p) < w (1+p*p) := by
  have pk : Nat.clog 2 p ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  have res : 2^k ≡ 3 [MOD 5] := calc
    2^k = (2^4)^(k/4)*2^3 := by rw [←pow_mul,←pow_add]; congr 1; omega
    _ ≡ 1^(k/4)*2^3 [MOD 5] := ((by decide : 2^4 ≡ 1 [MOD 5]).pow _).mul_right _
    _ ≡ 3 [MOD 5] := by rw [one_pow,one_mul]; decide
  change 2^k%5=3 at res
  have p5 : p%5=2 := by omega
  have five : 5 ∣ 1+p*p := Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod,Nat.mul_mod,p5])
  obtain ⟨t, ht⟩ := five
  have tn : t ≠ 0 := by
    intro hz
    exact (by positivity : 1+p*p ≠ 0) (ht.trans (by rw [hz,mul_zero]))
  have lo : 8*(1+p*p) ≤ 5*2^(w (1+p*p)) := by
    rw [ht,weight_mul shape (by decide : 5≠0) tn,weight_prime shape (by decide : Nat.Prime 5)]
    have ct : Nat.clog 2 5 = 3 := by decide
    rw [ct,pow_add]
    have := le_weight_power shape tn
    omega
  have pSeven : 7 ≤ p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ k by omega)
    omega
  have up : 2^(w (p*p)) ≤ (p+1)*(p+1) := by
    rw [weight_mul shape hp.ne_zero hp.ne_zero,weight_prime shape hp,pow_add,hm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) pk) (Nat.pow_le_pow_right (by decide) pk)
  by_contra! wrong
  have rev := Nat.pow_le_pow_right (by decide : 0 < 2) wrong
  have large : 5*((p+1)*(p+1)) < 8*(1+p*p) := by
    nlinarith only [Nat.mul_le_mul_right p pSeven,pSeven]
  omega

/-- All even or odd exponents a are excluded for this prime-square core. -/
theorem no_mersenne_square_balance {p k a : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hk : k%4=3) (hm : p+1=2^k) (hs : ∀ q∈S, q.Prime) :
    (2^a+1)*(1+p*p)*(∏ q ∈ S, (1+q)) ≠ 2^(a+1)*(p*p)*(∏ q ∈ S,q) := by
  let w (n : ℕ) := (n.primeFactorsList.map (Nat.clog 2)).sum
  have shape (n : ℕ) : w n = (n.primeFactorsList.map (Nat.clog 2)).sum := rfl
  intro eq
  exact (not_lt_of_ge (core_feasible shape (mul_ne_zero hp.ne_zero hp.ne_zero) (by positivity) hs eq))
    (mersenne_square_cost shape hp hk hm)

end

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3.H1 := by
  intro first second c hc powerful
  obtain ⟨m, A, hm, first⟩ := first c hc powerful
  obtain ⟨l, B, hl, second⟩ := second c hc powerful
  let w (n : ℕ) := (n.primeFactorsList.map (Nat.clog 2)).sum
  have shape (n : ℕ) : w n = (n.primeFactorsList.map (Nat.clog 2)).sum := rfl
  let coreShift := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let budget := w c - w coreShift
  let k := max m l
  refine ⟨A+B+budget+k*(1+budget), ?_⟩
  intro a S b u ha even count range hp bal
  have f1 := first a S ha even count range hp bal
  have f2 := second a S ha even count range hp bal
  have hV : coreShift ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have fact : (2^a+1)*coreShift*(∏ p ∈ S,(1+p)) = 2^(a+1)*c*(∏ p ∈ S,p) := by
    change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S,(1+p)) = 2*(2^a*c)*(∏ p ∈ S,p) at bal
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0<a) hc] at bal
    simpa only [coreShift,pow_succ,mul_comm,mul_left_comm,mul_assoc] using bal
  obtain ⟨seed,carry⟩ := seed_budget shape hc.pos.ne' hV (fun p h => (hp p h).1) fact
  let D := S.filter (fun p => p ∣ 2^a+1 ∧ (k+1)*p ≤ k*2^(Nat.clog 2 p))
  have far := separated_card shape (show 0<k from lt_of_lt_of_le hm (le_max_left _ _)) seed D
    (fun p h => ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2.1⟩)
    (fun p h => (mem_filter.mp h).2.2)
  let C := S.filter (fun p => Nat.clog 2 p < w (1+p))
  let X := S.filter (fun p => p ∣ 2^a+1 ∧ p%12=1 ∧ m*2^(Nat.clog 2 p)<(m+1)*p ∧
    w (1+p)=Nat.clog 2 p ∧ ((1+p)/2).Prime)
  let Y := S.filter (fun p => p ∣ 2^a+1 ∧ p%12=1 ∧ l*2^(Nat.clog 2 p)<(l+1)*p ∧
    w (1+p)=Nat.clog 2 p ∧ ¬ ((1+p)/2).Prime)
  change X.card ≤ A at f1
  change Y.card ≤ B at f2
  change C.card ≤ budget at carry
  change D.card < k*(1+budget) at far
  have cover : S.filter (fun p => p ∣ 2^a+1 ∧ p%12=1) ⊆ ((X ∪ Y) ∪ C) ∪ D := by
    intro p h
    obtain ⟨hs,hd,hr⟩ := mem_filter.mp h
    by_cases hf : (k+1)*p ≤ k*2^(Nat.clog 2 p)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,hd,hf⟩)
    by_cases cc : Nat.clog 2 p < w (1+p)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs,cc⟩))
    have same : w (1+p)=Nat.clog 2 p := le_antisymm (by omega) (shift_bound shape p)
    have near (t : ℕ) (ht : t ≤ k) : t*2^(Nat.clog 2 p)<(t+1)*p := by
      have pl := Nat.le_pow_clog (by decide : 1<2) p
      obtain ⟨d, de⟩ := Nat.exists_eq_add_of_le pl
      rw [de] at hf ⊢
      have htd := Nat.mul_le_mul_right d ht
      nlinarith only [Nat.lt_of_not_ge hf,htd]
    apply mem_union_left
    apply mem_union_left
    by_cases prime : ((1+p)/2).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hd,hr,near m (le_max_left _ _),same,prime⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,hd,hr,near l (le_max_right _ _),same,prime⟩)
  have h := card_le_card cover
  have h1 := card_union_le X Y
  have h2 := card_union_le (X ∪ Y) C
  have h3 := card_union_le ((X ∪ Y) ∪ C) D
  omega

/-- A uniform bound on the original seeds bounds both restricted families
for every positive width parameter. -/
theorem estimates_necessary (full : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3.H1) : H1 ∧ H2 := by
  constructor <;> intro c hc powc
  all_goals
    obtain ⟨K, bound⟩ := full c hc powc
    refine ⟨1,K,by decide,?_⟩
    intro a S b u ha he hn hr hp bal
    apply (card_le_card ?_).trans (bound a S ha he hn hr hp bal)
    intro p h
    obtain ⟨hs,hd,hp12,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hs,hd,hp12⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2

