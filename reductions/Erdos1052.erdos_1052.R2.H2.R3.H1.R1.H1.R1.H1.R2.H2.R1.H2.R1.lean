import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-! Uniformly many Fermat roots can meet a vertex that loses a bit when its
shift is factored, or lie a factor 3/2 away from the upper dyadic endpoint.
Discarding them controls *every divisor* of the first squarefree composite
half, including products of its children. The remaining cases distinguish a
small terminal child from a small child whose tree continues.

The ceiling-logarithm ledger and separated-root estimate are reproduced
from the merged Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2 reduction.
The path uniqueness and chain-to-fork arguments are from the parent. -/
-- Credit: @meteorite6

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
open Finset
open scoped Classical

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

end

theorem height (m d : ℕ) (hm : 0 < m) :
    Nat.clog 2 (2^d*m+1) = d + Nat.clog 2 (m+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have pos : 0 < 2^d*m := Nat.mul_pos (by positivity) hm
    rw [pow_succ',mul_assoc]
    rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < 2*(2^d*m)+1)]
    rw [show (2*(2^d*m)+1+2-1)/2=2^d*m+1 by omega,ih]
    omega

theorem exact_half {m k : ℕ} (hm : 0 < m)
    (exactShift : ((1+(2^(k+2)*m+1)).primeFactorsList.map (Nat.clog 2)).sum =
      Nat.clog 2 (2^(k+2)*m+1)) :
    ((2^(k+1)*m+1).primeFactorsList.map (Nat.clog 2)).sum =
      k+1+Nat.clog 2 (m+1) := by
  have shift : 1+(2^(k+2)*m+1) = 2*(2^(k+1)*m+1) := by rw [pow_succ (2:ℕ) (k+1)]; ring
  rw [shift,weight_mul (fun _ => rfl) (by decide) (by positivity)] at exactShift
  have two : ((2:ℕ).primeFactorsList.map (Nat.clog 2)).sum = 1 := by
    simp [Nat.primeFactorsList_prime Nat.prime_two]; rfl
  rw [two,height m (k+2) hm] at exactShift
  omega

theorem divisor_window {m k g : ℕ}
    (exactHalf : ((2^(k+1)*m+1).primeFactorsList.map (Nat.clog 2)).sum =
      k+1+Nat.clog 2 (m+1)) (div : g ∣ 2^(k+1)*m+1) :
    (2^(k+1)*m+1)*2^(g.primeFactorsList.map (Nat.clog 2)).sum
      ≤ 2^(k+1+Nat.clog 2 (m+1))*g := by
  obtain ⟨h,eq⟩ := div
  have gh0 : g*h ≠ 0 := eq ▸ Nat.succ_ne_zero _
  obtain ⟨gn,hn⟩ := mul_ne_zero_iff.mp gh0
  rw [← exactHalf,eq,weight_mul (fun _ => rfl) gn hn,pow_add]
  have cap := Nat.mul_le_mul_left (g*2^(g.primeFactorsList.map (Nat.clog 2)).sum) (le_weight_power (fun _ => rfl) hn)
  simpa [mul_comm,mul_left_comm,mul_assoc] using cap

theorem fork_root_gap {m d s : ℕ} (hd : d ≤ 27)
    (far : 3*(2^(d+1)*m+1) ≤ 2*2^(d+1+s)) :
    3*(2^29*m+1) ≤ 2*2^(29+s) := by
  have mult : 2^(28-d)*(2^(d+1)*m+1) = 2^29*m+2^(28-d) := by
    rw [mul_add,←mul_assoc,←pow_add,show 28-d+(d+1)=29 by omega,mul_one]
  have top : 2^(28-d)*2^(d+1+s) = 2^(29+s) := by rw [←pow_add]; congr 1; omega
  have room : 1 ≤ (2:ℕ)^(28-d) := Nat.one_le_two_pow
  have lifted := Nat.mul_le_mul_left (2^(28-d)) far
  calc
    _ ≤ 3*(2^29*m+2^(28-d)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^(28-d)*(3*(2^(d+1)*m+1)) := by rw [mul_left_comm, mult]
    _ ≤ _ := lifted
    _ = _ := by rw [mul_left_comm,top]


theorem smallest_cube {n : ℕ} (sf : Squarefree n) (three : 3 ≤ n.primeFactors.card) :
    ∃ p ∈ n.primeFactors, p^3 ≤ n := by
  let F := n.primeFactors
  have ne : F.Nonempty := card_pos.mp (by change 0 < n.primeFactors.card; omega)
  let p := F.min' ne
  have small (q) (hq : q ∈ F) : p ≤ q := F.min'_le _ hq
  have pos := Nat.prime_of_mem_primeFactors (F.min'_mem ne)
  refine ⟨p,F.min'_mem ne,?_⟩
  calc
    p^3 ≤ p^F.card := Nat.pow_le_pow_right pos.pos three
    _ ≤ ∏ q ∈ F, q := Finset.pow_card_le_prod F id p small
    _ = n := Nat.prod_primeFactors_of_squarefree sf

/-- Rounding-exact forks with a Mersenne child no larger than the cube root of the half. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧
        3 ≤ (2^(k+1)*m+1).primeFactors.card ∧
        (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧
        (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card ∧
        (∀ t ∈ S, reach q t → ((1+t).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 t) ∧
        ((2^(k+1)*m+1).primeFactorsList.map (Nat.clog 2)).sum = k+1+Nat.clog 2 (m+1) ∧
        (∀ g : ℕ, g ∣ (2^(k+1)*m+1) → 2*2^(g.primeFactorsList.map (Nat.clog 2)).sum < 3*g) ∧
        ∃ p ∈ (2^(k+1)*m+1).primeFactors, p^3 ≤ (2^(k+1)*m+1) ∧ ordCompl[2] (1+p)=1)).card ≤ K

/-- Rounding-exact forks with a nonterminal child no larger than the cube root of the half. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧
        3 ≤ (2^(k+1)*m+1).primeFactors.card ∧
        (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧
        (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card ∧
        (∀ t ∈ S, reach q t → ((1+t).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 t) ∧
        ((2^(k+1)*m+1).primeFactorsList.map (Nat.clog 2)).sum = k+1+Nat.clog 2 (m+1) ∧
        (∀ g : ℕ, g ∣ (2^(k+1)*m+1) → 2*2^(g.primeFactorsList.map (Nat.clog 2)).sum < 3*g) ∧
        ∃ p ∈ (2^(k+1)*m+1).primeFactors, p^3 ≤ (2^(k+1)*m+1) ∧ ordCompl[2] (1+p)≠1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro terminal internal c hc hpower
  obtain ⟨M1,K1,bound1⟩ := terminal c hc hpower
  obtain ⟨M2,K2,bound2⟩ := internal c hc hpower
  let M := max M1 M2
  let w (n : ℕ) := (n.primeFactorsList.map (Nat.clog 2)).sum
  let V := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let C := w c - w V
  refine ⟨M,(C+2*(1+C))+(K1+K2),?_⟩
  intro a S
  dsimp only
  intro ha ht size box hp balance
  specialize bound1 a S ha ht size box hp balance
  specialize bound2 a S ha ht size box hp balance
  let reach := Relation.ReflTransGen (fun p q : ℕ => q∈S ∧ q<p ∧ q∣1+p)
  let R := S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c M) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧
        3 ≤ (2^(k+1)*m+1).primeFactors.card ∧
        (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧
        (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card)
  let A (N : ℕ) (leaf : Bool) := S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧ ∃ m : ℕ, q = 2^29*m+1 ∧
        max 29 (max c N) < m ∧ ∃ k < 28,
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
        (∀ p ∈ (2^(k+1)*m+1).primeFactors, max c N < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧
        3 ≤ (2^(k+1)*m+1).primeFactors.card ∧
        (∀ t ∈ S, reach q t → ∀ p ∈ (ordCompl[2] (1+t)).primeFactors, max 29 c < p) ∧
        (2^(k+1)*m+1).primeFactors.card ≤ (S.filter (fun l => reach q l ∧ ordCompl[2] (1+l)=1)).card ∧
        (∀ t ∈ S, reach q t → ((1+t).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 t) ∧
        ((2^(k+1)*m+1).primeFactorsList.map (Nat.clog 2)).sum = k+1+Nat.clog 2 (m+1) ∧
        (∀ g : ℕ, g ∣ (2^(k+1)*m+1) → 2*2^(g.primeFactorsList.map (Nat.clog 2)).sum < 3*g) ∧
        ∃ p ∈ (2^(k+1)*m+1).primeFactors, p^3 ≤ (2^(k+1)*m+1) ∧ (if leaf then ordCompl[2] (1+p)=1 else ordCompl[2] (1+p)≠1))
  change R.card ≤ _
  change (A M1 true).card ≤ K1 at bound1
  change (A M2 false).card ≤ K2 at bound2
  have ha0 : 0<a := by omega
  have prime (p) (hs : p ∈ S) := (hp p hs).1
  have Vnz : V ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by positivity)
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha0 hc] at balance
  have bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p) := by
    simpa only [pow_succ' (2:ℕ) a, mul_assoc] using balance
  have costs := seed_budget (w:=w) (fun _ => rfl) hc.pos.ne' Vnz prime bal
  let bad := S.filter (fun p => Nat.clog 2 p < w (1+p))
  let E := R.filter (fun q => ∃ t ∈ bad, reach q t)
  let D := R.filter (fun q => 3*q ≤ 2*2^(Nat.clog 2 q))
  have sub : R ⊆ S := filter_subset .. 
  have seed (r) (hr : r∈R) : r ∣ 2^a+1 :=
    (mem_filter.mp hr).2.1.trans (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.fermat_dvd_seed ha0)
  have unique (s) (hs : s∈S) (p) (hps : p∈S) (q) (hqs : q∈S) (dp : s∣1+p) (dq : s∣1+q) : p=q := by
    have value := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.source_budget ha0 hc.pos.ne' Vnz hs hp balance
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.source_parent_unique (by omega) (prime s hs) hps hqs dp dq
  have dirty : E.card ≤ C :=
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.roots_meeting ((filter_subset ..).trans sub) unique
      (fun r hr p ps => (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.seed_source_exclusive ha0 hc.pos.ne' Vnz
        (sub (mem_filter.mp hr).1) hp balance (seed r (mem_filter.mp hr).1)).2.2 p ps)
      (fun _ h => (mem_filter.mp h).2)).trans costs.2
  have far : D.card ≤ 2*(1+C) :=
    (separated_card (w:=w) (fun _ => rfl) (m:=2) (by decide) costs.1 D
      (fun p d => ⟨prime p (sub (mem_filter.mp d).1),seed p (mem_filter.mp d).1⟩)
      (fun _ d => (mem_filter.mp d).2)).le
  have cover : R ⊆ (E ∪ D) ∪ (A M1 true ∪ A M2 false) := by
    intro q hq
    by_cases exc : q∈E
    · exact mem_union_left _ (mem_union_left _ exc)
    by_cases wide : q∈D
    · exact mem_union_left _ (mem_union_right _ wide)
    apply mem_union_right
    obtain ⟨qs,qf,m,qm,hm,k,hk,chain,comp,sf,parts,three,clean,leaves⟩ := mem_filter.mp hq
    let H := 2^(k+1)*m+1
    let v := 2^(k+2)*m+1
    have mpos : 0 < m := by omega
    have vs : v∈S := chain (k+1) (by omega) (by omega)
    have path : reach q v := qm ▸ OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.chain_reach mpos hk chain
    have localExact (t : ℕ) (ts : t∈S) (rt : reach q t) : w (1+t)=Nat.clog 2 t := by
      have cap := shift_bound (w:=w) (fun _ => rfl) t
      by_contra! ne
      exact exc (mem_filter.mpr ⟨hq,t,mem_filter.mpr ⟨ts,by omega⟩,rt⟩)
    have hw := exact_half mpos (localExact v vs path)
    change w H = k+1+Nat.clog 2 (m+1) at hw
    have near : 2*2^(k+1+Nat.clog 2 (m+1)) < 3*H := by
      by_contra! opp
      have f := fork_root_gap (m:=m) (s:=Nat.clog 2 (m+1)) (by omega : k≤27) opp
      exact wide (mem_filter.mpr ⟨hq,by simpa only [qm,height m 29 mpos] using f⟩)
    have allDiv (g : ℕ) (dg : g ∣ H) : 2*2^(w g) < 3*g := by
      have h := divisor_window (m:=m) (k:=k) hw dg
      have nz : g ≠ 0 := by rintro rfl; exact Nat.succ_ne_zero _ (zero_dvd_iff.mp dg)
      have high := Nat.mul_lt_mul_of_pos_right near (Nat.pos_of_ne_zero nz)
      have tw := Nat.mul_le_mul_left 2 h
      apply Nat.lt_of_mul_lt_mul_left (a:=H)
      calc
        H*(2*2^(w g)) ≤ (2*2^(k+1+Nat.clog 2 (m+1)))*g := by
          simpa [w,H,mul_assoc,mul_comm,mul_left_comm] using tw
        _ < _ := by simpa [mul_assoc,mul_comm,mul_left_comm] using high
    obtain ⟨p,ph,cube⟩ := smallest_cube sf three
    have make (N : ℕ) (hN : N ≤ M) (leaf : Bool)
        (tag : if leaf then ordCompl[2] (1+p)=1 else ordCompl[2] (1+p)≠1) : q∈A N leaf := by
      have hnm := (max_le_max_left 29 (max_le_max_left c hN)).trans_lt hm
      have gp (s) (sh : s∈H.primeFactors) := And.intro
        ((max_le_max_left c hN).trans_lt (parts s sh).1) (parts s sh).2
      exact mem_filter.mpr ⟨qs,qf,m,qm,hnm,k,hk,chain,comp,sf,gp,three,clean,leaves,
        localExact,hw,allDiv,p,ph,cube,tag⟩
    by_cases tag : ordCompl[2] (1+p)=1
    · exact mem_union_left _ (make M1 (le_max_left ..) true (by simpa using tag))
    · exact mem_union_right _ (make M2 (le_max_right ..) false (by simpa using tag))
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add dirty far))
      ((card_union_le ..).trans (Nat.add_le_add bound1 bound2))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
