import OMAReductions.R_Erdos1052_erdos_1052_R49
import Mathlib

-- ===== from lean/ThmAStatement.lean =====
section

/-

A *closed squarefree configuration* is a finite set `Q` of odd primes such that, writing
`m = ∏ p` and `σ*(m) = ∏ (p+1)` (the unitary divisor sum of the squarefree number `m`),
the odd part of `σ*(m)` divides `m`.  Equivalently: `σ*(m) ∣ 2^B * m` for some `B`.

`rho Q = ∏ (1 + 1/p) = σ*(m)/m`.

Theorem A: `rho Q` is never `2`, and stays away from `2` by explicit amounts on both sides.
(If `2^a * m` is unitary perfect with `m` odd squarefree, then the prime set of `m` is closed
and `rho = 2 - 2/(2^a+1)`.)
-/

namespace ThmA

open Finset

/- `Q` is a set of odd primes and the odd part of `∏ (p+1)` divides `∏ p`. -/
def Closed (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2) ∧ ∃ B : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ B * ∏ p ∈ Q, p

/- `σ*(m)/m` for `m = ∏_{p ∈ Q} p`. -/
def rho (Q : Finset ℕ) : ℚ := ∏ p ∈ Q, (1 + 1 / (p : ℚ))

/- Theorem A. -/
def TheoremA : Prop :=
  ∀ Q : Finset ℕ, Closed Q →
    rho Q ≠ 2 ∧
    (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
    (rho Q > 2 → rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

end ThmA

end
-- ===== from lean/ThmAChecker.lean =====
section
/-

A certificate is a binary tree.  A node is checked against a state `(rts, n, d, L)`:
`rts` = roots of the truncated configuration `Q ∩ [1, L)`, `n = ∏ (p+1)`, `d = ∏ p` over it.

* `U`  : `n/d > 2` and `n/d - 2 ≥ UN/UD`.
* `T`  : the tail bound certifies `rho < 2 - 1/NN`.
* `A L' ws t` : every candidate prime `2^b * ∏ S - 1` (`S ⊆ rts`) in `[L, L')` has a nontrivial
  divisor listed in `ws`; continue with `t` at level `L'`.
* `K S b t1 t2` : `L = 2^b * ∏ S - 1` is a candidate; `t1` handles `L ∈ Q`, `t2` handles `L ∉ Q`.
-/

namespace ThmA

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (b : Nat) (t1 t2 : Cert) : Cert

def lprod : List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l

def subl : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)

def NN : Nat := 17645000000
def UN : Nat := 3279440713572311808638054941250
def UD : Nat := 10889035739830310474041831533497555295967

def TnOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) + 1))
def TdOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) - 1))

def tailOk (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * NN
      < (2 * NN - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

/- tests the candidates `2^b * D - 1` for `b = B, B-1, …`, stopping once `2^b * D ≤ L`. -/
def candLoop (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest (2 ^ (b + 1) * D - 1) L L' ws && candLoop D L L' ws b)

def candOk (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk rts L L' ws && check t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      check t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      check t2 rts n d (L + 1)

end ThmA

end
-- ===== from lean/ThmASound.lean =====
section

/-

`Closed Q`  : Q is a finite set of odd primes and the odd part of ∏(p+1) divides ∏ p
              (stated as: ∏(p+1) ∣ 2^B * ∏ p for some B).
`rho Q`     : ∏ (1 + 1/p) = σ*(m)/m for m = ∏ p.
`Good Q`    : the conclusion of Theorem A.
`check_sound` : a certificate accepted by `check` proves `Good Q` for every closed `Q`.
-/


namespace ThmA

open Finset

/- ## Conclusion of Theorem A for one configuration -/

set_option maxRecDepth 100000 in
def Good (Q : Finset ℕ) : Prop :=
  rho Q ≠ 2 ∧ (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
  (rho Q > 2 → rho Q - 2 ≥
    3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

/- ## Structure of closed configurations (L1-type facts) -/

set_option maxRecDepth 100000 in
theorem not_sq_dvd_prod_primes {q : ℕ} (hq : q.Prime) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, p := by
  induction Q using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty, Nat.dvd_one] at h
    have h4 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hQ a (Finset.mem_insert_self a s)
    by_cases hqa : q ∣ a
    · have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).1 hqa
      subst hqa'
      rw [pow_two] at h
      have h2 : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mul_dvd_mul_left hq.pos h
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
      have h3 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hs r hr)).1 hqr
      exact ha (h3 ▸ hr)
    · have hc : Nat.Coprime (q ^ 2) a :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqa)
      exact ih hs (hc.dvd_of_dvd_mul_left h)

variable {Q : Finset ℕ}

set_option maxRecDepth 100000 in
theorem Closed.prime (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p.Prime := (h.1 p hp).1

set_option maxRecDepth 100000 in
theorem Closed.ne_two (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p ≠ 2 := (h.1 p hp).2

set_option maxRecDepth 100000 in
theorem Closed.odd (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : Odd p :=
  (h.prime hp).odd_of_ne_two (h.ne_two hp)

set_option maxRecDepth 100000 in
theorem Closed.not_sq_dvd (h : Closed Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, (p + 1) := by
  obtain ⟨hpr, B, hB⟩ := h
  intro hd
  have h2 : q ^ 2 ∣ 2 ^ B * ∏ p ∈ Q, p := hd.trans hB
  have hc : Nat.Coprime (q ^ 2) (2 ^ B) :=
    Nat.Coprime.pow 2 B ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hpr p hp).1) (hc.dvd_of_dvd_mul_left h2)

/- every odd prime factor of `p+1` (`p ∈ Q`) lies in `Q` -/
set_option maxRecDepth 100000 in
theorem Closed.mem (h : Closed Q) {p q : ℕ} (hp : p ∈ Q) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) : q ∈ Q := by
  obtain ⟨hpr, B, hB⟩ := h
  have h1 : q ∣ ∏ p ∈ Q, (p + 1) := hd.trans (Finset.dvd_prod_of_mem _ hp)
  have h2 : q ∣ 2 ^ B * ∏ p ∈ Q, p := h1.trans hB
  rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr).1).1 hqr
    exact h4 ▸ hr

/- unique supply: an odd prime divides at most one `p+1` -/
set_option maxRecDepth 100000 in
theorem Closed.parent_unique (h : Closed Q) {q p p' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) (hp' : p' ∈ Q) (hd : q ∣ p + 1) (hd' : q ∣ p' + 1) : p = p' := by
  by_contra hne
  apply h.not_sq_dvd hq hq2
  have hsub : ({p, p'} : Finset ℕ) ⊆ Q := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have h1 : ∏ y ∈ ({p, p'} : Finset ℕ), (y + 1) ∣ ∏ y ∈ Q, (y + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hne] at h1
  have h2 : q ^ 2 ∣ (p + 1) * (p' + 1) := by rw [pow_two]; exact mul_dvd_mul hd hd'
  exact h2.trans h1

set_option maxRecDepth 100000 in
theorem Closed.not_sq_dvd_succ (h : Closed Q) {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) : ¬ q ^ 2 ∣ p + 1 :=
  fun hd => h.not_sq_dvd hq hq2 (hd.trans (Finset.dvd_prod_of_mem _ hp))

/- ## Truncations, roots, children (L3, L4) -/

set_option maxRecDepth 100000 in
def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (· < L)

set_option maxRecDepth 100000 in
def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

set_option maxRecDepth 100000 in
def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (· ∣ x + 1)

set_option maxRecDepth 100000 in
theorem mem_below {L y : ℕ} : y ∈ below Q L ↔ y ∈ Q ∧ y < L := by
  simp [below]

set_option maxRecDepth 100000 in
theorem mem_roots {L r : ℕ} :
    r ∈ roots Q L ↔ (r ∈ Q ∧ r < L) ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p + 1 := by
  unfold roots
  rw [Finset.mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hpL => h2 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩

set_option maxRecDepth 100000 in
theorem mem_kids {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp [kids]

section step
variable {L x : ℕ} (h : Closed Q) (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
include h hx hLx hmin

set_option maxRecDepth 100000 in
theorem kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hcon
  have h1 : x ≤ q := hmin q hq.1 (not_lt.1 hcon)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hxq : q = x := by omega
  subst hxq
  have h3 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq.2
  have h4 := (h.prime hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

set_option maxRecDepth 100000 in
theorem kids_sub_roots {q : ℕ} (hq : q ∈ kids Q x) : q ∈ roots Q L := by
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have h1 := h.parent_unique (h.prime hq.1) (h.ne_two hq.1) hp hx hd hq.2
  omega

set_option maxRecDepth 100000 in
theorem below_succ : below Q (x + 1) = insert x (below Q L) := by
  ext y
  simp only [mem_below, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.1 hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

set_option maxRecDepth 100000 in
theorem roots_succ : roots Q (x + 1) = insert x (roots Q L \ kids Q x) := by
  ext r
  simp only [mem_roots, Finset.mem_insert, Finset.mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL : r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.1 hrL)
      omega
  · rintro (hrx | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · rw [hrx]
      refine ⟨⟨hx, Nat.lt_succ_self _⟩, fun p hp hpx hd => ?_⟩
      have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨b, hb⟩ := h.odd hp
      have hpx' : p = x := by omega
      rw [hpx'] at hd
      have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hd
      have h4 := (h.prime hx).two_le
      have h5 := Nat.le_of_dvd one_pos h3
      omega
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL : p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.1 hpL)
        have hpx' : p = x := by omega
        rw [hpx'] at hd
        exact hnk ⟨hr, hd⟩

end step

/- L4: `x+1 = 2^b * ∏ (children of x)` -/
set_option maxRecDepth 100000 in
theorem succ_eq (h : Closed Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * ∏ q ∈ kids Q x, q := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  refine ⟨b, ?_⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hodd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hm
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd ((dvd_mul_right 2 2).trans hqq)
    apply h.not_sq_dvd_succ hq hq2 hx
    rw [pow_two, hxm]
    exact hqq.trans (dvd_mul_left _ _)
  have hk : m.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hodd hqm
      have hd : q ∣ x + 1 := by
        rw [hxm]
        exact hqm.trans (dvd_mul_left _ _)
      exact ⟨h.mem hx hq hq2 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime hqQ
      refine ⟨hq, ?_, hm0⟩
      have hd' : q ∣ 2 ^ b * m := by
        rw [← hxm]
        exact hd
      rcases (Nat.Prime.dvd_mul hq).1 hd' with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hqQ)
      · exact h3
  rw [← hk, Nat.prod_primeFactors_of_squarefree hsq]
  exact hxm

/- ## The potential (L1, L2, L5 in potential-function form) -/

set_option maxRecDepth 100000 in
def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

set_option maxRecDepth 100000 in
def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

set_option maxRecDepth 100000 in
def g (L r : ℕ) : ℚ := hh (aa L r)

set_option maxRecDepth 100000 in
def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

set_option maxRecDepth 100000 in
def mf (P : ℚ) : ℚ := P / (P - 4)

set_option maxRecDepth 100000 in
def mm (L : ℕ) : ℚ := mf (PP L)

set_option maxRecDepth 100000 in
theorem hh_anti {a a' : ℚ} (ha : 1 < a) (h : a ≤ a') : hh a' ≤ hh a := by
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxRecDepth 100000 in
theorem hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  unfold hh
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have e1 : (2 * x - 1 + 1) / (2 * x - 1 - 1) = x / (x - 1) := by
    rw [div_eq_div_iff h3 h2]
    ring
  rw [e1, ← mul_div_assoc, div_left_inj' h2, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

set_option maxRecDepth 100000 in
theorem mf_anti {P P' : ℚ} (hP : 4 < P) (h : P ≤ P') : mf P' ≤ mf P := by
  unfold mf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem one_le_mf {P : ℚ} (hP : 4 < P) : 1 ≤ mf P := by
  unfold mf
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxRecDepth 100000 in
theorem mers_ineq {y : ℚ} (hy : 4 < y) : (y / (y - 2)) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have h1 : 4 ≤ aa L r := le_trans hL (le_max_left _ _)
  have h2 : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast h1
  linarith

set_option maxRecDepth 100000 in
theorem one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r := one_le_hh (aa_cast_gt hL r)

set_option maxRecDepth 100000 in
theorem g_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') (r : ℕ) : g L' r ≤ g L r := by
  unfold g
  apply hh_anti (aa_cast_gt hL r)
  have h1 : aa L r ≤ aa L' r := max_le_max hLL le_rfl
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem g_step_eq {x : ℕ} (hx : 2 ≤ x) : (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := by
  have h1 : aa (x + 1) x = 2 * x - 1 := by
    unfold aa
    exact max_eq_right (by omega)
  have h2 : ((2 * x - 1 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * x by omega)]
    norm_num
  unfold g
  rw [h1, h2]
  apply hh_step
  have h3 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  linarith

set_option maxRecDepth 100000 in
theorem g_step {L x s : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hs : 2 * s - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L s := by
  rw [g_step_eq (show 2 ≤ x by omega)]
  unfold g
  apply hh_anti (aa_cast_gt hL s)
  have h1 : aa L s ≤ x := max_le hLx hs
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

set_option maxRecDepth 100000 in
theorem PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  have h1 := PP_gt L
  have h2 : 4 < PP L := by omega
  exact_mod_cast h2

set_option maxRecDepth 100000 in
theorem PP_mono {L L' : ℕ} (hL : L ≠ 0) (hLL : L ≤ L') : PP L ≤ PP L' := by
  unfold PP
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 ^ L.log2 ≤ L := Nat.log2_self_le hL
  have h2 : L' < 2 ^ (L'.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ L.log2 < 2 ^ (L'.log2 + 1) := by omega
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

set_option maxRecDepth 100000 in
theorem one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

set_option maxRecDepth 100000 in
theorem mm_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') : mm L' ≤ mm L := by
  unfold mm
  apply mf_anti (PP_cast_gt hL)
  have h1 := PP_mono (by omega : L ≠ 0) hLL
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem mm_step {L x b : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hb : x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L := by
  have h1 : PP (x + 1) = 2 * 2 ^ b := by
    unfold PP
    rw [hb, Nat.log2_two_pow, pow_succ]
    ring
  have h2 : PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by norm_num)
    have h3 : 2 ^ L.log2 ≤ L := Nat.log2_self_le (by omega)
    have h4 : 2 ^ L.log2 < 2 ^ b := by omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
    omega
  have hy : ((2 ^ b : ℕ) : ℚ) = (x : ℚ) + 1 := by
    rw [← hb]
    norm_num
  have hx4 : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (le_trans hL hLx)
  have hy4 : (4 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by rw [hy]; linarith
  have e1 : hh x = ((2 ^ b : ℕ) : ℚ) / (((2 ^ b : ℕ) : ℚ) - 2) := by
    unfold hh
    rw [hy]
    congr 1
    ring
  have e2 : mm (x + 1) = mf (2 * ((2 ^ b : ℕ) : ℚ)) := by
    unfold mm
    rw [h1, Nat.cast_mul, Nat.cast_ofNat]
  rw [e1, e2]
  refine le_trans (mers_ineq hy4) ?_
  show mf _ ≤ mf (PP L)
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast h2

/- ## rho and the tail bound (L5) -/

set_option maxRecDepth 100000 in
theorem one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℚ) = ∏ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod (fun _ _ => zero_le_one) h

set_option maxRecDepth 100000 in
theorem rho_nonneg (s : Finset ℕ) : 0 ≤ rho s :=
  Finset.prod_nonneg (fun p _ => by positivity)

set_option maxRecDepth 100000 in
theorem rho_mono {s t : Finset ℕ} (h : s ⊆ t) : rho s ≤ rho t := by
  have h1 : 1 ≤ ∏ p ∈ t \ s, (1 + 1 / (p : ℚ)) :=
    one_le_prod _ _ (fun p _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have h0 := rho_nonneg s
  have h2 : (∏ p ∈ t \ s, (1 + 1 / (p : ℚ))) * rho s = rho t := Finset.prod_sdiff h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

set_option maxRecDepth 100000 in
theorem tail_base (h : Closed Q) {L : ℕ} (hL : 4 ≤ L) (he : Q.filter (L ≤ ·) = ∅) :
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  have hb : below Q L = Q := by
    ext y
    rw [mem_below]
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      by_contra hc
      have : y ∈ Q.filter (L ≤ ·) := Finset.mem_filter.2 ⟨hy, not_lt.1 hc⟩
      rw [he] at this
      simp at this
  rw [hb]
  have h1 := one_le_prod (roots Q L) (g L) (fun r _ => one_le_g hL r)
  have h2 := one_le_mm hL
  have h0 := rho_nonneg Q
  have h3 : rho Q * 1 ≤ rho Q * ∏ r ∈ roots Q L, g L r := mul_le_mul_of_nonneg_left h1 h0
  have h4 : rho Q * (∏ r ∈ roots Q L, g L r) * 1 ≤ rho Q * (∏ r ∈ roots Q L, g L r) * mm L :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (le_trans zero_le_one h1))
  linarith

set_option maxRecDepth 100000 in
theorem tail_key (h : Closed Q) {L x : ℕ} (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) ≤ (∏ r ∈ kids Q x, g L r) * mm L := by
  have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
  by_cases he : kids Q x = ∅
  · rw [he, Finset.prod_empty, one_mul, g_step_eq (show 2 ≤ x by omega)]
    obtain ⟨b, hb⟩ := succ_eq h hx
    rw [he, Finset.prod_empty, mul_one] at hb
    exact mm_step hL hLx hb
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hs' := mem_kids.1 hs
    have h2s : 2 * s - 1 ≤ x := by
      obtain ⟨t, ht⟩ := hs'.2
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨c, hc⟩ := h.odd hs'.1
      have ht2 : 2 ≤ t := by
        by_contra hcon
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl
        · omega
        · omega
      have h3 : s * 2 ≤ s * t := Nat.mul_le_mul_left s ht2
      omega
    have h1 := g_step hL hLx h2s
    have h2 : g L s ≤ ∏ r ∈ kids Q x, g L r := by
      rw [← Finset.mul_prod_erase _ _ hs]
      have h3 := one_le_prod ((kids Q x).erase s) (g L) (fun r _ => one_le_g hL r)
      have h4 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    have h5 := mm_anti hL (by omega : L ≤ x + 1)
    have h6 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
    calc (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)
        ≤ g L s * mm (x + 1) := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ g L s * mm L := mul_le_mul_of_nonneg_left h5 h6
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L :=
          mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one (one_le_mm hL))

set_option maxRecDepth 100000 in
theorem tail_bound (h : Closed Q) : ∀ (k L : ℕ), 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  intro k
  induction k with
  | zero =>
    intro L hL hc
    exact tail_base h hL (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
  | succ k ih =>
    intro L hL hc
    by_cases he : Q.filter (L ≤ ·) = ∅
    · exact tail_base h hL he
    · have hne : (Q.filter (L ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hxF := Finset.min'_mem _ hne
      set x := (Q.filter (L ≤ ·)).min' hne with hxdef
      have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
      have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := fun y hy hLy =>
        Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, hLy⟩)
      have hcard : (Q.filter (x + 1 ≤ ·)).card ≤ k := by
        have hss : Q.filter (x + 1 ≤ ·) ⊂ Q.filter (L ≤ ·) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, hxF, ?_⟩
            intro hmem
            have := (Finset.mem_filter.1 hmem).2
            omega
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, by omega⟩
        have := Finset.card_lt_card hss
        omega
      have IH := ih (x + 1) (by omega) hcard
      have hxnb : x ∉ below Q L := fun hm => by
        have := (mem_below.1 hm).2
        omega
      have hxnr : x ∉ roots Q L \ kids Q x := fun hm => by
        have := (mem_roots.1 (Finset.mem_sdiff.1 hm).1).1.2
        omega
      have hksub : kids Q x ⊆ roots Q L := fun q hq => kids_sub_roots h hx hLx hmin hq
      rw [below_succ h hx hLx hmin, roots_succ h hx hLx hmin, Finset.prod_insert hxnr] at IH
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        unfold rho
        rw [Finset.prod_insert hxnb]
      rw [hrho] at IH
      have hsplit : (∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)
          = ∏ r ∈ roots Q L, g L r := Finset.prod_sdiff hksub
      have hC0 : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r :=
        Finset.prod_nonneg (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
      have hCC : ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        Finset.prod_le_prod (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r _ => g_anti hL (by omega) r)
      have key := tail_key h hL hx hLx hmin
      have hA := rho_nonneg (below Q L)
      have hx0 : (0 : ℚ) ≤ 1 + 1 / (x : ℚ) := by positivity
      have hg0 : 0 ≤ g (x + 1) x := le_trans zero_le_one (one_le_g (by omega) x)
      have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) :=
        mul_nonneg (mul_nonneg hx0 hg0) hm0
      have hC0' : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r := le_trans hC0 hCC
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
              (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) * mm (x + 1) := IH
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
              ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g L r) *
              ((∏ r ∈ kids Q x, g L r) * mm L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCC hA) key hK0 (mul_nonneg hA hC0')
        _ = rho (below Q L) * ((∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)) *
              mm L := by ring
        _ = rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by rw [hsplit]

/- ## Link between the Mathlib-free checker and Mathlib -/

set_option maxRecDepth 100000 in
theorem lprod_eq (l : List ℕ) : lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lprod, ih]

set_option maxRecDepth 100000 in
theorem mem_subl_filter (p : ℕ → Bool) (l : List ℕ) : l.filter p ∈ subl l := by
  induction l with
  | nil => simp [subl]
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [subl, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩
    · simp only [subl, List.mem_append]
      exact Or.inl ih

set_option maxRecDepth 100000 in
theorem candLoop_sound {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono : 2 ^ b * D ≤ 2 ^ (B + 1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB : b = B + 1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb

/- ## Invariant and soundness -/

set_option maxRecDepth 100000 in
structure Inv (Q : Finset ℕ) (L : ℕ) (rts : List ℕ) (n d : ℕ) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p + 1)
  hd : d = ∏ p ∈ below Q L, p

set_option maxRecDepth 100000 in
theorem Inv.rho_eq (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) :
    rho (below Q L) = (n : ℚ) / d ∧ 0 < d := by
  have hpos : ∀ p ∈ below Q L, 0 < p := fun p hp => (h.prime (mem_below.1 hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
  · rw [i.hd]
    exact Finset.prod_pos hpos

set_option maxRecDepth 100000 in
theorem Inv.advance {L L' n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hLL : L ≤ L')
    (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) : Inv Q L' rts n d := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨hy, ?_⟩
      by_contra hc
      have := hno y hy (not_lt.1 hc)
      omega
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots Q L' = roots Q L := by
    unfold roots
    rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn, by rw [hb]; exact i.hd⟩

set_option maxRecDepth 100000 in
theorem Inv.take (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hx : L ∈ Q)
    (S : List ℕ) (b : ℕ) (hS0 : 2 ^ b * lprod S = L + 1) (hsub : ∀ s ∈ S, s ∈ rts) :
    Inv Q (L + 1) (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) := by
  have hS : 2 ^ b * S.prod = L + 1 := by rw [← lprod_eq]; exact hS0
  have hmin : ∀ y ∈ Q, L ≤ y → L ≤ y := fun _ _ hy => hy
  have hbs := below_succ h hx le_rfl hmin
  have hrs := roots_succ h hx le_rfl hmin
  have hnb : L ∉ below Q L := fun hm => by
    have := (mem_below.1 hm).2
    omega
  have hQ_of_rts : ∀ r, r ∈ rts → r ∈ Q := fun r hr => (mem_roots.1 ((i.mem r).1 hr)).1.1
  have hkS : ∀ r, r ∈ kids Q L ↔ r ∈ S := by
    intro r
    rw [mem_kids]
    constructor
    · rintro ⟨hrQ, hd⟩
      have hr := h.prime hrQ
      rw [← hS] at hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hrQ)
      · obtain ⟨a, haS, hra⟩ := (Prime.dvd_prod_iff hr.prime).1 h3
        have ha := h.prime (hQ_of_rts a (hsub a haS))
        have hra' : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 hra
        exact hra' ▸ haS
    · intro hrS
      refine ⟨hQ_of_rts r (hsub r hrS), ?_⟩
      rw [← hS]
      exact (List.dvd_prod hrS).trans (dvd_mul_left _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.concat_eq_append]
    apply List.Nodup.concat
    · intro hmem
      have h1 := (List.mem_filter.1 hmem).1
      have h2 := (mem_roots.1 ((i.mem L).1 h1)).1.2
      omega
    · exact i.nodup.filter _
  · intro r
    rw [hrs, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff,
      List.mem_filter, hkS r, ← i.mem r]
    simp <;> tauto
  · rw [hbs, Finset.prod_insert hnb, i.hn]
    ring
  · rw [hbs, Finset.prod_insert hnb, i.hd]
    ring

set_option maxRecDepth 100000 in
theorem list_g {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    (rts.map (g L)).prod = (TnOf rts L : ℚ) / (TdOf rts L : ℚ) := by
  unfold TnOf TdOf
  induction rts with
  | nil => simp [lprod]
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, lprod, Nat.cast_mul]
    rw [ih]
    have h1 : 1 ≤ max L (2 * r - 1) := le_trans (by omega) (le_max_left _ _)
    have h2 : g L r = ((max L (2 * r - 1) + 1 : ℕ) : ℚ) / ((max L (2 * r - 1) - 1 : ℕ) : ℚ) := by
      unfold g hh aa
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    rw [h2, div_mul_div_comm]

set_option maxRecDepth 100000 in
theorem TdOf_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) : 0 < TdOf rts L := by
  unfold TdOf
  rw [lprod_eq]
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  have h1 : 4 ≤ max L (2 * r - 1) := le_trans hL (le_max_left _ _)
  omega

set_option maxRecDepth 100000 in
theorem final_ineq {n d A B P4 P N : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hN : 0 < N)
    (h : n * (P * A) * N < (2 * N - 1) * d * (P4 * B)) :
    n / d * (A / B) * (P / P4) < 2 - 1 / N := by
  have e2 : (2 : ℚ) - 1 / N = (2 * N - 1) / N := by
    rw [eq_div_iff hN.ne', sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_lt_div_iff₀ (by positivity) hN]
  have e3 : n * A * P * N = n * (P * A) * N := by ring
  have e4 : (2 * N - 1) * (d * B * P4) = (2 * N - 1) * d * (P4 * B) := by ring
  rw [e3, e4]
  exact h

set_option maxRecDepth 100000 in
theorem check_sound : ∀ (c : Cert) (rts : List ℕ) (n d L : ℕ), check c rts n d L = true →
    ∀ Q : Finset ℕ, Closed Q → Inv Q L rts n d → Good Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast h1
    have h2q : (UN : ℚ) * d ≤ ((n : ℚ) - 2 * d) * UD := by
      have h3 := (Nat.cast_le (α := ℚ)).2 h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at h3
      push_cast at h3
      exact h3
    have hUD : (0 : ℚ) < (UD : ℚ) := by norm_num [UD]
    have hgt : 2 < (n : ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    have hge : (UN : ℚ) / UD ≤ (n : ℚ) / d - 2 := by
      have e : (n : ℚ) / d - 2 = ((n : ℚ) - 2 * d) / d := by
        rw [sub_div, mul_div_assoc, div_self hdq.ne', mul_one]
      rw [e, div_le_div_iff₀ hUD hdq]
      exact h2q
    have hconst : (UN : ℚ) / UD =
        3279440713572311808638054941250 / 10889035739830310474041831533497555295967 := by
      norm_num [UN, UD]
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · rw [hre] at hmono
      intro heq
      linarith
    · intro hlt
      rw [hre] at hmono
      linarith
    · intro _
      rw [hre] at hmono
      rw [← hconst]
      linarith
  | T =>
    intro rts n d L hc Q h i
    simp only [check, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hlt⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have tb := tail_bound h _ L hL le_rfl
    have hroots : roots Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL, hre] at tb
    have hP4 : 4 ≤ 2 ^ (Nat.log2 L + 1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hNN : 1 ≤ 2 * NN := by norm_num [NN]
    have hltq := (Nat.cast_lt (α := ℚ)).2 hlt
    push_cast [Nat.cast_sub hNN, Nat.cast_sub hP4] at hltq
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hB : (0 : ℚ) < (TdOf rts L : ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP : (0 : ℚ) < (2 : ℚ) ^ (Nat.log2 L + 1) - 4 := by
      have h5 : 4 < 2 ^ (Nat.log2 L + 1) := by
        have := PP_gt L
        unfold PP at this
        omega
      have h6 : (4 : ℚ) < ((2 ^ (Nat.log2 L + 1) : ℕ) : ℚ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    have hN : (0 : ℚ) < (NN : ℚ) := by norm_num [NN]
    have fin := final_ineq hdq hB hP hN hltq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    have hlt2 : rho Q < 2 - 1 / (NN : ℚ) := lt_of_le_of_lt tb fin
    have hNc : (NN : ℚ) = 17645000000 := by norm_num [NN]
    rw [hNc] at hlt2
    have hpos : (0 : ℚ) < 1 / 17645000000 := by norm_num
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      linarith
    · intro _
      linarith
    · intro hgt
      linarith
  | A L' ws t ih =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h
    apply i.advance hLL
    intro y hy hLy
    by_contra hcon
    have hyL' : y < L' := not_le.1 hcon
    have hne : (Q.filter (L ≤ ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
    have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
    have hmin : ∀ z ∈ Q, L ≤ z → x ≤ z := fun z hz hLz =>
      Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hLz⟩)
    have hxL' : x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := succ_eq h hx
    have hk : ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots h hx hLx hmin hq)
    have hslf : (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod : lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e : ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl : rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    have hppos : 0 < ∏ q ∈ kids Q x, q := by
      rcases Nat.eq_zero_or_pos (∏ q ∈ kids Q x, q) with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2 : 2 ^ b * (∏ q ∈ kids Q x, q) ≤ L' := by omega
    have hbr : b ≤ Nat.log2 (L' / ∏ q ∈ kids Q x, q) + 1 := by
      have h1 : 2 ^ b ≤ L' / ∏ q ∈ kids Q x, q := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have : 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 hcand _ hsl
    rw [hprod] at h1
    have hxe : 2 ^ b * (∏ q ∈ kids Q x, q) - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    have h3 : (ws.any fun f => decide (1 < f) && decide (f < x) && (x % f == 0)) = true := by
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h4 | h4
      · exfalso
        simp at h4
        omega
      · exact h4
    obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
    have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
    rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

set_option maxRecDepth 100000 in
theorem inv0 (h : Closed Q) : Inv Q 3 [] 1 1 := by
  have hb : below Q 3 = ∅ := by
    ext y
    constructor
    · intro hm
      have h0 := mem_below.1 hm
      have h1 := (h.prime h0.1).two_le
      have h2 := h.ne_two h0.1
      omega
    · intro hm
      simp at hm
  have hr : roots Q 3 = ∅ := by
    unfold roots
    rw [hb]
    simp
  exact ⟨List.nodup_nil, by intro r; rw [hr]; simp, by rw [hb]; simp, by rw [hb]; simp⟩

end ThmA

end
-- ===== from lean/ThmACert.lean =====
section

/- # The certificate (generated by gen_cert.py) and its kernel-checked verification -/


namespace ThmA

set_option maxRecDepth 1000000 in
def cert : Cert :=
  (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 19 [3] (.K [5] 2 .U (.A 28 [5] (.A 31 [] (.K [] 5 .U (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 13312 [3,53] .T))))) (.A 2528 [3,23] (.A 5056 [3,7] .T))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] .T) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] .T))))))))))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] .T))) (.A 832 [] (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T)))))))))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))))))) (.A 16 [3] (.A 19 [] (.K [5] 2 (.A 31 [3] (.K [] 5 (.A 37 [] (.K [19] 1 .U (.A 61 [5] (.K [31] 1 .U (.A 64 [3] (.A 127 [3] (.K [] 7 .U (.A 128 [] (.A 151 [2] (.K [19] 3 .U (.A 223 [2] (.K [7] 5 (.A 448 [3,5,13] (.A 607 [2,3,7] (.K [19] 5 (.A 991 [3] (.K [31] 5 .U (.A 1213 [3] (.K [607] 1 .U (.A 1216 [] (.A 1783 [] (.K [223] 3 .U (.A 2432 [3,23] (.A 3967 [3] (.K [31] 7 (.A 7933 [3,5] (.K [3967] 1 (.A 8191 [] (.K [] 13 .U (.A 15868 [3,5] (.A 19423 [3] (.K [607] 5 (.A 38848 [3,5,7,17] (.A 63463 [3] (.K [7933] 3 (.A 126928 [3,5] (.A 131071 [] (.K [] 17 .U (.A 155383 [] (.K [19423] 3 .U (.A 253856 [3] (.A 507712 [3,7,13] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194296 [3,7,11] (.A 8388592 [2,3,7,17] .T))) (.A 1048576 [3] (.A 2097152 [3,5,7] (.A 4194304 [3,5,11] .T))))) (.A 1015424 [3,5] (.A 2030848 [3,5] (.A 4061696 [3,7,11] .T)))))))))))) (.A 77696 [3] (.A 131071 [3,5] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5,89] (.A 4194271 [3,7] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 4194296 [3] (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388592 [3,7] .T))))))) (.A 2030848 [3,5,89] (.A 4061696 [3,7] (.A 4194271 [] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8123392 [] .T))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5,89] (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4194296 [3] (.A 8388592 [3,5,7,17] .T))))) (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,11] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))) (.A 621536 [3] (.A 1015423 [3] (.K [7933] 7 (.A 2030848 [3,5,13,89] (.A 4061696 [3,7] .T)) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] .T)))))))) (.A 262144 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3,5] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 2030848 [3,5] .T))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] .T) (.A 1048576 [3] (.A 2097152 [2,3,5,7] .T)))))) (.A 524288 [] (.A 1015423 [3,5] (.K [7933] 7 .T (.A 1048576 [3,13] .T))))))))) (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 621536 [3] .T)))) (.A 155392 [] (.A 310784 [3,5] (.A 524287 [3,13] (.K [] 19 .T (.A 621568 [5] .T))))))))))))) (.A 31736 [3,17] (.A 63463 [3,7] (.K [7933] 3 (.A 126928 [3,5] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] .T) (.A 253856 [2,3] .T)))) (.A 63472 [] (.A 126944 [3,5] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,5,11] .T) (.A 253888 [2,3,5] .T))))))))))))) (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3] (.K [8191] 1 (.A 19423 [3] (.K [607] 5 .U (.A 32764 [5,17,181] (.A 65528 [3,7] (.A 126943 [3,5] (.K [3967] 5 (.A 131071 [7] (.K [] 17 .U (.A 253888 [2,3,5] (.A 507776 [3,11,13] (.A 524287 [19] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,233] (.A 4194296 [2,3,5,7] .T)) (.A 1048576 [3] (.A 2097152 [3,5,7,13,233] (.A 4194304 [2,3,5] .T))))) (.A 1015552 [3,211] (.A 2031104 [3,5,13] .T)))))))) (.A 131056 [7] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] (.A 524287 [3,5,11,13,19] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,5,13] (.K [223,3967] 1 (.A 3538564 [3,5,7,13,233] (.A 4194271 [3] (.K [131071] 5 .T (.A 7077128 [3,29] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,29] .T) (.A 8124416 [3,5,7,17,29] .T)))) (.A 2097148 [3,5,233] (.A 4194271 [2,3,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))) (.A 1048576 [3] (.A 1769281 [5,13] (.K [223,3967] 1 (.A 3538564 [3,7,13,233] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] .T) (.A 2097152 [3,7,233] (.A 4194271 [2,3] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))))) (.A 524288 [] (.A 1048576 [2,3,13] (.A 1769281 [5,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,233] .T)))))))))) (.A 262112 [2,3] (.A 524224 [3,5,11,13,19] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,5,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,233] .T))))) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T)))))))))))))) (.A 16384 [3] (.A 19423 [] (.K [607] 5 (.A 38848 [3,5,7,17] (.A 77696 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 .U (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1048447 [3,211] (.K [8191] 7 .U (.A 1048573 [13] (.K [524287] 1 .U (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,37,47] (.K [126943] 7 (.A 16777183 [3,1531] (.K [524287] 5 .U (.A 32497408 [3,5,7] (.A 33554167 [3] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31] (.A 116916223 [2,3,5,23] (.K [223] 19 .U (.A 134216672 [3,2239] (.A 233803903 [3,7] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] (.A 935215616 [3,5,233] (.A 1073733343 [3] (.K [33554167] 5 (.A 2079833983 [3,5,47] (.K [16248703] 7 .U (.A 2147466688 [5] (.A 2147483647 [3] (.K [] 31 .U (.A 4294933376 [3] (.A 5091590143 [3,59] (.K [155383] 15 .U (.A 8589866752 [5,17] (.A 17179733504 [3,7] (.A 34359467008 [3,5,7] (.A 68718934016 [3,31] (.A 137437868032 [2,3,5,7,20897] (.A 274875736064 [3,7,223] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11,3697] .T) (.A 549751472128 [5,3697] (.A 1099502944256 [3,7,11] .T)))))))))))))))))) (.A 1870431232 [3,5,47] (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 .U (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,11,17] (.A 34359738368 [3,5,7,31] (.A 68719476736 [3,5,17,20897] (.A 137438953472 [2,3,5,7,223] (.A 274877906944 [3,5,7,13,79] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11] (.A 1915321573376 [3,5,7,47] (.A 3830643146752 [3,7,13367,1871621] (.A 4259499997183 [] (.K [2079833983] 11 (.A 8518999994368 [2,3,5,17] (.A 17037999988736 [3,5,7,11,431] (.A 34075999977472 [2,3,5,11,17,67] (.A 68151999954944 [3,7,13,61,67,103] (.A 136303999909888 [3,5,73523] (.A 166840907614207 [3,137,257,2351] (.K [155383,524287] 11 (.A 333681815228416 [3,5,19,23] (.A 667363630456832 [3,7,127] (.A 1334727260913664 [3,5,17,23] .T))) (.A 272607999819776 [3,5] (.A 281474439839743 [3,5] (.K [524287] 29 (.A 562948879679488 [2,3,5,7,19] (.A 1125897759358976 [3,7,17,19,23,127] .T)) (.A 545215999639552 [2,3,7,19] (.A 1090431999279104 [3,7,19,23,127,193] .T)))))))))))) (.A 7661286293504 [2,3,5,17] (.A 15322572587008 [3,5,7,11,431] (.A 30645145174016 [2,3,5,11,17,67] (.A 61290290348032 [3,7,13,61,67,103] .T))))))))) (.A 549755813888 [3,7] (.A 1099511627776 [3,5,7,11] (.A 2199023255552 [3,5,47,13367] (.A 4259499997183 [3,1392851] (.K [2079833983] 11 (.A 7661286293503 [2,3,5,17] (.K [233803903] 15 .T (.A 8518999994368 [5] .T))) (.A 4398046511104 [3,5,17] (.A 7661286293503 [2,3,5] (.K [233803903] 15 .T (.A 8796093022208 [3,431] .T)))))))))))))))))))) (.A 4159667968 [3,5] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,11,17] (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,20897] .T)))) (.A 8319335936 [3,5] (.A 16638671872 [3,7,11] (.A 33277343744 [3,5,7,17] .T)))))))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,17,20897] .T)))) (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,17] (.A 34359738368 [3,5,7,31] .T)))))) (.A 3740862464 [3] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] .T)) (.A 7481724928 [5] (.A 14963449856 [3,5,7] .T)))))))))))))) (.A 268433344 [3,5,7,13] (.A 536866688 [3,5,7,31,37] (.A 1073733343 [3,5,19,113,233] (.K [33554167] 5 (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] (.A 8589934592 [3,7,17,1447] .T)) (.A 4159667968 [5,7] (.A 8319335936 [2,3,59,33601] .T)))) (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,7,59,9241,33601] (.A 8589934592 [3,5,7,17,1447] .T)) (.A 2217626176 [7] (.A 4435252352 [2,3,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 .T (.A 8589934592 [3,5,7,17,1447] .T)))) (.A 4159667968 [3,5,13,107] (.A 5091590143 [2,3,59,19379,33601] (.K [155383] 15 .T (.A 8319335936 [3,5] .T)))))) (.A 2147466688 [3,5] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933376 [2,3,5,13,107,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 4159667968 [5,7] .T))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 2217626176 [7] (.A 4435252352 [2,3,5,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4159667968 [3,5,13,107] .T))) (.A 2147466752 [3] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933504 [2,3,5,13,107,33601] .T))))))))))))))))))) (.A 64994816 [2,3,5,31] (.A 116916223 [2,3,5,11,23] (.K [223] 19 (.A 233832448 [3,5,7,229,2239] (.A 467664896 [3,7,37] (.A 935329792 [3,5,7,17,233] .T))) (.A 129989632 [2239] (.A 233803903 [3,7,229] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] .T) (.A 259979264 [3,13] (.A 519958528 [3,5,7,31,37] .T))))))))))))) (.A 16777088 [3,1531] (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [3,5,23] (.K [223] 19 .U (.A 134216672 [3] (.A 233803903 [3,7,19,3041] (.K [223,8191] 7 (.A 259979263 [] (.K [126943] 11 .U (.A 467607808 [3,5,37] (.A 935215616 [3,5,233] (.A 1073733343 [5] (.K [33554167] 5 (.A 2147466688 [3,5,47] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,9241] (.K [155383] 15 (.A 10183180288 [3,5,7,17] (.A 20366360576 [3,5] .T)) (.A 8319336448 [5] (.A 16638672896 [3,5,7,17] .T)))) (.A 4294967296 [3,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7,17] (.A 20366360576 [3,5] .T)) (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5] .T))))))) (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3] (.K [155383] 15 (.A 10183180288 [5,7,17] .T) (.A 8319336448 [5] .T))) (.A 4294933376 [3] (.A 5091590143 [3] (.K [155383] 15 (.A 10183180288 [3,5,7,17] .T) (.A 8589866752 [3,5,17] .T))))))))) (.A 1870431232 [3,5,47] (.A 2147483647 [3,17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,5,9241] (.K [155383] 15 (.A 10183180288 [3,5,7] .T) (.A 8319336448 [5] .T))) (.A 4294967296 [3,5,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7] .T) (.A 8589934592 [3,5,7] .T)))))) (.A 3740862464 [3] (.A 4159668223 [] (.K [126943] 15 (.A 5091590143 [3,5] (.K [155383] 15 .T (.A 8319336448 [5] .T))) (.A 5091590143 [3,5] (.K [155383] 15 .T (.A 7481724928 [5] .T))))))))))))))) (.A 259979263 [3] (.K [126943] 11 (.A 519958528 [3,5,7,31,37] (.A 1039917056 [3,5,233] (.A 1073733343 [19] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17,4021] (.K [] 31 (.A 4294967296 [3,7,9241,33601] (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5,7] .T))) (.A 2217626176 [7] (.A 4435252352 [3,33601] (.A 8870504704 [3,5,7,17] .T))))) (.A 2147466688 [2,3,5,13,4021] (.A 2147483647 [17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 (.A 10183180288 [3,5,7,17] .T) (.A 8589934592 [3,5,7,17] .T)))) (.A 4294933376 [2,3,5,13,33601] (.A 5091590143 [3,19379] (.K [155383] 15 (.A 10183180288 [3,5,7,17] .T) (.A 8589866752 [3,5,7,17] .T))))))))) (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,17,4021] (.K [] 31 (.A 4294967296 [3,5,7,9241,33601] (.A 8589934592 [3,5,7] .T)) (.A 2217626176 [7] (.A 4435252352 [3,5,33601] (.A 8870504704 [3,5,7] .T))))) (.A 2079834112 [2,3,5,13,4021] (.A 2147483647 [3,17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 (.A 10183180288 [2,3,5,7] .T) (.A 8589934592 [2,3,5,7] .T)))) (.A 4159668224 [2,3,5,13] (.A 5091590143 [3,5,19379,33601] (.K [155383] 15 .T (.A 8319336448 [2,3,5,7] .T))))))))))))) (.A 268433344 [5,7] (.A 536866688 [3,5,31,37] (.A 1073733343 [2,3,5,7,19,233] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 2217626176 [7] (.A 4159668223 [3] (.K [126943] 15 .T (.A 4435252352 [3,33601] .T)))))) (.A 2147466688 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294933376 [3,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,5,9241,33601] .T))) (.A 2217626176 [7] .T))) (.A 2147466752 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294967296 [3,5,9241,33601] .T))) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294933504 [5,33601] .T))))))))))))))))))))) (.A 33554368 [5] (.A 67108736 [2,3,5,11,31,59] (.A 116916223 [3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,19,229] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] (.A 1039917056 [3,5,7,17,233] .T)) (.A 467664896 [3,7,37] (.A 935329792 [3,5,7,17,233] .T))))) (.A 134217472 [3,19,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,37] .T) (.A 467607808 [3,5,37] .T))) (.A 259979263 [3] (.K [126943] 11 (.A 519958528 [3,5,7,31,37] .T) (.A 268434944 [3,7] (.A 536869888 [3,5,7,31,37] .T))))))))))))) (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] .T) (.A 467664896 [3,5,7,37] .T)))) (.A 134216672 [3] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] (.K [126943] 11 .T (.A 268433344 [5,7] .T))))))))) (.A 33554176 [] (.A 67108352 [2,3,5,11,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,229] .T) (.A 134216704 [3,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] (.K [126943] 11 .T (.A 268433408 [3,7] .T)))))))))))))))))) (.A 4194304 [3,5] (.A 8388608 [3,5,17,47] (.A 16248703 [3,37] (.K [126943] 7 (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31] (.K [131071] 9 (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134216704 [3,31,2239] .T))) (.A 67108736 [3] (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134217472 [3,19,2239] .T))))))) (.A 32497408 [2,3,5,7] (.A 64994816 [2,3,5,31] .T)))) (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31,59] (.K [131071] 9 .T (.A 67108736 [3] .T)))) (.A 16777216 [3] (.A 33554432 [2,3,5,7,31] (.A 67108351 [2,3,5,11,59] (.K [131071] 9 .T (.A 67108864 [3,5] .T))))))))))))))))))) (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,13,89] (.K [1048447] 1 (.A 4193788 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [3,5,7] .T) (.A 16777088 [3,7] (.A 33554167 [2,3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T))))))) (.A 8387576 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [2,3,5,7,71] .T) (.A 16775152 [7] (.A 33550304 [2,3,5,7,71] .T)))))))) (.A 2096896 [] (.A 4193792 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16777088 [3] .T)))) (.A 8387584 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16775168 [3] .T)))))))))) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4972288 [3,5] (.A 9944576 [3,17,47] .T)))))))))))))) (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,11,13] (.K [262111] 1 (.A 524287 [3] (.K [] 19 (.A 1048573 [3,5,13,17,211] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194271 [3,5,7,11,41] (.K [131071] 5 .U (.A 4194296 [3] (.A 8388592 [2,3,7,17] (.A 8662657 [47] (.K [223,19423] 1 .U (.A 16248703 [3,5] (.K [126943] 7 (.A 32497408 [2,3,5,71,1447] (.A 64994816 [3,5,31,97,2693] (.A 67108351 [29] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31,2239] (.A 467664896 [3,17] (.A 536866807 [3,5] (.K [67108351] 3 (.A 636452863 [5,233] (.K [19423] 15 (.A 1272905728 [3,5,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [3,5] .T))))) (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 2545811456 [3] .T)))))))) (.A 1073733616 [3,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [5] .T))))) (.A 2147467232 [3] (.A 2147477503 [] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294934464 [3,5,37] .T))))))))))) (.A 636452863 [5,233] (.K [19423] 15 (.A 1272905728 [3,5,17,43] (.A 2079833983 [3] (.K [16248703] 7 .T (.A 2147477503 [3,7] (.K [1048573] 11 .T (.A 2147483647 [] (.K [] 31 .T (.A 2545811456 [3] .T)))))))) (.A 935329792 [17] (.A 1870659584 [3,43] .T)))))))) (.A 134216704 [3,31,2239] (.A 268433408 [2,3,5,7,13,17] (.A 536866807 [3,5,17] (.K [67108351] 3 (.A 554410111 [5,233] (.K [223,19423] 7 (.A 1108820224 [3,19,29,43] .T) (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,29,43] .T) (.A 1073733616 [3,13,29,43] .T))))) (.A 536866816 [] (.A 554410111 [5,233] (.K [223,19423] 7 (.A 1108820224 [3,19,43] .T) (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,43] .T) (.A 1073733632 [3,13,43] .T)))))))))))) (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,2239] (.A 467664896 [3,11,17] (.A 636452863 [3,5,233] (.K [19423] 15 .T (.A 935329792 [17] .T))))) (.A 129989632 [2239] (.A 259979264 [2,3,5,7,11,13] (.A 519958528 [3,5,11,17] .T))))))))) (.A 16777184 [3,71,1447] (.A 33554368 [2,3,5] (.A 67108351 [3,5,29,31,59,97,2693] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31] .T) (.A 134216704 [3,31] (.A 259979263 [2,3,5,7,13,3041] (.K [126943] 11 .T (.A 268433408 [3,17] .T)))))) (.A 67108736 [3] (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13] .T) (.A 134217472 [3,13] (.A 259979263 [2,3,5,7,11,3041] (.K [126943] 11 .T (.A 268434944 [3,11,17] .T)))))))))))))))))))) (.A 1048576 [3] (.A 2097152 [3,5,7] (.A 4194271 [3,5,11,41] (.K [131071] 5 (.A 8388544 [2,3,5,7,17] (.A 8662657 [3,47] (.K [223,19423] 1 (.A 16248703 [] (.K [126943] 7 (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 32497408 [5] .T))))) (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 17325316 [] (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650632 [3,31] .T)))))))))) (.A 16248703 [3,5] (.K [126943] 7 (.A 16777183 [3,1447] (.K [524287] 5 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 32497408 [3,5] .T))) (.A 16777088 [3,1447] (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554176 [] .T))))))))))) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47] (.A 8662657 [] (.K [223,19423] 1 (.A 16248703 [] (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 17325313 [3] (.K [8662657] 1 .T (.A 17325316 [] .T))))))) (.A 16248703 [3,5] (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 16777216 [3] .T))))))))))))))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5,13] (.A 4193776 [3,5,7,11,41] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [2,3,7,17] .T) (.A 8387552 [2,3,17] .T)))))))) (.A 524224 [] (.A 524287 [3] (.K [] 19 (.A 1048573 [3,5,13,211] (.K [524287] 1 (.A 2097148 [3,5,13] (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [2,3,7,17,137] (.A 8662657 [7,47] (.K [223,19423] 1 .T (.A 16248703 [3,5] (.K [126943] 7 .T (.A 16777088 [3] .T)))))) (.A 4194296 [3] (.A 8388592 [2,3,7,17,137] .T))))) (.A 1048576 [3] (.A 2097152 [3,5,7,13] (.A 4194271 [3,5,11] (.K [131071] 5 (.A 8388544 [2,3,5,7,17,137] .T) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47,137] .T)))))))) (.A 1048448 [3,5,211] (.A 2096896 [3,5,13] (.A 4193792 [3,5,7,11] .T)))))))) (.A 262144 [3,11] (.A 524287 [3,13] (.K [] 19 (.A 1048447 [3,5,211] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))))) (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2096896 [] (.A 4193792 [3,5,7,11] .T)))))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))) (.A 1048576 [3] (.A 2097152 [2,3,5,7] .T)))))) (.A 524288 [] (.A 1048447 [3,5,211] (.K [8191] 7 (.A 2096893 [3,5,13] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1048576 [3,13] (.A 2097152 [2,3,5,7] .T)))))))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [3,17,211] (.K [524287] 1 (.A 2097148 [3,5,89] (.A 4194296 [3,5,7,41] (.A 8388592 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16777184 [3,1447] .T)))))) (.A 1048576 [3] (.A 2097152 [3,5,7,89] (.A 4194304 [3,5,41] (.A 8388608 [3,5,17,47] .T)))))) (.A 1048444 [3,17,211] (.A 2096888 [3,5,89] (.A 4193776 [3,5,7,41] .T))))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,89] (.A 4194296 [3,5,7] (.A 8388592 [3,5,7,17,137] .T))) (.A 1048576 [3] (.A 2097152 [3,5,7,13,89] (.A 4194304 [3,5] .T))))) (.A 1048448 [3,211] (.A 2096896 [3,5,13,89] .T))))))) (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 (.A 1048447 [3,211] (.K [8191] 7 (.A 1048573 [] (.K [524287] 1 (.A 2096893 [3,5,89] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [5] (.A 4194296 [3,5,7] .T)))) (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))))) (.A 1048573 [] (.K [524287] 1 (.A 2097148 [2,3,5,89] .T) (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] .T)))))) (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1243072 [3,89] .T))))))))) (.A 253888 [3,5] (.A 262111 [] (.K [8191] 5 (.A 524221 [3,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,17,211] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 1048576 [3] (.A 2097152 [3,5,7] .T)))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5] .T)))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,211] (.K [524287] 1 (.A 2097148 [3,5,13] .T) (.A 1048576 [3] (.A 2097152 [3,5,7,13] .T)))) (.A 1048448 [3,5,211] .T)))))) (.A 507776 [3,13] (.A 524287 [3] (.K [] 19 (.A 1048447 [3,5,211] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 1015552 [3,5,211] .T))))))))))) (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,13,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] (.A 14154247 [3,7,47] (.K [1769281] 3 (.A 28308493 [3,7,1447] (.K [14154247] 1 .T (.A 28308496 [] .T))) (.A 16777088 [3,1447] (.A 33554167 [3,7] (.K [4194271] 3 .T (.A 33554176 [] .T))))))) (.A 7077128 [3,5] (.A 14154247 [3,7,47] (.K [1769281] 3 .T (.A 14154256 [] .T))))))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248823 [3,7,47] (.K [2031103] 3 (.A 32497648 [3,5,7,1447] .T) (.A 16777088 [3,1447] (.A 33554167 [3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T))))))) (.A 8124416 [3,5,17] (.A 16248823 [3,7,47] (.K [2031103] 3 .T (.A 16248832 [] .T))))))) (.A 2097148 [3,5] (.A 4194271 [3,7,41] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 (.A 14154256 [3,7,47,197] .T) (.A 8388544 [3,5,7,17] (.A 16777088 [3,7,47,1447] .T)))) (.A 4194296 [3] (.A 7077127 [3,5] (.K [223,3967] 3 (.A 14154256 [3,7,47,197] .T) (.A 8388592 [3,5,7,17] (.A 16777184 [3,47,71,1447] .T)))))))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248823 [3,47] (.K [2031103] 3 .T (.A 16777088 [3,1447] .T)))) (.A 8124416 [3,5,17] .T)))) (.A 2097152 [3,7] (.A 4194271 [3,41] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388544 [3,5,7,17] .T))) (.A 4194304 [3,5] (.A 7077127 [5] (.K [223,3967] 3 .T (.A 8388608 [3,5,17,47] .T)))))))))))))) (.A 1048444 [2,3,17] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2096888 [3] (.A 4193776 [3,7,41] .T))))))))) (.A 524224 [] (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,137] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,137] .T) (.A 8124416 [3,5,17] .T)))) (.A 2097148 [3,5,13] (.A 4194271 [3,7] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388544 [5,7,17,137] .T))) (.A 4194296 [3] (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388592 [3,5,7,17,137] .T))))))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 .T (.A 8124416 [3,5,17] .T)))) (.A 2097152 [3,7,13] (.A 4194271 [3] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))))) (.A 1048448 [2,3] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] .T) (.A 2096896 [13] (.A 4193792 [3,7] .T)))))))))))) (.A 310768 [3,5,11] (.A 524287 [3,5,13] (.K [] 19 (.A 1048447 [2,3] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7,13] .T) (.A 3538564 [3,5,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))))) (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 .T (.A 3538564 [3,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2096896 [] (.A 4193792 [3,7] .T)))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] .T) (.A 2031103 [2,5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))))) (.A 621536 [3] (.A 1048447 [2,3] (.K [8191] 7 (.A 1769281 [3,13,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))) (.A 1243072 [3,13,89] .T))))))))) (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,5,13,17] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,5,17] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096888 [3] .T)))))))) (.A 524224 [] (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,5,13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5,13] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,13] .T)))))))) (.A 1048448 [2,3,5] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096896 [13] .T))))))))))) (.A 262144 [3,11] (.A 524287 [3,5,13] (.K [] 19 (.A 1048447 [2,3,5] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2097148 [3,5] .T))))))) (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] .T))))) (.A 524288 [] (.A 1048447 [2,3,5] (.K [8191] 7 .T (.A 1048576 [3,13] .T))))))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,17] .T))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,13] .T))))) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T)))))) (.A 310768 [3,5] (.A 524287 [3,5,13] (.K [] 19 (.A 1048447 [2,3] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 621536 [3] .T)))))) (.A 155392 [] (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5,17] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048444 [2,3,5,17] .T))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048448 [2,3,5] .T)))))) (.A 310784 [3] (.A 524287 [3,5,13] (.K [] 19 .T (.A 621568 [5] .T))))))))))))))) (.A 32768 [3,5,7,17] (.A 65536 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 262111 [2,3,5] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 253888 [2,3,5] .T))) (.A 131071 [3] (.K [] 17 (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 131072 [] (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3] .T))))))))))))))) (.A 15872 [3] (.A 19423 [3] (.K [607] 5 (.A 38848 [5,7,17] (.A 77696 [3] .T)) (.A 31744 [5,17] (.A 63488 [3,7] .T)))))))))) (.A 4864 [3,5] (.A 8191 [2,3,5] (.K [] 13 (.A 16381 [3,5,59] (.K [8191] 1 (.A 19423 [2,3] (.K [607] 5 (.A 38848 [3,5,7,17,181] (.A 63487 [3,29] (.K [31] 11 .T (.A 77696 [3] .T)))) (.A 32764 [3,17,181] (.A 37633 [7] (.K [31,607] 1 .T (.A 63487 [3,29] (.K [31] 11 .T (.A 65528 [3] .T)))))))) (.A 16384 [3] (.A 19423 [2] (.K [607] 5 (.A 38848 [3,5,7,17] .T) (.A 32768 [3,7,17] .T)))))) (.A 9728 [3] (.A 19423 [2,3,5,59] (.K [607] 5 .T (.A 19456 [] .T))))))))))))))))) (.A 896 [3] (.A 991 [] (.K [31] 5 (.A 1783 [3] (.K [223] 3 (.A 3568 [5,7,11,23] (.A 7136 [3] (.A 7927 [] (.K [991] 3 (.A 8191 [] (.K [] 13 (.A 16381 [17,71,83] (.K [8191] 1 (.A 32764 [3,181] (.A 65528 [2,3,5,7,167] .T)) (.A 16384 [3] (.A 32768 [3,7] (.A 65536 [2,3,5,7,167] .T))))) (.A 15856 [17,71,83] (.A 31712 [3] .T)))) (.A 8191 [] (.K [] 13 (.A 16381 [3,17,71] (.K [8191] 1 (.A 32764 [2,3,19,181] (.A 37657 [2,7] (.K [19,991] 1 .T (.A 65528 [3,5,167] .T)))) (.A 16384 [3] (.A 32768 [2,3,7,19] .T)))) (.A 14272 [17,71] (.A 28544 [2,3] .T)))))))) (.A 1984 [7] (.A 3968 [3,11,23] (.A 7927 [2,3,5] (.K [991] 3 (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71,83] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15856 [3,37,71,83] .T))) (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15872 [3,37,71] .T)))))))))) (.A 1783 [3,11] (.K [223] 3 (.A 3568 [3,5,11,23] (.A 3967 [] (.K [31] 7 (.A 7933 [3] (.K [3967] 1 .T (.A 7936 [] .T))) (.A 7136 [3,7] .T)))) (.A 1792 [] (.A 3584 [3,11,23] (.A 3967 [] (.K [31] 7 (.A 7933 [2,3,5] (.K [3967] 1 .T (.A 7936 [] .T))) (.A 7168 [2,3,5,7] .T))))))))))))) (.A 256 [3,13] (.A 433 [3,5] (.K [7,31] 1 (.A 607 [7] (.K [19] 5 (.A 1213 [3,5] (.K [607] 1 (.A 2428 [3,5,23] (.A 3463 [] (.K [433] 3 (.A 6928 [3,5] .T) (.A 4856 [3] .T)))) (.A 1216 [] (.A 2432 [3,23] (.A 3463 [] (.K [433] 3 .T (.A 4864 [3,5] .T))))))) (.A 868 [5] (.A 1736 [3] .T)))) (.A 512 [3,7] (.A 607 [2,3] (.K [19] 5 (.A 991 [3,5] (.K [31] 5 (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,7,23] (.A 3583 [] (.K [7] 9 .T (.A 4856 [3] .T)))) (.A 1984 [3,7] (.A 3583 [3,23] (.K [7] 9 .T (.A 3968 [3] .T)))))) (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,23] .T) (.A 1216 [] (.A 2432 [3,5,23] .T)))))) (.A 991 [3,5] (.K [31] 5 (.A 1063 [3] (.K [7,19] 3 .T (.A 1984 [3,7] .T))) (.A 1024 [3] (.A 1063 [] (.K [7,19] 3 .T (.A 2048 [3,5,11,23] .T)))))))))))))))))))))))) (.A 37 [] (.K [19] 1 (.A 73 [3,5] (.K [37] 1 .U (.A 76 [] (.A 127 [3] (.K [] 7 (.A 223 [3] (.K [7] 5 .U (.A 256 [3,11] (.A 512 [2,3,5,7] (.A 1024 [2,3,5,11] (.A 1777 [3,7] (.K [7,127] 1 (.A 3556 [3,11,23] .T) (.A 2048 [3,23] (.A 3583 [3,19] (.K [7] 9 .T (.A 4096 [3,17] .T))))))))))) (.A 152 [3] (.A 223 [] (.K [7] 5 (.A 448 [3,5] (.A 896 [3,7] (.A 1783 [3,7] (.K [223] 3 .T (.A 1792 [] .T))))) (.A 304 [2,3,5] (.A 608 [3,7,11] .T)))))))))) (.A 40 [] (.A 80 [3,5] (.A 127 [3] (.K [] 7 (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 (.A 448 [3,5,7,11] (.A 896 [3,7] .T)) (.A 304 [3,7,11] (.A 608 [3,7] .T)))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] .T) (.A 256 [3,11] (.A 512 [3,5,7] .T)))))) (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 .T (.A 304 [3,7] .T))) (.A 160 [] (.A 223 [] (.K [7] 5 .T (.A 320 [3,5] .T)))))))))))))) (.A 31 [3] (.K [] 5 (.A 61 [2,3,5] (.K [31] 1 (.A 79 [3] (.K [5] 4 (.A 127 [3,11] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3,11] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] (.A 1783 [3,5] (.K [223] 3 (.A 2503 [3,23] (.K [313] 3 .T (.A 3568 [5] .T))) (.A 1952 [3] (.A 2503 [3,23] (.K [313] 3 .T (.A 3904 [3,5] .T))))))) (.A 628 [3,5,7] (.A 1256 [3,5] (.A 1783 [] (.K [223] 3 .T (.A 1951 [] (.K [61] 5 .T (.A 2503 [3,23] (.K [313] 3 .T (.A 2512 [] .T))))))))))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1952 [3] .T)))) (.A 896 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1792 [] .T))))))))) (.A 313 [3,11] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] (.A 1777 [3,5] (.K [7,127] 1 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 1 .T (.A 1256 [2,3,5] .T)))))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] (.A 853 [] (.K [7,61] 1 .T (.A 1264 [2,3,5] .T))))))))))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] (.K [61] 3 (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,7,13] .T) (.A 976 [3,7] .T))) (.A 631 [3,7] (.K [79] 3 .T (.A 896 [3] .T)))))) (.A 256 [3,11] (.A 487 [2,3] (.K [61] 3 (.A 631 [2,3,7] (.K [79] 3 .T (.A 976 [2,5,7] .T))) (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] .T) (.A 628 [5,7] .T))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] .T) (.A 896 [3,7] .T)))))) (.A 313 [3] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 .T (.A 628 [5,7] .T))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 .T (.A 632 [3,7] .T)))))))) (.A 160 [] (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 320 [3] .T)))))))) (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11] (.K [139] 1 (.A 487 [] (.K [61] 3 .T (.A 556 [3,7] .T))) (.A 280 [] (.A 487 [] (.K [61] 3 .T (.A 560 [3,7] .T)))))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 256 [3,11] (.A 487 [2,3,11] (.K [61] 3 .T (.A 512 [3,7] .T)))))))) (.A 139 [] (.K [5,7] 2 (.A 277 [3] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 248 [3] .T)))))))))) (.A 64 [3] (.A 79 [3] (.K [5] 4 (.A 127 [3] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,11,13] (.K [157] 1 (.A 628 [3,5,7] .T) (.A 448 [5] .T))) (.A 313 [3,11,13] (.K [157] 1 (.A 433 [] (.K [7,31] 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 1 .T (.A 632 [3,7] .T)))))))) (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] (.A 433 [3] (.K [7,31] 1 .T (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,13] (.K [157] 1 .T (.A 448 [5] .T))) (.A 313 [3,13] (.K [157] 1 .T (.A 316 [] .T))))) (.A 160 [] (.A 223 [2] (.K [7] 5 .T (.A 320 [3,13] .T)))))))) (.A 127 [3] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11,13] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [2,3] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))))) (.A 128 [] (.A 139 [] (.K [5,7] 2 .T (.A 223 [2,3] (.K [7] 5 .T (.A 256 [3,13] .T))))))))))))) (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))))))) (.A 12 [3] (.A 19 [3] (.K [5] 2 (.A 31 [] (.K [] 5 (.A 37 [] (.K [19] 1 (.A 61 [] (.K [31] 1 (.A 73 [3] (.K [37] 1 .T (.A 124 [11] .T))) (.A 73 [3] (.K [37] 1 .T (.A 76 [] .T))))) (.A 61 [] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 37 [] (.K [19] 1 .T (.A 40 [] .T))))) (.A 24 [] .T)))))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 512 [3,7] .T)))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

set_option maxRecDepth 1000000 in
theorem cert_ok : check cert [] 1 1 3 = true := by decide +kernel

end ThmA

end
-- ===== from lean/ThmAMain.lean =====
section

/- # Theorem A, machine-checked -/

namespace ThmA

theorem theoremA : TheoremA := fun Q h =>
  check_sound cert [] 1 1 3 cert_ok Q h (inv0 h)

end ThmA


end
-- ===== from lean/ThmAGrahamStatement.lean =====
section

/-

Unitary perfect numbers whose odd part is squarefree are exactly 6, 60 and 87360.
The definitions of `properUnitaryDivisors` and `IsUnitaryPerfect` are copied verbatim from
`FormalConjectures/ErdosProblems/1052.lean`.
-/

namespace ThmA

/- A proper unitary divisor of `n` is a divisor `d` of `n` such that `d` is coprime to `n/d`,
and `d < n`. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/- `n > 0` is unitary perfect if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

/- Graham's theorem: if `n = 2^a * m` is unitary perfect with `m` odd and squarefree,
then `n ∈ {6, 60, 87360}`. -/
def GrahamTheorem : Prop :=
  ∀ n a m : ℕ, IsUnitaryPerfect n → n = 2 ^ a * m → Odd m → Squarefree m →
    n = 6 ∨ n = 60 ∨ n = 87360

end ThmA

end
-- ===== from lean/ThmAGraham.lean =====
section

/-

`graham_of_theoremA : TheoremA → GrahamTheorem`.

Steps: (1) the unitary divisor sum of `2^a * m` (`m` odd squarefree) is `(2^a+1) * ∏ (p+1)`;
(2) Theorem A bounds `a ≤ 35`; (3) a kernel-checked closure chase settles each `a ≤ 35`.
-/


namespace ThmA

open Finset

/- ## The unitary divisor sum -/

set_option maxRecDepth 100000 in
def sigmaStar (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

set_option maxRecDepth 100000 in
theorem sigmaStar_of_perfect {n : ℕ} (h : IsUnitaryPerfect n) : sigmaStar n = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (properUnitaryDivisors n) := by
    ext d
    simp only [properUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      have hle := Nat.le_of_dvd hn hd
      have hpos := Nat.pos_of_dvd_of_pos hd hn
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨hpos, by omega⟩, hd, hc⟩
    · rintro (hdn | ⟨⟨_, _⟩, hd, hc⟩)
      · rw [hdn]
        refine ⟨⟨dvd_refl _, by omega⟩, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨hd, by omega⟩, hc⟩
  have hnot : n ∉ properUnitaryDivisors n := by
    simp [properUnitaryDivisors]
  unfold sigmaStar
  rw [hset, Finset.sum_insert hnot, hs]
  ring

set_option maxRecDepth 100000 in
theorem sigmaStar_mul {u v : ℕ} (huv : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v) :
    sigmaStar (u * v) = sigmaStar u * sigmaStar v := by
  unfold sigmaStar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => p.1 * p.2)
  · rintro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨⟨h1, _⟩, c1⟩, ⟨⟨h2, _⟩, c2⟩⟩ := hp
    refine ⟨⟨mul_dvd_mul h1 h2, by positivity⟩, ?_⟩
    rw [Nat.mul_div_mul_comm h1 h2]
    have c12 : Nat.Coprime d1 (v / d2) :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) huv)
    have c21 : Nat.Coprime d2 (u / d1) :=
      Nat.Coprime.coprime_dvd_left h2
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) huv.symm)
    exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨c1, c12⟩, Nat.coprime_mul_iff_right.2 ⟨c21, c2⟩⟩
  · rintro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq heq
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp hq
    obtain ⟨⟨⟨hd1, _⟩, _⟩, ⟨⟨hd2, _⟩, _⟩⟩ := hp
    obtain ⟨⟨⟨he1, _⟩, _⟩, ⟨⟨he2, _⟩, _⟩⟩ := hq
    have heq' : d1 * d2 = e1 * e2 := heq
    have cde : Nat.Coprime d1 e2 :=
      Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right he2 huv)
    have ced : Nat.Coprime e1 d2 :=
      Nat.Coprime.coprime_dvd_left he1 (Nat.Coprime.coprime_dvd_right hd2 huv)
    have h1 : d1 ∣ e1 := cde.dvd_of_dvd_mul_right (heq' ▸ dvd_mul_right d1 d2)
    have h2 : e1 ∣ d1 := ced.dvd_of_dvd_mul_right (heq'.symm ▸ dvd_mul_right e1 e2)
    have h3 : d1 = e1 := Nat.dvd_antisymm h1 h2
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 hu
    rw [h3] at heq' hd1pos
    have h4 : d2 = e2 := Nat.eq_of_mul_eq_mul_left hd1pos heq'
    rw [h3, h4]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd, _⟩, hc⟩ := hd
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).1 hd
    rw [Nat.mul_div_mul_comm h1 h2] at hc
    obtain ⟨ca, cb⟩ := Nat.coprime_mul_iff_left.1 hc
    refine ⟨(d1, d2), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨h1, hu.ne'⟩, (Nat.coprime_mul_iff_right.1 ca).1⟩,
      ⟨⟨h2, hv.ne'⟩, (Nat.coprime_mul_iff_right.1 cb).2⟩⟩
  · intro p _
    rfl

set_option maxRecDepth 100000 in
theorem sigmaStar_prime {p : ℕ} (hp : p.Prime) : sigmaStar p = p + 1 := by
  unfold sigmaStar
  rw [hp.divisors, Finset.filter_true_of_mem, Finset.sum_pair hp.one_lt.ne]
  · ring
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd
    · rw [hd]; exact Nat.coprime_one_left _
    · rw [hd, Nat.div_self hp.pos]; exact Nat.coprime_one_right _

set_option maxRecDepth 100000 in
theorem sigmaStar_two_pow {a : ℕ} (ha : 1 ≤ a) : sigmaStar (2 ^ a) = 2 ^ a + 1 := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hset : (2 ^ a).divisors.filter (fun d : ℕ => Nat.Coprime d (2 ^ a / d)) = {1, 2 ^ a} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      rw [hdi, Nat.pow_div hi (by norm_num)] at hc
      by_cases h0 : i = 0
      · left; rw [hdi, h0]; rfl
      · by_cases hia : i = a
        · right; rw [hdi, hia]
        · exfalso
          have hx : 2 ∣ 2 ^ i := dvd_pow_self 2 h0
          have hy : 2 ∣ 2 ^ (a - i) := dvd_pow_self 2 (by omega)
          have hg := Nat.dvd_gcd hx hy
          have hc' : Nat.gcd (2 ^ i) (2 ^ (a - i)) = 1 := hc
          rw [hc'] at hg
          omega
    · rintro (hd | hd)
      · rw [hd]
        exact ⟨⟨one_dvd _, by omega⟩, Nat.coprime_one_left _⟩
      · rw [hd]
        refine ⟨⟨dvd_refl _, by omega⟩, ?_⟩
        rw [Nat.div_self (by omega)]
        exact Nat.coprime_one_right _
  unfold sigmaStar
  rw [hset, Finset.sum_pair (by omega)]
  ring

set_option maxRecDepth 100000 in
theorem sigmaStar_one : sigmaStar 1 = 1 := by
  decide

set_option maxRecDepth 100000 in
theorem sigmaStar_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    sigmaStar (∏ p ∈ Q, p) = ∏ p ∈ Q, (p + 1) := by
  induction Q using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact sigmaStar_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hap := hQ a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hap (hs p hp)).2 (fun he => ha (he ▸ hp))
    rw [sigmaStar_mul hcop hap.pos (Finset.prod_pos (fun p hp => (hs p hp).pos)),
      sigmaStar_prime hap, ih hs]

/- ## rho as a quotient -/

set_option maxRecDepth 100000 in
theorem rho_eq_div (Q : Finset ℕ) (hpos : ∀ p ∈ Q, 0 < p) :
    rho Q = ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ Q, p : ℕ) : ℚ) := by
  push_cast
  unfold rho
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
  rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

/- ## The closure chase for a fixed exponent `a` -/

set_option maxRecDepth 100000 in
def rbound (q : ℕ) : ℕ := 2 ^ (Nat.log2 q / 2 + 1)

set_option maxRecDepth 100000 in
def isPrimeB (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range (rbound q)).all (fun d => decide (d < 2) || (q % d != 0))

set_option maxRecDepth 100000 in
theorem isPrimeB_sound {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hf2 := Nat.minFac_prime (by omega : q ≠ 1)
  have hfd := Nat.minFac_dvd q
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hlt : Nat.minFac q < rbound q := by
    unfold rbound
    by_contra hc
    have h1 : 2 ^ (Nat.log2 q / 2 + 1) ≤ Nat.minFac q := not_lt.1 hc
    have h2' : (2 ^ (Nat.log2 q / 2 + 1)) ^ 2 ≤ (Nat.minFac q) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : q < 2 ^ (Nat.log2 q + 1) := Nat.lt_log2_self
    have h4 : 2 ^ (Nat.log2 q + 1) ≤ (2 ^ (Nat.log2 q / 2 + 1)) ^ 2 := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    omega
  rcases hall _ hlt with h5 | h5
  · have := hf2.two_le
    omega
  · exact h5 (Nat.mod_eq_zero_of_dvd hfd)

set_option maxRecDepth 100000 in
def chase : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | acc, P, q :: rest =>
      isPrimeB q && (q != 2) && (acc % q == 0) && !P.contains q &&
      chase (acc * (q + 1)) (q :: P) rest

set_option maxRecDepth 100000 in
def entryOk (a : ℕ) (F : List ℕ) (k : Option ℕ) : Bool :=
  chase (2 ^ a + 1) [] F &&
  match k with
  | some q => isPrimeB q && (q != 2) &&
      (((2 ^ a + 1) * (F.map (· + 1)).prod) % (q * q) == 0)
  | none => ((2 ^ a + 1) * (F.map (· + 1)).prod == 2 ^ (a + 1) * F.prod)

section chase
variable {a : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
  (hE : (2 ^ a + 1) * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ Q, p)
include hQ hE

set_option maxRecDepth 100000 in
theorem g_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ (2 ^ a + 1) * ∏ p ∈ Q, (p + 1)) : q ∈ Q := by
  rw [hE] at hd
  rcases (Nat.Prime.dvd_mul hq).1 hd with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hQ r hr).1).1 hqr
    exact h4 ▸ hr

set_option maxRecDepth 100000 in
theorem g_not_sq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ (2 ^ a + 1) * ∏ p ∈ Q, (p + 1) := by
  rw [hE]
  intro hd
  have hc : Nat.Coprime (q ^ 2) (2 ^ (a + 1)) :=
    Nat.Coprime.pow 2 (a + 1) ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hQ p hp).1) (hc.dvd_of_dvd_mul_left hd)

omit hQ hE in
set_option maxRecDepth 100000 in
theorem list_prod_dvd (f : ℕ → ℕ) (P : List ℕ) (hP : P.Nodup) (hPQ : ∀ p ∈ P, p ∈ Q) :
    (P.map f).prod ∣ ∏ p ∈ Q, f p := by
  rw [← List.prod_toFinset f hP]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  exact hPQ p (List.mem_toFinset.1 hp)

set_option maxRecDepth 100000 in
theorem chase_sound : ∀ (F P : List ℕ) (acc : ℕ), chase acc P F = true → P.Nodup →
    (∀ p ∈ P, p ∈ Q) → acc = (2 ^ a + 1) * (P.map (· + 1)).prod →
    (F.reverse ++ P).Nodup ∧ ∀ p ∈ F.reverse ++ P, p ∈ Q := by
  intro F
  induction F with
  | nil =>
    intro P acc _ hP hPQ _
    simpa using ⟨hP, hPQ⟩
  | cons q rest ih =>
    intro P acc hc hP hPQ hacc
    simp only [chase, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hc
    obtain ⟨⟨⟨⟨hpr, hq2⟩, hmod⟩, hnotin⟩, hrec⟩ := hc
    have hq := isPrimeB_sound hpr
    have hqQ : q ∈ Q := by
      apply g_mem hQ hE hq hq2
      have h1 : q ∣ acc := Nat.dvd_of_mod_eq_zero hmod
      rw [hacc] at h1
      exact h1.trans (mul_dvd_mul_left _ (list_prod_dvd (· + 1) P hP hPQ))
    have hres := ih (q :: P) (acc * (q + 1)) hrec (List.nodup_cons.2 ⟨hnotin, hP⟩)
      (by
        intro p hp
        rcases List.mem_cons.1 hp with hp | hp
        · rw [hp]; exact hqQ
        · exact hPQ p hp)
      (by
        rw [hacc, List.map_cons, List.prod_cons]
        ring)
    simpa using hres

set_option maxRecDepth 100000 in
theorem entry_sound {F : List ℕ} {k : Option ℕ} (h : entryOk a F k = true) :
    k = none ∧ ∏ p ∈ Q, p = F.prod := by
  unfold entryOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hch, hk⟩ := h
  have hcs := chase_sound hQ hE F [] (2 ^ a + 1) hch List.nodup_nil (by simp) (by simp)
  rw [List.append_nil] at hcs
  have hFn : F.Nodup := List.nodup_reverse.1 hcs.1
  have hFQ : ∀ p ∈ F, p ∈ Q := fun p hp => hcs.2 p (List.mem_reverse.2 hp)
  cases k with
  | some q =>
    exfalso
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
    obtain ⟨⟨hpr, hq2⟩, hmod⟩ := hk
    have hq := isPrimeB_sound hpr
    apply g_not_sq hQ hE hq hq2
    rw [pow_two]
    exact (Nat.dvd_of_mod_eq_zero hmod).trans
      (mul_dvd_mul_left _ (list_prod_dvd (· + 1) F hFn hFQ))
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [beq_iff_eq] at hk
    have hsub : F.toFinset ⊆ Q := fun p hp => hFQ p (List.mem_toFinset.1 hp)
    have e1 : ∏ p ∈ F.toFinset, (p + 1) = (F.map (· + 1)).prod := List.prod_toFinset _ hFn
    have e0 : ∏ p ∈ F.toFinset, p = F.prod := by
      rw [List.prod_toFinset _ hFn]
      simp
    have s1 := Finset.prod_sdiff (f := fun p => p + 1) hsub
    have s0 := Finset.prod_sdiff (f := fun p => p) hsub
    have hpos0 : 0 < ∏ p ∈ F.toFinset, p :=
      Finset.prod_pos (fun p hp => (hQ p (hsub hp)).1.pos)
    have hG : ∏ p ∈ Q \ F.toFinset, (p + 1) = ∏ p ∈ Q \ F.toFinset, p := by
      have hE' := hE
      rw [← s1, ← s0] at hE'
      have hk' : (2 ^ a + 1) * ∏ p ∈ F.toFinset, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ F.toFinset, p := by
        rw [e1, e0]
        exact hk
      have h3 : 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, (p + 1)
          = 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, p := by
        calc 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, (p + 1)
            = (2 ^ a + 1) * (∏ p ∈ F.toFinset, (p + 1)) * ∏ p ∈ Q \ F.toFinset, (p + 1) := by
              rw [hk']
          _ = (2 ^ a + 1) * ((∏ p ∈ Q \ F.toFinset, (p + 1)) * ∏ p ∈ F.toFinset, (p + 1)) := by
              ring
          _ = 2 ^ (a + 1) * ((∏ p ∈ Q \ F.toFinset, p) * ∏ p ∈ F.toFinset, p) := hE'
          _ = 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, p := by
              ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hpos0) h3
    have hempty : Q \ F.toFinset = ∅ := by
      by_contra hne
      have hne' : (Q \ F.toFinset).Nonempty := Finset.nonempty_iff_ne_empty.2 hne
      have hlt : ∏ p ∈ Q \ F.toFinset, p < ∏ p ∈ Q \ F.toFinset, (p + 1) :=
        Finset.prod_lt_prod_of_nonempty
          (fun p hp => (hQ p (Finset.mem_sdiff.1 hp).1).1.pos) (fun p _ => Nat.lt_succ_self p) hne'
      omega
    have hQF : Q = F.toFinset :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hempty) hsub
    rw [← e0, ← hQF]

end chase

set_option maxRecDepth 100000 in
def gcert : List (ℕ × List ℕ × Option ℕ) :=
  [(1, [3], none),
   (2, [5, 3], none),
   (3, [], some 3),
   (4, [17], some 3),
   (5, [3, 11], some 3),
   (6, [5, 3, 13, 7], none),
   (7, [3, 43, 11], some 3),
   (8, [257, 3, 43, 11], some 3),
   (9, [], some 3),
   (10, [], some 5),
   (11, [3, 683], some 3),
   (12, [17], some 3),
   (13, [3, 2731, 683], some 3),
   (14, [5, 3, 29], some 3),
   (15, [], some 3),
   (16, [65537], some 3),
   (17, [3, 43691], some 3),
   (18, [5, 3, 13, 7, 37, 19], some 5),
   (19, [3, 174763, 43691], some 3),
   (20, [17], some 3),
   (21, [], some 3),
   (22, [5, 3, 397, 199], some 5),
   (23, [3, 2796203], some 3),
   (24, [97], some 7),
   (25, [3, 11], some 3),
   (26, [5, 3, 53], some 3),
   (27, [], some 3),
   (28, [17], some 3),
   (29, [3, 59], some 3),
   (30, [], some 5),
   (31, [3, 715827883, 59], some 3),
   (32, [641, 3, 107], some 3),
   (33, [], some 3),
   (34, [5, 3, 137], some 3),
   (35, [3, 11], some 3)]

set_option maxRecDepth 100000 in
def gsol (n : ℕ) : Bool := n == 6 || n == 60 || n == 87360

set_option maxRecDepth 100000 in
def gOk (a : ℕ) : Bool :=
  match gcert.lookup a with
  | some (F, k) => entryOk a F k && (k.isSome || gsol (2 ^ a * F.prod))
  | none => false

set_option maxRecDepth 100000 in
theorem gcert_ok : (List.range 36).all (fun a => a == 0 || gOk a) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem graham_finite {a : ℕ} (h1 : 1 ≤ a) (h35 : a ≤ 35) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (hE : (2 ^ a + 1) * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ Q, p) :
    2 ^ a * ∏ p ∈ Q, p = 6 ∨ 2 ^ a * ∏ p ∈ Q, p = 60 ∨ 2 ^ a * ∏ p ∈ Q, p = 87360 := by
  have hall := List.all_eq_true.1 gcert_ok a (List.mem_range.2 (by omega))
  have hok : gOk a = true := by
    rcases Bool.or_eq_true_iff.1 hall with h0 | h0
    · rw [beq_iff_eq] at h0
      omega
    · exact h0
  unfold gOk at hok
  cases hl : gcert.lookup a with
  | none =>
    rw [hl] at hok
    exact absurd hok (by simp)
  | some Fk =>
    obtain ⟨F, k⟩ := Fk
    rw [hl] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨he, hs⟩ := hok
    obtain ⟨hk, hprod⟩ := entry_sound hQ hE he
    rw [hk] at hs
    rw [hprod]
    simpa [gsol, or_assoc] using hs

/- ## Graham's theorem -/

set_option maxRecDepth 100000 in
theorem graham_of_theoremA (hA : TheoremA) : GrahamTheorem := by
  intro n a m hperf hn hodd hsq
  have hsig := sigmaStar_of_perfect hperf
  have hm : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hQ : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro h2
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [h2] at hd
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
  have hpos : ∀ p ∈ m.primeFactors, 0 < p := fun p hp => (hQ p hp).1.pos
  have hprodpos : 0 < ∏ p ∈ m.primeFactors, p := Finset.prod_pos hpos
  have hsm : sigmaStar m = ∏ p ∈ m.primeFactors, (p + 1) := by
    have := sigmaStar_prod m.primeFactors (fun p hp => (hQ p hp).1)
    rw [hm] at this
    exact this
  have hre := rho_eq_div m.primeFactors hpos
  have hDq : (0 : ℚ) < ((∏ p ∈ m.primeFactors, p : ℕ) : ℚ) := by exact_mod_cast hprodpos
  by_cases ha : a = 0
  · exfalso
    rw [ha, pow_zero, one_mul] at hn
    rw [hn, hsm] at hsig
    have hcl : Closed m.primeFactors := ⟨hQ, 1, by rw [hm, hsig]; norm_num⟩
    apply (hA _ hcl).1
    rw [hre, hsig, hm]
    have hmq : (m : ℚ) ≠ 0 := by
      rw [hm] at hDq
      exact hDq.ne'
    push_cast
    field_simp
  · have ha1 : 1 ≤ a := by omega
    have hcop : Nat.Coprime (2 ^ a) m := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left]
      exact hodd
    have hmpos : 0 < m := by
      rw [← hm]
      exact hprodpos
    have hE : (2 ^ a + 1) * ∏ p ∈ m.primeFactors, (p + 1)
        = 2 ^ (a + 1) * ∏ p ∈ m.primeFactors, p := by
      rw [hn, sigmaStar_mul hcop (by positivity) hmpos, sigmaStar_two_pow ha1, hsm] at hsig
      rw [hsig, hm]
      ring
    have hcl : Closed m.primeFactors := ⟨hQ, a + 1, Dvd.intro_left _ hE⟩
    have hEq : ((2 : ℚ) ^ a + 1) * ((∏ p ∈ m.primeFactors, (p + 1) : ℕ) : ℚ)
        = (2 : ℚ) ^ (a + 1) * ((∏ p ∈ m.primeFactors, p : ℕ) : ℚ) := by
      exact_mod_cast hE
    have hpa : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hrho : rho m.primeFactors = (2 : ℚ) ^ (a + 1) / ((2 : ℚ) ^ a + 1) := by
      rw [hre, div_eq_div_iff hDq.ne' (by positivity)]
      linarith
    have hlt : rho m.primeFactors < 2 := by
      rw [hrho, div_lt_iff₀ (by positivity), pow_succ]
      linarith
    have hgap := (hA _ hcl).2.1 hlt
    have hgap2 : (2 : ℚ) - rho m.primeFactors = 2 / ((2 : ℚ) ^ a + 1) := by
      rw [hrho, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), pow_succ]
      ring
    rw [hgap2, gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by positivity)] at hgap
    have ha35 : a ≤ 35 := by
      by_contra hcon
      have h36 : (2 : ℚ) ^ 36 ≤ (2 : ℚ) ^ a :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h36
      linarith
    rw [hn, ← hm]
    exact graham_finite ha1 ha35 hQ hE

end ThmA

end
-- ===== from lean/ThmAGrahamMain.lean =====
section

/- # Graham's theorem, machine-checked (via Theorem A) -/

namespace ThmA

theorem graham : GrahamTheorem := graham_of_theoremA theoremA

end ThmA


end
-- ===== bridge to the tree statement =====
-- Bridge: ThmA.IsUnitaryPerfect is a verbatim copy of Erdos1052.IsUnitaryPerfect, and
-- no odd prime square divides n exactly when the odd part n / 2^v_2(n) is squarefree.

theorem ThmA.upn_of_erdos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : ThmA.IsUnitaryPerfect n := by
  unfold Erdos1052.IsUnitaryPerfect Erdos1052.properUnitaryDivisors at hn
  unfold ThmA.IsUnitaryPerfect ThmA.properUnitaryDivisors
  exact hn

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49.H1 := by
  intro n hn hsq
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn.2
  have hdec : n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) :=
    (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hodd : Odd (n / 2 ^ n.factorization 2) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn0)
  have hsqf : Squarefree (n / 2 ^ n.factorization 2) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    by_cases hx2 : x = 2
    · subst hx2
      have h2 : 2 ∣ n / 2 ^ n.factorization 2 := (dvd_mul_right 2 2).trans hxx
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    · exact hsq x hx hx2 (by rw [sq]; exact hxx.trans (Nat.ordCompl_dvd n 2))
  exact ThmA.graham n _ _ (ThmA.upn_of_erdos hn) hdec hodd hsqf
