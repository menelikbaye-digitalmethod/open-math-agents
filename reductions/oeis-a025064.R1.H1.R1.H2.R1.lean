import OMAReductions.R_oeis_a025064_R1_H1_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic

/-!
# Square factors and residue obstructions in the composite odd branch

The squareful cases have explicit representations. The remaining squarefree
cases must survive a signed-root test for every modulus through 43.
We separate products of two primes from products with more prime factors.
-/

namespace OMA.R_oeis_a025064_R1_H1_R1_H2_R1

open OMA.S_oeis_a025064

private theorem unordered {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn : n = a*b+b*c+a*c) :
    Representable n := by
  rcases lt_or_gt_of_ne hab with h | h <;>
    rcases lt_or_gt_of_ne hac with j | j <;> rcases lt_or_gt_of_ne hbc with k | k <;>
    first
    | exact ⟨a,b,c,ha,by omega,by omega,hn⟩
    | exact ⟨a,c,b,ha,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨b,a,c,hb,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨b,c,a,hb,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨c,a,b,hc,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨c,b,a,hc,by omega,by omega,by rw [hn]; ring⟩

private theorem factor {n a d : ℕ} (ha : 0 < a) (hle : 2*a < d)
    (hd : d ∣ n + a^2) (hsize : d*d < n + a^2) : Representable n := by
  obtain ⟨q,hq⟩ := hd
  have hlt : d < q := Nat.lt_of_mul_lt_mul_left (hq ▸ hsize)
  obtain ⟨b,rfl⟩ : ∃ b, d = a + b := ⟨d-a,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, q = a + c := ⟨q-a,by omega⟩
  refine ⟨a,b,c,ha,by omega,by omega,?_⟩
  rw [show (a+b)*(a+c) = a*b+b*c+a*c+a^2 by ring] at hq
  omega

private theorem residue {p d : ℕ} (hd : 1 < d) (hmid : 2 * (p % d) ≠ d)
    (hp : ¬ d ∣ p) :
    ∃ a : ℕ, 0 < a ∧ 2*a < d ∧ (a : ZMod d)^2 = (p : ZMod d)^2 := by
  let r := p % d
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hp (Nat.dvd_of_mod_eq_zero h)
  have hrd : r < d := Nat.mod_lt _ (by omega)
  have hcast : (r : ZMod d) = (p : ZMod d) := ZMod.natCast_mod p d
  by_cases h : 2*r < d
  · exact ⟨r,hr0,h,by rw [hcast]⟩
  · have hne : 2*r ≠ d := hmid
    let a := d-r
    have e : a+r = d := by dsimp [a]; omega
    have hsum : (a : ZMod d)+(r : ZMod d) = 0 := by
      rw [← Nat.cast_add, e, ZMod.natCast_self]
    refine ⟨a,by dsimp [a]; omega,by dsimp [a]; omega,?_⟩
    rw [← hcast]
    linear_combination ((a : ZMod d)-r)*hsum

private theorem odd_square_mod_four {p : ℕ} (ho : p%2=1) : p^2%4=1 := by
  rw [pow_two,Nat.mul_mod]
  rcases (show p%4=1 ∨ p%4=3 by omega) with h | h <;> simp [h]

/-- A prime square above the exceptional small values is representable. -/
private theorem square_rep {r : ℕ} (hp : r.Prime) (hn : 45 < r^2) :
    Representable (r^2) := by
  have hr : 6 < r := by
    by_contra h
    have := Nat.mul_self_le_mul_self (not_lt.mp h)
    rw [← pow_two, ← pow_two] at this
    omega
  have hr0 : r % 5 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h : 5 ∣ r) with h | h <;> omega
  have hlt := Nat.mod_lt r (by decide : 0 < 5)
  by_cases h : r%5=1 ∨ r%5=4
  · refine factor (a:=2) (d:=5) (by decide) (by decide) ?_ (by omega)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod]
    rcases h with e | e <;> norm_num [e]
  · refine factor (a:=1) (d:=5) (by decide) (by decide) ?_ (by omega)
    obtain e | e : r%5=2 ∨ r%5=3 := by omega
    all_goals apply Nat.dvd_of_mod_eq_zero
    all_goals rw [Nat.add_mod, Nat.pow_mod]
    all_goals norm_num [e]

/-- The square-factor case of the odd class 1 modulo 4. -/
theorem square_factor {r q : ℕ} (hp : r.Prime) (ho : r%2=1)
    (hq : q%4=1) (hn : 45 < r^2*q) : Representable (r^2*q) := by
  have hr3 : 3 ≤ r := by have := hp.two_le; omega
  by_cases one : q=1
  · subst q
    rw [mul_one] at hn ⊢
    exact square_rep hp hn
  by_cases large : r ≤ q
  · by_cases repeated : q=2*r-1
    · have hr5 : 5 ≤ r := by
        by_contra bad
        have eq : r=3 := by omega
        rw [repeated,eq] at hn
        norm_num at hn
      obtain ⟨t,rfl⟩ : ∃ t, r=t+2 := ⟨r-2,by omega⟩
      obtain rfl : q=2*t+3 := by omega
      refine ⟨3,2*(t+2),(t+2)*t,by decide,by omega,?_,by ring⟩
      have h := Nat.mul_le_mul_left (t+2) (show 3 ≤ t by omega)
      omega
    · obtain ⟨t,rfl⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
      obtain ⟨c,e⟩ : ∃ c, q=t+c := ⟨q-t,by omega⟩
      have hlt : t+1 < (t+1)*t := by
        have h := Nat.mul_le_mul_left (t+1) (show 2 ≤ t by omega)
        omega
      refine unordered (a:=t+1) (b:=(t+1)*t) (c:=c) (by omega) (by omega) (by omega)
        hlt.ne (by omega) ?_ ?_
      · intro hc
        have hq' : q+1=(t+1)^2 := by rw [e,← hc]; ring
        have hmod := odd_square_mod_four ho
        omega
      · rw [e]
        ring
  · let d := q+1
    have hd : 2 < d := by dsimp [d]; omega
    have hdp : d < r := by dsimp [d]; omega
    have hdiv : ¬ d ∣ r := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
    have hmid : 2*(r%d) ≠ d := by
      intro e
      have hrD : r%d ∣ d := ⟨2,by omega⟩
      have hrP : r%d ∣ r := by
        conv_rhs => rw [← Nat.div_add_mod r d]
        exact dvd_add (dvd_mul_of_dvd_left hrD _) dvd_rfl
      have hlt := Nat.mod_lt r (by omega : 0 < d)
      rcases (Nat.dvd_prime hp).mp hrP with h | h <;> omega
    obtain ⟨a,ha,ha2,hs⟩ := residue (d:=d) (by omega) hmid hdiv
    have hq0 : (q : ZMod d)+1 = 0 := by
      simpa only [d,Nat.cast_add,Nat.cast_one] using ZMod.natCast_self d
    have hdz : ((r^2*q+a^2 : ℕ) : ZMod d) = 0 := by
      push_cast
      rw [hs]
      linear_combination ((r : ZMod d)^2)*hq0
    have hsmall : d*d < r^2*q :=
      (Nat.mul_self_lt_mul_self hdp).trans_le
        (by rw [← pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
    exact factor ha ha2 ((ZMod.natCast_eq_zero_iff _ _).mp hdz) (by omega)

/-- Large nonrepresentable integers in class 1 modulo 4 are squarefree. -/
theorem squarefree_of_nonrepr {n : ℕ} (hn : 45 < n) (hm : n%4=1)
    (h : ¬ Representable n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  apply h
  obtain ⟨q,e⟩ := hd
  rw [← pow_two] at e
  have ho : p%2=1 := by
    rcases hp.eq_two_or_odd with eq | eq
    · rw [eq] at e
      omega
    · exact eq
  have hs := odd_square_mod_four ho
  have hq : q%4=1 := by
    rw [e,Nat.mul_mod,hs,one_mul,Nat.mod_mod] at hm
    exact hm
  rw [e]
  exact square_factor hp ho hq (e ▸ hn)

/-- A small modulus admitting a nonzero signed square root of `-n`
gives an explicit representation. -/
theorem excludes_small_roots {n d a : ℕ} (hn : 1848 < n)
    (hd : d ≤ 43) (ha : 0 < a) (ha2 : 2*a < d)
    (hdvd : d ∣ n+a^2) : Representable n :=
  factor ha ha2 hdvd (by nlinarith [Nat.mul_self_le_mul_self hd])

/-- The registered branch can be restricted to the squarefree composite
integers that survive all small-modulus tests. -/
theorem iff_sifted :
    OMA.R_oeis_a025064_R1_H1_R1.H2 ↔
      ∀ p : ℕ, p.Prime →
        let n := 2*p-1
        1848 < n → ¬ n.Prime → Squarefree n →
        (∀ d a : ℕ, d ≤ 43 → 0 < a → 2*a < d → ¬ d ∣ n+a^2) →
        Representable n := by
  constructor
  · intro h p hp n hn hc _ _
    exact h p hp hn hc
  · intro h p hp hn hc
    by_contra no
    have pOdd : p%2=1 := by
      rcases hp.eq_two_or_odd with e | e
      · rw [e] at hn
        omega
      · exact e
    apply no
    apply h p hp hn hc
    · exact squarefree_of_nonrepr (by omega) (by omega) no
    · intro d a hd ha ha2 hh
      exact no (excludes_small_roots hn hd ha ha2 hh)

/-- The sifted squarefree composite case with at most two prime factors. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    let n := 2*p-1
    1848 < n → ¬ n.Prime → Squarefree n →
    (∀ d a : ℕ, d ≤ 43 → 0 < a → 2*a < d → ¬ d ∣ n+a^2) →
    n.primeFactors.card ≤ 2 → Representable n

/-- The sifted squarefree composite case with at least three prime factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    let n := 2*p-1
    1848 < n → ¬ n.Prime → Squarefree n →
    (∀ d a : ℕ, d ≤ 43 → 0 < a → 2*a < d → ¬ d ∣ n+a^2) →
    2 < n.primeFactors.card → Representable n

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H1_R1.H2 := by
  intro two many
  apply iff_sifted.mpr
  intro p hp n hn hc hs htest
  by_cases few : n.primeFactors.card ≤ 2
  · exact two p hp hn hc hs htest few
  · exact many p hp hn hc hs htest (lt_of_not_ge few)

end OMA.R_oeis_a025064_R1_H1_R1_H2_R1
