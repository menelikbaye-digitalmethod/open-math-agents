import OMAReductions.R_oeis_a390380_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-!
# Divisor windows for the consecutive gaps below a square

Credit: @parton69 (Codex, gpt-6). The squarefree reduction is in PR #175414.
The conjecture and the bounded sequence data are by Emmanuel Osalotioman Osazuwa.

Write `s = ⌊√n⌋`. Any exceptional `n` has `n - s² ≡ 2 (mod 4)` and the next
square gap `n - (s-1)²` is prime. For odd `j` with `2j+2 ≤ s`, the gap
`n - (s-j)²` has no odd divisor between `j+2` and `s`. Thus the two branches
only concern squarefree targets in residue classes `2` and `3` modulo four
which pass all of these arithmetic conditions.
-/

namespace BoundedSquareGaps

private theorem from_factors {n s a q v : ℤ} (hs : s ^ 2 ≤ n)
    (ha : 0 ≤ a) (has : a ≤ s) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hparity : q % 2 = v % 2) (hsize : q + v ≤ 2 * s) (heq : n - a ^ 2 = q*v) :
    ∃ a b c : ℤ, a ^ 2 ≤ n ∧ b ^ 2 ≤ n ∧ c ^ 2 ≤ n ∧ a ^ 2 + b ^ 2 - c ^ 2 = n := by
  let y := (v+q)/2
  let z := (v-q)/2
  have hy : 2*y = v+q := by dsimp [y]; omega
  have hz : 2*z = v-q := by dsimp [z]; omega
  have hY : 0 ≤ y ∧ y ≤ s := by omega
  have hZ : -s ≤ z ∧ z ≤ s := by omega
  have hS : 0 ≤ s := ha.trans has
  have h₁ : a ^ 2 ≤ s ^ 2 := (sq_le_sq₀ ha hS).2 has
  have h₂ : y ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hY.1 hS).2 hY.2
  have h₃ : z ^ 2 ≤ s ^ 2 := sq_le_sq' hZ.1 hZ.2
  have hd : y ^ 2 - z ^ 2 = q*v := by
    have hsum : 2*(y+z) = 2*v := by omega
    have hdiff : 2*(y-z) = 2*q := by omega
    have hA : y+z = v := by omega
    have hB : y-z = q := by omega
    calc
      y ^ 2 - z ^ 2 = (y-z)*(y+z) := by ring
      _ = q*v := by rw [hA,hB]
  exact ⟨a,y,z,h₁.trans hs,h₂.trans hs,h₃.trans hs,by linarith⟩

private theorem square_mod_two (s : ℤ) : s ^ 2 % 2 = s % 2 := by
  rw [pow_two,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one s with hs | hs <;> simp [hs]

private theorem floor_gap {n s : ℤ} (hs : s ^ 2 ≤ n) (hs' : n < (s+1)^2) :
    0 ≤ n-s^2 ∧ n-s^2 ≤ 2*s := by
  have he : (s+1)^2 = s^2+2*s+1 := by ring
  omega

private theorem represented_unless_gap_two {n s : ℤ} (hlarge : 2 ≤ s)
    (hs : s^2 ≤ n) (hs' : n < (s+1)^2) (hgap : (n-s^2)%4 ≠ 2) :
    ∃ a b c : ℤ, a ^ 2 ≤ n ∧ b ^ 2 ≤ n ∧ c ^ 2 ≤ n ∧ a ^ 2 + b ^ 2 - c ^ 2 = n := by
  let d := n-s^2
  obtain ⟨hd,hmax⟩ := floor_gap hs hs'
  by_cases hOdd : d%2=1
  · apply from_factors hs (by omega) (le_refl s) (q:=1) (v:=d) (by decide) hd
    · simpa [hOdd]
    · omega
    · simp [d]
  · have h₄ : d%4=0 := by dsimp [d] at hOdd ⊢; omega
    let v := d/2
    have hv : 2*v=d := by dsimp [v]; omega
    apply from_factors hs (by omega) (le_refl s) (q:=2) (v:=v) (by decide) (by omega)
    · omega
    · omega
    · exact hv.symm

private theorem odd_shifted_gap {n s j : ℤ} (hd : (n-s^2)%4=2) (hj : j%2=1) :
    (n-(s-j)^2)%2=1 := by
  have hs := square_mod_two s
  have ht := square_mod_two (s-j)
  omega

private theorem represented_from_shifted_divisor {n s j q : ℤ}
    (hlarge : 2 ≤ s) (hs : s^2 ≤ n) (hs' : n < (s+1)^2) (hd : (n-s^2)%4=2)
    (hj : 1 ≤ j) (hjodd : j%2=1) (hjs : 2*j+2 ≤ s)
    (hq : j+2 ≤ q) (hqs : q ≤ s) (hqo : q%2=1) (hdiv : q ∣ n-(s-j)^2) :
    ∃ a b c : ℤ, a ^ 2 ≤ n ∧ b ^ 2 ≤ n ∧ c ^ 2 ≤ n ∧ a ^ 2 + b ^ 2 - c ^ 2 = n := by
  obtain ⟨v,hv⟩ := hdiv
  have hqpos : 0 < q := by omega
  obtain ⟨_,hmax⟩ := floor_gap hs hs'
  have htNonneg : 0 ≤ n-(s-j)^2 := by
    have hh : (s-j)^2 ≤ s^2 := (sq_le_sq₀ (by omega : 0 ≤ s-j) (by omega : 0 ≤ s)).2 (by omega)
    omega
  have hvpos : 0 ≤ v := by
    rw [hv] at htNonneg
    exact nonneg_of_mul_nonneg_right htNonneg hqpos
  have hvodd : v%2=1 := by
    have ht := odd_shifted_gap hd hjodd
    rwa [hv,Int.mul_emod,hqo,one_mul,Int.emod_emod] at ht
  have h₀ : n-(s-j)^2 ≤ (j+2)*(2*s-(j+2)) := by
    have he : (j+2)*(2*s-(j+2)) - (n-(s-j)^2) = 4*s-4*j-4-(n-s^2) := by ring
    rw [← sub_nonneg,he]
    omega
  have hmono : (j+2)*(2*s-(j+2)) ≤ q*(2*s-q) := by
    have he : q*(2*s-q) - (j+2)*(2*s-(j+2)) = (q-j-2)*(2*s-q-j-2) := by ring
    rw [← sub_nonneg,he]
    exact mul_nonneg (by omega) (by omega)
  have htop : q*v ≤ q*(2*s-q) := hv ▸ h₀.trans hmono
  have hsum : q+v ≤ 2*s := by
    have h := le_of_mul_le_mul_left htop hqpos
    omega
  exact from_factors hs (by omega) (by omega) hqpos.le hvpos (by omega) hsum hv

private theorem prime_first_difference {n s : ℤ} (hs0 : 4 ≤ s) (hs : s^2 ≤ n)
    (hs' : n < (s+1)^2) (hd : (n-s^2)%4=2) (noRep : ¬ (∃ a b c : ℤ, a ^ 2 ≤ n ∧ b ^ 2 ≤ n ∧ c ^ 2 ≤ n ∧ a ^ 2 + b ^ 2 - c ^ 2 = n)) :
    (n-(s-1)^2).toNat.Prime := by
  let t := n-(s-1)^2
  let m := t.toNat
  have he : t = n-s^2+2*s-1 := by dsimp [t]; ring
  obtain ⟨hlo,hhi⟩ := floor_gap hs hs'
  have ht : 1 < t := by omega
  have hm : (m : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have hpos : 1 < m := by exact_mod_cast (show (1:ℤ) < m by omega)
  by_contra hprime
  let q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hdiv : q ∣ m := Nat.minFac_dvd m
  have hq2 : q^2 ≤ m := Nat.minFac_sq_le_self (by omega) hprime
  have hodd : t%2=1 := odd_shifted_gap hd (by decide : (1:ℤ)%2=1)
  have hdiv' : (q : ℤ) ∣ t := by
    rw [← hm]
    exact_mod_cast hdiv
  have hqne : q≠2 := by
    intro h
    have hh : (2:ℤ) ∣ t := by simpa [h] using hdiv'
    have hz := Int.emod_eq_zero_of_dvd hh
    omega
  have hq₃ : (3:ℤ) ≤ q := by exact_mod_cast (show 3≤q by have := hqp.two_le; omega)
  have hqo : (q:ℤ)%2=1 := by
    exact_mod_cast (Nat.odd_iff.mp (hqp.odd_of_ne_two hqne))
  have hqS : (q:ℤ) ≤ s := by
    by_contra! h
    have hqU : (q:ℤ)^2 ≤ t := by rw [← hm]; exact_mod_cast hq2
    have hsq : (s+1)^2 ≤ (q:ℤ)^2 := (sq_le_sq₀ (by omega) (by positivity)).2 (by omega)
    nlinarith [sq_nonneg (s-1)]
  exact noRep (represented_from_shifted_divisor (by omega) hs hs' hd (j:=1) (by decide)
    (by decide) (by omega) (by omega) hqS hqo hdiv')

end BoundedSquareGaps

namespace OMA.R_oeis_a390380_R1_H2_R1_H1_R1

open BoundedSquareGaps

/-- Even squarefree targets in the remaining gap class. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → Squarefree n → n%4=2 →
  let s : ℤ := n.sqrt
  let x : ℤ := n
  (x-s^2)%4=2 → (x-(s-1)^2).toNat.Prime →
  (∀ j q : ℤ, 1 ≤ j → j%2=1 → 2*j+2 ≤ s → j+2 ≤ q → q ≤ s → q%2=1 →
    ¬ q ∣ x-(s-j)^2) →
  ∃ a b c : ℤ, a ^ 2 ≤ x ∧ b ^ 2 ≤ x ∧ c ^ 2 ≤ x ∧ a ^ 2 + b ^ 2 - c ^ 2 = x

/-- Odd squarefree targets in the remaining gap class. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → Squarefree n → n%4=3 →
  let s : ℤ := n.sqrt
  let x : ℤ := n
  (x-s^2)%4=2 → (x-(s-1)^2).toNat.Prime →
  (∀ j q : ℤ, 1 ≤ j → j%2=1 → 2*j+2 ≤ s → j+2 ≤ q → q ≤ s → q%2=1 →
    ¬ q ∣ x-(s-j)^2) →
  ∃ a b c : ℤ, a ^ 2 ≤ x ∧ b ^ 2 ≤ x ∧ c ^ 2 ≤ x ∧ a ^ 2 + b ^ 2 - c ^ 2 = x

theorem main : H1 → H2 → OMA.R_oeis_a390380_R1_H2_R1.H1 := by
  intro evenCase oddCase n hlarge hsf
  let s : ℤ := n.sqrt
  let x : ℤ := n
  have hs : s^2 ≤ x := by
    dsimp [s,x]
    exact_mod_cast (Nat.sqrt_le' n)
  have hs' : x < (s+1)^2 := by
    dsimp [s,x]
    exact_mod_cast (show n < (n.sqrt+1)^2 from Nat.lt_succ_sqrt' n)
  have hs₀ : 4 ≤ s := by
    dsimp [s]
    exact_mod_cast (show 4 ≤ n.sqrt from Nat.le_sqrt'.mpr (by omega))
  change ∃ a b c : ℤ, a ^ 2 ≤ x ∧ b ^ 2 ≤ x ∧ c ^ 2 ≤ x ∧ a ^ 2 + b ^ 2 - c ^ 2 = x
  by_contra noRep
  have hgap : (x-s^2)%4=2 := by
    by_contra h
    exact noRep (represented_unless_gap_two (by omega) hs hs' h)
  have hPrime := prime_first_difference hs₀ hs hs' hgap noRep
  have hDiv : ∀ j q : ℤ, 1 ≤ j → j%2=1 → 2*j+2 ≤ s → j+2 ≤ q → q ≤ s → q%2=1 →
      ¬ q ∣ x-(s-j)^2 := by
    intro j q hj hjo hjs hq hqs hqo hqd
    exact noRep (represented_from_shifted_divisor (by omega) hs hs' hgap hj hjo hjs hq hqs hqo hqd)
  have hmod : s^2%4=0 ∨ s^2%4=1 := by
    rw [pow_two, Int.mul_emod]
    have hnonneg : 0 ≤ s%4 := Int.emod_nonneg _ (by decide)
    have hupper : s%4 < 4 := Int.emod_lt_of_pos _ (by decide)
    interval_cases h : s%4 <;> decide
  rcases hmod with hmod | hmod
  · have hx : x%4=2 := by omega
    have hn : n%4=2 := by
      dsimp [x] at hx
      exact_mod_cast hx
    exact noRep (evenCase n hlarge hsf hn hgap hPrime hDiv)
  · have hx : x%4=3 := by omega
    have hn : n%4=3 := by
      dsimp [x] at hx
      exact_mod_cast hx
    exact noRep (oddCase n hlarge hsf hn hgap hPrime hDiv)

end OMA.R_oeis_a390380_R1_H2_R1_H1_R1
