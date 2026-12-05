import OMAStatements.S_oeis_a293833

/-! Fit two successive primes in the window determined by a binary
square. The argument also covers the jumps in binary digit length. -/

namespace OMA.R_oeis_a293833_R1
open OMA.S_oeis_a293833

def H1 : Prop := ∀ n : ℕ, 16≤n → n<1024 →
  2 ≤ ((Finset.Ioo (b n) (b (n+1))).filter Nat.Prime).card

def H2 : Prop := ∀ i : ℕ,
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i+1)
  1000000 ≤ q → (2*(q-p))^2 ≤ p

lemma sieve (n : ℕ) : a n = ((Finset.Ioo (b n) (b (n+1))).filter Nat.Prime).card := by
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

lemma two_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h₁ : b n<p) (h₂ : p<q) (h₃ : q<b (n+1)) : 2 ≤ a n := by
  rw [sieve]
  apply Finset.one_lt_card.mpr
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h₁,h₂.trans h₃⟩,hp⟩,
    q,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h₁.trans h₂,h₃⟩,hq⟩,h₂.ne⟩

lemma tail (gap : H2) {n : ℕ} (hn : 1024≤n) : 2 ≤ a n := by
  let B := 2^n.size
  let x := b n
  have nb : n<B := Nat.lt_size_self n
  have ex : x=n*(B+1) := rfl
  have xB : x<B^2 := by
    have h := Nat.mul_le_mul_right (B+1) (show n+1 ≤ B by omega)
    nlinarith
  have scale : 1000000 ≤ x := by
    have h := Nat.mul_le_mul hn (show 1024 ≤ B+1 by omega)
    omega
  have width : x+B < b (n+1) := by
    have h : B ≤ 2^(n+1).size :=
      Nat.pow_le_pow_right (by decide) (Nat.size_le_size (Nat.le_succ n))
    change x+B < (n+1)*(2^(n+1).size+1)
    have h' := Nat.mul_le_mul_left (n+1) (Nat.add_le_add_right h 1)
    nlinarith
  let j := Nat.primeCounting x
  have hj : j ≠ 0 := fun e => by have := Nat.primeCounting_eq_zero_iff.mp e; omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hj
  change j=i+1 at hi
  let r := Nat.nth Nat.Prime i
  let p := Nat.nth Nat.Prime (i+1)
  let q := Nat.nth Nat.Prime (i+1+1)
  have hr : r ≤ x := Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count
    (show i < Nat.count Nat.Prime (x+1) from (show i<j by omega)))
  have hp : x<p := by
    have hh : x+1 ≤ Nat.nth Nat.Prime j := Nat.le_nth_count Nat.infinite_setOfPred_prime _
    rw [hi] at hh
    exact hh
  have hq : p<q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  have g₁ : (2*(p-r))^2 ≤ r := gap i (by change 1000000 ≤ p; omega)
  have g₂ : (2*(q-p))^2 ≤ p := gap (i+1) (by change 1000000 ≤ q; omega)
  have small₁ : 2*(p-r)<B := by
    by_contra! large
    have := Nat.pow_le_pow_left large 2
    omega
  have pB : p<(B+1)^2 := by nlinarith [show p≤x+B by omega]
  have small₂ : 2*(q-p)<B+1 := by
    by_contra! large
    have := Nat.pow_le_pow_left large 2
    omega
  exact two_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hp hq (by omega)

set_option maxRecDepth 8000 in
lemma first_block : ∀ n : Fin 16, 0<n.val →
    let c := ((Finset.Ioo (b n.val) (b (n.val+1))).filter Nat.Prime).card
    (if n.val=12 then c=1 else 2≤c) := by
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293833.main := by
  intro middle gap n hn
  by_cases small : n<16
  · have h : (if n=12 then a n=1 else 2≤a n) := by
      simpa only [sieve] using first_block ⟨n,small⟩ hn
    split at h <;> omega
  have h : 2 ≤ a n := by
    by_cases hn' : n<1024
    · rw [sieve]; exact middle n (by omega) hn'
    · exact tail gap (by omega)
  omega

end OMA.R_oeis_a293833_R1
