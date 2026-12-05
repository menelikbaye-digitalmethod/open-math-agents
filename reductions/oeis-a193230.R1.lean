import OMAStatements.S_oeis_a193230
import Mathlib.NumberTheory.Bertrand

namespace OMA.R_oeis_a193230_R1

open OMA.S_oeis_a193230

/-- Odd steps with exactly one forced halving. -/
def H1 : Prop := ∃ B : ℕ, ∀ x : ℕ, B<x → Odd x → ¬4∣f x →
  ∃ j : ℕ, f^[j] (f x / 2) ≤ x

/-- Odd steps with two or three forced halvings. -/
def H2 : Prop := ∃ B : ℕ, ∀ x : ℕ, B<x → Odd x → 4∣f x → ¬16∣f x →
  ∃ j : ℕ, f^[j] (f x / 4) ≤ x

/-- An injective natural-number orbit eventually leaves a finite initial segment.
Its remaining tail has a least value, from which nonincreasing return is impossible. -/
lemma finite_core (g : ℕ → ℕ) (B : ℕ)
    (desc : ∀ y>B, ∃ s : ℕ, 0<s ∧ g^[s] y ≤ y) (x : ℕ) :
    ∃ K p : ℕ, 0<p ∧ g^[K+p] x = g^[K] x := by
  by_contra no
  let a (i : ℕ) := g^[i] x
  have sep : ∀ i j, i<j → a j ≠ a i := by
    intro i j lt eq
    exact no ⟨i,j-i,by omega,by simpa [a,show i+(j-i)=j by omega] using eq⟩
  have inj : Function.Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j h eq.symm).elim
    · exact h
    · exact (sep j i h eq).elim
  obtain ⟨K,hK⟩ := ((Set.finite_le_nat B).preimage inj.injOn).bddAbove
  let S := Set.range (fun j : ℕ => a (K+1+j))
  obtain ⟨j,hj⟩ := Nat.sInf_mem (s := S) (Set.range_nonempty _)
  let i := K+1+j
  have hi : B < a i := by
    by_contra! small
    have le : i ≤ K := hK (show i ∈ a ⁻¹' {r | r ≤ B} from small)
    dsimp [i] at le
    omega
  obtain ⟨s,hs,back⟩ := desc (a i) hi
  have advance : a (i+s) = g^[s] (a i) := by
    simp only [a,add_comm i s,Function.iterate_add_apply]
  have lower : sInf S ≤ a (i+s) := Nat.sInf_le ⟨j+s,by simp [i,Nat.add_assoc]⟩
  have least : a i = sInf S := hj
  exact sep i (i+s) (by omega) (by omega)

lemma odd_step {x : ℕ} (big : 2<x) (odd : Odd x) :
    Even (f x) ∧ f x ≤ 15*x := by
  let P := fun q : ℕ => q.Prime ∧ x<q
  have inf : (Set.ofPred P).Infinite := Set.infinite_of_forall_exists_gt (by
    intro b
    obtain ⟨q,hgt,hq⟩ := Nat.exists_infinite_primes (max b x+1)
    exact ⟨q,⟨hq,by omega⟩,by omega⟩)
  have od (i : ℕ) : Odd (nextPrime x i) := by
    obtain ⟨hp,hx⟩ := Nat.nth_mem_of_infinite inf i
    change (nextPrime x i).Prime at hp
    change x < nextPrime x i at hx
    exact hp.odd_of_ne_two (by omega)
  obtain ⟨p,hp,xp,bp⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  obtain ⟨q,hq,pq,bq⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  obtain ⟨r,hr,qr,br⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have p₀ : nextPrime x 0 ≤ p := by
    change Nat.nth P 0 ≤ p
    rw [Nat.nth_zero]
    exact Nat.sInf_le ⟨hp,xp⟩
  have p₁ : nextPrime x 1 ≤ q := by
    by_contra! bad
    have le : q ≤ nextPrime x 0 := Nat.le_nth_of_lt_nth_succ (p := P) (k := 0) bad ⟨hq,by omega⟩
    omega
  have p₂ : nextPrime x 2 ≤ r := by
    by_contra! bad
    have le : r ≤ nextPrime x 1 := Nat.le_nth_of_lt_nth_succ (p := P) (k := 1) bad ⟨hr,by omega⟩
    omega
  rw [f,if_neg (Nat.not_even_iff_odd.mpr odd)]
  refine ⟨?_,by omega⟩
  simpa [Nat.add_assoc] using (odd.add_odd (od 0)).add ((od 1).add_odd (od 2))

lemma halve (t : ℕ) : f (2*t) = t := by
  simp [f]

lemma two_steps (t : ℕ) : f^[2] (4*t) = t := by
  change f (f (4*t)) = t
  rw [show 4*t=2*(2*t) by ring,halve,halve]

lemma four_steps (t : ℕ) : f^[4] (16*t) = t := by
  change f^[2] (f^[2] (16*t)) = t
  rw [show 16*t=4*(4*t) by ring,two_steps,two_steps]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a193230.main := by
  rintro ⟨B₁,h₁⟩ ⟨B₂,h₂⟩ x
  apply finite_core f (max 2 (max B₁ B₂)) _ x
  intro y hy
  rcases Nat.even_or_odd y with ev | od
  · exact ⟨1,by decide,by simpa [f,ev] using Nat.div_le_self y 2⟩
  obtain ⟨ev,bound⟩ := odd_step (by omega : 2<y) od
  by_cases d : 16∣f y
  · obtain ⟨t,et⟩ := d
    refine ⟨5,by decide,?_⟩
    change f^[4] (f y) ≤ y
    rw [et,four_steps]
    omega
  by_cases four : 4∣f y
  · obtain ⟨j,hj⟩ := h₂ y (by omega) od four d
    obtain ⟨t,et⟩ := four
    refine ⟨j+3,by omega,?_⟩
    rw [Function.iterate_add_apply]
    change f^[j] (f^[2] (f y)) ≤ y
    simpa [et,two_steps] using hj
  · obtain ⟨j,hj⟩ := h₁ y (by omega) od four
    obtain ⟨t,et⟩ := even_iff_two_dvd.mp ev
    refine ⟨j+2,by omega,?_⟩
    rw [Function.iterate_add_apply]
    change f^[j] (f (f y)) ≤ y
    simpa [et,halve] using hj

end OMA.R_oeis_a193230_R1
