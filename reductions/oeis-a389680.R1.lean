import OMAStatements.S_oeis_a389680

/-!
The exceptional set in Erdős's least-prime-factor question (A389680, with shifts at least two)
splits into two sieve tails. On the scale h = 2^floor(sqrt(log₂ n)), count translates in
[n+2,n+h+1] whose least prime factor exceeds (h+1)^2 and (h+1)^4 respectively. A difference
already supplies a composite witness. Both tails have rapidly decaying relative size by the
prime-band second-moment argument in the companion. Finiteness of all failures remains open.
-/
namespace OMA.R_oeis_a389680_R1
open Filter Finset

/-- Only starts with an unusually low count above the lower sieve cutoff. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  let h := 2 ^ (Nat.log 2 n).sqrt
  let c := ((range h).filter (fun j => (h+1)^2 < (n+(j+2)).minFac)).card
  3*c*(Nat.log 2 (h+1)) ≤ h →
    ∃ i : ℕ, 1 < i ∧ ¬ (n+i).Prime ∧ i^2 < (n+i).minFac

/-- Only starts with an unusually high count above the upper sieve cutoff. The cap by n
ensures that every prime in the window passes both cutoffs for sufficiently large n. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  let h := 2 ^ (Nat.log 2 n).sqrt
  let c := ((range h).filter (fun j => min ((h+1)^4) n < (n+(j+2)).minFac)).card
  h < 3*c*(Nat.log 2 (h+1)) →
    ∃ i : ℕ, 1 < i ∧ ¬ (n+i).Prime ∧ i^2 < (n+i).minFac

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389680.main := by
  intro lower upper
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower.and upper)
  apply (Set.finite_range (f := fun i : Fin N => (i:ℕ))).subset
  intro n hn
  change 0 < n ∧ ¬ ∃ i : ℕ, 1 < i ∧ ¬ (n+i).Prime ∧ i^2 < (n+i).minFac at hn
  suffices n<N by exact ⟨⟨n,this⟩,rfl⟩
  by_contra! big
  obtain ⟨lo,hi⟩ := hN n big
  let h := 2 ^ (Nat.log 2 n).sqrt
  let A := (range h).filter (fun j => (h+1)^2 < (n+(j+2)).minFac)
  let B := (range h).filter (fun j => min ((h+1)^4) n < (n+(j+2)).minFac)
  have inc : A ⊆ B := by
    intro j hj
    obtain ⟨jr,jl⟩ := mem_filter.mp hj
    apply mem_filter.mpr
    refine ⟨jr,?_⟩
    by_contra! small
    have hz : (n+(j+2)).minFac ≤ n := small.trans (min_le_right _ _)
    have higher : (j+2)^2 < (n+(j+2)).minFac :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by have := mem_range.mp jr; omega) _) jl
    exact hn.2 ⟨j+2,by omega,fun pr => by rw [pr.minFac_eq] at hz; omega,higher⟩
  have formLo : 3*A.card*(Nat.log 2 (h+1)) > h := by
    by_contra! hl
    exact hn.2 (lo hl)
  apply hn.2
  apply hi
  change h < 3*B.card*(Nat.log 2 (h+1))
  exact formLo.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card inc)))

end OMA.R_oeis_a389680_R1
