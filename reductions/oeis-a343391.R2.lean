import OMAStatements.S_oeis_a343391
import Mathlib

/-!
# Reducing the two floor-square branches to a valuation sieve

For a positive residual t, an ordinary square sum for t is enough, even on
an axis. A positive two-square representation of 4t+1 also suffices, by
parity. The Fermat–Euler criterion then tests each candidate using the
valuations of primes congruent to 3 modulo 4. The possible spurious axes
on the lifted branch have 4t+1 square.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a343391_R2

open OMA.S_oeis_a343391

private theorem quartic_count_pos_iff (n : ℕ) : 0 < a n ↔
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2 + y^2/4 + z^4/6 = n := by
  rw [a, Finset.card_pos]
  constructor
  · rintro ⟨⟨x,y,z⟩, h⟩
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp h
    simp only [Finset.mem_product, Finset.mem_Icc] at hm
    exact ⟨x,y,z,hm.1.1,hm.2.1.1,hm.2.2.1,he⟩
  · rintro ⟨x,y,z,hx,hy,hz,he⟩
    refine ⟨⟨x,y,z⟩, Finset.mem_filter.mpr ⟨?_, he⟩⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hx,Nat.le_sqrt'.mpr (by omega)⟩,⟨hy,Nat.le_sqrt'.mpr (by omega)⟩,
      hz,Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr ?_)⟩
    rw [← pow_mul]
    change z ^ 4 ≤ 6 * n + 5
    omega

private theorem quartic_pos_of_binary_witness {n z t : ℕ} (hz : 0 < z) (hlt : z^4/6 < n)
    (ht : t = n - z^4/6) (hxy : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 + y^2/4 = t) :
    0 < a n := by
  obtain ⟨x,y,hx,hy,he⟩ := hxy
  exact (quartic_count_pos_iff n).mpr ⟨x,y,z,hx,hy,hz,by omega⟩

private theorem even_component_quarter {t a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hea : a % 2 = 0) (h : 4*t+1=a^2+b^2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 + y^2/4=t := by
  let x := a/2
  have hax : a=2*x := by dsimp [x]; omega
  refine ⟨x,b,by omega,hb,?_⟩
  rw [hax] at h
  have hfour : 4*t+1=4*x^2+b^2 := by nlinarith only [h]
  omega

private theorem quarter_square_sum_iff {t : ℕ} (ht : 0<t) :
    (∃ x y : ℕ, 0<x ∧ 0<y ∧ x^2 + y^2/4=t) ↔
      (∃ u v : ℕ, t=u^2+v^2) ∨ ∃ u v : ℕ, 0<u ∧ 0<v ∧ 4*t+1=u^2+v^2 := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    let b := y / 2
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · have hyb : y=2*b := by dsimp [b]; omega
      have hsq : y^2=4*b^2 := by rw [hyb]; ring
      exact Or.inl ⟨x,b,by simpa [hsq] using h.symm⟩
    · have hyb : y=2*b+1 := by dsimp [b]; omega
      have hsq : y^2=4*(b^2+b)+1 := by rw [hyb]; ring
      have hdiv : y^2/4=b^2+b := by omega
      refine Or.inr ⟨2*x,y,by omega,hy,?_⟩
      rw [hdiv] at h
      nlinarith only [h,hsq]
  · rintro (⟨u,v,h⟩ | ⟨u,v,hu,hv,h⟩)
    · rcases eq_or_ne u 0 with rfl | hu
      · refine ⟨v,1,?_,by decide,by simpa using h.symm⟩
        by_contra! hz
        have hv0 : v = 0 := by omega
        simp [hv0] at h
        omega
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨u,1,Nat.pos_of_ne_zero hu,by decide,by simpa using h.symm⟩
      · exact ⟨u,2*v,Nat.pos_of_ne_zero hu,by positivity,by simpa [mul_pow] using h.symm⟩
    · have hpar (a : ℕ) : a^2 % 2 = a % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rw [Nat.pow_mod,ha]
      have heither : u%2 = 0 ∨ v%2 = 0 := by
        have heq := congrArg (fun k : ℕ => k%2) h
        change (4*t+1)%2=(u^2+v^2)%2 at heq
        rw [Nat.add_mod (u^2),hpar,hpar] at heq
        omega
      rcases heither with hu'|hv'
      · exact even_component_quarter hu hv hu' h
      · exact even_component_quarter hv hu hv' (by simpa [Nat.add_comm] using h)

private theorem positive_square_components {t : ℕ} (hns : ¬ IsSquare t)
    (hs : ∃ u v : ℕ, t = u^2+v^2) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ t=u^2+v^2 := by
  obtain ⟨u,v,h⟩ := hs
  have hu : 0 < u := by
    by_contra! hz
    have he : u=0 := by omega
    exact hns ⟨v, by simpa [he,pow_two] using h⟩
  have hv : 0 < v := by
    by_contra! hz
    have he : v=0 := by omega
    exact hns ⟨u, by simpa [he,pow_two] using h⟩
  exact ⟨u,v,hu,hv,h⟩

private theorem shift_sieve_witness {S : Finset ℕ} {T : ℕ → ℕ} {b : ℕ}
    (hel : b < (S.filter (fun z ↦
      (∀ p ∈ (T z).primeFactors, p % 4 = 3 → Even (padicValNat p (T z))) ∨
      (∀ p ∈ (4*T z+1).primeFactors, p % 4 = 3 → Even (padicValNat p (4*T z+1))))).card)
    (hax : (S.filter (fun z ↦ IsSquare (4*T z+1))).card ≤ b) :
    ∃ z ∈ S, (∃ u v : ℕ, T z = u^2+v^2) ∨
      (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 4*T z+1 = u^2+v^2) := by
  classical
  obtain ⟨z,hz,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hax hel)
  obtain ⟨hzS,hgood⟩ := Finset.mem_filter.mp hz
  refine ⟨z, hzS, ?_⟩
  rcases hgood with h | h
  · exact Or.inl (Nat.eq_sq_add_sq_iff.mpr h)
  · have hsq : ¬ IsSquare (4*T z+1) := fun hsq ↦ hnot (Finset.mem_filter.mpr ⟨hzS,hsq⟩)
    exact Or.inr (positive_square_components hsq (Nat.eq_sq_add_sq_iff.mpr h))

private theorem even_witnesses {n : ℕ}
    (hn : n ∈ ({2,32,54,145,670,2142,2700} : Finset ℕ)) : 0 < a n := by
  apply (quartic_count_pos_iff n).mpr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,2,1,by decide⟩
  · exact ⟨4,8,1,by decide⟩
  · exact ⟨4,12,2,by decide⟩
  · exact ⟨1,24,1,by decide⟩
  · exact ⟨9,48,3,by decide⟩
  · exact ⟨23,80,3,by decide⟩
  · exact ⟨13,86,8,by decide⟩

/-- Finite certificate on the odd-y branch. Seven even-y witnesses are proved separately. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n < 1000000 →
  n ∉ ({2,32,54,145,670,2142,2700} : Finset ℕ) →
  ∃ z : ℕ, 0 < z ∧ z^4/6 < n ∧
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 4*(n-z^4/6)+1 = u^2+v^2

/-- More than the eighth-root budget of shifts meet one of the two norm criteria. -/
def H2 : Prop := ∀ n : ℕ, 1000000 ≤ n →
  let S := (Finset.Icc 1 (6*n+5).sqrt.sqrt).filter fun z ↦ z^4/6 < n
  let T := fun z : ℕ ↦ n - z^4/6
  n.sqrt.sqrt.sqrt < (S.filter fun z ↦
    (∀ p ∈ (T z).primeFactors, p % 4 = 3 → Even (padicValNat p (T z))) ∨
    (∀ p ∈ (4*T z+1).primeFactors, p % 4 = 3 → Even (padicValNat p (4*T z+1)))).card

/-- The square values among the lifted quartic shifts stay within the eighth-root budget. -/
def H3 : Prop := ∀ n : ℕ, 1000000 ≤ n →
  let S := (Finset.Icc 1 (6*n+5).sqrt.sqrt).filter fun z ↦ z^4/6 < n
  (S.filter fun z ↦ IsSquare (4*(n-z^4/6)+1)).card ≤ n.sqrt.sqrt.sqrt

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a343391.main := by
  intro hfinite hel hax n hn
  by_cases hsmall : n < 1000000
  · by_cases he : n ∈ ({2,32,54,145,670,2142,2700} : Finset ℕ)
    · exact even_witnesses he
    obtain ⟨z,hz,ht,hs⟩ := hfinite n hn hsmall he
    exact quartic_pos_of_binary_witness hz ht rfl ((quarter_square_sum_iff (by omega)).mpr (Or.inr hs))
  have hlarge : 1000000 ≤ n := by omega
  let S := (Finset.Icc 1 (6*n+5).sqrt.sqrt).filter fun z ↦ z^4/6 < n
  let T := fun z : ℕ ↦ n-z^4/6
  obtain ⟨z,hzS,hs⟩ := shift_sieve_witness (S := S) (T := T) (hel n hlarge) (hax n hlarge)
  obtain ⟨hzI,hlt⟩ := Finset.mem_filter.mp hzS
  exact quartic_pos_of_binary_witness (Finset.mem_Icc.mp hzI).1 hlt rfl
    ((quarter_square_sum_iff (by omega)).mpr hs)

end OMA.R_oeis_a343391_R2
