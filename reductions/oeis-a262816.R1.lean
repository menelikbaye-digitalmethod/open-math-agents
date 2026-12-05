import OMAStatements.S_oeis_a262816

-- Reduction of A262816. Credit: @perturbedmuffin
namespace OMA.R_oeis_a262816_R1

/-- The coefficient for a square plus a nonzero generalized pentagonal number.
For N = 24r+1 all its divisors are prime to 6. The quadratic character of
discriminant -24 takes value +1 on residues 1,5,7,11 and -1 on 13,17,19,23.
The square indicators account for y = 0 and for the excluded z = 0.
A route to the identity is Proposition 2.1 of K. S. Williams,
Some arithmetic convolution identities, doi:10.1007/s11139-015-9745-1.
Of the two reduced forms of discriminant -24, only u²+6v² represents 1 modulo 3. -/
def H1 : Prop :=
  ∀ r : ℕ,
    let N := 24 * r + 1
    let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
    Set.ncard {yz : ℕ × ℤ | yz.2 ≠ 0 ∧
      (yz.1 : ℤ)^2 + yz.2 * (3 * yz.2 - 1) / 2 = (r : ℤ)} =
      (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)

/-- A lower bound involving only divisors and squares of the cube shifts of n.
This is the remaining global arithmetic conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (if n ∈ ({1, 4, 216} : Finset ℕ) then 1 else 2) ≤
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x => x ^ 3 ≤ n),
        let r := n - x ^ 3
        let N := 24 * r + 1
        let D := 2 * (N.divisors.filter (fun d => d % 24 < 12)).card - N.divisors.card
        (D + (if N.sqrt ^ 2 = N then 1 else 0)) / 2 - (if r.sqrt ^ 2 = r then 1 else 0)

/-- Bound the three coordinates to make the representation set finite. -/
lemma representations_finite (n : ℕ) :
    Set.Finite {v : ℕ × ℕ × ℤ | v.2.2 ≠ 0 ∧
      (v.1 : ℤ)^3 + (v.2.1 : ℤ)^2 + v.2.2 * (3 * v.2.2 - 1) / 2 = (n : ℤ)} := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hz, he⟩
  change z ≠ 0 at hz
  change (x : ℤ)^3 + (y : ℤ)^2 + z * (3 * z - 1) / 2 = (n : ℤ) at he
  change x ≤ n ∧ y ≤ n ∧ -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)
  have hx : (x : ℤ) ≤ (x : ℤ)^3 := by
    rcases x with _ | x
    · norm_num
    · exact le_self_pow₀ (by omega) (by decide)
  have hy : (y : ℤ) ≤ (y : ℤ)^2 := by
    rcases y with _ | y
    · norm_num
    · exact le_self_pow₀ (by omega) (by decide)
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have h := mul_nonneg_of_nonpos_of_nonpos hneg.le (show 3*z+1 ≤ 0 by omega)
    have hnum : -2*z ≤ z*(3*z-1) := by nlinarith only [h]
    omega
  · have h := mul_nonneg hpos.le (show 0 ≤ z-1 by omega)
    have hnum : 2*z ≤ z*(3*z-1) := by nlinarith only [h]
    omega

/-- Fix the cube coordinate and identify the remaining fiber with the binary representations. -/
lemma group_by_cube (n : ℕ) : OMA.S_oeis_a262816.a n =
    ∑ x ∈ (Finset.range (n+1)).filter (fun x => x^3 ≤ n),
      Set.ncard {yz : ℕ × ℤ | yz.2 ≠ 0 ∧
        (yz.1 : ℤ)^2 + yz.2*(3*yz.2-1)/2 = (↑(n-x^3) : ℤ)} := by
  classical
  let X := (Finset.range (n+1)).filter (fun x => x^3 ≤ n)
  let S := {v : ℕ × ℕ × ℤ | v.2.2 ≠ 0 ∧
    (v.1 : ℤ)^3 + (v.2.1 : ℤ)^2 + v.2.2 * (3 * v.2.2 - 1) / 2 = (n : ℤ)}
  have hS : S.Finite := representations_finite n
  let F := hS.toFinset
  have hX : ∀ v ∈ F, v.1 ∈ X := by
    rintro ⟨x,y,z⟩ hv
    obtain ⟨hz, he⟩ := hS.mem_toFinset.mp hv
    change z ≠ 0 at hz
    change (x : ℤ)^3 + (y : ℤ)^2 + z * (3*z-1) / 2 = (n : ℤ) at he
    have hprod : 0 ≤ z*(3*z-1) := by
      rcases lt_or_gt_of_ne hz with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
      · exact mul_nonneg h.le (by omega)
    have hc : x ^ 3 ≤ n := by
      have hsq := sq_nonneg (y : ℤ)
      have hcast : (x : ℤ)^3 ≤ (n : ℤ) := by omega
      exact_mod_cast hcast
    have hx : x ≤ x^3 := by
      cases x with
      | zero => simp
      | succ x => exact le_self_pow₀ (by omega) (by decide)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hc⟩
  change S.ncard = _
  rw [Set.ncard_eq_toFinset_card S hS]
  change F.card = ∑ x ∈ X, _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hX]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hc : x^3 ≤ n := (Finset.mem_filter.mp hx).2
  let B := {yz : ℕ × ℤ | yz.2 ≠ 0 ∧
    (yz.1 : ℤ)^2 + yz.2*(3*yz.2-1)/2 = (↑(n-x^3) : ℤ)}
  have hslice : (↑(F.filter (fun v => v.1 = x)) : Set (ℕ × ℕ × ℤ)) =
      Prod.mk x '' B := by
    ext v
    rcases v with ⟨u,y,z⟩
    simp only [Finset.mem_coe, Finset.mem_filter, F, Set.Finite.mem_toFinset,
      Set.mem_image]
    constructor
    · rintro ⟨⟨hz, he⟩, rfl⟩
      refine ⟨(y,z), ⟨hz, ?_⟩, rfl⟩
      change (u : ℤ)^3 + (y : ℤ)^2 + z*(3*z-1)/2 = (n : ℤ) at he
      change (y : ℤ)^2 + z*(3*z-1)/2 = (↑(n-u^3) : ℤ)
      rw [Nat.cast_sub hc, Nat.cast_pow]
      omega
    · rintro ⟨⟨y',z'⟩, ⟨hz,he⟩, h⟩
      cases h
      change (y : ℤ)^2 + z*(3*z-1)/2 = (↑(n-x^3) : ℤ) at he
      rw [Nat.cast_sub hc, Nat.cast_pow] at he
      exact ⟨⟨hz, by change (x : ℤ)^3 + (y : ℤ)^2 + z*(3*z-1)/2 = (n : ℤ); omega⟩, rfl⟩
  change (F.filter (fun v => v.1 = x)).card = B.ncard
  rw [← Set.ncard_coe_finset, hslice]
  exact Set.ncard_image_of_injective B (fun a b h => congrArg Prod.snd h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262816.main := by
  intro h1 h2 n hn
  have bound : (if n ∈ ({1, 4, 216} : Finset ℕ) then 1 else 2) ≤
      OMA.S_oeis_a262816.a n := by
    rw [group_by_cube]
    exact (h2 n hn).trans_eq (Finset.sum_congr rfl (fun x _ => (h1 (n - x ^ 3)).symm))
  by_cases hex : n ∈ ({1, 4, 216} : Finset ℕ)
  · rw [if_pos hex] at bound
    exact ⟨bound, fun _ => hex⟩
  · rw [if_neg hex] at bound
    exact ⟨by omega, by omega⟩

end OMA.R_oeis_a262816_R1
