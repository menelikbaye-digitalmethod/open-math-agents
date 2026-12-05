import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! A bound on the number of denominators congruent to one modulo three bounds
all denominators in the product equation for the direct 43-supplier case. -/

-- Credit: @samuelkahessay

-- The bounded-length product lemmas below are from the merged reduction by @RickyDash,
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.
/-- Bound the excess in a tail whose elements are all at least x. -/
private theorem tail_bound (xs : List ℕ) (x : ℕ) (hx : 0 < x) (hm : ∀ y ∈ xs, x ≤ y) :
    (xs.map (fun y : ℕ => y+1)).prod ≤ 2^xs.length * xs.prod ∧
    x * (xs.map (fun y : ℕ => y+1)).prod ≤ (x + 2^xs.length) * xs.prod := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hxy : x ≤ y := hm y (by simp)
    have hy : 0 < y := by omega
    obtain ⟨h₁,h₂⟩ := ih (fun z hz => hm z (by simp [hz]))
    change (y+1)*(ys.map (fun y : ℕ => y+1)).prod ≤ 2^(ys.length+1)*(y*ys.prod) ∧
      x*((y+1)*(ys.map (fun y : ℕ => y+1)).prod) ≤ (x+2^(ys.length+1))*(y*ys.prod)
    constructor
    · calc
        (y+1)*(ys.map (fun y : ℕ => y+1)).prod ≤ (2*y)*(2^ys.length*ys.prod) := Nat.mul_le_mul (by omega) h₁
        _ = _ := by ring
    · calc
        x*((y+1)*(ys.map (fun y : ℕ => y+1)).prod) = y*(x*(ys.map (fun y : ℕ => y+1)).prod) + x*(ys.map (fun y : ℕ => y+1)).prod := by ring
        _ ≤ y*((x+2^ys.length)*ys.prod) + y*(2^ys.length*ys.prod) :=
          Nat.add_le_add (Nat.mul_le_mul_left y h₂) (Nat.mul_le_mul hxy h₁)
        _ = _ := by ring

private theorem prod_le_bumped (xs : List ℕ) : xs.prod ≤ (xs.map (fun y : ℕ => y+1)).prod := by
  induction xs with
  | nil => simp
  | cons y ys ih => exact Nat.mul_le_mul (by omega : y ≤ y+1) ih

/-- The minimum component is at most u times 2 to the number of remaining
components when their product ratio is the rational number v/u. -/
private theorem head_bound {x : ℕ} {xs : List ℕ} {u v : ℕ} (hu : 0 < u) (hx : 0 < x)
    (hm : ∀ y ∈ xs, x ≤ y)
    (eqn : u*((x::xs).map (fun y : ℕ => y+1)).prod = v*(x::xs).prod) : x ≤ u*2^(x::xs).length := by
  let L := x::xs
  have hpos : 0 < xs.prod := List.prod_pos (fun z hz => by have := hm z hz; omega)
  have hlpos : 0 < L.prod := Nat.mul_pos hx hpos
  have hlt : L.prod < (L.map (fun y : ℕ => y+1)).prod := by
    calc
      L.prod = x*xs.prod := rfl
      _ < (x+1)*xs.prod := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ ≤ (L.map (fun y : ℕ => y+1)).prod := Nat.mul_le_mul_left _ (prod_le_bumped xs)
  have huv : u < v := by
    have hh := Nat.mul_lt_mul_of_pos_left hlt hu
    change u*(L.map (fun y : ℕ => y+1)).prod = v*L.prod at eqn
    rw [eqn] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  have htail : ∀ y ∈ L, x ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact hm _ hy
  have hh := Nat.mul_le_mul_left u (tail_bound L x hx htail).2
  have hbound : x*v ≤ (x+2^L.length)*u := by
    refine Nat.le_of_mul_le_mul_right (c := L.prod) ?_ hlpos
    calc
      x*v*L.prod = u*(x*(L.map (fun y : ℕ => y+1)).prod) := by
        change u*(L.map (fun y : ℕ => y+1)).prod = v*L.prod at eqn
        calc _ = x*(v*L.prod) := by ring
             _ = _ := by rw [← eqn]; ring
      _ ≤ _ := by simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have hstep := Nat.mul_le_mul_left x (show u+1 ≤ v by omega)
  have hfinal : x*u+x ≤ x*u+u*2^L.length := by
    calc _ = x*(u+1) := by ring
         _ ≤ x*v := hstep
         _ ≤ (x+2^L.length)*u := hbound
         _ = _ := by ring
  exact Nat.le_of_add_le_add_left hfinal


/-- For a fixed length bound, a rational product ratio controls the components
uniformly over all numerator values u up to b. -/
private theorem sorted_cap (r b : ℕ) : ∃ B, ∀ (xs : List ℕ) (u v : ℕ),
    xs.length ≤ r → (∀ x ∈ xs, 0 < x) → xs.Pairwise (· ≤ ·) →
    0 < u → u ≤ b → u*(xs.map (fun y => y+1)).prod = v*xs.prod →
    ∀ z ∈ xs, z ≤ B := by
  induction r generalizing b with
  | zero =>
    refine ⟨0, ?_⟩
    intro xs u v hl hp ho hu hub he
    have hz : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz]
  | succ r ih =>
    obtain ⟨B, hb⟩ := ih (b*(b*2^(r+1)+1))
    refine ⟨max (b*2^(r+1)) B, ?_⟩
    intro xs u v hlen hpos hord hu hub hbal
    cases xs with
    | nil => simp
    | cons x tail =>
      have hp : 0 < x := hpos x (by simp)
      have ho := List.pairwise_cons.mp hord
      have hmin := head_bound hu hp ho.1 hbal
      have hmax : x ≤ b*2^(r+1) :=
        hmin.trans (Nat.mul_le_mul hub (Nat.pow_le_pow_right (by decide) hlen))
      have htail : ∀ y ∈ tail, y ≤ B := by
        apply hb tail (u*(x+1)) (v*x)
        · simp only [List.length_cons] at hlen; omega
        · exact fun y hy => hpos y (List.mem_cons_of_mem _ hy)
        · exact ho.2
        · exact Nat.mul_pos hu (by omega)
        · exact Nat.mul_le_mul hub (by omega)
        · change u*((x+1)*(tail.map (fun y => y+1)).prod) = v*(x*tail.prod) at hbal
          simpa only [mul_assoc] using hbal
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_max_of_le_left hmax
      · exact le_max_of_le_right (htail _ hz)

open Finset

/-- Each member outside the residue-1 class contributes a factor of 3 on the left.
The right side contains exactly eight such factors. -/
private theorem boundedSupport {a q K : ℕ} {V : Finset ℕ}
    (hq : Nat.Coprime 3 q) (hV : ∀ p ∈ V, Nat.Coprime 3 p)
    (hK : (V.filter (fun p => p % 3 = 1)).card ≤ K)
    (bal : (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p)) :
    V.card ≤ K + 8 := by
  let T := V.filter (fun p => ¬ p % 3 = 1)
  have ht : 3 ^ T.card ∣ ∏ p ∈ T, (p + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hpV, hn⟩ := Finset.mem_filter.mp hp
    have hnot := Nat.prime_three.coprime_iff_not_dvd.mp (hV p hpV)
    omega
  have hall := ht.trans (Finset.prod_dvd_prod_of_subset T V (fun p => p+1)
    (Finset.filter_subset ..))
  have div : 3 ^ T.card ∣ 3^8 * (2^(a+1) * q * ∏ p ∈ V, p) := by
    have d := dvd_mul_of_dvd_right hall ((2^a+1)*2^19*((q+1)/43))
    rw [bal] at d
    simpa only [mul_assoc, mul_left_comm, mul_comm] using d
  have cop : Nat.Coprime 3 (2^(a+1)*q*(∏ p ∈ V, p)) :=
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right hq).mul_right
      (Nat.Coprime.prod_right hV)
  have small : 3 ^ T.card ∣ 3 ^ 8 := (cop.pow_left _).dvd_of_dvd_mul_right div
  have card : T.card ≤ 8 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (Nat.le_of_dvd (by decide) small)
  have sum := V.card_filter_add_card_filter_not (fun p => p % 3 = 1)
  change _ + T.card = V.card at sum
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro K
  obtain ⟨B, hB⟩ := sorted_cap (K+10) (2^19)
  refine ⟨B, ?_⟩
  intro a q V hq hpos h3q h3V h43 hK bal
  have card := boundedSupport h3q h3V hK bal
  -- A list retains multiplicities when one of the distinguished denominators lies in V.
  let xs := 2^a :: q :: V.toList
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  have perm : ys.Perm xs := List.mergeSort_perm xs _
  have ord : ys.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) xs
  have len : xs.length ≤ K+10 := by simp only [xs, List.length_cons, Finset.length_toList]; omega
  have pos : ∀ x ∈ xs, 0 < x := by
    intro x hx
    simp only [xs, List.mem_cons, Finset.mem_toList] at hx
    rcases hx with rfl | rfl | hx
    · positivity
    · exact hq
    · exact hpos x hx
  have eqn : 2^19 * (ys.map (fun y => y+1)).prod = (43*2*3^8)*ys.prod := by
    rw [(perm.map (fun y => y+1)).prod_eq, perm.prod_eq]
    simp only [xs, List.map_cons, List.prod_cons, Finset.prod_map_toList, Finset.prod_toList]
    have cancel := Nat.div_mul_cancel h43
    calc
      _ = 43 * ((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))) := by
        conv_lhs => rw [← cancel]
        ring
      _ = _ := by rw [bal, pow_succ]; ring
  have bound := hB ys _ _ (perm.length_eq.le.trans len)
    (fun x hx => pos x (perm.mem_iff.mp hx)) ord (by decide) le_rfl eqn
  refine ⟨bound _ (perm.mem_iff.mpr (by simp [xs])),
    bound _ (perm.mem_iff.mpr (by simp [xs])), fun p hp => ?_⟩
  exact bound p (perm.mem_iff.mpr (by simp [xs, hp]))
