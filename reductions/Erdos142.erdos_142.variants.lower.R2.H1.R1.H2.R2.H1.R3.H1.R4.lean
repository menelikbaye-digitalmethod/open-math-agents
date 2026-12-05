import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
At a first crossing write y=2^(-m). Restrict the difficult four-term upper
estimate to sets whose total number of proper triples is a nearest integer
to the exact mean at their size in the same interval.

The constructive child allows an arbitrarily small power loss in y. Its
paper construction uses the three separated translates of Fox and Pohoata,
a three-free circle filter, and disjoint adjustable cells filling integer
gaps. Since r4 is at least r3, its loss exp(O(sqrt(1+log(n/r4)))) is
bounded by a constant times y^(-eta), for every eta>0. The second child is
the open upper estimate on this restricted class. The finite auxiliary
lemmas below prove the exact layer mean, interpolation by a single-site
exchange, and integer filling. The sparse deletion method of @mijuny
(original proof PR 3227) treats sets with a different triple-count profile.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4

open Erdos142 Finset

/-- A large four-free set with the nearest feasible integer triple count.
The multiplication by the denominator also handles intervals of length below three. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < n → 2 ^ m * r 3 n = n →
    let I := Icc 1 n
    let E : Finset (Finset ℕ) := ((I ×ˢ I).filter (fun ad => ad.1 + 2 * ad.2 ≤ n)).image
      (fun ad => {ad.1, ad.1 + ad.2, ad.1 + 2 * ad.2})
    let nearMean := fun (A : Finset ℕ) =>
      2 * |((E.filter (· ⊆ A)).card : ℤ) * n.choose 3 - (E.card : ℤ) * A.card.choose 3|
        ≤ n.choose 3
    ∃ A ⊆ I, (A : Set ℕ).IsAPOfLengthFree 4 ∧ nearMean A ∧
      (r 4 n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ η ≤ K * A.card

/-- Density comparison at a first crossing restricted to the balanced triple count. -/
def H2 : Prop :=
  ∃ σ C : ℝ, 1 / 2 < σ ∧ 0 < C ∧ ∀ m n : ℕ, 0 < n → 2 ^ m * r 3 n = n →
    (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    let I := Icc 1 n
    let E : Finset (Finset ℕ) := ((I ×ˢ I).filter (fun ad => ad.1 + 2 * ad.2 ≤ n)).image
      (fun ad => {ad.1, ad.1 + ad.2, ad.1 + 2 * ad.2})
    let nearMean := fun (A : Finset ℕ) =>
      2 * |((E.filter (· ⊆ A)).card : ℤ) * n.choose 3 - (E.card : ℤ) * A.card.choose 3|
        ≤ n.choose 3
    ∀ A ⊆ I, (A : Set ℕ).IsAPOfLengthFree 4 → nearMean A →
      (A.card : ℝ) ≤ C * n * ((1 : ℝ) / 2 ^ m) ^ σ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H1 := by
  rintro transport ⟨σ,C,hσ,hC,restricted⟩
  let η := (σ - 1 / 2) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨K,hK,chooseA⟩ := transport η hη
  refine ⟨σ - η,K*C,by dsimp [η]; linarith,mul_pos hK hC,?_⟩
  intro m n hn crossing first
  obtain ⟨A,hA,hfree,hbalanced,hsize⟩ := chooseA m n hn crossing
  have hupper := restricted m n hn crossing first A hA hfree hbalanced
  let y : ℝ := 1 / 2 ^ m
  have hy : 0 < y := by dsimp [y]; positivity
  change (r 4 n : ℝ) ≤ K * C * n * y ^ (σ - η)
  change (r 4 n : ℝ) * y ^ η ≤ K * A.card at hsize
  change (A.card : ℝ) ≤ C * n * y ^ σ at hupper
  rw [Real.rpow_sub hy, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hy _)]
  calc
    _ ≤ K * A.card := hsize
    _ ≤ K * (C * n * y ^ σ) := mul_le_mul_of_nonneg_left hupper hK.le
    _ = _ := by ring

/-- Sum of the induced edge counts for all a-subsets of a q-uniform hypergraph. -/
theorem sum_induced_counts {α : Type*} [DecidableEq α]
    (X : Finset α) (edges : Finset (Finset α)) (q a : ℕ) (ha : q ≤ a)
    (hedges : ∀ e ∈ edges, e ⊆ X ∧ e.card = q) :
    ∑ S ∈ X.powersetCard a, (edges.filter (· ⊆ S)).card =
      edges.card * (X.card - q).choose (a - q) := by
  classical
  calc
    _ = ∑ S ∈ X.powersetCard a, ∑ e ∈ edges, if e ⊆ S then 1 else 0 := by simp
    _ = ∑ e ∈ edges, ∑ S ∈ X.powersetCard a, if e ⊆ S then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ edges, (X.card - q).choose (a - q) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hs, hc⟩ := hedges e he
      simpa [hc] using Finset.card_filter_powersetCard_subset e X a hs (hc.trans_le ha)
    _ = _ := by simp

/-- The exact fixed-size sampling mean, including the finite population correction. -/
theorem mean_induced_counts {α : Type*} [DecidableEq α]
    (X : Finset α) (edges : Finset (Finset α)) (q a : ℕ) (ha : q ≤ a) (haX : a ≤ X.card)
    (hedges : ∀ e ∈ edges, e ⊆ X ∧ e.card = q) :
    (∑ S ∈ X.powersetCard a, ((edges.filter (· ⊆ S)).card : ℝ)) /
       (X.card.choose a : ℝ) =
      edges.card * (a.choose q : ℝ) / (X.card.choose q : ℝ) := by
  classical
  have ht : ∑ S ∈ X.powersetCard a, ((edges.filter (· ⊆ S)).card : ℝ) =
      (edges.card : ℝ) * ((X.card - q).choose (a - q) : ℝ) := by
    exact_mod_cast sum_induced_counts X edges q a ha hedges
  have hc : (X.card.choose a : ℝ) * (a.choose q : ℝ) =
      (X.card.choose q : ℝ) * ((X.card - q).choose (a - q) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := X.card) ha
  have h1 : (0 : ℝ) < X.card.choose a := by exact_mod_cast Nat.choose_pos haX
  have h2 : (0 : ℝ) < X.card.choose q := by exact_mod_cast Nat.choose_pos (ha.trans haX)
  rw [ht, div_eq_div_iff h1.ne' h2.ne']
  calc
    _ = (edges.card : ℝ) * ((X.card.choose q : ℝ) * ((X.card - q).choose (a - q) : ℝ)) := by ring
    _ = _ := by rw [← hc]; ring

/-- Values of a statistic on fixed-size subsets approximate every level between
two observed values to within half its maximum increase in one exchange. -/
theorem exchange_intermediate {α : Type*} [DecidableEq α]
    (X low high : Finset α) (a : ℕ) (F : Finset α → ℝ) (level step : ℝ)
    (hstep : 0 ≤ step)
    (hLow : low ⊆ X) (hHigh : high ⊆ X)
    (cLow : low.card = a) (cHigh : high.card = a)
    (fLow : F low ≤ level) (fHigh : level ≤ F high)
    (increase : ∀ S ⊆ X, S.card = a → ∀ x ∈ S, ∀ y ∈ X, y ∉ S →
      F (insert y (S.erase x)) - F S ≤ step) :
    ∃ A ⊆ X, A.card = a ∧ |F A - level| ≤ step / 2 := by
  classical
  let P := ∃ A ⊆ X, A.card = a ∧ |F A - level| ≤ step / 2
  suffices walk : ∀ n (S : Finset α), (S \ high).card = n →
      S ⊆ X → S.card = a → F S ≤ level → P by
    exact walk _ low rfl hLow cLow fLow
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hS cS fS
    by_cases heq : S = high
    · have h : F S = level := le_antisymm fS (heq ▸ fHigh)
      exact ⟨S, hS, cS, by simp [h]; linarith⟩
    obtain ⟨x, hx, hxh⟩ := Finset.not_subset.mp
      (fun h => heq (Finset.eq_of_subset_of_card_le h (by omega)))
    obtain ⟨y, hy, hys⟩ := Finset.not_subset.mp
      (fun h => heq (Finset.eq_of_subset_of_card_le h (by omega)).symm)
    let V := insert y (S.erase x)
    have hV : V ⊆ X := Finset.insert_subset (hHigh hy) ((Finset.erase_subset _ _).trans hS)
    have cV : V.card = a := by
      have hy' : y ∉ S.erase x := fun h => hys (Finset.mem_of_mem_erase h)
      have hp := Finset.card_pos.mpr ⟨x, hx⟩
      rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hx]
      omega
    have finc := increase S hS cS x hx y (hHigh hy) hys
    change F V - F S ≤ step at finc
    by_cases below : F V ≤ level
    · have hdiff : V \ high = (S \ high).erase x := by
        ext z
        simp only [V, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        grind
      have hs : (V \ high).card < n := by
        rw [hdiff, ← hn]
        exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_sdiff.mpr ⟨hx, hxh⟩))
      exact ih _ hs V rfl hV cV below
    · by_cases hnear : level - F S ≤ step / 2
      · exact ⟨S, hS, cS, by rw [abs_of_nonpos (sub_nonpos.mpr fS)]; linarith⟩
      · exact ⟨V, hV, cV, by rw [abs_of_nonneg (by linarith : 0 ≤ F V - level)]; linarith⟩

/-- At fixed size, an integer increment between zero and the exchange bound
moves the statistic to any integer between the given endpoint values. -/
theorem exchange_integer_fill {α : Type*} [DecidableEq α]
    (X low high : Finset α) (a : ℕ) (F : Finset α → ℕ) (target width : ℕ)
    (hLow : low ⊆ X) (hHigh : high ⊆ X)
    (cLow : low.card = a) (cHigh : high.card = a)
    (fLow : F low ≤ target) (fHigh : target ≤ F high)
    (increase : ∀ S ⊆ X, S.card = a → ∀ x ∈ S, ∀ y ∈ X, y ∉ S →
      F (insert y (S.erase x)) ≤ F S + width) :
    ∃ A ⊆ X, A.card = a ∧ ∃ z ≤ width, F A + z = target := by
  classical
  by_cases hnear : target ≤ F low + width
  · exact ⟨low, hLow, cLow, target - F low, by omega, by omega⟩
  have hwidth : (0 : ℝ) ≤ width := Nat.cast_nonneg _
  have hLow' : (F low : ℝ) ≤ (target : ℝ) - width / 2 := by
    have hh : (F low : ℝ) + width < target := by exact_mod_cast (lt_of_not_ge hnear)
    linarith
  have hHigh' : (target : ℝ) - width / 2 ≤ F high := by
    have hh : (target : ℝ) ≤ F high := by exact_mod_cast fHigh
    linarith
  obtain ⟨A, hA, cA, hval⟩ :=
    exchange_intermediate X low high a (fun S => (F S : ℝ)) _ (width : ℝ)
      hwidth hLow hHigh cLow cHigh hLow' hHigh' (by
        intro S hs cs x hx y hy hys
        have hh : (F (insert y (S.erase x)) : ℝ) ≤ F S + (width : ℝ) := by
          exact_mod_cast increase S hs cs x hx y hy hys
        linarith)
  obtain ⟨hl, hr⟩ := abs_le.mp hval
  have hbelow : (F A : ℝ) ≤ target := by linarith
  have habove : (target : ℝ) ≤ F A + (width : ℝ) := by linarith
  have hbelow' : F A ≤ target := by exact_mod_cast hbelow
  have habove' : target ≤ F A + width := by exact_mod_cast habove
  exact ⟨A, hA, cA, target - F A, by omega, by omega⟩

/-- Independent choices worth W or one fill the entire integer interval. -/
theorem two_digit_fill (W h t : ℕ) (hW : 0 < W) (ht : t < (h + 1) * W) :
    ∃ i ≤ h, ∃ j < W, i * W + j = t := by
  refine ⟨t / W, ?_, t % W, Nat.mod_lt _ hW, ?_⟩
  · have hdiv := (Nat.div_lt_iff_lt_mul hW).mpr ht
    omega
  · simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div t W

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4
