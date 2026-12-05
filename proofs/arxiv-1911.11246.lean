import OMAStatements.S_arxiv_1911_11246

open scoped BigOperators
open OMA.S_arxiv_1911_11246

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_11246.main := by
  intro n hn p _ hp
  let s := Finset.Ico 1 n
  let X := fun (a : Fin n → Bool) u => corr a u ^ 2
  let T := fun (a : Fin n → Bool) => ∑ u ∈ s, X a u
  let E := ∑ u ∈ s, expectation p (fun a => X a u)
  let V := ∑ u ∈ s, ∑ v ∈ s, expectation p (fun a => X a u * X a v)
  let k : ℝ := 2 / (n : ℝ) ^ 2
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hmean : expectation p T = E := by
    simp only [T, E, expectation, Finset.mul_sum]
    exact Finset.sum_comm
  have hsecond : expectation p (fun a => T a ^ 2) = V := by
    simp only [T, V, expectation, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hscale (c : ℝ) (f : (Fin n → Bool) → ℝ) :
      expectation p (fun a => c * f a) = c * expectation p f := by
    simp only [expectation, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hmerit (a : Fin n → Bool) : reciprocalMerit a = k * T a := by
    dsimp [reciprocalMerit, k, T, X, s]
    ring
  have hm : expectation p reciprocalMerit = k * E := by
    rw [show reciprocalMerit = fun a : Fin n → Bool => k * T a from funext hmerit, hscale, hmean]
  have hvar : expectation p (fun a => (T a - E) ^ 2) = V - E ^ 2 := by
    have hexpand (a : Fin n → Bool) :
        p a * (T a - E) ^ 2 = p a * T a ^ 2 - 2 * E * (p a * T a) + E ^ 2 * p a := by
      ring
    simp only [expectation, hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    change expectation p (fun a => T a ^ 2) -
      2 * E * expectation p T + E ^ 2 * (∑ a, p a) = _
    rw [hsecond, hmean, hp]
    ring
  have hk : (n : ℝ) ^ 2 * k = 2 := by
    dsimp [k]
    field_simp
  change (n : ℝ) ^ 2 * expectation p reciprocalMerit = 2 * E ∧
    (n : ℝ) ^ 4 * expectation p (fun a => (reciprocalMerit a - expectation p reciprocalMerit) ^ 2) =
      4 * (V - E ^ 2)
  constructor
  · rw [hm, ← mul_assoc, hk]
  · have hpoint (a : Fin n → Bool) :
        (reciprocalMerit a - expectation p reciprocalMerit) ^ 2 = k ^ 2 * (T a - E) ^ 2 := by
      rw [hmerit, hm]
      ring
    simp only [hpoint, hscale, hvar]
    calc
      (n : ℝ) ^ 4 * (k ^ 2 * (V - E ^ 2)) =
          ((n : ℝ) ^ 2 * k) ^ 2 * (V - E ^ 2) := by ring
      _ = _ := by rw [hk]; norm_num
