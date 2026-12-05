import OMAStatements.S_mo_465985
import Mathlib

open OMA.S_mo_465985

private lemma prod_diff {I : Type} (a b M L : I → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (ha : ∀ i, |a i| ≤ M i) (hb : ∀ i, |b i| ≤ M i) (hL : ∀ i, 0 ≤ L i)
    (hc : ∀ i, |a i - b i| ≤ L i * d) (s : Finset I) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ (∏ i ∈ s, (M i + L i)) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hP : |∏ j ∈ s, a j| ≤ ∏ j ∈ s, (M j + L j) := by
      rw [Finset.abs_prod]; gcongr with j; exact (ha j).trans (le_add_of_nonneg_right (hL j))
    calc |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
        = |(a i - b i) * ∏ j ∈ s, a j + b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)| := by ring_nf
      _ ≤ |a i - b i| * |∏ j ∈ s, a j| + |b i| * |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| := by
          simpa only [abs_mul] using abs_add_le ((a i - b i) * ∏ j ∈ s, a j) (b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j))
      _ ≤ L i * d * (∏ j ∈ s, (M j + L j)) + M i * ((∏ j ∈ s, (M j + L j)) * d) :=
          add_le_add (mul_le_mul (hc i) hP (abs_nonneg _) (mul_nonneg (hL i) hd))
            (mul_le_mul (hb i) ih (abs_nonneg _) ((abs_nonneg _).trans (hb i)))
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_465985.main := by
  intro X _ n S x₀ K L hS hL hK x y hx hy
  let W := insert x₀ S
  let p (z : Fin n → X) (i : Fin n) := (z i, Fin.cons (α := fun _ => X) x₀ z i.castSucc)
  have hx₀ : x₀ ∈ W := Set.mem_insert _ _
  have hcW {z : Fin n → X} (hz : ∀ i, z i ∈ S) : ∀ j, Fin.cons (α := fun _ => X) x₀ z j ∈ W :=
    Fin.cases hx₀ fun i => Set.mem_insert_of_mem _ (hz i)
  have hm {z : Fin n → X} (hz : ∀ i, z i ∈ S) (i : Fin n) : p z i ∈ W ×ˢ W :=
    ⟨Set.mem_insert_of_mem _ (hz i), hcW hz i.castSucc⟩
  have hb {z : Fin n → X} (hz : ∀ i, z i ∈ S) (i : Fin n) :
      |K i (p z i)| ≤ |K i (x₀, x₀)| + L i * Metric.diam W := by
    obtain ⟨h1, h2⟩ := hm hz i
    have hd : dist (p z i) (x₀, x₀) ≤ Metric.diam W := by
      rw [Prod.dist_eq]
      exact max_le (Metric.dist_le_diam_of_mem (hS.insert x₀) h1 hx₀) (Metric.dist_le_diam_of_mem (hS.insert x₀) h2 hx₀)
    linarith [(abs_sub_abs_le_abs_sub (K i (p z i)) (K i (x₀, x₀))).trans
      ((hK i _ ⟨h1, h2⟩ _ ⟨hx₀, hx₀⟩).trans (mul_le_mul_of_nonneg_left hd (hL i)))]
  have hcd : ∀ j, dist (Fin.cons (α := fun _ => X) x₀ x j) (Fin.cons (α := fun _ => X) x₀ y j) ≤ dist x y :=
    Fin.cases (by simp [dist_nonneg]) (dist_le_pi_dist x y)
  refine prod_diff _ _ _ L (dist x y) dist_nonneg (hb hx) (hb hy) hL (fun i => ?_) Finset.univ
  refine (hK i _ (hm hx i) _ (hm hy i)).trans (mul_le_mul_of_nonneg_left ?_ (hL i))
  rw [Prod.dist_eq]; exact max_le (dist_le_pi_dist x y i) (hcd i.castSucc)
