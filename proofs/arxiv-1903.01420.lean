import OMAStatements.S_arxiv_1903_01420
import Mathlib

open OMA.S_arxiv_1903_01420

private def IsUT {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ i, M i i = 1) ∧ (∀ i j, j < i → M i j = 0)

private def superDiag {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ j : Fin n, M j.castSucc j.succ

private lemma castSucc_ne_succ' {n : ℕ} (j : Fin n) : j.castSucc ≠ j.succ :=
  ne_of_lt Fin.castSucc_lt_succ

private lemma isUT_one (n : ℕ) : IsUT (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  refine ⟨fun i => by simp, fun i j h => ?_⟩
  simp [ne_of_gt h]

private lemma isUT_x (n : ℕ) (j : Fin n) (t : ℝ) : IsUT (x n j t) := by
  refine ⟨fun i => ?_, fun i k h => ?_⟩
  · simp only [x, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single]
    have hne : ¬ (j.castSucc = i ∧ j.succ = i) := fun ⟨h1, h2⟩ =>
      castSucc_ne_succ' j (h1.trans h2.symm)
    simp [hne]
  · simp only [x, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h), zero_add, Matrix.single]
    have hne : ¬ (j.castSucc = i ∧ j.succ = k) := fun ⟨h1, h2⟩ => by
      subst h1; subst h2
      exact not_lt_of_gt (Fin.castSucc_lt_succ (i := j)) h
    simp [hne]

private lemma superDiag_x (n : ℕ) (j : Fin n) (t : ℝ) : superDiag (x n j t) = t := by
  unfold superDiag
  have hterm : ∀ i : Fin n, x n j t i.castSucc i.succ = if i = j then t else 0 := by
    intro i
    simp only [x, Matrix.add_apply, Matrix.one_apply_ne (castSucc_ne_succ' i), zero_add,
      Matrix.single]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  simp

private lemma isUT_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsUT A) (hB : IsUT B) : IsUT (A * B) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1, hB.1, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.2 i k hlt, zero_mul]
      · rw [hB.2 k i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hlt | hge
    · rw [hA.2 i k hlt, zero_mul]
    · rw [hB.2 k j (lt_of_lt_of_le h hge), mul_zero]

private lemma superDiag_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsUT A) (hB : IsUT B) : superDiag (A * B) = superDiag A + superDiag B := by
  unfold superDiag
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  have hzero : ∀ k : Fin (n + 1), k ∉ ({j.castSucc, j.succ} : Finset (Fin (n + 1))) →
      A j.castSucc k * B k j.succ = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hcases : k < j.castSucc ∨ j.succ < k := by
      have h1 : k.val ≠ j.val := fun h => hk.1 (Fin.ext h)
      have h2 : k.val ≠ j.val + 1 := fun h => hk.2 (Fin.ext h)
      change k.val < j.val ∨ j.val + 1 < k.val
      omega
    rcases hcases with hlt | hgt
    · rw [hA.2 _ _ hlt, zero_mul]
    · rw [hB.2 _ _ hgt, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ {j.castSucc, j.succ}) (fun k _ hk => hzero k hk)]
  rw [Finset.sum_pair (castSucc_ne_succ' j)]
  rw [hA.1, hB.1, one_mul, mul_one, add_comm]

private lemma prod_list_props (n : ℕ) :
    ∀ L : List (Fin n × ℝ),
      IsUT (L.map fun a => x n a.1 a.2).prod ∧
      superDiag (L.map fun a => x n a.1 a.2).prod = (L.map Prod.snd).sum
  | [] => by
    refine ⟨isUT_one n, ?_⟩
    unfold superDiag
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact Matrix.one_apply_ne (castSucc_ne_succ' j)
  | (j, t) :: L => by
    obtain ⟨hUT, hSD⟩ := prod_list_props n L
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨isUT_mul (isUT_x n j t) hUT, ?_⟩
    rw [superDiag_mul (isUT_x n j t) hUT, superDiag_x, hSD]

private lemma superDiag_f (n d : ℕ) (Q : Fin d → Fin n) (t : Fin d → ℝ) :
    superDiag (f n d Q t) = ∑ k : Fin d, t k := by
  have h1 := (prod_list_props n (List.ofFn fun k => (Q k, t k))).2
  have hmap1 : ((List.ofFn fun k => (Q k, t k)).map fun a => x n a.1 a.2) =
      List.ofFn (fun k => x n (Q k) (t k)) := by
    rw [List.map_ofFn]; rfl
  have hmap2 : ((List.ofFn fun k => (Q k, t k)).map Prod.snd) = List.ofFn t := by
    rw [List.map_ofFn]; rfl
  rw [hmap1, hmap2] at h1
  simpa [f, List.sum_ofFn] using h1

private lemma f_zero (n d : ℕ) (Q : Fin d → Fin n) :
    f n d Q (fun _ => 0) = 1 := by
  unfold f
  have hx0 : ∀ k : Fin d, x n (Q k) 0 = 1 := fun k => by
    simp [x]
  simp_rw [hx0]
  rw [List.ofFn_const, List.prod_replicate, one_pow]

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_01420.main := by
  intro n d Q p hp
  by_cases hne : ∃ t : Fin d → ℝ, (∀ k, 0 ≤ t k) ∧ f n d Q t = p
  · rcases hne with ⟨t0, ht0_nn, ht0_eq⟩
    refine ⟨superDiag p, ?_, ?_⟩
    · have hK : superDiag p = ∑ k, t0 k := by rw [← ht0_eq, superDiag_f]
      rw [hK]
      have hnn : 0 ≤ ∑ k, t0 k := Finset.sum_nonneg fun k _ => ht0_nn k
      rcases eq_or_lt_of_le hnn with hzero | hpos
      · exfalso
        have hall : ∀ k, t0 k = 0 := fun k =>
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht0_nn i).mp hzero.symm k (Finset.mem_univ k)
        have ht0_fun : t0 = fun _ => 0 := funext hall
        rw [ht0_fun, f_zero] at ht0_eq
        exact hp ht0_eq.symm
      · exact hpos
    · ext t
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hnn, hft⟩
        refine ⟨⟨hnn, ?_⟩, hft⟩
        rw [← hft, superDiag_f]
      · rintro ⟨⟨hnn, _⟩, hft⟩
        exact ⟨hnn, hft⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h; exact absurd ⟨t, h⟩ hne
    · rintro ⟨⟨hnn, _⟩, hft⟩; exact absurd ⟨t, hnn, hft⟩ hne
