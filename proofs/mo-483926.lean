import OMAStatements.S_mo_483926

open scoped Pointwise
open OMA.S_mo_483926

theorem OMA.cone_convex {n s : ℕ} (a : Fin s → Fin n → ℤ) : Convex ℝ (cone a) := by
  rintro x ⟨l, hl, rfl⟩ y ⟨m, hm, rfl⟩ u v hu hv -
  refine ⟨fun i => u * l i + v * m i, fun i => by have := hl i; have := hm i; positivity, ?_⟩
  simp only [Finset.smul_sum, add_smul, Finset.sum_add_distrib, mul_smul]

theorem OMA.lattice_add {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ lattice n) (hy : y ∈ lattice n) :
    x + y ∈ lattice n := by
  intro j
  obtain ⟨k, hk⟩ := hx j
  obtain ⟨k', hk'⟩ := hy j
  exact ⟨k + k', by simp [hk, hk']⟩

theorem OMA.lattice_sub {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ lattice n) (hy : y ∈ lattice n) :
    x - y ∈ lattice n := by
  intro j
  obtain ⟨k, hk⟩ := hx j
  obtain ⟨k', hk'⟩ := hy j
  exact ⟨k - k', by simp [hk, hk']⟩

theorem OMA.int_comb_lattice {n s : ℕ} (a : Fin s → Fin n → ℤ) (z : Fin s → ℤ) :
    (∑ i, (z i : ℝ) • (fun j => (a i j : ℝ))) ∈ lattice n := by
  intro j
  exact ⟨∑ i, z i * a i j, by simp [Finset.sum_apply]⟩

theorem OMA.box_subset_cone {n s : ℕ} (a : Fin s → Fin n → ℤ) : box a ⊆ cone a := by
  rintro x ⟨l, hl, rfl⟩
  exact ⟨l, fun i => (hl i).1, rfl⟩

theorem OMA.cone_add {n s : ℕ} (a : Fin s → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : x ∈ cone a) (hy : y ∈ cone a) : x + y ∈ cone a := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨m, hm, rfl⟩ := hy
  exact ⟨fun i => l i + m i, fun i => add_nonneg (hl i) (hm i), by
    simp only [add_smul, Finset.sum_add_distrib]⟩

theorem OMA.gen_mem_cone {n s : ℕ} (a : Fin s → Fin n → ℤ) (i : Fin s) {t : ℝ} (ht : 0 ≤ t) :
    t • (fun j => (a i j : ℝ)) ∈ cone a := by
  classical
  refine ⟨fun k => if k = i then t else 0, fun k => by dsimp only; split_ifs <;> simp [ht], ?_⟩
  simp [ite_smul]

theorem OMA.aux {n s : ℕ} (P : Set (Fin n → ℝ)) (a : Fin s → Fin n → ℤ) :
    convexHull ℝ ((P + cone a) ∩ lattice n) =
      convexHull ℝ ((P + box a) ∩ lattice n) + cone a := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).add (OMA.cone_convex a))
    rintro x ⟨⟨p, hp, c, ⟨l, hl, rfl⟩, rfl⟩, hx⟩
    have hz := OMA.int_comb_lattice a (fun i => ⌊l i⌋)
    have hsplit : (∑ i, l i • (fun j => (a i j : ℝ)) : Fin n → ℝ) =
        ∑ i, Int.fract (l i) • (fun j => (a i j : ℝ)) +
          ∑ i, ((⌊l i⌋ : ℤ) : ℝ) • (fun j => (a i j : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul, Int.fract_add_floor]
    refine ⟨p + ∑ i, Int.fract (l i) • (fun j => (a i j : ℝ)), subset_convexHull ℝ _ ⟨?_, ?_⟩,
      ∑ i, ((⌊l i⌋ : ℤ) : ℝ) • (fun j => (a i j : ℝ)),
      ⟨fun i => ((⌊l i⌋ : ℤ) : ℝ), fun i => by
        have h := Int.floor_nonneg.mpr (hl i)
        show (0 : ℝ) ≤ ((⌊l i⌋ : ℤ) : ℝ)
        exact_mod_cast h, rfl⟩, ?_⟩
    · exact ⟨p, hp, _, ⟨fun i => Int.fract (l i),
        fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, rfl⟩
    · have hx' : p + ∑ i, l i • (fun j => (a i j : ℝ)) ∈ lattice n := hx
      have := OMA.lattice_sub hx' hz
      rw [hsplit] at this
      convert this using 1
      abel
    · show p + ∑ i, Int.fract (l i) • (fun j => (a i j : ℝ)) +
          ∑ i, ((⌊l i⌋ : ℤ) : ℝ) • (fun j => (a i j : ℝ)) = p + ∑ i, l i • (fun j => (a i j : ℝ))
      rw [hsplit]; abel
  · set K := convexHull ℝ ((P + cone a) ∩ lattice n) with hK
    have hKc : Convex ℝ K := convex_convexHull ℝ _
    -- translation by a single generator direction keeps K
    have hgen : ∀ (i : Fin s) (t : ℝ), 0 ≤ t → ∀ y ∈ K, y + t • (fun j => (a i j : ℝ)) ∈ K := by
      intro i t ht
      have hconv : Convex ℝ {y : Fin n → ℝ | y + t • (fun j => (a i j : ℝ)) ∈ K} := by
        intro y hy y' hy' u v hu hv huv
        have := hKc hy hy' hu hv huv
        show u • y + v • y' + t • (fun j => (a i j : ℝ)) ∈ K
        convert this using 1
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(t * (a i j : ℝ))) * huv
      intro y hy
      refine convexHull_min ?_ hconv hy
      rintro w ⟨⟨p, hp, c, hc, rfl⟩, hw⟩
      have hmem : ∀ k : ℤ, 0 ≤ k → p + c + (k : ℝ) • (fun j => (a i j : ℝ)) ∈ K := by
        intro k hk
        refine subset_convexHull ℝ _ ⟨⟨p, hp, c + (k : ℝ) • (fun j => (a i j : ℝ)),
          OMA.cone_add a hc (OMA.gen_mem_cone a i (by exact_mod_cast hk)), by abel⟩, ?_⟩
        refine OMA.lattice_add hw ?_
        intro j
        exact ⟨k * a i j, by simp⟩
      have h0 := hmem ⌊t⌋ (Int.floor_nonneg.mpr ht)
      have h1 := hmem (⌊t⌋ + 1) (by have := Int.floor_nonneg.mpr ht; omega)
      have := hKc h0 h1 (sub_nonneg.mpr (Int.fract_lt_one t).le) (Int.fract_nonneg t)
        (by ring)
      show p + c + t • (fun j => (a i j : ℝ)) ∈ K
      convert this using 1
      have ht' : t = Int.fract t + (⌊t⌋ : ℝ) := (Int.fract_add_floor t).symm
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (a i j : ℝ) * ht'
    have hsum : ∀ (l : Fin s → ℝ), (∀ i, 0 ≤ l i) → ∀ (T : Finset (Fin s)), ∀ y ∈ K,
        y + ∑ i ∈ T, l i • (fun j => (a i j : ℝ)) ∈ K := by
      intro l hl T
      classical
      induction T using Finset.induction_on with
      | empty => intro y hy; simpa using hy
      | insert i T hi ih =>
        intro y hy
        rw [Finset.sum_insert hi, ← add_assoc]
        exact ih _ (hgen i (l i) (hl i) y hy)
    rintro x ⟨y, hy, c, ⟨l, hl, rfl⟩, rfl⟩
    refine hsum l hl Finset.univ y ?_
    refine convexHull_mono ?_ hy
    rintro w ⟨⟨p, hp, b, hb, rfl⟩, hw⟩
    exact ⟨⟨p, hp, b, OMA.box_subset_cone a hb, rfl⟩, hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_483926.main := by
  intro n s V a
  exact OMA.aux (polytope V) a
