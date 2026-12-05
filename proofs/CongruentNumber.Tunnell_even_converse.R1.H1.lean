import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1

/-!
# Proof of `CongruentNumber.Tunnell_even_converse.R1.H1`

Proves that every even squarefree `n < 127` satisfying Tunnell's counting criterion
is a congruent number by computing exact representation counts via symmetry-folded
finite sums and exhibiting an explicit rational right triangle for each of the
15 passing values.
-/

section

private def wt (k : ℕ) : ℕ := if k = 0 then 1 else 2

private lemma sum_Icc_neg (M : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc (-(M : ℤ)) M, f x.natAbs = ∑ k ∈ Finset.range (M + 1), wt k * f k := by
  induction M with
  | zero => simp [wt]
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hmem1 : -((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]; push_cast; omega
    have hmem2 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hsplit, Finset.sum_insert hmem2, Finset.sum_insert hmem1, Finset.sum_range_succ, ih]
    have h1 : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := Int.natAbs_natCast (M + 1)
    have h2 : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by rw [Int.natAbs_neg]; exact h1
    rw [h1, h2]
    simp only [wt, Nat.succ_ne_zero, ↓reduceIte]
    ring

private lemma sum_range_eq_list (m : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range m, g k = ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

private def countForm (a b c X Y Z n : ℕ) : ℕ :=
  ((List.range (X + 1)).map fun x =>
    wt x * ((List.range (Y + 1)).map fun y =>
      wt y * ((List.range (Z + 1)).map fun z =>
        wt z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0)).sum).sum).sum

private lemma ncard_quad_eq_countForm (a b c X Y Z n : ℕ)
    (hX : n < a * (X + 1) ^ 2) (hY : n < b * (Y + 1) ^ 2) (hZ : n < c * (Z + 1) ^ 2) :
    ({p : ℤ × ℤ × ℤ | (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}).ncard =
      countForm a b c X Y Z n := by
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(X : ℤ)) X ×ˢ (Finset.Icc (-(Y : ℤ)) Y ×ˢ Finset.Icc (-(Z : ℤ)) Z)
  let F : Finset (ℤ × ℤ × ℤ) :=
    box.filter (fun p => (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2)
  have hSF : ({p : ℤ × ℤ × ℤ |
      (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}) =
      (F : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_setOf_eq, Finset.mem_coe, F, box, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · intro heq
      have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
      have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
      have hX' : (n : ℤ) < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by exact_mod_cast hX
      have hY' : (n : ℤ) < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by exact_mod_cast hY
      have hZ' : (n : ℤ) < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by exact_mod_cast hZ
      have hx2 : (a : ℤ) * x ^ 2 < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hy2 : (b : ℤ) * y ^ 2 < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hz2 : (c : ℤ) * z ^ 2 < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hxsq : x ^ 2 < ((X : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hx2 ha0
      have hysq : y ^ 2 < ((Y : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hy2 hb0
      have hzsq : z ^ 2 < ((Z : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hz2 hc0
      have hx1 : -((X : ℤ) + 1) < x := by nlinarith
      have hx2' : x < (X : ℤ) + 1 := by nlinarith
      have hy1 : -((Y : ℤ) + 1) < y := by nlinarith
      have hy2' : y < (Y : ℤ) + 1 := by nlinarith
      have hz1 : -((Z : ℤ) + 1) < z := by nlinarith
      have hz2' : z < (Z : ℤ) + 1 := by nlinarith
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, heq⟩
    · exact fun h => h.2
  rw [hSF, Set.ncard_coe_finset]
  dsimp only [F, box]
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_product]
  have hcast : ∀ x y z : ℤ,
      ((n : ℤ) = (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2) ↔
      (n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2) := by
    intro x y z
    rw [← Int.natAbs_sq x, ← Int.natAbs_sq y, ← Int.natAbs_sq z]
    exact_mod_cast Iff.rfl
  simp_rw [hcast]
  have hz : ∀ x y : ℤ,
      ∑ z ∈ Finset.Icc (-(Z : ℤ)) Z,
        (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2 then (1 : ℕ) else 0) =
      ∑ z ∈ Finset.range (Z + 1),
        wt z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x y
    exact sum_Icc_neg Z (fun z => if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0)
  simp_rw [hz]
  have hy : ∀ x : ℤ,
      ∑ y ∈ Finset.Icc (-(Y : ℤ)) Y,
        ∑ z ∈ Finset.range (Z + 1),
          wt z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) =
      ∑ y ∈ Finset.range (Y + 1),
        wt y * ∑ z ∈ Finset.range (Z + 1),
          wt z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x
    exact sum_Icc_neg Y (fun y =>
      ∑ z ∈ Finset.range (Z + 1), wt z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))
  simp_rw [hy]
  rw [sum_Icc_neg X (fun x =>
    ∑ y ∈ Finset.range (Y + 1),
      wt y * ∑ z ∈ Finset.range (Z + 1),
        wt z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))]
  unfold countForm
  simp_rw [sum_range_eq_list]

private def isSqFreeLt127 (n : ℕ) : Bool :=
  decide (0 < n) && decide (n % 4 ≠ 0) && decide (n % 9 ≠ 0) &&
  decide (n % 25 ≠ 0) && decide (n % 49 ≠ 0) && decide (n % 121 ≠ 0)

private lemma not_mod_sq_zero_of_squarefree {n p : ℕ} (hp : 2 ≤ p) (hsq : Squarefree n) :
    n % (p * p) ≠ 0 := by
  intro hmod
  have hu : IsUnit p := hsq p (Nat.dvd_of_mod_eq_zero hmod)
  rw [Nat.isUnit_iff] at hu
  omega

private lemma isSqFreeLt127_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    isSqFreeLt127 n = true := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  simp only [isSqFreeLt127, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hpos,
    not_mod_sq_zero_of_squarefree (p := 2) (by omega) hsq⟩,
    not_mod_sq_zero_of_squarefree (p := 3) (by omega) hsq⟩,
    not_mod_sq_zero_of_squarefree (p := 5) (by omega) hsq⟩,
    not_mod_sq_zero_of_squarefree (p := 7) (by omega) hsq⟩,
    not_mod_sq_zero_of_squarefree (p := 11) (by omega) hsq⟩

set_option maxRecDepth 8192 in
private lemma tunnell_classify :
    ∀ i : Fin 127,
      let n := i.val
      isSqFreeLt127 n = true → n % 2 = 0 →
        2 * countForm 8 2 64 3 7 1 n = countForm 8 2 16 3 7 2 n →
        n ∈ [6, 14, 22, 30, 34, 38, 46, 62, 70, 78, 86, 94, 102, 110, 118] := by
  decide +kernel

private lemma ncard_set1 (n : ℕ) (hn : n < 127) :
    (CongruentNumber.C n).ncard = countForm 8 2 64 3 7 1 n := by
  have h := ncard_quad_eq_countForm 8 2 64 3 7 1 n (by omega) (by omega) (by omega)
  convert h using 2
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.C, Set.mem_setOf_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]

private lemma ncard_set2 (n : ℕ) (hn : n < 127) :
    (CongruentNumber.D n).ncard = countForm 8 2 16 3 7 2 n := by
  have h := ncard_quad_eq_countForm 8 2 16 3 7 2 n (by omega) (by omega) (by omega)
  convert h using 2
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.D, Set.mem_setOf_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1.H1 := by
  intro n hn hsqf hpar hc
  rw [ncard_set1 n hn, ncard_set2 n hn] at hc
  have hsqb : isSqFreeLt127 n = true := isSqFreeLt127_of_squarefree hsqf
  have hmod : n % 2 = 0 := by rcases hpar with ⟨k, rfl⟩; omega
  have hmem := tunnell_classify ⟨n, hn⟩ hsqb hmod hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, 4, 5, by norm_num, by norm_num⟩
  · exact ⟨21 / 2, 8 / 3, 65 / 6, by norm_num, by norm_num⟩
  · exact ⟨33 / 35, 140 / 3, 4901 / 105, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 13, by norm_num, by norm_num⟩
  · exact ⟨17 / 6, 24, 145 / 6, by norm_num, by norm_num⟩
  · exact ⟨1700 / 279, 5301 / 425, 1646021 / 118575, by norm_num, by norm_num⟩
  · exact ⟨253 / 42, 168 / 11, 7585 / 462, by norm_num, by norm_num⟩
  · exact ⟨84560 / 5727, 177537 / 21140, 2056525601 / 121068780, by norm_num, by norm_num⟩
  · exact ⟨15, 28 / 3, 53 / 3, by norm_num, by norm_num⟩
  · exact ⟨45, 52 / 15, 677 / 15, by norm_num, by norm_num⟩
  · exact ⟨2193 / 91, 364 / 51, 116645 / 4641, by norm_num, by norm_num⟩
  · exact ⟨7728 / 2057, 96679 / 1932, 199428385 / 3974124, by norm_num, by norm_num⟩
  · exact ⟨357 / 5, 20 / 7, 2501 / 35, by norm_num, by norm_num⟩
  · exact ⟨33, 20 / 3, 101 / 3, by norm_num, by norm_num⟩
  · exact ⟨332550100 / 93221931, 5500093929 / 83137525, 513474237010368101 / 7750240619060775, by norm_num, by norm_num⟩

end
