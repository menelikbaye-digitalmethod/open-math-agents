import OMAStatements.S_mo_342932

/-!
# MathOverflow 342932: convergence of the power sums of a sequence

Source: https://mathoverflow.net/questions/342932
Target (`statements/mo-342932.lean`): `OMA.S_mo_342932.main`
-/

namespace OMA.S_mo_342932.Proof

open scoped BigOperators

section MomentGadget

open Polynomial in
private lemma exists_int_moment_weights (M r₀ : ℕ) (_hr₀ : r₀ < M) :
    ∃ (c : ℕ → ℤ) (D : ℕ), 0 < D ∧
      ∀ r < M, ∑ i ∈ Finset.Icc 1 M, (c i : ℝ) * (i : ℝ) ^ (2 * r + 1) =
        if r = r₀ then (D : ℝ) else 0 := by
  let s : Finset ℕ := Finset.Icc 1 M
  let v : ℕ → ℚ := fun i => (i : ℚ) ^ 2
  have hvs : Set.InjOn v s := by
    intro i _ j _ hij
    dsimp [v] at hij
    have hij' : (i : ℚ) = j := (sq_eq_sq₀ (Nat.cast_nonneg i) (Nat.cast_nonneg j)).mp hij
    exact Nat.cast_injective hij'
  let q : ℕ → ℚ := fun i => (Lagrange.basis s v i).coeff r₀ / (i : ℚ)
  have hq_sum : ∀ r < M, ∑ i ∈ s, q i * (i : ℚ) ^ (2 * r + 1) = if r = r₀ then 1 else 0 := by
    intro r hr
    have hdeg : (X ^ r : ℚ[X]).degree < (s.card : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_X_pow_le r) ?_
      simp [s, hr]
    have hinterp := congrArg (fun f : ℚ[X] => f.coeff r₀) (Lagrange.eq_interpolate hvs hdeg)
    rw [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff] at hinterp
    have hterm : ∀ i ∈ s,
        q i * (i : ℚ) ^ (2 * r + 1) =
          (C ((X ^ r : ℚ[X]).eval (v i)) * Lagrange.basis s v i).coeff r₀ := by
      intro i hi
      have hi0 : (i : ℚ) ≠ 0 := by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        exact Nat.cast_ne_zero.mpr (by omega)
      rw [coeff_C_mul, eval_pow, eval_X]
      dsimp [q, v]
      field_simp [hi0]
      ring
    rw [Finset.sum_congr rfl hterm, ← hinterp]
    simp [eq_comm]
  let D : ℕ := ∏ i ∈ s, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  let c : ℕ → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  refine ⟨c, D, hD_pos, fun r hr => ?_⟩
  have hQ : ∑ i ∈ s, (c i : ℚ) * (i : ℚ) ^ (2 * r + 1) = if r = r₀ then (D : ℚ) else 0 := by
    have hci : ∀ i ∈ s, (c i : ℚ) = (D : ℚ) * q i := by
      intro i hi
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ hi
      have hden0 : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      have hmulZ : (c i : ℤ) * ((q i).den : ℤ) = (q i).num * (D : ℤ) := by
        have hnat : (D / (q i).den) * (q i).den = D := Nat.div_mul_cancel hdvd
        have hint : ((D / (q i).den : ℕ) : ℤ) * ((q i).den : ℤ) = (D : ℤ) := by
          exact_mod_cast hnat
        calc
          (c i : ℤ) * ((q i).den : ℤ)
              = (q i).num * (((D / (q i).den : ℕ) : ℤ) * ((q i).den : ℤ)) := by
                dsimp [c]; ring
          _ = (q i).num * (D : ℤ) := by rw [hint]
      have hmulQ : (c i : ℚ) * ((q i).den : ℚ) = ((q i).num : ℚ) * (D : ℚ) := by
        exact_mod_cast hmulZ
      calc
        (c i : ℚ) = ((c i : ℚ) * ((q i).den : ℚ)) / ((q i).den : ℚ) := by
          field_simp [hden0]
        _ = (((q i).num : ℚ) * (D : ℚ)) / ((q i).den : ℚ) := by rw [hmulQ]
        _ = (D : ℚ) * (((q i).num : ℚ) / ((q i).den : ℚ)) := by ring
        _ = (D : ℚ) * q i := by rw [Rat.num_div_den]
    calc
      ∑ i ∈ s, (c i : ℚ) * (i : ℚ) ^ (2 * r + 1)
          = ∑ i ∈ s, (D : ℚ) * (q i * (i : ℚ) ^ (2 * r + 1)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hci i hi, mul_assoc]
      _ = (D : ℚ) * ∑ i ∈ s, q i * (i : ℚ) ^ (2 * r + 1) := by
            rw [← Finset.mul_sum]
      _ = (D : ℚ) * (if r = r₀ then 1 else 0) := by rw [hq_sum r hr]
      _ = if r = r₀ then (D : ℚ) else 0 := by split_ifs <;> ring
  have hR := congrArg ((↑) : ℚ → ℝ) hQ
  rw [apply_ite ((↑) : ℚ → ℝ)] at hR
  simpa [s] using hR

end MomentGadget

section BlockFlatten

private def prefixList (B : ℕ → List ℝ) (M : ℕ) : List ℝ :=
  (List.range M).flatMap B

private def blockLen (B : ℕ → List ℝ) (M : ℕ) : ℕ :=
  (prefixList B M).length

private noncomputable def blockSeq (B : ℕ → List ℝ) (n : ℕ) : ℝ :=
  (prefixList B (n + 1)).getD n 0

private lemma prefixList_zero (B : ℕ → List ℝ) : prefixList B 0 = [] := rfl

private lemma prefixList_succ (B : ℕ → List ℝ) (M : ℕ) :
    prefixList B (M + 1) = prefixList B M ++ B M := by
  simp [prefixList, List.range_succ, List.flatMap_append]

private lemma blockLen_zero (B : ℕ → List ℝ) : blockLen B 0 = 0 := rfl

private lemma blockLen_succ (B : ℕ → List ℝ) (M : ℕ) :
    blockLen B (M + 1) = blockLen B M + (B M).length := by
  simp [blockLen, prefixList_succ]

private lemma le_blockLen (B : ℕ → List ℝ) (hB : ∀ m, 0 < (B m).length) :
    ∀ M, M ≤ blockLen B M
  | 0 => le_rfl
  | M + 1 => by
      rw [blockLen_succ]
      have h1 := le_blockLen B hB M
      have h2 := hB M
      omega

private lemma blockLen_mono (B : ℕ → List ℝ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    blockLen B M₁ ≤ blockLen B M₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [blockLen_succ]
      exact le_trans ih (Nat.le_add_right _ _)

private lemma blockLen_strictMono (B : ℕ → List ℝ) (hB : ∀ m, 0 < (B m).length) :
    StrictMono (blockLen B) := by
  intro a b hab
  have h1 : a + 1 ≤ b := hab
  have h2 : blockLen B a < blockLen B (a + 1) := by
    rw [blockLen_succ]
    exact Nat.lt_add_of_pos_right (hB a)
  exact lt_of_lt_of_le h2 (blockLen_mono B h1)

private lemma prefixList_isPrefix_of_le (B : ℕ → List ℝ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    prefixList B M₁ <+: prefixList B M₂ := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
      rw [prefixList_succ]
      exact ih.trans (List.prefix_append _ _)

private lemma blockSeq_eq_getElem (B : ℕ → List ℝ) (hB : ∀ m, 0 < (B m).length)
    (M n : ℕ) (hn : n < blockLen B M) :
    blockSeq B n = (prefixList B M)[n]'hn := by
  have hn1 : n < blockLen B (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (le_blockLen B hB (n + 1))
  have hpref1 : prefixList B (n + 1) <+: prefixList B (max (n + 1) M) :=
    prefixList_isPrefix_of_le B (le_max_left _ _)
  have hpref2 : prefixList B M <+: prefixList B (max (n + 1) M) :=
    prefixList_isPrefix_of_le B (le_max_right _ _)
  have hget1 := hpref1.getElem hn1
  have hget2 := hpref2.getElem hn
  have hgetD : blockSeq B n = (prefixList B (n + 1))[n]'hn1 := by
    simp [blockSeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn1]
  rw [hgetD, hget1, hget2]

private lemma sum_range_blockLen_add (B : ℕ → List ℝ) (hB : ∀ m, 0 < (B m).length)
    (f : ℝ → ℝ) (m j : ℕ) (hj : j ≤ (B m).length) :
    ∑ n ∈ Finset.range (blockLen B m + j), f (blockSeq B n) =
      (∑ n ∈ Finset.range (blockLen B m), f (blockSeq B n)) + (((B m).take j).map f).sum := by
  rw [Finset.sum_range_add]
  congr 1
  have htake : ((B m).take j).length = j := List.length_take_of_le hj
  have hmap : ((B m).take j).map f = List.ofFn (fun i : Fin j => f (blockSeq B (blockLen B m + i))) := by
    apply List.ext_getElem
    · simp [hj]
    · intro i hi1 hi2
      have hij : i < j := by simpa using hi2
      have him : i < (B m).length := lt_of_lt_of_le hij hj
      have hlt : blockLen B m + i < blockLen B (m + 1) := by
        rw [blockLen_succ]
        exact Nat.add_lt_add_left him _
      simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
      rw [blockSeq_eq_getElem B hB (m + 1) (blockLen B m + i) hlt]
      congr 1
      simp only [prefixList_succ]
      rw [List.getElem_append_right (by simp [blockLen])]
      simp [blockLen]
  rw [hmap, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]

private lemma exists_block_split (B : ℕ → List ℝ) (hB : ∀ m, 0 < (B m).length)
    {m₀ N : ℕ} (hN : blockLen B m₀ ≤ N) :
    ∃ m j, m₀ ≤ m ∧ j < (B m).length ∧ N = blockLen B m + j := by
  have hex : ∃ m, N < blockLen B (m + 1) :=
    ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) (le_blockLen B hB (N + 1))⟩
  let m := Nat.find hex
  have hm_lt : N < blockLen B (m + 1) := Nat.find_spec hex
  have hm_le : blockLen B m ≤ N := by
    cases hm_eq : m with
    | zero => simp [blockLen_zero]
    | succ m' =>
        by_contra hlt
        have hlt' : m' < Nat.find hex := by omega
        exact Nat.find_min hex hlt' (Nat.lt_of_not_ge hlt)
  have hm₀ : m₀ ≤ m := by
    by_contra hlt
    have hm1 : m + 1 ≤ m₀ := Nat.lt_of_not_ge hlt
    have h1 := blockLen_mono B hm1
    omega
  refine ⟨m, N - blockLen B m, hm₀, ?_, (Nat.add_sub_of_le hm_le).symm⟩
  rw [blockLen_succ] at hm_lt
  omega

end BlockFlatten

section ReplicatePrefix

private lemma sum_map_replicate_flatten (R : ℕ) (l : List ℝ) (f : ℝ → ℝ) :
    (((List.replicate R l).flatten).map f).sum = (R : ℝ) * (l.map f).sum := by
  induction R with
  | zero => simp
  | succ R ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append]
      rw [ih]
      push_cast
      ring

private lemma abs_sum_map_take_replicate_flatten (R : ℕ) (l : List ℝ) (f : ℝ → ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hsum : (l.map f).sum = 0)
    (htake : ∀ j, |((l.take j).map f).sum| ≤ B) :
    ∀ j, |((((List.replicate R l).flatten).take j).map f).sum| ≤ B := by
  induction R with
  | zero =>
      intro j
      simpa using hB0
  | succ R ih =>
      intro j
      rw [List.replicate_succ, List.flatten_cons, List.take_append]
      by_cases hj : j ≤ l.length
      · have hj0 : j - l.length = 0 := Nat.sub_eq_zero_of_le hj
        rw [hj0, List.take_zero, List.append_nil]
        exact htake j
      · have hj' : l.length ≤ j := le_of_not_ge hj
        rw [List.take_of_length_le hj', List.map_append, List.sum_append, hsum, zero_add]
        exact ih (j - l.length)

end ReplicatePrefix

section EvenBlock

private noncomputable def evenBlock (m : ℕ) : List ℝ :=
  (List.replicate (2 ^ (2 * (m + 1) ^ 2)) [(2 : ℝ)⁻¹ ^ (m + 1), -((2 : ℝ)⁻¹ ^ (m + 1))]).flatten

private lemma evenBlock_length_pos (m : ℕ) : 0 < (evenBlock m).length := by
  simp [evenBlock, List.length_flatten]

private lemma evenBlock_sum_odd (m k : ℕ) (hk : Odd k) :
    ((evenBlock m).map (· ^ k)).sum = 0 := by
  unfold evenBlock
  rw [sum_map_replicate_flatten]
  have hpair : ([(2 : ℝ)⁻¹ ^ (m + 1), -((2 : ℝ)⁻¹ ^ (m + 1))].map (· ^ k)).sum = 0 := by
    simp [hk.neg_pow]
  rw [hpair, mul_zero]

private lemma evenBlock_take_abs_le (m k : ℕ) (hk : Odd k) (j : ℕ) :
    |(((evenBlock m).take j).map (· ^ k)).sum| ≤ (2 : ℝ)⁻¹ ^ m := by
  unfold evenBlock
  have h0 : 0 ≤ (2 : ℝ)⁻¹ ^ m := by positivity
  have hpair : ([(2 : ℝ)⁻¹ ^ (m + 1), -((2 : ℝ)⁻¹ ^ (m + 1))].map (· ^ k)).sum = 0 := by
    simp [hk.neg_pow]
  refine abs_sum_map_take_replicate_flatten _ _ _ _ h0 hpair ?_ j
  intro j'
  rcases j' with _ | _ | _
  · simp
  · have hpow : ((2 : ℝ)⁻¹ ^ (m + 1)) ^ k ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) hk.pos.ne'
    have hm : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)
    have htake1 : (([(2 : ℝ)⁻¹ ^ (m + 1), -((2 : ℝ)⁻¹ ^ (m + 1))].take 1).map (· ^ k)).sum =
        ((2 : ℝ)⁻¹ ^ (m + 1)) ^ k := by simp
    rw [htake1, abs_of_nonneg (by positivity)]
    exact le_trans hpow hm
  · simp [hk.neg_pow]

private lemma evenBlock_sum_even (m k : ℕ) (hk : Even k) (hkm : k ≤ 2 * (m + 1)) :
    1 ≤ ((evenBlock m).map (· ^ k)).sum := by
  unfold evenBlock
  rw [sum_map_replicate_flatten]
  have hpair : ([(2 : ℝ)⁻¹ ^ (m + 1), -((2 : ℝ)⁻¹ ^ (m + 1))].map (· ^ k)).sum =
      2 * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ k := by
    simp [hk.neg_pow, two_mul]
  rw [hpair]
  have hle : (2 : ℝ)⁻¹ ^ (2 * (m + 1) ^ 2) ≤ ((2 : ℝ)⁻¹ ^ (m + 1)) ^ k := by
    rw [← pow_mul]
    refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
    have : (m + 1) * k ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul_left _ hkm
    linarith [sq (m + 1)]
  have hR : (2 : ℝ) ^ (2 * (m + 1) ^ 2) * (2 : ℝ)⁻¹ ^ (2 * (m + 1) ^ 2) = 1 := by
    rw [← mul_pow]
    norm_num
  have hprod : 1 ≤ (2 : ℝ) ^ (2 * (m + 1) ^ 2) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ k := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (2 * (m + 1) ^ 2) * (2 : ℝ)⁻¹ ^ (2 * (m + 1) ^ 2) := hR.symm
      _ ≤ (2 : ℝ) ^ (2 * (m + 1) ^ 2) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ k :=
        mul_le_mul_of_nonneg_left hle (by positivity)
  push_cast
  linarith

end EvenBlock

section OddBlock

private noncomputable def oddGadget (M r₀ : ℕ) (hr₀ : r₀ < M) :
    (c : ℕ → ℤ) ×' {D : ℕ // 0 < D ∧
      ∀ r < M, ∑ i ∈ Finset.Icc 1 M, (c i : ℝ) * (i : ℝ) ^ (2 * r + 1) =
        if r = r₀ then (D : ℝ) else 0} :=
  ⟨Classical.choose (exists_int_moment_weights M r₀ hr₀),
   ⟨Classical.choose (Classical.choose_spec (exists_int_moment_weights M r₀ hr₀)),
    Classical.choose_spec (Classical.choose_spec (exists_int_moment_weights M r₀ hr₀))⟩⟩

private noncomputable def oddUnit (M : ℕ) (c : ℕ → ℤ) (ε : ℝ) : List ℝ :=
  ((List.range M).map (· + 1)).flatMap fun i =>
    List.replicate (c i).natAbs ((c i).sign * ε * (i : ℝ))

private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_map_range_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (M : ℕ) (g : ℕ → α) :
    ((List.range M).map (fun x => g (x + 1))).sum = ∑ i ∈ Finset.Icc 1 M, g i := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [List.range_succ, List.map_append, List.sum_append, ih, hIcc, Finset.sum_insert hnot]
      simp [add_comm]

private lemma mem_map_range_succ_iff (M i : ℕ) :
    i ∈ (List.range M).map (· + 1) ↔ i ∈ Finset.Icc 1 M := by
  simp only [List.mem_map, List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro ⟨h1, h2⟩
    exact ⟨i - 1, by omega, by omega⟩

private lemma oddUnit_sum_odd (M : ℕ) (c : ℕ → ℤ) (ε : ℝ) (k : ℕ) (hk : Odd k) :
    ((oddUnit M c ε).map (· ^ k)).sum =
      ε ^ k * ∑ i ∈ Finset.Icc 1 M, (c i : ℝ) * (i : ℝ) ^ k := by
  unfold oddUnit
  rw [sum_map_flatMap]
  have h1 : (((List.range M).map (· + 1)).map (fun i =>
      ((List.replicate (c i).natAbs ((c i).sign * ε * (i : ℝ))).map (· ^ k)).sum)).sum =
      ∑ i ∈ Finset.Icc 1 M, ((c i).natAbs : ℝ) * ((c i).sign * ε * (i : ℝ)) ^ k := by
    rw [List.map_map]
    simp only [Function.comp_def, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    exact sum_map_range_succ_eq_sum_Icc M (fun i => ((c i).natAbs : ℝ) * ((c i).sign * ε * (i : ℝ)) ^ k)
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsign : ((c i).sign : ℝ) ^ k = (c i).sign := by
    rcases Int.sign_trichotomy (c i) with hs | hs | hs
    · simp [hs]
    · simp [hs, hk.pos.ne']
    · rw [hs]
      simp [hk.neg_pow]
  have hcast : ((c i).natAbs : ℝ) * ((c i).sign : ℝ) = (c i : ℝ) := by
    have hZ : ((c i).natAbs : ℤ) * (c i).sign = c i := by
      rw [mul_comm]
      exact Int.sign_mul_natAbs (c i)
    have h1 : ((c i).natAbs : ℝ) = (((c i).natAbs : ℤ) : ℝ) := rfl
    rw [h1, ← Int.cast_mul, hZ]
  calc
    ((c i).natAbs : ℝ) * ((c i).sign * ε * (i : ℝ)) ^ k
        = ((c i).natAbs : ℝ) * ((c i).sign : ℝ) ^ k * ε ^ k * (i : ℝ) ^ k := by ring
    _ = ((c i).natAbs : ℝ) * ((c i).sign : ℝ) * ε ^ k * (i : ℝ) ^ k := by rw [hsign]
    _ = (c i : ℝ) * ε ^ k * (i : ℝ) ^ k := by rw [hcast]
    _ = ε ^ k * ((c i : ℝ) * (i : ℝ) ^ k) := by ring

private lemma oddUnit_length (M : ℕ) (c : ℕ → ℤ) (ε : ℝ) :
    (oddUnit M c ε).length = ∑ i ∈ Finset.Icc 1 M, (c i).natAbs := by
  unfold oddUnit
  rw [List.length_flatMap, List.map_map]
  simp only [Function.comp_def, List.length_replicate]
  exact sum_map_range_succ_eq_sum_Icc M (fun i => (c i).natAbs)

private lemma oddUnit_elem_abs_le (M : ℕ) (c : ℕ → ℤ) (ε : ℝ) (hε : 0 ≤ ε)
    {z : ℝ} (hz : z ∈ oddUnit M c ε) : |z| ≤ ε * (M : ℝ) := by
  unfold oddUnit at hz
  rw [List.mem_flatMap] at hz
  rcases hz with ⟨i, hi, hzi⟩
  rw [mem_map_range_succ_iff, Finset.mem_Icc] at hi
  rw [List.mem_replicate] at hzi
  rcases hzi with ⟨_, rfl⟩
  have hsign : |((c i).sign : ℝ)| ≤ 1 := by
    rcases Int.sign_trichotomy (c i) with hs | hs | hs <;> simp [hs]
  have hiM : (i : ℝ) ≤ M := Nat.cast_le.mpr hi.2
  have habs_eps : |ε| = ε := abs_of_nonneg hε
  have habs_i : |(i : ℝ)| = (i : ℝ) := abs_of_nonneg (Nat.cast_nonneg i)
  calc
    |((c i).sign : ℝ) * ε * (i : ℝ)|
        = |((c i).sign : ℝ)| * |ε| * |(i : ℝ)| := by rw [abs_mul, abs_mul]
    _ = |((c i).sign : ℝ)| * ε * (i : ℝ) := by rw [habs_eps, habs_i]
    _ ≤ 1 * ε * (M : ℝ) := by gcongr
    _ = ε * (M : ℝ) := by rw [one_mul]

private lemma abs_sum_map_le_length_mul (l : List ℝ) (f : ℝ → ℝ) (B : ℝ)
    (helem : ∀ z ∈ l, |f z| ≤ B) :
    |(l.map f).sum| ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : |f a| ≤ B := helem a (by simp)
      have ht : |(t.map f).sum| ≤ (t.length : ℝ) * B := ih fun z hz => helem z (by simp [hz])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        |f a + (t.map f).sum| ≤ |f a| + |(t.map f).sum| := abs_add_le _ _
        _ ≤ B + (t.length : ℝ) * B := add_le_add ha ht
        _ = ((t.length : ℝ) + 1) * B := by ring

private lemma abs_sum_map_take_bound (l : List ℝ) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (helem : ∀ z ∈ l, |z ^ k| ≤ B) :
    ∀ j, |((l.take j).map (· ^ k)).sum| ≤ (l.length : ℝ) * B := by
  intro j
  have h1 := abs_sum_map_le_length_mul (l.take j) (· ^ k) B
    fun z hz => helem z (List.mem_of_mem_take hz)
  have h2 : ((l.take j).length : ℝ) ≤ (l.length : ℝ) := by
    rw [List.length_take]
    exact_mod_cast Nat.min_le_right j l.length
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hB)

open Classical in
private noncomputable def oddBlock (S : Set ℕ) (m : ℕ) : List ℝ :=
  let a := (Nat.unpair m).1
  if h : 0 < a ∧ Odd a ∧ a ∉ S then
    let M := max (m + 1) (a + 1)
    let r₀ := a / 2
    have hr₀ : r₀ < M := by
      have : a / 2 < a := Nat.div_lt_self h.1 (by norm_num)
      omega
    let g := oddGadget M r₀ hr₀
    let c := g.1
    let L₀ : ℕ := ∑ i ∈ Finset.Icc 1 M, (c i).natAbs
    let ε : ℝ := min ((M : ℝ)⁻¹) (((2 : ℝ)⁻¹ ^ m) / (((L₀ : ℝ) + 1) * ((M : ℝ) + 1)))
    let D := g.2.1
    let R : ℕ := Nat.ceil (((D : ℝ) * ε ^ a)⁻¹) + 1
    (List.replicate R (oddUnit M c ε)).flatten
  else
    []

open Classical in
private lemma oddBlock_eq_nil_of_not (S : Set ℕ) (m : ℕ)
    (h : ¬ (0 < (Nat.unpair m).1 ∧ Odd (Nat.unpair m).1 ∧ (Nat.unpair m).1 ∉ S)) :
    oddBlock S m = [] := by
  simp [oddBlock, h]

private lemma oddBlock_sum_of_ne (S : Set ℕ) (m k : ℕ) (hk_odd : Odd k) (hkm : k ≤ m)
    (hk_ne : k ≠ (Nat.unpair m).1) :
    ((oddBlock S m).map (· ^ k)).sum = 0 := by
  by_cases h : 0 < (Nat.unpair m).1 ∧ Odd (Nat.unpair m).1 ∧ (Nat.unpair m).1 ∉ S
  · unfold oddBlock
    rw [dif_pos h]
    dsimp only
    rw [sum_map_replicate_flatten, oddUnit_sum_odd _ _ _ k hk_odd]
    set a := (Nat.unpair m).1
    set M := max (m + 1) (a + 1)
    set r₀ := a / 2
    have hr₀ : r₀ < M := by
      have : a / 2 < a := Nat.div_lt_self h.1 (by norm_num)
      omega
    have hk_eq : k = 2 * (k / 2) + 1 := by
      obtain ⟨t, ht⟩ := hk_odd
      omega
    have hkr_lt : k / 2 < M := by omega
    have hkr_ne : k / 2 ≠ r₀ := by
      intro heq
      apply hk_ne
      obtain ⟨ta, hta⟩ := h.2.1
      omega
    have hspec := (oddGadget M r₀ hr₀).2.2.2 (k / 2) hkr_lt
    rw [if_neg hkr_ne] at hspec
    have hpow : ∀ i, (i : ℝ) ^ k = (i : ℝ) ^ (2 * (k / 2) + 1) := fun i => by rw [← hk_eq]
    simp_rw [hpow]
    rw [hspec, mul_zero, mul_zero]
  · rw [oddBlock_eq_nil_of_not S m h]
    simp

private lemma oddBlock_take_abs_le_of_ne (S : Set ℕ) (m k : ℕ) (hk_odd : Odd k) (hkm : k ≤ m)
    (hk_ne : k ≠ (Nat.unpair m).1) (j : ℕ) :
    |(((oddBlock S m).take j).map (· ^ k)).sum| ≤ (2 : ℝ)⁻¹ ^ m := by
  by_cases h : 0 < (Nat.unpair m).1 ∧ Odd (Nat.unpair m).1 ∧ (Nat.unpair m).1 ∉ S
  · unfold oddBlock
    rw [dif_pos h]
    dsimp only
    set a := (Nat.unpair m).1
    set M := max (m + 1) (a + 1)
    set r₀ := a / 2
    have hr₀ : r₀ < M := by
      have : a / 2 < a := Nat.div_lt_self h.1 (by norm_num)
      omega
    set g := oddGadget M r₀ hr₀
    set c := g.1
    set L₀ : ℕ := ∑ i ∈ Finset.Icc 1 M, (c i).natAbs
    set ε : ℝ := min ((M : ℝ)⁻¹) (((2 : ℝ)⁻¹ ^ m) / (((L₀ : ℝ) + 1) * ((M : ℝ) + 1)))
    have hε_pos : 0 < ε := by
      have hM_pos : (0 : ℝ) < M := by positivity
      positivity
    have hεM_le1 : ε * (M : ℝ) ≤ 1 := by
      have h1 : ε ≤ (M : ℝ)⁻¹ := min_le_left _ _
      have hM_pos : (0 : ℝ) < M := by positivity
      calc
        ε * (M : ℝ) ≤ (M : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    have hunit_sum : ((oddUnit M c ε).map (· ^ k)).sum = 0 := by
      rw [oddUnit_sum_odd _ _ _ k hk_odd]
      have hk_eq : k = 2 * (k / 2) + 1 := by
        obtain ⟨t, ht⟩ := hk_odd
        omega
      have hkr_lt : k / 2 < M := by omega
      have hkr_ne : k / 2 ≠ r₀ := by
        intro heq
        apply hk_ne
        obtain ⟨ta, hta⟩ := h.2.1
        omega
      have hspec := g.2.2.2 (k / 2) hkr_lt
      rw [if_neg hkr_ne] at hspec
      have hpow : ∀ i, (i : ℝ) ^ k = (i : ℝ) ^ (2 * (k / 2) + 1) := fun i => by rw [← hk_eq]
      simp_rw [hpow]
      rw [hspec, mul_zero]
    have hbound : (L₀ : ℝ) * (ε * (M : ℝ)) ≤ (2 : ℝ)⁻¹ ^ m := by
      have h2 : ε ≤ ((2 : ℝ)⁻¹ ^ m) / (((L₀ : ℝ) + 1) * ((M : ℝ) + 1)) := min_le_right _ _
      have hden_pos : (0 : ℝ) < ((L₀ : ℝ) + 1) * ((M : ℝ) + 1) := by positivity
      have hL0 : (L₀ : ℝ) ≤ (L₀ : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hM0 : (M : ℝ) ≤ (M : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      calc
        (L₀ : ℝ) * (ε * (M : ℝ))
            ≤ (L₀ : ℝ) * ((((2 : ℝ)⁻¹ ^ m) / (((L₀ : ℝ) + 1) * ((M : ℝ) + 1))) * (M : ℝ)) := by
              gcongr
        _ = ((2 : ℝ)⁻¹ ^ m) * (((L₀ : ℝ) * (M : ℝ)) / (((L₀ : ℝ) + 1) * ((M : ℝ) + 1))) := by ring
        _ ≤ ((2 : ℝ)⁻¹ ^ m) * 1 := by
              gcongr
              rw [div_le_one hden_pos]
              exact mul_le_mul hL0 hM0 (by positivity) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ m := mul_one _
    refine abs_sum_map_take_replicate_flatten _ _ _ _ (by positivity) hunit_sum ?_ j
    intro j'
    have helem : ∀ z ∈ oddUnit M c ε, |z ^ k| ≤ ε * (M : ℝ) := by
      intro z hz
      have hz' : |z| ≤ ε * (M : ℝ) := oddUnit_elem_abs_le M c ε hε_pos.le hz
      rw [abs_pow]
      calc
        |z| ^ k ≤ (ε * (M : ℝ)) ^ k := pow_le_pow_left₀ (abs_nonneg z) hz' k
        _ ≤ ε * (M : ℝ) := pow_le_of_le_one (by positivity) hεM_le1 hk_odd.pos.ne'
    have htake := abs_sum_map_take_bound (oddUnit M c ε) k (ε * (M : ℝ)) (by positivity) helem j'
    rw [oddUnit_length] at htake
    exact le_trans htake hbound
  · rw [oddBlock_eq_nil_of_not S m h]
    simp

private lemma one_le_ceil_add_one_mul (x : ℝ) (hx : 0 < x) :
    1 ≤ ((Nat.ceil x⁻¹ + 1 : ℕ) : ℝ) * x := by
  have h1 : x⁻¹ ≤ ((Nat.ceil x⁻¹ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil x⁻¹
    push_cast
    linarith
  calc
    (1 : ℝ) = x⁻¹ * x := (inv_mul_cancel₀ hx.ne').symm
    _ ≤ ((Nat.ceil x⁻¹ + 1 : ℕ) : ℝ) * x := mul_le_mul_of_nonneg_right h1 hx.le

private lemma oddBlock_sum_target (S : Set ℕ) (m k : ℕ)
    (hk_pos : 0 < k) (hk_odd : Odd k) (hk_not : k ∉ S)
    (hk_eq : (Nat.unpair m).1 = k) :
    1 ≤ ((oddBlock S m).map (· ^ k)).sum := by
  have h : 0 < (Nat.unpair m).1 ∧ Odd (Nat.unpair m).1 ∧ (Nat.unpair m).1 ∉ S := by
    rw [hk_eq]
    exact ⟨hk_pos, hk_odd, hk_not⟩
  unfold oddBlock
  rw [dif_pos h]
  dsimp only
  rw [sum_map_replicate_flatten, oddUnit_sum_odd _ _ _ k hk_odd]
  have hr₀ : (Nat.unpair m).1 / 2 < max (m + 1) ((Nat.unpair m).1 + 1) := by
    have : (Nat.unpair m).1 / 2 < (Nat.unpair m).1 := Nat.div_lt_self h.1 (by norm_num)
    omega
  have hka : k = 2 * ((Nat.unpair m).1 / 2) + 1 := by
    obtain ⟨t, ht⟩ := h.2.1
    omega
  have hspec := (oddGadget (max (m + 1) ((Nat.unpair m).1 + 1)) ((Nat.unpair m).1 / 2) hr₀).2.2.2
    ((Nat.unpair m).1 / 2) hr₀
  rw [if_pos rfl] at hspec
  have hpow : ∀ i, (i : ℝ) ^ k = (i : ℝ) ^ (2 * ((Nat.unpair m).1 / 2) + 1) := fun i => by rw [← hka]
  simp_rw [hpow]
  have ha_eq : (Nat.unpair m).1 = 2 * ((Nat.unpair m).1 / 2) + 1 := by
    obtain ⟨t, ht⟩ := h.2.1
    omega
  rw [hspec, mul_comm _ (((oddGadget _ _ hr₀).2.1 : ℕ) : ℝ)]
  conv in _ ^ (Nat.unpair m).1 => rhs; rw [ha_eq]
  have hD_pos : (0 : ℝ) < ((oddGadget (max (m + 1) ((Nat.unpair m).1 + 1)) ((Nat.unpair m).1 / 2) hr₀).2.1 : ℝ) :=
    Nat.cast_pos.mpr (oddGadget _ _ hr₀).2.2.1
  have hM_pos : (0 : ℝ) < ((max (m + 1) ((Nat.unpair m).1 + 1) : ℕ) : ℝ) := by positivity
  exact one_le_ceil_add_one_mul _ (by positivity)

end OddBlock

section MainConstruction

private noncomputable def mainBlock (S : Set ℕ) (m : ℕ) : List ℝ :=
  evenBlock m ++ oddBlock S m

private lemma mainBlock_length_pos (S : Set ℕ) (m : ℕ) : 0 < (mainBlock S m).length := by
  simp [mainBlock]
  exact Or.inl (evenBlock_length_pos m)

private lemma mainBlock_sum_even (S : Set ℕ) (m k : ℕ) (hk : Even k) (hkm : k ≤ 2 * (m + 1)) :
    1 ≤ ((mainBlock S m).map (· ^ k)).sum := by
  rw [mainBlock, List.map_append, List.sum_append]
  have h1 : 1 ≤ ((evenBlock m).map (· ^ k)).sum := evenBlock_sum_even m k hk hkm
  have h2 : 0 ≤ ((oddBlock S m).map (· ^ k)).sum := by
    apply List.sum_nonneg
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨z, _, rfl⟩
    exact hk.pow_nonneg z
  linarith

private lemma mainBlock_sum_odd_ne (S : Set ℕ) (m k : ℕ) (hk_odd : Odd k) (hkm : k ≤ m)
    (hk_ne : k ≠ (Nat.unpair m).1) :
    ((mainBlock S m).map (· ^ k)).sum = 0 := by
  rw [mainBlock, List.map_append, List.sum_append, evenBlock_sum_odd m k hk_odd,
    oddBlock_sum_of_ne S m k hk_odd hkm hk_ne, zero_add]

private lemma mainBlock_take_abs_le_of_ne (S : Set ℕ) (m k : ℕ) (hk_odd : Odd k) (hkm : k ≤ m)
    (hk_ne : k ≠ (Nat.unpair m).1) (j : ℕ) :
    |(((mainBlock S m).take j).map (· ^ k)).sum| ≤ (2 : ℝ)⁻¹ ^ m := by
  rw [mainBlock, List.take_append]
  by_cases hj : j ≤ (evenBlock m).length
  · rw [Nat.sub_eq_zero_of_le hj, List.take_zero, List.append_nil]
    exact evenBlock_take_abs_le m k hk_odd j
  · have hj' : (evenBlock m).length ≤ j := le_of_not_ge hj
    rw [List.take_of_length_le hj', List.map_append, List.sum_append,
      evenBlock_sum_odd m k hk_odd, zero_add]
    exact oddBlock_take_abs_le_of_ne S m k hk_odd hkm hk_ne (j - (evenBlock m).length)

private lemma mainBlock_sum_odd_target (S : Set ℕ) (m k : ℕ)
    (hk_pos : 0 < k) (hk_odd : Odd k) (hk_not : k ∉ S)
    (hk_eq : (Nat.unpair m).1 = k) :
    1 ≤ ((mainBlock S m).map (· ^ k)).sum := by
  rw [mainBlock, List.map_append, List.sum_append, evenBlock_sum_odd m k hk_odd, zero_add]
  exact oddBlock_sum_target S m k hk_pos hk_odd hk_not hk_eq

end MainConstruction

end OMA.S_mo_342932.Proof

theorem OMA.solution : type_of% @OMA.S_mo_342932.main := by
  classical
  intro S hS
  let B := OMA.S_mo_342932.Proof.mainBlock S
  have hB : ∀ m, 0 < (B m).length := OMA.S_mo_342932.Proof.mainBlock_length_pos S
  let x : ℕ → ℝ := OMA.S_mo_342932.Proof.blockSeq B
  refine ⟨x, fun k hk_pos => ⟨?_, ?_⟩⟩
  · -- Direction 1: SeriesConverges x k → k ∈ S
    intro hconv
    by_contra hk_not
    rcases hconv with ⟨L, hL⟩
    rw [Metric.tendsto_atTop] at hL
    rcases hL 1 zero_lt_one with ⟨N₀, hN₀⟩
    have h_unbounded : ∃ N ≥ N₀, L + 1 ≤ ∑ n ∈ Finset.range N, x n ^ k := by
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · -- Case k even
        have hk_nonneg : ∀ n, 0 ≤ x n ^ k := fun n => hk_even.pow_nonneg (x n)
        let M₀ := max k N₀
        let T := Nat.ceil (max L 0) + 2
        have hstep : ∀ t : ℕ, (t : ℝ) ≤ ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B (M₀ + t)), x n ^ k := by
          intro t
          induction t with
          | zero =>
              simpa using Finset.sum_nonneg fun n _ => hk_nonneg n
          | succ t ih =>
              rw [← Nat.add_assoc, OMA.S_mo_342932.Proof.blockLen_succ, Finset.sum_range_add]
              have hblock : 1 ≤ ((B (M₀ + t)).map (· ^ k)).sum :=
                OMA.S_mo_342932.Proof.mainBlock_sum_even S (M₀ + t) k hk_even (by omega)
              have hrest : ((B (M₀ + t)).map (· ^ k)).sum =
                  ∑ j ∈ Finset.range (B (M₀ + t)).length, x (OMA.S_mo_342932.Proof.blockLen B (M₀ + t) + j) ^ k := by
                have hlen := OMA.S_mo_342932.Proof.sum_range_blockLen_add B hB (· ^ k) (M₀ + t) (B (M₀ + t)).length le_rfl
                rw [List.take_length] at hlen
                rw [Finset.sum_range_add] at hlen
                linarith
              push_cast
              linarith
        refine ⟨OMA.S_mo_342932.Proof.blockLen B (M₀ + T), ?_, ?_⟩
        · exact le_trans (le_max_right k N₀) (le_trans (Nat.le_add_right M₀ T)
            (OMA.S_mo_342932.Proof.le_blockLen B hB (M₀ + T)))
        · have h1 := hstep T
          have h2 : L + 1 ≤ (T : ℝ) := by
            have := Nat.le_ceil (max L 0)
            have : L ≤ max L 0 := le_max_left _ _
            push_cast [T]
            linarith
          exact le_trans h2 h1
      · -- Case k odd and k ∉ S
        let m₀ := max k N₀
        have hmono : ∀ m ≥ m₀,
            ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m), x n ^ k ≤
            ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B (m + 1)), x n ^ k := by
          intro m hm
          rw [OMA.S_mo_342932.Proof.blockLen_succ]
          have hadd := OMA.S_mo_342932.Proof.sum_range_blockLen_add B hB (· ^ k) m (B m).length le_rfl
          rw [List.take_length] at hadd
          have hnonneg : 0 ≤ ((B m).map (· ^ k)).sum := by
            by_cases heq : (Nat.unpair m).1 = k
            · exact le_trans zero_le_one
                (OMA.S_mo_342932.Proof.mainBlock_sum_odd_target S m k hk_pos hk_odd hk_not heq)
            · rw [OMA.S_mo_342932.Proof.mainBlock_sum_odd_ne S m k hk_odd (by omega) (Ne.symm heq)]
          linarith
        have hinc : ∀ m ≥ m₀, (Nat.unpair m).1 = k →
            ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m), x n ^ k + 1 ≤
            ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B (m + 1)), x n ^ k := by
          intro m hm heq
          rw [OMA.S_mo_342932.Proof.blockLen_succ]
          have hadd := OMA.S_mo_342932.Proof.sum_range_blockLen_add B hB (· ^ k) m (B m).length le_rfl
          rw [List.take_length] at hadd
          have h1 := OMA.S_mo_342932.Proof.mainBlock_sum_odd_target S m k hk_pos hk_odd hk_not heq
          linarith
        have hmono_le : ∀ m₁ m₂, m₀ ≤ m₁ → m₁ ≤ m₂ →
            ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m₁), x n ^ k ≤
            ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m₂), x n ^ k := by
          intro m₁ m₂ hm₁ hle
          induction hle with
          | refl => exact le_rfl
          | @step m hm_le ih =>
              exact le_trans ih (hmono m (le_trans hm₁ hm_le))
        let S₀ := ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m₀), x n ^ k
        have hstep_exists : ∀ t : ℕ, ∃ m ≥ m₀,
            S₀ + (t : ℝ) ≤ ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m), x n ^ k := by
          intro t
          induction t with
          | zero =>
              exact ⟨m₀, le_rfl, by simp [S₀]⟩
          | succ t ih =>
              rcases ih with ⟨m, hm, ihm⟩
              let m' := Nat.pair k (m + 1)
              have hm_lt : m < m' := lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.right_le_pair k (m + 1))
              have hm'₀ : m₀ ≤ m' := le_trans hm hm_lt.le
              have hle1 : ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m), x n ^ k ≤
                  ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m'), x n ^ k :=
                hmono_le m m' hm hm_lt.le
              have hle2 := hinc m' hm'₀ (by simp [m', Nat.unpair_pair])
              refine ⟨m' + 1, le_trans hm'₀ (Nat.le_succ m'), ?_⟩
              push_cast
              linarith
        let T := Nat.ceil (max (L + 1 - S₀) 0)
        rcases hstep_exists T with ⟨m, hm, hm_sum⟩
        refine ⟨OMA.S_mo_342932.Proof.blockLen B m, ?_, ?_⟩
        · exact le_trans (le_max_right k N₀) (le_trans hm (OMA.S_mo_342932.Proof.le_blockLen B hB m))
        · have hT : L + 1 - S₀ ≤ (T : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
          linarith
    rcases h_unbounded with ⟨N, hN, hge⟩
    have hdist := hN₀ N hN
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  · -- Direction 2: k ∈ S → SeriesConverges x k
    intro hk_mem
    have hk_odd : Odd k := (hS k hk_mem).2
    let L₀ := ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B k), x n ^ k
    refine ⟨L₀, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    let m₁ := max k m₀
    refine ⟨OMA.S_mo_342932.Proof.blockLen B m₁, fun N hN => ?_⟩
    rcases OMA.S_mo_342932.Proof.exists_block_split B hB hN with ⟨m, j, hm₁_le, hj_lt, rfl⟩
    have hkm : k ≤ m := le_trans (le_max_left k m₀) hm₁_le
    have hblock_zero : ∀ m' ≥ k,
        ∑ n ∈ Finset.range (OMA.S_mo_342932.Proof.blockLen B m'), x n ^ k = L₀ := by
      intro m' hm'
      induction m', hm' using Nat.le_induction with
      | base => rfl
      | @succ m' hm' ih =>
          rw [OMA.S_mo_342932.Proof.blockLen_succ]
          have hadd := OMA.S_mo_342932.Proof.sum_range_blockLen_add B hB (· ^ k) m' (B m').length le_rfl
          rw [List.take_length] at hadd
          have hzero : ((B m').map (· ^ k)).sum = 0 := by
            by_cases hcond : 0 < (Nat.unpair m').1 ∧ Odd (Nat.unpair m').1 ∧ (Nat.unpair m').1 ∉ S
            · have hne : k ≠ (Nat.unpair m').1 := by
                intro heq
                rw [← heq] at hcond
                exact hcond.2.2 hk_mem
              exact OMA.S_mo_342932.Proof.mainBlock_sum_odd_ne S m' k hk_odd hm' hne
            · dsimp only [B]
              rw [OMA.S_mo_342932.Proof.mainBlock, List.map_append, List.sum_append,
                OMA.S_mo_342932.Proof.evenBlock_sum_odd m' k hk_odd,
                OMA.S_mo_342932.Proof.oddBlock_eq_nil_of_not S m' hcond]
              simp
          linarith
    have hsum_eq := OMA.S_mo_342932.Proof.sum_range_blockLen_add B hB (· ^ k) m j hj_lt.le
    rw [hblock_zero m hkm] at hsum_eq
    have htake_le : |(((B m).take j).map (· ^ k)).sum| ≤ (2 : ℝ)⁻¹ ^ m := by
      by_cases hcond : 0 < (Nat.unpair m).1 ∧ Odd (Nat.unpair m).1 ∧ (Nat.unpair m).1 ∉ S
      · have hne : k ≠ (Nat.unpair m).1 := by
          intro heq
          rw [← heq] at hcond
          exact hcond.2.2 hk_mem
        exact OMA.S_mo_342932.Proof.mainBlock_take_abs_le_of_ne S m k hk_odd hkm hne j
      · dsimp only [B]
        rw [OMA.S_mo_342932.Proof.mainBlock, List.take_append]
        by_cases hj' : j ≤ (OMA.S_mo_342932.Proof.evenBlock m).length
        · rw [Nat.sub_eq_zero_of_le hj', List.take_zero, List.append_nil]
          exact OMA.S_mo_342932.Proof.evenBlock_take_abs_le m k hk_odd j
        · have hj'' : (OMA.S_mo_342932.Proof.evenBlock m).length ≤ j := le_of_not_ge hj'
          rw [List.take_of_length_le hj'', List.map_append, List.sum_append,
            OMA.S_mo_342932.Proof.evenBlock_sum_odd m k hk_odd,
            OMA.S_mo_342932.Proof.oddBlock_eq_nil_of_not S m hcond]
          simp
    have hm_pow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ m₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_right k m₀) hm₁_le)
    rw [Real.dist_eq, hsum_eq, add_sub_cancel_left]
    exact lt_of_le_of_lt (le_trans htake_le hm_pow) hm₀
