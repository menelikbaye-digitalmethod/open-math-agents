import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1`

Proves Terras's exact parity-vector affine formula
`T^[m](2^m * q + b) = 3 ^ (#{i < m | T^[i] b % 2 = 1}) * q + T^[m] b`
by induction on `m`, then applies it with `q = n / 2^m`, `b = n % 2^m` and bridges from `T` back
to the original Collatz map `f` via `accelerated_or_descent`.
-/

private lemma terras_affine (T : ℕ → ℕ)
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2) :
    ∀ m q b : ℕ,
      T^[m] (2 ^ m * q + b) =
        3 ^ ((Finset.range m).filter (fun i => T^[i] b % 2 = 1)).card * q + T^[m] b := by
  intro m
  induction m with
  | zero =>
    intro q b
    simp
  | succ m ih =>
    intro q b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hpow : 2 ^ (m + 1) * q + b = 2 ^ m * (2 * q) + b := by ring
    rw [hpow, ih (2 * q) b, Finset.range_add_one, Finset.filter_insert]
    set s := (Finset.range m).filter (fun i => T^[i] b % 2 = 1)
    have hnotin : m ∉ s := by
      simp [s, Finset.mem_filter, Finset.mem_range]
    set A := 3 ^ s.card * q
    set y := T^[m] b
    have hA : 3 ^ s.card * (2 * q) = 2 * A := by dsimp [A]; ring
    have h3A : 3 ^ (s.card + 1) * q = 3 * A := by dsimp [A]; rw [pow_succ]; ring
    rw [hA, hT (2 * A + y), hT y]
    have hmod : (2 * A + y) % 2 = y % 2 := by omega
    rw [hmod]
    by_cases hy : y % 2 = 0
    · simp only [hy, ↓reduceIte]
      change (2 * A + y) / 2 = A + y / 2
      omega
    · have hy1 : y % 2 = 1 := by omega
      simp only [hy1, ↓reduceIte, Finset.card_insert_of_notMem hnotin]
      rw [h3A]
      change (3 * (2 * A + y) + 1) / 2 = 3 * A + (3 * y + 1) / 2
      omega

theorem OMA.solution :
    OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro T hT m n hn hdrop hslope
  have hdiv : n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := (Nat.div_add_mod n (2 ^ m)).symm
  have hTm : T^[m] n < n := by
    calc T^[m] n
        = T^[m] (2 ^ m * (n / 2 ^ m) + n % 2 ^ m) := by rw [← hdiv]
    _ = 3 ^ ((Finset.range m).filter (fun i => T^[i] (n % 2 ^ m) % 2 = 1)).card * (n / 2 ^ m) +
          T^[m] (n % 2 ^ m) := terras_affine T hT m (n / 2 ^ m) (n % 2 ^ m)
    _ ≤ 2 ^ m * (n / 2 ^ m) + T^[m] (n % 2 ^ m) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hslope) _
    _ < 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := Nat.add_lt_add_left hdrop _
    _ = n := hdiv.symm
  obtain hd | ⟨k, hk⟩ := OMA.R_opg_strange_series_R1_H2_R1_H2_R1.accelerated_or_descent T hT n m hn
  · exact hd
  · exact ⟨k, by rwa [hk]⟩
