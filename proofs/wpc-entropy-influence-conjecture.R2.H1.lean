import OMAReductions.R_wpc_entropy_influence_conjecture_R2

/-!
# Low-degree conditional Fourier entropy bound (step H1 of FEI reduction R2)

We prove `OMA.R_wpc_entropy_influence_conjecture_R2.H1` with explicit constant `C₁ = 10`:
for every Boolean function `f : (Fin n → Bool) → Bool` and every coordinate `i : Fin n`,
with `ε = Inf_i(f) = ∑_{S ∌ i} f̂(insert i S)²` and `k₀ = ⌊(1/8) log₂(1 / ε)⌋`,
```
∑_{S ∌ i, |S| ≤ k₀} f̂(insert i S)² · log₂((f̂(S)² + f̂(insert i S)²) / f̂(insert i S)²) ≤ 10 · ε.
```

## Proof outline
1. For `n = m + 1`, define the discrete derivative `h : (Fin m → Bool) → ℝ` by
   `h(y) = (sgn(f(insertNth i false y)) - sgn(f(insertNth i true y))) / 2 ∈ {-1, 0, 1}`.
   Then `ĥ(T) = f̂(insert i (T.map (succAboveEmb i)))` and `E[h²] = ε`.
2. Establish real-valued Fourier analysis on the cube (`avg`, `chi`, `fhat`, `noise ρ`):
   character orthogonality, real Parseval, and the noise semigroup `T_ρ (T_ρ g) = T_{ρ²} g`.
3. Prove Bonami's `(4, 2)` hypercontractivity inequality by induction on `m`:
   for `ρ² = 1/3`, `E[(T_ρ g)⁴] ≤ (E[g²])²`.
4. Duality for `{-1, 0, 1}`-valued functions: using the elementary inequality
   `4 t³ (a b) ≤ a⁴ + 3 t⁴ b²` (for `b ∈ {-1, 0, 1}`) with `a = T_{1/3} h`, `b = h`, and
   `t⁴ = A² / ε`, deduce `A² ≤ ε³`, where `A = ∑_T (1/3)^|T| ĥ(T)²`.
5. Low-degree weight bound: `W_low := ∑_{|T| ≤ k₀} ĥ(T)² ≤ 3^{k₀} A`, whence
   `W_low⁴ ≤ 81^{k₀} A⁴ ≤ 2^{8 k₀} ε⁶ ≤ (1 / ε) · ε⁶ = ε⁵`.
6. Elementary Gibbs inequality (`ln x ≤ x - 1`) gives
   `∑_{|T| ≤ k₀} ĥ(T)² ln((f̂(S)² + ĥ(T)²) / ĥ(T)²) ≤ W_low ln(1 / W_low) ≤ 5 ε`,
   and dividing by `ln 2 > 1 / 2` yields `≤ 10 ε`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR2H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R2

/-- Uniform average over the `m`-dimensional Boolean cube. -/
noncomputable def avg {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, g x) / (2 : ℝ) ^ m

/-- Walsh character indexed by a subset `T ⊆ Fin m`. -/
noncomputable def chi {m : ℕ} (T : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ j ∈ T, sgn (x j)

/-- Fourier coefficient of a real-valued function on the Boolean cube. -/
noncomputable def fhat {m : ℕ} (g : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) : ℝ :=
  avg (fun x => g x * chi T x)

/-- Bonami-Beckner noise operator `T_ρ` on real-valued functions. -/
noncomputable def noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ T : Finset (Fin m), ρ ^ T.card * fhat g T * chi T x

lemma avg_add {m : ℕ} (g₁ g₂ : (Fin m → Bool) → ℝ) :
    avg (fun x => g₁ x + g₂ x) = avg g₁ + avg g₂ := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

lemma avg_sub {m : ℕ} (g₁ g₂ : (Fin m → Bool) → ℝ) :
    avg (fun x => g₁ x - g₂ x) = avg g₁ - avg g₂ := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

lemma avg_const_mul {m : ℕ} (c : ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_nonneg {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ avg g := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun x _ => hg x) (by positivity)

lemma avg_mono {m : ℕ} {g₁ g₂ : (Fin m → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    avg g₁ ≤ avg g₂ := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma avg_const {m : ℕ} (c : ℝ) : avg (m := m) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have h2 : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp [h2]

lemma avg_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    avg F = (avg (fun y => F (Fin.insertNth 0 false y)) +
             avg (fun y => F (Fin.insertNth 0 true y))) / 2 := by
  unfold avg
  rw [sum_insertNth 0, Finset.sum_add_distrib, pow_succ]
  ring

lemma chi_sq {m : ℕ} (T : Finset (Fin m)) (x : Fin m → Bool) :
    chi T x * chi T x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => sgn_mul_self (x j)

lemma chi_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb 0)) (Fin.insertNth 0 b y) = chi T y := by
  unfold chi
  exact prod_map_succAbove 0 T b y

lemma chi_insert_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (insert 0 (T.map (Fin.succAboveEmb 0))) (Fin.insertNth 0 b y) = sgn b * chi T y := by
  unfold chi
  rw [Finset.prod_insert (not_mem_map_succAbove 0 T), Fin.insertNth_apply_same,
    prod_map_succAbove]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

lemma chi_update_not {m : ℕ} (T : Finset (Fin m)) (k : Fin m) (x : Fin m → Bool) :
    chi T (Function.update x k (!x k)) = if k ∈ T then -chi T x else chi T x := by
  unfold chi
  split_ifs with hk
  · rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk]
    rw [Function.update_self, sgn_not]
    have hrest : ∏ j ∈ T.erase k, sgn (Function.update x k (!x k) j) =
        ∏ j ∈ T.erase k, sgn (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    ring
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ k := fun h => hk (h ▸ hj)
    rw [Function.update_of_ne hne]

lemma avg_chi_mul {m : ℕ} (S T : Finset (Fin m)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  split_ifs with hST
  · subst hST
    simp_rw [chi_sq]
    exact avg_const 1
  · have hex : ∃ k : Fin m, (k ∈ S ∧ k ∉ T) ∨ (k ∈ T ∧ k ∉ S) := by
      by_contra h
      push Not at h
      apply hST
      ext k
      exact ⟨(h k).1, (h k).2⟩
    obtain ⟨k, hk⟩ := hex
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun x => Function.update x k (!x k)
        invFun := fun x => Function.update x k (!x k)
        left_inv := fun x => by
          ext j
          by_cases hj : j = k
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        right_inv := fun x => by
          ext j
          by_cases hj : j = k
          · subst hj; simp
          · simp [Function.update_of_ne hj] }
    have hneg : ∀ x : Fin m → Bool,
        chi S (flip x) * chi T (flip x) = -(chi S x * chi T x) := by
      intro x
      change chi S (Function.update x k (!x k)) * chi T (Function.update x k (!x k)) = _
      rw [chi_update_not, chi_update_not]
      rcases hk with ⟨hkS, hkT⟩ | ⟨hkT, hkS⟩
      · simp [hkS, hkT]
      · simp [hkS, hkT]
    have hsum : ∑ x : Fin m → Bool, chi S x * chi T x =
        ∑ x : Fin m → Bool, -(chi S x * chi T x) := by
      rw [← Equiv.sum_comp flip (fun x => chi S x * chi T x)]
      exact Finset.sum_congr rfl fun x _ => hneg x
    rw [Finset.sum_neg_distrib] at hsum
    have hzero : ∑ x : Fin m → Bool, chi S x * chi T x = 0 := by linarith
    unfold avg
    rw [hzero, zero_div]

lemma fhat_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (T.map (Fin.succAboveEmb 0)) =
      fhat (fun y => (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_map0]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma fhat_insert_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) =
      fhat (fun y => (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_insert_map0]
  have h0 : sgn false = 1 := rfl
  have h1 : sgn true = -1 := rfl
  simp_rw [h0, h1]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma noise_insertNth0 {m : ℕ} (ρ : ℝ) (g : (Fin (m + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin m → Bool) :
    noise ρ g (Fin.insertNth 0 b y) =
      noise ρ (fun y => (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2) y +
      ρ * sgn b *
        noise ρ (fun y => (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) y := by
  unfold noise
  rw [sum_finset_split_coord 0, sum_filter_not_mem_eq_map 0, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_map, fhat_map0, chi_map0]
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_insert_of_notMem (not_mem_map_succAbove 0 T), Finset.card_map,
      fhat_insert_map0, chi_insert_map0, pow_succ]
    ring

lemma parseval_real : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    avg (fun x => g x ^ 2) = ∑ T : Finset (Fin m), fhat g T ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty T
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [huniv, Finset.sum_singleton]
    unfold fhat avg chi
    rw [hfun, Finset.sum_singleton, Finset.sum_singleton]
    simp
  | succ m ih =>
    intro g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    rw [avg_insertNth0, sum_finset_split_coord 0, sum_filter_not_mem_eq_map 0,
      Finset.sum_add_distrib]
    have hL : (avg (fun y => g (Fin.insertNth 0 false y) ^ 2) +
        avg (fun y => g (Fin.insertNth 0 true y) ^ 2)) / 2 =
        avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) := by
      rw [← avg_add, ← avg_add]
      unfold avg
      rw [div_right_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [u, v]
      ring
    rw [hL, ih u, ih v]
    congr 1
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [fhat_map0]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [fhat_insert_map0]

lemma fhat_noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) :
    fhat (noise ρ g) S = ρ ^ S.card * fhat g S := by
  change (∑ x : Fin m → Bool, noise ρ g x * chi S x) / (2 : ℝ) ^ m = ρ ^ S.card * fhat g S
  unfold noise
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ T : Finset (Fin m),
      (∑ x : Fin m → Bool, ρ ^ T.card * fhat g T * chi T x * chi S x) / (2 : ℝ) ^ m =
      if T = S then ρ ^ T.card * fhat g T else 0 := by
    intro T
    have hfactor : ∑ x : Fin m → Bool, ρ ^ T.card * fhat g T * chi T x * chi S x =
        (ρ ^ T.card * fhat g T) * ∑ x : Fin m → Bool, chi T x * chi S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hfactor, mul_div_assoc]
    change (ρ ^ T.card * fhat g T) * avg (fun x => chi T x * chi S x) = _
    rw [avg_chi_mul T S]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

lemma noise_comp {m : ℕ} (ρ₁ ρ₂ : ℝ) (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    noise ρ₁ (noise ρ₂ g) x = noise (ρ₁ * ρ₂) g x := by
  change ∑ T : Finset (Fin m), ρ₁ ^ T.card * fhat (noise ρ₂ g) T * chi T x =
    ∑ T : Finset (Fin m), (ρ₁ * ρ₂) ^ T.card * fhat g T * chi T x
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_noise, mul_pow]
  ring

lemma avg_noise_sq {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => noise ρ g x ^ 2) = ∑ T : Finset (Fin m), (ρ ^ 2) ^ T.card * fhat g T ^ 2 := by
  rw [parseval_real]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_noise, mul_pow, ← pow_mul, mul_comm T.card 2, pow_mul]

lemma avg_noise_mul {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => noise ρ g x * g x) = ∑ T : Finset (Fin m), ρ ^ T.card * fhat g T ^ 2 := by
  unfold noise avg
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hfactor : ∑ x : Fin m → Bool, ρ ^ T.card * fhat g T * chi T x * g x =
      (ρ ^ T.card * fhat g T) * ∑ x : Fin m → Bool, g x * chi T x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hfactor, mul_div_assoc]
  change (ρ ^ T.card * fhat g T) * fhat g T = _
  ring

lemma avg_mul_sq_le {m : ℕ} (F G : (Fin m → Bool) → ℝ) :
    avg (fun x => F x * G x) ^ 2 ≤ avg (fun x => F x ^ 2) * avg (fun x => G x ^ 2) := by
  unfold avg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool)) F G
  have hpow : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 2 := by positivity
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs hpow.le

/-- Bonami's `(4, 2)` hypercontractivity inequality: for `ρ² = 1/3`,
`E[(T_ρ g)⁴] ≤ (E[g²])²`. -/
lemma bonami_4_2 : ∀ (m : ℕ) (ρ : ℝ) (_ : ρ ^ 2 = 1 / 3) (g : (Fin m → Bool) → ℝ),
    avg (fun x => noise ρ g x ^ 4) ≤ avg (fun x => g x ^ 2) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro ρ _ g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty T
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    have hval : noise ρ g Fin.elim0 = g Fin.elim0 := by
      unfold noise fhat avg chi
      rw [huniv, Finset.sum_singleton, hfun, Finset.sum_singleton]
      simp
    unfold avg
    rw [hfun, Finset.sum_singleton, Finset.sum_singleton, hval]
    simp
    ring_nf
    exact le_rfl
  | succ m ih =>
    intro ρ hρ g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    let U : (Fin m → Bool) → ℝ := noise ρ u
    let V : (Fin m → Bool) → ℝ := noise ρ v
    have hpt : ∀ y : Fin m → Bool,
        (noise ρ g (Fin.insertNth 0 false y) ^ 4 +
         noise ρ g (Fin.insertNth 0 true y) ^ 4) / 2 ≤
        U y ^ 4 + 2 * (U y ^ 2 * V y ^ 2) + V y ^ 4 := by
      intro y
      rw [noise_insertNth0 ρ g false y, noise_insertNth0 ρ g true y]
      have hf : sgn false = 1 := rfl
      have ht : sgn true = -1 := rfl
      rw [hf, ht]
      change ((U y + ρ * 1 * V y) ^ 4 + (U y + ρ * (-1) * V y) ^ 4) / 2 ≤ _
      have hexp : ((U y + ρ * 1 * V y) ^ 4 + (U y + ρ * (-1) * V y) ^ 4) / 2 =
          U y ^ 4 + 6 * (ρ ^ 2) * (U y ^ 2 * V y ^ 2) + (ρ ^ 2) ^ 2 * V y ^ 4 := by ring
      rw [hexp, hρ]
      nlinarith [sq_nonneg (V y ^ 2)]
    have hL : avg (fun x => noise ρ g x ^ 4) ≤
        avg (fun y => U y ^ 4) + 2 * avg (fun y => U y ^ 2 * V y ^ 2) +
        avg (fun y => V y ^ 4) := by
      rw [avg_insertNth0]
      have havg_eq : (avg (fun y => noise ρ g (Fin.insertNth 0 false y) ^ 4) +
          avg (fun y => noise ρ g (Fin.insertNth 0 true y) ^ 4)) / 2 =
          avg (fun y => (noise ρ g (Fin.insertNth 0 false y) ^ 4 +
            noise ρ g (Fin.insertNth 0 true y) ^ 4) / 2) := by
        unfold avg
        rw [← add_div, div_right_comm, ← Finset.sum_add_distrib, Finset.sum_div]
      rw [havg_eq]
      calc avg (fun y => (noise ρ g (Fin.insertNth 0 false y) ^ 4 +
              noise ρ g (Fin.insertNth 0 true y) ^ 4) / 2)
          ≤ avg (fun y => U y ^ 4 + 2 * (U y ^ 2 * V y ^ 2) + V y ^ 4) := avg_mono hpt
        _ = avg (fun y => U y ^ 4) + 2 * avg (fun y => U y ^ 2 * V y ^ 2) +
            avg (fun y => V y ^ 4) := by
          rw [avg_add, avg_add, avg_const_mul]
    have hU : avg (fun y => U y ^ 4) ≤ avg (fun y => u y ^ 2) ^ 2 := ih ρ hρ u
    have hV : avg (fun y => V y ^ 4) ≤ avg (fun y => v y ^ 2) ^ 2 := ih ρ hρ v
    have hcross_sq : avg (fun y => U y ^ 2 * V y ^ 2) ^ 2 ≤
        (avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2)) ^ 2 := by
      have hcs := avg_mul_sq_le (fun y => U y ^ 2) (fun y => V y ^ 2)
      have hU4 : (fun y => (U y ^ 2) ^ 2) = (fun y => U y ^ 4) := by ext y; ring
      have hV4 : (fun y => (V y ^ 2) ^ 2) = (fun y => V y ^ 4) := by ext y; ring
      rw [hU4, hV4] at hcs
      have hU_nn : 0 ≤ avg (fun y => U y ^ 4) := avg_nonneg fun y => by positivity
      have hV_nn : 0 ≤ avg (fun y => V y ^ 4) := avg_nonneg fun y => by positivity
      have hu_nn : 0 ≤ avg (fun y => u y ^ 2) ^ 2 := by positivity
      calc avg (fun y => U y ^ 2 * V y ^ 2) ^ 2
          ≤ avg (fun y => U y ^ 4) * avg (fun y => V y ^ 4) := hcs
        _ ≤ avg (fun y => u y ^ 2) ^ 2 * avg (fun y => v y ^ 2) ^ 2 :=
            mul_le_mul hU hV hV_nn hu_nn
        _ = (avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2)) ^ 2 := by ring
    have hcross : avg (fun y => U y ^ 2 * V y ^ 2) ≤
        avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
      have h1 : 0 ≤ avg (fun y => U y ^ 2 * V y ^ 2) := avg_nonneg fun y => by positivity
      have h2 : 0 ≤ avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) :=
        mul_nonneg (avg_nonneg fun y => by positivity) (avg_nonneg fun y => by positivity)
      nlinarith
    have hg_split : avg (fun x => g x ^ 2) =
        avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) := by
      rw [avg_insertNth0, ← avg_add, ← avg_add]
      unfold avg
      rw [div_right_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [u, v]
      ring
    rw [hg_split]
    nlinarith

lemma young_trit (a b t : ℝ) (hb : b = 0 ∨ b = 1 ∨ b = -1) :
    4 * t ^ 3 * (a * b) ≤ a ^ 4 + 3 * t ^ 4 * b ^ 2 := by
  rcases hb with rfl | rfl | rfl
  · simp; positivity
  · have h : a ^ 4 + 3 * t ^ 4 * 1 ^ 2 - 4 * t ^ 3 * (a * 1) =
        (a - t) ^ 2 * ((a + t) ^ 2 + 2 * t ^ 2) := by ring
    have hnn : 0 ≤ (a - t) ^ 2 * ((a + t) ^ 2 + 2 * t ^ 2) := by positivity
    linarith
  · have h : a ^ 4 + 3 * t ^ 4 * (-1) ^ 2 - 4 * t ^ 3 * (a * (-1)) =
        (a + t) ^ 2 * ((a - t) ^ 2 + 2 * t ^ 2) := by ring
    have hnn : 0 ≤ (a + t) ^ 2 * ((a - t) ^ 2 + 2 * t ^ 2) := by positivity
    linarith

/-- Duality consequence of Bonami `(4, 2)` for `{-1, 0, 1}`-valued functions:
`(∑_T (1/3)^|T| ĥ(T)²)² ≤ (E[h²])³`. -/
lemma duality_bound {m : ℕ} (h : (Fin m → Bool) → ℝ)
    (htrit : ∀ y, h y = 0 ∨ h y = 1 ∨ h y = -1) :
    (∑ T : Finset (Fin m), (1 / 3 : ℝ) ^ T.card * fhat h T ^ 2) ^ 2 ≤
      avg (fun y => h y ^ 2) ^ 3 := by
  set A : ℝ := ∑ T : Finset (Fin m), (1 / 3 : ℝ) ^ T.card * fhat h T ^ 2
  set ε : ℝ := avg (fun y => h y ^ 2)
  have hε_nn : 0 ≤ ε := avg_nonneg fun y => by positivity
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun T _ => by positivity
  by_cases hA0 : A = 0
  · rw [hA0, zero_pow (by norm_num)]; positivity
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hA_le_ε : A ≤ ε := by
    rw [show ε = ∑ T : Finset (Fin m), fhat h T ^ 2 from parseval_real m h]
    refine Finset.sum_le_sum fun T _ => ?_
    have hpow : (1 / 3 : ℝ) ^ T.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (fhat h T)]
  have hε_pos : 0 < ε := lt_of_lt_of_le hA_pos hA_le_ε
  let ρ : ℝ := Real.sqrt (1 / 3)
  have hρ : ρ ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hbon := bonami_4_2 m ρ hρ (noise ρ h)
  have hcomp : ∀ y, noise ρ (noise ρ h) y = noise (1 / 3) h y := by
    intro y
    rw [noise_comp, show ρ * ρ = 1 / 3 by nlinarith]
  simp_rw [hcomp] at hbon
  rw [avg_noise_sq, hρ] at hbon
  have hA_eq : avg (fun y => noise (1 / 3) h y * h y) = A := avg_noise_mul (1 / 3) h
  let t : ℝ := Real.sqrt (Real.sqrt (A ^ 2 / ε))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hA_pos) hε_pos))
  have ht4 : t ^ 4 = A ^ 2 / ε := by
    have h1 : t ^ 2 = Real.sqrt (A ^ 2 / ε) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (t ^ 2) ^ 2 = A ^ 2 / ε := by
      rw [h1]
      exact Real.sq_sqrt (div_nonneg (sq_nonneg A) hε_nn)
    have h3 : t ^ 4 = (t ^ 2) ^ 2 := by ring
    linarith
  have havg_ineq : 4 * t ^ 3 * A ≤ A ^ 2 + 3 * t ^ 4 * ε := by
    have hpt : ∀ y : Fin m → Bool,
        4 * t ^ 3 * (noise (1 / 3) h y * h y) ≤
        noise (1 / 3) h y ^ 4 + 3 * t ^ 4 * h y ^ 2 := fun y =>
      young_trit (noise (1 / 3) h y) (h y) t (htrit y)
    have hm := avg_mono hpt
    rw [avg_const_mul, hA_eq, avg_add, avg_const_mul] at hm
    linarith
  have ht4ε : t ^ 4 * ε = A ^ 2 := by
    rw [ht4, div_mul_cancel₀ _ hε_pos.ne']
  have ht3_le : t ^ 3 ≤ A := by nlinarith
  have ht12 : (t ^ 4) ^ 3 ≤ A ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 3) ht3_le 4
    have heq : (t ^ 3) ^ 4 = (t ^ 4) ^ 3 := by ring
    linarith
  rw [ht4, div_pow] at ht12
  have hmul : (A ^ 2) ^ 3 ≤ A ^ 4 * ε ^ 3 := by
    have hε3 : 0 < ε ^ 3 := pow_pos hε_pos 3
    rwa [div_le_iff₀ hε3] at ht12
  have hA4_pos : 0 < A ^ 4 := pow_pos hA_pos 4
  have hfactor : A ^ 4 * A ^ 2 ≤ A ^ 4 * ε ^ 3 := by
    have : (A ^ 2) ^ 3 = A ^ 4 * A ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_left hfactor hA4_pos

lemma fhat_deriv_eq {m : ℕ} (i : Fin (m + 1)) (f : (Fin (m + 1) → Bool) → Bool)
    (T : Finset (Fin m)) :
    fhat (fun y => (sgn (f (Fin.insertNth i false y)) - sgn (f (Fin.insertNth i true y))) / 2) T =
      fourier f (insert i (T.map (Fin.succAboveEmb i))) := by
  rw [fourier_insert_map_succAbove]
  unfold fhat S_wpc_entropy_influence_conjecture.fourier avg chi
  have hstep : ∀ y : Fin m → Bool,
      (sgn (f (Fin.insertNth i false y)) - sgn (f (Fin.insertNth i true y))) / 2 *
        ∏ j ∈ T, sgn (y j) =
      (sgn (f (Fin.insertNth i false y)) * ∏ j ∈ T, sgn (y j) -
        sgn (f (Fin.insertNth i true y)) * ∏ j ∈ T, sgn (y j)) / 2 := fun y => by ring
  simp_rw [hstep]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  ring

lemma sum_filter_not_mem_and_card_eq_map {m : ℕ} (i : Fin (m + 1)) (k₀ : ℕ)
    (G : Finset (Fin (m + 1)) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) => i ∉ S ∧ S.card ≤ k₀), G S =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ k₀),
        G (T.map (Fin.succAboveEmb i)) := by
  symm
  refine Finset.sum_bij (fun T _ => T.map (Fin.succAboveEmb i)) ?_ ?_ ?_ ?_
  · intro T hT
    have hcard : T.card ≤ k₀ := (Finset.mem_filter.mp hT).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_mem_map_succAbove i T, ?_⟩
    rwa [Finset.card_map]
  · intro T₁ _ T₂ _ h
    exact Finset.map_injective (Fin.succAboveEmb i) h
  · intro S hS
    obtain ⟨_, hni, hcard⟩ := Finset.mem_filter.mp hS
    let T := Finset.univ.filter (fun j : Fin m => i.succAbove j ∈ S)
    have hmap : T.map (Fin.succAboveEmb i) = S := by
      ext x
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        have hne : x ≠ i := fun h => hni (h ▸ hx)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, hx, rfl⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
    rw [← Finset.card_map (Fin.succAboveEmb i), hmap]
    exact hcard
  · intro T _
    rfl

lemma low_degree_bound (n : ℕ) (f : (Fin n → Bool) → Bool) (i : Fin n) :
    let inf_i : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
      fourier f (insert i S) ^ 2
    let k₀ : ℕ := Nat.floor ((1 / 8 : ℝ) * Real.logb 2 (1 / inf_i))
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S ∧ S.card ≤ k₀),
      fourier f (insert i S) ^ 2 *
        Real.logb 2 ((fourier f S ^ 2 + fourier f (insert i S) ^ 2) / fourier f (insert i S) ^ 2)
      ≤ 10 * inf_i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    dsimp only
    set ε : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) => i ∉ S),
      fourier f (insert i S) ^ 2
    set k₀ : ℕ := Nat.floor ((1 / 8 : ℝ) * Real.logb 2 (1 / ε))
    have hε_nn : 0 ≤ ε := Finset.sum_nonneg fun S _ => by positivity
    by_cases hε0 : ε = 0
    · have hzero : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) => i ∉ S),
          fourier f (insert i S) ^ 2 = 0 := by
        intro S hS
        have hle : fourier f (insert i S) ^ 2 ≤ ε :=
          Finset.single_le_sum
            (f := fun T : Finset (Fin (m + 1)) => fourier f (insert i T) ^ 2)
            (fun T _ => by positivity) hS
        linarith [sq_nonneg (fourier f (insert i S))]
      have hsum0 : ∑ S ∈ Finset.univ.filter
          (fun S : Finset (Fin (m + 1)) => i ∉ S ∧ S.card ≤ k₀),
          fourier f (insert i S) ^ 2 *
            Real.logb 2 ((fourier f S ^ 2 + fourier f (insert i S) ^ 2) /
              fourier f (insert i S) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hni : S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) => i ∉ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩
        rw [hzero S hni, zero_mul]
      rw [hsum0, hε0, mul_zero]
    have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
    have hε_le_one : ε ≤ 1 := by
      rw [← parseval (m + 1) f, sum_finset_split_coord i]
      refine Finset.sum_le_sum fun S _ => ?_
      linarith [sq_nonneg (fourier f S)]
    -- Rewrite sums onto `Finset (Fin m)` via `succAboveEmb i`
    let h : (Fin m → Bool) → ℝ := fun y =>
      (sgn (f (Fin.insertNth i false y)) - sgn (f (Fin.insertNth i true y))) / 2
    have htrit : ∀ y : Fin m → Bool, h y = 0 ∨ h y = 1 ∨ h y = -1 := by
      intro y
      dsimp only [h]
      cases f (Fin.insertNth i false y) <;> cases f (Fin.insertNth i true y) <;>
        (simp [sgn]; try norm_num)
    have hε_eq_avg : ε = avg (fun y => h y ^ 2) := by
      rw [parseval_real m h]
      dsimp only [ε]
      rw [sum_filter_not_mem_eq_map i]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [fhat_deriv_eq i f T]
    set S_low : Finset (Finset (Fin m)) := Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ k₀)
    set W_low : ℝ := ∑ T ∈ S_low, fhat h T ^ 2
    set R_low : ℝ := ∑ T ∈ S_low,
      (fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
        fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2)
    have hW_nn : 0 ≤ W_low := Finset.sum_nonneg fun T _ => by positivity
    -- Bound R_low ≤ 1 by Parseval
    have hR_le_one : R_low ≤ 1 := by
      rw [← parseval (m + 1) f, sum_finset_split_coord i, sum_filter_not_mem_eq_map i]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_low)
        fun T _ _ => by positivity
    -- Rewrite the target LHS onto S_low
    rw [sum_filter_not_mem_and_card_eq_map i k₀]
    by_cases hW0 : W_low = 0
    · have hzero : ∀ T ∈ S_low, fhat h T ^ 2 = 0 := by
        intro T hT
        have hle : fhat h T ^ 2 ≤ W_low :=
          Finset.single_le_sum (f := fun U : Finset (Fin m) => fhat h U ^ 2)
            (fun U _ => by positivity) hT
        linarith [sq_nonneg (fhat h T)]
      have hsum0 : ∑ T ∈ S_low,
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 *
            Real.logb 2 ((fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
              fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) /
              fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [← fhat_deriv_eq i f T, hzero T hT, zero_mul]
      rw [hsum0]
      linarith
    have hW_pos : 0 < W_low := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    -- Step 1: Bound W_low ^ 4 ≤ ε ^ 5 via Bonami duality
    set A : ℝ := ∑ T : Finset (Fin m), (1 / 3 : ℝ) ^ T.card * fhat h T ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun T _ => by positivity
    have hdual : A ^ 2 ≤ ε ^ 3 := by
      rw [hε_eq_avg]
      exact duality_bound h htrit
    have hW_le_3A : W_low ≤ (3 : ℝ) ^ k₀ * A := by
      rw [Finset.mul_sum]
      calc W_low = ∑ T ∈ S_low, fhat h T ^ 2 := rfl
        _ ≤ ∑ T ∈ S_low, (3 : ℝ) ^ k₀ * ((1 / 3 : ℝ) ^ T.card * fhat h T ^ 2) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hcard : T.card ≤ k₀ := (Finset.mem_filter.mp hT).2
          have hpow : (3 : ℝ) ^ T.card ≤ (3 : ℝ) ^ k₀ :=
            pow_le_pow_right₀ (by norm_num) hcard
          have hinv : (3 : ℝ) ^ T.card * (1 / 3 : ℝ) ^ T.card = 1 := by
            rw [← mul_pow]; norm_num
          have hge1 : 1 ≤ (3 : ℝ) ^ k₀ * (1 / 3 : ℝ) ^ T.card := by
            have h1 := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (1 / 3 : ℝ) ^ T.card)
            linarith
          have := mul_le_mul_of_nonneg_right hge1 (sq_nonneg (fhat h T))
          linarith
        _ ≤ ∑ T : Finset (Fin m), (3 : ℝ) ^ k₀ * ((1 / 3 : ℝ) ^ T.card * fhat h T ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_low)
            fun T _ _ => by positivity
    have hpow2_le : (2 : ℝ) ^ (8 * k₀) ≤ 1 / ε := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1le : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le_one
      have hlogb_nn : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg (by norm_num) h1le
      have hk0_le : (k₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.logb 2 (1 / ε) :=
        Nat.floor_le (by positivity)
      have h8k : ((8 * k₀ : ℕ) : ℝ) * Real.log 2 ≤ Real.log (1 / ε) := by
        rw [Real.logb] at hk0_le
        have hmul := mul_le_mul_of_nonneg_right hk0_le hlog2.le
        have hrhs : (1 / 8 : ℝ) * (Real.log (1 / ε) / Real.log 2) * Real.log 2 =
            (1 / 8 : ℝ) * Real.log (1 / ε) := by
          field_simp [hlog2.ne']
        push_cast
        linarith
      have hlog_le : Real.log ((2 : ℝ) ^ (8 * k₀)) ≤ Real.log (1 / ε) := by
        rw [Real.log_pow]
        exact h8k
      exact (Real.log_le_log_iff (by positivity) (div_pos one_pos hε_pos)).mp hlog_le
    have hW4_le : W_low ^ 4 ≤ ε ^ 5 := by
      have h1 : W_low ^ 4 ≤ ((3 : ℝ) ^ k₀ * A) ^ 4 :=
        pow_le_pow_left₀ hW_nn hW_le_3A 4
      have h2 : ((3 : ℝ) ^ k₀ * A) ^ 4 = (81 : ℝ) ^ k₀ * (A ^ 2) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k₀ 4, pow_mul]
        norm_num
        ring
      have h3 : (81 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (8 * k₀) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (81 : ℝ) ≤ 2 ^ 8) k₀
      have h4 : (A ^ 2) ^ 2 ≤ (ε ^ 3) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg A) hdual 2
      have h5 : (81 : ℝ) ^ k₀ * (A ^ 2) ^ 2 ≤ (2 : ℝ) ^ (8 * k₀) * (ε ^ 3) ^ 2 :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
      have h6 : (2 : ℝ) ^ (8 * k₀) * (ε ^ 3) ^ 2 ≤ (1 / ε) * (ε ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow2_le (by positivity)
      have h7 : (1 / ε) * (ε ^ 3) ^ 2 = ε ^ 5 := by
        field_simp [hε_pos.ne']
      linarith
    -- Step 2: Gibbs inequality on the natural-log sum
    have hnat_sum : ∑ T ∈ S_low,
        fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 *
          Real.log ((fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
            fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) /
            fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) ≤
        W_low * Real.log (1 / W_low) := by
      have hterm : ∀ T ∈ S_low,
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 *
            Real.log ((fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
              fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) /
              fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) ≤
          fhat h T ^ 2 * Real.log (1 / W_low) +
            W_low * (fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
              fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) -
            fhat h T ^ 2 := by
        intro T _
        rw [← fhat_deriv_eq i f T]
        set b := fhat h T ^ 2
        set r := fourier f (T.map (Fin.succAboveEmb i)) ^ 2 + b
        by_cases hb0 : b = 0
        · rw [hb0]
          simp only [zero_mul, zero_add, sub_zero]
          have hr_nn : 0 ≤ r := by dsimp only [r, b]; positivity
          exact mul_nonneg hW_pos.le hr_nn
        have hb_pos : 0 < b := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hb0)
        have hr_pos : 0 < r := by
          dsimp only [r]
          linarith [sq_nonneg (fourier f (T.map (Fin.succAboveEmb i)))]
        have hsplit : r / b = (1 / W_low) * (r * W_low / b) := by
          field_simp [hW_pos.ne', hb_pos.ne']
        rw [hsplit, Real.log_mul (one_div_ne_zero hW_pos.ne')
          (div_pos (mul_pos hr_pos hW_pos) hb_pos).ne']
        have hlog_le : Real.log (r * W_low / b) ≤ r * W_low / b - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (mul_pos hr_pos hW_pos) hb_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog_le hb_pos.le
        have hsimp : b * (r * W_low / b - 1) = W_low * r - b := by
          field_simp [hb_pos.ne']
        linarith
      calc ∑ T ∈ S_low,
            fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 *
              Real.log ((fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
                fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) /
                fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2)
          ≤ ∑ T ∈ S_low, (fhat h T ^ 2 * Real.log (1 / W_low) +
              W_low * (fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
                fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) -
              fhat h T ^ 2) := Finset.sum_le_sum hterm
        _ = W_low * Real.log (1 / W_low) + W_low * R_low - W_low := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ W_low * Real.log (1 / W_low) := by nlinarith
    -- Step 3: Bound W_low * log(1 / W_low) ≤ 5 * ε from W_low ^ 4 ≤ ε ^ 5
    have hWlog : W_low * Real.log (1 / W_low) ≤ 5 * ε := by
      have hrat : 1 / W_low ≤ (ε / W_low) ^ 5 := by
        rw [div_pow, div_le_div_iff₀ hW_pos (pow_pos hW_pos 5)]
        have : 1 * W_low ^ 5 = W_low * W_low ^ 4 := by ring
        have hmul := mul_le_mul_of_nonneg_left hW4_le hW_pos.le
        have : W_low * ε ^ 5 = ε ^ 5 * W_low := mul_comm _ _
        linarith
      have hlog1 : Real.log (1 / W_low) ≤ 5 * Real.log (ε / W_low) := by
        have := Real.log_le_log (div_pos one_pos hW_pos) hrat
        rw [Real.log_pow] at this
        simpa using this
      have hlog2 : Real.log (ε / W_low) ≤ ε / W_low := by
        have := Real.log_le_sub_one_of_pos (div_pos hε_pos hW_pos)
        linarith
      have hlog_le : Real.log (1 / W_low) ≤ 5 * (ε / W_low) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_le hW_pos.le
      have hsimp : W_low * (5 * (ε / W_low)) = 5 * ε := by
        field_simp [hW_pos.ne']
      linarith
    -- Step 4: Divide by log 2 > 1 / 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hrew : ∑ T ∈ S_low,
        fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 *
          Real.logb 2 ((fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
            fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) /
            fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) =
        (∑ T ∈ S_low,
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 *
            Real.log ((fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
              fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) /
              fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Real.logb, mul_div_assoc]
    rw [hrew]
    rw [div_le_iff₀ hlog2_pos]
    nlinarith

end OMA.FEIR2H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R2.H1 :=
  ⟨10, OMA.FEIR2H1.low_degree_bound⟩
