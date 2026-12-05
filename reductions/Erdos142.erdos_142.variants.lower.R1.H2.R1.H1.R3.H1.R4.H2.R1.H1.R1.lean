import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1
import Mathlib

open Finset Real MvPolynomial
open scoped BigOperators NNReal Pointwise

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H1_R1

/-- Low-dimensional cube-to-prime-box lifting with coordinate-independent steps. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → let n := (k-1)*(k+1)
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ E : ℕ, 2 ≤ E ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0:ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) => ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) => (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧ ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i+j*v i ∧ u i+j*v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) => ∃ (q u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i, 0 < q i) ∧ (∀ i j, j < l i → u i+q i*j < N i) ∧ (∀ i, exp (-c)*N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧ d+log (1+L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i), (f (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a < (1-τ)*Λ → Λ ≤ 1 →
  (∀ M : ℕ, exp p ≤ M → ∀ f, F n (fun _ => M) f → a ≤ 𝔼 x ∈ B n (fun _ => M), f x → S n (fun _ => M) f Λ D p) →
  ∀ m : ℕ, 0 < m → m ≤ n → ∀ N : Fin m → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i, exp ((p+2)^E) ≤ N i) →
  ∀ f, F m N f → a + exp (-p) ≤ 𝔼 x ∈ B m N, f x → S m N f ((1-τ)*Λ) D ((p+2)^E)

/-- High-dimensional cube-to-prime-box lifting with coordinate-independent steps. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → let n := (k-1)*(k+1)
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ E : ℕ, 2 ≤ E ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0:ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) => ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) => (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧ ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i+j*v i ∧ u i+j*v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) => ∃ (q u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i, 0 < q i) ∧ (∀ i j, j < l i → u i+q i*j < N i) ∧ (∀ i, exp (-c)*N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧ d+log (1+L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i), (f (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a < (1-τ)*Λ → Λ ≤ 1 →
  (∀ M : ℕ, exp p ≤ M → ∀ f, F n (fun _ => M) f → a ≤ 𝔼 x ∈ B n (fun _ => M), f x → S n (fun _ => M) f Λ D p) →
  ∀ m : ℕ, n < m → (m : ℝ) ≤ p → ∀ N : Fin m → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i, exp ((p+2)^E) ≤ N i) →
  ∀ f, F m N f → a + exp (-p) ≤ 𝔼 x ∈ B m N, f x → S m N f ((1-τ)*Λ) D ((p+2)^E)

lemma bernoulli_prod_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) :
    1 - ∑ i ∈ s, r i ≤ ∏ i ∈ s, (1 - r i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ r a := (hr a (Finset.mem_insert_self a s)).1
    have ha1 : r a ≤ 1 := (hr a (Finset.mem_insert_self a s)).2
    have hrs : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1 := fun i hi => hr i (Finset.mem_insert_of_mem hi)
    have hih := ih hrs
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, r i := Finset.sum_nonneg fun i hi => (hrs i hi).1
    nlinarith [mul_nonneg ha0 hsum_nonneg, mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hih)]

lemma exists_strictMono_primes_box : ∀ (n X : ℕ), 1 ≤ X →
    ∃ P : Fin n → ℕ, (∀ i, (P i).Prime) ∧ StrictMono P ∧
      (∀ i, X < P i ∧ P i ≤ 2 ^ ((i : ℕ) + 1) * X)
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, X, hX => by
    obtain ⟨P, hP_prime, hP_mono, hP_bound⟩ := exists_strictMono_primes_box n X hX
    have hM_ne : (2 ^ n * X) ≠ 0 := by positivity
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n * X) hM_ne
    refine ⟨Fin.snoc P q, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hq_prime
      · intro j; simpa using hP_prime j
    · intro i j
      revert i
      refine Fin.lastCases ?_ ?_ j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro i' _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hle : P i' ≤ 2 ^ ((i' : ℕ) + 1) * X := (hP_bound i').2
          have hpow : 2 ^ ((i' : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) i'.2
          exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right X hpow)) hq_gt
      · intro j' i
        refine Fin.lastCases ?_ ?_ i
        · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
        · intro i' hij
          simp only [Fin.snoc_castSucc]
          exact hP_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, Fin.val_last]
        refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left X (by positivity)) hq_gt, ?_⟩
        calc q ≤ 2 * (2 ^ n * X) := hq_le
          _ = 2 ^ (n + 1) * X := by ring
      · intro j
        simpa using hP_bound j

lemma exists_prime_avoiding (S : Finset ℕ) (Y : ℕ) (hY : 1 ≤ Y) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ Y < p ∧ p ≤ 2 ^ (S.card + 1) * Y := by
  obtain ⟨P, hP_prime, hP_mono, hP_bound⟩ := exists_strictMono_primes_box (S.card + 1) Y hY
  have hcard : S.card < (Finset.univ.image P).card := by
    rw [Finset.card_image_of_injective _ hP_mono.injective, Finset.card_fin]
    omega
  obtain ⟨p, hp_img, hp_notS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp_img
  refine ⟨P i, hP_prime i, hp_notS, (hP_bound i).1, ?_⟩
  have hpow : 2 ^ ((i : ℕ) + 1) ≤ 2 ^ (S.card + 1) := Nat.pow_le_pow_right (by norm_num) i.2
  exact le_trans (hP_bound i).2 (Nat.mul_le_mul_right Y hpow)

lemma exists_distinct_primes_for_box : ∀ (m : ℕ) (Y : Fin m → ℕ), (∀ i, 1 ≤ Y i) →
    ∃ P : Fin m → ℕ, (∀ i, (P i).Prime) ∧ Function.Injective P ∧
      (∀ i, Y i < P i ∧ P i ≤ 2 ^ m * Y i)
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, Y, hY => by
    obtain ⟨P, hP_prime, hP_inj, hP_bound⟩ :=
      exists_distinct_primes_for_box m (fun j => Y j.castSucc) (fun j => hY j.castSucc)
    let S : Finset ℕ := Finset.univ.image P
    have hScard : S.card ≤ m := le_trans Finset.card_image_le (by simp)
    obtain ⟨q, hq_prime, hq_notS, hq_gt, hq_le⟩ :=
      exists_prime_avoiding S (Y (Fin.last m)) (hY (Fin.last m))
    refine ⟨Fin.snoc P q, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hq_prime
      · intro j; simpa using hP_prime j
    · intro i j
      revert i
      refine Fin.lastCases ?_ ?_ j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro _; rfl
        · intro i' heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact absurd (heq ▸ Finset.mem_image_of_mem P (Finset.mem_univ i')) hq_notS
      · intro j' i
        refine Fin.lastCases ?_ ?_ i
        · intro heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact absurd (heq.symm ▸ Finset.mem_image_of_mem P (Finset.mem_univ j')) hq_notS
        · intro i' heq
          simp only [Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (hP_inj heq)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        refine ⟨hq_gt, le_trans hq_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
      · intro j
        simp only [Fin.snoc_castSucc]
        refine ⟨(hP_bound j).1, le_trans (hP_bound j).2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩

lemma piFinset_Ico_card {m : ℕ} (N : Fin m → ℕ) :
    (Fintype.piFinset (fun i : Fin m => Ico (0 : ℤ) (N i))).card = ∏ i : Fin m, N i := by
  rw [Fintype.card_piFinset]
  congr 1; funext i
  simp

lemma exists_dense_subbox {m : ℕ} (N P : Fin m → ℕ)
    (hP_pos : ∀ i, 0 < P i) (hPN : ∀ i, P i ≤ N i)
    (f : (Fin m → ℤ) → ℝ)
    (hf : ∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x ∈ Set.Icc 0 1)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (havg : a + δ ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x)
    (hrem : ∑ i : Fin m, ((N i % P i : ℕ) : ℝ) / (N i : ℝ) ≤ δ / 2) :
    ∃ b : Fin m → ℕ, (∀ i, (b i + 1) * P i ≤ N i) ∧
      a + δ / 2 ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)),
        f (fun i => ((b i * P i : ℕ) : ℤ) + x i) := by
  let Q : Fin m → ℕ := fun i => N i / P i
  let C : Fin m → ℕ := fun i => Q i * P i
  have hQ_pos : ∀ i, 0 < Q i := fun i => Nat.div_pos (hPN i) (hP_pos i)
  have hN_pos : ∀ i, 0 < N i := fun i => lt_of_lt_of_le (hP_pos i) (hPN i)
  have hC_add : ∀ i, C i + N i % P i = N i := fun i => Nat.div_add_mod' (N i) (P i)
  have hC_le : ∀ i, C i ≤ N i := fun i => by have := hC_add i; omega
  let BN := Fintype.piFinset (fun i => Ico (0 : ℤ) (N i))
  let BC := Fintype.piFinset (fun i => Ico (0 : ℤ) (C i))
  let BP := Fintype.piFinset (fun i => Ico (0 : ℤ) (P i))
  have hBC_sub : BC ⊆ BN := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    have hxi := Finset.mem_Ico.mp (hx i)
    exact Finset.mem_Ico.mpr ⟨hxi.1, lt_of_lt_of_le hxi.2 (by exact_mod_cast hC_le i)⟩
  have hBN_card : (BN.card : ℝ) = ∏ i : Fin m, (N i : ℝ) := by
    rw [piFinset_Ico_card, Nat.cast_prod]
  have hBC_card : (BC.card : ℝ) = ∏ i : Fin m, (C i : ℝ) := by
    rw [piFinset_Ico_card, Nat.cast_prod]
  have hBP_card : (BP.card : ℝ) = ∏ i : Fin m, (P i : ℝ) := by
    rw [piFinset_Ico_card, Nat.cast_prod]
  have hBN_pos : (0 : ℝ) < (BN.card : ℝ) := by
    rw [hBN_card]; exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hN_pos i)
  have hBP_pos : (0 : ℝ) < (BP.card : ℝ) := by
    rw [hBP_card]; exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hP_pos i)
  have hratio : ((BN \ BC).card : ℝ) / (BN.card : ℝ) ≤ δ / 2 := by
    rw [Finset.card_sdiff_of_subset hBC_sub, Nat.cast_sub (Finset.card_le_card hBC_sub), sub_div,
        div_self hBN_pos.ne']
    have hprod_div : (BC.card : ℝ) / (BN.card : ℝ) =
        ∏ i : Fin m, (1 - ((N i % P i : ℕ) : ℝ) / (N i : ℝ)) := by
      rw [hBC_card, hBN_card, ← Finset.prod_div_distrib]
      congr 1; funext i
      have hNi : (N i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos i)).ne'
      have hadd : (C i : ℝ) + ((N i % P i : ℕ) : ℝ) = (N i : ℝ) := by exact_mod_cast hC_add i
      field_simp [hNi]
      linarith
    rw [hprod_div]
    have hbern := bernoulli_prod_bound (Finset.univ : Finset (Fin m))
      (fun i => ((N i % P i : ℕ) : ℝ) / (N i : ℝ)) (fun i _ => by
        constructor
        · positivity
        · rw [div_le_one (Nat.cast_pos.mpr (hN_pos i))]
          exact_mod_cast le_of_lt (Nat.mod_lt (N i) (hP_pos i)) |>.trans (hPN i))
    linarith
  have hsum_BN : (a + δ) * (BN.card : ℝ) ≤ ∑ x ∈ BN, f x := by
    rw [Finset.expect_eq_sum_div_card] at havg
    exact (le_div_iff₀ hBN_pos).mp havg
  have hsum_diff : ∑ x ∈ BN \ BC, f x ≤ (δ / 2) * (BN.card : ℝ) := by
    calc ∑ x ∈ BN \ BC, f x ≤ ∑ _x ∈ BN \ BC, (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => (hf x (Finset.mem_sdiff.mp hx).1).2
      _ = ((BN \ BC).card : ℝ) := by simp
      _ ≤ (δ / 2) * (BN.card : ℝ) := (div_le_iff₀ hBN_pos).mp hratio
  have hsum_BC : (a + δ / 2) * (BC.card : ℝ) ≤ ∑ x ∈ BC, f x := by
    have hsplit : ∑ x ∈ BN, f x = ∑ x ∈ BN \ BC, f x + ∑ x ∈ BC, f x :=
      (Finset.sum_sdiff hBC_sub).symm
    have hle_card : (BC.card : ℝ) ≤ (BN.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hBC_sub
    nlinarith
  have hpart : ∑ x ∈ BC, f x =
      ∑ b : (i : Fin m) → Fin (Q i), ∑ y ∈ BP, f (fun i => (((b i : ℕ) * P i : ℕ) : ℤ) + y i) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij
      (fun (p : ((i : Fin m) → Fin (Q i)) × (Fin m → ℤ)) _ =>
        fun i => (((p.1 i : ℕ) * P i : ℕ) : ℤ) + p.2 i)
      ?_ ?_ ?_ ?_
    · rintro ⟨b, y⟩ hby
      have hy : y ∈ BP := (Finset.mem_product.mp hby).2
      rw [Fintype.mem_piFinset] at hy ⊢
      intro i
      have hyi := Finset.mem_Ico.mp (hy i)
      have hb0 : (0 : ℤ) ≤ (((b i : ℕ) * P i : ℕ) : ℤ) := Nat.cast_nonneg _
      refine Finset.mem_Ico.mpr ⟨by linarith, ?_⟩
      have hbi : (b i : ℕ) + 1 ≤ Q i := (b i).2
      have hmul : ((b i : ℕ) + 1) * P i ≤ C i := Nat.mul_le_mul_right (P i) hbi
      have hmulZ : (((b i : ℕ) * P i : ℕ) : ℤ) + (P i : ℤ) ≤ (C i : ℤ) := by
        have : ((b i : ℕ) * P i + P i : ℕ) ≤ C i := by linarith
        exact_mod_cast this
      linarith
    · rintro ⟨b₁, y₁⟩ h₁ ⟨b₂, y₂⟩ h₂ heq
      have hy₁ : y₁ ∈ BP := (Finset.mem_product.mp h₁).2
      have hy₂ : y₂ ∈ BP := (Finset.mem_product.mp h₂).2
      rw [Fintype.mem_piFinset] at hy₁ hy₂
      have hcoord : ∀ i, b₁ i = b₂ i ∧ y₁ i = y₂ i := fun i => by
        have h1 := Finset.mem_Ico.mp (hy₁ i)
        have h2 := Finset.mem_Ico.mp (hy₂ i)
        have hi : (((b₁ i : ℕ) * P i : ℕ) : ℤ) + y₁ i = (((b₂ i : ℕ) * P i : ℕ) : ℤ) + y₂ i :=
          congr_fun heq i
        have hb : (b₁ i : ℕ) = (b₂ i : ℕ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ((b₁ i : ℕ) + 1) * P i ≤ (b₂ i : ℕ) * P i := Nat.mul_le_mul_right _ hlt
            have : (((b₁ i : ℕ) * P i : ℕ) : ℤ) + (P i : ℤ) ≤ (((b₂ i : ℕ) * P i : ℕ) : ℤ) := by
              have : (b₁ i : ℕ) * P i + P i ≤ (b₂ i : ℕ) * P i := by linarith
              exact_mod_cast this
            linarith
          · have : ((b₂ i : ℕ) + 1) * P i ≤ (b₁ i : ℕ) * P i := Nat.mul_le_mul_right _ hgt
            have : (((b₂ i : ℕ) * P i : ℕ) : ℤ) + (P i : ℤ) ≤ (((b₁ i : ℕ) * P i : ℕ) : ℤ) := by
              have : (b₂ i : ℕ) * P i + P i ≤ (b₁ i : ℕ) * P i := by linarith
              exact_mod_cast this
            linarith
        refine ⟨Fin.ext hb, ?_⟩
        rw [hb] at hi; linarith
      exact Prod.ext (funext fun i => (hcoord i).1) (funext fun i => (hcoord i).2)
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      let b : (i : Fin m) → Fin (Q i) := fun i =>
        ⟨(x i).toNat / P i, by
          have hxi := Finset.mem_Ico.mp (hx i)
          have hlt : (x i).toNat < Q i * P i := by
            have : ((x i).toNat : ℤ) < (C i : ℤ) := by
              rw [Int.toNat_of_nonneg hxi.1]; exact hxi.2
            exact_mod_cast this
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let y : Fin m → ℤ := fun i => (((x i).toNat % P i : ℕ) : ℤ)
      refine ⟨(b, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (Nat.mod_lt _ (hP_pos i))⟩
      · funext i
        have hxi := Finset.mem_Ico.mp (hx i)
        have hdm : ((x i).toNat / P i) * P i + (x i).toNat % P i = (x i).toNat :=
          Nat.div_add_mod' (x i).toNat (P i)
        have hdmZ : ((((x i).toNat / P i) * P i : ℕ) : ℤ) + (((x i).toNat % P i : ℕ) : ℤ) =
            ((x i).toNat : ℤ) := by exact_mod_cast hdm
        rw [Int.toNat_of_nonneg hxi.1] at hdmZ
        exact hdmZ
    · intro _ _; rfl
  have hQ_ne : (Finset.univ : Finset ((i : Fin m) → Fin (Q i))).Nonempty :=
    ⟨fun i => ⟨0, hQ_pos i⟩, Finset.mem_univ _⟩
  have hsum_target : ∑ _b : (i : Fin m) → Fin (Q i), ((a + δ / 2) * (BP.card : ℝ)) ≤
      ∑ b : (i : Fin m) → Fin (Q i), ∑ y ∈ BP, f (fun i => (((b i : ℕ) * P i : ℕ) : ℤ) + y i) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, ← hpart]
    have hcard_eq : (∏ i : Fin m, (Q i : ℝ)) * (BP.card : ℝ) = (BC.card : ℝ) := by
      rw [hBP_card, hBC_card, ← Finset.prod_mul_distrib]
      congr 1; funext i; exact (Nat.cast_mul (Q i) (P i)).symm
    have hcard_cast : ((∏ i : Fin m, Fintype.card (Fin (Q i)) : ℕ) : ℝ) = ∏ i : Fin m, (Q i : ℝ) := by
      simp [Nat.cast_prod]
    rw [hcard_cast]
    calc (∏ i : Fin m, (Q i : ℝ)) * ((a + δ / 2) * (BP.card : ℝ))
        = (a + δ / 2) * ((∏ i : Fin m, (Q i : ℝ)) * (BP.card : ℝ)) := by ring
      _ = (a + δ / 2) * (BC.card : ℝ) := by rw [hcard_eq]
      _ ≤ ∑ x ∈ BC, f x := hsum_BC
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le hQ_ne hsum_target
  refine ⟨fun i => (b i : ℕ), fun i => ?_, ?_⟩
  · exact le_trans (Nat.mul_le_mul_right (P i) (b i).2) (hC_le i)
  · rw [Finset.expect_eq_sum_div_card]
    exact (le_div_iff₀ hBP_pos).mpr hb

lemma rank_zero_scalar_collapse {m d : ℕ} {N : Fin m → ℕ}
    (hN_pos : ∀ i, 0 < N i)
    {f : (Fin m → ℤ) → ℝ} {a p : ℝ}
    {w : Fin d → ℕ} {P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ}
    {φ : (Fin d → ℝ) → ℝ}
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hcard : (Finset.univ.image w).card ≤ 0)
    (hscore : exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
      (f x - a) * ∑' b : Fin d → ℤ, φ fun i =>
        b i - aeval (Sum.elim (fun j => (x j : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) :
    d = 0 ∧ a + exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x := by
  have hd : d = 0 := by
    by_contra hne
    have h0 : (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    have hmem : w ⟨0, Nat.pos_of_ne_zero hne⟩ ∈ Finset.univ.image w := Finset.mem_image_of_mem w h0
    have hpos : 0 < (Finset.univ.image w).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  subst hd
  refine ⟨rfl, ?_⟩
  let C : ℝ := φ Fin.elim0
  have hC01 : 0 ≤ C ∧ C ≤ 1 := hφ01 Fin.elim0
  have hV_eq : ∀ t : Fin m → ℝ,
      (∑' b : Fin 0 → ℤ, φ fun i =>
        b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) = C := fun t => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℤ) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    congr 1; funext i; exact i.elim0
  have hBN_ne : (Fintype.piFinset (fun i : Fin m => Ico (0 : ℤ) (N i))).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Ico.mpr ⟨le_refl 0, by exact_mod_cast hN_pos i⟩
  have hrew : (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
      (f x - a) * ∑' b : Fin 0 → ℤ, φ fun i =>
        b i - aeval (Sum.elim (fun j => (x j : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) =
      ((𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x) - a) * C := by
    simp_rw [hV_eq, mul_comm _ C]
    rw [← Finset.mul_expect, Finset.expect_sub_distrib, Finset.expect_const hBN_ne, mul_comm]
  rw [hrew] at hscore
  have hexp_pos : 0 < exp (-p) := Real.exp_pos (-p)
  have hpos : 0 < (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x) - a := by nlinarith
  nlinarith

lemma V_bounds {m d : ℕ} (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (φ : (Fin d → ℝ) → ℝ)
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφsupp : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4)
    (t : Fin m → ℝ) :
    0 ≤ (∑' b : Fin d → ℤ, φ fun i =>
      b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) ∧
    (∑' b : Fin d → ℤ, φ fun i =>
      b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) ≤ 1 := by
  let g : (Fin d → ℤ) → ℝ := fun b =>
    φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  have huniq : ∀ b₁ b₂ : Fin d → ℤ, g b₁ ≠ 0 → g b₂ ≠ 0 → b₁ = b₂ := by
    intro b₁ b₂ hb₁ hb₂
    have h1 := hφsupp _ hb₁
    have h2 := hφsupp _ hb₂
    have hcoord : ∀ (k : ℕ) (hk : k < d), b₁ ⟨k, hk⟩ = b₂ ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        let i : Fin d := ⟨k, hk⟩
        have heq_prev : (fun j : Fin i => (b₁ (j.castLE i.2.le) : ℝ)) =
            (fun j : Fin i => (b₂ (j.castLE i.2.le) : ℝ)) := by
          funext j
          have := ih j.1 j.2 (lt_trans j.2 hk)
          exact congrArg (Int.cast : ℤ → ℝ) this
        have h1i := h1 i
        have h2i := h2 i
        rw [heq_prev] at h1i
        have habs : |(b₁ i : ℝ) - (b₂ i : ℝ)| ≤ 1 / 2 := by
          have htri := abs_sub_le (b₁ i : ℝ)
            (aeval (Sum.elim t fun j => (b₂ (j.castLE i.2.le) : ℝ)) (P i)) (b₂ i : ℝ)
          rw [abs_sub_comm (aeval _ (P i)) (b₂ i : ℝ)] at htri
          linarith
        have hlt : |(b₁ i - b₂ i : ℤ)| < 1 := by
          have : ((|(b₁ i - b₂ i : ℤ)| : ℤ) : ℝ) < (1 : ℤ) := by
            push_cast
            linarith
          exact_mod_cast this
        have hzero : b₁ i - b₂ i = 0 := Int.abs_lt_one_iff.mp hlt
        change b₁ i = b₂ i
        omega
    funext i
    exact hcoord i.1 i.2
  by_cases hex : ∃ b₀, g b₀ ≠ 0
  · obtain ⟨b₀, hb₀⟩ := hex
    have htsum : ∑' b, g b = g b₀ := by
      refine tsum_eq_single b₀ ?_
      intro b hb
      by_contra hne
      exact hb (huniq b b₀ hne hb₀)
    simpa only [g] using htsum.symm ▸ hφ01 _
  · push Not at hex
    have htsum : ∑' b, g b = 0 := by simp [hex]
    simpa only [g] using htsum.symm ▸ ⟨le_refl 0, zero_le_one⟩

lemma mem_restrictSupport_C {σ : Type*} [DecidableEq σ] (W : σ → ℕ) (k : ℕ) (c : ℝ) :
    (C c : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {m : σ →₀ ℕ | m.weight W ≤ k} := by
  rw [MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm0 : m = 0 := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    by_contra hne
    exact hm (if_neg (Ne.symm hne))
  subst hm0
  simp

lemma mem_restrictSupport_weight_mul {σ : Type*} [DecidableEq σ] (W : σ → ℕ) {k₁ k₂ : ℕ}
    {p q : MvPolynomial σ ℝ}
    (hp : p ∈ restrictSupport ℝ {m : σ →₀ ℕ | m.weight W ≤ k₁})
    (hq : q ∈ restrictSupport ℝ {m : σ →₀ ℕ | m.weight W ≤ k₂}) :
    p * q ∈ restrictSupport ℝ {m : σ →₀ ℕ | m.weight W ≤ k₁ + k₂} := by
  rw [MvPolynomial.mem_restrictSupport_iff] at hp hq ⊢
  intro m hm
  have hadd := MvPolynomial.support_mul p q hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hadd
  have ha' : a.weight W ≤ k₁ := hp ha
  have hb' : b.weight W ≤ k₂ := hq hb
  change (a + b).weight W ≤ k₁ + k₂
  rw [map_add]
  omega

lemma mem_restrictSupport_weight_pow {σ : Type*} [DecidableEq σ] (W : σ → ℕ) {k : ℕ}
    {p : MvPolynomial σ ℝ}
    (hp : p ∈ restrictSupport ℝ {m : σ →₀ ℕ | m.weight W ≤ k}) :
    ∀ e : ℕ, p ^ e ∈ restrictSupport ℝ {m : σ →₀ ℕ | m.weight W ≤ e * k}
  | 0 => by
    rw [pow_zero]
    simpa using mem_restrictSupport_C W 0 (1 : ℝ)
  | e + 1 => by
    rw [pow_succ]
    have hmul := mem_restrictSupport_weight_mul W (mem_restrictSupport_weight_pow W hp e) hp
    convert hmul using 2
    ext m
    simp [Nat.succ_mul]

lemma mvpoly_affine_sub_mem {m d : ℕ} (w : Fin d → ℕ) (i : Fin d)
    (a r : Fin m → ℝ) (P : MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (hP : P ∈ restrictSupport ℝ
      {mon | mon.weight (Sum.elim (1 : Fin m → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) :
    aeval (Sum.elim
      (fun j : Fin m => (C (a j) + C (r j) * X (Sum.inl j) : MvPolynomial (Fin m ⊕ Fin i) ℝ))
      (fun j : Fin i => X (Sum.inr j))) P ∈
    restrictSupport ℝ
      {mon | mon.weight (Sum.elim (1 : Fin m → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i} := by
  let W : Fin m ⊕ Fin i → ℕ := Sum.elim (1 : Fin m → ℕ) fun j => w (j.castLE i.2.le)
  let g : Fin m ⊕ Fin i → MvPolynomial (Fin m ⊕ Fin i) ℝ := Sum.elim
    (fun j : Fin m => C (a j) + C (r j) * X (Sum.inl j))
    (fun j : Fin i => X (Sum.inr j))
  have hg : ∀ x, g x ∈ restrictSupport ℝ {mon | mon.weight W ≤ W x} := by
    intro x
    cases x with
    | inl j =>
      have hW : W (Sum.inl j) = 1 := rfl
      rw [hW]
      have hC1 := mem_restrictSupport_C W 1 (a j)
      have hC0 := mem_restrictSupport_C W 0 (r j)
      have hX : (X (Sum.inl j) : MvPolynomial (Fin m ⊕ Fin i) ℝ) ∈
          restrictSupport ℝ {mon | mon.weight W ≤ 1} := by
        rw [MvPolynomial.mem_restrictSupport_iff]
        intro mon hmon
        have hm1 : mon = Finsupp.single (Sum.inl j) 1 := by
          simpa [MvPolynomial.support_X] using hmon
        subst hm1
        simp [Finsupp.weight_apply, W]
      have hmul := mem_restrictSupport_weight_mul W hC0 hX
      rw [zero_add] at hmul
      exact Submodule.add_mem _ hC1 hmul
    | inr j =>
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro mon hmon
      dsimp only [g, Sum.elim_inr] at hmon
      have hm1 : mon = Finsupp.single (Sum.inr j) 1 := by
        simpa [MvPolynomial.support_X] using hmon
      subst hm1
      simp [Finsupp.weight_apply, W]
  have hprod : ∀ (s : Finset (Fin m ⊕ Fin i)) (mon : (Fin m ⊕ Fin i) →₀ ℕ),
      ∏ x ∈ s, g x ^ mon x ∈ restrictSupport ℝ {m' | m'.weight W ≤ ∑ x ∈ s, mon x * W x} := by
    intro s mon
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      simpa using mem_restrictSupport_C W 0 (1 : ℝ)
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact mem_restrictSupport_weight_mul W (mem_restrictSupport_weight_pow W (hg x) (mon x)) ih
  rw [P.as_sum, map_sum]
  rw [MvPolynomial.mem_restrictSupport_iff] at hP
  refine Submodule.sum_mem _ fun mon hmon => ?_
  rw [MvPolynomial.aeval_monomial]
  have hmon_w : mon.weight W ≤ w i := hP hmon
  have hsmul : (MvPolynomial.coeff mon P) • mon.prod (fun x e => g x ^ e) =
      (algebraMap ℝ (MvPolynomial (Fin m ⊕ Fin i) ℝ) (MvPolynomial.coeff mon P)) *
        mon.prod (fun x e => g x ^ e) := by
    rw [Algebra.smul_def]
  rw [← hsmul]
  refine Submodule.smul_mem _ _ ?_
  have hmem := hprod mon.support mon
  rw [MvPolynomial.mem_restrictSupport_iff] at hmem ⊢
  intro m' hm'
  have h1 : m'.weight W ≤ ∑ x ∈ mon.support, mon x * W x := hmem hm'
  have h2 : ∑ x ∈ mon.support, mon x * W x = mon.weight W := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  exact le_trans h1 (h2 ▸ hmon_w)

lemma mvpoly_affine_sub_eval {m i : ℕ} (a r z : Fin m → ℝ) (b : Fin i → ℝ)
    (P : MvPolynomial (Fin m ⊕ Fin i) ℝ) :
    aeval (Sum.elim z b)
      (aeval (Sum.elim
        (fun j : Fin m => (C (a j) + C (r j) * X (Sum.inl j) : MvPolynomial (Fin m ⊕ Fin i) ℝ))
        (fun j : Fin i => X (Sum.inr j))) P) =
    aeval (Sum.elim (fun j => a j + r j * z j) b) P := by
  have halg : (aeval (Sum.elim z b)).comp
      (aeval (Sum.elim
        (fun j : Fin m => (C (a j) + C (r j) * X (Sum.inl j) : MvPolynomial (Fin m ⊕ Fin i) ℝ))
        (fun j : Fin i => X (Sum.inr j)))) =
      aeval (Sum.elim (fun j => a j + r j * z j) b) := by
    apply MvPolynomial.algHom_ext
    intro x
    cases x with
    | inl j => simp
    | inr j => simp
  exact AlgHom.congr_fun halg P

lemma grid_residue_pigeonhole {m : ℕ} (l r : Fin m → ℕ)
    (hr_pos : ∀ i, 0 < r i) (hr_le_l : ∀ i, r i ≤ l i)
    (g : ((i : Fin m) → Fin (l i)) → ℝ)
    (hg_le1 : ∀ x, g x ≤ 1)
    {ε : ℝ} (hε : 0 < ε)
    (havg : ε ≤ 𝔼 x : (i : Fin m) → Fin (l i), g x)
    (hrem : ∑ i : Fin m, ((l i % r i : ℕ) : ℝ) / (l i : ℝ) ≤ ε / 4) :
    ∃ a : (i : Fin m) → Fin (r i),
      3 / 4 * ε ≤ 𝔼 z : (i : Fin m) → Fin (l i / r i),
        g (fun i => ⟨(a i : ℕ) + r i * (z i : ℕ), by
          have h1 : (a i : ℕ) + r i * (z i : ℕ) < r i + r i * (z i : ℕ) := by linarith [(a i).2]
          have h2 : r i + r i * (z i : ℕ) = ((z i : ℕ) + 1) * r i := by ring
          have h3 : ((z i : ℕ) + 1) * r i ≤ (l i / r i) * r i := Nat.mul_le_mul_right (r i) (z i).2
          have h4 : (l i / r i) * r i ≤ l i := Nat.div_mul_le_self (l i) (r i)
          omega⟩) := by
  let l' : Fin m → ℕ := fun i => l i / r i
  have hl_pos : ∀ i, 0 < l i := fun i => lt_of_lt_of_le (hr_pos i) (hr_le_l i)
  have hl'_pos : ∀ i, 0 < l' i := fun i => Nat.div_pos (hr_le_l i) (hr_pos i)
  let C_grid : Finset ((i : Fin m) → Fin (l i)) :=
    Finset.univ.filter (fun x => ∀ i, (x i : ℕ) < l' i * r i)
  have hC_card : (C_grid.card : ℝ) = ∏ i : Fin m, ((l' i * r i : ℕ) : ℝ) := by
    have hbij : C_grid.card = ∏ i : Fin m, (l' i * r i) := by
      have hcard_eq : C_grid.card = Fintype.card ((i : Fin m) → Fin (l' i * r i)) := by
        refine Finset.card_bij
          (fun x hx => fun i => ⟨(x i : ℕ), (Finset.mem_filter.mp hx).2 i⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ heq => funext fun i => Fin.ext (Fin.mk.inj (congr_fun heq i)))
          (fun y _ => ⟨fun i => ⟨(y i : ℕ), lt_of_lt_of_le (y i).2 (Nat.div_mul_le_self (l i) (r i))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (y i).2⟩, by funext i; exact Fin.ext rfl⟩)
      rw [hcard_eq, Fintype.card_pi]
      simp
    rw [hbij, Nat.cast_prod]
  have huniv_card : ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) =
      ∏ i : Fin m, (l i : ℝ) := by
    rw [Finset.card_univ, Fintype.card_pi, Nat.cast_prod]
    simp
  have huniv_pos : (0 : ℝ) < ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) := by
    rw [huniv_card]
    exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hl_pos i)
  have hdiff_ratio : (((Finset.univ \ C_grid).card : ℝ)) /
      ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) ≤ ε / 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C_grid),
        Nat.cast_sub (Finset.card_le_card (Finset.subset_univ C_grid)), sub_div,
        div_self huniv_pos.ne']
    have hprod_div : (C_grid.card : ℝ) /
        ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) =
        ∏ i : Fin m, (1 - ((l i % r i : ℕ) : ℝ) / (l i : ℝ)) := by
      rw [hC_card, huniv_card, ← Finset.prod_div_distrib]
      congr 1; funext i
      have hli_pos : (0 : ℝ) < (l i : ℝ) := Nat.cast_pos.mpr (hl_pos i)
      have hadd : ((l' i * r i : ℕ) : ℝ) + ((l i % r i : ℕ) : ℝ) = (l i : ℝ) := by
        exact_mod_cast Nat.div_add_mod' (l i) (r i)
      field_simp [hli_pos.ne']
      linarith
    rw [hprod_div]
    have hbern := bernoulli_prod_bound (Finset.univ : Finset (Fin m))
      (fun i => ((l i % r i : ℕ) : ℝ) / (l i : ℝ)) (fun i _ => by
        have hli_pos : (0 : ℝ) < (l i : ℝ) := Nat.cast_pos.mpr (hl_pos i)
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hli_pos]
        exact_mod_cast le_trans (le_of_lt (Nat.mod_lt (l i) (hr_pos i))) (hr_le_l i))
    linarith
  have hsum_C : (3 / 4 * ε) * (C_grid.card : ℝ) ≤ ∑ x ∈ C_grid, g x := by
    have hsum_univ : ε * ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) ≤
        ∑ x : (i : Fin m) → Fin (l i), g x := by
      rw [Finset.expect_eq_sum_div_card] at havg
      exact (le_div_iff₀ huniv_pos).mp havg
    have hsum_diff : ∑ x ∈ Finset.univ \ C_grid, g x ≤
        (ε / 4) * ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) := by
      calc ∑ x ∈ Finset.univ \ C_grid, g x ≤ ∑ _x ∈ Finset.univ \ C_grid, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => hg_le1 x
        _ = ((Finset.univ \ C_grid).card : ℝ) := by simp
        _ ≤ (ε / 4) * ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) :=
            (div_le_iff₀ huniv_pos).mp hdiff_ratio
    have hsplit : ∑ x : (i : Fin m) → Fin (l i), g x =
        ∑ x ∈ Finset.univ \ C_grid, g x + ∑ x ∈ C_grid, g x :=
      (Finset.sum_sdiff (Finset.subset_univ C_grid)).symm
    have hle_card : (C_grid.card : ℝ) ≤
        ((Finset.univ : Finset ((i : Fin m) → Fin (l i))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_univ C_grid)
    nlinarith
  let map_az : ((i : Fin m) → Fin (r i)) → ((i : Fin m) → Fin (l' i)) → ((i : Fin m) → Fin (l i)) :=
    fun a z i => ⟨(a i : ℕ) + r i * (z i : ℕ), by
      have h1 : (a i : ℕ) + r i * (z i : ℕ) < r i + r i * (z i : ℕ) := by linarith [(a i).2]
      have h2 : r i + r i * (z i : ℕ) = ((z i : ℕ) + 1) * r i := by ring
      have h3 : ((z i : ℕ) + 1) * r i ≤ l' i * r i := Nat.mul_le_mul_right (r i) (z i).2
      have h4 : l' i * r i ≤ l i := Nat.div_mul_le_self (l i) (r i)
      omega⟩
  have hpart : ∑ x ∈ C_grid, g x =
      ∑ a : (i : Fin m) → Fin (r i), ∑ z : (i : Fin m) → Fin (l' i), g (map_az a z) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => map_az p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, z⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      show (a i : ℕ) + r i * (z i : ℕ) < l' i * r i
      have h1 : (a i : ℕ) + r i * (z i : ℕ) < r i + r i * (z i : ℕ) := by linarith [(a i).2]
      have h2 : r i + r i * (z i : ℕ) = ((z i : ℕ) + 1) * r i := by ring
      have h3 : ((z i : ℕ) + 1) * r i ≤ l' i * r i := Nat.mul_le_mul_right (r i) (z i).2
      omega
    · rintro ⟨a₁, z₁⟩ _ ⟨a₂, z₂⟩ _ heq
      have hcoord : ∀ i, a₁ i = a₂ i ∧ z₁ i = z₂ i := fun i => by
        have hi : (a₁ i : ℕ) + r i * (z₁ i : ℕ) = (a₂ i : ℕ) + r i * (z₂ i : ℕ) :=
          congrArg Fin.val (congr_fun heq i)
        have hz : (z₁ i : ℕ) = (z₂ i : ℕ) := by
          have h1 := Nat.add_mul_div_left (a₁ i : ℕ) (z₁ i : ℕ) (hr_pos i)
          have h2 := Nat.add_mul_div_left (a₂ i : ℕ) (z₂ i : ℕ) (hr_pos i)
          rw [Nat.div_eq_of_lt (a₁ i).2, zero_add] at h1
          rw [Nat.div_eq_of_lt (a₂ i).2, zero_add] at h2
          rw [← h1, ← h2, hi]
        rw [hz] at hi
        exact ⟨Fin.ext (by omega), Fin.ext hz⟩
      exact Prod.ext (funext fun i => (hcoord i).1) (funext fun i => (hcoord i).2)
    · intro x hx
      have hx_lt := (Finset.mem_filter.mp hx).2
      let a : (i : Fin m) → Fin (r i) := fun i => ⟨(x i : ℕ) % r i, Nat.mod_lt _ (hr_pos i)⟩
      let z : (i : Fin m) → Fin (l' i) := fun i =>
        ⟨(x i : ℕ) / r i, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx_lt i)⟩
      refine ⟨(a, z), Finset.mem_univ _, ?_⟩
      funext i
      exact Fin.ext (by
        show (x i : ℕ) % r i + r i * ((x i : ℕ) / r i) = (x i : ℕ)
        rw [add_comm]; exact Nat.div_add_mod (x i : ℕ) (r i))
    · intro _ _; rfl
  have hr_ne : (Finset.univ : Finset ((i : Fin m) → Fin (r i))).Nonempty :=
    ⟨fun i => ⟨0, hr_pos i⟩, Finset.mem_univ _⟩
  have hl'_card_pos : (0 : ℝ) < ((Finset.univ : Finset ((i : Fin m) → Fin (l' i))).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_pi, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => by simp [hl'_pos i]
  have hsum_target : ∑ _a : (i : Fin m) → Fin (r i),
      ((3 / 4 * ε) * ((Finset.univ : Finset ((i : Fin m) → Fin (l' i))).card : ℝ)) ≤
      ∑ a : (i : Fin m) → Fin (r i), ∑ z : (i : Fin m) → Fin (l' i), g (map_az a z) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, ← hpart]
    have hcard_eq : (∏ i : Fin m, (r i : ℝ)) *
        ((Finset.univ : Finset ((i : Fin m) → Fin (l' i))).card : ℝ) = (C_grid.card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_pi, Nat.cast_prod, hC_card, ← Finset.prod_mul_distrib]
      congr 1; funext i
      simp only [Fintype.card_fin, Nat.cast_mul, mul_comm]
    have hcard_cast : ((∏ i : Fin m, Fintype.card (Fin (r i)) : ℕ) : ℝ) = ∏ i : Fin m, (r i : ℝ) := by
      simp [Nat.cast_prod]
    rw [hcard_cast]
    calc (∏ i : Fin m, (r i : ℝ)) *
          ((3 / 4 * ε) * ((Finset.univ : Finset ((i : Fin m) → Fin (l' i))).card : ℝ))
        = (3 / 4 * ε) * ((∏ i : Fin m, (r i : ℝ)) *
          ((Finset.univ : Finset ((i : Fin m) → Fin (l' i))).card : ℝ)) := by ring
      _ = (3 / 4 * ε) * (C_grid.card : ℝ) := by rw [hcard_eq]
      _ ≤ ∑ x ∈ C_grid, g x := hsum_C
  obtain ⟨a, -, ha_sum⟩ := Finset.exists_le_of_sum_le hr_ne hsum_target
  refine ⟨a, ?_⟩
  rw [Finset.expect_eq_sum_div_card]
  exact (le_div_iff₀ hl'_card_pos).mpr ha_sum

lemma sync_steps {s m D : ℕ} (hm : 0 < m)
    {P : Fin m → ℕ} {f : (Fin m → ℤ) → ℝ} {Λ' c : ℝ}
    (hc : 1 ≤ c) (hΛ0 : 0 ≤ Λ')
    (hP_large : ∀ i, exp ((m + 2 : ℝ) * c + 3 * (m : ℝ)) ≤ (P i : ℝ))
    (hf : ∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)), f x ∈ Set.Icc 0 1)
    (hvec : ∃ (q u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ)
      (P_poly : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i, 0 < q i) ∧ (∀ i j, j < l i → u i + q i * j < P i) ∧
      (∀ i, exp (-c) * (P i : ℝ) ≤ (l i : ℝ)) ∧
      ((∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
        (∀ i, P_poly i ∈ restrictSupport ℝ
          {mon | mon.weight (Sum.elim (1 : Fin m → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
      d ≤ D ∧ (d : ℝ) + log (1 + (L : ℝ)) ≤ c ∧
      exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) - Λ') *
          ∑' b : Fin d → ℤ, φ fun i =>
            b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
              fun j => (b (j.castLE i.2.le) : ℝ)) (P_poly i)) :
    ∃ Q > 0, ∃ (u' l' : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ)
      (P_poly' : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l' i → u' i + Q * j < P i) ∧
      (∀ i, exp (-((m + 1 : ℝ) * c + (m : ℝ) + 1)) * (P i : ℝ) ≤ (l' i : ℝ)) ∧
      ((∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
        (∀ i, P_poly' i ∈ restrictSupport ℝ
          {mon | mon.weight (Sum.elim (1 : Fin m → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
      d ≤ D ∧ (d : ℝ) + log (1 + (L : ℝ)) ≤ (m + 1 : ℝ) * c + (m : ℝ) + 1 ∧
      exp (-((m + 1 : ℝ) * c + (m : ℝ) + 1)) ≤ 𝔼 x : (i : Fin m) → Fin (l' i),
        (f (fun i => ((u' i + Q * (x i : ℕ) : ℕ) : ℤ)) - Λ') *
          ∑' b : Fin d → ℤ, φ fun i =>
            b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
              fun j => (b (j.castLE i.2.le) : ℝ)) (P_poly' i) := by
  obtain ⟨q, u, l, d, w, P_poly, φ, L, hq_pos, hin, hlen, hG, hdD, hcost, hscore⟩ := hvec
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hP_pos : ∀ i, (0 : ℝ) < (P i : ℝ) := fun i => lt_of_lt_of_le (Real.exp_pos _) (hP_large i)
  have hl_ge_exp : ∀ i, exp ((m + 1 : ℝ) * c + 3 * (m : ℝ)) ≤ (l i : ℝ) := fun i => by
    calc exp ((m + 1 : ℝ) * c + 3 * (m : ℝ))
        = exp (-c) * exp ((m + 2 : ℝ) * c + 3 * (m : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ exp (-c) * (P i : ℝ) := mul_le_mul_of_nonneg_left (hP_large i) (Real.exp_pos _).le
      _ ≤ (l i : ℝ) := hlen i
  have hl_ge2 : ∀ i, 2 ≤ l i := fun i => by
    have h5 : (5 : ℝ) ≤ (m + 1 : ℝ) * c + 3 * (m : ℝ) := by nlinarith
    have h6 : (6 : ℝ) ≤ exp ((m + 1 : ℝ) * c + 3 * (m : ℝ)) := by
      linarith [Real.add_one_le_exp ((m + 1 : ℝ) * c + 3 * (m : ℝ))]
    have : (2 : ℝ) ≤ (l i : ℝ) := le_trans (by norm_num) (le_trans h6 (hl_ge_exp i))
    exact_mod_cast this
  have hq_le : ∀ i, (q i : ℝ) ≤ exp (c + 1) := fun i => by
    have hli_pos : 0 < l i := by linarith [hl_ge2 i]
    have hlt := hin i (l i - 1) (Nat.sub_lt hli_pos zero_lt_one)
    have hmul : (q i : ℝ) * ((l i - 1 : ℕ) : ℝ) ≤ (P i : ℝ) := by
      have : q i * (l i - 1) ≤ P i := by omega
      exact_mod_cast this
    have hhalf : (l i : ℝ) / 2 ≤ ((l i - 1 : ℕ) : ℝ) := by
      have h2 := hl_ge2 i
      rw [Nat.cast_sub (by omega : 1 ≤ l i), Nat.cast_one]
      have : (2 : ℝ) ≤ (l i : ℝ) := by exact_mod_cast h2
      linarith
    have hmul2 : (q i : ℝ) * (exp (-c) * (P i : ℝ) / 2) ≤ (P i : ℝ) := by
      calc (q i : ℝ) * (exp (-c) * (P i : ℝ) / 2)
          ≤ (q i : ℝ) * ((l i : ℝ) / 2) := by gcongr; exact hlen i
        _ ≤ (q i : ℝ) * ((l i - 1 : ℕ) : ℝ) := by gcongr
        _ ≤ (P i : ℝ) := hmul
    have hq2 : (q i : ℝ) ≤ 2 * exp c := by
      have h1 : (q i : ℝ) * exp (-c) / 2 ≤ 1 := by
        have hPpos := hP_pos i
        nlinarith [mul_div_assoc (q i : ℝ) (exp (-c) * (P i : ℝ)) 2]
      have hexp_inv : exp (-c) * exp c = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos c]
    calc (q i : ℝ) ≤ 2 * exp c := hq2
      _ ≤ exp 1 * exp c := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos c).le
      _ = exp (c + 1) := by rw [← Real.exp_add]; congr 1; ring
  let Q : ℕ := ∏ i : Fin m, q i
  let r : Fin m → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, q j
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ => hq_pos i
  have hr_pos : ∀ i, 0 < r i := fun i => Finset.prod_pos fun j _ => hq_pos j
  have hqr_eq : ∀ i, q i * r i = Q := fun i =>
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
  have hQ_le : (Q : ℝ) ≤ exp ((m : ℝ) * (c + 1)) := by
    rw [Nat.cast_prod]
    calc ∏ i : Fin m, (q i : ℝ) ≤ ∏ _i : Fin m, exp (c + 1) :=
          Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hq_le i)
      _ = exp (c + 1) ^ m := by simp
      _ = exp ((m : ℝ) * (c + 1)) := by rw [← Real.exp_nat_mul]
  have hr_le : ∀ i, (r i : ℝ) ≤ exp ((m : ℝ) * (c + 1)) := fun i => by
    have hrQ : r i ≤ Q := by
      rw [← hqr_eq i]
      exact Nat.le_mul_of_pos_left (r i) (hq_pos i)
    exact le_trans (by exact_mod_cast hrQ) hQ_le
  have h4m_le : 4 * (m : ℝ) ≤ exp (2 * (m : ℝ)) := by
    have h1 : 1 + (m : ℝ) ≤ exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    have h2 : 4 * (m : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by nlinarith
    have h3 : (1 + (m : ℝ)) ^ 2 ≤ (exp (m : ℝ)) ^ 2 := by nlinarith
    have h4 : (exp (m : ℝ)) ^ 2 = exp (2 * (m : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have h4mr_le_l : ∀ i, 4 * (m : ℝ) * exp c * (r i : ℝ) ≤ (l i : ℝ) := fun i => by
    calc 4 * (m : ℝ) * exp c * (r i : ℝ)
        ≤ exp (2 * (m : ℝ)) * exp c * exp ((m : ℝ) * (c + 1)) := by
          gcongr; exact hr_le i
      _ = exp ((m + 1 : ℝ) * c + 3 * (m : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (l i : ℝ) := hl_ge_exp i
  have hr_le_l : ∀ i, r i ≤ l i := fun i => by
    have h1 : (1 : ℝ) ≤ 4 * (m : ℝ) * exp c := by
      have : (1 : ℝ) ≤ exp c := Real.one_le_exp (by linarith)
      nlinarith
    have hr0 : (0 : ℝ) ≤ (r i : ℝ) := Nat.cast_nonneg (r i)
    have : (r i : ℝ) ≤ (l i : ℝ) := by nlinarith [h4mr_le_l i]
    exact_mod_cast this
  have hrem_sum : ∑ i : Fin m, ((l i % r i : ℕ) : ℝ) / (l i : ℝ) ≤ exp (-c) / 4 := by
    have hterm : ∀ i : Fin m, ((l i % r i : ℕ) : ℝ) / (l i : ℝ) ≤ exp (-c) / (4 * (m : ℝ)) := fun i => by
      have hli_pos : (0 : ℝ) < (l i : ℝ) := Nat.cast_pos.mpr (by linarith [hl_ge2 i])
      have hmod : ((l i % r i : ℕ) : ℝ) ≤ (r i : ℝ) := by exact_mod_cast le_of_lt (Nat.mod_lt (l i) (hr_pos i))
      rw [div_le_div_iff₀ hli_pos (by positivity)]
      have h4 := h4mr_le_l i
      have hexp_inv : exp (-c) * exp c = 1 := by rw [← Real.exp_add]; simp
      have h4' : 4 * (m : ℝ) * (r i : ℝ) ≤ exp (-c) * (l i : ℝ) := by
        have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-c)).le
        calc 4 * (m : ℝ) * (r i : ℝ)
            = exp (-c) * (4 * (m : ℝ) * exp c * (r i : ℝ)) := by
              rw [show exp (-c) * (4 * (m : ℝ) * exp c * (r i : ℝ)) =
                  (exp (-c) * exp c) * (4 * (m : ℝ) * (r i : ℝ)) by ring, hexp_inv, one_mul]
          _ ≤ exp (-c) * (l i : ℝ) := this
      nlinarith
    calc ∑ i : Fin m, ((l i % r i : ℕ) : ℝ) / (l i : ℝ)
        ≤ ∑ _i : Fin m, exp (-c) / (4 * (m : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (m : ℝ) * (exp (-c) / (4 * (m : ℝ))) := by simp
      _ = exp (-c) / 4 := by
          have hm_ne : (m : ℝ) ≠ 0 := by linarith
          field_simp [hm_ne]
  have hg_le1 : ∀ x : (i : Fin m) → Fin (l i),
      ((f (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) - Λ') *
        (∑' b : Fin d → ℤ, φ fun i =>
          b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
            fun j => (b (j.castLE i.2.le) : ℝ)) (P_poly i))) ≤ 1 := fun x => by
    have hV := V_bounds P_poly φ hG.2.2.2.1 hG.2.2.2.2.1 (fun j => ((x j : ℕ) : ℝ))
    have hx_mem : (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) ∈
        Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)) := by
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast hin i (x i : ℕ) (x i).2⟩
    have hf1 : f (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) ≤ 1 := (hf _ hx_mem).2
    nlinarith
  obtain ⟨a, ha_exp⟩ := grid_residue_pigeonhole l r hr_pos hr_le_l _ hg_le1 (Real.exp_pos (-c)) hscore hrem_sum
  let u' : Fin m → ℕ := fun i => u i + q i * (a i : ℕ)
  let l' : Fin m → ℕ := fun i => l i / r i
  let P_poly' : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ := fun i =>
    aeval (Sum.elim
      (fun j : Fin m => (C ((a j : ℕ) : ℝ) + C (r j : ℝ) * X (Sum.inl j) :
        MvPolynomial (Fin m ⊕ Fin i) ℝ))
      (fun j : Fin i => X (Sum.inr j))) (P_poly i)
  have hscore_eq :
      (𝔼 z : (i : Fin m) → Fin (l' i),
        (f (fun i => ((u i + q i * ((a i : ℕ) + r i * (z i : ℕ)) : ℕ) : ℤ)) - Λ') *
          ∑' b : Fin d → ℤ, φ fun i =>
            b i - aeval (Sum.elim (fun j => (((a j : ℕ) + r j * (z j : ℕ) : ℕ) : ℝ))
              fun j => (b (j.castLE i.2.le) : ℝ)) (P_poly i)) =
      (𝔼 z : (i : Fin m) → Fin (l' i),
        (f (fun i => ((u' i + Q * (z i : ℕ) : ℕ) : ℤ)) - Λ') *
          ∑' b : Fin d → ℤ, φ fun i =>
            b i - aeval (Sum.elim (fun j => ((z j : ℕ) : ℝ))
              fun j => (b (j.castLE i.2.le) : ℝ)) (P_poly' i)) := by
    refine Finset.expect_congr rfl fun z _ => ?_
    congr 1
    · congr 1; congr 1; funext i
      have heq : u i + q i * ((a i : ℕ) + r i * (z i : ℕ)) = u' i + Q * (z i : ℕ) := by
        dsimp only [u']; rw [← hqr_eq i]; ring
      rw [heq]
    · refine tsum_congr fun b => ?_
      congr 1; funext i; congr 1
      dsimp only [P_poly']
      rw [mvpoly_affine_sub_eval]
      congr 2; funext x
      cases x with
      | inl j => simp [Nat.cast_add, Nat.cast_mul]
      | inr j => rfl
  refine ⟨Q, hQ_pos, u', l', d, w, P_poly', φ, L, ?_, ?_, ?_, hdD, ?_, ?_⟩
  · intro i j hj
    have harg : (a i : ℕ) + r i * j < l i := by
      have h1 : (a i : ℕ) + r i * j < r i + r i * j := by linarith [(a i).2]
      have h2 : r i + r i * j = (j + 1) * r i := by ring
      have h3 : (j + 1) * r i ≤ l' i * r i := Nat.mul_le_mul_right (r i) hj
      have h4 : l' i * r i ≤ l i := Nat.div_mul_le_self (l i) (r i)
      omega
    have heq : u' i + Q * j = u i + q i * ((a i : ℕ) + r i * j) := by
      dsimp only [u']; rw [← hqr_eq i]; ring
    rw [heq]
    exact hin i _ harg
  · intro i
    have hadd : (l' i : ℝ) * (r i : ℝ) + ((l i % r i : ℕ) : ℝ) = (l i : ℝ) := by
      exact_mod_cast Nat.div_add_mod' (l i) (r i)
    have hmod_le : ((l i % r i : ℕ) : ℝ) ≤ (l i : ℝ) / 2 := by
      have hmod : ((l i % r i : ℕ) : ℝ) ≤ (r i : ℝ) := by
        exact_mod_cast le_of_lt (Nat.mod_lt (l i) (hr_pos i))
      have h4 := h4mr_le_l i
      have h1 : (2 : ℝ) ≤ 4 * (m : ℝ) * exp c := by
        have : (1 : ℝ) ≤ exp c := Real.one_le_exp (by linarith)
        nlinarith
      have hr0 : (0 : ℝ) ≤ (r i : ℝ) := Nat.cast_nonneg (r i)
      nlinarith
    have hl'r : (l i : ℝ) / 2 ≤ (l' i : ℝ) * (r i : ℝ) := by linarith
    have hr_posR : (0 : ℝ) < (r i : ℝ) := Nat.cast_pos.mpr (hr_pos i)
    have h2r_le : 2 * (r i : ℝ) ≤ exp ((m : ℝ) * (c + 1) + 1) := by
      calc 2 * (r i : ℝ) ≤ exp 1 * exp ((m : ℝ) * (c + 1)) := by
            gcongr; exact hr_le i
        _ = exp ((m : ℝ) * (c + 1) + 1) := by rw [← Real.exp_add]; congr 1; ring
    calc exp (-((m + 1 : ℝ) * c + (m : ℝ) + 1)) * (P i : ℝ)
        = (exp (-c) * (P i : ℝ)) / exp ((m : ℝ) * (c + 1) + 1) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]
          rw [show exp (-c) * (P i : ℝ) * exp (-((m : ℝ) * (c + 1) + 1)) =
              (exp (-c) * exp (-((m : ℝ) * (c + 1) + 1))) * (P i : ℝ) by ring, ← Real.exp_add]
          congr 2; ring
      _ ≤ (l i : ℝ) / (2 * (r i : ℝ)) :=
          div_le_div₀ (Nat.cast_nonneg (l i)) (hlen i) (by positivity) h2r_le
      _ ≤ (l' i : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  · exact ⟨hG.1, hG.2.1, fun i => mvpoly_affine_sub_mem w i _ _ (P_poly i) (hG.2.2.1 i),
      hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2⟩
  · nlinarith
  · have hexp_cmp : exp (-((m + 1 : ℝ) * c + (m : ℝ) + 1)) ≤ 3 / 4 * exp (-c) := by
      have h1 : exp (-((m + 1 : ℝ) * c + (m : ℝ) + 1)) ≤ exp (-(c + 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : exp (-(c + 1)) = exp (-1) * exp (-c) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      nlinarith [Real.exp_pos (-c)]
    exact le_trans hexp_cmp (hscore_eq ▸ ha_exp)

lemma small_gain_direct {s m D : ℕ} {N : Fin m → ℕ} {f : (Fin m → ℤ) → ℝ}
    {a p Λ' C : ℝ} (hN_pos : ∀ i, 0 < N i) (hC0 : 0 ≤ C) (hpC : p + 1 ≤ C)
    (havg : a + exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x)
    (hgain : Λ' ≤ a + exp (-(p + 2))) :
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-C) * (N i : ℝ) ≤ (l i : ℝ)) ∧
      ((∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
        (∀ i, P i ∈ restrictSupport ℝ
          {mon | mon.weight (Sum.elim (1 : Fin m → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
      d ≤ D ∧ (d : ℝ) + log (1 + (L : ℝ)) ≤ C ∧
      exp (-C) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ') *
          ∑' b : Fin d → ℤ, φ fun i =>
            b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
              fun j => (b (j.castLE i.2.le) : ℝ)) (P i) := by
  have hexp1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ exp 2 := by
    have : (2 : ℝ) ^ 2 ≤ (exp 1) ^ 2 := by nlinarith
    have hsq : (exp 1) ^ 2 = exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    linarith
  have hBN_ne : (Fintype.piFinset (fun i : Fin m => Ico (0 : ℤ) (N i))).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Ico.mpr ⟨le_refl 0, by exact_mod_cast hN_pos i⟩
  refine ⟨1, zero_lt_one, fun _ => 0, N, 0, Fin.elim0, fun i => i.elim0, fun _ => 1, 0,
    fun i j hj => by dsimp only; omega, ?_, ?_, Nat.zero_le D, ?_, ?_⟩
  · intro i
    have hle1 : exp (-C) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) (N i)]
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => ⟨zero_le_one, le_refl 1⟩,
      fun _ _ i => i.elim0, LipschitzWith.const 1⟩
  · simp [hC0]
  · have hps := (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.pull_score
      (m := m) (d := 0) (r₀ := 1) (u₀ := fun _ => 0) (l₀ := N) (f₀ := f) (a₀ := Λ')
      (P₀ := fun i => i.elim0) (φ₀ := fun _ => 1)).symm
    rw [hps]
    have hV1 : ∀ t : Fin m → ℝ,
        (∑' b : Fin 0 → ℤ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) fun i =>
          b i - aeval (Sum.elim t fun j : Fin i => (b (j.castLE i.2.le) : ℝ))
            (i.elim0 : MvPolynomial (Fin m ⊕ Fin i) ℝ)) = 1 := fun _ => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℤ) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    have hrew : (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
        ((fun y => f fun i => ((0 : ℕ) : ℤ) + (1 : ℕ) * y i) x - Λ') *
          ∑' b : Fin 0 → ℤ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) fun i =>
            b i - aeval (Sum.elim (fun i => (x i : ℝ)) fun j : Fin i => (b (j.castLE i.2.le) : ℝ))
              (i.elim0 : MvPolynomial (Fin m ⊕ Fin i) ℝ)) =
        (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x) - Λ' := by
      have hcongr : (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
          ((fun y => f fun i => ((0 : ℕ) : ℤ) + (1 : ℕ) * y i) x - Λ') *
            ∑' b : Fin 0 → ℤ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) fun i =>
              b i - aeval (Sum.elim (fun i => (x i : ℝ)) fun j : Fin i => (b (j.castLE i.2.le) : ℝ))
                (i.elim0 : MvPolynomial (Fin m ⊕ Fin i) ℝ)) =
          𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), (f x - Λ') := by
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [hV1 (fun _ => 0), mul_one]
        have hx : (fun i => ((0 : ℕ) : ℤ) + (1 : ℕ) * x i) = x := funext fun i => by simp
        show f (fun i => ((0 : ℕ) : ℤ) + (1 : ℕ) * x i) - Λ' = f x - Λ'
        rw [hx]
      rw [hcongr, Finset.expect_sub_distrib, Finset.expect_const hBN_ne]
    rw [hrew]
    have he1 : exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have he2 : exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
    have h_diff : exp (-(p + 1)) ≤ exp (-p) - exp (-(p + 2)) := by
      have h1 : exp (-(p + 1)) = exp (-1) * exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : exp (-(p + 2)) = exp (-2) * exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2]
      nlinarith [Real.exp_pos (-p)]
    have h_C : exp (-C) ≤ exp (-(p + 1)) := Real.exp_le_exp.mpr (by linarith)
    linarith

lemma prime_box_to_cube {k n D : ℕ} (hn : 1 ≤ n)
    {p a Λ : ℝ} (hp : 2 ≤ p) (ha : exp (-p) ≤ a)
    (habs : ∀ N' : Fin n → ℕ, (∀ i, (N' i).Prime) → N'.Injective →
      (∀ i j, N' i ≤ 2 ^ (n + 1) * N' j) → (∀ i, exp p ≤ (N' i : ℝ)) →
      ∀ f' : (Fin n → ℤ) → ℝ,
      ((∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N' i)), f' x ∈ Set.Icc 0 1) ∧
        ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k,
          (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N' i)) ∨ f' (u + (j : ℤ) • v) = 0) →
      a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N' i)), f' x →
      ∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ)
        (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
        (∀ i j, j < l i → u i + q * j < N' i) ∧ (∀ i, exp (-p) * (N' i : ℝ) ≤ (l i : ℝ)) ∧
        ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
          (∀ i, P i ∈ restrictSupport ℝ
            {mon | mon.weight (Sum.elim (1 : Fin n → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
        d ≤ D ∧ (d : ℝ) + log (1 + (L : ℝ)) ≤ p ∧
        exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i),
          (f' (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) *
            ∑' b : Fin d → ℤ, φ fun i =>
              b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
                fun j => (b (j.castLE i.2.le) : ℝ)) (P i))
    (M : ℕ) (hM : exp ((p + 2) ^ (n + 3)) ≤ (M : ℝ))
    (f' : (Fin n → ℤ) → ℝ)
    (hf' : (∀ x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (M : ℤ)), f' x ∈ Set.Icc 0 1) ∧
      ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k,
        (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < (M : ℤ))) ∨ f' (u + (j : ℤ) • v) = 0)
    (havg' : a + exp (-(p + 2)) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (M : ℤ)), f' x) :
    ∃ (q u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i, 0 < q i) ∧ (∀ i j, j < l i → u i + q i * j < M) ∧
      (∀ i, exp (-((p + 2) ^ (n + 3))) * (M : ℝ) ≤ (l i : ℝ)) ∧
      ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
        (∀ i, P i ∈ restrictSupport ℝ
          {mon | mon.weight (Sum.elim (1 : Fin n → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
      d ≤ D ∧ (d : ℝ) + log (1 + (L : ℝ)) ≤ (p + 2) ^ (n + 3) ∧
      exp (-((p + 2) ^ (n + 3))) ≤ 𝔼 x : (i : Fin n) → Fin (l i),
        (f' (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) - Λ) *
          ∑' b : Fin d → ℤ, φ fun i =>
            b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
              fun j => (b (j.castLE i.2.le) : ℝ)) (P i) := by
  let p₁ : ℝ := (p + 2) ^ (n + 3)
  let δ : ℝ := exp (-(p + 2))
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2n_le : (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
    calc (2 : ℝ) ^ n ≤ (exp 1) ^ n := pow_le_pow_left₀ (by norm_num) hexp1 n
      _ = exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hn_exp : (n : ℝ) ≤ exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hden_le : 2 * (n : ℝ) * (2 : ℝ) ^ n ≤ exp (2 * (n : ℝ) + 1) := by
    calc 2 * (n : ℝ) * (2 : ℝ) ^ n ≤ exp 1 * exp (n : ℝ) * exp (n : ℝ) := by gcongr
      _ = exp (2 * (n : ℝ) + 1) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp1_ge : 2 * p + 2 * (n : ℝ) + 4 ≤ p₁ := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ p + 1 by linarith) (n + 3)
    have heq : (1 + (p + 1)) ^ (n + 3) = p₁ := by dsimp [p₁]; ring
    rw [heq, Nat.cast_add, Nat.cast_ofNat] at hbern
    nlinarith
  let y : ℝ := (δ / (2 * (n : ℝ) * (2 : ℝ) ^ n)) * (M : ℝ)
  have hy_ge_exp : exp (p + 1) ≤ y := by
    have hden_pos : 0 < 2 * (n : ℝ) * (2 : ℝ) ^ n := by positivity
    have h1 : exp (-(p + 2)) / exp (2 * (n : ℝ) + 1) ≤ δ / (2 * (n : ℝ) * (2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le
    calc exp (p + 1) ≤ exp (p₁ - (p + 2) - (2 * (n : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (exp (-(p + 2)) / exp (2 * (n : ℝ) + 1)) * exp p₁ := by
          rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
      _ ≤ (δ / (2 * (n : ℝ) * (2 : ℝ) ^ n)) * (M : ℝ) := by
          gcongr
  let X : ℕ := ⌊y⌋₊
  have hX_gt_exp : exp p < (X : ℝ) := by
    have h1 : exp p + 1 ≤ exp (p + 1) := by
      have hge1 : 1 ≤ exp p := Real.one_le_exp (by linarith)
      have hmul : exp (p + 1) = exp 1 * exp p := by rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hlt := Nat.lt_floor_add_one y
    linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) < (X : ℝ) := lt_of_le_of_lt (Real.one_le_exp (by linarith)) hX_gt_exp
    exact_mod_cast this.le
  obtain ⟨P, hP_prime, hP_mono, hP_bound⟩ := exists_strictMono_primes_box n X hX1
  have hP_pos : ∀ i, 0 < P i := fun i => (hP_prime i).pos
  have hP_le_M_frac : ∀ i, (P i : ℝ) ≤ (δ / (2 * (n : ℝ))) * (M : ℝ) := fun i => by
    have hPi : P i ≤ 2 ^ n * X :=
      le_trans (hP_bound i).2 (Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by norm_num) i.2))
    have hPiR : (P i : ℝ) ≤ (2 : ℝ) ^ n * (X : ℝ) := by exact_mod_cast hPi
    have hXy : (X : ℝ) ≤ y := Nat.floor_le (le_trans (Real.exp_pos _).le hy_ge_exp)
    calc (P i : ℝ) ≤ (2 : ℝ) ^ n * y :=
          le_trans hPiR (mul_le_mul_of_nonneg_left hXy (by positivity))
      _ = (δ / (2 * (n : ℝ))) * (M : ℝ) := by
          dsimp [y]
          have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n_ne]
  have hPM : ∀ i, P i ≤ M := fun i => by
    have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfrac : δ / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have : (P i : ℝ) ≤ (M : ℝ) := by nlinarith [hP_le_M_frac i, Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM
  have hrem : ∑ i : Fin n, ((M % P i : ℕ) : ℝ) / (M : ℝ) ≤ δ / 2 := by
    have hterm : ∀ i : Fin n, ((M % P i : ℕ) : ℝ) / (M : ℝ) ≤ δ / (2 * (n : ℝ)) := fun i => by
      have hmod : ((M % P i : ℕ) : ℝ) ≤ (P i : ℝ) := by
        exact_mod_cast le_of_lt (Nat.mod_lt M (hP_pos i))
      rw [div_le_iff₀ hM_pos]
      exact le_trans hmod (hP_le_M_frac i)
    calc ∑ i : Fin n, ((M % P i : ℕ) : ℝ) / (M : ℝ)
        ≤ ∑ _i : Fin n, δ / (2 * (n : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ) * (δ / (2 * (n : ℝ))) := by simp
      _ = δ / 2 := by
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          field_simp [hn_ne]
  obtain ⟨b, hb_in, hb_avg⟩ := exists_dense_subbox (fun _ => M) P hP_pos hPM f' hf'.1
    (le_trans (Real.exp_pos _).le ha) (Real.exp_pos _) havg' hrem
  have hin_b : ∀ i j, j < P i → b i * P i + 1 * j < M := fun i j hj => by
    have := hb_in i
    nlinarith
  let g' : (Fin n → ℤ) → ℝ := fun y => f' (fun i => ((b i * P i : ℕ) : ℤ) + (1 : ℕ) * y i)
  have hg'_F : (∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)), g' x ∈ Set.Icc 0 1) ∧
      ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k,
        (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < P i)) ∨ g' (u + (j : ℤ) • v) = 0 :=
    ⟨OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.pull_icc hin_b hf'.1,
     OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.pull_free zero_lt_one hin_b hf'.2⟩
  have hg'_avg : a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)), g' x := by
    have heq : (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)), g' x) =
        𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)),
          f' (fun i => ((b i * P i : ℕ) : ℤ) + x i) := by
      refine Finset.expect_congr rfl fun x _ => ?_
      dsimp only [g']
      simp [Nat.cast_one, one_mul]
    rw [heq]
    linarith [Real.exp_pos (-(p + 2))]
  have hP_bal : ∀ i j, P i ≤ 2 ^ (n + 1) * P j := fun i j => by
    have h1 : P i ≤ 2 ^ n * X :=
      le_trans (hP_bound i).2 (Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by norm_num) i.2))
    have h2 : 2 ^ n * X ≤ 2 ^ (n + 1) * X :=
      Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    have h3 : 2 ^ (n + 1) * X ≤ 2 ^ (n + 1) * P j :=
      Nat.mul_le_mul_left _ (le_of_lt (hP_bound j).1)
    omega
  have hP_large : ∀ i, exp p ≤ (P i : ℝ) := fun i =>
    le_trans hX_gt_exp.le (by exact_mod_cast le_of_lt (hP_bound i).1)
  have hS_P := habs P hP_prime hP_mono.injective hP_bal hP_large g' hg'_F hg'_avg
  let c₀ : ℝ := p + 2 * (n : ℝ) + 3
  have hc₀_nonneg : 0 ≤ c₀ := by dsimp [c₀]; linarith
  have hP_len : ∀ i, exp (-c₀) * (M : ℝ) ≤ (P i : ℝ) := fun i => by
    have hPi_gt : y < (P i : ℝ) := by
      have h1 : X + 1 ≤ P i := (hP_bound i).1
      have h2 : (X : ℝ) + 1 ≤ (P i : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one y]
    have hden_pos : 0 < 2 * (n : ℝ) * (2 : ℝ) ^ n := by positivity
    have hle_y : exp (-c₀) * (M : ℝ) ≤ y := by
      dsimp [y, c₀, δ]
      have h1 : exp (-(p + 2 * (n : ℝ) + 3)) = exp (-(p + 2)) / exp (2 * (n : ℝ) + 1) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [h1]
      gcongr
    exact le_trans hle_y hPi_gt.le
  have hS_comp := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.sc_comp
    zero_lt_one hin_b hc₀_nonneg hP_len hS_P
  have hS_mono := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.sc_mono
    hS_comp (le_refl D) (show c₀ + p ≤ p₁ by dsimp [c₀]; linarith)
  obtain ⟨q₀, hq₀, u, l, d, w, P_poly, φ, L, h1, h2, h3, h4, h5, h6⟩ := hS_mono
  exact ⟨fun _ => q₀, u, l, d, w, P_poly, φ, L, fun _ => hq₀, h1, h2, h3, h4, h5, h6⟩

lemma arbitrary_box_to_prime_box {m : ℕ} (hm : 0 < m)
    {p a : ℝ} (hp : 2 ≤ p) (hmp : (m : ℝ) ≤ p) (ha : exp (-p) ≤ a)
    {C : ℝ} (hC : 3 * p + 4 ≤ C)
    (N : Fin m → ℕ) (hN_large : ∀ i, exp C ≤ (N i : ℝ))
    (f : (Fin m → ℤ) → ℝ)
    (hf : ∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x ∈ Set.Icc 0 1)
    (havg : a + exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x) :
    ∃ (P b : Fin m → ℕ), (∀ i, (P i).Prime) ∧ P.Injective ∧
      (∀ i, (b i + 1) * P i ≤ N i) ∧
      (∀ i, exp (-(3 * p + 2)) * (N i : ℝ) ≤ (P i : ℝ)) ∧
      a + exp (-p) / 2 ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)),
        f (fun i => ((b i * P i : ℕ) : ℤ) + x i) := by
  let δ : ℝ := exp (-p)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ exp 2 := by
    have : (2 : ℝ) ^ 2 ≤ (exp 1) ^ 2 := by nlinarith
    have hsq : (exp 1) ^ 2 = exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    linarith
  have h2m_le : (2 : ℝ) ^ m ≤ exp p := by
    calc (2 : ℝ) ^ m ≤ (exp 1) ^ m := pow_le_pow_left₀ (by norm_num) hexp1 m
      _ = exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ exp p := Real.exp_le_exp.mpr hmp
  have hm_exp : (m : ℝ) ≤ exp p := le_trans hmp (by linarith [Real.add_one_le_exp p])
  have hden_le : 4 * (m : ℝ) * (2 : ℝ) ^ m ≤ exp (2 * p + 2) := by
    calc 4 * (m : ℝ) * (2 : ℝ) ^ m ≤ exp 2 * exp p * exp p := by gcongr
      _ = exp (2 * p + 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  let y : Fin m → ℝ := fun i => (δ / (4 * (m : ℝ) * (2 : ℝ) ^ m)) * (N i : ℝ)
  have hy_ge : ∀ i, exp (-(3 * p + 2)) * (N i : ℝ) ≤ y i := fun i => by
    dsimp [y, δ]
    have h1 : exp (-(3 * p + 2)) = exp (-p) / exp (2 * p + 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1]
    have hden_pos : 0 < 4 * (m : ℝ) * (2 : ℝ) ^ m := by positivity
    gcongr
  let Y : Fin m → ℕ := fun i => ⌊y i⌋₊
  have hY1 : ∀ i, 1 ≤ Y i := fun i => by
    have h2 : (2 : ℝ) ≤ y i := by
      calc (2 : ℝ) ≤ exp 2 := by linarith
        _ ≤ exp (C - (3 * p + 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = exp (-(3 * p + 2)) * exp C := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ exp (-(3 * p + 2)) * (N i : ℝ) := mul_le_mul_of_nonneg_left (hN_large i) (Real.exp_pos _).le
        _ ≤ y i := hy_ge i
    have hlt := Nat.lt_floor_add_one (y i)
    have : (1 : ℝ) ≤ (Y i : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨P, hP_prime, hP_inj, hP_bound⟩ := exists_distinct_primes_for_box m Y hY1
  have hP_pos : ∀ i, 0 < P i := fun i => (hP_prime i).pos
  have hP_le_frac : ∀ i, (P i : ℝ) ≤ (δ / (4 * (m : ℝ))) * (N i : ℝ) := fun i => by
    have hPiR : (P i : ℝ) ≤ (2 : ℝ) ^ m * (Y i : ℝ) := by exact_mod_cast (hP_bound i).2
    have hYy : (Y i : ℝ) ≤ y i := Nat.floor_le (le_trans (by positivity) (hy_ge i))
    calc (P i : ℝ) ≤ (2 : ℝ) ^ m * y i :=
          le_trans hPiR (mul_le_mul_of_nonneg_left hYy (by positivity))
      _ = (δ / (4 * (m : ℝ))) * (N i : ℝ) := by
          dsimp [y]
          have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [h2m_ne]
  have hPN : ∀ i, P i ≤ N i := fun i => by
    have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfrac : δ / (4 * (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have : (P i : ℝ) ≤ (N i : ℝ) := by nlinarith [hP_le_frac i, Nat.cast_nonneg (α := ℝ) (N i)]
    exact_mod_cast this
  have hrem : ∑ i : Fin m, ((N i % P i : ℕ) : ℝ) / (N i : ℝ) ≤ δ / 2 := by
    have hterm : ∀ i : Fin m, ((N i % P i : ℕ) : ℝ) / (N i : ℝ) ≤ δ / (4 * (m : ℝ)) := fun i => by
      have hNi_pos : (0 : ℝ) < (N i : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (hN_large i)
      have hmod : ((N i % P i : ℕ) : ℝ) ≤ (P i : ℝ) := by
        exact_mod_cast le_of_lt (Nat.mod_lt (N i) (hP_pos i))
      rw [div_le_iff₀ hNi_pos]
      exact le_trans hmod (hP_le_frac i)
    calc ∑ i : Fin m, ((N i % P i : ℕ) : ℝ) / (N i : ℝ)
        ≤ ∑ _i : Fin m, δ / (4 * (m : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (m : ℝ) * (δ / (4 * (m : ℝ))) := by simp
      _ = δ / 4 := by
          have hm_ne : (m : ℝ) ≠ 0 := by linarith
          field_simp [hm_ne]
      _ ≤ δ / 2 := by linarith [Real.exp_pos (-p)]
  obtain ⟨b, hb_in, hb_avg⟩ := exists_dense_subbox N P hP_pos hPN f hf
    (le_trans (Real.exp_pos _).le ha) (Real.exp_pos _) havg hrem
  refine ⟨P, b, hP_prime, hP_inj, hb_in, fun i => ?_, hb_avg⟩
  have hPi_gt : y i < (P i : ℝ) := by
    have h1 : Y i + 1 ≤ P i := (hP_bound i).1
    have h2 : (Y i : ℝ) + 1 ≤ (P i : ℝ) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (y i)]
  exact le_trans (hy_ge i) hPi_gt.le

set_option maxHeartbeats 800000 in
/-- Reduction of the rank-0 scalar base to low- and high-dimensional cube-to-prime-box lifting. -/
theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1.H1 := by
  intro h1 h2 k hk
  dsimp only
  intro τ hτ hτh
  let n : ℕ := (k - 1) * (k + 1)
  have hn1 : 1 ≤ n := by
    dsimp [n]
    have h1 : 3 ≤ k - 1 := by omega
    have h2 : 5 ≤ k + 1 := by omega
    nlinarith
  obtain ⟨E₁, hE₁, h1'⟩ := h1 k hk τ hτ hτh
  obtain ⟨E₂, hE₂, h2'⟩ := h2 k hk τ hτ hτh
  dsimp only at h1' h2'
  let E₀ : ℕ := n + 3
  let E_mid : ℕ := max E₁ E₂
  let E : ℕ := (E₀ + 1) * E_mid + 3
  have hE2 : 2 ≤ E := by dsimp [E]; omega
  refine ⟨E, hE2, ?_⟩
  intro p a Λ D hp ha haΛ hΛ habs m hm0 hmp N hN_large f hf d w P₀ φ₀ L₀ hG₀ hcost₀ hcard₀ hscore₀
  have hN_pos : ∀ i, 0 < N i := fun i => by
    have : (0 : ℝ) < (N i : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (hN_large i)
    exact_mod_cast this
  obtain ⟨hd0, havg_f⟩ := rank_zero_scalar_collapse hN_pos hG₀.2.2.2.1 hcard₀ hscore₀
  subst hd0
  rw [Nat.mul_zero, Nat.add_zero]
  let p₁ : ℝ := (p + 2) ^ E₀
  let a₁ : ℝ := a + exp (-(p + 2))
  let c_out : ℝ := (p₁ + 2) ^ E_mid
  have hp_add_ge4 : (4 : ℝ) ≤ p + 2 := by linarith
  have hpE_ge_p1 : p + 1 ≤ (p + 2) ^ E := by
    have h1 : p + 2 ≤ (p + 2) ^ E := le_self_pow₀ (by linarith) (by omega)
    linarith
  by_cases hgain : (1 - τ) * Λ ≤ a₁
  · exact small_gain_direct hN_pos (by positivity) hpE_ge_p1 havg_f hgain
  · push Not at hgain
    have hp1_ge_p : p ≤ p₁ := by
      have h1 : p + 2 ≤ (p + 2) ^ E₀ := le_self_pow₀ (by linarith) (by dsimp [E₀]; omega)
      linarith
    have hp1_ge2 : 2 ≤ p₁ := le_trans hp hp1_ge_p
    have ha1_ge : exp (-p₁) ≤ a₁ := by
      have h1 : exp (-p₁) ≤ exp (-p) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (-(p + 2))]
    have hcube_vec : ∀ M : ℕ, exp p₁ ≤ (M : ℝ) → ∀ f' : (Fin n → ℤ) → ℝ,
        ((∀ x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (M : ℤ)), f' x ∈ Set.Icc 0 1) ∧
          ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k,
            (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < (M : ℤ))) ∨ f' (u + (j : ℤ) • v) = 0) →
        a₁ ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (M : ℤ)), f' x →
        ∃ (q u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ)
          (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
          (∀ i, 0 < q i) ∧ (∀ i j, j < l i → u i + q i * j < M) ∧
          (∀ i, exp (-p₁) * (M : ℝ) ≤ (l i : ℝ)) ∧
          ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
            (∀ i, P i ∈ restrictSupport ℝ
              {mon | mon.weight (Sum.elim (1 : Fin n → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
            (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
          d ≤ D ∧ (d : ℝ) + log (1 + (L : ℝ)) ≤ p₁ ∧
          exp (-p₁) ≤ 𝔼 x : (i : Fin n) → Fin (l i),
            (f' (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) - Λ) *
              ∑' b : Fin d → ℤ, φ fun i =>
                b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
                  fun j => (b (j.castLE i.2.le) : ℝ)) (P i) :=
      fun M hM f' hf' havg' => prime_box_to_cube hn1 hp ha habs M hM f' hf' havg'
    have hcout_ge1 : 1 ≤ c_out := one_le_pow₀ (by linarith)
    have hcout_le : c_out ≤ (p + 2) ^ ((E₀ + 1) * E_mid) := by
      have h1 : p₁ + 2 ≤ (p + 2) ^ (E₀ + 1) := by
        have hp1_ge1 : 1 ≤ p₁ := by linarith
        rw [pow_succ]
        change p₁ + 2 ≤ p₁ * (p + 2)
        nlinarith
      calc c_out = (p₁ + 2) ^ E_mid := rfl
        _ ≤ ((p + 2) ^ (E₀ + 1)) ^ E_mid := pow_le_pow_left₀ (by linarith) h1 E_mid
        _ = (p + 2) ^ ((E₀ + 1) * E_mid) := by rw [← pow_mul]
    have hE_budget : (m + 2 : ℝ) * c_out + 3 * (m : ℝ) + (3 * p + 2) ≤ (p + 2) ^ E := by
      have h7 : 7 * (p + 2) ≤ (p + 2) ^ 3 := by
        have hsq : 16 ≤ (p + 2) ^ 2 := by nlinarith
        have hcube : (p + 2) ^ 3 = (p + 2) ^ 2 * (p + 2) := by ring
        nlinarith
      have h1 : (m + 2 : ℝ) * c_out + 3 * (m : ℝ) + (3 * p + 2) ≤ 7 * (p + 2) * c_out := by
        nlinarith
      calc (m + 2 : ℝ) * c_out + 3 * (m : ℝ) + (3 * p + 2)
          ≤ 7 * (p + 2) * c_out := h1
        _ ≤ (p + 2) ^ 3 * (p + 2) ^ ((E₀ + 1) * E_mid) := by gcongr
        _ = (p + 2) ^ E := by dsimp [E]; rw [← pow_add]; congr 1; omega
    have hE_ge_3p4 : 3 * p + 4 ≤ (p + 2) ^ E := by
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      nlinarith
    obtain ⟨P, b, hP_prime, hP_inj, hb_in, hP_len, hb_avg⟩ :=
      arbitrary_box_to_prime_box hm0 hp hmp ha hE_ge_3p4 N hN_large f hf.1 havg_f
    have hin_b : ∀ i j, j < P i → b i * P i + 1 * j < N i := fun i j hj => by
      have := hb_in i
      nlinarith
    let g : (Fin m → ℤ) → ℝ := fun y => f (fun i => ((b i * P i : ℕ) : ℤ) + (1 : ℕ) * y i)
    have hg_F : (∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)), g x ∈ Set.Icc 0 1) ∧
        ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k,
          (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < P i)) ∨ g (u + (j : ℤ) • v) = 0 :=
      ⟨OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.pull_icc hin_b hf.1,
       OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.pull_free zero_lt_one hin_b hf.2⟩
    have hg_avg : a₁ + exp (-p₁) ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)), g x := by
      have heq : (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)), g x) =
          𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (P i)),
            f (fun i => ((b i * P i : ℕ) : ℤ) + x i) := by
        refine Finset.expect_congr rfl fun x _ => ?_
        dsimp only [g]
        simp [Nat.cast_one, one_mul]
      rw [heq]
      have hexp1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp2 : (4 : ℝ) ≤ exp 2 := by
        have : (2 : ℝ) ^ 2 ≤ (exp 1) ^ 2 := by nlinarith
        have hsq : (exp 1) ^ 2 = exp 2 := by rw [sq, ← Real.exp_add]; norm_num
        linarith
      have he2 : exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
      have hp1_ge_p2 : p + 2 ≤ p₁ := le_self_pow₀ (by linarith) (by dsimp [E₀]; omega)
      have hle1 : exp (-p₁) ≤ exp (-(p + 2)) := Real.exp_le_exp.mpr (by linarith)
      have hmul : exp (-(p + 2)) = exp (-2) * exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      have h2le : 2 * exp (-(p + 2)) ≤ exp (-p) / 2 := by
        rw [hmul]; nlinarith [Real.exp_pos (-p)]
      dsimp only [a₁]
      linarith
    have hP_ge_sync : ∀ i, exp ((m + 2 : ℝ) * c_out + 3 * (m : ℝ)) ≤ (P i : ℝ) := fun i => by
      calc exp ((m + 2 : ℝ) * c_out + 3 * (m : ℝ))
          = exp (-(3 * p + 2)) * exp ((m + 2 : ℝ) * c_out + 3 * (m : ℝ) + (3 * p + 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ exp (-(3 * p + 2)) * exp ((p + 2) ^ E) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE_budget) (Real.exp_pos _).le
        _ ≤ exp (-(3 * p + 2)) * (N i : ℝ) :=
            mul_le_mul_of_nonneg_left (hN_large i) (Real.exp_pos _).le
        _ ≤ (P i : ℝ) := hP_len i
    have hS_vec : ∃ (q u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ)
        (P_poly : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
        (∀ i, 0 < q i) ∧ (∀ i j, j < l i → u i + q i * j < P i) ∧
        (∀ i, exp (-c_out) * (P i : ℝ) ≤ (l i : ℝ)) ∧
        ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
          (∀ i, P_poly i ∈ restrictSupport ℝ
            {mon | mon.weight (Sum.elim (1 : Fin m → ℕ) fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
        d ≤ D ∧ (d : ℝ) + log (1 + (L : ℝ)) ≤ c_out ∧
        exp (-c_out) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
          (g (fun i => ((u i + q i * (x i : ℕ) : ℕ) : ℤ)) - (1 - τ) * Λ) *
            ∑' b : Fin d → ℤ, φ fun i =>
              b i - aeval (Sum.elim (fun j => ((x j : ℕ) : ℝ))
                fun j => (b (j.castLE i.2.le) : ℝ)) (P_poly i) := by
      by_cases hm_le : m ≤ n
      · have hE1_le : (p₁ + 2) ^ E₁ ≤ c_out := pow_le_pow_right₀ (by linarith) (le_max_left E₁ E₂)
        have hP_ge1 : ∀ i, exp ((p₁ + 2) ^ E₁) ≤ (P i : ℝ) := fun i => by
          have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
          exact le_trans (Real.exp_le_exp.mpr (by nlinarith)) (hP_ge_sync i)
        obtain ⟨q, u, l, d', w', P_poly, φ', L', hq, hi1, hi2, hiG, hd', hco', hsc'⟩ :=
          h1' p₁ a₁ Λ D hp1_ge2 ha1_ge hgain hΛ hcube_vec m hm0 hm_le P hP_prime hP_inj hP_ge1 g hg_F hg_avg
        have he : exp (-c_out) ≤ exp (-((p₁ + 2) ^ E₁)) := Real.exp_le_exp.mpr (by linarith)
        exact ⟨q, u, l, d', w', P_poly, φ', L', hq, hi1,
          fun i => (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (hi2 i),
          hiG, hd', hco'.trans hE1_le, he.trans hsc'⟩
      · have hE2_le : (p₁ + 2) ^ E₂ ≤ c_out := pow_le_pow_right₀ (by linarith) (le_max_right E₁ E₂)
        have hP_ge2 : ∀ i, exp ((p₁ + 2) ^ E₂) ≤ (P i : ℝ) := fun i => by
          have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
          exact le_trans (Real.exp_le_exp.mpr (by nlinarith)) (hP_ge_sync i)
        obtain ⟨q, u, l, d', w', P_poly, φ', L', hq, hi1, hi2, hiG, hd', hco', hsc'⟩ :=
          h2' p₁ a₁ Λ D hp1_ge2 ha1_ge hgain hΛ hcube_vec m (by omega) (le_trans hmp hp1_ge_p)
            P hP_prime hP_inj hP_ge2 g hg_F hg_avg
        have he : exp (-c_out) ≤ exp (-((p₁ + 2) ^ E₂)) := Real.exp_le_exp.mpr (by linarith)
        exact ⟨q, u, l, d', w', P_poly, φ', L', hq, hi1,
          fun i => (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (hi2 i),
          hiG, hd', hco'.trans hE2_le, he.trans hsc'⟩
    have hΛ'_nonneg : 0 ≤ (1 - τ) * Λ :=
      mul_nonneg (by linarith) (le_trans (le_trans (Real.exp_pos _).le ha) haΛ)
    have hS_sync := sync_steps hm0 hcout_ge1 hΛ'_nonneg hP_ge_sync hg_F.1 hS_vec
    have hS_comp := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.sc_comp
      zero_lt_one hin_b (show 0 ≤ 3 * p + 2 by linarith) hP_len hS_sync
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    exact OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.sc_mono
      hS_comp (le_refl D) (by nlinarith)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H1_R1
