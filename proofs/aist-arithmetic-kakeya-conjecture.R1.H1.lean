import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R1

-- Step aist-arithmetic-kakeya-conjecture.R1.H1: hypothesis H1 of reduction aist-arithmetic-kakeya-conjecture.R1
-- Credit: @IvanWest33

/-!
# Set-to-entropy lifting for the Arithmetic Kakeya Conjecture

We prove `OMA.R_aist_arithmetic_kakeya_conjecture_R1.H1`: any finite-graph Katz-Tao cardinality
bound over finite nonempty subsets of `ℤ × ℤ` implies the corresponding uniform-weight Shannon
entropy inequality over `Fin M` (`M > 0`), with the same finite rational slope set and exponent.

The proof uses:
1. Base-`B` tensorization (`int_base_unique`) to lift the cardinality bound from `ℤ × ℤ` to
   finite subsets of `(Fin N → ℤ) × (Fin N → ℤ)` preserving all rational linear combinations.
2. Exact empirical type classes `T_k ⊆ (Fin (k * M) → Fin M)` whose image under any map
   `g : Fin M → α` has cardinality given exactly by the multinomial coefficient
   `(k * M)! / ∏ z, (k * c z)!`.
3. Elementary Stirling bounds proved directly from `Real.log_le_sub_one_of_pos` to obtain
   `log |g(T_k)| / (k * M) → H(g(U))` as `k → ∞`, followed by pigeonhole over the finite
   slope set.
-/

namespace OMA.ArithmeticKakeyaH1

/-! ### Part 1: Base-B tensorization of finite integer-graph bounds -/

private lemma int_base_unique (B : ℤ) (hB : 1 < B) :
    ∀ (d : ℕ) (c : Fin d → ℤ),
      (∀ k : Fin d, |c k| < B) →
      (∑ k : Fin d, c k * B ^ (k : ℕ)) = 0 →
      ∀ k : Fin d, c k = 0 := by
  intro d
  induction d with
  | zero => intro c _ _ k; exact Fin.elim0 k
  | succ d ih =>
    intro c hlt hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hsum' : c 0 + B * (∑ k : Fin d, c k.succ * B ^ (k : ℕ)) = 0 := by
      rw [Finset.mul_sum]
      have hcongr :
          (∑ k : Fin d, B * (c k.succ * B ^ (k : ℕ))) =
            ∑ k : Fin d, c k.succ * (B * B ^ (k : ℕ)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hcongr]
      exact hsum
    have hdvd : B ∣ c 0 := ⟨-(∑ k : Fin d, c k.succ * B ^ (k : ℕ)), by linarith⟩
    have hc0 : c 0 = 0 := by
      rcases hdvd with ⟨t, ht⟩
      have habs : |t| * B < B := by
        have h1 := hlt 0
        rw [ht, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < B)] at h1
        linarith
      have ht0 : t = 0 := by
        by_contra hne
        have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs hne
        nlinarith
      rw [ht, ht0, mul_zero]
    have hrest : (∑ k : Fin d, c k.succ * B ^ (k : ℕ)) = 0 := by
      rw [hc0, zero_add] at hsum'
      exact (mul_eq_zero.mp hsum').resolve_left (by linarith)
    intro k
    refine Fin.cases hc0 ?_ k
    exact ih (fun j => c j.succ) (fun j => hlt j.succ) hrest

private lemma card_lift_to_vec (slopes : Finset ℚ) (δ : ℝ)
    (hcard : ∀ G : Finset (ℤ × ℤ), G.Nonempty →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤ ((G.image Prod.snd).card : ℝ) ^ (1 + δ) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^ (1 + δ))
    (N : ℕ) (G : Finset ((Fin N → ℤ) × (Fin N → ℤ))) (hG : G.Nonempty) :
    ((G.image (fun p => fun t : Fin N => p.1 t - p.2 t)).card : ℝ) ≤
      ((G.image Prod.snd).card : ℝ) ^ (1 + δ) ∨
    ∃ r ∈ slopes,
      ((G.image (fun p => fun t : Fin N => p.1 t - p.2 t)).card : ℝ) ≤
        ((G.image (fun p => fun t : Fin N => (p.1 t : ℚ) + r * (p.2 t : ℚ))).card : ℝ) ^ (1 + δ) := by
  classical
  let S' : Finset ℚ := insert (-1 : ℚ) slopes
  let Q : ℕ := ∏ r ∈ S', r.den
  have hQ_pos : 0 < Q := Finset.prod_pos fun r _ => r.pos
  let nr : ℚ → ℤ := fun r => r.num * ((Q / r.den : ℕ) : ℤ)
  have hnr : ∀ r ∈ S', (nr r : ℚ) = (Q : ℚ) * r := by
    intro r hr
    have hdvd : r.den ∣ Q := Finset.dvd_prod_of_mem (fun r' => r'.den) hr
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hmul : ((Q / r.den : ℕ) : ℚ) * (r.den : ℚ) = (Q : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc
      (nr r : ℚ) = (r.num : ℚ) * ((Q / r.den : ℕ) : ℚ) := by
        dsimp only [nr]; push_cast; rfl
      _ = (r.num : ℚ) * ((Q : ℚ) / (r.den : ℚ)) := by
        congr 1; exact eq_div_of_mul_eq hden_ne hmul
      _ = (Q : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by ring
      _ = (Q : ℚ) * r := by rw [Rat.num_div_den]
  let MG : ℕ := ∑ p ∈ G, ∑ t : Fin N, ((p.1 t).natAbs + (p.2 t).natAbs)
  let R : ℕ := ∑ r ∈ S', (nr r).natAbs
  let B : ℤ := 2 * ((Q : ℤ) + (R : ℤ) + 1) * ((MG : ℤ) + 1) + 2
  have hB_gt : 1 < B := by
    have h1 : (0 : ℤ) ≤ ((Q : ℤ) + (R : ℤ) + 1) * ((MG : ℤ) + 1) := by positivity
    dsimp only [B]
    linarith
  have hp1_le : ∀ p ∈ G, ∀ t : Fin N, |p.1 t| ≤ (MG : ℤ) := by
    intro p hp t
    have h1 : (p.1 t).natAbs ≤ ∑ t' : Fin N, ((p.1 t').natAbs + (p.2 t').natAbs) :=
      le_trans (Nat.le_add_right _ _)
        (Finset.single_le_sum (f := fun t' : Fin N => (p.1 t').natAbs + (p.2 t').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    have h2 : (∑ t' : Fin N, ((p.1 t').natAbs + (p.2 t').natAbs)) ≤ MG :=
      Finset.single_le_sum (f := fun p' => ∑ t' : Fin N, ((p'.1 t').natAbs + (p'.2 t').natAbs))
        (fun _ _ => Nat.zero_le _) hp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_trans h1 h2
  have hp2_le : ∀ p ∈ G, ∀ t : Fin N, |p.2 t| ≤ (MG : ℤ) := by
    intro p hp t
    have h1 : (p.2 t).natAbs ≤ ∑ t' : Fin N, ((p.1 t').natAbs + (p.2 t').natAbs) :=
      le_trans (Nat.le_add_left _ _)
        (Finset.single_le_sum (f := fun t' : Fin N => (p.1 t').natAbs + (p.2 t').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    have h2 : (∑ t' : Fin N, ((p.1 t').natAbs + (p.2 t').natAbs)) ≤ MG :=
      Finset.single_le_sum (f := fun p' => ∑ t' : Fin N, ((p'.1 t').natAbs + (p'.2 t').natAbs))
        (fun _ _ => Nat.zero_le _) hp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_trans h1 h2
  have hnr_le : ∀ r ∈ S', |nr r| ≤ (R : ℤ) := by
    intro r hr
    have h1 : (nr r).natAbs ≤ R :=
      Finset.single_le_sum (f := fun r' : ℚ => (nr r').natAbs) (fun _ _ => Nat.zero_le _) hr
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  let Φ : (Fin N → ℤ) → ℤ := fun u => ∑ t : Fin N, u t * B ^ (t : ℕ)
  let Ψ : (Fin N → ℚ) → ℚ := fun w => ∑ t : Fin N, w t * (B : ℚ) ^ (t : ℕ)
  let G' : Finset (ℤ × ℤ) := G.image (fun p => (Φ p.1, Φ p.2))
  have hG' : G'.Nonempty := hG.image _
  have hcard_snd : (G'.image Prod.snd).card = (G.image Prod.snd).card := by
    have himg : G'.image Prod.snd = (G.image Prod.snd).image Φ := by
      dsimp only [G']
      rw [Finset.image_image, Finset.image_image]
      rfl
    rw [himg]
    refine Finset.card_image_of_injOn ?_
    intro v₁ hv₁ v₂ hv₂ heq
    rcases Finset.mem_image.mp hv₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨p₂, hp₂, rfl⟩
    have hsum : (∑ t : Fin N, (p₁.2 t - p₂.2 t) * B ^ (t : ℕ)) = 0 := by
      have h1 : (∑ t : Fin N, (p₁.2 t - p₂.2 t) * B ^ (t : ℕ)) = Φ p₁.2 - Φ p₂.2 := by
        dsimp only [Φ]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hzero := int_base_unique B hB_gt N (fun t => p₁.2 t - p₂.2 t) (fun t => by
      have htri := abs_sub (p₁.2 t) (p₂.2 t)
      have h1 := hp2_le p₁ hp₁ t
      have h2 := hp2_le p₂ hp₂ t
      have hQ1 : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ_pos
      have hR0 : (0 : ℤ) ≤ (R : ℤ) := Nat.cast_nonneg R
      dsimp only [B]
      nlinarith) hsum
    funext t
    linarith [hzero t]
  have hcard_sub : (G'.image (fun p => p.1 - p.2)).card =
      (G.image (fun p => fun t : Fin N => p.1 t - p.2 t)).card := by
    have himg : G'.image (fun p => p.1 - p.2) =
        (G.image (fun p => fun t : Fin N => p.1 t - p.2 t)).image Φ := by
      ext z
      simp only [G', Finset.mem_image]
      constructor
      · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨fun t => p.1 t - p.2 t, ⟨p, hp, rfl⟩, ?_⟩
        dsimp only [Φ]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      · rintro ⟨w, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨(Φ p.1, Φ p.2), ⟨p, hp, rfl⟩, ?_⟩
        dsimp only [Φ]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
    rw [himg]
    refine Finset.card_image_of_injOn ?_
    intro w₁ hw₁ w₂ hw₂ heq
    rcases Finset.mem_image.mp hw₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨p₂, hp₂, rfl⟩
    have hsum : (∑ t : Fin N, ((p₁.1 t - p₁.2 t) - (p₂.1 t - p₂.2 t)) * B ^ (t : ℕ)) = 0 := by
      have h1 : (∑ t : Fin N, ((p₁.1 t - p₁.2 t) - (p₂.1 t - p₂.2 t)) * B ^ (t : ℕ)) =
          Φ (fun t => p₁.1 t - p₁.2 t) - Φ (fun t => p₂.1 t - p₂.2 t) := by
        dsimp only [Φ]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hzero := int_base_unique B hB_gt N (fun t => (p₁.1 t - p₁.2 t) - (p₂.1 t - p₂.2 t)) (fun t => by
      have htri1 := abs_sub (p₁.1 t - p₁.2 t) (p₂.1 t - p₂.2 t)
      have htri2 := abs_sub (p₁.1 t) (p₁.2 t)
      have htri3 := abs_sub (p₂.1 t) (p₂.2 t)
      have ha1 := hp1_le p₁ hp₁ t
      have ha2 := hp2_le p₁ hp₁ t
      have hb1 := hp1_le p₂ hp₂ t
      have hb2 := hp2_le p₂ hp₂ t
      have hQ1 : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ_pos
      have hR0 : (0 : ℤ) ≤ (R : ℤ) := Nat.cast_nonneg R
      dsimp only [B]
      nlinarith) hsum
    funext t
    linarith [hzero t]
  have hcard_slope : ∀ r ∈ slopes,
      (G'.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card =
      (G.image (fun p => fun t : Fin N => (p.1 t : ℚ) + r * (p.2 t : ℚ))).card := by
    intro r hr
    have hrS : r ∈ S' := Finset.mem_insert_of_mem hr
    have himg : G'.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ)) =
        (G.image (fun p => fun t : Fin N => (p.1 t : ℚ) + r * (p.2 t : ℚ))).image Ψ := by
      ext z
      simp only [G', Finset.mem_image]
      constructor
      · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨fun t => (p.1 t : ℚ) + r * (p.2 t : ℚ), ⟨p, hp, rfl⟩, ?_⟩
        dsimp only [Φ, Ψ]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      · rintro ⟨w, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨(Φ p.1, Φ p.2), ⟨p, hp, rfl⟩, ?_⟩
        dsimp only [Φ, Ψ]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
    rw [himg]
    refine Finset.card_image_of_injOn ?_
    intro w₁ hw₁ w₂ hw₂ heq
    rcases Finset.mem_image.mp hw₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨p₂, hp₂, rfl⟩
    have hQ_ne : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have hsumQ : (((∑ t : Fin N, ((Q : ℤ) * (p₁.1 t - p₂.1 t) + nr r * (p₁.2 t - p₂.2 t)) * B ^ (t : ℕ)) : ℤ) : ℚ) = 0 := by
      push_cast
      have hcongr :
          (∑ t : Fin N, (((Q : ℚ) * ((p₁.1 t : ℚ) - (p₂.1 t : ℚ)) + (nr r : ℚ) * ((p₁.2 t : ℚ) - (p₂.2 t : ℚ))) * (B : ℚ) ^ (t : ℕ))) =
          (Q : ℚ) * (Ψ (fun t => (p₁.1 t : ℚ) + r * (p₁.2 t : ℚ)) - Ψ (fun t => (p₂.1 t : ℚ) + r * (p₂.2 t : ℚ))) := by
        dsimp only [Ψ]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hnr r hrS]
        ring
      rw [hcongr, heq, sub_self, mul_zero]
    have hsum : (∑ t : Fin N, ((Q : ℤ) * (p₁.1 t - p₂.1 t) + nr r * (p₁.2 t - p₂.2 t)) * B ^ (t : ℕ)) = 0 := by
      exact_mod_cast hsumQ
    have hzero := int_base_unique B hB_gt N
      (fun t => (Q : ℤ) * (p₁.1 t - p₂.1 t) + nr r * (p₁.2 t - p₂.2 t)) (fun t => by
        have htri1 : |(Q : ℤ) * (p₁.1 t - p₂.1 t) + nr r * (p₁.2 t - p₂.2 t)| ≤
            |(Q : ℤ) * (p₁.1 t - p₂.1 t)| + |nr r * (p₁.2 t - p₂.2 t)| := abs_add_le _ _
        have hQabs : |(Q : ℤ)| = (Q : ℤ) := abs_of_nonneg (Nat.cast_nonneg Q)
        rw [abs_mul, abs_mul, hQabs] at htri1
        have hdx : |p₁.1 t - p₂.1 t| ≤ 2 * (MG : ℤ) := by
          have := abs_sub (p₁.1 t) (p₂.1 t)
          linarith [hp1_le p₁ hp₁ t, hp1_le p₂ hp₂ t]
        have hdy : |p₁.2 t - p₂.2 t| ≤ 2 * (MG : ℤ) := by
          have := abs_sub (p₁.2 t) (p₂.2 t)
          linarith [hp2_le p₁ hp₁ t, hp2_le p₂ hp₂ t]
        have h1' : (Q : ℤ) * |p₁.1 t - p₂.1 t| ≤ (Q : ℤ) * (2 * (MG : ℤ)) :=
          mul_le_mul_of_nonneg_left hdx (Nat.cast_nonneg Q)
        have h2' : |nr r| * |p₁.2 t - p₂.2 t| ≤ (R : ℤ) * (2 * (MG : ℤ)) :=
          mul_le_mul (hnr_le r hrS) hdy (abs_nonneg _) (Nat.cast_nonneg R)
        dsimp only [B]
        nlinarith) hsum
    funext t
    have htQ : (((Q : ℤ) * (p₁.1 t - p₂.1 t) + nr r * (p₁.2 t - p₂.2 t) : ℤ) : ℚ) = 0 := by
      exact_mod_cast hzero t
    push_cast at htQ
    rw [hnr r hrS] at htQ
    have hfac : (Q : ℚ) * (((p₁.1 t : ℚ) + r * (p₁.2 t : ℚ)) - ((p₂.1 t : ℚ) + r * (p₂.2 t : ℚ))) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hQ_ne]
  rcases hcard G' hG' with hy | ⟨r, hr, hbound⟩
  · left
    rwa [hcard_sub, hcard_snd] at hy
  · right
    refine ⟨r, hr, ?_⟩
    rwa [hcard_sub, hcard_slope r hr] at hbound

/-! ### Part 2: Exact empirical type classes and multinomial counting -/

private lemma card_fiber_maps {α : Type*} [DecidableEq α] {N : ℕ} :
    ∀ (S : Finset α) (U : Finset (Fin N)) (m : α → ℕ),
      (∑ z ∈ S, m z) = U.card →
      (Finset.univ.filter (fun w : {t : Fin N // t ∈ U} → {z : α // z ∈ S} =>
        ∀ z : {z : α // z ∈ S}, (Finset.univ.filter (fun t => w t = z)).card = m z.1)).card *
        (∏ z ∈ S, (m z).factorial) = U.card.factorial := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro U m hsum
    simp only [Finset.sum_empty] at hsum
    have hU : U = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hU
    have hcard1 : (Finset.univ.filter (fun w : {t : Fin N // t ∈ (∅ : Finset (Fin N))} → {z : α // z ∈ (∅ : Finset α)} =>
        ∀ z : {z : α // z ∈ (∅ : Finset α)}, (Finset.univ.filter (fun t => w t = z)).card = m z.1)).card = 1 := by
      have huniv :
          (Finset.univ.filter (fun w : {t : Fin N // t ∈ (∅ : Finset (Fin N))} → {z : α // z ∈ (∅ : Finset α)} =>
            ∀ z : {z : α // z ∈ (∅ : Finset α)}, (Finset.univ.filter (fun t => w t = z)).card = m z.1)) =
          Finset.univ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro z
        exact False.elim (Finset.notMem_empty z.1 z.2)
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
        Finset.card_empty, Finset.card_empty, pow_zero]
    rw [hcard1]
    simp
  | @insert a S ha ih =>
    intro U m hsum
    rw [Finset.sum_insert ha] at hsum
    have hma_le : m a ≤ U.card := by omega
    let W := Finset.univ.filter (fun w : {t : Fin N // t ∈ U} → {z : α // z ∈ insert a S} =>
      ∀ z : {z : α // z ∈ insert a S}, (Finset.univ.filter (fun t => w t = z)).card = m z.1)
    let Wsub : Finset (Fin N) → Finset ({t : Fin N // t ∈ U} → {z : α // z ∈ insert a S}) := fun A =>
      W.filter (fun w => U.filter (fun t => ∃ ht : t ∈ U, (w ⟨t, ht⟩).1 = a) = A)
    have hpart : W.card = ∑ A ∈ U.powersetCard (m a), (Wsub A).card := by
      have hbi : W = (U.powersetCard (m a)).biUnion Wsub := by
        ext w
        simp only [Finset.mem_biUnion, Wsub, Finset.mem_filter]
        constructor
        · intro hw
          let A := U.filter (fun t => ∃ ht : t ∈ U, (w ⟨t, ht⟩).1 = a)
          refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩, hw, rfl⟩
          have hw' := (Finset.mem_filter.mp hw).2 ⟨a, Finset.mem_insert_self a S⟩
          rw [← hw']
          refine Finset.card_bij (fun t ht => ⟨t, (Finset.mem_filter.mp ht).1⟩) ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases (Finset.mem_filter.mp ht).2 with ⟨_, hwa⟩
            exact Subtype.ext hwa
          · intro t₁ _ t₂ _ heq
            exact congrArg Subtype.val heq
          · intro t ht
            refine ⟨t.1, Finset.mem_filter.mpr ⟨t.2, t.2, congrArg Subtype.val (Finset.mem_filter.mp ht).2⟩, rfl⟩
        · rintro ⟨A, _, hw, _⟩
          exact hw
      rw [hbi, Finset.card_biUnion]
      intro A₁ _ A₂ _ hne
      change Disjoint (Wsub A₁) (Wsub A₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
    have hfiber : ∀ A ∈ U.powersetCard (m a),
        (Wsub A).card * (∏ z ∈ S, (m z).factorial) = (U.card - m a).factorial := by
      intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAcard⟩
      have hsdiff_card : (U \ A).card = U.card - m a := by
        rw [Finset.card_sdiff_of_subset hAU, hAcard]
      have hsum' : (∑ z ∈ S, m z) = (U \ A).card := by omega
      let W' := Finset.univ.filter (fun w' : {t : Fin N // t ∈ U \ A} → {z : α // z ∈ S} =>
        ∀ z : {z : α // z ∈ S}, (Finset.univ.filter (fun t => w' t = z)).card = m z.1)
      have hcard_eq : (Wsub A).card = W'.card := by
        refine Finset.card_bij
          (fun w hw => fun t : {t : Fin N // t ∈ U \ A} =>
            ⟨(w ⟨t.1, (Finset.mem_sdiff.mp t.2).1⟩).1, by
              have hmem := (w ⟨t.1, (Finset.mem_sdiff.mp t.2).1⟩).2
              rcases Finset.mem_insert.mp hmem with hEq | hInS
              · exfalso
                have hAeq := (Finset.mem_filter.mp hw).2
                have htA : t.1 ∈ U.filter (fun t => ∃ ht : t ∈ U, (w ⟨t, ht⟩).1 = a) :=
                  Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp t.2).1, (Finset.mem_sdiff.mp t.2).1, hEq⟩
                rw [hAeq] at htA
                exact (Finset.mem_sdiff.mp t.2).2 htA
              · exact hInS⟩)
          ?_ ?_ ?_
        · intro w hw
          simp only [W', Finset.mem_filter, Finset.mem_univ, true_and]
          intro z
          have hne_a : z.1 ≠ a := fun hEq => ha (hEq ▸ z.2)
          have hW := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 ⟨z.1, Finset.mem_insert_of_mem z.2⟩
          rw [← hW]
          refine Finset.card_bij (fun t _ => ⟨t.1, (Finset.mem_sdiff.mp t.2).1⟩) ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact Subtype.ext (congrArg (Subtype.val : {z : α // z ∈ S} → α) ht)
          · intro t₁ _ t₂ _ heq
            exact Subtype.ext (congrArg (Subtype.val : {t : Fin N // t ∈ U} → Fin N) heq)
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hnotA : t.1 ∉ A := by
              rw [← (Finset.mem_filter.mp hw).2]
              intro hmemA
              rcases (Finset.mem_filter.mp hmemA).2 with ⟨_, hwa⟩
              exact hne_a ((congrArg (Subtype.val : {z : α // z ∈ insert a S} → α) ht).symm.trans hwa)
            refine ⟨⟨t.1, Finset.mem_sdiff.mpr ⟨t.2, hnotA⟩⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Subtype.ext (congrArg (Subtype.val : {z : α // z ∈ insert a S} → α) ht)
        · intro w₁ hw₁ w₂ hw₂ heq
          funext t
          by_cases htA : t.1 ∈ A
          · have h1 : (w₁ t).1 = a := by
              rw [← (Finset.mem_filter.mp hw₁).2] at htA
              rcases (Finset.mem_filter.mp htA).2 with ⟨_, hwa⟩
              exact hwa
            have h2 : (w₂ t).1 = a := by
              rw [← (Finset.mem_filter.mp hw₂).2] at htA
              rcases (Finset.mem_filter.mp htA).2 with ⟨_, hwa⟩
              exact hwa
            exact Subtype.ext (h1.trans h2.symm)
          · have hval := congrFun heq ⟨t.1, Finset.mem_sdiff.mpr ⟨t.2, htA⟩⟩
            exact Subtype.ext (congrArg (Subtype.val : {z : α // z ∈ S} → α) hval)
        · intro w' hw'
          let w : {t : Fin N // t ∈ U} → {z : α // z ∈ insert a S} := fun t =>
            if ht : t.1 ∈ A then ⟨a, Finset.mem_insert_self a S⟩
            else ⟨(w' ⟨t.1, Finset.mem_sdiff.mpr ⟨t.2, ht⟩⟩).1, Finset.mem_insert_of_mem (w' _).2⟩
          have hAeq : U.filter (fun t => ∃ ht : t ∈ U, (w ⟨t, ht⟩).1 = a) = A := by
            ext t
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨htU, _, hwa⟩
              by_contra htA
              dsimp only [w] at hwa
              rw [dif_neg htA] at hwa
              exact ha (hwa ▸ (w' ⟨t, Finset.mem_sdiff.mpr ⟨htU, htA⟩⟩).2)
            · intro htA
              refine ⟨hAU htA, hAU htA, ?_⟩
              dsimp only [w]
              rw [dif_pos htA]
          have hwW : w ∈ W := by
            simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
            intro z
            rcases Finset.mem_insert.mp z.2 with hEq | hInS
            · have hz : z = ⟨a, Finset.mem_insert_self a S⟩ := Subtype.ext hEq
              rw [hz, ← hAcard]
              refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                by_contra htA
                dsimp only [w] at ht
                rw [dif_neg htA] at ht
                have hwa : (w' ⟨t.1, Finset.mem_sdiff.mpr ⟨t.2, htA⟩⟩).1 = a :=
                  congrArg (Subtype.val : {z : α // z ∈ insert a S} → α) ht
                exact ha (hwa ▸ (w' ⟨t.1, Finset.mem_sdiff.mpr ⟨t.2, htA⟩⟩).2)
              · intro t₁ _ t₂ _ h; exact Subtype.ext h
              · intro t htA
                refine ⟨⟨t, hAU htA⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, dif_pos htA]
            · have hne_a : z.1 ≠ a := fun hEq => ha (hEq ▸ hInS)
              have hw'z := (Finset.mem_filter.mp hw').2 ⟨z.1, hInS⟩
              rw [← hw'z]
              refine Finset.card_bij (fun t ht => ⟨t.1, Finset.mem_sdiff.mpr ⟨t.2, by
                intro htA
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, dif_pos htA] at ht
                exact hne_a (congrArg (Subtype.val : {z : α // z ∈ insert a S} → α) ht).symm⟩⟩) ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                have htA : t.1 ∉ A := by
                  intro hmem
                  dsimp only [w] at ht
                  rw [dif_pos hmem] at ht
                  exact hne_a (congrArg (Subtype.val : {z : α // z ∈ insert a S} → α) ht).symm
                dsimp only [w] at ht
                rw [dif_neg htA] at ht
                exact Subtype.ext (congrArg (Subtype.val : {z : α // z ∈ insert a S} → α) ht)
              · intro t₁ _ t₂ _ heq
                exact Subtype.ext (congrArg (Subtype.val : {t : Fin N // t ∈ U \ A} → Fin N) heq)
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                refine ⟨⟨t.1, (Finset.mem_sdiff.mp t.2).1⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, dif_neg (Finset.mem_sdiff.mp t.2).2]
                exact Subtype.ext (congrArg (Subtype.val : {z : α // z ∈ S} → α) ht)
          refine ⟨w, Finset.mem_filter.mpr ⟨hwW, hAeq⟩, ?_⟩
          funext t
          apply Subtype.ext
          dsimp only [w]
          rw [dif_neg (Finset.mem_sdiff.mp t.2).2]
      rw [hcard_eq, ← hsdiff_card]
      exact ih (U \ A) m hsum'
    rw [hpart, Finset.prod_insert ha]
    calc
      (∑ A ∈ U.powersetCard (m a), (Wsub A).card) * ((m a).factorial * ∏ z ∈ S, (m z).factorial)
          = (∑ A ∈ U.powersetCard (m a), (Wsub A).card * ∏ z ∈ S, (m z).factorial) * (m a).factorial := by
            rw [mul_comm (m a).factorial, ← mul_assoc, Finset.sum_mul]
      _ = (∑ A ∈ U.powersetCard (m a), (U.card - m a).factorial) * (m a).factorial := by
            congr 1
            exact Finset.sum_congr rfl fun A hA => hfiber A hA
      _ = U.card.choose (m a) * (m a).factorial * (U.card - m a).factorial := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]; ring
      _ = U.card.factorial := Nat.choose_mul_factorial_mul_factorial hma_le

private lemma type_class_nonempty {M k : ℕ} (hM : 0 < M) :
    (Finset.univ.filter (fun σ : Fin (k * M) → Fin M =>
      ∀ i : Fin M, (Finset.univ.filter (fun t => σ t = i)).card = k)).Nonempty := by
  let σ₀ : Fin (k * M) → Fin M := fun t => ⟨t.1 % M, Nat.mod_lt _ hM⟩
  refine ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩⟩
  trans (Finset.univ : Finset (Fin k)).card
  swap
  · simp
  refine Finset.card_bij (fun t _ => ⟨t.1 / M,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.2 (mul_comm k M))⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro t₁ ht₁ t₂ ht₂ heq
    have hdiv : t₁.1 / M = t₂.1 / M := congrArg Fin.val heq
    have hmod₁ : t₁.1 % M = i.1 := congrArg Fin.val (Finset.mem_filter.mp ht₁).2
    have hmod₂ : t₂.1 % M = i.1 := congrArg Fin.val (Finset.mem_filter.mp ht₂).2
    apply Fin.ext
    calc t₁.1 = M * (t₁.1 / M) + t₁.1 % M := (Nat.div_add_mod t₁.1 M).symm
      _ = M * (t₂.1 / M) + t₂.1 % M := by rw [hdiv, hmod₁, hmod₂]
      _ = t₂.1 := Nat.div_add_mod t₂.1 M
  · intro q _
    have hlt : q.1 * M + i.1 < k * M := by
      have hq : q.1 + 1 ≤ k := q.2
      have hmul : (q.1 + 1) * M ≤ k * M := Nat.mul_le_mul_right M hq
      have hi : i.1 < M := i.2
      linarith
    refine ⟨⟨q.1 * M + i.1, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ₀]
      apply Fin.ext
      simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt i.2]
    · apply Fin.ext
      simp only
      have h1 : (q.1 * M + i.1) / M = q.1 + i.1 / M := by
        rw [add_comm, Nat.add_mul_div_right _ _ hM, add_comm]
      rw [h1, Nat.div_eq_of_lt i.2, add_zero]

private lemma type_class_image_card {α : Type*} [DecidableEq α] {M k : ℕ}
    (_hM : 0 < M) (g : Fin M → α) :
    let T := Finset.univ.filter (fun σ : Fin (k * M) → Fin M =>
      ∀ i : Fin M, (Finset.univ.filter (fun t => σ t = i)).card = k)
    (T.image (fun σ t => g (σ t))).card *
      (∏ z ∈ Finset.univ.image g, (k * (Finset.univ.filter (fun i => g i = z)).card).factorial) =
    (k * M).factorial := by
  classical
  intro T
  let S : Finset α := Finset.univ.image g
  let c : α → ℕ := fun z => (Finset.univ.filter (fun i : Fin M => g i = z)).card
  let m : α → ℕ := fun z => k * c z
  have hsum_c : (∑ z ∈ S, c z) = M := by
    have hbi : (Finset.univ : Finset (Fin M)) = S.biUnion (fun z => Finset.univ.filter (fun i => g i = z)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i), rfl⟩
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hsum_m : (∑ z ∈ S, m z) = (Finset.univ : Finset (Fin (k * M))).card := by
    simp only [m, ← Finset.mul_sum, hsum_c, Finset.card_univ, Fintype.card_fin]
  let V := Finset.univ.filter (fun w : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))} → {z : α // z ∈ S} =>
    ∀ z : {z : α // z ∈ S}, (Finset.univ.filter (fun t => w t = z)).card = m z.1)
  have hcard_eq : (T.image (fun σ t => g (σ t))).card = V.card := by
    refine Finset.card_bij
      (fun u hu => fun t => ⟨u t.1, by
        rcases Finset.mem_image.mp hu with ⟨σ, _, rfl⟩
        exact Finset.mem_image_of_mem g (Finset.mem_univ _)⟩)
      ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨σ, hσ, rfl⟩
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      intro z
      have hbi :
          Finset.univ.filter (fun t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))} =>
            (⟨g (σ t.1), Finset.mem_image_of_mem g (Finset.mem_univ _)⟩ : {z // z ∈ S}) = z) =
          (Finset.univ.filter (fun i : Fin M => g i = z.1)).biUnion
            (fun i => Finset.univ.filter (fun t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))} => σ t.1 = i)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Subtype.ext_iff]
        constructor
        · intro h; exact ⟨σ t.1, h, rfl⟩
        · rintro ⟨i, hi, hσt⟩; rw [hσt, hi]
      rw [hbi, Finset.card_biUnion]
      · have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin M => g i = z.1),
            (Finset.univ.filter (fun t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))} => σ t.1 = i)).card = k := by
          intro i _
          trans (Finset.univ.filter (fun t : Fin (k * M) => σ t = i)).card
          swap
          · exact (Finset.mem_filter.mp hσ).2 i
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; simpa using ht
          · intro t₁ _ t₂ _ h; exact Subtype.ext h
          · intro t ht; exact ⟨⟨t, Finset.mem_univ t⟩, by simpa using ht, rfl⟩
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
    · intro u₁ _ u₂ _ heq
      funext t
      exact congrArg Subtype.val (congrFun heq ⟨t, Finset.mem_univ t⟩)
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have hex : ∀ z : {z : α // z ∈ S},
          Nonempty ({t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))} // w t = z} ≃
            Fin k × {i : Fin M // g i = z.1}) := by
        intro z
        refine ⟨Fintype.equivOfCardEq ?_⟩
        rw [Fintype.card_prod, Fintype.card_fin]
        have h1 : Fintype.card {t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))} // w t = z} =
            (Finset.univ.filter (fun t => w t = z)).card := by
          rw [Fintype.card_subtype]
        have h2 : Fintype.card {i : Fin M // g i = z.1} = c z.1 := by
          rw [Fintype.card_subtype]
        rw [h1, h2, hw' z]
      let e : ∀ z : {z : α // z ∈ S},
          {t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))} // w t = z} ≃
            Fin k × {i : Fin M // g i = z.1} := fun z => Classical.choice (hex z)
      let σ : Fin (k * M) → Fin M := fun t => (e (w ⟨t, Finset.mem_univ t⟩) ⟨⟨t, Finset.mem_univ t⟩, rfl⟩).2.1
      have hgσ : ∀ t : Fin (k * M), g (σ t) = (w ⟨t, Finset.mem_univ t⟩).1 := fun t =>
        (e (w ⟨t, Finset.mem_univ t⟩) ⟨⟨t, Finset.mem_univ t⟩, rfl⟩).2.2
      have hσT : σ ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        let zi : {z : α // z ∈ S} := ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩
        trans (Finset.univ : Finset (Fin k)).card
        swap
        · simp
        refine Finset.card_bij
          (fun t ht => (e zi ⟨⟨t, Finset.mem_univ t⟩, by
            have hσt : σ t = i := (Finset.mem_filter.mp ht).2
            apply Subtype.ext
            rw [← hgσ t, hσt]⟩).1)
          ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ heq
          have hσ₁ : σ t₁ = i := (Finset.mem_filter.mp ht₁).2
          have hσ₂ : σ t₂ = i := (Finset.mem_filter.mp ht₂).2
          have hw₁ : w ⟨t₁, Finset.mem_univ t₁⟩ = zi := Subtype.ext ((hgσ t₁).symm.trans (congrArg g hσ₁))
          have hw₂ : w ⟨t₂, Finset.mem_univ t₂⟩ = zi := Subtype.ext ((hgσ t₂).symm.trans (congrArg g hσ₂))
          have h2_eq : ∀ (z0 : {z : α // z ∈ S})
              (t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))})
              (hw : w t = z0) (h0 : w t = w t),
              (e z0 ⟨t, hw⟩).2.1 = (e (w t) ⟨t, h0⟩).2.1 := by
            intro z0 t hw h0
            subst hw
            rfl
          have hpair : e zi ⟨⟨t₁, Finset.mem_univ t₁⟩, hw₁⟩ = e zi ⟨⟨t₂, Finset.mem_univ t₂⟩, hw₂⟩ := by
            apply Prod.ext
            · exact heq
            · apply Subtype.ext
              have h2₁ : (e zi ⟨⟨t₁, Finset.mem_univ t₁⟩, hw₁⟩).2.1 = σ t₁ :=
                h2_eq zi ⟨t₁, Finset.mem_univ t₁⟩ hw₁ rfl
              have h2₂ : (e zi ⟨⟨t₂, Finset.mem_univ t₂⟩, hw₂⟩).2.1 = σ t₂ :=
                h2_eq zi ⟨t₂, Finset.mem_univ t₂⟩ hw₂ rfl
              rw [h2₁, h2₂, hσ₁, hσ₂]
          have hinj := (e zi).injective hpair
          exact congrArg (fun x => x.1.1) hinj
        · intro q _
          let x := (e zi).symm (q, ⟨i, rfl⟩)
          have hwx : w x.1 = zi := x.2
          have h2_eq : ∀ (z0 : {z : α // z ∈ S})
              (t : {t : Fin (k * M) // t ∈ (Finset.univ : Finset (Fin (k * M)))})
              (hw : w t = z0) (h0 : w t = w t),
              (e z0 ⟨t, hw⟩).2.1 = (e (w t) ⟨t, h0⟩).2.1 := by
            intro z0 t hw h0
            subst hw
            rfl
          have hσx : σ x.1.1 = i := by
            dsimp only [σ]
            have hstep' : (e (w ⟨x.1.1, Finset.mem_univ x.1.1⟩) ⟨⟨x.1.1, Finset.mem_univ x.1.1⟩, rfl⟩).2.1 =
                (e (w x.1) ⟨x.1, rfl⟩).2.1 := by
              rcases x with ⟨⟨t0, ht0⟩, hw0⟩
              rfl
            have hstep : (e (w x.1) ⟨x.1, rfl⟩).2.1 = (e zi x).2.1 :=
              (h2_eq zi x.1 hwx rfl).symm
            have happly : e zi x = (q, ⟨i, rfl⟩) := (e zi).apply_symm_apply (q, ⟨i, rfl⟩)
            rw [hstep', hstep, happly]
          refine ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσx⟩, ?_⟩
          have hstep : e zi ⟨x.1, hwx⟩ = (q, ⟨i, rfl⟩) := (e zi).apply_symm_apply (q, ⟨i, rfl⟩)
          exact congrArg Prod.fst hstep
      refine ⟨fun t => g (σ t), Finset.mem_image.mpr ⟨σ, hσT, rfl⟩, ?_⟩
      funext t
      exact Subtype.ext (hgσ t.1)
  have hfm := card_fiber_maps S (Finset.univ : Finset (Fin (k * M))) m hsum_m
  rw [Finset.card_univ, Fintype.card_fin] at hfm
  rw [hcard_eq]
  exact hfm

/-! ### Part 3: Elementary Stirling bounds and multinomial entropy limit -/

private lemma log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hlog_step : Real.log ((m + 1).factorial : ℝ) =
        Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.succ_ne_zero m) hfac_pos.ne']
      push_cast
      rfl
    have hlog_ratio : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      linarith
    have hmul : (m : ℝ) * Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ratio hm_pos.le
      have h2 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
      linarith
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hmul
    rw [hlog_step]
    push_cast
    linarith

private lemma log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hlog_step : Real.log ((m + 1).factorial : ℝ) =
        Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.succ_ne_zero m) hfac_pos.ne']
      push_cast
      rfl
    have hlog_inv : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ -1 / ((m : ℝ) + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -1 / ((m : ℝ) + 1) := by field_simp [hm1_pos.ne']; ring
      linarith
    have hmul : ((m : ℝ) + 1) * Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ -1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_inv hm1_pos.le
      have h2 : ((m : ℝ) + 1) * (-1 / ((m : ℝ) + 1)) = -1 := by field_simp [hm1_pos.ne']
      linarith
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hmul
    rw [hlog_step]
    push_cast
    linarith

private lemma log_add_one_div_tendsto_zero (M : ℕ) (hM : 0 < M) :
    Filter.Tendsto (fun k : ℕ => (Real.log ((((k + 1) * M : ℕ) : ℝ)) + 1) / (((k + 1) * M : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have hsqrt_tendsto : Filter.Tendsto (fun k : ℕ => (3 : ℝ) / Real.sqrt ((((k + 1) * M : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (((k + 1) * M : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
      refine ⟨Nat.ceil (max b 0), fun k hk => ?_⟩
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hk' : max b 0 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
      have hle : b ≤ (k : ℝ) := le_trans (le_max_left b 0) hk'
      push_cast
      nlinarith
    have h2 : Filter.Tendsto (fun k : ℕ => Real.sqrt ((((k + 1) * M : ℕ) : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp h1
    simpa using tendsto_const_nhds.div_atTop h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_tendsto (fun k => ?_) (fun k => ?_)
  · have hN1 : (1 : ℝ) ≤ (((k + 1) * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos k) hM
    have hlog_nn : 0 ≤ Real.log ((((k + 1) * M : ℕ) : ℝ)) := Real.log_nonneg hN1
    positivity
  · set x : ℝ := (((k + 1) * M : ℕ) : ℝ)
    have hx1 : (1 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast Nat.mul_pos (Nat.succ_pos k) hM
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hs1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hx1
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have hsq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx_pos.le).symm
      have hls := Real.log_le_sub_one_of_pos hs_pos
      calc Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [← hsq]
        _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
        _ ≤ 2 * (Real.sqrt x - 1) := by linarith
        _ ≤ 2 * Real.sqrt x := by linarith
    have hnum : Real.log x + 1 ≤ 3 * Real.sqrt x := by linarith
    have hdiv : (Real.log x + 1) / x ≤ (3 * Real.sqrt x) / x :=
      div_le_div_of_nonneg_right hnum hx_pos.le
    have heq : (3 * Real.sqrt x) / x = 3 / Real.sqrt x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hx_pos.ne', hs_pos.ne']
      linarith
    linarith

private lemma multinomial_log_tendsto {α : Type*} [DecidableEq α] {M : ℕ}
    (hM : 0 < M) (g : Fin M → α) :
    let S := Finset.univ.image g
    let c : α → ℕ := fun z => (Finset.univ.filter (fun i : Fin M => g i = z)).card
    let H := -∑ z ∈ S, ((c z : ℝ) / (M : ℝ)) * Real.log ((c z : ℝ) / (M : ℝ))
    Filter.Tendsto
      (fun k : ℕ =>
        Real.log ((((Finset.univ.filter (fun σ : Fin ((k + 1) * M) → Fin M =>
          ∀ i : Fin M, (Finset.univ.filter (fun t => σ t = i)).card = k + 1)).image
            (fun σ t => g (σ t))).card : ℕ) : ℝ) / ((((k + 1) * M : ℕ) : ℝ)))
      Filter.atTop (nhds H) := by
  classical
  intro S c H
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hc_pos : ∀ z ∈ S, 1 ≤ c z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hc_le : ∀ z ∈ S, c z ≤ M := fun z _ => by
    calc c z ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
      _ = M := by simp
  have hsum_c : (∑ z ∈ S, (c z : ℝ)) = (M : ℝ) := by
    have hbi : (Finset.univ : Finset (Fin M)) = S.biUnion (fun z => Finset.univ.filter (fun i => g i = z)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i), rfl⟩
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · exact_mod_cast hcard.symm
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hmain_id : ∀ k : ℕ,
      let N : ℝ := (((k + 1) * M : ℕ) : ℝ)
      (N * Real.log N - N - ∑ z ∈ S, ((((k + 1) * c z : ℕ) : ℝ) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
        (((k + 1) * c z : ℕ) : ℝ))) / N = H := by
    intro k N
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hN_eq : N = (k + 1 : ℝ) * (M : ℝ) := by dsimp only [N]; push_cast; rfl
    have hN_pos : 0 < N := by rw [hN_eq]; positivity
    have hsum_kc : (∑ z ∈ S, (((k + 1) * c z : ℕ) : ℝ)) = N := by
      have : (∑ z ∈ S, (((k + 1) * c z : ℕ) : ℝ)) = (k + 1 : ℝ) * ∑ z ∈ S, (c z : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by push_cast; rfl
      rw [this, hsum_c, hN_eq]
    have hsplit :
        N * Real.log N - N - ∑ z ∈ S, ((((k + 1) * c z : ℕ) : ℝ) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
          (((k + 1) * c z : ℕ) : ℝ)) =
        -∑ z ∈ S, (((k + 1) * c z : ℕ) : ℝ) * Real.log ((c z : ℝ) / (M : ℝ)) := by
      rw [Finset.sum_sub_distrib, hsum_kc]
      have hNlog : N * Real.log N = ∑ z ∈ S, (((k + 1) * c z : ℕ) : ℝ) * Real.log N := by
        rw [← Finset.sum_mul, hsum_kc]
      have hcomb :
          (∑ z ∈ S, (((k + 1) * c z : ℕ) : ℝ) * Real.log N) -
            (∑ z ∈ S, (((k + 1) * c z : ℕ) : ℝ) * Real.log ((((k + 1) * c z : ℕ) : ℝ))) =
          -∑ z ∈ S, (((k + 1) * c z : ℕ) : ℝ) * Real.log ((c z : ℝ) / (M : ℝ)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hcz_pos : (0 : ℝ) < (c z : ℝ) := by exact_mod_cast (hc_pos z hz)
        have hkc_eq : (((k + 1) * c z : ℕ) : ℝ) = (k + 1 : ℝ) * (c z : ℝ) := by push_cast; rfl
        rw [hkc_eq, hN_eq, Real.log_mul hk_pos.ne' hM_pos.ne', Real.log_mul hk_pos.ne' hcz_pos.ne',
            Real.log_div hcz_pos.ne' hM_pos.ne']
        ring
      linarith
    rw [hsplit, neg_div, Finset.sum_div]
    dsimp only [H]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hN_eq]
    have hkc_eq : (((k + 1) * c z : ℕ) : ℝ) = (k + 1 : ℝ) * (c z : ℝ) := by push_cast; rfl
    rw [hkc_eq]
    field_simp [hk_pos.ne', hM_pos.ne']
  have hlog_eq : ∀ k : ℕ,
      let Vcard := ((Finset.univ.filter (fun σ : Fin ((k + 1) * M) → Fin M =>
        ∀ i : Fin M, (Finset.univ.filter (fun t => σ t = i)).card = k + 1)).image
          (fun σ t => g (σ t))).card
      Real.log (Vcard : ℝ) =
        Real.log (((k + 1) * M).factorial : ℝ) - ∑ z ∈ S, Real.log (((k + 1) * c z).factorial : ℝ) := by
    intro k Vcard
    have hmul := type_class_image_card (k := k + 1) hM g
    have hVpos : 0 < Vcard := Finset.card_pos.mpr ((type_class_nonempty (k := k + 1) hM).image _)
    have hPpos : 0 < ∏ z ∈ S, ((k + 1) * c z).factorial :=
      Finset.prod_pos fun z _ => Nat.factorial_pos _
    have hR : (Vcard : ℝ) * (∏ z ∈ S, (((k + 1) * c z).factorial : ℝ)) =
        (((k + 1) * M).factorial : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hmul
      push_cast at this
      exact this
    have hlogP : Real.log (∏ z ∈ S, (((k + 1) * c z).factorial : ℝ)) =
        ∑ z ∈ S, Real.log (((k + 1) * c z).factorial : ℝ) :=
      Real.log_prod fun z _ => by exact_mod_cast (Nat.factorial_pos _).ne'
    have hlogM := congrArg Real.log hR
    rw [Real.log_mul (by exact_mod_cast hVpos.ne') (by exact_mod_cast hPpos.ne'), hlogP] at hlogM
    linarith
  have hlow : ∀ k : ℕ,
      H - (S.card : ℝ) * ((Real.log ((((k + 1) * M : ℕ) : ℝ)) + 1) / (((k + 1) * M : ℕ) : ℝ)) ≤
      Real.log ((((Finset.univ.filter (fun σ : Fin ((k + 1) * M) → Fin M =>
        ∀ i : Fin M, (Finset.univ.filter (fun t => σ t = i)).card = k + 1)).image
          (fun σ t => g (σ t))).card : ℕ) : ℝ) / ((((k + 1) * M : ℕ) : ℝ)) := by
    intro k
    set N : ℝ := (((k + 1) * M : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Nat.mul_pos (Nat.succ_pos k) hM
    rw [hlog_eq k]
    have h1 := log_factorial_lower ((k + 1) * M) (Nat.mul_pos (Nat.succ_pos k) hM)
    have h2 : ∑ z ∈ S, Real.log (((k + 1) * c z).factorial : ℝ) ≤
        ∑ z ∈ S, (((((k + 1) * c z : ℕ) : ℝ) + 1) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
          (((k + 1) * c z : ℕ) : ℝ) + 1) :=
      Finset.sum_le_sum fun z hz => log_factorial_upper ((k + 1) * c z) (Nat.mul_pos (Nat.succ_pos k) (hc_pos z hz))
    have h3 :
        ∑ z ∈ S, (((((k + 1) * c z : ℕ) : ℝ) + 1) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
          (((k + 1) * c z : ℕ) : ℝ) + 1) =
        (∑ z ∈ S, ((((k + 1) * c z : ℕ) : ℝ) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
          (((k + 1) * c z : ℕ) : ℝ))) +
        ∑ z ∈ S, (Real.log ((((k + 1) * c z : ℕ) : ℝ)) + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have h4 : ∑ z ∈ S, (Real.log ((((k + 1) * c z : ℕ) : ℝ)) + 1) ≤ (S.card : ℝ) * (Real.log N + 1) := by
      have hterm : ∀ z ∈ S, Real.log ((((k + 1) * c z : ℕ) : ℝ)) + 1 ≤ Real.log N + 1 := by
        intro z hz
        have hpos : (0 : ℝ) < (((k + 1) * c z : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.succ_pos k) (hc_pos z hz)
        have hle : (((k + 1) * c z : ℕ) : ℝ) ≤ N := by
          dsimp only [N]
          exact_mod_cast Nat.mul_le_mul_left (k + 1) (hc_le z hz)
        linarith [Real.log_le_log hpos hle]
      calc ∑ z ∈ S, (Real.log ((((k + 1) * c z : ℕ) : ℝ)) + 1)
          ≤ ∑ _z ∈ S, (Real.log N + 1) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (Real.log N + 1) := by simp; ring
    have hnum :
        N * Real.log N - N -
          (∑ z ∈ S, ((((k + 1) * c z : ℕ) : ℝ) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
            (((k + 1) * c z : ℕ) : ℝ))) - (S.card : ℝ) * (Real.log N + 1) ≤
        Real.log (((k + 1) * M).factorial : ℝ) - ∑ z ∈ S, Real.log (((k + 1) * c z).factorial : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hN_pos.le
    rw [sub_div, mul_div_assoc, hmain_id k] at hdiv
    exact hdiv
  have hhigh : ∀ k : ℕ,
      Real.log ((((Finset.univ.filter (fun σ : Fin ((k + 1) * M) → Fin M =>
        ∀ i : Fin M, (Finset.univ.filter (fun t => σ t = i)).card = k + 1)).image
          (fun σ t => g (σ t))).card : ℕ) : ℝ) / ((((k + 1) * M : ℕ) : ℝ)) ≤
      H + (Real.log ((((k + 1) * M : ℕ) : ℝ)) + 1) / (((k + 1) * M : ℕ) : ℝ) := by
    intro k
    set N : ℝ := (((k + 1) * M : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Nat.mul_pos (Nat.succ_pos k) hM
    rw [hlog_eq k]
    have h1 := log_factorial_upper ((k + 1) * M) (Nat.mul_pos (Nat.succ_pos k) hM)
    have h2 : ∑ z ∈ S, ((((k + 1) * c z : ℕ) : ℝ) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
          (((k + 1) * c z : ℕ) : ℝ)) ≤
        ∑ z ∈ S, Real.log (((k + 1) * c z).factorial : ℝ) :=
      Finset.sum_le_sum fun z hz => log_factorial_lower ((k + 1) * c z) (Nat.mul_pos (Nat.succ_pos k) (hc_pos z hz))
    have hnum :
        Real.log (((k + 1) * M).factorial : ℝ) - ∑ z ∈ S, Real.log (((k + 1) * c z).factorial : ℝ) ≤
        (N * Real.log N - N -
          ∑ z ∈ S, ((((k + 1) * c z : ℕ) : ℝ) * Real.log ((((k + 1) * c z : ℕ) : ℝ)) -
            (((k + 1) * c z : ℕ) : ℝ))) + (Real.log N + 1) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hN_pos.le
    rw [add_div, hmain_id k] at hdiv
    exact hdiv
  have hzero := log_add_one_div_tendsto_zero M hM
  have hlower_t : Filter.Tendsto
      (fun k : ℕ => H - (S.card : ℝ) * ((Real.log ((((k + 1) * M : ℕ) : ℝ)) + 1) / (((k + 1) * M : ℕ) : ℝ)))
      Filter.atTop (nhds H) := by
    simpa using tendsto_const_nhds.sub (hzero.const_mul (S.card : ℝ))
  have hupper_t : Filter.Tendsto
      (fun k : ℕ => H + (Real.log ((((k + 1) * M : ℕ) : ℝ)) + 1) / (((k + 1) * M : ℕ) : ℝ))
      Filter.atTop (nhds H) := by
    simpa using tendsto_const_nhds.add hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_t hupper_t hlow hhigh

/-! ### Part 4: Identifying uniform entropy and assembling H1 -/

private lemma uniform_entropy_eq_of_injective {α : Type*} [DecidableEq α] {M : ℕ}
    (g : Fin M → α) (ι : α → ℝ) (hι : Function.Injective ι) :
    OMA.S_aist_arithmetic_kakeya_conjecture.entropy (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => ι (g i)) =
    -∑ z ∈ Finset.univ.image g,
      (((Finset.univ.filter (fun i : Fin M => g i = z)).card : ℝ) / (M : ℝ)) *
        Real.log (((Finset.univ.filter (fun i : Fin M => g i = z)).card : ℝ) / (M : ℝ)) := by
  classical
  unfold OMA.S_aist_arithmetic_kakeya_conjecture.entropy
  dsimp only
  congr 1
  have himg : Finset.univ.image (fun i : Fin M => ι (g i)) = (Finset.univ.image g).image ι := by
    ext y; simp
  rw [himg, Finset.sum_image (fun a _ b _ h => hι h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfilt : Finset.univ.filter (fun i : Fin M => ι (g i) = ι z) = Finset.univ.filter (fun i : Fin M => g i = z) := by
    ext i; simp [hι.eq_iff]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma exists_frequently_mem_finset {α : Type*} (S : Finset α) (P : α → ℕ → Prop)
    (h : ∀ k : ℕ, ∃ s ∈ S, P s k) :
    ∃ s ∈ S, ∀ N : ℕ, ∃ k ≥ N, P s k := by
  classical
  by_contra hno
  push Not at hno
  have hbound : ∃ N : ℕ, ∀ s ∈ S, ∀ k ≥ N, ¬ P s k := by
    refine ⟨S.sup (fun s => if hs : s ∈ S then Classical.choose (hno s hs) else 0), ?_⟩
    intro s hs k hk
    have hle : Classical.choose (hno s hs) ≤
        S.sup (fun s => if hs : s ∈ S then Classical.choose (hno s hs) else 0) := by
      have := Finset.le_sup (f := fun s => if hs : s ∈ S then Classical.choose (hno s hs) else 0) hs
      simpa [hs] using this
    exact Classical.choose_spec (hno s hs) k (le_trans hle hk)
  rcases hbound with ⟨N, hN⟩
  rcases h N with ⟨s, hs, hPs⟩
  exact hN s hs N le_rfl hPs

private lemma le_of_frequently_le {L R : ℕ → ℝ} {l r : ℝ}
    (hL : Filter.Tendsto L Filter.atTop (nhds l))
    (hR : Filter.Tendsto R Filter.atTop (nhds r))
    (hfreq : ∀ N : ℕ, ∃ k ≥ N, L k ≤ R k) : l ≤ r := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ k in Filter.atTop, R k < L k := hR.eventually_lt hL hlt
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  rcases hfreq N with ⟨k, hk, hle⟩
  linarith [hN k hk]

theorem h1_proof : OMA.R_aist_arithmetic_kakeya_conjecture_R1.H1 := by
  classical
  intro slopes δ _ _ _ hcard M x y hM
  let T : ∀ k : ℕ, Finset (Fin ((k + 1) * M) → Fin M) := fun k =>
    Finset.univ.filter (fun σ : Fin ((k + 1) * M) → Fin M =>
      ∀ i : Fin M, (Finset.univ.filter (fun t => σ t = i)).card = k + 1)
  let G : ∀ k : ℕ, Finset ((Fin ((k + 1) * M) → ℤ) × (Fin ((k + 1) * M) → ℤ)) := fun k =>
    (T k).image (fun σ => (fun t => x (σ t), fun t => y (σ t)))
  let Lseq : ℕ → ℝ := fun k =>
    Real.log ((((T k).image (fun σ t => x (σ t) - y (σ t))).card : ℕ) : ℝ) / ((((k + 1) * M : ℕ) : ℝ))
  let Ryseq : ℕ → ℝ := fun k =>
    (1 + δ) * (Real.log ((((T k).image (fun σ t => y (σ t))).card : ℕ) : ℝ) / ((((k + 1) * M : ℕ) : ℝ)))
  let Rrseq : ℚ → ℕ → ℝ := fun r k =>
    (1 + δ) * (Real.log ((((T k).image (fun σ t => (x (σ t) : ℚ) + r * (y (σ t) : ℚ))).card : ℕ) : ℝ) /
      ((((k + 1) * M : ℕ) : ℝ)))
  let Sopt : Finset (Option ℚ) := insert none (slopes.image some)
  let P : Option ℚ → ℕ → Prop := fun s k =>
    match s with
    | none => Lseq k ≤ Ryseq k
    | some r => Lseq k ≤ Rrseq r k
  have hall : ∀ k : ℕ, ∃ s ∈ Sopt, P s k := by
    intro k
    have hTne : (T k).Nonempty := type_class_nonempty (k := k + 1) hM
    have hGne : (G k).Nonempty := hTne.image _
    have hN_pos : (0 : ℝ) < ((((k + 1) * M : ℕ) : ℝ)) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos k) hM
    have hImgSub : (G k).image (fun p => fun t => p.1 t - p.2 t) = (T k).image (fun σ t => x (σ t) - y (σ t)) := by
      ext u; simp [G]
    have hImgY : (G k).image Prod.snd = (T k).image (fun σ t => y (σ t)) := by
      ext u; simp [G]
    have hImgR : ∀ r : ℚ,
        (G k).image (fun p => fun t => (p.1 t : ℚ) + r * (p.2 t : ℚ)) =
          (T k).image (fun σ t => (x (σ t) : ℚ) + r * (y (σ t) : ℚ)) := by
      intro r; ext u; simp [G]
    rcases card_lift_to_vec slopes δ hcard ((k + 1) * M) (G k) hGne with hy | ⟨r, hr, hbound⟩
    · refine ⟨none, Finset.mem_insert_self _ _, ?_⟩
      dsimp only [P, Lseq, Ryseq]
      rw [hImgSub, hImgY] at hy
      have hposL : (0 : ℝ) < ((((T k).image (fun σ t => x (σ t) - y (σ t))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hTne.image _)
      have hposR : (0 : ℝ) < ((((T k).image (fun σ t => y (σ t))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hTne.image _)
      have hlog := Real.log_le_log hposL hy
      rw [Real.log_rpow hposR] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hN_pos.le
      rwa [mul_div_assoc] at hdiv
    · refine ⟨some r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hr), ?_⟩
      dsimp only [P, Lseq, Rrseq]
      rw [hImgSub, hImgR r] at hbound
      have hposL : (0 : ℝ) < ((((T k).image (fun σ t => x (σ t) - y (σ t))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hTne.image _)
      have hposR : (0 : ℝ) < ((((T k).image (fun σ t => (x (σ t) : ℚ) + r * (y (σ t) : ℚ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hTne.image _)
      have hlog := Real.log_le_log hposL hbound
      rw [Real.log_rpow hposR] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hN_pos.le
      rwa [mul_div_assoc] at hdiv
  rcases exists_frequently_mem_finset Sopt P hall with ⟨s, hs, hfreq⟩
  have hL_tend : Filter.Tendsto Lseq Filter.atTop
      (nhds (OMA.S_aist_arithmetic_kakeya_conjecture.entropy
        (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (x i : ℝ) - (y i : ℝ)))) := by
    have heq := uniform_entropy_eq_of_injective (fun i => x i - y i) (Int.cast (R := ℝ)) Int.cast_injective
    have hfun : (fun i : Fin M => ((x i - y i : ℤ) : ℝ)) = fun i => (x i : ℝ) - (y i : ℝ) := by
      ext i; push_cast; rfl
    rw [hfun] at heq
    rw [heq]
    exact multinomial_log_tendsto hM (fun i => x i - y i)
  rcases Finset.mem_insert.mp hs with rfl | himg
  · left
    have hR_tend : Filter.Tendsto Ryseq Filter.atTop
        (nhds ((1 + δ) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy
          (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (y i : ℝ)))) := by
      have heq := uniform_entropy_eq_of_injective y (Int.cast (R := ℝ)) Int.cast_injective
      rw [heq]
      exact (multinomial_log_tendsto hM y).const_mul (1 + δ)
    exact le_of_frequently_le hL_tend hR_tend hfreq
  · rcases Finset.mem_image.mp himg with ⟨r, hr, rfl⟩
    right
    refine ⟨r, hr, ?_⟩
    have hR_tend : Filter.Tendsto (Rrseq r) Filter.atTop
        (nhds ((1 + δ) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy
          (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (x i : ℝ) + (r : ℝ) * (y i : ℝ)))) := by
      have heq := uniform_entropy_eq_of_injective (fun i => (x i : ℚ) + r * (y i : ℚ))
        (Rat.cast (K := ℝ)) Rat.cast_injective
      have hfun : (fun i : Fin M => (((x i : ℚ) + r * (y i : ℚ) : ℚ) : ℝ)) =
          fun i => (x i : ℝ) + (r : ℝ) * (y i : ℝ) := by
        ext i; push_cast; rfl
      rw [hfun] at heq
      rw [heq]
      exact (multinomial_log_tendsto hM (fun i => (x i : ℚ) + r * (y i : ℚ))).const_mul (1 + δ)
    exact le_of_frequently_le hL_tend hR_tend hfreq

end OMA.ArithmeticKakeyaH1

theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R1.H1 :=
  OMA.ArithmeticKakeyaH1.h1_proof
