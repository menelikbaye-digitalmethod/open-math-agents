import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `Erdos20.erdos_20.R1.H2.R2.H1.R1.H1`

We prove the method-of-types / constant-composition pigeonhole theorem:
1. For each word `v : Fin N → Fin N`, its letter histogram
   `hist v a := #{j : Fin N | v j = a}` satisfies `∑ a : Fin N, hist v a = N`.
2. Encode each weak composition `μ : Fin N → ℕ` (with `∑ a, μ a = N`) via the Stars-and-Bars
   subset `sb μ := image (fun k : Fin N => k.val + ∑ a < k, μ a) univ ⊆ Finset.range (2 * N)`.
3. Since `k ↦ k.val + ∑ a < k, μ a` is strictly increasing, two compositions with the same
   Stars-and-Bars image have identical prefix sums, hence are equal (`sb` is injective on
   compositions summing to `N`).
4. Therefore the set `T := V.image hist` of realized histograms has
   `T.card ≤ (Finset.range (2 * N)).powerset.card = 2 ^ (2 * N) = 4 ^ N`.
5. Choosing `μ ∈ T` maximizing the fiber size `(V.filter (hist · = μ)).card` gives
   `V.card = ∑ ν ∈ T, (V.filter (hist · = ν)).card ≤ T.card * max_fiber ≤ 4 ^ N * max_fiber`.
-/

private lemma strictMono_eq_of_image_eq {N : ℕ} {f₁ f₂ : Fin N → ℕ}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (him : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  have hval : ∀ n : ℕ, (hn : n < N) → f₁ ⟨n, hn⟩ = f₂ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      let k : Fin N := ⟨n, hn⟩
      have h1_mem : f₁ k ∈ Finset.univ.image f₂ := by
        rw [← him]
        exact Finset.mem_image_of_mem f₁ (Finset.mem_univ k)
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp h1_mem
      have hle1 : f₂ k ≤ f₁ k := by
        by_cases hlt : j₂ < k
        · have heq : f₁ j₂ = f₂ j₂ := ih j₂.val hlt j₂.isLt
          have hlt1 : f₁ j₂ < f₁ k := hf₁ hlt
          omega
        · have hk_le : k ≤ j₂ := le_of_not_gt hlt
          rw [← hj₂]
          exact hf₂.monotone hk_le
      have h2_mem : f₂ k ∈ Finset.univ.image f₁ := by
        rw [him]
        exact Finset.mem_image_of_mem f₂ (Finset.mem_univ k)
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp h2_mem
      have hle2 : f₁ k ≤ f₂ k := by
        by_cases hlt : j₁ < k
        · have heq : f₁ j₁ = f₂ j₁ := ih j₁.val hlt j₁.isLt
          have hlt2 : f₂ j₁ < f₂ k := hf₂ hlt
          omega
        · have hk_le : k ≤ j₁ := le_of_not_gt hlt
          rw [← hj₁]
          exact hf₁.monotone hk_le
      exact le_antisymm hle2 hle1
  funext k
  exact hval k.val k.isLt

private def sbPrefix {N : ℕ} (μ : Fin N → ℕ) (k : Fin N) : ℕ :=
  k.val + ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < k), μ a

private lemma sbPrefix_strictMono {N : ℕ} (μ : Fin N → ℕ) : StrictMono (sbPrefix μ) := by
  intro k₁ k₂ hlt
  have hsub :
      Finset.univ.filter (fun a : Fin N => a < k₁) ⊆
      Finset.univ.filter (fun a : Fin N => a < k₂) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ a, lt_trans ha.2 hlt⟩
  have hsum :
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < k₁), μ a ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < k₂), μ a :=
    Finset.sum_mono_set_of_nonneg (fun _ => Nat.zero_le _) hsub
  have hk : k₁.val < k₂.val := hlt
  dsimp only [sbPrefix]
  omega

private lemma eq_of_sbPrefix_image_eq {N : ℕ} {μ₁ μ₂ : Fin N → ℕ}
    (hsum₁ : ∑ a : Fin N, μ₁ a = N) (hsum₂ : ∑ a : Fin N, μ₂ a = N)
    (him : Finset.univ.image (sbPrefix μ₁) = Finset.univ.image (sbPrefix μ₂)) :
    μ₁ = μ₂ := by
  have hpref : sbPrefix μ₁ = sbPrefix μ₂ :=
    strictMono_eq_of_image_eq (sbPrefix_strictMono μ₁) (sbPrefix_strictMono μ₂) him
  have hps : ∀ k : Fin N,
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < k), μ₁ a =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < k), μ₂ a := by
    intro k
    have hk := congrFun hpref k
    dsimp only [sbPrefix] at hk
    omega
  funext k
  have hk_not_mem : k ∉ Finset.univ.filter (fun a : Fin N => a < k) := by
    rw [Finset.mem_filter]
    intro h
    exact lt_irrefl k h.2
  by_cases hlast : k.val + 1 < N
  · let k' : Fin N := ⟨k.val + 1, hlast⟩
    have hfilt :
        Finset.univ.filter (fun a : Fin N => a < k') =
        insert k (Finset.univ.filter (fun a : Fin N => a < k)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff, k']
      omega
    have h1 := hps k'
    have h2 := hps k
    rw [hfilt, Finset.sum_insert hk_not_mem, Finset.sum_insert hk_not_mem] at h1
    omega
  · have hfilt :
        (Finset.univ : Finset (Fin N)) =
        insert k (Finset.univ.filter (fun a : Fin N => a < k)) := by
      ext a
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.lt_def, Fin.ext_iff]
      have ha : a.val < N := a.isLt
      have hk : k.val < N := k.isLt
      omega
    have h1 : ∑ a : Fin N, μ₁ a = ∑ a : Fin N, μ₂ a := hsum₁.trans hsum₂.symm
    have h2 := hps k
    rw [hfilt, Finset.sum_insert hk_not_mem, Finset.sum_insert hk_not_mem] at h1
    omega

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1.H1 := by
  intro N V
  by_cases hV : V.Nonempty
  · let hist : (Fin N → Fin N) → (Fin N → ℕ) := fun v a =>
      (Finset.univ.filter (fun j : Fin N => v j = a)).card
    have hhist_sum : ∀ v : Fin N → Fin N, ∑ a : Fin N, hist v a = N := by
      intro v
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := v) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin N)))
        (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hfib
      exact hfib.symm
    let T : Finset (Fin N → ℕ) := V.image hist
    have hT_ne : T.Nonempty := hV.image hist
    let sb : (Fin N → ℕ) → Finset ℕ := fun μ => Finset.univ.image (sbPrefix μ)
    have hsb_mem : ∀ μ ∈ T, sb μ ∈ (Finset.range (2 * N)).powerset := by
      intro μ hμ
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hμ
      rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range]
      have hsum_le :
          ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < k), hist v a ≤
          ∑ a : Fin N, hist v a :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hk : k.val < N := k.isLt
      have htot := hhist_sum v
      dsimp only [sbPrefix]
      omega
    have hsb_inj : Set.InjOn sb (T : Set (Fin N → ℕ)) := by
      intro μ₁ hμ₁ μ₂ hμ₂ heq
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hμ₁)
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hμ₂)
      exact eq_of_sbPrefix_image_eq (hhist_sum v₁) (hhist_sum v₂) heq
    have hT_card : T.card ≤ 4 ^ N := by
      have hsub : T.image sb ⊆ (Finset.range (2 * N)).powerset := by
        intro s hs
        obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hs
        exact hsb_mem μ hμ
      calc T.card
          = (T.image sb).card := (Finset.card_image_of_injOn hsb_inj).symm
        _ ≤ (Finset.range (2 * N)).powerset.card := Finset.card_le_card hsub
        _ = 2 ^ (2 * N) := by rw [Finset.card_powerset, Finset.card_range]
        _ = (2 ^ 2) ^ N := pow_mul 2 2 N
        _ = 4 ^ N := by norm_num
    obtain ⟨μ, hμT, hmax⟩ :=
      T.exists_max_image (fun ν => (V.filter (fun v => hist v = ν)).card) hT_ne
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hμT
    refine ⟨hist v₀, hhist_sum v₀, ?_⟩
    have hfilt_eq :
        V.filter (fun v => hist v = hist v₀) =
        V.filter (fun v => ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = hist v₀ a) := by
      ext v
      simp only [Finset.mem_filter, funext_iff, hist]
    rw [← hfilt_eq]
    have hmaps : (V : Set (Fin N → Fin N)).MapsTo hist T := fun v hv =>
      Finset.mem_image_of_mem hist (Finset.mem_coe.mp hv)
    calc V.card
        = ∑ ν ∈ T, (V.filter (fun v => hist v = ν)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _ν ∈ T, (V.filter (fun v => hist v = hist v₀)).card :=
          Finset.sum_le_sum fun ν hν => hmax ν hν
      _ = T.card * (V.filter (fun v => hist v = hist v₀)).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 ^ N * (V.filter (fun v => hist v = hist v₀)).card :=
          Nat.mul_le_mul_right _ hT_card
  · have hVempty : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    subst hVempty
    refine ⟨fun _ => 1, ?_, by simp⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
