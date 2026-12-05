import OMAStatements.S_arxiv_2310_07564
import Mathlib

-- Theorems 2.6 and 2.7 of arXiv:2310.07564. For a unit vector g = s * e_j the signed coordinate
-- permutation R (swap the first coordinate with j, multiply by s) is an involution preserving the
-- origin, step lengths and injectivity, and exchanges e_1 with g. So it maps K_(0,e_1) onto
-- K_(0,g), and ((j, s), u) -> R u is a bijection from (Fin d x Bool) x K_(0,e_1) onto all walks.

namespace OMA.Proof_arxiv_2310_07564

open OMA.S_arxiv_2310_07564

def sg (b : Bool) : ℤ := if b then 1 else -1

lemma sg_mul (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

def R {d : ℕ} (j0 j : Fin d) (b : Bool) (v : Fin d → ℤ) : Fin d → ℤ :=
  fun k => sg b * v (Equiv.swap j0 j k)

lemma R_R {d : ℕ} (j0 j : Fin d) (b : Bool) (v : Fin d → ℤ) : R j0 j b (R j0 j b v) = v := by
  funext k
  simp only [R, Equiv.swap_apply_self]
  rw [← mul_assoc, sg_mul, one_mul]

lemma R_sq {d : ℕ} (j0 j : Fin d) (b : Bool) (v : Fin d → ℤ) :
    ∑ k, (R j0 j b v k) ^ 2 = ∑ k, v k ^ 2 := by
  have h1 : sg b ^ 2 = 1 := by rw [sq, sg_mul]
  simp only [R, mul_pow, h1, one_mul]
  exact Equiv.sum_comp (Equiv.swap j0 j) (fun k => v k ^ 2)

lemma R_single {d : ℕ} (j0 j : Fin d) (b : Bool) :
    R j0 j b (Pi.single j0 1) = Pi.single j (sg b) := by
  funext k
  by_cases h : k = j
  · subst h; simp [R]
  · have h2 : Equiv.swap j0 j k ≠ j0 := by
      intro h3
      rw [Equiv.swap_apply_eq_iff] at h3
      simp at h3
      exact h h3
    simp [R, h, h2]

def T {d N : ℕ} (j0 j : Fin d) (b : Bool) (w : Fin (N + 1) → Fin d → ℤ) :
    Fin (N + 1) → Fin d → ℤ := fun i => R j0 j b (w i)

lemma T_T {d N : ℕ} (j0 j : Fin d) (b : Bool) (w : Fin (N + 1) → Fin d → ℤ) :
    T j0 j b (T j0 j b w) = w := by
  funext i
  exact R_R j0 j b (w i)

lemma T_saw {d N : ℕ} (j0 j : Fin d) (b : Bool) (w : Fin (N + 1) → Fin d → ℤ)
    (hw : IsSAW d N w) : IsSAW d N (T j0 j b w) := by
  refine ⟨?_, ?_, ?_⟩
  · show R j0 j b (w 0) = 0
    rw [hw.1]
    funext k
    simp [R]
  · intro i
    have h := R_sq j0 j b (w i.succ - w i.castSucc)
    have h2 := hw.2.1 i
    have h3 : ∀ k, T j0 j b w i.succ k - T j0 j b w i.castSucc k
        = R j0 j b (w i.succ - w i.castSucc) k := by
      intro k
      simp [T, R, mul_sub]
    simp only [h3, h]
    simpa using h2
  · intro a c h
    apply hw.2.2
    have h' : R j0 j b (w a) = R j0 j b (w c) := h
    rw [← R_R j0 j b (w a), h', R_R]

lemma unit_form {d : ℕ} (v : Fin d → ℤ) (h : ∑ k, v k ^ 2 = 1) :
    ∃ j b, v = Pi.single j (sg b) := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  have hsplit : v j ^ 2 + ∑ k ∈ Finset.univ.erase j, v k ^ 2 = ∑ k, v k ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun k => v k ^ 2) (Finset.mem_univ j)
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase j, v k ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpos : 0 < v j ^ 2 := by positivity
  have h1 : v j ^ 2 = 1 := by linarith
  have h0 : ∑ k ∈ Finset.univ.erase j, v k ^ 2 = 0 := by linarith
  have hz : ∀ k, k ≠ j → v k = 0 := by
    intro k hk
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 k
      (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    simpa using this
  have hpm : v j = 1 ∨ v j = -1 := by
    have h5 : (v j - 1) * (v j + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · left; linarith
    · right; linarith
  rcases hpm with h6 | h6
  · refine ⟨j, true, ?_⟩
    funext k
    by_cases hk : k = j
    · subst hk; simp [sg, h6]
    · simp [hk, hz k hk]
  · refine ⟨j, false, ?_⟩
    funext k
    by_cases hk : k = j
    · subst hk; simp [sg, h6]
    · simp [hk, hz k hk]

lemma single_inj {d : ℕ} (j j' : Fin d) (b b' : Bool)
    (h : (Pi.single j (sg b) : Fin d → ℤ) = Pi.single j' (sg b')) : j = j' ∧ b = b' := by
  have hj : j = j' := by
    by_contra hne
    have h2 := congrFun h j
    simp [hne] at h2
    cases b <;> simp [sg] at h2
  subst hj
  refine ⟨rfl, ?_⟩
  have h2 := congrFun h j
  simp at h2
  cases b <;> cases b' <;> simp [sg] at h2 ⊢

theorem main_proof (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (∀ g : Fin d → ℤ, ∑ j, g j ^ 2 = 1 →
      (firstStepWalks d N g).ncard = (firstStepWalks d N (Pi.single ⟨0, hd⟩ 1)).ncard) ∧
    {w : Fin (N + 1) → Fin d → ℤ | IsSAW d N w}.ncard =
      2 * d * (firstStepWalks d N (Pi.single ⟨0, hd⟩ 1)).ncard := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set j0 : Fin d := ⟨0, hd⟩ with hj0
  have hT1 : ∀ (j : Fin d) (b : Bool) (w : Fin (M + 1 + 1) → Fin d → ℤ) (g : Fin d → ℤ),
      w 1 = g → T j0 j b w 1 = R j0 j b g := by
    intro j b w g h
    show R j0 j b (w 1) = _
    rw [h]
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨j, b, rfl⟩ := unit_form g hg
    have himg : firstStepWalks d (M + 1) (Pi.single j (sg b))
        = T j0 j b '' firstStepWalks d (M + 1) (Pi.single j0 1) := by
      ext w
      constructor
      · rintro ⟨hw, h1⟩
        refine ⟨T j0 j b w, ⟨T_saw j0 j b w hw, ?_⟩, T_T j0 j b w⟩
        rw [hT1 j b w _ h1, ← R_single j0 j b, R_R]
      · rintro ⟨u, ⟨hu, h1⟩, rfl⟩
        exact ⟨T_saw j0 j b u hu, by rw [hT1 j b u _ h1, R_single]⟩
    rw [himg]
    exact Set.ncard_image_of_injective _ (Function.LeftInverse.injective (T_T j0 j b))
  · let f : (Fin d × Bool) × firstStepWalks d (M + 1) (Pi.single j0 1) →
        {w : Fin (M + 1 + 1) → Fin d → ℤ | IsSAW d (M + 1) w} :=
      fun p => ⟨T j0 p.1.1 p.1.2 p.2.1, T_saw j0 p.1.1 p.1.2 p.2.1 p.2.2.1⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨⟨j, b⟩, u, hu, hu1⟩ ⟨⟨j', b'⟩, u', hu', hu1'⟩ h
        have h2 : T j0 j b u = T j0 j' b' u' := congrArg Subtype.val h
        have h3 := congrFun h2 1
        rw [hT1 j b u _ hu1, hT1 j' b' u' _ hu1', R_single, R_single] at h3
        obtain ⟨rfl, rfl⟩ := single_inj _ _ _ _ h3
        have h4 : u = u' := by rw [← T_T j0 j b u, h2, T_T]
        subst h4
        rfl
      · rintro ⟨w, hw⟩
        have hstep := hw.2.1 0
        have h1 : ∑ k, (w 1 k) ^ 2 = 1 := by
          have h5 : w (Fin.castSucc (0 : Fin (M + 1))) = 0 := hw.1
          have h6 : w (Fin.succ (0 : Fin (M + 1))) = w 1 := rfl
          rw [h5, h6] at hstep
          simpa using hstep
        obtain ⟨j, b, hjb⟩ := unit_form (w 1) h1
        refine ⟨⟨(j, b), ⟨T j0 j b w, T_saw j0 j b w hw, ?_⟩⟩, ?_⟩
        · rw [hT1 j b w _ hjb, ← R_single j0 j b, R_R]
        · exact Subtype.ext (T_T j0 j b w)
    have hc := Nat.card_congr (Equiv.ofBijective f hf)
    rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    rw [← hc]
    ring

end OMA.Proof_arxiv_2310_07564

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_07564.main :=
  OMA.Proof_arxiv_2310_07564.main_proof
