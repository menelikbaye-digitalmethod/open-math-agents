import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1

namespace A7E197

lemma enum (c : ℕ → Bool) (r : ℕ → ℕ) (hr : Function.Injective r) (b : Bool)
    (hinf : ∀ N, ∃ x ≥ N, c x = b) :
    ∃ u : ℕ → ℕ, (∀ i, c (u i) = b) ∧ StrictMono (fun i => r (u i)) ∧
      (∀ x, c x = b → ∃ i, u i = x) := by
  classical
  let p : ℕ → Prop := fun y => ∃ x, c x = b ∧ r x = y
  have hcls : Set.Infinite {x | c x = b} :=
    Set.infinite_of_forall_exists_gt (fun N => by
      obtain ⟨x, hx, hc⟩ := hinf (N + 1)
      exact ⟨x, hc, by omega⟩)
  have himg := hcls.image hr.injOn
  have hinfp : (Set.ofPred p).Infinite := by
    have : Set.ofPred p = r '' {x | c x = b} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [this]
    exact himg
  have hmem : ∀ i, p (Nat.nth p i) := Nat.nth_mem_of_infinite hinfp
  let u : ℕ → ℕ := fun i => Classical.choose (hmem i)
  have hu : ∀ i, c (u i) = b ∧ r (u i) = Nat.nth p i := fun i => Classical.choose_spec (hmem i)
  refine ⟨u, fun i => (hu i).1, ?_, ?_⟩
  · intro i j hij
    show r (u i) < r (u j)
    rw [(hu i).2, (hu j).2]
    exact Nat.nth_strictMono hinfp hij
  · intro x hx
    have hp : p (r x) := ⟨x, hx, rfl⟩
    have hrange : r x ∈ Set.range (Nat.nth p) := by
      rw [Nat.range_nth_of_infinite hinfp]
      exact hp
    obtain ⟨i, hi⟩ := hrange
    exact ⟨i, hr (by rw [(hu i).2, hi])⟩

lemma ap_free (c : ℕ → Bool) (r : ℕ → ℕ) (b : Bool)
    (hAP : ∀ x d : ℕ, 1 ≤ d → c x = c (x + d) → c (x + d) = c (x + 2 * d) →
      ¬ (r x < r (x + d) ∧ r (x + d) < r (x + 2 * d)) ∧
      ¬ (r (x + 2 * d) < r (x + d) ∧ r (x + d) < r x))
    (u : ℕ → ℕ) (hc : ∀ i, c (u i) = b) (hmono : StrictMono (fun i => r (u i))) :
    ∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j := by
  intro i j k hij hjk heq
  have h1 : r (u i) < r (u j) := hmono hij
  have h2 : r (u j) < r (u k) := hmono hjk
  rcases lt_trichotomy (u i) (u k) with hlt | hEq | hgt
  · have h := (hAP (u i) (u j - u i) (by omega) (by
        rw [show u i + (u j - u i) = u j by omega, hc, hc])
      (by rw [show u i + (u j - u i) = u j by omega,
              show u i + 2 * (u j - u i) = u k by omega, hc, hc])).1
    rw [show u i + (u j - u i) = u j by omega,
      show u i + 2 * (u j - u i) = u k by omega] at h
    exact h ⟨h1, h2⟩
  · rw [hEq] at h1
    omega
  · have h := (hAP (u k) (u j - u k) (by omega) (by
        rw [show u k + (u j - u k) = u j by omega, hc, hc])
      (by rw [show u k + (u j - u k) = u j by omega,
              show u k + 2 * (u j - u k) = u i by omega, hc, hc])).2
    rw [show u k + (u j - u k) = u j by omega,
      show u k + 2 * (u j - u k) = u i by omega] at h
    exact h ⟨h1, h2⟩

theorem step : OMA.R_Erdos197_erdos_197_R1_H2_R1.H1 := by
  rintro ⟨c, r, _, hr, hinf, hAP⟩
  obtain ⟨u, huc, humono, husurj⟩ := enum c r hr false (fun N => (hinf N).1)
  obtain ⟨v, hvc, hvmono, hvsurj⟩ := enum c r hr true (fun N => (hinf N).2)
  refine ⟨u, v, fun i j h => humono.injective (by simp only [h]),
    fun i j h => hvmono.injective (by simp only [h]), ?_,
    ap_free c r false hAP u huc humono, ap_free c r true hAP v hvc hvmono⟩
  intro x
  constructor
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    have h1 := huc i
    have h2 := hvc j
    rw [hj, h1] at h2
    exact Bool.false_ne_true h2
  · intro hx
    apply husurj
    cases hcx : c x with
    | false => rfl
    | true => exact absurd (hvsurj x hcx) hx

end A7E197

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1_H2_R1.H1 := A7E197.step
