import OMAReductions.R_oeis_a074063_R1

-- Reduction oeis-a074063.R1.H2.R1 of step oeis-a074063.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a074063_R1_H2_R1

private def Edge (a b : ℕ) : Prop :=
  (a + b).Prime ∧ (a ^ 2 + b ^ 2).Prime

private def IsPath {n : ℕ} (σ : Fin n ≃ Fin n) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    Edge ((σ i : ℕ) + 1) ((σ j : ℕ) + 1)

private def CanEndAt {n : ℕ} (v : Fin n) : Prop :=
  ∃ (σ : Fin n ≃ Fin n) (i : Fin n), IsPath σ ∧ (i : ℕ) + 1 = n ∧ σ i = v

/-- A starting path on the first 200 vertices. -/
def H1 : Prop :=
  ∃ σ : Fin 200 ≃ Fin 200, IsPath σ

/-- Each new vertex has at least three admissible neighbors among the old vertices. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 ≤ n →
    ∃ s : Finset (Fin n), 3 ≤ s.card ∧ ∀ v ∈ s, Edge ((v : ℕ) + 1) (n + 1)

/-- If a spanning path exists, at most two vertices of the required parity
    are unavailable as its last vertex across all spanning paths. -/
def H3 : Prop :=
  ∀ n : ℕ, 200 ≤ n → (∃ σ : Fin n ≃ Fin n, IsPath σ) →
    ∀ s : Finset (Fin n), 3 ≤ s.card →
      (∀ v ∈ s, ((v : ℕ) + 1) % 2 = n % 2) →
      ∃ v ∈ s, CanEndAt v

private theorem neighbor_parity {n : ℕ} {v : Fin n} (hn : 200 ≤ n)
    (h : Edge ((v : ℕ) + 1) (n + 1)) : ((v : ℕ) + 1) % 2 = n % 2 := by
  obtain ⟨k, hk⟩ := h.1.odd_of_ne_two (by omega)
  omega

private def appendLast {n : ℕ} (σ : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) :=
  finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)

@[simp] private theorem appendLast_castSucc {n : ℕ} (σ : Fin n ≃ Fin n) (i : Fin n) :
    appendLast σ i.castSucc = (σ i).castSucc := by
  simp [appendLast]

@[simp] private theorem appendLast_last {n : ℕ} (σ : Fin n ≃ Fin n) :
    appendLast σ (Fin.last n) = Fin.last n := by
  simp [appendLast]

private theorem extend {n : ℕ} {v : Fin n} (hend : CanEndAt v)
    (h : Edge ((v : ℕ) + 1) (n + 1)) :
    ∃ τ : Fin (n + 1) ≃ Fin (n + 1), IsPath τ := by
  obtain ⟨σ, k, hσ, hk, hv⟩ := hend
  refine ⟨appendLast σ, ?_⟩
  intro i j hij
  have hi : (i : ℕ) < n := by omega
  let i' : Fin n := ⟨i.val, hi⟩
  have hi' : i'.castSucc = i := Fin.ext rfl
  by_cases hj : (j : ℕ) < n
  · let j' : Fin n := ⟨j.val, hj⟩
    have hj' : j'.castSucc = j := Fin.ext rfl
    rw [← hi', ← hj']
    simpa using hσ i' j' hij
  · have hj' : j = Fin.last n := Fin.ext (by simp; omega)
    have hik : i' = k := Fin.ext (by change (i : ℕ) = k.val; omega)
    rw [← hi', hj']
    simpa [hik, hv] using h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a074063_R1.H2 := by
  intro initial neighbors endpoints n hn
  change ∃ σ : Fin n ≃ Fin n, IsPath σ
  refine Nat.le_induction (m := 200)
    (P := fun m _ => ∃ σ : Fin m ≃ Fin m, IsPath σ) initial ?_ n (by omega)
  intro m hm ih
  obtain ⟨s, hs, hsEdge⟩ := neighbors m hm
  obtain ⟨v, hv, hend⟩ :=
    endpoints m hm ih s hs (fun v hv => neighbor_parity hm (hsEdge v hv))
  exact extend hend (hsEdge v hv)

end OMA.R_oeis_a074063_R1_H2_R1
