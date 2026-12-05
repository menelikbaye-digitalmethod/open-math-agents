import OMAReductions.R_arxiv_2611_17855_R1

/-!
# Equidistant permutation arrays: reduce to dense rows or two uniform parameter families

An index-one family of m permutations has n+m-1 agreements with any fixed row, counting
itself and all columns. A counterexample must therefore have a high-multiplicity cell on
each row. When every occupied cell has the same multiplicity k, double counting gives
n*k = n+m-1 and k divides m, hence k divides n-1. A row outside a fixed cell meets the
rows through that cell in distinct columns, avoiding two specified columns. This rules
out quotient (n-1)/k = 1. Quotient at least four contradicts the fixed-row count.

H1 retains only nonuniform arrays with a high-multiplicity cell on every row.
H2 and H3 retain the two remaining possible uniform parameter families.
This is a partial reduction of Conjecture 2.15 of Adriaensen, Bamberg and Williford.
-/

-- Credit: @YouXiangyu

namespace OMA.R_arxiv_2611_17855_R1_H2_R2

open OMA.S_arxiv_2611_17855
open Finset

/-- The nonuniform arrays for which each row meets a cell of multiplicity greater than (n+4)/4. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (A : Finset (Equiv.Perm (Fin n))), IsIndexOneArray A →
    (¬ ∃ k : ℕ, ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) →
    (∀ σ ∈ A, ∃ i : Fin n, n+4 < 4*(A.filter fun τ => τ i = σ i).card) →
    4*A.card ≤ n^2+8

/-- Uniform arrays with exactly two times the occupied-cell multiplicity equal to n-1. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 3 ≤ n → n-1 = 2*k → ∀ (A : Finset (Equiv.Perm (Fin n))),
    IsIndexOneArray A → (∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) → 4*A.card ≤ n^2+8

/-- Uniform arrays with exactly three times the occupied-cell multiplicity equal to n-1. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 3 ≤ n → n-1 = 3*k → ∀ (A : Finset (Equiv.Perm (Fin n))),
    IsIndexOneArray A → (∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) → 4*A.card ≤ n^2+8

variable {n : ℕ}

/-- A fixed row has n agreements with itself and precisely one with each other row. -/
private theorem row_count (A : Finset (Equiv.Perm (Fin n))) (hA : IsIndexOneArray A)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ A) :
    ∑ i, (A.filter fun τ => τ i = σ i).card = n + (A.card - 1) := by
  classical
  calc
    ∑ i, (A.filter fun τ => τ i = σ i).card
        = ∑ τ ∈ A, ∑ i : Fin n, if τ i = σ i then 1 else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            simp only [Finset.card_filter]
    _ = (∑ τ ∈ A.erase σ, ∑ i : Fin n, if τ i = σ i then 1 else 0) + n := by
            rw [← Finset.sum_erase_add A _ hσ]
            simp
    _ = (A.card - 1) + n := by
            congr 1
            calc
              _ = ∑ _τ ∈ A.erase σ, (1 : ℕ) := by
                apply Finset.sum_congr rfl
                intro τ hτ
                obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hτ
                simpa only [Finset.card_filter] using hA τ hmem σ hσ hne
              _ = _ := by simp [Finset.card_erase_of_mem hσ]
    _ = _ := Nat.add_comm _ _

/-- A pivot row all of whose multiplicities are at most 1+n/4 suffices. -/
private theorem bound_of_low_row (A : Finset (Equiv.Perm (Fin n))) (hA : IsIndexOneArray A)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ A)
    (h : ∀ i, 4 * (A.filter fun τ => τ i = σ i).card ≤ n + 4) :
    4 * A.card ≤ n ^ 2 + 8 := by
  have hm : ∑ i : Fin n, 4 * (A.filter fun τ => τ i = σ i).card ≤ ∑ _i : Fin n, (n + 4) :=
    Finset.sum_le_sum fun i _ => h i
  rw [← Finset.mul_sum, row_count A hA hσ] at hm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hm
  have ha := Finset.card_pos.mpr ⟨σ, hσ⟩
  have he : A.card - 1 + 1 = A.card := by omega
  nlinarith

/-- For fixed (i,j), rows in its fibre have different values at every other column. -/
private theorem fiber_values_injective (A : Finset (Equiv.Perm (Fin n))) (hA : IsIndexOneArray A)
    (i j t : Fin n) (ht : t ≠ i) :
    Set.InjOn (fun σ : Equiv.Perm (Fin n) => σ t) ↑(A.filter fun σ => σ i = j) := by
  classical
  intro σ hσ τ hτ heq
  obtain ⟨hs, his⟩ := Finset.mem_filter.1 hσ
  obtain ⟨htau, hit⟩ := Finset.mem_filter.1 hτ
  by_contra hne
  let B := Finset.univ.filter fun s => σ s = τ s
  have hcard : B.card = 1 := hA σ hs τ htau hne
  have hi : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, his.trans hit.symm⟩
  have ht' : t ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
  rw [hx, Finset.mem_singleton] at hi ht'
  exact ht (ht'.trans hi.symm)

/-- If a row misses a given cell, each row through that cell must meet it
in a distinct column. Both the cell column and the missing symbol's
preimage are forbidden. -/
private theorem fiber_bound_of_external (A : Finset (Equiv.Perm (Fin n))) (hA : IsIndexOneArray A)
    (i j : Fin n) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ A) (hmiss : τ i ≠ j) :
    (A.filter fun τ => τ i = j).card ≤ n - 2 := by
  classical
  let B := A.filter fun σ => σ i = j
  have agree : ∀ σ ∈ B, ∃ t, σ t = τ t := by
    intro σ hσ
    obtain ⟨hs, hj⟩ := Finset.mem_filter.1 hσ
    have hne : σ ≠ τ := fun he => hmiss (he ▸ hj)
    have hc := hA σ hs τ hτ hne
    obtain ⟨t,ht⟩ := Finset.card_pos.1 (by omega : 0 <
      (Finset.univ.filter fun t => σ t = τ t).card)
    exact ⟨t, (Finset.mem_filter.1 ht).2⟩
  let col : Equiv.Perm (Fin n) → Fin n := fun σ =>
    if h : σ ∈ B then Classical.choose (agree σ h) else i
  have hcol {σ : Equiv.Perm (Fin n)} (hs : σ ∈ B) : σ (col σ) = τ (col σ) := by
    simpa [col, hs] using Classical.choose_spec (agree σ hs)
  have hci {σ : Equiv.Perm (Fin n)} (hs : σ ∈ B) : col σ ≠ i := by
    intro he
    have h := hcol hs
    rw [he] at h
    exact hmiss (h.symm.trans (Finset.mem_filter.1 hs).2)
  have hpre : τ.symm j ≠ i := by
    intro he
    exact hmiss (by rw [← he, τ.apply_symm_apply])
  let T := (Finset.univ.erase i).erase (τ.symm j)
  have hT : ∀ σ ∈ B, col σ ∈ T := by
    intro σ hσ
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hci hσ, Finset.mem_univ _⟩⟩
    intro he
    have h := hcol hσ
    rw [he, τ.apply_symm_apply] at h
    exact hpre (σ.injective (h.trans (Finset.mem_filter.1 hσ).2.symm))
  have hinj : Set.InjOn col ↑B := by
    intro σ hs ρ hr he
    apply fiber_values_injective A hA i j (col σ) (hci hs) hs hr
    exact (hcol hs).trans (by rw [he]; exact (hcol hr).symm)
  have hb := Finset.card_le_card_of_injOn col hT hinj
  have hp : τ.symm j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.2 ⟨hpre, Finset.mem_univ _⟩
  simpa [T, Finset.card_erase_of_mem hp, Finset.card_erase_of_mem (Finset.mem_univ i),
    B, Nat.sub_sub] using hb

private theorem occupied {A : Finset (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ A) (i : Fin n) :
    (A.filter fun τ => τ i = σ i).card ≠ 0 := by
  apply Nat.ne_of_gt
  exact Finset.card_pos.2 ⟨σ, Finset.mem_filter.2 ⟨hσ, rfl⟩⟩

private theorem uniform_row_count {A : Finset (Equiv.Perm (Fin n))} (hA : IsIndexOneArray A) {k : ℕ}
    (hU : ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ A) :
    n * k = n + (A.card - 1) := by
  have h := row_count A hA hσ
  have h' : ∀ i, (A.filter fun τ => τ i = σ i).card = k := fun i => hU _ _ (occupied hσ i)
  simpa [h'] using h

private theorem uniform_dvd_card {A : Finset (Equiv.Perm (Fin n))} {k : ℕ} (hU : ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k)
    (i : Fin n) : k ∣ A.card := by
  have h := Finset.card_eq_sum_card_image (fun σ : Equiv.Perm (Fin n) => σ i) A
  rw [h]
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 hj
  change k ∣ (A.filter fun τ => τ i = σ i).card
  rw [hU _ _ (occupied hσ i)]

private theorem uniform_dvd_pred {A : Finset (Equiv.Perm (Fin n))} (hA : IsIndexOneArray A) {k : ℕ}
    (hU : ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ A) (hn : 0 < n) :
    k ∣ n - 1 := by
  have hnk := uniform_row_count hA hU hσ
  have hm := Finset.card_pos.2 ⟨σ,hσ⟩
  have heq : n * k = (n-1) + A.card := by omega
  have hd : k ∣ (n-1) + A.card := heq ▸ dvd_mul_left k n
  exact (Nat.dvd_add_iff_left (uniform_dvd_card hU ⟨0,hn⟩)).2 hd

private theorem uniform_fiber_cap {A : Finset (Equiv.Perm (Fin n))} (hA : IsIndexOneArray A) {k : ℕ}
    (hU : ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ A) (hn : 3 ≤ n) (hk : 2 ≤ k) :
    k ≤ n-2 := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  have hki := hU i (σ i) (occupied hσ i)
  have hnk := uniform_row_count hA hU hσ
  have hm := Finset.card_pos.2 ⟨σ, hσ⟩
  have hlt : k < A.card := by
    have hn' : 0 < (n-1) * (k-1) := Nat.mul_pos (by omega) (by omega)
    have en : n-1+1=n := by omega
    have ek : k-1+1=k := by omega
    have eA : A.card-1+1=A.card := by omega
    nlinarith
  obtain ⟨τ,hτ,hmiss⟩ : ∃ τ ∈ A, τ i ≠ σ i := by
    by_contra! h
    have hf : A.filter (fun τ => τ i = σ i) = A := Finset.filter_eq_self.2 h
    rw [hf] at hki
    omega
  rw [← hki]
  exact fiber_bound_of_external A hA i (σ i) hτ hmiss

/-- For uniform arrays, a counterexample needs (n-1)/k equal to two or three.
This isolates the only two possible high-multiplicity regimes. -/
private theorem uniform_counterexample_parameters {A : Finset (Equiv.Perm (Fin n))}
    (hA : IsIndexOneArray A) (hn : 3 ≤ n) {k : ℕ} (hU : ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k)
    (hbad : n^2 + 8 < 4 * A.card) :
    n-1 = 2*k ∨ n-1 = 3*k := by
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨σ,hσ⟩ := hne
  have hkpos : 0 < k := by
    let i : Fin n := ⟨0, by omega⟩
    have h := hU i (σ i) (occupied hσ i)
    have := occupied hσ i
    omega
  have hlarge : n + 4 < 4*k := by
    by_contra! h
    have hb := bound_of_low_row A hA hσ (fun i => (hU _ _ (occupied hσ i)) ▸ h)
    omega
  have hk : 2 ≤ k := by omega
  have hcap := uniform_fiber_cap hA hU hσ hn hk
  obtain ⟨t, ht⟩ := uniform_dvd_pred hA hU hσ (by omega)
  have ht2 : 2 ≤ t := by
    by_contra! hs
    interval_cases t <;> simp_all <;> omega
  have ht4 : t < 4 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left k h
    omega
  have : t = 2 ∨ t = 3 := by omega
  rcases this with rfl | rfl <;> omega

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_17855_R1.H2 := by
  intro h1 h2 h3 n hn A hA
  by_contra! hbad
  apply (Nat.not_le_of_lt hbad)
  by_cases hU : ∃ k : ℕ, ∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k
  · obtain ⟨k,hk⟩ := hU
    rcases uniform_counterexample_parameters hA hn hk hbad with he|he
    · exact h2 n k hn he A hA hk
    · exact h3 n k hn he A hA hk
  · apply h1 n hn A hA hU
    intro σ hσ
    by_contra! hlow
    exact (Nat.not_le_of_lt hbad) (bound_of_low_row A hA hσ hlow)

end OMA.R_arxiv_2611_17855_R1_H2_R2
