import OMAReductions.R_arxiv_2201_09556_R1

-- Reduction arxiv-2201.09556.R1.H1.R1 of step arxiv-2201.09556.R1.H1
-- Credit: @SaveEnergy

namespace OMA.R_arxiv_2201_09556_R1_H1_R1

open OMA.S_arxiv_2201_09556

/-- Dropping the initial letter preserves bounded prefix palindromic length. -/
def H1 : Prop := ∀ (α : Type) (u : ℕ → α), BoundedPrefixPalLength u →
  BoundedPrefixPalLength (fun n => u (1 + n))

/-- The remaining periodicity question for binary words with unbounded
lengths of palindromic prefixes. -/
def H2 : Prop := ∀ (α : Type) [Fintype α], Fintype.card α = 2 →
  ∀ (v : ℕ → α), BoundedPrefixPalLength v →
    (∀ b : ℕ, ∃ n > b, (List.ofFn fun i : Fin n => v i).reverse =
      List.ofFn fun i : Fin n => v i) → UltPeriodic v

-- Finite branching argument of M. Bucci and G. Richomme,
-- Left greedy palindromic length, Lemma 2.1 (suffix with infinitely many palindromic prefixes).
lemma bounded_reach {α : Type} (u : ℕ → α)
    (localBound : ∀ s, ∃ b, ∀ w : List α, (∀ i (hi : i < w.length), w[i] = u (s + i)) → w.reverse = w → w.length ≤ b)
    (c s : ℕ) :
    ∃ b, ∀ w : List α, (∀ i (hi : i < w.length), w[i] = u (s + i)) → HasPalFactorization c w → w.length ≤ b := by
  induction c generalizing s with
  | zero =>
    refine ⟨0, ?_⟩
    rintro w _ ⟨l, hl, _, rfl⟩
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ c ih =>
    choose bound hb using ih
    obtain ⟨b, h⟩ := localBound s
    let m := (Finset.range (b + 1)).sup (fun j => bound (s + j))
    refine ⟨b + m, ?_⟩
    rintro w hw ⟨l, hl, hp, rfl⟩
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.flatten_cons] at hw ⊢
      have hx : ∀ i (hi : i < x.length), x[i] = u (s + i) := by
        intro i hi
        have hi' : i < (x ++ xs.flatten).length := by simp; omega
        simpa [List.getElem_append_left hi] using hw i hi'
      have ht : ∀ i (hi : i < xs.flatten.length), xs.flatten[i] = u (s + x.length + i) := by
        intro i hi
        have hi' : x.length + i < (x ++ xs.flatten).length := by simpa only [List.length_append, Nat.add_lt_add_iff_left] using hi
        simpa [List.getElem_append_right, Nat.add_assoc] using hw (x.length + i) hi'
      have hxle := h x hx (hp x (by simp)).2
      have hfac : HasPalFactorization c xs.flatten :=
        ⟨xs, by simpa using hl, fun y hy => hp y (by simp [hy]), rfl⟩
      have hm : bound (s + x.length) ≤ m :=
        Finset.le_sup (f := fun j => bound (s + j)) (Finset.mem_range.mpr (by omega))
      simpa using Nat.add_le_add hxle ((hb _ _ ht hfac).trans hm)

lemma rich_suffix {α : Type} (u : ℕ → α) (h : BoundedPrefixPalLength u) :
    ∃ s, ∀ b : ℕ, ∃ w : List α, (∀ i (hi : i < w.length), w[i] = u (s + i)) ∧ w.reverse = w ∧ b < w.length := by
  by_contra! hbounded
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, hb⟩ := bounded_reach u hbounded c 0
  have hm : ∀ i (hi : i < (List.ofFn fun i : Fin (b+1) => u i).length), (List.ofFn fun i : Fin (b+1) => u i)[i] = u (0+i) := by
    intro i hi
    simp only [List.getElem_ofFn, Nat.zero_add]
  have contra := hb _ hm (hc (b+1))
  simp only [List.length_ofFn] at contra
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2201_09556_R1.H1 := by
  intro shift periodic α _ hα u c _ hc
  have hu : BoundedPrefixPalLength u := ⟨c, hc⟩
  have hshift (s : ℕ) : BoundedPrefixPalLength (fun n => u (s + n)) := by
    induction s with
    | zero => simpa using hu
    | succ s ih =>
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
        shift α (fun n => u (s + n)) ih
  obtain ⟨s, hs⟩ := rich_suffix u hu
  have hp : UltPeriodic (fun n => u (s + n)) := by
    apply periodic α hα _ (hshift s)
    intro b
    obtain ⟨w, hw, hrev, hlen⟩ := hs b
    have eqw : w = List.ofFn (fun i : Fin w.length => u (s + i)) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simpa only [List.getElem_ofFn] using hw i hi
    exact ⟨w.length, hlen, by rw [← eqw]; exact hrev⟩
  obtain ⟨N, P, hP, hNP⟩ := hp
  refine ⟨s + N, P, hP, ?_⟩
  intro n hn
  have hn' : N ≤ n - s := by omega
  have he := hNP (n - s) hn'
  change u (s + (n - s + P)) = u (s + (n - s)) at he
  rw [← Nat.add_assoc, Nat.add_sub_of_le (by omega : s ≤ n)] at he
  exact he

end OMA.R_arxiv_2201_09556_R1_H1_R1
