import FormalConjectures.ErdosProblems.«20»

-- Reduction Erdos20.erdos_20.R2 of Erdős Problem 20 (Sunflower Conjecture)
-- Credit: @Oceanswave

/-!
# Spread-Family Reduction of Erdős Problem 20 (Alweiss–Lovett–Wu–Zhang / Rao Framework)

Reduces the Sunflower Conjecture (`Erdos20.erdos_20`) to the Constant-Spread Sunflower Conjecture
via maximal-link `r`-spread extraction:
- `H1` (**Maximal-Link `r`-Spread Decomposition**): every `n`-uniform family `F` with `|F| > r^n`
  contains a subset `S` (`|S| < n`) whose link family `G = {A \ S | S ⊆ A ∈ F}` is a nonempty
  `(n - |S|)`-uniform `r`-spread family satisfying `|G| > r^(n - |S|)`.
- `H2` (**Constant-Spread Sunflower Conjecture**): for every `k ≥ 3`, there exists `r ≥ 1` such
  that every `r`-spread `m`-uniform family (`m ≥ 1`, `|G| > r^m`) contains a `k`-sunflower.
- `main`: combines `H1` and `H2` by lifting a `k`-sunflower in the link `G` back to `F` via
  `B ↦ B ∪ S` (shifting the kernel `K` to `K ∪ S`), plus the elementary base cases `k ≤ 2`.
-/

namespace OMA.R_Erdos20_erdos_20_R2

open scoped Classical

/-- Maximal-link `r`-spread extraction: every `n`-uniform finite family `F` of size strictly
exceeding `r ^ n` (`n ≥ 1`, `r ≥ 1`) admits a set `S` of size `< n` whose link family
`G = {A \ S | S ⊆ A ∈ F}` is `(n - |S|)`-uniform, has size `> r ^ (n - |S|)`, and is strictly
`r`-spread (`r ^ |T| * |{B ∈ G | T ⊆ B}| < |G|` for every nonempty `T`). -/
def H1 : Prop :=
  ∀ (α : Type) (n r : ℕ) (F : Finset (Finset α)),
    0 < n → 1 ≤ r → (∀ A ∈ F, A.card = n) → r ^ n < F.card →
    ∃ S : Finset α, S.card < n ∧
      let G := (F.filter (fun A => S ⊆ A)).image (fun A => A \ S)
      r ^ (n - S.card) < G.card ∧
      (∀ B ∈ G, B.card = n - S.card ∧ Disjoint S B) ∧
      (∀ T : Finset α, T.Nonempty → r ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card)

/-- Constant-spread sunflower conjecture: for every `k ≥ 3`, there exists a spread threshold
`r ≥ 1` independent of uniformity `m` such that every strictly `r`-spread `m`-uniform family `G`
(`m ≥ 1`, `r ^ m < |G|`) contains a `k`-sunflower. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r : ℕ, 1 ≤ r ∧
    ∀ (α : Type) (m : ℕ) (G : Finset (Finset α)),
      0 < m → (∀ B ∈ G, B.card = m) → r ^ m < G.card →
      (∀ T : Finset α, T.Nonempty → r ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card) →
      ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

lemma pow_add_one_lt {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) :
    r ^ n + 1 < (r + 2) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : r ^ (m + 1) + 2 ≤ (r + 2) ^ (m + 1) := ih (Nat.succ_pos m)
    have h2 : (r ^ (m + 1) + 2) * r ≤ (r + 2) ^ (m + 1) * (r + 2) :=
      Nat.mul_le_mul h1 (Nat.le_add_right r 2)
    have h3 : r ^ (m + 2) + 2 ≤ (r ^ (m + 1) + 2) * r := by
      rw [pow_succ, add_mul]; omega
    have h4 : r ^ (m + 2) + 2 ≤ (r + 2) ^ (m + 2) := by
      rw [pow_succ (r + 2)]; exact h3.trans h2
    exact Nat.lt_of_succ_le h4

lemma f_le_of_forall {n k m : ℕ}
    (hm : ∀ {α : Type}, ∀ (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) :
    Erdos20.f n k ≤ m :=
  Nat.sInf_le hm

lemma lift_sunflower {α : Type} {F : Finset (Finset α)} {S : Finset α} {k : ℕ}
    {𝒮 : Finset (Finset α)} {K : Finset α}
    (hsub : 𝒮 ⊆ (F.filter (fun A => S ⊆ A)).image (fun A => A \ S))
    (hcard : 𝒮.card = k)
    (hdisj : ∀ B ∈ 𝒮, Disjoint S B)
    (hsf : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → A ∩ B = K) :
    ∃ 𝒯 ⊆ F, 𝒯.card = k ∧ ∃ K' : Finset α, ∀ A ∈ 𝒯, ∀ B ∈ 𝒯, A ≠ B → A ∩ B = K' := by
  let 𝒯 : Finset (Finset α) := 𝒮.image (fun B => B ∪ S)
  have hinj : Set.InjOn (fun B : Finset α => B ∪ S) (𝒮 : Set (Finset α)) := by
    intro B1 hB1 B2 hB2 heq
    dsimp only at heq
    have h1 : (B1 ∪ S) \ S = B1 := Finset.union_sdiff_cancel_right (hdisj B1 hB1).symm
    have h2 : (B2 ∪ S) \ S = B2 := Finset.union_sdiff_cancel_right (hdisj B2 hB2).symm
    rw [← h1, ← h2, heq]
  refine ⟨𝒯, ?_, ?_, K ∪ S, ?_⟩
  · intro X hX
    obtain ⟨B, hB𝒮, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp (hsub hB𝒮)
    obtain ⟨hA, hSA⟩ := Finset.mem_filter.mp hAF
    rwa [Finset.sdiff_union_of_subset hSA]
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro X hX Y hY hXY
    obtain ⟨B1, hB1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.mp hY
    have hne : B1 ≠ B2 := fun h => hXY (congrArg (· ∪ S) h)
    rw [← Finset.inter_union_distrib_right, hsf B1 hB1 B2 hB2 hne]

theorem main : H1 → H2 → type_of% @Erdos20.erdos_20 := by
  intro h1 h2
  let c : ℕ → ℕ := fun k => if hk : 3 ≤ k then (h2 k hk).choose + 2 else k + 1
  refine ⟨c, fun n k hn => ?_⟩
  by_cases hk : 3 ≤ k
  · have hr : 1 ≤ (h2 k hk).choose := (h2 k hk).choose_spec.1
    have hspread := (h2 k hk).choose_spec.2
    set r := (h2 k hk).choose
    have hf : Erdos20.f n k ≤ r ^ n + 1 := by
      apply f_le_of_forall
      intro α F ⟨hFn, hFcard⟩
      have hFfin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
      let toFin : Set α → Finset α := fun A => if h : A.Finite then h.toFinset else ∅
      have htoFin_coe : ∀ A ∈ F, (toFin A : Set α) = A := by
        intro A hA
        have hAfin : A.Finite := Set.finite_of_ncard_ne_zero (by have := hFn A hA; omega)
        simp [toFin, hAfin]
      let F' : Finset (Finset α) := hFfin.toFinset.image toFin
      have hF'card : F'.card = F.ncard := by
        rw [Finset.card_image_of_injOn, Set.ncard_eq_toFinset_card F hFfin]
        intro A hA B hB hAB
        rw [← htoFin_coe A ((Set.Finite.mem_toFinset hFfin).mp hA),
          ← htoFin_coe B ((Set.Finite.mem_toFinset hFfin).mp hB), hAB]
      have hF'unif : ∀ A ∈ F', A.card = n := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        have hB' := (Set.Finite.mem_toFinset hFfin).mp hB
        have hBfin : B.Finite := Set.finite_of_ncard_ne_zero (by have := hFn B hB'; omega)
        have : (toFin B).card = B.ncard := by
          rw [Set.ncard_eq_toFinset_card B hBfin]; simp [toFin, hBfin]
        exact this.trans (hFn B hB')
      obtain ⟨S, hSlt, hGgt, hGunif, hGsp⟩ := h1 α n r F' hn hr hF'unif (by omega)
      obtain ⟨𝒮, h𝒮sub, h𝒮card, K, h𝒮sf⟩ :=
        hspread α (n - S.card) _ (by omega) (fun B hB => (hGunif B hB).1) hGgt hGsp
      obtain ⟨𝒯, h𝒯sub, h𝒯card, K', h𝒯sf⟩ :=
        lift_sunflower h𝒮sub h𝒮card (fun B hB => (hGunif B (h𝒮sub hB)).2) h𝒮sf
      refine ⟨(fun A : Finset α => (A : Set α)) '' (𝒯 : Set (Finset α)), ?_, ?_, ?_⟩
      · rintro X ⟨A, hA, rfl⟩
        obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp (h𝒯sub hA)
        have hB' := (Set.Finite.mem_toFinset hFfin).mp hB
        change (A : Set α) ∈ F
        rw [← hBA, htoFin_coe B hB']
        exact hB'
      · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, h𝒯card]
      · refine ⟨(K' : Set α), ?_⟩
        rintro X ⟨A, hA, rfl⟩ Y ⟨B, hB, rfl⟩ hXY
        have hAB : A ≠ B := fun h => hXY (congrArg (fun Z : Finset α => (Z : Set α)) h)
        rw [← Finset.coe_inter, h𝒯sf A hA B hB hAB]
    have hlt : r ^ n + 1 < (r + 2) ^ n := pow_add_one_lt hr hn
    simpa [c, hk, r] using lt_of_le_of_lt hf hlt
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [c, hk, ↓reduceDIte, zero_add, one_pow]
      have h0 : Erdos20.f n 0 ≤ 0 := f_le_of_forall fun _ _ => ⟨∅, Set.empty_subset _, by simp, isSunflower_empty⟩
      omega
    · simp only [c, hk, ↓reduceDIte]
      have h1' : Erdos20.f n 1 ≤ 1 := f_le_of_forall fun F hF => by
        obtain ⟨A, hA⟩ := F.nonempty_of_ncard_ne_zero (by omega)
        exact ⟨{A}, Set.singleton_subset_iff.mpr hA, by simp, isSunflower_singleton A⟩
      have hpow : 1 < (1 + 1) ^ n := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hn)
      omega
    · simp only [c, hk, ↓reduceDIte]
      have h2' : Erdos20.f n 2 ≤ 2 := f_le_of_forall fun F hF => by
        have hfin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
        obtain ⟨A, B, hA, hB, hAB⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega : 1 < F.ncard)
        refine ⟨{A, B}, fun X hX => by rcases hX with rfl | rfl <;> assumption, Set.ncard_pair hAB, A ∩ B, ?_⟩
        intro X hX Y hY hXY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hXY rfl).elim
        · rfl
        · exact Set.inter_comm _ _
        · exact (hXY rfl).elim
      have hpow : 2 < (2 + 1) ^ n := lt_of_lt_of_le (by norm_num : 2 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hn)
      omega

end OMA.R_Erdos20_erdos_20_R2
