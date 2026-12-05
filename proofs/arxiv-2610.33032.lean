import OMAStatements.S_arxiv_2610_33032
import Mathlib

namespace OMA.P_arxiv_2610_33032

open OMA.S_arxiv_2610_33032

/-! ### Part 1: Monotonicity (`E → L`) -/

private lemma rowE_to_rowL (S n : ℕ) : SolvableRowE S n → SolvableRowL S n := by
  rintro ⟨proto, hproto⟩
  refine ⟨fun _ x L R => proto x L R, fun π₁ π₂ hcnt i hx hL hR => ?_⟩
  have hs1 : π₁.symm (π₁ i) = i := π₁.symm_apply_apply i
  have hs2 : π₂.symm (π₁ i) = i := by rw [hx]; exact π₂.symm_apply_apply i
  exact hproto π₁ π₂ hcnt (π₁ i) (by rwa [hs1, hs2]) (by rwa [hs1, hs2])

private lemma circE_to_circL (S n : ℕ) : SolvableCircE S n → SolvableCircL S n := by
  rintro ⟨proto, hproto⟩
  refine ⟨fun _ x L R => proto x L R, fun π₁ π₂ hcnt i hx hL hR => ?_⟩
  have hs1 : π₁.symm (π₁ i) = i := π₁.symm_apply_apply i
  have hs2 : π₂.symm (π₁ i) = i := by rw [hx]; exact π₂.symm_apply_apply i
  obtain ⟨d, hd⟩ := hproto π₁ π₂ hcnt (π₁ i) (by rwa [hs1, hs2]) (by rwa [hs1, hs2])
  have hi_eq : π₁ i = π₁ ⟨(i.val + d) % S, Nat.mod_lt _ (Fin.pos i)⟩ := hx.trans (hd i)
  have hval : i.val = (i.val + d) % S := congrArg Fin.val (π₁.injective hi_eq)
  have hd0 : d % S = 0 := by
    have h1 : (i.val + d) % S = (i.val + d % S) % S := by simp [Nat.add_mod]
    rw [h1] at hval
    have hlt := Nat.mod_lt d (Fin.pos i)
    by_cases hsum : i.val + d % S < S
    · rw [Nat.mod_eq_of_lt hsum] at hval; omega
    · rw [show i.val + d % S = (i.val + d % S - S) + S by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
      omega
  ext j
  rw [hd j]
  exact congrArg (fun x => (π₁ x).val) (Fin.ext (by simp [Nat.add_mod, hd0, Nat.mod_eq_of_lt j.isLt]))

/-! ### Part 2: Counting Bounds (Proposition 1) -/

private def histFinset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter fun f => ∑ a : Fin n, f a = k

private lemma mem_histFinset {n k : ℕ} {f : Fin n → ℕ} :
    f ∈ histFinset n k ↔ ∑ a : Fin n, f a = k := by
  unfold histFinset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun a => ?_, h⟩⟩
  have hle : f a ≤ ∑ b : Fin n, f b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  omega

private lemma card_histograms (n k : ℕ) (hn : 1 ≤ n) :
    (histFinset n k).card = Nat.choose (n + k - 1) k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · have hset : histFinset 1 k = {fun _ => k} := by
        ext f; simp only [mem_histFinset, Finset.mem_singleton, Fin.sum_univ_one]
        constructor
        · intro h; funext a; fin_cases a; exact h
        · intro h; subst h; rfl
      rw [hset, Finset.card_singleton]; simp
    · induction k with
      | zero =>
        have hset : histFinset (m + 2) 0 = {fun _ => 0} := by
          ext f; simp only [mem_histFinset, Finset.mem_singleton]
          constructor
          · intro h; funext a; exact Finset.sum_eq_zero_iff.mp h a (Finset.mem_univ a)
          · intro h; subst h; simp
        rw [hset, Finset.card_singleton]; simp
      | succ k ihk =>
        set S_all := histFinset (m + 2) (k + 1)
        set S_zero := S_all.filter fun f => f 0 = 0
        set S_pos := S_all.filter fun f => f 0 ≠ 0
        have hpart : S_all.card = S_zero.card + S_pos.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hzero_card : S_zero.card = Nat.choose (m + k + 1) (k + 1) := by
          have h1 : S_zero.card = (histFinset (m + 1) (k + 1)).card := by
            refine Finset.card_bij (fun f _ => fun i : Fin (m + 1) => f i.succ) ?_ ?_ ?_
            · intro f hf
              simp only [S_zero, S_all, Finset.mem_filter, mem_histFinset] at hf ⊢
              rw [Fin.sum_univ_succ, hf.2, zero_add] at hf; exact hf.1
            · intro f₁ hf₁ f₂ hf₂ heq
              simp only [S_zero, S_all, Finset.mem_filter, mem_histFinset] at hf₁ hf₂
              funext a; refine Fin.cases ?_ (fun i => congrFun heq i) a
              rw [hf₁.2, hf₂.2]
            · intro g hg
              rw [mem_histFinset] at hg
              refine ⟨Fin.cons 0 g, ?_, by funext i; simp⟩
              simp only [S_zero, S_all, Finset.mem_filter, mem_histFinset, Fin.cons_zero]
              rw [Fin.sum_univ_succ]; simp [hg]
          rw [h1, ih (k + 1) (by omega)]; congr 1; omega
        have hpos_card : S_pos.card = Nat.choose (m + 1 + k) k := by
          have h1 : S_pos.card = (histFinset (m + 2) k).card := by
            refine Finset.card_bij (fun f _ => Function.update f 0 (f 0 - 1)) ?_ ?_ ?_
            · intro f hf
              simp only [S_pos, S_all, Finset.mem_filter, mem_histFinset] at hf ⊢
              rw [Fin.sum_univ_succ] at hf ⊢
              simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
              omega
            · intro f₁ hf₁ f₂ hf₂ heq
              simp only [S_pos, S_all, Finset.mem_filter, mem_histFinset] at hf₁ hf₂
              funext a
              refine Fin.cases ?_ (fun i => ?_) a
              · have h0 := congrFun heq 0; simp only [Function.update_self] at h0; omega
              · have hi := congrFun heq i.succ
                simp only [Function.update_of_ne (Fin.succ_ne_zero _)] at hi; exact hi
            · intro g hg
              rw [mem_histFinset] at hg
              refine ⟨Function.update g 0 (g 0 + 1), ?_, ?_⟩
              · simp only [S_pos, S_all, Finset.mem_filter, mem_histFinset]
                refine ⟨?_, by simp⟩
                rw [Fin.sum_univ_succ] at hg ⊢
                simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
                omega
              · funext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [Fin.succ_ne_zero]
          rw [h1, ihk]; congr 1; omega
        rw [hpart, hzero_card, hpos_card,
            show m + 1 + k = m + k + 1 by omega,
            show m + 2 + (k + 1) - 1 = (m + k + 1) + 1 by omega,
            Nat.choose_succ_succ (m + k + 1) k, Nat.add_comm]

private lemma slipCounts_sum {S n : ℕ} (slips : Fin S → Fin n) :
    ∑ c : Fin n, slipCounts slips c = S := by
  unfold slipCounts
  have := Finset.card_eq_sum_card_fiberwise (f := slips) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa using this.symm

private lemma counting_row_bound (S n : ℕ) (hS : 3 ≤ S) (hn : 1 ≤ n) :
    SolvableRowL S n → Nat.factorial (S - 2) ≤ Nat.choose (n + S - 2) (S - 1) := by
  rintro ⟨proto, hproto⟩
  -- Compatible permutations fixing `π 0 = 0` and `π 1 = 1`
  let i0 : Fin S := ⟨0, by omega⟩
  let i1 : Fin S := ⟨1, by omega⟩
  let compat : Finset (Equiv.Perm (Fin S)) := Finset.univ.filter fun π => π i0 = i0 ∧ π i1 = i1
  have hcompat_card : compat.card = Nat.factorial (S - 2) := by
    let embFun : Equiv.Perm (Fin (S - 2)) → Equiv.Perm (Fin S) := fun σ =>
      { toFun := fun j => if h : j.val < 2 then j else ⟨(σ ⟨j.val - 2, by omega⟩).val + 2, by omega⟩
        invFun := fun j => if h : j.val < 2 then j else ⟨(σ.symm ⟨j.val - 2, by omega⟩).val + 2, by omega⟩
        left_inv := fun j => by
          by_cases h : j.val < 2
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            have h2 : ¬ ((σ ⟨j.val - 2, by omega⟩).val + 2 < 2) := by omega
            simp only [h2, ↓reduceDIte]
            have hfin : (⟨(σ ⟨j.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (S - 2)) = σ ⟨j.val - 2, by omega⟩ := by ext; simp
            ext; change (σ.symm _).val + 2 = j.val; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
        right_inv := fun j => by
          by_cases h : j.val < 2
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            have h2 : ¬ ((σ.symm ⟨j.val - 2, by omega⟩).val + 2 < 2) := by omega
            simp only [h2, ↓reduceDIte]
            have hfin : (⟨(σ.symm ⟨j.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (S - 2)) = σ.symm ⟨j.val - 2, by omega⟩ := by ext; simp
            ext; change (σ _).val + 2 = j.val; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
    have hemb_inj : Function.Injective embFun := fun σ₁ σ₂ heq => by
      ext j
      have := congrArg (fun e : Equiv.Perm (Fin S) => (e ⟨j.val + 2, by omega⟩).val) heq
      dsimp only [embFun, Equiv.coe_fn_mk] at this
      rw [dif_neg (by omega), dif_neg (by omega)] at this
      change (σ₁ ⟨j.val + 2 - 2, by omega⟩).val + 2 = (σ₂ ⟨j.val + 2 - 2, by omega⟩).val + 2 at this
      have heq1 : (⟨j.val + 2 - 2, by omega⟩ : Fin (S - 2)) = j := by ext; simp
      rw [heq1] at this; omega
    let emb : Equiv.Perm (Fin (S - 2)) ↪ Equiv.Perm (Fin S) := ⟨embFun, hemb_inj⟩
    have hrange : Finset.univ.map emb = compat := by
      ext π
      simp only [Finset.mem_map, Finset.mem_univ, true_and, compat, Finset.mem_filter]
      constructor
      · rintro ⟨σ, rfl⟩; exact ⟨by simp [emb, embFun, i0], by simp [emb, embFun, i1]⟩
      · rintro ⟨h0, h1⟩
        have hge2 : ∀ j : Fin (S - 2), 2 ≤ (π ⟨j.val + 2, by omega⟩).val := by
          intro j; by_contra hlt
          have hv : (π ⟨j.val + 2, by omega⟩) = i0 ∨ (π ⟨j.val + 2, by omega⟩) = i1 := by
            rcases (show (π ⟨j.val + 2, by omega⟩).val = 0 ∨ (π ⟨j.val + 2, by omega⟩).val = 1 by omega) with h | h
            · left; ext; exact h
            · right; ext; exact h
          rcases hv with h | h
          · have := π.injective (h.trans h0.symm); have := congrArg Fin.val this; simp [i0] at this
          · have := π.injective (h.trans h1.symm); have := congrArg Fin.val this; simp [i1] at this
        have hge2' : ∀ j : Fin (S - 2), 2 ≤ (π.symm ⟨j.val + 2, by omega⟩).val := by
          intro j; by_contra hlt
          have h0' : π.symm i0 = i0 := π.symm_apply_eq.mpr h0.symm
          have h1' : π.symm i1 = i1 := π.symm_apply_eq.mpr h1.symm
          rcases (show (π.symm ⟨j.val + 2, by omega⟩).val = 0 ∨ (π.symm ⟨j.val + 2, by omega⟩).val = 1 by omega) with h | h
          · have := π.symm.injective ((Fin.ext h).trans h0'.symm); have := congrArg Fin.val this; simp [i0] at this
          · have := π.symm.injective ((Fin.ext h).trans h1'.symm); have := congrArg Fin.val this; simp [i1] at this
        let σ : Equiv.Perm (Fin (S - 2)) :=
          { toFun := fun j => ⟨(π ⟨j.val + 2, by omega⟩).val - 2, by omega⟩
            invFun := fun j => ⟨(π.symm ⟨j.val + 2, by omega⟩).val - 2, by omega⟩
            left_inv := fun j => by
              ext; simp
              have hge := hge2 j
              have : (⟨(π ⟨j.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin S) = π ⟨j.val + 2, by omega⟩ := by ext; simp; omega
              rw [this, π.symm_apply_apply]; simp
            right_inv := fun j => by
              ext; simp
              have hge := hge2' j
              have : (⟨(π.symm ⟨j.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin S) = π.symm ⟨j.val + 2, by omega⟩ := by ext; simp; omega
              rw [this, π.apply_symm_apply]; simp }
        refine ⟨σ, ?_⟩
        ext j
        by_cases hj : j.val < 2
        · change (if h : j.val < 2 then j else _).val = (π j).val
          rw [dif_pos hj]
          rcases (show j = i0 ∨ j = i1 by rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h <;> [left; right] <;> ext <;> exact h) with rfl | rfl
          · exact congrArg Fin.val h0.symm
          · exact congrArg Fin.val h1.symm
        · change (if h : j.val < 2 then j else ⟨(σ ⟨j.val - 2, _⟩).val + 2, _⟩).val = (π j).val
          rw [dif_neg hj]; change (π ⟨j.val - 2 + 2, _⟩).val - 2 + 2 = (π j).val
          have : (⟨j.val - 2 + 2, by omega⟩ : Fin S) = j := by ext; simp; omega
          have hge := hge2 ⟨j.val - 2, by omega⟩
          rw [this] at hge ⊢; omega
    rw [← hrange, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  -- Map each `π ∈ compat` to the histogram of OTHER sages' slips (sum = `S - 1`)!
  let c0 : Fin n := proto i0 i0 none (some i1)
  let otherCnt (π : Equiv.Perm (Fin S)) : Fin n → ℕ :=
    fun c => (Finset.univ.filter fun j : Fin S => j ≠ i0 ∧ proto j (π j) (leftNeighborRow π j) (rightNeighborRow π j) = c).card
  have hcnt_rel : ∀ π ∈ compat, ∀ c : Fin n,
      slipCounts (fun j => proto j (π j) (leftNeighborRow π j) (rightNeighborRow π j)) c =
        otherCnt π c + if c0 = c then 1 else 0 := by
    intro π hπ c
    simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hL0 : leftNeighborRow π i0 = none := by unfold leftNeighborRow; simp [i0]
    have hR0 : rightNeighborRow π i0 = some i1 := by
      unfold rightNeighborRow; rw [dif_pos (by simp [i0]; omega)]; congr 1; exact hπ.2
    have hv0 : proto i0 (π i0) (leftNeighborRow π i0) (rightNeighborRow π i0) = c0 := by
      rw [hπ.1, hL0, hR0]
    unfold slipCounts; dsimp only [otherCnt]
    have hsplit : (Finset.univ.filter fun j : Fin S => proto j (π j) (leftNeighborRow π j) (rightNeighborRow π j) = c) =
        (Finset.univ.filter fun j : Fin S => j ≠ i0 ∧ proto j (π j) (leftNeighborRow π j) (rightNeighborRow π j) = c) ∪
        (if c0 = c then {i0} else ∅) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hj : j = i0
      · subst hj; rw [hv0]; split_ifs with hc <;> simp [hc]
      · split_ifs <;> simp [hj]
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1
      split_ifs at hj2 with hc
      · rw [Finset.mem_singleton] at hj2; exact hj1.2.1 hj2
      · simp at hj2
  have hsum_other : ∀ π ∈ compat, ∑ c : Fin n, otherCnt π c = S - 1 := by
    intro π hπ
    have htot := slipCounts_sum (fun j => proto j (π j) (leftNeighborRow π j) (rightNeighborRow π j))
    have h1 : (∑ c : Fin n, slipCounts (fun j => proto j (π j) (leftNeighborRow π j) (rightNeighborRow π j)) c) =
        (∑ c : Fin n, otherCnt π c) + 1 := by
      rw [Finset.sum_congr rfl fun c _ => hcnt_rel π hπ c, Finset.sum_add_distrib]
      simp
    omega
  have hinj : Set.InjOn otherCnt compat := by
    intro π₁ hπ₁ π₂ hπ₂ heq
    have hcnt_eq : slipCounts (fun j => proto j (π₁ j) (leftNeighborRow π₁ j) (rightNeighborRow π₁ j)) =
        slipCounts (fun j => proto j (π₂ j) (leftNeighborRow π₂ j) (rightNeighborRow π₂ j)) := by
      funext c; rw [hcnt_rel π₁ hπ₁ c, hcnt_rel π₂ hπ₂ c, heq]
    simp only [Finset.mem_coe, compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
    refine hproto π₁ π₂ hcnt_eq i0 (hπ₁.1.trans hπ₂.1.symm) ?_ ?_
    · unfold leftNeighborRow; simp [i0]
    · unfold rightNeighborRow; rw [dif_pos (by simp [i0]; omega), dif_pos (by simp [i0]; omega)]
      congr 1; exact hπ₁.2.trans hπ₂.2.symm
  have hsub : compat.image otherCnt ⊆ histFinset n (S - 1) := by
    intro f hf
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hf
    exact mem_histFinset.mpr (hsum_other π hπ)
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hcompat_card, card_histograms n (S - 1) hn] at hcard_le
  rwa [show n + (S - 1) - 1 = n + S - 2 by omega] at hcard_le

private lemma counting_circ_bound (S n : ℕ) (hS : 3 ≤ S) (hn : 1 ≤ n) :
    SolvableCircL S n → Nat.factorial (S - 3) ≤ Nat.choose (n + S - 2) (S - 1) := by
  rintro ⟨proto, hproto⟩
  let i0 : Fin S := ⟨0, by omega⟩
  let i1 : Fin S := ⟨1, by omega⟩
  let i2 : Fin S := ⟨S - 1, by omega⟩
  let compat : Finset (Equiv.Perm (Fin S)) :=
    Finset.univ.filter fun π => π i0 = i0 ∧ π i1 = i1 ∧ π i2 = i2
  -- Bijection between `Equiv.Perm (Fin (S - 3))` and `compat` via seats `2, ..., S - 2`!
  have hcompat_card : compat.card = Nat.factorial (S - 3) := by
    let embFun : Equiv.Perm (Fin (S - 3)) → Equiv.Perm (Fin S) := fun σ =>
      { toFun := fun j => if h : j.val < 2 ∨ j.val = S - 1 then j else ⟨(σ ⟨j.val - 2, by omega⟩).val + 2, by omega⟩
        invFun := fun j => if h : j.val < 2 ∨ j.val = S - 1 then j else ⟨(σ.symm ⟨j.val - 2, by omega⟩).val + 2, by omega⟩
        left_inv := fun j => by
          by_cases h : j.val < 2 ∨ j.val = S - 1
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            have h2 : ¬ ((σ ⟨j.val - 2, by omega⟩).val + 2 < 2 ∨ (σ ⟨j.val - 2, by omega⟩).val + 2 = S - 1) := by omega
            simp only [h2, ↓reduceDIte]
            have hfin : (⟨(σ ⟨j.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (S - 3)) = σ ⟨j.val - 2, by omega⟩ := by ext; simp
            ext; change (σ.symm _).val + 2 = j.val; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
        right_inv := fun j => by
          by_cases h : j.val < 2 ∨ j.val = S - 1
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            have h2 : ¬ ((σ.symm ⟨j.val - 2, by omega⟩).val + 2 < 2 ∨ (σ.symm ⟨j.val - 2, by omega⟩).val + 2 = S - 1) := by omega
            simp only [h2, ↓reduceDIte]
            have hfin : (⟨(σ.symm ⟨j.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (S - 3)) = σ.symm ⟨j.val - 2, by omega⟩ := by ext; simp
            ext; change (σ _).val + 2 = j.val; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
    have hemb_inj : Function.Injective embFun := fun σ₁ σ₂ heq => by
      ext j
      have := congrArg (fun e : Equiv.Perm (Fin S) => (e ⟨j.val + 2, by omega⟩).val) heq
      dsimp only [embFun, Equiv.coe_fn_mk] at this
      rw [dif_neg (by omega), dif_neg (by omega)] at this
      change (σ₁ ⟨j.val + 2 - 2, by omega⟩).val + 2 = (σ₂ ⟨j.val + 2 - 2, by omega⟩).val + 2 at this
      have heq1 : (⟨j.val + 2 - 2, by omega⟩ : Fin (S - 3)) = j := by ext; simp
      rw [heq1] at this; omega
    let emb : Equiv.Perm (Fin (S - 3)) ↪ Equiv.Perm (Fin S) := ⟨embFun, hemb_inj⟩
    have hrange : Finset.univ.map emb = compat := by
      ext π
      simp only [Finset.mem_map, Finset.mem_univ, true_and, compat, Finset.mem_filter]
      constructor
      · rintro ⟨σ, rfl⟩
        exact ⟨by simp [emb, embFun, i0], by simp [emb, embFun, i1], by simp [emb, embFun, i2]⟩
      · rintro ⟨h0, h1, h2⟩
        have hmid : ∀ j : Fin (S - 3), 2 ≤ (π ⟨j.val + 2, by omega⟩).val ∧ (π ⟨j.val + 2, by omega⟩).val < S - 1 := by
          intro j; by_contra hbad
          have hcase : (π ⟨j.val + 2, by omega⟩).val = 0 ∨ (π ⟨j.val + 2, by omega⟩).val = 1 ∨ (π ⟨j.val + 2, by omega⟩).val = S - 1 := by omega
          rcases hcase with h | h | h
          · have := congrArg Fin.val (π.injective ((Fin.ext h).trans h0.symm)); simp [i0] at this
          · have := congrArg Fin.val (π.injective ((Fin.ext h).trans h1.symm)); simp [i1] at this
          · have := congrArg Fin.val (π.injective ((Fin.ext h).trans h2.symm)); simp [i2] at this; omega
        have hmid' : ∀ j : Fin (S - 3), 2 ≤ (π.symm ⟨j.val + 2, by omega⟩).val ∧ (π.symm ⟨j.val + 2, by omega⟩).val < S - 1 := by
          intro j; by_contra hbad
          have h0' : π.symm i0 = i0 := π.symm_apply_eq.mpr h0.symm
          have h1' : π.symm i1 = i1 := π.symm_apply_eq.mpr h1.symm
          have h2' : π.symm i2 = i2 := π.symm_apply_eq.mpr h2.symm
          have hcase : (π.symm ⟨j.val + 2, by omega⟩).val = 0 ∨ (π.symm ⟨j.val + 2, by omega⟩).val = 1 ∨ (π.symm ⟨j.val + 2, by omega⟩).val = S - 1 := by omega
          rcases hcase with h | h | h
          · have := congrArg Fin.val (π.symm.injective ((Fin.ext h).trans h0'.symm)); simp [i0] at this
          · have := congrArg Fin.val (π.symm.injective ((Fin.ext h).trans h1'.symm)); simp [i1] at this
          · have := congrArg Fin.val (π.symm.injective ((Fin.ext h).trans h2'.symm)); simp [i2] at this; omega
        let σ : Equiv.Perm (Fin (S - 3)) :=
          { toFun := fun j => ⟨(π ⟨j.val + 2, by omega⟩).val - 2, by have := hmid j; omega⟩
            invFun := fun j => ⟨(π.symm ⟨j.val + 2, by omega⟩).val - 2, by have := hmid' j; omega⟩
            left_inv := fun j => by
              ext; simp
              have hge := (hmid j).1
              have : (⟨(π ⟨j.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin S) = π ⟨j.val + 2, by omega⟩ := by ext; simp; omega
              rw [this, π.symm_apply_apply]; simp
            right_inv := fun j => by
              ext; simp
              have hge := (hmid' j).1
              have : (⟨(π.symm ⟨j.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin S) = π.symm ⟨j.val + 2, by omega⟩ := by ext; simp; omega
              rw [this, π.apply_symm_apply]; simp }
        refine ⟨σ, ?_⟩
        ext j
        by_cases hj : j.val < 2 ∨ j.val = S - 1
        · change (if h : j.val < 2 ∨ j.val = S - 1 then j else _).val = (π j).val
          rw [dif_pos hj]
          rcases (show j = i0 ∨ j = i1 ∨ j = i2 by
            rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = S - 1 by omega) with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))) with rfl | rfl | rfl
          · exact congrArg Fin.val h0.symm
          · exact congrArg Fin.val h1.symm
          · exact congrArg Fin.val h2.symm
        · change (if h : j.val < 2 ∨ j.val = S - 1 then j else ⟨(σ ⟨j.val - 2, _⟩).val + 2, _⟩).val = (π j).val
          rw [dif_neg hj]; change (π ⟨j.val - 2 + 2, _⟩).val - 2 + 2 = (π j).val
          have : (⟨j.val - 2 + 2, by omega⟩ : Fin S) = j := by ext; simp; omega
          have hge := (hmid ⟨j.val - 2, by omega⟩).1
          rw [this] at hge ⊢; omega
    rw [← hrange, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  let c0 : Fin n := proto i0 i0 i2 i1
  let otherCnt (π : Equiv.Perm (Fin S)) : Fin n → ℕ :=
    fun c => (Finset.univ.filter fun j : Fin S => j ≠ i0 ∧ proto j (π j) (leftNeighborCirc π j) (rightNeighborCirc π j) = c).card
  have hLR0 : ∀ π ∈ compat, leftNeighborCirc π i0 = i2 ∧ rightNeighborCirc π i0 = i1 := by
    intro π hπ
    simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    constructor
    · unfold leftNeighborCirc
      have : (⟨(i0.val + S - 1) % S, Nat.mod_lt _ (Fin.pos i0)⟩ : Fin S) = i2 := by
        ext; simp [i0, i2, Nat.mod_eq_of_lt (by omega : S - 1 < S)]
      rw [this, hπ.2.2]
    · unfold rightNeighborCirc
      have : (⟨(i0.val + 1) % S, Nat.mod_lt _ (Fin.pos i0)⟩ : Fin S) = i1 := by
        ext; simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < S)]
      rw [this, hπ.2.1]
  have hcnt_rel : ∀ π ∈ compat, ∀ c : Fin n,
      slipCounts (fun j => proto j (π j) (leftNeighborCirc π j) (rightNeighborCirc π j)) c =
        otherCnt π c + if c0 = c then 1 else 0 := by
    intro π hπ c
    have hlr := hLR0 π hπ
    simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hv0 : proto i0 (π i0) (leftNeighborCirc π i0) (rightNeighborCirc π i0) = c0 := by
      rw [hπ.1, hlr.1, hlr.2]
    unfold slipCounts; dsimp only [otherCnt]
    have hsplit : (Finset.univ.filter fun j : Fin S => proto j (π j) (leftNeighborCirc π j) (rightNeighborCirc π j) = c) =
        (Finset.univ.filter fun j : Fin S => j ≠ i0 ∧ proto j (π j) (leftNeighborCirc π j) (rightNeighborCirc π j) = c) ∪
        (if c0 = c then {i0} else ∅) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hj : j = i0
      · subst hj; rw [hv0]; split_ifs with hc <;> simp [hc]
      · split_ifs <;> simp [hj]
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1
      split_ifs at hj2 with hc
      · rw [Finset.mem_singleton] at hj2; exact hj1.2.1 hj2
      · simp at hj2
  have hsum_other : ∀ π ∈ compat, ∑ c : Fin n, otherCnt π c = S - 1 := by
    intro π hπ
    have htot := slipCounts_sum (fun j => proto j (π j) (leftNeighborCirc π j) (rightNeighborCirc π j))
    have h1 : (∑ c : Fin n, slipCounts (fun j => proto j (π j) (leftNeighborCirc π j) (rightNeighborCirc π j)) c) =
        (∑ c : Fin n, otherCnt π c) + 1 := by
      rw [Finset.sum_congr rfl fun c _ => hcnt_rel π hπ c, Finset.sum_add_distrib]; simp
    omega
  have hinj : Set.InjOn otherCnt compat := by
    intro π₁ hπ₁ π₂ hπ₂ heq
    have hcnt_eq : slipCounts (fun j => proto j (π₁ j) (leftNeighborCirc π₁ j) (rightNeighborCirc π₁ j)) =
        slipCounts (fun j => proto j (π₂ j) (leftNeighborCirc π₂ j) (rightNeighborCirc π₂ j)) := by
      funext c; rw [hcnt_rel π₁ hπ₁ c, hcnt_rel π₂ hπ₂ c, heq]
    have hlr1 := hLR0 π₁ hπ₁; have hlr2 := hLR0 π₂ hπ₂
    simp only [Finset.mem_coe, compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
    exact hproto π₁ π₂ hcnt_eq i0 (hπ₁.1.trans hπ₂.1.symm) (hlr1.1.trans hlr2.1.symm) (hlr1.2.trans hlr2.2.symm)
  have hsub : compat.image otherCnt ⊆ histFinset n (S - 1) := by
    intro f hf
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hf
    exact mem_histFinset.mpr (hsum_other π hπ)
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hcompat_card, card_histograms n (S - 1) hn] at hcard_le
  rwa [show n + (S - 1) - 1 = n + S - 2 by omega] at hcard_le

/-! ### Part 3: General Pair-Encoding Construction (Theorem 2) -/

private lemma pairs_construction (S : ℕ) (hS : 3 ≤ S) :
    SolvableRowE S (Nat.choose S 2) ∧ SolvableCircE S (Nat.choose S 2) := by
  have hpos : 0 < Nat.choose S 2 := Nat.choose_pos (by omega)
  let Pairs := Finset.powersetCard 2 (Finset.univ : Finset (Fin S))
  have hcard : Fintype.card Pairs = Nat.choose S 2 := by
    simp [Pairs]
  let e : Pairs ≃ Fin (Nat.choose S 2) := Fintype.equivFinOfCardEq hcard
  let pairSym (a b : Fin S) : Fin (Nat.choose S 2) :=
    if h : a ≠ b then e ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair h⟩⟩
    else ⟨0, hpos⟩
  have hpair_eq : ∀ a b c d : Fin S, a ≠ b → c ≠ d →
      (pairSym a b = pairSym c d ↔ ({a, b} : Finset (Fin S)) = {c, d}) := by
    intro a b c d hab hcd
    dsimp only [pairSym]
    rw [dif_pos hab, dif_pos hcd, Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
  constructor
  · -- Row protocol: everyone writes `{self, right}`, rightmost writes `{self, left}`!
    let proto : Fin S → Option (Fin S) → Option (Fin S) → Fin (Nat.choose S 2) :=
      fun x L R => match R with
        | some r => pairSym x r
        | none => match L with
          | some l => pairSym x l
          | none => ⟨0, hpos⟩
    refine ⟨proto, fun π₁ π₂ hcnt _ _ _ => ?_⟩
    -- Compute the slip written at seat `i` in a row `π`:
    have hslip : ∀ (π : Equiv.Perm (Fin S)) (i : Fin S),
        proto (π i) (leftNeighborRow π i) (rightNeighborRow π i) =
          if h : i.val + 1 < S then pairSym (π i) (π ⟨i.val + 1, h⟩)
          else pairSym (π i) (π ⟨S - 2, by omega⟩) := by
      intro π i
      by_cases h : i.val + 1 < S
      · rw [dif_pos h]; unfold rightNeighborRow; rw [dif_pos h]
      · rw [dif_neg h]; unfold rightNeighborRow leftNeighborRow
        rw [dif_neg h, dif_pos (by omega)]
        dsimp only [proto]; congr 2; ext; simp; omega
    -- Compute `slipCounts` for `π`: the pair `{π (S-2), π (S-1)}` has count `2`, every other adjacent pair `{π j, π (j+1)}` (`j < S-2`) has count `1`!
    have hadj_ne : ∀ (π : Equiv.Perm (Fin S)) (j : ℕ) (hj : j + 1 < S),
        π ⟨j, by omega⟩ ≠ π ⟨j + 1, hj⟩ := by
      intro π j hj h; have := congrArg Fin.val (π.injective h); simp at this
    have hadj_uniq : ∀ (π : Equiv.Perm (Fin S)) (j₁ j₂ : ℕ) (h1 : j₁ + 1 < S) (h2 : j₂ + 1 < S),
        ({π ⟨j₁, by omega⟩, π ⟨j₁ + 1, h1⟩} : Finset (Fin S)) = {π ⟨j₂, by omega⟩, π ⟨j₂ + 1, h2⟩} →
        j₁ = j₂ := by
      intro π j₁ j₂ h1 h2 heq
      have hm1 : π ⟨j₁, by omega⟩ ∈ ({π ⟨j₂, by omega⟩, π ⟨j₂ + 1, h2⟩} : Finset (Fin S)) := by
        rw [← heq]; simp
      have hm2 : π ⟨j₁ + 1, h1⟩ ∈ ({π ⟨j₂, by omega⟩, π ⟨j₂ + 1, h2⟩} : Finset (Fin S)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h | h <;> rcases hm2 with h' | h'
      · exact congrArg Fin.val (π.injective h)
      · exact congrArg Fin.val (π.injective h)
      · have a := congrArg Fin.val (π.injective h); have b := congrArg Fin.val (π.injective h'); simp at a b; omega
      · have a := congrArg Fin.val (π.injective h); have b := congrArg Fin.val (π.injective h'); simp at a b; omega
    have hcnt_val : ∀ (π : Equiv.Perm (Fin S)) (j : ℕ) (hj : j + 1 < S),
        slipCounts (fun i => proto (π i) (leftNeighborRow π i) (rightNeighborRow π i))
          (pairSym (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩)) = if j = S - 2 then 2 else 1 := by
      intro π j hj
      unfold slipCounts
      by_cases hjlast : j = S - 2
      · rw [if_pos hjlast]
        have hset : (Finset.univ.filter fun i : Fin S =>
            proto (π i) (leftNeighborRow π i) (rightNeighborRow π i) = pairSym (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩)) =
            {⟨S - 2, by omega⟩, ⟨S - 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rw [hslip π i]
          by_cases hi : i.val + 1 < S
          · rw [dif_pos hi, hpair_eq _ _ _ _ (hadj_ne π i.val hi) (hadj_ne π j hj)]
            constructor
            · intro h; left; ext; exact (hadj_uniq π i.val j hi hj h).trans hjlast
            · rintro (rfl | rfl)
              · subst hjlast; rfl
              · simp at hi; omega
          · rw [dif_neg hi, hpair_eq _ _ _ _ (by intro h; have := congrArg Fin.val (π.injective h); simp at this; omega) (hadj_ne π j hj)]
            have hi_eq : i = ⟨S - 1, by omega⟩ := by ext; simp; omega
            simp only [hi_eq, or_true, iff_true]
            subst hjlast
            have hS1 : (⟨S - 2 + 1, hj⟩ : Fin S) = ⟨S - 1, by omega⟩ := by ext; simp; omega
            rw [hS1]; ext z; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      · rw [if_neg hjlast]
        have hset : (Finset.univ.filter fun i : Fin S =>
            proto (π i) (leftNeighborRow π i) (rightNeighborRow π i) = pairSym (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩)) =
            {⟨j, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hslip π i]
          by_cases hi : i.val + 1 < S
          · rw [dif_pos hi, hpair_eq _ _ _ _ (hadj_ne π i.val hi) (hadj_ne π j hj)]
            constructor
            · intro h; ext; exact hadj_uniq π i.val j hi hj h
            · rintro rfl; rfl
          · rw [dif_neg hi, hpair_eq _ _ _ _ (by intro h; have := congrArg Fin.val (π.injective h); simp at this; omega) (hadj_ne π j hj)]
            have hi_eq : i = ⟨S - 1, by omega⟩ := by ext; simp; omega
            simp only [hi_eq]
            constructor
            · intro h
              have hS1 : (⟨S - 2 + 1, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ := by ext; simp; omega
              have h' : ({π ⟨S - 2, by omega⟩, π ⟨S - 2 + 1, by omega⟩} : Finset (Fin S)) = {π ⟨j, by omega⟩, π ⟨j + 1, hj⟩} := by
                rw [hS1, ← h]; ext z; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
              exact absurd (hadj_uniq π (S - 2) j (by omega) hj h').symm hjlast
            · intro h; have := congrArg Fin.val h; simp at this; omega
        rw [hset, Finset.card_singleton]
    have hcnt_pos_iff : ∀ (π : Equiv.Perm (Fin S)) (a b : Fin S) (hab : a ≠ b),
        0 < slipCounts (fun i => proto (π i) (leftNeighborRow π i) (rightNeighborRow π i)) (pairSym a b) ↔
        ∃ j : ℕ, ∃ hj : j + 1 < S, ({a, b} : Finset (Fin S)) = {π ⟨j, by omega⟩, π ⟨j + 1, hj⟩} := by
      intro π a b hab
      constructor
      · intro hpos'
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hslip π i] at hi
        by_cases hlt : i.val + 1 < S
        · rw [dif_pos hlt, hpair_eq _ _ _ _ (hadj_ne π i.val hlt) hab] at hi
          exact ⟨i.val, hlt, hi.symm⟩
        · rw [dif_neg hlt, hpair_eq _ _ _ _ (by intro h; have := congrArg Fin.val (π.injective h); simp at this; omega) hab] at hi
          have hi_eq : i = ⟨S - 1, by omega⟩ := by ext; simp; omega
          simp only [hi_eq] at hi
          refine ⟨S - 2, by omega, ?_⟩
          have hS1 : (⟨S - 2 + 1, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ := by ext; simp; omega
          rw [hS1, ← hi]; ext z; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rintro ⟨j, hj, heq⟩
        have hs : pairSym a b = pairSym (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩) :=
          (hpair_eq a b _ _ hab (hadj_ne π j hj)).mpr heq
        rw [hs, hcnt_val π j hj]; split_ifs <;> omega
    -- Equal counts ⇒ same edge set AND same last edge `{π (S-2), π (S-1)}`!
    have hlast_pair : ({π₁ ⟨S - 2, by omega⟩, π₁ ⟨S - 1, by omega⟩} : Finset (Fin S)) =
        {π₂ ⟨S - 2, by omega⟩, π₂ ⟨S - 1, by omega⟩} := by
      have hS1 : (⟨S - 2 + 1, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ := by ext; simp; omega
      have hne1 : π₁ ⟨S - 2, by omega⟩ ≠ π₁ ⟨S - 1, by omega⟩ := by
        rw [← hS1]; exact hadj_ne π₁ (S - 2) (by omega)
      have hc2 : slipCounts (fun i => proto (π₂ i) (leftNeighborRow π₂ i) (rightNeighborRow π₂ i))
          (pairSym (π₁ ⟨S - 2, by omega⟩) (π₁ ⟨S - 1, by omega⟩)) = 2 := by
        rw [← hcnt, ← hS1, hcnt_val π₁ (S - 2) (by omega), if_pos rfl]
      obtain ⟨j, hj, heq⟩ := (hcnt_pos_iff π₂ _ _ hne1).mp (by omega)
      have hs := (hpair_eq _ _ _ _ hne1 (hadj_ne π₂ j hj)).mpr heq
      rw [hs, hcnt_val π₂ j hj] at hc2
      have hj2 : j = S - 2 := by split_ifs at hc2 with h <;> [exact h; omega]
      subst hj2; simpa [hS1] using heq
    -- Identify `π₁ (S - 1) = π₂ (S - 1)` because `π₁ (S - 2)` has another neighbor `π₁ (S - 3)`!
    have hlast_eq : π₁ ⟨S - 1, by omega⟩ = π₂ ⟨S - 1, by omega⟩ := by
      have hmem : π₁ ⟨S - 1, by omega⟩ ∈ ({π₂ ⟨S - 2, by omega⟩, π₂ ⟨S - 1, by omega⟩} : Finset (Fin S)) := by
        rw [← hlast_pair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hbad | hok
      · exfalso
        -- `π₂ (S - 2)` is adjacent to `π₂ (S - 3)` in `π₂`, so `{π₁ (S - 1), π₂ (S - 3)}` is an edge of `π₁`!
        have hS2 : (⟨S - 3 + 1, by omega⟩ : Fin S) = ⟨S - 2, by omega⟩ := by ext; simp; omega
        have hne2 : π₂ ⟨S - 3, by omega⟩ ≠ π₂ ⟨S - 2, by omega⟩ := by rw [← hS2]; exact hadj_ne π₂ (S - 3) (by omega)
        have hpos1 : 0 < slipCounts (fun i => proto (π₁ i) (leftNeighborRow π₁ i) (rightNeighborRow π₁ i))
            (pairSym (π₂ ⟨S - 3, by omega⟩) (π₂ ⟨S - 2, by omega⟩)) := by
          rw [hcnt, ← hS2, hcnt_val π₂ (S - 3) (by omega)]; split_ifs <;> omega
        obtain ⟨j, hj, heq⟩ := (hcnt_pos_iff π₁ _ _ hne2).mp hpos1
        rw [← hbad] at heq
        have hm1 : π₁ ⟨S - 1, by omega⟩ ∈ ({π₁ ⟨j, by omega⟩, π₁ ⟨j + 1, hj⟩} : Finset (Fin S)) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        rcases hm1 with h | h
        · have := congrArg Fin.val (π₁.injective h); simp at this; omega
        · have hj2 : j = S - 2 := by have := congrArg Fin.val (π₁.injective h); simp at this; omega
          subst hj2
          have hmem' : π₂ ⟨S - 3, by omega⟩ ∈ ({π₁ ⟨S - 2, by omega⟩, π₁ ⟨S - 1, by omega⟩} : Finset (Fin S)) := by
            have hS1 : (⟨S - 2 + 1, hj⟩ : Fin S) = ⟨S - 1, by omega⟩ := by ext; simp; omega
            rw [hS1] at heq; rw [← heq]; simp
          rw [hlast_pair] at hmem'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
          rcases hmem' with h' | h'
          · have := congrArg Fin.val (π₂.injective h'); simp at this; omega
          · have := congrArg Fin.val (π₂.injective h'); simp at this; omega
      · exact hok
    have hpen_eq : π₁ ⟨S - 2, by omega⟩ = π₂ ⟨S - 2, by omega⟩ := by
      have hmem : π₁ ⟨S - 2, by omega⟩ ∈ ({π₂ ⟨S - 2, by omega⟩, π₂ ⟨S - 1, by omega⟩} : Finset (Fin S)) := by
        rw [← hlast_pair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hok | hbad
      · exact hok
      · rw [← hlast_eq] at hbad; exact absurd (π₁.injective hbad) (by intro h; have := congrArg Fin.val h; simp at this; omega)
    -- Clean strong induction on `d` (`0 ≤ d < S`): `π₁ (S - 1 - d) = π₂ (S - 1 - d)`!
    have hback' : ∀ d : ℕ, d < S → π₁ ⟨S - 1 - d, by omega⟩ = π₂ ⟨S - 1 - d, by omega⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hd
        rcases d with _ | d1
        · exact hlast_eq
        · rcases d1 with _ | d2
          · exact hpen_eq
          · set idx := S - 1 - (d2 + 2)
            have hcur : π₁ ⟨idx + 1, by omega⟩ = π₂ ⟨idx + 1, by omega⟩ := by
              simpa [idx, show S - 1 - (d2 + 1) = idx + 1 by omega] using ih (d2 + 1) (by omega) (by omega)
            have hnxt : π₁ ⟨idx + 2, by omega⟩ = π₂ ⟨idx + 2, by omega⟩ := by
              simpa [idx, show S - 1 - d2 = idx + 2 by omega] using ih d2 (by omega) (by omega)
            have hpos2 : 0 < slipCounts (fun i => proto (π₂ i) (leftNeighborRow π₂ i) (rightNeighborRow π₂ i))
                (pairSym (π₁ ⟨idx, by omega⟩) (π₁ ⟨idx + 1, by omega⟩)) := by
              rw [← hcnt, hcnt_val π₁ idx (by omega)]; split_ifs <;> omega
            obtain ⟨j, hj, heq⟩ := (hcnt_pos_iff π₂ _ _ (hadj_ne π₁ idx (by omega))).mp hpos2
            rw [hcur] at heq
            have hm : π₂ ⟨idx + 1, by omega⟩ ∈ ({π₂ ⟨j, by omega⟩, π₂ ⟨j + 1, hj⟩} : Finset (Fin S)) := by
              rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · have hj_eq : j = idx + 1 := (congrArg Fin.val (π₂.injective h)).symm
              subst hj_eq
              have hm1 : π₁ ⟨idx, by omega⟩ ∈ ({π₂ ⟨idx + 1, by omega⟩, π₂ ⟨idx + 2, by omega⟩} : Finset (Fin S)) := by
                rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
              rcases hm1 with h' | h'
              · rw [← hcur] at h'; have := congrArg Fin.val (π₁.injective h'); simp at this
              · rw [← hnxt] at h'; have := congrArg Fin.val (π₁.injective h'); simp at this
            · have hj_eq : j = idx := by have := congrArg Fin.val (π₂.injective h); simp at this; omega
              subst hj_eq
              have hm1 : π₁ ⟨idx, by omega⟩ ∈ ({π₂ ⟨idx, by omega⟩, π₂ ⟨idx + 1, by omega⟩} : Finset (Fin S)) := by
                rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
              rcases hm1 with hok | hbad
              · exact hok
              · rw [← hcur] at hbad; have := congrArg Fin.val (π₁.injective hbad); simp at this
    ext i
    have h := hback' (S - 1 - i.val) (by omega)
    have hfin : (⟨S - 1 - (S - 1 - i.val), by omega⟩ : Fin S) = i := by ext; simp; omega
    rw [hfin] at h; exact congrArg Fin.val h
  · -- Circle protocol: everyone writes `{self, rightNeighborCirc}`!
    let proto : Fin S → Fin S → Fin S → Fin (Nat.choose S 2) := fun x _ R => pairSym x R
    refine ⟨proto, fun π₁ π₂ hcnt x hL hR => ?_⟩
    have hadj_ne : ∀ (π : Equiv.Perm (Fin S)) (i : Fin S), π i ≠ rightNeighborCirc π i := by
      intro π i h
      have hv : i.val = (i.val + 1) % S := congrArg Fin.val (π.injective h)
      by_cases hlast : i.val + 1 < S
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · rw [show i.val + 1 = S by omega, Nat.mod_self] at hv; omega
    have hcnt_pos_iff : ∀ (π : Equiv.Perm (Fin S)) (a b : Fin S) (hab : a ≠ b),
        0 < slipCounts (fun i => proto (π i) (leftNeighborCirc π i) (rightNeighborCirc π i)) (pairSym a b) ↔
        ∃ i : Fin S, ({a, b} : Finset (Fin S)) = {π i, rightNeighborCirc π i} := by
      intro π a b hab
      constructor
      · intro hp
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, ((hpair_eq _ _ _ _ (hadj_ne π i) hab).mp hi).symm⟩
      · rintro ⟨i, heq⟩
        apply Finset.card_pos.mpr
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact (hpair_eq _ _ _ _ (hadj_ne π i) hab).mpr heq.symm
    set i1 := π₁.symm x
    set i2 := π₂.symm x
    have hi1x : π₁ i1 = x := π₁.apply_symm_apply x
    have hi2x : π₂ i2 = x := π₂.apply_symm_apply x
    -- Induction on `t : ℕ`: `π₂ ((i2 + t) % S) = π₁ ((i1 + t) % S)`!
    have hstep : ∀ t : ℕ,
        π₂ ⟨(i2.val + t) % S, Nat.mod_lt _ (by omega)⟩ = π₁ ⟨(i1.val + t) % S, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        rcases t with _ | t1
        · simp [Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt, hi1x, hi2x]
        · rcases t1 with _ | t2
          · exact (hR.symm.trans rfl)
          · -- `t = t2 + 2`: vertex `v = π₁ (i1 + t2 + 1) = π₂ (i2 + t2 + 1)` has known left neighbor `u = π₁ (i1 + t2) = π₂ (i2 + t2)`
            set j1 : Fin S := ⟨(i1.val + (t2 + 1)) % S, Nat.mod_lt _ (by omega)⟩
            set j2 : Fin S := ⟨(i2.val + (t2 + 1)) % S, Nat.mod_lt _ (by omega)⟩
            have hv : π₂ j2 = π₁ j1 := ih (t2 + 1) (by omega)
            have hu : π₂ ⟨(i2.val + t2) % S, Nat.mod_lt _ (by omega)⟩ = π₁ ⟨(i1.val + t2) % S, Nat.mod_lt _ (by omega)⟩ :=
              ih t2 (by omega)
            have hnext1 : rightNeighborCirc π₁ j1 = π₁ ⟨(i1.val + (t2 + 2)) % S, Nat.mod_lt _ (by omega)⟩ := by
              unfold rightNeighborCirc; congr 1; ext; change ((i1.val + (t2 + 1)) % S + 1) % S = _; rw [Nat.mod_add_mod, Nat.add_assoc]
            have hnext2 : rightNeighborCirc π₂ j2 = π₂ ⟨(i2.val + (t2 + 2)) % S, Nat.mod_lt _ (by omega)⟩ := by
              unfold rightNeighborCirc; congr 1; ext; change ((i2.val + (t2 + 1)) % S + 1) % S = _; rw [Nat.mod_add_mod, Nat.add_assoc]
            -- `{π₁ j1, rightNeighborCirc π₁ j1}` is an edge of `π₁`, hence also an edge `{π₂ k, rightNeighborCirc π₂ k}` of `π₂`!
            have hpos2 : 0 < slipCounts (fun i => proto (π₂ i) (leftNeighborCirc π₂ i) (rightNeighborCirc π₂ i))
                (pairSym (π₁ j1) (rightNeighborCirc π₁ j1)) := by
              rw [← hcnt]
              exact (hcnt_pos_iff π₁ _ _ (hadj_ne π₁ j1)).mpr ⟨j1, rfl⟩
            obtain ⟨k, heq⟩ := (hcnt_pos_iff π₂ _ _ (hadj_ne π₁ j1)).mp hpos2
            rw [← hv] at heq
            have hmk : π₂ j2 ∈ ({π₂ k, rightNeighborCirc π₂ k} : Finset (Fin S)) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmk
            rcases hmk with hk1 | hk2
            · -- `k = j2`, so `{π₂ j2, rightNeighborCirc π₁ j1} = {π₂ j2, rightNeighborCirc π₂ j2}`!
              have hkj : k = j2 := (π₂.injective hk1).symm
              subst hkj
              have hm : rightNeighborCirc π₁ j1 ∈ ({π₂ j2, rightNeighborCirc π₂ j2} : Finset (Fin S)) := by
                rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hbad | hok
              · rw [hv] at hbad; exact absurd hbad.symm (hadj_ne π₁ j1)
              · rw [← hnext2, ← hnext1]; exact hok.symm
            · -- `rightNeighborCirc π₂ k = π₂ j2`, so `k = (i2 + t2) % S`, contradicting `rightNeighborCirc π₁ j1 ≠ π₁ (i1 + t2)`!
              exfalso
              have hk_val : (k.val + 1) % S = j2.val := congrArg Fin.val (π₂.injective hk2.symm)
              have hk_eq : k = ⟨(i2.val + t2) % S, Nat.mod_lt _ (by omega)⟩ := by
                ext; simp only [j2] at hk_val ⊢
                have hmod : (k.val + 1) % S = ((i2.val + t2) % S + 1) % S := by
                  rw [hk_val, Nat.mod_add_mod, Nat.add_assoc]
                by_cases h1 : k.val + 1 < S <;> by_cases h2 : (i2.val + t2) % S + 1 < S
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
                · rw [Nat.mod_eq_of_lt h1, show (i2.val + t2) % S + 1 = S by have := Nat.mod_lt (i2.val + t2) (by omega : 0 < S); omega, Nat.mod_self] at hmod; omega
                · rw [show k.val + 1 = S by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
                · have := Nat.mod_lt (i2.val + t2) (by omega : 0 < S); omega
              have hm : rightNeighborCirc π₁ j1 ∈ ({π₂ k, rightNeighborCirc π₂ k} : Finset (Fin S)) := by
                rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2
              · rw [hk_eq, hu, hnext1] at h1
                have hv' := congrArg Fin.val (π₁.injective h1)
                simp only at hv'
                -- `(i1 + t2 + 2) % S = (i1 + t2) % S` is impossible for `S ≥ 3`!
                have h2mod : ((i1.val + t2) % S + 2) % S = (i1.val + t2) % S := by
                  rw [Nat.mod_add_mod]; exact hv'
                set r := (i1.val + t2) % S
                have hr : r < S := Nat.mod_lt _ (by omega)
                by_cases hlt : r + 2 < S
                · rw [Nat.mod_eq_of_lt hlt] at h2mod; omega
                · rw [show r + 2 = (r + 2 - S) + S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2mod; omega
              · rw [hk2.symm, hv] at h2; exact hadj_ne π₁ j1 h2.symm
    -- Finally, `CircEquiv π₁ π₂` with `d = (i1 + S - i2) % S`!
    refine ⟨(i1.val + S - i2.val) % S, fun i => ?_⟩
    set t := (i.val + S - i2.val) % S
    have h1 : (i2.val + t) % S = i.val := by
      dsimp only [t]
      rw [Nat.add_mod_mod, show i2.val + (i.val + S - i2.val) = i.val + S by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have h2 : (i1.val + t) % S = (i.val + (i1.val + S - i2.val) % S) % S := by
      dsimp only [t]
      rw [Nat.add_mod_mod, Nat.add_mod_mod, show i1.val + (i.val + S - i2.val) = i.val + (i1.val + S - i2.val) by omega]
    have := hstep t
    rw [show (⟨(i2.val + t) % S, Nat.mod_lt _ (by omega)⟩ : Fin S) = i by ext; exact h1] at this
    rw [this]; congr 1; ext; exact h2

/-! ### Part 4: Theorem 5 (`¬ SolvableCircL 6 2`, Pure Double Counting!) -/

private lemma not_solvable_6C2L : ¬ SolvableCircL 6 2 := by
  rintro ⟨proto, hproto⟩
  -- For any `π`, `T π` is the number of `1`s written.
  let out (π : Equiv.Perm (Fin 6)) (i : Fin 6) : Fin 2 :=
    proto i (π i) (leftNeighborCirc π i) (rightNeighborCirc π i)
  let T (π : Equiv.Perm (Fin 6)) : ℕ :=
    (Finset.univ.filter fun i : Fin 6 => out π i = 1).card
  -- For a valid local view `v = (i, x, L, R)` with `x, L, R` pairwise distinct, `compat v` has size `6`!
  let ValidViews : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    Finset.univ.filter fun v => v.2.1 ≠ v.2.2.1 ∧ v.2.1 ≠ v.2.2.2 ∧ v.2.2.1 ≠ v.2.2.2
  let compat (v : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter fun π => π v.1 = v.2.1 ∧ leftNeighborCirc π v.1 = v.2.2.1 ∧ rightNeighborCirc π v.1 = v.2.2.2
  let ValidTriples : Finset (Fin 6 × Fin 6 × Fin 6) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have htri_card : ValidTriples.card = 120 := by
    have h1 : ValidTriples.card =
        ∑ x : Fin 6, ∑ L : Fin 6, ∑ R : Fin 6, if x ≠ L ∧ x ≠ R ∧ L ≠ R then 1 else 0 := by
      unfold ValidTriples
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)]
    rw [h1]
    have hinner : ∀ x L : Fin 6, (∑ R : Fin 6, if x ≠ L ∧ x ≠ R ∧ L ≠ R then 1 else 0) = if x ≠ L then 4 else 0 := by
      intro x L
      by_cases h : x ≠ L
      · rw [if_pos h]
        have heq : (∑ R : Fin 6, if x ≠ L ∧ x ≠ R ∧ L ≠ R then 1 else 0) =
            (Finset.univ.filter fun R : Fin 6 => R ≠ x ∧ R ≠ L).card := by
          rw [Finset.card_filter]; refine Finset.sum_congr rfl fun R _ => ?_
          by_cases h1 : R = x <;> by_cases h2 : R = L <;> simp [h, h1, h2, Ne.symm]
        rw [heq]
        have hf : (Finset.univ.filter fun R : Fin 6 => R ≠ x ∧ R ≠ L) = (Finset.univ \ {x, L}) := by
          ext R; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        rw [hf, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair h]
      · rw [if_neg h]; simp [h]
    have hmid : ∀ x : Fin 6, (∑ L : Fin 6, ∑ R : Fin 6, if x ≠ L ∧ x ≠ R ∧ L ≠ R then 1 else 0) = 20 := by
      intro x
      rw [Finset.sum_congr rfl fun L _ => hinner x L, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.univ.filter fun L : Fin 6 => x ≠ L) = Finset.univ.erase x := by
        ext L; simp [Finset.mem_erase, ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun x _ => hmid x, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hview_card : ValidViews.card = 720 := by
    have h : ValidViews = (Finset.univ : Finset (Fin 6)) ×ˢ ValidTriples := by
      ext ⟨i, x, L, R⟩; simp [ValidViews, ValidTriples]
    rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin, htri_card]
  -- For each valid view `v`, `compat v` has cardinality `6` (by symmetry of `Equiv.Perm (Fin 6)`!)
  have hcompat_card : ∀ v ∈ ValidViews, (compat v).card = 6 := by
    intro ⟨i, x, L, R⟩ hv
    simp only [ValidViews, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hxL, hxR, hLR⟩ := hv
    -- Map `Equiv.Perm (Fin 6)` fixing `0, 1, 5` (which has card `6`) to `compat (i, x, L, R)` via conjugation!
    -- Even simpler: pick ANY `π₀ ∈ compat (i, x, L, R)`? Construct `π₀` explicitly!
    have hex : ∃ π₀ : Equiv.Perm (Fin 6), π₀ ∈ compat (i, x, L, R) := by
      -- Map `{i, (i+1)%6, (i+5)%6}` to `{x, R, L}` and the remaining 3 seats bijectively to the remaining 3 sages!
      let s0 : Fin 6 := i
      let s1 : Fin 6 := ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
      let s5 : Fin 6 := ⟨(i.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
      have hs01 : s0 ≠ s1 := by intro h; have := congrArg Fin.val h; simp [s0, s1] at this; omega
      have hs05 : s0 ≠ s5 := by intro h; have := congrArg Fin.val h; simp [s0, s5] at this; omega
      have hs15 : s1 ≠ s5 := by intro h; have := congrArg Fin.val h; simp [s1, s5] at this; omega
      let dom3 : Finset (Fin 6) := {s0, s1, s5}
      let cod3 : Finset (Fin 6) := {x, R, L}
      have hcd1 : dom3ᶜ.card = 3 := by
        rw [Finset.card_compl, Fintype.card_fin]
        have : dom3.card = 3 := by simp [dom3, hs01, hs05, hs15]
        omega
      have hcd2 : cod3ᶜ.card = 3 := by
        rw [Finset.card_compl, Fintype.card_fin]
        have : cod3.card = 3 := by simp [cod3, hxR, hxL, hLR.symm]
        omega
      let eRest : {a : Fin 6 // a ∈ dom3ᶜ} ≃ {b : Fin 6 // b ∈ cod3ᶜ} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcd1, hcd2])
      let f : Fin 6 → Fin 6 := fun j =>
        if h0 : j = s0 then x else if h1 : j = s1 then R else if h5 : j = s5 then L
        else (eRest ⟨j, by simp only [dom3, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h0, h1, h5⟩⟩).val
      have heR_ne : ∀ u, (eRest u).val ≠ x ∧ (eRest u).val ≠ R ∧ (eRest u).val ≠ L := by
        intro u; have hm := (eRest u).property; simp only [cod3, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact ⟨hm.1, hm.2.1, hm.2.2⟩
      have hfinj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        by_cases ha0 : a = s0
        · rw [dif_pos ha0] at hab
          by_cases hb0 : b = s0
          · exact ha0.trans hb0.symm
          · rw [dif_neg hb0] at hab
            by_cases hb1 : b = s1
            · rw [dif_pos hb1] at hab; exact absurd hab hxR
            · rw [dif_neg hb1] at hab
              by_cases hb5 : b = s5
              · rw [dif_pos hb5] at hab; exact absurd hab hxL
              · rw [dif_neg hb5] at hab; exact absurd hab.symm (heR_ne _).1
        · rw [dif_neg ha0] at hab
          by_cases ha1 : a = s1
          · rw [dif_pos ha1] at hab
            by_cases hb0 : b = s0
            · rw [dif_pos hb0] at hab; exact absurd hab.symm hxR
            · rw [dif_neg hb0] at hab
              by_cases hb1 : b = s1
              · exact ha1.trans hb1.symm
              · rw [dif_neg hb1] at hab
                by_cases hb5 : b = s5
                · rw [dif_pos hb5] at hab; exact absurd hab.symm hLR
                · rw [dif_neg hb5] at hab; exact absurd hab.symm (heR_ne _).2.1
          · rw [dif_neg ha1] at hab
            by_cases ha5 : a = s5
            · rw [dif_pos ha5] at hab
              by_cases hb0 : b = s0
              · rw [dif_pos hb0] at hab; exact absurd hab.symm hxL
              · rw [dif_neg hb0] at hab
                by_cases hb1 : b = s1
                · rw [dif_pos hb1] at hab; exact absurd hab hLR
                · rw [dif_neg hb1] at hab
                  by_cases hb5 : b = s5
                  · exact ha5.trans hb5.symm
                  · rw [dif_neg hb5] at hab; exact absurd hab.symm (heR_ne _).2.2
            · rw [dif_neg ha5] at hab
              by_cases hb0 : b = s0
              · rw [dif_pos hb0] at hab; exact absurd hab (heR_ne _).1
              · rw [dif_neg hb0] at hab
                by_cases hb1 : b = s1
                · rw [dif_pos hb1] at hab; exact absurd hab (heR_ne _).2.1
                · rw [dif_neg hb1] at hab
                  by_cases hb5 : b = s5
                  · rw [dif_pos hb5] at hab; exact absurd hab (heR_ne _).2.2
                  · rw [dif_neg hb5] at hab
                    exact congrArg Subtype.val (eRest.injective (Subtype.ext hab))
      refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
      simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · simp [f, s0]
      · unfold leftNeighborCirc
        have : (⟨(i.val + 6 - 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩ : Fin 6) = s5 := by ext; simp [s5]
        rw [this]; simp [f, hs05.symm, hs15.symm]
      · unfold rightNeighborCirc
        have : (⟨(i.val + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩ : Fin 6) = s1 := rfl
        rw [this]; simp [f, hs01.symm]
    obtain ⟨π₀, hπ₀⟩ := hex
    simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₀
    -- Bijection between `compat (i, x, L, R)` and `{σ : Equiv.Perm (Fin 6) | σ i = i ∧ σ s1 = s1 ∧ σ s5 = s5}` via `σ ↦ π₀.trans σ`? No, `σ ↦ σ.trans π₀` (`j ↦ π₀ (σ j)`)!
    let s1 : Fin 6 := ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
    let s5 : Fin 6 := ⟨(i.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
    have hbij : (compat (i, x, L, R)).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => σ i = i ∧ σ s1 = s1 ∧ σ s5 = s5).card := by
      refine Finset.card_bij (fun π _ => π.trans π₀.symm) ?_ ?_ ?_
      · intro π hπ
        simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        refine ⟨by rw [Equiv.trans_apply, hπ.1, ← hπ₀.1, π₀.symm_apply_apply], ?_, ?_⟩
        · have hR1 : π s1 = π₀ s1 := hπ.2.2.trans hπ₀.2.2.symm
          rw [Equiv.trans_apply, hR1, π₀.symm_apply_apply]
        · have hL1 : π s5 = π₀ s5 := by
            have := hπ.2.1.trans hπ₀.2.1.symm
            unfold leftNeighborCirc at this
            have hs5eq : (⟨(i.val + 6 - 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩ : Fin 6) = s5 := by ext; simp [s5]
            rwa [hs5eq] at this
          rw [Equiv.trans_apply, hL1, π₀.symm_apply_apply]
      · intro π₁ _ π₂ _ heq
        ext j; have := congrArg (fun e : Equiv.Perm (Fin 6) => π₀ (e j)) heq
        exact congrArg Fin.val (by simpa using this)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨σ.trans π₀, ?_, by ext j; simp⟩
        simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [hσ.1, hπ₀.1], ?_, ?_⟩
        · unfold leftNeighborCirc
          have hs5eq : (⟨(i.val + 6 - 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩ : Fin 6) = s5 := by ext; simp [s5]
          rw [hs5eq]; simp only [Equiv.trans_apply, hσ.2.2]
          have := hπ₀.2.1; unfold leftNeighborCirc at this; rwa [hs5eq] at this
        · unfold rightNeighborCirc; exact (congrArg π₀ hσ.2.1).trans hπ₀.2.2
    rw [hbij]
    -- Count `{σ : Equiv.Perm (Fin 6) | σ i = i ∧ σ s1 = s1 ∧ σ s5 = s5}` = 6!
    -- Since `{i, s1, s5}` is 3 distinct elements, conjugate by a rotation to `{0, 1, 5}`!
    let rot : Equiv.Perm (Fin 6) :=
      { toFun := fun j => ⟨(j.val + i.val) % 6, Nat.mod_lt _ (by omega)⟩
        invFun := fun j => ⟨(j.val + (6 - i.val)) % 6, Nat.mod_lt _ (by omega)⟩
        left_inv := fun j => by ext; dsimp only; omega
        right_inv := fun j => by ext; dsimp only; omega }
    have hbij2 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => σ i = i ∧ σ s1 = s1 ∧ σ s5 = s5).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin 6) => τ 0 = 0 ∧ τ 1 = 1 ∧ τ 5 = 5).card := by
      refine Finset.card_bij (fun σ _ => (rot.trans σ).trans rot.symm) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        have hr0 : rot 0 = i := by ext; simp [rot]
        have hr1 : rot 1 = s1 := by ext; simp [rot, s1]; omega
        have hr5 : rot 5 = s5 := by ext; simp [rot, s5]; omega
        refine ⟨by rw [Equiv.trans_apply, Equiv.trans_apply, hr0, hσ.1, ← hr0, rot.symm_apply_apply],
          by rw [Equiv.trans_apply, Equiv.trans_apply, hr1, hσ.2.1, ← hr1, rot.symm_apply_apply],
          by rw [Equiv.trans_apply, Equiv.trans_apply, hr5, hσ.2.2, ← hr5, rot.symm_apply_apply]⟩
      · intro σ₁ _ σ₂ _ heq
        ext j
        have := congrArg (fun e : Equiv.Perm (Fin 6) => rot (e (rot.symm j))) heq
        exact congrArg Fin.val (by simpa using this)
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        have hr0 : rot 0 = i := by ext; simp [rot]
        have hr1 : rot 1 = s1 := by ext; simp [rot, s1]; omega
        have hr5 : rot 5 = s5 := by ext; simp [rot, s5]; omega
        have hr0' : rot.symm i = 0 := rot.symm_apply_eq.mpr hr0.symm
        have hr1' : rot.symm s1 = 1 := rot.symm_apply_eq.mpr hr1.symm
        have hr5' : rot.symm s5 = 5 := rot.symm_apply_eq.mpr hr5.symm
        refine ⟨(rot.symm.trans τ).trans rot, ?_, by ext j; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Equiv.trans_apply, Equiv.trans_apply, hr0', hτ.1, hr0],
          by rw [Equiv.trans_apply, Equiv.trans_apply, hr1', hτ.2.1, hr1],
          by rw [Equiv.trans_apply, Equiv.trans_apply, hr5', hτ.2.2, hr5]⟩
    rw [hbij2]
    -- Card of `{τ : Equiv.Perm (Fin 6) | τ 0 = 0 ∧ τ 1 = 1 ∧ τ 5 = 5}` = `|Perm (Fin 3)| = 6`!
    let emb3Fun : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 6) := fun σ =>
      { toFun := fun j => if h : j.val < 2 ∨ j.val = 5 then j else ⟨(σ ⟨j.val - 2, by omega⟩).val + 2, by omega⟩
        invFun := fun j => if h : j.val < 2 ∨ j.val = 5 then j else ⟨(σ.symm ⟨j.val - 2, by omega⟩).val + 2, by omega⟩
        left_inv := fun j => by
          by_cases h : j.val < 2 ∨ j.val = 5
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            have h2 : ¬ ((σ ⟨j.val - 2, by omega⟩).val + 2 < 2 ∨ (σ ⟨j.val - 2, by omega⟩).val + 2 = 5) := by omega
            simp only [h2, ↓reduceDIte]
            have hfin : (⟨(σ ⟨j.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 3) = σ ⟨j.val - 2, by omega⟩ := by ext; simp
            ext; change (σ.symm _).val + 2 = j.val; rw [hfin, σ.symm_apply_apply]; dsimp only; omega
        right_inv := fun j => by
          by_cases h : j.val < 2 ∨ j.val = 5
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            have h2 : ¬ ((σ.symm ⟨j.val - 2, by omega⟩).val + 2 < 2 ∨ (σ.symm ⟨j.val - 2, by omega⟩).val + 2 = 5) := by omega
            simp only [h2, ↓reduceDIte]
            have hfin : (⟨(σ.symm ⟨j.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 3) = σ.symm ⟨j.val - 2, by omega⟩ := by ext; simp
            ext; change (σ _).val + 2 = j.val; rw [hfin, σ.apply_symm_apply]; dsimp only; omega }
    have hemb3_inj : Function.Injective emb3Fun := fun σ₁ σ₂ heq => by
      ext j
      have := congrArg (fun e : Equiv.Perm (Fin 6) => (e ⟨j.val + 2, by omega⟩).val) heq
      dsimp only [emb3Fun, Equiv.coe_fn_mk] at this
      rw [dif_neg (by omega), dif_neg (by omega)] at this
      change (σ₁ ⟨j.val + 2 - 2, by omega⟩).val + 2 = (σ₂ ⟨j.val + 2 - 2, by omega⟩).val + 2 at this
      have heq1 : (⟨j.val + 2 - 2, by omega⟩ : Fin 3) = j := by ext; simp
      rw [heq1] at this; omega
    let emb3 : Equiv.Perm (Fin 3) ↪ Equiv.Perm (Fin 6) := ⟨emb3Fun, hemb3_inj⟩
    have hrange3 : Finset.univ.map emb3 = Finset.univ.filter fun τ : Equiv.Perm (Fin 6) => τ 0 = 0 ∧ τ 1 = 1 ∧ τ 5 = 5 := by
      ext τ; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨σ, rfl⟩; exact ⟨by simp [emb3, emb3Fun], by simp [emb3, emb3Fun], by simp [emb3, emb3Fun]⟩
      · rintro ⟨h0, h1, h5⟩
        have hmid : ∀ j : Fin 3, 2 ≤ (τ ⟨j.val + 2, by omega⟩).val ∧ (τ ⟨j.val + 2, by omega⟩).val < 5 := by
          intro j; by_contra hbad
          rcases (show (τ ⟨j.val + 2, by omega⟩).val = 0 ∨ (τ ⟨j.val + 2, by omega⟩).val = 1 ∨ (τ ⟨j.val + 2, by omega⟩).val = 5 by omega) with h | h | h
          · have := congrArg Fin.val (τ.injective ((Fin.ext h).trans h0.symm)); simp at this
          · have := congrArg Fin.val (τ.injective ((Fin.ext h).trans h1.symm)); simp at this
          · have := congrArg Fin.val (τ.injective ((Fin.ext h).trans h5.symm)); simp at this; omega
        have hmid' : ∀ j : Fin 3, 2 ≤ (τ.symm ⟨j.val + 2, by omega⟩).val ∧ (τ.symm ⟨j.val + 2, by omega⟩).val < 5 := by
          intro j; by_contra hbad
          have h0' : τ.symm 0 = 0 := τ.symm_apply_eq.mpr h0.symm
          have h1' : τ.symm 1 = 1 := τ.symm_apply_eq.mpr h1.symm
          have h5' : τ.symm 5 = 5 := τ.symm_apply_eq.mpr h5.symm
          rcases (show (τ.symm ⟨j.val + 2, by omega⟩).val = 0 ∨ (τ.symm ⟨j.val + 2, by omega⟩).val = 1 ∨ (τ.symm ⟨j.val + 2, by omega⟩).val = 5 by omega) with h | h | h
          · have := congrArg Fin.val (τ.symm.injective ((Fin.ext h).trans h0'.symm)); simp at this
          · have := congrArg Fin.val (τ.symm.injective ((Fin.ext h).trans h1'.symm)); simp at this
          · have := congrArg Fin.val (τ.symm.injective ((Fin.ext h).trans h5'.symm)); simp at this; omega
        let σ : Equiv.Perm (Fin 3) :=
          { toFun := fun j => ⟨(τ ⟨j.val + 2, by omega⟩).val - 2, by have := hmid j; omega⟩
            invFun := fun j => ⟨(τ.symm ⟨j.val + 2, by omega⟩).val - 2, by have := hmid' j; omega⟩
            left_inv := fun j => by
              ext; simp; have hge := (hmid j).1
              have : (⟨(τ ⟨j.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin 6) = τ ⟨j.val + 2, by omega⟩ := by ext; simp; omega
              rw [this, τ.symm_apply_apply]; simp
            right_inv := fun j => by
              ext; simp; have hge := (hmid' j).1
              have : (⟨(τ.symm ⟨j.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin 6) = τ.symm ⟨j.val + 2, by omega⟩ := by ext; simp; omega
              rw [this, τ.apply_symm_apply]; simp }
        refine ⟨σ, ?_⟩
        ext j
        by_cases hj : j.val < 2 ∨ j.val = 5
        · change (if h : j.val < 2 ∨ j.val = 5 then j else _).val = (τ j).val
          rw [dif_pos hj]
          rcases (show j = 0 ∨ j = 1 ∨ j = 5 by fin_cases j <;> simp_all) with rfl | rfl | rfl
          · exact congrArg Fin.val h0.symm
          · exact congrArg Fin.val h1.symm
          · exact congrArg Fin.val h5.symm
        · change (if h : j.val < 2 ∨ j.val = 5 then j else ⟨(σ ⟨j.val - 2, _⟩).val + 2, _⟩).val = (τ j).val
          rw [dif_neg hj]; change (τ ⟨j.val - 2 + 2, _⟩).val - 2 + 2 = (τ j).val
          have : (⟨j.val - 2 + 2, by omega⟩ : Fin 6) = j := by ext; simp; omega
          have hge := (hmid ⟨j.val - 2, by omega⟩).1
          rw [this] at hge ⊢; omega
    rw [← hrange3, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  -- On each `compat v`, `T` is injective and maps into `Finset.Icc c (c + 5)` (size 6), hence SURJECTIVE onto `Icc c (c + 5)`!
  have hT_bij : ∀ v ∈ ValidViews, ∀ t : ℕ, (t = 1 ∨ t = 2) →
      ∃! π : Equiv.Perm (Fin 6), π ∈ compat v ∧ T π = t := by
    intro v hv t ht
    set c := (proto v.1 v.2.1 v.2.2.1 v.2.2.2).val
    have hc01 : c = 0 ∨ c = 1 := by omega
    have hT_range : ∀ π ∈ compat v, T π ∈ Finset.Icc c (c + 5) := by
      intro π hπ
      simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      have hout_v : out π v.1 = proto v.1 v.2.1 v.2.2.1 v.2.2.2 := by
        dsimp only [out]; rw [hπ.1, hπ.2.1, hπ.2.2]
      have hcard_le : T π ≤ 6 := by
        calc T π ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 6 := by simp
      rw [Finset.mem_Icc]
      rcases hc01 with hc0 | hc1
      · -- `c = 0`: `out π v.1 = 0 ≠ 1`, so `T π ≤ 5`!
        have hnot : v.1 ∉ Finset.univ.filter fun j : Fin 6 => out π j = 1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout_v]
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hle5 : T π ≤ 5 := by
          have := Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.filter_subset _ _, hnot⟩)
          simpa using this
        omega
      · -- `c = 1`: `out π v.1 = 1`, so `1 ≤ T π ≤ 6`!
        have hmem : v.1 ∈ Finset.univ.filter fun j : Fin 6 => out π j = 1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout_v]
          ext; simp; exact hc1
        have hge1 : 1 ≤ T π := Finset.card_pos.mpr ⟨v.1, hmem⟩
        omega
    have hT_inj : Set.InjOn T (compat v) := by
      intro π₁ hπ₁ π₂ hπ₂ heq
      have hcnt_eq : slipCounts (out π₁) = slipCounts (out π₂) := by
        funext a
        have hsum1 := slipCounts_sum (out π₁)
        have hsum2 := slipCounts_sum (out π₂)
        rw [Fin.sum_univ_two] at hsum1 hsum2
        have h1 : slipCounts (out π₁) 1 = slipCounts (out π₂) 1 := heq
        fin_cases a
        · change slipCounts (out π₁) 0 = slipCounts (out π₂) 0; omega
        · exact h1
      simp only [Finset.mem_coe, compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
      exact hproto π₁ π₂ hcnt_eq v.1 (hπ₁.1.trans hπ₂.1.symm) (hπ₁.2.1.trans hπ₂.2.1.symm) (hπ₁.2.2.trans hπ₂.2.2.symm)
    have himg_eq : (compat v).image T = Finset.Icc c (c + 5) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hy; exact hT_range π hπ
      · rw [Finset.card_image_of_injOn hT_inj, hcompat_card v hv, Nat.card_Icc]; omega
    have ht_mem : t ∈ (compat v).image T := by rw [himg_eq, Finset.mem_Icc]; omega
    obtain ⟨π, hπ, hTπ⟩ := Finset.mem_image.mp ht_mem
    exact ⟨π, ⟨hπ, hTπ⟩, fun π' ⟨hπ', hTπ'⟩ => hT_inj hπ' hπ (hTπ'.trans hTπ.symm)⟩
  -- Now double-count pairs `(v, π)` with `v ∈ ValidViews`, `proto v = b`, `π ∈ compat v`, `T π = t`!
  let V0 := (ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = 0).card
  let V1 := (ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = 1).card
  let N1 := (Finset.univ.filter fun π : Equiv.Perm (Fin 6) => T π = 1).card
  let N2 := (Finset.univ.filter fun π : Equiv.Perm (Fin 6) => T π = 2).card
  have hVsum : V0 + V1 = 720 := by
    dsimp only [V0, V1]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1)]
    have hun : (ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = 0) ∪
               (ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = 1) = ValidViews := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
        rcases hfin2 (proto v.1 v.2.1 v.2.2.1 v.2.2.2) with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    rw [hun, hview_card]
  -- General double-counting identity for fixed `(b : Fin 2)` and `t ∈ {1, 2}`!
  have hdc : ∀ (b : Fin 2) (t : ℕ), (t = 1 ∨ t = 2) →
      (ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = b).card =
        (if b = 1 then t else 6 - t) * (Finset.univ.filter fun π : Equiv.Perm (Fin 6) => T π = t).card := by
    intro b t ht
    -- Bijection between `P_views = {(v, π) | v ∈ ValidViews, proto v = b, π ∈ compat v, T π = t}`
    -- and `P_perms = {(π, i) | T π = t, out π i = b}`!
    let P_left := (ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = b).biUnion
      fun v => ((compat v).filter fun π => T π = t).map ⟨fun π => (v, π), fun _ _ h => (Prod.mk.inj h).2⟩
    let P_right := (Finset.univ.filter fun π : Equiv.Perm (Fin 6) => T π = t).biUnion
      fun π => (Finset.univ.filter fun i : Fin 6 => out π i = b).map ⟨fun i => (π, i), fun _ _ h => (Prod.mk.inj h).2⟩
    have hL_card : P_left.card = (ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = b).card := by
      dsimp only [P_left]
      rw [Finset.card_biUnion]
      · trans ∑ _v ∈ ValidViews.filter fun v => proto v.1 v.2.1 v.2.2.1 v.2.2.2 = b, 1
        · refine Finset.sum_congr rfl fun v hv => ?_
          rw [Finset.card_map]
          obtain ⟨π, ⟨hπ, hTπ⟩, huniq⟩ := hT_bij v (Finset.mem_filter.mp hv).1 t ht
          have hsing : ((compat v).filter fun π' => T π' = t) = {π} := by
            ext π'; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => huniq π' h, fun h => by subst h; exact ⟨hπ, hTπ⟩⟩
          rw [hsing, Finset.card_singleton]
        · simp
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2
        exact hne (Prod.mk.inj h2).1.symm
    have hR_card : P_right.card = (if b = 1 then t else 6 - t) * (Finset.univ.filter fun π : Equiv.Perm (Fin 6) => T π = t).card := by
      dsimp only [P_right]
      rw [Finset.card_biUnion]
      · trans ∑ _π ∈ Finset.univ.filter fun π : Equiv.Perm (Fin 6) => T π = t, (if b = 1 then t else 6 - t)
        · refine Finset.sum_congr rfl fun π hπ => ?_
          rw [Finset.card_map]
          have hTπ : T π = t := (Finset.mem_filter.mp hπ).2
          by_cases hb : b = 1
          · rw [if_pos hb, hb]; exact hTπ
          · rw [if_neg hb]
            have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
            have hb0 : b = 0 := (hfin2 b).resolve_right hb
            rw [hb0]
            have hsum := slipCounts_sum (out π)
            rw [Fin.sum_univ_two] at hsum
            have h1 : slipCounts (out π) 1 = t := hTπ
            have h0 : (Finset.univ.filter fun i : Fin 6 => out π i = 0).card = slipCounts (out π) 0 := rfl
            omega
        · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro π₁ _ π₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2
        exact hne (Prod.mk.inj h2).1.symm
    have hLR_eq : P_left.card = P_right.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1.1)) ?_ ?_ ?_
      · intro ⟨v, π⟩ hp
        simp only [P_left, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map] at hp
        obtain ⟨v', ⟨hv', hpb⟩, π', ⟨hπ', hTπ'⟩, heq⟩ := hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
        simp only [P_right, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨π', hTπ', v'.1, ?_, rfl⟩
        dsimp only [out]; rw [hπ'.1, hπ'.2.1, hπ'.2.2]; exact hpb
      · intro ⟨v₁, π₁⟩ hp1 ⟨v₂, π₂⟩ hp2 heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, hi_eq⟩ := heq
        simp only [P_left, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map] at hp1 hp2
        obtain ⟨v₁', _, π₁', ⟨hπ1, _⟩, heq1⟩ := hp1
        obtain ⟨v₂', _, π₂', ⟨hπ2, _⟩, heq2⟩ := hp2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
        simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and] at hπ1 hπ2
        rcases v₁' with ⟨i1, x1, L1, R1⟩; rcases v₂' with ⟨i2, x2, L2, R2⟩
        dsimp only at hi_eq hπ1 hπ2
        subst hi_eq
        rw [hπ1.1.symm.trans hπ2.1, hπ1.2.1.symm.trans hπ2.2.1, hπ1.2.2.symm.trans hπ2.2.2]
      · intro ⟨π, i⟩ hp
        simp only [P_right, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map] at hp
        obtain ⟨π', hTπ', i', hout', heq⟩ := hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        let v : Fin 6 × Fin 6 × Fin 6 × Fin 6 := (i', π' i', leftNeighborCirc π' i', rightNeighborCirc π' i')
        have hv_valid : v ∈ ValidViews := by
          simp only [ValidViews, Finset.mem_filter, Finset.mem_univ, true_and, v, leftNeighborCirc, rightNeighborCirc]
          refine ⟨?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val (π'.injective h); simp at this; omega
          · intro h; have := congrArg Fin.val (π'.injective h); simp at this; omega
          · intro h; have := congrArg Fin.val (π'.injective h); simp at this; omega
        refine ⟨(v, π'), ?_, rfl⟩
        simp only [P_left, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map]
        refine ⟨v, ⟨hv_valid, hout'⟩, π', ⟨?_, hTπ'⟩, rfl⟩
        simp [compat, v]
    rw [← hL_card, hLR_eq, hR_card]
  have h10 := hdc 0 1 (Or.inl rfl)
  have h11 := hdc 1 1 (Or.inl rfl)
  have h20 := hdc 0 2 (Or.inr rfl)
  have h21 := hdc 1 2 (Or.inr rfl)
  simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h10 h20
  simp only [↓reduceIte] at h11 h21
  dsimp only [V0, V1, N1, N2] at hVsum
  omega

/-! ### Part 5: Explicit Small-Case Protocols (`3R2E`, `4R2E`, `3C2E`, `4C2E`, `5C2E`, `6C3E`, `5R4E`, `5R3L`) -/

private lemma solvable_3R2E : SolvableRowE 3 2 := by
  refine ⟨fun _ _ _ => 0, fun π₁ π₂ _ x hL hR => ?_⟩
  have hi1' : π₁ (π₁.symm x) = x := π₁.apply_symm_apply x
  have hi2' : π₂ (π₂.symm x) = x := π₂.apply_symm_apply x
  generalize π₁.symm x = i1 at hL hR hi1'
  generalize π₂.symm x = i2 at hL hR hi2'
  have hi1 : π₁ i1 = x := hi1'
  have hi2 : π₂ i2 = x := hi2'
  have hi_eq : i1 = i2 := by
    unfold leftNeighborRow at hL; unfold rightNeighborRow at hR
    fin_cases i1 <;> fin_cases i2 <;> simp at hL hR ⊢
  subst hi_eq
  -- `i1` is in `{0, 1, 2}`: in every case `π₁` and `π₂` agree at `i1` and at least one neighbor, wait!
  -- If `i1 = 0`: `π₁ 0 = π₂ 0` and `π₁ 1 = π₂ 1` (`hR`), so by bijection `π₁ 2 = π₂ 2`!
  -- If `i1 = 1`: `hL` gives `π₁ 0 = π₂ 0`, `hR` gives `π₁ 2 = π₂ 2`!
  -- If `i1 = 2`: `hL` gives `π₁ 1 = π₂ 1`, so `π₁ 0 = π₂ 0`!
  have h2of3 : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c → π₁ a = π₂ a → π₁ b = π₂ b → π₁ = π₂ := by
    intro a b c hab hac hbc ha hb
    refine Equiv.Perm.ext fun j => ?_
    rcases (show j = a ∨ j = b ∨ j = c by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all) with hj | hj | hj
    · rw [hj]; exact ha
    · rw [hj]; exact hb
    · rw [hj]; by_contra hne
      have hmem : π₁ c = π₂ a ∨ π₁ c = π₂ b ∨ π₁ c = π₂ c := by
        have : π₁ c ∈ ({π₂ a, π₂ b, π₂ c} : Finset (Fin 3)) := by
          have : ({π₂ a, π₂ b, π₂ c} : Finset (Fin 3)) = Finset.univ := by
            ext z
            obtain ⟨k, rfl⟩ := π₂.surjective z
            rcases (show k = a ∨ k = b ∨ k = c by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;> simp_all) with rfl | rfl | rfl <;> simp
          rw [this]; exact Finset.mem_univ _
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      rcases hmem with h | h | h
      · exact hac.symm (π₁.injective (h.trans ha.symm))
      · exact hbc.symm (π₁.injective (h.trans hb.symm))
      · exact hne h
  fin_cases i1
  · unfold rightNeighborRow at hR; simp at hR
    exact h2of3 0 1 2 (by decide) (by decide) (by decide) (hi1.trans hi2.symm) hR
  · unfold leftNeighborRow at hL; unfold rightNeighborRow at hR; simp at hL hR
    exact h2of3 0 1 2 (by decide) (by decide) (by decide) hL (hi1.trans hi2.symm)
  · unfold leftNeighborRow at hL; simp at hL
    exact h2of3 2 1 0 (by decide) (by decide) (by decide) (hi1.trans hi2.symm) hL

private lemma solvable_3C2E : SolvableCircE 3 2 := by
  refine ⟨fun _ _ _ => 0, fun π₁ π₂ _ x hL hR => ?_⟩
  have hx : π₂ (π₂.symm x) = π₁ (π₁.symm x) := (π₂.apply_symm_apply x).trans (π₁.apply_symm_apply x).symm
  generalize π₁.symm x = i1 at hL hR hx
  generalize π₂.symm x = i2 at hL hR hx
  have h1 : π₂ ⟨(i2.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ = π₁ ⟨(i1.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := hR.symm
  have h2 : π₂ ⟨(i2.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ = π₁ ⟨(i1.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
    simpa [leftNeighborCirc] using hL.symm
  refine ⟨(i1.val + 3 - i2.val) % 3, fun j => ?_⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j <;>
    (first | simpa using hx | simpa using h1 | simpa using h2)

private lemma solvable_4C2E : SolvableCircE 4 2 := by
  refine ⟨fun _ _ _ => 0, fun π₁ π₂ _ x hL hR => ?_⟩
  have h0 : π₂ (π₂.symm x) = π₁ (π₁.symm x) := (π₂.apply_symm_apply x).trans (π₁.apply_symm_apply x).symm
  generalize π₁.symm x = i1 at hL hR h0
  generalize π₂.symm x = i2 at hL hR h0
  have h1 : π₂ ⟨(i2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ = π₁ ⟨(i1.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ := hR.symm
  have h3 : π₂ ⟨(i2.val + 3) % 4, Nat.mod_lt _ (by omega)⟩ = π₁ ⟨(i1.val + 3) % 4, Nat.mod_lt _ (by omega)⟩ := by
    simpa [leftNeighborCirc] using hL.symm
  have h2 : π₂ ⟨(i2.val + 2) % 4, Nat.mod_lt _ (by omega)⟩ = π₁ ⟨(i1.val + 2) % 4, Nat.mod_lt _ (by omega)⟩ := by
    by_contra hne
    have hmem : ∀ a : Fin 4, a = π₁ i1 ∨ a = π₁ ⟨(i1.val + 1) % 4, by omega⟩ ∨
        a = π₁ ⟨(i1.val + 2) % 4, by omega⟩ ∨ a = π₁ ⟨(i1.val + 3) % 4, by omega⟩ := by
      intro a
      obtain ⟨k, rfl⟩ := π₁.surjective a
      fin_cases i1 <;> fin_cases k <;> simp
    rcases hmem (π₂ ⟨(i2.val + 2) % 4, by omega⟩) with hm | hm | hm | hm
    · rw [← h0] at hm; have := congrArg Fin.val (π₂.injective hm); dsimp only at this; omega
    · rw [← h1] at hm; have := congrArg Fin.val (π₂.injective hm); dsimp only at this; omega
    · exact hne hm
    · rw [← h3] at hm; have := congrArg Fin.val (π₂.injective hm); dsimp only at this; omega
  refine ⟨(i1.val + 4 - i2.val) % 4, fun j => ?_⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j <;>
    (first | simpa using h0 | simpa using h1 | simpa using h2 | simpa using h3)

/-- Explicit 2-symbol protocol for `4R2E` (Proposition 3: rock-paper-scissors on `0,1,2` + source `3`). -/
private def q4 (a b : Fin 4) : Fin 2 :=
  if a = 3 then (if b = 3 then 0 else 1)
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1
  else 0

private def proto4R2E (_x : Fin 4) (L R : Option (Fin 4)) : Fin 2 :=
  match L, R with
  | some l, some r => q4 l r
  | _, _ => 0

private lemma q4_tournament : ∀ x y u v : Fin 4,
    x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
    (q4 x u).val + (q4 y v).val ≠ (q4 x v).val + (q4 y u).val := by decide

private lemma q4_antisym : ∀ a b : Fin 4, a ≠ b → (q4 a b).val + (q4 b a).val = 1 := by decide

private lemma solvable_4R2E : SolvableRowE 4 2 := by
  refine ⟨proto4R2E, fun π₁ π₂ hcnt x hL hR => ?_⟩
  have hT : ∀ π : Equiv.Perm (Fin 4),
      slipCounts (fun i => proto4R2E (π i) (leftNeighborRow π i) (rightNeighborRow π i)) 1 =
        (q4 (π 0) (π 2)).val + (q4 (π 1) (π 3)).val := by
    intro π
    unfold slipCounts
    rw [Finset.card_filter, Fin.sum_univ_four]
    dsimp only
    have h0 : proto4R2E (π 0) (leftNeighborRow π 0) (rightNeighborRow π 0) = 0 := by
      simp [proto4R2E, leftNeighborRow]
    have h3 : proto4R2E (π 3) (leftNeighborRow π 3) (rightNeighborRow π 3) = 0 := by
      simp [proto4R2E, rightNeighborRow]
    have h1 : proto4R2E (π 1) (leftNeighborRow π 1) (rightNeighborRow π 1) = q4 (π 0) (π 2) := by
      simp [proto4R2E, leftNeighborRow, rightNeighborRow]
    have h2 : proto4R2E (π 2) (leftNeighborRow π 2) (rightNeighborRow π 2) = q4 (π 1) (π 3) := by
      simp [proto4R2E, leftNeighborRow, rightNeighborRow]
    simp only [h0, h1, h2, h3]
    have hb : ∀ c : Fin 2, (if c = 1 then 1 else 0) = c.val := by decide
    simp [hb]
  have hTeq : (q4 (π₁ 0) (π₁ 2)).val + (q4 (π₁ 1) (π₁ 3)).val =
              (q4 (π₂ 0) (π₂ 2)).val + (q4 (π₂ 1) (π₂ 3)).val := by
    rw [← hT π₁, ← hT π₂, hcnt]
  have hx1 : π₁ (π₁.symm x) = x := π₁.apply_symm_apply x
  have hx2 : π₂ (π₂.symm x) = x := π₂.apply_symm_apply x
  generalize π₁.symm x = i1 at hL hR hx1
  generalize π₂.symm x = i2 at hL hR hx2
  -- Dispatch the 4 possible positions of `i1` and `i2`:
  fin_cases i1 <;> fin_cases i2 <;>
    simp [leftNeighborRow, rightNeighborRow] at hL hR hx1 hx2
  · -- `i1 = 0, i2 = 0`: `π₁ 0 = π₂ 0`, `π₁ 1 = π₂ 1` -> `{π₁ 2, π₁ 3} = {π₂ 2, π₂ 3}`!
    have h0 : π₁ 0 = π₂ 0 := hx1.trans hx2.symm
    have h1 : π₁ 1 = π₂ 1 := hR
    by_cases h2 : π₁ 2 = π₂ 2
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · by_contra hne
        have : π₁ 3 ∈ ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) := by
          have hu : ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) = Finset.univ := by
            ext z; obtain ⟨k, rfl⟩ := π₂.surjective z; fin_cases k <;> simp
          rw [hu]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h | h
        · rw [← h0] at h; exact absurd (π₁.injective h) (by decide)
        · rw [← h1] at h; exact absurd (π₁.injective h) (by decide)
        · rw [← h2] at h; exact absurd (π₁.injective h) (by decide)
        · exact hne h
    · -- Must be swapped: `π₂ 2 = π₁ 3` and `π₂ 3 = π₁ 2`, contradicting `q4_tournament`!
      exfalso
      have hswap : π₂ 2 = π₁ 3 ∧ π₂ 3 = π₁ 2 := by
        have hmem : ∀ k : Fin 4, π₂ k ∈ ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) := fun k => by
          have hu : ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) = Finset.univ := by
            ext z; obtain ⟨j, rfl⟩ := π₁.surjective z; fin_cases j <;> simp
          rw [hu]; exact Finset.mem_univ _
        have h2' := hmem 2; have h3' := hmem 3
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2' h3'
        have h23 : π₂ 2 = π₁ 3 := by
          rcases h2' with h | h | h | h
          · rw [h0] at h; exact absurd (π₂.injective h) (by decide)
          · rw [h1] at h; exact absurd (π₂.injective h) (by decide)
          · exact absurd h.symm h2
          · exact h
        have h32 : π₂ 3 = π₁ 2 := by
          rcases h3' with h | h | h | h
          · rw [h0] at h; exact absurd (π₂.injective h) (by decide)
          · rw [h1] at h; exact absurd (π₂.injective h) (by decide)
          · exact h
          · rw [← h23] at h; exact absurd (π₂.injective h) (by decide)
        exact ⟨h23, h32⟩
      rw [← h0, ← h1, hswap.1, hswap.2] at hTeq
      exact q4_tournament (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3)
        (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide))
        (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide)) hTeq
  · -- `i1 = 1, i2 = 1`: `π₁ 0 = π₂ 0`, `π₁ 1 = π₂ 1`, `π₁ 2 = π₂ 2` -> `π₁ = π₂`!
    refine Equiv.Perm.ext fun j => ?_; fin_cases j
    · exact hL
    · exact hx1.trans hx2.symm
    · exact hR
    · by_contra hne
      have hu : ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) = Finset.univ := by
        ext z; obtain ⟨k, rfl⟩ := π₂.surjective z; fin_cases k <;> simp
      have hm : π₁ 3 ∈ ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) := by rw [hu]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · rw [← hL] at h; exact absurd (π₁.injective h) (by decide)
      · rw [← hx1.trans hx2.symm] at h; exact absurd (π₁.injective h) (by decide)
      · rw [← hR] at h; exact absurd (π₁.injective h) (by decide)
      · exact hne h
  · -- `i1 = 1, i2 = 2`: `π₂ 1 = π₁ 0`, `π₂ 2 = π₁ 1`, `π₂ 3 = π₁ 2`, so `π₂ 0 = π₁ 3`! Contradicts `q4_antisym`!
    exfalso
    have h0 : π₂ 0 = π₁ 3 := by
      have hu : ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) = Finset.univ := by
        ext z; obtain ⟨k, rfl⟩ := π₁.surjective z; fin_cases k <;> simp
      have hm : π₂ 0 ∈ ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) := by rw [hu]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · rw [hL] at h; exact absurd (π₂.injective h) (by decide)
      · rw [hx1.trans hx2.symm] at h; exact absurd (π₂.injective h) (by decide)
      · rw [hR] at h; exact absurd (π₂.injective h) (by decide)
      · exact h
    rw [h0, ← hL, ← hx1.trans hx2.symm, ← hR] at hTeq
    have ha := q4_antisym (π₁ 1) (π₁ 3) (π₁.injective.ne (by decide))
    omega
  · -- `i1 = 2, i2 = 1`: symmetric to `i1 = 1, i2 = 2`!
    exfalso
    have h3 : π₂ 3 = π₁ 0 := by
      have hu : ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) = Finset.univ := by
        ext z; obtain ⟨k, rfl⟩ := π₁.surjective z; fin_cases k <;> simp
      have hm : π₂ 3 ∈ ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) := by rw [hu]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact h
      · rw [hL] at h; exact absurd (π₂.injective h) (by decide)
      · rw [hx1.trans hx2.symm] at h; exact absurd (π₂.injective h) (by decide)
      · rw [hR] at h; exact absurd (π₂.injective h) (by decide)
    rw [← hL, ← hx1.trans hx2.symm, ← hR, h3] at hTeq
    have ha := q4_antisym (π₁ 0) (π₁ 2) (π₁.injective.ne (by decide))
    omega
  · -- `i1 = 2, i2 = 2`: `π₁ 1 = π₂ 1`, `π₁ 2 = π₂ 2`, `π₁ 3 = π₂ 3` -> `π₁ = π₂`!
    refine Equiv.Perm.ext fun j => ?_; fin_cases j
    · by_contra hne
      have hu : ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) = Finset.univ := by
        ext z; obtain ⟨k, rfl⟩ := π₂.surjective z; fin_cases k <;> simp
      have hm : π₁ 0 ∈ ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) := by rw [hu]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact hne h
      · rw [← hL] at h; exact absurd (π₁.injective h) (by decide)
      · rw [← hx1.trans hx2.symm] at h; exact absurd (π₁.injective h) (by decide)
      · rw [← hR] at h; exact absurd (π₁.injective h) (by decide)
    · exact hL
    · exact hx1.trans hx2.symm
    · exact hR
  · -- `i1 = 3, i2 = 3`: symmetric to `i1 = 0, i2 = 0`!
    have h3 : π₁ 3 = π₂ 3 := hx1.trans hx2.symm
    have h2 : π₁ 2 = π₂ 2 := hL
    by_cases h0 : π₁ 0 = π₂ 0
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j
      · exact h0
      · by_contra hne
        have hu : ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) = Finset.univ := by
          ext z; obtain ⟨k, rfl⟩ := π₂.surjective z; fin_cases k <;> simp
        have hm : π₁ 1 ∈ ({π₂ 0, π₂ 1, π₂ 2, π₂ 3} : Finset (Fin 4)) := by rw [hu]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · rw [← h0] at h; exact absurd (π₁.injective h) (by decide)
        · exact hne h
        · rw [← h2] at h; exact absurd (π₁.injective h) (by decide)
        · rw [← h3] at h; exact absurd (π₁.injective h) (by decide)
      · exact h2
      · exact h3
    · exfalso
      have hswap : π₂ 0 = π₁ 1 ∧ π₂ 1 = π₁ 0 := by
        have hmem : ∀ k : Fin 4, π₂ k ∈ ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) := fun k => by
          have hu : ({π₁ 0, π₁ 1, π₁ 2, π₁ 3} : Finset (Fin 4)) = Finset.univ := by
            ext z; obtain ⟨j, rfl⟩ := π₁.surjective z; fin_cases j <;> simp
          rw [hu]; exact Finset.mem_univ _
        have h0' := hmem 0; have h1' := hmem 1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0' h1'
        have h01 : π₂ 0 = π₁ 1 := by
          rcases h0' with h | h | h | h
          · exact absurd h.symm h0
          · exact h
          · rw [h2] at h; exact absurd (π₂.injective h) (by decide)
          · rw [h3] at h; exact absurd (π₂.injective h) (by decide)
        have h10 : π₂ 1 = π₁ 0 := by
          rcases h1' with h | h | h | h
          · exact h
          · rw [← h01] at h; exact absurd (π₂.injective h) (by decide)
          · rw [h2] at h; exact absurd (π₂.injective h) (by decide)
          · rw [h3] at h; exact absurd (π₂.injective h) (by decide)
        exact ⟨h01, h10⟩
      rw [hswap.1, hswap.2, ← h2, ← h3] at hTeq
      exact q4_tournament (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3)
        (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide))
        (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide)) (π₁.injective.ne (by decide)) (by omega)

/-- Explicit 2-symbol protocol for `5C2E` (Proposition 4: pentagon diagonals). -/
private def isPentDiag (a b : Fin 5) : Fin 2 :=
  let d := (a.val + 5 - b.val) % 5
  if d = 2 ∨ d = 3 then 1 else 0

private def proto5C2E (x L _R : Fin 5) : Fin 2 := isPentDiag x L

private lemma pentDiag_diff : ∀ x L R u v : Fin 5,
    x ≠ L → x ≠ R → x ≠ u → x ≠ v → L ≠ R → L ≠ u → L ≠ v → R ≠ u → R ≠ v → u ≠ v →
    (isPentDiag x L).val + (isPentDiag R x).val + (isPentDiag u R).val + (isPentDiag v u).val + (isPentDiag L v).val ≠
    (isPentDiag x L).val + (isPentDiag R x).val + (isPentDiag v R).val + (isPentDiag u v).val + (isPentDiag L u).val := by
  decide

private lemma solvable_5C2E : SolvableCircE 5 2 := by
  refine ⟨proto5C2E, fun π₁ π₂ hcnt x hL hR => ?_⟩
  set i1 := π₁.symm x; set i2 := π₂.symm x
  -- Write the 5 sages in clockwise order from `x`: `x, R, u, v, L` in `π₁` and `x, R, u', v', L` in `π₂`!
  let c1 (k : ℕ) : Fin 5 := π₁ ⟨(i1.val + k) % 5, Nat.mod_lt _ (by omega)⟩
  let c2 (k : ℕ) : Fin 5 := π₂ ⟨(i2.val + k) % 5, Nat.mod_lt _ (by omega)⟩
  have hT : ∀ (π : Equiv.Perm (Fin 5)) (i0 : Fin 5),
      slipCounts (fun i => proto5C2E (π i) (leftNeighborCirc π i) (rightNeighborCirc π i)) 1 =
        (isPentDiag (π i0) (π ⟨(i0.val + 4) % 5, Nat.mod_lt _ (by omega)⟩)).val +
        (isPentDiag (π ⟨(i0.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (π i0)).val +
        (isPentDiag (π ⟨(i0.val + 2) % 5, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)).val +
        (isPentDiag (π ⟨(i0.val + 3) % 5, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 2) % 5, Nat.mod_lt _ (by omega)⟩)).val +
        (isPentDiag (π ⟨(i0.val + 4) % 5, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)).val := by
    intro π i0
    unfold slipCounts
    rw [Finset.card_filter]
    let eShift : Fin 5 ≃ Fin 5 :=
      { toFun := fun k => ⟨(i0.val + k.val) % 5, Nat.mod_lt _ (by omega)⟩
        invFun := fun j => ⟨(j.val + 5 - i0.val) % 5, Nat.mod_lt _ (by omega)⟩
        left_inv := fun k => by ext; dsimp only; omega
        right_inv := fun j => by ext; dsimp only; omega }
    have hshift : (∑ j : Fin 5, if proto5C2E (π j) (leftNeighborCirc π j) (rightNeighborCirc π j) = 1 then 1 else 0) =
        ∑ k : Fin 5, if proto5C2E (π (eShift k)) (leftNeighborCirc π (eShift k)) (rightNeighborCirc π (eShift k)) = 1 then 1 else 0 :=
      (Fintype.sum_equiv eShift _ _ fun _ => rfl).symm
    rw [hshift, Fin.sum_univ_five]
    have hb : ∀ c : Fin 2, (if c = 1 then 1 else 0) = c.val := by decide
    have hL_eq : ∀ a : ℕ, leftNeighborCirc π ⟨(i0.val + a) % 5, Nat.mod_lt _ (by omega)⟩ =
        π ⟨(i0.val + a + 4) % 5, Nat.mod_lt _ (by omega)⟩ := by
      intro a; unfold leftNeighborCirc; congr 1; ext; dsimp only; omega
    have h0_eq : (⟨(i0.val + 0) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i0 := by ext; dsimp only; omega
    have h5_eq : ∀ a : ℕ, (⟨(i0.val + a + 4) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
        ⟨(i0.val + (a + 4) % 5) % 5, Nat.mod_lt _ (by omega)⟩ := by intro a; ext; dsimp only; omega
    dsimp only [eShift, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
    change (if proto5C2E (π ⟨(i0.val + 0) % 5, _⟩) (leftNeighborCirc π ⟨(i0.val + 0) % 5, _⟩) _ = 1 then 1 else 0) +
           (if proto5C2E (π ⟨(i0.val + 1) % 5, _⟩) (leftNeighborCirc π ⟨(i0.val + 1) % 5, _⟩) _ = 1 then 1 else 0) +
           (if proto5C2E (π ⟨(i0.val + 2) % 5, _⟩) (leftNeighborCirc π ⟨(i0.val + 2) % 5, _⟩) _ = 1 then 1 else 0) +
           (if proto5C2E (π ⟨(i0.val + 3) % 5, _⟩) (leftNeighborCirc π ⟨(i0.val + 3) % 5, _⟩) _ = 1 then 1 else 0) +
           (if proto5C2E (π ⟨(i0.val + 4) % 5, _⟩) (leftNeighborCirc π ⟨(i0.val + 4) % 5, _⟩) _ = 1 then 1 else 0) = _
    simp only [proto5C2E, hb, hL_eq, h5_eq]; simp only [Nat.reduceAdd, Nat.reduceMod, h0_eq]
  have hc0 : c2 0 = c1 0 := by
    simp only [c1, c2, add_zero, Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt]
    exact (π₂.apply_symm_apply x).trans (π₁.apply_symm_apply x).symm
  have hc1 : c2 1 = c1 1 := hR.symm
  have hc4 : c2 4 = c1 4 := by
    simpa [c1, c2, leftNeighborCirc] using hL.symm
  have hTeq : (isPentDiag (c1 0) (c1 4)).val + (isPentDiag (c1 1) (c1 0)).val +
              (isPentDiag (c1 2) (c1 1)).val + (isPentDiag (c1 3) (c1 2)).val + (isPentDiag (c1 4) (c1 3)).val =
              (isPentDiag (c2 0) (c2 4)).val + (isPentDiag (c2 1) (c2 0)).val +
              (isPentDiag (c2 2) (c2 1)).val + (isPentDiag (c2 3) (c2 2)).val + (isPentDiag (c2 4) (c2 3)).val := by
    have := congrFun hcnt 1
    rw [hT π₁ i1, hT π₂ i2] at this
    simpa [c1, c2, Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] using this
  have hc_ne : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b → c1 a ≠ c1 b := by
    intro a b ha hb hab h
    have hv := congrArg Fin.val (π₁.injective h)
    dsimp only [c1] at hv; omega
  have h23 : c2 2 = c1 2 ∧ c2 3 = c1 3 := by
    have hmem : ∀ k : ℕ, c2 k ∈ ({c1 0, c1 1, c1 2, c1 3, c1 4} : Finset (Fin 5)) := fun k => by
      have hu : ({c1 0, c1 1, c1 2, c1 3, c1 4} : Finset (Fin 5)) = Finset.univ := by
        ext z; obtain ⟨j, rfl⟩ := π₁.surjective z
        have : ∃ m < 5, (i1.val + m) % 5 = j.val := ⟨(j.val + 5 - i1.val) % 5, Nat.mod_lt _ (by omega), by omega⟩
        obtain ⟨m, hm, hmeq⟩ := this
        have hj : j = ⟨(i1.val + m) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; exact hmeq.symm
        rw [hj]; interval_cases m <;> simp [c1]
      rw [hu]; exact Finset.mem_univ _
    have hm2 := hmem 2; have hm3 := hmem 3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 hm3
    have hc2_ne : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b → c2 a ≠ c2 b := by
      intro a b ha hb hab h; have hv := congrArg Fin.val (π₂.injective h); dsimp only [c2] at hv; omega
    have h2opt : c2 2 = c1 2 ∨ c2 2 = c1 3 := by
      rcases hm2 with h | h | h | h | h
      · rw [← hc0] at h; exact absurd h (hc2_ne 2 0 (by omega) (by omega) (by omega))
      · rw [← hc1] at h; exact absurd h (hc2_ne 2 1 (by omega) (by omega) (by omega))
      · exact Or.inl h
      · exact Or.inr h
      · rw [← hc4] at h; exact absurd h (hc2_ne 2 4 (by omega) (by omega) (by omega))
    have h3opt : c2 3 = c1 2 ∨ c2 3 = c1 3 := by
      rcases hm3 with h | h | h | h | h
      · rw [← hc0] at h; exact absurd h (hc2_ne 3 0 (by omega) (by omega) (by omega))
      · rw [← hc1] at h; exact absurd h (hc2_ne 3 1 (by omega) (by omega) (by omega))
      · exact Or.inl h
      · exact Or.inr h
      · rw [← hc4] at h; exact absurd h (hc2_ne 3 4 (by omega) (by omega) (by omega))
    rcases h2opt with h2 | h2 <;> rcases h3opt with h3 | h3
    · exfalso; exact hc2_ne 2 3 (by omega) (by omega) (by omega) (h2.trans h3.symm)
    · exact ⟨h2, h3⟩
    · exfalso
      rw [hc0, hc1, hc4, h2, h3] at hTeq
      exact pentDiag_diff (c1 0) (c1 4) (c1 1) (c1 2) (c1 3)
        (hc_ne 0 4 (by omega) (by omega) (by omega)) (hc_ne 0 1 (by omega) (by omega) (by omega))
        (hc_ne 0 2 (by omega) (by omega) (by omega)) (hc_ne 0 3 (by omega) (by omega) (by omega))
        (hc_ne 4 1 (by omega) (by omega) (by omega)) (hc_ne 4 2 (by omega) (by omega) (by omega))
        (hc_ne 4 3 (by omega) (by omega) (by omega)) (hc_ne 1 2 (by omega) (by omega) (by omega))
        (hc_ne 1 3 (by omega) (by omega) (by omega)) (hc_ne 2 3 (by omega) (by omega) (by omega)) hTeq
    · exfalso; exact hc2_ne 2 3 (by omega) (by omega) (by omega) (h2.trans h3.symm)
  refine ⟨(i1.val + 5 - i2.val) % 5, fun j => ?_⟩
  set k := (j.val + 5 - i2.val) % 5
  have hk : k < 5 := Nat.mod_lt _ (by omega)
  have hjeq : j = ⟨(i2.val + k) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp [k]; omega
  have hkeq : (⟨(j.val + (i1.val + 5 - i2.val) % 5) % 5, Nat.mod_lt _ (Fin.pos j)⟩ : Fin 5) =
      ⟨(i1.val + k) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp [k]; omega
  rw [hkeq, hjeq]
  change c2 k = c1 k
  interval_cases k
  · exact hc0
  · exact hc1
  · exact h23.1
  · exact h23.2
  · exact hc4

/-- Explicit 3-symbol protocol for `6C3E` (Proposition 7)! -/
private def proto6C3E (x L R : Fin 6) : Fin 3 :=
  let a := (L.val + 6 - x.val) % 6
  let b := (R.val + 6 - x.val) % 6
  if b = 3 then 2
  else
    let v : Fin 3 := if 2 * a + 3 * b < 15 then 0 else 1
    if x.val % 2 = 0 then v else if v = 0 then 1 else 0

private def hist6C3E (x R u v w L : Fin 6) : ℕ × ℕ × ℕ :=
  let c0 := proto6C3E x L R
  let c1 := proto6C3E R x u
  let c2 := proto6C3E u R v
  let c3 := proto6C3E v u w
  let c4 := proto6C3E w v L
  let c5 := proto6C3E L w x
  let cnt (k : Fin 3) :=
    (if c0 = k then 1 else 0) + (if c1 = k then 1 else 0) + (if c2 = k then 1 else 0) +
    (if c3 = k then 1 else 0) + (if c4 = k then 1 else 0) + (if c5 = k then 1 else 0)
  (cnt 0, cnt 1, cnt 2)

/-- Kernel-decidable check: for every valid local view `(x, L, R)` and any two distinct orderings
    `(u, v, w)` vs `(u', v', w')` of the remaining 3 sages, `hist6C3E` differs!
    Only checks 120 views × 6 permutations = 720 cases (fast in kernel `decide`!). -/
private lemma hist6C3E_distinct :
    ∀ x L R u v w : Fin 6,
      x ≠ L → x ≠ R → x ≠ u → x ≠ v → x ≠ w →
      L ≠ R → L ≠ u → L ≠ v → L ≠ w →
      R ≠ u → R ≠ v → R ≠ w →
      u ≠ v → u ≠ w → v ≠ w →
      hist6C3E x R u v w L ≠ hist6C3E x R u w v L ∧
      hist6C3E x R u v w L ≠ hist6C3E x R v u w L ∧
      hist6C3E x R u v w L ≠ hist6C3E x R v w u L ∧
      hist6C3E x R u v w L ≠ hist6C3E x R w u v L ∧
      hist6C3E x R u v w L ≠ hist6C3E x R w v u L := by
  decide

private lemma solvable_6C3E : SolvableCircE 6 3 := by
  refine ⟨proto6C3E, fun π₁ π₂ hcnt x hL hR => ?_⟩
  set i1 := π₁.symm x; set i2 := π₂.symm x
  let c1 (k : ℕ) : Fin 6 := π₁ ⟨(i1.val + k) % 6, Nat.mod_lt _ (by omega)⟩
  let c2 (k : ℕ) : Fin 6 := π₂ ⟨(i2.val + k) % 6, Nat.mod_lt _ (by omega)⟩
  have hhist : ∀ (π : Equiv.Perm (Fin 6)) (i0 : Fin 6),
      (slipCounts (fun i => proto6C3E (π i) (leftNeighborCirc π i) (rightNeighborCirc π i)) 0,
       slipCounts (fun i => proto6C3E (π i) (leftNeighborCirc π i) (rightNeighborCirc π i)) 1,
       slipCounts (fun i => proto6C3E (π i) (leftNeighborCirc π i) (rightNeighborCirc π i)) 2) =
      hist6C3E (π i0)
        (π ⟨(i0.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)
        (π ⟨(i0.val + 2) % 6, Nat.mod_lt _ (by omega)⟩)
        (π ⟨(i0.val + 3) % 6, Nat.mod_lt _ (by omega)⟩)
        (π ⟨(i0.val + 4) % 6, Nat.mod_lt _ (by omega)⟩)
        (π ⟨(i0.val + 5) % 6, Nat.mod_lt _ (by omega)⟩) := by
    intro π i0
    have hcnt_k : ∀ k : Fin 3,
        slipCounts (fun i => proto6C3E (π i) (leftNeighborCirc π i) (rightNeighborCirc π i)) k =
        (if proto6C3E (π i0) (π ⟨(i0.val + 5) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = k then 1 else 0) +
        (if proto6C3E (π ⟨(i0.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (π i0) (π ⟨(i0.val + 2) % 6, Nat.mod_lt _ (by omega)⟩) = k then 1 else 0) +
        (if proto6C3E (π ⟨(i0.val + 2) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 3) % 6, Nat.mod_lt _ (by omega)⟩) = k then 1 else 0) +
        (if proto6C3E (π ⟨(i0.val + 3) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 2) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 4) % 6, Nat.mod_lt _ (by omega)⟩) = k then 1 else 0) +
        (if proto6C3E (π ⟨(i0.val + 4) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 3) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 5) % 6, Nat.mod_lt _ (by omega)⟩) = k then 1 else 0) +
        (if proto6C3E (π ⟨(i0.val + 5) % 6, Nat.mod_lt _ (by omega)⟩) (π ⟨(i0.val + 4) % 6, Nat.mod_lt _ (by omega)⟩) (π i0) = k then 1 else 0) := by
      intro k
      unfold slipCounts; rw [Finset.card_filter]
      let eShift : Fin 6 ≃ Fin 6 :=
        { toFun := fun m => ⟨(i0.val + m.val) % 6, Nat.mod_lt _ (by omega)⟩
          invFun := fun j => ⟨(j.val + 6 - i0.val) % 6, Nat.mod_lt _ (by omega)⟩
          left_inv := fun m => by ext; dsimp only; omega
          right_inv := fun j => by ext; dsimp only; omega }
      have hshift : (∑ j : Fin 6, if proto6C3E (π j) (leftNeighborCirc π j) (rightNeighborCirc π j) = k then 1 else 0) =
          ∑ m : Fin 6, if proto6C3E (π (eShift m)) (leftNeighborCirc π (eShift m)) (rightNeighborCirc π (eShift m)) = k then 1 else 0 :=
        (Fintype.sum_equiv eShift _ _ fun _ => rfl).symm
      rw [hshift, Fin.sum_univ_six]
      have hL_eq : ∀ a : ℕ, leftNeighborCirc π ⟨(i0.val + a) % 6, Nat.mod_lt _ (by omega)⟩ =
          π ⟨(i0.val + (a + 5) % 6) % 6, Nat.mod_lt _ (by omega)⟩ := by
        intro a; unfold leftNeighborCirc; congr 1; ext; dsimp only; omega
      have hR_eq : ∀ a : ℕ, rightNeighborCirc π ⟨(i0.val + a) % 6, Nat.mod_lt _ (by omega)⟩ =
          π ⟨(i0.val + (a + 1) % 6) % 6, Nat.mod_lt _ (by omega)⟩ := by
        intro a; unfold rightNeighborCirc; congr 1; ext; dsimp only; omega
      have h0_eq : (⟨(i0.val + 0) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = i0 := by ext; dsimp only; omega
      dsimp only [eShift, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
      change (if proto6C3E (π ⟨(i0.val + 0) % 6, _⟩) (leftNeighborCirc π ⟨(i0.val + 0) % 6, _⟩) (rightNeighborCirc π ⟨(i0.val + 0) % 6, _⟩) = k then 1 else 0) +
             (if proto6C3E (π ⟨(i0.val + 1) % 6, _⟩) (leftNeighborCirc π ⟨(i0.val + 1) % 6, _⟩) (rightNeighborCirc π ⟨(i0.val + 1) % 6, _⟩) = k then 1 else 0) +
             (if proto6C3E (π ⟨(i0.val + 2) % 6, _⟩) (leftNeighborCirc π ⟨(i0.val + 2) % 6, _⟩) (rightNeighborCirc π ⟨(i0.val + 2) % 6, _⟩) = k then 1 else 0) +
             (if proto6C3E (π ⟨(i0.val + 3) % 6, _⟩) (leftNeighborCirc π ⟨(i0.val + 3) % 6, _⟩) (rightNeighborCirc π ⟨(i0.val + 3) % 6, _⟩) = k then 1 else 0) +
             (if proto6C3E (π ⟨(i0.val + 4) % 6, _⟩) (leftNeighborCirc π ⟨(i0.val + 4) % 6, _⟩) (rightNeighborCirc π ⟨(i0.val + 4) % 6, _⟩) = k then 1 else 0) +
             (if proto6C3E (π ⟨(i0.val + 5) % 6, _⟩) (leftNeighborCirc π ⟨(i0.val + 5) % 6, _⟩) (rightNeighborCirc π ⟨(i0.val + 5) % 6, _⟩) = k then 1 else 0) = _
      simp only [hL_eq, hR_eq]; simp only [Nat.reduceAdd, Nat.reduceMod, h0_eq]
    dsimp only [hist6C3E]
    rw [hcnt_k 0, hcnt_k 1, hcnt_k 2]
  have hc0 : c2 0 = c1 0 := by
    simp only [c1, c2, add_zero, Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt]
    exact (π₂.apply_symm_apply x).trans (π₁.apply_symm_apply x).symm
  have hc1 : c2 1 = c1 1 := hR.symm
  have hc5 : c2 5 = c1 5 := by simpa [c1, c2, leftNeighborCirc] using hL.symm
  have hheq : hist6C3E (c1 0) (c1 1) (c1 2) (c1 3) (c1 4) (c1 5) =
              hist6C3E (c1 0) (c1 1) (c2 2) (c2 3) (c2 4) (c1 5) := by
    have h1 := hhist π₁ i1; have h2 := hhist π₂ i2
    rw [hcnt] at h1
    have := h1.symm.trans h2
    have hc0' : π₂ i2 = π₁ i1 := (π₂.apply_symm_apply x).trans (π₁.apply_symm_apply x).symm
    simpa [c1, c2, Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt, hc0', hc1, hc5] using this
  have hc1_ne : ∀ a b : ℕ, a < 6 → b < 6 → a ≠ b → c1 a ≠ c1 b := by
    intro a b ha hb hab h; have hv := congrArg Fin.val (π₁.injective h); dsimp only [c1] at hv; omega
  have hc2_ne : ∀ a b : ℕ, a < 6 → b < 6 → a ≠ b → c2 a ≠ c2 b := by
    intro a b ha hb hab h; have hv := congrArg Fin.val (π₂.injective h); dsimp only [c2] at hv; omega
  have hmem : ∀ k : ℕ, k = 2 ∨ k = 3 ∨ k = 4 → c2 k = c1 2 ∨ c2 k = c1 3 ∨ c2 k = c1 4 := by
    intro k hk
    have hu : ({c1 0, c1 1, c1 2, c1 3, c1 4, c1 5} : Finset (Fin 6)) = Finset.univ := by
      ext z; obtain ⟨j, rfl⟩ := π₁.surjective z
      set m := (j.val + 6 - i1.val) % 6
      have hm : m < 6 := Nat.mod_lt _ (by omega)
      have hj : j = ⟨(i1.val + m) % 6, Nat.mod_lt _ (by omega)⟩ := by ext; simp [m]; omega
      rw [hj]; interval_cases m <;> simp [c1]
    have hmc : c2 k ∈ ({c1 0, c1 1, c1 2, c1 3, c1 4, c1 5} : Finset (Fin 6)) := by rw [hu]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmc
    rcases hmc with h | h | h | h | h | h
    · rw [← hc0] at h; exact absurd h (hc2_ne k 0 (by omega) (by omega) (by omega))
    · rw [← hc1] at h; exact absurd h (hc2_ne k 1 (by omega) (by omega) (by omega))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [← hc5] at h; exact absurd h (hc2_ne k 5 (by omega) (by omega) (by omega))
  have hdist := hist6C3E_distinct (c1 0) (c1 5) (c1 1) (c1 2) (c1 3) (c1 4)
    (hc1_ne 0 5 (by omega) (by omega) (by omega)) (hc1_ne 0 1 (by omega) (by omega) (by omega))
    (hc1_ne 0 2 (by omega) (by omega) (by omega)) (hc1_ne 0 3 (by omega) (by omega) (by omega))
    (hc1_ne 0 4 (by omega) (by omega) (by omega)) (hc1_ne 5 1 (by omega) (by omega) (by omega))
    (hc1_ne 5 2 (by omega) (by omega) (by omega)) (hc1_ne 5 3 (by omega) (by omega) (by omega))
    (hc1_ne 5 4 (by omega) (by omega) (by omega)) (hc1_ne 1 2 (by omega) (by omega) (by omega))
    (hc1_ne 1 3 (by omega) (by omega) (by omega)) (hc1_ne 1 4 (by omega) (by omega) (by omega))
    (hc1_ne 2 3 (by omega) (by omega) (by omega)) (hc1_ne 2 4 (by omega) (by omega) (by omega))
    (hc1_ne 3 4 (by omega) (by omega) (by omega))
  have h234 : c2 2 = c1 2 ∧ c2 3 = c1 3 ∧ c2 4 = c1 4 := by
    rcases hmem 2 (Or.inl rfl) with h2 | h2 | h2 <;>
    rcases hmem 3 (Or.inr (Or.inl rfl)) with h3 | h3 | h3 <;>
    rcases hmem 4 (Or.inr (Or.inr rfl)) with h4 | h4 | h4
    all_goals try exact absurd (h2.trans h3.symm) (hc2_ne 2 3 (by omega) (by omega) (by omega))
    all_goals try exact absurd (h2.trans h4.symm) (hc2_ne 2 4 (by omega) (by omega) (by omega))
    all_goals try exact absurd (h3.trans h4.symm) (hc2_ne 3 4 (by omega) (by omega) (by omega))
    · exact ⟨h2, h3, h4⟩
    · rw [h2, h3, h4] at hheq; exact absurd hheq hdist.1
    · rw [h2, h3, h4] at hheq; exact absurd hheq hdist.2.1
    · rw [h2, h3, h4] at hheq; exact absurd hheq hdist.2.2.1
    · rw [h2, h3, h4] at hheq; exact absurd hheq hdist.2.2.2.1
    · rw [h2, h3, h4] at hheq; exact absurd hheq hdist.2.2.2.2
  refine ⟨(i1.val + 6 - i2.val) % 6, fun j => ?_⟩
  set k := (j.val + 6 - i2.val) % 6
  have hk : k < 6 := Nat.mod_lt _ (by omega)
  have hjeq : j = ⟨(i2.val + k) % 6, Nat.mod_lt _ (by omega)⟩ := by ext; simp [k]; omega
  have hkeq : (⟨(j.val + (i1.val + 6 - i2.val) % 6) % 6, Nat.mod_lt _ (Fin.pos j)⟩ : Fin 6) =
      ⟨(i1.val + k) % 6, Nat.mod_lt _ (by omega)⟩ := by ext; simp [k]; omega
  rw [hkeq, hjeq]
  change c2 k = c1 k
  interval_cases k
  · exact hc0
  · exact hc1
  · exact h234.1
  · exact h234.2.1
  · exact h234.2.2
  · exact hc5

/-! ### Part 6: Explicit Protocols for `5R4E` and `5R3L` (Proposition 8, Appendices A & B) -/

private def proto5R4E (x : Fin 5) (L R : Option (Fin 5)) : Fin 4 :=
  match x.val, L, R with
  | 0, none, some 1 => 0 | 0, none, some 2 => 0 | 0, none, some 3 => 1 | 0, none, some 4 => 1
  | 0, some 1, none => 3 | 0, some 1, some 2 => 0 | 0, some 1, some 3 => 3 | 0, some 1, some 4 => 1
  | 0, some 2, none => 2 | 0, some 2, some 1 => 2 | 0, some 2, some 3 => 3 | 0, some 2, some 4 => 2
  | 0, some 3, none => 0 | 0, some 3, some 1 => 0 | 0, some 3, some 2 => 3 | 0, some 3, some 4 => 2
  | 0, some 4, none => 1 | 0, some 4, some 1 => 2 | 0, some 4, some 2 => 2 | 0, some 4, some 3 => 3
  | 1, none, some 0 => 2 | 1, none, some 2 => 1 | 1, none, some 3 => 0 | 1, none, some 4 => 1
  | 1, some 0, none => 0 | 1, some 0, some 2 => 3 | 1, some 0, some 3 => 2 | 1, some 0, some 4 => 2
  | 1, some 2, none => 0 | 1, some 2, some 0 => 3 | 1, some 2, some 3 => 1 | 1, some 2, some 4 => 1
  | 1, some 3, none => 1 | 1, some 3, some 0 => 2 | 1, some 3, some 2 => 1 | 1, some 3, some 4 => 1
  | 1, some 4, none => 2 | 1, some 4, some 0 => 0 | 1, some 4, some 2 => 2 | 1, some 4, some 3 => 3
  | 2, none, some 0 => 2 | 2, none, some 1 => 1 | 2, none, some 3 => 3 | 2, none, some 4 => 0
  | 2, some 0, none => 2 | 2, some 0, some 1 => 3 | 2, some 0, some 3 => 0 | 2, some 0, some 4 => 2
  | 2, some 1, none => 1 | 2, some 1, some 0 => 0 | 2, some 1, some 3 => 3 | 2, some 1, some 4 => 3
  | 2, some 3, none => 2 | 2, some 3, some 0 => 3 | 2, some 3, some 1 => 0 | 2, some 3, some 4 => 2
  | 2, some 4, none => 2 | 2, some 4, some 0 => 3 | 2, some 4, some 1 => 0 | 2, some 4, some 3 => 0
  | 3, none, some 0 => 2 | 3, none, some 1 => 2 | 3, none, some 2 => 1 | 3, none, some 4 => 0
  | 3, some 0, none => 3 | 3, some 0, some 1 => 0 | 3, some 0, some 2 => 2 | 3, some 0, some 4 => 0
  | 3, some 1, none => 2 | 3, some 1, some 0 => 1 | 3, some 1, some 2 => 3 | 3, some 1, some 4 => 1
  | 3, some 2, none => 0 | 3, some 2, some 0 => 0 | 3, some 2, some 1 => 1 | 3, some 2, some 4 => 3
  | 3, some 4, none => 1 | 3, some 4, some 0 => 1 | 3, some 4, some 1 => 0 | 3, some 4, some 2 => 3
  | 4, none, some 0 => 3 | 4, none, some 1 => 2 | 4, none, some 2 => 2 | 4, none, some 3 => 0
  | 4, some 0, none => 2 | 4, some 0, some 1 => 3 | 4, some 0, some 2 => 2 | 4, some 0, some 3 => 0
  | 4, some 1, none => 0 | 4, some 1, some 0 => 1 | 4, some 1, some 2 => 2 | 4, some 1, some 3 => 0
  | 4, some 2, none => 2 | 4, some 2, some 0 => 1 | 4, some 2, some 1 => 3 | 4, some 2, some 3 => 1
  | 4, some 3, none => 3 | 4, some 3, some 0 => 1 | 4, some 3, some 1 => 1 | 4, some 3, some 2 => 0
  | _, _, _ => 0

private def hist5R4E (a b c d e : Fin 5) : ℕ × ℕ × ℕ × ℕ :=
  let s0 := proto5R4E a none (some b)
  let s1 := proto5R4E b (some a) (some c)
  let s2 := proto5R4E c (some b) (some d)
  let s3 := proto5R4E d (some c) (some e)
  let s4 := proto5R4E e (some d) none
  let cnt (k : Fin 4) :=
    (if s0 = k then 1 else 0) + (if s1 = k then 1 else 0) + (if s2 = k then 1 else 0) +
    (if s3 = k then 1 else 0) + (if s4 = k then 1 else 0)
  (cnt 0, cnt 1, cnt 2, cnt 3)

-- Check all 6 compatible rows for each end view (`a b [c d e]` and `[a b c] d e`) and interior view (`a b c` at pos 1,2,3 with `{d,e}`)!
private lemma hist5R4E_endL :
    ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      hist5R4E a b c d e ≠ hist5R4E a b c e d ∧
      hist5R4E a b c d e ≠ hist5R4E a b d c e ∧
      hist5R4E a b c d e ≠ hist5R4E a b d e c ∧
      hist5R4E a b c d e ≠ hist5R4E a b e c d ∧
      hist5R4E a b c d e ≠ hist5R4E a b e d c := by decide

private lemma hist5R4E_endR :
    ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      hist5R4E a b c d e ≠ hist5R4E a c b d e ∧
      hist5R4E a b c d e ≠ hist5R4E b a c d e ∧
      hist5R4E a b c d e ≠ hist5R4E b c a d e ∧
      hist5R4E a b c d e ≠ hist5R4E c a b d e ∧
      hist5R4E a b c d e ≠ hist5R4E c b a d e := by decide

private lemma hist5R4E_mid1 :
    ∀ l x r u v : Fin 5,
      l ≠ x → l ≠ r → l ≠ u → l ≠ v → x ≠ r → x ≠ u → x ≠ v → r ≠ u → r ≠ v → u ≠ v →
      hist5R4E l x r u v ≠ hist5R4E l x r v u ∧
      hist5R4E l x r u v ≠ hist5R4E u l x r v ∧
      hist5R4E l x r u v ≠ hist5R4E v l x r u ∧
      hist5R4E l x r u v ≠ hist5R4E u v l x r ∧
      hist5R4E l x r u v ≠ hist5R4E v u l x r := by decide

private lemma hist5R4E_mid2a :
    ∀ l x r u v : Fin 5,
      l ≠ x → l ≠ r → l ≠ u → l ≠ v → x ≠ r → x ≠ u → x ≠ v → r ≠ u → r ≠ v → u ≠ v →
      hist5R4E u l x r v ≠ hist5R4E v l x r u := by decide

private lemma hist5R4E_mid2b :
    ∀ l x r u v : Fin 5,
      l ≠ x → l ≠ r → l ≠ u → l ≠ v → x ≠ r → x ≠ u → x ≠ v → r ≠ u → r ≠ v → u ≠ v →
      hist5R4E u l x r v ≠ hist5R4E u v l x r := by decide

private lemma hist5R4E_mid2c :
    ∀ l x r u v : Fin 5,
      l ≠ x → l ≠ r → l ≠ u → l ≠ v → x ≠ r → x ≠ u → x ≠ v → r ≠ u → r ≠ v → u ≠ v →
      hist5R4E u l x r v ≠ hist5R4E v u l x r := by decide

private lemma hist5R4E_mid2d :
    ∀ l x r u v : Fin 5,
      l ≠ x → l ≠ r → l ≠ u → l ≠ v → x ≠ r → x ≠ u → x ≠ v → r ≠ u → r ≠ v → u ≠ v →
      hist5R4E u v l x r ≠ hist5R4E v u l x r := by decide

private lemma hist5R4E_mid :
    ∀ l x r u v : Fin 5,
      l ≠ x → l ≠ r → l ≠ u → l ≠ v → x ≠ r → x ≠ u → x ≠ v → r ≠ u → r ≠ v → u ≠ v →
      hist5R4E l x r u v ≠ hist5R4E l x r v u ∧
      hist5R4E l x r u v ≠ hist5R4E u l x r v ∧
      hist5R4E l x r u v ≠ hist5R4E v l x r u ∧
      hist5R4E l x r u v ≠ hist5R4E u v l x r ∧
      hist5R4E l x r u v ≠ hist5R4E v u l x r ∧
      hist5R4E u l x r v ≠ hist5R4E v l x r u ∧
      hist5R4E u l x r v ≠ hist5R4E u v l x r ∧
      hist5R4E u l x r v ≠ hist5R4E v u l x r ∧
      hist5R4E u v l x r ≠ hist5R4E v u l x r := by
  intro l x r u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨a1, a2, a3, a4, a5⟩ := hist5R4E_mid1 l x r u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨a1, a2, a3, a4, a5,
    hist5R4E_mid2a l x r u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
    hist5R4E_mid2b l x r u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
    hist5R4E_mid2c l x r u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
    hist5R4E_mid2d l x r u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩

private lemma solvable_5R4E : SolvableRowE 5 4 := by
  refine ⟨proto5R4E, fun π₁ π₂ hcnt x hL hR => ?_⟩
  have hhist : ∀ π : Equiv.Perm (Fin 5),
      (slipCounts (fun i => proto5R4E (π i) (leftNeighborRow π i) (rightNeighborRow π i)) 0,
       slipCounts (fun i => proto5R4E (π i) (leftNeighborRow π i) (rightNeighborRow π i)) 1,
       slipCounts (fun i => proto5R4E (π i) (leftNeighborRow π i) (rightNeighborRow π i)) 2,
       slipCounts (fun i => proto5R4E (π i) (leftNeighborRow π i) (rightNeighborRow π i)) 3) =
      hist5R4E (π 0) (π 1) (π 2) (π 3) (π 4) := by
    intro π
    have hk : ∀ k : Fin 4,
        slipCounts (fun i => proto5R4E (π i) (leftNeighborRow π i) (rightNeighborRow π i)) k =
        (if proto5R4E (π 0) none (some (π 1)) = k then 1 else 0) +
        (if proto5R4E (π 1) (some (π 0)) (some (π 2)) = k then 1 else 0) +
        (if proto5R4E (π 2) (some (π 1)) (some (π 3)) = k then 1 else 0) +
        (if proto5R4E (π 3) (some (π 2)) (some (π 4)) = k then 1 else 0) +
        (if proto5R4E (π 4) (some (π 3)) none = k then 1 else 0) := by
      intro k; unfold slipCounts; rw [Finset.card_filter, Fin.sum_univ_five]
      simp [leftNeighborRow, rightNeighborRow]
    dsimp only [hist5R4E]; rw [hk 0, hk 1, hk 2, hk 3]
  have hheq : hist5R4E (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4) =
              hist5R4E (π₂ 0) (π₂ 1) (π₂ 2) (π₂ 3) (π₂ 4) := by
    rw [← hhist π₁, ← hhist π₂, hcnt]
  have hmem5 : ∀ (π : Equiv.Perm (Fin 5)) (z : Fin 5),
      z = π 0 ∨ z = π 1 ∨ z = π 2 ∨ z = π 3 ∨ z = π 4 := by
    intro π z; obtain ⟨j, rfl⟩ := π.surjective z; fin_cases j <;> simp
  have hx1 : π₁ (π₁.symm x) = x := π₁.apply_symm_apply x
  have hx2 : π₂ (π₂.symm x) = x := π₂.apply_symm_apply x
  generalize π₁.symm x = i1 at hL hR hx1
  generalize π₂.symm x = i2 at hL hR hx2
  have hneq1 : ∀ a b : Fin 5, a ≠ b → π₁ a ≠ π₁ b := fun _ _ h => π₁.injective.ne h
  have hneq2 : ∀ a b : Fin 5, a ≠ b → π₂ a ≠ π₂ b := fun _ _ h => π₂.injective.ne h
  -- Case split on `(i1, i2)`!
  fin_cases i1 <;> fin_cases i2 <;>
    simp [leftNeighborRow, rightNeighborRow] at hL hR hx1 hx2
  · -- `(0, 0)`
    have h0 : π₂ 0 = π₁ 0 := hx2.trans hx1.symm
    have h1 : π₂ 1 = π₁ 1 := hR.symm
    have hd := hist5R4E_endL (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4)
      (hneq1 0 1 (by decide)) (hneq1 0 2 (by decide)) (hneq1 0 3 (by decide)) (hneq1 0 4 (by decide))
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 3 4 (by decide))
    rcases hmem5 π₁ (π₂ 2) with h2 | h2 | h2 | h2 | h2 <;>
    rcases hmem5 π₁ (π₂ 3) with h3 | h3 | h3 | h3 | h3 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h2.trans h0.symm) (hneq2 2 0 (by decide))
    all_goals try exact absurd (h2.trans h1.symm) (hneq2 2 1 (by decide))
    all_goals try exact absurd (h3.trans h0.symm) (hneq2 3 0 (by decide))
    all_goals try exact absurd (h3.trans h1.symm) (hneq2 3 1 (by decide))
    all_goals try exact absurd (h4.trans h0.symm) (hneq2 4 0 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h2.trans h3.symm) (hneq2 2 3 (by decide))
    all_goals try exact absurd (h2.trans h4.symm) (hneq2 2 4 (by decide))
    all_goals try exact absurd (h3.trans h4.symm) (hneq2 3 4 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2
  · -- `(1, 1)`
    have h0 : π₂ 0 = π₁ 0 := hL.symm
    have h1 : π₂ 1 = π₁ 1 := hx2.trans hx1.symm
    have h2 : π₂ 2 = π₁ 2 := hR.symm
    have hd := hist5R4E_mid (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4)
      (hneq1 0 1 (by decide)) (hneq1 0 2 (by decide)) (hneq1 0 3 (by decide)) (hneq1 0 4 (by decide))
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 3 4 (by decide))
    rcases hmem5 π₁ (π₂ 3) with h3 | h3 | h3 | h3 | h3 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h3.trans h0.symm) (hneq2 3 0 (by decide))
    all_goals try exact absurd (h3.trans h1.symm) (hneq2 3 1 (by decide))
    all_goals try exact absurd (h3.trans h2.symm) (hneq2 3 2 (by decide))
    all_goals try exact absurd (h4.trans h0.symm) (hneq2 4 0 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h3.trans h4.symm) (hneq2 3 4 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.1
  · -- `(1, 2)`
    exfalso
    have h1 : π₂ 1 = π₁ 0 := hL.symm
    have h2 : π₂ 2 = π₁ 1 := hx2.trans hx1.symm
    have h3 : π₂ 3 = π₁ 2 := hR.symm
    have hd := hist5R4E_mid (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4)
      (hneq1 0 1 (by decide)) (hneq1 0 2 (by decide)) (hneq1 0 3 (by decide)) (hneq1 0 4 (by decide))
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 3 4 (by decide))
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h4.trans h3.symm) (hneq2 4 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.1 hheq
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.2.1 hheq
  · -- `(1, 3)`
    exfalso
    have h2 : π₂ 2 = π₁ 0 := hL.symm
    have h3 : π₂ 3 = π₁ 1 := hx2.trans hx1.symm
    have h4 : π₂ 4 = π₁ 2 := hR.symm
    have hd := hist5R4E_mid (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4)
      (hneq1 0 1 (by decide)) (hneq1 0 2 (by decide)) (hneq1 0 3 (by decide)) (hneq1 0 4 (by decide))
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 3 4 (by decide))
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 1) with h1 | h1 | h1 | h1 | h1
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    all_goals try exact absurd (h1.trans h2.symm) (hneq2 1 2 (by decide))
    all_goals try exact absurd (h1.trans h3.symm) (hneq2 1 3 (by decide))
    all_goals try exact absurd (h1.trans h4.symm) (hneq2 1 4 (by decide))
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.2.2.1 hheq
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.2.2.2.1 hheq
  · -- `(2, 1)`
    exfalso
    have h0 : π₂ 0 = π₁ 1 := hL.symm
    have h1 : π₂ 1 = π₁ 2 := hx2.trans hx1.symm
    have h2 : π₂ 2 = π₁ 3 := hR.symm
    have hd := hist5R4E_mid (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 0) (π₁ 4)
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 0 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 0 (by decide)) (hneq1 2 4 (by decide))
      (hneq1 3 0 (by decide)) (hneq1 3 4 (by decide)) (hneq1 0 4 (by decide))
    rcases hmem5 π₁ (π₂ 3) with h3 | h3 | h3 | h3 | h3 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h3.trans h0.symm) (hneq2 3 0 (by decide))
    all_goals try exact absurd (h3.trans h1.symm) (hneq2 3 1 (by decide))
    all_goals try exact absurd (h3.trans h2.symm) (hneq2 3 2 (by decide))
    all_goals try exact absurd (h4.trans h0.symm) (hneq2 4 0 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h3.trans h4.symm) (hneq2 3 4 (by decide))
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.1 hheq.symm
    · rw [h0, h1, h2, h3, h4] at hheq
      have hd' := hist5R4E_mid (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4) (π₁ 0)
        (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 4 (by decide)) (hneq1 1 0 (by decide))
        (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 2 0 (by decide))
        (hneq1 3 4 (by decide)) (hneq1 3 0 (by decide)) (hneq1 4 0 (by decide))
      exact hd'.2.2.1 hheq.symm
  · -- `(2, 2)`
    have h1 : π₂ 1 = π₁ 1 := hL.symm
    have h2 : π₂ 2 = π₁ 2 := hx2.trans hx1.symm
    have h3 : π₂ 3 = π₁ 3 := hR.symm
    have hd := hist5R4E_mid (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 0) (π₁ 4)
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 0 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 0 (by decide)) (hneq1 2 4 (by decide))
      (hneq1 3 0 (by decide)) (hneq1 3 4 (by decide)) (hneq1 0 4 (by decide))
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h4.trans h3.symm) (hneq2 4 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.1
  · -- `(2, 3)`
    exfalso
    have h2 : π₂ 2 = π₁ 1 := hL.symm
    have h3 : π₂ 3 = π₁ 2 := hx2.trans hx1.symm
    have h4 : π₂ 4 = π₁ 3 := hR.symm
    have hd := hist5R4E_mid (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 0) (π₁ 4)
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 0 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 0 (by decide)) (hneq1 2 4 (by decide))
      (hneq1 3 0 (by decide)) (hneq1 3 4 (by decide)) (hneq1 0 4 (by decide))
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 1) with h1 | h1 | h1 | h1 | h1
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    all_goals try exact absurd (h1.trans h2.symm) (hneq2 1 2 (by decide))
    all_goals try exact absurd (h1.trans h3.symm) (hneq2 1 3 (by decide))
    all_goals try exact absurd (h1.trans h4.symm) (hneq2 1 4 (by decide))
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.2.2.2.2.2.1 hheq
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.2.2.2.2.2.2.1 hheq
  · -- `(3, 1)`
    exfalso
    have h0 : π₂ 0 = π₁ 2 := hL.symm
    have h1 : π₂ 1 = π₁ 3 := hx2.trans hx1.symm
    have h2 : π₂ 2 = π₁ 4 := hR.symm
    have hd := hist5R4E_mid (π₁ 2) (π₁ 3) (π₁ 4) (π₁ 0) (π₁ 1)
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 2 0 (by decide)) (hneq1 2 1 (by decide))
      (hneq1 3 4 (by decide)) (hneq1 3 0 (by decide)) (hneq1 3 1 (by decide))
      (hneq1 4 0 (by decide)) (hneq1 4 1 (by decide)) (hneq1 0 1 (by decide))
    rcases hmem5 π₁ (π₂ 3) with h3 | h3 | h3 | h3 | h3 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h3.trans h0.symm) (hneq2 3 0 (by decide))
    all_goals try exact absurd (h3.trans h1.symm) (hneq2 3 1 (by decide))
    all_goals try exact absurd (h3.trans h2.symm) (hneq2 3 2 (by decide))
    all_goals try exact absurd (h4.trans h0.symm) (hneq2 4 0 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h3.trans h4.symm) (hneq2 3 4 (by decide))
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.2.2.1 hheq.symm
    · rw [h0, h1, h2, h3, h4] at hheq
      have hd' := hist5R4E_mid (π₁ 2) (π₁ 3) (π₁ 4) (π₁ 1) (π₁ 0)
        (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 2 1 (by decide)) (hneq1 2 0 (by decide))
        (hneq1 3 4 (by decide)) (hneq1 3 1 (by decide)) (hneq1 3 0 (by decide))
        (hneq1 4 1 (by decide)) (hneq1 4 0 (by decide)) (hneq1 1 0 (by decide))
      exact hd'.2.2.2.2.1 hheq.symm
  · -- `(3, 2)`
    exfalso
    have h1 : π₂ 1 = π₁ 2 := hL.symm
    have h2 : π₂ 2 = π₁ 3 := hx2.trans hx1.symm
    have h3 : π₂ 3 = π₁ 4 := hR.symm
    have hd := hist5R4E_mid (π₁ 2) (π₁ 3) (π₁ 4) (π₁ 0) (π₁ 1)
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 2 0 (by decide)) (hneq1 2 1 (by decide))
      (hneq1 3 4 (by decide)) (hneq1 3 0 (by decide)) (hneq1 3 1 (by decide))
      (hneq1 4 0 (by decide)) (hneq1 4 1 (by decide)) (hneq1 0 1 (by decide))
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h4.trans h3.symm) (hneq2 4 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    · rw [h0, h1, h2, h3, h4] at hheq; exact hd.2.2.2.2.2.2.1 hheq.symm
    · rw [h0, h1, h2, h3, h4] at hheq
      have hd' := hist5R4E_mid (π₁ 2) (π₁ 3) (π₁ 4) (π₁ 1) (π₁ 0)
        (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 2 1 (by decide)) (hneq1 2 0 (by decide))
        (hneq1 3 4 (by decide)) (hneq1 3 1 (by decide)) (hneq1 3 0 (by decide))
        (hneq1 4 1 (by decide)) (hneq1 4 0 (by decide)) (hneq1 1 0 (by decide))
      exact hd'.2.2.2.2.2.2.2.1 hheq.symm
  · -- `(3, 3)`
    have h2 : π₂ 2 = π₁ 2 := hL.symm
    have h3 : π₂ 3 = π₁ 3 := hx2.trans hx1.symm
    have h4 : π₂ 4 = π₁ 4 := hR.symm
    have hd := hist5R4E_mid (π₁ 2) (π₁ 3) (π₁ 4) (π₁ 0) (π₁ 1)
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 2 0 (by decide)) (hneq1 2 1 (by decide))
      (hneq1 3 4 (by decide)) (hneq1 3 0 (by decide)) (hneq1 3 1 (by decide))
      (hneq1 4 0 (by decide)) (hneq1 4 1 (by decide)) (hneq1 0 1 (by decide))
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 1) with h1 | h1 | h1 | h1 | h1
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    all_goals try exact absurd (h1.trans h2.symm) (hneq2 1 2 (by decide))
    all_goals try exact absurd (h1.trans h3.symm) (hneq2 1 3 (by decide))
    all_goals try exact absurd (h1.trans h4.symm) (hneq2 1 4 (by decide))
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.2.2.2
  · -- `(4, 4)`
    have h3 : π₂ 3 = π₁ 3 := hL.symm
    have h4 : π₂ 4 = π₁ 4 := hx2.trans hx1.symm
    have hd := hist5R4E_endR (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4)
      (hneq1 0 1 (by decide)) (hneq1 0 2 (by decide)) (hneq1 0 3 (by decide)) (hneq1 0 4 (by decide))
      (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 4 (by decide))
      (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 3 4 (by decide))
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 1) with h1 | h1 | h1 | h1 | h1 <;>
    rcases hmem5 π₁ (π₂ 2) with h2 | h2 | h2 | h2 | h2
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    all_goals try exact absurd (h1.trans h3.symm) (hneq2 1 3 (by decide))
    all_goals try exact absurd (h1.trans h4.symm) (hneq2 1 4 (by decide))
    all_goals try exact absurd (h2.trans h3.symm) (hneq2 2 3 (by decide))
    all_goals try exact absurd (h2.trans h4.symm) (hneq2 2 4 (by decide))
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h1.trans h2.symm) (hneq2 1 2 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2

/-- Explicit 3-symbol protocol for `5R3L` (Appendix B)! -/
private def F1_5R3L (x R : Fin 5) : Fin 3 :=
  match x.val, R.val with
  | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 2
  | 1, 0 => 1 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 2
  | 2, 0 => 2 | 2, 1 => 2 | 2, 3 => 1 | 2, 4 => 1
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 0 | 3, 4 => 1
  | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0
  | _, _ => 0

private def F5_5R3L (x L : Fin 5) : Fin 3 :=
  match x.val, L.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 0
  | 1, 0 => 0 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => 0
  | 2, 0 => 2 | 2, 1 => 1 | 2, 3 => 0 | 2, 4 => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0 | 3, 4 => 1
  | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 0
  | _, _ => 0

private def F2_5R3L (x L R : Fin 5) : Fin 3 :=
  match x.val, L.val, R.val with
  | 0, 1, 2 => 0 | 0, 1, 3 => 2 | 0, 1, 4 => 2 | 0, 2, 1 => 0 | 0, 2, 3 => 2 | 0, 2, 4 => 0
  | 0, 3, 1 => 2 | 0, 3, 2 => 2 | 0, 3, 4 => 1 | 0, 4, 1 => 2 | 0, 4, 2 => 1 | 0, 4, 3 => 0
  | 1, 0, 2 => 1 | 1, 0, 3 => 0 | 1, 0, 4 => 1 | 1, 2, 0 => 1 | 1, 2, 3 => 0 | 1, 2, 4 => 2
  | 1, 3, 0 => 1 | 1, 3, 2 => 0 | 1, 3, 4 => 1 | 1, 4, 0 => 0 | 1, 4, 2 => 0 | 1, 4, 3 => 1
  | 2, 0, 1 => 2 | 2, 0, 3 => 0 | 2, 0, 4 => 1 | 2, 1, 0 => 0 | 2, 1, 3 => 1 | 2, 1, 4 => 1
  | 2, 3, 0 => 2 | 2, 3, 1 => 1 | 2, 3, 4 => 0 | 2, 4, 0 => 0 | 2, 4, 1 => 0 | 2, 4, 3 => 2
  | 3, 0, 1 => 0 | 3, 0, 2 => 1 | 3, 0, 4 => 0 | 3, 1, 0 => 2 | 3, 1, 2 => 0 | 3, 1, 4 => 2
  | 3, 2, 0 => 2 | 3, 2, 1 => 1 | 3, 2, 4 => 1 | 3, 4, 0 => 0 | 3, 4, 1 => 2 | 3, 4, 2 => 0
  | 4, 0, 1 => 0 | 4, 0, 2 => 2 | 4, 0, 3 => 0 | 4, 1, 0 => 1 | 4, 1, 2 => 0 | 4, 1, 3 => 0
  | 4, 2, 0 => 1 | 4, 2, 1 => 1 | 4, 2, 3 => 0 | 4, 3, 0 => 1 | 4, 3, 1 => 2 | 4, 3, 2 => 1
  | _, _, _ => 0

private def F3_5R3L (x L R : Fin 5) : Fin 3 :=
  match x.val, L.val, R.val with
  | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 1, 4 => 1 | 0, 2, 1 => 0 | 0, 2, 3 => 2 | 0, 2, 4 => 1
  | 0, 3, 1 => 1 | 0, 3, 2 => 2 | 0, 3, 4 => 2 | 0, 4, 1 => 0 | 0, 4, 2 => 2 | 0, 4, 3 => 2
  | 1, 0, 2 => 1 | 1, 0, 3 => 2 | 1, 0, 4 => 2 | 1, 2, 0 => 0 | 1, 2, 3 => 0 | 1, 2, 4 => 1
  | 1, 3, 0 => 1 | 1, 3, 2 => 1 | 1, 3, 4 => 2 | 1, 4, 0 => 2 | 1, 4, 2 => 2 | 1, 4, 3 => 0
  | 2, 0, 1 => 2 | 2, 0, 3 => 1 | 2, 0, 4 => 0 | 2, 1, 0 => 0 | 2, 1, 3 => 0 | 2, 1, 4 => 1
  | 2, 3, 0 => 1 | 2, 3, 1 => 1 | 2, 3, 4 => 0 | 2, 4, 0 => 1 | 2, 4, 1 => 1 | 2, 4, 3 => 2
  | 3, 0, 1 => 1 | 3, 0, 2 => 0 | 3, 0, 4 => 2 | 3, 1, 0 => 0 | 3, 1, 2 => 1 | 3, 1, 4 => 2
  | 3, 2, 0 => 1 | 3, 2, 1 => 2 | 3, 2, 4 => 1 | 3, 4, 0 => 0 | 3, 4, 1 => 0 | 3, 4, 2 => 2
  | 4, 0, 1 => 2 | 4, 0, 2 => 2 | 4, 0, 3 => 1 | 4, 1, 0 => 2 | 4, 1, 2 => 2 | 4, 1, 3 => 1
  | 4, 2, 0 => 2 | 4, 2, 1 => 2 | 4, 2, 3 => 1 | 4, 3, 0 => 1 | 4, 3, 1 => 0 | 4, 3, 2 => 2
  | _, _, _ => 0

private def F4_5R3L (x L R : Fin 5) : Fin 3 :=
  match x.val, L.val, R.val with
  | 0, 1, 2 => 1 | 0, 1, 3 => 1 | 0, 1, 4 => 0 | 0, 2, 1 => 0 | 0, 2, 3 => 0 | 0, 2, 4 => 2
  | 0, 3, 1 => 1 | 0, 3, 2 => 0 | 0, 3, 4 => 0 | 0, 4, 1 => 2 | 0, 4, 2 => 0 | 0, 4, 3 => 1
  | 1, 0, 2 => 1 | 1, 0, 3 => 1 | 1, 0, 4 => 1 | 1, 2, 0 => 2 | 1, 2, 3 => 1 | 1, 2, 4 => 2
  | 1, 3, 0 => 0 | 1, 3, 2 => 2 | 1, 3, 4 => 2 | 1, 4, 0 => 0 | 1, 4, 2 => 2 | 1, 4, 3 => 2
  | 2, 0, 1 => 1 | 2, 0, 3 => 2 | 2, 0, 4 => 1 | 2, 1, 0 => 0 | 2, 1, 3 => 2 | 2, 1, 4 => 1
  | 2, 3, 0 => 0 | 2, 3, 1 => 1 | 2, 3, 4 => 0 | 2, 4, 0 => 2 | 2, 4, 1 => 2 | 2, 4, 3 => 1
  | 3, 0, 1 => 2 | 3, 0, 2 => 1 | 3, 0, 4 => 2 | 3, 1, 0 => 0 | 3, 1, 2 => 2 | 3, 1, 4 => 1
  | 3, 2, 0 => 2 | 3, 2, 1 => 2 | 3, 2, 4 => 0 | 3, 4, 0 => 2 | 3, 4, 1 => 0 | 3, 4, 2 => 1
  | 4, 0, 1 => 0 | 4, 0, 2 => 2 | 4, 0, 3 => 2 | 4, 1, 0 => 0 | 4, 1, 2 => 2 | 4, 1, 3 => 1
  | 4, 2, 0 => 0 | 4, 2, 1 => 0 | 4, 2, 3 => 1 | 4, 3, 0 => 1 | 4, 3, 1 => 1 | 4, 3, 2 => 0
  | _, _, _ => 0

private def proto5R3L (i x : Fin 5) (L R : Option (Fin 5)) : Fin 3 :=
  match i.val, L, R with
  | 0, _, some r => F1_5R3L x r
  | 1, some l, some r => F2_5R3L x l r
  | 2, some l, some r => F3_5R3L x l r
  | 3, some l, some r => F4_5R3L x l r
  | 4, some l, _ => F5_5R3L x l
  | _, _, _ => 0

private def hist5R3L (a b c d e : Fin 5) : ℕ × ℕ × ℕ :=
  let s0 := F1_5R3L a b
  let s1 := F2_5R3L b a c
  let s2 := F3_5R3L c b d
  let s3 := F4_5R3L d c e
  let s4 := F5_5R3L e d
  let cnt (k : Fin 3) :=
    (if s0 = k then 1 else 0) + (if s1 = k then 1 else 0) + (if s2 = k then 1 else 0) +
    (if s3 = k then 1 else 0) + (if s4 = k then 1 else 0)
  (cnt 0, cnt 1, cnt 2)

private lemma hist5R3L_ok :
    ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      -- End 0 (`a, b` fixed -> 5 other permutations of `c, d, e`)
      hist5R3L a b c d e ≠ hist5R3L a b c e d ∧
      hist5R3L a b c d e ≠ hist5R3L a b d c e ∧
      hist5R3L a b c d e ≠ hist5R3L a b d e c ∧
      hist5R3L a b c d e ≠ hist5R3L a b e c d ∧
      hist5R3L a b c d e ≠ hist5R3L a b e d c ∧
      -- Interior 2 (`b, c, d` fixed -> swap `a, e`)
      hist5R3L a b c d e ≠ hist5R3L e b c d a ∧
      -- Interior 3 (`c, d, e` fixed -> swap `a, b`)
      hist5R3L a b c d e ≠ hist5R3L b a c d e ∧
      -- End 4 (`d, e` fixed -> 5 other permutations of `a, b, c`)
      hist5R3L a b c d e ≠ hist5R3L a c b d e ∧
      hist5R3L a b c d e ≠ hist5R3L b c a d e ∧
      hist5R3L a b c d e ≠ hist5R3L c a b d e ∧
      hist5R3L a b c d e ≠ hist5R3L c b a d e := by decide

private lemma solvable_5R3L : SolvableRowL 5 3 := by
  refine ⟨proto5R3L, fun π₁ π₂ hcnt i hx hL hR => ?_⟩
  have hhist : ∀ π : Equiv.Perm (Fin 5),
      (slipCounts (fun j => proto5R3L j (π j) (leftNeighborRow π j) (rightNeighborRow π j)) 0,
       slipCounts (fun j => proto5R3L j (π j) (leftNeighborRow π j) (rightNeighborRow π j)) 1,
       slipCounts (fun j => proto5R3L j (π j) (leftNeighborRow π j) (rightNeighborRow π j)) 2) =
      hist5R3L (π 0) (π 1) (π 2) (π 3) (π 4) := by
    intro π
    have hk : ∀ k : Fin 3,
        slipCounts (fun j => proto5R3L j (π j) (leftNeighborRow π j) (rightNeighborRow π j)) k =
        (if F1_5R3L (π 0) (π 1) = k then 1 else 0) +
        (if F2_5R3L (π 1) (π 0) (π 2) = k then 1 else 0) +
        (if F3_5R3L (π 2) (π 1) (π 3) = k then 1 else 0) +
        (if F4_5R3L (π 3) (π 2) (π 4) = k then 1 else 0) +
        (if F5_5R3L (π 4) (π 3) = k then 1 else 0) := by
      intro k; unfold slipCounts; rw [Finset.card_filter, Fin.sum_univ_five]
      simp [proto5R3L, leftNeighborRow, rightNeighborRow]
    dsimp only [hist5R3L]; rw [hk 0, hk 1, hk 2]
  have hheq : hist5R3L (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4) =
              hist5R3L (π₂ 0) (π₂ 1) (π₂ 2) (π₂ 3) (π₂ 4) := by
    rw [← hhist π₁, ← hhist π₂, hcnt]
  have hmem5 : ∀ (π : Equiv.Perm (Fin 5)) (z : Fin 5),
      z = π 0 ∨ z = π 1 ∨ z = π 2 ∨ z = π 3 ∨ z = π 4 := by
    intro π z; obtain ⟨j, rfl⟩ := π.surjective z; fin_cases j <;> simp
  have hneq1 : ∀ a b : Fin 5, a ≠ b → π₁ a ≠ π₁ b := fun _ _ h => π₁.injective.ne h
  have hneq2 : ∀ a b : Fin 5, a ≠ b → π₂ a ≠ π₂ b := fun _ _ h => π₂.injective.ne h
  have hd := hist5R3L_ok (π₁ 0) (π₁ 1) (π₁ 2) (π₁ 3) (π₁ 4)
    (hneq1 0 1 (by decide)) (hneq1 0 2 (by decide)) (hneq1 0 3 (by decide)) (hneq1 0 4 (by decide))
    (hneq1 1 2 (by decide)) (hneq1 1 3 (by decide)) (hneq1 1 4 (by decide))
    (hneq1 2 3 (by decide)) (hneq1 2 4 (by decide)) (hneq1 3 4 (by decide))
  fin_cases i <;> simp [leftNeighborRow, rightNeighborRow] at hL hR
  · -- Seat 0: `π₂ 0 = π₁ 0`, `π₂ 1 = π₁ 1`
    have h0 : π₂ 0 = π₁ 0 := hx.symm; have h1 : π₂ 1 = π₁ 1 := hR.symm
    rcases hmem5 π₁ (π₂ 2) with h2 | h2 | h2 | h2 | h2 <;>
    rcases hmem5 π₁ (π₂ 3) with h3 | h3 | h3 | h3 | h3 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h2.trans h0.symm) (hneq2 2 0 (by decide))
    all_goals try exact absurd (h2.trans h1.symm) (hneq2 2 1 (by decide))
    all_goals try exact absurd (h3.trans h0.symm) (hneq2 3 0 (by decide))
    all_goals try exact absurd (h3.trans h1.symm) (hneq2 3 1 (by decide))
    all_goals try exact absurd (h4.trans h0.symm) (hneq2 4 0 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h2.trans h3.symm) (hneq2 2 3 (by decide))
    all_goals try exact absurd (h2.trans h4.symm) (hneq2 2 4 (by decide))
    all_goals try exact absurd (h3.trans h4.symm) (hneq2 3 4 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.1
  · -- Seat 1: `π₂ 0 = π₁ 0`, `π₂ 1 = π₁ 1`, `π₂ 2 = π₁ 2`
    have h0 : π₂ 0 = π₁ 0 := hL.symm; have h1 : π₂ 1 = π₁ 1 := hx.symm; have h2 : π₂ 2 = π₁ 2 := hR.symm
    rcases hmem5 π₁ (π₂ 3) with h3 | h3 | h3 | h3 | h3 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h3.trans h0.symm) (hneq2 3 0 (by decide))
    all_goals try exact absurd (h3.trans h1.symm) (hneq2 3 1 (by decide))
    all_goals try exact absurd (h3.trans h2.symm) (hneq2 3 2 (by decide))
    all_goals try exact absurd (h4.trans h0.symm) (hneq2 4 0 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h3.trans h4.symm) (hneq2 3 4 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.1
  · -- Seat 2: `π₂ 1 = π₁ 1`, `π₂ 2 = π₁ 2`, `π₂ 3 = π₁ 3`
    have h1 : π₂ 1 = π₁ 1 := hL.symm; have h2 : π₂ 2 = π₁ 2 := hx.symm; have h3 : π₂ 3 = π₁ 3 := hR.symm
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 4) with h4 | h4 | h4 | h4 | h4
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h4.trans h1.symm) (hneq2 4 1 (by decide))
    all_goals try exact absurd (h4.trans h2.symm) (hneq2 4 2 (by decide))
    all_goals try exact absurd (h4.trans h3.symm) (hneq2 4 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.1
  · -- Seat 3: `π₂ 2 = π₁ 2`, `π₂ 3 = π₁ 3`, `π₂ 4 = π₁ 4`
    have h2 : π₂ 2 = π₁ 2 := hL.symm; have h3 : π₂ 3 = π₁ 3 := hx.symm; have h4 : π₂ 4 = π₁ 4 := hR.symm
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 1) with h1 | h1 | h1 | h1 | h1
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    all_goals try exact absurd (h1.trans h2.symm) (hneq2 1 2 (by decide))
    all_goals try exact absurd (h1.trans h3.symm) (hneq2 1 3 (by decide))
    all_goals try exact absurd (h1.trans h4.symm) (hneq2 1 4 (by decide))
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.2.1
  · -- Seat 4: `π₂ 3 = π₁ 3`, `π₂ 4 = π₁ 4`
    have h3 : π₂ 3 = π₁ 3 := hL.symm; have h4 : π₂ 4 = π₁ 4 := hx.symm
    rcases hmem5 π₁ (π₂ 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases hmem5 π₁ (π₂ 1) with h1 | h1 | h1 | h1 | h1 <;>
    rcases hmem5 π₁ (π₂ 2) with h2 | h2 | h2 | h2 | h2
    all_goals try exact absurd (h0.trans h3.symm) (hneq2 0 3 (by decide))
    all_goals try exact absurd (h0.trans h4.symm) (hneq2 0 4 (by decide))
    all_goals try exact absurd (h1.trans h3.symm) (hneq2 1 3 (by decide))
    all_goals try exact absurd (h1.trans h4.symm) (hneq2 1 4 (by decide))
    all_goals try exact absurd (h2.trans h3.symm) (hneq2 2 3 (by decide))
    all_goals try exact absurd (h2.trans h4.symm) (hneq2 2 4 (by decide))
    all_goals try exact absurd (h0.trans h1.symm) (hneq2 0 1 (by decide))
    all_goals try exact absurd (h0.trans h2.symm) (hneq2 0 2 (by decide))
    all_goals try exact absurd (h1.trans h2.symm) (hneq2 1 2 (by decide))
    · refine Equiv.Perm.ext fun j => ?_; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.2.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.2.2.2.2.1
    · rw [h0, h1, h2, h3, h4] at hheq; exact absurd hheq hd.2.2.2.2.2.2.2.2.2.2

/-! ### Part 7: Two-Symbol Classification & Final Assembly -/

private lemma choose_two_eq (S : ℕ) (hS : 1 ≤ S) : Nat.choose (2 + S - 2) (S - 1) = S := by
  rw [show 2 + S - 2 = S by omega, Nat.choose_symm (by omega), Nat.choose_one_right]

private lemma factorial_gt_row (S : ℕ) (hS : 5 ≤ S) : S < Nat.factorial (S - 2) := by
  induction S with
  | zero => omega
  | succ S ih =>
    by_cases h5 : S = 4
    · subst h5; decide
    · have hih := ih (by omega)
      have hge3 : 3 ≤ S - 1 := by omega
      have hfac : Nat.factorial (S + 1 - 2) = (S - 1) * Nat.factorial (S - 2) := by
        rw [show S + 1 - 2 = (S - 2) + 1 by omega, Nat.factorial_succ]; congr 1; omega
      nlinarith

private lemma factorial_gt_circ (S : ℕ) (hS : 7 ≤ S) : S < Nat.factorial (S - 3) := by
  induction S with
  | zero => omega
  | succ S ih =>
    by_cases h7 : S = 6
    · subst h7; decide
    · have hih := ih (by omega)
      have hge4 : 4 ≤ S - 2 := by omega
      have hfac : Nat.factorial (S + 1 - 3) = (S - 2) * Nat.factorial (S - 3) := by
        rw [show S + 1 - 3 = (S - 3) + 1 by omega, Nat.factorial_succ]; congr 1; omega
      nlinarith

private theorem main_proof : type_of% @OMA.S_arxiv_2610_33032.main := by
  have hnot5R2L : ¬ SolvableRowL 5 2 := fun h => by
    have hb := counting_row_bound 5 2 (by omega) (by omega) h
    norm_num [Nat.factorial, Nat.choose] at hb
  refine ⟨fun S n => ⟨rowE_to_rowL S n, circE_to_circL S n⟩,
          fun S n hS hn h => counting_row_bound S n hS hn h,
          fun S n hS hn h => counting_circ_bound S n hS hn h,
          fun S hS => pairs_construction S hS,
          fun S hS => ?_,
          fun S hS => ?_,
          ⟨not_solvable_6C2L, solvable_6C3E, circE_to_circL 6 3 solvable_6C3E⟩,
          ⟨hnot5R2L, solvable_5R3L, solvable_5R4E⟩⟩
  · -- Two-symbol row classification
    have hL_imp : SolvableRowL S 2 → S ≤ 4 := fun h => by
      by_contra hgt
      have hb := counting_row_bound S 2 hS (by omega) h
      rw [choose_two_eq S (by omega)] at hb
      exact absurd hb (not_le_of_gt (factorial_gt_row S (by omega)))
    have hle_imp : S ≤ 4 → SolvableRowE S 2 := fun hle => by
      have : S = 3 ∨ S = 4 := by omega
      rcases this with rfl | rfl
      · exact solvable_3R2E
      · exact solvable_4R2E
    exact ⟨⟨fun h => hL_imp (rowE_to_rowL S 2 h), hle_imp⟩,
           ⟨hL_imp, fun h => rowE_to_rowL S 2 (hle_imp h)⟩⟩
  · -- Two-symbol circle classification
    have hL_imp : SolvableCircL S 2 → S ≤ 5 := fun h => by
      by_contra hgt
      by_cases h6 : S = 6
      · subst h6; exact not_solvable_6C2L h
      · have hb := counting_circ_bound S 2 hS (by omega) h
        rw [choose_two_eq S (by omega)] at hb
        exact absurd hb (not_le_of_gt (factorial_gt_circ S (by omega)))
    have hle_imp : S ≤ 5 → SolvableCircE S 2 := fun hle => by
      have : S = 3 ∨ S = 4 ∨ S = 5 := by omega
      rcases this with rfl | rfl | rfl
      · exact solvable_3C2E
      · exact solvable_4C2E
      · exact solvable_5C2E
    exact ⟨⟨fun h => hL_imp (circE_to_circL S 2 h), hle_imp⟩,
           ⟨hL_imp, fun h => circE_to_circL S 2 (hle_imp h)⟩⟩

end OMA.P_arxiv_2610_33032

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33032.main :=
  OMA.P_arxiv_2610_33032.main_proof
