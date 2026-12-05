import OMAReductions.R_oeis_a275815_R1

open OMA.S_oeis_a275815

private def isBorder {n : ℕ} (p : Square n) : Prop :=
  p.1.val = 0 ∨ p.1.val = n - 1 ∨ p.2.val = 0 ∨ p.2.val = n - 1

private instance {n : ℕ} : DecidablePred (@isBorder n) := fun p => by
  unfold isBorder; infer_instance

private lemma ray_hits_border {n : ℕ} (hn : 6 ≤ n) (p : Square n) (hp : ¬ isBorder p)
    (v : ℤ × ℤ) (hv : v ∈ rays) :
    ∃ q : Square n, isBorder q ∧ ∃ k ∈ Finset.Ico 1 n,
      (q.1.val : ℤ) = p.1.val + k * v.1 ∧ (q.2.val : ℤ) = p.2.val + k * v.2 := by
  have hp1_lo : 1 ≤ p.1.val := by unfold isBorder at hp; omega
  have hp1_hi : p.1.val + 1 < n := by unfold isBorder at hp; have := p.1.isLt; omega
  have hp2_lo : 1 ≤ p.2.val := by unfold isBorder at hp; omega
  have hp2_hi : p.2.val + 1 < n := by unfold isBorder at hp; have := p.2.isLt; omega
  simp only [rays, Finset.mem_insert, Finset.mem_singleton] at hv
  -- Helper: given k with 1 ≤ k < n, 0 ≤ p1 + k*v1 < n, 0 ≤ p2 + k*v2 < n and hitting border
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- (-1, -1): k = min p.1.val p.2.val
    let k := min p.1.val p.2.val
    refine ⟨(⟨p.1.val - k, by omega⟩, ⟨p.2.val - k, by omega⟩), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; dsimp only; omega
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega
  · -- (-1, 0): k = p.1.val
    let k := p.1.val
    refine ⟨(⟨0, by omega⟩, p.2), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; left; rfl
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega
  · -- (-1, 1): k = min p.1.val (n - 1 - p.2.val)
    let k := min p.1.val (n - 1 - p.2.val)
    refine ⟨(⟨p.1.val - k, by omega⟩, ⟨p.2.val + k, by omega⟩), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; dsimp only; omega
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega
  · -- (0, -1): k = p.2.val
    let k := p.2.val
    refine ⟨(p.1, ⟨0, by omega⟩), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; right; right; left; rfl
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega
  · -- (0, 1): k = n - 1 - p.2.val
    let k := n - 1 - p.2.val
    refine ⟨(p.1, ⟨n - 1, by omega⟩), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; right; right; right; rfl
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega
  · -- (1, -1): k = min (n - 1 - p.1.val) p.2.val
    let k := min (n - 1 - p.1.val) p.2.val
    refine ⟨(⟨p.1.val + k, by omega⟩, ⟨p.2.val - k, by omega⟩), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; dsimp only; omega
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega
  · -- (1, 0): k = n - 1 - p.1.val
    let k := n - 1 - p.1.val
    refine ⟨(⟨n - 1, by omega⟩, p.2), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; right; left; rfl
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega
  · -- (1, 1): k = min (n - 1 - p.1.val) (n - 1 - p.2.val)
    let k := min (n - 1 - p.1.val) (n - 1 - p.2.val)
    refine ⟨(⟨p.1.val + k, by omega⟩, ⟨p.2.val + k, by omega⟩), ?_, k, ?_, ?_, ?_⟩
    · unfold isBorder; dsimp only; omega
    · rw [Finset.mem_Ico]; omega
    · dsimp only; omega
    · dsimp only; omega

theorem OMA.solution : OMA.R_oeis_a275815_R1.H1 := by
  intro n hn
  let s : Finset (Square n) := Finset.univ.filter isBorder
  refine ⟨s, ?_⟩
  classical
  unfold moves
  have hterm : ∀ p : Square n,
      (rays.filter (canArrive s p)).card = if isBorder p then 0 else 8 := by
    intro p
    by_cases hp : isBorder p
    · rw [if_pos hp]
      have hemp : rays.filter (canArrive s p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hcan
        exact hcan.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
      rw [hemp, Finset.card_empty]
    · rw [if_neg hp]
      have hfull : rays.filter (canArrive s p) = rays := by
        rw [Finset.filter_eq_self]
        intro v hv
        refine ⟨fun hmem => hp (Finset.mem_filter.mp hmem).2, ?_⟩
        obtain ⟨q, hq, k, hk, h1, h2⟩ := ray_hits_border hn p hp v hv
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩, k, hk, h1, h2⟩
      rw [hfull]
      decide
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter (fun p : Square n => ¬ isBorder p)).card = (n - 2) ^ 2 := by
    let e : Fin (n - 2) × Fin (n - 2) ↪ Square n :=
      ⟨fun x => (⟨x.1.val + 1, by omega⟩, ⟨x.2.val + 1, by omega⟩), by
        intro a b hab
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
        ext <;> omega⟩
    have heq : Finset.univ.filter (fun p : Square n => ¬ isBorder p) = Finset.univ.map e := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, isBorder]
      constructor
      · intro h
        have ha := a.isLt
        have hb := b.isLt
        refine ⟨(⟨a.val - 1, by omega⟩, ⟨b.val - 1, by omega⟩), ?_⟩
        change (⟨a.val - 1 + 1, _⟩, ⟨b.val - 1 + 1, _⟩) = (a, b)
        ext <;> dsimp only <;> omega
      · rintro ⟨⟨x, y⟩, hxy⟩
        have hx := x.isLt
        have hy := y.isLt
        change (⟨x.val + 1, _⟩, ⟨y.val + 1, _⟩) = (a, b) at hxy
        have h1 := congrArg (fun p : Square n => p.1.val) hxy
        have h2 := congrArg (fun p : Square n => p.2.val) hxy
        dsimp only at h1 h2
        omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [hcard, mul_comm]
