import OMAStatements.S_mo_264456
import Mathlib
open OMA.S_mo_264456 Filter

theorem OMA.solution : type_of% @OMA.S_mo_264456.main := by
  classical
  intro k P V _ _ _ _ _ r ev onto reg
  let rk {n : ℕ} (s : Fin n → V) (p : P) := Module.finrank k (fiberSpan ev s p)
  have inc {n} (s : Fin n → V) (x : V) (p : P) : fiberSpan ev s p ≤ fiberSpan ev (Fin.snoc s x) p := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, by simp⟩
  have step {n} (s : Fin n → V) (T : Set P) (hT : T.Finite) : ∃ x : V, ∀ p ∈ T, rk s p < r → rk s p < rk (Fin.snoc s x) p := by
    let B := {p ∈ T | rk s p < r}
    have : Finite B := (hT.subset (fun _ h => h.1) : B.Finite).to_subtype
    obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : B => (fiberSpan ev s p.val).comap (ev p.val)) (by
      intro p h
      have le := LinearMap.range_le_iff_comap.mpr h
      rw [LinearMap.range_eq_top.mpr (onto _)] at le
      have eq : fiberSpan ev s p.val = ⊤ := top_unique le
      have hh := p.property.2
      change Module.finrank k (fiberSpan ev s p.val) < r at hh
      rw [eq, finrank_top, Module.finrank_fin_fun] at hh
      omega)
    refine ⟨x, fun p hp hl => Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inc s x p) ?_)⟩
    intro he
    apply hx ⟨p,hp,hl⟩
    change ev p x ∈ fiberSpan ev s p
    rw [he]
    apply Submodule.subset_span
    exact ⟨Fin.last n, by simp⟩
  have build (n : ℕ) (hn : n ≤ r) : ∃ s : Fin n → V, (∀ᶠ p in cofinite, n ≤ rk s p) ∧ ∀ p, n ≤ rk s p + 1 := by
    induction n with
    | zero => exact ⟨0, Eventually.of_forall (fun _ => Nat.zero_le _), fun _ => Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨s,hs,ha⟩ := ih (by omega)
      obtain ⟨p,hp⟩ := hs.exists
      obtain ⟨x,hx⟩ := step s (insert p {q | ¬ n ≤ rk s q}) ((eventually_cofinite.mp hs).insert p)
      have mono (q : P) := Submodule.finrank_mono (inc s x q)
      change ∀ q, rk s q ≤ rk (Fin.snoc s x) q at mono
      have hbig : n+1 ≤ rk (Fin.snoc s x) p := by
        have := hx p (Set.mem_insert _ _)
        specialize mono p
        omega
      refine ⟨Fin.snoc s x, (reg _ _ p).mono (fun q h => hbig.trans h), ?_⟩
      intro q
      have := ha q
      specialize mono q
      by_cases h : n ≤ rk s q
      · omega
      · have := hx q (Set.mem_insert_of_mem _ h) (by omega)
        omega
  obtain ⟨s,hs,ha⟩ := build r le_rfl
  obtain ⟨x,hx⟩ := step s _ (eventually_cofinite.mp hs)
  refine ⟨Fin.snoc s x, fun p => Submodule.eq_top_of_finrank_eq ?_⟩
  rw [Module.finrank_fin_fun]
  apply le_antisymm
  · simpa using (Submodule.finrank_le (fiberSpan ev (Fin.snoc s x) p))
  · change r ≤ rk (Fin.snoc s x) p
    have hm : rk s p ≤ rk (Fin.snoc s x) p := Submodule.finrank_mono (inc s x p)
    have := ha p
    by_cases h : r ≤ rk s p
    · omega
    · have := hx p h (by omega)
      omega
