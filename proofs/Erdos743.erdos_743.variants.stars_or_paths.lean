import FormalConjectures.ErdosProblems.«743»

-- Problem: Erdős Problem 743 — stars or paths (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/743.lean:115 (declaration Erdos743.erdos_743.variants.stars_or_paths)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (previous record: PR #38891)

/-!
# Packing stars and paths of orders `2, …, n` into `K_n`

`R φ s M u v` says that the edge `uv`, read through the relabelling `φ` of `Fin n`, lies in the
triangle `s ≤ u, v` and `(u - s) + (v - s) ≤ M`.

`pk` packs the trees of orders `k ≤ M + 1` with `k ≡ M + 1 (mod 2)` into that triangle, by strong
induction on `M`. The largest tree, of order `M + 1`, takes the outer layer:

* a star goes to the vertices `s, …, s + M` with its centre at `s` (via `Equiv.swap c 0`), and the
  rest is packed into the triangle at `s + 1` of size `M - 2`;
* a path zigzags along the two outer anti-diagonals `M - 1` and `M`, and the rest is packed into
  the triangle at `s` of size `M - 2`.

Either way its edges miss the smaller triangle, so it is edge-disjoint from the rest. The two
cases share one inductive step. The even orders go into `u + v ≤ 2⌈n/2⌉ - 1` and the odd orders
into the `Fin.rev` image of `u + v ≤ 2⌊(n - 1)/2⌋`; these two triangles are disjoint.
-/

open SimpleGraph

namespace OMA.E743

def R {n : ℕ} (φ : Equiv.Perm (Fin n)) (s M : ℕ) (u v : Fin n) : Prop :=
  s ≤ φ u ∧ s ≤ φ v ∧ (φ u : ℕ) - s + ((φ v : ℕ) - s) ≤ M

lemma pk {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k)) (φ : Equiv.Perm (Fin n))
    (hT : ∀ k, 2 ≤ k → k ≤ n → (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))
    (M : ℕ) : ∀ s, s + M < n → ∃ f : (k : ℕ) → Fin k → Fin n, ∀ k, 2 ≤ k → k ≤ M + 1 →
      k % 2 = (M + 1) % 2 → Function.Injective (f k) ∧
      (∀ u v, ((T k).map (f k)).Adj u v → R φ s M u v) ∧
      ∀ l, k < l → l ≤ M + 1 → l % 2 = k % 2 → ∀ u v, ((T k).map (f k)).Adj u v →
        ¬((T l).map (f l)).Adj u v := by
  induction M using Nat.strong_induction_on with | _ M ih => ?_
  intro s hs
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨fun _ _ => ⟨0, by omega⟩, by omega⟩
  obtain ⟨s', g, h1, h2, h3, hg, top⟩ : ∃ (s' : ℕ) (g : Fin (M + 1) → Fin n), s ≤ s' ∧ s' ≤ s + 1 ∧
      s' + (M - 2) < n ∧ Function.Injective g ∧
      ∀ u v, ((T (M + 1)).map g).Adj u v → R φ s M u v ∧ ¬ R φ s' (M - 2) u v := by
    rcases hT (M + 1) (by omega) (by omega) with ⟨c, hc⟩ | ⟨⟨e⟩⟩
    · refine ⟨s + 1, fun x => φ.symm ⟨s + Equiv.swap c 0 x, by omega⟩, by omega, le_rfl, by omega,
        fun x y h => (Equiv.swap c 0).injective (Fin.ext (by simpa using h)), ?_⟩
      rw [hc]
      rintro _ _ ⟨-, a, b, h, rfl, rfl⟩
      simp only [starGraph_adj] at h
      rcases h with ⟨h, rfl | rfl⟩ <;> simp [R, h, Ne.symm h] <;> omega
    · refine ⟨s, fun x => φ.symm ⟨s + if (e x : ℕ) % 2 = 0 then M - e x / 2 else e x / 2, by split_ifs <;> omega⟩,
        le_rfl, by omega, by omega, fun x y h => e.injective (Fin.ext ?_), ?_⟩
      · simp at h; split_ifs at h <;> omega
      · rintro _ _ ⟨-, a, b, h, rfl, rfl⟩
        have := pathGraph_adj.1 (e.map_adj_iff.2 h)
        simp only [R, Equiv.apply_symm_apply]
        split_ifs <;> omega
  obtain ⟨f, hf⟩ := ih (M - 2) (by omega) s' h3
  refine ⟨Function.update f (M + 1) g, fun k hk hkM hkp => ?_⟩
  rcases eq_or_ne k (M + 1) with rfl | hk'
  · simp only [Function.update_self]
    exact ⟨hg, fun u v h => (top u v h).1, by omega⟩
  obtain ⟨i, r, d⟩ := hf k hk (by omega) (by omega)
  rw [Function.update_of_ne hk']
  refine ⟨i, fun u v h => ?_, fun l hl hlM hlp u v h => ?_⟩
  · have := r u v h; simp only [R] at *; omega
  · rcases eq_or_ne l (M + 1) with rfl | hl'
    · rw [Function.update_self]; exact fun h' => (top u v h').2 (r u v h)
    · rw [Function.update_of_ne hl']; exact d l hl (by omega) hlp u v h

end OMA.E743

open OMA.E743 in
theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.stars_or_paths := by
  intro n T hT
  obtain _ | n := n
  · refine ⟨?_, ?_, ?_⟩ <;> exact fun k => absurd (k.2.1.trans k.2.2) (by decide)
  have hT' : ∀ k, 2 ≤ k → k ≤ n + 1 → _ := fun k h1 h2 => (hT k ⟨h1, h2⟩).2
  obtain ⟨fe, he⟩ := pk T 1 hT' (2 * ((n + 1) / 2) - 1) 0 (by omega)
  obtain ⟨fo, ho⟩ := pk T Fin.revPerm hT' (2 * (n / 2)) 0 (by omega)
  refine ⟨fun k => if (k : ℕ) % 2 = 0 then fe k else fo k, fun ⟨k, h1, h2⟩ => ?_,
    fun ⟨k, h1, h2⟩ ⟨l, h3, h4⟩ hkl => disjoint_edgeSet.2 (disjoint_left.2 fun u v h h' => ?_)⟩
  · dsimp only; split_ifs
    exacts [(he k h1 (by omega) (by omega)).1, (ho k h1 (by omega) (by omega)).1]
  · dsimp only at h h' hkl
    split_ifs at h h' with p q q
    · exact (he k h1 (by omega) (by omega)).2.2 l hkl (by omega) (by omega) u v h h'
    · have := (he k h1 (by omega) (by omega)).2.1 u v h
      have := (ho l h3 (by omega) (by omega)).2.1 u v h'
      simp only [R, Fin.revPerm_apply, Fin.val_rev, Equiv.Perm.coe_one, id] at *; omega
    · have := (ho k h1 (by omega) (by omega)).2.1 u v h
      have := (he l h3 (by omega) (by omega)).2.1 u v h'
      simp only [R, Fin.revPerm_apply, Fin.val_rev, Equiv.Perm.coe_one, id] at *; omega
    · exact (ho k h1 (by omega) (by omega)).2.2 l hkl (by omega) (by omega) u v h h'
