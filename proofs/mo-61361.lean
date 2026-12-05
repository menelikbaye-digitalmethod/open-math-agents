import OMAStatements.S_mo_61361
import Mathlib

open OMA.S_mo_61361

private def leaf (n : ℕ) : List ℕ := List.replicate n 0 ++ [1]
private def tree : Set (List ℕ) := {l | ∃ n : ℕ, l <+: leaf n}

private lemma leaf_anti {n m : ℕ} (h : leaf n <+: leaf m) : n = m := by
  induction n generalizing m with
  | zero => cases m with
    | zero => rfl
    | succ m => obtain ⟨_, hs⟩ := h; simp [leaf, List.replicate_succ] at hs
  | succ n ih => cases m with
    | zero => obtain ⟨_, hs⟩ := h; simp [leaf, List.replicate_succ] at hs
    | succ m =>
      obtain ⟨s, hs⟩ := h
      exact congrArg Nat.succ (ih ⟨s, by simpa [leaf, List.replicate_succ] using hs⟩)

private def orb (G : Subgroup (Equiv.Perm ℕ)) (n x : ℕ) : Set ℕ :=
  {y | ∃ g ∈ G, (∀ i < n, g i = i) ∧ g x = y}

private lemma fin_step (G : Subgroup (Equiv.Perm ℕ)) (n x : ℕ)
    (hn : (orb G n n).Finite) (hx : (orb G (n + 1) x).Finite) : (orb G n x).Finite := by
  let C (a : ℕ) : Set ℕ := {b | ∃ g ∈ G, (∀ i < n, g i = i) ∧ g n = a ∧ g x = b}
  have hC : ∀ a ∈ orb G n n, (C a).Finite := fun a ⟨g, hg, hgf, hga⟩ =>
    (hx.image g).subset fun b ⟨h, hh, hhf, hha, hhb⟩ => ⟨g.symm (h x),
      ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh, fun i hi => g.injective <| by
        change g (g.symm (h i)) = g i; rw [g.apply_symm_apply]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · rw [hhf i hi', hgf i hi']
        · rw [hha, hga], rfl⟩,
      by rw [g.apply_symm_apply, hhb]⟩
  exact (hn.biUnion hC).subset fun b ⟨g, hg, hgf, hgb⟩ =>
    Set.mem_iUnion₂.mpr ⟨g n, ⟨g, hg, hgf, rfl⟩, ⟨g, hg, hgf, rfl, hgb⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61361.main) := by
  intro h
  obtain ⟨G, f, _, hlev, hord⟩ := h tree ⟨0, List.nil_prefix⟩
    fun u v huv ⟨n, hv⟩ => ⟨n, huv.trans hv⟩
  let L (n : ℕ) : tree := ⟨leaf n, n, List.prefix_refl _⟩
  have hL (n : ℕ) : (f (L n)).1.1 = n + 1 := (hlev (L n)).trans (by simp [L, leaf])
  have noch (n x : ℕ) (hx : x ∈ (f (L n)).1.2) : (orb G (n + 2) x).Finite := by
    by_contra hinf
    obtain ⟨_, y, hy⟩ := (f (L n)).2
    rw [hL n] at hy
    have hsub : orb G (n + 2) x ⊆ (f (L n)).1.2 := by
      rw [hy] at hx ⊢
      rintro z ⟨g, hg, hgf, hgz⟩
      obtain ⟨k, hk, hkf, hkx⟩ := hx
      exact ⟨g * k, G.mul_mem hg hk, fun i hi => by
        change g (k i) = i; rw [hkf i hi, hgf i (by omega)], by change g (k y) = z; rw [hkx, hgz]⟩
    let p : orbitNodes G := ⟨(n + 2, orb G (n + 2) x), hinf, x, rfl⟩
    let v : tree := f.symm p
    have he : f v = p := f.apply_symm_apply p
    have hpre : leaf n <+: v.1 := (hord (L n) v).mpr ⟨by rw [he, hL n]; exact Nat.le_succ _, he ▸ hsub⟩
    obtain ⟨m, hm⟩ := v.2
    have := leaf_anti (hpre.trans hm); subst this
    have h1 := hpre.length_le; have h2 := hm.length_le; have hv := hlev v
    rw [he] at hv; simp [leaf] at h1 h2; change n + 2 = v.1.length at hv; omega
  obtain ⟨j, hj, hjnot⟩ := (f (L 0)).2.1.exists_notMem_finset (Finset.range 2)
  have hj2 : 2 ≤ j := by simp at hjnot; exact hjnot
  have hfj : (orb G j j).Finite := (noch 0 j hj).subset fun _ ⟨g, hg, hf, he⟩ =>
    ⟨g, hg, fun i hi => hf i (hi.trans_le hj2), he⟩
  let n := j - 1
  obtain ⟨hi, x, he⟩ := (f (L n)).2
  rw [hL n, show n + 1 = j by omega] at he
  have hfx := noch n x (by rw [he]; exact ⟨1, G.one_mem, fun _ _ => rfl, rfl⟩)
  rw [show n + 2 = j + 1 by omega] at hfx
  exact hi (he ▸ fin_step G j x hfj hfx)
