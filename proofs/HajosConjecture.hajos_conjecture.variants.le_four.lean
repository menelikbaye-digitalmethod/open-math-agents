import FormalConjectures.Wikipedia.HajosConjecture

/-!
# Hajos conjecture for `k ≤ 4` (Dirac 1952)

Argument.  `k = 0` is trivial.  Otherwise a greedy-colouring argument gives a nonempty set `S` in
which every vertex has at least `k - 1` neighbours; take a longest path `p 0, …, p M` in `S`, so
every `S`-neighbour of an endpoint lies on the path.  `k = 1` is a single branch vertex.  For
`2 ≤ k ≤ 4` one uniform construction is used: `b` is the least chord index of `p 0` over all longest
paths (with `b ≥ 2` when `k ≥ 3`), `c` another neighbour index of `p 0`, and `s` a neighbour index of
`p (b - 1)` found after flipping the path along the chord `p 0 p b`; with `d = min s c` the branch
vertices `p 0, p b, p (b - 1), p d` give `K_k` for every `k ≤ 4` (taking the first `k`).  A single
builder lemma turns index data (paths given as index functions along `p`) into a subdivision; path
disjointness is checked with an owner function on indices, and all side conditions are discharged
by case analysis plus `omega`.

Credits: the whole mathematical argument is reused from the incumbent proof credited to
@senamakel (reference: G. A. Dirac 1952): the dense set from greedy colouring, the longest-path and
path-extension argument, the minimal chord index via `Nat.find`, the path flip, the choice of the
branch vertices `p 0, p (b - 1), p b, p (min s c)` with their connecting paths, and the idea of an
index-based subdivision builder discharged by case analysis and `omega`.  New here: the uniform
treatment of `k = 2, 3, 4`, the walk construction via `concat`, the owner-function disjointness
check, and a shorter formulation of the helper lemmas.
-/

open SimpleGraph Finset HajosConjecture

namespace Q68

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma walk {u : V} (f : ℕ → V) (h0 : G.Adj u (f 0)) : ∀ n, (∀ t < n, G.Adj (f t) (f (t + 1))) →
    ∃ q : G.Walk u (f n), q.support = u :: (List.range (n + 1)).map f
  | 0, _ => ⟨.cons h0 .nil, by simp⟩
  | n + 1, h => by
    obtain ⟨q, hq⟩ := walk f h0 n fun t ht => h t (by omega)
    exact ⟨q.concat (h n (by omega)), by simp [hq, List.range_succ]⟩

lemma build {k M : ℕ} (hk : k ≤ 4) {p : ℕ → V} (hp : ∀ x ≤ M, ∀ y ≤ M, p x = p y → x = y)
    (h : ℕ → ℕ) (N : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ) (o : ℕ → ℕ) (hM : ∀ l < k, h l ≤ M)
    (H : ∀ i j, i < j → j < k → G.Adj (p (h i)) (p (g i j 0)) ∧ g i j (N i j) = h j ∧
      ∀ t ≤ N i j, g i j t ≤ M ∧ g i j t ≠ h i ∧ (∀ t' ≤ N i j, g i j t = g i j t' → t = t') ∧
        (t < N i j → G.Adj (p (g i j t)) (p (g i j (t + 1))) ∧ o (g i j t) = 4 * i + j ∧
          ∀ l < k, g i j t ≠ h l)) :
    ContainsSubdivision (completeGraph (Fin k)) G := by
  have key : ∀ i j, i < j → j < k → ∃ q : G.Walk (p (h i)) (p (h j)), q.IsPath ∧
      ∀ x ∈ q.support.tail.dropLast, ∃ t < N i j, p (g i j t) = x := by
    intro i j hij hj
    obtain ⟨h0, he, H⟩ := H i j hij hj
    obtain ⟨q, hq⟩ := walk (fun t => p (g i j t)) h0 _ fun t ht => ((H t ht.le).2.2.2 ht).1
    refine ⟨q.copy rfl (congrArg p he), ?_, fun x => by simp [hq, List.range_succ]⟩
    rw [Walk.isPath_def, Walk.support_copy, hq, List.nodup_cons,
      List.nodup_map_iff_inj_on List.nodup_range]
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    exact ⟨fun t ht e => (H t (by omega)).2.1 (hp _ (H t (by omega)).1 _ (hM i (by omega)) e),
      fun t ht t' ht' e => (H t (by omega)).2.2.1 t' (by omega)
        (hp _ (H t (by omega)).1 _ (H t' (by omega)).1 e)⟩
  have key2 : ∀ i j : Fin k, i ≠ j → ∃ q : G.Walk (p (h i)) (p (h j)), q.IsPath ∧
      ∀ x ∈ q.support.tail.dropLast, ∃ a b t, a < b ∧ b < k ∧ (a = i ∧ b = j ∨ a = j ∧ b = i) ∧
        t < N a b ∧ p (g a b t) = x := by
    intro i j e
    rcases lt_or_gt_of_ne e with l | l
    · obtain ⟨q, h1, h2⟩ := key i j l j.2
      refine ⟨q, h1, fun x hx => ?_⟩
      obtain ⟨t, ht, e⟩ := h2 x hx
      exact ⟨i, j, t, l, j.2, .inl ⟨rfl, rfl⟩, ht, e⟩
    · obtain ⟨q, h1, h2⟩ := key j i l i.2
      refine ⟨q.reverse, h1.reverse, fun x hx => ?_⟩
      obtain ⟨t, ht, e⟩ := h2 x (by simpa [List.tail_dropLast] using hx)
      exact ⟨j, i, t, l, i.2, .inr ⟨rfl, rfl⟩, ht, e⟩
  choose P hP using key2
  refine ⟨fun i => p (h i), P, fun a b e => ?_, fun i j e => (hP i j e).1, ?_, ?_⟩
  · by_contra n
    have hn : ∀ i j, i < j → j < k → p (h i) ≠ p (h j) := fun i j l m e => by
      obtain ⟨-, he, H⟩ := H i j l m
      exact (H _ le_rfl).2.1 (he.trans (hp _ (hM j m) _ (hM i (by omega)) e.symm))
    rcases lt_or_gt_of_ne n with l | l
    exacts [hn a b l b.2 e, hn b a l a.2 e.symm]
  · rintro w w' e x hx ⟨l, rfl⟩
    obtain ⟨a, b, t, hab, hb, -, ht, e'⟩ := (hP w w' e).2 _ hx
    have := (H a b hab hb).2.2 t ht.le
    exact (this.2.2.2 ht).2.2 l l.2 (hp _ this.1 _ (hM l l.2) e')
  · intro w₁ w₁' e₁ w₂ w₂' e₂ hs x h1 h2
    obtain ⟨a, b, t, hab, hb, hs1, ht, rfl⟩ := (hP _ _ e₁).2 _ h1
    obtain ⟨a', b', t', hab', hb', hs2, ht', e⟩ := (hP _ _ e₂).2 _ h2
    have h1' := (H a b hab hb).2.2 t ht.le
    have h2' := (H a' b' hab' hb').2.2 t' ht'.le
    have := congrArg o (hp _ h2'.1 _ h1'.1 e)
    rw [(h1'.2.2.2 ht).2.1, (h2'.2.2.2 ht').2.1] at this
    exact hs (by simp only [Sym2.eq_iff, Fin.ext_iff]; omega)

lemma dense (r : ℕ) (h : ¬ G.Colorable r) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, r ≤ #(S.filter (G.Adj v)) := by
  classical
  by_contra! H
  have : ∀ S : Finset V, ∃ c : V → ℕ, ∀ u ∈ S, c u < r ∧ ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with | H S ih => ?_
    obtain rfl | hS := S.eq_empty_or_nonempty
    · exact ⟨0, by simp⟩
    obtain ⟨v, hv, hlt⟩ := H S hS
    obtain ⟨c, hc⟩ := ih _ (erase_ssubset hv)
    obtain ⟨a, ha, hna⟩ : ∃ a ∈ range r, a ∉ (S.filter (G.Adj v)).image c :=
      exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt (by simpa using hlt))
    simp at ha hna
    have hc' := fun u (hu : u ∈ S) (h : u ≠ v) => hc u (mem_erase.2 ⟨h, hu⟩)
    refine ⟨fun x => if x = v then a else c x, fun u hu =>
      ⟨by dsimp only; split_ifs with h; exacts [ha, (hc' u hu h).1], fun w hw e => ?_⟩⟩
    dsimp only
    split_ifs with h1 h2 h2
    · exact (G.ne_of_adj e (h1.trans h2.symm)).elim
    · subst h1; exact fun h => hna w hw e h.symm
    · subst h2; exact hna u hu e.symm
    · exact (hc' u hu h1).2 w (mem_erase.2 ⟨h2, hw⟩) e
  obtain ⟨c, hc⟩ := this univ
  exact h ⟨Coloring.mk (fun v => ⟨c v, (hc v (mem_univ v)).1⟩) fun {u w} e h' =>
    (hc u (mem_univ u)).2 w (mem_univ w) e (congrArg Fin.val h')⟩

/-- `p 0, …, p m` is a path of `G` inside `S`. -/
def IsPathIn (G : SimpleGraph V) (S : Finset V) (p : ℕ → V) (m : ℕ) : Prop :=
  (∀ x ≤ m, ∀ y ≤ m, p x = p y → x = y) ∧ (∀ x ≤ m, ∀ y ≤ m, x = y + 1 ∨ y = x + 1 →
    G.Adj (p x) (p y)) ∧ ∀ t ≤ m, p t ∈ S

lemma longest (S : Finset V) (hS : S.Nonempty) :
    ∃ M p, IsPathIn G S p M ∧ ∀ m q, IsPathIn G S q m → m ≤ M := by
  classical
  obtain ⟨v, hv⟩ := hS
  obtain ⟨p, hp⟩ := Nat.findGreatest_spec (P := fun m => ∃ p, IsPathIn G S p m)
    (Nat.zero_le (Fintype.card V))
    ⟨fun _ => v, fun _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ => hv⟩
  refine ⟨_, p, hp, fun m q hq => Nat.le_findGreatest ?_ ⟨q, hq⟩⟩
  have := Fintype.card_le_of_injective (fun i : Fin (m + 1) => q i) fun a b e =>
    Fin.ext (hq.1 _ (Nat.le_of_lt_succ a.2) _ (Nat.le_of_lt_succ b.2) e)
  simp at this; omega

lemma IsPathIn.flip {S : Finset V} {p : ℕ → V} {m b : ℕ} (hp : IsPathIn G S p m) (h0 : 0 < b)
    (hb : b ≤ m) (h : G.Adj (p 0) (p b)) :
    IsPathIn G S (fun i => if i < b then p (b - 1 - i) else p i) m := by
  have hs : ∀ x ≤ m, ∀ y ≤ m, x = y + 1 ∨ y = x + 1 ∨ x = 0 ∧ y = b ∨ x = b ∧ y = 0 →
      G.Adj (p x) (p y) := by
    rintro x hx y hy (e | e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hp.2.1 _ hx _ hy (.inl e), hp.2.1 _ hx _ hy (.inr e), h, h.symm]
  refine ⟨fun x hx y hy e => ?_, fun x hx y hy e => ?_, fun x hx => ?_⟩ <;> dsimp only at * <;>
    split_ifs at * <;> first
    | exact hs _ (by omega) _ (by omega) (by omega)
    | exact hp.2.2 _ (by omega)
    | (have := hp.1 _ (by omega) _ (by omega) e; omega)

lemma nbr {S : Finset V} {p : ℕ → V} {M k : ℕ} (hp : IsPathIn G S p M)
    (hmax : ∀ m q, IsPathIn G S q m → m ≤ M) (hd : k - 1 ≤ #(S.filter (G.Adj (p 0))))
    (hk : 1 < k) (x : ℕ) :
    ∃ c ≤ M, G.Adj (p 0) (p c) ∧ 0 < c ∧ (k < 3 ∨ c ≠ 1) ∧ (k < 4 ∨ c ≠ x) := by
  classical
  obtain ⟨u, hu, hE⟩ : ∃ u ∈ S.filter (G.Adj (p 0)),
      u ∉ (range (k - 2)).image fun i => p (if i = 0 then 1 else x) :=
    exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt (by simp; omega))
  simp at hu hE
  obtain ⟨c, hc, rfl⟩ : ∃ c ≤ M, p c = u := by
    by_contra! hc
    suffices IsPathIn G S (fun t => if t = 0 then u else p (t - 1)) (M + 1) by
      have := hmax _ _ this; omega
    refine ⟨fun x hx y hy e => ?_, fun x hx y hy e => ?_, fun x hx => ?_⟩ <;> dsimp only at * <;>
      split_ifs at * <;> first
      | omega
      | exact hu.1
      | exact hp.2.2 _ (by omega)
      | exact hp.2.1 _ (by omega) _ (by omega) (by omega)
      | exact (hc _ (by omega) e.symm).elim
      | exact (hc _ (by omega) e).elim
      | (have := hp.1 _ (by omega) _ (by omega) e; omega)
      | (convert hu.2 using 2; omega)
      | (convert hu.2.symm using 2; omega)
  refine ⟨c, hc, hu.2, Nat.pos_of_ne_zero ?_, ?_, ?_⟩
  · rintro rfl; exact G.irrefl hu.2
  · by_contra! h; exact hE 0 (by omega) (by simp [h.2])
  · by_contra! h; exact hE 1 (by omega) (by simp [h.2])

end Q68

set_option maxHeartbeats 1000000 in
open Fin.NatCast Q68 in
theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture.variants.le_four := by
  intro V _ G k hk h
  classical
  obtain rfl | hk0 := Nat.eq_zero_or_pos k
  · exact ⟨Fin.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩⟩
  obtain ⟨S, hS, hdeg⟩ := dense (G := G) (k - 1) fun hc => by
    have := h.trans hc.chromaticNumber_le; norm_cast at this; omega
  obtain ⟨M, p, hp, hmax⟩ := longest (G := G) S hS
  obtain hk1 | hk2 := le_or_gt k 1
  · exact build hk hp.1 0 0 0 0 (fun _ _ => Nat.zero_le _) fun _ _ _ _ => by omega
  have nb := fun q (hq : IsPathIn G S q M) => nbr hq hmax (hdeg _ (hq.2.2 0 (Nat.zero_le _))) hk2
  have hB : ∃ n q, IsPathIn G S q M ∧ n ≤ M ∧ G.Adj (q 0) (q n) ∧ 0 < n ∧ (k < 3 ∨ n ≠ 1) :=
    let ⟨c, h1, h2, h3, h4, _⟩ := nb p hp 0; ⟨c, p, hp, h1, h2, h3, h4⟩
  have hmin := @Nat.find_min' _ _ hB
  obtain ⟨p, hp, hbM, hpb, hb0, hb1⟩ := Nat.find_spec hB
  set b := Nat.find hB
  clear_value b
  obtain ⟨c, hcM, hpc, hc0, hc1, hcb⟩ := nb p hp b
  have hbc := hmin ⟨p, hp, hcM, hpc, hc0, hc1⟩
  have hq := hp.flip hb0 hbM hpb
  obtain ⟨s, hsM, hqs, hs0, hs1, hsb⟩ := nb _ hq b
  have hbs := hmin ⟨_, hq, hsM, hqs, hs0, hs1⟩
  simp [hb0, show ¬ s < b by omega] at hqs
  obtain ⟨d, hd⟩ : ∃ d, d = min s c := ⟨_, rfl⟩
  clear hmin hq nb hB hmax hdeg
  interval_cases k <;>
  refine build (by omega) hp.1 (fun i => ![0, b, b - 1, d] i)
    (fun i j => ![![0, 0, b - 2, c - d], ![0, 0, 0, d - b - 1], ![0, 0, 0, s - d], 0] i j)
    (fun i j => (![![0, fun _ => b, (1 + ·), (c - ·)], ![0, 0, fun _ => b - 1, (b + 1 + ·)],
      ![0, 0, 0, (s - ·)], 0] : Fin 4 → Fin 4 → ℕ → ℕ) i j)
    (fun v => if v < b then 2 else if v < d then 7 else if c < s then 11 else 3) (fun l hl => ?_)
    fun i j hij hj => ⟨?_, ?_, fun t ht => ⟨?_, ?_, fun t' ht' e => ?_,
      fun ht => ⟨?_, ?_, fun l hl => ?_⟩⟩⟩ <;>
  (try interval_cases j) <;> (try interval_cases i) <;> (try interval_cases l) <;>
  (try simp at *) <;> first
    | omega
    | (split_ifs <;> omega)
    | exact hpb
    | exact hpc
    | exact hqs
    | exact hp.2.1 _ (by omega) _ (by omega) (by omega)
