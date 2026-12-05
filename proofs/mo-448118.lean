import OMAStatements.S_mo_448118
private def W448118 {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
    T.IsTree ∧
    (∀ t, (bag t).card ≤ k + 1) ∧
    (∀ v, ∃ t, v ∈ bag t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v, (T.induce {t | v ∈ bag t}).Connected)

private noncomputable def N448118 {n : ℕ} (G : SimpleGraph (Fin n))
    (r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ r
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, h.2.1.symm, by simpa [SimpleGraph.dist_comm] using h.2.2⟩
  loopless.irrefl := by
    intro v h
    exact h.1 rfl

private def M448118 {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Finset (Fin n)) :=
  {s | G.IsClique (s : Set (Fin n)) ∧
    ∀ t : Finset (Fin n), s ⊆ t → G.IsClique (t : Set (Fin n)) → t = s}

namespace CycleWitness448118
open SimpleGraph
open Filter

private def ringGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val + 1 = N ∧ 1 < N) ∨ (v.val = 0 ∧ u.val + 1 = N ∧ 1 < N)
  symm.symm := by intro u v h; rcases h with h|h|h|h; exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]
  loopless.irrefl := by intro u h; rcases h with h|h|h|h <;> omega

private theorem crosses {N : ℕ} {G : SimpleGraph (Fin N)} (i : ℕ) {u v : Fin N}
    (w : G.Walk u v) (hu : u.val ≤ i) (hv : i < v.val) :
    ∃ x y, G.Adj x y ∧ x.val ≤ i ∧ i < y.val := by
  induction w with
  | nil => omega
  | @cons a b c hab w ih =>
    by_cases hb : b.val ≤ i
    · exact ih hb hv
    · exact ⟨a, b, hab, hu, by omega⟩

private theorem pathTree (m : ℕ) : (pathGraph (m+1)).IsTree := by
  apply isTree_of_minimal_connected
  refine ⟨pathGraph_connected _, ?_⟩
  intro H hH hle u v huv
  rcases pathGraph_adj.mp huv with h|h
  · obtain ⟨w⟩ := hH u v
    obtain ⟨x,y,hxy,hx,hy⟩ := crosses u.val w (by omega) (by omega)
    have he := pathGraph_adj.mp (hle hxy)
    have ex : x = u := Fin.ext (by omega)
    have ey : y = v := Fin.ext (by omega)
    simpa only [ex, ey] using hxy
  · obtain ⟨w⟩ := hH v u
    obtain ⟨x,y,hxy,hx,hy⟩ := crosses v.val w (by omega) (by omega)
    have he := pathGraph_adj.mp (hle hxy)
    have ex : x = v := Fin.ext (by omega)
    have ey : y = u := Fin.ext (by omega)
    simpa only [ex, ey] using hxy.symm

private def bag {N : ℕ} (hN : 2 ≤ N) (t : Fin (N-2+1)) : Finset (Fin N) :=
  {⟨0, by omega⟩, ⟨t.val, by omega⟩, ⟨t.val+1, by omega⟩}

private theorem memBag {N : ℕ} (hN : 2 ≤ N) (t : Fin (N-2+1)) (v : Fin N) :
    v ∈ bag hN t ↔ v.val=0 ∨ v.val=t.val ∨ v.val=t.val+1 := by
  unfold bag
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

private theorem ringWidth {N : ℕ} (hN : 2 ≤ N) : W448118 (ringGraph N) 2 := by
  classical
  refine ⟨N-2+1, pathGraph _, bag hN, pathTree _, ?_, ?_, ?_, ?_⟩
  · intro t
    have := Finset.card_insert_le (⟨0, by omega⟩ : Fin N)
      ({⟨t.val, by omega⟩, ⟨t.val+1, by omega⟩} : Finset (Fin N))
    have ht := Finset.card_insert_le (⟨t.val, by omega⟩ : Fin N)
      ({⟨t.val+1, by omega⟩} : Finset (Fin N))
    rw [Finset.card_singleton] at ht
    exact this.trans (by omega)
  · intro v
    refine ⟨⟨v.val-1, by omega⟩, (memBag hN _ _).2 ?_⟩
    change v.val = 0 ∨ v.val = v.val-1 ∨ v.val = v.val-1+1
    omega
  · intro u v huv
    change _ ∨ _ ∨ _ ∨ _ at huv
    rcases huv with h|h|h|h
    · change u.val + 1 = v.val at h
      exact ⟨⟨u.val, by omega⟩, (memBag hN _ _).2 (Or.inr (Or.inl rfl)),
        (memBag hN _ _).2 (Or.inr (Or.inr h.symm))⟩
    · change v.val + 1 = u.val at h
      exact ⟨⟨v.val, by omega⟩, (memBag hN _ _).2 (Or.inr (Or.inr h.symm)),
        (memBag hN _ _).2 (Or.inr (Or.inl rfl))⟩
    · change u.val = 0 ∧ v.val + 1 = N ∧ 1 < N at h
      exact ⟨⟨N-2, by omega⟩, (memBag hN _ _).2 (Or.inl h.1),
        (memBag hN _ _).2 (Or.inr (Or.inr (show v.val = N-2+1 by omega)))⟩
    · change v.val = 0 ∧ u.val + 1 = N ∧ 1 < N at h
      exact ⟨⟨N-2, by omega⟩, (memBag hN _ _).2 (Or.inr (Or.inr (show u.val = N-2+1 by omega))),
        (memBag hN _ _).2 (Or.inl h.1)⟩
  · intro v
    by_cases hv : v.val = 0
    · have hs : {t | v ∈ bag hN t} = Set.univ := by ext t; simp [(memBag hN t v).2 (Or.inl hv)]
      rw [hs]
      apply Connected.map (induceUnivIso (pathGraph _)).symm.toHom
        (induceUnivIso (pathGraph _)).symm.surjective
      exact pathGraph_connected _
    · have hne : Nonempty {t : Fin (N-2+1) // v ∈ bag hN t} :=
        ⟨⟨⟨v.val-1, by omega⟩, (memBag hN _ _).2 (Or.inr (Or.inr (show v.val = v.val-1+1 by omega)))⟩⟩
      rw [SimpleGraph.connected_iff]
      refine ⟨?_, hne⟩
      intro x y
      have hx := (memBag hN _ _).1 x.property
      have hy := (memBag hN _ _).1 y.property
      by_cases h : x=y
      · subst y; exact Reachable.rfl
      · have hn : x.val.val ≠ y.val.val := fun e => h (Subtype.ext (Fin.ext e))
        apply Adj.reachable
        change (pathGraph _).Adj x.val y.val
        rw [pathGraph_adj]
        omega

private def advance {N : ℕ} (hN : 2 ≤ N) (u : Fin N) (k : ℕ) : Fin N :=
  ⟨(u.val+k)%N, Nat.mod_lt _ (by omega)⟩

private def forward {N : ℕ} (hN : 2 ≤ N) (u : Fin N) : (k : ℕ) →
    (ringGraph N).Walk u (advance hN u k)
  | 0 => (Walk.nil : (ringGraph N).Walk u u).copy rfl (Fin.ext (by simp [advance, Nat.mod_eq_of_lt u.isLt])).symm
  | k+1 => (forward hN u k).concat (by
      change ((u.val+k)%N)+1 = _ ∨ _ ∨ _ ∨ _
      have H : (u.val+(k+1))%N = ((u.val+k)%N+1)%N := by
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      have h := Nat.mod_lt (u.val+k) (show 0<N by omega)
      change _ ∨ (u.val+(k+1))%N+1=(u.val+k)%N ∨ _ ∨ _
      simp only [advance, H]
      by_cases hk : (u.val+k)%N+1 < N
      · exact Or.inl (Nat.mod_eq_of_lt hk).symm
      · have he : (u.val+k)%N+1=N := by omega
        simp [he]; omega)

private theorem forwardLen {N : ℕ} (hN : 2 ≤ N) (u : Fin N) (k : ℕ) :
    (forward hN u k).length = k := by
  induction k with
  | zero => simp [forward]
  | succ k hk => simp [forward, hk]

private def delta {N : ℕ} (u v : Fin N) : ℕ :=
  if u.val ≤ v.val then v.val-u.val else N+v.val-u.val

private theorem deltaAdvance {N : ℕ} (hN : 2 ≤ N) (u v : Fin N) :
    advance hN u (delta u v) = v := by
  apply Fin.ext
  change (u.val + delta u v)%N = v.val
  unfold delta
  split
  · rw [show u.val + (v.val-u.val)=v.val by omega, Nat.mod_eq_of_lt v.isLt]
  · rw [show u.val + (N+v.val-u.val) = v.val+N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

private theorem ringDistLe {N : ℕ} (hN : 2 ≤ N) (u v : Fin N) :
    (ringGraph N).Reachable u v ∧ (ringGraph N).dist u v ≤ min (delta u v) (delta v u) := by
  let p := (forward hN u (delta u v)).copy rfl (deltaAdvance hN u v)
  let q := (forward hN v (delta v u)).copy rfl (deltaAdvance hN v u)
  exact ⟨⟨p⟩, le_min (by simpa [p, forwardLen] using dist_le p)
    (by simpa [q, forwardLen] using dist_le q.reverse)⟩

private def weight {N : ℕ} (u v : Fin N) : ℕ := min (delta u v) (delta v u)

private theorem edgeWeight {N : ℕ} (u : Fin N) {x y : Fin N} (h : (ringGraph N).Adj x y) :
    weight u y ≤ weight u x + 1 := by
  change _ ∨ _ ∨ _ ∨ _ at h
  unfold weight delta
  simp only [Nat.min_def]
  split <;> split <;> split <;> split <;> split <;> split <;>
    rcases h with h|h|h|h <;> omega

private theorem walkWeight {N : ℕ} (u : Fin N) {x y : Fin N}
    (w : (ringGraph N).Walk x y) : weight u y ≤ weight u x + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have he := edgeWeight u h
    simp only [Walk.length_cons]
    omega

private theorem ringDist {N : ℕ} (hN : 2 ≤ N) (u v : Fin N) :
    (ringGraph N).dist u v = weight u v := by
  obtain ⟨p,hp⟩ := (ringDistLe hN u v).1.exists_walk_length_eq_dist
  have h := walkWeight u p
  have hu : weight u u = 0 := by simp [weight, delta]
  rw [hu, zero_add, hp] at h
  exact le_antisymm (ringDistLe hN u v).2 h

private theorem ringAdj (n : ℕ) (hn : 0 < n) (u v : Fin (2*n)) :
    (N448118 (ringGraph (2*n)) (n-1)).Adj u v ↔ u.val%n ≠ v.val%n := by
  have hN : 2 ≤ 2*n := by omega
  change (u ≠ v ∧ _ ∧ (ringGraph (2*n)).dist u v ≤ n-1) ↔ _
  rw [ringDist hN]
  have hr := (ringDistLe hN u v).1
  have hu : u.val%n = if u.val<n then u.val else u.val-n := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · conv_lhs => rw [show u.val = u.val-n+n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show u.val-n<n by omega)
  have hv : v.val%n = if v.val<n then v.val else v.val-n := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · conv_lhs => rw [show v.val = v.val-n+n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show v.val-n<n by omega)
  rw [hu,hv]
  simp only [ne_eq, Fin.ext_iff, hr, true_and, weight, delta, Nat.min_def]
  split <;> split <;> split <;> split <;> split <;> omega

private def vertex {n : ℕ} (f : Fin n → Bool) (i : Fin n) : Fin (2*n) :=
  ⟨i.val + (if f i then n else 0), by split <;> omega⟩

private theorem vertexMod {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (vertex f i).val%n = i.val := by
  simp only [vertex]; split <;> simp [Nat.mod_eq_of_lt i.isLt]

private noncomputable def clique {n : ℕ} (f : Fin n → Bool) : Finset (Fin (2*n)) :=
  Finset.univ.image (vertex f)

private theorem cliqueMem {n : ℕ} (hn : 0<n) (f : Fin n → Bool) :
    clique f ∈ M448118 (N448118 (ringGraph (2*n)) (n-1)) := by
  constructor
  · intro x hx y hy hne
    change x ∈ clique f at hx
    change y ∈ clique f at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    rw [ringAdj n hn, vertexMod, vertexMod]
    exact fun e => hne (congrArg (vertex f) (Fin.ext e))
  · intro t hsub ht
    apply Finset.Subset.antisymm _ hsub
    intro x hx
    let i : Fin n := ⟨x.val%n, Nat.mod_lt _ hn⟩
    have hi : vertex f i ∈ clique f := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have e : x = vertex f i := by
      by_contra hne
      have ha := (ringAdj n hn _ _).1 (ht hx (hsub hi) hne)
      exact ha ((vertexMod f i).symm)
    rwa [e]

private theorem cliqueInj (n : ℕ) (hn : 0<n) : Function.Injective (@clique n) := by
  intro f g h
  funext i
  have hi : vertex f i ∈ clique g := h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
  have e := congrArg (fun x : Fin (2*n) => x.val%n) hj
  simp only [vertexMod] at e
  have ej : j = i := Fin.ext e
  subst j
  have he := congrArg Fin.val hj
  change i.val + (if g i then n else 0) = i.val + (if f i then n else 0) at he
  cases hf : f i <;> cases hg : g i <;> simp [hf,hg] at he ⊢ <;> omega

private theorem many (n : ℕ) (hn : 0<n) :
    2^n ≤ (M448118 (N448118 (ringGraph (2*n)) (n-1))).ncard := by
  have hr := Set.ncard_range_of_injective (cliqueInj n hn)
  rw [Nat.card_eq_fintype_card] at hr
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hr
  rw [← hr]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨f,rfl⟩
  exact cliqueMem hn f

private theorem growth (C d : ℕ) (hc : 0<C) : ∃ n : ℕ, 0<n ∧ C * (2*n+1)^d < 2^n := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^d/(2:ℝ)^n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num)
  have hp : 0 < (C:ℝ)*3^d := by positivity
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (one_div_pos.mpr hp)))
  let n := max m 1
  have hn : 0<n := by dsimp [n]; omega
  refine ⟨n,hn,?_⟩
  have hh := hm n (le_max_left _ _)
  have ht := (div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) hp).1 hh
  have hle : (2:ℝ)*n+1 ≤ 3*n := by exact_mod_cast (show 2*n+1 ≤ 3*n by omega)
  have hpow : (C:ℝ)*((2:ℝ)*n+1)^d ≤ (C:ℝ)*(3*n)^d := by gcongr
  have he : (C:ℝ)*(3*n)^d = (n:ℝ)^d*((C:ℝ)*3^d) := by rw [mul_pow]; ring
  rw [he] at hpow
  rw [one_mul] at ht
  exact_mod_cast hpow.trans_lt ht

theorem negative : ¬ (∀ k : ℕ, ∃ C d : ℕ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), W448118 G k →
        ∀ r : ℕ, (M448118 (N448118 G r)).ncard ≤ C * (n+1)^d) := by
  intro h
  obtain ⟨C,d,hC,h⟩ := h 2
  obtain ⟨n,hn,hl⟩ := growth C d hC
  have H := h (2*n) (ringGraph (2*n)) (ringWidth (by omega)) (n-1)
  exact (not_lt_of_ge ((many n hn).trans H)) hl
end CycleWitness448118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448118.main) := CycleWitness448118.negative
