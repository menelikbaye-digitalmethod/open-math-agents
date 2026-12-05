import OMAStatements.S_mo_70899

namespace OMA.S_mo_70899_Proof

open SimpleGraph OMA.S_mo_70899

private def Cyc (n : ℕ) : SimpleGraph (Fin (n + 6)) where
  Adj x y := (x.val + 1) % (n + 6) = y.val ∨ (y.val + 1) % (n + 6) = x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have hxlt := x.isLt
    rcases h with h | h <;> {
      by_cases hx : x.val + 1 < n + 6
      · rw [Nat.mod_eq_of_lt hx] at h; omega
      · have hx' : x.val + 1 = n + 6 := by omega
        rw [hx', Nat.mod_self] at h; omega
    }⟩

private def cycNext {n : ℕ} (x : Fin (n + 6)) : Fin (n + 6) :=
  ⟨(x.val + 1) % (n + 6), Nat.mod_lt _ (by omega)⟩

private def cycPrev {n : ℕ} (x : Fin (n + 6)) : Fin (n + 6) :=
  ⟨(x.val + (n + 5)) % (n + 6), Nat.mod_lt _ (by omega)⟩

private lemma cycNext_val {n : ℕ} (x : Fin (n + 6)) :
    (cycNext x).val = if x.val + 1 < n + 6 then x.val + 1 else 0 := by
  have hxlt := x.isLt
  dsimp [cycNext]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hx : x.val + 1 = n + 6 := by omega
    rw [hx, Nat.mod_self]

private lemma cycPrev_val {n : ℕ} (x : Fin (n + 6)) :
    (cycPrev x).val = if x.val = 0 then n + 5 else x.val - 1 := by
  have hxlt := x.isLt
  dsimp [cycPrev]
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · have h1 : x.val + (n + 5) = (n + 6) + (x.val - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycNext_cycPrev {n : ℕ} (x : Fin (n + 6)) :
    cycNext (cycPrev x) = x := by
  have hxlt := x.isLt
  apply Fin.ext
  rw [cycNext_val, cycPrev_val]
  split_ifs <;> omega

private lemma cycPrev_cycNext {n : ℕ} (x : Fin (n + 6)) :
    cycPrev (cycNext x) = x := by
  have hxlt : x.val < n + 6 := x.isLt
  apply Fin.ext
  rw [cycPrev_val, cycNext_val]
  by_cases h : x.val + 1 < n + 6
  · rw [if_pos h, if_neg (by omega)]; omega
  · rw [if_neg h, if_pos rfl]; omega

private lemma cyc_adj_iff {n : ℕ} (x y : Fin (n + 6)) :
    (Cyc n).Adj x y ↔ y = cycNext x ∨ y = cycPrev x := by
  dsimp [Cyc]
  constructor
  · rintro (h | h)
    · left; exact Fin.ext h.symm
    · right
      have h1 : cycNext y = x := Fin.ext h
      rw [← h1, cycPrev_cycNext]
  · rintro (rfl | rfl)
    · left; rfl
    · right
      exact congrArg Fin.val (cycNext_cycPrev x)

private lemma cycNext_ne_cycPrev {n : ℕ} (x : Fin (n + 6)) :
    cycNext x ≠ cycPrev x := by
  have hxlt := x.isLt
  intro h
  have hv := congrArg Fin.val h
  rw [cycNext_val, cycPrev_val] at hv
  split_ifs at hv <;> omega

private lemma cycNext_next_ne_next {n : ℕ} (x : Fin (n + 6)) :
    cycNext (cycNext x) ≠ cycNext x := by
  have hxlt := x.isLt
  intro h
  have hv := congrArg Fin.val h
  rw [cycNext_val, cycNext_val] at hv
  split_ifs at hv <;> omega

private lemma cycNext_next_ne_prev {n : ℕ} (x : Fin (n + 6)) :
    cycNext (cycNext x) ≠ cycPrev x := by
  have hxlt := x.isLt
  intro h
  have hv := congrArg Fin.val h
  rw [cycNext_val, cycNext_val, cycPrev_val] at hv
  split_ifs at hv <;> omega

private lemma not_cyc_adj_prev_next_next {n : ℕ} (x : Fin (n + 6)) :
    ¬ (Cyc n).Adj (cycPrev x) (cycNext (cycNext x)) := by
  have hxlt := x.isLt
  rw [cyc_adj_iff]
  rintro (h | h)
  · rw [cycNext_cycPrev] at h
    have hv := congrArg Fin.val h
    rw [cycNext_val, cycNext_val] at hv
    split_ifs at hv <;> omega
  · have hv := congrArg Fin.val h
    rw [cycNext_val, cycNext_val, cycPrev_val, cycPrev_val] at hv
    split_ifs at hv <;> omega

private lemma cyc_connected_set {n : ℕ} (S : Set (Fin (n + 6)))
    (hne : S.Nonempty)
    (hclosed : ∀ x y, (Cyc n).Adj x y → (x ∈ S ↔ y ∈ S)) :
    S = Set.univ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hstep : ∀ x ∈ S, cycNext x ∈ S := fun x hx =>
    (hclosed x (cycNext x) ((cyc_adj_iff x (cycNext x)).mpr (Or.inl rfl))).mp hx
  have hiter : ∀ m : ℕ, ⟨(x₀.val + m) % (n + 6), Nat.mod_lt _ (by omega)⟩ ∈ S := by
    intro m
    induction m with
    | zero =>
      have : (⟨(x₀.val + 0) % (n + 6), Nat.mod_lt _ (by omega)⟩ : Fin (n + 6)) = x₀ := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt x₀.isLt]
      rw [this]
      exact hx₀
    | succ m ih =>
      have hnext : cycNext ⟨(x₀.val + m) % (n + 6), Nat.mod_lt _ (by omega)⟩ =
          ⟨(x₀.val + (m + 1)) % (n + 6), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp [cycNext]
        rw [Nat.mod_add_mod, add_assoc]
      rw [← hnext]
      exact hstep _ ih
  ext y
  simp only [Set.mem_univ, iff_true]
  let m := (y.val + (n + 6)) - x₀.val
  have hm : (x₀.val + m) % (n + 6) = y.val := by
    have h1 : x₀.val + m = y.val + (n + 6) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  have hy : (⟨(x₀.val + m) % (n + 6), Nat.mod_lt _ (by omega)⟩ : Fin (n + 6)) = y :=
    Fin.ext hm
  rw [← hy]
  exact hiter m

private lemma cyc_isPrime (n : ℕ) (M : Set (Fin (n + 6)))
    (hmod : ∀ a ∈ M, ∀ b ∈ M, ∀ x ∉ M, (Cyc n).Adj a x ↔ (Cyc n).Adj b x) :
    M = ∅ ∨ M.Subsingleton ∨ M = Set.univ := by
  by_cases h0 : M = ∅
  · exact Or.inl h0
  by_cases h1 : M.Subsingleton
  · exact Or.inr (Or.inl h1)
  by_cases hu : M = Set.univ
  · exact Or.inr (Or.inr hu)
  exfalso
  have hne : M.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
  have hnot_closed : ¬ ∀ x y, (Cyc n).Adj x y → (x ∈ M ↔ y ∈ M) := fun hc =>
    hu (cyc_connected_set M hne hc)
  push Not at hnot_closed
  obtain ⟨u, v, huv, hdiff⟩ := hnot_closed
  have hedge : ∃ a ∈ M, ∃ x ∉ M, (Cyc n).Adj a x := by
    rcases hdiff with ⟨huM, hvM⟩ | ⟨huM, hvM⟩
    · exact ⟨u, huM, v, hvM, huv⟩
    · exact ⟨v, hvM, u, huM, huv.symm⟩
  obtain ⟨a₀, ha₀M, x, hxM, ha₀x⟩ := hedge
  have hsub : ∀ w ∈ M, w = cycNext x ∨ w = cycPrev x := fun w hw => by
    have hwx : (Cyc n).Adj w x := (hmod w hw a₀ ha₀M x hxM).mpr ha₀x
    exact (cyc_adj_iff x w).mp hwx.symm
  obtain ⟨p, hpM, q, hqM, hpq⟩ := Set.not_subsingleton_iff.mp h1
  have hboth : cycNext x ∈ M ∧ cycPrev x ∈ M := by
    rcases hsub p hpM with rfl | rfl <;> rcases hsub q hqM with rfl | rfl
    · exact (hpq rfl).elim
    · exact ⟨hpM, hqM⟩
    · exact ⟨hqM, hpM⟩
    · exact (hpq rfl).elim
  let z := cycNext (cycNext x)
  have hzM : z ∉ M := fun hz => by
    rcases hsub z hz with h | h
    · exact cycNext_next_ne_next x h
    · exact cycNext_next_ne_prev x h
  have hnz : (Cyc n).Adj (cycNext x) z := (cyc_adj_iff (cycNext x) z).mpr (Or.inl rfl)
  have hpz : (Cyc n).Adj (cycPrev x) z := (hmod (cycNext x) hboth.1 (cycPrev x) hboth.2 z hzM).mp hnz
  exact not_cyc_adj_prev_next_next x hpz

private lemma cyc_no_embed_ne {m n : ℕ} (hmn : m ≠ n) :
    ¬ Nonempty (Cyc m ↪g Cyc n) := by
  rintro ⟨φ⟩
  let S : Set (Fin (n + 6)) := Set.range φ
  have hne : S.Nonempty := ⟨φ ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  have hstep : ∀ x ∈ S, ∀ y, (Cyc n).Adj x y → y ∈ S := by
    rintro _ ⟨u, rfl⟩ y hxy
    have h1 : (Cyc n).Adj (φ u) (φ (cycNext u)) :=
      φ.map_rel_iff.mpr ((cyc_adj_iff u (cycNext u)).mpr (Or.inl rfl))
    have h2 : (Cyc n).Adj (φ u) (φ (cycPrev u)) :=
      φ.map_rel_iff.mpr ((cyc_adj_iff u (cycPrev u)).mpr (Or.inr rfl))
    have hne12 : φ (cycNext u) ≠ φ (cycPrev u) := fun heq =>
      cycNext_ne_cycPrev u (φ.injective heq)
    rcases (cyc_adj_iff (φ u) y).mp hxy with rfl | rfl
    · rcases (cyc_adj_iff (φ u) (φ (cycNext u))).mp h1 with h1' | h1'
      · exact ⟨cycNext u, h1'⟩
      · rcases (cyc_adj_iff (φ u) (φ (cycPrev u))).mp h2 with h2' | h2'
        · exact ⟨cycPrev u, h2'⟩
        · exact (hne12 (h1'.trans h2'.symm)).elim
    · rcases (cyc_adj_iff (φ u) (φ (cycNext u))).mp h1 with h1' | h1'
      · rcases (cyc_adj_iff (φ u) (φ (cycPrev u))).mp h2 with h2' | h2'
        · exact (hne12 (h1'.trans h2'.symm)).elim
        · exact ⟨cycPrev u, h2'⟩
      · exact ⟨cycNext u, h1'⟩
  have hclosed : ∀ x y, (Cyc n).Adj x y → (x ∈ S ↔ y ∈ S) := fun x y hxy =>
    ⟨fun hx => hstep x hx y hxy, fun hy => hstep y hy x hxy.symm⟩
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : y ∈ S := by rw [cyc_connected_set S hne hclosed]; trivial
    exact hy
  have hbij : Function.Bijective φ := ⟨φ.injective, hsurj⟩
  have hcard : Fintype.card (Fin (m + 6)) = Fintype.card (Fin (n + 6)) :=
    Fintype.card_of_bijective hbij
  simp only [Fintype.card_fin] at hcard
  omega

private lemma cyc_no_embed_compl (m n : ℕ) :
    ¬ Nonempty (Cyc m ↪g (Cyc n)ᶜ) := by
  rintro ⟨φ⟩
  let u₀ : Fin (m + 6) := ⟨0, by omega⟩
  let v₁ : Fin (m + 6) := ⟨2, by omega⟩
  let v₂ : Fin (m + 6) := ⟨3, by omega⟩
  let v₃ : Fin (m + 6) := ⟨4, by omega⟩
  have hna : ∀ v : Fin (m + 6), v.val ∈ ({2, 3, 4} : Finset ℕ) → ¬ (Cyc m).Adj u₀ v := by
    intro v hv h
    dsimp [Cyc] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases h with h | h
    · dsimp [u₀] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    · dsimp [u₀] at h
      have hvlt : v.val + 1 < m + 6 := by omega
      rw [Nat.mod_eq_of_lt hvlt] at h
      omega
  have hadj : ∀ v : Fin (m + 6), v.val ∈ ({2, 3, 4} : Finset ℕ) →
      (Cyc n).Adj (φ u₀) (φ v) := by
    intro v hv
    have hne : φ u₀ ≠ φ v := fun heq => by
      have := congrArg Fin.val (φ.injective heq)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      dsimp [u₀] at this
      omega
    have hnc : ¬ (Cyc n)ᶜ.Adj (φ u₀) (φ v) := fun hc =>
      hna v hv (φ.map_rel_iff.mp hc)
    rw [SimpleGraph.compl_adj] at hnc
    by_contra hna'
    exact hnc ⟨hne, hna'⟩
  have h1 := (cyc_adj_iff (φ u₀) (φ v₁)).mp (hadj v₁ (by simp [v₁]))
  have h2 := (cyc_adj_iff (φ u₀) (φ v₂)).mp (hadj v₂ (by simp [v₂]))
  have h3 := (cyc_adj_iff (φ u₀) (φ v₃)).mp (hadj v₃ (by simp [v₃]))
  have h12 : φ v₁ ≠ φ v₂ := fun h => by have := congrArg Fin.val (φ.injective h); dsimp [v₁, v₂] at this; omega
  have h13 : φ v₁ ≠ φ v₃ := fun h => by have := congrArg Fin.val (φ.injective h); dsimp [v₁, v₃] at this; omega
  have h23 : φ v₂ ≠ φ v₃ := fun h => by have := congrArg Fin.val (φ.injective h); dsimp [v₂, v₃] at this; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)

private lemma substitute_compl {V W : Type} (G : SimpleGraph V) (v : V) (H : SimpleGraph W) :
    (substitute G v H)ᶜ = substitute Gᶜ v Hᶜ := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp [substitute, SimpleGraph.compl_adj, Subtype.ext_iff]
    | inr b =>
      simp [substitute, SimpleGraph.compl_adj, a.property]
  | inr a =>
    cases y with
    | inl b =>
      simp [substitute, SimpleGraph.compl_adj, b.property.symm]
    | inr b =>
      simp [substitute, SimpleGraph.compl_adj]

private def embed_compl {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ↪g H) : Gᶜ ↪g Hᶜ where
  toEmbedding := φ.toEmbedding
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.compl_adj, φ.injective.eq_iff, φ.map_rel_iff]

private lemma cyc_embed_substitute {n : ℕ} {V W : Type}
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V)
    (φ : Cyc n ↪g substitute G v H) :
    Nonempty (Cyc n ↪g G) ∨ Nonempty (Cyc n ↪g H) := by
  let M : Set (Fin (n + 6)) := {u | ∃ w : W, φ u = Sum.inr w}
  have hmod : ∀ a ∈ M, ∀ b ∈ M, ∀ x ∉ M, (Cyc n).Adj a x ↔ (Cyc n).Adj b x := by
    rintro a ⟨wa, hwa⟩ b ⟨wb, hwb⟩ x hx
    cases hfx : φ x with
    | inr wx => exact (hx ⟨wx, hfx⟩).elim
    | inl cx =>
      rw [← φ.map_rel_iff, ← φ.map_rel_iff, hwa, hwb, hfx]
      rfl
  rcases cyc_isPrime n M hmod with h0 | h1 | hu
  · left
    have hinl : ∀ u : Fin (n + 6), ∃ c : {x : V // x ≠ v}, φ u = Sum.inl c := by
      intro u
      cases hfu : φ u with
      | inl c => exact ⟨c, rfl⟩
      | inr w =>
        have : u ∈ M := ⟨w, hfu⟩
        rw [h0] at this
        exact this.elim
    choose c hc using hinl
    refine ⟨⟨⟨fun u => (c u).val, ?_⟩, ?_⟩⟩
    · intro a b hab
      apply φ.injective
      rw [hc a, hc b]
      exact congrArg Sum.inl (Subtype.ext hab)
    · intro a b
      have h := φ.map_rel_iff (a := a) (b := b)
      rw [hc a, hc b] at h
      exact h
  · left
    by_cases hne : M.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have hinl : ∀ u : Fin (n + 6), u ≠ u₀ → ∃ c : {x : V // x ≠ v}, φ u = Sum.inl c := by
        intro u hu
        cases hfu : φ u with
        | inl c => exact ⟨c, rfl⟩
        | inr w => exact (hu (h1 ⟨w, hfu⟩ hu₀)).elim
      classical
      let f : Fin (n + 6) → V := fun u =>
        if h : u = u₀ then v else (hinl u h).choose.val
      have hf_eq : ∀ u (h : u ≠ u₀), φ u = Sum.inl (hinl u h).choose :=
        fun u h => (hinl u h).choose_spec
      have hf_val : ∀ u (h : u ≠ u₀), f u = (hinl u h).choose.val :=
        fun u h => dif_neg h
      obtain ⟨w₀, hw₀⟩ := hu₀
      refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
      · intro a b hab
        by_cases ha : a = u₀ <;> by_cases hb : b = u₀
        · exact ha.trans hb.symm
        · dsimp [f] at hab
          rw [dif_pos ha, dif_neg hb] at hab
          exact ((hinl b hb).choose.property hab.symm).elim
        · dsimp [f] at hab
          rw [dif_neg ha, dif_pos hb] at hab
          exact ((hinl a ha).choose.property hab).elim
        · rw [hf_val a ha, hf_val b hb] at hab
          apply φ.injective
          rw [hf_eq a ha, hf_eq b hb]
          exact congrArg Sum.inl (Subtype.ext hab)
      · intro a b
        change G.Adj (f a) (f b) ↔ (Cyc n).Adj a b
        by_cases ha : a = u₀ <;> by_cases hb : b = u₀
        · rw [ha, hb]
          simp [f]
        · rw [ha]
          have h := φ.map_rel_iff (a := u₀) (b := b)
          rw [hw₀, hf_eq b hb] at h
          have hfu₀ : f u₀ = v := dif_pos rfl
          rw [hfu₀, hf_val b hb]
          exact h
        · rw [hb]
          have h := φ.map_rel_iff (a := a) (b := u₀)
          rw [hf_eq a ha, hw₀] at h
          have hfu₀ : f u₀ = v := dif_pos rfl
          rw [hf_val a ha, hfu₀]
          exact h
        · have h := φ.map_rel_iff (a := a) (b := b)
          rw [hf_eq a ha, hf_eq b hb] at h
          rw [hf_val a ha, hf_val b hb]
          exact h
    · have h0' : M = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hinl : ∀ u : Fin (n + 6), ∃ c : {x : V // x ≠ v}, φ u = Sum.inl c := by
        intro u
        cases hfu : φ u with
        | inl c => exact ⟨c, rfl⟩
        | inr w =>
          have : u ∈ M := ⟨w, hfu⟩
          rw [h0'] at this
          exact this.elim
      choose c hc using hinl
      refine ⟨⟨⟨fun u => (c u).val, ?_⟩, ?_⟩⟩
      · intro a b hab
        apply φ.injective
        rw [hc a, hc b]
        exact congrArg Sum.inl (Subtype.ext hab)
      · intro a b
        have h := φ.map_rel_iff (a := a) (b := b)
        rw [hc a, hc b] at h
        exact h
  · right
    have hinr : ∀ u : Fin (n + 6), ∃ w : W, φ u = Sum.inr w := by
      intro u
      have : u ∈ M := by rw [hu]; trivial
      exact this
    choose w hw using hinr
    refine ⟨⟨⟨w, ?_⟩, ?_⟩⟩
    · intro a b hab
      apply φ.injective
      rw [hw a, hw b, hab]
    · intro a b
      have h := φ.map_rel_iff (a := a) (b := b)
      rw [hw a, hw b] at h
      exact h

private def myClass (S : Set ℕ) : GraphClass :=
  fun _ G => ∀ n : ℕ, n ∉ S → ¬ Nonempty (Cyc n ↪g G) ∧ ¬ Nonempty (Cyc n ↪g Gᶜ)

private lemma myClass_closed (S : Set ℕ) : IsClosedComplementClass (myClass S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W _ _ G H ψ hH n hn
    obtain ⟨h1, h2⟩ := hH n hn
    refine ⟨?_, ?_⟩
    · rintro ⟨φ⟩
      exact h1 ⟨ψ.comp φ⟩
    · rintro ⟨φ⟩
      exact h2 ⟨(embed_compl ψ).comp φ⟩
  · intro V W _ _ G H v hG hH n hn
    obtain ⟨hG1, hG2⟩ := hG n hn
    obtain ⟨hH1, hH2⟩ := hH n hn
    refine ⟨?_, ?_⟩
    · rintro ⟨φ⟩
      rcases cyc_embed_substitute G H v φ with h | h
      · exact hG1 h
      · exact hH1 h
    · rintro ⟨φ⟩
      rw [substitute_compl] at φ
      rcases cyc_embed_substitute Gᶜ Hᶜ v φ with h | h
      · exact hG2 h
      · exact hH2 h
  · intro V _ G hG n hn
    obtain ⟨h1, h2⟩ := hG n hn
    refine ⟨h2, ?_⟩
    rw [compl_compl]
    exact h1

private lemma cyc_mem_myClass {S : Set ℕ} {m : ℕ} (hm : m ∈ S) :
    myClass S (Fin (m + 6)) (Cyc m) := by
  intro n hn
  have hnm : n ≠ m := fun h => hn (h ▸ hm)
  exact ⟨cyc_no_embed_ne hnm, cyc_no_embed_compl n m⟩

theorem proof :
    ∃ C : Set ℕ → GraphClass,
      (∀ S, IsClosedComplementClass (C S)) ∧
      ∀ S T : Set ℕ, ClassIncluded (C S) (C T) ↔ S ⊆ T := by
  refine ⟨myClass, myClass_closed, fun S T => ⟨?_, ?_⟩⟩
  · intro hinc m hm
    by_contra hmT
    have hmem : myClass T (Fin (m + 6)) (Cyc m) := hinc _ (Cyc m) (cyc_mem_myClass hm)
    exact (hmem m hmT).1 ⟨SimpleGraph.Embedding.refl⟩
  · intro hsub V _ G hG n hn
    exact hG n (fun hS => hn (hsub hS))

end OMA.S_mo_70899_Proof

theorem OMA.solution : type_of% @OMA.S_mo_70899.main := OMA.S_mo_70899_Proof.proof
