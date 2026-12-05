import OMAStatements.S_opg_book_thickness_of_subdivisions

namespace SubBookDisproof

open OMA.S_opg_book_thickness_of_subdivisions

/-! ### Section 1: The Hex grid and its Cartesian product with a star -/

def d8 (n : ℕ) (p q : Fin n × Fin n) : Prop :=
  (p.1.val + 1 = q.1.val ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨
  (p.1.val + 1 = q.1.val ∧ p.2.val + 1 = q.2.val)

def a5 (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj p q := d8 n p q ∨ d8 n q p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h <;> rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega⟩

def prodStarHex (b n : ℕ) : SimpleGraph (Option (Fin b) × (Fin n × Fin n)) where
  Adj u v :=
    (u.2 = v.2 ∧ ((u.1 = none ∧ v.1.isSome) ∨ (u.1.isSome ∧ v.1 = none))) ∨
    (u.1 = v.1 ∧ (a5 n).Adj u.2 v.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2.symm, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact Or.inl ⟨h2.symm, Or.inl ⟨h1.2, h1.1⟩⟩
    · exact Or.inr ⟨h1.symm, (a5 n).adj_symm h2⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, h2⟩
    · simp [h1] at h2
    · simp [h2] at h1
    · exact (a5 n).loopless.irrefl u.2 h2⟩

lemma b1 {b n : ℕ} (l : Fin b) (p : Fin n × Fin n) :
    (prodStarHex b n).Adj (none, p) (some l, p) :=
  Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

lemma b3 {b n : ℕ} (u : Option (Fin b)) {p q : Fin n × Fin n}
    (h : (a5 n).Adj p q) : (prodStarHex b n).Adj (u, p) (u, q) :=
  Or.inr ⟨rfl, h⟩

/-! ### Section 2: Queue layouts and 2q-page book embeddings of 1-subdivisions -/

def e0 {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ σ : V → ℕ, Function.Injective σ ∧ ∃ φ : V → V → ℕ,
    (∀ v w, G.Adj v w → φ v w < q) ∧
    ∀ v w x y, G.Adj v w → G.Adj x y → σ v < σ x → σ x < σ y → σ y < σ w → φ v w ≠ φ x y

lemma e7 {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (hq : e0 G q) : HasBookEmbedding (subdivision G) (2 * q) := by
  classical
  rcases hq with ⟨σ₀, hσ₀_inj, φ, hφ_lt, hφ_nest⟩
  have hex : ∀ e : G.edgeSet, ∃ p : V × V,
      (e : Sym2 V) = s(p.1, p.2) ∧ G.Adj p.1 p.2 ∧ σ₀ p.1 < σ₀ p.2 := by
    intro e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := hs
      have hne : σ₀ u ≠ σ₀ v := fun h => G.ne_of_adj hadj (hσ₀_inj h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), rfl, hadj, hlt⟩
      · exact ⟨(v, u), Sym2.eq_swap, G.adj_symm hadj, hgt⟩
  let lo : G.edgeSet → V := fun e => (Classical.choose (hex e)).1
  let hi : G.edgeSet → V := fun e => (Classical.choose (hex e)).2
  have hlo_hi_eq : ∀ e : G.edgeSet, (e : Sym2 V) = s(lo e, hi e) :=
    fun e => (Classical.choose_spec (hex e)).1
  have hlo_hi_adj : ∀ e : G.edgeSet, G.Adj (lo e) (hi e) :=
    fun e => (Classical.choose_spec (hex e)).2.1
  have hlo_hi_lt : ∀ e : G.edgeSet, σ₀ (lo e) < σ₀ (hi e) :=
    fun e => (Classical.choose_spec (hex e)).2.2
  let U : ℕ := 1 + Finset.univ.sup σ₀
  have hσ₀_lt_U : ∀ v : V, σ₀ v < U := by
    intro v
    have hle : σ₀ v ≤ Finset.univ.sup σ₀ := Finset.le_sup (f := σ₀) (Finset.mem_univ v)
    omega
  let lexCode : G.edgeSet → ℕ := fun e => σ₀ (lo e) * U + σ₀ (hi e)
  have hlex_lt : ∀ e : G.edgeSet, lexCode e < U * U := by
    intro e
    have h1 : σ₀ (lo e) + 1 ≤ U := hσ₀_lt_U (lo e)
    have h2 : σ₀ (hi e) < U := hσ₀_lt_U (hi e)
    calc σ₀ (lo e) * U + σ₀ (hi e)
        < σ₀ (lo e) * U + U := by omega
      _ = (σ₀ (lo e) + 1) * U := by ring
      _ ≤ U * U := Nat.mul_le_mul_right U h1
  let σ : V ⊕ G.edgeSet → ℕ
    | Sum.inl v => σ₀ v
    | Sum.inr e => U + (U * U - lexCode e)
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    cases a with
    | inl v₁ =>
      cases b with
      | inl v₂ => exact congrArg Sum.inl (hσ₀_inj hab)
      | inr e₂ =>
        have h1 := hσ₀_lt_U v₁
        have h2 := hlex_lt e₂
        dsimp [σ] at hab
        omega
    | inr e₁ =>
      cases b with
      | inl v₂ =>
        have h1 := hσ₀_lt_U v₂
        have h2 := hlex_lt e₁
        dsimp [σ] at hab
        omega
      | inr e₂ =>
        dsimp [σ] at hab
        have hl1 := hlex_lt e₁
        have hl2 := hlex_lt e₂
        have hcode : lexCode e₁ = lexCode e₂ := by omega
        have hhi1 := hσ₀_lt_U (hi e₁)
        have hhi2 := hσ₀_lt_U (hi e₂)
        have hlo_eq : σ₀ (lo e₁) = σ₀ (lo e₂) := by
          dsimp [lexCode] at hcode
          nlinarith
        have hhi_eq : σ₀ (hi e₁) = σ₀ (hi e₂) := by
          dsimp [lexCode] at hcode
          rw [hlo_eq] at hcode
          omega
        have heq : e₁ = e₂ := by
          apply Subtype.ext
          rw [hlo_hi_eq e₁, hlo_hi_eq e₂, hσ₀_inj hlo_eq, hσ₀_inj hhi_eq]
        exact congrArg Sum.inr heq
  let c : (V ⊕ G.edgeSet) → (V ⊕ G.edgeSet) → ℕ
    | Sum.inl v, Sum.inr e => if v = lo e then 2 * φ (lo e) (hi e) else 2 * φ (lo e) (hi e) + 1
    | Sum.inr e, Sum.inl _ => 2 * φ (lo e) (hi e)
    | _, _ => 0
  refine ⟨σ, hσ_inj, c, ?_, ?_⟩
  · intro a b hab
    rw [subdivision, SimpleGraph.fromRel_adj] at hab
    rcases hab with ⟨_, ⟨v, e, rfl, rfl, _⟩ | ⟨v, e, rfl, rfl, _⟩⟩
    · dsimp [c]
      have hlt := hφ_lt (lo e) (hi e) (hlo_hi_adj e)
      split_ifs <;> omega
    · dsimp [c]
      have hlt := hφ_lt (lo e) (hi e) (hlo_hi_adj e)
      omega
  · intro a b x y hab hxy hax hxb hby hceq
    have hsplit : ∀ p r, (subdivision G).Adj p r → σ p < σ r →
        ∃ v e, p = Sum.inl v ∧ r = Sum.inr e ∧ v ∈ (e : Sym2 V) := by
      intro p r hpr hlt
      rw [subdivision, SimpleGraph.fromRel_adj] at hpr
      rcases hpr with ⟨_, ⟨v, e, rfl, rfl, hv⟩ | ⟨v, e, rfl, rfl, hv⟩⟩
      · exact ⟨v, e, rfl, rfl, hv⟩
      · dsimp [σ] at hlt
        have h1 := hσ₀_lt_U v
        have h2 := hlex_lt e
        omega
    rcases hsplit a b hab (lt_trans hax hxb) with ⟨v₁, e₁, rfl, rfl, hv₁⟩
    rcases hsplit x y hxy (lt_trans hxb hby) with ⟨v₂, e₂, rfl, rfl, hv₂⟩
    dsimp [σ, c] at hax hby hceq
    have hlt1 := hlex_lt e₁
    have hlt2 := hlex_lt e₂
    have hlex_lt_12 : lexCode e₂ < lexCode e₁ := by omega
    have hv1_cases : v₁ = lo e₁ ∨ v₁ = hi e₁ := by
      rw [hlo_hi_eq e₁, Sym2.mem_iff] at hv₁
      exact hv₁
    have hv2_cases : v₂ = lo e₂ ∨ v₂ = hi e₂ := by
      rw [hlo_hi_eq e₂, Sym2.mem_iff] at hv₂
      exact hv₂
    have hhi1 := hσ₀_lt_U (hi e₁)
    have hhi2 := hσ₀_lt_U (hi e₂)
    by_cases h1 : v₁ = lo e₁ <;> by_cases h2 : v₂ = lo e₂
    · subst h1; subst h2
      dsimp [lexCode] at hlex_lt_12
      nlinarith
    · simp only [h1, h2, ↓reduceIte] at hceq
      omega
    · simp only [h1, h2, ↓reduceIte] at hceq
      omega
    · have hv1_hi : v₁ = hi e₁ := hv1_cases.resolve_left h1
      have hv2_hi : v₂ = hi e₂ := hv2_cases.resolve_left h2
      simp only [h1, h2, ↓reduceIte] at hceq
      have hφ_eq : φ (lo e₂) (hi e₂) = φ (lo e₁) (hi e₁) := by omega
      subst hv1_hi; subst hv2_hi
      have hlo_lt : σ₀ (lo e₂) < σ₀ (lo e₁) := by
        dsimp [lexCode] at hlex_lt_12
        nlinarith
      exact hφ_nest (lo e₂) (hi e₂) (lo e₁) (hi e₁)
        (hlo_hi_adj e₂) (hlo_hi_adj e₁) hlo_lt (hlo_hi_lt e₁) hax hφ_eq

def c1 {b : ℕ} : Option (Fin b) → ℕ
  | none => 0
  | some l => l.val + 1

lemma d9 {b : ℕ} (u : Option (Fin b)) : c1 u < b + 1 := by
  cases u with
  | none => simp [c1]
  | some l => exact Nat.succ_lt_succ l.isLt

lemma g4 {b : ℕ} : Function.Injective (@c1 b) := by
  intro u v h
  cases u <;> cases v <;> simp [c1] at h
  · rfl
  · exact congrArg some (Fin.ext h)

lemma e4 (b n : ℕ) : e0 (prodStarHex b n) 4 := by
  classical
  let B : ℕ := b + 1
  let σ : Option (Fin b) × (Fin n × Fin n) → ℕ :=
    fun v => (v.2.2.val * n + v.2.1.val) * B + c1 v.1
  have hσ_inj : Function.Injective σ := by
    intro u v huv
    dsimp [σ] at huv
    have hu1 := d9 u.1
    have hv1 := d9 v.1
    have hg : u.2.2.val * n + u.2.1.val = v.2.2.val * n + v.2.1.val := by
      dsimp [B] at huv
      nlinarith
    have hs : c1 u.1 = c1 v.1 := by
      rw [hg] at huv
      omega
    have hu2 := u.2.1.isLt
    have hv2 := v.2.1.isLt
    have hy : u.2.2.val = v.2.2.val := by nlinarith
    have hx : u.2.1.val = v.2.1.val := by
      rw [hy] at hg
      omega
    exact Prod.ext (g4 hs) (Prod.ext (Fin.ext hx) (Fin.ext hy))
  let φ : (Option (Fin b) × (Fin n × Fin n)) → (Option (Fin b) × (Fin n × Fin n)) → ℕ :=
    fun u v =>
      if u.1 ≠ v.1 then 0
      else if u.2.2 = v.2.2 then 1
      else if u.2.1 = v.2.1 then 2
      else 3
  refine ⟨σ, hσ_inj, φ, ?_, ?_⟩
  · intro u v _
    dsimp [φ]
    split_ifs <;> omega
  · intro v w x y hvw hxy hvx hxy_lt hyw hφeq
    have hdiff : ∀ a c, (prodStarHex b n).Adj a c → σ a < σ c →
        (φ a c = 0 ∧ a.1 = none ∧ a.2 = c.2) ∨
        (φ a c = 1 ∧ σ c = σ a + B) ∨
        (φ a c = 2 ∧ σ c = σ a + n * B) ∨
        (φ a c = 3 ∧ σ c = σ a + (n + 1) * B) := by
      intro a c hac hlt
      rcases hac with ⟨h2, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩ | ⟨h1, hdir | hdir⟩
      · left
        have hne : a.1 ≠ c.1 := by
          intro heq
          rw [← heq, h1] at h3
          simp at h3
        exact ⟨by simp [φ, hne], h1, h2⟩
      · exfalso
        dsimp [σ] at hlt
        rw [h2, h3] at hlt
        cases ha : a.1 with
        | none => simp [ha] at h1
        | some l =>
          rw [ha] at hlt
          simp [c1] at hlt
      · right
        have hne_c : ¬ a.1 ≠ c.1 := not_not.mpr h1
        rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · left
          refine ⟨by simp [φ, h1, hy], ?_⟩
          dsimp [σ]; rw [h1, ← hx, ← hy]; ring
        · right; left
          have hyn : a.2.2 ≠ c.2.2 := fun h => by rw [h] at hy; omega
          refine ⟨by simp [φ, h1, hyn, hx], ?_⟩
          dsimp [σ]; rw [h1, ← hx, ← hy]; ring
        · right; right
          have hyn : a.2.2 ≠ c.2.2 := fun h => by rw [h] at hy; omega
          have hxn : a.2.1 ≠ c.2.1 := fun h => by rw [h] at hx; omega
          refine ⟨by simp [φ, h1, hyn, hxn], ?_⟩
          dsimp [σ]; rw [h1, ← hx, ← hy]; ring
      · exfalso
        dsimp [σ] at hlt
        rw [h1] at hlt
        have hB : 0 < B := Nat.succ_pos b
        rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [← hx, ← hy] at hlt; nlinarith
        · rw [← hx, ← hy] at hlt; nlinarith
        · rw [← hx, ← hy] at hlt; nlinarith
    have h1 := hdiff v w hvw (lt_trans hvx (lt_trans hxy_lt hyw))
    have h2 := hdiff x y hxy hxy_lt
    rcases h1 with ⟨hc1, hv1, hvw2⟩ | ⟨hc1, hlen1⟩ | ⟨hc1, hlen1⟩ | ⟨hc1, hlen1⟩ <;>
      rcases h2 with ⟨hc2, hx1, hxy2⟩ | ⟨hc2, hlen2⟩ | ⟨hc2, hlen2⟩ | ⟨hc2, hlen2⟩
    · dsimp [σ] at hvx hyw
      rw [hv1, hx1] at hvx
      rw [← hvw2, ← hxy2] at hyw
      simp only [c1, Nat.add_zero] at hvx
      have hw1 : c1 w.1 < B := d9 w.1
      have hvw_g : v.2.2.val * n + v.2.1.val < x.2.2.val * n + x.2.1.val := by
        nlinarith
      nlinarith
    all_goals omega

lemma e1 (b n : ℕ) :
    HasBookEmbedding (subdivision (prodStarHex b n)) 8 := by
  have h := e7 (prodStarHex b n) 4 (e4 b n)
  simpa using h

/-! ### Section 3: Pigeonhole, Erdos-Szekeres, and Max-Degree-2 Paths -/

def b4 (n s : ℕ) : Type :=
  (Fin n × Fin n) × (Fin n × Fin n) → Bool × Fin (s + 1)

noncomputable instance instFintypeLeafSigType (n s : ℕ) : Fintype (b4 n s) := by
  unfold b4
  infer_instance

lemma f1 {b n s C : ℕ}
    (σ : Option (Fin b) × (Fin n × Fin n) → ℕ)
    (c : (Option (Fin b) × (Fin n × Fin n)) → (Option (Fin b) × (Fin n × Fin n)) → ℕ)
    (hc : ∀ u v, (prodStarHex b n).Adj u v → c u v < s)
    (hb : Fintype.card (b4 n s) * C ≤ b) :
    ∃ u : Fin C → Fin b, Function.Injective u ∧
      (∀ i j : Fin C, ∀ p q : Fin n × Fin n,
        (σ (some (u i), p) < σ (some (u i), q) ↔ σ (some (u j), p) < σ (some (u j), q))) ∧
      (∀ i j : Fin C, ∀ p q : Fin n × Fin n, (a5 n).Adj p q →
        c (some (u i), p) (some (u i), q) = c (some (u j), p) (some (u j), q)) := by
  classical
  let sig : Fin b → b4 n s := fun v pq =>
    (decide (σ (some v, pq.1) < σ (some v, pq.2)),
      ⟨min (c (some v, pq.1) (some v, pq.2)) s, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  have hne : (Finset.univ : Finset (b4 n s)).Nonempty :=
    ⟨fun _ => (false, ⟨0, Nat.succ_pos s⟩), Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (b4 n s)).card * C ≤
      (Finset.univ : Finset (Fin b)).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hb
  obtain ⟨y, _, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := sig) (s := (Finset.univ : Finset (Fin b))) (t := (Finset.univ : Finset (b4 n s)))
    (fun _ _ => Finset.mem_univ _) hne hcard
  let L : Finset (Fin b) := (Finset.univ : Finset (Fin b)).filter (fun x => sig x = y)
  have hCL : C ≤ L.card := hy
  let emb : Fin L.card ↪o Fin b := L.orderEmbOfFin rfl
  let u : Fin C → Fin b := fun i => emb ⟨i.val, lt_of_lt_of_le i.isLt hCL⟩
  have hu_mem : ∀ i : Fin C, u i ∈ L := fun i => L.orderEmbOfFin_mem rfl _
  have hu_sig : ∀ i : Fin C, sig (u i) = y := fun i => (Finset.mem_filter.mp (hu_mem i)).2
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := emb.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  · intro i j p q
    have h1 := congrFun (hu_sig i) (p, q)
    have h2 := congrFun (hu_sig j) (p, q)
    have h3 : (sig (u i) (p, q)).1 = (sig (u j) (p, q)).1 := by rw [h1, h2]
    simpa [sig] using h3
  · intro i j p q hpq
    have h1 := congrFun (hu_sig i) (p, q)
    have h2 := congrFun (hu_sig j) (p, q)
    have h3 : ((sig (u i) (p, q)).2).val = ((sig (u j) (p, q)).2).val := by rw [h1, h2]
    dsimp [sig] at h3
    have hci : c (some (u i), p) (some (u i), q) < s :=
      hc _ _ (b3 (some (u i)) hpq)
    have hcj : c (some (u j), p) (some (u j), q) < s :=
      hc _ _ (b3 (some (u j)) hpq)
    rw [Nat.min_eq_left (le_of_lt hci), Nat.min_eq_left (le_of_lt hcj)] at h3
    exact h3

def a8 {N : ℕ} (R : ℕ → ℕ → Prop) (f : Fin N → ℕ) (i : Fin N) (k : ℕ) : Prop :=
  ∃ g : Fin (k + 1) → Fin N, StrictMono g ∧
    (∀ a b : Fin (k + 1), a < b → R (f (g a)) (f (g b))) ∧
    g ⟨k, Nat.lt_succ_self k⟩ = i

lemma d2 {N : ℕ} (R : ℕ → ℕ → Prop) (f : Fin N → ℕ) (i : Fin N) :
    a8 R f i 0 := by
  refine ⟨fun _ => i, ?_, ?_, rfl⟩
  · intro a b hab
    omega
  · intro a b hab
    omega

lemma b6 {N : ℕ} {R : ℕ → ℕ → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z)
    {f : Fin N → ℕ} {i j : Fin N} {k : ℕ}
    (hk : a8 R f i k) (hij : i < j) (hR : R (f i) (f j)) :
    a8 R f j (k + 1) := by
  rcases hk with ⟨g, hg_mono, hg_R, hg_end⟩
  let g' : Fin (k + 2) → Fin N := fun t =>
    if ht : t.val < k + 1 then g ⟨t.val, ht⟩ else j
  refine ⟨g', ?_, ?_, ?_⟩
  · intro a b hab
    dsimp [g']
    split_ifs with ha hb hb
    · exact hg_mono (show (⟨a.val, ha⟩ : Fin (k + 1)) < ⟨b.val, hb⟩ from hab)
    · have ha_le : (⟨a.val, ha⟩ : Fin (k + 1)) ≤ ⟨k, Nat.lt_succ_self k⟩ := by
        change a.val ≤ k; omega
      have h1 : g ⟨a.val, ha⟩ ≤ g ⟨k, Nat.lt_succ_self k⟩ := hg_mono.monotone ha_le
      rw [hg_end] at h1
      exact lt_of_le_of_lt h1 hij
    · omega
    · omega
  · intro a b hab
    dsimp [g']
    split_ifs with ha hb hb
    · exact hg_R ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
    · by_cases hak : a.val = k
      · have hga : g ⟨a.val, ha⟩ = i := by
          have : (⟨a.val, ha⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hak
          rw [this, hg_end]
        rw [hga]
        exact hR
      · have halt : (⟨a.val, ha⟩ : Fin (k + 1)) < ⟨k, Nat.lt_succ_self k⟩ := by
          change a.val < k; omega
        have h1 := hg_R ⟨a.val, ha⟩ ⟨k, Nat.lt_succ_self k⟩ halt
        rw [hg_end] at h1
        exact htrans _ _ _ h1 hR
    · omega
    · omega
  · simp [g']

lemma g1 (d : ℕ) (f : Fin (d * d + 1) → ℕ) (hf : Function.Injective f) :
    ∃ g : Fin d → Fin (d * d + 1), StrictMono g ∧ (StrictMono (f ∘ g) ∨ StrictAnti (f ∘ g)) := by
  classical
  cases d with
  | zero =>
    exact ⟨Fin.elim0, fun a => a.elim0, Or.inl (fun a => a.elim0)⟩
  | succ d' =>
    let d := d' + 1
    by_contra hno
    push Not at hno
    have hno_inc : ∀ i k, a8 (· < ·) f i k → k < d := by
      intro i k hk
      by_contra hge
      have hle : d ≤ k + 1 := by omega
      rcases hk with ⟨g, hg_mono, hg_R, _⟩
      let g' : Fin d → Fin (d * d + 1) := fun t => g ⟨t.val, lt_of_lt_of_le t.isLt hle⟩
      have hg'_mono : StrictMono g' := fun a b hab => hg_mono hab
      have hfg'_mono : StrictMono (f ∘ g') := fun a b hab => hg_R _ _ hab
      exact (hno g' hg'_mono).1 hfg'_mono
    have hno_dec : ∀ i k, a8 (· > ·) f i k → k < d := by
      intro i k hk
      by_contra hge
      have hle : d ≤ k + 1 := by omega
      rcases hk with ⟨g, hg_mono, hg_R, _⟩
      let g' : Fin d → Fin (d * d + 1) := fun t => g ⟨t.val, lt_of_lt_of_le t.isLt hle⟩
      have hg'_mono : StrictMono g' := fun a b hab => hg_mono hab
      have hfg'_anti : StrictAnti (f ∘ g') := fun a b hab => hg_R _ _ hab
      exact (hno g' hg'_mono).2 hfg'_anti
    let Sinc : Fin (d * d + 1) → Finset ℕ := fun i =>
      (Finset.range d).filter (fun k => a8 (· < ·) f i k)
    let Sdec : Fin (d * d + 1) → Finset ℕ := fun i =>
      (Finset.range d).filter (fun k => a8 (· > ·) f i k)
    have hSinc_ne : ∀ i, (Sinc i).Nonempty := fun i =>
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos d'), d2 _ f i⟩⟩
    have hSdec_ne : ∀ i, (Sdec i).Nonempty := fun i =>
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos d'), d2 _ f i⟩⟩
    let a : Fin (d * d + 1) → Fin d := fun i =>
      ⟨(Sinc i).max' (hSinc_ne i),
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (Sinc i) (hSinc_ne i))).1⟩
    let b : Fin (d * d + 1) → Fin d := fun i =>
      ⟨(Sdec i).max' (hSdec_ne i),
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (Sdec i) (hSdec_ne i))).1⟩
    have ha_has : ∀ i, a8 (· < ·) f i (a i).val :=
      fun i => (Finset.mem_filter.mp (Finset.max'_mem (Sinc i) (hSinc_ne i))).2
    have hb_has : ∀ i, a8 (· > ·) f i (b i).val :=
      fun i => (Finset.mem_filter.mp (Finset.max'_mem (Sdec i) (hSdec_ne i))).2
    have ha_max : ∀ i k, a8 (· < ·) f i k → k ≤ (a i).val := fun i k hk =>
      Finset.le_max' (Sinc i) k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hno_inc i k hk), hk⟩)
    have hb_max : ∀ i k, a8 (· > ·) f i k → k ≤ (b i).val := fun i k hk =>
      Finset.le_max' (Sdec i) k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hno_dec i k hk), hk⟩)
    have hinj : Function.Injective (fun i => (a i, b i)) := by
      intro i j hij
      by_contra hne
      have hab : a i = a j ∧ b i = b j := Prod.mk.inj hij
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases lt_or_gt_of_ne (fun heq => hne (hf heq)) with hflt | hfgt
        · have hstep := b6 (R := (· < ·)) (fun _ _ _ => lt_trans) (ha_has i) hlt hflt
          have hle := ha_max j _ hstep
          rw [hab.1] at hle
          omega
        · have hstep := b6 (R := (· > ·)) (fun _ _ _ h1 h2 => lt_trans h2 h1) (hb_has i) hlt hfgt
          have hle := hb_max j _ hstep
          rw [hab.2] at hle
          omega
      · rcases lt_or_gt_of_ne (fun heq => hne (hf heq).symm) with hflt | hfgt
        · have hstep := b6 (R := (· < ·)) (fun _ _ _ => lt_trans) (ha_has j) hgt hflt
          have hle := ha_max i _ hstep
          rw [hab.1] at hle
          omega
        · have hstep := b6 (R := (· > ·)) (fun _ _ _ h1 h2 => lt_trans h2 h1) (hb_has j) hgt hfgt
          have hle := hb_max i _ hstep
          rw [hab.2] at hle
          omega
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [Fintype.card_prod, Fintype.card_fin] at hcard

def d1 (d : ℕ) : ℕ → ℕ
  | 0 => d
  | m + 1 => d1 d m * d1 d m + 1

lemma d0 {α : Type} (d : ℕ) :
    ∀ (L : List α) (F : α → Fin (d1 d L.length) → ℕ),
      (∀ x ∈ L, Function.Injective (F x)) →
      ∃ g : Fin d → Fin (d1 d L.length), StrictMono g ∧
        ∀ x ∈ L, StrictMono (F x ∘ g) ∨ StrictAnti (F x ∘ g)
  | [], _, _ => ⟨id, strictMono_id, fun _ hx => by simp at hx⟩
  | a :: rest, F, hF => by
    have ha_inj : Function.Injective (F a) := hF a (List.mem_cons_self ..)
    obtain ⟨g₁, hg₁_mono, hg₁_m⟩ := g1 (d1 d rest.length) (F a) ha_inj
    have hrest_inj : ∀ x ∈ rest, Function.Injective (F x ∘ g₁) :=
      fun x hx => (hF x (List.mem_cons_of_mem a hx)).comp hg₁_mono.injective
    obtain ⟨g₂, hg₂_mono, hg₂_m⟩ := d0 d rest (fun x => F x ∘ g₁) hrest_inj
    refine ⟨g₁ ∘ g₂, hg₁_mono.comp hg₂_mono, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · rcases hg₁_m with hm | hm
      · exact Or.inl (hm.comp hg₂_mono)
      · exact Or.inr (hm.comp_strictMono hg₂_mono)
    · exact hg₂_m x hx_rest

def e2 {V : Type} (D : SimpleGraph V) (w : List V) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < w.length), D.Adj w[i] w[i + 1]

lemma e9 {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) (v₀ : V)
    (hmax : ∀ v a b c : V, D.Adj v a → D.Adj v b → D.Adj v c → a = b ∨ a = c ∨ b = c)
    (hv₀_ex : ∃ u, D.Adj v₀ u)
    (hv₀_uniq : ∀ a b, D.Adj v₀ a → D.Adj v₀ b → a = b) :
    ∃ (w : List V) (h2 : 2 ≤ w.length), w.Nodup ∧ e2 D w ∧ w[0] = v₀ ∧
      w[w.length - 1] ≠ v₀ ∧
      (∀ a b, D.Adj w[w.length - 1] a → D.Adj w[w.length - 1] b → a = b) := by
  classical
  let Good (w : List V) : Prop :=
    2 ≤ w.length ∧ w.Nodup ∧ e2 D w ∧ w.head? = some v₀
  have hlen_le : ∀ w, Good w → w.length ≤ Fintype.card V := by
    intro w hw
    have h1 : w.toFinset.card = w.length := List.toFinset_card_of_nodup hw.2.1
    rw [← h1]
    exact Finset.card_le_univ _
  obtain ⟨u₀, hu₀⟩ := hv₀_ex
  have hgood0 : Good [v₀, u₀] := by
    refine ⟨by simp, ?_, ?_, rfl⟩
    · simp [D.ne_of_adj hu₀]
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact hu₀
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun k => ∃ w, Good w ∧ w.length = k)
  have hS_ne : S.Nonempty := by
    refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [v₀, u₀], hgood0, rfl⟩⟩
    have := hlen_le [v₀, u₀] hgood0
    simp at this
    omega
  let kmax := S.max' hS_ne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨w, hw_good, hw_len⟩ := (Finset.mem_filter.mp hkmax_mem).2
  rcases hw_good with ⟨h2, hnodup, hadj, hhead⟩
  have hw0 : w[0] = v₀ := by
    cases w with
    | nil => simp at h2
    | cons a l =>
      simp at hhead
      exact hhead
  have hget_inj : ∀ (p q : ℕ) (hp : p < w.length) (hq : q < w.length), w[p] = w[q] → p = q := by
    intro p q hp hq hpq
    have hfin := List.nodup_iff_injective_getElem.mp hnodup
      (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq
    exact congrArg Fin.val hfin
  have hlast_ne : w[w.length - 1] ≠ v₀ := by
    intro heq
    have heq' : w[w.length - 1] = w[0] := heq.trans hw0.symm
    have hidx := hget_inj (w.length - 1) 0 (by omega) (by omega) heq'
    omega
  have hprev_adj : D.Adj w[w.length - 1] w[w.length - 2] := by
    have h := hadj (w.length - 2) (by omega)
    have hidx : w.length - 2 + 1 = w.length - 1 := by omega
    simp only [hidx] at h
    exact D.adj_symm h
  have huniq : ∀ z, D.Adj w[w.length - 1] z → z = w[w.length - 2] := by
    intro z hz
    by_contra hzne
    by_cases hmem : z ∈ w
    · obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hj_ne1 : j ≠ w.length - 1 := fun h => by
        subst h; exact D.loopless.irrefl _ hz
      have hj_ne2 : j ≠ w.length - 2 := fun h => by
        subst h; exact hzne rfl
      have hj_lt2 : j + 1 < w.length - 1 := by omega
      by_cases hj0 : j = 0
      · subst hj0
        have hz0 : D.Adj w[w.length - 1] v₀ := by simpa [hw0] using hz
        have h1 : D.Adj v₀ w[1] := by
          have := hadj 0 (by omega)
          rwa [hw0] at this
        have heq := hv₀_uniq w[w.length - 1] w[1] (D.adj_symm hz0) h1
        have hidx := hget_inj (w.length - 1) 1 (by omega) (by omega) heq
        omega
      · have ha1 : D.Adj w[j] w[j - 1] := by
          have h := hadj (j - 1) (by omega)
          have hidx : j - 1 + 1 = j := by omega
          simp only [hidx] at h
          exact D.adj_symm h
        have ha2 : D.Adj w[j] w[j + 1] := hadj j (by omega)
        have ha3 : D.Adj w[j] w[w.length - 1] := D.adj_symm hz
        have htri := hmax w[j] w[j - 1] w[j + 1] w[w.length - 1] ha1 ha2 ha3
        rcases htri with h | h | h
        · have hidx := hget_inj (j - 1) (j + 1) (by omega) (by omega) h; omega
        · have hidx := hget_inj (j - 1) (w.length - 1) (by omega) (by omega) h; omega
        · have hidx := hget_inj (j + 1) (w.length - 1) (by omega) (by omega) h; omega
    · let w' := w ++ [z]
      have hw'_good : Good w' := by
        refine ⟨by simp [w']; omega, ?_, ?_, ?_⟩
        · exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton z, fun a ha b hb hab => by
            simp at hb; subst hb; subst hab; exact hmem ha⟩
        · intro i hi
          simp [w'] at hi
          by_cases hlt : i + 1 < w.length
          · simp only [w', List.getElem_append_left (by omega : i < w.length),
              List.getElem_append_left hlt]
            exact hadj i hlt
          · have hi_eq : i = w.length - 1 := by omega
            subst hi_eq
            have hidx1 : w.length - 1 < w.length := by omega
            have hidx2 : ¬ w.length - 1 + 1 < w.length := by omega
            simp only [w', List.getElem_append_left hidx1, List.getElem_append_right (by omega : w.length ≤ w.length - 1 + 1)]
            have hzero : w.length - 1 + 1 - w.length = 0 := by omega
            simp only [hzero, List.getElem_singleton]
            exact hz
        · cases w with
          | nil => simp at h2
          | cons a l => simpa [w'] using hhead
      have hw'_le : w'.length ≤ Fintype.card V := hlen_le w' hw'_good
      have hmemS : w'.length ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), w', hw'_good, rfl⟩
      have hle_max : w'.length ≤ kmax := Finset.le_max' S _ hmemS
      simp [w'] at hle_max
      omega
  refine ⟨w, h2, hnodup, hadj, hw0, hlast_ne, ?_⟩
  intro a b ha hb
  rw [huniq a ha, huniq b hb]

/-! ### Section 4: The Hex Lemma via Gale's Degree-2 Dual Graph Proof -/

abbrev a6 (n : ℕ) : Type := Fin (n + 2) × Fin (n + 2)
abbrev c2 (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1) × Bool

def a4 {n : ℕ} (k : Fin (n + 1)) : Fin (n + 2) := ⟨k.val, by omega⟩
def a3 {n : ℕ} (k : Fin (n + 1)) : Fin (n + 2) := ⟨k.val + 1, by omega⟩

def a2 {n : ℕ} (c : Fin n × Fin n → Bool) (p : a6 n) : Bool :=
  if hx1 : 1 ≤ p.1.val then
    if hxn : p.1.val ≤ n then
      if hy1 : 1 ≤ p.2.val then
        if hyn : p.2.val ≤ n then
          c (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
        else true
      else true
    else if p.2.val = 0 then true else false
  else if p.2.val = 0 then true else false

lemma c0 {n : ℕ} (c : Fin n × Fin n → Bool) {p : a6 n} (hy : p.2.val = 0) :
    a2 c p = true := by
  unfold a2
  split_ifs <;> first | rfl | omega

lemma b7 {n : ℕ} (c : Fin n × Fin n → Bool) {p : a6 n}
    (hx : p.1.val = 0) (hy : 1 ≤ p.2.val) : a2 c p = false := by
  unfold a2
  split_ifs <;> first | rfl | omega

lemma c3 {n : ℕ} (c : Fin n × Fin n → Bool) {p : a6 n}
    (hx : p.1.val = n + 1) (hy : 1 ≤ p.2.val) : a2 c p = false := by
  unfold a2
  split_ifs <;> first | rfl | omega

lemma b5 {n : ℕ} (c : Fin n × Fin n → Bool) {p : a6 n}
    (hx1 : 1 ≤ p.1.val) (hxn : p.1.val ≤ n) (hy : p.2.val = n + 1) :
    a2 c p = true := by
  unfold a2
  split_ifs <;> first | rfl | omega

lemma b8 {n : ℕ} (c : Fin n × Fin n → Bool) {p : a6 n}
    (hx1 : 1 ≤ p.1.val) (hxn : p.1.val ≤ n) (hy1 : 1 ≤ p.2.val) (hyn : p.2.val ≤ n) :
    a2 c p = c (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩) := by
  unfold a2
  simp only [hx1, hxn, hy1, hyn, ↓reduceDIte]

lemma c5 {n : ℕ} (c : Fin n × Fin n → Bool) {p : a6 n}
    (hcol : a2 c p = false) (hx1 : 1 ≤ p.1.val) (hxn : p.1.val ≤ n) :
    1 ≤ p.2.val ∧ p.2.val ≤ n := by
  constructor
  · by_contra h
    have hy0 : p.2.val = 0 := by omega
    rw [c0 c hy0] at hcol
    exact Bool.noConfusion hcol
  · by_contra h
    have hyn : p.2.val = n + 1 := by omega
    rw [b5 c hx1 hxn hyn] at hcol
    exact Bool.noConfusion hcol

lemma c7 {n : ℕ} (c : Fin n × Fin n → Bool) {p : a6 n}
    (hcol : a2 c p = true) (hy1 : 1 ≤ p.2.val) (_hyn : p.2.val ≤ n) :
    1 ≤ p.1.val ∧ p.1.val ≤ n := by
  constructor
  · by_contra h
    have hx0 : p.1.val = 0 := by omega
    rw [b7 c hx0 hy1] at hcol
    exact Bool.noConfusion hcol
  · by_contra h
    have hxn : p.1.val = n + 1 := by omega
    rw [c3 c hxn hy1] at hcol
    exact Bool.noConfusion hcol

def b9 {n : ℕ} (t : c2 n) : Fin 3 → a6 n
  | ⟨0, _⟩ => (a4 t.1, a4 t.2.1)
  | ⟨1, _⟩ => if t.2.2 then (a4 t.1, a3 t.2.1) else (a3 t.1, a4 t.2.1)
  | ⟨2, _⟩ => (a3 t.1, a3 t.2.1)

def b2 {n : ℕ} (p : a6 n) (t : c2 n) : Prop :=
  p = b9 t 0 ∨ p = b9 t 1 ∨ p = b9 t 2

def a1 {n : ℕ} (t : c2 n) : Fin 3 → a6 n × a6 n
  | ⟨0, _⟩ => if t.2.2 then ((a4 t.1, a3 t.2.1), (a3 t.1, a3 t.2.1))
              else ((a4 t.1, a4 t.2.1), (a3 t.1, a4 t.2.1))
  | ⟨1, _⟩ => if t.2.2 then ((a4 t.1, a4 t.2.1), (a4 t.1, a3 t.2.1))
              else ((a3 t.1, a4 t.2.1), (a3 t.1, a3 t.2.1))
  | ⟨2, _⟩ => ((a4 t.1, a4 t.2.1), (a3 t.1, a3 t.2.1))

def a7 {n : ℕ} (t : c2 n) : Fin 3 → Option (c2 n)
  | ⟨0, _⟩ =>
    if t.2.2 then
      if h : t.2.1.val < n then some (t.1, ⟨t.2.1.val + 1, by omega⟩, false) else none
    else
      if h : 0 < t.2.1.val then some (t.1, ⟨t.2.1.val - 1, by omega⟩, true) else none
  | ⟨1, _⟩ =>
    if t.2.2 then
      if h : 0 < t.1.val then some (⟨t.1.val - 1, by omega⟩, t.2.1, false) else none
    else
      if h : t.1.val < n then some (⟨t.1.val + 1, by omega⟩, t.2.1, true) else none
  | ⟨2, _⟩ => some (t.1, t.2.1, !t.2.2)

lemma d3 {n : ℕ} (t : c2 n) (s : Fin 3) :
    b2 (a1 t s).1 t ∧ b2 (a1 t s).2 t := by
  rcases t with ⟨x, y, b⟩
  fin_cases s <;> cases b <;> simp [b2, a1, b9]

lemma d6 {n : ℕ} {t : c2 n} {p q : a6 n}
    (hp : b2 p t) (hq : b2 q t) :
    p = q ∨ (a5 (n + 2)).Adj p q := by
  rcases t with ⟨x, y, b⟩
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  all_goals try exact Or.inl rfl
  all_goals
    right
    cases b <;> dsimp only [b9, a4, a3, a5, d8, ite_true, ite_false]
  all_goals first
    | exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

lemma e8 {n : ℕ} {t₁ t₂ : c2 n} {s : Fin 3} (h : a7 t₁ s = some t₂) :
    a7 t₂ s = some t₁ ∧ a1 t₂ s = a1 t₁ s := by
  rcases t₁ with ⟨x, y, b⟩
  fin_cases s <;> cases b <;> simp only [a7, Bool.false_eq_true, ↓reduceIte] at h
  · split_ifs at h with hy
    injection h with h'; subst h'
    have hy1 : y.val - 1 < n := by omega
    constructor
    · simp only [a7, ↓reduceIte, hy1, ↓reduceDIte]
      congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    · simp only [a1, a4, a3, Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext (Prod.ext rfl (Fin.ext (by dsimp; omega))) (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  · split_ifs at h with hy
    injection h with h'; subst h'
    have hy1 : 0 < y.val + 1 := by omega
    constructor
    · simp only [a7, Bool.false_eq_true, ↓reduceIte, hy1, ↓reduceDIte]
      congr 1
    · simp only [a1, a4, a3, Bool.false_eq_true, ↓reduceIte]
  · split_ifs at h with hx
    injection h with h'; subst h'
    have hx1 : 0 < x.val + 1 := by omega
    constructor
    · simp only [a7, ↓reduceIte, hx1, ↓reduceDIte]
      congr 1
    · simp only [a1, a4, a3, Bool.false_eq_true, ↓reduceIte]
  · split_ifs at h with hx
    injection h with h'; subst h'
    have hx1 : x.val - 1 < n := by omega
    constructor
    · simp only [a7, Bool.false_eq_true, ↓reduceIte, hx1, ↓reduceDIte]
      congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · simp only [a1, a4, a3, Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) rfl) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  · injection h with h'; subst h'
    simp [a7, a1]
  · injection h with h'; subst h'
    simp [a7, a1]

lemma f9 {n : ℕ} (t : c2 n) (s : Fin 3) : a7 t s ≠ some t := by
  rcases t with ⟨x, y, b⟩
  fin_cases s <;> cases b <;> simp only [a7, Bool.false_eq_true, ↓reduceIte] <;>
    (try split_ifs) <;> simp

lemma f7 {n : ℕ} {t t' : c2 n} {s₁ s₂ : Fin 3}
    (h1 : a7 t s₁ = some t') (h2 : a7 t s₂ = some t') : s₁ = s₂ := by
  rcases t with ⟨x, y, b⟩
  fin_cases s₁ <;> fin_cases s₂
  all_goals try rfl
  all_goals
    cases b <;> simp only [a7, Bool.false_eq_true, ↓reduceIte] at h1 h2
    all_goals try split_ifs at h1
    all_goals try split_ifs at h2
    all_goals
      have h12 := h1.trans h2.symm
      injection h12 with heq
      have hx := congrArg (fun z : c2 n => z.1.val) heq
      have hy := congrArg (fun z : c2 n => z.2.1.val) heq
      simp at hx hy
      try omega

def a0 {n : ℕ} (col : a6 n → Bool) (t : c2 n) (s : Fin 3) : Prop :=
  col (a1 t s).1 ≠ col (a1 t s).2

lemma c6 {n : ℕ} (col : a6 n → Bool) (t : c2 n) :
    ¬ (a0 col t 0 ∧ a0 col t 1 ∧ a0 col t 2) := by
  rcases t with ⟨x, y, b⟩
  cases b
  · simp only [a0, a1, Bool.false_eq_true, ↓reduceIte]
    cases col (a4 x, a4 y) <;> cases col (a3 x, a4 y) <;>
      cases col (a3 x, a3 y) <;> simp
  · simp only [a0, a1, ↓reduceIte]
    cases col (a4 x, a4 y) <;> cases col (a4 x, a3 y) <;>
      cases col (a3 x, a3 y) <;> simp

lemma d4 {n : ℕ} (col : a6 n → Bool) (t : c2 n) (s₁ : Fin 3)
    (h : a0 col t s₁) : ∃ s₂ : Fin 3, s₂ ≠ s₁ ∧ a0 col t s₂ := by
  rcases t with ⟨x, y, b⟩
  cases b
  · fin_cases s₁ <;> simp only [a0, a1, Bool.false_eq_true, ↓reduceIte] at h
    · cases h0 : col (a4 x, a4 y) <;> cases h1 : col (a3 x, a4 y) <;>
        cases h2 : col (a3 x, a3 y) <;> simp_all
      · exact ⟨1, by decide, by simp [a0, a1, h1, h2]⟩
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
      · exact ⟨1, by decide, by simp [a0, a1, h1, h2]⟩
    · cases h0 : col (a4 x, a4 y) <;> cases h1 : col (a3 x, a4 y) <;>
        cases h2 : col (a3 x, a3 y) <;> simp_all
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
      · exact ⟨0, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨0, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
    · cases h0 : col (a4 x, a4 y) <;> cases h1 : col (a3 x, a4 y) <;>
        cases h2 : col (a3 x, a3 y) <;> simp_all
      · exact ⟨1, by decide, by simp [a0, a1, h1, h2]⟩
      · exact ⟨0, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨0, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨1, by decide, by simp [a0, a1, h1, h2]⟩
  · fin_cases s₁ <;> simp only [a0, a1, ↓reduceIte] at h
    · cases h0 : col (a4 x, a4 y) <;> cases h1 : col (a4 x, a3 y) <;>
        cases h2 : col (a3 x, a3 y) <;> simp_all
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
      · exact ⟨1, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨1, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
    · cases h0 : col (a4 x, a4 y) <;> cases h1 : col (a4 x, a3 y) <;>
        cases h2 : col (a3 x, a3 y) <;> simp_all
      · exact ⟨0, by decide, by simp [a0, a1, h1, h2]⟩
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
      · exact ⟨2, by decide, by simp [a0, a1, h0, h2]⟩
      · exact ⟨0, by decide, by simp [a0, a1, h1, h2]⟩
    · cases h0 : col (a4 x, a4 y) <;> cases h1 : col (a4 x, a3 y) <;>
        cases h2 : col (a3 x, a3 y) <;> simp_all
      · exact ⟨0, by decide, by simp [a0, a1, h1, h2]⟩
      · exact ⟨1, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨1, by decide, by simp [a0, a1, h0, h1]⟩
      · exact ⟨0, by decide, by simp [a0, a1, h1, h2]⟩

def a9 {n : ℕ} (col : a6 n → Bool) : SimpleGraph (c2 n) where
  Adj t₁ t₂ := ∃ s : Fin 3, a7 t₁ s = some t₂ ∧ a0 col t₁ s
  symm := ⟨fun _ _ ⟨s, hnbr, hbi⟩ => by
    have ⟨hnbr', hends'⟩ := e8 hnbr
    exact ⟨s, hnbr', by rwa [a0, hends']⟩⟩
  loopless := ⟨fun t ⟨s, hnbr, _⟩ => f9 t s hnbr⟩

lemma f2 {n : ℕ} (col : a6 n → Bool) (t a b c : c2 n)
    (ha : (a9 col).Adj t a) (hb : (a9 col).Adj t b) (hc : (a9 col).Adj t c) :
    a = b ∨ a = c ∨ b = c := by
  rcases ha with ⟨sa, hna, hba⟩
  rcases hb with ⟨sb, hnb, hbb⟩
  rcases hc with ⟨sc, hnc, hbc⟩
  by_cases hab : sa = sb
  · subst hab; left; exact Option.some.inj (hna.symm.trans hnb)
  by_cases hac : sa = sc
  · subst hac; right; left; exact Option.some.inj (hna.symm.trans hnc)
  by_cases hbc' : sb = sc
  · subst hbc'; right; right; exact Option.some.inj (hnb.symm.trans hnc)
  exfalso
  have hall : ∀ s : Fin 3, a0 col t s := by
    intro s
    have hmem : s = sa ∨ s = sb ∨ s = sc := by omega
    rcases hmem with rfl | rfl | rfl <;> assumption
  exact c6 col t ⟨hall 0, hall 1, hall 2⟩

lemma e3 {n : ℕ} (col : a6 n → Bool) {t a : c2 n}
    (ha : (a9 col).Adj t a)
    (huniq : ∀ u v, (a9 col).Adj t u → (a9 col).Adj t v → u = v) :
    ∃ s : Fin 3, a7 t s = none ∧ a0 col t s := by
  rcases ha with ⟨s₁, hnbr₁, hbi₁⟩
  obtain ⟨s₂, hne, hbi₂⟩ := d4 col t s₁ hbi₁
  cases hnbr₂ : a7 t s₂ with
  | none => exact ⟨s₂, hnbr₂, hbi₂⟩
  | some b =>
    have hb : (a9 col).Adj t b := ⟨s₂, hnbr₂, hbi₂⟩
    have hab : a = b := huniq a b ⟨s₁, hnbr₁, hbi₁⟩ hb
    subst hab
    exact absurd (f7 hnbr₂ hnbr₁) hne

lemma f6 {n : ℕ} (hn : 1 ≤ n) (c : Fin n × Fin n → Bool)
    (t : c2 n) (s : Fin 3)
    (hnone : a7 t s = none) (hbi : a0 (a2 c) t s) :
    t = (⟨0, by omega⟩, ⟨0, by omega⟩, true) ∨
    t = (⟨n, by omega⟩, ⟨0, by omega⟩, false) ∨
    t = (⟨0, by omega⟩, ⟨n, by omega⟩, true) ∨
    t = (⟨n, by omega⟩, ⟨n, by omega⟩, true) := by
  rcases t with ⟨x, y, b⟩
  fin_cases s <;> cases b <;> simp only [a7, Bool.false_eq_true, ↓reduceIte] at hnone
  · split_ifs at hnone with hy
    have hy0 : y.val = 0 := by omega
    simp only [a0, a1, Bool.false_eq_true, ↓reduceIte] at hbi
    rw [c0 c (by simp [a4, hy0]), c0 c (by simp [a4, hy0])] at hbi
    exact absurd rfl hbi
  · split_ifs at hnone with hy
    have hyn : y.val = n := by omega
    simp only [a0, a1, ↓reduceIte] at hbi
    by_cases hx0 : x.val = 0
    · right; right; left
      exact Prod.ext (Fin.ext hx0) (Prod.ext (Fin.ext hyn) rfl)
    · by_cases hxn : x.val = n
      · right; right; right
        exact Prod.ext (Fin.ext hxn) (Prod.ext (Fin.ext hyn) rfl)
      · have h1 := b5 c (p := (a4 x, a3 y))
          (by simp [a4]; omega) (by simp [a4]; omega) (by simp [a3, hyn])
        have h2 := b5 c (p := (a3 x, a3 y))
          (by simp [a3]) (by simp [a3]; omega) (by simp [a3, hyn])
        rw [h1, h2] at hbi
        exact absurd rfl hbi
  · split_ifs at hnone with hx
    have hxn : x.val = n := by omega
    simp only [a0, a1, Bool.false_eq_true, ↓reduceIte] at hbi
    by_cases hy0 : y.val = 0
    · right; left
      exact Prod.ext (Fin.ext hxn) (Prod.ext (Fin.ext hy0) rfl)
    · have h1 := c3 c (p := (a3 x, a4 y))
        (by simp [a3, hxn]) (by simp [a4]; omega)
      have h2 := c3 c (p := (a3 x, a3 y))
        (by simp [a3, hxn]) (by simp [a3])
      rw [h1, h2] at hbi
      exact absurd rfl hbi
  · split_ifs at hnone with hx
    have hx0 : x.val = 0 := by omega
    simp only [a0, a1, ↓reduceIte] at hbi
    by_cases hy0 : y.val = 0
    · left
      exact Prod.ext (Fin.ext hx0) (Prod.ext (Fin.ext hy0) rfl)
    · have h1 := b7 c (p := (a4 x, a4 y))
        (by simp [a4, hx0]) (by simp [a4]; omega)
      have h2 := b7 c (p := (a4 x, a3 y))
        (by simp [a4, hx0]) (by simp [a3])
      rw [h1, h2] at hbi
      exact absurd rfl hbi
  · cases hnone
  · cases hnone

lemma g2 {n : ℕ} (hn : 1 ≤ n) (c : Fin n × Fin n → Bool) :
    let t₀ : c2 n := (⟨0, by omega⟩, ⟨0, by omega⟩, true)
    (∃ u, (a9 (a2 c)).Adj t₀ u) ∧
    (∀ a b, (a9 (a2 c)).Adj t₀ a → (a9 (a2 c)).Adj t₀ b → a = b) := by
  intro t₀
  have hbi1 : a0 (a2 c) t₀ 1 := by
    simp only [a0, a1, t₀, ↓reduceIte]
    rw [c0 c (by simp [a4]), b7 c (by simp [a4]) (by simp [a3])]
    decide
  have hnbr1 : a7 t₀ 1 = none := by simp [a7, t₀]
  have hnbr0 : ∃ u, a7 t₀ 0 = some u := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, false), ?_⟩
    have h0n : (0 : ℕ) < n := by omega
    simp [a7, t₀, h0n]
  have hnbr2 : ∃ u, a7 t₀ 2 = some u :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, false), by simp [a7, t₀]⟩
  constructor
  · obtain ⟨s, hne, hbis⟩ := d4 (a2 c) t₀ 1 hbi1
    fin_cases s
    · obtain ⟨u, hu⟩ := hnbr0; exact ⟨u, 0, hu, hbis⟩
    · exact absurd rfl hne
    · obtain ⟨u, hu⟩ := hnbr2; exact ⟨u, 2, hu, hbis⟩
  · intro a b ⟨sa, hna, hba⟩ ⟨sb, hnb, hbb⟩
    have hsa1 : sa ≠ 1 := fun h => by subst h; rw [hnbr1] at hna; cases hna
    have hsb1 : sb ≠ 1 := fun h => by subst h; rw [hnbr1] at hnb; cases hnb
    by_cases heq : sa = sb
    · subst heq; exact Option.some.inj (hna.symm.trans hnb)
    · exfalso
      have h02 : (sa = 0 ∧ sb = 2) ∨ (sa = 2 ∧ sb = 0) := by omega
      rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c6 (a2 c) t₀ ⟨hba, hbi1, hbb⟩
      · exact c6 (a2 c) t₀ ⟨hbb, hbi1, hba⟩

def c8 {n : ℕ} (col : a6 n → Bool) (cval : Bool) :
    SimpleGraph {p : a6 n // col p = cval} where
  Adj u v := (a5 (n + 2)).Adj u.val v.val
  symm := ⟨fun _ _ h => (a5 (n + 2)).adj_symm h⟩
  loopless := ⟨fun u h => (a5 (n + 2)).loopless.irrefl u.val h⟩

def b0 {n : ℕ} (c : Fin n × Fin n → Bool) (cval : Bool) :
    SimpleGraph {p : Fin n × Fin n // c p = cval} where
  Adj u v := (a5 n).Adj u.val v.val
  symm := ⟨fun _ _ h => (a5 n).adj_symm h⟩
  loopless := ⟨fun u h => (a5 n).loopless.irrefl u.val h⟩

lemma f3 {n : ℕ} (col : a6 n → Bool) (cval : Bool)
    {t₁ t₂ : c2 n} (hadj : (a9 col).Adj t₁ t₂) :
    ∃ q : a6 n, b2 q t₁ ∧ b2 q t₂ ∧ col q = cval := by
  rcases hadj with ⟨s, hnbr, hbi⟩
  have ⟨_, hends⟩ := e8 hnbr
  have hm1 := d3 t₁ s
  have hm2 := d3 t₂ s
  rw [hends] at hm2
  cases hc1 : col (a1 t₁ s).1 <;> cases hc2 : col (a1 t₁ s).2 <;> cases cval
  all_goals try (simp [a0, hc1, hc2] at hbi)
  · exact ⟨(a1 t₁ s).1, hm1.1, hm2.1, hc1⟩
  · exact ⟨(a1 t₁ s).2, hm1.2, hm2.2, hc2⟩
  · exact ⟨(a1 t₁ s).2, hm1.2, hm2.2, hc2⟩
  · exact ⟨(a1 t₁ s).1, hm1.1, hm2.1, hc1⟩

lemma c4 {n : ℕ} (col : a6 n → Bool) (cval : Bool)
    (w : List (c2 n)) (hadj : e2 (a9 col) w)
    (hpos : 0 < w.length) (p₀ : a6 n) (hp₀v : b2 p₀ w[0]) (hp₀c : col p₀ = cval) :
    ∀ (k : ℕ) (hk : k < w.length) (p : a6 n) (_hpv : b2 p w[k]) (hpc : col p = cval),
      (c8 col cval).Reachable ⟨p₀, hp₀c⟩ ⟨p, hpc⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk p hpv hpc
    rcases d6 hp₀v hpv with rfl | ha
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ha
  | succ k ih =>
    intro hk p hpv hpc
    obtain ⟨q, hqt1, hqt2, hqc⟩ := f3 col cval (hadj k hk)
    have h1 := ih (by omega) q hqt1 hqc
    have h2 : (c8 col cval).Reachable ⟨q, hqc⟩ ⟨p, hpc⟩ := by
      rcases d6 hqt2 hpv with rfl | ha
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ha
    exact h1.trans h2

lemma e5 {n : ℕ} {p q : Fin n × Fin n} (h : (a5 n).Adj p q) :
    q.1.val ≤ p.1.val + 1 ∧ p.1.val ≤ q.1.val + 1 := by
  rcases h with h | h <;> rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [h1] <;> omega

lemma e6 {n : ℕ} {p q : Fin n × Fin n} (h : (a5 n).Adj p q) :
    q.2.val ≤ p.2.val + 1 ∧ p.2.val ≤ q.2.val + 1 := by
  rcases h with h | h <;> rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp only [h2] <;> omega

lemma f4 {n : ℕ} (hn : 1 ≤ n) (c : Fin n × Fin n → Bool) :
    ∀ {u v : {p : a6 n // a2 c p = false}}
      (_W : (c8 (a2 c) false).Walk u v),
      v.val.1.val = n + 1 →
      (u.val.1.val = 0 →
        ∃ a b : {p : Fin n × Fin n // c p = false},
          a.val.1.val = 0 ∧ b.val.1.val = n - 1 ∧ (b0 c false).Reachable a b) ∧
      (∀ (hx1 : 1 ≤ u.val.1.val) (hxn : u.val.1.val ≤ n),
        have hy := c5 c u.prop hx1 hxn
        let u' : {p : Fin n × Fin n // c p = false} :=
          ⟨(⟨u.val.1.val - 1, by omega⟩, ⟨u.val.2.val - 1, by omega⟩), by
            rw [← b8 c hx1 hxn hy.1 hy.2]; exact u.prop⟩
        (∃ b : {p : Fin n × Fin n // c p = false},
          b.val.1.val = n - 1 ∧ (b0 c false).Reachable u' b) ∨
        (∃ a b : {p : Fin n × Fin n // c p = false},
          a.val.1.val = 0 ∧ b.val.1.val = n - 1 ∧ (b0 c false).Reachable a b)) := by
  intro u v W hv
  induction W with
  | nil =>
    refine ⟨fun hu0 => by omega, fun _ hxn => by omega⟩
  | @cons u w v hadj W' ih =>
    rcases ih hv with ⟨ih0, ihInt⟩
    have hstep := e5 hadj
    constructor
    · intro hu0
      by_cases hw0 : w.val.1.val = 0
      · exact ih0 hw0
      · have hw1 : w.val.1.val = 1 := by omega
        rcases ihInt (by omega) (by omega) with ⟨b, hb, hreach⟩ | h2
        · refine ⟨_, b, ?_, hb, hreach⟩
          simp [hw1]
        · exact h2
    · intro hx1 hxn
      by_cases hwn : w.val.1.val = n + 1
      · left
        refine ⟨_, ?_, SimpleGraph.Reachable.refl _⟩
        have hun : u.val.1.val = n := by omega
        simp [hun]
      · by_cases hw0 : w.val.1.val = 0
        · right
          exact ih0 hw0
        · have hwx1 : 1 ≤ w.val.1.val := by omega
          have hwxn : w.val.1.val ≤ n := by omega
          rcases ihInt hwx1 hwxn with ⟨b, hb, hreach⟩ | h2
          · left
            have hyu := c5 c u.prop hx1 hxn
            have hyw := c5 c w.prop hwx1 hwxn
            have hadj_int : (b0 c false).Adj
                ⟨(⟨u.val.1.val - 1, by omega⟩, ⟨u.val.2.val - 1, by omega⟩), by
                  rw [← b8 c hx1 hxn hyu.1 hyu.2]; exact u.prop⟩
                ⟨(⟨w.val.1.val - 1, by omega⟩, ⟨w.val.2.val - 1, by omega⟩), by
                  rw [← b8 c hwx1 hwxn hyw.1 hyw.2]; exact w.prop⟩ := by
              change (a5 n).Adj _ _
              dsimp only [a5, d8]
              rcases hadj with h | h
              · left
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; refine ⟨by omega, Fin.ext ?_⟩; have := congrArg Fin.val h2; dsimp; omega
                · right; left; refine ⟨Fin.ext ?_, by omega⟩; have := congrArg Fin.val h1; dsimp; omega
                · right; right; exact ⟨by omega, by omega⟩
              · right
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; refine ⟨by omega, Fin.ext ?_⟩; have := congrArg Fin.val h2; dsimp; omega
                · right; left; refine ⟨Fin.ext ?_, by omega⟩; have := congrArg Fin.val h1; dsimp; omega
                · right; right; exact ⟨by omega, by omega⟩
            exact ⟨b, hb, (SimpleGraph.Adj.reachable hadj_int).trans hreach⟩
          · right
            exact h2

lemma d5 {n : ℕ} (hn : 1 ≤ n) (c : Fin n × Fin n → Bool) :
    ∀ {u v : {p : a6 n // a2 c p = true}}
      (_W : (c8 (a2 c) true).Walk u v),
      v.val.2.val = n + 1 →
      (u.val.2.val = 0 →
        ∃ a b : {p : Fin n × Fin n // c p = true},
          a.val.2.val = 0 ∧ b.val.2.val = n - 1 ∧ (b0 c true).Reachable a b) ∧
      (∀ (hy1 : 1 ≤ u.val.2.val) (hyn : u.val.2.val ≤ n),
        have hx := c7 c u.prop hy1 hyn
        let u' : {p : Fin n × Fin n // c p = true} :=
          ⟨(⟨u.val.1.val - 1, by omega⟩, ⟨u.val.2.val - 1, by omega⟩), by
            rw [← b8 c hx.1 hx.2 hy1 hyn]; exact u.prop⟩
        (∃ b : {p : Fin n × Fin n // c p = true},
          b.val.2.val = n - 1 ∧ (b0 c true).Reachable u' b) ∨
        (∃ a b : {p : Fin n × Fin n // c p = true},
          a.val.2.val = 0 ∧ b.val.2.val = n - 1 ∧ (b0 c true).Reachable a b)) := by
  intro u v W hv
  induction W with
  | nil =>
    refine ⟨fun hu0 => by omega, fun _ hyn => by omega⟩
  | @cons u w v hadj W' ih =>
    rcases ih hv with ⟨ih0, ihInt⟩
    have hstep := e6 hadj
    constructor
    · intro hu0
      by_cases hw0 : w.val.2.val = 0
      · exact ih0 hw0
      · have hw1 : w.val.2.val = 1 := by omega
        rcases ihInt (by omega) (by omega) with ⟨b, hb, hreach⟩ | h2
        · refine ⟨_, b, ?_, hb, hreach⟩
          simp [hw1]
        · exact h2
    · intro hy1 hyn
      by_cases hwn : w.val.2.val = n + 1
      · left
        refine ⟨_, ?_, SimpleGraph.Reachable.refl _⟩
        have hun : u.val.2.val = n := by omega
        simp [hun]
      · by_cases hw0 : w.val.2.val = 0
        · right
          exact ih0 hw0
        · have hwy1 : 1 ≤ w.val.2.val := by omega
          have hwyn : w.val.2.val ≤ n := by omega
          rcases ihInt hwy1 hwyn with ⟨b, hb, hreach⟩ | h2
          · left
            have hxu := c7 c u.prop hy1 hyn
            have hxw := c7 c w.prop hwy1 hwyn
            have hadj_int : (b0 c true).Adj
                ⟨(⟨u.val.1.val - 1, by omega⟩, ⟨u.val.2.val - 1, by omega⟩), by
                  rw [← b8 c hxu.1 hxu.2 hy1 hyn]; exact u.prop⟩
                ⟨(⟨w.val.1.val - 1, by omega⟩, ⟨w.val.2.val - 1, by omega⟩), by
                  rw [← b8 c hxw.1 hxw.2 hwy1 hwyn]; exact w.prop⟩ := by
              change (a5 n).Adj _ _
              dsimp only [a5, d8]
              rcases hadj with h | h
              · left
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; refine ⟨by omega, Fin.ext ?_⟩; have := congrArg Fin.val h2; dsimp; omega
                · right; left; refine ⟨Fin.ext ?_, by omega⟩; have := congrArg Fin.val h1; dsimp; omega
                · right; right; exact ⟨by omega, by omega⟩
              · right
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; refine ⟨by omega, Fin.ext ?_⟩; have := congrArg Fin.val h2; dsimp; omega
                · right; left; refine ⟨Fin.ext ?_, by omega⟩; have := congrArg Fin.val h1; dsimp; omega
                · right; right; exact ⟨by omega, by omega⟩
            exact ⟨b, hb, (SimpleGraph.Adj.reachable hadj_int).trans hreach⟩
          · right
            exact h2

lemma f8 {n : ℕ} {c : Fin n × Fin n → Bool} {cval : Bool}
    {u v : {p : Fin n × Fin n // c p = cval}}
    (W : (b0 c cval).Walk u v) :
    v.val.1.val ≤ u.val.1.val + W.length := by
  induction W with
  | nil => simp
  | cons hadj W' ih =>
    have h := (e5 hadj).1
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma d7 {n : ℕ} {c : Fin n × Fin n → Bool} {cval : Bool}
    {u v : {p : Fin n × Fin n // c p = cval}}
    (W : (b0 c cval).Walk u v) :
    v.val.2.val ≤ u.val.2.val + W.length := by
  induction W with
  | nil => simp
  | cons hadj W' ih =>
    have h := (e6 hadj).1
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma c9 {n : ℕ} (c : Fin n × Fin n → Bool) (cval : Bool)
    {u v : {p : Fin n × Fin n // c p = cval}}
    (P : (b0 c cval).Path u v) (hlen : n - 1 ≤ P.1.length) :
    ∃ p : Fin n → Fin n × Fin n, Function.Injective p ∧
      (∀ i : Fin n, ∀ h : i.val + 1 < n, (a5 n).Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ i : Fin n, c (p i) = cval) := by
  let p : Fin n → Fin n × Fin n := fun i => (P.1.getVert i.val).val
  have hsup_len : P.1.support.length = P.1.length + 1 := P.1.length_support
  have hnodup : P.1.support.Nodup := P.2.support_nodup
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : P.1.getVert i.val = P.1.getVert j.val := Subtype.ext hij
    have hi : i.val < P.1.support.length := by omega
    have hj : j.val < P.1.support.length := by omega
    have h2 : P.1.support[i.val] = P.1.support[j.val] := by
      rw [P.1.getVert_eq_support_getElem (by omega : i.val ≤ P.1.length),
          P.1.getVert_eq_support_getElem (by omega : j.val ≤ P.1.length)] at h1
      exact h1
    have hfin := List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) h2
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro i hi
    exact P.1.adj_getVert_succ (by omega : i.val < P.1.length)
  · intro i
    exact (P.1.getVert i.val).prop

lemma f0 {n : ℕ} (hn : 1 ≤ n) (c : Fin n × Fin n → Bool) :
    ∃ (cval : Bool) (p : Fin n → Fin n × Fin n), Function.Injective p ∧
      (∀ i : Fin n, ∀ h : i.val + 1 < n, (a5 n).Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ i : Fin n, c (p i) = cval) := by
  classical
  let t₀ : c2 n := (⟨0, by omega⟩, ⟨0, by omega⟩, true)
  have hstart := g2 hn c
  obtain ⟨w, h2, _, hadj, hw0, hlast_ne, hlast_uniq⟩ :=
    e9 (a9 (a2 c)) t₀
      (f2 (a2 c)) hstart.1 hstart.2
  have hprev : (a9 (a2 c)).Adj w[w.length - 1] w[w.length - 2] := by
    have h := hadj (w.length - 2) (by omega)
    have hidx : w.length - 2 + 1 = w.length - 1 := by omega
    simp only [hidx] at h
    exact (a9 (a2 c)).adj_symm h
  obtain ⟨s_out, hnone, hbi⟩ := e3 (a2 c) hprev hlast_uniq
  have hcases := f6 hn c w[w.length - 1] s_out hnone hbi
  rcases hcases with heq | heq | heq | heq
  · exact absurd heq hlast_ne
  · -- Blue path from (0, 1) in t₀ to (n+1, 1) in (n, 0, false)
    let p₀ : a6 n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    let p₁ : a6 n := (⟨n + 1, by omega⟩, ⟨1, by omega⟩)
    have hp₀v : b2 p₀ w[0] := by
      rw [hw0]; right; left; simp [b9, t₀, a4, a3, p₀]
    have hp₀c : a2 c p₀ = false := b7 c rfl (by simp [p₀])
    have hp₁v : b2 p₁ w[w.length - 1] := by
      rw [heq]; right; right; simp [b9, a3, p₁]
    have hp₁c : a2 c p₁ = false := c3 c rfl (by simp [p₁])
    have hreach := c4 (a2 c) false w hadj (by omega) p₀ hp₀v hp₀c
      (w.length - 1) (by omega) p₁ hp₁v hp₁c
    obtain ⟨W⟩ := hreach
    obtain ⟨a, b, ha0, hbn, hab⟩ := (f4 hn c W rfl).1 rfl
    obtain ⟨Wab⟩ := hab
    let P := Wab.toPath
    have hlen : n - 1 ≤ P.1.length := by
      have hx := f8 P.1
      omega
    obtain ⟨p, hp_inj, hp_adj, hp_col⟩ := c9 c false P hlen
    exact ⟨false, p, hp_inj, hp_adj, hp_col⟩
  · -- Red path from (0, 0) in t₀ to (1, n+1) in (0, n, true)
    let p₀ : a6 n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p₁ : a6 n := (⟨1, by omega⟩, ⟨n + 1, by omega⟩)
    have hp₀v : b2 p₀ w[0] := by
      rw [hw0]; left; simp [b9, t₀, a4, p₀]
    have hp₀c : a2 c p₀ = true := c0 c rfl
    have hp₁v : b2 p₁ w[w.length - 1] := by
      rw [heq]; right; right; simp [b9, a3, p₁]
    have hp₁c : a2 c p₁ = true :=
      b5 c (by simp [p₁]) (by simp [p₁]; omega) (by simp [p₁])
    have hreach := c4 (a2 c) true w hadj (by omega) p₀ hp₀v hp₀c
      (w.length - 1) (by omega) p₁ hp₁v hp₁c
    obtain ⟨W⟩ := hreach
    obtain ⟨a, b, ha0, hbn, hab⟩ := (d5 hn c W rfl).1 rfl
    obtain ⟨Wab⟩ := hab
    let P := Wab.toPath
    have hlen : n - 1 ≤ P.1.length := by
      have hy := d7 P.1
      omega
    obtain ⟨p, hp_inj, hp_adj, hp_col⟩ := c9 c true P hlen
    exact ⟨true, p, hp_inj, hp_adj, hp_col⟩
  · -- Red path from (0, 0) in t₀ to (n, n+1) in (n, n, true)
    let p₀ : a6 n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p₁ : a6 n := (⟨n, by omega⟩, ⟨n + 1, by omega⟩)
    have hp₀v : b2 p₀ w[0] := by
      rw [hw0]; left; simp [b9, t₀, a4, p₀]
    have hp₀c : a2 c p₀ = true := c0 c rfl
    have hp₁v : b2 p₁ w[w.length - 1] := by
      rw [heq]; right; left; simp [b9, a4, a3, p₁]
    have hp₁c : a2 c p₁ = true :=
      b5 c (by simp [p₁]; omega) (by simp [p₁]) (by simp [p₁])
    have hreach := c4 (a2 c) true w hadj (by omega) p₀ hp₀v hp₀c
      (w.length - 1) (by omega) p₁ hp₁v hp₁c
    obtain ⟨W⟩ := hreach
    obtain ⟨a, b, ha0, hbn, hab⟩ := (d5 hn c W rfl).1 rfl
    obtain ⟨Wab⟩ := hab
    let P := Wab.toPath
    have hlen : n - 1 ≤ P.1.length := by
      have hy := d7 P.1
      omega
    obtain ⟨p, hp_inj, hp_adj, hp_col⟩ := c9 c true P hlen
    exact ⟨true, p, hp_inj, hp_adj, hp_col⟩

/-! ### Section 5: Interleaving, Separation, Twister Contradiction, and Lower Bound -/

lemma g0 {b n m k : ℕ}
    {σ : Option (Fin b) × (Fin n × Fin n) → ℕ}
    (hσ_inj : Function.Injective σ)
    {c : (Option (Fin b) × (Fin n × Fin n)) → (Option (Fin b) × (Fin n × Fin n)) → ℕ}
    (hc_cross : ∀ v w x y, (prodStarHex b n).Adj v w → (prodStarHex b n).Adj x y →
      σ v < σ x → σ x < σ w → σ w < σ y → c v w ≠ c x y)
    {p : Fin n → Fin n × Fin n}
    (hp_adj : ∀ i : Fin n, ∀ h : i.val + 1 < n, (a5 n).Adj (p i) (p ⟨i.val + 1, h⟩))
    (hk : k + 1 < n)
    {v : Fin (2 * m) → Fin b}
    (hv_inj : Function.Injective v)
    (hmono : ∀ j : Fin n, StrictMono (fun a => σ (some (v a), p j)))
    (hunif_ord : ∀ a₁ a₂ : Fin (2 * m), ∀ q₁ q₂ : Fin n × Fin n,
      (σ (some (v a₁), q₁) < σ (some (v a₁), q₂) ↔ σ (some (v a₂), q₁) < σ (some (v a₂), q₂)))
    (hunif_col : ∀ a₁ a₂ : Fin (2 * m), ∀ q₁ q₂ : Fin n × Fin n, (a5 n).Adj q₁ q₂ →
      c (some (v a₁), q₁) (some (v a₁), q₂) = c (some (v a₂), q₁) (some (v a₂), q₂))
    (hsep : ∀ a₁ a₂ : Fin (2 * m), a₁ < a₂ → ∀ j₁ j₂ : Fin n, j₁.val ≤ k → j₂.val ≤ k →
      σ (some (v a₁), p j₁) < σ (some (v a₂), p j₂)) :
    ∀ a₁ a₂ : Fin m, a₁ < a₂ → ∀ j₁ j₂ : Fin n, j₁.val ≤ k + 1 → j₂.val ≤ k + 1 →
      σ (some (v ⟨2 * a₁.val, by omega⟩), p j₁) < σ (some (v ⟨2 * a₂.val, by omega⟩), p j₂) := by
  intro a₁ a₂ ha j₁ j₂ hj₁ hj₂
  have hm_pos : 0 < 2 * m := by omega
  let pk : Fin n := ⟨k, by omega⟩
  let pk1 : Fin n := ⟨k + 1, hk⟩
  have hadj_k : (a5 n).Adj (p pk) (p pk1) := hp_adj pk hk
  have hp_ne : p pk ≠ p pk1 := (a5 n).ne_of_adj hadj_k
  have h0_ne : σ (some (v ⟨0, hm_pos⟩), p pk) ≠ σ (some (v ⟨0, hm_pos⟩), p pk1) := by
    intro heq
    have := hσ_inj heq
    exact hp_ne (congrArg Prod.snd this)
  rcases lt_or_gt_of_ne h0_ne with hdir | hdir
  · -- Case A: p k < p (k+1) for every leaf
    have hall_lt : ∀ a : Fin (2 * m), σ (some (v a), p pk) < σ (some (v a), p pk1) :=
      fun a => (hunif_ord ⟨0, hm_pos⟩ a (p pk) (p pk1)).mp hdir
    have hinter : ∀ (a : Fin (2 * m)) (ha' : a.val + 1 < 2 * m),
        σ (some (v a), p pk1) < σ (some (v ⟨a.val + 1, ha'⟩), p pk) := by
      intro a ha'
      let a' : Fin (2 * m) := ⟨a.val + 1, ha'⟩
      have hne_val : σ (some (v a), p pk1) ≠ σ (some (v a'), p pk) := by
        intro heq
        have hv_eq : v a = v a' := Option.some.inj (congrArg Prod.fst (hσ_inj heq))
        have := hv_inj hv_eq
        have : a.val = a'.val := congrArg Fin.val this
        dsimp [a'] at this
        omega
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hlt
      · exfalso
        have h1 : σ (some (v a), p pk) < σ (some (v a'), p pk) :=
          hmono pk (show a < a' by change a.val < a.val + 1; omega)
        have h3 : σ (some (v a), p pk1) < σ (some (v a'), p pk1) :=
          hmono pk1 (show a < a' by change a.val < a.val + 1; omega)
        have hcross := hc_cross (some (v a), p pk) (some (v a), p pk1)
          (some (v a'), p pk) (some (v a'), p pk1)
          (b3 (some (v a)) hadj_k)
          (b3 (some (v a')) hadj_k)
          h1 hgt h3
        exact hcross (hunif_col a a' (p pk) (p pk1) hadj_k)
    by_cases h1 : j₁.val ≤ k <;> by_cases h2 : j₂.val ≤ k
    · exact hsep ⟨2 * a₁.val, by omega⟩ ⟨2 * a₂.val, by omega⟩
        (by change 2 * a₁.val < 2 * a₂.val; omega) j₁ j₂ h1 h2
    · have hj2_eq : j₂ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      subst hj2_eq
      exact lt_trans
        (hsep ⟨2 * a₁.val, by omega⟩ ⟨2 * a₂.val, by omega⟩
          (by change 2 * a₁.val < 2 * a₂.val; omega) j₁ pk h1 (le_refl k))
        (hall_lt ⟨2 * a₂.val, by omega⟩)
    · have hj1_eq : j₁ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      subst hj1_eq
      exact lt_trans
        (hinter ⟨2 * a₁.val, by omega⟩ (by dsimp; omega))
        (hsep ⟨2 * a₁.val + 1, by omega⟩ ⟨2 * a₂.val, by omega⟩
          (by change 2 * a₁.val + 1 < 2 * a₂.val; omega) pk j₂ (le_refl k) h2)
    · have hj1_eq : j₁ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      have hj2_eq : j₂ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      subst hj1_eq; subst hj2_eq
      exact hmono pk1 (by change 2 * a₁.val < 2 * a₂.val; omega)
  · -- Case B: p (k+1) < p k for every leaf
    have hall_lt : ∀ a : Fin (2 * m), σ (some (v a), p pk1) < σ (some (v a), p pk) :=
      fun a => (hunif_ord ⟨0, hm_pos⟩ a (p pk1) (p pk)).mp hdir
    have hadj_k' : (a5 n).Adj (p pk1) (p pk) := (a5 n).adj_symm hadj_k
    have hinter : ∀ (a : Fin (2 * m)) (ha' : a.val + 1 < 2 * m),
        σ (some (v a), p pk) < σ (some (v ⟨a.val + 1, ha'⟩), p pk1) := by
      intro a ha'
      let a' : Fin (2 * m) := ⟨a.val + 1, ha'⟩
      have hne_val : σ (some (v a), p pk) ≠ σ (some (v a'), p pk1) := by
        intro heq
        have hv_eq : v a = v a' := Option.some.inj (congrArg Prod.fst (hσ_inj heq))
        have := hv_inj hv_eq
        have : a.val = a'.val := congrArg Fin.val this
        dsimp [a'] at this
        omega
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hlt
      · exfalso
        have h1 : σ (some (v a), p pk1) < σ (some (v a'), p pk1) :=
          hmono pk1 (show a < a' by change a.val < a.val + 1; omega)
        have h3 : σ (some (v a), p pk) < σ (some (v a'), p pk) :=
          hmono pk (show a < a' by change a.val < a.val + 1; omega)
        have hcross := hc_cross (some (v a), p pk1) (some (v a), p pk)
          (some (v a'), p pk1) (some (v a'), p pk)
          (b3 (some (v a)) hadj_k')
          (b3 (some (v a')) hadj_k')
          h1 hgt h3
        exact hcross (hunif_col a a' (p pk1) (p pk) hadj_k')
    by_cases h1 : j₁.val ≤ k <;> by_cases h2 : j₂.val ≤ k
    · exact hsep ⟨2 * a₁.val, by omega⟩ ⟨2 * a₂.val, by omega⟩
        (by change 2 * a₁.val < 2 * a₂.val; omega) j₁ j₂ h1 h2
    · have hj2_eq : j₂ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      subst hj2_eq
      have hprev : 2 * a₂.val - 1 + 1 = 2 * a₂.val := by omega
      have hstep1 := hsep ⟨2 * a₁.val, by omega⟩ ⟨2 * a₂.val - 1, by omega⟩
        (by change 2 * a₁.val < 2 * a₂.val - 1; omega) j₁ pk h1 (le_refl k)
      have hstep2 := hinter ⟨2 * a₂.val - 1, by omega⟩ (by dsimp; omega)
      have hfin : (⟨2 * a₂.val - 1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * a₂.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at hstep2
      exact lt_trans hstep1 hstep2
    · have hj1_eq : j₁ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      subst hj1_eq
      exact lt_trans
        (hall_lt ⟨2 * a₁.val, by omega⟩)
        (hsep ⟨2 * a₁.val, by omega⟩ ⟨2 * a₂.val, by omega⟩
          (by change 2 * a₁.val < 2 * a₂.val; omega) pk j₂ (le_refl k) h2)
    · have hj1_eq : j₁ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      have hj2_eq : j₂ = pk1 := Fin.ext (by dsimp [pk1]; omega)
      subst hj1_eq; subst hj2_eq
      exact hmono pk1 (by change 2 * a₁.val < 2 * a₂.val; omega)

lemma g3 {b n : ℕ}
    {σ : Option (Fin b) × (Fin n × Fin n) → ℕ}
    (hσ_inj : Function.Injective σ)
    {c : (Option (Fin b) × (Fin n × Fin n)) → (Option (Fin b) × (Fin n × Fin n)) → ℕ}
    (hc_cross : ∀ v w x y, (prodStarHex b n).Adj v w → (prodStarHex b n).Adj x y →
      σ v < σ x → σ x < σ w → σ w < σ y → c v w ≠ c x y)
    {p : Fin n → Fin n × Fin n}
    (hp_adj : ∀ i : Fin n, ∀ h : i.val + 1 < n, (a5 n).Adj (p i) (p ⟨i.val + 1, h⟩)) :
    ∀ (k : ℕ) (_hk : k < n) (m₀ : ℕ) (u : Fin (m₀ * 2 ^ k) → Fin b),
      Function.Injective u →
      (∀ j : Fin n, StrictMono (fun a => σ (some (u a), p j))) →
      (∀ a₁ a₂ : Fin (m₀ * 2 ^ k), ∀ q₁ q₂ : Fin n × Fin n,
        (σ (some (u a₁), q₁) < σ (some (u a₁), q₂) ↔ σ (some (u a₂), q₁) < σ (some (u a₂), q₂))) →
      (∀ a₁ a₂ : Fin (m₀ * 2 ^ k), ∀ q₁ q₂ : Fin n × Fin n, (a5 n).Adj q₁ q₂ →
        c (some (u a₁), q₁) (some (u a₁), q₂) = c (some (u a₂), q₁) (some (u a₂), q₂)) →
      ∃ g : Fin m₀ → Fin (m₀ * 2 ^ k), StrictMono g ∧
        ∀ a₁ a₂ : Fin m₀, a₁ < a₂ → ∀ j₁ j₂ : Fin n, j₁.val ≤ k → j₂.val ≤ k →
          σ (some (u (g a₁)), p j₁) < σ (some (u (g a₂)), p j₂) := by
  intro k
  induction k with
  | zero =>
    intro hk m₀ u _ hmono _ _
    let e : Fin m₀ ≃ Fin (m₀ * 2 ^ 0) := finCongr (by ring)
    refine ⟨e, fun a₁ a₂ h => h, ?_⟩
    intro a₁ a₂ ha j₁ j₂ hj₁ hj₂
    have h1 : j₁ = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    have h2 : j₂ = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    subst h1; subst h2
    exact hmono ⟨0, hk⟩ ha
  | succ k ih =>
    intro hk m₀ u hu_inj hmono hunif_ord hunif_col
    let e : Fin ((2 * m₀) * 2 ^ k) ≃ Fin (m₀ * 2 ^ (k + 1)) := finCongr (by ring)
    have he_mono : StrictMono e := fun a₁ a₂ h => h
    let u' : Fin ((2 * m₀) * 2 ^ k) → Fin b := u ∘ e
    obtain ⟨g₁, hg₁_mono, hg₁_sep⟩ := ih (by omega) (2 * m₀) u'
      (hu_inj.comp e.injective)
      (fun j => (hmono j).comp he_mono)
      (fun a₁ a₂ q₁ q₂ => hunif_ord (e a₁) (e a₂) q₁ q₂)
      (fun a₁ a₂ q₁ q₂ hq => hunif_col (e a₁) (e a₂) q₁ q₂ hq)
    let v : Fin (2 * m₀) → Fin b := u' ∘ g₁
    have hstep := g0 hσ_inj hc_cross hp_adj hk
      ((hu_inj.comp e.injective).comp hg₁_mono.injective)
      (fun j => ((hmono j).comp he_mono).comp hg₁_mono)
      (fun a₁ a₂ q₁ q₂ => hunif_ord (e (g₁ a₁)) (e (g₁ a₂)) q₁ q₂)
      (fun a₁ a₂ q₁ q₂ hq => hunif_col (e (g₁ a₁)) (e (g₁ a₂)) q₁ q₂ hq)
      hg₁_sep
    let g : Fin m₀ → Fin (m₀ * 2 ^ (k + 1)) := fun a => e (g₁ ⟨2 * a.val, by omega⟩)
    refine ⟨g, ?_, hstep⟩
    intro a₁ a₂ ha
    exact he_mono (hg₁_mono (by change 2 * a₁.val < 2 * a₂.val; omega))

lemma f5 {b s : ℕ}
    {σ : Option (Fin b) × (Fin (2 * s + 1) × Fin (2 * s + 1)) → ℕ}
    (hσ_inj : Function.Injective σ)
    {c : (Option (Fin b) × (Fin (2 * s + 1) × Fin (2 * s + 1))) →
      (Option (Fin b) × (Fin (2 * s + 1) × Fin (2 * s + 1))) → ℕ}
    (hc_lt : ∀ u v, (prodStarHex b (2 * s + 1)).Adj u v → c u v < s)
    (hc_cross : ∀ v w x y, (prodStarHex b (2 * s + 1)).Adj v w → (prodStarHex b (2 * s + 1)).Adj x y →
      σ v < σ x → σ x < σ w → σ w < σ y → c v w ≠ c x y)
    {p : Fin (2 * s + 1) → Fin (2 * s + 1) × Fin (2 * s + 1)}
    (hp_inj : Function.Injective p)
    {w : Fin (2 * s + 3) → Fin b}
    (hsep : ∀ a₁ a₂ : Fin (2 * s + 3), a₁ < a₂ → ∀ j₁ j₂ : Fin (2 * s + 1),
      σ (some (w a₁), p j₁) < σ (some (w a₂), p j₂)) :
    False := by
  classical
  let f : Fin (2 * s + 1) → ℕ := fun j => σ (none, p j)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    exact hp_inj (congrArg Prod.snd (hσ_inj heq))
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = 2 * s + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin (2 * s + 1) ↪o ℕ := S.orderEmbOfFin hScard
  have hemb_ex : ∀ t : Fin (2 * s + 1), ∃ j : Fin (2 * s + 1), f j = emb t := by
    intro t
    have hmem : emb t ∈ S := S.orderEmbOfFin_mem hScard t
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let ord : Fin (2 * s + 1) → Fin (2 * s + 1) := fun t => Classical.choose (hemb_ex t)
  have hord_eq : ∀ t : Fin (2 * s + 1), σ (none, p (ord t)) = emb t :=
    fun t => Classical.choose_spec (hemb_ex t)
  have hord_mono : StrictMono (fun t => σ (none, p (ord t))) := by
    intro t₁ t₂ ht
    dsimp only
    rw [hord_eq t₁, hord_eq t₂]
    exact emb.strictMono ht
  let mid : ℕ := σ (none, p (ord ⟨s, by omega⟩))
  let xmid : ℕ := σ (some (w ⟨s + 1, by omega⟩), p ⟨0, by omega⟩)
  have hne : xmid ≠ mid := by
    intro heq
    have hfst := congrArg Prod.fst (hσ_inj heq)
    simp at hfst
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Case 1: xmid < mid; use blocks 0..s and roots s..2s
    let colEdge : Fin (s + 1) → Fin s := fun t =>
      ⟨c (some (w ⟨t.val, by omega⟩), p (ord ⟨s + t.val, by omega⟩))
         (none, p (ord ⟨s + t.val, by omega⟩)),
        hc_lt _ _ ((prodStarHex b (2 * s + 1)).adj_symm (b1 _ _))⟩
    have hcol_inj : Function.Injective colEdge := by
      intro t₁ t₂ heq
      by_contra hne_t
      have hval : c (some (w ⟨t₁.val, by omega⟩), p (ord ⟨s + t₁.val, by omega⟩))
            (none, p (ord ⟨s + t₁.val, by omega⟩)) =
          c (some (w ⟨t₂.val, by omega⟩), p (ord ⟨s + t₂.val, by omega⟩))
            (none, p (ord ⟨s + t₂.val, by omega⟩)) := congrArg Fin.val heq
      have hcross_ord : ∀ i j : Fin (s + 1), i < j →
          c (some (w ⟨i.val, by omega⟩), p (ord ⟨s + i.val, by omega⟩))
            (none, p (ord ⟨s + i.val, by omega⟩)) ≠
          c (some (w ⟨j.val, by omega⟩), p (ord ⟨s + j.val, by omega⟩))
            (none, p (ord ⟨s + j.val, by omega⟩)) := by
        intro i j hij
        have h1 : σ (some (w ⟨i.val, by omega⟩), p (ord ⟨s + i.val, by omega⟩)) <
            σ (some (w ⟨j.val, by omega⟩), p (ord ⟨s + j.val, by omega⟩)) :=
          hsep ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by change i.val < j.val; omega) _ _
        have h2a : σ (some (w ⟨j.val, by omega⟩), p (ord ⟨s + j.val, by omega⟩)) < xmid :=
          hsep ⟨j.val, by omega⟩ ⟨s + 1, by omega⟩ (by change j.val < s + 1; omega) _ _
        have h2b : mid ≤ σ (none, p (ord ⟨s + i.val, by omega⟩)) :=
          hord_mono.monotone (by change s ≤ s + i.val; omega)
        have h2 : σ (some (w ⟨j.val, by omega⟩), p (ord ⟨s + j.val, by omega⟩)) <
            σ (none, p (ord ⟨s + i.val, by omega⟩)) := lt_of_lt_of_le (lt_trans h2a hlt) h2b
        have h3 : σ (none, p (ord ⟨s + i.val, by omega⟩)) <
            σ (none, p (ord ⟨s + j.val, by omega⟩)) :=
          hord_mono (by change s + i.val < s + j.val; omega)
        exact hc_cross _ _ _ _
          ((prodStarHex b (2 * s + 1)).adj_symm (b1 _ _))
          ((prodStarHex b (2 * s + 1)).adj_symm (b1 _ _))
          h1 h2 h3
      rcases lt_or_gt_of_ne hne_t with h | h
      · exact hcross_ord t₁ t₂ h hval
      · exact hcross_ord t₂ t₁ h hval.symm
    have hcard := Fintype.card_le_of_injective colEdge hcol_inj
    simp [Fintype.card_fin] at hcard
  · -- Case 2: mid < xmid; use roots 0..s and blocks (s+2)..(2s+2)
    let colEdge : Fin (s + 1) → Fin s := fun t =>
      ⟨c (none, p (ord ⟨t.val, by omega⟩))
         (some (w ⟨s + 2 + t.val, by omega⟩), p (ord ⟨t.val, by omega⟩)),
        hc_lt _ _ (b1 _ _)⟩
    have hcol_inj : Function.Injective colEdge := by
      intro t₁ t₂ heq
      by_contra hne_t
      have hval : c (none, p (ord ⟨t₁.val, by omega⟩))
            (some (w ⟨s + 2 + t₁.val, by omega⟩), p (ord ⟨t₁.val, by omega⟩)) =
          c (none, p (ord ⟨t₂.val, by omega⟩))
            (some (w ⟨s + 2 + t₂.val, by omega⟩), p (ord ⟨t₂.val, by omega⟩)) :=
        congrArg Fin.val heq
      have hcross_ord : ∀ a b : Fin (s + 1), a < b →
          c (none, p (ord ⟨a.val, by omega⟩))
            (some (w ⟨s + 2 + a.val, by omega⟩), p (ord ⟨a.val, by omega⟩)) ≠
          c (none, p (ord ⟨b.val, by omega⟩))
            (some (w ⟨s + 2 + b.val, by omega⟩), p (ord ⟨b.val, by omega⟩)) := by
        intro a b hab
        have h1 : σ (none, p (ord ⟨a.val, by omega⟩)) <
            σ (none, p (ord ⟨b.val, by omega⟩)) :=
          hord_mono (by change a.val < b.val; omega)
        have h2a : σ (none, p (ord ⟨b.val, by omega⟩)) ≤ mid :=
          hord_mono.monotone (by change b.val ≤ s; omega)
        have h2b : xmid < σ (some (w ⟨s + 2 + a.val, by omega⟩), p (ord ⟨a.val, by omega⟩)) :=
          hsep ⟨s + 1, by omega⟩ ⟨s + 2 + a.val, by omega⟩ (by change s + 1 < s + 2 + a.val; omega) _ _
        have h2 : σ (none, p (ord ⟨b.val, by omega⟩)) <
            σ (some (w ⟨s + 2 + a.val, by omega⟩), p (ord ⟨a.val, by omega⟩)) :=
          lt_trans (lt_of_le_of_lt h2a hgt) h2b
        have h3 : σ (some (w ⟨s + 2 + a.val, by omega⟩), p (ord ⟨a.val, by omega⟩)) <
            σ (some (w ⟨s + 2 + b.val, by omega⟩), p (ord ⟨b.val, by omega⟩)) :=
          hsep ⟨s + 2 + a.val, by omega⟩ ⟨s + 2 + b.val, by omega⟩
            (by change s + 2 + a.val < s + 2 + b.val; omega) _ _
        exact hc_cross _ _ _ _ (b1 _ _) (b1 _ _) h1 h2 h3
      rcases lt_or_gt_of_ne hne_t with h | h
      · exact hcross_ord t₁ t₂ h hval
      · exact hcross_ord t₂ t₁ h hval.symm
    have hcard := Fintype.card_le_of_injective colEdge hcol_inj
    simp [Fintype.card_fin] at hcard

lemma exists_counterexample (s : ℕ) :
    ∃ b n : ℕ, HasBookEmbedding (subdivision (prodStarHex b n)) 8 ∧
      ¬ HasBookEmbedding (prodStarHex b n) s := by
  classical
  let n : ℕ := 2 * s + 1
  let m₀ : ℕ := 2 * s + 3
  let d : ℕ := m₀ * 2 ^ (n - 1)
  let L : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
  let C : ℕ := d1 d L.length
  let b : ℕ := Fintype.card (b4 n s) * C
  refine ⟨b, n, e1 b n, ?_⟩
  rintro ⟨σ, hσ_inj, c, hc_lt, hc_cross⟩
  obtain ⟨u₁, hu₁_inj, hu₁_ord, hu₁_col⟩ := f1 (C := C) σ c hc_lt (le_refl b)
  let F : (Fin n × Fin n) → Fin C → ℕ := fun q i => σ (some (u₁ i), q)
  have hF_inj : ∀ q ∈ L, Function.Injective (F q) := by
    intro q _ i j heq
    exact hu₁_inj (Option.some.inj (congrArg Prod.fst (hσ_inj heq)))
  obtain ⟨g_es, hg_es_mono, hg_es_m⟩ := d0 d L F hF_inj
  have hmon_all : ∀ q : Fin n × Fin n,
      StrictMono (fun i : Fin d => σ (some (u₁ (g_es i)), q)) ∨
      StrictAnti (fun i : Fin d => σ (some (u₁ (g_es i)), q)) := by
    intro q
    exact hg_es_m q (Finset.mem_toList.mpr (Finset.mem_univ q))
  let col : Fin n × Fin n → Bool := fun q =>
    decide (StrictMono (fun i : Fin d => σ (some (u₁ (g_es i)), q)))
  obtain ⟨cval, p, hp_inj, hp_adj, hp_col⟩ := f0 (n := n) (by omega) col
  let u₂ : Fin d → Fin b := fun i =>
    if cval then u₁ (g_es i) else u₁ (g_es i.rev)
  have hu₂_inj : Function.Injective u₂ := by
    intro i j heq
    cases cval
    · simp only [u₂, Bool.false_eq_true, ↓reduceIte] at heq
      exact Fin.rev_injective (hg_es_mono.injective (hu₁_inj heq))
    · simp only [u₂, ↓reduceIte] at heq
      exact hg_es_mono.injective (hu₁_inj heq)
  have hu₂_mono : ∀ j : Fin n, StrictMono (fun a => σ (some (u₂ a), p j)) := by
    intro j
    have hcj := hp_col j
    cases cval
    · have hnot : ¬ StrictMono (fun i : Fin d => σ (some (u₁ (g_es i)), p j)) := by
        simpa [col] using hcj
      have hanti : StrictAnti (fun i : Fin d => σ (some (u₁ (g_es i)), p j)) :=
        (hmon_all (p j)).resolve_left hnot
      intro a₁ a₂ ha
      simp only [u₂, Bool.false_eq_true, ↓reduceIte]
      exact hanti (Fin.rev_lt_rev.mpr ha)
    · have hst : StrictMono (fun i : Fin d => σ (some (u₁ (g_es i)), p j)) := by
        simpa [col] using hcj
      simpa [u₂] using hst
  have hu₂_ord : ∀ a₁ a₂ : Fin d, ∀ q₁ q₂ : Fin n × Fin n,
      (σ (some (u₂ a₁), q₁) < σ (some (u₂ a₁), q₂) ↔ σ (some (u₂ a₂), q₁) < σ (some (u₂ a₂), q₂)) := by
    intro a₁ a₂ q₁ q₂
    cases cval <;> simp only [u₂, Bool.false_eq_true, ↓reduceIte] <;> exact hu₁_ord _ _ q₁ q₂
  have hu₂_col : ∀ a₁ a₂ : Fin d, ∀ q₁ q₂ : Fin n × Fin n, (a5 n).Adj q₁ q₂ →
      c (some (u₂ a₁), q₁) (some (u₂ a₁), q₂) = c (some (u₂ a₂), q₁) (some (u₂ a₂), q₂) := by
    intro a₁ a₂ q₁ q₂ hq
    cases cval <;> simp only [u₂, Bool.false_eq_true, ↓reduceIte] <;> exact hu₁_col _ _ q₁ q₂ hq
  obtain ⟨g_sep, _, hg_sep⟩ := g3 hσ_inj hc_cross hp_adj (n - 1) (by omega) m₀ u₂
    hu₂_inj hu₂_mono hu₂_ord hu₂_col
  exact f5 hσ_inj hc_lt hc_cross hp_inj (w := u₂ ∘ g_sep)
    (fun a₁ a₂ ha j₁ j₂ => hg_sep a₁ a₂ ha j₁ j₂ (by omega) (by omega))

end SubBookDisproof

/-! ### Section 6: Disproof of the Blankenship-Oporowski Conjecture -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_book_thickness_of_subdivisions.main) := by
  rintro ⟨f, hf⟩
  obtain ⟨b, n, hbook, hnobook⟩ := SubBookDisproof.exists_counterexample (f 8)
  exact hnobook (hf _ (SubBookDisproof.prodStarHex b n) 8 hbook)

