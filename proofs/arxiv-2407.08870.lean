import OMAStatements.S_arxiv_2407_08870
namespace OMA.P_arxiv_2407_08870

open OMA.S_arxiv_2407_08870 SimpleGraph

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Counting argument: every vertex lies on at most one edge of `M`, except the middle vertex of
the adjacent pair, which lies on two. -/
lemma oneNearly_card_le {M : Finset (Sym2 V)} (h : IsOneNearly G M) :
    2 * M.card ≤ Fintype.card V + 1 := by
  obtain ⟨hE, e₁, he₁, e₂, he₂, ⟨hne, b, hb₁, hb₂⟩, hpair⟩ := h
  have hsum : ∑ v : V, (M.filter (fun e => v ∈ e)).card
      = ∑ e ∈ M, (Finset.univ.filter (fun v : V => v ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ e ∈ M, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hE e he)
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := by simpa using hnd
      have : Finset.univ.filter (fun v : V => v ∈ s(x, y)) = {x, y} := by
        ext v; simp
      rw [this, Finset.card_pair hxy]
  have hdb : (M.filter (fun e => b ∈ e)).card ≤ 2 := by
    have hsub : M.filter (fun e => b ∈ e) ⊆ {e₁, e₂} := by
      intro e he
      rw [Finset.mem_filter] at he
      by_cases h1 : e = e₁
      · simp [h1]
      · rcases hpair e he.1 e₁ he₁ ⟨h1, b, he.2, hb₁⟩ with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1
        · simp [h]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hdv : ∀ v, v ≠ b → (M.filter (fun e => v ∈ e)).card ≤ 1 := by
    intro v hv
    rw [Finset.card_le_one]
    intro e he f hf
    rw [Finset.mem_filter] at he hf
    by_contra hef
    have hv1 : v ∈ e₁ ∧ v ∈ e₂ := by
      rcases hpair e he.1 f hf.1 ⟨hef, v, he.2, hf.2⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he.2, hf.2⟩
      · exact ⟨hf.2, he.2⟩
    apply hne
    rw [(Sym2.mem_and_mem_iff hv).1 ⟨hv1.1, hb₁⟩, (Sym2.mem_and_mem_iff hv).1 ⟨hv1.2, hb₂⟩]
  have hsum2 : ∑ e ∈ M, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 * M.card := by
    rw [Finset.sum_congr rfl h2]
    simp [mul_comm]
  have hle : ∑ v : V, (M.filter (fun e => v ∈ e)).card
      ≤ ∑ v : V, (1 + if v = b then 1 else 0) := by
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases hv : v = b
    · subst hv
      simp only [if_true]
      omega
    · simp only [hv, if_false]
      have := hdv v hv
      omega
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hle
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.mem_univ,
    if_true] at hle
  omega

lemma bdd : BddAbove {k : ℕ | ∃ M : Finset (Sym2 V), IsOneNearly G M ∧ M.card = k} := by
  refine ⟨(Fintype.card V + 1) / 2, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  have := oneNearly_card_le hM
  show M.card ≤ (Fintype.card V + 1) / 2
  omega

lemma le_alpha1 {M : Finset (Sym2 V)} (hM : IsOneNearly G M) : M.card ≤ alpha1 G :=
  le_csSup bdd ⟨M, hM, rfl⟩

lemma alpha1_le : alpha1 G ≤ (Fintype.card V + 1) / 2 := by
  unfold alpha1
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ M : Finset (Sym2 V), IsOneNearly G M ∧ M.card = k} with h | h
  · rw [h]; simp
  · refine csSup_le h ?_
    rintro k ⟨M, hM, rfl⟩
    have := oneNearly_card_le hM
    omega

lemma alpha1_attained (h : alpha1 G ≠ 0) :
    ∃ M : Finset (Sym2 V), IsOneNearly G M ∧ M.card = alpha1 G := by
  have hne : Set.Nonempty {k : ℕ | ∃ M : Finset (Sym2 V), IsOneNearly G M ∧ M.card = k} := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    apply h
    unfold alpha1
    rw [he]
    simp
  exact Nat.sSup_mem hne bdd

/-- A path `a b c` together with a matching avoiding `a, b, c` is `1`-nearly independent. -/
lemma mk_oneNearly {a b c : V} {M : Finset (Sym2 V)} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) (hME : ∀ e ∈ M, e ∈ G.edgeSet) (havoid : ∀ e ∈ M, a ∉ e ∧ b ∉ e ∧ c ∉ e)
    (hdisj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f) :
    IsOneNearly G (insert s(a, b) (insert s(b, c) M)) ∧
      (insert s(a, b) (insert s(b, c) M)).card = M.card + 2 := by
  have h1 : s(b, c) ∉ M := fun h => (havoid _ h).2.1 (Sym2.mem_mk_left b c)
  have h12 : s(a, b) ≠ s(b, c) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact G.ne_of_adj hab h1
    · exact hac h1
  have h2 : s(a, b) ∉ insert s(b, c) M := by
    rw [Finset.mem_insert, not_or]
    exact ⟨h12, fun h => (havoid _ h).1 (Sym2.mem_mk_left a b)⟩
  refine ⟨⟨?_, s(a, b), by simp, s(b, c), by simp, ⟨h12, b, by simp, by simp⟩, ?_⟩, ?_⟩
  · intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · exact hab
    · exact hbc
    · exact hME e he
  · rintro e he f hf ⟨hef, v, hve, hvf⟩
    simp only [Finset.mem_insert] at he hf
    rcases he with rfl | rfl | he <;> rcases hf with rfl | rfl | hf
    · exact absurd rfl hef
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact absurd hvf (havoid f hf).1
      · exact absurd hvf (havoid f hf).2.1
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hef
    · rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact absurd hvf (havoid f hf).2.1
      · exact absurd hvf (havoid f hf).2.2
    · rcases Sym2.mem_iff.1 hvf with rfl | rfl
      · exact absurd hve (havoid e he).1
      · exact absurd hve (havoid e he).2.1
    · rcases Sym2.mem_iff.1 hvf with rfl | rfl
      · exact absurd hve (havoid e he).2.1
      · exact absurd hve (havoid e he).2.2
    · exact absurd hvf (hdisj e he f hf hef v hve)
  · rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]

lemma two_le_of_P3 {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    2 ≤ alpha1 G := by
  obtain ⟨h, hc⟩ := mk_oneNearly (M := ∅) hab hbc hac (by simp) (by simp) (by simp)
  have := le_alpha1 h
  simp only [Finset.card_empty, zero_add] at hc
  omega

lemma P3_of_oneNearly {M : Finset (Sym2 V)} (h : IsOneNearly G M) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ≠ c := by
  obtain ⟨hE, e₁, he₁, e₂, he₂, ⟨hne, b, hb₁, hb₂⟩, -⟩ := h
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hb₁
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 hb₂
  refine ⟨a, b, c, (G.mem_edgeSet.1 (hE _ he₁)).symm, G.mem_edgeSet.1 (hE _ he₂), ?_⟩
  rintro rfl
  exact hne rfl

lemma faithful_of_card {M : Finset (Sym2 V)} (h : IsOneNearly G M)
    (hc : M.card = (Fintype.card V + 1) / 2) (hn : 3 ≤ Fintype.card V) : IsFaithful G := by
  obtain ⟨hE, e₁, he₁, e₂, he₂, ⟨hne, b, hb₁, hb₂⟩, hpair⟩ := h
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hb₁
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 hb₂
  have hac : a ≠ c := by
    rintro rfl
    exact hne rfl
  have mem3 : ∀ e ∈ (M.erase s(b, a)).erase s(b, c), e ∈ M ∧ e ≠ s(b, a) ∧ e ≠ s(b, c) := by
    intro e he
    exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he), Finset.ne_of_mem_erase he⟩
  refine ⟨a, b, c, (M.erase s(b, a)).erase s(b, c), (G.mem_edgeSet.1 (hE _ he₁)).symm,
    G.mem_edgeSet.1 (hE _ he₂), hac, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact hE e (mem3 e he).1
  · intro e he
    obtain ⟨heM, h1, h2⟩ := mem3 e he
    have key : ∀ x, x ∈ e → x ∈ s(b, a) ∨ x ∈ s(b, c) → False := by
      intro x hx hx'
      rcases hx' with hx' | hx'
      · rcases hpair e heM _ he₁ ⟨h1, x, hx, hx'⟩ with ⟨h, _⟩ | ⟨h, _⟩
        · exact h1 h
        · exact h2 h
      · rcases hpair e heM _ he₂ ⟨h2, x, hx, hx'⟩ with ⟨h, _⟩ | ⟨h, _⟩
        · exact h1 h
        · exact h2 h
    exact ⟨fun h => key a h (Or.inl (by simp)), fun h => key b h (Or.inl (by simp)),
      fun h => key c h (Or.inr (by simp))⟩
  · intro e he f hf hef v hve hvf
    obtain ⟨heM, h1, h2⟩ := mem3 e he
    obtain ⟨hfM, -, -⟩ := mem3 f hf
    rcases hpair e heM f hfM ⟨hef, v, hve, hvf⟩ with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1 h
    · exact h2 h
  · have hm : s(b, c) ∈ M.erase s(b, a) := Finset.mem_erase.2 ⟨fun h => hne h.symm, he₂⟩
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem he₁]
    omega

lemma walk_noP3 (hD : ∀ b a c, G.Adj b a → G.Adj b c → a = c) {x y : V} (p : G.Walk x y) :
    x = y ∨ G.Adj x y := by
  induction p with
  | nil => exact Or.inl rfl
  | cons h p ih =>
    rcases ih with rfl | h'
    · exact Or.inr h
    · exact Or.inl (hD _ _ _ (G.adj_symm h) h')

lemma exists_P3 (hn : 3 ≤ Fintype.card V) (hconn : G.Connected) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ≠ c := by
  by_contra hno
  have hD : ∀ b a c, G.Adj b a → G.Adj b c → a = c := by
    intro b a c h1 h2
    by_contra hac
    exact hno ⟨a, b, c, G.adj_symm h1, h2, hac⟩
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := (Fintype.two_lt_card_iff (α := V)).1 (by omega)
  obtain ⟨p⟩ := hconn.preconnected x y
  obtain ⟨q⟩ := hconn.preconnected x z
  rcases walk_noP3 hD p with h | h
  · exact hxy h
  rcases walk_noP3 hD q with h' | h'
  · exact hxz h'
  exact hyz (hD x y z h h')

lemma nbr_of_conn (hconn : G.Connected) {w b : V} (hwb : w ≠ b) : ∃ t, G.Adj w t := by
  obtain ⟨p⟩ := hconn.preconnected w b
  cases p with
  | nil => exact absurd rfl hwb
  | cons h _ => exact ⟨_, h⟩

lemma two_outside (hn : 5 ≤ Fintype.card V) (x y z : V) :
    ∃ a c : V, a ≠ c ∧ (a ≠ x ∧ a ≠ y ∧ a ≠ z) ∧ (c ≠ x ∧ c ≠ y ∧ c ≠ z) := by
  have : 1 < (({x, y, z} : Finset V)ᶜ).card := by
    rw [Finset.card_compl]
    have := Finset.card_le_three (a := x) (b := y) (c := z)
    omega
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 this
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
  exact ⟨a, c, hac, ha, hc⟩

/-- The hypothesis that no `1`-nearly independent set has three edges. -/
def NoThree (G : SimpleGraph V) : Prop :=
  ∀ a b c u v : V, G.Adj a b → G.Adj b c → a ≠ c → G.Adj u v → u ≠ a → u ≠ b → u ≠ c →
    v ≠ a → v ≠ b → v ≠ c → False

lemma noThree_of (h : alpha1 G = 2) : NoThree G := by
  intro a b c u v hab hbc hac huv hua hub huc hva hvb hvc
  have hne : ∀ x, x ≠ u → x ≠ v → x ∉ s(u, v) := by
    intro x h1 h2 hx
    rcases Sym2.mem_iff.1 hx with h | h
    · exact h1 h
    · exact h2 h
  obtain ⟨hM, hc⟩ := mk_oneNearly (M := {s(u, v)}) hab hbc hac
    (by simpa using huv)
    (by
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨hne a (Ne.symm hua) (Ne.symm hva), hne b (Ne.symm hub) (Ne.symm hvb),
        hne c (Ne.symm huc) (Ne.symm hvc)⟩)
    (by
      intro e he f hf hef
      rw [Finset.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hef)
  have := le_alpha1 hM
  simp only [Finset.card_singleton] at hc
  omega

lemma star_of_deg3 (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) (hH : NoThree G)
    {b x y z : V} (hx : G.Adj b x) (hy : G.Adj b y) (hz : G.Adj b z) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : G = starGraph b := by
  have hbx := G.ne_of_adj hx
  have hby := G.ne_of_adj hy
  have hbz := G.ne_of_adj hz
  have h1a : ∀ u v, G.Adj u v → u ≠ b → v ≠ b → G.Adj b u := by
    intro u v huv hub hvb
    by_contra hu
    have hux : u ≠ x := by rintro rfl; exact hu hx
    have huy : u ≠ y := by rintro rfl; exact hu hy
    have huz : u ≠ z := by rintro rfl; exact hu hz
    by_cases hvx : v = x
    · subst hvx
      exact hH y b z u v (G.adj_symm hy) hz hyz huv huy hub huz hxy hvb hxz
    by_cases hvy : v = y
    · subst hvy
      exact hH x b z u v (G.adj_symm hx) hz hxz huv hux hub huz (Ne.symm hxy) hvb hyz
    exact hH x b y u v (G.adj_symm hx) hy hxy huv hux hub huy hvx hvb hvy
  have h1b : ∀ w, w ≠ b → G.Adj b w := by
    intro w hwb
    obtain ⟨t, ht⟩ := nbr_of_conn hconn hwb
    by_contra hw
    have htb : t ≠ b := by
      rintro rfl
      exact hw (G.adj_symm ht)
    exact hw (h1a w t ht hwb htb)
  ext u v
  rw [starGraph_adj]
  constructor
  · intro huv
    refine ⟨G.ne_of_adj huv, ?_⟩
    by_contra hb
    rw [not_or] at hb
    obtain ⟨a, c, hac, ⟨hab, hau, hav⟩, ⟨hcb, hcu, hcv⟩⟩ := two_outside hn b u v
    exact hH a b c u v (G.adj_symm (h1b a hab)) (h1b c hcb) hac huv (Ne.symm hau) hb.1
      (Ne.symm hcu) (Ne.symm hav) hb.2 (Ne.symm hcv)
  · rintro ⟨huv, rfl | rfl⟩
    · exact h1b v (Ne.symm huv)
    · exact G.adj_symm (h1b u huv)

lemma star_of_noThree (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) (hH : NoThree G) :
    ∃ r, G = starGraph r := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := exists_P3 (by omega) hconn
  have hba := G.ne_of_adj hab
  have hbc' := G.ne_of_adj hbc
  by_cases h3 : ∃ x, G.Adj b x ∧ x ≠ a ∧ x ≠ c
  · obtain ⟨x, hx, hxa, hxc⟩ := h3
    exact ⟨b, star_of_deg3 hconn hn hH (G.adj_symm hab) hbc hx hac (Ne.symm hxa) (Ne.symm hxc)⟩
  push Not at h3
  obtain ⟨w₁, w₂, hw, ⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩ := two_outside hn a b c
  have side : ∀ w, w ≠ a → w ≠ b → w ≠ c → ∃ t, G.Adj w t ∧ (t = a ∨ t = c) := by
    intro w hwa hwb hwc
    obtain ⟨t, ht⟩ := nbr_of_conn hconn hwb
    have htb : t ≠ b := by
      rintro rfl
      by_cases hwa' : w = a
      · exact hwa hwa'
      · exact hwc (h3 w (G.adj_symm ht) hwa')
    refine ⟨t, ht, ?_⟩
    by_contra hto
    rw [not_or] at hto
    exact hH a b c w t hab hbc hac ht hwa hwb hwc hto.1 htb hto.2
  obtain ⟨t₁, ht₁, h₁⟩ := side w₁ h1a h1b h1c
  obtain ⟨t₂, ht₂, h₂⟩ := side w₂ h2a h2b h2c
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁] at ht₁ <;> rw [h₂] at ht₂
  · exact ⟨a, star_of_deg3 hconn hn hH hab (G.adj_symm ht₁) (G.adj_symm ht₂) (Ne.symm h1b)
      (Ne.symm h2b) hw⟩
  · exact (hH w₁ a b w₂ c ht₁ hab h1b ht₂ (Ne.symm hw) h2a h2b (Ne.symm h1c) (Ne.symm hac)
      hbc'.symm).elim
  · exact (hH w₂ a b w₁ c ht₂ hab h2b ht₁ hw h1a h1b (Ne.symm h2c) (Ne.symm hac)
      hbc'.symm).elim
  · exact ⟨c, star_of_deg3 hconn hn hH (G.adj_symm hbc) (G.adj_symm ht₁) (G.adj_symm ht₂) (Ne.symm h1b)
      (Ne.symm h2b) hw⟩

lemma alpha1_star_le (r : V) : alpha1 (starGraph r) ≤ 2 := by
  by_contra h
  obtain ⟨M, hM, hc⟩ := alpha1_attained (G := starGraph r) (by omega)
  obtain ⟨hE, e₁, he₁, e₂, he₂, -, hpair⟩ := hM
  have hr : ∀ e ∈ M, r ∈ e := by
    intro e he
    have := hE e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeSet, starGraph_adj] at this
      rcases this.2 with rfl | rfl <;> simp
  have hsub : M ⊆ {e₁, e₂} := by
    intro e he
    by_cases h1 : e = e₁
    · simp [h1]
    · rcases hpair e he e₁ he₁ ⟨h1, r, hr e he, hr e₁ he₁⟩ with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h h1
      · simp [h]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

end

theorem main_proof :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      alpha1 G = 0 ↔ ∀ v : V, G.degree v ≤ 1) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      alpha1 G ≤ (Fintype.card V + 1) / 2 ∧
      (3 ≤ Fintype.card V → (alpha1 G = (Fintype.card V + 1) / 2 ↔ IsFaithful G))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      3 ≤ Fintype.card V → G.Connected →
      2 ≤ alpha1 G ∧
      (alpha1 G = 2 ↔ (Fintype.card V ≤ 4 ∨ ∃ r : V, G = starGraph r))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ G _
    constructor
    · intro h0 v
      by_contra hv
      push Not at hv
      rw [← G.card_neighborFinset_eq_degree] at hv
      obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 hv
      rw [G.mem_neighborFinset] at ha hc
      have := two_le_of_P3 (G.adj_symm ha) hc hac
      omega
    · intro hdeg
      by_contra h0
      obtain ⟨M, hM, -⟩ := alpha1_attained h0
      obtain ⟨a, b, c, hab, hbc, hac⟩ := P3_of_oneNearly hM
      have h2 : 1 < (G.neighborFinset b).card :=
        Finset.one_lt_card.2 ⟨a, (G.mem_neighborFinset _ _).2 (G.adj_symm hab), c,
          (G.mem_neighborFinset _ _).2 hbc, hac⟩
      rw [G.card_neighborFinset_eq_degree] at h2
      have := hdeg b
      omega
  · intro V _ _ G
    refine ⟨alpha1_le, fun hn => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨M, hM, hc⟩ := alpha1_attained (G := G) (by omega)
      exact faithful_of_card hM (hc.trans h) hn
    · rintro ⟨a, b, c, M, hab, hbc, hac, hME, hav, hdisj, hcard⟩
      obtain ⟨h, hc⟩ := mk_oneNearly hab hbc hac hME hav hdisj
      have := le_alpha1 h
      have := alpha1_le (G := G)
      omega
  · intro V _ _ G hn hconn
    have h2 : 2 ≤ alpha1 G := by
      obtain ⟨a, b, c, hab, hbc, hac⟩ := exists_P3 hn hconn
      exact two_le_of_P3 hab hbc hac
    refine ⟨h2, ⟨fun h => ?_, ?_⟩⟩
    · by_cases h4 : Fintype.card V ≤ 4
      · exact Or.inl h4
      · exact Or.inr (star_of_noThree hconn (by omega) (noThree_of h))
    · rintro (h4 | ⟨r, rfl⟩)
      · have := alpha1_le (G := G)
        omega
      · have := alpha1_star_le (V := V) r
        omega

end OMA.P_arxiv_2407_08870

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_08870.main :=
  OMA.P_arxiv_2407_08870.main_proof
