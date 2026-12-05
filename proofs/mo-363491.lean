import OMAStatements.S_mo_363491

namespace OMA.S_mo_363491.Proof

open SimpleGraph OMA.S_mo_363491

/-! ### Counting orbits of a permutation -/

theorem card_orbits_eq {α β : Type*} (φ : Equiv.Perm α) (lab : α → β)
    (hsurj : Function.Surjective lab) (hinv : ∀ x, lab (φ x) = lab x)
    (hsame : ∀ x y, lab x = lab y → φ.SameCycle x y) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = Nat.card β := by
  have hinv' : ∀ (i : ℤ) x, lab ((φ ^ i) x) = lab x := by
    intro i
    induction i using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hinv]
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      simpa using (hinv (φ⁻¹ x)).symm
  refine Nat.card_eq_of_bijective (Quotient.lift lab ?_) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨i, rfl⟩ := h
    exact (hinv' i x).symm
  · intro q q'
    induction q using Quotient.inductionOn
    induction q' using Quotient.inductionOn
    intro h
    exact Quotient.sound (hsame _ _ h)
  · intro b
    obtain ⟨x, rfl⟩ := hsurj b
    exact ⟨Quotient.mk _ x, rfl⟩

theorem three_mul_card_orbits_le {α : Type*} [Finite α] (φ : Equiv.Perm α)
    (h1 : ∀ x, φ x ≠ x) (h2 : ∀ x, φ (φ x) ≠ x) :
    3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) ≤ Nat.card α := by
  have key : ∀ x : α, ∀ i j : Fin 3, (φ ^ (i : ℕ)) x = (φ ^ (j : ℕ)) x → i = j := by
    intro x i j h
    have e0 : (φ ^ (0 : ℕ)) x = x := rfl
    have e1 : (φ ^ (1 : ℕ)) x = φ x := by simp
    have e2 : (φ ^ (2 : ℕ)) x = φ (φ x) := by simp [pow_two]
    have h1' := h1 x
    have h2' := h2 x
    have h3 : φ (φ x) ≠ φ x := fun h => h1' (φ.injective h)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2] at h ⊢ <;>
      first
      | rfl
      | exact absurd h.symm h1'
      | exact absurd h h1'
      | exact absurd h.symm h2'
      | exact absurd h h2'
      | exact absurd h.symm h3
      | exact absurd h h3
  let g : Quotient (Equiv.Perm.SameCycle.setoid φ) × Fin 3 → α :=
    fun p => (φ ^ (p.2 : ℕ)) p.1.out
  have hg : Function.Injective g := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    simp only [g] at h
    have hs : φ.SameCycle q.out q'.out := by
      have : φ.SameCycle ((φ ^ (i : ℕ)) q.out) ((φ ^ (j : ℕ)) q'.out) :=
        h ▸ Equiv.Perm.SameCycle.refl _ _
      rwa [Equiv.Perm.sameCycle_pow_left, Equiv.Perm.sameCycle_pow_right] at this
    have hq : q = q' := Quotient.out_equiv_out.mp hs
    subst hq
    rw [key _ _ _ h]
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at this
  linarith

/-! ### Rotation systems from functions on vertex pairs -/

section MkRot

variable {V : Type*} (G : SimpleGraph V) (r r' : V → V → V)
  (hr : ∀ v w, G.Adj v w → G.Adj v (r v w)) (hr' : ∀ v w, G.Adj v w → G.Adj v (r' v w))
  (h1 : ∀ v w, G.Adj v w → r' v (r v w) = w) (h2 : ∀ v w, G.Adj v w → r v (r' v w) = w)

/-- The rotation permutation of darts determined by `r` (with inverse `r'`). -/
def mkRot : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, r d.fst d.snd), hr _ _ d.adj⟩
  invFun d := ⟨(d.fst, r' d.fst d.snd), hr' _ _ d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (h1 _ _ d.adj))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (h2 _ _ d.adj))

theorem mkRot_toProd (d : G.Dart) :
    (mkRot G r r' hr hr' h1 h2 d).toProd = (d.fst, r d.fst d.snd) := rfl

theorem mkRot_pow_toProd (n : ℕ) (d : G.Dart) :
    ((mkRot G r r' hr hr' h1 h2 ^ n) d).toProd = (d.fst, (r d.fst)^[n] d.snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, mkRot_toProd, ih, Function.iterate_succ_apply']

/-- The rotation system determined by `r`, provided `r v` cycles through all neighbours. -/
def mkRS (hcyc : ∀ v w w', G.Adj v w → G.Adj v w' → ∃ n : ℕ, (r v)^[n] w = w') :
    RotationSystem G where
  rot := mkRot G r r' hr hr' h1 h2
  fst_rot _ := rfl
  isCycleOn v := by
    refine ⟨⟨fun d hd => hd, (mkRot G r r' hr hr' h1 h2).injective.injOn,
      fun d hd => ⟨(mkRot G r r' hr hr' h1 h2).symm d, hd, by simp⟩⟩, ?_⟩
    intro x hx y hy
    have hx' : G.Adj v x.snd := by
      have := x.adj
      rw [show x.toProd.1 = v from hx] at this
      exact this
    have hy' : G.Adj v y.snd := by
      have := y.adj
      rw [show y.toProd.1 = v from hy] at this
      exact this
    obtain ⟨n, hn⟩ := hcyc v x.snd y.snd hx' hy'
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    apply Dart.ext
    rw [mkRot_pow_toProd]
    have hxv : x.fst = v := hx
    have hyv : y.fst = v := hy
    rw [hxv, hn]
    exact Prod.ext hyv.symm rfl

theorem mkRS_facePerm_toProd
    (hcyc : ∀ v w w', G.Adj v w → G.Adj v w' → ∃ n : ℕ, (r v)^[n] w = w') (d : G.Dart) :
    ((mkRS G r r' hr hr' h1 h2 hcyc).facePerm d).toProd = (d.snd, r d.snd d.fst) := rfl

end MkRot

/-! ### Counting faces for explicit rotation systems on `Fin 5` -/

theorem numOrbits_eq {G : SimpleGraph (Fin 5)} (ρ : RotationSystem G)
    (r : Fin 5 → Fin 5 → Fin 5)
    (hρ : ∀ d : G.Dart, (ρ.facePerm d).toProd = (d.snd, r d.snd d.fst))
    {k : ℕ} (c : Fin 5 → Fin k) (rep : Fin k → Fin 5 × Fin 5)
    (hrep : ∀ j, G.Adj (rep j).1 (rep j).2 ∧ c ((rep j).2 - (rep j).1) = j)
    (hinv : ∀ a b, G.Adj a b → c (r b a - b) = c (b - a))
    (hsame : ∀ a b, G.Adj a b → ∃ n : Fin 20,
      (fun p : Fin 5 × Fin 5 => (p.2, r p.2 p.1))^[n] (rep (c (b - a))) = (a, b)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) = k := by
  have hit : ∀ (n : ℕ) (d : G.Dart), ((ρ.facePerm ^ n) d).toProd =
      (fun p : Fin 5 × Fin 5 => (p.2, r p.2 p.1))^[n] d.toProd := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, hρ, Function.iterate_succ_apply', ← ih]
  let lab : G.Dart → Fin k := fun d => c (d.snd - d.fst)
  let repD : Fin k → G.Dart := fun j => ⟨rep j, (hrep j).1⟩
  have key : ∀ z : G.Dart, ρ.facePerm.SameCycle (repD (lab z)) z := by
    intro z
    obtain ⟨n, hn⟩ := hsame z.fst z.snd z.adj
    refine ⟨(n : ℕ), ?_⟩
    rw [zpow_natCast]
    apply Dart.ext
    rw [hit]
    exact hn
  rw [card_orbits_eq ρ.facePerm lab, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro j
    exact ⟨repD j, (hrep j).2⟩
  · intro d
    have e := hρ d
    show c ((ρ.facePerm d).toProd.2 - (ρ.facePerm d).toProd.1) = c (d.snd - d.fst)
    rw [e]
    exact hinv d.fst d.snd d.adj
  · intro x y hxy
    have hy := key y
    rw [← hxy] at hy
    exact (key x).symm.trans hy

/-! ### Genus is zero / nonzero -/

theorem genus_eq_zero {V : Type*} {G : SimpleGraph V} (ρ : RotationSystem G)
    (h : Nat.card V + ρ.numFaces = 2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet) :
    genus G = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨ρ, by simpa using h⟩)

theorem genus_ne_zero {V : Type*} {G : SimpleGraph V} (ρ : RotationSystem G) (g : ℕ)
    (h : Nat.card V + ρ.numFaces + 2 * g =
      2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet)
    (h0 : ∀ ρ' : RotationSystem G, Nat.card V + ρ'.numFaces ≠
      2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet) :
    genus G ≠ 0 := by
  intro hg
  rcases Nat.sInf_eq_zero.mp hg with ⟨ρ', hρ'⟩ | he
  · exact h0 ρ' (by simpa using hρ')
  · have hmem : g ∈ {g : ℕ | ∃ ρ : RotationSystem G, Nat.card V + ρ.numFaces + 2 * g =
        2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet} := ⟨ρ, h⟩
    rw [he] at hmem
    exact hmem

/-! ### Basic counts on `Fin 5` -/

theorem connected_of {G : SimpleGraph (Fin 5)} (pot : Fin 5 → ℕ)
    (h : ∀ v : Fin 5, v ≠ 0 → ∃ w : Fin 5, pot w < pot v ∧ G.Adj w v) : G.Connected := by
  have hr : ∀ n, ∀ v : Fin 5, pot v = n → G.Reachable 0 v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst h0; rfl
      · obtain ⟨w, hw, hadj⟩ := h v h0
        exact (ih (pot w) (hv ▸ hw) w rfl).trans hadj.reachable
  exact ⟨fun u v => (hr _ u rfl).symm.trans (hr _ v rfl)⟩

theorem card_cc_of_connected {G : SimpleGraph (Fin 5)} (hc : G.Connected) :
    Nat.card G.ConnectedComponent = 1 := by
  have := hc.preconnected.subsingleton_connectedComponent
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk 0⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

theorem card_isolated_zero {G : SimpleGraph (Fin 5)} (h : ∀ v : Fin 5, ∃ w, G.Adj v w) :
    Nat.card {v : Fin 5 // ∀ w : Fin 5, ¬ G.Adj v w} = 0 := by
  have : IsEmpty {v : Fin 5 // ∀ w : Fin 5, ¬ G.Adj v w} :=
    ⟨fun ⟨v, hv⟩ => by obtain ⟨w, hw⟩ := h v; exact hv w hw⟩
  exact Nat.card_of_isEmpty

theorem card_edgeSet_eq {G : SimpleGraph (Fin 5)} [DecidableRel G.Adj] (m : ℕ)
    (h : (Finset.univ.filter (fun p : Fin 5 × Fin 5 => G.Adj p.1 p.2)).card = 2 * m) :
    Nat.card G.edgeSet = m := by
  have hd : Fintype.card G.Dart = 2 * m := by
    rw [← h, ← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun d => ⟨d.toProd, d.adj⟩, fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [dart_card_eq_twice_card_edges, edgeFinset_card] at hd
  rw [Nat.card_eq_fintype_card]
  omega

/-! ### The four graphs -/

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0`. -/
def C5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun a b : Fin 5 => b - a = 1)

instance : DecidableRel C5.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (b - a = 1 ∨ a - b = 1)))

/-- Rotation for circulant graphs of degree two: swap the two neighbours. -/
def rSwap : Fin 5 → Fin 5 → Fin 5 := fun v w => v + v - w

/-- Rotation for `K₅`. -/
def rK : Fin 5 → Fin 5 → Fin 5 := fun v w => if w + 1 = v then w + 2 else w + 1

/-- Inverse rotation for `K₅`. -/
def rK' : Fin 5 → Fin 5 → Fin 5 := fun v w => if w - 1 = v then w - 2 else w - 1

theorem iter_cyc {G : SimpleGraph (Fin 5)} (r : Fin 5 → Fin 5 → Fin 5)
    (h : ∀ v w w' : Fin 5, G.Adj v w → G.Adj v w' → ∃ n : Fin 5, (r v)^[n] w = w') :
    ∀ v w w', G.Adj v w → G.Adj v w' → ∃ n : ℕ, (r v)^[n] w = w' := by
  intro v w w' hw hw'
  obtain ⟨n, hn⟩ := h v w w' hw hw'
  exact ⟨n, hn⟩

/-- Rotation system of `C5`. -/
def rsC5 : RotationSystem C5 :=
  mkRS C5 rSwap rSwap (by decide) (by decide) (by decide) (by decide)
    (iter_cyc rSwap (by decide))

/-- Rotation system of `C5ᶜ`. -/
def rsC5c : RotationSystem C5ᶜ :=
  mkRS C5ᶜ rSwap rSwap (by decide) (by decide) (by decide) (by decide)
    (iter_cyc rSwap (by decide))

/-- Rotation system of `K₅`. -/
def rsK5 : RotationSystem (⊤ : SimpleGraph (Fin 5)) :=
  mkRS ⊤ rK rK' (by decide) (by decide) (by decide) (by decide)
    (iter_cyc rK (by decide))

/-- Rotation system of the empty graph. -/
def rsBot : RotationSystem (⊥ : SimpleGraph (Fin 5)) where
  rot := 1
  fst_rot _ := rfl
  isCycleOn _ := Equiv.Perm.isCycleOn_one.mpr (fun d _ => (d.adj).elim)

theorem genus_C5 : genus C5 = 0 := by
  apply genus_eq_zero rsC5
  have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid rsC5.facePerm)) = 2 :=
    numOrbits_eq rsC5 rSwap (fun d => rfl) (fun δ => if δ = 1 then 0 else 1)
      ![(0, 1), (1, 0)] (by decide) (by decide) (by decide)
  have hI := card_isolated_zero (G := C5) (by decide)
  have hC := card_cc_of_connected (connected_of (G := C5) Fin.val (by decide))
  have hE := card_edgeSet_eq (G := C5) 5 (by decide)
  simp only [RotationSystem.numFaces, hF, hI, hC, hE, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem genus_C5c : genus C5ᶜ = 0 := by
  apply genus_eq_zero rsC5c
  have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid rsC5c.facePerm)) = 2 :=
    numOrbits_eq rsC5c rSwap (fun d => rfl) (fun δ => if δ = 2 then 0 else 1)
      ![(0, 2), (2, 0)] (by decide) (by decide) (by decide)
  have hI := card_isolated_zero (G := C5ᶜ) (by decide)
  have hC := card_cc_of_connected (connected_of (G := C5ᶜ) (fun v => (3 * v).val) (by decide))
  have hE := card_edgeSet_eq (G := C5ᶜ) 5 (by decide)
  simp only [RotationSystem.numFaces, hF, hI, hC, hE, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem genus_bot : genus (⊥ : SimpleGraph (Fin 5)) = 0 := by
  apply genus_eq_zero rsBot
  have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid rsBot.facePerm)) = 0 := by
    have : IsEmpty (⊥ : SimpleGraph (Fin 5)).Dart := ⟨fun d => d.adj.elim⟩
    have := Nat.card_le_card_of_surjective
      (Quotient.mk (Equiv.Perm.SameCycle.setoid rsBot.facePerm)) Quotient.mk_surjective
    rw [Nat.card_of_isEmpty (α := (⊥ : SimpleGraph (Fin 5)).Dart)] at this
    omega
  have hI : Nat.card {v : Fin 5 // ∀ w : Fin 5, ¬ (⊥ : SimpleGraph (Fin 5)).Adj v w} = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hC : Nat.card (⊥ : SimpleGraph (Fin 5)).ConnectedComponent = 5 := by
    rw [← Nat.card_eq_of_bijective (⊥ : SimpleGraph (Fin 5)).connectedComponentMk
      ⟨fun v w h => reachable_bot.mp (ConnectedComponent.eq.mp h),
        fun c => Quot.inductionOn c fun v => ⟨v, rfl⟩⟩]
    simp
  have hE : Nat.card (⊥ : SimpleGraph (Fin 5)).edgeSet = 0 := by
    rw [edgeSet_bot]
    simp
  simp only [RotationSystem.numFaces, hF, hI, hC, hE, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem genus_top_ne_zero : genus (⊤ : SimpleGraph (Fin 5)) ≠ 0 := by
  have hI := card_isolated_zero (G := (⊤ : SimpleGraph (Fin 5))) (by decide)
  have hC := card_cc_of_connected (connected_of (G := (⊤ : SimpleGraph (Fin 5))) Fin.val (by decide))
  have hE := card_edgeSet_eq (G := (⊤ : SimpleGraph (Fin 5))) 10 (by decide)
  have hD : Nat.card (⊤ : SimpleGraph (Fin 5)).Dart = 20 := by
    rw [Nat.card_eq_fintype_card, dart_card_eq_twice_card_edges, edgeFinset_card,
      ← Nat.card_eq_fintype_card, hE]
  apply genus_ne_zero rsK5 2
  · have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid rsK5.facePerm)) = 3 :=
      numOrbits_eq rsK5 rK (fun d => rfl)
        (fun δ => if δ = 1 then 0 else if δ = 3 then 2 else 1)
        ![(0, 1), (0, 2), (0, 3)] (by decide) (by decide) (by decide)
    simp only [RotationSystem.numFaces, hF, hI, hC, hE, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · intro ρ hρ
    have hfst : ∀ d, (ρ.facePerm d).fst = d.snd := fun d => ρ.fst_rot _
    have h1 : ∀ d, ρ.facePerm d ≠ d := by
      intro d hd
      have := hfst d
      rw [hd] at this
      exact d.adj this
    have h2 : ∀ d, ρ.facePerm (ρ.facePerm d) ≠ d := by
      intro d hd
      set e := ρ.facePerm d with he_def
      have hes : e.snd = d.fst := by
        have := hfst e
        rw [hd] at this
        exact this.symm
      have hef : e.fst = d.snd := hfst d
      have he : e = d.symm := Dart.ext _ _ (Prod.ext hef hes)
      -- the rotation fixes `d.symm`
      have hfix : ρ.rot d.symm = d.symm := he
      -- pick a third vertex
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin 5, w ≠ d.snd ∧ w ≠ d.fst := by
        have : ∀ a b : Fin 5, ∃ w : Fin 5, w ≠ a ∧ w ≠ b := by decide
        exact this _ _
      let y : (⊤ : SimpleGraph (Fin 5)).Dart := ⟨(d.snd, w), hw1.symm⟩
      have hs := (ρ.isCycleOn d.snd).2 (show d.symm.fst = d.snd from rfl)
        (show y.fst = d.snd from rfl)
      obtain ⟨i, hi⟩ := hs
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hi
      have : d.symm.snd = y.snd := by rw [hi]
      exact hw2 this.symm
    have h3 := three_mul_card_orbits_le ρ.facePerm h1 h2
    rw [hD] at h3
    simp only [RotationSystem.numFaces, hI, hC, hE, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hρ
    omega

theorem disproof_main :
    ¬ (∃ f : ℕ → ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), genus Gᶜ = f n (genus G)) := by
  rintro ⟨f, hf⟩
  have e1 := hf 5 ⊥
  have e2 := hf 5 C5
  rw [compl_bot, genus_bot] at e1
  rw [genus_C5c, genus_C5] at e2
  exact genus_top_ne_zero (e1.trans e2.symm)

end OMA.S_mo_363491.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363491.main) :=
  OMA.S_mo_363491.Proof.disproof_main
