import OMAStatements.S_mo_366734

namespace MO366734
noncomputable section

section SpernerAndNoRetraction
open scoped Classical

/-- Parity lemma: a finite set admitting a fixed-point-free involution has even cardinality. -/
lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hemp : S = ∅
    · subst hemp; rw [← hn]; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hfx : f x ∈ S := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hfx_mem_erase : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_mem_erase
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ∈ S.erase x := (Finset.mem_erase.mp hy).2
        have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
        have hyS : y ∈ S := (Finset.mem_erase.mp hy2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro heq; exact hy3 (by rw [← hinv y hyS, heq, hinv x hx])
        · intro heq; exact hy1 (by rw [← hinv y hyS, heq])
      have hS'_sub : S' ⊆ S :=
        Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hev : Even S'.card :=
        ih S'.card (by omega) S' hmem' (fun y hy => hinv y (hS'_sub hy))
          (fun y hy => hne y (hS'_sub hy)) rfl
      rw [← hn, hcard]
      exact hev.add even_two

/-- Number of facets of an (n+1)-simplex whose vertex colors cover {0, ..., n}. -/
lemma odd_goodFacets_iff_surjective {n : ℕ} (g : Fin (n + 2) → Fin (n + 2)) :
    Odd (Finset.univ.filter (fun k : Fin (n + 2) =>
      ∀ j : Fin (n + 1), ∃ m : Fin (n + 2), m ≠ k ∧ g m = j.castSucc)).card ↔
    Function.Surjective g := by
  set G : Finset (Fin (n + 2)) := Finset.univ.filter (fun k : Fin (n + 2) =>
    ∀ j : Fin (n + 1), ∃ m : Fin (n + 2), m ≠ k ∧ g m = j.castSucc)
  by_cases hsurj : Function.Surjective g
  · have hbij : Function.Bijective g :=
      (Finite.injective_iff_surjective.mpr hsurj) |> fun hinj => ⟨hinj, hsurj⟩
    obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last (n + 1))
    have hG : G = {k₀} := by
      ext k
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        by_contra hne
        have hgk_ne : g k ≠ Fin.last (n + 1) := fun heq => hne (hbij.1 (heq.trans hk₀.symm))
        have hgk_val : (g k).val ≠ n + 1 := fun heq => hgk_ne (Fin.ext heq)
        have hgk_lt := (g k).isLt
        let j : Fin (n + 1) := ⟨(g k).val, by omega⟩
        have hj : j.castSucc = g k := Fin.ext rfl
        obtain ⟨m, hmk, hgm⟩ := h j
        exact hmk (hbij.1 (hgm.trans hj))
      · rintro rfl j
        obtain ⟨m, hm⟩ := hsurj j.castSucc
        refine ⟨m, ?_, hm⟩
        intro hmk
        subst hmk
        have : j.castSucc = Fin.last (n + 1) := hm.symm.trans hk₀
        have := congr_arg Fin.val this
        simp at this
        omega
    rw [hG, Finset.card_singleton]
    exact ⟨fun _ => hsurj, fun _ => odd_one⟩
  · constructor
    · intro hodd
      exfalso
      by_cases hmiss : ∃ j : Fin (n + 1), ∀ m : Fin (n + 2), g m ≠ j.castSucc
      · rcases hmiss with ⟨j, hj⟩
        have hG : G = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k _ h
          obtain ⟨m, _, hm⟩ := h j
          exact hj m hm
        rw [hG, Finset.card_empty] at hodd
        exact Nat.not_odd_zero hodd
      · push Not at hmiss
        have hnolast : ∀ m : Fin (n + 2), g m ≠ Fin.last (n + 1) := by
          intro m hm
          apply hsurj
          intro y
          by_cases hyl : y = Fin.last (n + 1)
          · exact ⟨m, hm.trans hyl.symm⟩
          · have hyval : y.val ≠ n + 1 := fun heq => hyl (Fin.ext heq)
            have hylt := y.isLt
            let j : Fin (n + 1) := ⟨y.val, by omega⟩
            obtain ⟨m', hm'⟩ := hmiss j
            exact ⟨m', hm'.trans (Fin.ext rfl)⟩
        let h : Fin (n + 2) → Fin (n + 1) := fun m => ⟨(g m).val, by
          have hne : (g m).val ≠ n + 1 := fun heq => hnolast m (Fin.ext heq)
          have hlt := (g m).isLt; omega⟩
        have hh_eq : ∀ m, (h m).castSucc = g m := fun m => Fin.ext rfl
        let fib : Fin (n + 1) → Finset (Fin (n + 2)) :=
          fun j => Finset.univ.filter (fun m => h m = j)
        have hfib_pos : ∀ j : Fin (n + 1), 1 ≤ (fib j).card := by
          intro j
          obtain ⟨m, hm⟩ := hmiss j
          have hmj : m ∈ fib j := by
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.ext (by simpa using congr_arg Fin.val ((hh_eq m).trans hm))
          exact Finset.card_pos.mpr ⟨m, hmj⟩
        have hfib_sum : ∑ j : Fin (n + 1), (fib j).card = n + 2 := by
          have := Finset.card_eq_sum_card_fiberwise (f := h) (s := Finset.univ)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          simpa [fib] using this.symm
        have hex_ge2 : ∃ j₀ : Fin (n + 1), 2 ≤ (fib j₀).card := by
          by_contra hno
          push Not at hno
          have hle : ∑ j : Fin (n + 1), (fib j).card ≤ ∑ _j : Fin (n + 1), 1 :=
            Finset.sum_le_sum (fun j _ => by have := hno j; omega)
          simp at hle
          omega
        rcases hex_ge2 with ⟨j₀, hj₀_ge2⟩
        have hj₀_eq2 : (fib j₀).card = 2 ∧ ∀ j : Fin (n + 1), j ≠ j₀ → (fib j).card = 1 := by
          have hsum_rest : (fib j₀).card + ∑ j ∈ Finset.univ.erase j₀, (fib j).card = n + 2 := by
            rw [Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (Finset.mem_univ j₀)]
            exact hfib_sum
          have hrest_ge : n ≤ ∑ j ∈ Finset.univ.erase j₀, (fib j).card := by
            have h1 : ∑ _j ∈ Finset.univ.erase j₀, 1 ≤ ∑ j ∈ Finset.univ.erase j₀, (fib j).card :=
              Finset.sum_le_sum (fun j _ => hfib_pos j)
            simp [Finset.card_erase_of_mem] at h1
            exact h1
          have hcard2 : (fib j₀).card = 2 := by omega
          refine ⟨hcard2, fun j hj => ?_⟩
          by_contra hne1
          have hj_ge2 : 2 ≤ (fib j).card := by have := hfib_pos j; omega
          have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hrest2 : (fib j).card + ∑ i ∈ (Finset.univ.erase j₀).erase j, (fib i).card =
              ∑ i ∈ Finset.univ.erase j₀, (fib i).card :=
            Finset.add_sum_erase (Finset.univ.erase j₀) (fun i => (fib i).card) hj_mem
          have hrest_ge2 : n - 1 ≤ ∑ i ∈ (Finset.univ.erase j₀).erase j, (fib i).card := by
            have h1 : ∑ _i ∈ (Finset.univ.erase j₀).erase j, 1 ≤
                ∑ i ∈ (Finset.univ.erase j₀).erase j, (fib i).card :=
              Finset.sum_le_sum (fun i _ => hfib_pos i)
            have hcard_er : ((Finset.univ.erase j₀).erase j).card = n - 1 := by
              rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ j₀)]
              simp
            simpa [hcard_er] using h1
          omega
        have hG : G = fib j₀ := by
          ext k
          simp only [G, fib, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hk
            obtain ⟨m, hmk, hgm⟩ := hk (h k)
            have hhm : h m = h k := Fin.ext (by simpa using congr_arg Fin.val ((hh_eq m).trans hgm))
            have hge2 : 2 ≤ (fib (h k)).card := by
              have hsub : ({m, k} : Finset (Fin (n + 2))) ⊆ fib (h k) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hx with rfl | rfl <;> [exact hhm; rfl]
              calc 2 = ({m, k} : Finset (Fin (n + 2))).card := (Finset.card_pair hmk).symm
                _ ≤ (fib (h k)).card := Finset.card_le_card hsub
            by_contra hne
            have := hj₀_eq2.2 (h k) hne
            omega
          · intro hkj j
            by_cases hjj : j = j₀
            · subst hjj
              have hcard_er : ((fib j).erase k).card = 1 := by
                have hkmem : k ∈ fib j := by
                  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkj
                rw [Finset.card_erase_of_mem hkmem, hj₀_eq2.1]
              obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < ((fib j).erase k).card)
              have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
              have hmf : h m = j := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
              exact ⟨m, hmk, by rw [← hh_eq m, hmf]⟩
            · obtain ⟨m, hm⟩ := hmiss j
              have hmk : m ≠ k := by
                intro heq; subst heq
                have : h m = j := Fin.ext (by simpa using congr_arg Fin.val ((hh_eq m).trans hm))
                exact hjj (this.symm.trans hkj)
              exact ⟨m, hmk, hm⟩
        rw [hG, hj₀_eq2.1] at hodd
        exact (Nat.not_odd_iff_even.mpr even_two) hodd
    · intro h; exact absurd h hsurj

/-- Extended cumulative coordinates for a grid point a : Fin d -> Nat in Δ^d_N. -/
def extCum (d N : ℕ) (a : Fin d → ℕ) (k : ℕ) : ℕ :=
  if h0 : k = 0 then 0 else if h : k ≤ d then a ⟨k - 1, by omega⟩ else N

def baryNat (d N : ℕ) (a : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  extCum d N a (i.val + 1) - extCum d N a i.val

lemma extCum_mono {d N : ℕ} {a : Fin d → ℕ}
    (hmono : ∀ i j : Fin d, i ≤ j → a i ≤ a j) (hle : ∀ i : Fin d, a i ≤ N)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : extCum d N a k₁ ≤ extCum d N a k₂ := by
  unfold extCum
  split_ifs with h1 h2 h3 h4 h5
  all_goals try omega
  · exact hmono ⟨k₁ - 1, by omega⟩ ⟨k₂ - 1, by omega⟩ (by show k₁ - 1 ≤ k₂ - 1; omega)
  · exact hle ⟨k₁ - 1, by omega⟩

lemma sum_baryNat {d N : ℕ} {a : Fin d → ℕ}
    (hmono : ∀ i j : Fin d, i ≤ j → a i ≤ a j) (hle : ∀ i : Fin d, a i ≤ N) :
    ∑ i : Fin (d + 1), baryNat d N a i = N := by
  have htel : ∀ m : ℕ, m ≤ d + 1 →
      ∑ i : Fin m, (extCum d N a (i.val + 1) - extCum d N a i.val) = extCum d N a m := by
    intro m hm
    induction m with
    | zero => simp [extCum]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hle' : extCum d N a m ≤ extCum d N a (m + 1) :=
        extCum_mono hmono hle (Nat.le_succ m)
      omega
  have h := htel (d + 1) (le_refl _)
  simpa [baryNat, extCum] using h

/-- Cyclic left shift on Fin (n+1): 0 -> 1 -> ... -> n -> 0. -/
def cycleLeft (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val + 1 < n + 1 then ⟨i.val + 1, h⟩ else 0
  invFun i := if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else Fin.last n
  left_inv i := by
    ext
    dsimp only
    split_ifs with h1 h2 h2
    · simp
    · simp at h2
    · simp at h2
    · have hi := i.isLt; rw [Fin.val_last]; omega
  right_inv i := by
    ext
    dsimp only
    split_ifs with h1 h2 h2
    · simp; omega
    · simp at h2; omega
    · simp at h2
    · simp; omega

lemma cycleLeft_apply_lt {n : ℕ} (i : Fin (n + 1)) (h : i.val + 1 < n + 1) :
    (cycleLeft n i).val = i.val + 1 := by
  change (if h' : i.val + 1 < n + 1 then (⟨i.val + 1, h'⟩ : Fin (n + 1)) else 0).val = i.val + 1
  rw [dif_pos h]

lemma cycleLeft_apply_last (n : ℕ) : cycleLeft n (Fin.last n) = 0 := by
  ext; simp [cycleLeft]

lemma cycleLeft_symm_apply_zero (n : ℕ) : (cycleLeft n).symm 0 = Fin.last n := by
  ext; simp [cycleLeft]

lemma cycleLeft_symm_apply_pos {n : ℕ} (i : Fin (n + 1)) (h : 0 < i.val) :
    ((cycleLeft n).symm i).val = i.val - 1 := by
  change (if h' : 0 < i.val then (⟨i.val - 1, by omega⟩ : Fin (n + 1)) else Fin.last n).val = i.val - 1
  rw [dif_pos h]

/-- A Kuhn d-simplex inside the monotone grid Δ^d_N. -/
structure KuhnSimplex (d N : ℕ) where
  p : Fin d → Fin N
  π : Equiv.Perm (Fin d)
  hp_mono : ∀ i j : Fin d, i ≤ j → (p i).val ≤ (p j).val
  htie : ∀ (i : Fin d) (hi : i.val + 1 < d),
    (p i).val = (p ⟨i.val + 1, hi⟩).val →
      (π.symm ⟨i.val + 1, hi⟩).val < (π.symm i).val

lemma KuhnSimplex.ext {d N : ℕ} {σ₁ σ₂ : KuhnSimplex d N}
    (hp : σ₁.p = σ₂.p) (hπ : σ₁.π = σ₂.π) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; simp only at hp hπ; subst hp; subst hπ; rfl

instance (d N : ℕ) : Fintype (KuhnSimplex d N) :=
  Fintype.ofEquiv
    { x : (Fin d → Fin N) × Equiv.Perm (Fin d) //
      (∀ i j : Fin d, i ≤ j → (x.1 i).val ≤ (x.1 j).val) ∧
      (∀ (i : Fin d) (hi : i.val + 1 < d),
        (x.1 i).val = (x.1 ⟨i.val + 1, hi⟩).val →
          (x.2.symm ⟨i.val + 1, hi⟩).val < (x.2.symm i).val) }
    { toFun := fun ⟨⟨p, π⟩, h1, h2⟩ => ⟨p, π, h1, h2⟩
      invFun := fun σ => ⟨⟨σ.p, σ.π⟩, σ.hp_mono, σ.htie⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

def kuhnVertex {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) : ℕ :=
  (σ.p i).val + if (σ.π.symm i).val < k.val then 1 else 0

lemma kuhnVertex_le {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) :
    kuhnVertex σ k i ≤ N := by
  unfold kuhnVertex
  have hlt := (σ.p i).isLt
  split_ifs <;> omega

lemma kuhnVertex_mono_step {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (i : Fin d) (hi : i.val + 1 < d) :
    kuhnVertex σ k i ≤ kuhnVertex σ k ⟨i.val + 1, hi⟩ := by
  unfold kuhnVertex
  have hle : (σ.p i).val ≤ (σ.p ⟨i.val + 1, hi⟩).val :=
    σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
  rcases lt_or_eq_of_le hle with hlt | heq
  · split_ifs <;> omega
  · have ht := σ.htie i hi heq
    split_ifs <;> omega

lemma kuhnVertex_mono {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (i j : Fin d) (hij : i ≤ j) : kuhnVertex σ k i ≤ kuhnVertex σ k j := by
  have h : ∀ t : ℕ, ∀ (a : Fin d) (ha : a.val + t < d),
      kuhnVertex σ k a ≤ kuhnVertex σ k ⟨a.val + t, ha⟩ := by
    intro t
    induction t with
    | zero => intro a _; exact le_refl _
    | succ t ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := kuhnVertex_mono_step σ k ⟨a.val + t, by omega⟩ (by simpa [Nat.add_assoc] using ha)
      exact le_trans h1 h2
  have hij' : i.val ≤ j.val := hij
  have hstep := h (j.val - i.val) i (by omega)
  convert hstep using 2
  ext; simp; omega

def IsSperner (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) : Prop :=
  ∀ (v : Fin (d + 1) → ℕ), (∑ i, v i = N) → ∀ i : Fin (d + 1), v i = 0 → c v ≠ i

def vColor (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) (k : Fin (d + 1)) : Fin (d + 1) :=
  c (baryNat d N (kuhnVertex σ k))

def IsPanchromatic (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) : Prop :=
  Function.Surjective (vColor d N c σ)

def IsGoodFacet (n N : ℕ) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2)) : Prop :=
  ∀ j : Fin (n + 1), ∃ m : Fin (n + 2), m ≠ k ∧ vColor (n + 1) N c σ m = j.castSucc

def IsTopBoundary {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2)) : Prop :=
  k = 0 ∧ σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N

lemma goodFacet_not_botBoundary {n N : ℕ} {c : (Fin (n + 2) → ℕ) → Fin (n + 2)}
    (hc : IsSperner (n + 1) N c) {σ : KuhnSimplex (n + 1) N} {k : Fin (n + 2)}
    (hg : IsGoodFacet n N c σ k) (hk : k = Fin.last (n + 1))
    (hπ : σ.π (Fin.last n) = 0) (hp : (σ.p 0).val = 0) : False := by
  obtain ⟨m, hmk, hcm⟩ := hg 0
  have hmlt : m.val < n + 1 := by
    have := m.isLt
    have hne : m.val ≠ n + 1 := fun h => hmk (by rw [hk]; exact Fin.ext h)
    omega
  have hsymm : (σ.π.symm 0).val = n := by
    rw [← hπ, Equiv.symm_apply_apply]; rfl
  have hvm0 : kuhnVertex σ m 0 = 0 := by
    unfold kuhnVertex
    rw [hp, hsymm, if_neg (by omega)]
  have hb0 : baryNat (n + 1) N (kuhnVertex σ m) 0 = 0 := by
    simp [baryNat, extCum, hvm0]
  have hsum := sum_baryNat (kuhnVertex_mono σ m) (kuhnVertex_le σ m)
  exact hc _ hsum 0 hb0 hcm

lemma goodFacet_not_midBoundary {n N : ℕ} {c : (Fin (n + 2) → ℕ) → Fin (n + 2)}
    (hc : IsSperner (n + 1) N c) {σ : KuhnSimplex (n + 1) N} {k : Fin (n + 2)}
    (hg : IsGoodFacet n N c σ k) (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (hidx : (σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1)
    (hp : (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val) : False := by
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, by omega⟩
  let ia := σ.π a
  let ib := σ.π b
  have hidx' : ia.val = ib.val + 1 := hidx
  obtain ⟨m, hmk, hcm⟩ := hg ia
  have hmne : m.val ≠ k.val := fun h => hmk (Fin.ext h)
  have hsymm_a : (σ.π.symm ia).val = k.val - 1 := by simp [ia, a]
  have hsymm_b : (σ.π.symm ib).val = k.val := by simp [ib, b]
  have hveq : kuhnVertex σ m ia = kuhnVertex σ m ib := by
    unfold kuhnVertex
    rw [hsymm_a, hsymm_b]
    have hp' : (σ.p ia).val = (σ.p ib).val := hp.symm
    rw [hp']
    by_cases hlt : m.val < k.val
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_pos (by omega), if_pos (by omega)]
  have hbia : baryNat (n + 1) N (kuhnVertex σ m) ia.castSucc = 0 := by
    change extCum (n + 1) N (kuhnVertex σ m) (ia.val + 1) -
      extCum (n + 1) N (kuhnVertex σ m) ia.val = 0
    have hia_pos : 0 < ia.val := by omega
    have hia_lt : ia.val < n + 1 := ia.isLt
    have h1 : ia.val + 1 ≤ n + 1 := by omega
    have h2 : ia.val ≤ n + 1 := by omega
    unfold extCum
    rw [dif_neg (Nat.succ_ne_zero _), dif_pos h1, dif_neg (Nat.ne_of_gt hia_pos), dif_pos h2]
    have hprev : (⟨ia.val - 1, by omega⟩ : Fin (n + 1)) = ib := by
      ext; change ia.val - 1 = ib.val; omega
    have hcur : (⟨ia.val + 1 - 1, by omega⟩ : Fin (n + 1)) = ia := by ext; simp
    rw [hprev, hcur, hveq, Nat.sub_self]
  have hsum := sum_baryNat (kuhnVertex_mono σ m) (kuhnVertex_le σ m)
  exact hc _ hsum ia.castSucc hbia hcm

/-- Neighbor construction for Case 1: k = 0, not on top boundary. -/
def stepZero {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N)) :
    KuhnSimplex (n + 1) N :=
  let i0 := σ.π 0
  have hi0_lt : (σ.p i0).val + 1 < N := by
    by_cases hlast : i0 = Fin.last n
    · have h1 : (σ.p (Fin.last n)).val + 1 ≠ N := fun heq => hnot ⟨hlast, heq⟩
      have h2 := (σ.p (Fin.last n)).isLt
      rw [hlast]; omega
    · have hlt_n : i0.val + 1 < n + 1 := by
        have := i0.isLt
        have : i0.val ≠ n := fun h => hlast (Fin.ext h)
        omega
      have hmono := σ.hp_mono i0 ⟨i0.val + 1, hlt_n⟩ (by show i0.val ≤ i0.val + 1; omega)
      have hne : (σ.p i0).val ≠ (σ.p ⟨i0.val + 1, hlt_n⟩).val := by
        intro heq
        have ht := σ.htie i0 hlt_n heq
        have hs : (σ.π.symm i0).val = 0 := by simp [i0]
        omega
      have h2 := (σ.p ⟨i0.val + 1, hlt_n⟩).isLt
      omega
  { p := fun i => if i = i0 then ⟨(σ.p i0).val + 1, hi0_lt⟩ else σ.p i
    π := σ.π * cycleLeft n
    hp_mono := by
      have hstep : ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
          (if i = i0 then (σ.p i0).val + 1 else (σ.p i).val) ≤
          (if (⟨i.val + 1, hi⟩ : Fin (n + 1)) = i0 then (σ.p i0).val + 1 else (σ.p ⟨i.val + 1, hi⟩).val) := by
        intro i hi
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        split_ifs with h1 h2 h2
        · omega
        · have hne : (σ.p i).val ≠ (σ.p ⟨i.val + 1, hi⟩).val := by
            intro heq
            have ht := σ.htie i hi heq
            have hs : (σ.π.symm i).val = 0 := by rw [h1]; simp [i0]
            omega
          rw [← h1]; omega
        · rw [← h2]; omega
        · exact hm
      intro i j hij
      have hind : ∀ t : ℕ, ∀ (a : Fin (n + 1)) (ha : a.val + t < n + 1),
          (if a = i0 then (σ.p i0).val + 1 else (σ.p a).val) ≤
          (if (⟨a.val + t, ha⟩ : Fin (n + 1)) = i0 then (σ.p i0).val + 1 else (σ.p ⟨a.val + t, ha⟩).val) := by
        intro t
        induction t with
        | zero => intro a _; exact le_refl _
        | succ t ih =>
          intro a ha
          exact le_trans (ih a (by omega)) (hstep ⟨a.val + t, by omega⟩ (by simpa [Nat.add_assoc] using ha))
      have hval := hind (j.val - i.val) i (by omega)
      have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j := by
        ext; simp; exact Nat.add_sub_of_le hij
      rw [hj] at hval
      simpa only [apply_ite Fin.val] using hval
    htie := by
      intro i hi heq
      have hsymm_eq : ∀ x : Fin (n + 1),
          ((σ.π * cycleLeft n).symm x).val =
            if x = i0 then n else (σ.π.symm x).val - 1 := by
        intro x
        change ((cycleLeft n).symm (σ.π.symm x)).val = _
        by_cases hx : x = i0
        · subst hx; simp [i0, cycleLeft_symm_apply_zero]
        · rw [if_neg hx]
          have hpos : 0 < (σ.π.symm x).val := by
            by_contra h0
            have hz : σ.π.symm x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
            exact hx (by rw [← σ.π.apply_symm_apply x, hz])
          exact cycleLeft_symm_apply_pos _ hpos
      rw [hsymm_eq ⟨i.val + 1, hi⟩, hsymm_eq i]
      simp only [apply_ite Fin.val] at heq
      split_ifs at heq with h1 h2 h2
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · rw [if_neg h2, if_pos h1]
        have hlt := (σ.π.symm ⟨i.val + 1, hi⟩).isLt
        have hpos : 0 < (σ.π.symm ⟨i.val + 1, hi⟩).val := by
          by_contra h0
          have hz : σ.π.symm ⟨i.val + 1, hi⟩ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          exact h2 (by rw [← σ.π.apply_symm_apply ⟨i.val + 1, hi⟩, hz])
        omega
      · exfalso
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        rw [h2] at hm; omega
      · rw [if_neg h2, if_neg h1]
        have ht := σ.htie i hi heq
        have hpos : 0 < (σ.π.symm ⟨i.val + 1, hi⟩).val := by
          by_contra h0
          have hz : σ.π.symm ⟨i.val + 1, hi⟩ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          exact h2 (by rw [← σ.π.apply_symm_apply ⟨i.val + 1, hi⟩, hz])
        omega }

/-- Neighbor construction for Case 2: k = n + 1, not on bottom boundary. -/
def stepLast {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0)) :
    KuhnSimplex (n + 1) N :=
  let i1 := σ.π (Fin.last n)
  have hi1_pos : 0 < (σ.p i1).val := by
    by_cases hzero : i1 = 0
    · have h1 : (σ.p 0).val ≠ 0 := fun heq => hnot ⟨hzero, heq⟩
      rw [hzero]; omega
    · have hpos_i : 0 < i1.val := by
        have : i1.val ≠ 0 := fun h => hzero (Fin.ext h)
        omega
      let prev : Fin (n + 1) := ⟨i1.val - 1, by omega⟩
      have hmono := σ.hp_mono prev i1 (by show i1.val - 1 ≤ i1.val; omega)
      have hne : (σ.p prev).val ≠ (σ.p i1).val := by
        intro heq
        have hprev_val : prev.val + 1 < n + 1 := by have := i1.isLt; change i1.val - 1 + 1 < n + 1; omega
        have hprev_succ : (⟨prev.val + 1, hprev_val⟩ : Fin (n + 1)) = i1 := by ext; simp [prev]; omega
        have ht := σ.htie prev hprev_val (by simpa [hprev_succ] using heq)
        rw [hprev_succ] at ht
        have hs : (σ.π.symm i1).val = n := by simp [i1]
        have hlt := (σ.π.symm prev).isLt
        omega
      omega
  { p := fun i => if i = i1 then ⟨(σ.p i1).val - 1, by have := (σ.p i1).isLt; omega⟩ else σ.p i
    π := σ.π * (cycleLeft n).symm
    hp_mono := by
      have hstep : ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
          (if i = i1 then (σ.p i1).val - 1 else (σ.p i).val) ≤
          (if (⟨i.val + 1, hi⟩ : Fin (n + 1)) = i1 then (σ.p i1).val - 1 else (σ.p ⟨i.val + 1, hi⟩).val) := by
        intro i hi
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        split_ifs with h1 h2 h2
        · omega
        · rw [← h1]; omega
        · have hne : (σ.p i).val ≠ (σ.p ⟨i.val + 1, hi⟩).val := by
            intro heq
            have ht := σ.htie i hi heq
            rw [h2] at ht
            have hs : (σ.π.symm i1).val = n := by simp [i1]
            have hlt := (σ.π.symm i).isLt
            omega
          rw [← h2]; omega
        · exact hm
      intro i j hij
      have hind : ∀ t : ℕ, ∀ (a : Fin (n + 1)) (ha : a.val + t < n + 1),
          (if a = i1 then (σ.p i1).val - 1 else (σ.p a).val) ≤
          (if (⟨a.val + t, ha⟩ : Fin (n + 1)) = i1 then (σ.p i1).val - 1 else (σ.p ⟨a.val + t, ha⟩).val) := by
        intro t
        induction t with
        | zero => intro a _; exact le_refl _
        | succ t ih =>
          intro a ha
          exact le_trans (ih a (by omega)) (hstep ⟨a.val + t, by omega⟩ (by simpa [Nat.add_assoc] using ha))
      have hval := hind (j.val - i.val) i (by omega)
      have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j := by
        ext; simp; exact Nat.add_sub_of_le hij
      rw [hj] at hval
      simpa only [apply_ite Fin.val] using hval
    htie := by
      intro i hi heq
      have hsymm_eq : ∀ x : Fin (n + 1),
          ((σ.π * (cycleLeft n).symm).symm x).val =
            if x = i1 then 0 else (σ.π.symm x).val + 1 := by
        intro x
        change (cycleLeft n (σ.π.symm x)).val = _
        by_cases hx : x = i1
        · subst hx; simp [i1, cycleLeft_apply_last]
        · rw [if_neg hx]
          have hlt : (σ.π.symm x).val + 1 < n + 1 := by
            have := (σ.π.symm x).isLt
            have hne : σ.π.symm x ≠ Fin.last n := fun hz =>
              hx (by rw [← σ.π.apply_symm_apply x, hz])
            have : (σ.π.symm x).val ≠ n := fun h => hne (Fin.ext h)
            omega
          exact cycleLeft_apply_lt _ hlt
      rw [hsymm_eq ⟨i.val + 1, hi⟩, hsymm_eq i]
      simp only [apply_ite Fin.val] at heq
      split_ifs at heq with h1 h2 h2
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · exfalso
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        have hpi : (σ.p i).val = (σ.p i1).val := congr_arg (fun x => (σ.p x).val) h1
        omega
      · rw [if_pos h2, if_neg h1]; omega
      · rw [if_neg h2, if_neg h1]
        have ht := σ.htie i hi heq
        omega }

/-- Neighbor construction for Case 3: 0 < k < n + 1, not on middle boundary. -/
def stepMid {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2))
    (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (hnot : ¬ ((σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1 ∧
      (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val)) :
    KuhnSimplex (n + 1) N :=
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, by omega⟩
  { p := σ.p
    π := σ.π * Equiv.swap a b
    hp_mono := σ.hp_mono
    htie := by
      intro i hi heq
      have hsymm : ∀ x : Fin (n + 1),
          (σ.π * Equiv.swap a b).symm x = Equiv.swap a b (σ.π.symm x) := by
        intro x; rfl
      rw [hsymm ⟨i.val + 1, hi⟩, hsymm i]
      have ht := σ.htie i hi heq
      set u := σ.π.symm ⟨i.val + 1, hi⟩
      set v := σ.π.symm i
      have huv : u.val < v.val := ht
      by_cases hua : u = a
      · by_cases hvb : v = b
        · exfalso
          apply hnot
          have hia : σ.π a = ⟨i.val + 1, hi⟩ := by rw [← hua]; exact σ.π.apply_symm_apply _
          have hib : σ.π b = i := by rw [← hvb]; exact σ.π.apply_symm_apply _
          exact ⟨by rw [hia, hib], by rw [hia, hib]; exact heq⟩
        · have hva : v ≠ a := fun h => by rw [hua, h] at huv; omega
          rw [hua, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb]
          have hvb_ne : v.val ≠ k.val := fun h => hvb (Fin.ext h)
          rw [hua] at huv
          change k.val < v.val
          change k.val - 1 < v.val at huv
          omega
      · by_cases hub : u = b
        · have hva : v ≠ a := fun h => by rw [hub, h] at huv; simp [a, b] at huv; omega
          have hvb : v ≠ b := fun h => by rw [hub, h] at huv; omega
          rw [hub, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb]
          rw [hub] at huv
          change k.val - 1 < v.val
          change k.val < v.val at huv
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
          by_cases hva : v = a
          · rw [hva, Equiv.swap_apply_left]
            rw [hva] at huv
            change u.val < k.val
            change u.val < k.val - 1 at huv
            omega
          · by_cases hvb : v = b
            · rw [hvb, Equiv.swap_apply_right]
              have hua_ne : u.val ≠ k.val - 1 := fun h => hua (Fin.ext h)
              rw [hvb] at huv
              change u.val < k.val - 1
              change u.val < k.val at huv
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact huv }

lemma stepZero_vertices {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N)) (r : Fin (n + 1)) :
    kuhnVertex (stepZero σ hnot) r.castSucc = kuhnVertex σ r.succ := by
  ext i
  unfold kuhnVertex stepZero
  dsimp only
  by_cases hi : i = σ.π 0
  · subst hi
    have h1 : (((σ.π * cycleLeft n).symm (σ.π 0)).val) = n := by
      change ((cycleLeft n).symm (σ.π.symm (σ.π 0))).val = n
      simp [cycleLeft_symm_apply_zero]
    have h2 : (σ.π.symm (σ.π 0)).val = 0 := by simp
    have hrlt : r.castSucc.val < n + 1 := r.isLt
    rw [if_pos rfl, h1, h2, if_neg (by omega), if_pos (by simp)]
  · rw [if_neg hi]
    have hpos : 0 < (σ.π.symm i).val := by
      by_contra h0
      exact hi (by rw [← σ.π.apply_symm_apply i]; congr 1; exact Fin.ext (by rw [Fin.val_zero]; omega))
    have h1 : (((σ.π * cycleLeft n).symm i).val) = (σ.π.symm i).val - 1 := by
      change ((cycleLeft n).symm (σ.π.symm i)).val = _
      exact cycleLeft_symm_apply_pos _ hpos
    rw [h1]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

lemma stepLast_vertices {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0)) (r : Fin (n + 1)) :
    kuhnVertex (stepLast σ hnot) r.succ = kuhnVertex σ r.castSucc := by
  ext i
  unfold kuhnVertex stepLast
  dsimp only
  by_cases hi : i = σ.π (Fin.last n)
  · subst hi
    have hpos : 0 < (σ.p (σ.π (Fin.last n))).val := by
      by_cases hzero : σ.π (Fin.last n) = 0
      · have hne : (σ.p 0).val ≠ 0 := fun h => hnot ⟨hzero, h⟩
        rw [hzero]; omega
      · have hpi : 0 < (σ.π (Fin.last n)).val := by
          have : (σ.π (Fin.last n)).val ≠ 0 := fun h => hzero (Fin.ext h); omega
        let prev : Fin (n + 1) := ⟨(σ.π (Fin.last n)).val - 1, by omega⟩
        have hm := σ.hp_mono prev (σ.π (Fin.last n)) (by show prev.val ≤ _; simp [prev])
        have hne : (σ.p prev).val ≠ (σ.p (σ.π (Fin.last n))).val := by
          intro heq
          have hprev_lt : prev.val + 1 < n + 1 := by
            have := (σ.π (Fin.last n)).isLt; change (σ.π (Fin.last n)).val - 1 + 1 < n + 1; omega
          have hps : (⟨prev.val + 1, hprev_lt⟩ : Fin (n + 1)) = σ.π (Fin.last n) := by ext; simp [prev]; omega
          have ht := σ.htie prev hprev_lt (by simpa [hps] using heq)
          rw [hps] at ht; simp at ht; have := (σ.π.symm prev).isLt; omega
        omega
    have h1 : (((σ.π * (cycleLeft n).symm).symm (σ.π (Fin.last n))).val) = 0 := by
      change (cycleLeft n (σ.π.symm (σ.π (Fin.last n)))).val = 0
      simp [cycleLeft_apply_last]
    have h2 : (σ.π.symm (σ.π (Fin.last n))).val = n := by simp
    have hrlt : r.castSucc.val < n + 1 := r.isLt
    rw [if_pos rfl, h1, h2, if_pos (by simp), if_neg (by omega)]
    change (σ.p (σ.π (Fin.last n))).val - 1 + 1 = (σ.p (σ.π (Fin.last n))).val + 0
    omega
  · rw [if_neg hi]
    have hlt : (σ.π.symm i).val + 1 < n + 1 := by
      have := (σ.π.symm i).isLt
      have hne : σ.π.symm i ≠ Fin.last n := fun h => hi (by rw [← σ.π.apply_symm_apply i, h])
      have : (σ.π.symm i).val ≠ n := fun h => hne (Fin.ext h)
      omega
    have h1 : (((σ.π * (cycleLeft n).symm).symm i).val) = (σ.π.symm i).val + 1 := by
      change (cycleLeft n (σ.π.symm i)).val = _
      exact cycleLeft_apply_lt _ hlt
    rw [h1]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

lemma stepMid_vertices {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2))
    (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (hnot : ¬ ((σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1 ∧
      (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val))
    {m : Fin (n + 2)} (hmk : m ≠ k) :
    kuhnVertex (stepMid σ k hk0 hkl hnot) m = kuhnVertex σ m := by
  ext i
  unfold kuhnVertex stepMid
  dsimp only
  have hmne : m.val ≠ k.val := fun h => hmk (Fin.ext h)
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, by omega⟩
  change (σ.p i).val + (if (Equiv.swap a b (σ.π.symm i)).val < m.val then 1 else 0) =
    (σ.p i).val + (if (σ.π.symm i).val < m.val then 1 else 0)
  by_cases ha : σ.π.symm i = a
  · rw [ha, Equiv.swap_apply_left]
    change (σ.p i).val + (if k.val < m.val then 1 else 0) =
      (σ.p i).val + (if k.val - 1 < m.val then 1 else 0)
    split_ifs <;> omega
  · by_cases hb : σ.π.symm i = b
    · rw [hb, Equiv.swap_apply_right]
      change (σ.p i).val + (if k.val - 1 < m.val then 1 else 0) =
        (σ.p i).val + (if k.val < m.val then 1 else 0)
      split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

lemma stepLast_pos {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0)) :
    0 < (σ.p (σ.π (Fin.last n))).val := by
  by_cases hzero : σ.π (Fin.last n) = 0
  · have hne : (σ.p 0).val ≠ 0 := fun h => hnot ⟨hzero, h⟩
    rw [hzero]; omega
  · have hpi0 : 0 < (σ.π (Fin.last n)).val := by
      have : (σ.π (Fin.last n)).val ≠ 0 := fun h => hzero (Fin.ext h); omega
    let prev : Fin (n + 1) := ⟨(σ.π (Fin.last n)).val - 1, by omega⟩
    have hm := σ.hp_mono prev (σ.π (Fin.last n)) (by show prev.val ≤ _; simp [prev])
    have hne : (σ.p prev).val ≠ (σ.p (σ.π (Fin.last n))).val := by
      intro heq
      have hprev_lt : prev.val + 1 < n + 1 := by
        have := (σ.π (Fin.last n)).isLt; change (σ.π (Fin.last n)).val - 1 + 1 < n + 1; omega
      have hps : (⟨prev.val + 1, hprev_lt⟩ : Fin (n + 1)) = σ.π (Fin.last n) := by ext; simp [prev]; omega
      have ht := σ.htie prev hprev_lt (by simpa [hps] using heq)
      rw [hps] at ht; simp at ht; have := (σ.π.symm prev).isLt; omega
    omega

lemma stepLast_stepZero {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (h1 : ¬ (σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N))
    (h2 : ¬ ((stepZero σ h1).π (Fin.last n) = 0 ∧ ((stepZero σ h1).p 0).val = 0)) :
    stepLast (stepZero σ h1) h2 = σ := by
  have hpi : (stepZero σ h1).π (Fin.last n) = σ.π 0 := by
    change σ.π (cycleLeft n (Fin.last n)) = σ.π 0
    rw [cycleLeft_apply_last]
  apply KuhnSimplex.ext
  · ext i
    unfold stepLast
    dsimp only
    by_cases hi : i = σ.π 0
    · rw [if_pos (hi.trans hpi.symm)]
      have hp0 : ((stepZero σ h1).p (σ.π 0)).val = (σ.p (σ.π 0)).val + 1 := by
        unfold stepZero; dsimp only; rw [if_pos rfl]
      change ((stepZero σ h1).p ((stepZero σ h1).π (Fin.last n))).val - 1 = (σ.p i).val
      rw [hpi, hp0, hi, Nat.add_sub_cancel]
    · rw [if_neg (fun h => hi (h.trans hpi))]
      simp only [stepZero, if_neg hi]
  · change (σ.π * cycleLeft n) * (cycleLeft n)⁻¹ = σ.π
    simp [mul_assoc]

lemma stepZero_stepLast {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (h1 : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0))
    (h2 : ¬ ((stepLast σ h1).π 0 = Fin.last n ∧ ((stepLast σ h1).p (Fin.last n)).val + 1 = N)) :
    stepZero (stepLast σ h1) h2 = σ := by
  have hpi : (stepLast σ h1).π 0 = σ.π (Fin.last n) := by
    change σ.π ((cycleLeft n).symm 0) = σ.π (Fin.last n)
    rw [cycleLeft_symm_apply_zero]
  have hpos : 0 < (σ.p (σ.π (Fin.last n))).val := stepLast_pos σ h1
  apply KuhnSimplex.ext
  · ext i
    unfold stepZero
    dsimp only
    by_cases hi : i = σ.π (Fin.last n)
    · rw [if_pos (hi.trans hpi.symm)]
      have hpL : ((stepLast σ h1).p (σ.π (Fin.last n))).val = (σ.p (σ.π (Fin.last n))).val - 1 := by
        unfold stepLast; dsimp only; rw [if_pos rfl]
      change ((stepLast σ h1).p ((stepLast σ h1).π 0)).val + 1 = (σ.p i).val
      rw [hpi, hpL, hi]
      omega
    · rw [if_neg (fun h => hi (h.trans hpi))]
      simp only [stepLast, if_neg hi]
  · change (σ.π * (cycleLeft n)⁻¹) * cycleLeft n = σ.π
    simp [mul_assoc]

lemma stepMid_stepMid {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2))
    (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (h1 : ¬ ((σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1 ∧
      (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val))
    (h2 : ¬ (((stepMid σ k hk0 hkl h1).π ⟨k.val - 1, by omega⟩).val =
        ((stepMid σ k hk0 hkl h1).π ⟨k.val, by omega⟩).val + 1 ∧
      ((stepMid σ k hk0 hkl h1).p ((stepMid σ k hk0 hkl h1).π ⟨k.val, by omega⟩)).val =
        ((stepMid σ k hk0 hkl h1).p ((stepMid σ k hk0 hkl h1).π ⟨k.val - 1, by omega⟩)).val)) :
    stepMid (stepMid σ k hk0 hkl h1) k hk0 hkl h2 = σ := by
  apply KuhnSimplex.ext
  · rfl
  · change (σ.π * Equiv.swap _ _) * Equiv.swap _ _ = σ.π
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Restricted Sperner coloring on the top face {x_{n+1} = 0} ≅ Δ^n. -/
def restrictColor (n N : ℕ) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : IsSperner (n + 1) N c) (v : Fin (n + 1) → ℕ) : Fin (n + 1) :=
  let v' : Fin (n + 2) → ℕ := Fin.snoc (α := fun _ => ℕ) v 0
  if h : ∑ i, v i = N then
    ⟨(c v').val, by
      have hsum : ∑ i, v' i = N := by
        rw [Fin.sum_univ_castSucc]
        simp [v', h]
      have hne : c v' ≠ Fin.last (n + 1) := hc v' hsum (Fin.last (n + 1)) (by simp [v'])
      have hlt := (c v').isLt
      have hval : (c v').val ≠ n + 1 := fun heq => hne (Fin.ext heq)
      omega⟩
  else 0

lemma isSperner_restrictColor (n N : ℕ) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : IsSperner (n + 1) N c) : IsSperner n N (restrictColor n N c hc) := by
  intro v hv i hvi heq
  let v' : Fin (n + 2) → ℕ := Fin.snoc (α := fun _ => ℕ) v 0
  have hsum : ∑ j, v' j = N := by rw [Fin.sum_univ_castSucc]; simp [v', hv]
  have h0 : v' i.castSucc = 0 := by simp [v', hvi]
  have hval : (c v').val = i.val := by
    have := congr_arg Fin.val heq
    simpa [restrictColor, v', hv] using this
  exact hc v' hsum i.castSucc h0 (Fin.ext hval)

/-- Bijection between top-boundary simplices of Δ^{n+1}_N and KuhnSimplex n N. -/
def liftTopSimplex {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) : KuhnSimplex (n + 1) N where
  p := Fin.snoc (α := fun _ => Fin N) τ.p ⟨N - 1, by omega⟩
  π :=
    { toFun := fun i =>
        if h : i.val = 0 then Fin.last n else (τ.π ⟨i.val - 1, by omega⟩).castSucc
      invFun := fun i =>
        if h : i.val = n then 0 else (τ.π.symm ⟨i.val, by omega⟩).succ
      left_inv := fun i => by
        ext; dsimp only
        split_ifs with h1 h2 h2
        · simp [h1]
        · exfalso; simp [Fin.val_last] at h2
        · exfalso
          have hlt := (τ.π ⟨i.val - 1, by omega⟩).isLt
          have hcast : ((τ.π ⟨i.val - 1, by omega⟩).castSucc).val = (τ.π ⟨i.val - 1, by omega⟩).val := rfl
          omega
        · simp; omega
      right_inv := fun i => by
        ext; dsimp only
        split_ifs with h1 h2 h2
        · simp [Fin.val_last, h1]
        · exfalso; simp at h2
        · simp at h2
        · simp }
  hp_mono := by
    intro i j hij
    by_cases hj : j = Fin.last n
    · subst hj
      by_cases hi : i = Fin.last n
      · subst hi; exact le_refl _
      · have hilt : i.val < n := by have := i.isLt; have : i.val ≠ n := fun h => hi (Fin.ext h); omega
        have hi_eq : i = (⟨i.val, hilt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_last]
        have hlt := (τ.p ⟨i.val, hilt⟩).isLt
        change (τ.p ⟨i.val, hilt⟩).val ≤ N - 1
        omega
    · have hjlt : j.val < n := by have := j.isLt; have : j.val ≠ n := fun h => hj (Fin.ext h); omega
      have hilt : i.val < n := lt_of_le_of_lt hij hjlt
      have hi_eq : i = (⟨i.val, hilt⟩ : Fin n).castSucc := Fin.ext rfl
      have hj_eq : j = (⟨j.val, hjlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact τ.hp_mono ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hij
  htie := by
    intro i hi heq
    by_cases hi1 : i.val + 1 = n
    · have h1 : (⟨i.val + 1, hi⟩ : Fin (n + 1)).val = n := hi1
      have h2 : i.val ≠ n := by omega
      change (if h : (⟨i.val + 1, hi⟩ : Fin (n + 1)).val = n then (0 : Fin (n + 1)) else _).val <
        (if h : i.val = n then (0 : Fin (n + 1)) else (τ.π.symm ⟨i.val, by omega⟩).succ).val
      rw [dif_pos h1, dif_neg h2]
      simp
    · have hi1_lt : i.val + 1 < n := by omega
      have hi_lt : i.val < n := by omega
      have hsnoc : ∀ (j : Fin (n + 1)) (hj : j.val < n),
          Fin.snoc (α := fun _ => Fin N) τ.p ⟨N - 1, by omega⟩ j = τ.p ⟨j.val, hj⟩ := by
        intro j hj
        have h : Fin.snoc (α := fun _ => Fin N) τ.p ⟨N - 1, by omega⟩ (⟨j.val, hj⟩ : Fin n).castSucc =
            τ.p ⟨j.val, hj⟩ := Fin.snoc_castSucc _ _ _
        have hj_eq : (⟨j.val, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
        rwa [hj_eq] at h
      rw [hsnoc i hi_lt, hsnoc ⟨i.val + 1, hi⟩ hi1_lt] at heq
      have ht := τ.htie ⟨i.val, hi_lt⟩ hi1_lt heq
      change (if h : (⟨i.val + 1, hi⟩ : Fin (n + 1)).val = n then (0 : Fin (n + 1))
          else (τ.π.symm ⟨i.val + 1, by omega⟩).succ).val <
        (if h : i.val = n then (0 : Fin (n + 1))
          else (τ.π.symm ⟨i.val, by omega⟩).succ).val
      rw [dif_neg hi1, dif_neg (by omega)]
      simpa using ht

lemma liftTopSimplex_isTop {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) :
    IsTopBoundary (liftTopSimplex hN τ) 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · ext; simp [liftTopSimplex]
  · simp [liftTopSimplex]; omega

lemma liftTopSimplex_bary {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) (r : Fin (n + 1)) :
    baryNat (n + 1) N (kuhnVertex (liftTopSimplex hN τ) r.succ) =
      Fin.snoc (α := fun _ => ℕ) (baryNat n N (kuhnVertex τ r)) 0 := by
  have hv_cast : ∀ j : Fin n, kuhnVertex (liftTopSimplex hN τ) r.succ j.castSucc = kuhnVertex τ r j := by
    intro j
    unfold kuhnVertex liftTopSimplex
    dsimp only
    rw [Fin.snoc_castSucc]
    have hne : j.castSucc.val ≠ n := ne_of_lt j.isLt
    change (τ.p j).val +
        (if (if h : j.castSucc.val = n then (0 : Fin (n + 1))
          else (τ.π.symm ⟨j.castSucc.val, by omega⟩).succ).val < r.succ.val then 1 else 0) =
      (τ.p j).val + (if (τ.π.symm j).val < r.val then 1 else 0)
    rw [dif_neg hne]
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
    rfl
  have hv_last : kuhnVertex (liftTopSimplex hN τ) r.succ (Fin.last n) = N := by
    unfold kuhnVertex liftTopSimplex
    dsimp only
    rw [Fin.snoc_last]
    have heq : (Fin.last n).val = n := rfl
    change N - 1 + (if (if h : (Fin.last n).val = n then (0 : Fin (n + 1)) else _).val < r.succ.val then 1 else 0) = N
    rw [dif_pos heq]
    simp; omega
  ext i
  by_cases hil : i = Fin.last (n + 1)
  · subst hil
    simp only [Fin.snoc_last, baryNat, extCum, Fin.val_last]
    have hne1 : n + 1 + 1 ≠ 0 := by omega
    have hne2 : n + 1 ≠ 0 := by omega
    have hle1 : ¬ (n + 1 + 1 ≤ n + 1) := by omega
    have hle2 : n + 1 ≤ n + 1 := le_refl _
    rw [dif_neg hne1, dif_neg hle1, dif_neg hne2, dif_pos hle2]
    have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [hlast, hv_last, Nat.sub_self]
  · have hilt : i.val < n + 1 := by have := i.isLt; have : i.val ≠ n + 1 := fun h => hil (Fin.ext h); omega
    let i' : Fin (n + 1) := ⟨i.val, hilt⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    rw [hi_eq, Fin.snoc_castSucc]
    have hext : ∀ k : ℕ, k ≤ n + 1 →
        extCum (n + 1) N (kuhnVertex (liftTopSimplex hN τ) r.succ) k =
          extCum n N (kuhnVertex τ r) k := by
      intro k hk
      unfold extCum
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [dif_neg hk0, dif_neg hk0, dif_pos hk]
        by_cases hkn : k ≤ n
        · rw [dif_pos hkn]
          have hcast : (⟨k - 1, by omega⟩ : Fin (n + 1)) = (⟨k - 1, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, hv_cast]
        · rw [dif_neg hkn]
          have hlast : (⟨k - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
          rw [hlast, hv_last]
    unfold baryNat
    simp only [Fin.val_castSucc]
    rw [hext (i'.val + 1) (by omega), hext i'.val (by omega)]

lemma liftTopSimplex_vColor {n N : ℕ} (hN : 0 < N) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : IsSperner (n + 1) N c) (τ : KuhnSimplex n N) (r : Fin (n + 1)) :
    vColor (n + 1) N c (liftTopSimplex hN τ) r.succ =
      (vColor n N (restrictColor n N c hc) τ r).castSucc := by
  unfold vColor
  rw [liftTopSimplex_bary hN τ r]
  have hsum := sum_baryNat (kuhnVertex_mono τ r) (kuhnVertex_le τ r)
  ext
  simp [restrictColor, hsum]

def dropTopSimplex {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (htop : IsTopBoundary σ 0) : KuhnSimplex n N where
  p := fun j => σ.p j.castSucc
  π :=
    { toFun := fun r => ⟨(σ.π r.succ).val, by
        have hne : σ.π r.succ ≠ Fin.last n := by
          rw [← htop.2.1]; intro heq
          have := σ.π.injective heq
          exact Fin.succ_ne_zero r this
        have hlt := (σ.π r.succ).isLt
        have : (σ.π r.succ).val ≠ n := fun h => hne (Fin.ext h)
        omega⟩
      invFun := fun j => ⟨(σ.π.symm j.castSucc).val - 1, by
        have hne : σ.π.symm j.castSucc ≠ 0 := by
          intro h
          have heq : j.castSucc = σ.π 0 := by rw [← h, σ.π.apply_symm_apply]
          rw [htop.2.1] at heq
          have := congr_arg Fin.val heq; simp at this; omega
        have hlt := (σ.π.symm j.castSucc).isLt
        have : (σ.π.symm j.castSucc).val ≠ 0 := fun h => hne (Fin.ext h)
        omega⟩
      left_inv := fun r => by
        ext; dsimp only
        have hcast : (⟨(σ.π r.succ).val, by
            have hne : σ.π r.succ ≠ Fin.last n := by
              rw [← htop.2.1]; intro heq; exact Fin.succ_ne_zero r (σ.π.injective heq)
            have hlt := (σ.π r.succ).isLt; have : (σ.π r.succ).val ≠ n := fun h => hne (Fin.ext h); omega⟩ : Fin n).castSucc =
            σ.π r.succ := Fin.ext rfl
        rw [hcast, Equiv.symm_apply_apply]; simp
      right_inv := fun j => by
        ext; dsimp only
        have hpos : 0 < (σ.π.symm j.castSucc).val := by
          by_contra h0
          have hz : σ.π.symm j.castSucc = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          have heq : j.castSucc = σ.π 0 := by rw [← hz, σ.π.apply_symm_apply]
          rw [htop.2.1] at heq; have := congr_arg Fin.val heq; simp at this; omega
        have hsucc : (⟨(σ.π.symm j.castSucc).val - 1, by have := (σ.π.symm j.castSucc).isLt; omega⟩ : Fin n).succ =
            σ.π.symm j.castSucc := by ext; simp; omega
        rw [hsucc, Equiv.apply_symm_apply]; rfl }
  hp_mono := fun i j hij => σ.hp_mono i.castSucc j.castSucc hij
  htie := by
    intro i hi heq
    have hhi : i.castSucc.val + 1 < n + 1 := by change i.val + 1 < n + 1; omega
    have hsucc_eq : (⟨i.castSucc.val + 1, hhi⟩ : Fin (n + 1)) = (⟨i.val + 1, hi⟩ : Fin n).castSucc := Fin.ext rfl
    have ht := σ.htie i.castSucc hhi (by rw [hsucc_eq]; exact heq)
    rw [hsucc_eq] at ht
    have hpos : 0 < (σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc).val := by
      by_contra h0
      have hz : σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have heq' : (⟨i.val + 1, hi⟩ : Fin n).castSucc = σ.π 0 := by rw [← hz, σ.π.apply_symm_apply]
      rw [htop.2.1] at heq'; have := congr_arg Fin.val heq'; simp at this; omega
    change (σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc).val - 1 <
      (σ.π.symm i.castSucc).val - 1
    have ht' : (σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc).val < (σ.π.symm i.castSucc).val := ht
    omega

lemma dropTopSimplex_lift {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) :
    dropTopSimplex (liftTopSimplex hN τ) (liftTopSimplex_isTop hN τ) = τ := by
  apply KuhnSimplex.ext
  · ext j; simp [dropTopSimplex, liftTopSimplex]
  · ext r; simp [dropTopSimplex, liftTopSimplex]

lemma liftTopSimplex_drop {n N : ℕ} (hN : 0 < N) (σ : KuhnSimplex (n + 1) N)
    (htop : IsTopBoundary σ 0) :
    liftTopSimplex hN (dropTopSimplex σ htop) = σ := by
  apply KuhnSimplex.ext
  · ext i
    by_cases hil : i = Fin.last n
    · subst hil; simp [liftTopSimplex]; have := htop.2.2; omega
    · have hilt : i.val < n := by have := i.isLt; have : i.val ≠ n := fun h => hil (Fin.ext h); omega
      have hi_eq : i = (⟨i.val, hilt⟩ : Fin n).castSucc := Fin.ext rfl
      conv_lhs => rw [hi_eq]
      change (Fin.snoc (α := fun _ => Fin N) (fun j : Fin n => σ.p j.castSucc) ⟨N - 1, by omega⟩
        (⟨i.val, hilt⟩ : Fin n).castSucc).val = (σ.p i).val
      rw [Fin.snoc_castSucc, ← hi_eq]
  · ext r
    by_cases hr0 : r = 0
    · subst hr0; simp [liftTopSimplex, htop.2.1]
    · have hrpos : 0 < r.val := by have : r.val ≠ 0 := fun h => hr0 (Fin.ext h); omega
      simp only [liftTopSimplex, dropTopSimplex, Equiv.coe_fn_mk,
        Nat.ne_of_gt hrpos, ↓reduceDIte, Fin.val_castSucc]
      have hsucc : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin n).succ = r := by ext; simp; omega
      rw [hsucc]

/-- Sperner's lemma for Kuhn triangulation in arbitrary dimension d. -/
lemma sperner_kuhn_odd (d N : ℕ) (hN : 0 < N) (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (hc : IsSperner d N c) :
    Odd (Finset.univ.filter (IsPanchromatic d N c)).card := by
  induction d with
  | zero =>
    let σ₀ : KuhnSimplex 0 N :=
      { p := Fin.elim0
        π := Equiv.refl _
        hp_mono := fun i => i.elim0
        htie := fun i => i.elim0 }
    have huniq : Finset.univ.filter (IsPanchromatic 0 N c) = {σ₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; apply KuhnSimplex.ext <;> ext i <;> exact i.elim0
      · rintro rfl j
        exact ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero j).symm⟩
    rw [huniq, Finset.card_singleton]
    exact odd_one
  | succ n ih =>
    let Good : Finset (KuhnSimplex (n + 1) N × Fin (n + 2)) :=
      Finset.univ.filter (fun x => IsGoodFacet n N c x.1 x.2)
    have hparity1 : Odd Good.card ↔ Odd (Finset.univ.filter (IsPanchromatic (n + 1) N c)).card := by
      have hcard_eq : Good.card =
          ∑ σ : KuhnSimplex (n + 1) N,
            (Finset.univ.filter (fun k : Fin (n + 2) => IsGoodFacet n N c σ k)).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Good)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [h1]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
        · intro x hx
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [← hx.2]; exact hx.1
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1' := (Finset.mem_filter.mp hx₁).2
          have h2' := (Finset.mem_filter.mp hx₂).2
          exact Prod.ext (h1'.trans h2'.symm) heq
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(σ, k), by simp [Good, hk], rfl⟩
      have hmod : ∀ (s : Finset (KuhnSimplex (n + 1) N)) (f g : KuhnSimplex (n + 1) N → ℕ),
          (∀ x ∈ s, (Odd (f x) ↔ Odd (g x))) → (Odd (∑ x ∈ s, f x) ↔ Odd (∑ x ∈ s, g x)) := by
        intro s f g hfg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.odd_add, Nat.odd_add,
            ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even,
            hfg a (Finset.mem_insert_self a s),
            ihs (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
      rw [hcard_eq]
      have hpan_card : (Finset.univ.filter (IsPanchromatic (n + 1) N c)).card =
          ∑ σ : KuhnSimplex (n + 1) N, if IsPanchromatic (n + 1) N c σ then 1 else 0 := by
        simp [Finset.sum_boole]
      rw [hpan_card]
      refine hmod Finset.univ _ _ (fun σ _ => ?_)
      have hcard_congr :
          (Finset.univ.filter (fun k : Fin (n + 2) => IsGoodFacet n N c σ k)).card =
          (Finset.univ.filter (fun k : Fin (n + 2) =>
            ∀ j : Fin (n + 1), ∃ m : Fin (n + 2), m ≠ k ∧ vColor (n + 1) N c σ m = j.castSucc)).card := by
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_congr, odd_goodFacets_iff_surjective (vColor (n + 1) N c σ)]
      unfold IsPanchromatic
      split_ifs with h
      · exact ⟨fun _ => odd_one, fun _ => h⟩
      · exact ⟨fun h' => absurd h' h, fun ho => absurd ho Nat.not_odd_zero⟩
    let TopGood := Good.filter (fun x => IsTopBoundary x.1 x.2)
    let IntGood := Good.filter (fun x => ¬ IsTopBoundary x.1 x.2)
    have hsplit : Good.card = TopGood.card + IntGood.card :=
      (Finset.card_filter_add_card_filter_not (s := Good) (p := fun x => IsTopBoundary x.1 x.2)).symm
    let inv : KuhnSimplex (n + 1) N × Fin (n + 2) → KuhnSimplex (n + 1) N × Fin (n + 2) := fun x =>
      if hk0 : x.2 = 0 then
        if hnot : ¬ (x.1.π 0 = Fin.last n ∧ (x.1.p (Fin.last n)).val + 1 = N) then
          (stepZero x.1 hnot, Fin.last (n + 1))
        else x
      else if hkl : x.2 = Fin.last (n + 1) then
        if hnot : ¬ (x.1.π (Fin.last n) = 0 ∧ (x.1.p 0).val = 0) then
          (stepLast x.1 hnot, 0)
        else x
      else
        have hpos : 0 < x.2.val := by
          have : x.2.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
        have hlt : x.2.val < n + 1 := by
          have := x.2.isLt; have : x.2.val ≠ n + 1 := fun h => hkl (Fin.ext h); omega
        if hnot : ¬ ((x.1.π ⟨x.2.val - 1, by omega⟩).val = (x.1.π ⟨x.2.val, by omega⟩).val + 1 ∧
            (x.1.p (x.1.π ⟨x.2.val, by omega⟩)).val = (x.1.p (x.1.π ⟨x.2.val - 1, by omega⟩)).val) then
          (stepMid x.1 x.2 hpos hlt hnot, x.2)
        else x
    have hinv_mem : ∀ x ∈ IntGood, inv x ∈ IntGood := by
      intro x hx
      have hxG : IsGoodFacet n N c x.1 x.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hxNT : ¬ IsTopBoundary x.1 x.2 := (Finset.mem_filter.mp hx).2
      simp only [IntGood, Good, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [inv]
      by_cases hk0 : x.2 = 0
      · rw [dif_pos hk0]
        have hnot : ¬ (x.1.π 0 = Fin.last n ∧ (x.1.p (Fin.last n)).val + 1 = N) := fun h =>
          hxNT ⟨hk0, h⟩
        rw [dif_pos hnot]
        refine ⟨fun j => ?_, fun htop => by have := congr_arg Fin.val htop.1; simp at this⟩
        obtain ⟨m, hmk, hcm⟩ := hxG j
        have hmpos : 0 < m.val := by have : m.val ≠ 0 := fun h => hmk (by rw [hk0]; exact Fin.ext h); omega
        let r : Fin (n + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
        have hr : r.succ = m := by ext; simp [r]; omega
        refine ⟨r.castSucc, Fin.castSucc_ne_last r, ?_⟩
        unfold vColor
        rw [stepZero_vertices x.1 hnot r, hr]
        exact hcm
      · rw [dif_neg hk0]
        by_cases hkl : x.2 = Fin.last (n + 1)
        · rw [dif_pos hkl]
          have hnot : ¬ (x.1.π (Fin.last n) = 0 ∧ (x.1.p 0).val = 0) := fun h =>
            goodFacet_not_botBoundary hc hxG hkl h.1 h.2
          rw [dif_pos hnot]
          have htop_not : ¬ IsTopBoundary (stepLast x.1 hnot) 0 := by
            rintro ⟨_, hpi, hpN⟩
            have hpi' : (stepLast x.1 hnot).π 0 = x.1.π (Fin.last n) := by
              change x.1.π ((cycleLeft n).symm 0) = _; rw [cycleLeft_symm_apply_zero]
            rw [hpi'] at hpi
            have hp_val : ((stepLast x.1 hnot).p (Fin.last n)).val = (x.1.p (Fin.last n)).val - 1 := by
              unfold stepLast
              dsimp only
              rw [if_pos hpi.symm]
              simp only [hpi]
            have hpos : 0 < (x.1.p (Fin.last n)).val := by
              rw [← hpi]; exact stepLast_pos x.1 hnot
            have hlt := (x.1.p (Fin.last n)).isLt
            omega
          refine ⟨fun j => ?_, htop_not⟩
          obtain ⟨m, hmk, hcm⟩ := hxG j
          have hmlt : m.val < n + 1 := by
            have := m.isLt; have : m.val ≠ n + 1 := fun h => hmk (by rw [hkl]; exact Fin.ext h); omega
          let r : Fin (n + 1) := ⟨m.val, hmlt⟩
          have hr : r.castSucc = m := Fin.ext rfl
          refine ⟨r.succ, Fin.succ_ne_zero r, ?_⟩
          unfold vColor
          rw [stepLast_vertices x.1 hnot r, hr]
          exact hcm
        · rw [dif_neg hkl]
          have hpos : 0 < x.2.val := by have : x.2.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
          have hlt : x.2.val < n + 1 := by have := x.2.isLt; have : x.2.val ≠ n + 1 := fun h => hkl (Fin.ext h); omega
          have hnot : ¬ ((x.1.π ⟨x.2.val - 1, by omega⟩).val = (x.1.π ⟨x.2.val, by omega⟩).val + 1 ∧
              (x.1.p (x.1.π ⟨x.2.val, by omega⟩)).val = (x.1.p (x.1.π ⟨x.2.val - 1, by omega⟩)).val) :=
            fun h => goodFacet_not_midBoundary hc hxG hpos hlt h.1 h.2
          rw [dif_pos hnot]
          refine ⟨fun j => ?_, fun htop => hk0 htop.1⟩
          obtain ⟨m, hmk, hcm⟩ := hxG j
          refine ⟨m, hmk, ?_⟩
          unfold vColor
          rw [stepMid_vertices x.1 x.2 hpos hlt hnot hmk]
          exact hcm
    have hinv_inv : ∀ x ∈ IntGood, inv (inv x) = x := by
      intro x hx
      have hxG : IsGoodFacet n N c x.1 x.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hxNT : ¬ IsTopBoundary x.1 x.2 := (Finset.mem_filter.mp hx).2
      have hx' := hinv_mem x hx
      have hx'G : IsGoodFacet n N c (inv x).1 (inv x).2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
      have hx'NT : ¬ IsTopBoundary (inv x).1 (inv x).2 := (Finset.mem_filter.mp hx').2
      by_cases hk0 : x.2 = 0
      · have hnot : ¬ (x.1.π 0 = Fin.last n ∧ (x.1.p (Fin.last n)).val + 1 = N) := fun h => hxNT ⟨hk0, h⟩
        have h1 : inv x = (stepZero x.1 hnot, Fin.last (n + 1)) := by
          dsimp only [inv]; rw [dif_pos hk0, dif_pos hnot]
        rw [h1] at hx'G ⊢
        have hnot2 : ¬ ((stepZero x.1 hnot).π (Fin.last n) = 0 ∧ ((stepZero x.1 hnot).p 0).val = 0) :=
          fun h => goodFacet_not_botBoundary hc hx'G rfl h.1 h.2
        have hlast_ne0 : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := by
          intro h; have := congr_arg Fin.val h; simp at this
        dsimp only [inv]
        rw [dif_neg hlast_ne0, dif_pos rfl, dif_pos hnot2]
        exact Prod.ext (stepLast_stepZero x.1 hnot hnot2) hk0.symm
      · by_cases hkl : x.2 = Fin.last (n + 1)
        · have hnot : ¬ (x.1.π (Fin.last n) = 0 ∧ (x.1.p 0).val = 0) :=
            fun h => goodFacet_not_botBoundary hc hxG hkl h.1 h.2
          have h1 : inv x = (stepLast x.1 hnot, 0) := by
            dsimp only [inv]; rw [dif_neg hk0, dif_pos hkl, dif_pos hnot]
          rw [h1] at hx'NT ⊢
          have hnot2 : ¬ ((stepLast x.1 hnot).π 0 = Fin.last n ∧
              ((stepLast x.1 hnot).p (Fin.last n)).val + 1 = N) := fun h => hx'NT ⟨rfl, h⟩
          dsimp only [inv]
          rw [dif_pos rfl, dif_pos hnot2]
          exact Prod.ext (stepZero_stepLast x.1 hnot hnot2) hkl.symm
        · have hpos : 0 < x.2.val := by have : x.2.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
          have hlt : x.2.val < n + 1 := by have := x.2.isLt; have : x.2.val ≠ n + 1 := fun h => hkl (Fin.ext h); omega
          have hnot : ¬ ((x.1.π ⟨x.2.val - 1, by omega⟩).val = (x.1.π ⟨x.2.val, by omega⟩).val + 1 ∧
              (x.1.p (x.1.π ⟨x.2.val, by omega⟩)).val = (x.1.p (x.1.π ⟨x.2.val - 1, by omega⟩)).val) :=
            fun h => goodFacet_not_midBoundary hc hxG hpos hlt h.1 h.2
          have h1 : inv x = (stepMid x.1 x.2 hpos hlt hnot, x.2) := by
            dsimp only [inv]; rw [dif_neg hk0, dif_neg hkl, dif_pos hnot]
          rw [h1] at hx'G ⊢
          have hnot2 : ¬ (((stepMid x.1 x.2 hpos hlt hnot).π ⟨x.2.val - 1, by omega⟩).val =
              ((stepMid x.1 x.2 hpos hlt hnot).π ⟨x.2.val, by omega⟩).val + 1 ∧
              ((stepMid x.1 x.2 hpos hlt hnot).p ((stepMid x.1 x.2 hpos hlt hnot).π ⟨x.2.val, by omega⟩)).val =
              ((stepMid x.1 x.2 hpos hlt hnot).p ((stepMid x.1 x.2 hpos hlt hnot).π ⟨x.2.val - 1, by omega⟩)).val) :=
            fun h => goodFacet_not_midBoundary hc hx'G hpos hlt h.1 h.2
          dsimp only [inv]
          rw [dif_neg hk0, dif_neg hkl, dif_pos hnot2]
          exact Prod.ext (stepMid_stepMid x.1 x.2 hpos hlt hnot hnot2) rfl
    have hinv_ne : ∀ x ∈ IntGood, inv x ≠ x := by
      intro x hx heq
      have hxG : IsGoodFacet n N c x.1 x.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hxNT : ¬ IsTopBoundary x.1 x.2 := (Finset.mem_filter.mp hx).2
      by_cases hk0 : x.2 = 0
      · have hnot : ¬ (x.1.π 0 = Fin.last n ∧ (x.1.p (Fin.last n)).val + 1 = N) := fun h => hxNT ⟨hk0, h⟩
        have h1 : inv x = (stepZero x.1 hnot, Fin.last (n + 1)) := by
          dsimp only [inv]; rw [dif_pos hk0, dif_pos hnot]
        rw [h1] at heq
        have := congr_arg (fun p => p.2.val) heq
        simp [hk0] at this
      · by_cases hkl : x.2 = Fin.last (n + 1)
        · have hnot : ¬ (x.1.π (Fin.last n) = 0 ∧ (x.1.p 0).val = 0) :=
            fun h => goodFacet_not_botBoundary hc hxG hkl h.1 h.2
          have h1 : inv x = (stepLast x.1 hnot, 0) := by
            dsimp only [inv]; rw [dif_neg hk0, dif_pos hkl, dif_pos hnot]
          rw [h1] at heq
          have := congr_arg (fun p => p.2.val) heq
          simp [hkl] at this
        · have hpos : 0 < x.2.val := by have : x.2.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
          have hlt : x.2.val < n + 1 := by have := x.2.isLt; have : x.2.val ≠ n + 1 := fun h => hkl (Fin.ext h); omega
          have hnot : ¬ ((x.1.π ⟨x.2.val - 1, by omega⟩).val = (x.1.π ⟨x.2.val, by omega⟩).val + 1 ∧
              (x.1.p (x.1.π ⟨x.2.val, by omega⟩)).val = (x.1.p (x.1.π ⟨x.2.val - 1, by omega⟩)).val) :=
            fun h => goodFacet_not_midBoundary hc hxG hpos hlt h.1 h.2
          have h1 : inv x = (stepMid x.1 x.2 hpos hlt hnot, x.2) := by
            dsimp only [inv]; rw [dif_neg hk0, dif_neg hkl, dif_pos hnot]
          rw [h1] at heq
          have hpi : (stepMid x.1 x.2 hpos hlt hnot).π = x.1.π := congr_arg (fun p => p.1.π) heq
          let a : Fin (n + 1) := ⟨x.2.val - 1, by omega⟩
          let b : Fin (n + 1) := ⟨x.2.val, by omega⟩
          have happ := congr_arg (fun e : Equiv.Perm (Fin (n + 1)) => e a) hpi
          change x.1.π (Equiv.swap a b a) = x.1.π a at happ
          rw [Equiv.swap_apply_left] at happ
          have hab : b = a := x.1.π.injective happ
          have := congr_arg Fin.val hab; simp [a, b] at this; omega
    have heven_int : Even IntGood.card := even_card_of_fpf_involution IntGood inv hinv_mem hinv_inv hinv_ne
    let c' := restrictColor n N c hc
    have hc' : IsSperner n N c' := isSperner_restrictColor n N c hc
    have hcard_top : TopGood.card = (Finset.univ.filter (IsPanchromatic n N c')).card := by
      symm
      refine Finset.card_bij (fun τ _ => (liftTopSimplex hN τ, (0 : Fin (n + 2)))) ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        simp only [TopGood, Good, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j => ?_, liftTopSimplex_isTop hN τ⟩
        obtain ⟨r, hr⟩ := hτ j
        refine ⟨r.succ, Fin.succ_ne_zero r, ?_⟩
        rw [liftTopSimplex_vColor hN c hc τ r, hr]
      · intro τ₁ _ τ₂ _ heq
        have h1 : liftTopSimplex hN τ₁ = liftTopSimplex hN τ₂ := congr_arg Prod.fst heq
        rw [← dropTopSimplex_lift hN τ₁, ← dropTopSimplex_lift hN τ₂]
        have hsub : (⟨liftTopSimplex hN τ₁, liftTopSimplex_isTop hN τ₁⟩ :
            { σ : KuhnSimplex (n + 1) N // IsTopBoundary σ 0 }) =
            ⟨liftTopSimplex hN τ₂, liftTopSimplex_isTop hN τ₂⟩ := Subtype.ext h1
        exact congr_arg (fun p : { σ : KuhnSimplex (n + 1) N // IsTopBoundary σ 0 } =>
          dropTopSimplex p.1 p.2) hsub
      · intro x hx
        simp only [TopGood, Good, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨hgood, htop⟩
        have hk0 : x.2 = 0 := htop.1
        have htop0 : IsTopBoundary x.1 0 := hk0 ▸ htop
        let τ := dropTopSimplex x.1 htop0
        have hlift : liftTopSimplex hN τ = x.1 := liftTopSimplex_drop hN x.1 htop0
        refine ⟨τ, ?_, Prod.ext hlift hk0.symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        obtain ⟨m, hmk, hcm⟩ := hgood j
        have hmpos : 0 < m.val := by have : m.val ≠ 0 := fun h => hmk (by rw [hk0]; exact Fin.ext h); omega
        let r : Fin (n + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
        have hr : r.succ = m := by ext; simp [r]; omega
        refine ⟨r, ?_⟩
        have hcol := liftTopSimplex_vColor hN c hc τ r
        rw [hlift, hr, hcm] at hcol
        exact Fin.ext (by simpa using congr_arg Fin.val hcol.symm)
    rw [← hparity1, hsplit, Nat.odd_add, hcard_top]
    have hih : Odd (Finset.univ.filter (IsPanchromatic n N c')).card := ih c' hc'
    exact iff_of_true hih heven_int


lemma exists_panchromatic_kuhn (d N : ℕ) (hN : 0 < N) (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (hc : IsSperner d N c) : ∃ σ : KuhnSimplex d N, IsPanchromatic d N c σ := by
  have hodd := sperner_kuhn_odd d N hN c hc
  have hpos : 0 < (Finset.univ.filter (IsPanchromatic d N c)).card := by
    rcases hodd with ⟨k, hk⟩; omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-- Cyclic shift on Δ^d has no fixed point on ∂Δ^d. -/
def shift (d : ℕ) (y : stdSimplex ℝ (Fin (d + 1))) : stdSimplex ℝ (Fin (d + 1)) :=
  ⟨fun i => y.1 (i + 1), by
    constructor
    · intro i; exact y.2.1 (i + 1)
    · exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin (d + 1))) _ _ fun _ => rfl).trans y.2.2⟩

lemma continuous_shift (d : ℕ) : Continuous (shift d) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  exact (continuous_apply (i + 1)).comp continuous_subtype_val

lemma shift_mem_boundary {d : ℕ} {y : stdSimplex ℝ (Fin (d + 1))}
    (hy : ∃ i : Fin (d + 1), y.1 i = 0) :
    ∃ i : Fin (d + 1), (shift d y).1 i = 0 := by
  rcases hy with ⟨i, hi⟩
  exact ⟨i - 1, by change y.1 (i - 1 + 1) = 0; simp [hi]⟩

lemma shift_ne_self_of_boundary {d : ℕ} {y : stdSimplex ℝ (Fin (d + 1))}
    (hy : ∃ i : Fin (d + 1), y.1 i = 0) :
    shift d y ≠ y := by
  intro heq
  rcases hy with ⟨i₀, hi₀⟩
  have hstep : ∀ k : ℕ,
      y.1 ⟨(i₀.val + k) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      have hlt : i₀.val % (d + 1) = i₀.val := Nat.mod_eq_of_lt i₀.isLt
      simpa [hlt] using hi₀
    | succ k ih =>
      let cur : Fin (d + 1) := ⟨(i₀.val + k) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
      have hnxt : cur + 1 =
          (⟨(i₀.val + (k + 1)) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) := by
        ext
        simp only [cur, Fin.val_add, Nat.mod_add_mod, Nat.add_assoc]
        by_cases hd : d = 0
        · subst hd; simp
        · have h1 : ((1 : Fin (d + 1)).val) = 1 := by
            change 1 % (d + 1) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1]
      have h := congr_fun (congr_arg Subtype.val heq) cur
      change y.1 (cur + 1) = y.1 cur at h
      rw [hnxt] at h
      exact h.trans ih
  have hall : ∀ j : Fin (d + 1), y.1 j = 0 := by
    intro j
    let k := (d + 1 - i₀.val) + j.val
    have hk : (⟨(i₀.val + k) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) = j := by
      ext
      have hi_lt := i₀.isLt
      have hj_lt := j.isLt
      change (i₀.val + (d + 1 - i₀.val + j.val)) % (d + 1) = j.val
      have hsum_eq : i₀.val + (d + 1 - i₀.val + j.val) = (d + 1) + j.val := by omega
      rw [hsum_eq, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hj_lt
    rw [← hk]
    exact hstep k
  have hsum := y.2.2
  simp [hall] at hsum

/-- No continuous retraction exists from Δ^d to ∂Δ^d. -/
lemma no_simplex_retraction (d : ℕ)
    (r : stdSimplex ℝ (Fin (d + 1)) → stdSimplex ℝ (Fin (d + 1)))
    (hr_cont : Continuous r)
    (hr_bd : ∀ x, ∃ i : Fin (d + 1), (r x).1 i = 0)
    (hr_fix : ∀ x, (∃ i : Fin (d + 1), x.1 i = 0) → r x = x) : False := by
  let g : stdSimplex ℝ (Fin (d + 1)) → stdSimplex ℝ (Fin (d + 1)) := fun x => shift d (r x)
  have hg_cont : Continuous g := (continuous_shift d).comp hr_cont
  have hg_nofix : ∀ x : stdSimplex ℝ (Fin (d + 1)), g x ≠ x := by
    intro x hgx
    have hxbd : ∃ i : Fin (d + 1), x.1 i = 0 := by
      rw [← hgx]; exact shift_mem_boundary (hr_bd x)
    have hrx : r x = x := hr_fix x hxbd
    have hsx : shift d x = x := by
      calc shift d x = shift d (r x) := by rw [hrx]
        _ = x := hgx
    exact shift_ne_self_of_boundary hxbd hsx
  have hex_lt : ∀ x : stdSimplex ℝ (Fin (d + 1)), ∃ i : Fin (d + 1), (g x).1 i < x.1 i := by
    intro x
    by_contra hno
    push Not at hno
    have hsum : ∑ i : Fin (d + 1), x.1 i = ∑ i : Fin (d + 1), (g x).1 i :=
      x.2.2.trans (g x).2.2.symm
    have heq : ∀ i ∈ Finset.univ, x.1 i = (g x).1 i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hno i)).mp hsum
    exact hg_nofix x (Subtype.ext (funext fun i => (heq i (Finset.mem_univ i)).symm))
  let toPt : (N : ℕ) → 0 < N → (v : Fin (d + 1) → ℕ) → (∑ i, v i = N) →
      stdSimplex ℝ (Fin (d + 1)) :=
    fun N hN v hv =>
      ⟨fun i => (v i : ℝ) / (N : ℝ), by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        constructor
        · intro i; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
        · rw [← Finset.sum_div, ← Nat.cast_sum, hv, div_self (ne_of_gt hNpos)]⟩
  have hpan : ∀ m : ℕ, ∃ σ : KuhnSimplex d (m + 1),
      ∀ i : Fin (d + 1), ∃ k : Fin (d + 1),
        let pt := toPt (m + 1) (Nat.succ_pos m) (baryNat d (m + 1) (kuhnVertex σ k))
          (sum_baryNat (kuhnVertex_mono σ k) (kuhnVertex_le σ k))
        (g pt).1 i < pt.1 i := by
    intro m
    let N := m + 1
    let c : (Fin (d + 1) → ℕ) → Fin (d + 1) := fun v =>
      if h : ∑ i, v i = N then Classical.choose (hex_lt (toPt N (Nat.succ_pos m) v h)) else 0
    have hc : IsSperner d N c := by
      intro v hv i hvi heq
      have hlt : (g (toPt N (Nat.succ_pos m) v hv)).1 (c v) <
          (toPt N (Nat.succ_pos m) v hv).1 (c v) := by
        simpa only [c, dif_pos hv] using
          Classical.choose_spec (hex_lt (toPt N (Nat.succ_pos m) v hv))
      rw [heq] at hlt
      have h0 : (toPt N (Nat.succ_pos m) v hv).1 i = 0 := by
        simp [toPt, hvi]
      linarith [(g (toPt N (Nat.succ_pos m) v hv)).2.1 i]
    obtain ⟨σ, hσ⟩ := exists_panchromatic_kuhn d N (Nat.succ_pos m) c hc
    refine ⟨σ, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hσ i
    refine ⟨k, ?_⟩
    have hsum := sum_baryNat (kuhnVertex_mono σ k) (kuhnVertex_le σ k)
    have hlt := Classical.choose_spec
      (hex_lt (toPt N (Nat.succ_pos m) (baryNat d N (kuhnVertex σ k)) hsum))
    have hck : Classical.choose
        (hex_lt (toPt N (Nat.succ_pos m) (baryNat d N (kuhnVertex σ k)) hsum)) = i := by
      simpa only [vColor, c, dif_pos hsum] using hk
    rw [hck] at hlt
    exact hlt
  choose σseq hσseq using hpan
  let ptOf (m : ℕ) (k : Fin (d + 1)) : stdSimplex ℝ (Fin (d + 1)) :=
    toPt (m + 1) (Nat.succ_pos m) (baryNat d (m + 1) (kuhnVertex (σseq m) k))
      (sum_baryNat (kuhnVertex_mono (σseq m) k) (kuhnVertex_le (σseq m) k))
  have hcomp : IsCompact (stdSimplex ℝ (Fin (d + 1))) := isCompact_stdSimplex ℝ (Fin (d + 1))
  have hmem : ∀ m : ℕ, (ptOf m 0).1 ∈ stdSimplex ℝ (Fin (d + 1)) := fun m => (ptOf m 0).2
  obtain ⟨xStarVal, hxStar_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  let xStar : stdSimplex ℝ (Fin (d + 1)) := ⟨xStarVal, hxStar_mem⟩
  have hle_all : ∀ i : Fin (d + 1), (g xStar).1 i ≤ xStar.1 i := by
    intro i
    choose kseq hkseq using fun m => hσseq m i
    let yseq : ℕ → stdSimplex ℝ (Fin (d + 1)) := fun n => ptOf (φ n) (kseq (φ n))
    have hdiff : ∀ (m : ℕ) (k : Fin (d + 1)) (j : Fin (d + 1)),
        |(ptOf m k).1 j - (ptOf m 0).1 j| ≤ 1 / ((m : ℝ) + 1) := by
      intro m k j
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hext_diff : ∀ t : ℕ,
          extCum d (m + 1) (kuhnVertex (σseq m) 0) t ≤
            extCum d (m + 1) (kuhnVertex (σseq m) k) t ∧
          extCum d (m + 1) (kuhnVertex (σseq m) k) t ≤
            extCum d (m + 1) (kuhnVertex (σseq m) 0) t + 1 := by
        intro t
        unfold extCum
        split_ifs with h1 h2
        · omega
        · unfold kuhnVertex
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
          split_ifs <;> omega
        · omega
      have hA := hext_diff (j.val + 1)
      have hB := hext_diff j.val
      have hm1 := extCum_mono (kuhnVertex_mono (σseq m) k) (kuhnVertex_le (σseq m) k)
        (Nat.le_succ j.val)
      have hm0 := extCum_mono (kuhnVertex_mono (σseq m) 0) (kuhnVertex_le (σseq m) 0)
        (Nat.le_succ j.val)
      have hnat_le1 : baryNat d (m + 1) (kuhnVertex (σseq m) k) j ≤
          baryNat d (m + 1) (kuhnVertex (σseq m) 0) j + 1 := by
        unfold baryNat; omega
      have hnat_le2 : baryNat d (m + 1) (kuhnVertex (σseq m) 0) j ≤
          baryNat d (m + 1) (kuhnVertex (σseq m) k) j + 1 := by
        unfold baryNat; omega
      have hr1 : (baryNat d (m + 1) (kuhnVertex (σseq m) k) j : ℝ) -
          (baryNat d (m + 1) (kuhnVertex (σseq m) 0) j : ℝ) ≤ 1 := by
        have : (baryNat d (m + 1) (kuhnVertex (σseq m) k) j : ℝ) ≤
            (baryNat d (m + 1) (kuhnVertex (σseq m) 0) j : ℝ) + 1 := by exact_mod_cast hnat_le1
        linarith
      have hr2 : -1 ≤ (baryNat d (m + 1) (kuhnVertex (σseq m) k) j : ℝ) -
          (baryNat d (m + 1) (kuhnVertex (σseq m) 0) j : ℝ) := by
        have : (baryNat d (m + 1) (kuhnVertex (σseq m) 0) j : ℝ) ≤
            (baryNat d (m + 1) (kuhnVertex (σseq m) k) j : ℝ) + 1 := by exact_mod_cast hnat_le2
        linarith
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      change |(baryNat d (m + 1) (kuhnVertex (σseq m) k) j : ℝ) / ((m + 1 : ℕ) : ℝ) -
          (baryNat d (m + 1) (kuhnVertex (σseq m) 0) j : ℝ) / ((m + 1 : ℕ) : ℝ)| ≤
        1 / ((m : ℝ) + 1)
      rw [hcast, ← sub_div, abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hr2, hr1⟩) (le_of_lt hpos)
    have hy_tend_val : Filter.Tendsto (fun n => (yseq n).1) Filter.atTop (nhds xStar.1) := by
      rw [tendsto_pi_nhds]
      intro j
      have h0j : Filter.Tendsto (fun n => (ptOf (φ n) 0).1 j) Filter.atTop (nhds (xStar.1 j)) :=
        (tendsto_pi_nhds.mp hφ_tend) j
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact h1.comp hφ_mono.tendsto_atTop
      have hdiff_tend :
          Filter.Tendsto (fun n => (yseq n).1 j - (ptOf (φ n) 0).1 j) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _)
          (fun n => by simpa [Real.norm_eq_abs] using hdiff (φ n) (kseq (φ n)) j) hinv
      have hsum := hdiff_tend.add h0j
      simpa [sub_add_cancel, zero_add] using hsum
    have hy_tend : Filter.Tendsto yseq Filter.atTop (nhds xStar) :=
      tendsto_subtype_rng.mpr hy_tend_val
    have hgy_tend :
        Filter.Tendsto (fun n => (g (yseq n)).1 i) Filter.atTop (nhds ((g xStar).1 i)) :=
      ((continuous_apply i).comp (continuous_subtype_val.comp hg_cont)).continuousAt.tendsto.comp
        hy_tend
    have hyi_tend : Filter.Tendsto (fun n => (yseq n).1 i) Filter.atTop (nhds (xStar.1 i)) :=
      (tendsto_pi_nhds.mp hy_tend_val) i
    exact le_of_tendsto_of_tendsto hgy_tend hyi_tend
      (Filter.Eventually.of_forall (fun n => le_of_lt (hkseq (φ n))))
  have hsum_star : ∑ i : Fin (d + 1), (g xStar).1 i = ∑ i : Fin (d + 1), xStar.1 i :=
    (g xStar).2.2.trans xStar.2.2.symm
  have heq : ∀ i ∈ Finset.univ, (g xStar).1 i = xStar.1 i :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle_all i)).mp hsum_star
  exact hg_nofix xStar (Subtype.ext (funext fun i => heq i (Finset.mem_univ i)))

end SpernerAndNoRetraction

section FacePreserving

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs (fun i => f i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hc1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
      have hc2 : Continuous (fun x => t.inf' ht (fun i => f i x)) :=
        ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h_eq : (fun x => (insert a t).inf' hs fun i => f i x) =
          fun x => min (f a x) (t.inf' ht fun i => f i x) := by
        ext x; exact Finset.inf'_insert ht _
      rw [h_eq]
      exact hc1.min hc2
    · obtain rfl : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      simpa using hf a (Finset.mem_insert_self a ∅)

def mVal (n : ℕ) (y : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => y.1 i)

lemma continuous_mVal (n : ℕ) : Continuous (mVal n) :=
  continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun i _ =>
    (continuous_apply i).comp continuous_subtype_val

lemma mVal_le {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    mVal n y ≤ y.1 i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma mVal_nonneg {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) : 0 ≤ mVal n y :=
  Finset.le_inf' _ _ fun i _ => y.2.1 i

lemma exists_eq_mVal {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) :
    ∃ i : Fin (n + 1), y.1 i = mVal n y := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => y.1 i)
  exact ⟨i, hi.symm⟩

lemma mul_mVal_le_one {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) :
    ((n + 1 : ℕ) : ℝ) * mVal n y ≤ 1 := by
  calc ((n + 1 : ℕ) : ℝ) * mVal n y
      = ∑ _i : Fin (n + 1), mVal n y := by simp
    _ ≤ ∑ i : Fin (n + 1), y.1 i := Finset.sum_le_sum fun i _ => mVal_le y i
    _ = 1 := y.2.2

def sVal (n : ℕ) (y : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  1 - ((n + 1 : ℕ) : ℝ) * mVal n y

lemma continuous_sVal (n : ℕ) : Continuous (sVal n) :=
  continuous_const.sub (continuous_const.mul (continuous_mVal n))

lemma sVal_nonneg {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) : 0 ≤ sVal n y := by
  unfold sVal; linarith [mul_mVal_le_one y]

lemma sVal_le_one {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) : sVal n y ≤ 1 := by
  unfold sVal
  have hm : 0 ≤ ((n + 1 : ℕ) : ℝ) * mVal n y :=
    mul_nonneg (Nat.cast_nonneg _) (mVal_nonneg y)
  linarith

lemma sVal_eq_one_of_bd {n : ℕ} {y : stdSimplex ℝ (Fin (n + 1))}
    (hy : ∃ i : Fin (n + 1), y.1 i = 0) : sVal n y = 1 := by
  rcases hy with ⟨i, hi⟩
  have hm : mVal n y = 0 :=
    le_antisymm (by rw [← hi]; exact mVal_le y i) (mVal_nonneg y)
  simp [sVal, hm]

def qFun {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) (hy : sVal n y ≤ 1 / 2) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun i => 2 * y.1 i - 1 / ((n + 1 : ℕ) : ℝ), by
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    constructor
    · intro i
      have hm1 : 1 / 2 ≤ ((n + 1 : ℕ) : ℝ) * mVal n y := by
        unfold sVal at hy; linarith
      have hm2 : mVal n y ≤ y.1 i := mVal_le y i
      have hmul : 0 ≤ ((n + 1 : ℕ) : ℝ) * (2 * y.1 i - 1 / ((n + 1 : ℕ) : ℝ)) := by
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
        calc ((n + 1 : ℕ) : ℝ) * (2 * y.1 i - 1 / ((n + 1 : ℕ) : ℝ))
            = 2 * (((n + 1 : ℕ) : ℝ) * y.1 i) - 1 := by field_simp [hne]
          _ ≥ 2 * (((n + 1 : ℕ) : ℝ) * mVal n y) - 1 := by nlinarith
          _ ≥ 0 := by linarith
      exact nonneg_of_mul_nonneg_right hmul hNpos
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, y.2.2, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp [hne]
      ring⟩

def piFun {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) (hy : 0 < sVal n y) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun i => (y.1 i - mVal n y) / sVal n y, by
    constructor
    · intro i
      exact div_nonneg (sub_nonneg.mpr (mVal_le y i)) (le_of_lt hy)
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, y.2.2, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      exact div_self (ne_of_gt hy)⟩

lemma piFun_bd {n : ℕ} (y : stdSimplex ℝ (Fin (n + 1))) (hy : 0 < sVal n y) :
    ∃ i : Fin (n + 1), (piFun y hy).1 i = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_mVal y
  exact ⟨i, by simp [piFun, hi]⟩

lemma piFun_of_bd {n : ℕ} {y : stdSimplex ℝ (Fin (n + 1))}
    (hbd : ∃ i : Fin (n + 1), y.1 i = 0) (hy : 0 < sVal n y) :
    piFun y hy = y := by
  rcases hbd with ⟨i, hi⟩
  have hm : mVal n y = 0 :=
    le_antisymm (by rw [← hi]; exact mVal_le y i) (mVal_nonneg y)
  have hs : sVal n y = 1 := by simp [sVal, hm]
  ext j
  simp [piFun, hm, hs]

def collarFun (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 1))))
    (y : stdSimplex ℝ (Fin (n + 1))) (hy : 1 / 2 ≤ sVal n y) :
    stdSimplex ℝ (Fin (n + 1)) :=
  have hpos : 0 < sVal n y := lt_of_lt_of_le (by norm_num) hy
  ⟨fun i => (2 - 2 * sVal n y) * (f (piFun y hpos)).1 i +
      (2 * sVal n y - 1) * (piFun y hpos).1 i, by
    have hle1 : sVal n y ≤ 1 := sVal_le_one y
    have h1 : 0 ≤ 2 - 2 * sVal n y := by linarith
    have h2 : 0 ≤ 2 * sVal n y - 1 := by linarith
    constructor
    · intro i
      have hf_nonneg : 0 ≤ (f (piFun y hpos)).1 i := (f (piFun y hpos)).2.1 i
      have hpi_nonneg : 0 ≤ (piFun y hpos).1 i := (piFun y hpos).2.1 i
      exact add_nonneg (mul_nonneg h1 hf_nonneg) (mul_nonneg h2 hpi_nonneg)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (f (piFun y hpos)).2.2, (piFun y hpos).2.2]
      ring⟩

lemma exists_retraction_of_face_preserving (n : ℕ)
    (f : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 1))))
    (hf_bd : ∀ x, f x ∈ OMA.S_mo_366734.boundary n)
    (hf_face : ∀ (s : Finset (Fin (n + 1))) (x : stdSimplex ℝ (Fin (n + 1))),
      x ∈ OMA.S_mo_366734.face n s → f x ∈ OMA.S_mo_366734.face n s) :
    ∃ r : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)),
      Continuous r ∧ (∀ x, ∃ i : Fin (n + 1), (r x).1 i = 0) ∧
        (∀ x, (∃ i : Fin (n + 1), x.1 i = 0) → r x = x) := by
  have hf_zero : ∀ (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)),
      x.1 i = 0 → (f x).1 i = 0 := by
    intro x i hxi
    have hx : x ∈ OMA.S_mo_366734.face n (Finset.univ.erase i) := by
      intro j hj
      have hji : j = i := by simpa using hj
      subst hji
      exact hxi
    exact hf_face (Finset.univ.erase i) x hx i (Finset.notMem_erase i Finset.univ)
  let r : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)) := fun y =>
    if h : sVal n y ≤ 1 / 2 then f (qFun y h) else collarFun n f y (le_of_not_ge h)
  refine ⟨r, ?_, ?_, ?_⟩
  · let C1 : Set (stdSimplex ℝ (Fin (n + 1))) := {y | sVal n y ≤ 1 / 2}
    let C2 : Set (stdSimplex ℝ (Fin (n + 1))) := {y | 1 / 2 ≤ sVal n y}
    have hC1_closed : IsClosed C1 := isClosed_le (continuous_sVal n) continuous_const
    have hC2_closed : IsClosed C2 := isClosed_le continuous_const (continuous_sVal n)
    have huniv : C1 ∪ C2 = Set.univ := by
      ext y; simp only [C1, C2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total _ _
    have hC1_cont : ContinuousOn r C1 := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g1 : C1 → stdSimplex ℝ (Fin (n + 1)) := fun y => f (qFun y.1 y.2)
      have heq1 : C1.domRestrict r = g1 := by
        ext y i
        dsimp only [r, g1, Set.domRestrict_apply]
        have hy : sVal n y.1 ≤ 1 / 2 := y.2
        rw [dif_pos hy]
      rw [heq1]
      refine f.continuous.comp (Continuous.subtype_mk ?_ _)
      rw [continuous_pi_iff]
      intro i
      exact (continuous_const.mul ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_subtype_val))).sub continuous_const
    have hC2_cont : ContinuousOn r C2 := by
      rw [continuousOn_iff_continuous_domRestrict]
      let pi2 : C2 → stdSimplex ℝ (Fin (n + 1)) :=
        fun y => piFun y.1 (lt_of_lt_of_le (by norm_num) y.2)
      have hpi2_cont : Continuous pi2 := by
        refine Continuous.subtype_mk ?_ _
        rw [continuous_pi_iff]
        intro i
        refine Continuous.div ?_ ((continuous_sVal n).comp continuous_subtype_val) ?_
        · exact ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_subtype_val)).sub
            ((continuous_mVal n).comp continuous_subtype_val)
        · intro y
          have hy : (1 / 2 : ℝ) ≤ sVal n y.1 := y.2
          linarith
      let g2 : C2 → stdSimplex ℝ (Fin (n + 1)) := fun y => collarFun n f y.1 y.2
      have heq2 : C2.domRestrict r = g2 := by
        ext y i
        dsimp only [r, g2, Set.domRestrict_apply]
        by_cases hle : sVal n y.1 ≤ 1 / 2
        · have hs_eq : sVal n y.1 = 1 / 2 := le_antisymm hle y.2
          have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hNne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
          have hm_eq : mVal n y.1 = 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
            have h1 : 1 - ((n + 1 : ℕ) : ℝ) * mVal n y.1 = 1 / 2 := hs_eq
            have h2 : ((n + 1 : ℕ) : ℝ) * mVal n y.1 = 1 / 2 := by linarith
            calc mVal n y.1 = (((n + 1 : ℕ) : ℝ) * mVal n y.1) / ((n + 1 : ℕ) : ℝ) := by
                  field_simp [hNne]
              _ = (1 / 2) / ((n + 1 : ℕ) : ℝ) := by rw [h2]
              _ = 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by ring
          have hqpi : qFun y.1 hle = pi2 y := by
            ext j
            change 2 * y.1.1 j - 1 / ((n + 1 : ℕ) : ℝ) =
              (y.1.1 j - mVal n y.1) / sVal n y.1
            rw [hs_eq, hm_eq]
            field_simp [hNne]
          rw [dif_pos hle]
          change (f (qFun y.1 hle)).1 i =
            (2 - 2 * sVal n y.1) * (f (pi2 y)).1 i + (2 * sVal n y.1 - 1) * (pi2 y).1 i
          rw [hs_eq, hqpi]
          ring
        · rw [dif_neg hle]
      rw [heq2]
      refine Continuous.subtype_mk ?_ _
      rw [continuous_pi_iff]
      intro i
      have hs_cont : Continuous (fun y : C2 => sVal n y.1) :=
        (continuous_sVal n).comp continuous_subtype_val
      have hfpi_cont : Continuous (fun y : C2 => (f (pi2 y)).1 i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp (f.continuous.comp hpi2_cont))
      have hpi_cont : Continuous (fun y : C2 => (pi2 y).1 i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp hpi2_cont)
      exact ((continuous_const.sub (continuous_const.mul hs_cont)).mul hfpi_cont).add
        (((continuous_const.mul hs_cont).sub continuous_const).mul hpi_cont)
    rw [← continuousOn_univ, ← huniv]
    exact hC1_cont.union_of_isClosed hC2_cont hC1_closed hC2_closed
  · intro x
    by_cases h : sVal n x ≤ 1 / 2
    · dsimp only [r]; rw [dif_pos h]; exact hf_bd (qFun x h)
    · have hpos : 0 < sVal n x := by linarith
      obtain ⟨i, hi⟩ := piFun_bd x hpos
      have hfi : (f (piFun x hpos)).1 i = 0 := hf_zero _ i hi
      refine ⟨i, ?_⟩
      dsimp only [r]; rw [dif_neg h]
      change (2 - 2 * sVal n x) * (f (piFun x hpos)).1 i +
        (2 * sVal n x - 1) * (piFun x hpos).1 i = 0
      simp [hi, hfi]
  · intro x hx
    have hs1 : sVal n x = 1 := sVal_eq_one_of_bd hx
    have hnot : ¬ (sVal n x ≤ 1 / 2) := by linarith
    have hpos : 0 < sVal n x := by linarith
    have hpi : piFun x hpos = x := piFun_of_bd hx hpos
    ext i
    dsimp only [r]; rw [dif_neg hnot]
    change (2 - 2 * sVal n x) * (f (piFun x hpos)).1 i +
      (2 * sVal n x - 1) * (piFun x hpos).1 i = x.1 i
    simp [hs1, hpi]
    ring

theorem no_face_preserving_map :
    ∀ n : ℕ, ¬ ∃ f : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 1))),
      (∀ x, f x ∈ OMA.S_mo_366734.boundary n) ∧
      (∀ (s : Finset (Fin (n + 1))) (x : stdSimplex ℝ (Fin (n + 1))),
        x ∈ OMA.S_mo_366734.face n s → f x ∈ OMA.S_mo_366734.face n s) := by
  intro n ⟨f, hf_bd, hf_face⟩
  obtain ⟨r, hr_cont, hr_bd, hr_fix⟩ := exists_retraction_of_face_preserving n f hf_bd hf_face
  exact no_simplex_retraction n r hr_cont hr_bd hr_fix

end FacePreserving

end
end MO366734

theorem OMA.solution : type_of% @OMA.S_mo_366734.main :=
  MO366734.no_face_preserving_map
