import OMAStatements.S_arxiv_2309_04494

open Filter Topology
open scoped BigOperators Classical

namespace OMA.P_arxiv_2309_04494

/-! ### Part 1: Finite parity helper -/

private lemma even_card_of_fpf_involution {α : Type*} [Fintype α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hne_s : s.Nonempty
    · rcases hne_s with ⟨a, ha⟩
      have hfa : f a ∈ s := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let s' : Finset α := (s.erase a).erase (f a)
      have hmem' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ∈ s.erase a := (Finset.mem_erase.mp hx).2
        have hx3 : x ≠ a := (Finset.mem_erase.mp hx2).1
        have hxs : x ∈ s := (Finset.mem_erase.mp hx2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxs⟩⟩
        · intro hfx
          apply hx3
          have := congrArg f hfx
          rw [hinv x hxs, hinv a ha] at this
          exact this
        · intro hfx
          apply hx1
          have := congrArg f hfx
          rw [hinv x hxs] at this
          exact this
      have hsub : s' ⊆ s := fun x hx =>
        Finset.erase_subset a s (Finset.erase_subset (f a) (s.erase a) hx)
      have hcard_s' : s'.card + 2 = s.card := by
        have h1 : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
        have hc1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one h1
        have hc2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have hev' : Even s'.card :=
        ih s'.card (by omega) s' hmem' (fun x hx => hinv x (hsub hx))
          (fun x hx => hne x (hsub hx)) rfl
      rw [← hcard, ← hcard_s']
      exact hev'.add (even_two)
    · rw [← hcard, Finset.not_nonempty_iff_eq_empty.mp hne_s]
      simp

/-! ### Part 2: Sperner's lemma on the Kuhn triangulation of the cumulative simplex -/

private def baryCoord (d M : ℕ) (v : Fin d → ℕ) (c : Fin (d + 1)) : ℕ :=
  match d with
  | 0 => M
  | d' + 1 =>
    if hc0 : c.val = 0 then v ⟨0, Nat.zero_lt_succ d'⟩
    else if hcd : c.val < d' + 1 then
      v ⟨c.val, hcd⟩ - v ⟨c.val - 1, by omega⟩
    else M - v ⟨d', Nat.lt_succ_self d'⟩

private lemma baryCoord_snoc (d M y : ℕ) (v : Fin d → ℕ) (c : Fin (d + 1)) :
    baryCoord (d + 1) M (Fin.snoc (α := fun _ => ℕ) v y) c.castSucc = baryCoord d y v c := by
  cases d with
  | zero =>
    have hc : c = 0 := Fin.ext (by omega)
    subst hc
    simp only [baryCoord, Fin.val_castSucc, Fin.val_zero, ↓reduceDIte]
    change Fin.snoc (α := fun _ => ℕ) v y (Fin.last 0) = y
    rw [Fin.snoc_last]
  | succ d' =>
    unfold baryCoord
    by_cases hc0 : c.val = 0
    · simp only [Fin.val_castSucc, hc0, ↓reduceDIte]
      change Fin.snoc (α := fun _ => ℕ) v y (Fin.castSucc ⟨0, Nat.zero_lt_succ d'⟩) =
        v ⟨0, Nat.zero_lt_succ d'⟩
      rw [Fin.snoc_castSucc]
    · by_cases hcd : c.val < d' + 1
      · have hcd' : c.val < d' + 1 + 1 := by omega
        simp only [Fin.val_castSucc, hc0, hcd, hcd', ↓reduceDIte]
        have h1 : Fin.snoc (α := fun _ => ℕ) v y ⟨c.val, hcd'⟩ = v ⟨c.val, hcd⟩ := by
          change Fin.snoc (α := fun _ => ℕ) v y (Fin.castSucc ⟨c.val, hcd⟩) = v ⟨c.val, hcd⟩
          rw [Fin.snoc_castSucc]
        have h2 : Fin.snoc (α := fun _ => ℕ) v y ⟨c.val - 1, by omega⟩ =
            v ⟨c.val - 1, by omega⟩ := by
          change Fin.snoc (α := fun _ => ℕ) v y (Fin.castSucc ⟨c.val - 1, by omega⟩) =
            v ⟨c.val - 1, by omega⟩
          rw [Fin.snoc_castSucc]
        rw [h1, h2]
      · have hceq : c.val = d' + 1 := by omega
        have hcd' : c.val < d' + 1 + 1 := by omega
        simp only [Fin.val_castSucc, hc0, hcd, hcd', ↓reduceDIte]
        have h1 : Fin.snoc (α := fun _ => ℕ) v y ⟨c.val, hcd'⟩ = y := by
          have : (⟨c.val, hcd'⟩ : Fin (d' + 2)) = Fin.last (d' + 1) := by ext; simp [hceq]
          rw [this, Fin.snoc_last]
        have h2 : Fin.snoc (α := fun _ => ℕ) v y ⟨c.val - 1, by omega⟩ =
            v ⟨d', Nat.lt_succ_self d'⟩ := by
          have : (⟨c.val - 1, by omega⟩ : Fin (d' + 2)) =
              Fin.castSucc ⟨d', Nat.lt_succ_self d'⟩ := by ext; simp [hceq]
          rw [this, Fin.snoc_castSucc]
        rw [h1, h2]

private lemma sum_baryCoord {d M : ℕ} {v : Fin d → ℕ}
    (hmono : ∀ i j : Fin d, i ≤ j → v i ≤ v j) (hle : ∀ i : Fin d, v i ≤ M) :
    ∑ c : Fin (d + 1), baryCoord d M v c = M := by
  induction d generalizing M with
  | zero =>
    simp [baryCoord]
  | succ d' ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : baryCoord (d' + 1) M v (Fin.last (d' + 1)) = M - v (Fin.last d') := by
      simp [baryCoord, Fin.last]
    rw [hlast]
    let v' : Fin d' → ℕ := fun i => v i.castSucc
    have hmono' : ∀ i j : Fin d', i ≤ j → v' i ≤ v' j := fun i j hij =>
      hmono i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hle' : ∀ i : Fin d', v' i ≤ v (Fin.last d') := fun i =>
      hmono i.castSucc (Fin.last d') (Fin.le_last _)
    have hsum' : ∑ c : Fin (d' + 1), baryCoord (d' + 1) M v c.castSucc =
        ∑ c : Fin (d' + 1), baryCoord d' (v (Fin.last d')) v' c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have heq : v = Fin.snoc (α := fun _ => ℕ) v' (v (Fin.last d')) := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp [v']
      conv_lhs => rw [heq]
      exact baryCoord_snoc d' M (v (Fin.last d')) v' c
    rw [hsum', ih hmono' hle']
    exact Nat.add_sub_of_le (hle (Fin.last d'))

private def ValidKuhn (d M : ℕ) (a : Fin d → Fin M) (π : Equiv.Perm (Fin d)) : Prop :=
  ∀ i j : Fin d, i < j →
    (a i).val ≤ (a j).val ∧ ((a i).val = (a j).val → (π.symm j).val < (π.symm i).val)

private abbrev KuhnSimplex (d M : ℕ) :=
  {s : (Fin d → Fin M) × Equiv.Perm (Fin d) // ValidKuhn d M s.1 s.2}

private def kuhnVert {d M : ℕ} (s : KuhnSimplex d M) (k : Fin (d + 1)) (j : Fin d) : ℕ :=
  (s.val.1 j).val + if (s.val.2.symm j).val < k.val then 1 else 0

private lemma kuhnVert_mono {d M : ℕ} (s : KuhnSimplex d M) (k : Fin (d + 1)) :
    ∀ i j : Fin d, i ≤ j → kuhnVert s k i ≤ kuhnVert s k j := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · obtain ⟨hle, hord⟩ := s.property i j hlt
    unfold kuhnVert
    by_cases heq : (s.val.1 i).val = (s.val.1 j).val
    · have hlt' := hord heq
      split_ifs <;> omega
    · split_ifs <;> omega

private lemma kuhnVert_le {d M : ℕ} (s : KuhnSimplex d M) (k : Fin (d + 1)) (j : Fin d) :
    kuhnVert s k j ≤ M := by
  unfold kuhnVert
  have hlt := (s.val.1 j).isLt
  split_ifs <;> omega

private def IsSperner {d M : ℕ} (col : (Fin d → ℕ) → Fin (d + 1)) : Prop :=
  ∀ v : Fin d → ℕ, (∀ i j, i ≤ j → v i ≤ v j) → (∀ i, v i ≤ M) →
    0 < baryCoord d M v (col v)

private def IsPanchromatic {d M : ℕ} (col : (Fin d → ℕ) → Fin (d + 1))
    (s : KuhnSimplex d M) : Prop :=
  ∀ c : Fin (d + 1), ∃ k : Fin (d + 1), col (kuhnVert s k) = c

private def IsDoor {d M : ℕ} (col : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (sk : KuhnSimplex (d + 1) M × Fin (d + 2)) : Prop :=
  ∀ c : Fin (d + 1), ∃ m : Fin (d + 2), m ≠ sk.2 ∧ col (kuhnVert sk.1 m) = c.castSucc

private lemma odd_doors_of_panchromatic {d M : ℕ}
    (col : (Fin (d + 1) → ℕ) → Fin (d + 2)) (s : KuhnSimplex (d + 1) M) :
    Odd (Finset.univ.filter fun k : Fin (d + 2) => IsDoor col (s, k)).card ↔
      IsPanchromatic col s := by
  let f : Fin (d + 2) → Fin (d + 2) := fun k => col (kuhnVert s k)
  by_cases hpan : IsPanchromatic col s
  · have hbij : Function.Bijective f :=
      (Finite.injective_iff_surjective (f := f)).mpr hpan |> fun hinj => ⟨hinj, hpan⟩
    obtain ⟨k₀, hk₀⟩ := hpan (Fin.last (d + 1))
    have hfilt : (Finset.univ.filter fun k : Fin (d + 2) => IsDoor col (s, k)) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        obtain ⟨m, hmne, hmc⟩ := hdoor (⟨(f k).val, by
          have hlt := (f k).isLt
          have hne_last : f k ≠ Fin.last (d + 1) := fun heq => hne (hbij.1 (heq.trans hk₀.symm))
          have hval : (f k).val ≠ d + 1 := fun hv => hne_last (Fin.ext hv)
          omega⟩)
        have hfeq : f m = f k := by
          ext; simpa [f] using congrArg Fin.val hmc
        exact hmne (hbij.1 hfeq)
      · rintro rfl c
        obtain ⟨m, hm⟩ := hpan c.castSucc
        refine ⟨m, ?_, hm⟩
        rintro rfl
        have : c.castSucc = Fin.last (d + 1) := hm.symm.trans hk₀
        exact Fin.castSucc_ne_last c this
    rw [hfilt, Finset.card_singleton]
    exact ⟨fun _ => hpan, fun _ => odd_one⟩
  · refine ⟨fun hodd => False.elim ?_, fun h => False.elim (hpan h)⟩
    by_cases hall : ∀ c : Fin (d + 1), ∃ m : Fin (d + 2), f m = c.castSucc
    · have hnolast : ∀ m : Fin (d + 2), f m ≠ Fin.last (d + 1) := by
        intro m hm
        apply hpan
        intro c
        refine Fin.lastCases ⟨m, hm⟩ (fun c' => hall c') c
      let g : Fin (d + 2) → Fin (d + 1) := fun m =>
        ⟨(f m).val, by
          have hlt := (f m).isLt
          have hne : (f m).val ≠ d + 1 := fun hv => hnolast m (Fin.ext hv)
          omega⟩
      have hg_surj : Function.Surjective g := fun c => by
        obtain ⟨m, hm⟩ := hall c
        exact ⟨m, by ext; simpa [g, f] using congrArg Fin.val hm⟩
      have hcard_sum : ∑ c : Fin (d + 1), (Finset.univ.filter fun m => g m = c).card = d + 2 := by
        rw [← Finset.card_biUnion]
        · have : Finset.univ.biUnion (fun c : Fin (d + 1) => Finset.univ.filter fun m => g m = c) =
              Finset.univ := by ext m; simp
          rw [this, Finset.card_univ, Fintype.card_fin]
        · intro c₁ _ c₂ _ hne
          refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => hne ?_
          rw [← (Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2]
      have hpos : ∀ c : Fin (d + 1), 1 ≤ (Finset.univ.filter fun m => g m = c).card := fun c => by
        obtain ⟨m, hm⟩ := hg_surj c
        exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
      have hex2 : ∃ c₀ : Fin (d + 1), (Finset.univ.filter fun m => g m = c₀).card = 2 ∧
          ∀ c : Fin (d + 1), c ≠ c₀ → (Finset.univ.filter fun m => g m = c).card = 1 := by
        have hgt : ∃ c₀ : Fin (d + 1), 1 < (Finset.univ.filter fun m => g m = c₀).card := by
          by_contra hno
          have hle1 : ∀ c : Fin (d + 1), (Finset.univ.filter fun m => g m = c).card ≤ 1 := fun c =>
            Nat.le_of_not_lt fun h => hno ⟨c, h⟩
          have hsum_le : ∑ c : Fin (d + 1), (Finset.univ.filter fun m => g m = c).card ≤
              ∑ _c : Fin (d + 1), 1 := Finset.sum_le_sum fun c _ => hle1 c
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hsum_le
          omega
        rcases hgt with ⟨c₀, hc₀⟩
        have hsum_split : (Finset.univ.filter fun m => g m = c₀).card +
            ∑ c ∈ Finset.univ.erase c₀, (Finset.univ.filter fun m => g m = c).card = d + 2 := by
          exact (Finset.add_sum_erase Finset.univ
            (fun c => (Finset.univ.filter fun m => g m = c).card) (Finset.mem_univ c₀)).trans
            hcard_sum
        have hrest_ge : d ≤ ∑ c ∈ Finset.univ.erase c₀,
            (Finset.univ.filter fun m => g m = c).card := by
          calc d = (Finset.univ.erase c₀).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
                  Fintype.card_fin]
                omega
            _ = ∑ _c ∈ Finset.univ.erase c₀, 1 := by simp
            _ ≤ ∑ c ∈ Finset.univ.erase c₀, (Finset.univ.filter fun m => g m = c).card :=
                Finset.sum_le_sum fun c _ => hpos c
        have hc₀_eq : (Finset.univ.filter fun m => g m = c₀).card = 2 := by omega
        refine ⟨c₀, hc₀_eq, fun c hc => ?_⟩
        have hrest_eq : ∑ x ∈ Finset.univ.erase c₀, (Finset.univ.filter fun m => g m = x).card = d := by
          omega
        have hc_mem : c ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
        by_contra hne1
        have hge2 : 2 ≤ (Finset.univ.filter fun m => g m = c).card := by
          have := hpos c; omega
        have hrest_gt : d < ∑ x ∈ Finset.univ.erase c₀,
            (Finset.univ.filter fun m => g m = x).card := by
          rw [← Finset.add_sum_erase _ _ hc_mem]
          have hrem : d - 1 ≤ ∑ x ∈ (Finset.univ.erase c₀).erase c,
              (Finset.univ.filter fun m => g m = x).card := by
            calc d - 1 = ((Finset.univ.erase c₀).erase c).card := by
                  rw [Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem (Finset.mem_univ c₀),
                    Finset.card_univ, Fintype.card_fin]
                  omega
              _ = ∑ _x ∈ (Finset.univ.erase c₀).erase c, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun x _ => hpos x
          have hd1 : 1 ≤ d := by
            have := Finset.card_pos.mpr ⟨c, hc_mem⟩
            rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
              Fintype.card_fin] at this
            omega
          omega
        omega
      rcases hex2 with ⟨c₀, hc₀_card, hrest_card⟩
      have hfilt : (Finset.univ.filter fun k : Fin (d + 2) => IsDoor col (s, k)) =
          Finset.univ.filter fun m => g m = c₀ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hdoor
          by_contra hne
          obtain ⟨m, hmne, hmc⟩ := hdoor (g k)
          have hgm : g m = g k := by ext; simpa [g, f] using congrArg Fin.val hmc
          have hcard1 := hrest_card (g k) hne
          have hsub : ({k, m} : Finset (Fin (d + 2))) ⊆ Finset.univ.filter fun x => g x = g k := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgm⟩
          have h2le : 2 ≤ (Finset.univ.filter fun x => g x = g k).card := by
            calc 2 = ({k, m} : Finset (Fin (d + 2))).card := (Finset.card_pair hmne.symm).symm
              _ ≤ _ := Finset.card_le_card hsub
          omega
        · intro hgk c
          by_cases hcc : c = c₀
          · subst hcc
            have hne_other : ((Finset.univ.filter fun m => g m = c).erase k).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk⟩), hc₀_card]
              decide
            rcases hne_other with ⟨m, hm⟩
            have hmne : m ≠ k := (Finset.mem_erase.mp hm).1
            have hgm : g m = c := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
            refine ⟨m, hmne, ?_⟩
            ext; simpa [g, f] using congrArg Fin.val hgm
          · obtain ⟨m, hm⟩ := hall c
            refine ⟨m, ?_, hm⟩
            rintro rfl
            apply hcc
            rw [← hgk]
            ext; simpa [g, f] using (congrArg Fin.val hm).symm
      rw [hfilt, hc₀_card] at hodd
      exact Nat.not_odd_iff_even.mpr even_two hodd
    · have hfilt : (Finset.univ.filter fun k : Fin (d + 2) => IsDoor col (s, k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hdoor
        apply hall
        intro c
        obtain ⟨m, _, hm⟩ := hdoor c
        exact ⟨m, hm⟩
      rw [hfilt, Finset.card_empty] at hodd
      exact Nat.not_odd_iff_even.mpr Even.zero hodd

private lemma odd_pan_iff_odd_doors {d M : ℕ}
    (col : (Fin (d + 1) → ℕ) → Fin (d + 2)) :
    Odd (Finset.univ.filter (IsPanchromatic (M := M) col)).card ↔
      Odd (Finset.univ.filter (IsDoor (M := M) col)).card := by
  have hsum : (Finset.univ.filter (IsDoor (M := M) col)).card =
      ∑ s : KuhnSimplex (d + 1) M,
        (Finset.univ.filter fun k : Fin (d + 2) => IsDoor col (s, k)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simpa using h
    · intro b hb
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hb
      exact ⟨(b.1, b.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  rw [hsum]
  have hmod : (∑ s : KuhnSimplex (d + 1) M,
      (Finset.univ.filter fun k : Fin (d + 2) => IsDoor col (s, k)).card) % 2 =
      (Finset.univ.filter (IsPanchromatic (M := M) col)).card % 2 := by
    rw [Finset.card_filter, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hpan : IsPanchromatic col s
    · rw [if_pos hpan]
      exact Nat.odd_iff.mp ((odd_doors_of_panchromatic col s).mpr hpan)
    · rw [if_neg hpan]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt (odd_doors_of_panchromatic col s).mp hpan))
  rw [Nat.odd_iff, Nat.odd_iff, hmod]

private def IsBoundaryDoor {d M : ℕ} (sk : KuhnSimplex (d + 1) M × Fin (d + 2)) : Prop :=
  sk.2 = 0 ∧ sk.1.val.2 0 = Fin.last d ∧ (sk.1.val.1 (Fin.last d)).val + 1 = M

private lemma boundaryDoor_pi0 {d M : ℕ} {s : KuhnSimplex (d + 1) M}
    (hM : (s.val.1 (Fin.last d)).val + 1 = M)
    (h0 : (s.val.1 (s.val.2 0)).val + 1 = M) :
    s.val.2 0 = Fin.last d := by
  by_contra hne
  have hlt : s.val.2 0 < Fin.last d := lt_of_le_of_ne (Fin.le_last _) hne
  obtain ⟨_, hord⟩ := s.property (s.val.2 0) (Fin.last d) hlt
  have heq : (s.val.1 (s.val.2 0)).val = (s.val.1 (Fin.last d)).val := by omega
  have hlt' := hord heq
  simp only [Equiv.symm_apply_apply, Fin.val_zero] at hlt'
  omega

private lemma door_boundary_zero_pi0 {d M : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hsp : IsSperner (M := M) col)
    {s : KuhnSimplex (d + 1) M} {k : Fin (d + 2)} (hdoor : IsDoor col (s, k)) :
    (k = 0 → (s.val.1 (s.val.2 0)).val + 1 = M → s.val.2 0 = Fin.last d) ∧
    (k = Fin.last (d + 1) → 0 < (s.val.1 (s.val.2 (Fin.last d))).val) ∧
    (∀ (h1 : 0 < k.val) (h2 : k.val < d + 1),
      let j₁ := s.val.2 ⟨k.val - 1, by omega⟩
      let j₂ := s.val.2 ⟨k.val, h2⟩
      ¬ (j₂ < j₁ ∧ (s.val.1 j₂).val = (s.val.1 j₁).val)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ h0
    have hlt_last : (s.val.1 (Fin.last d)).val < M := (s.val.1 (Fin.last d)).isLt
    have hle : (s.val.1 (s.val.2 0)).val ≤ (s.val.1 (Fin.last d)).val := by
      rcases eq_or_lt_of_le (Fin.le_last (s.val.2 0)) with heq | hlt
      · rw [heq]
      · exact (s.property _ _ hlt).1
    exact boundaryDoor_pi0 (by omega) h0
  · intro hk
    subst hk
    by_contra h0
    have hzero : (s.val.1 (s.val.2 (Fin.last d))).val = 0 := by omega
    have hj0 : s.val.2 (Fin.last d) = 0 := by
      by_contra hne
      have hpos : (0 : Fin (d + 1)) < s.val.2 (Fin.last d) :=
        Fin.pos_of_ne_zero hne
      obtain ⟨hle, hord⟩ := s.property 0 (s.val.2 (Fin.last d)) hpos
      have heq : (s.val.1 0).val = (s.val.1 (s.val.2 (Fin.last d))).val := by omega
      have hlt' := hord heq
      simp only [Equiv.symm_apply_apply, Fin.val_last] at hlt'
      have := (s.val.2.symm 0).isLt
      omega
    obtain ⟨m, hmne, hmc⟩ := hdoor 0
    have hm_lt : m.val < d + 1 := by
      have := m.isLt
      have : m.val ≠ d + 1 := fun hv => hmne (Fin.ext hv)
      omega
    have hv0 : kuhnVert s m 0 = 0 := by
      unfold kuhnVert
      have hsymm : s.val.2.symm 0 = Fin.last d := by rw [← hj0]; exact Equiv.symm_apply_apply _ _
      have ha0 : (s.val.1 0).val = 0 := by rw [← hj0]; exact hzero
      rw [ha0, hsymm]
      simp only [Fin.val_last]
      split_ifs <;> omega
    have hpos_b := hsp (kuhnVert s m) (kuhnVert_mono s m) (kuhnVert_le s m)
    rw [hmc] at hpos_b
    simp [baryCoord, hv0] at hpos_b
  · intro h1 h2 j₁ j₂ ⟨hjlt, hjeq⟩
    have hsucc : j₁.val = j₂.val + 1 := by
      by_contra hne
      have hmid_lt : j₂.val + 1 < j₁.val := by omega
      let jm : Fin (d + 1) := ⟨j₂.val + 1, by omega⟩
      have hlt1 : j₂ < jm := by change j₂.val < j₂.val + 1; omega
      have hlt2 : jm < j₁ := hmid_lt
      obtain ⟨hle1, hord1⟩ := s.property j₂ jm hlt1
      obtain ⟨hle2, hord2⟩ := s.property jm j₁ hlt2
      have heqm1 : (s.val.1 j₂).val = (s.val.1 jm).val := by omega
      have heqm2 : (s.val.1 jm).val = (s.val.1 j₁).val := by omega
      have ha := hord1 heqm1
      have hb := hord2 heqm2
      have hs1 : (s.val.2.symm j₁).val = k.val - 1 := by simp [j₁]
      have hs2 : (s.val.2.symm j₂).val = k.val := by simp [j₂]
      omega
    let c : Fin (d + 1) := ⟨j₂.val + 1, by omega⟩
    obtain ⟨m, hmne, hmc⟩ := hdoor c
    have hveq : kuhnVert s m j₁ = kuhnVert s m j₂ := by
      unfold kuhnVert
      have hs1 : (s.val.2.symm j₁).val = k.val - 1 := by simp [j₁]
      have hs2 : (s.val.2.symm j₂).val = k.val := by simp [j₂]
      have hmne_val : m.val ≠ k.val := fun hv => hmne (Fin.ext hv)
      rw [hs1, hs2, hjeq]
      split_ifs <;> omega
    have hpos_b := hsp (kuhnVert s m) (kuhnVert_mono s m) (kuhnVert_le s m)
    rw [hmc] at hpos_b
    unfold baryCoord at hpos_b
    have hc0 : c.val ≠ 0 := by simp [c]
    have hcd : c.val < d + 1 := c.isLt
    simp only [Fin.val_castSucc, hc0, hcd, ↓reduceDIte] at hpos_b
    have hidx1 : (⟨c.val, hcd⟩ : Fin (d + 1)) = j₁ := by ext; simp [c, hsucc]
    have hidx2 : (⟨c.val - 1, by omega⟩ : Fin (d + 1)) = j₂ := by ext; simp [c]
    rw [hidx1, hidx2, hveq, Nat.sub_self] at hpos_b
    exact Nat.lt_irrefl 0 hpos_b

private noncomputable def flipInterior {d M : ℕ}
    (sk : KuhnSimplex (d + 1) M × Fin (d + 2)) :
    KuhnSimplex (d + 1) M × Fin (d + 2) :=
  let s := sk.1
  let k := sk.2
  let a := s.val.1
  let π := s.val.2
  if hk0 : k.val = 0 then
    if hlt : (a (π 0)).val + 1 < M then
      let a' : Fin (d + 1) → Fin M := fun j =>
        if hj : j = π 0 then ⟨(a j).val + 1, by rw [hj]; exact hlt⟩ else a j
      let π' : Equiv.Perm (Fin (d + 1)) := (finRotate (d + 1)).trans π
      if hv : ValidKuhn (d + 1) M a' π' then
        (⟨(a', π'), hv⟩, Fin.last (d + 1))
      else sk
    else sk
  else if hkd : k.val = d + 1 then
    if hpos : 0 < (a (π (Fin.last d))).val then
      let a' : Fin (d + 1) → Fin M := fun j =>
        if j = π (Fin.last d) then ⟨(a j).val - 1, by have := (a j).isLt; omega⟩ else a j
      let π' : Equiv.Perm (Fin (d + 1)) := (finRotate (d + 1)).symm.trans π
      if hv : ValidKuhn (d + 1) M a' π' then
        (⟨(a', π'), hv⟩, 0)
      else sk
    else sk
  else
    have hlt_k : k.val < d + 1 := by omega
    let sw : Equiv.Perm (Fin (d + 1)) :=
      Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, hlt_k⟩
    let π' : Equiv.Perm (Fin (d + 1)) := sw.trans π
    if hv : ValidKuhn (d + 1) M a π' then
      (⟨(a, π'), hv⟩, k)
    else sk

private lemma finRotate_symm_val {n : ℕ} (x : Fin (n + 1)) :
    ((finRotate (n + 1)).symm x).val = if x.val = 0 then n else x.val - 1 := by
  by_cases hx : x.val = 0
  · have hx0 : x = 0 := Fin.ext hx
    subst hx0
    simp only [Fin.val_zero, ↓reduceIte]
    have : finRotate (n + 1) (Fin.last n) = 0 := by simp [finRotate_last]
    have := (Equiv.symm_apply_eq (finRotate (n + 1))).mpr this.symm
    rw [this, Fin.val_last]
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero hx
    let y : Fin (n + 1) := ⟨x.val - 1, by omega⟩
    have hy : finRotate (n + 1) y = x := by
      have hylt : y.val < n := by change x.val - 1 < n; omega
      have h1 : finRotate (n + 1) y = ⟨y.val + 1, by omega⟩ := finRotate_of_lt hylt
      rw [h1]
      ext
      simp [y]
      omega
    have := (Equiv.symm_apply_eq (finRotate (n + 1))).mpr hy.symm
    rw [this]
    simp [y, hx]

private lemma finRotate_val {n : ℕ} (x : Fin (n + 1)) :
    (finRotate (n + 1) x).val = if x.val = n then 0 else x.val + 1 := by
  by_cases hx : x.val = n
  · have hxl : x = Fin.last n := Fin.ext hx
    subst hxl
    simp [finRotate_last]
  · have hlt : x.val < n := by have := x.isLt; omega
    have h1 : finRotate (n + 1) x = ⟨x.val + 1, by omega⟩ := finRotate_of_lt hlt
    rw [h1]
    simp [hx]

private lemma flipInterior_props {d M : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hsp : IsSperner (M := M) col)
    {sk : KuhnSimplex (d + 1) M × Fin (d + 2)}
    (hdoor : IsDoor col sk) (hnb : ¬ IsBoundaryDoor sk) :
    IsDoor col (flipInterior sk) ∧
    ¬ IsBoundaryDoor (flipInterior sk) ∧
    flipInterior (flipInterior sk) = sk ∧
    flipInterior sk ≠ sk := by
  rcases sk with ⟨s, k⟩
  rcases s with ⟨⟨a, π⟩, hs⟩
  dsimp only at hs
  obtain ⟨hcase0, hcaselast, hcasemid⟩ := door_boundary_zero_pi0 hsp hdoor
  by_cases hk0 : k.val = 0
  · have hkeq : k = 0 := Fin.ext hk0
    subst hkeq
    have hlt_a : (a (π 0)).val + 1 < M := by
      by_contra hge
      have heqM : (a (π 0)).val + 1 = M := by have := (a (π 0)).isLt; omega
      have hpi0 : π 0 = Fin.last d := hcase0 rfl heqM
      exact hnb ⟨rfl, hpi0, by rwa [← hpi0]⟩
    let a' : Fin (d + 1) → Fin M := fun j =>
      if hj : j = π 0 then ⟨(a j).val + 1, by rw [hj]; exact hlt_a⟩ else a j
    let π' : Equiv.Perm (Fin (d + 1)) := (finRotate (d + 1)).trans π
    have hπ'_symm : ∀ j, (π'.symm j).val =
        if j = π 0 then d else (π.symm j).val - 1 := by
      intro j
      change ((finRotate (d + 1)).symm (π.symm j)).val = _
      rw [finRotate_symm_val]
      by_cases hj : j = π 0
      · subst hj; simp
      · have hne0 : (π.symm j).val ≠ 0 := by
          intro h0
          apply hj
          have : π.symm j = 0 := Fin.ext h0
          rw [← this, Equiv.apply_symm_apply]
        simp [hj, hne0]
    have hv' : ValidKuhn (d + 1) M a' π' := by
      intro i j hij
      obtain ⟨hle, hord⟩ := hs i j hij
      have hni : (a i).val = (a j).val → i ≠ π 0 := by
        intro heq hi0
        have := hord heq
        rw [hi0, Equiv.symm_apply_apply, Fin.val_zero] at this
        omega
      dsimp only [a']
      by_cases hi : i = π 0
      · have hj : j ≠ π 0 := fun h => by rw [hi, h] at hij; exact lt_irrefl _ hij
        have hlt_ij : (a i).val < (a j).val := lt_of_le_of_ne hle fun heq => hni heq hi
        rw [hi] at hlt_ij
        simp only [hi, hj, ↓reduceDIte]
        refine ⟨by omega, fun _ => ?_⟩
        rw [hπ'_symm j, hπ'_symm (π 0)]
        simp only [hj, ↓reduceIte]
        have := (π.symm j).isLt
        have hne0 : (π.symm j).val ≠ 0 := by
          intro h0
          have h0' : π.symm j = 0 := Fin.ext h0
          exact hj (by rw [← h0', Equiv.apply_symm_apply])
        omega
      · by_cases hj : j = π 0
        · rw [hj] at hle
          simp only [hi, hj, ↓reduceDIte]
          refine ⟨by omega, fun heq => by omega⟩
        · simp only [hi, hj, ↓reduceDIte]
          refine ⟨hle, fun heq => ?_⟩
          have hlt' := hord heq
          rw [hπ'_symm j, hπ'_symm i]
          simp only [hi, hj, ↓reduceIte]
          have hne_i : (π.symm i).val ≠ 0 := fun h0 => by
            have h0' : π.symm i = 0 := Fin.ext h0
            exact hi (by rw [← h0', Equiv.apply_symm_apply])
          have hne_j : (π.symm j).val ≠ 0 := fun h0 => by
            have h0' : π.symm j = 0 := Fin.ext h0
            exact hj (by rw [← h0', Equiv.apply_symm_apply])
          omega
    have hflip : flipInterior ((⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M), (0 : Fin (d + 2))) =
        ((⟨(a', π'), hv'⟩ : KuhnSimplex (d + 1) M), Fin.last (d + 1)) := by
      unfold flipInterior
      simp only [Fin.val_zero, ↓reduceDIte, hlt_a]
      rw [dif_pos hv']
    rw [hflip]
    have hverts : ∀ m : Fin (d + 1),
        kuhnVert (⟨(a', π'), hv'⟩ : KuhnSimplex (d + 1) M) m.castSucc =
        kuhnVert (⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M) m.succ := by
      intro m
      ext j
      unfold kuhnVert
      dsimp only [a']
      rw [hπ'_symm j]
      by_cases hj : j = π 0
      · subst hj
        simp only [↓reduceDIte, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
        have hm : m.val < d + 1 := m.isLt
        split_ifs <;> omega
      · simp only [hj, ↓reduceDIte, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
        have hne0 : (π.symm j).val ≠ 0 := fun h0 => by
          have h0' : π.symm j = 0 := Fin.ext h0
          exact hj (by rw [← h0', Equiv.apply_symm_apply])
        split_ifs <;> omega
    have hdoor' : IsDoor col (⟨(a', π'), hv'⟩, Fin.last (d + 1)) := by
      intro c
      obtain ⟨m, hmne, hmc⟩ := hdoor c
      have hmpos : 0 < m.val := Fin.pos_of_ne_zero hmne
      let m' : Fin (d + 1) := ⟨m.val - 1, by omega⟩
      have hm_eq : m'.succ = m := by ext; simp [m']; omega
      refine ⟨m'.castSucc, Fin.castSucc_ne_last m', ?_⟩
      rw [hverts m', hm_eq]
      exact hmc
    have hnb' : ¬ IsBoundaryDoor (⟨(a', π'), hv'⟩, Fin.last (d + 1)) := by
      intro h; have := congrArg Fin.val h.1; simp at this
    have hne' : ((⟨(a', π'), hv'⟩ : KuhnSimplex (d + 1) M), Fin.last (d + 1)) ≠
        ((⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M), (0 : Fin (d + 2))) := by
      intro h; have := congrArg Fin.val (congrArg Prod.snd h); simp at this
    have hinv' : flipInterior (⟨(a', π'), hv'⟩, Fin.last (d + 1)) =
        (⟨(a, π), hs⟩, (0 : Fin (d + 2))) := by
      unfold flipInterior
      have hne0 : (Fin.last (d + 1)).val ≠ 0 := by simp
      have heqd : (Fin.last (d + 1)).val = d + 1 := by simp
      have hpi'_last : π' (Fin.last d) = π 0 := by
        change π (finRotate (d + 1) (Fin.last d)) = π 0
        rw [finRotate_last]
      have hpos' : 0 < (a' (π' (Fin.last d))).val := by
        rw [hpi'_last]; simp [a']
      have ha_back : (fun j => if j = π' (Fin.last d) then
          ⟨(a' j).val - 1, by have := (a' j).isLt; omega⟩ else a' j) = a := by
        ext j
        rw [hpi'_last]
        by_cases hj : j = π 0
        · subst hj; simp [a']
        · simp [a', hj]
      have hpi_back : (finRotate (d + 1)).symm.trans π' = π := by
        apply Equiv.ext
        intro j
        simp [π']
      simp only [hne0, heqd, hpos', ↓reduceDIte]
      have hvalid_back : ValidKuhn (d + 1) M
          (fun j => if j = π' (Fin.last d) then
            ⟨(a' j).val - 1, by have := (a' j).isLt; omega⟩ else a' j)
          ((finRotate (d + 1)).symm.trans π') := by
        rw [ha_back, hpi_back]; exact hs
      rw [dif_pos hvalid_back]
      refine Prod.ext (Subtype.ext (Prod.ext ha_back hpi_back)) rfl
    exact ⟨hdoor', hnb', hinv', hne'⟩
  · by_cases hkd : k.val = d + 1
    · have hkeq : k = Fin.last (d + 1) := Fin.ext hkd
      subst hkeq
      have hpos_a : 0 < (a (π (Fin.last d))).val := hcaselast rfl
      let a' : Fin (d + 1) → Fin M := fun j =>
        if j = π (Fin.last d) then ⟨(a j).val - 1, by have := (a j).isLt; omega⟩ else a j
      let π' : Equiv.Perm (Fin (d + 1)) := (finRotate (d + 1)).symm.trans π
      have hπ'_symm : ∀ j, (π'.symm j).val =
          if j = π (Fin.last d) then 0 else (π.symm j).val + 1 := by
        intro j
        change (finRotate (d + 1) (π.symm j)).val = _
        rw [finRotate_val]
        by_cases hj : j = π (Fin.last d)
        · subst hj; simp
        · have hne_d : (π.symm j).val ≠ d := by
            intro hd
            apply hj
            have : π.symm j = Fin.last d := Fin.ext hd
            rw [← this, Equiv.apply_symm_apply]
          simp [hj, hne_d]
      have hv' : ValidKuhn (d + 1) M a' π' := by
        intro i j hij
        obtain ⟨hle, hord⟩ := hs i j hij
        have hnj : (a i).val = (a j).val → j ≠ π (Fin.last d) := by
          intro heq hj_last
          have := hord heq
          rw [hj_last, Equiv.symm_apply_apply, Fin.val_last] at this
          have := (π.symm i).isLt
          omega
        dsimp only [a']
        by_cases hj : j = π (Fin.last d)
        · have hi : i ≠ π (Fin.last d) := fun h => by rw [h, hj] at hij; exact lt_irrefl _ hij
          have hlt_ij : (a i).val < (a j).val := lt_of_le_of_ne hle fun heq => hnj heq hj
          rw [hj] at hlt_ij
          simp only [hi, hj, ↓reduceIte]
          refine ⟨by omega, fun _ => ?_⟩
          rw [hπ'_symm (π (Fin.last d)), hπ'_symm i]
          simp only [hi, ↓reduceIte]
          omega
        · by_cases hi : i = π (Fin.last d)
          · rw [hi] at hle
            simp only [hi, hj, ↓reduceIte]
            refine ⟨by omega, fun heq => by omega⟩
          · simp only [hi, hj, ↓reduceIte]
            refine ⟨hle, fun heq => ?_⟩
            have hlt' := hord heq
            rw [hπ'_symm j, hπ'_symm i]
            simp only [hi, hj, ↓reduceIte]
            omega
      have hflip : flipInterior (⟨(a, π), hs⟩, Fin.last (d + 1)) = (⟨(a', π'), hv'⟩, 0) := by
        unfold flipInterior
        have heqd : (Fin.last (d + 1)).val = d + 1 := by simp
        simp only [heqd, Nat.succ_ne_zero, hpos_a, ↓reduceDIte]
        rw [dif_pos hv']
      rw [hflip]
      have hverts : ∀ m : Fin (d + 1),
          kuhnVert (⟨(a', π'), hv'⟩ : KuhnSimplex (d + 1) M) m.succ =
          kuhnVert (⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M) m.castSucc := by
        intro m
        ext j
        unfold kuhnVert
        dsimp only [a']
        rw [hπ'_symm j]
        by_cases hj : j = π (Fin.last d)
        · subst hj
          simp only [↓reduceIte, Equiv.symm_apply_apply, Fin.val_last, Fin.val_succ,
            Fin.val_castSucc]
          have hm : m.val < d + 1 := m.isLt
          split_ifs <;> omega
        · simp only [hj, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
      have hdoor' : IsDoor col (⟨(a', π'), hv'⟩, 0) := by
        intro c
        obtain ⟨m, hmne, hmc⟩ := hdoor c
        have hmlt : m.val < d + 1 := by
          have := m.isLt
          have : m.val ≠ d + 1 := fun hv => hmne (Fin.ext hv)
          omega
        let m' : Fin (d + 1) := ⟨m.val, hmlt⟩
        refine ⟨m'.succ, Fin.succ_ne_zero m', ?_⟩
        rw [hverts m']
        exact hmc
      have hpi'_0 : π' 0 = π (Fin.last d) := by
        change π ((finRotate (d + 1)).symm 0) = π (Fin.last d)
        rw [show (finRotate (d + 1)).symm 0 = Fin.last d from
          (Equiv.symm_apply_eq (finRotate (d + 1))).mpr finRotate_last.symm]
      have hlt_a' : (a' (π' 0)).val + 1 < M := by
        rw [hpi'_0]
        simp only [a', ↓reduceIte]
        have := (a (π (Fin.last d))).isLt
        omega
      have hnb' : ¬ IsBoundaryDoor (⟨(a', π'), hv'⟩, 0) := by
        intro ⟨_, hpi_last, hM_last⟩
        dsimp only at hpi_last hM_last
        have hlt_last : (a' (Fin.last d)).val + 1 < M := by rwa [← hpi_last]
        omega
      have hne' : ((⟨(a', π'), hv'⟩ : KuhnSimplex (d + 1) M), (0 : Fin (d + 2))) ≠
          ((⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M), Fin.last (d + 1)) := by
        intro h
        have := congrArg Fin.val (congrArg Prod.snd h).symm
        simp at this
      have hinv' : flipInterior (⟨(a', π'), hv'⟩, 0) = (⟨(a, π), hs⟩, Fin.last (d + 1)) := by
        unfold flipInterior
        have ha_back : (fun j => if hj : j = π' 0 then
            ⟨(a' j).val + 1, by rw [hj]; exact hlt_a'⟩ else a' j) = a := by
          ext j
          by_cases hj : j = π' 0
          · simp only [hj, ↓reduceDIte]
            rw [hpi'_0]
            simp only [a', ↓reduceIte]
            omega
          · simp only [hj, ↓reduceDIte]
            have hj' : j ≠ π (Fin.last d) := by rwa [← hpi'_0]
            simp [a', hj']
        have hpi_back : (finRotate (d + 1)).trans π' = π := by
          apply Equiv.ext
          intro j
          simp [π']
        simp only [Fin.val_zero, hlt_a', ↓reduceDIte]
        have hvalid_back : ValidKuhn (d + 1) M
            (fun j => if hj : j = π' 0 then
              ⟨(a' j).val + 1, by rw [hj]; exact hlt_a'⟩ else a' j)
            ((finRotate (d + 1)).trans π') := by
          rw [ha_back, hpi_back]; exact hs
        rw [dif_pos hvalid_back]
        refine Prod.ext (Subtype.ext (Prod.ext ha_back hpi_back)) rfl
      exact ⟨hdoor', hnb', hinv', hne'⟩
    · have h1 : 0 < k.val := Nat.pos_of_ne_zero hk0
      have h2 : k.val < d + 1 := by have := k.isLt; omega
      let idx1 : Fin (d + 1) := ⟨k.val - 1, by omega⟩
      let idx2 : Fin (d + 1) := ⟨k.val, h2⟩
      let sw : Equiv.Perm (Fin (d + 1)) := Equiv.swap idx1 idx2
      let π' : Equiv.Perm (Fin (d + 1)) := sw.trans π
      have hsw_ne : idx1 ≠ idx2 := by
        intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this; omega
      have hπ'_symm : ∀ j, π'.symm j = sw (π.symm j) := by
        intro j
        change sw.symm (π.symm j) = sw (π.symm j)
        rw [Equiv.symm_swap]
      have hv' : ValidKuhn (d + 1) M a π' := by
        intro i j hij
        obtain ⟨hle, hord⟩ := hs i j hij
        refine ⟨hle, fun heq => ?_⟩
        have hlt := hord heq
        rw [hπ'_symm j, hπ'_symm i]
        by_cases hxj1 : π.symm j = idx1
        · by_cases hxi2 : π.symm i = idx2
          · exfalso
            have hj_eq : j = π idx1 := by rw [← hxj1, Equiv.apply_symm_apply]
            have hi_eq : i = π idx2 := by rw [← hxi2, Equiv.apply_symm_apply]
            exact hcasemid h1 h2 ⟨by rwa [← hi_eq, ← hj_eq], by rwa [← hi_eq, ← hj_eq]⟩
          · have hxi1 : π.symm i ≠ idx1 := by
              intro h; rw [h, hxj1] at hlt; exact lt_irrefl _ hlt
            rw [hxj1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxi1 hxi2]
            have hne_val : (π.symm i).val ≠ k.val := fun hv => hxi2 (Fin.ext hv)
            simp only [hxj1, idx1, idx2] at hlt ⊢
            omega
        · by_cases hxj2 : π.symm j = idx2
          · have hxi1 : π.symm i ≠ idx1 := by
              intro h; rw [h, hxj2] at hlt; simp [idx1, idx2] at hlt; omega
            have hxi2 : π.symm i ≠ idx2 := by
              intro h; rw [h, hxj2] at hlt; exact lt_irrefl _ hlt
            rw [hxj2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxi1 hxi2]
            simp only [hxj2, idx1, idx2] at hlt ⊢
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hxj1 hxj2]
            by_cases hxi1 : π.symm i = idx1
            · rw [hxi1, Equiv.swap_apply_left]
              simp only [hxi1, idx1, idx2] at hlt ⊢
              omega
            · by_cases hxi2 : π.symm i = idx2
              · rw [hxi2, Equiv.swap_apply_right]
                have hne_val : (π.symm j).val ≠ k.val - 1 := fun hv => hxj1 (Fin.ext hv)
                simp only [hxi2, idx1, idx2] at hlt ⊢
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne hxi1 hxi2]
                exact hlt
      have hflip : flipInterior (⟨(a, π), hs⟩, k) = (⟨(a, π'), hv'⟩, k) := by
        unfold flipInterior
        simp only [hk0, hkd, ↓reduceDIte]
        rw [dif_pos hv']
      rw [hflip]
      have hverts : ∀ m : Fin (d + 2), m ≠ k →
          kuhnVert (⟨(a, π'), hv'⟩ : KuhnSimplex (d + 1) M) m =
          kuhnVert (⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M) m := by
        intro m hmne
        have hm_val : m.val ≠ k.val := fun hv => hmne (Fin.ext hv)
        ext j
        unfold kuhnVert
        rw [hπ'_symm j]
        by_cases hj1 : π.symm j = idx1
        · rw [hj1, Equiv.swap_apply_left]
          simp only [idx1, idx2]
          split_ifs <;> omega
        · by_cases hj2 : π.symm j = idx2
          · rw [hj2, Equiv.swap_apply_right]
            simp only [idx1, idx2]
            split_ifs <;> omega
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hdoor' : IsDoor col (⟨(a, π'), hv'⟩, k) := by
        intro c
        obtain ⟨m, hmne, hmc⟩ := hdoor c
        refine ⟨m, hmne, ?_⟩
        rw [hverts m hmne]
        exact hmc
      have hnb' : ¬ IsBoundaryDoor (⟨(a, π'), hv'⟩, k) := by
        intro ⟨hkz, _, _⟩
        exact hk0 (congrArg Fin.val hkz)
      have hne' : ((⟨(a, π'), hv'⟩ : KuhnSimplex (d + 1) M), k) ≠
          ((⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M), k) := by
        intro h
        have hpi : π' = π := congrArg (fun p => p.1.val.2) h
        have h1' : π' idx1 = π idx1 := congrFun (congrArg DFunLike.coe hpi) idx1
        have h2' : π' idx1 = π idx2 := by change π (sw idx1) = π idx2; rw [Equiv.swap_apply_left]
        exact hsw_ne (π.injective (h2'.symm.trans h1').symm)
      have hinv' : flipInterior (⟨(a, π'), hv'⟩, k) = (⟨(a, π), hs⟩, k) := by
        unfold flipInterior
        have hpi_back : sw.trans π' = π := by
          apply Equiv.ext
          intro j
          simp [π', sw]
        simp only [hk0, hkd, ↓reduceDIte]
        have hvalid_back : ValidKuhn (d + 1) M a (sw.trans π') := by
          rw [hpi_back]; exact hs
        rw [dif_pos hvalid_back]
        refine Prod.ext (Subtype.ext (Prod.ext rfl hpi_back)) rfl
      exact ⟨hdoor', hnb', hinv', hne'⟩

private def permLift {d : ℕ} (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases (Fin.last d) (fun i => (π i).castSucc)
  invFun := Fin.lastCases 0 (fun j => (π.symm j).succ)
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv y := by
    refine Fin.lastCases ?_ ?_ y
    · simp
    · intro j; simp

private def permDrop {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (h0 : π 0 = Fin.last d) :
    Equiv.Perm (Fin d) where
  toFun i := ⟨(π i.succ).val, by
    have hlt := (π i.succ).isLt
    have hne : π i.succ ≠ Fin.last d := by
      rw [← h0]; intro h; exact Fin.succ_ne_zero i (π.injective h)
    have hval : (π i.succ).val ≠ d := fun hv => hne (Fin.ext hv)
    omega⟩
  invFun j := ⟨(π.symm j.castSucc).val - 1, by
    have hlt := (π.symm j.castSucc).isLt
    have hne0 : π.symm j.castSucc ≠ 0 := by
      intro h
      have := congrArg π h
      rw [Equiv.apply_symm_apply, h0] at this
      exact Fin.castSucc_ne_last j this
    have hpos : 0 < (π.symm j.castSucc).val := Fin.pos_of_ne_zero hne0
    omega⟩
  left_inv i := by
    ext
    have hne : π i.succ ≠ Fin.last d := by
      rw [← h0]; intro h; exact Fin.succ_ne_zero i (π.injective h)
    have hcast : (⟨(π i.succ).val, by
        have := (π i.succ).isLt
        have : (π i.succ).val ≠ d := fun hv => hne (Fin.ext hv)
        omega⟩ : Fin d).castSucc = π i.succ := by ext; rfl
    simp [hcast]
  right_inv j := by
    ext
    have hne0 : π.symm j.castSucc ≠ 0 := by
      intro h
      have := congrArg π h
      rw [Equiv.apply_symm_apply, h0] at this
      exact Fin.castSucc_ne_last j this
    have hpos : 0 < (π.symm j.castSucc).val := Fin.pos_of_ne_zero hne0
    have hsucc : (⟨(π.symm j.castSucc).val - 1, by
        have := (π.symm j.castSucc).isLt; omega⟩ : Fin d).succ = π.symm j.castSucc := by
      ext; simp; omega
    simp [hsucc]

private lemma sperner_kuhn_odd :
    ∀ (d M : ℕ), 0 < M →
      ∀ (col : (Fin d → ℕ) → Fin (d + 1)), IsSperner (M := M) col →
        Odd (Finset.univ.filter (IsPanchromatic (M := M) col)).card
  | 0, M, _, col, _ => by
    let s0 : KuhnSimplex 0 M :=
      ⟨(Fin.elim0, Equiv.refl _), fun i => Fin.elim0 i⟩
    have hfilt : Finset.univ.filter (IsPanchromatic (M := M) col) = {s0} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        refine Subtype.ext (Prod.ext ?_ ?_)
        · ext i; exact Fin.elim0 i
        · ext i; exact Fin.elim0 i
      · rintro rfl c
        exact ⟨0, Fin.ext (by omega)⟩
    rw [hfilt, Finset.card_singleton]
    exact odd_one
  | d + 1, M, hM, col, hsp => by
    rw [odd_pan_iff_odd_doors]
    let doors := Finset.univ.filter (IsDoor (M := M) col)
    let bdoors := doors.filter IsBoundaryDoor
    let idoors := doors.filter (fun sk => ¬ IsBoundaryDoor sk)
    have hpart : doors.card = bdoors.card + idoors.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext x
      simp only [bdoors, idoors, Finset.mem_union, Finset.mem_filter]
      tauto
    have heven_i : Even idoors.card := by
      refine even_card_of_fpf_involution idoors flipInterior ?_ ?_ ?_
      · intro sk hsk
        have hd : IsDoor col sk := (Finset.mem_filter.mp (Finset.mem_filter.mp hsk).1).2
        have hnb : ¬ IsBoundaryDoor sk := (Finset.mem_filter.mp hsk).2
        have hp := flipInterior_props hsp hd hnb
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, hp.2.1⟩
      · intro sk hsk
        have hd : IsDoor col sk := (Finset.mem_filter.mp (Finset.mem_filter.mp hsk).1).2
        have hnb : ¬ IsBoundaryDoor sk := (Finset.mem_filter.mp hsk).2
        exact (flipInterior_props hsp hd hnb).2.2.1
      · intro sk hsk
        have hd : IsDoor col sk := (Finset.mem_filter.mp (Finset.mem_filter.mp hsk).1).2
        have hnb : ¬ IsBoundaryDoor sk := (Finset.mem_filter.mp hsk).2
        exact (flipInterior_props hsp hd hnb).2.2.2
    let col' : (Fin d → ℕ) → Fin (d + 1) := fun v =>
      if h : (col (Fin.snoc v M)).val < d + 1 then ⟨(col (Fin.snoc v M)).val, h⟩ else 0
    have hsnoc_valid : ∀ v : Fin d → ℕ, (∀ i j, i ≤ j → v i ≤ v j) → (∀ i, v i ≤ M) →
        (∀ i j : Fin (d + 1), i ≤ j →
          Fin.snoc (α := fun _ => ℕ) v M i ≤ Fin.snoc (α := fun _ => ℕ) v M j) ∧
        (∀ i : Fin (d + 1), Fin.snoc (α := fun _ => ℕ) v M i ≤ M) := by
      intro v hmono hle
      refine ⟨?_, ?_⟩
      · intro i j
        refine Fin.lastCases (fun hij => ?_)
          (fun i' => Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j) i
        · have hj : j = Fin.last d := le_antisymm (Fin.le_last j) hij
          subst hj; exact le_rfl
        · simp [hle i']
        · simp only [Fin.snoc_castSucc]
          exact hmono i' j' (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases (by simp) (fun i' => by simp [hle i']) i
    have hcol'_cast : ∀ v : Fin d → ℕ, (∀ i j, i ≤ j → v i ≤ v j) → (∀ i, v i ≤ M) →
        (col' v).castSucc = col (Fin.snoc v M) := by
      intro v hmono hle
      obtain ⟨hmono_s, hle_s⟩ := hsnoc_valid v hmono hle
      have hpos := hsp (Fin.snoc v M) hmono_s hle_s
      have hne_last : col (Fin.snoc v M) ≠ Fin.last (d + 1) := by
        intro heq
        rw [heq] at hpos
        simp [baryCoord] at hpos
        have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
        rw [hlast, Fin.snoc_last] at hpos
        exact lt_irrefl M hpos
      have hlt : (col (Fin.snoc v M)).val < d + 1 := by
        have := (col (Fin.snoc v M)).isLt
        have : (col (Fin.snoc v M)).val ≠ d + 1 := fun hv => hne_last (Fin.ext hv)
        omega
      ext
      dsimp only [col']
      rw [dif_pos hlt]
      rfl
    have hsp' : IsSperner (M := M) col' := by
      intro v hmono hle
      obtain ⟨hmono_s, hle_s⟩ := hsnoc_valid v hmono hle
      rw [← baryCoord_snoc d M M v (col' v), hcol'_cast v hmono hle]
      exact hsp (Fin.snoc v M) hmono_s hle_s
    have hodd_sub := sperner_kuhn_odd d M hM col' hsp'
    let liftSimplex : KuhnSimplex d M → KuhnSimplex (d + 1) M := fun s₀ =>
      let a₁ : Fin (d + 1) → Fin M := Fin.snoc s₀.val.1 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      let π₁ : Equiv.Perm (Fin (d + 1)) := permLift s₀.val.2
      have hv₁ : ValidKuhn (d + 1) M a₁ π₁ := by
        intro i j
        refine Fin.lastCases (fun hij => False.elim (not_lt_of_ge (Fin.le_last j) hij))
          (fun i' => Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j) i
        · simp only [a₁, Fin.snoc_castSucc, Fin.snoc_last]
          have hlt_a := (s₀.val.1 i').isLt
          refine ⟨by omega, fun _ => ?_⟩
          change (permLift s₀.val.2 |>.symm (Fin.last d)).val <
            (permLift s₀.val.2 |>.symm i'.castSucc).val
          simp [permLift]
        · simp only [a₁, Fin.snoc_castSucc]
          obtain ⟨hle, hord⟩ := s₀.property i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
          refine ⟨hle, fun heq => ?_⟩
          change (permLift s₀.val.2 |>.symm j'.castSucc).val <
            (permLift s₀.val.2 |>.symm i'.castSucc).val
          simp only [permLift, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.val_succ]
          exact Nat.succ_lt_succ (hord heq)
      ⟨(a₁, π₁), hv₁⟩
    have hcard_eq : (Finset.univ.filter (IsPanchromatic (M := M) col')).card = bdoors.card := by
      refine Finset.card_bij
        (fun s₀ _ => (liftSimplex s₀, (0 : Fin (d + 2))))
        ?_ ?_ ?_
      · intro s₀ hs₀
        have hpan₀ : IsPanchromatic col' s₀ := (Finset.mem_filter.mp hs₀).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro c
          obtain ⟨m, hm⟩ := hpan₀ c
          refine ⟨m.succ, Fin.succ_ne_zero m, ?_⟩
          have hv_eq : kuhnVert (liftSimplex s₀) m.succ = Fin.snoc (kuhnVert s₀ m) M := by
            ext j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · unfold kuhnVert
              simp only [liftSimplex, Fin.snoc_last, permLift, Equiv.coe_fn_symm_mk,
                Fin.lastCases_last, Fin.val_zero, Fin.val_succ]
              have : 0 < m.val + 1 := Nat.succ_pos m.val
              simp only [this, ↓reduceIte]
              omega
            · unfold kuhnVert
              simp only [liftSimplex, Fin.snoc_castSucc, permLift, Equiv.coe_fn_symm_mk,
                Fin.lastCases_castSucc, Fin.val_succ]
              simp [Nat.succ_lt_succ_iff]
          rw [hv_eq, ← hcol'_cast (kuhnVert s₀ m) (kuhnVert_mono s₀ m) (kuhnVert_le s₀ m), hm]
        · refine ⟨rfl, ?_, ?_⟩
          · simp [liftSimplex, permLift]
          · simp [liftSimplex]; omega
      · intro s₁ _ s₂ _ heq
        have ha : ∀ i : Fin d, s₁.val.1 i = s₂.val.1 i := by
          intro i
          have h := congrFun (congrArg (fun p => p.1.val.1) heq) i.castSucc
          simpa [liftSimplex] using h
        have hπ : ∀ i : Fin d, s₁.val.2 i = s₂.val.2 i := by
          intro i
          have h := congrFun (congrArg (fun p => p.1.val.2) heq) i.succ
          have h' : (s₁.val.2 i).castSucc = (s₂.val.2 i).castSucc := by
            simpa [liftSimplex, permLift] using h
          exact Fin.castSucc_injective d h'
        exact Subtype.ext (Prod.ext (funext ha) (Equiv.ext hπ))
      · intro sk hsk
        rcases sk with ⟨⟨⟨a, π⟩, hs⟩, k⟩
        have hdoor : IsDoor col (⟨(a, π), hs⟩, k) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hsk).1).2
        obtain ⟨hk0, hpi0, ha_last⟩ := (Finset.mem_filter.mp hsk).2
        dsimp only at hk0 hpi0 ha_last
        subst hk0
        let a₀ : Fin d → Fin M := fun i => a i.castSucc
        let π₀ : Equiv.Perm (Fin d) := permDrop π hpi0
        have hπ₀_symm : ∀ j : Fin d, (π₀.symm j).val + 1 = (π.symm j.castSucc).val := by
          intro j
          have hne0 : π.symm j.castSucc ≠ 0 := by
            intro h
            have := congrArg π h
            rw [Equiv.apply_symm_apply, hpi0] at this
            exact Fin.castSucc_ne_last j this
          have hpos : 0 < (π.symm j.castSucc).val := Fin.pos_of_ne_zero hne0
          simp only [π₀, permDrop, Equiv.coe_fn_symm_mk]
          omega
        have hv₀ : ValidKuhn d M a₀ π₀ := by
          intro i j hij
          obtain ⟨hle, hord⟩ := hs i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
          refine ⟨hle, fun heq => ?_⟩
          have hlt := hord heq
          dsimp only at hlt
          have hi := hπ₀_symm i
          have hj := hπ₀_symm j
          omega
        let s₀ : KuhnSimplex d M := ⟨(a₀, π₀), hv₀⟩
        have ha_eq : Fin.snoc a₀ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = a := by
          ext j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp; omega
          · simp [a₀]
        have hπ_eq : permLift π₀ = π := by
          ext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp [permLift, hpi0]
          · simp [permLift, π₀, permDrop]
        have hpan₀ : IsPanchromatic col' s₀ := by
          intro c
          obtain ⟨m, hmne, hmc⟩ := hdoor c
          have hmpos : 0 < m.val := Fin.pos_of_ne_zero hmne
          let m' : Fin (d + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
          have hm_eq : m'.succ = m := by ext; simp [m']; omega
          refine ⟨m', ?_⟩
          have hv_eq : kuhnVert (⟨(a, π), hs⟩ : KuhnSimplex (d + 1) M) m =
              Fin.snoc (kuhnVert s₀ m') M := by
            rw [← hm_eq]
            ext j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · unfold kuhnVert
              have hsymm_last : π.symm (Fin.last d) = 0 := by
                rw [← hpi0]; exact Equiv.symm_apply_apply _ _
              rw [hsymm_last]
              simp only [Fin.snoc_last, Fin.val_zero, Fin.val_succ]
              have : 0 < m'.val + 1 := Nat.succ_pos _
              simp only [this, ↓reduceIte]
              omega
            · unfold kuhnVert
              simp only [Fin.snoc_castSucc, Fin.val_succ, s₀, a₀]
              have hj := hπ₀_symm j'
              split_ifs <;> omega
          rw [hv_eq] at hmc
          have hcast := hcol'_cast (kuhnVert s₀ m') (kuhnVert_mono s₀ m') (kuhnVert_le s₀ m')
          exact Fin.castSucc_injective (d + 1) (hcast.trans hmc)
        refine ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpan₀⟩, ?_⟩
        refine Prod.ext (Subtype.ext (Prod.ext ha_eq hπ_eq)) rfl
    rw [hpart, ← hcard_eq]
    exact hodd_sub.add_even heven_i

private lemma sperner_kuhn {d M : ℕ} (hM : 0 < M)
    (col : (Fin d → ℕ) → Fin (d + 1)) (hsp : IsSperner (M := M) col) :
    ∃ s : KuhnSimplex d M, IsPanchromatic col s := by
  have hodd := sperner_kuhn_odd d M hM col hsp
  have hpos : 0 < (Finset.univ.filter (IsPanchromatic (M := M) col)).card := by
    rcases hodd with ⟨k, hk⟩
    omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

/-! ### Part 3: Continuous Sperner root theorem under gap coercivity -/

private lemma baryCoord_kuhnVert_dist {d M : ℕ} (s : KuhnSimplex d M)
    (k₁ k₂ : Fin (d + 1)) (c : Fin (d + 1)) :
    |(baryCoord d M (kuhnVert s k₁) c : ℝ) - (baryCoord d M (kuhnVert s k₂) c : ℝ)| ≤ 2 := by
  cases d with
  | zero =>
    simp [baryCoord]
  | succ d' =>
    have hdiff : ∀ j : Fin (d' + 1),
        |(kuhnVert s k₁ j : ℝ) - (kuhnVert s k₂ j : ℝ)| ≤ 1 := by
      intro j
      unfold kuhnVert
      push_cast
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    unfold baryCoord
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceDIte]
      have := hdiff ⟨0, Nat.zero_lt_succ d'⟩
      linarith
    · by_cases hcd : c.val < d' + 1
      · simp only [hc0, hcd, ↓reduceDIte]
        let j₁ : Fin (d' + 1) := ⟨c.val, hcd⟩
        let j₂ : Fin (d' + 1) := ⟨c.val - 1, by omega⟩
        have hjle : j₂ ≤ j₁ := by change c.val - 1 ≤ c.val; omega
        have hm₁ := kuhnVert_mono s k₁ j₂ j₁ hjle
        have hm₂ := kuhnVert_mono s k₂ j₂ j₁ hjle
        rw [Nat.cast_sub hm₁, Nat.cast_sub hm₂]
        have hd1 := hdiff j₁
        have hd2 := hdiff j₂
        rw [abs_le] at hd1 hd2 ⊢
        constructor <;> linarith
      · simp only [hc0, hcd, ↓reduceDIte]
        have hl₁ := kuhnVert_le s k₁ ⟨d', Nat.lt_succ_self d'⟩
        have hl₂ := kuhnVert_le s k₂ ⟨d', Nat.lt_succ_self d'⟩
        rw [Nat.cast_sub hl₁, Nat.cast_sub hl₂]
        have hd := hdiff ⟨d', Nat.lt_succ_self d'⟩
        rw [abs_le] at hd ⊢
        constructor <;> linarith

private lemma exists_zero_of_gap_coercive {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (hcont : Continuous G)
    (R : ℝ) (hR : 0 < R)
    (hpos : ∀ u : Fin d → ℝ, (∃ i, R < u i) → ∃ i, 0 < u i ∧ 0 < G u i)
    (hneg : ∀ u : Fin d → ℝ, (∃ i, u i < -R) → ∃ i, u i < 0 ∧ G u i < 0) :
    ∃ u : Fin d → ℝ, G u = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let L : ℝ := 4 * ((d : ℝ) + 1) ^ 2 * R
  have hL : 0 < L := by positivity
  let uOf : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun lam i => L * (lam i.succ - lam 0)
  have huOf_cont : Continuous uOf :=
    continuous_pi fun i =>
      continuous_const.mul ((continuous_apply i.succ).sub (continuous_apply 0))
  let lamOf : ℕ → (Fin d → ℕ) → (Fin (d + 1) → ℝ) := fun M v c =>
    (baryCoord d M v c : ℝ) / (M : ℝ)
  let col : ℕ → (Fin d → ℕ) → Fin (d + 1) := fun M v =>
    if h : ∃ i : Fin d, 0 < baryCoord d M v i.succ ∧ 0 < G (uOf (lamOf M v)) i then
      (Classical.choose h).succ
    else 0
  have hcol_sp : ∀ M : ℕ, 0 < M → IsSperner (M := M) (col M) := by
    intro M hM v hmono hle
    have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    unfold col
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · by_contra h0
      have hbc0 : baryCoord d M v 0 = 0 := by omega
      have hsum : ∑ c : Fin (d + 1), baryCoord d M v c = M := sum_baryCoord hmono hle
      rw [Fin.sum_univ_succ, hbc0, zero_add] at hsum
      have hex_big : ∃ i₀ : Fin d, (M : ℝ) / ((d : ℝ) + 1) < (baryCoord d M v i₀.succ : ℝ) := by
        by_contra hall
        push_neg at hall
        have hsum_r : (∑ i : Fin d, (baryCoord d M v i.succ : ℝ)) ≤
            ∑ _i : Fin d, (M : ℝ) / ((d : ℝ) + 1) :=
          Finset.sum_le_sum fun i _ => hall i
        have hsum_eq : (∑ i : Fin d, (baryCoord d M v i.succ : ℝ)) = (M : ℝ) := by
          exact_mod_cast hsum
        rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_r
        have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hlt : (d : ℝ) * ((M : ℝ) / ((d : ℝ) + 1)) < (M : ℝ) := by
          rw [mul_div_assoc', div_lt_iff₀ hd1]
          nlinarith
        linarith
      rcases hex_big with ⟨i₀, hi₀⟩
      have hlam0 : lamOf M v 0 = 0 := by simp [lamOf, hbc0]
      have hu_big : R < uOf (lamOf M v) i₀ := by
        have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hlam_big : 1 / ((d : ℝ) + 1) < lamOf M v i₀.succ := by
          dsimp only [lamOf]
          rw [div_lt_div_iff₀ hd1 hMr]
          have := (div_lt_iff₀ hd1).mp hi₀
          linarith
        dsimp only [uOf]
        rw [hlam0, sub_zero]
        have hL_ge : L * (1 / ((d : ℝ) + 1)) = 4 * ((d : ℝ) + 1) * R := by
          dsimp only [L]; field_simp
        nlinarith
      obtain ⟨j, hj_pos, hjG⟩ := hpos (uOf (lamOf M v)) ⟨i₀, hu_big⟩
      have hlam_j : 0 < lamOf M v j.succ := by
        dsimp only [uOf] at hj_pos
        rw [hlam0, sub_zero] at hj_pos
        nlinarith
      have hbc_j : 0 < baryCoord d M v j.succ := by
        dsimp only [lamOf] at hlam_j
        have hpos_r : (0 : ℝ) < (baryCoord d M v j.succ : ℝ) := by
          by_contra hle0
          push_neg at hle0
          have : (baryCoord d M v j.succ : ℝ) / (M : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt hMr)
          linarith
        exact_mod_cast hpos_r
      exact h ⟨j, hbc_j, hjG⟩
  have hcol_succ : ∀ M v (i : Fin d), col M v = i.succ → 0 < G (uOf (lamOf M v)) i := by
    intro M v i hci
    unfold col at hci
    split_ifs at hci with h
    · have heq : Classical.choose h = i := Fin.succ_injective d hci
      rw [← heq]
      exact (Classical.choose_spec h).2
    · exact False.elim ((Fin.succ_ne_zero i) hci.symm)
  have hcol_zero : ∀ M v, col M v = 0 → ∀ i : Fin d,
      0 < baryCoord d M v i.succ → G (uOf (lamOf M v)) i ≤ 0 := by
    intro M v hc0 i hbc
    by_contra hgt
    push_neg at hgt
    unfold col at hc0
    have hex : ∃ j : Fin d, 0 < baryCoord d M v j.succ ∧ 0 < G (uOf (lamOf M v)) j := ⟨i, hbc, hgt⟩
    rw [dif_pos hex] at hc0
    exact Fin.succ_ne_zero _ hc0
  have hpan_seq : ∀ N : ℕ, ∃ s : KuhnSimplex d (N + 1), IsPanchromatic (col (N + 1)) s :=
    fun N => sperner_kuhn (Nat.succ_pos N) (col (N + 1)) (hcol_sp (N + 1) (Nat.succ_pos N))
  let sSeq : ℕ → Σ N : ℕ, KuhnSimplex d (N + 1) := fun N => ⟨N, Classical.choose (hpan_seq N)⟩
  have hsPan : ∀ N : ℕ, IsPanchromatic (col (N + 1)) (sSeq N).2 :=
    fun N => Classical.choose_spec (hpan_seq N)
  let kSeq : ℕ → Fin (d + 1) → Fin (d + 1) := fun N c => Classical.choose (hsPan N c)
  have hkCol : ∀ N c, col (N + 1) (kuhnVert (sSeq N).2 (kSeq N c)) = c :=
    fun N c => Classical.choose_spec (hsPan N c)
  let lamSeq : ℕ → Fin (d + 1) → (Fin (d + 1) → ℝ) := fun N c =>
    lamOf (N + 1) (kuhnVert (sSeq N).2 (kSeq N c))
  let box : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem_box : ∀ N, lamSeq N 0 ∈ box := by
    intro N c _
    dsimp only [lamSeq, lamOf]
    have hMpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hle_sum : baryCoord d (N + 1) (kuhnVert (sSeq N).2 (kSeq N 0)) c ≤ N + 1 := by
      have hsum := sum_baryCoord (kuhnVert_mono (sSeq N).2 (kSeq N 0))
        (kuhnVert_le (sSeq N).2 (kSeq N 0))
      calc baryCoord d (N + 1) (kuhnVert (sSeq N).2 (kSeq N 0)) c
          ≤ ∑ c' : Fin (d + 1), baryCoord d (N + 1) (kuhnVert (sSeq N).2 (kSeq N 0)) c' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        _ = N + 1 := hsum
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos), (div_le_one hMpos).mpr ?_⟩
    exact_mod_cast hle_sum
  obtain ⟨lamStar, hlamStar_mem, φ, hφ_mono, hlim0⟩ := hbox_compact.tendsto_subseq hmem_box
  have hlim_all : ∀ c : Fin (d + 1), Tendsto (fun n => lamSeq (φ n) c) atTop (𝓝 lamStar) := by
    intro c
    rw [tendsto_pi_nhds]
    intro j
    have hlim0j : Tendsto (fun n => lamSeq (φ n) 0 j) atTop (𝓝 (lamStar j)) :=
      (tendsto_pi_nhds.mp hlim0) j
    have hdiff_zero : Tendsto (fun n => lamSeq (φ n) c j - lamSeq (φ n) 0 j) atTop (𝓝 0) := by
      have hbound : ∀ n : ℕ, ‖lamSeq (φ n) c j - lamSeq (φ n) 0 j‖ ≤ (2 : ℝ) / ((n : ℝ) + 1) := by
        intro n
        rw [Real.norm_eq_abs]
        dsimp only [lamSeq, lamOf]
        have hMpos : (0 : ℝ) < ((φ n + 1 : ℕ) : ℝ) := by positivity
        rw [← sub_div, abs_div, abs_of_pos hMpos]
        have hnum := baryCoord_kuhnVert_dist (sSeq (φ n)).2 (kSeq (φ n) c) (kSeq (φ n) 0) j
        have hle_n : ((n : ℝ) + 1) ≤ ((φ n + 1 : ℕ) : ℝ) := by
          have := hφ_mono.id_le n
          push_cast
          exact_mod_cast Nat.succ_le_succ this
        calc |(baryCoord d (φ n + 1) (kuhnVert (sSeq (φ n)).2 (kSeq (φ n) c)) j : ℝ) -
                (baryCoord d (φ n + 1) (kuhnVert (sSeq (φ n)).2 (kSeq (φ n) 0)) j : ℝ)| /
              ((φ n + 1 : ℕ) : ℝ)
            ≤ 2 / ((φ n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hMpos)
          _ ≤ 2 / ((n : ℝ) + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle_n
      have hlim_rhs : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun n : ℕ => (2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
          h1.const_mul (2 : ℝ)
        have hfun : (fun n : ℕ => (2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1))) =
            fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1) := funext fun n => by ring
        rw [hfun, mul_zero] at h2
        exact h2
      exact squeeze_zero_norm hbound hlim_rhs
    have hadd := hlim0j.add hdiff_zero
    have hfun : (fun n => lamSeq (φ n) 0 j + (lamSeq (φ n) c j - lamSeq (φ n) 0 j)) =
        fun n => lamSeq (φ n) c j := funext fun n => by ring
    rw [hfun, add_zero] at hadd
    exact hadd
  have hlamStar_nonneg : ∀ c, 0 ≤ lamStar c := fun c => (hlamStar_mem c (Set.mem_univ c)).1
  have hlamStar_sum : ∑ c : Fin (d + 1), lamStar c = 1 := by
    have hsum_seq : ∀ n, ∑ c : Fin (d + 1), lamSeq (φ n) 0 c = 1 := by
      intro n
      dsimp only [lamSeq, lamOf]
      rw [← Finset.sum_div]
      have hsum := sum_baryCoord (kuhnVert_mono (sSeq (φ n)).2 (kSeq (φ n) 0))
        (kuhnVert_le (sSeq (φ n)).2 (kSeq (φ n) 0))
      have hsum_r : (∑ c : Fin (d + 1),
          (baryCoord d (φ n + 1) (kuhnVert (sSeq (φ n)).2 (kSeq (φ n) 0)) c : ℝ)) =
          ((φ n + 1 : ℕ) : ℝ) := by exact_mod_cast hsum
      rw [hsum_r, div_self (by positivity)]
    have hlim_sum : Tendsto (fun n => ∑ c : Fin (d + 1), lamSeq (φ n) 0 c) atTop
        (𝓝 (∑ c : Fin (d + 1), lamStar c)) :=
      tendsto_finset_sum _ fun c _ => (tendsto_pi_nhds.mp hlim0) c
    have hlim_one : Tendsto (fun n => ∑ c : Fin (d + 1), lamSeq (φ n) 0 c) atTop (𝓝 1) := by
      simp_rw [hsum_seq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim_sum hlim_one
  have hG_nonneg : ∀ i : Fin d, 0 ≤ G (uOf lamStar) i := by
    intro i
    have hlim_G : Tendsto (fun n => G (uOf (lamSeq (φ n) i.succ)) i) atTop
        (𝓝 (G (uOf lamStar) i)) :=
      ((continuous_apply i).comp (hcont.comp huOf_cont)).continuousAt.tendsto.comp
        (hlim_all i.succ)
    refine ge_of_tendsto hlim_G (Eventually.of_forall fun n => le_of_lt ?_)
    exact hcol_succ (φ n + 1) (kuhnVert (sSeq (φ n)).2 (kSeq (φ n) i.succ)) i (hkCol (φ n) i.succ)
  have hG_le_of_pos : ∀ i : Fin d, 0 < lamStar i.succ → G (uOf lamStar) i ≤ 0 := by
    intro i hpos_i
    have hlim_coord : Tendsto (fun n => lamSeq (φ n) 0 i.succ) atTop (𝓝 (lamStar i.succ)) :=
      (tendsto_pi_nhds.mp hlim0) i.succ
    have hev_pos : ∀ᶠ n in atTop, 0 < lamSeq (φ n) 0 i.succ :=
      hlim_coord.eventually (Ioi_mem_nhds hpos_i)
    have hlim_G : Tendsto (fun n => G (uOf (lamSeq (φ n) 0)) i) atTop (𝓝 (G (uOf lamStar) i)) :=
      ((continuous_apply i).comp (hcont.comp huOf_cont)).continuousAt.tendsto.comp hlim0
    refine le_of_tendsto hlim_G (hev_pos.mono fun n hn => ?_)
    have hbc_pos : 0 < baryCoord d (φ n + 1) (kuhnVert (sSeq (φ n)).2 (kSeq (φ n) 0)) i.succ := by
      dsimp only [lamSeq, lamOf] at hn
      have hMr : (0 : ℝ) < ((φ n + 1 : ℕ) : ℝ) := by positivity
      have hpos_r : (0 : ℝ) <
          (baryCoord d (φ n + 1) (kuhnVert (sSeq (φ n)).2 (kSeq (φ n) 0)) i.succ : ℝ) := by
        by_contra hle0
        push_neg at hle0
        have := div_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt hMr)
        linarith
      exact_mod_cast hpos_r
    exact hcol_zero (φ n + 1) (kuhnVert (sSeq (φ n)).2 (kSeq (φ n) 0)) (hkCol (φ n) 0) i hbc_pos
  have hlam0_ge : 1 / (2 * ((d : ℝ) + 1)) ≤ lamStar 0 := by
    by_contra hlt0
    push_neg at hlt0
    have hex_big : ∃ i₀ : Fin d, 1 / (2 * ((d : ℝ) + 1) ^ 2) < lamStar i₀.succ - lamStar 0 := by
      by_contra hall
      push_neg at hall
      have hsum_le : ∑ i : Fin d, lamStar i.succ ≤
          ∑ _i : Fin d, (lamStar 0 + 1 / (2 * ((d : ℝ) + 1) ^ 2)) :=
        Finset.sum_le_sum fun i _ => by linarith [hall i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      have hsum1 : lamStar 0 + ∑ i : Fin d, lamStar i.succ = 1 := by
        rw [← Fin.sum_univ_succ]; exact hlamStar_sum
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hterm1 : ((d : ℝ) + 1) * lamStar 0 < 1 / 2 := by
        have := mul_lt_mul_of_pos_left hlt0 hd1
        have heq : ((d : ℝ) + 1) * (1 / (2 * ((d : ℝ) + 1))) = 1 / 2 := by field_simp
        linarith
      have hterm2 : (d : ℝ) * (1 / (2 * ((d : ℝ) + 1) ^ 2)) < 1 / 2 := by
        have hlt_d : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      linarith
    rcases hex_big with ⟨i₀, hi₀⟩
    have hu_big : R < uOf lamStar i₀ := by
      dsimp only [uOf, L]
      have hd1 : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
      have hmul : 4 * ((d : ℝ) + 1) ^ 2 * R * (1 / (2 * ((d : ℝ) + 1) ^ 2)) = 2 * R := by
        field_simp; ring
      nlinarith
    obtain ⟨j, hj_pos, hjG⟩ := hpos (uOf lamStar) ⟨i₀, hu_big⟩
    have hlamj_pos : 0 < lamStar j.succ := by
      dsimp only [uOf] at hj_pos
      have h0 := hlamStar_nonneg 0
      nlinarith
    linarith [hG_le_of_pos j hlamj_pos]
  have hlam_succ_pos : ∀ i : Fin d, 0 < lamStar i.succ := by
    intro i
    by_contra hle0
    have hi0 : lamStar i.succ = 0 := le_antisymm (le_of_not_gt hle0) (hlamStar_nonneg i.succ)
    have hu_neg : uOf lamStar i < -R := by
      dsimp only [uOf, L]
      rw [hi0, zero_sub]
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hmul : 4 * ((d : ℝ) + 1) ^ 2 * R * (1 / (2 * ((d : ℝ) + 1))) =
          2 * ((d : ℝ) + 1) * R := by field_simp; ring
      nlinarith
    obtain ⟨j, _, hjG⟩ := hneg (uOf lamStar) ⟨i, hu_neg⟩
    linarith [hG_nonneg j]
  refine ⟨uOf lamStar, funext fun i => ?_⟩
  exact le_antisymm (hG_le_of_pos i (hlam_succ_pos i)) (hG_nonneg i)

/-! ### Part 4: CNGA potential bounds, signed square root, and network reduction -/

private noncomputable def psi (y : ℝ) : ℝ :=
  if 0 ≤ y then Real.sqrt y else -Real.sqrt (-y)

private lemma continuous_psi : Continuous psi := by
  unfold psi
  exact Continuous.if_le Real.continuous_sqrt (Real.continuous_sqrt.comp continuous_neg).neg
    continuous_const continuous_id (fun y hy => by rw [← hy]; simp)

private lemma psi_mul_abs (y : ℝ) : psi y * |psi y| = y := by
  unfold psi
  split_ifs with hy
  · rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
  · have hneg : 0 ≤ -y := by linarith
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-y)), neg_mul, Real.mul_self_sqrt hneg, neg_neg]

private lemma psi_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ psi y := by
  unfold psi
  rw [if_pos hy]
  exact Real.sqrt_nonneg y

private lemma psi_nonpos {y : ℝ} (hy : y ≤ 0) : psi y ≤ 0 := by
  unfold psi
  split_ifs with h
  · have h0 : y = 0 := le_antisymm hy h
    rw [h0, Real.sqrt_zero]
  · exact neg_nonpos.mpr (Real.sqrt_nonneg _)

private lemma lt_psi_of_sq_lt {a y : ℝ} (_ha : 0 ≤ a) (h : a ^ 2 < y) : a < psi y := by
  have hy : 0 ≤ y := by nlinarith
  unfold psi
  rw [if_pos hy]
  exact Real.lt_sqrt_of_sq_lt h

private lemma psi_lt_neg_of_sq_lt {a y : ℝ} (_ha : 0 ≤ a) (h : a ^ 2 < -y) : psi y < -a := by
  have hy : y < 0 := by nlinarith
  unfold psi
  rw [if_neg (not_le_of_gt hy)]
  have := Real.lt_sqrt_of_sq_lt h
  linarith

private lemma cnga_diff_pos {p₁ p₂ : ℝ} (hp₁ : 300 ≤ p₁) (hp₂ : p₂ ≤ p₁ / 2) :
    (371 / 12500 : ℝ) / 6 * p₁ ^ 3 ≤
      OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500) p₁ -
      OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500) p₂ := by
  unfold OMA.S_arxiv_2309_04494.cngaPotential
  by_cases h0 : 0 ≤ p₂
  · have hp₂_sq : p₂ ^ 2 ≤ (p₁ / 2) ^ 2 := by nlinarith
    have hp₂_cu : p₂ ^ 3 ≤ (p₁ / 2) ^ 3 := pow_le_pow_left₀ h0 hp₂ 3
    nlinarith
  · push_neg at h0
    have hbound : (1003 / 1000 : ℝ) * p₂ ^ 2 / 2 + (371 / 12500 : ℝ) * p₂ ^ 3 / 3 ≤ 10500 := by
      set q := -p₂
      have hq : 0 < q := by linarith
      have hrew : (1003 / 1000 : ℝ) * p₂ ^ 2 / 2 + (371 / 12500 : ℝ) * p₂ ^ 3 / 3 =
          (1003 / 2000 : ℝ) * q ^ 2 - (371 / 37500 : ℝ) * q ^ 3 := by
        dsimp only [q]; ring
      rw [hrew]
      by_cases hqle : q ≤ 102
      · nlinarith
      · nlinarith
    have hp₁_cu : 27000000 ≤ p₁ ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 300) hp₁ 3
      norm_num at h
      exact h
    have hp₁_sq : 0 ≤ p₁ ^ 2 := sq_nonneg p₁
    linarith

private lemma cnga_diff_neg {p₁ p₂ : ℝ} (hp₁ : p₁ ≤ -300) (hp₂ : p₁ / 2 ≤ p₂) :
    (371 / 12500 : ℝ) / 8 * (-p₁) ^ 3 ≤
      OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500) p₂ -
      OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500) p₁ := by
  unfold OMA.S_arxiv_2309_04494.cngaPotential
  set q₁ := -p₁
  have hq₁ : 300 ≤ q₁ := by linarith
  have hp₁_eq : (1003 / 1000 : ℝ) * p₁ ^ 2 / 2 + (371 / 12500 : ℝ) * p₁ ^ 3 / 3 =
      (1003 / 2000 : ℝ) * q₁ ^ 2 - (371 / 37500 : ℝ) * q₁ ^ 3 := by
    dsimp only [q₁]; ring
  rw [hp₁_eq]
  have hq₁_bound : (1003 / 2000 : ℝ) * q₁ ^ 2 - (371 / 37500 : ℝ) * q₁ ^ 3 ≤
      -((371 / 12500 : ℝ) / 4) * q₁ ^ 3 := by nlinarith
  by_cases h0 : 0 ≤ p₂
  · have hp₂_nonneg : 0 ≤ (1003 / 1000 : ℝ) * p₂ ^ 2 / 2 + (371 / 12500 : ℝ) * p₂ ^ 3 / 3 := by
      positivity
    nlinarith
  · push_neg at h0
    set q₂ := -p₂
    have hq₂_pos : 0 < q₂ := by linarith
    have hq₂_le : q₂ ≤ q₁ / 2 := by linarith
    have hp₂_eq : (1003 / 1000 : ℝ) * p₂ ^ 2 / 2 + (371 / 12500 : ℝ) * p₂ ^ 3 / 3 =
        (1003 / 2000 : ℝ) * q₂ ^ 2 - (371 / 37500 : ℝ) * q₂ ^ 3 := by
      dsimp only [q₂]; ring
    rw [hp₂_eq]
    have hq₂_cu : q₂ ^ 3 ≤ (q₁ / 2) ^ 3 := pow_le_pow_left₀ (le_of_lt hq₂_pos) hq₂_le 3
    have hq₂_sq : 0 ≤ q₂ ^ 2 := sq_nonneg q₂
    have hq₁_cu_nonneg : 0 ≤ q₁ ^ 3 := by positivity
    have hq_cube : (q₁ / 2) ^ 3 = q₁ ^ 3 / 8 := by ring
    linarith

private lemma pigeonhole_gap {d : ℕ} {T₀ C : ℝ} (hT : 0 < T₀) (hC : 1 < C)
    (u : Fin d → ℝ) (i₀ : Fin d) (hi₀ : T₀ * C ^ d < u i₀) :
    ∃ m : Fin d, ∀ i : Fin d, u i ≤ T₀ * C ^ m.val ∨ T₀ * C ^ (m.val + 1) < u i := by
  by_contra hall
  push_neg at hall
  let f : Fin d → Fin d := fun m => Classical.choose (hall m)
  have hf_spec : ∀ m : Fin d, T₀ * C ^ m.val < u (f m) ∧ u (f m) ≤ T₀ * C ^ (m.val + 1) :=
    fun m => Classical.choose_spec (hall m)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    by_contra hne
    have hlt_case : ∀ a b : Fin d, a.val < b.val → f a = f b → False := by
      intro a b hab hfab
      have h1 := (hf_spec a).2
      have h2 := (hf_spec b).1
      rw [hfab] at h1
      have hpow : C ^ (a.val + 1) ≤ C ^ b.val :=
        pow_le_pow_right₀ (le_of_lt hC) (Nat.succ_le_of_lt hab)
      have hmul : T₀ * C ^ (a.val + 1) ≤ T₀ * C ^ b.val :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hT)
      linarith
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · exact hlt_case m₁ m₂ hlt heq
    · exact hlt_case m₂ m₁ hgt heq.symm
  have hf_surj : Function.Surjective f := (Finite.injective_iff_surjective (f := f)).mp hf_inj
  obtain ⟨m, hm⟩ := hf_surj i₀
  have h1 := (hf_spec m).2
  rw [hm] at h1
  have hpow : C ^ (m.val + 1) ≤ C ^ d :=
    pow_le_pow_right₀ (le_of_lt hC) (Nat.succ_le_of_lt m.isLt)
  have hmul : T₀ * C ^ (m.val + 1) ≤ T₀ * C ^ d :=
    mul_le_mul_of_nonneg_left hpow (le_of_lt hT)
  linarith

private lemma ite_sum_zero {α : Type*} (p : Prop) [Decidable p] (s : Finset α) (f : α → ℝ) :
    (if p then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

private lemma sum_outflow_cut {V P K : ℕ} (part : Fin V → Fin K) (src dst : Fin P → Fin V)
    (flow : Fin P → ℝ) (S : Finset (Fin K)) :
    (∑ v : Fin V, if part v ∈ S then OMA.S_arxiv_2309_04494.outflow src dst flow v else 0) =
      ∑ e : Fin P,
        ((if part (src e) ∈ S then (1 : ℝ) else 0) -
          (if part (dst e) ∈ S then 1 else 0)) * flow e := by
  unfold OMA.S_arxiv_2309_04494.outflow
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsrc : (∑ v : Fin V, if part v ∈ S then (if src e = v then (1 : ℝ) else 0) else 0) =
      if part (src e) ∈ S then 1 else 0 := by
    rw [Finset.sum_eq_single (src e)]
    · simp
    · intro v _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hdst : (∑ v : Fin V, if part v ∈ S then (if dst e = v then (1 : ℝ) else 0) else 0) =
      if part (dst e) ∈ S then 1 else 0 := by
    rw [Finset.sum_eq_single (dst e)]
    · simp
    · intro v _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hrew : (∑ v : Fin V,
      (if part v ∈ S then
        ((if src e = v then (1 : ℝ) else 0) - (if dst e = v then 1 else 0)) * flow e else 0)) =
      ((∑ v : Fin V, if part v ∈ S then (if src e = v then (1 : ℝ) else 0) else 0) -
        (∑ v : Fin V, if part v ∈ S then (if dst e = v then (1 : ℝ) else 0) else 0)) * flow e := by
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hrew, hsrc, hdst]

private lemma solve_network {V P C K : ℕ} (net : OMA.S_arxiv_2309_04494.Network V P C K) :
    ∃ (pressure : Fin V → ℝ) (pipeFlow : Fin P → ℝ) (compressorFlow : Fin C → ℝ),
      (∀ e, OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
          (pressure (net.pipeSource e)) -
        OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
          (pressure (net.pipeTarget e)) =
          net.resistance e * (pipeFlow e * |pipeFlow e|)) ∧
      (∀ e, pressure (net.compressorTarget e) =
        net.boost e * pressure (net.compressorSource e)) ∧
      (∀ v, ¬ OMA.S_arxiv_2309_04494.IsSlack net v →
        -(OMA.S_arxiv_2309_04494.outflow net.pipeSource net.pipeTarget pipeFlow v +
          OMA.S_arxiv_2309_04494.outflow net.compressorSource net.compressorTarget
            compressorFlow v) = net.injection v) ∧
      (∀ v, OMA.S_arxiv_2309_04494.IsSlack net v →
        pressure v = net.fixedPressure (net.part v)) := by
  let Free := {i : Fin K // net.fixed i = false}
  let d := Fintype.card Free
  let eFree : Fin d ≃ Free := (Fintype.equivFin Free).symm
  let rootP : (Fin d → ℝ) → Fin K → ℝ := fun u i =>
    if h : net.fixed i = false then u (eFree.symm ⟨i, h⟩) else net.fixedPressure i
  let press : (Fin d → ℝ) → Fin V → ℝ := fun u v => net.scale v * rootP u (net.part v)
  let pFlow : (Fin d → ℝ) → Fin P → ℝ := fun u e =>
    psi ((OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
          (press u (net.pipeSource e)) -
        OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
          (press u (net.pipeTarget e))) / net.resistance e)
  let G : (Fin d → ℝ) → (Fin d → ℝ) := fun u k =>
    ∑ v : Fin V, if net.part v = (eFree k).val then
      OMA.S_arxiv_2309_04494.outflow net.pipeSource net.pipeTarget (pFlow u) v + net.injection v
    else 0
  have hpress_cont : ∀ v, Continuous (fun u => press u v) := fun v => by
    dsimp only [press, rootP]
    by_cases h : net.fixed (net.part v) = false
    · have hfun : (fun u : Fin d → ℝ => net.scale v *
          if h' : net.fixed (net.part v) = false then u (eFree.symm ⟨net.part v, h'⟩)
          else net.fixedPressure (net.part v)) =
          fun u : Fin d → ℝ => net.scale v * u (eFree.symm ⟨net.part v, h⟩) :=
        funext fun u => by rw [dif_pos h]
      rw [hfun]
      exact continuous_const.mul (continuous_apply _)
    · have hfun : (fun u : Fin d → ℝ => net.scale v *
          if h' : net.fixed (net.part v) = false then u (eFree.symm ⟨net.part v, h'⟩)
          else net.fixedPressure (net.part v)) =
          fun _ : Fin d → ℝ => net.scale v * net.fixedPressure (net.part v) :=
        funext fun u => by rw [dif_neg h]
      rw [hfun]
      exact continuous_const
  have hcnga_cont : Continuous (OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)) := by
    unfold OMA.S_arxiv_2309_04494.cngaPotential
    exact ((continuous_const.mul (continuous_pow 2)).div_const _).add
      ((continuous_const.mul (continuous_pow 3)).div_const _)
  have hpFlow_cont : ∀ e, Continuous (fun u => pFlow u e) := fun e => by
    dsimp only [pFlow]
    exact continuous_psi.comp
      (((hcnga_cont.comp (hpress_cont (net.pipeSource e))).sub
        (hcnga_cont.comp (hpress_cont (net.pipeTarget e)))).div_const _)
  have hG_cont : Continuous G := by
    refine continuous_pi fun k => continuous_finset_sum _ fun v _ => ?_
    by_cases hv : net.part v = (eFree k).val
    · simp only [hv, ↓reduceIte]
      refine Continuous.add ?_ continuous_const
      unfold OMA.S_arxiv_2309_04494.outflow
      exact continuous_finset_sum _ fun e _ => continuous_const.mul (hpFlow_cont e)
    · simp only [hv, ↓reduceIte]
      exact continuous_const
  obtain ⟨iFixed, _⟩ := net.some_fixed
  have hV_nonempty : (Finset.univ : Finset (Fin V)).Nonempty := ⟨net.root iFixed, Finset.mem_univ _⟩
  let smin : ℝ := (Finset.univ.image net.scale).min' (hV_nonempty.image _)
  let smax : ℝ := (Finset.univ.image net.scale).max' (hV_nonempty.image _)
  have hsmin_le : ∀ v : Fin V, smin ≤ net.scale v := fun v =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hsmax_ge : ∀ v : Fin V, net.scale v ≤ smax := fun v =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hsmin_pos : 0 < smin := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hV_nonempty.image net.scale))
    dsimp only [smin]
    rw [← hv]
    exact net.scale_pos v
  have hsmax_pos : 0 < smax := lt_of_lt_of_le (net.scale_pos (net.root iFixed)) (hsmax_ge (net.root iFixed))
  let Cfac : ℝ := 2 * (smax / smin) + 1
  have hCfac_gt1 : 1 < Cfac := by
    dsimp only [Cfac]
    have : 0 < smax / smin := div_pos hsmax_pos hsmin_pos
    linarith
  have hCfac_ratio : 2 * smax ≤ smin * Cfac := by
    dsimp only [Cfac]
    have hmul : smin * (2 * (smax / smin) + 1) = 2 * smax + smin := by
      field_simp
    linarith
  let injSum : ℝ := ∑ v : Fin V, |net.injection v|
  have hinj_nonneg : 0 ≤ injSum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let fixMax : ℝ := ∑ i : Fin K, |net.fixedPressure i|
  have hfix_bound : ∀ i : Fin K, |net.fixedPressure i| ≤ fixMax := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (net.fixedPressure j)) (Finset.mem_univ i)
  let rMax : ℝ := 1 + ∑ e : Fin P, net.resistance e
  have hrMax_pos : 0 < rMax := by
    have : 0 ≤ ∑ e : Fin P, net.resistance e := Finset.sum_nonneg fun e _ => le_of_lt (net.resistance_pos e)
    linarith
  have hrMax_ge : ∀ e : Fin P, net.resistance e ≤ rMax := fun e => by
    have h1 : net.resistance e ≤ ∑ e' : Fin P, net.resistance e' :=
      Finset.single_le_sum (fun e' _ => le_of_lt (net.resistance_pos e')) (Finset.mem_univ e)
    linarith
  let T₀ : ℝ := max (1 + fixMax)
    (max (300 / smin) ((8 * 12500 / 371 * rMax * (injSum + 1) ^ 2 + 1) / smin))
  have hT₀_pos : 0 < T₀ := by
    have h1 : 0 < 1 + fixMax := by
      have : 0 ≤ fixMax := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hT₀_fix : ∀ i : Fin K, |net.fixedPressure i| ≤ T₀ := fun i =>
    le_trans (hfix_bound i) (le_trans (by linarith) (le_max_left _ _))
  have hT₀_300 : 300 ≤ smin * T₀ := by
    have h1 : 300 / smin ≤ T₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := (div_le_iff₀ hsmin_pos).mp h1
    linarith only [h2]
  have hT₀_flow : ∀ e : Fin P, injSum ^ 2 < ((371 / 12500 : ℝ) / 8 * (smin * T₀) ^ 3) /
      net.resistance e := by
    intro e
    have h1 : (8 * 12500 / 371 * rMax * (injSum + 1) ^ 2 + 1) / smin ≤ T₀ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2' := (div_le_iff₀ hsmin_pos).mp h1
    have h2 : 8 * 12500 / 371 * rMax * (injSum + 1) ^ 2 + 1 ≤ smin * T₀ := by linarith only [h2']
    have h3 : 1 ≤ smin * T₀ := by linarith only [hT₀_300]
    have hsq3 : smin * T₀ ≤ (smin * T₀) ^ 2 := by nlinarith only [h3]
    have hcu : smin * T₀ ≤ (smin * T₀) ^ 3 := by nlinarith only [h3, hsq3]
    have hnum : rMax * injSum ^ 2 < (371 / 12500 : ℝ) / 8 * (smin * T₀) ^ 3 := by
      have hsq : injSum ^ 2 < (injSum + 1) ^ 2 := by nlinarith only [hinj_nonneg]
      nlinarith only [h2, hcu, hsq, hrMax_pos]
    have hre_pos : 0 < net.resistance e := net.resistance_pos e
    rw [lt_div_iff₀ hre_pos]
    have hre_le := hrMax_ge e
    nlinarith only [hnum, hre_le, hinj_nonneg]
  let R : ℝ := T₀ * Cfac ^ d
  have hR_pos : 0 < R := mul_pos hT₀_pos (pow_pos (by linarith) d)
  have hsum_G_cut : ∀ (u : Fin d → ℝ) (S : Finset (Fin K)),
      (∀ i ∈ S, net.fixed i = false) →
      (∑ k : Fin d, if (eFree k).val ∈ S then G u k else 0) =
        (∑ e : Fin P,
          ((if net.part (net.pipeSource e) ∈ S then (1 : ℝ) else 0) -
            (if net.part (net.pipeTarget e) ∈ S then 1 else 0)) * pFlow u e) +
        (∑ v : Fin V, if net.part v ∈ S then net.injection v else 0) := by
    intro u S hSfree
    have hsum1 : (∑ k : Fin d, if (eFree k).val ∈ S then G u k else 0) =
        ∑ v : Fin V, if net.part v ∈ S then
          OMA.S_arxiv_2309_04494.outflow net.pipeSource net.pipeTarget (pFlow u) v + net.injection v
        else 0 := by
      dsimp only [G]
      simp_rw [ite_sum_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : net.part v ∈ S
      · have hvf : net.fixed (net.part v) = false := hSfree (net.part v) hv
        let k₀ : Fin d := eFree.symm ⟨net.part v, hvf⟩
        have hk₀_val : (eFree k₀).val = net.part v := by simp [k₀]
        rw [if_pos hv, Finset.sum_eq_single k₀]
        · simp [hk₀_val, hv]
        · intro k _ hne
          have hne_val : net.part v ≠ (eFree k).val := by
            intro heq
            apply hne
            apply eFree.injective
            exact Subtype.ext (heq.symm.trans hk₀_val.symm)
          simp [hne_val]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg hv]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hmem : (eFree k).val ∈ S
        · have hne : net.part v ≠ (eFree k).val := fun h => hv (h ▸ hmem)
          simp [hmem, hne]
        · simp [hmem]
    rw [hsum1]
    have hsplit : (∑ v : Fin V, if net.part v ∈ S then
          OMA.S_arxiv_2309_04494.outflow net.pipeSource net.pipeTarget (pFlow u) v + net.injection v
        else 0) =
        (∑ v : Fin V, if net.part v ∈ S then
          OMA.S_arxiv_2309_04494.outflow net.pipeSource net.pipeTarget (pFlow u) v else 0) +
        (∑ v : Fin V, if net.part v ∈ S then net.injection v else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [hsplit, sum_outflow_cut]
  have hpos_coercive : ∀ u : Fin d → ℝ, (∃ i, R < u i) → ∃ i, 0 < u i ∧ 0 < G u i := by
    intro u ⟨i₀, hi₀⟩
    obtain ⟨m, hm⟩ := pigeonhole_gap hT₀_pos hCfac_gt1 u i₀ hi₀
    let B : ℝ := T₀ * Cfac ^ m.val
    have hB_ge : T₀ ≤ B := by
      dsimp only [B]
      have : (1 : ℝ) ≤ Cfac ^ m.val := one_le_pow₀ (le_of_lt hCfac_gt1)
      nlinarith
    have hB_pos : 0 < B := lt_of_lt_of_le hT₀_pos hB_ge
    let S : Finset (Fin K) := Finset.univ.filter fun i =>
      ∃ h : net.fixed i = false, B * Cfac < u (eFree.symm ⟨i, h⟩)
    have hS_free : ∀ i ∈ S, net.fixed i = false := fun i hi =>
      (Finset.mem_filter.mp hi).2.choose
    have hS_ne : S.Nonempty := by
      refine ⟨(eFree i₀).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eFree i₀).property, ?_⟩⟩
      have heq : eFree.symm ⟨(eFree i₀).val, (eFree i₀).property⟩ = i₀ := by simp
      rw [heq]
      have hpow : Cfac ^ (m.val + 1) ≤ Cfac ^ d :=
        pow_le_pow_right₀ (le_of_lt hCfac_gt1) (Nat.succ_le_of_lt m.isLt)
      have hBC : B * Cfac = T₀ * Cfac ^ (m.val + 1) := by dsimp only [B]; rw [pow_succ]; ring
      rw [hBC]
      have : T₀ * Cfac ^ (m.val + 1) ≤ R := mul_le_mul_of_nonneg_left hpow (le_of_lt hT₀_pos)
      linarith
    have hroot_in : ∀ i ∈ S, B * Cfac < rootP u i := by
      intro i hi
      obtain ⟨hf, hgt⟩ := (Finset.mem_filter.mp hi).2
      simp only [rootP, hf, ↓reduceDIte]
      exact hgt
    have hroot_out : ∀ i, i ∉ S → rootP u i ≤ B := by
      intro i hi
      by_cases hf : net.fixed i = false
      · simp only [rootP, hf, ↓reduceDIte]
        have hnotgt : ¬ (B * Cfac < u (eFree.symm ⟨i, hf⟩)) := fun h =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, h⟩)
        have hBC : B * Cfac = T₀ * Cfac ^ (m.val + 1) := by dsimp only [B]; rw [pow_succ]; ring
        rcases hm (eFree.symm ⟨i, hf⟩) with hle | hgt
        · exact hle
        · exact False.elim (hnotgt (by rwa [hBC]))
      · dsimp only [rootP]
        rw [dif_neg hf]
        have hfix := (abs_le.mp (hT₀_fix i)).2
        linarith only [hfix, hB_ge]
    have hpress_gap : ∀ v w : Fin V, net.part v ∈ S → net.part w ∉ S →
        300 ≤ press u v ∧ press u w ≤ press u v / 2 ∧
        smin * T₀ ≤ press u v := by
      intro v w hv hw
      have hrv := hroot_in (net.part v) hv
      have hrw := hroot_out (net.part w) hw
      have hsv_lo := hsmin_le v
      have hsw_hi := hsmax_ge w
      have hsw_pos := net.scale_pos w
      have hpv_lo : smin * (B * Cfac) ≤ press u v := by
        dsimp only [press]
        have hBCp : 0 < B * Cfac := mul_pos hB_pos (by linarith only [hCfac_gt1])
        nlinarith only [hrv, hsv_lo, hsmin_pos, hBCp]
      have hpw_hi : press u w ≤ smax * B := by
        dsimp only [press]
        nlinarith only [hrw, hsw_hi, hsw_pos, hB_pos]
      have hBC_ge : T₀ ≤ B * Cfac := by nlinarith only [hB_ge, hCfac_gt1, hT₀_pos]
      have h1 : smin * T₀ ≤ press u v := by nlinarith only [hpv_lo, hBC_ge, hsmin_pos]
      refine ⟨by linarith only [hT₀_300, h1], ?_, h1⟩
      nlinarith only [hpv_lo, hpw_hi, hCfac_ratio, hB_pos]
    have hterm_nonneg : ∀ e : Fin P,
        0 ≤ ((if net.part (net.pipeSource e) ∈ S then (1 : ℝ) else 0) -
          (if net.part (net.pipeTarget e) ∈ S then 1 else 0)) * pFlow u e := by
      intro e
      by_cases hs : net.part (net.pipeSource e) ∈ S <;>
        by_cases ht : net.part (net.pipeTarget e) ∈ S
      · simp [hs, ht]
      · simp only [hs, ht, ↓reduceIte, sub_zero, one_mul]
        obtain ⟨hp300, hphalf, _⟩ := hpress_gap (net.pipeSource e) (net.pipeTarget e) hs ht
        have hdiff := cnga_diff_pos hp300 hphalf
        have hpos_arg : 0 ≤ (OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeSource e)) -
            OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeTarget e))) / net.resistance e :=
          div_nonneg (by positivity |> fun h => le_trans h hdiff) (le_of_lt (net.resistance_pos e))
        exact psi_nonneg hpos_arg
      · simp only [hs, ht, ↓reduceIte, zero_sub, neg_mul, one_mul, Left.nonneg_neg_iff]
        obtain ⟨hp300, hphalf, _⟩ := hpress_gap (net.pipeTarget e) (net.pipeSource e) ht hs
        have hdiff := cnga_diff_pos hp300 hphalf
        have hneg_arg : (OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeSource e)) -
            OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeTarget e))) / net.resistance e ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt (net.resistance_pos e))
          have : 0 ≤ (371 / 12500 : ℝ) / 6 * (press u (net.pipeTarget e)) ^ 3 := by positivity
          linarith
        exact psi_nonpos hneg_arg
      · simp [hs, ht]
    obtain ⟨e₀, he₀⟩ := net.pipe_cut S hS_ne hS_free
    have he₀_big : injSum <
        ((if net.part (net.pipeSource e₀) ∈ S then (1 : ℝ) else 0) -
          (if net.part (net.pipeTarget e₀) ∈ S then 1 else 0)) * pFlow u e₀ := by
      rcases he₀ with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · simp only [hs, ht, ↓reduceIte, sub_zero, one_mul]
        obtain ⟨hp300, hphalf, hpge⟩ := hpress_gap (net.pipeSource e₀) (net.pipeTarget e₀) hs ht
        have hdiff := cnga_diff_pos hp300 hphalf
        have hcu : (smin * T₀) ^ 3 ≤ (press u (net.pipeSource e₀)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hpge 3
        have hcu_nonneg : 0 ≤ (press u (net.pipeSource e₀)) ^ 3 := by positivity
        have hsq := hT₀_flow e₀
        refine lt_psi_of_sq_lt hinj_nonneg (lt_of_lt_of_le hsq ?_)
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (net.resistance_pos e₀))
        linarith only [hdiff, hcu, hcu_nonneg]
      · simp only [hs, ht, ↓reduceIte, zero_sub, neg_mul, one_mul]
        obtain ⟨hp300, hphalf, hpge⟩ := hpress_gap (net.pipeTarget e₀) (net.pipeSource e₀) ht hs
        have hdiff := cnga_diff_pos hp300 hphalf
        have hcu : (smin * T₀) ^ 3 ≤ (press u (net.pipeTarget e₀)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hpge 3
        have hcu_nonneg : 0 ≤ (press u (net.pipeTarget e₀)) ^ 3 := by positivity
        have hsq := hT₀_flow e₀
        have hlt : pFlow u e₀ < -injSum := by
          refine psi_lt_neg_of_sq_lt hinj_nonneg (lt_of_lt_of_le hsq ?_)
          rw [← neg_div]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt (net.resistance_pos e₀))
          linarith only [hdiff, hcu, hcu_nonneg]
        linarith only [hlt]
    have hsum_pos : 0 < ∑ k : Fin d, if (eFree k).val ∈ S then G u k else 0 := by
      rw [hsum_G_cut u S hS_free]
      have hcut_ge : ((if net.part (net.pipeSource e₀) ∈ S then (1 : ℝ) else 0) -
          (if net.part (net.pipeTarget e₀) ∈ S then 1 else 0)) * pFlow u e₀ ≤
          ∑ e : Fin P, ((if net.part (net.pipeSource e) ∈ S then (1 : ℝ) else 0) -
            (if net.part (net.pipeTarget e) ∈ S then 1 else 0)) * pFlow u e :=
        Finset.single_le_sum (fun e _ => hterm_nonneg e) (Finset.mem_univ e₀)
      have hinj_ge : -injSum ≤ ∑ v : Fin V, if net.part v ∈ S then net.injection v else 0 := by
        dsimp only [injSum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs
        · linarith [neg_abs_le (net.injection v)]
        · linarith [abs_nonneg (net.injection v)]
      linarith
    have hex_k : ∃ k : Fin d, 0 < (if (eFree k).val ∈ S then G u k else 0) := by
      by_contra hall
      push_neg at hall
      have hle0 : ∑ k : Fin d, (if (eFree k).val ∈ S then G u k else 0) ≤ 0 :=
        Finset.sum_nonpos fun k _ => hall k
      linarith
    rcases hex_k with ⟨k, hk⟩
    by_cases hkS : (eFree k).val ∈ S
    · rw [if_pos hkS] at hk
      refine ⟨k, ?_, hk⟩
      have hrv := hroot_in (eFree k).val hkS
      have hEq : rootP u (eFree k).val = u k := by
        simp [rootP, (eFree k).property]
      rw [hEq] at hrv
      have : 0 < B * Cfac := mul_pos hB_pos (by linarith)
      linarith
    · rw [if_neg hkS] at hk
      linarith
  have hneg_coercive : ∀ u : Fin d → ℝ, (∃ i, u i < -R) → ∃ i, u i < 0 ∧ G u i < 0 := by
    intro u ⟨i₀, hi₀⟩
    obtain ⟨m, hm⟩ := pigeonhole_gap hT₀_pos hCfac_gt1 (fun i => -u i) i₀ (by linarith)
    let B : ℝ := T₀ * Cfac ^ m.val
    have hB_ge : T₀ ≤ B := by
      dsimp only [B]
      have : (1 : ℝ) ≤ Cfac ^ m.val := one_le_pow₀ (le_of_lt hCfac_gt1)
      nlinarith
    have hB_pos : 0 < B := lt_of_lt_of_le hT₀_pos hB_ge
    let S : Finset (Fin K) := Finset.univ.filter fun i =>
      ∃ h : net.fixed i = false, u (eFree.symm ⟨i, h⟩) < -(B * Cfac)
    have hS_free : ∀ i ∈ S, net.fixed i = false := fun i hi =>
      (Finset.mem_filter.mp hi).2.choose
    have hS_ne : S.Nonempty := by
      refine ⟨(eFree i₀).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eFree i₀).property, ?_⟩⟩
      have heq : eFree.symm ⟨(eFree i₀).val, (eFree i₀).property⟩ = i₀ := by simp
      rw [heq]
      have hpow : Cfac ^ (m.val + 1) ≤ Cfac ^ d :=
        pow_le_pow_right₀ (le_of_lt hCfac_gt1) (Nat.succ_le_of_lt m.isLt)
      have hBC : B * Cfac = T₀ * Cfac ^ (m.val + 1) := by dsimp only [B]; rw [pow_succ]; ring
      rw [hBC]
      have : T₀ * Cfac ^ (m.val + 1) ≤ R := mul_le_mul_of_nonneg_left hpow (le_of_lt hT₀_pos)
      linarith
    have hroot_in : ∀ i ∈ S, rootP u i < -(B * Cfac) := by
      intro i hi
      obtain ⟨hf, hlt⟩ := (Finset.mem_filter.mp hi).2
      simp only [rootP, hf, ↓reduceDIte]
      exact hlt
    have hroot_out : ∀ i, i ∉ S → -B ≤ rootP u i := by
      intro i hi
      by_cases hf : net.fixed i = false
      · simp only [rootP, hf, ↓reduceDIte]
        have hnotlt : ¬ (u (eFree.symm ⟨i, hf⟩) < -(B * Cfac)) := fun h =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, h⟩)
        have hBC : B * Cfac = T₀ * Cfac ^ (m.val + 1) := by dsimp only [B]; rw [pow_succ]; ring
        rcases hm (eFree.symm ⟨i, hf⟩) with hle | hgt
        · linarith
        · exact False.elim (hnotlt (by linarith))
      · dsimp only [rootP]
        rw [dif_neg hf]
        have hfix := (abs_le.mp (hT₀_fix i)).1
        linarith only [hfix, hB_ge]
    have hpress_gap : ∀ v w : Fin V, net.part v ∈ S → net.part w ∉ S →
        press u v ≤ -300 ∧ press u v / 2 ≤ press u w ∧
        smin * T₀ ≤ -press u v := by
      intro v w hv hw
      have hrv := hroot_in (net.part v) hv
      have hrw := hroot_out (net.part w) hw
      have hsv_lo := hsmin_le v
      have hsw_hi := hsmax_ge w
      have hsw_pos := net.scale_pos w
      have hpv_hi : press u v ≤ -(smin * (B * Cfac)) := by
        dsimp only [press]
        have hBCp : 0 < B * Cfac := mul_pos hB_pos (by linarith only [hCfac_gt1])
        nlinarith only [hrv, hsv_lo, hsmin_pos, hBCp]
      have hpw_lo : -(smax * B) ≤ press u w := by
        dsimp only [press]
        nlinarith only [hrw, hsw_hi, hsw_pos, hB_pos]
      have hBC_ge : T₀ ≤ B * Cfac := by nlinarith only [hB_ge, hCfac_gt1, hT₀_pos]
      have h1 : smin * T₀ ≤ -press u v := by nlinarith only [hpv_hi, hBC_ge, hsmin_pos]
      refine ⟨by linarith only [hT₀_300, h1], ?_, h1⟩
      nlinarith only [hpv_hi, hpw_lo, hCfac_ratio, hB_pos]
    have hterm_nonpos : ∀ e : Fin P,
        ((if net.part (net.pipeSource e) ∈ S then (1 : ℝ) else 0) -
          (if net.part (net.pipeTarget e) ∈ S then 1 else 0)) * pFlow u e ≤ 0 := by
      intro e
      by_cases hs : net.part (net.pipeSource e) ∈ S <;>
        by_cases ht : net.part (net.pipeTarget e) ∈ S
      · simp [hs, ht]
      · simp only [hs, ht, ↓reduceIte, sub_zero, one_mul]
        obtain ⟨hp300, hphalf, _⟩ := hpress_gap (net.pipeSource e) (net.pipeTarget e) hs ht
        have hdiff := cnga_diff_neg hp300 hphalf
        have hneg_arg : (OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeSource e)) -
            OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeTarget e))) / net.resistance e ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt (net.resistance_pos e))
          have : 0 ≤ (371 / 12500 : ℝ) / 8 * (-press u (net.pipeSource e)) ^ 3 := by
            have : 0 ≤ -press u (net.pipeSource e) := by linarith
            positivity
          linarith
        exact psi_nonpos hneg_arg
      · simp only [hs, ht, ↓reduceIte, zero_sub, neg_mul, one_mul, Left.neg_nonpos_iff]
        obtain ⟨hp300, hphalf, _⟩ := hpress_gap (net.pipeTarget e) (net.pipeSource e) ht hs
        have hdiff := cnga_diff_neg hp300 hphalf
        have hpos_arg : 0 ≤ (OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeSource e)) -
            OMA.S_arxiv_2309_04494.cngaPotential (1003 / 1000) (371 / 12500)
              (press u (net.pipeTarget e))) / net.resistance e := by
          refine div_nonneg ?_ (le_of_lt (net.resistance_pos e))
          have : 0 ≤ (371 / 12500 : ℝ) / 8 * (-press u (net.pipeTarget e)) ^ 3 := by
            have : 0 ≤ -press u (net.pipeTarget e) := by linarith
            positivity
          linarith
        exact psi_nonneg hpos_arg
      · simp [hs, ht]
    obtain ⟨e₀, he₀⟩ := net.pipe_cut S hS_ne hS_free
    have he₀_neg : ((if net.part (net.pipeSource e₀) ∈ S then (1 : ℝ) else 0) -
          (if net.part (net.pipeTarget e₀) ∈ S then 1 else 0)) * pFlow u e₀ < -injSum := by
      rcases he₀ with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · simp only [hs, ht, ↓reduceIte, sub_zero, one_mul]
        obtain ⟨hp300, hphalf, hpge⟩ := hpress_gap (net.pipeSource e₀) (net.pipeTarget e₀) hs ht
        have hdiff := cnga_diff_neg hp300 hphalf
        have hcu : (smin * T₀) ^ 3 ≤ (-press u (net.pipeSource e₀)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hpge 3
        have hsq := hT₀_flow e₀
        refine psi_lt_neg_of_sq_lt hinj_nonneg (lt_of_lt_of_le hsq ?_)
        rw [← neg_div]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (net.resistance_pos e₀))
        linarith only [hdiff, hcu]
      · simp only [hs, ht, ↓reduceIte, zero_sub, neg_mul, one_mul]
        obtain ⟨hp300, hphalf, hpge⟩ := hpress_gap (net.pipeTarget e₀) (net.pipeSource e₀) ht hs
        have hdiff := cnga_diff_neg hp300 hphalf
        have hcu : (smin * T₀) ^ 3 ≤ (-press u (net.pipeTarget e₀)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hpge 3
        have hsq := hT₀_flow e₀
        have hgt : injSum < pFlow u e₀ := by
          refine lt_psi_of_sq_lt hinj_nonneg (lt_of_lt_of_le hsq ?_)
          refine div_le_div_of_nonneg_right ?_ (le_of_lt (net.resistance_pos e₀))
          linarith only [hdiff, hcu]
        linarith only [hgt]
    have hsum_neg : ∑ k : Fin d, (if (eFree k).val ∈ S then G u k else 0) < 0 := by
      rw [hsum_G_cut u S hS_free]
      have hcut_le : (∑ e : Fin P, ((if net.part (net.pipeSource e) ∈ S then (1 : ℝ) else 0) -
            (if net.part (net.pipeTarget e) ∈ S then 1 else 0)) * pFlow u e) ≤
          ((if net.part (net.pipeSource e₀) ∈ S then (1 : ℝ) else 0) -
            (if net.part (net.pipeTarget e₀) ∈ S then 1 else 0)) * pFlow u e₀ := by
        have hrew := Finset.add_sum_erase Finset.univ
          (fun e : Fin P => ((if net.part (net.pipeSource e) ∈ S then (1 : ℝ) else 0) -
            (if net.part (net.pipeTarget e) ∈ S then 1 else 0)) * pFlow u e)
          (Finset.mem_univ e₀)
        have hrest : ∑ e ∈ Finset.univ.erase e₀,
            ((if net.part (net.pipeSource e) ∈ S then (1 : ℝ) else 0) -
              (if net.part (net.pipeTarget e) ∈ S then 1 else 0)) * pFlow u e ≤ 0 :=
          Finset.sum_nonpos fun e _ => hterm_nonpos e
        linarith
      have hinj_le : (∑ v : Fin V, if net.part v ∈ S then net.injection v else 0) ≤ injSum := by
        dsimp only [injSum]
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs
        · exact le_abs_self _
        · exact abs_nonneg _
      linarith
    have hex_k : ∃ k : Fin d, (if (eFree k).val ∈ S then G u k else 0) < 0 := by
      by_contra hall
      push_neg at hall
      have hge0 : 0 ≤ ∑ k : Fin d, (if (eFree k).val ∈ S then G u k else 0) :=
        Finset.sum_nonneg fun k _ => hall k
      linarith
    rcases hex_k with ⟨k, hk⟩
    by_cases hkS : (eFree k).val ∈ S
    · rw [if_pos hkS] at hk
      refine ⟨k, ?_, hk⟩
      have hrv := hroot_in (eFree k).val hkS
      have hEq : rootP u (eFree k).val = u k := by
        simp [rootP, (eFree k).property]
      rw [hEq] at hrv
      have : 0 < B * Cfac := mul_pos hB_pos (by linarith)
      linarith
    · rw [if_neg hkS] at hk
      linarith
  obtain ⟨u, hu⟩ := exists_zero_of_gap_coercive G hG_cont R hR_pos hpos_coercive hneg_coercive
  let demand : Fin V → ℝ := fun w =>
    if OMA.S_arxiv_2309_04494.IsSlack net w then 0
    else -(net.injection w +
      OMA.S_arxiv_2309_04494.outflow net.pipeSource net.pipeTarget (pFlow u) w)
  let compFlow : Fin C → ℝ := fun e => ∑ w : Fin V, demand w * (net.route w e : ℝ)
  refine ⟨press u, pFlow u, compFlow, ?_, ?_, ?_, ?_⟩
  · intro e
    dsimp only [pFlow]
    rw [psi_mul_abs]
    have hr := ne_of_gt (net.resistance_pos e)
    field_simp
  · intro e
    dsimp only [press]
    rw [net.scale_boost e, net.compressor_part e]
    ring
  · intro v hv
    have hcomp_out : OMA.S_arxiv_2309_04494.outflow net.compressorSource net.compressorTarget
        compFlow v = demand v -
          ∑ w : Fin V, if v = net.root (net.part w) then demand w else 0 := by
      unfold OMA.S_arxiv_2309_04494.outflow
      dsimp only [compFlow]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hlin : (∑ w : Fin V, ∑ e : Fin C,
          ((if net.compressorSource e = v then (1 : ℝ) else 0) -
            (if net.compressorTarget e = v then 1 else 0)) * (demand w * (net.route w e : ℝ))) =
          ∑ w : Fin V, demand w *
            ((if v = w then (1 : ℝ) else 0) - (if v = net.root (net.part w) then 1 else 0)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← net.route_outflow w v]
        unfold OMA.S_arxiv_2309_04494.outflow
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      rw [hlin]
      have hsplit : (∑ w : Fin V, demand w *
            ((if v = w then (1 : ℝ) else 0) - (if v = net.root (net.part w) then 1 else 0))) =
          (∑ w : Fin V, if v = w then demand w else 0) -
          (∑ w : Fin V, if v = net.root (net.part w) then demand w else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
      rw [hsplit]
      congr 1
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hroot_sum_zero : (∑ w : Fin V, if v = net.root (net.part w) then demand w else 0) = 0 := by
      by_cases hvr : v = net.root (net.part v)
      · have hfree : net.fixed (net.part v) = false := by
          cases hfx : net.fixed (net.part v) with
          | false => rfl
          | true => exact False.elim (hv ⟨hfx, hvr.symm⟩)
        let k : Fin d := eFree.symm ⟨net.part v, hfree⟩
        have hk_val : (eFree k).val = net.part v := by simp [k]
        have hGk : G u k = 0 := congrFun hu k
        dsimp only [G] at hGk
        rw [hk_val] at hGk
        have heq_sum : (∑ w : Fin V, if v = net.root (net.part w) then demand w else 0) =
            -(∑ w : Fin V, if net.part w = net.part v then
              OMA.S_arxiv_2309_04494.outflow net.pipeSource net.pipeTarget (pFlow u) w +
                net.injection w
            else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : v = net.root (net.part w) ↔ net.part w = net.part v := by
            constructor
            · intro h
              have := congrArg net.part h
              rw [net.root_part] at this
              exact this.symm
            · intro h
              rw [h, ← hvr]
          by_cases hw : net.part w = net.part v
          · have hvw : v = net.root (net.part w) := hiff.mpr hw
            have hns : ¬ OMA.S_arxiv_2309_04494.IsSlack net w := by
              intro ⟨hfx, _⟩
              rw [hw, hfree] at hfx
              exact Bool.false_ne_true hfx
            rw [if_pos hvw, if_pos hw]
            dsimp only [demand]
            rw [if_neg hns]
            ring
          · have hvw : v ≠ net.root (net.part w) := mt hiff.mp hw
            simp [hvw, hw]
        rw [heq_sum, hGk, neg_zero]
      · refine Finset.sum_eq_zero fun w _ => ?_
        have hne : v ≠ net.root (net.part w) := by
          intro h
          have hp := congrArg net.part h
          rw [net.root_part] at hp
          rw [← hp] at h
          exact hvr h
        simp [hne]
    rw [hcomp_out, hroot_sum_zero, sub_zero]
    simp only [demand, hv, ↓reduceIte]
    ring
  · intro v ⟨hfx, hrt⟩
    dsimp only [press, rootP]
    have hnotf : ¬ (net.fixed (net.part v) = false) := by rw [hfx]; decide
    rw [dif_neg hnotf, ← hrt, net.scale_root (net.part v), one_mul]

end OMA.P_arxiv_2309_04494

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04494.main := by
  intro V P C K net
  exact OMA.P_arxiv_2309_04494.solve_network net
