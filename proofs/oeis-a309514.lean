import OMAStatements.S_oeis_a309514
import Mathlib

/-!
# A309514: `a(9) = 24816752` is false (`a(9) ≡ 2 (mod 4)`)

Diagonal reflection swaps vertical and horizontal winning crossings (a winning
crossing cannot connect `(0, 0)` to `(8, 8)` because dropping `(0, 0)` gives a
shorter crossing). Reflecting horizontally across column `4` is an involution
on vertical winning crossings whose unique fixed point is the straight column-`4`
crossing `p0`, so the number of vertical winning crossings is odd and `a(9) ≡ 2 (mod 4)`.
-/

namespace OMA.P_oeis_a309514

open OMA.S_oeis_a309514

private instance {n : ℕ} : DecidableRel (@adjacent n) := fun u v => by
  unfold adjacent; infer_instance

private instance {n : ℕ} (u v : Cell n) : Decidable (spans u v) := by
  unfold spans; infer_instance

private def swapCell (x : Cell 9) : Cell 9 := (x.2, x.1)

private def flipCell (x : Cell 9) : Cell 9 := (x.1, x.2.rev)

private def swapPath (p : List (Cell 9)) : List (Cell 9) := p.map swapCell

private def flipPath (p : List (Cell 9)) : List (Cell 9) := p.map flipCell

private def isVert (p : List (Cell 9)) : Bool :=
  match p.head?, p.getLast? with
  | some u, some v => decide (u.1.val = 0 ∧ v.1.val + 1 = 9)
  | _, _ => false

private def p0 : List (Cell 9) :=
  [(0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4)]

private lemma swapCell_invol : ∀ x : Cell 9, swapCell (swapCell x) = x := by decide

private lemma flipCell_invol : ∀ x : Cell 9, flipCell (flipCell x) = x := by decide

private lemma swapCell_inj : Function.Injective swapCell := fun a b h => by
  have := congrArg swapCell h
  simpa [swapCell_invol] using this

private lemma flipCell_inj : Function.Injective flipCell := fun a b h => by
  have := congrArg flipCell h
  simpa [flipCell_invol] using this

private lemma swapPath_invol (p : List (Cell 9)) : swapPath (swapPath p) = p := by
  simp [swapPath, List.map_map, Function.comp_def, swapCell_invol]

private lemma swapPath_inj : Function.Injective swapPath := fun a b h => by
  have := congrArg swapPath h
  simpa [swapPath_invol] using this

private lemma adj_symm (u v : Cell 9) : adjacent v u ↔ adjacent u v := by
  unfold adjacent; omega

private lemma adj_swap (u v : Cell 9) : adjacent u v → adjacent (swapCell u) (swapCell v) := by
  unfold adjacent swapCell; intro h; simp only; omega

private lemma spans_swap (u v : Cell 9) : spans u v → spans (swapCell u) (swapCell v) := by
  unfold spans swapCell; intro h; simp only; omega

private lemma adj_flip (u v : Cell 9) : adjacent u v → adjacent (flipCell u) (flipCell v) := by
  unfold adjacent flipCell
  intro h
  simp only [Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

private lemma spans_flip_vert (u v : Cell 9) :
    u.1.val = 0 ∧ v.1.val + 1 = 9 → spans (flipCell u) (flipCell v) := by
  unfold spans flipCell
  intro h
  left
  exact h

private lemma spans_flip_horiz (u v : Cell 9) :
    u.2.val = 0 ∧ v.2.val + 1 = 9 → spans (flipCell v) (flipCell u) := by
  unfold spans flipCell
  intro h
  right
  simp only [Fin.val_rev]
  omega

private lemma corner_spans : ∀ u v : Cell 9,
    u.1.val = 0 ∧ v.1.val + 1 = 9 → u.2.val = 0 ∧ v.2.val + 1 = 9 →
      u = (0, 0) ∧ v = (8, 8) := by
  intro u v h1 h2
  constructor <;> ext <;> simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.reduceMod] <;> omega

private lemma corner_step : ∀ x : Cell 9, adjacent (0, 0) x → spans x (8, 8) := by decide

private lemma flipCell_fix : ∀ x : Cell 9, flipCell x = x ↔ x.2 = 4 := by decide

private lemma col4_spans (u v : Cell 9) :
    u.2 = 4 → v.2 = 4 → spans u v → u = (0, 4) ∧ v = (8, 4) := by
  unfold spans
  intro hu hv hs
  have hu2 : u.2.val = 4 := congrArg Fin.val hu
  have hv2 : v.2.val = 4 := congrArg Fin.val hv
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor <;> ext <;> simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;> omega
  · omega

private def c4 (k : ℕ) : Cell 9 := (⟨k % 9, Nat.mod_lt _ (by decide)⟩, 4)

private lemma col4_next (k : ℕ) (hk : k ≤ 8) (x : Cell 9) (hx4 : x.2 = 4)
    (hadj : adjacent (c4 k) x) (hprev : 0 < k → x ≠ c4 (k - 1)) :
    k < 8 ∧ x = c4 (k + 1) := by
  rcases x with ⟨r, c⟩
  simp only at hx4
  subst hx4
  unfold adjacent c4 at hadj
  simp only [Nat.mod_eq_of_lt (by omega : k < 9)] at hadj
  have hr : r.val + 1 = k ∨ k + 1 = r.val := by
    rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩
    · simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h2; omega
    · omega
  rcases hr with hr1 | hr2
  · exfalso
    apply hprev (by omega)
    (ext <;> simp [c4, Nat.mod_eq_of_lt (by omega : k - 1 < 9)]); omega
  · refine ⟨by omega, ?_⟩
    (ext <;> simp [c4, Nat.mod_eq_of_lt (by omega : k + 1 < 9)]); omega

private lemma col4_tail :
    ∀ (t : List (Cell 9)) (k : ℕ), k ≤ 8 →
      (∀ x ∈ t, x.2 = 4) →
      (c4 k :: t).Nodup →
      (c4 k :: t).IsChain adjacent →
      (0 < k → c4 (k - 1) ∉ t) →
      (c4 k :: t).getLast? = some (8, 4) →
      c4 k :: t = (List.range (9 - k)).map fun j => c4 (k + j)
  | [], k, hk, _, _, _, _, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff,
      c4, Nat.mod_eq_of_lt (by omega : k < 9), Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hl
    have hk8 : k = 8 := hl.1
    subst hk8
    decide
  | x :: rest, k, hk, ht4, hnod, hch, hprev, hl => by
    rw [List.isChain_cons_cons] at hch
    rw [List.nodup_cons] at hnod
    have hx4 : x.2 = 4 := ht4 x (by simp)
    have hxne : 0 < k → x ≠ c4 (k - 1) := fun hp h =>
      hprev hp (by rw [← h]; exact List.mem_cons_self)
    obtain ⟨hk8, rfl⟩ := col4_next k hk x hx4 hch.1 hxne
    have hprev' : 0 < k + 1 → c4 (k + 1 - 1) ∉ rest := by
      intro _ hmem
      apply hnod.1
      simpa using List.mem_cons_of_mem (c4 (k + 1)) hmem
    have hl' : (c4 (k + 1) :: rest).getLast? = some (8, 4) := by
      simpa [List.getLast?_cons_cons] using hl
    have ih := col4_tail rest (k + 1) (by omega)
      (fun y hy => ht4 y (List.mem_cons_of_mem _ hy)) hnod.2 hch.2 hprev' hl'
    have hrange : (List.range (9 - k)).map (fun j => c4 (k + j)) =
        c4 k :: (List.range (9 - (k + 1))).map (fun j => c4 (k + 1 + j)) := by
      rw [show 9 - k = (9 - (k + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [hrange, ← ih]

private lemma crossing_eq_p0 (p : List (Cell 9)) (hc : crossing p) (h4 : ∀ x ∈ p, x.2 = 4) :
    p = p0 := by
  rcases hc with ⟨hnodup, hchain, u, v, hhead, hlast, hsp⟩
  have hu : u ∈ p := by cases p <;> simp_all
  have hv : v ∈ p := by induction p using List.reverseRecOn <;> simp_all
  obtain ⟨rfl, rfl⟩ := col4_spans u v (h4 u hu) (h4 v hv) hsp
  rcases p with _ | ⟨x0, t⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    change c4 0 :: t = p0
    have ht := col4_tail t 0 (by omega)
      (fun y hy => h4 y (List.mem_cons_of_mem _ hy)) hnodup hchain (fun h => by omega) hlast
    simp only [Nat.zero_add, Nat.sub_zero] at ht
    have hp0 : (List.range 9).map (fun j => c4 j) = p0 := by decide
    exact ht.trans hp0

private lemma winning_p0 : winning p0 := by
  refine ⟨⟨by decide, by decide, (0, 4), (8, 4), rfl, rfl, by decide⟩, ?_⟩
  rintro ⟨q, hcq, hlen, hsub⟩
  have h4p0 : ∀ x ∈ p0, x.2 = 4 := by decide
  have hq : q = p0 := crossing_eq_p0 q hcq (fun x hx => h4p0 x (hsub x hx))
  rw [hq] at hlen
  omega

private lemma crossing_swap {p : List (Cell 9)} (hc : crossing p) : crossing (swapPath p) := by
  rcases hc with ⟨hnod, hch, u, v, hh, hl, hs⟩
  exact ⟨hnod.map swapCell_inj, List.isChain_map_of_isChain swapCell adj_swap hch,
    swapCell u, swapCell v, by simp [swapPath, hh], by simp [swapPath, List.getLast?_map, hl],
    spans_swap u v hs⟩

private lemma winning_swapPath {p : List (Cell 9)} (hw : winning p) : winning (swapPath p) := by
  refine ⟨crossing_swap hw.1, ?_⟩
  rintro ⟨q, hcq, hlen, hsub⟩
  apply hw.2
  refine ⟨swapPath q, crossing_swap hcq, ?_, ?_⟩
  · simpa [swapPath] using hlen
  · intro x hx
    simp only [swapPath, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' := hsub y hy
    simp only [swapPath, List.mem_map] at hy'
    rcases hy' with ⟨z, hz, hzy⟩
    rw [← hzy, swapCell_invol]
    exact hz

private lemma isVert_swap (p : List (Cell 9)) (hw : winning p) :
    isVert (swapPath p) = !isVert p := by
  rcases hw.1 with ⟨hnod, hch, u, v, hh, hl, hsp⟩
  have hhh : (swapPath p).head? = some (swapCell u) := by simp [swapPath, hh]
  have hhl : (swapPath p).getLast? = some (swapCell v) := by simp [swapPath, List.getLast?_map, hl]
  have h_neither : isVert p = false → isVert (swapPath p) = false → False := by
    intro hp hsp'
    simp only [isVert, hh, hl, hhh, hhl, swapCell, decide_eq_false_iff_not, not_and] at hp hsp'
    rcases hsp with h1 | h2
    · exact hp h1.1 h1.2
    · exact hsp' h2.1 h2.2
  have h_both : isVert p = true → isVert (swapPath p) = true → False := by
    intro hp hsp'
    simp only [isVert, hh, hl, hhh, hhl, swapCell, decide_eq_true_eq] at hp hsp'
    obtain ⟨rfl, rfl⟩ := corner_spans u v hp hsp'
    rcases p with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp at hh
    · simp at hh hl
      rw [hh] at hl
      exact absurd hl (by decide)
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [List.isChain_cons_cons] at hch
      rw [List.nodup_cons] at hnod
      apply hw.2
      refine ⟨x1 :: rest, ⟨hnod.2, hch.2, x1, (8, 8), rfl, ?_, corner_step x1 hch.1⟩, ?_, ?_⟩
      · simpa [List.getLast?_cons_cons] using hl
      · simp
      · intro y hy; exact List.mem_cons_of_mem _ hy
  cases h1 : isVert p <;> cases h2 : isVert (swapPath p)
  · exact absurd h2 (fun h => h_neither h1 h)
  · rfl
  · rfl
  · exact absurd h2 (fun h => h_both h1 h)

private lemma crossing_flip_vert {p : List (Cell 9)} (hc : crossing p) (hv : isVert p = true) :
    crossing (flipPath p) ∧ isVert (flipPath p) = true := by
  rcases hc with ⟨hnod, hch, u, v, hh, hl, _⟩
  simp only [isVert, hh, hl, decide_eq_true_eq] at hv
  have hhh : (flipPath p).head? = some (flipCell u) := by simp [flipPath, hh]
  have hhl : (flipPath p).getLast? = some (flipCell v) := by simp [flipPath, List.getLast?_map, hl]
  refine ⟨⟨hnod.map flipCell_inj, List.isChain_map_of_isChain flipCell adj_flip hch,
    flipCell u, flipCell v, hhh, hhl, spans_flip_vert u v hv⟩, ?_⟩
  simp only [isVert, hhh, hhl, flipCell, decide_eq_true_eq]
  exact hv

private lemma winning_flip_vert {p : List (Cell 9)} (hw : winning p) (hv : isVert p = true) :
    winning (flipPath p) ∧ isVert (flipPath p) = true := by
  obtain ⟨hcf, hvf⟩ := crossing_flip_vert hw.1 hv
  refine ⟨⟨hcf, ?_⟩, hvf⟩
  rintro ⟨q, ⟨qnod, qch, u, v, qhh, qhl, qsp⟩, qlen, qsub⟩
  have qin : ∀ x ∈ flipPath q, x ∈ p := by
    intro x hx
    simp only [flipPath, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' := qsub y hy
    simp only [flipPath, List.mem_map] at hy'
    rcases hy' with ⟨z, hz, hzy⟩
    rw [← hzy, flipCell_invol]
    exact hz
  rcases qsp with hqv | hqh
  · apply hw.2
    have ⟨hcq, _⟩ := crossing_flip_vert ⟨qnod, qch, u, v, qhh, qhl, Or.inl hqv⟩
      (by simp [isVert, qhh, qhl, hqv])
    exact ⟨flipPath q, hcq, by simpa [flipPath] using qlen, qin⟩
  · apply hw.2
    refine ⟨(flipPath q).reverse, ?_, ?_, ?_⟩
    · refine ⟨List.nodup_reverse.mpr (qnod.map flipCell_inj), ?_, flipCell v, flipCell u, ?_, ?_,
        spans_flip_horiz u v hqh⟩
      · rw [List.isChain_reverse]
        exact List.isChain_map_of_isChain flipCell
          (fun a b hab => (adj_symm (flipCell b) (flipCell a)).mp (adj_flip a b hab)) qch
      · simp [flipPath, List.head?_reverse, List.getLast?_map, qhl]
      · simp [flipPath, List.getLast?_reverse, qhh]
    · simpa [flipPath] using qlen
    · intro x hx
      rw [List.mem_reverse] at hx
      exact qin x hx

private lemma map_eq_self_mem {α : Type*} {f : α → α} :
    ∀ l : List α, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, hx => by simp at hx
  | a :: t, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact map_eq_self_mem t h.2 x hxt

private lemma flipPath_eq_self_iff {p : List (Cell 9)} (hw : winning p) :
    flipPath p = p ↔ p = p0 := by
  constructor
  · intro hfp
    have h4 : ∀ x ∈ p, x.2 = 4 :=
      fun x hx => (flipCell_fix x).mp (map_eq_self_mem p hfp x hx)
    exact crossing_eq_p0 p hw.1 h4
  · rintro rfl
    decide

private lemma card_mod_two_of_invol {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ S : Finset α, S.card ≤ n →
      ∀ f : α → α, (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) →
        S.card % 2 = (S.filter (fun x => f x = x)).card % 2 := by
  induction n with
  | zero =>
    intro S hS f _ _
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hS)]
    simp
  | succ n ih =>
    intro S hS f hf hinv
    by_cases hfix : ∃ x ∈ S, f x ≠ x
    · rcases hfix with ⟨x, hx, hne⟩
      have hfx : f x ∈ S := hf x hx
      let S' := (S.erase x).erase (f x)
      have hfx_in : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard : S'.card + 2 = S.card := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_in
        omega
      have hf' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy_er : y ∈ S.erase x := (Finset.mem_erase.mp hy).2
        have hy2 : y ≠ x := (Finset.mem_erase.mp hy_er).1
        have hyS : y ∈ S := (Finset.mem_erase.mp hy_er).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hf y hyS⟩⟩
        · intro h; apply hy2; have := congrArg f h; rw [hinv y hyS, hinv x hx] at this; exact this
        · intro h; apply hy1; have := congrArg f h; rw [hinv y hyS] at this; exact this
      have hinv' : ∀ y ∈ S', f (f y) = y :=
        fun y hy => hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hfil : S'.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
        ext y
        simp only [Finset.mem_filter, S', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hyS⟩, hfy⟩; exact ⟨hyS, hfy⟩
        · rintro ⟨hyS, hfy⟩
          refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
          · intro h; apply hne; rw [h] at hfy; rw [hinv x hx] at hfy; exact hfy.symm
          · intro h; apply hne; rw [h] at hfy; exact hfy
      have ihS := ih S' (by omega) f hf' hinv'
      rw [hfil] at ihS
      omega
    · push Not at hfix
      have hfil : S.filter (fun x => f x = x) = S := Finset.filter_eq_self.mpr hfix
      rw [hfil]

end OMA.P_oeis_a309514

open OMA.S_oeis_a309514 OMA.P_oeis_a309514 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309514.main) := by
  classical
  rintro ⟨_, _, _, h9, _⟩
  let W : Set (List (Cell 9)) := {p : List (Cell 9) | winning p}
  have hW : W.Finite := by
    by_contra hinf
    have hzero : a 9 = 0 := Set.Infinite.ncard hinf
    rw [hzero] at h9
    norm_num at h9
  let F := hW.toFinset
  have hmemF : ∀ p, p ∈ F ↔ winning p := fun p => hW.mem_toFinset
  have hFcard : F.card = 24816752 := by
    rw [← Set.ncard_eq_toFinset_card W hW]
    exact h9
  let FV := F.filter (fun p => isVert p = true)
  let FH := F.filter (fun p => isVert p = false)
  have hFpart : F.card = FV.card + FH.card := by
    have hd : Disjoint FV FH := Finset.disjoint_filter.mpr fun p _ h1 h2 => by simp_all
    have hu : FV ∪ FH = F := by
      ext p
      simp only [FV, FH, Finset.mem_union, Finset.mem_filter]
      cases hv : isVert p <;> simp
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hFH : FH = FV.image swapPath := by
    ext p
    simp only [FH, FV, Finset.mem_image, Finset.mem_filter, hmemF]
    constructor
    · rintro ⟨hp, hnv⟩
      refine ⟨swapPath p, ⟨winning_swapPath hp, ?_⟩, swapPath_invol p⟩
      rw [isVert_swap p hp, hnv]
      rfl
    · rintro ⟨q, ⟨hq, hqv⟩, rfl⟩
      refine ⟨winning_swapPath hq, ?_⟩
      rw [isVert_swap q hq, hqv]
      rfl
  have hFHcard : FH.card = FV.card := by
    rw [hFH, Finset.card_image_of_injective FV swapPath_inj]
  have hmod := card_mod_two_of_invol FV.card FV le_rfl flipPath
    (fun p hp => by
      simp only [FV, Finset.mem_filter, hmemF] at hp ⊢
      exact winning_flip_vert hp.1 hp.2)
    (fun p _ => by simp [flipPath, List.map_map, Function.comp_def, flipCell_invol])
  have hfix : FV.filter (fun p => flipPath p = p) = {p0} := by
    ext p
    simp only [FV, Finset.mem_filter, Finset.mem_singleton, hmemF]
    constructor
    · rintro ⟨⟨hp, _⟩, hfp⟩
      exact (flipPath_eq_self_iff hp).mp hfp
    · rintro rfl
      exact ⟨⟨winning_p0, by decide⟩, by decide⟩
  rw [hfix, Finset.card_singleton] at hmod
  omega
