import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
Maximize the crossing coloring over the two automorphism groups, in row order.
The first three comparisons prefer the pinned colors, so the maximum stays in
the same case. At crossings 3, 16, and 96, split the remaining
model space into four cases according to the colors.

The clique and symmetry encoding is adapted from the merged reduction
`RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1`.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private def HasClique (n mask : Nat) (rows : Fin n → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private lemma cliquesAux_spec (mask : Nat) (c : Bool) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ b ∈ acc, a < b → edgeBit mask a b = c) →
      ∀ L ∈ cliquesAux mask c k rem start acc,
        L.length = acc.length + k ∧
        L.Pairwise (· < ·) ∧
        (∀ x ∈ L, x < start + rem) ∧
        (∀ a ∈ L, ∀ b ∈ L, a < b → edgeBit mask a b = c)
  | rem, 0, start, acc, hlt, hpw, hedge, L, hL => by
    simp only [cliquesAux, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr (hpw.imp (fun h => h))
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro a ha b hb hab
      rw [List.mem_reverse] at ha hb
      exact hedge a ha b hb hab
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [cliquesAux] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hedge, L, hL => by
    unfold cliquesAux at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hall
        have hall' : ∀ prev ∈ acc, edgeBit mask prev start = c := by
          intro prev hp
          exact beq_iff_eq.mp (List.all_eq_true.mp hall prev hp)
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hedge' : ∀ a ∈ start :: acc, ∀ b ∈ start :: acc, a < b → edgeBit mask a b = c := by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := hlt b hb'; omega
          · exact hall' a ha'
          · exact hedge a ha' b hb' hab
        have hres := cliquesAux_spec mask c rem k (start + 1) (start :: acc) hlt' hpw' hedge' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := cliquesAux_spec mask c rem (k + 1) (start + 1) acc hlt' hpw hedge L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private lemma testBit_rowBits (i : Nat) (T : List Nat) (w : Nat) :
    (rowBits i T).testBit w = true ↔ ∃ j ∈ T, i * 16 + j = w := by
  induction T with
  | nil => simp [rowBits]
  | cons j js ih =>
    simp [rowBits, Nat.testBit_or, testBit_bit, ih]
private lemma testBit_crossBits (S T : List Nat) (w : Nat) :
    (crossBits S T).testBit w = true ↔ ∃ i ∈ S, ∃ j ∈ T, i * 16 + j = w := by
  induction S with
  | nil => simp [crossBits]
  | cons i is ih =>
    simp [crossBits, Nat.testBit_or, testBit_rowBits, ih]
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩
private lemma ramseyColorClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) (c : Bool) (sizes : List (Nat × Nat))
    (hsizes : ∀ p ∈ sizes, p.1 + p.2 = if c then 4 else 5) :
    ∀ cl ∈ ramseyColorClauses n mask c sizes, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyColorClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨⟨sl, tl⟩, hst, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨S, hS, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨T, hT, rfl⟩
  have hSspec := cliquesAux_spec mask c n sl 0 [] (by simp) (by simp) (by simp) S hS
  have hTspec := cliquesAux_spec g16Mask c 16 tl 0 [] (by simp) (by simp) (by simp) T hT
  have hSlt : ∀ x ∈ S, x < n := by simpa using hSspec.2.2.1
  have hTlt : ∀ x ∈ T, x < 16 := by simpa using hTspec.2.2.1
  obtain ⟨s, hscard, hsmem⟩ := list_to_finset_fin hSspec.2.1 hSlt
  obtain ⟨t, htcard, htmem⟩ := list_to_finset_fin hTspec.2.1 hTlt
  have hcard : s.card + t.card = if c then 4 else 5 := by
    rw [hscard, htcard, hSspec.1, hTspec.1]
    simpa using hsizes (sl, tl) hst
  have hsEdge : ∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c := by
    intro i hi j hj hij
    exact hSspec.2.2.2 i.val ((hsmem i).mp hi) j.val ((hsmem j).mp hj) hij
  have htEdge : ∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c := by
    intro i hi j hj hij
    exact hTspec.2.2.2 i.val ((htmem i).mp hi) j.val ((htmem j).mp hj) hij
  have hNotAll : ¬ (∀ i ∈ s, ∀ j ∈ t, rows i j = c) := fun hcross =>
    hNo ⟨c, s, t, hcard, hsEdge, htEdge, hcross⟩
  push Not at hNotAll
  obtain ⟨i, hi, j, hj, hne⟩ := hNotAll
  have hbit : (crossBits S T).testBit (i.val * 16 + j.val) = true :=
    (testBit_crossBits S T _).mpr ⟨i.val, (hsmem i).mp hi, j.val, (htmem j).mp hj, rfl⟩
  have hbelow : ∀ v, (crossBits S T).testBit v = true → v < n * 16 := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := (testBit_crossBits S T v).mp hv
    have hx' := hSlt x hx
    have hy' := hTlt y hy
    omega
  cases c
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inl ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · exact (hne h).elim
      · rfl
    · intro v hv
      rcases hv with h1 | h2
      · exact hbelow v h1
      · simp at h2
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inr ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · rfl
      · exact (hne h).elim
    · intro v hv
      rcases hv with h1 | h2
      · simp at h1
      · exact hbelow v h2
private lemma ramseyClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) :
    ∀ cl ∈ ramseyClauses n mask, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyClauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · exact ramseyColorClauses_sound ha hNo true _ (by decide) cl h1
  · exact ramseyColorClauses_sound ha hNo false _ (by decide) cl h2
private def IsAuto (n mask : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ i j : Fin n, i ≠ j → symEdge mask (p i).val (p j).val = symEdge mask i.val j.val
private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩
private lemma isAuto_comp {n mask : Nat} {p q : Fin n → Fin n}
    (hp : IsAuto n mask p) (hq : IsAuto n mask q) : IsAuto n mask (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun i j hij => by
    show symEdge mask (p (q i)).val (p (q j)).val = symEdge mask i.val j.val
    rw [hp.2 (q i) (q j) (fun h => hij (hq.1 h)), hq.2 i j hij]⟩
private lemma hasClique_of_auto {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {al : Fin n → Fin n} {ag : Fin 16 → Fin 16}
    (hal : IsAuto n mask al) (hag : IsAuto 16 g16Mask ag)
    (h : HasClique n mask (fun i j => rows (al i) (ag j))) :
    HasClique n mask rows := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := h
  refine ⟨c, s.image al, t.image ag, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hal.1, Finset.card_image_of_injective _ hag.1]
    exact hcard
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit mask (al i).val (al j).val = symEdge mask (al i).val (al j).val := by
      simp [symEdge, show (al i).val < (al j).val from hxy]
    rw [h1, hal.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using hs i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using hs j hj i hi hji
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit g16Mask (ag i).val (ag j).val = symEdge g16Mask (ag i).val (ag j).val := by
      simp [symEdge, show (ag i).val < (ag j).val from hxy]
    rw [h1, hag.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using ht i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using ht j hj i hi hji
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hcross i hi j hj
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => (List.range 16).map (fun j => (i, j)))
private lemma mem_colOrderNat {n : Nat} {p : Nat × Nat} (hp : p ∈ colOrderNat n) :
    p.1 < n ∧ p.2 < 16 := by
  unfold colOrderNat at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨i, hi, hp1⟩
  rw [List.mem_map] at hp1
  rcases hp1 with ⟨j, hj, rfl⟩
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
private def flipPin (i j : Nat) : Bool := (i == 0) && (j == 2)

private def prefer (i j : Nat) (b : Bool) : Bool := if flipPin i j then !b else b

private theorem orientedComparison (flip x y : Bool)
    (h : (if flip then !y else y) = true → (if flip then !x else x) = true) :
    (if flip then x else y) = true → (if flip then y else x) = true := by
  cases flip <;> cases x <;> cases y <;> simp_all

private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if prefer i j (r i j) then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases h : prefer i j (r i j) <;> simp [h] <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    prefer i j (r2 i j) = true → prefer i j (r1 i j) = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : prefer i j (r1 i j)
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl
private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega
private def extendRows (n : Nat) (rows : Fin n → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < n ∧ j < 16 then rows ⟨i, h.1⟩ ⟨j, h.2⟩ else false
private lemma exists_lexmax_orbit (n mask : Nat) (rows : Fin n → Fin 16 → Bool) :
    ∃ rows' : Fin n → Fin 16 → Bool,
      (HasClique n mask rows' → HasClique n mask rows) ∧
      lexValNat (extendRows n rows) (colOrderNat n) ≤ lexValNat (extendRows n rows') (colOrderNat n) ∧
      ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
        IsAuto n mask al → IsAuto 16 g16Mask ag →
        lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
        lexValNat (extendRows n rows') (colOrderNat n) := by
  classical
  let S : Finset ((Fin n → Fin n) × (Fin 16 → Fin 16)) :=
    Finset.univ.filter (fun p => IsAuto n mask p.1 ∧ IsAuto 16 g16Mask p.2)
  have hne : S.Nonempty := ⟨(id, id), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩⟩
  let f : ((Fin n → Fin n) × (Fin 16 → Fin 16)) → Nat :=
    fun p => lexValNat (extendRows n (fun i j => rows (p.1 i) (p.2 j))) (colOrderNat n)
  obtain ⟨⟨al0, ag0⟩, hmem, hmax⟩ := Finset.exists_max_image S f hne
  have hauto0 : IsAuto n mask al0 ∧ IsAuto 16 g16Mask ag0 := (Finset.mem_filter.mp hmem).2
  refine ⟨fun i j => rows (al0 i) (ag0 j), fun hc => hasClique_of_auto hauto0.1 hauto0.2 hc, ?_, ?_⟩
  · simpa only [f, id_eq] using hmax (id, id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩)
  intro al ag hal hag
  have h1 : IsAuto n mask (al0 ∘ al) := isAuto_comp hauto0.1 hal
  have h2 : IsAuto 16 g16Mask (ag0 ∘ ag) := isAuto_comp hauto0.2 hag
  have hmem' : (al0 ∘ al, ag0 ∘ ag) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  exact hmax (al0 ∘ al, ag0 ∘ ag) hmem'
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all (fun i =>
    decide (getAt p i < n) &&
    (List.range n).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)))
private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  unfold checkAuto at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1
private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    unfold checkAuto at hc
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (if flipPin i j then (v, u) else (u, v)) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'
private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩
private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]
private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp
private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)
private lemma symChainClauses_sound {n : Nat} {al ag : List Nat}
    (hal : ∀ i < n, getAt al i < n) (hag : ∀ j < 16, getAt ag j < 16)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      n * 16 ≤ nv →
      (∀ (i : Nat) (j : Nat), i < n → j < 16 →
        a (i * 16 + j) = r1 i j ∧ a (getAt al i * 16 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < n ∧ p.2 < 16) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ n * 16 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux al ag L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < n ∧ j < 16 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < n ∧ p.2 < 16 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set x := i * 16 + j
      set y := getAt al i * 16 + getAt ag j
      have hx_lt : x < n * 16 := by have := hij.1; have := hij.2; omega
      have hy_lt : y < n * 16 := by
        have := hal i hij.1; have := hag j hij.2; omega
      have hax : a x = r1 i j := (ha i j hij.1 hij.2).1
      have hay : a y = r2 i j := (ha i j hij.1 hij.2).2
      by_cases hxy : x = y
      · simp only [beq_iff_eq, hxy, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hax, ← hay, hxy]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        let u := if flipPin i j then y else x
        let v := if flipPin i j then x else y
        have pair : (if flipPin i j then (y, x) else (x, y)) = (u, v) := by
          by_cases h : flipPin i j = true <;> simp [h, u, v]
        rw [pair]
        have hu_lt : u < n * 16 := by by_cases h : flipPin i j = true <;> simp [h, u, *]
        have hv_lt : v < n * 16 := by by_cases h : flipPin i j = true <;> simp [h, v, *]
        have huv : u ≠ v := by by_cases h : flipPin i j = true <;> simp [h, u, v, hxy, Ne.symm hxy]
        have orientation (hp : prefOk = true) : a v = true → a u = true := by
          have hg := lexValNat_head_ge (hlex hp)
          change prefer i j (r2 i j) = true → prefer i j (r1 i j) = true at hg
          rw [← hax, ← hay] at hg
          have step := orientedComparison (flipPin i j) (a x) (a y) hg
          by_cases h : flipPin i j = true <;> simpa [h, u, v] using step
        have same (hEq : a u = a v) : r1 i j = r2 i j := by
          rw [← hax, ← hay]
          by_cases h : flipPin i j = true
          · simpa [h, u, v] using hEq.symm
          · simpa [h, u, v] using hEq
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], orientation hpok hrv⟩⟩
        cases htail : diffPairsAux al ag rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < n → j' < 16 →
              a1 (i' * 16 + j') = r1 i' j' ∧ a1 (getAt al i' * 16 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : i' * 16 + j' < nv := by omega
            have h2 : getAt al i' * 16 + getAt ag j' < nv := by
              have := hal i' hi'; have := hag j' hj'; omega
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (same hp'.2)
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3
private lemma symClausesAux_sound {n mask : Nat}
    {rows : Fin n → Fin 16 → Bool}
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
      IsAuto n mask al → IsAuto 16 g16Mask ag →
      lexValNat (extendRows n (fun i j => rows (al i) (ag j))) (colOrderNat n) ≤
      lexValNat (extendRows n rows) (colOrderNat n))
    {autsL autsG : List (List Nat)}
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      n * 16 ≤ nv →
      (∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) →
      (∀ sp ∈ specs, sp.1 < autsL.length ∧ sp.2.1 < autsG.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux n autsL autsG specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsL.length ∧ s.2.1 < autsG.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsL.getD ai [] ∈ autsL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have hag_mem : autsG.getD gi [] ∈ autsG := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAuto n mask (autsL.getD ai []) = true :=
      List.all_eq_true.mp hAutsL _ hal_mem
    have hag_chk : checkAuto 16 g16Mask (autsG.getD gi []) = true :=
      List.all_eq_true.mp hAutsG _ hag_mem
    let alFn : Fin n → Fin n := fun i => ⟨getAt (autsL.getD ai []) i.val, checkAuto_lt hal_chk i.isLt⟩
    let agFn : Fin 16 → Fin 16 := fun j => ⟨getAt (autsG.getD gi []) j.val, checkAuto_lt hag_chk j.isLt⟩
    have hlex1 := hLex alFn agFn (checkAuto_isAuto hal_chk) (checkAuto_isAuto hag_chk)
    have ha_ext : ∀ i j, i < n → j < 16 →
        a (i * 16 + j) = extendRows n rows i j ∧
        a (getAt (autsL.getD ai []) i * 16 + getAt (autsG.getD gi []) j) =
          extendRows n (fun i' j' => rows (alFn i') (agFn j')) i j := by
      intro i j hi hj
      constructor
      · simp [extendRows, hi, hj, ha ⟨i, hi⟩ ⟨j, hj⟩]
      · simp only [extendRows, hi, hj, and_self, ↓reduceDIte]
        exact ha (alFn ⟨i, hi⟩) (agFn ⟨j, hj⟩)
    have hchain := symChainClauses_sound
      (fun i hi => checkAuto_lt hal_chk hi)
      (fun j hj => checkAuto_lt hag_chk hj)
      (colOrderNat n) d none nv a true hnv ha_ext
      (fun p hp => mem_colOrderNat hp)
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsL.getD ai []) (autsG.getD gi []) (colOrderNat n) d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i : Fin n) (j : Fin 16), a1 (i.val * 16 + j.val) = rows i j := by
      intro i j
      have hlt : i.val * 16 + j.val < nv := by have := i.isLt; have := j.isLt; omega
      rw [ha1_agree _ hlt, ha i j]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2
private theorem unitT (a : Nat → Bool) (v : Nat) (h : a v = true) : validCl a (2 ^ v, 0) := by
  unfold validCl
  exact ⟨Nat.and_zero _, v, Or.inl ⟨Nat.testBit_two_pow_self, h⟩⟩
private theorem unitF (a : Nat → Bool) (v : Nat) (h : a v = false) : validCl a (0, 2 ^ v) := by
  unfold validCl
  exact ⟨Nat.zero_and _, v, Or.inr ⟨Nat.testBit_two_pow_self, h⟩⟩
private theorem nil_ok (a : Nat → Bool) : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl :=
  fun _ h => absurd h List.not_mem_nil
private theorem cons_ok (a : Nat → Bool) (c : Nat × Nat) (L : List (Nat × Nat)) (hc : validCl a c)
    (hL : ∀ cl ∈ L, validCl a cl) : ∀ cl ∈ c :: L, validCl a cl := by
  intro cl hcl
  rcases List.mem_cons.mp hcl with h | h
  · rw [h]; exact hc
  · exact hL cl h
private theorem app_ok (a : Nat → Bool) (L1 L2 : List (Nat × Nat)) (h1 : ∀ cl ∈ L1, validCl a cl)
    (h2 : ∀ cl ∈ L2, validCl a cl) : ∀ cl ∈ L1 ++ L2, validCl a cl := by
  intro cl hcl
  rcases List.mem_append.mp hcl with h | h
  · exact h1 cl h
  · exact h2 cl h

private def autsL : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1],
  [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4],
  [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]
]

private def autsG : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13],
  [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]
]

private def lexSpecs : List (Nat × Nat × Nat) := [
  (0, 1, 16), (0, 2, 16), (0, 3, 16), (0, 4, 16), (0, 5, 16), (0, 6, 16),
  (0, 7, 16), (1, 0, 16), (1, 1, 16), (1, 2, 16), (1, 3, 16), (1, 4, 16),
  (1, 5, 16), (1, 6, 16), (1, 7, 16), (2, 0, 16), (2, 1, 16), (2, 2, 16),
  (2, 3, 16), (2, 4, 16), (2, 5, 16), (2, 6, 16), (2, 7, 16), (3, 0, 16),
  (3, 1, 16), (3, 2, 16), (3, 3, 16), (3, 4, 16), (3, 5, 16), (3, 6, 16),
  (3, 7, 16), (4, 0, 16), (4, 1, 16), (4, 2, 16), (4, 3, 16), (4, 4, 16),
  (4, 5, 16), (4, 6, 16), (4, 7, 16), (5, 0, 16), (5, 1, 16), (5, 2, 16),
  (5, 3, 16), (5, 4, 16), (5, 5, 16), (5, 6, 16), (5, 7, 16), (6, 0, 16),
  (6, 1, 16), (6, 2, 16), (6, 3, 16), (6, 4, 16), (6, 5, 16), (6, 6, 16),
  (6, 7, 16), (7, 0, 16), (7, 1, 16), (7, 2, 16), (7, 3, 16), (7, 4, 16),
  (7, 5, 16), (7, 6, 16), (7, 7, 16), (8, 0, 16), (8, 1, 16), (8, 2, 16),
  (8, 3, 16), (8, 4, 16), (8, 5, 16), (8, 6, 16), (8, 7, 16), (9, 0, 16),
  (9, 1, 16), (9, 2, 16), (9, 3, 16), (9, 4, 16), (9, 5, 16), (9, 6, 16),
  (9, 7, 16), (10, 0, 16), (10, 1, 16), (10, 2, 16), (10, 3, 16), (10, 4, 16),
  (10, 5, 16), (10, 6, 16), (10, 7, 16), (11, 0, 16), (11, 1, 16), (11, 2, 16),
  (11, 3, 16), (11, 4, 16), (11, 5, 16), (11, 6, 16), (11, 7, 16), (12, 0, 16),
  (12, 1, 16), (12, 2, 16), (12, 3, 16), (12, 4, 16), (12, 5, 16), (12, 6, 16),
  (12, 7, 16), (13, 0, 16), (13, 1, 16), (13, 2, 16), (13, 3, 16), (13, 4, 16),
  (13, 5, 16), (13, 6, 16), (13, 7, 16), (14, 0, 16), (14, 1, 16), (14, 2, 16),
  (14, 3, 16), (14, 4, 16), (14, 5, 16), (14, 6, 16), (14, 7, 16), (15, 0, 16),
  (15, 1, 16), (15, 2, 16), (15, 3, 16), (15, 4, 16), (15, 5, 16), (15, 6, 16),
  (15, 7, 16)
]

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def fullF : List (Nat × Nat) :=
  ramseyClauses 8 59186376 ++ symClausesAux 8 autsL autsG lexSpecs 128

private def unpackClause : Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, acc => acc
  | fuel + 1, word, acc =>
    if word = 0 then acc else
      let lit := word &&& 8191
      let flag := 1 <<< ((lit >>> 1) - 1)
      let next := if lit &&& 1 = 0 then (acc.1 ||| flag, acc.2) else (acc.1, acc.2 ||| flag)
      unpackClause fuel (word >>> 13) next

private def clauses0 : List Nat := [
  0x4c00a003, 0x6400a003, 0x54012003, 0x5c012003,
  0x7c01a005, 0x84022005, 0x8403e005, 0x8401e009,
  0x6c022009, 0x84022009, 0x6c01a00b, 0x6c02200b,
  0x7402200b, 0x6c02e00b, 0x5401e00d, 0x6c02a00d,
  0x7402a00f, 0x8403a00f, 0x7c036017, 0xcc04a023,
  0xe404a023, 0xdc04e023, 0xe404e023, 0xd4052023,
  0xdc052023, 0xd4066023, 0xdc066023, 0xe406a023,
  0xcc05a025, 0xfc05a025, 0xe4062025, 0x104062025,
  0x104066025, 0xfc072025, 0x10407e025, 0xdc056027,
  0xf4056027, 0xf405e027, 0xfc05e027, 0xfc06e027,
  0xf4072027, 0xfc072027, 0xd405e029, 0x10405e029,
  0xec062029, 0x104062029, 0xec06a029, 0xec06e029,
  0x10406e029, 0xcc05a02b, 0xec05a02b, 0xec06202b,
  0xf406202b, 0xdc06602b, 0xf406602b, 0xec06e02b,
  0xd405e02d, 0xfc05e02d, 0xd406602d, 0xec06a02d,
  0xfc07602d, 0xf406a02f, 0x10407a02f, 0x10407e02f,
  0xec072031, 0xf4072031, 0x10407a031, 0xf406a033,
  0x10406e033, 0x10407a033, 0xec072035, 0xf4072035,
  0xfc076037, 0x10407e037, 0xfc076039, 0x14c08a043,
  0x16408a043, 0x15c08e043, 0x16408e043, 0x154092043,
  0x15c092043, 0x1540a6043, 0x15c0a6043, 0x1640aa043,
  0x14c09a045, 0x17c09a045, 0x1640a2045, 0x1840a2045,
  0x1840a6045, 0x17c0b2045, 0x1840be045, 0x15c096047,
  0x174096047, 0x17409e047, 0x17c09e047, 0x17c0ae047
]

private def clauses1 : List Nat := [
  0x1740b2047, 0x17c0b2047, 0x15409e049, 0x18409e049,
  0x16c0a2049, 0x1840a2049, 0x16c0aa049, 0x16c0ae049,
  0x1840ae049, 0x14c09a04b, 0x16c09a04b, 0x16c0a204b,
  0x1740a204b, 0x15c0a604b, 0x1740a604b, 0x16c0ae04b,
  0x15409e04d, 0x17c09e04d, 0x1540a604d, 0x16c0aa04d,
  0x17c0b604d, 0x1740aa04f, 0x1840ba04f, 0x1840be04f,
  0x16c0b2051, 0x1740b2051, 0x1840ba051, 0x1740aa053,
  0x1840ae053, 0x1840ba053, 0x16c0b2055, 0x1740b2055,
  0x17c0b6057, 0x1840be057, 0x17c0b6059, 0x1e40ca063,
  0x1dc0ce063, 0x1e40ce063, 0x1d40e6063, 0x1dc0e6063,
  0x1e40ea063, 0x1cc0da065, 0x1fc0da065, 0x1e40e2065,
  0x2040e2065, 0x2040e6065, 0x1fc0f2065, 0x2040fe065,
  0x1dc0d6067, 0x1f40d6067, 0x1f40de067, 0x1fc0de067,
  0x1fc0ee067, 0x1f40f2067, 0x1fc0f2067, 0x1d40de069,
  0x2040de069, 0x1ec0e2069, 0x2040e2069, 0x1ec0ea069,
  0x1ec0ee069, 0x2040ee069, 0x1cc0da06b, 0x1ec0da06b,
  0x1ec0e206b, 0x1f40e206b, 0x1dc0e606b, 0x1f40e606b,
  0x1ec0ee06b, 0x1d40de06d, 0x1fc0de06d, 0x1d40e606d,
  0x1ec0ea06d, 0x1fc0f606d, 0x1f40ea06f, 0x2040fa06f,
  0x2040fe06f, 0x1ec0f2071, 0x1f40f2071, 0x2040fa071,
  0x1f40ea073, 0x2040ee073, 0x2040fa073, 0x1ec0f2075,
  0x1f40f2075, 0x1fc0f6077, 0x2040fe077, 0x1fc0f6079,
  0x25c10e083, 0x26410e083, 0x254126083, 0x25c126083,
  0x26412a083, 0x24c11a085, 0x27c11a085, 0x264122085
]

private def clauses2 : List Nat := [
  0x284122085, 0x284126085, 0x27c132085, 0x28413e085,
  0x25c116087, 0x274116087, 0x27411e087, 0x27c11e087,
  0x27c12e087, 0x274132087, 0x27c132087, 0x25411e089,
  0x28411e089, 0x26c122089, 0x284122089, 0x26c12a089,
  0x26c12e089, 0x28412e089, 0x24c11a08b, 0x26c11a08b,
  0x26c12208b, 0x27412208b, 0x25c12608b, 0x27412608b,
  0x26c12e08b, 0x25411e08d, 0x27c11e08d, 0x25412608d,
  0x26c12a08d, 0x27c13608d, 0x27412a08f, 0x28413a08f,
  0x28413e08f, 0x26c132091, 0x274132091, 0x28413a091,
  0x27412a093, 0x28412e093, 0x28413a093, 0x26c132095,
  0x274132095, 0x27c136097, 0x28413e097, 0x27c136099,
  0x2e414a0a3, 0x2dc14e0a3, 0x2e414e0a3, 0x2d41520a3,
  0x2dc1520a3, 0x2d41660a3, 0x2dc1660a3, 0x2e416a0a3,
  0x2cc15a0a5, 0x2fc15a0a5, 0x2e41620a5, 0x3041620a5,
  0x3041660a5, 0x2fc1720a5, 0x30417e0a5, 0x2dc1560a7,
  0x2f41560a7, 0x2f415e0a7, 0x2fc15e0a7, 0x2fc16e0a7,
  0x2f41720a7, 0x2fc1720a7, 0x2d415e0a9, 0x30415e0a9,
  0x2ec1620a9, 0x3041620a9, 0x2ec16a0a9, 0x2ec16e0a9,
  0x30416e0a9, 0x2cc15a0ab, 0x2ec15a0ab, 0x2ec1620ab,
  0x2f41620ab, 0x2dc1660ab, 0x2f41660ab, 0x2ec16e0ab,
  0x2d415e0ad, 0x2fc15e0ad, 0x2d41660ad, 0x2ec16a0ad,
  0x2fc1760ad, 0x2f416a0af, 0x30417a0af, 0x30417e0af,
  0x2ec1720b1, 0x2f41720b1, 0x30417a0b1, 0x2f416a0b3,
  0x30416e0b3, 0x30417a0b3, 0x2ec1720b5, 0x2f41720b5
]

private def clauses3 : List Nat := [
  0x2fc1760b7, 0x30417e0b7, 0x2fc1760b9, 0x34c18a0c3,
  0x36418a0c3, 0x35c18e0c3, 0x36418e0c3, 0x3541920c3,
  0x35c1920c3, 0x3541a60c3, 0x35c1a60c3, 0x3641aa0c3,
  0x34c19a0c5, 0x37c19a0c5, 0x3641a20c5, 0x3841a20c5,
  0x3841a60c5, 0x37c1b20c5, 0x3841be0c5, 0x35c1960c7,
  0x3741960c7, 0x37419e0c7, 0x37c19e0c7, 0x37c1ae0c7,
  0x3741b20c7, 0x37c1b20c7, 0x35419e0c9, 0x38419e0c9,
  0x36c1a20c9, 0x3841a20c9, 0x36c1aa0c9, 0x36c1ae0c9,
  0x3841ae0c9, 0x34c19a0cb, 0x36c19a0cb, 0x36c1a20cb,
  0x3741a20cb, 0x35c1a60cb, 0x3741a60cb, 0x36c1ae0cb,
  0x35419e0cd, 0x37c19e0cd, 0x3541a60cd, 0x36c1aa0cd,
  0x37c1b60cd, 0x3741aa0cf, 0x3841ba0cf, 0x3841be0cf,
  0x36c1b20d1, 0x3741b20d1, 0x3841ba0d1, 0x3741aa0d3,
  0x3841ae0d3, 0x3841ba0d3, 0x36c1b20d5, 0x3741b20d5,
  0x37c1b60d7, 0x3841be0d7, 0x37c1b60d9, 0x3cc1ca0e3,
  0x3e41ca0e3, 0x3dc1ce0e3, 0x3e41ce0e3, 0x3d41d20e3,
  0x3dc1d20e3, 0x3d41e60e3, 0x3dc1e60e3, 0x3e41ea0e3,
  0x3cc1da0e5, 0x3fc1da0e5, 0x3e41e20e5, 0x4041e20e5,
  0x4041e60e5, 0x3fc1f20e5, 0x4041fe0e5, 0x3dc1d60e7,
  0x3f41d60e7, 0x3f41de0e7, 0x3fc1de0e7, 0x3fc1ee0e7,
  0x3f41f20e7, 0x3fc1f20e7, 0x3d41de0e9, 0x4041de0e9,
  0x3ec1e20e9, 0x4041e20e9, 0x3ec1ea0e9, 0x3ec1ee0e9,
  0x4041ee0e9, 0x3cc1da0eb, 0x3ec1da0eb, 0x3ec1e20eb,
  0x3f41e20eb, 0x3dc1e60eb, 0x3f41e60eb, 0x3ec1ee0eb
]

private def clauses4 : List Nat := [
  0x3d41de0ed, 0x3fc1de0ed, 0x3d41e60ed, 0x3ec1ea0ed,
  0x3fc1f60ed, 0x3f41ea0ef, 0x4041fa0ef, 0x4041fe0ef,
  0x3ec1f20f1, 0x3f41f20f1, 0x4041fa0f1, 0x3f41ea0f3,
  0x4041ee0f3, 0x4041fa0f3, 0x3ec1f20f5, 0x3f41f20f5,
  0x3fc1f60f7, 0x4041fe0f7, 0x3fc1f60f9, 0x32818c00a003,
  0x34818c012003, 0x3a818c02a003, 0x3b818c02e003, 0x36819401a005,
  0x388194022005, 0x3f819403e005, 0x408194042005, 0x3781a401e009,
  0x3881a4022009, 0x3d81a4036009, 0x4081a4042009, 0x3681ac01a00b,
  0x3881ac02200b, 0x3b81ac02e00b, 0x3d81ac03600b, 0x3e81ac03a00b,
  0x3781b401e00d, 0x3a81b402a00d, 0x3d81b403600d, 0x3a81bc02a00f,
  0x3e81bc03a00f, 0x3f81bc03e00f, 0x4081bc04200f, 0x3d81c4036011,
  0x3e81c403a011, 0x3d81d4036015, 0x3e81d403a015, 0x3f81dc03e017,
  0x4081dc042017, 0x3f81ec03e01b, 0x4081f404201d, 0x42820c00a003,
  0x44820c012003, 0x4a820c02a003, 0x4b820c02e003, 0x46821401a005,
  0x488214022005, 0x4f821403e005, 0x508214042005, 0x47822401e009,
  0x488224022009, 0x4d8224036009, 0x508224042009, 0x46822c01a00b,
  0x48822c02200b, 0x4b822c02e00b, 0x4d822c03600b, 0x4e822c03a00b,
  0x47823401e00d, 0x4a823402a00d, 0x4d823403600d, 0x4a823c02a00f,
  0x4e823c03a00f, 0x4f823c03e00f, 0x4e824403a011, 0x4d8254036015,
  0x4e825403a015, 0x50825c042017, 0x4f826c03e01b, 0x50827404201d,
  0x52828c00a003, 0x54828c012003, 0x5a828c02a003, 0x5b828c02e003,
  0x56829401a005, 0x588294022005, 0x5f829403e005, 0x608294042005,
  0x5782a401e009, 0x5882a4022009, 0x5d82a4036009, 0x6082a4042009,
  0x5682ac01a00b, 0x5882ac02200b, 0x5b82ac02e00b, 0x5d82ac03600b
]

private def clauses5 : List Nat := [
  0x5e82ac03a00b, 0x5782b401e00d, 0x5a82b402a00d, 0x5d82b403600d,
  0x5a82bc02a00f, 0x5e82bc03a00f, 0x5f82bc03e00f, 0x6082bc04200f,
  0x5d82c4036011, 0x5e82c403a011, 0x5d82d4036015, 0x5e82d403a015,
  0x5d82dc036017, 0x5f82dc03e017, 0x6082dc042017, 0x5f82ec03e01b,
  0x6082f404201d, 0x43820c04e023, 0x49820c066023, 0x4a820c06a023,
  0x4b820c06e023, 0x4c820c072023, 0x46821405a025, 0x488214062025,
  0x498214066025, 0x4c8214072025, 0x4f821407e025, 0x508214082025,
  0x45821c056027, 0x47821c05e027, 0x4b821c06e027, 0x4c821c072027,
  0x4e821c07a027, 0x4f821c07e027, 0x47822405e029, 0x488224062029,
  0x4b822406e029, 0x4d8224076029, 0x508224082029, 0x46822c05a02b,
  0x48822c06202b, 0x49822c06602b, 0x4d822c07602b, 0x4e822c07a02b,
  0x47823405e02d, 0x49823406602d, 0x4d823407602d, 0x4f823407e02d,
  0x4a823c06a02f, 0x50823c08202f, 0x4c8244072031, 0x4d8244076031,
  0x4e824407a031, 0x508244082031, 0x4b824c06e033, 0x4e824c07a033,
  0x50824c082033, 0x4d8254076035, 0x4e825407a035, 0x4d825c076037,
  0x50825c082037, 0x4d8264076039, 0x4e826407a039, 0x4f826407e039,
  0x4f826c07e03b, 0x50827408203d, 0x50827c08203f, 0x53828c04e023,
  0x54828c052023, 0x59828c066023, 0x5a828c06a023, 0x5b828c06e023,
  0x5c828c072023, 0x56829405a025, 0x588294062025, 0x598294066025,
  0x5c8294072025, 0x5f829407e025, 0x608294082025, 0x55829c056027,
  0x57829c05e027, 0x5b829c06e027, 0x5c829c072027, 0x5e829c07a027,
  0x5f829c07e027, 0x5782a405e029, 0x5882a4062029, 0x5a82a406a029,
  0x5b82a406e029, 0x5d82a4076029, 0x6082a4082029, 0x5682ac05a02b,
  0x5882ac06202b, 0x5982ac06602b, 0x5b82ac06e02b, 0x5d82ac07602b
]

private def clauses6 : List Nat := [
  0x5e82ac07a02b, 0x5782b405e02d, 0x5982b406602d, 0x5a82b406a02d,
  0x5d82b407602d, 0x5f82b407e02d, 0x5a82bc06a02f, 0x5e82bc07a02f,
  0x5f82bc07e02f, 0x6082bc08202f, 0x5c82c4072031, 0x5d82c4076031,
  0x5e82c407a031, 0x6082c4082031, 0x5a82cc06a033, 0x5b82cc06e033,
  0x5e82cc07a033, 0x6082cc082033, 0x5c82d4072035, 0x5d82d4076035,
  0x5e82d407a035, 0x5d82dc076037, 0x5f82dc07e037, 0x6082dc082037,
  0x5d82e4076039, 0x5e82e407a039, 0x5f82e407e039, 0x5f82ec07e03b,
  0x6082f408203d, 0x6082fc08203f, 0x62830c04a023, 0x63830c04e023,
  0x64830c052023, 0x69830c066023, 0x6a830c06a023, 0x6b830c06e023,
  0x6c830c072023, 0x66831405a025, 0x688314062025, 0x698314066025,
  0x6c8314072025, 0x6f831407e025, 0x708314082025, 0x65831c056027,
  0x67831c05e027, 0x6b831c06e027, 0x6c831c072027, 0x6e831c07a027,
  0x6f831c07e027, 0x67832405e029, 0x688324062029, 0x6a832406a029,
  0x6b832406e029, 0x6d8324076029, 0x708324082029, 0x66832c05a02b,
  0x68832c06202b, 0x69832c06602b, 0x6b832c06e02b, 0x6d832c07602b,
  0x6e832c07a02b, 0x67833405e02d, 0x69833406602d, 0x6a833406a02d,
  0x6d833407602d, 0x6f833407e02d, 0x6a833c06a02f, 0x6e833c07a02f,
  0x6f833c07e02f, 0x70833c08202f, 0x6c8344072031, 0x6d8344076031,
  0x6e834407a031, 0x708344082031, 0x6a834c06a033, 0x6b834c06e033,
  0x6e834c07a033, 0x70834c082033, 0x6c8354072035, 0x6d8354076035,
  0x6e835407a035, 0x6d835c076037, 0x6f835c07e037, 0x70835c082037,
  0x6d8364076039, 0x6e836407a039, 0x6f836407e039, 0x6f836c07e03b,
  0x70837408203d, 0x70837c08203f, 0x53828c08e043, 0x54828c092043,
  0x59828c0a6043, 0x5a828c0aa043, 0x5b828c0ae043, 0x5c828c0b2043
]

private def clauses7 : List Nat := [
  0x56829409a045, 0x5882940a2045, 0x5982940a6045, 0x5c82940b2045,
  0x5f82940be045, 0x6082940c2045, 0x55829c096047, 0x57829c09e047,
  0x5b829c0ae047, 0x5c829c0b2047, 0x5e829c0ba047, 0x5f829c0be047,
  0x5782a409e049, 0x5882a40a2049, 0x5a82a40aa049, 0x5b82a40ae049,
  0x5d82a40b6049, 0x6082a40c2049, 0x5682ac09a04b, 0x5882ac0a204b,
  0x5982ac0a604b, 0x5b82ac0ae04b, 0x5d82ac0b604b, 0x5e82ac0ba04b,
  0x5782b409e04d, 0x5982b40a604d, 0x5a82b40aa04d, 0x5d82b40b604d,
  0x5f82b40be04d, 0x5a82bc0aa04f, 0x5e82bc0ba04f, 0x5f82bc0be04f,
  0x6082bc0c204f, 0x5c82c40b2051, 0x5d82c40b6051, 0x5e82c40ba051,
  0x6082c40c2051, 0x5a82cc0aa053, 0x5b82cc0ae053, 0x5e82cc0ba053,
  0x6082cc0c2053, 0x5c82d40b2055, 0x5d82d40b6055, 0x5e82d40ba055,
  0x5d82dc0b6057, 0x5f82dc0be057, 0x6082dc0c2057, 0x5d82e40b6059,
  0x5e82e40ba059, 0x5f82e40be059, 0x5f82ec0be05b, 0x6082fc0c205f,
  0x62830c08a043, 0x63830c08e043, 0x64830c092043, 0x69830c0a6043,
  0x6a830c0aa043, 0x6b830c0ae043, 0x6c830c0b2043, 0x66831409a045,
  0x6883140a2045, 0x6983140a6045, 0x6c83140b2045, 0x6f83140be045,
  0x7083140c2045, 0x65831c096047, 0x67831c09e047, 0x6b831c0ae047,
  0x6c831c0b2047, 0x6e831c0ba047, 0x6f831c0be047, 0x67832409e049,
  0x6883240a2049, 0x6a83240aa049, 0x6b83240ae049, 0x6d83240b6049,
  0x7083240c2049, 0x66832c09a04b, 0x68832c0a204b, 0x69832c0a604b,
  0x6b832c0ae04b, 0x6d832c0b604b, 0x6e832c0ba04b, 0x67833409e04d,
  0x6983340a604d, 0x6a83340aa04d, 0x6d83340b604d, 0x6f83340be04d,
  0x6a833c0aa04f, 0x6e833c0ba04f, 0x6f833c0be04f, 0x70833c0c204f,
  0x6c83440b2051, 0x6d83440b6051, 0x6e83440ba051, 0x7083440c2051
]

private def clauses8 : List Nat := [
  0x6a834c0aa053, 0x6b834c0ae053, 0x6e834c0ba053, 0x70834c0c2053,
  0x6c83540b2055, 0x6d83540b6055, 0x6e83540ba055, 0x6d835c0b6057,
  0x6f835c0be057, 0x70835c0c2057, 0x6d83640b6059, 0x6e83640ba059,
  0x6f83640be059, 0x6f836c0be05b, 0x7083740c205d, 0x70837c0c205f,
  0x79838c0a6043, 0x7a838c0aa043, 0x7c838c0b2043, 0x76839409a045,
  0x7883940a2045, 0x7983940a6045, 0x7c83940b2045, 0x7f83940be045,
  0x8083940c2045, 0x75839c096047, 0x77839c09e047, 0x7b839c0ae047,
  0x7c839c0b2047, 0x7e839c0ba047, 0x7f839c0be047, 0x7783a409e049,
  0x7883a40a2049, 0x7a83a40aa049, 0x7b83a40ae049, 0x7d83a40b6049,
  0x8083a40c2049, 0x7683ac09a04b, 0x7883ac0a204b, 0x7983ac0a604b,
  0x7b83ac0ae04b, 0x7d83ac0b604b, 0x7e83ac0ba04b, 0x7783b409e04d,
  0x7983b40a604d, 0x7a83b40aa04d, 0x7d83b40b604d, 0x7f83b40be04d,
  0x7a83bc0aa04f, 0x7e83bc0ba04f, 0x7f83bc0be04f, 0x8083bc0c204f,
  0x7c83c40b2051, 0x7d83c40b6051, 0x7e83c40ba051, 0x8083c40c2051,
  0x7a83cc0aa053, 0x7b83cc0ae053, 0x7e83cc0ba053, 0x8083cc0c2053,
  0x7c83d40b2055, 0x7d83d40b6055, 0x7e83d40ba055, 0x7d83dc0b6057,
  0x7f83dc0be057, 0x8083dc0c2057, 0x7d83e40b6059, 0x7e83e40ba059,
  0x7f83e40be059, 0x7f83ec0be05b, 0x8083f40c205d, 0x8083fc0c205f,
  0x63830c0ce063, 0x64830c0d2063, 0x69830c0e6063, 0x6a830c0ea063,
  0x6b830c0ee063, 0x6c830c0f2063, 0x6683140da065, 0x6883140e2065,
  0x6c83140f2065, 0x6f83140fe065, 0x708314102065, 0x65831c0d6067,
  0x67831c0de067, 0x6b831c0ee067, 0x6c831c0f2067, 0x6e831c0fa067,
  0x6f831c0fe067, 0x6783240de069, 0x6883240e2069, 0x6a83240ea069,
  0x6b83240ee069, 0x708324102069, 0x66832c0da06b, 0x68832c0e206b
]

private def clauses9 : List Nat := [
  0x69832c0e606b, 0x6b832c0ee06b, 0x6783340de06d, 0x6983340e606d,
  0x6a83340ea06d, 0x6d83340f606d, 0x6f83340fe06d, 0x6a833c0ea06f,
  0x6e833c0fa06f, 0x6f833c0fe06f, 0x6c83440f2071, 0x6d83440f6071,
  0x6e83440fa071, 0x708344102071, 0x6a834c0ea073, 0x6b834c0ee073,
  0x6e834c0fa073, 0x6c83540f2075, 0x6e83540fa075, 0x6d835c0f6077,
  0x70835c102077, 0x6e83640fa079, 0x6f83640fe079, 0x70837410207d,
  0x70837c10207f, 0x7683940da065, 0x7883940e2065, 0x7983940e6065,
  0x7c83940f2065, 0x7f83940fe065, 0x808394102065, 0x75839c0d6067,
  0x77839c0de067, 0x7b839c0ee067, 0x7c839c0f2067, 0x7e839c0fa067,
  0x7f839c0fe067, 0x7783a40de069, 0x7883a40e2069, 0x7a83a40ea069,
  0x7b83a40ee069, 0x8083a4102069, 0x7883ac0e206b, 0x7983ac0e606b,
  0x7b83ac0ee06b, 0x7d83ac0f606b, 0x7e83ac0fa06b, 0x7983b40e606d,
  0x7a83b40ea06d, 0x7d83b40f606d, 0x7f83b40fe06d, 0x7a83bc0ea06f,
  0x7e83bc0fa06f, 0x8083bc10206f, 0x7c83c40f2071, 0x7d83c40f6071,
  0x7e83c40fa071, 0x8083c4102071, 0x7a83cc0ea073, 0x7b83cc0ee073,
  0x7e83cc0fa073, 0x8083cc102073, 0x7c83d40f2075, 0x7d83d40f6075,
  0x7e83d40fa075, 0x7d83dc0f6077, 0x7f83dc0fe077, 0x8083dc102077,
  0x7d83e40f6079, 0x7e83e40fa079, 0x7f83e40fe079, 0x8083f410207d,
  0x8083fc10207f, 0x73838c10e083, 0x79838c126083, 0x7a838c12a083,
  0x7b838c12e083, 0x7c838c132083, 0x76839411a085, 0x788394122085,
  0x798394126085, 0x7c8394132085, 0x7f839413e085, 0x808394142085,
  0x75839c116087, 0x77839c11e087, 0x7b839c12e087, 0x7c839c132087,
  0x7e839c13a087, 0x7f839c13e087, 0x7783a411e089, 0x7883a4122089,
  0x7a83a412a089, 0x7b83a412e089, 0x7d83a4136089, 0x8083a4142089
]

private def clauses10 : List Nat := [
  0x7683ac11a08b, 0x7883ac12208b, 0x7983ac12608b, 0x7b83ac12e08b,
  0x7d83ac13608b, 0x7e83ac13a08b, 0x7783b411e08d, 0x7983b412608d,
  0x7a83b412a08d, 0x7d83b413608d, 0x7f83b413e08d, 0x7a83bc12a08f,
  0x7e83bc13a08f, 0x7f83bc13e08f, 0x8083bc14208f, 0x7c83c4132091,
  0x7d83c4136091, 0x7e83c413a091, 0x8083c4142091, 0x7a83cc12a093,
  0x7b83cc12e093, 0x7e83cc13a093, 0x8083cc142093, 0x7c83d4132095,
  0x7d83d4136095, 0x7e83d413a095, 0x7d83dc136097, 0x7f83dc13e097,
  0x8083dc142097, 0x7d83e4136099, 0x7e83e413a099, 0x7f83e413e099,
  0x7f83ec13e09b, 0x8083f414209d, 0x8083fc14209f, 0x580280130030010006,
  0x640280130048010006, 0x6002c0130040018006, 0x8002c0130080018006, 0x640300130048020006,
  0x680300130050020006, 0x740320130068024006, 0x800340130080028006, 0x8003a0130080034006,
  0x7002a0140060014008, 0x7c02a0140078014008, 0x7002c0140060018008, 0x7802c0140070018008,
  0x700320140060024008, 0x7c0320140078024008, 0x7c03c0140078038008, 0x7002e015006001c00a,
  0x7c034015007802800a, 0x80034015008002800a, 0x80038015008003000a, 0x6c030016005802000c,
  0x70036016006002c00c, 0x78036016007002c00c, 0x80038016008003000c, 0x64030017004802000e,
  0x6c030017005802000e, 0x70032017006002400e, 0x74032017006802400e, 0x70036017006002c00e,
  0x7c0320180078024010, 0x6c0340180058028010, 0x7c0340180078028010, 0x980480230030010006,
  0xa40480230048010006, 0xa004c0230040018006, 0xc004c0230080018006, 0xa40500230048020006,
  0xa80500230050020006, 0xb40520230068024006, 0xc00540230080028006, 0xc005a0230080034006,
  0xb004a0240060014008, 0xbc04a0240078014008, 0xb004c0240060018008, 0xb804c0240070018008,
  0xb00520240060024008, 0xbc0520240078024008, 0xbc05c0240078038008, 0xb004e025006001c00a,
  0xbc054025007802800a, 0xc0054025008002800a, 0xc0058025008003000a, 0xac050026005802000c,
  0xb0056026006002c00c, 0xb8056026007002c00c, 0xc0058026008003000c, 0xa4050027004802000e,
  0xac050027005802000e, 0xb0052027006002400e, 0xb4052027006802400e, 0xb0056027006002c00e
]

private def clauses11 : List Nat := [
  0xbc0520280078024010, 0xac0540280058028010, 0xbc0540280078028010, 0x1980c80630030010006,
  0x1a40c80630048010006, 0x1a00cc0630040018006, 0x1c00cc0630080018006, 0x1a40d00630048020006,
  0x1a80d00630050020006, 0x1b40d20630068024006, 0x1c00d40630080028006, 0x1c00da0630080034006,
  0x1b00ca0640060014008, 0x1bc0ca0640078014008, 0x1b00cc0640060018008, 0x1b80cc0640070018008,
  0x1b00d20640060024008, 0x1bc0d20640078024008, 0x1bc0dc0640078038008, 0x1b00ce065006001c00a,
  0x1bc0d4065007802800a, 0x1c00d4065008002800a, 0x1c00d8065008003000a, 0x1ac0d0066005802000c,
  0x1b00d6066006002c00c, 0x1b80d6066007002c00c, 0x1c00d8066008003000c, 0x1a40d0067004802000e,
  0x1ac0d0067005802000e, 0x1b00d2067006002400e, 0x1b40d2067006802400e, 0x1b00d6067006002c00e,
  0x1bc0d20680078024010, 0x1ac0d40680058028010, 0x1bc0d40680078028010, 0x1d80e80730030010006,
  0x1e40e80730048010006, 0x1e00ec0730040018006, 0x2000ec0730080018006, 0x1e40f00730048020006,
  0x1e80f00730050020006, 0x1f40f20730068024006, 0x2000f40730080028006, 0x2000fa0730080034006,
  0x1f00ea0740060014008, 0x1fc0ea0740078014008, 0x1f00ec0740060018008, 0x1f80ec0740070018008,
  0x1f00f20740060024008, 0x1fc0f20740078024008, 0x1fc0fc0740078038008, 0x1f00ee075006001c00a,
  0x1fc0f4075007802800a, 0x2000f4075008002800a, 0x2000f8075008003000a, 0x1ec0f0076005802000c,
  0x1f00f6076006002c00c, 0x1f80f6076007002c00c, 0x2000f8076008003000c, 0x1e40f0077004802000e,
  0x1ec0f0077005802000e, 0x1f00f2077006002400e, 0x1f40f2077006802400e, 0x1f00f6077006002c00e,
  0x1fc0f20780078024010, 0x1ec0f40780058028010, 0x1fc0f40780078028010, 0x9c04a02100b8054022,
  0xbc04a02100f8054022, 0xc004a0210100054022, 0xa004c02100c0058022, 0xb804c02100f0058022,
  0xc004c0210100058022, 0xa004e02100c005c022, 0xb404e02100e805c022, 0xbc05002100f8060022,
  0xb805a02100f0074022, 0xc005a0210100074022, 0xbc05c02100f8078022, 0x9004602200a004c024,
  0xa804602200d004c024, 0xb404602200e804c024, 0x9404802200a8050024, 0xb804802200f0050024,
  0x9c04a02200b8054024, 0xa804a02200d0054024, 0xac04e02200d805c024, 0xb404e02200e805c024,
  0xac05402200d8068024, 0xb805602200f006c024, 0xb805a02200f0074024, 0x9804802300b0050026,
  0xa404802300c8050026, 0xa004c02300c0058026, 0xc004c0230100058026, 0xa405002300c8060026
]

private def clauses12 : List Nat := [
  0xa805002300d0060026, 0xb405202300e8064026, 0xc00540230100068026, 0xc005a0230100074026,
  0xb004a02400e0054028, 0xbc04a02400f8054028, 0xb004c02400e0058028, 0xb804c02400f0058028,
  0xb005202400e0064028, 0xbc05202400f8064028, 0xbc05c02400f8078028, 0xb004e02500e005c02a,
  0xbc05402500f806802a, 0xc0054025010006802a, 0xc0058025010007002a, 0xac05002600d806002c,
  0xb005602600e006c02c, 0xb805602600f006c02c, 0xc0058026010007002c, 0xa405002700c806002e,
  0xac05002700d806002e, 0xb005202700e006402e, 0xb405202700e806402e, 0xb005602700e006c02e,
  0xbc05202800f8064030, 0xac05402800d8068030, 0xbc05402800f8068030, 0xdc06a03100b8054022,
  0x10006a0310100054022, 0xe006c03100c0058022, 0xf806c03100f0058022, 0x10006c0310100058022,
  0xe006e03100c005c022, 0xf406e03100e805c022, 0xfc07003100f8060022, 0xf807a03100f0074022,
  0x10007a0310100074022, 0xfc07c03100f8078022, 0xd006603200a004c024, 0xe806603200d004c024,
  0xf406603200e804c024, 0xd406803200a8050024, 0xf806803200f0050024, 0xdc06a03200b8054024,
  0xe806a03200d0054024, 0xec06e03200d805c024, 0xf406e03200e805c024, 0xec07403200d8068024,
  0xf807603200f006c024, 0xf807a03200f0074024, 0xd806803300b0050026, 0xe406803300c8050026,
  0xe006c03300c0058026, 0x10006c0330100058026, 0xe407003300c8060026, 0xe807003300d0060026,
  0xf407203300e8064026, 0x1000740330100068026, 0x10007a0330100074026, 0xf006a03400e0054028,
  0xfc06a03400f8054028, 0xf006c03400e0058028, 0xf806c03400f0058028, 0xf007203400e0064028,
  0xfc07203400f8064028, 0xfc07c03400f8078028, 0xf006e03500e005c02a, 0xfc07403500f806802a,
  0x100074035010006802a, 0x100078035010007002a, 0xec07003600d806002c, 0xf007603600e006c02c,
  0xf807603600f006c02c, 0x100078036010007002c, 0xe407003700c806002e, 0xec07003700d806002e,
  0xf007203700e006402e, 0xf407203700e806402e, 0xf007603700e006c02e, 0xfc07203800f8064030,
  0xec07403800d8068030, 0xfc07403800f8068030, 0x1dc0ea07100b8054022, 0x1fc0ea07100f8054022,
  0x2000ea0710100054022, 0x1e00ec07100c0058022, 0x1f80ec07100f0058022, 0x2000ec0710100058022,
  0x1e00ee07100c005c022, 0x1f40ee07100e805c022, 0x1fc0f007100f8060022, 0x1f80fa07100f0074022,
  0x2000fa0710100074022, 0x1fc0fc07100f8078022, 0x1d00e607200a004c024, 0x1e80e607200d004c024
]

private def clauses13 : List Nat := [
  0x1f40e607200e804c024, 0x1d40e807200a8050024, 0x1f80e807200f0050024, 0x1dc0ea07200b8054024,
  0x1e80ea07200d0054024, 0x1ec0ee07200d805c024, 0x1f40ee07200e805c024, 0x1ec0f407200d8068024,
  0x1f80f607200f006c024, 0x1f80fa07200f0074024, 0x1d80e807300b0050026, 0x1e40e807300c8050026,
  0x1e00ec07300c0058026, 0x2000ec0730100058026, 0x1e40f007300c8060026, 0x1e80f007300d0060026,
  0x1f40f207300e8064026, 0x2000f40730100068026, 0x2000fa0730100074026, 0x1f00ea07400e0054028,
  0x1fc0ea07400f8054028, 0x1f00ec07400e0058028, 0x1f80ec07400f0058028, 0x1f00f207400e0064028,
  0x1fc0f207400f8064028, 0x1fc0fc07400f8078028, 0x1f00ee07500e005c02a, 0x1fc0f407500f806802a,
  0x2000f4075010006802a, 0x2000f8075010007002a, 0x1ec0f007600d806002c, 0x1f00f607600e006c02c,
  0x1f80f607600f006c02c, 0x2000f8076010007002c, 0x1e40f007700c806002e, 0x1ec0f007700d806002e,
  0x1f00f207700e006402e, 0x1f40f207700e806402e, 0x1f00f607700e006c02e, 0x1fc0f207800f8064030,
  0x1ec0f407800d8068030, 0x1fc0f407800f8068030, 0xdc06a0310138094042, 0xfc06a0310178094042,
  0x10006a0310180094042, 0xe006c0310140098042, 0xf806c0310170098042, 0x10006c0310180098042,
  0xe006e031014009c042, 0xf406e031016809c042, 0xfc07003101780a0042, 0xf807a03101700b4042,
  0x10007a03101800b4042, 0xfc07c03101780b8042, 0xd0066032012008c044, 0xe8066032015008c044,
  0xf4066032016808c044, 0xd40680320128090044, 0xf80680320170090044, 0xdc06a0320138094044,
  0xe806a0320150094044, 0xec06e032015809c044, 0xf406e032016809c044, 0xec07403201580a8044,
  0xf807603201700ac044, 0xf807a03201700b4044, 0xd80680330130090046, 0xe40680330148090046,
  0xe006c0330140098046, 0x10006c0330180098046, 0xe407003301480a0046, 0xe807003301500a0046,
  0x10007403301800a8046, 0xf006a0340160094048, 0xfc06a0340178094048, 0xf006c0340160098048,
  0xf806c0340170098048, 0xf007203401600a4048, 0xfc07c03401780b8048, 0xf006e035016009c04a,
  0xfc07403501780a804a, 0x10007403501800a804a, 0x10007803501800b004a, 0xec07003601580a004c,
  0xf007603601600ac04c, 0xf807603601700ac04c, 0x10007803601800b004c, 0xe407003701480a004e,
  0xec07003701580a004e, 0xf007203701600a404e, 0xf407203701680a404e, 0xf007603701600ac04e,
  0xfc07203801780a4050, 0xec07403801580a8050, 0xfc07403801780a8050, 0x11c08a0410138094042
]

private def clauses14 : List Nat := [
  0x13c08a0410178094042, 0x14008a0410180094042, 0x13808c0410170098042, 0x14008c0410180098042,
  0x12008e041014009c042, 0x13408e041016809c042, 0x13c09004101780a0042, 0x13809a04101700b4042,
  0x14009a04101800b4042, 0x13c09c04101780b8042, 0x110086042012008c044, 0x128086042015008c044,
  0x134086042016808c044, 0x1140880420128090044, 0x1380880420170090044, 0x11c08a0420138094044,
  0x12808a0420150094044, 0x12c08e042015809c044, 0x13408e042016809c044, 0x12c09404201580a8044,
  0x13809604201700ac044, 0x13809a04201700b4044, 0x1180880430130090046, 0x1240880430148090046,
  0x12008c0430140098046, 0x14008c0430180098046, 0x12409004301480a0046, 0x12809004301500a0046,
  0x14009404301800a8046, 0x14009a04301800b4046, 0x13008a0440160094048, 0x13c08a0440178094048,
  0x13008c0440160098048, 0x13808c0440170098048, 0x13009204401600a4048, 0x13c09204401780a4048,
  0x13c09c04401780b8048, 0x14009404501800a804a, 0x14009804501800b004a, 0x13009604601600ac04c,
  0x13809604601700ac04c, 0x14009804601800b004c, 0x13409204701680a404e, 0x13009604701600ac04e,
  0x13c09204801780a4050, 0x12c09404801580a8050, 0x13c09404801780a8050, 0x14008a04102000d4062,
  0x12008c04101c00d8062, 0x14008c04102000d8062, 0x12008e04101c00dc062, 0x13c09004101f80e0062,
  0x14009a04102000f4062, 0x11408804201a80d0064, 0x13809604201f00ec064, 0x13809604601f00ec06c,
  0x13009604701e00ec06e, 0x13c09404801f80e8070, 0x17c0aa05101f80d4062, 0x1800aa05102000d4062,
  0x1600ac05101c00d8062, 0x1780ac05101f00d8062, 0x1800ac05102000d8062, 0x1600ae05101c00dc062,
  0x1740ae05101e80dc062, 0x17c0b005101f80e0062, 0x1780ba05101f00f4062, 0x1800ba05102000f4062,
  0x17c0bc05101f80f8062, 0x1500a605201a00cc064, 0x1680a605201d00cc064, 0x1740a605201e80cc064,
  0x1540a805201a80d0064, 0x1780a805201f00d0064, 0x15c0aa05201b80d4064, 0x1680aa05201d00d4064,
  0x16c0ae05201d80dc064, 0x1740ae05201e80dc064, 0x16c0b405201d80e8064, 0x1780b605201f00ec064,
  0x1780ba05201f00f4064, 0x1580a805301b00d0066, 0x1640a805301c80d0066, 0x1600ac05301c00d8066,
  0x1800ac05302000d8066, 0x1640b005301c80e0066, 0x1680b005301d00e0066, 0x1740b205301e80e4066,
  0x1800b405302000e8066, 0x1800ba05302000f4066, 0x1700aa05401e00d4068, 0x17c0aa05401f80d4068,
  0x1700ac05401e00d8068, 0x1780ac05401f00d8068, 0x1700b205401e00e4068, 0x17c0b205401f80e4068
]

private def clauses15 : List Nat := [
  0x17c0bc05401f80f8068, 0x17c0b405501f80e806a, 0x1800b405502000e806a, 0x1800b805502000f006a,
  0x16c0b005601d80e006c, 0x1700b605601e00ec06c, 0x1780b605601f00ec06c, 0x1800b805602000f006c,
  0x1640b005701c80e006e, 0x16c0b005701d80e006e, 0x1700b205701e00e406e, 0x1740b205701e80e406e,
  0x1700b605701e00ec06e, 0x17c0b205801f80e4070, 0x16c0b405801d80e8070, 0x17c0b405801f80e8070,
  0x17c0aa0510278114082, 0x1800aa0510280114082, 0x1600ac0510240118082, 0x1780ac0510270118082,
  0x1800ac0510280118082, 0x1600ae051024011c082, 0x1740ae051026811c082, 0x17c0b00510278120082,
  0x1780ba0510270134082, 0x1800ba0510280134082, 0x17c0bc0510278138082, 0x1500a6052022010c084,
  0x1680a6052025010c084, 0x1740a6052026810c084, 0x1540a80520228110084, 0x1780a80520270110084,
  0x15c0aa0520238114084, 0x1680aa0520250114084, 0x16c0ae052025811c084, 0x1740ae052026811c084,
  0x16c0b40520258128084, 0x1780b6052027012c084, 0x1780ba0520270134084, 0x1580a80530230110086,
  0x1640a80530248110086, 0x1600ac0530240118086, 0x1800ac0530280118086, 0x1640b00530248120086,
  0x1680b00530250120086, 0x1740b20530268124086, 0x1800b40530280128086, 0x1800ba0530280134086,
  0x1700aa0540260114088, 0x17c0aa0540278114088, 0x1700ac0540260118088, 0x1780ac0540270118088,
  0x1700b20540260124088, 0x17c0b20540278124088, 0x17c0bc0540278138088, 0x1700ae055026011c08a,
  0x17c0b4055027812808a, 0x1800b4055028012808a, 0x1800b8055028013008a, 0x16c0b0056025812008c,
  0x1700b6056026012c08c, 0x1780b6056027012c08c, 0x1800b8056028013008c, 0x1640b0057024812008e,
  0x16c0b0057025812008e, 0x1700b2057026012408e, 0x1740b2057026812408e, 0x1700b6057026012c08e,
  0x17c0b20580278124090, 0x16c0b40580258128090, 0x17c0b40580278128090, 0x19c0ca0610238114082,
  0x1bc0ca0610278114082, 0x1c00ca0610280114082, 0x1a00cc0610240118082, 0x1b80cc0610270118082,
  0x1c00cc0610280118082, 0x1a00ce061024011c082, 0x1b40ce061026811c082, 0x1bc0d00610278120082,
  0x1b80da0610270134082, 0x1c00da0610280134082, 0x1bc0dc0610278138082, 0x1900c6062022010c084,
  0x1a80c6062025010c084, 0x1b40c6062026810c084, 0x1940c80620228110084, 0x1b80c80620270110084,
  0x19c0ca0620238114084, 0x1a80ca0620250114084, 0x1ac0ce062025811c084, 0x1b40ce062026811c084,
  0x1ac0d40620258128084, 0x1b80d6062027012c084, 0x1b80da0620270134084, 0x1980c80630230110086
]

private def clauses16 : List Nat := [
  0x1a40c80630248110086, 0x1a00cc0630240118086, 0x1c00cc0630280118086, 0x1a40d00630248120086,
  0x1a80d00630250120086, 0x1b00ca0640260114088, 0x1bc0ca0640278114088, 0x1b00cc0640260118088,
  0x1b80cc0640270118088, 0x1b00d20640260124088, 0x1bc0d20640278124088, 0x1bc0dc0640278138088,
  0x1b00ce065026011c08a, 0x1bc0d4065027812808a, 0x1c00d4065028012808a, 0x1c00d8065028013008a,
  0x1ac0d0066025812008c, 0x1b00d6066026012c08c, 0x1b80d6066027012c08c, 0x1c00d8066028013008c,
  0x1a40d0067024812008e, 0x1ac0d0067025812008e, 0x1b00d2067026012408e, 0x1b40d2067026812408e,
  0x1b00d6067026012c08e, 0x1bc0d20680278124090, 0x1ac0d40680258128090, 0x1bc0d40680278128090,
  0x19c0ca06102b81540a2, 0x1bc0ca06102f81540a2, 0x1c00ca06103001540a2, 0x1a00cc06102c01580a2,
  0x1b80cc06102f01580a2, 0x1c00cc06103001580a2, 0x1a00ce06102c015c0a2, 0x1b40ce06102e815c0a2,
  0x1bc0d006102f81600a2, 0x1b80da06102f01740a2, 0x1c00da06103001740a2, 0x1bc0dc06102f81780a2,
  0x1900c606202a014c0a4, 0x1a80c606202d014c0a4, 0x1b40c606202e814c0a4, 0x1940c806202a81500a4,
  0x1b80c806202f01500a4, 0x19c0ca06202b81540a4, 0x1a80ca06202d01540a4, 0x1ac0ce06202d815c0a4,
  0x1b40ce06202e815c0a4, 0x1ac0d406202d81680a4, 0x1b80d606202f016c0a4, 0x1b80da06202f01740a4,
  0x1980c806302b01500a6, 0x1a40c806302c81500a6, 0x1a00cc06302c01580a6, 0x1c00cc06303001580a6,
  0x1a40d006302c81600a6, 0x1a80d006302d01600a6, 0x1b40d206302e81640a6, 0x1c00d406303001680a6,
  0x1c00da06303001740a6, 0x1b00ca06402e01540a8, 0x1bc0ca06402f81540a8, 0x1b00cc06402e01580a8,
  0x1b80cc06402f01580a8, 0x1b00d206402e01640a8, 0x1bc0d206402f81640a8, 0x1bc0dc06402f81780a8,
  0x1b00ce06502e015c0aa, 0x1bc0d406502f81680aa, 0x1c00d406503001680aa, 0x1c00d806503001700aa,
  0x1ac0d006602d81600ac, 0x1b00d606602e016c0ac, 0x1b80d606602f016c0ac, 0x1c00d806603001700ac,
  0x1a40d006702c81600ae, 0x1ac0d006702d81600ae, 0x1b00d206702e01640ae, 0x1b40d206702e81640ae,
  0x1b00d606702e016c0ae, 0x1bc0d206802f81640b0, 0x1ac0d406802d81680b0, 0x1bc0d406802f81680b0,
  0x1dc0ea07102b81540a2, 0x1fc0ea07102f81540a2, 0x2000ea07103001540a2, 0x1e00ec07102c01580a2,
  0x1f80ec07102f01580a2, 0x2000ec07103001580a2, 0x1e00ee07102c015c0a2, 0x1f40ee07102e815c0a2,
  0x1fc0f007102f81600a2, 0x1f80fa07102f01740a2, 0x2000fa07103001740a2, 0x1fc0fc07102f81780a2
]

private def clauses17 : List Nat := [
  0x1d00e607202a014c0a4, 0x1e80e607202d014c0a4, 0x1f40e607202e814c0a4, 0x1d40e807202a81500a4,
  0x1f80e807202f01500a4, 0x1dc0ea07202b81540a4, 0x1e80ea07202d01540a4, 0x1ec0ee07202d815c0a4,
  0x1f40ee07202e815c0a4, 0x1ec0f407202d81680a4, 0x1f80f607202f016c0a4, 0x1f80fa07202f01740a4,
  0x1d80e807302b01500a6, 0x1e40e807302c81500a6, 0x1e00ec07302c01580a6, 0x2000ec07303001580a6,
  0x1e40f007302c81600a6, 0x1e80f007302d01600a6, 0x1f40f207302e81640a6, 0x2000f407303001680a6,
  0x2000fa07303001740a6, 0x1f00ea07402e01540a8, 0x1fc0ea07402f81540a8, 0x1f00ec07402e01580a8,
  0x1f80ec07402f01580a8, 0x1f00f207402e01640a8, 0x1fc0f207402f81640a8, 0x1fc0fc07402f81780a8,
  0x1f00ee07502e015c0aa, 0x1fc0f407502f81680aa, 0x2000f407503001680aa, 0x2000f807503001700aa,
  0x1ec0f007602d81600ac, 0x1f00f607602e016c0ac, 0x1f80f607602f016c0ac, 0x2000f807603001700ac,
  0x1e40f007702c81600ae, 0x1ec0f007702d81600ae, 0x1f00f207702e01640ae, 0x1f40f207702e81640ae,
  0x1f00f607702e016c0ae, 0x1fc0f207802f81640b0, 0x1ec0f407802d81680b0, 0x1fc0f407802f81680b0,
  0x1dc0ea07103381940c2, 0x1fc0ea07103781940c2, 0x2000ea07103801940c2, 0x1e00ec07103401980c2,
  0x1f80ec07103701980c2, 0x2000ec07103801980c2, 0x1e00ee071034019c0c2, 0x1f40ee071036819c0c2,
  0x1fc0f007103781a00c2, 0x1f80fa07103701b40c2, 0x2000fa07103801b40c2, 0x1fc0fc07103781b80c2,
  0x1d00e6072032018c0c4, 0x1e80e6072035018c0c4, 0x1f40e6072036818c0c4, 0x1d40e807203281900c4,
  0x1f80e807203701900c4, 0x1dc0ea07203381940c4, 0x1e80ea07203501940c4, 0x1ec0ee072035819c0c4,
  0x1f40ee072036819c0c4, 0x1ec0f407203581a80c4, 0x1f80f607203701ac0c4, 0x1f80fa07203701b40c4,
  0x1d80e807303301900c6, 0x1e40e807303481900c6, 0x1e00ec07303401980c6, 0x2000ec07303801980c6,
  0x1e40f007303481a00c6, 0x1e80f007303501a00c6, 0x1f40f207303681a40c6, 0x2000f407303801a80c6,
  0x2000fa07303801b40c6, 0x1f00ea07403601940c8, 0x1fc0ea07403781940c8, 0x1f00ec07403601980c8,
  0x1f80ec07403701980c8, 0x1f00f207403601a40c8, 0x1fc0f207403781a40c8, 0x1fc0fc07403781b80c8,
  0x1f00ee075036019c0ca, 0x1fc0f407503781a80ca, 0x2000f407503801a80ca, 0x2000f807503801b00ca,
  0x1ec0f007603581a00cc, 0x1f00f607603601ac0cc, 0x1f80f607603701ac0cc, 0x2000f807603801b00cc,
  0x1e40f007703481a00ce, 0x1ec0f007703581a00ce, 0x1f00f207703601a40ce, 0x1f40f207703681a40ce
]

private def clauses18 : List Nat := [
  0x1f00f607703601ac0ce, 0x1fc0f207803781a40d0, 0x1ec0f407803581a80d0, 0x1fc0f407803781a80d0,
  0x900460140098010006, 0x980460160098018006, 0xa00460180098020006, 0xa40460190098024006,
  0xa804601a0098028006, 0xb404601d0098034006, 0xc00460200098040006, 0x9404801500a0014008,
  0x9804801600a0018008, 0xa404801900a0024008, 0xb004801c00a0030008, 0xb804801e00a0038008,
  0xbc04801f00a003c008, 0x9c04a01700a801c00a, 0xa804a01a00a802800a, 0xb004a01c00a803000a,
  0xbc04a01f00a803c00a, 0xc004a02000a804000a, 0xa004c01800b002000c, 0xac04c01b00b002c00c,
  0xb004c01c00b003000c, 0xb804c01e00b003800c, 0xc004c02000b004000c, 0xa004e01800b802000e,
  0xa404e01900b802400e, 0xac04e01b00b802c00e, 0xb004e01c00b803000e, 0xb404e01d00b803400e,
  0xa405001900c0024010, 0xa805001a00c0028010, 0xac05001b00c002c010, 0xbc05001f00c003c010,
  0xb005201c00c8030012, 0xb405201d00c8034012, 0xbc05201f00c803c012, 0xac05401b00d002c014,
  0xbc05401f00d003c014, 0xc005402000d0040014, 0xb005601c00d8030016, 0xb805601e00d8038016,
  0xc005802000e0040018, 0xb805a01e00e803801a, 0xc005a02000e804001a, 0xbc05c01f00f003c01c,
  0x1d00e60140098010006, 0x1d80e60160098018006, 0x1e00e60180098020006, 0x1e40e60190098024006,
  0x1e80e601a0098028006, 0x1f40e601d0098034006, 0x2000e60200098040006, 0x1d40e801500a0014008,
  0x1d80e801600a0018008, 0x1e40e801900a0024008, 0x1f00e801c00a0030008, 0x1f80e801e00a0038008,
  0x1fc0e801f00a003c008, 0x1dc0ea01700a801c00a, 0x1e80ea01a00a802800a, 0x1f00ea01c00a803000a,
  0x1fc0ea01f00a803c00a, 0x2000ea02000a804000a, 0x1e00ec01800b002000c, 0x1ec0ec01b00b002c00c,
  0x1f00ec01c00b003000c, 0x1f80ec01e00b003800c, 0x2000ec02000b004000c, 0x1e00ee01800b802000e,
  0x1e40ee01900b802400e, 0x1ec0ee01b00b802c00e, 0x1f00ee01c00b803000e, 0x1f40ee01d00b803400e,
  0x1e40f001900c0024010, 0x1e80f001a00c0028010, 0x1ec0f001b00c002c010, 0x1fc0f001f00c003c010,
  0x1f00f201c00c8030012, 0x1f40f201d00c8034012, 0x1fc0f201f00c803c012, 0x1ec0f401b00d002c014,
  0x1fc0f401f00d003c014, 0x2000f402000d0040014, 0x1f00f601c00d8030016, 0x1f80f601e00d8038016,
  0x2000f802000e0040018, 0x1f80fa01e00e803801a, 0x2000fa02000e804001a, 0x1fc0fc01f00f003c01c,
  0x1d00e60640318010006, 0x1d80e60660318018006, 0x1e00e60680318020006, 0x1e40e60690318024006
]

private def clauses19 : List Nat := [
  0x1e80e606a0318028006, 0x1f40e606d0318034006, 0x2000e60700318040006, 0x1d40e80650320014008,
  0x1d80e80660320018008, 0x1e40e80690320024008, 0x1f00e806c0320030008, 0x1f80e806e0320038008,
  0x1fc0e806f032003c008, 0x1dc0ea067032801c00a, 0x1e80ea06a032802800a, 0x1f00ea06c032803000a,
  0x1fc0ea06f032803c00a, 0x2000ea070032804000a, 0x1e00ec068033002000c, 0x1ec0ec06b033002c00c,
  0x1f00ec06c033003000c, 0x1f80ec06e033003800c, 0x2000ec070033004000c, 0x1e00ee068033802000e,
  0x1e40ee069033802400e, 0x1ec0ee06b033802c00e, 0x1f00ee06c033803000e, 0x1f40ee06d033803400e,
  0x1e40f00690340024010, 0x1e80f006a0340028010, 0x1ec0f006b034002c010, 0x1fc0f006f034003c010,
  0x1f00f206c0348030012, 0x1f40f206d0348034012, 0x1fc0f206f034803c012, 0x1ec0f406b035002c014,
  0x1fc0f406f035003c014, 0x2000f40700350040014, 0x1f00f606c0358030016, 0x1f80f606e0358038016,
  0x2000f80700360040018, 0x1f80fa06e036803801a, 0x2000fa070036804001a, 0x1fc0fc06f037003c01c,
  0xd80620260108058022, 0xdc062027010805c022, 0xe00620280108060022, 0xf806202e0108078022,
  0xfc06202f010807c022, 0x1000620300108080022, 0xcc064023011004c024, 0xd00640240110050024,
  0xd40640250110054024, 0xdc064027011005c024, 0xe806402a0110068024, 0xf406402d0110074024,
  0xf806402e0110078024, 0xd00660240118050026, 0xd80660260118058026, 0xe00660280118060026,
  0xf406602d0118074026, 0x1000660300118080026, 0xd40680250120054028, 0xd80680260120058028,
  0xe40680290120064028, 0xf006802c0120070028, 0xf806802e0120078028, 0xfc06802f012007c028,
  0xdc06a027012805c02a, 0xe806a02a012806802a, 0xf006a02c012807002a, 0xfc06a02f012807c02a,
  0x10006a030012808002a, 0xe006c028013006002c, 0xec06c02b013006c02c, 0xf006c02c013007002c,
  0xf806c02e013007802c, 0x10006c030013008002c, 0xe006e028013806002e, 0xe406e029013806402e,
  0xec06e02b013806c02e, 0xf006e02c013807002e, 0xf406e02d013807402e, 0xe40700290140064030,
  0xe807002a0140068030, 0xec07002b014006c030, 0xfc07002f014007c030, 0xf407202d0148074032,
  0xfc07202f014807c032, 0xec07402b015006c034, 0xfc07402f015007c034, 0x1000740300150080034,
  0xf007602c0158070036, 0xf807602e0158078036, 0x1000780300160080038, 0xf807a02e016807803a,
  0x10007a030016808003a, 0xfc07c02f017007c03c, 0x11c082037018809c042, 0x13c08203f01880bc042
]

private def clauses20 : List Nat := [
  0x14008204001880c0042, 0x1100840340190090044, 0x12808403a01900a8044, 0x12c08403b01900ac044,
  0x13408403d01900b4044, 0x13808403e01900b8044, 0x13008803c01a00b0048, 0x13808803e01a00b8048,
  0x14008c04001b00c004c, 0x12008e03801b80a004e, 0x12c09403b01d00ac054, 0x14009404001d00c0054,
  0x14009804001e00c0058, 0x14009a04001e80c005a, 0x1600a604802180e0066, 0x17c0aa04f02280fc06a,
  0x1600ae04802380e006e, 0x17c0b204f02480fc072, 0x16c0b404b02500ec074, 0x1700b604c02580f0076,
  0x1780b604e02580f8076, 0x1800b80500260100078, 0x17c0bc04f02700fc07c, 0x1940c20550288114082,
  0x1980c20560288118082, 0x19c0c2057028811c082, 0x1a00c20580288120082, 0x1b40c205d0288134082,
  0x1b80c205e0288138082, 0x1bc0c205f028813c082, 0x1c00c20600288140082, 0x18c0c4053029010c084,
  0x1900c40540290110084, 0x1940c40550290114084, 0x19c0c4057029011c084, 0x1a80c405a0290128084,
  0x1ac0c405b029012c084, 0x1b40c405d0290134084, 0x1b80c405e0290138084, 0x1900c60540298110086,
  0x1980c60560298118086, 0x1a00c60580298120086, 0x1a40c60590298124086, 0x1a80c605a0298128086,
  0x1b40c605d0298134086, 0x1c00c60600298140086, 0x1940c805502a0114088, 0x1980c805602a0118088,
  0x1a40c805902a0124088, 0x1b00c805c02a0130088, 0x1b80c805e02a0138088, 0x1bc0c805f02a013c088,
  0x19c0ca05702a811c08a, 0x1a80ca05a02a812808a, 0x1b00ca05c02a813008a, 0x1bc0ca05f02a813c08a,
  0x1c00ca06002a814008a, 0x1a00cc05802b012008c, 0x1ac0cc05b02b012c08c, 0x1b00cc05c02b013008c,
  0x1b80cc05e02b013808c, 0x1c00cc06002b014008c, 0x1a00ce05802b812008e, 0x1a40ce05902b812408e,
  0x1ac0ce05b02b812c08e, 0x1b00ce05c02b813008e, 0x1b40ce05d02b813408e, 0x1a40d005902c0124090,
  0x1a80d005a02c0128090, 0x1ac0d005b02c012c090, 0x1bc0d005f02c013c090, 0x1b00d205c02c8130092,
  0x1b40d205d02c8134092, 0x1bc0d205f02c813c092, 0x1ac0d405b02d012c094, 0x1bc0d405f02d013c094,
  0x1c00d406002d0140094, 0x1b00d605c02d8130096, 0x1b80d605e02d8138096, 0x1c00d806002e0140098,
  0x1b80da05e02e813809a, 0x1c00da06002e814009a, 0x1bc0dc05f02f013c09c, 0x1d40e206503081540a2,
  0x1d80e206603081580a2, 0x1dc0e2067030815c0a2, 0x1e00e206803081600a2, 0x1f40e206d03081740a2,
  0x1f80e206e03081780a2, 0x1fc0e206f030817c0a2, 0x2000e207003081800a2, 0x1cc0e4063031014c0a4,
  0x1d00e406403101500a4, 0x1d40e406503101540a4, 0x1dc0e4067031015c0a4, 0x1e80e406a03101680a4
]

private def clauses21 : List Nat := [
  0x1ec0e406b031016c0a4, 0x1f40e406d03101740a4, 0x1f80e406e03101780a4, 0x1d00e606403181500a6,
  0x1d80e606603181580a6, 0x1e00e606803181600a6, 0x1f40e606d03181740a6, 0x2000e607003181800a6,
  0x1d40e806503201540a8, 0x1d80e806603201580a8, 0x1e40e806903201640a8, 0x1f00e806c03201700a8,
  0x1f80e806e03201780a8, 0x1fc0e806f032017c0a8, 0x1dc0ea067032815c0aa, 0x1e80ea06a03281680aa,
  0x1f00ea06c03281700aa, 0x1fc0ea06f032817c0aa, 0x2000ea07003281800aa, 0x1e00ec06803301600ac,
  0x1ec0ec06b033016c0ac, 0x1f00ec06c03301700ac, 0x1f80ec06e03301780ac, 0x2000ec07003301800ac,
  0x1e00ee06803381600ae, 0x1e40ee06903381640ae, 0x1ec0ee06b033816c0ae, 0x1f00ee06c03381700ae,
  0x1f40ee06d03381740ae, 0x1e40f006903401640b0, 0x1e80f006a03401680b0, 0x1ec0f006b034016c0b0,
  0x1fc0f006f034017c0b0, 0x1f40f206d03481740b2, 0x1fc0f206f034817c0b2, 0x1ec0f406b035016c0b4,
  0x1fc0f406f035017c0b4, 0x2000f407003501800b4, 0x1f00f606c03581700b6, 0x1f80f606e03581780b6,
  0x2000f807003601800b8, 0x1f80fa06e03681780ba, 0x2000fa07003681800ba, 0x1fc0fc06f037017c0bc,
  0x2400613e, 0x9f804400a140, 0xa0850800c00e, 0xa1800c012144,
  0x51401a00a, 0x440061b6, 0xdb802c00a1b8, 0xdc86e800c008,
  0x6ec00a008, 0x1c6022, 0x38c0461d4, 0x7501c4022,
  0x7541ca024, 0xea839404a1d6, 0xea87581c8024, 0x75c1ce026,
  0xeb839c04e1d8, 0xeb87601cc026, 0x7641d2028, 0xec83a40521da,
  0xec87681d0028, 0x76c1d602a, 0xed83ac0561dc, 0xed87701d402a,
  0x7741da02c, 0xee83b405a1de, 0xee87781d802c, 0x77c1de02e,
  0x440062a6, 0x153802c00a2a8, 0x1548aa800c008, 0xaac00a008,
  0x8c0062c4, 0x162809400a2c6, 0x1638b2000c026, 0xb24052008,
  0x16480a40122ca, 0xb2c05600a, 0x940062e2, 0x17180b400a2e4,
  0x1728b9800c022, 0xb9c062008, 0x17380c40122e8, 0x1738ba0060008,
  0xba404e00a, 0x174809c0162ea, 0x1748ba804c00a, 0xbac05e00c,
  0x17580bc01a2ec, 0x1758bb005c00c, 0xbb405200e, 0x17680a401e2ee
]

private def clauses22 : List Nat := [
  0x17780ac0222f0, 0x1778bc0054010, 0x1788bc807c012, 0xbcc082014,
  0x9c006300, 0x180808c00a302, 0x1818c1000c02a, 0xc1405e008,
  0x18280bc012306, 0x1828c1805c008, 0xc1c06200a, 0x18380c4016308,
  0x1838c2006000a, 0xc2404a00c, 0x184809401a30a, 0x1848c2804800c,
  0xc2c05a00e, 0x18580b401e30c, 0x1858c3005800e, 0xc34052010,
  0x1868c38050010, 0x1878c40070012, 0xc4407e014, 0x1888c4807c014,
  0x1898c50078016, 0x18a8c5806c018, 0x18b8c6008001a, 0xc6407601c,
  0xa400631e, 0x18f80c400a320, 0x1908c8800c02e, 0xc8c046008,
  0x191808c012324, 0x1918c90044008, 0xc9405a00a, 0x19280b4016326,
  0x1928c9805800a, 0xc9c05600c, 0x19380ac01a328, 0x1938ca005400c,
  0xca404e00e, 0x194809c01e32a, 0x1948ca804c00e, 0xcac04a010,
  0x195809402232c, 0x1958cb0048010, 0xcb4076012, 0x1968cb8074012,
  0xcbc06e014, 0x19780dc02a330, 0x1978cc006c014, 0xcc406a016,
  0x1988cc8068016, 0x1998cd0080018, 0x19a8cd806401a, 0xcdc07e01c,
  0xac00633c, 0x19e809c00a33e, 0x19f8d0000c030, 0xd0405a008,
  0x1a080b4012342, 0x1a08d08058008, 0xd0c05200a, 0x1a180a4016344,
  0x1a18d1005000a, 0xd1404600c, 0x1a2808c01a346, 0x1a28d1804400c,
  0xd1c04a00e, 0x1a3809401e348, 0x1a38d2004800e, 0xd2405e010,
  0x1a480bc02234a, 0x1a48d2805c010, 0x1a58d3006c012, 0xd34066014,
  0x1a68d38064014, 0xd3c076016, 0x1a78d40074016, 0x1a88d48078018,
  0xd4c06a01a, 0xb400635a, 0x1ad80bc00a35c, 0x1ae8d7800c024,
  0xd7c056008, 0x1af80ac012360, 0x1af8d80054008, 0xd8404600a,
  0x1b0808c016362, 0x1b08d8804400a, 0xd8c05200c, 0x1b180a401a364,
  0x1b18d9005000c, 0xd9406200e, 0x1b280c401e366, 0x1b28d9806000e
]

private def clauses23 : List Nat := [
  0xd9c04e010, 0x1b38da004c010, 0x1b48da8068012, 0xdac076014,
  0x1b580ec02a36c, 0x1b58db0074014, 0xdb4066016, 0x1b680cc02e36e,
  0x1b78dc007c018, 0x1b88dc806c01a, 0xdcc07201c, 0xbc006378,
  0x1bc80a400a37a, 0x1bd8df000c02c, 0xdf404e008, 0x1be809c01237e,
  0x1be8df804c008, 0xdfc04a00a, 0x1bf8094016380, 0x1bf8e0004800a,
  0xe0406200c, 0x1c080c401a382, 0xe0c05600e, 0x1c180ac01e384,
  0x1c18e1005400e, 0xe14046010, 0x1c28e18044010, 0x1c38e20080012,
  0xe2407a014, 0xc4006396, 0x1cb80ac00a398, 0x1cc8e6800c028,
  0xe6c04a008, 0x1cd809401239c, 0x1cd8e70048008, 0xe7405e00a,
  0x1ce80bc01639e, 0x1ce8e7805c00a, 0xe7c04e00c, 0x1cf809c01a3a0,
  0x1cf8e8004c00c, 0xe8404600e, 0x1d0808c01e3a2, 0x1d08e8804400e,
  0xe8c05a010, 0x1d180b40223a4, 0x1d18e90058010, 0xe9407a012,
  0x1d28e98078012, 0x1d38ea0070014, 0xea4082016, 0x940063d2,
  0x1e980b400a3d4, 0x1ea8f5800c022, 0xf5c062008, 0x1eb8f60060008,
  0x1ec8f6804c00a, 0x1ed8f7005c00c, 0x1ee80a401e3de, 0x1ef80ac0223e0,
  0x1f08f8807c012, 0xf8c082014, 0x9c0063f0, 0x1f8808c00a3f2,
  0x1f98fd000c02a, 0xfd405e008, 0xa400640e, 0x20780c400a410,
  0x208904800c02e, 0x104c046008, 0x2099050044008, 0x105405a00a,
  0x20a905805800a, 0x20b80ac01a418, 0x106404e00e, 0xac00642c,
  0x216809c00a42e, 0x21790c000c030, 0x10c405a008, 0x21890c8058008,
  0x10cc05200a, 0x21980a4016434, 0x10d404600c, 0x21a90d804400c,
  0x21b809401e438, 0x21c90e805c010, 0x21d90f006c012, 0x10f4066014,
  0x21e80cc02a43e, 0x21f80ec02e440, 0x2209108078018, 0x221911006801a,
  0x222911808001c, 0x111c07201e, 0xb400644a, 0x22580bc00a44c
]

private def clauses24 : List Nat := [
  0x226913800c024, 0x113c056008, 0xbc006468, 0x23480a400a46a,
  0x23591b000c02c, 0x23691b804c008, 0x11bc04a00a, 0xc4006486,
  0x24380ac00a488, 0x244922800c028, 0x245809401248c, 0x2459230048008,
  0x123405e00a, 0x246923805c00a, 0x123c04e00c, 0x10c0064a4,
  0x252811400a4a6, 0x25392a000c046, 0x12a4092008, 0x1140064c2,
  0x261813400a4c4, 0x262931800c042, 0x131c0a2008, 0x26381440124c8,
  0x26393200a0008, 0x132408e00a, 0x264811c0164ca, 0x264932808c00a,
  0x132c09e00c, 0x265933009c00c, 0x133409200e, 0x266812401e4ce,
  0x133c096010, 0x2679340094010, 0x26893480bc012, 0x134c0c2014,
  0x11c0064e0, 0x270810c00a4e2, 0x271939000c04a, 0x139409e008,
  0x272813c0124e6, 0x272939809c008, 0x27381440164e8, 0x27393a00a000a,
  0x13a408a00c, 0x27493a808800c, 0x275813401e4ec, 0x13b4092010,
  0x1240064fe, 0x27f814400a500, 0x280940800c04e, 0x140c086008,
  0x281810c012504, 0x2819410084008, 0x141409a00a, 0x2828134016506,
  0x282941809800a, 0x141c09600c, 0x283812c01a508, 0x283942009400c,
  0x284811c01e50a, 0x142c08a010, 0x2859430088010, 0x28694380b4012,
  0x143c0ae014, 0x12c00651c, 0x28e811c00a51e, 0x28f948000c050,
  0x148409a008, 0x2908134012522, 0x2909488098008, 0x148c09200a,
  0x2918124016524, 0x149408600c, 0x13400653a, 0x29d813c00a53c,
  0x29e94f800c044, 0x14fc096008, 0x29f812c012540, 0x29f9500094008,
  0x150408600a, 0x2a0810c016542, 0x150c09200c, 0x13c006558,
  0x2ac812400a55a, 0x2ad957000c04c, 0x157408e008, 0x2ae957808c008,
  0x2af958008800a, 0x2b0814401a562, 0x2b1812c01e564, 0x1594086010,
  0x144006576, 0x2bb812c00a578, 0x2bc95e800c048, 0x15ec08a008
]

private def clauses25 : List Nat := [
  0x2bd811401257c, 0x15f409e00a, 0x2be813c01657e, 0x2be95f809c00a,
  0x15fc08e00c, 0x2bf960008c00c, 0x160408600e, 0x2c0960808400e,
  0x2c19610098010, 0x2c296180b8012, 0x2c396200b0014, 0x2c496280c0016,
  0x2c596300b4018, 0x2c6817c03658e, 0x2c7815403a590, 0x16440ae01e,
  0x1140065b2, 0x2d9813400a5b4, 0x2da96d800c042, 0x16dc0a2008,
  0x1240065ee, 0x2f7814400a5f0, 0x2f897c800c04e, 0x17cc086008,
  0x2f9810c0125f4, 0x2fa81340165f6, 0x17dc09600c, 0x13400662a,
  0x315813c00a62c, 0x31698b800c044, 0x18bc096008, 0x13c006648,
  0x324812400a64a, 0x325993000c04c, 0x193408e008, 0x1940066a2,
  0x35181b400a6a4, 0x3529a9800c062, 0x1a9c0e2008, 0x1ac0066fc,
  0x37e819c00a6fe, 0x37f9c0000c070, 0x1c040da008, 0x1bc006738,
  0x39c81a400a73a, 0x39d9cf000c06c, 0x1cf40ce008, 0x1c4006756,
  0x3ab81ac00a758, 0x3ac9d6800c068, 0x1d6c0ca008, 0x194006792,
  0x3c981b400a794, 0x3ca9e5800c062, 0x1e5c0e2008, 0x22c0068dc,
  0x46e821c00a8de, 0x46fa38000c090, 0x47082340128e2, 0x238c11200a,
  0x22c0069cc, 0x4e6821c00a9ce, 0x4e7a74000c090, 0x4e882340129d2,
  0x274c11200a, 0x294006a62, 0x53182b400aa64, 0x532a99800c0a2,
  0x299c162008, 0x533a9a0160008, 0x29a414e00a, 0x534829c016a6a,
  0x29ac15e00c, 0x29c006a80, 0x540828c00aa82, 0x541aa1000c0aa,
  0x2a1415e008, 0x54282bc012a86, 0x2a1c16200a, 0x2a4006a9e,
  0x54f82c400aaa0, 0x550aa8800c0ae, 0x2a8c146008, 0x2ac006abc,
  0x55e829c00aabe, 0x55fab0000c0b0, 0x560ab08158008, 0x2b0c15200a,
  0x561ab1015000a, 0x2b1414600c, 0x2b4006ada, 0x56d82bc00aadc,
  0x56eab7800c0a4, 0x2b7c156008, 0x56f82ac012ae0, 0x56fab80154008
]

private def clauses26 : List Nat := [
  0x2b8414600a, 0x570828c016ae2, 0x2b8c15200c, 0x2bc006af8,
  0x57c82a400aafa, 0x57dabf000c0ac, 0x2bf414e008, 0x57eabf814c008,
  0x57fac0014800a, 0x2c0416200c, 0x2c4006b16, 0x58b82ac00ab18,
  0x58cac6800c0a8, 0x2c6c14a008, 0x58dac70148008, 0x2c7415e00a,
  0x58e82bc016b1e, 0x58eac7815c00a, 0x2c7c14e00c, 0x294006b52,
  0x5a982b400ab54, 0x5aaad5800c0a2, 0x2d5c162008, 0x2a4006b8e,
  0x5c782c400ab90, 0x5c8ae4800c0ae, 0x2e4c146008, 0x2bc006be8,
  0x5f482a400abea, 0x5f5afb000c0ac, 0x2fb414e008, 0x30c006c24,
  0x612831400ac26, 0x613b0a000c0c6, 0x30a4192008, 0x6148324012c2a,
  0x614b0a8190008, 0x30ac19600a, 0x615b0b019400a, 0x30b419a00c,
  0x314006c42, 0x621833400ac44, 0x622b11800c0c2, 0x311c1a2008,
  0x6238344012c48, 0x623b1201a0008, 0x312418e00a, 0x624831c016c4a,
  0x624b12818c00a, 0x312c19e00c, 0x625833c01ac4c, 0x625b13019c00c,
  0x313419200e, 0x626832401ec4e, 0x626b13819000e, 0x313c196010,
  0x627b140194010, 0x628b1481bc012, 0x629b1501c0014, 0x62ab1581b0016,
  0x62bb1601a4018, 0x62cb1681b801a, 0x316c1ae01c, 0x31c006c60,
  0x630830c00ac62, 0x631b19000c0ca, 0x319419e008, 0x632833c012c66,
  0x632b19819c008, 0x319c1a200a, 0x6338344016c68, 0x633b1a01a000a,
  0x31a418a00c, 0x634831401ac6a, 0x634b1a818800c, 0x31ac19a00e,
  0x635833401ec6c, 0x31b4192010, 0x324006c7e, 0x63f834400ac80,
  0x640b20800c0ce, 0x320c186008, 0x641830c012c84, 0x641b210184008,
  0x321419a00a, 0x6428334016c86, 0x642b21819800a, 0x321c19600c,
  0x643832c01ac88, 0x643b22019400c, 0x322418e00e, 0x644831c01ec8a,
  0x322c18a010, 0x645b230188010, 0x646b2381b4012, 0x323c1ae014
]

private def clauses27 : List Nat := [
  0x647b2401ac014, 0x648835402ec92, 0x649b2501c0018, 0x64ab2581a401a,
  0x325c1be01c, 0x32c006c9c, 0x64e831c00ac9e, 0x64fb28000c0d0,
  0x328419a008, 0x6508334012ca2, 0x650b288198008, 0x328c19200a,
  0x6518324016ca4, 0x651b29019000a, 0x329418600c, 0x652b29818400c,
  0x329c18a00e, 0x653831401eca8, 0x654833c022caa, 0x655b2b01ac012,
  0x32b41a6014, 0x656b2b81a4014, 0x32bc1b6016, 0x334006cba,
  0x65d833c00acbc, 0x65eb2f800c0c4, 0x32fc196008, 0x65f832c012cc0,
  0x65fb300194008, 0x330418600a, 0x660830c016cc2, 0x660b30818400a,
  0x330c19200c, 0x661832401acc4, 0x661b31019000c, 0x33141a200e,
  0x662834401ecc6, 0x331c18e010, 0x663b32018c010, 0x664b3281a8012,
  0x665b3301b4014, 0x33341a6016, 0x666b3381a4016, 0x667b3401bc018,
  0x668835c036cd2, 0x334c1b201c, 0x33c006cd8, 0x66c832400acda,
  0x66db37000c0cc, 0x337418e008, 0x66e831c012cde, 0x66eb37818c008,
  0x337c18a00a, 0x66f8314016ce0, 0x66fb38018800a, 0x33841a200c,
  0x670834401ace2, 0x338c19600e, 0x671b39019400e, 0x672b398184010,
  0x673b3a01c0012, 0x33a41ba014, 0x344006cf6, 0x67b832c00acf8,
  0x67cb3e800c0c8, 0x33ec18a008, 0x67d8314012cfc, 0x67db3f0188008,
  0x33f419e00a, 0x67e833c016cfe, 0x67eb3f819c00a, 0x33fc18e00c,
  0x67f831c01ad00, 0x67fb40018c00c, 0x340418600e, 0x680830c01ed02,
  0x340c19a010, 0x30c006d14, 0x68a831400ad16, 0x68bb46000c0c6,
  0x3464192008, 0x314006d32, 0x699833400ad34, 0x69ab4d800c0c2,
  0x34dc1a2008, 0x31c006d50, 0x6a8830c00ad52, 0x6a9b55000c0ca,
  0x355419e008, 0x324006d6e, 0x6b7834400ad70, 0x6b8b5c800c0ce,
  0x35cc186008, 0x32c006d8c, 0x6c6831c00ad8e, 0x6c7b64000c0d0
]

private def clauses28 : List Nat := [
  0x364419a008, 0x6c8b648198008, 0x364c19200a, 0x334006daa,
  0x6d5833c00adac, 0x6d6b6b800c0c4, 0x36bc196008, 0x6d7832c012db0,
  0x6d7b6c0194008, 0x36c418600a, 0x6d8830c016db2, 0x36cc19200c,
  0x6d9b6d019000c, 0x6da834401edb6, 0x36dc18e010, 0x33c006dc8,
  0x6e4832400adca, 0x6e5b73000c0cc, 0x373418e008, 0x6e6831c012dce,
  0x373c18a00a, 0x344006de6, 0x6f3832c00ade8, 0x6f4b7a800c0c8,
  0x37ac18a008, 0x6f58314012dec, 0x37b419e00a, 0x394006e22,
  0x71183b400ae24, 0x712b89800c0e2, 0x389c1e2008, 0x71383c4012e28,
  0x713b8a01e0008, 0x38a41ce00a, 0x714839c016e2a, 0x714b8a81cc00a,
  0x38ac1de00c, 0x71583bc01ae2c, 0x715b8b01dc00c, 0x38b41d200e,
  0x71683a401ee2e, 0x71783ac022e30, 0x718b8c81fc012, 0x38cc202014,
  0x719840402ae34, 0x719b8d0200014, 0x38d41f2016, 0x39c006e40,
  0x720838c00ae42, 0x721b91000c0ea, 0x39141de008, 0x72283bc012e46,
  0x722b9181dc008, 0x72383c4016e48, 0x724b9281c800c, 0x392c1da00e,
  0x3a4006e5e, 0x72f83c400ae60, 0x730b98800c0ee, 0x398c1c6008,
  0x731838c012e64, 0x731b9901c4008, 0x39941da00a, 0x73283b4016e66,
  0x732b9981d800a, 0x399c1d600c, 0x73383ac01ae68, 0x733b9a01d400c,
  0x39a41ce00e, 0x734839c01ee6a, 0x734b9a81cc00e, 0x39ac1ca010,
  0x735b9b01c8010, 0x736b9b81f4012, 0x39bc1ee014, 0x73783dc02ae70,
  0x737b9c01ec014, 0x39c41ea016, 0x73883d402ee72, 0x739b9d0200018,
  0x73ab9d81e401a, 0x39dc1fe01c, 0x73bb9e01fc01c, 0x39e41fa01e,
  0x73cb9e81f801e, 0x39ec1f2020, 0x3ac006e7c, 0x73e839c00ae7e,
  0x73fba0000c0f0, 0x3a041da008, 0x74083b4012e82, 0x740ba081d8008,
  0x3a0c1d200a, 0x74183a4016e84, 0x741ba101d000a, 0x3a141c600c
]

private def clauses29 : List Nat := [
  0x742838c01ae86, 0x742ba181c400c, 0x3a1c1ca00e, 0x743839401ee88,
  0x743ba201c800e, 0x3a241de010, 0x74483bc022e8a, 0x744ba281dc010,
  0x745ba301ec012, 0x3a341e6014, 0x74683cc02ae8e, 0x746ba381e4014,
  0x74783ec02ee90, 0x747ba401f4016, 0x748ba481f8018, 0x3a4c1ea01a,
  0x749ba501e801a, 0x74aba5820001c, 0x3a5c1f201e, 0x3b4006e9a,
  0x74d83bc00ae9c, 0x74eba7800c0e4, 0x3a7c1d6008, 0x74f83ac012ea0,
  0x74fba801d4008, 0x3a841c600a, 0x750838c016ea2, 0x750ba881c400a,
  0x3a8c1d200c, 0x75183a401aea4, 0x751ba901d000c, 0x3a941e200e,
  0x75283c401eea6, 0x752ba981e000e, 0x3a9c1ce010, 0x753839c022ea8,
  0x753baa01cc010, 0x754baa81e8012, 0x3aac1f6014, 0x75583ec02aeac,
  0x755bab01f4014, 0x3ab41e6016, 0x756bab81e4016, 0x757bac01fc018,
  0x75883dc036eb2, 0x3acc1f201c, 0x3bc006eb8, 0x75c83a400aeba,
  0x75dbaf000c0ec, 0x3af41ce008, 0x75e839c012ebe, 0x75ebaf81cc008,
  0x3afc1ca00a, 0x75f8394016ec0, 0x75fbb001c800a, 0x3b041e200c,
  0x76083c401aec2, 0x3b0c1d600e, 0x76183ac01eec4, 0x761bb101d400e,
  0x3b141c6010, 0x762bb181c4010, 0x763bb20200012, 0x3b241fa014,
  0x764bb281f8014, 0x3b2c1fe016, 0x765bb301fc016, 0x766bb381e8018,
  0x3b3c1f201a, 0x76783e4036ed0, 0x3b441e601c, 0x3c4006ed6,
  0x76b83ac00aed8, 0x76cbb6800c0e8, 0x3b6c1ca008, 0x76d8394012edc,
  0x76dbb701c8008, 0x3b741de00a, 0x76e83bc016ede, 0x76ebb781dc00a,
  0x3b7c1ce00c, 0x76f839c01aee0, 0x3b841c600e, 0x394006f12,
  0x78983b400af14, 0x78abc5800c0e2, 0x3c5c1e2008, 0x78b83c4012f18,
  0x78bbc601e0008, 0x3c641ce00a, 0x78cbc681cc00a, 0x3c6c1de00c,
  0x78dbc701dc00c, 0x3c741d200e, 0x39c006f30, 0x798838c00af32
]

private def clauses30 : List Nat := [
  0x799bcd000c0ea, 0x3cd41de008, 0x79abcd81dc008, 0x79b83c4016f38,
  0x79cbce81c800c, 0x3cec1da00e, 0x3a4006f4e, 0x7a783c400af50,
  0x7a8bd4800c0ee, 0x3d4c1c6008, 0x3ac006f6c, 0x7b6839c00af6e,
  0x7b7bdc000c0f0, 0x3dc41da008, 0x7b8bdc81d8008, 0x3dcc1d200a,
  0x7b983a4016f74, 0x7b9bdd01d000a, 0x7ba838c01af76, 0x7babdd81c400c,
  0x3ddc1ca00e, 0x7bb839401ef78, 0x7bbbde01c800e, 0x7bc83bc022f7a,
  0x7bcbde81dc010, 0x7bdbdf01ec012, 0x3df41e6014, 0x7be83cc02af7e,
  0x7bebdf81e4014, 0x3dfc1f6016, 0x7bf83ec02ef80, 0x7c0be081f8018,
  0x7c1be101e801a, 0x7c2be1820001c, 0x3e1c1f201e, 0x3b4006f8a,
  0x7c583bc00af8c, 0x7c6be3800c0e4, 0x3e3c1d6008, 0x7c783ac012f90,
  0x7c7be401d4008, 0x3e441c600a, 0x7c8be481c400a, 0x3e4c1d200c,
  0x7c9be501d000c, 0x3e541e200e, 0x7ca83c401ef96, 0x7cb839c022f98,
  0x7ccbe681e8012, 0x7cdbe701f4014, 0x3e741e6016, 0x3bc006fa8,
  0x7d483a400afaa, 0x7d5beb000c0ec, 0x3eb41ce008, 0x7d6839c012fae,
  0x7d6beb81cc008, 0x3ebc1ca00a, 0x7d78394016fb0, 0x7d7bec01c800a,
  0x3ec41e200c, 0x7d883c401afb2, 0x3ecc1d600e, 0x7d983ac01efb4,
  0x3ed41c6010, 0x7dabed81c4010, 0x7dbbee0200012, 0x7dcbee81f8014,
  0x3eec1fe016, 0x7dd83fc02efbc, 0x7debef81e8018, 0x7dfbf001f001a,
  0x3f041e601c, 0x3c4006fc6, 0x7e383ac00afc8, 0x7e4bf2800c0e8,
  0x7e58394012fcc, 0x7e5bf301c8008, 0x3f341de00a, 0x7e683bc016fce,
  0x7e6bf381dc00a, 0x3f3c1ce00c, 0x7e7839c01afd0, 0x3f441c600e,
  0x7e8bf481c400e, 0x7e9bf501d8010, 0x7eabf581f8012, 0x3f5c1f2014
]

private def baseF : List (Nat × Nat) :=
  (List.flatten [clauses0, clauses1, clauses2, clauses3, clauses4, clauses5, clauses6, clauses7, clauses8, clauses9, clauses10, clauses11, clauses12, clauses13, clauses14, clauses15, clauses16, clauses17, clauses18, clauses19, clauses20, clauses21, clauses22, clauses23, clauses24, clauses25, clauses26, clauses27, clauses28, clauses29, clauses30]).map (fun word => unpackClause 8 word (0,0))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem base_selected : baseF = filterMask 0xc95fd12032392b7fc48000644edf121923f37dec480000000031200000018ac480000006df120000000000000000005ff1202e5b2f7fc480a97cffff121966f3fffc4b6c8fcbfff1200000018bc480007c4fff1200000000000000000001712000000005c48000002abf12000000006c4800000000312000000000c4800000000312000000000c48000002fff1200003257fc480a964afff120001b13bfc480c8acafff12000000bffc480c924bfff12000000037c4800000000000000000000c480000000000000000000000000000000312000000000000000000003120000000000000000000fb12000000032c480000000bf1200000003644800000000312000000005c480000000bb1200000000000000000000000000000000000000000000000000000054480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000544800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031200000000000000000000312000000000c4800000000000000000000c48000000000000000000000000000000031200000000000000000000000000000000c48000000003120000000000000000000a712000000000000000000003120000000000005292496f712000000a52c480000000bf1200000002fc480000cabff12000000abbc480000caeff12000000000c480000000dd12000000006448000000003121922722aec4800000055b12000000000c480000c4a4b1200000000000000065ffff12000032f7fc480c8fcbfff120065b3fffc480c97dffff120324b2fffc480000ccfff12000000005c48000000003120000000000000000000000000000000000000000000000000000000000000000000000000001ffffc00000000312000000000000000000000000000000000000000000151200000000000000000000000ffeffffffe7fffffffffffffffffff9cc00810004000052800c00c00f2c4ffeffffffe7dfeefffffffffff0000fffffffffff0000fffffffffff0000fffffffffffffffffffffffffffffffffffffffffffffffe3ffffffffffffffffffffefffefffffffffe9040000040856cf8ecffbffffff7ffffbebffffffffffffffffffffffffffffffffffdffffffffffffffffffffff000000ffffffff000000ffffffff000000ffffffff000000ffffffffffffffadffffbf7d7fff80dad7f7f9f7ffdfefffffffffffffd8fffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffefeeef9defdffffa63e06f6f79819b56260476f79819b563606f6f79819b5fffffffffffffffffffffffffffffffffffffffffeffffffffffffccffffffffffffceffffffffffffffffffffffffffff200d3387009433 fullF := by
  decide +kernel

private def cube1 : List (Nat × Nat) := [(2 ^ 0, 0), (2 ^ 1, 0), (0, 2 ^ 2), (0, 2 ^ 3), (0, 2 ^ 16)]
private def cube2 : List (Nat × Nat) := [(2 ^ 0, 0), (2 ^ 1, 0), (0, 2 ^ 2), (0, 2 ^ 3), (2 ^ 16, 0)]
private def cube3 : List (Nat × Nat) := [(2 ^ 0, 0), (2 ^ 1, 0), (0, 2 ^ 2), (2 ^ 3, 0), (0, 2 ^ 96)]
private def cube4 : List (Nat × Nat) := [(2 ^ 0, 0), (2 ^ 1, 0), (0, 2 ^ 2), (2 ^ 3, 0), (2 ^ 96, 0)]

def H1 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube1, validCl a cl) → False

def H2 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube2, validCl a cl) → False

def H3 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube3, validCl a cl) → False

def H4 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube4, validCl a cl) → False

private theorem autL_ok : autsL.all (checkAuto 8 59186376) = true := by decide +kernel
private theorem autG_ok : autsG.all (checkAuto 16 g16Mask) = true := by decide +kernel
private theorem spec_ok (sp : Nat × Nat × Nat) (hsp : sp ∈ lexSpecs) :
    sp.1 < autsL.length ∧ sp.2.1 < autsG.length := by
  have h : lexSpecs.all (fun x => decide (x.1 < autsL.length) && decide (x.2.1 < autsG.length)) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp h sp hsp
  rwa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh

private theorem selected_edges (r r' : Fin 8 → Fin 16 → Bool)
    (h : lexValNat (extendRows 8 r) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r') (colOrderNat 8))
    (b0 : r 0 0 = true) (b1 : r 0 1 = true) (b2 : r 0 2 = false) :
    r' 0 0 = true ∧ r' 0 1 = true ∧ r' 0 2 = false := by
  change lexValNat _ ((0,0) :: (0,1) :: (0,2) :: _) ≤
    lexValNat _ ((0,0) :: (0,1) :: (0,2) :: _) at h
  have hr0 : prefer 0 0 (extendRows 8 r 0 0) = true := by simpa [extendRows, prefer, flipPin, b0]
  have e0 := lexValNat_head_ge h hr0
  have h0 : r' 0 0 = true := by simpa [extendRows, prefer, flipPin] using e0
  have equal0 : extendRows 8 r' 0 0 = extendRows 8 r 0 0 := by simp [extendRows, h0, b0]
  have tail0 := lexValNat_tail_ge h equal0
  have hr1 : prefer 0 1 (extendRows 8 r 0 1) = true := by simpa [extendRows, prefer, flipPin, b1]
  have e1 := lexValNat_head_ge tail0 hr1
  have h1 : r' 0 1 = true := by simpa [extendRows, prefer, flipPin] using e1
  have equal1 : extendRows 8 r' 0 1 = extendRows 8 r 0 1 := by simp [extendRows, h1, b1]
  have tail1 := lexValNat_tail_ge tail0 equal1
  have hr2 : prefer 0 2 (extendRows 8 r 0 2) = true := by simpa [extendRows, prefer, flipPin, b2]
  have e2 := lexValNat_head_ge tail1 hr2
  have h2 : r' 0 2 = false := by simpa [extendRows, prefer, flipPin] using e2
  exact ⟨h0, h1, h2⟩

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 h4 rows red0 red1 red2
  change HasClique 8 59186376 rows
  obtain ⟨r, transport, ge, lex⟩ := exists_lexmax_orbit 8 59186376 rows
  apply transport
  obtain ⟨b0,b1,b2⟩ := selected_edges rows r ge red0 red1 red2
  by_contra noClique
  let a0 : Nat → Bool := fun v =>
    if h : v < 128 then r ⟨v/16, by omega⟩ ⟨v%16, by omega⟩ else false
  have agree0 (i : Fin 8) (j : Fin 16) : a0 (i.val * 16 + j.val) = r i j := by
    have bound : i.val * 16 + j.val < 128 := by omega
    have hd : (i.val * 16 + j.val) / 16 = i.val := by omega
    have hm : (i.val * 16 + j.val) % 16 = j.val := by omega
    simp only [a0,bound,dite_true,hd,hm]
  obtain ⟨a, agree, sym⟩ := symClausesAux_sound lex autL_ok autG_ok lexSpecs 128 a0 le_rfl agree0 spec_ok
  have allClauses : ∀ cl ∈ baseF, validCl a cl := by
    intro cl hcl
    rw [base_selected] at hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h | h
    · have hr := ramseyClauses_sound agree0 noClique cl h
      exact validCl_agree hr.1 hr.2 agree
    · exact sym cl h
  have ha0 : a 0 = true := (agree 0 (by decide)).trans ((agree0 0 0).trans b0)
  have ha1 : a 1 = true := (agree 1 (by decide)).trans ((agree0 0 1).trans b1)
  have ha2 : a 2 = false := (agree 2 (by decide)).trans ((agree0 0 2).trans b2)
  have withPinned (cs : List (Nat × Nat)) (hcs : ∀ cl ∈ cs, validCl a cl) :
      ∀ cl ∈ (2^0,0) :: (2^1,0) :: (0,2^2) :: cs, validCl a cl :=
    cons_ok a _ _ (unitT a 0 ha0)
      (cons_ok a _ _ (unitT a 1 ha1) (cons_ok a _ _ (unitF a 2 ha2) hcs))
  cases hFirst : a 3
  · cases hLater : a 16
    · exact h1 a allClauses (withPinned _ (cons_ok a _ _ (unitF a 3 hFirst)
        (cons_ok a _ _ (unitF a 16 hLater) (nil_ok a))))
    · exact h2 a allClauses (withPinned _ (cons_ok a _ _ (unitF a 3 hFirst)
        (cons_ok a _ _ (unitT a 16 hLater) (nil_ok a))))
  · cases hLater : a 96
    · exact h3 a allClauses (withPinned _ (cons_ok a _ _ (unitT a 3 hFirst)
        (cons_ok a _ _ (unitF a 96 hLater) (nil_ok a))))
    · exact h4 a allClauses (withPinned _ (cons_ok a _ _ (unitT a 3 hFirst)
        (cons_ok a _ _ (unitT a 96 hLater) (nil_ok a))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
