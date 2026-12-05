import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1

/-!
# Exoo 39-Vertex Ramsey(3, 10) Lower Bound (Erdős 151)

Proves `OMA.R_Erdos151_erdos_151_R3_H4_R1.H2`: if `Erdos151.H m = 10`, then `40 ≤ m`.
We exhibit Geoffrey Exoo's 39-vertex triangle-free graph (`r3.10.39` complement) on `Fin 39` and
verify by pure kernel reduction (`decide`) both triangle-freeness and a branch-and-bound
certificate covering every non-neighborhood leaf with disjoint `v1`, `e2`, and `c5` blocks
whose independence-number upper bound is `< 10`. Any `m ≤ 39` yields an induced triangle-free
subgraph on `Fin m` of `Erdos151.H m ≤ 9`, ruling out `Erdos151.H m = 10`.
-/

open SimpleGraph

def e151_pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | 15 => 32768
  | 16 => 65536
  | 17 => 131072
  | 18 => 262144
  | 19 => 524288
  | 20 => 1048576
  | 21 => 2097152
  | 22 => 4194304
  | 23 => 8388608
  | 24 => 16777216
  | 25 => 33554432
  | 26 => 67108864
  | 27 => 134217728
  | 28 => 268435456
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 33 => 8589934592
  | 34 => 17179869184
  | 35 => 34359738368
  | 36 => 68719476736
  | 37 => 137438953472
  | 38 => 274877906944
  | _ => 0

def e151_row : Nat → Nat
  | 0 => 8665465938
  | 1 => 17330931845
  | 2 => 138782314762
  | 3 => 2686722580
  | 4 => 347926446121
  | 5 => 17718973008
  | 6 => 69831237793
  | 7 => 2223522114
  | 8 => 279323903620
  | 9 => 146298439976
  | 10 => 71408568577
  | 11 => 4336948738
  | 12 => 283551803428
  | 13 => 154754240584
  | 14 => 1344545936
  | 15 => 17450993921
  | 16 => 70334452226
  | 17 => 2189762596
  | 18 => 279257432136
  | 19 => 8725496976
  | 20 => 279259390468
  | 21 => 77448921128
  | 22 => 429775717440
  | 23 => 70351194241
  | 24 => 139629695234
  | 25 => 9210824784
  | 26 => 154787909761
  | 27 => 35771654402
  | 28 => 71542292996
  | 29 => 38965150760
  | 30 => 294347948100
  | 31 => 5654054024
  | 32 => 148714555664
  | 33 => 55870755329
  | 34 => 78454497314
  | 35 => 490297360384
  | 36 => 51818595408
  | 37 => 38742794756
  | 38 => 35438989584
  | _ => 0

def e151_adj (u v : Nat) : Bool :=
  (e151_row u / e151_pow2 v) % 2 == 1

def e151_checkSymm : Bool :=
  (List.range 39).all fun u => (List.range 39).all fun v => e151_adj u v == e151_adj v u

def e151_checkIrrefl : Bool :=
  (List.range 39).all fun u => !e151_adj u u

def e151_checkTri : Bool :=
  (List.range 39).all fun u =>
    (List.range 39).all fun v =>
      !e151_adj u v || (List.range 39).all fun w => !(e151_adj u w && e151_adj v w)

lemma e151_checkSymm_ok : e151_checkSymm = true := by decide
lemma e151_checkIrrefl_ok : e151_checkIrrefl = true := by decide
lemma e151_checkTri_ok : e151_checkTri = true := by decide

lemma e151_adj_symm {u v : Fin 39} (h : e151_adj u.1 v.1 = true) :
    e151_adj v.1 u.1 = true := by
  have h1 := List.all_eq_true.mp e151_checkSymm_ok u.1 (List.mem_range.mpr u.2)
  have h2 := List.all_eq_true.mp h1 v.1 (List.mem_range.mpr v.2)
  rw [← beq_iff_eq.mp h2]
  exact h

lemma e151_adj_irrefl (u : Fin 39) : e151_adj u.1 u.1 = false := by
  have h1 := List.all_eq_true.mp e151_checkIrrefl_ok u.1 (List.mem_range.mpr u.2)
  simpa using h1

def e151_graph : SimpleGraph (Fin 39) where
  Adj u v := e151_adj u.1 v.1 = true
  symm := ⟨fun _ _ h => e151_adj_symm h⟩
  loopless := ⟨fun u h => by
    have hir := e151_adj_irrefl u
    rw [h] at hir
    cases hir⟩

lemma e151_graph_triFree : e151_graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hab' : e151_adj a.1 b.1 = true := hs.isClique (by simp) (by simp) hab
  have hac' : e151_adj a.1 c.1 = true := hs.isClique (by simp) (by simp) hac
  have hbc' : e151_adj b.1 c.1 = true := hs.isClique (by simp) (by simp) hbc
  have h1 := List.all_eq_true.mp e151_checkTri_ok a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr b.2)
  rw [hab'] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 c.1 (List.mem_range.mpr c.2)
  rw [hac', hbc'] at h3
  simp at h3

inductive E151Block where
  | v1 (a : Nat)
  | e2 (a b : Nat)
  | c5 (a b c d e : Nat)

inductive E151Cert where
  | leaf (blocks : List E151Block)
  | branch (v : Nat) (tIn tOut : E151Cert)

def e151_blockMem (x : Nat) : E151Block → Bool
  | .v1 a => x == a
  | .e2 a b => x == a || x == b
  | .c5 a b c d e => x == a || x == b || x == c || x == d || x == e

def e151_blockValid : E151Block → Bool
  | .v1 a => Nat.ble (a + 1) 39
  | .e2 a b => Nat.ble (a + 1) 39 && Nat.ble (b + 1) 39 && e151_adj a b
  | .c5 a b c d e =>
      Nat.ble (a + 1) 39 && Nat.ble (b + 1) 39 && Nat.ble (c + 1) 39 &&
      Nat.ble (d + 1) 39 && Nat.ble (e + 1) 39 &&
      e151_adj a b && e151_adj b c && e151_adj c d && e151_adj d e && e151_adj e a

def e151_blockCap : E151Block → Nat
  | .v1 _ => 1
  | .e2 _ _ => 1
  | .c5 _ _ _ _ _ => 2

def e151_blocksMem (x : Nat) (blocks : List E151Block) : Bool :=
  blocks.any (e151_blockMem x)

def e151_capSum : List E151Block → Nat
  | [] => 0
  | b :: bs => e151_blockCap b + e151_capSum bs

def e151_checkCert : E151Cert → List Nat → Nat → Bool
  | .leaf blocks, rem, need =>
      blocks.all e151_blockValid &&
      rem.all (fun x => e151_blocksMem x blocks) &&
      Nat.ble (e151_capSum blocks + 1) need
  | .branch v tIn tOut, rem, need =>
      if need == 0 then false
      else
        Nat.ble (v + 1) 39 &&
        e151_checkCert tIn (rem.filter (fun x => x != v && !e151_adj v x)) (need - 1) &&
        e151_checkCert tOut (rem.filter (fun x => x != v)) need

lemma e151_lt_of_ble {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h

lemma e151_edge_card_le {s : Finset (Fin 39)} (hs : e151_graph.IsIndepSet (s : Set (Fin 39)))
    {a b : Nat} (ha : a < 39) (hb : b < 39) (hadj : e151_adj a b = true) :
    (s.filter (fun x : Fin 39 => x.1 == a || x.1 == b)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  by_contra hxy
  have hxv := (Finset.mem_filter.mp hx).1
  have hyv := (Finset.mem_filter.mp hy).1
  have hxab := (Finset.mem_filter.mp hx).2
  have hyab := (Finset.mem_filter.mp hy).2
  have hneq : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  simp only [Bool.or_eq_true, beq_iff_eq] at hxab hyab
  rcases hxab with hxa | hxa <;> rcases hyab with hye | hye
  · exact hneq (hxa.trans hye.symm)
  · have h1 : x = ⟨a, ha⟩ := Fin.ext hxa
    have h2 : y = ⟨b, hb⟩ := Fin.ext hye
    subst h1; subst h2
    exact hs hxv hyv hxy hadj
  · have h1 : x = ⟨b, hb⟩ := Fin.ext hxa
    have h2 : y = ⟨a, ha⟩ := Fin.ext hye
    subst h1; subst h2
    exact hs hxv hyv hxy (e151_adj_symm (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hadj)
  · exact hneq (hxa.trans hye.symm)

lemma e151_block_card_le {s : Finset (Fin 39)} (hs : e151_graph.IsIndepSet (s : Set (Fin 39)))
    {b : E151Block} (hb : e151_blockValid b = true) :
    (s.filter (fun x => e151_blockMem x.1 b = true)).card ≤ e151_blockCap b := by
  cases b with
  | v1 a =>
    dsimp only [e151_blockValid] at hb
    have ha : a < 39 := e151_lt_of_ble hb
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hxa := beq_iff_eq.mp (Finset.mem_filter.mp hx).2
    have hya := beq_iff_eq.mp (Finset.mem_filter.mp hy).2
    exact Fin.ext (hxa.trans hya.symm)
  | e2 a b =>
    dsimp only [e151_blockValid] at hb
    simp only [Bool.and_eq_true] at hb
    exact e151_edge_card_le hs (e151_lt_of_ble hb.1.1) (e151_lt_of_ble hb.1.2) hb.2
  | c5 a b c d e =>
    dsimp only [e151_blockValid] at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb'⟩, hc⟩, hd⟩, he⟩, hab⟩, hbc⟩, hcd⟩, hde⟩, hea⟩ := hb
    have ha' : a < 39 := e151_lt_of_ble ha
    have hb'' : b < 39 := e151_lt_of_ble hb'
    have hc' : c < 39 := e151_lt_of_ble hc
    have hd' : d < 39 := e151_lt_of_ble hd
    have he' : e < 39 := e151_lt_of_ble he
    let t := s.filter (fun x : Fin 39 => e151_blockMem x.1 (.c5 a b c d e) = true)
    change t.card ≤ 2
    by_cases hmem : (⟨e, he'⟩ : Fin 39) ∈ s
    · have hsub : t ⊆ insert ⟨e, he'⟩ (s.filter (fun x : Fin 39 => x.1 == b || x.1 == c)) := by
        intro x hx
        have hxs := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        dsimp only [e151_blockMem] at hxm
        simp only [Bool.or_eq_true, beq_iff_eq] at hxm
        rcases hxm with (((hxa | hxb) | hxc) | hxd) | hxe
        · refine False.elim (hs hmem hxs ?_ ?_)
          · intro h
            have hne : e ≠ a := fun heq => by
              have hir := e151_adj_irrefl ⟨e, he'⟩
              rw [← heq] at hea
              rw [hea] at hir
              cases hir
            exact hne ((congrArg Fin.val h).trans hxa)
          · change e151_adj e x.1 = true
            rw [hxa]
            exact hea
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxs, by simp [hxb]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxs, by simp [hxc]⟩)
        · refine False.elim (hs hxs hmem ?_ ?_)
          · intro h
            have hne : d ≠ e := fun heq => by
              have hir := e151_adj_irrefl ⟨e, he'⟩
              rw [heq] at hde
              rw [hde] at hir
              cases hir
            exact hne (hxd.symm.trans (congrArg Fin.val h))
          · change e151_adj x.1 e = true
            rw [hxd]
            exact hde
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hxe))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hbc_card := e151_edge_card_le hs hb'' hc' hbc
      omega
    · have hsub : t ⊆ s.filter (fun x : Fin 39 => x.1 == a || x.1 == b) ∪
          s.filter (fun x : Fin 39 => x.1 == c || x.1 == d) := by
        intro x hx
        have hxs := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        dsimp only [e151_blockMem] at hxm
        simp only [Bool.or_eq_true, beq_iff_eq] at hxm
        rcases hxm with (((hxa | hxb) | hxc) | hxd) | hxe
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxa]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxb]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxc]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxd]⟩)
        · exact False.elim (hmem (by convert hxs using 1; exact Fin.ext hxe.symm))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hab_card := e151_edge_card_le hs ha' hb'' hab
      have hcd_card := e151_edge_card_le hs hc' hd' hcd
      omega

lemma e151_blocks_card_le {s : Finset (Fin 39)} (hs : e151_graph.IsIndepSet (s : Set (Fin 39)))
    : ∀ (blocks : List E151Block), blocks.all e151_blockValid = true →
      ∀ (t : Finset (Fin 39)), t ⊆ s → (∀ x ∈ t, e151_blocksMem x.1 blocks = true) →
        t.card ≤ e151_capSum blocks
  | [], _, t, _, htmem => by
    have hempty : t = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have hm := htmem x hx
      simp [e151_blocksMem] at hm
    simp [hempty, e151_capSum]
  | b :: bs, hval, t, hsub, htmem => by
    simp only [List.all_cons, Bool.and_eq_true] at hval
    let tb := t.filter (fun x => e151_blockMem x.1 b = true)
    let tr := t.filter (fun x => e151_blockMem x.1 b = false)
    have hdisj : Disjoint tb tr := Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rw [h1] at h2
      cases h2
    have hunion : t = tb ∪ tr := by
      ext x
      simp only [Finset.mem_union, tb, tr, Finset.mem_filter]
      cases hbm : e151_blockMem x.1 b <;> simp
    have htb_sub : tb ⊆ s.filter (fun x => e151_blockMem x.1 b = true) := fun x hx =>
      Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have htb_le : tb.card ≤ e151_blockCap b :=
      (Finset.card_le_card htb_sub).trans (e151_block_card_le hs hval.1)
    have htr_le : tr.card ≤ e151_capSum bs := by
      apply e151_blocks_card_le hs bs hval.2 tr (fun x hx => hsub (Finset.mem_filter.mp hx).1)
      intro x hx
      have hxt := (Finset.mem_filter.mp hx).1
      have hxnb := (Finset.mem_filter.mp hx).2
      have hm := htmem x hxt
      dsimp only [e151_blocksMem] at hm ⊢
      simp only [List.any_cons, Bool.or_eq_true] at hm
      rcases hm with hxb | hxbs
      · rw [hxb] at hxnb
        cases hxnb
      · exact hxbs
    have hcard : t.card = tb.card + tr.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    dsimp only [e151_capSum]
    omega

lemma e151_checkCert_sound :
    ∀ (c : E151Cert) (rem : List Nat) (need : Nat),
      e151_checkCert c rem need = true →
      ∀ (s : Finset (Fin 39)), e151_graph.IsIndepSet (s : Set (Fin 39)) →
        (∀ x ∈ s, x.1 ∈ rem) → need ≤ s.card → False
  | .leaf blocks, rem, need, hc, s, hs, hrem, hneed => by
    dsimp only [e151_checkCert] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hval, hall⟩, hcap⟩ := hc
    have hcap_lt : e151_capSum blocks < need := e151_lt_of_ble hcap
    have hle : s.card ≤ e151_capSum blocks := by
      apply e151_blocks_card_le hs blocks hval s (Finset.Subset.refl s)
      intro x hx
      exact List.all_eq_true.mp hall x.1 (hrem x hx)
    omega
  | .branch v tIn tOut, rem, need, hc, s, hs, hrem, hneed => by
    dsimp only [e151_checkCert] at hc
    by_cases hn0 : need = 0
    · simp [hn0] at hc
    have hne0 : (need == 0) = false := beq_false_of_ne hn0
    rw [if_neg (by simp [hne0])] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hv_ble, hcIn⟩, hcOut⟩ := hc
    have hv : v < 39 := e151_lt_of_ble hv_ble
    by_cases hvs : (⟨v, hv⟩ : Fin 39) ∈ s
    · let s' := s.erase ⟨v, hv⟩
      have hs' : e151_graph.IsIndepSet (s' : Set (Fin 39)) :=
        fun x hx y hy hxy => hs (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
      have hrem' : ∀ x ∈ s', x.1 ∈ rem.filter (fun u => u != v && !e151_adj v u) := by
        intro x hx
        have hxs := Finset.mem_of_mem_erase hx
        have hne : x ≠ ⟨v, hv⟩ := (Finset.mem_erase.mp hx).1
        have hne_val : x.1 ≠ v := fun h => hne (Fin.ext h)
        have hnadj : e151_adj v x.1 = false := by
          by_contra h
          have hadj : e151_adj v x.1 = true := Bool.eq_true_of_not_eq_false h
          exact hs hvs hxs hne.symm hadj
        exact List.mem_filter.mpr ⟨hrem x hxs, by simp [hne_val, hnadj]⟩
      have hcard' : need - 1 ≤ s'.card := by
        rw [Finset.card_erase_of_mem hvs]
        omega
      exact e151_checkCert_sound tIn _ (need - 1) hcIn s' hs' hrem' hcard'
    · have hrem' : ∀ x ∈ s, x.1 ∈ rem.filter (fun u => u != v) := by
        intro x hx
        have hne : x.1 ≠ v := fun h => hvs (by convert hx using 1; exact Fin.ext h.symm)
        exact List.mem_filter.mpr ⟨hrem x hx, bne_iff_ne.mpr hne⟩
      exact e151_checkCert_sound tOut _ need hcOut s hs hrem' hneed

def e151_cert_00 : E151Cert :=
  .branch 38
    (
      .leaf [.c5 2 17 31 24 37, .c5 7 14 21 27 19, .e2 0 6, .e2 9 11]
    )
    (
      .branch 7
        (
          .leaf [.c5 2 12 11 9 20, .e2 0 4, .e2 17 18, .e2 21 27, .e2 24 37]
        )
        (
          .branch 24
            (
              .leaf [.c5 4 14 21 27 19, .e2 0 6, .e2 2 17, .e2 9 11]
            )
            (
              .branch 2
                (
                  .leaf [.c5 0 4 14 18 6, .e2 9 11, .e2 19 27, .v1 21, .v1 31]
                )
                (
                  .branch 19
                    (
                      .leaf [.e2 0 6, .e2 8 9, .e2 11 12, .e2 14 21, .e2 17 31, .v1 37]
                    )
                    (
                      .leaf [.c5 0 4 14 18 6, .c5 8 9 20 21 27, .e2 11 12, .e2 17 31, .v1 37]
                    )
                )
            )
        )
    )

def e151_cert_01 : E151Cert :=
  .branch 24
    (
      .branch 6
        (
          .branch 21
            (
              .leaf [.e2 2 17, .e2 9 11, .e2 19 4, .v1 26, .v1 38]
            )
            (
              .leaf [.c5 9 11 15 19 33, .e2 2 17, .e2 14 4, .e2 26 27, .v1 38]
            )
        )
        (
          .branch 21
            (
              .leaf [.c5 0 4 19 7 26, .e2 9 11, .e2 13 17, .e2 2 30, .v1 38]
            )
            (
              .branch 19
                (
                  .leaf [.c5 2 17 13 14 30, .e2 0 26, .e2 9 11, .e2 22 38, .v1 36]
                )
                (
                  .branch 14
                    (
                      .leaf [.c5 0 15 11 9 33, .e2 2 17, .e2 22 38, .e2 26 27, .v1 36]
                    )
                    (
                      .leaf [.c5 0 15 11 9 33, .c5 2 17 13 27 30, .e2 7 26, .e2 22 38, .e2 4 36]
                    )
                )
            )
        )
    )
    (
      .branch 38
        (
          .branch 7
            (
              .leaf [.c5 0 15 11 9 33, .e2 36 21, .e2 27 13, .e2 17 2, .v1 37]
            )
            (
              .branch 27
                (
                  .leaf [.c5 0 15 11 9 33, .e2 6 36, .e2 31 17, .e2 2 37, .v1 14]
                )
                (
                  .leaf [.c5 0 1 2 37 26, .c5 6 13 14 21 36, .c5 9 11 15 19 33, .e2 17 31]
                )
            )
        )
        (
          .branch 26
            (
              .branch 2
                (
                  .leaf [.c5 4 14 13 6 36, .c5 9 11 15 19 33, .e2 21 22, .v1 31]
                )
                (
                  .branch 21
                    (
                      .leaf [.c5 6 13 17 31 30, .e2 1 11, .e2 4 19, .e2 8 9]
                    )
                    (
                      .branch 6
                        (
                          .leaf [.c5 8 9 33 19 15, .e2 1 11, .e2 4 14, .e2 17 31]
                        )
                        (
                          .leaf [.c5 8 9 33 19 15, .c5 13 14 30 31 17, .e2 1 11, .e2 4 36, .v1 22]
                        )
                    )
                )
            )
            (
              .branch 21
                (
                  .branch 6
                    (
                      .leaf [.c5 1 2 8 9 11, .e2 4 19, .e2 17 31, .v1 12, .v1 37]
                    )
                    (
                      .leaf [.c5 0 1 7 19 4, .c5 2 8 9 11 12, .e2 18 17, .e2 13 37, .e2 30 31]
                    )
                )
                (
                  .branch 8
                    (
                      .branch 13
                        (
                          .leaf [.e2 11 1, .e2 18 19, .e2 30 31, .e2 33 0, .e2 4 36, .v1 22]
                        )
                        (
                          .branch 6
                            (
                              .leaf [.e2 1 11, .e2 12 33, .e2 14 4, .e2 17 31, .e2 19 20, .v1 37]
                            )
                            (
                              .leaf [.c5 0 1 11 12 33, .c5 14 18 17 31 30, .e2 20 19, .e2 4 36, .e2 22 37]
                            )
                        )
                    )
                    (
                      .branch 19
                        (
                          .branch 12
                            (
                              .leaf [.e2 1 0, .e2 9 37, .e2 14 30, .e2 17 31, .e2 22 6, .v1 36]
                            )
                            (
                              .leaf [.c5 0 1 2 30 6, .e2 11 9, .e2 14 13, .e2 17 31, .e2 22 37, .v1 36]
                            )
                        )
                        (
                          .branch 13
                            (
                              .branch 1
                                (
                                  .leaf [.e2 4 36, .e2 9 33, .e2 30 31, .v1 15, .v1 18, .v1 22]
                                )
                                (
                                  .leaf [.c5 0 15 11 9 33, .e2 2 30, .e2 4 36, .e2 7 31, .v1 18, .v1 22]
                                )
                            )
                            (
                              .branch 0
                                (
                                  .leaf [.c5 2 12 11 9 20, .c5 7 14 18 17 31, .e2 22 37, .e2 27 30, .v1 36]
                                )
                                (
                                  .branch 30
                                    (
                                      .leaf [.e2 4 36, .e2 7 1, .e2 15 11, .e2 12 33, .e2 17 18, .e2 20 9, .e2 22 37]
                                    )
                                    (
                                      .branch 2
                                        (
                                          .branch 6
                                            (
                                              .leaf [.e2 4 14, .e2 15 11, .e2 9 33, .v1 27, .v1 31]
                                            )
                                            (
                                              .leaf [.e2 15 11, .e2 9 33, .e2 18 14, .e2 4 36, .e2 7 31, .v1 22, .v1 27]
                                            )
                                        )
                                        (
                                          .branch 7
                                            (
                                              .leaf [.e2 4 36, .e2 15 11, .e2 12 33, .e2 17 18, .e2 20 9, .e2 22 37, .v1 27]
                                            )
                                            (
                                              .leaf [.c5 4 14 18 6 36, .e2 15 11, .e2 1 27, .e2 12 33, .e2 17 31, .e2 20 9, .e2 22 37]
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_cert_10 : E151Cert :=
  .branch 26
    (
      .branch 8
        (
          .leaf [.c5 3 13 14 30 31, .e2 1 11, .e2 5 17, .e2 19 33, .v1 22]
        )
        (
          .branch 30
            (
              .leaf [.c5 3 9 5 17 13, .c5 11 15 19 33 32, .e2 1 24, .v1 22]
            )
            (
              .branch 9
                (
                  .leaf [.c5 1 2 17 31 24, .e2 13 14, .e2 15 19, .e2 22 38, .v1 32]
                )
                (
                  .leaf [.c5 1 2 3 31 24, .c5 11 15 19 33 32, .e2 5 17, .e2 13 14, .e2 22 38]
                )
            )
        )
    )
    (
      .branch 24
        (
          .branch 33
            (
              .branch 30
                (
                  .leaf [.e2 3 13, .e2 5 17, .e2 11 15, .v1 7, .v1 22]
                )
                (
                  .leaf [.e2 5 17, .e2 2 3, .e2 7 14, .e2 11 15, .e2 13 27, .e2 22 38]
                )
            )
            (
              .branch 30
                (
                  .leaf [.c5 3 9 5 17 13, .e2 0 15, .e2 7 19, .e2 11 32, .v1 22]
                )
                (
                  .leaf [.c5 2 3 9 5 17, .c5 7 14 13 27 19, .e2 0 15, .e2 11 32, .e2 22 38]
                )
            )
        )
        (
          .branch 32
            (
              .branch 13
                (
                  .leaf [.c5 0 1 7 19 15, .e2 2 30, .e2 5 9, .e2 22 38, .v1 25]
                )
                (
                  .branch 1
                    (
                      .leaf [.e2 3 9, .e2 14 30, .e2 15 19, .e2 22 38, .e2 12 5, .e2 17 25]
                    )
                    (
                      .leaf [.c5 2 3 9 5 12, .c5 7 14 30 27 19, .e2 0 15, .e2 17 25, .e2 22 38]
                    )
                )
            )
            (
              .branch 33
                (
                  .branch 2
                    (
                      .leaf [.e2 11 15, .e2 22 38, .e2 18 14, .e2 7 31, .e2 13 27, .v1 5]
                    )
                    (
                      .branch 13
                        (
                          .leaf [.c5 1 7 8 15 11, .e2 18 38, .e2 30 31, .v1 5, .v1 22]
                        )
                        (
                          .branch 7
                            (
                              .leaf [.e2 3 18, .e2 5 17, .e2 11 15, .e2 20 38, .e2 22 37, .e2 27 30]
                            )
                            (
                              .leaf [.c5 1 11 15 8 27, .c5 3 18 14 30 31, .e2 5 17, .e2 20 38, .e2 22 37]
                            )
                        )
                    )
                )
                (
                  .branch 2
                    (
                      .branch 19
                        (
                          .leaf [.e2 5 9, .e2 11 25, .e2 13 14, .e2 22 38, .v1 0, .v1 31]
                        )
                        (
                          .leaf [.e2 0 15, .e2 5 9, .e2 11 25, .e2 22 38, .e2 18 14, .e2 7 31, .e2 13 27]
                        )
                    )
                    (
                      .branch 13
                        (
                          .leaf [.c5 0 1 7 8 15, .e2 5 9, .e2 11 25, .e2 19 18, .e2 22 38, .e2 30 31]
                        )
                        (
                          .branch 9
                            (
                              .branch 7
                                (
                                  .leaf [.e2 0 15, .e2 12 38, .e2 18 17, .e2 27 30, .v1 22, .v1 25]
                                )
                                (
                                  .leaf [.c5 0 1 27 19 15, .c5 14 18 17 31 30, .e2 12 38, .v1 22, .v1 25]
                                )
                            )
                            (
                              .branch 19
                                (
                                  .leaf [.c5 5 12 11 25 17, .e2 0 1, .e2 3 31, .e2 8 38, .e2 14 30, .e2 22 37]
                                )
                                (
                                  .branch 7
                                    (
                                      .leaf [.c5 5 12 11 25 17, .e2 0 15, .e2 3 18, .e2 20 38, .e2 22 37, .e2 27 30]
                                    )
                                    (
                                      .leaf [.c5 0 1 27 8 15, .c5 3 18 14 30 31, .c5 5 12 11 25 17, .e2 20 38, .e2 22 37]
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_cert_11 : E151Cert :=
  .branch 18
    (
      .branch 34
        (
          .branch 8
            (
              .leaf [.c5 0 4 25 11 23, .e2 12 16, .e2 20 21, .e2 28 31, .e2 35 37]
            )
            (
              .branch 11
                (
                  .leaf [.c5 2 20 21 27 28, .e2 0 4, .e2 7 31, .e2 35 37, .v1 16]
                )
                (
                  .branch 28
                    (
                      .leaf [.e2 7 23, .e2 10 0, .e2 4 25, .e2 12 16, .e2 20 21, .e2 35 37]
                    )
                    (
                      .leaf [.c5 0 10 31 7 23, .c5 2 12 16 9 20, .e2 4 25, .e2 21 27, .e2 35 37]
                    )
                )
            )
        )
        (
          .branch 9
            (
              .branch 27
                (
                  .leaf [.c5 0 10 31 7 23, .e2 2 12, .e2 4 25, .v1 15, .v1 22]
                )
                (
                  .branch 0
                    (
                      .leaf [.e2 7 31, .e2 13 12, .e2 2 30, .e2 21 22, .v1 25, .v1 35]
                    )
                    (
                      .branch 31
                        (
                          .leaf [.e2 1 2, .e2 4 25, .e2 12 13, .e2 15 21, .e2 22 23, .v1 35]
                        )
                        (
                          .leaf [.c5 1 2 30 23 7, .e2 4 25, .e2 10 22, .e2 12 13, .e2 15 21, .v1 35]
                        )
                    )
                )
            )
            (
              .branch 11
                (
                  .branch 27
                    (
                      .leaf [.e2 5 4, .e2 0 33, .e2 7 31, .e2 16 22, .e2 20 2, .v1 37]
                    )
                    (
                      .branch 2
                        (
                          .leaf [.c5 0 4 5 21 33, .e2 7 31, .e2 16 22, .v1 13, .v1 35]
                        )
                        (
                          .leaf [.c5 0 4 5 21 33, .c5 16 22 28 31 30, .e2 7 8, .e2 20 13, .e2 35 37]
                        )
                    )
                )
                (
                  .branch 27
                    (
                      .branch 0
                        (
                          .leaf [.c5 2 12 16 22 37, .e2 7 31, .v1 5, .v1 20, .v1 25]
                        )
                        (
                          .branch 22
                            (
                              .leaf [.c5 4 5 12 33 25, .e2 2 20, .e2 7 31, .v1 15]
                            )
                            (
                              .leaf [.c5 4 5 12 33 25, .e2 10 31, .e2 7 23, .e2 15 16, .e2 20 2, .v1 37]
                            )
                        )
                    )
                    (
                      .branch 2
                        (
                          .branch 0
                            (
                              .leaf [.e2 5 21, .e2 7 31, .e2 16 22, .v1 13, .v1 25, .v1 35]
                            )
                            (
                              .leaf [.c5 4 5 21 33 25, .c5 7 23 22 10 31, .e2 15 16, .v1 13, .v1 35]
                            )
                        )
                        (
                          .branch 22
                            (
                              .leaf [.c5 0 1 7 8 15, .c5 4 5 12 33 25, .e2 13 20, .e2 30 31, .v1 35]
                            )
                            (
                              .branch 0
                                (
                                  .leaf [.c5 5 12 13 20 21, .e2 8 7, .e2 16 30, .e2 28 31, .e2 35 37, .v1 25]
                                )
                                (
                                  .branch 21
                                    (
                                      .leaf [.c5 1 7 23 30 16, .e2 4 25, .e2 8 10, .e2 12 13, .e2 28 31, .e2 35 37]
                                    )
                                    (
                                      .branch 7
                                        (
                                          .leaf [.c5 4 5 12 33 25, .e2 20 13, .e2 28 15, .e2 16 30, .e2 35 37, .v1 10]
                                        )
                                        (
                                          .leaf [.c5 4 5 12 33 25, .c5 8 10 31 28 15, .e2 1 16, .e2 20 13, .e2 23 30, .e2 35 37]
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )
    (
      .branch 22
        (
          .branch 33
            (
              .branch 2
                (
                  .leaf [.c5 7 14 13 27 26, .e2 4 5, .e2 11 15, .e2 24 31]
                )
                (
                  .branch 31
                    (
                      .leaf [.c5 1 11 15 8 27, .e2 5 4, .e2 14 13, .e2 20 26]
                    )
                    (
                      .leaf [.c5 1 7 8 15 11, .c5 3 4 5 17 13, .e2 14 30, .e2 24 20, .e2 26 27]
                    )
                )
            )
            (
              .branch 27
                (
                  .branch 4
                    (
                      .leaf [.c5 2 12 11 9 20, .e2 7 31, .v1 15, .v1 17, .v1 24]
                    )
                    (
                      .leaf [.c5 2 3 9 5 12, .c5 11 25 17 31 32, .e2 0 15, .e2 7 14, .e2 20 24]
                    )
                )
                (
                  .branch 20
                    (
                      .branch 4
                        (
                          .leaf [.c5 1 7 8 15 11, .e2 17 31, .v1 12, .v1 30, .v1 35]
                        )
                        (
                          .leaf [.c5 0 1 7 8 15, .c5 5 12 11 25 17, .e2 3 31, .e2 14 30, .v1 35]
                        )
                    )
                    (
                      .branch 4
                        (
                          .branch 12
                            (
                              .leaf [.e2 1 7, .e2 9 8, .e2 17 31, .v1 15, .v1 30, .v1 35]
                            )
                            (
                              .branch 24
                                (
                                  .leaf [.e2 7 26, .e2 9 11, .e2 13 17, .e2 2 30, .v1 15, .v1 35]
                                )
                                (
                                  .leaf [.c5 1 2 8 9 11, .e2 13 17, .e2 26 7, .e2 30 31, .v1 15, .v1 35]
                                )
                            )
                        )
                        (
                          .branch 12
                            (
                              .branch 7
                                (
                                  .leaf [.e2 0 15, .e2 3 9, .e2 17 25, .v1 30, .v1 32, .v1 35]
                                )
                                (
                                  .leaf [.c5 3 9 8 32 31, .e2 1 0, .e2 14 30, .e2 15 19, .e2 17 25, .v1 35]
                                )
                            )
                            (
                              .branch 8
                                (
                                  .leaf [.c5 0 1 11 25 26, .c5 3 13 14 30 31, .e2 5 17, .v1 19, .v1 35]
                                )
                                (
                                  .branch 31
                                    (
                                      .leaf [.c5 0 1 11 25 26, .e2 5 9, .e2 13 14, .e2 15 19, .v1 2, .v1 35]
                                    )
                                    (
                                      .branch 11
                                        (
                                          .leaf [.c5 2 3 13 14 30, .e2 0 26, .e2 5 17, .e2 7 19, .v1 24, .v1 35]
                                        )
                                        (
                                          .branch 2
                                            (
                                              .leaf [.c5 0 15 19 7 26, .e2 5 9, .e2 13 14, .e2 24 25, .v1 32, .v1 35]
                                            )
                                            (
                                              .branch 7
                                                (
                                                  .leaf [.c5 3 9 5 17 13, .e2 0 15, .e2 24 25, .v1 30, .v1 32, .v1 35]
                                                )
                                                (
                                                  .leaf [.c5 0 1 24 25 26, .c5 3 9 5 17 13, .e2 14 30, .e2 15 19, .v1 32, .v1 35]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
        (
          .branch 27
            (
              .branch 4
                (
                  .branch 24
                    (
                      .leaf [.c5 9 11 15 34 33, .e2 2 17, .e2 6 7, .v1 10, .v1 16]
                    )
                    (
                      .branch 11
                        (
                          .leaf [.e2 6 7, .e2 16 17, .e2 20 2, .e2 33 34, .v1 31, .v1 37]
                        )
                        (
                          .branch 16
                            (
                              .leaf [.e2 6 7, .e2 10 31, .e2 20 2, .e2 33 34, .v1 23, .v1 37]
                            )
                            (
                              .leaf [.c5 2 12 33 9 20, .e2 6 7, .e2 10 31, .e2 15 34, .e2 17 23, .v1 37]
                            )
                        )
                    )
                )
                (
                  .branch 12
                    (
                      .branch 7
                        (
                          .leaf [.e2 3 9, .e2 10 0, .e2 15 34, .e2 17 25, .e2 20 32, .v1 37]
                        )
                        (
                          .leaf [.c5 0 6 25 17 23, .c5 3 9 20 32 31, .e2 10 14, .e2 15 34, .v1 37]
                        )
                    )
                    (
                      .branch 25
                        (
                          .branch 31
                            (
                              .leaf [.c5 5 9 16 15 34, .e2 0 23, .e2 37 2, .e2 20 38, .v1 14]
                            )
                            (
                              .leaf [.c5 0 10 14 7 23, .c5 5 9 16 15 34, .e2 3 2, .e2 37 32, .e2 20 38]
                            )
                        )
                        (
                          .branch 9
                            (
                              .leaf [.c5 0 6 7 14 10, .e2 2 17, .e2 15 34, .e2 23 24, .e2 31 32, .v1 38]
                            )
                            (
                              .branch 17
                                (
                                  .leaf [.c5 0 6 7 14 10, .c5 11 15 34 33 32, .e2 37 24, .e2 20 38, .v1 3]
                                )
                                (
                                  .branch 31
                                    (
                                      .branch 15
                                        (
                                          .leaf [.e2 5 6, .e2 37 2, .e2 20 38, .v1 14, .v1 23, .v1 33]
                                        )
                                        (
                                          .leaf [.c5 0 6 5 34 33, .e2 11 23, .e2 37 2, .e2 20 38, .v1 14, .v1 16]
                                        )
                                    )
                                    (
                                      .branch 0
                                        (
                                          .leaf [.e2 3 2, .e2 5 34, .e2 7 14, .e2 11 32, .e2 37 24, .e2 20 38, .v1 16]
                                        )
                                        (
                                          .branch 32
                                            (
                                              .leaf [.e2 2 3, .e2 10 14, .e2 16 15, .e2 24 23, .e2 7 6, .e2 5 34, .v1 38]
                                            )
                                            (
                                              .leaf [.c5 7 14 10 11 23, .e2 3 2, .e2 6 5, .e2 16 15, .e2 33 34, .e2 37 24, .e2 20 38]
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
            (
              .branch 20
                (
                  .branch 15
                    (
                      .branch 25
                        (
                          .leaf [.e2 1 7, .e2 3 31, .e2 5 12, .e2 10 14, .e2 23 30, .e2 35 37]
                        )
                        (
                          .branch 23
                            (
                              .leaf [.c5 3 4 14 10 31, .e2 6 5, .e2 12 33, .e2 35 37, .v1 1]
                            )
                            (
                              .leaf [.c5 3 4 5 17 31, .e2 1 7, .e2 6 30, .e2 10 14, .e2 12 33, .e2 35 37]
                            )
                        )
                    )
                    (
                      .branch 33
                        (
                          .branch 31
                            (
                              .leaf [.e2 6 5, .e2 4 14, .e2 16 1, .e2 11 23, .v1 8, .v1 37]
                            )
                            (
                              .branch 14
                                (
                                  .leaf [.c5 1 11 23 17 16, .e2 5 6, .v1 3, .v1 8, .v1 37]
                                )
                                (
                                  .branch 16
                                    (
                                      .leaf [.c5 7 8 10 11 23, .e2 3 4, .e2 5 6, .v1 28, .v1 37]
                                    )
                                    (
                                      .leaf [.c5 1 7 8 10 11, .c5 5 6 30 23 17, .e2 3 4, .v1 28, .v1 37]
                                    )
                                )
                            )
                        )
                        (
                          .branch 30
                            (
                              .branch 11
                                (
                                  .leaf [.e2 0 4, .e2 5 17, .e2 7 8, .e2 35 37, .v1 3, .v1 28]
                                )
                                (
                                  .leaf [.c5 0 1 7 8 10, .e2 3 4, .e2 12 5, .e2 17 25, .e2 35 37, .v1 28]
                                )
                            )
                            (
                              .branch 5
                                (
                                  .branch 10
                                    (
                                      .leaf [.e2 16 1, .e2 7 23, .e2 35 37, .v1 3, .v1 25, .v1 28]
                                    )
                                    (
                                      .leaf [.e2 3 31, .e2 8 7, .e2 14 28, .e2 16 1, .e2 0 23, .e2 11 25, .e2 35 37]
                                    )
                                )
                                (
                                  .branch 11
                                    (
                                      .branch 7
                                        (
                                          .leaf [.e2 0 4, .e2 16 17, .e2 35 37, .v1 3, .v1 28, .v1 34]
                                        )
                                        (
                                          .leaf [.c5 3 4 14 28 31, .e2 0 6, .e2 16 17, .e2 35 37, .v1 8, .v1 34]
                                        )
                                    )
                                    (
                                      .branch 31
                                        (
                                          .leaf [.e2 12 16, .e2 14 4, .e2 23 0, .e2 1 34, .e2 6 25, .e2 35 37, .v1 8]
                                        )
                                        (
                                          .branch 7
                                            (
                                              .leaf [.e2 3 4, .e2 0 10, .e2 12 16, .e2 17 25, .e2 35 37, .v1 28, .v1 34]
                                            )
                                            (
                                              .branch 0
                                                (
                                                  .leaf [.e2 12 16, .e2 14 28, .e2 17 25, .e2 35 37, .v1 3, .v1 8, .v1 34]
                                                )
                                                (
                                                  .leaf [.e2 3 4, .e2 6 25, .e2 8 10, .e2 12 16, .e2 1 34, .e2 14 28, .e2 17 23, .e2 35 37]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
                (
                  .branch 33
                    (
                      .branch 30
                        (
                          .leaf [.c5 1 7 8 10 11, .c5 3 4 5 17 13, .e2 15 28, .e2 24 37, .v1 26]
                        )
                        (
                          .branch 14
                            (
                              .leaf [.c5 1 2 3 31 24, .c5 11 15 16 17 23, .e2 5 6, .e2 8 38, .e2 26 37]
                            )
                            (
                              .branch 1
                                (
                                  .leaf [.c5 3 4 5 6 13, .c5 8 10 31 28 15, .e2 17 23, .e2 26 37, .v1 38]
                                )
                                (
                                  .branch 31
                                    (
                                      .leaf [.e2 16 15, .e2 11 23, .e2 26 37, .e2 2 8, .e2 13 6, .e2 5 4, .v1 38]
                                    )
                                    (
                                      .branch 8
                                        (
                                          .leaf [.c5 3 4 5 6 13, .e2 11 23, .e2 16 17, .e2 26 37, .v1 28]
                                        )
                                        (
                                          .branch 17
                                            (
                                              .leaf [.e2 3 4, .e2 6 7, .e2 10 11, .e2 15 28, .e2 24 37, .v1 26, .v1 38]
                                            )
                                            (
                                              .leaf [.c5 3 4 5 6 13, .c5 7 23 24 37 26, .e2 2 28, .e2 10 11, .e2 15 16, .v1 38]
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                    (
                      .branch 7
                        (
                          .branch 5
                            (
                              .leaf [.c5 2 28 15 16 30, .c5 11 25 24 37 32, .e2 0 10, .e2 3 13, .e2 35 38]
                            )
                            (
                              .branch 37
                                (
                                  .branch 15
                                    (
                                      .leaf [.e2 3 4, .e2 12 38, .e2 17 25, .v1 10, .v1 30]
                                    )
                                    (
                                      .leaf [.c5 0 4 25 11 10, .e2 3 21, .e2 17 16, .e2 12 38, .e2 30 34, .v1 28]
                                    )
                                )
                                (
                                  .branch 12
                                    (
                                      .branch 15
                                        (
                                          .leaf [.e2 9 3, .e2 17 25, .e2 4 32, .v1 10, .v1 30, .v1 35]
                                        )
                                        (
                                          .leaf [.e2 10 0, .e2 17 25, .e2 21 3, .e2 4 32, .e2 9 28, .e2 30 34, .v1 35]
                                        )
                                    )
                                    (
                                      .branch 30
                                        (
                                          .branch 32
                                            (
                                              .leaf [.c5 3 9 28 15 21, .e2 0 10, .e2 13 17, .e2 24 25, .v1 35]
                                            )
                                            (
                                              .leaf [.c5 0 4 3 21 15, .e2 10 11, .e2 9 28, .e2 13 17, .e2 24 25, .v1 35]
                                            )
                                        )
                                        (
                                          .branch 11
                                            (
                                              .leaf [.e2 0 4, .e2 16 17, .e2 21 3, .e2 2 28, .e2 13 34, .e2 35 38, .v1 24]
                                            )
                                            (
                                              .branch 3
                                                (
                                                  .leaf [.e2 10 0, .e2 24 25, .e2 17 16, .e2 28 15, .e2 35 38, .v1 32, .v1 34]
                                                )
                                                (
                                                  .leaf [.c5 2 17 16 9 28, .e2 10 0, .e2 13 34, .e2 15 21, .e2 24 25, .e2 32 4, .e2 35 38]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .branch 30
                            (
                              .branch 37
                                (
                                  .branch 0
                                    (
                                      .leaf [.c5 5 12 11 25 17, .e2 3 21, .v1 8, .v1 19, .v1 28]
                                    )
                                    (
                                      .leaf [.c5 3 4 19 15 21, .c5 5 12 11 25 17, .e2 8 10, .v1 1, .v1 28]
                                    )
                                )
                                (
                                  .branch 4
                                    (
                                      .branch 11
                                        (
                                          .leaf [.e2 8 24, .e2 13 17, .v1 21, .v1 26, .v1 28, .v1 35]
                                        )
                                        (
                                          .leaf [.e2 1 24, .e2 10 8, .e2 9 28, .e2 15 21, .e2 17 13, .e2 12 26, .v1 35]
                                        )
                                    )
                                    (
                                      .branch 9
                                        (
                                          .branch 26
                                            (
                                              .leaf [.e2 1 24, .e2 10 19, .e2 13 17, .e2 15 21, .v1 32, .v1 35]
                                            )
                                            (
                                              .leaf [.c5 12 13 17 25 24, .e2 1 0, .e2 10 19, .e2 15 21, .v1 32, .v1 35]
                                            )
                                        )
                                        (
                                          .branch 12
                                            (
                                              .leaf [.e2 1 0, .e2 3 21, .e2 17 25, .e2 28 15, .e2 19 10, .e2 8 32, .v1 35]
                                            )
                                            (
                                              .branch 24
                                                (
                                                  .leaf [.c5 3 13 17 5 21, .e2 26 0, .e2 28 15, .e2 19 10, .e2 11 32, .v1 35]
                                                )
                                                (
                                                  .leaf [.c5 0 1 11 25 26, .c5 3 13 17 5 21, .e2 28 15, .e2 19 10, .e2 8 32, .v1 35]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .branch 12
                                (
                                  .branch 4
                                    (
                                      .leaf [.c5 8 9 28 31 10, .e2 1 34, .e2 15 21, .e2 17 23, .e2 35 37, .v1 6]
                                    )
                                    (
                                      .branch 31
                                        (
                                          .leaf [.e2 14 21, .e2 19 15, .e2 8 9, .e2 23 0, .e2 1 34, .e2 6 25, .e2 35 37]
                                        )
                                        (
                                          .branch 15
                                            (
                                              .leaf [.e2 3 9, .e2 6 25, .e2 10 14, .e2 17 23, .e2 32 37, .v1 1, .v1 35]
                                            )
                                            (
                                              .leaf [.c5 0 6 25 17 23, .c5 3 9 28 14 21, .e2 1 34, .e2 19 10, .e2 8 32, .e2 35 37]
                                            )
                                        )
                                    )
                                )
                                (
                                  .branch 15
                                    (
                                      .branch 4
                                        (
                                          .leaf [.c5 1 2 17 23 24, .e2 6 13, .e2 9 37, .e2 10 31, .v1 26, .v1 35]
                                        )
                                        (
                                          .branch 31
                                            (
                                              .leaf [.c5 5 6 13 37 9, .e2 1 2, .e2 25 26, .e2 35 38, .v1 14, .v1 23]
                                            )
                                            (
                                              .leaf [.c5 1 2 17 23 24, .c5 3 9 5 6 13, .e2 10 14, .e2 25 26, .e2 32 37, .e2 35 38]
                                            )
                                        )
                                    )
                                    (
                                      .branch 17
                                        (
                                          .branch 10
                                            (
                                              .leaf [.c5 1 24 37 26 34, .e2 21 3, .e2 9 28, .e2 32 4, .e2 35 38, .v1 6]
                                            )
                                            (
                                              .branch 37
                                                (
                                                  .leaf [.e2 6 0, .e2 8 38, .e2 11 1, .e2 19 4, .e2 3 21, .e2 14 28, .v1 34]
                                                )
                                                (
                                                  .branch 32
                                                    (
                                                      .leaf [.c5 3 9 28 14 21, .e2 6 0, .e2 24 1, .e2 26 34, .e2 35 38, .v1 19]
                                                    )
                                                    (
                                                      .leaf [.c5 1 11 9 8 24, .e2 6 0, .e2 19 4, .e2 3 21, .e2 14 28, .e2 26 34, .e2 35 38]
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          .branch 9
                                            (
                                              .branch 4
                                                (
                                                  .leaf [.e2 2 1, .e2 6 13, .e2 10 31, .e2 23 24, .e2 26 34, .v1 21, .v1 35]
                                                )
                                                (
                                                  .branch 0
                                                    (
                                                      .leaf [.e2 21 14, .e2 13 34, .e2 25 24, .e2 31 32, .e2 35 38, .v1 2, .v1 19]
                                                    )
                                                    (
                                                      .branch 24
                                                        (
                                                          .leaf [.e2 6 13, .e2 19 10, .e2 14 21, .e2 26 34, .e2 35 38, .v1 2, .v1 32]
                                                        )
                                                        (
                                                          .leaf [.c5 6 13 34 26 25, .e2 1 2, .e2 19 10, .e2 14 21, .e2 31 32, .e2 35 38, .v1 23]
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              .branch 4
                                                (
                                                  .branch 37
                                                    (
                                                      .leaf [.e2 8 10, .e2 16 1, .e2 11 23, .e2 28 31, .v1 6, .v1 21, .v1 34]
                                                    )
                                                    (
                                                      .branch 1
                                                        (
                                                          .leaf [.e2 6 13, .e2 8 10, .e2 28 31, .v1 21, .v1 23, .v1 26, .v1 35]
                                                        )
                                                        (
                                                          .branch 31
                                                            (
                                                              .leaf [.e2 2 8, .e2 6 13, .e2 11 23, .e2 26 34, .v1 16, .v1 21, .v1 35]
                                                            )
                                                            (
                                                              .leaf [.c5 8 10 11 23 24, .e2 2 28, .e2 6 13, .e2 26 34, .v1 16, .v1 21, .v1 35]
                                                            )
                                                        )
                                                    )
                                                )
                                                (
                                                  .branch 13
                                                    (
                                                      .branch 24
                                                        (
                                                          .leaf [.e2 2 28, .e2 5 21, .e2 19 10, .e2 0 26, .e2 11 32, .e2 35 38, .v1 16]
                                                        )
                                                        (
                                                          .branch 10
                                                            (
                                                              .leaf [.e2 5 21, .e2 16 1, .e2 2 28, .e2 25 26, .e2 35 38, .v1 23, .v1 32]
                                                            )
                                                            (
                                                              .branch 11
                                                                (
                                                                  .leaf [.e2 0 26, .e2 5 21, .e2 31 28, .e2 2 8, .e2 35 38, .v1 16, .v1 19]
                                                                )
                                                                (
                                                                  .leaf [.c5 2 8 32 31 28, .e2 5 21, .e2 16 1, .e2 23 0, .e2 25 26, .e2 35 38, .v1 19]
                                                                )
                                                            )
                                                        )
                                                    )
                                                    (
                                                      .branch 24
                                                        (
                                                          .leaf [.c5 0 6 5 34 26, .c5 2 3 21 14 28, .e2 19 10, .e2 11 32, .e2 35 38, .v1 16]
                                                        )
                                                        (
                                                          .branch 11
                                                            (
                                                              .branch 2
                                                                (
                                                                  .leaf [.c5 0 6 5 34 26, .e2 14 21, .e2 35 38, .v1 16, .v1 19, .v1 31]
                                                                )
                                                                (
                                                                  .leaf [.c5 0 6 5 34 26, .c5 3 21 14 28 31, .e2 8 38, .e2 35 37, .v1 16, .v1 19]
                                                                )
                                                            )
                                                            (
                                                              .branch 2
                                                                (
                                                                  .branch 0
                                                                    (
                                                                      .leaf [.e2 14 21, .e2 5 34, .e2 31 32, .e2 35 38, .v1 16, .v1 19, .v1 25]
                                                                    )
                                                                    (
                                                                      .leaf [.c5 5 6 25 26 34, .e2 19 10, .e2 14 21, .e2 31 32, .e2 35 38, .v1 16, .v1 23]
                                                                    )
                                                                )
                                                                (
                                                                  .branch 10
                                                                    (
                                                                      .leaf [.c5 5 6 25 26 34, .e2 1 16, .e2 3 21, .e2 32 37, .e2 35 38, .v1 23, .v1 28]
                                                                    )
                                                                    (
                                                                      .branch 0
                                                                        (
                                                                          .leaf [.c5 3 21 14 28 31, .c5 8 32 37 35 38, .e2 5 34, .v1 16, .v1 19, .v1 25]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 3 21 14 28 31, .c5 5 6 25 26 34, .c5 8 32 37 35 38, .e2 1 16, .v1 19, .v1 23]
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_rem_0 : List Nat := [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 30, 31, 33, 34, 36, 37, 38]
def e151_rem_1 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38]
def e151_rem_00 : List Nat := [0, 2, 4, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20, 21, 24, 27, 31, 37, 38]
def e151_rem_01 : List Nat := [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 30, 31, 33, 36, 37, 38]
def e151_rem_10 : List Nat := [0, 1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 30, 31, 32, 33, 37, 38]
def e151_rem_11 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 37, 38]

lemma e151_ok_00 : e151_checkCert e151_cert_00 e151_rem_00 8 = true := by decide
lemma e151_ok_01 : e151_checkCert e151_cert_01 e151_rem_01 9 = true := by decide
lemma e151_ok_10 : e151_checkCert e151_cert_10 e151_rem_10 9 = true := by decide
lemma e151_ok_11 : e151_checkCert e151_cert_11 e151_rem_11 10 = true := by decide

lemma e151_rem_0_eq :
    (List.range 39).filter (fun x => x != 29 && !e151_adj 29 x) = e151_rem_0 := by decide

lemma e151_rem_1_eq :
    (List.range 39).filter (fun x => x != 29) = e151_rem_1 := by decide

lemma e151_rem_00_eq :
    e151_rem_0.filter (fun x => x != 34 && !e151_adj 34 x) = e151_rem_00 := by decide

lemma e151_rem_01_eq :
    e151_rem_0.filter (fun x => x != 34) = e151_rem_01 := by decide

lemma e151_rem_10_eq :
    e151_rem_1.filter (fun x => x != 36 && !e151_adj 36 x) = e151_rem_10 := by decide

lemma e151_rem_11_eq :
    e151_rem_1.filter (fun x => x != 36) = e151_rem_11 := by decide

def e151_cert : E151Cert :=
  .branch 29
    (.branch 34 e151_cert_00 e151_cert_01)
    (.branch 36 e151_cert_10 e151_cert_11)

lemma e151_cert_ok : e151_checkCert e151_cert (List.range 39) 10 = true := by
  dsimp only [e151_cert, e151_checkCert]
  rw [e151_rem_0_eq, e151_rem_1_eq, e151_rem_00_eq, e151_rem_01_eq, e151_rem_10_eq, e151_rem_11_eq]
  change (if (10 == 0) = true then false else
    Nat.ble (29 + 1) 39 &&
    (if (9 == 0) = true then false else
      Nat.ble (34 + 1) 39 &&
      e151_checkCert e151_cert_00 e151_rem_00 8 &&
      e151_checkCert e151_cert_01 e151_rem_01 9) &&
    (if (10 == 0) = true then false else
      Nat.ble (36 + 1) 39 &&
      e151_checkCert e151_cert_10 e151_rem_10 9 &&
      e151_checkCert e151_cert_11 e151_rem_11 10)) = true
  rw [e151_ok_00, e151_ok_01, e151_ok_10, e151_ok_11]
  decide

lemma e151_graph_no_indep10 : ∀ s : Finset (Fin 39), ¬ e151_graph.IsNIndepSet 10 s := by
  intro s hs
  exact e151_checkCert_sound e151_cert (List.range 39) 10 e151_cert_ok s hs.isIndepSet
    (fun x _ => List.mem_range.mpr x.2) hs.card_eq.ge

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H4_R1.H2 := by
  intro m hm
  by_contra! hm39
  have hle : m ≤ 39 := by omega
  let F : SimpleGraph (Fin m) := e151_graph.comap (Fin.castLE hle)
  have hF_tri : F.CliqueFree 3 := by
    intro t ht
    apply e151_graph_triFree (t.image (Fin.castLE hle))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      exact ht.isClique ha hb hab
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), ht.card_eq]
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF_tri
  rw [hm] at hs
  apply e151_graph_no_indep10 (s.image (Fin.castLE hle))
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    exact hs.isIndepSet ha hb hab
  · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), hs.card_eq]
