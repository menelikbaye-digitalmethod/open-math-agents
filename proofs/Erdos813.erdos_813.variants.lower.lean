import FormalConjectures.ErdosProblems.«813»

open Finset Filter Asymptotics Erdos813

theorem OMA.solution : type_of% @Erdos813.erdos_813.variants.lower := by
  classical
  have hfin (n k : ℕ) (hk : 1 ≤ k) (ha : h n ≤ k ^ 2) : n ≤ 1000 * k ^ 5 := by
    obtain ⟨H, h7H, hnum⟩ := Nat.sInf_mem
      (s := {m : ℕ | ∃ H : SimpleGraph (Fin n), EverySevenHasTriangle H ∧ H.cliqueNum = m})
      ⟨_, ⊤, everySevenHasTriangle_top n, rfl⟩
    let G := Hᶜ
    have h7 (S : Finset (Fin n)) (hc : S.card = 7) : ∃ t ⊆ S, t.card = 3 ∧ G.IsIndepSet (t : Set _) := by
      obtain ⟨t, ts, tc⟩ := h7H S hc; exact ⟨t, ts, tc.card_eq, by simpa [G] using tc.isClique⟩
    have ind (s : Finset (Fin n)) (si : G.IsIndepSet (s : Set _)) : s.card ≤ k ^ 2 :=
      (show H.IsClique (s : Set _) by simpa [G] using si).card_le_cliqueNum.trans (hnum ▸ ha)
    have htri {a b c : Fin n} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
        G.IsClique (({a, b, c} : Finset _) : Set _) := fun x hx y hy ne => by
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)
    have h2cl {t A B : Finset (Fin n)} (ht : G.IsIndepSet (t : Set _))
        (ac : G.IsClique (A : Set _)) (bc : G.IsClique (B : Set _)) (sub : t ⊆ A ∪ B) : t.card ≤ 2 := by
      have ov {C : Finset (Fin n)} (hc : G.IsClique (C : Set _)) : (t ∩ C).card ≤ 1 :=
        card_le_one.mpr fun x hx y hy => not_not.mp fun ne =>
          ht (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne (hc (mem_inter.mp hx).2 (mem_inter.mp hy).2 ne)
      have hsub : t ⊆ t ∩ A ∪ t ∩ B := fun x hx => (mem_union.mp (sub hx)).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)) (fun h => mem_union_right _ (mem_inter.mpr ⟨hx, h⟩))
      have := (card_le_card hsub).trans (card_union_le _ _); have := ov ac; have := ov bc; omega
    by_cases hQ : ∃ Q : Finset (Fin n), Q.card = 4 ∧ G.IsClique (Q : Set _)
    · obtain ⟨Q, qc, qg⟩ := hQ
      let P := (univ : Finset (Fin n)) \ Q
      let nb (x : Fin n) := P.filter (G.Adj x)
      have low (x) (xp : x ∈ P) : (nb x).card ≤ k ^ 2 := ind _ fun u hu w hw ne uw => by
        obtain ⟨up, xu⟩ := mem_filter.mp hu; obtain ⟨wp, xw⟩ := mem_filter.mp hw
        have hd : Disjoint Q {x, u, w} := disjoint_right.mpr fun y hy => by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> exact (mem_sdiff.mp (by assumption)).2
        obtain ⟨t, ts, tc, ti⟩ := h7 (Q ∪ {x, u, w}) (by rw [card_union_of_disjoint hd, qc]; simp [xu.ne, xw.ne, ne])
        have := h2cl ti qg (htri xu xw uw) ts; omega
      let I := P.powerset.filter fun s : Finset (Fin n) => G.IsIndepSet (s : Set _)
      obtain ⟨S, hs, hmax⟩ := exists_max_image I card ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
      obtain ⟨sp, si⟩ := mem_filter.mp hs
      have sub : P ⊆ S.biUnion fun w => insert w (nb w) := fun x hx => not_not.mp fun no => by
        have xs : x ∉ S := fun h => no (mem_biUnion.mpr ⟨x, h, mem_insert_self _ _⟩)
        have allw (w) (hw : w ∈ S) : ¬G.Adj w x := fun e => no (mem_biUnion.mpr ⟨w, hw, mem_insert_of_mem (mem_filter.mpr ⟨hx, e⟩)⟩)
        have ext : insert x S ∈ I := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp sp)),
          fun a ha b hb ne => by
            rcases mem_insert.mp ha with rfl | hA
            · exact fun e => allw _ ((mem_insert.mp hb).resolve_left ne.symm) e.symm
            · rcases mem_insert.mp hb with rfl | hB
              · exact allw _ hA
              · exact si hA hB ne⟩
        have := hmax _ ext; rw [card_insert_of_notMem xs] at this; omega
      have pb : P.card ≤ k ^ 2 * (k ^ 2 + 1) :=
        (card_le_card sub).trans <| card_biUnion_le.trans <|
          (sum_le_sum fun w hw => (card_insert_le _ _).trans (Nat.add_le_add_right (low w (mem_powerset.mp sp hw)) 1)).trans <|
            by simpa using ind S si
      have nc : P.card + Q.card = n := by simpa [P] using card_sdiff_add_card_eq_card (subset_univ Q)
      have := Nat.pow_le_pow_right hk (show 2 ≤ 5 by decide)
      have := Nat.pow_le_pow_right hk (show 4 ≤ 5 by decide)
      have := one_le_pow₀ (n := 5) hk; nlinarith
    · have common {v w : Fin n} (vw : G.Adj v w) : G.IsIndepSet {u | G.Adj v u ∧ G.Adj w u} :=
        fun x ⟨vx, wx⟩ y ⟨vy, wy⟩ xy e => hQ ⟨{v, w, x, y}, by simp [vw.ne, vx.ne, vy.ne, wx.ne, wy.ne, xy],
          fun a ha b hb ne => by
            simp only [mem_coe, mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
              first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)⟩
      have hit (v : Fin n) : ∃ Z : Finset (Fin n), Z.card ≤ 3 * k ^ 2 + 1 ∧ ∀ u w z,
          G.Adj v u → G.Adj v w → G.Adj u w → G.Adj u z → G.Adj w z → u ∈ Z ∨ w ∈ Z ∨ z ∈ Z := by
        let Anch (A : Finset (Fin n)) := A.card = 3 ∧ v ∉ A ∧ G.IsClique (A : Set _) ∧ ∃ z ∈ A, ∀ u ∈ A, u ≠ z → G.Adj v u
        let C := ((univ : Finset (Finset (Fin n))).filter Anch).powerset.filter fun M =>
          ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B
        obtain ⟨M, hm, hmax⟩ := exists_max_image C card ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
        obtain ⟨ms, md⟩ := mem_filter.mp hm
        have allA (A) (hA : A ∈ M) : Anch A := (mem_filter.mp (mem_powerset.mp ms hA)).2
        let tip (A : Finset (Fin n)) := if h : A ∈ M then (allA A h).2.2.2.choose else v
        have pick (A) (h : A ∈ M) : tip A ∈ A ∧ ∀ u ∈ A, u ≠ tip A → G.Adj v u := by
          simpa only [tip, dif_pos h] using (allA A h).2.2.2.choose_spec
        have inj : (M : Set (Finset (Fin n))).InjOn tip := fun A ha B hb e => not_not.mp fun ne =>
          disjoint_left.mp (md A ha B hb ne) (pick A ha).1 (e ▸ (pick B hb).1)
        have hmi : M.card ≤ k ^ 2 := by
          rw [← card_image_of_injOn inj]
          refine ind _ fun x hx y hy ne ab => ?_
          obtain ⟨A, ha, rfl⟩ := mem_image.mp hx; obtain ⟨B, hb, rfl⟩ := mem_image.mp hy
          have haA := allA A ha; have hbB := allA B hb
          have disj := md A ha B hb fun h => ne (congrArg tip h)
          obtain ⟨t, ts, tc, ti⟩ := h7 (insert v (A ∪ B)) (by
            rw [card_insert_of_notMem (by simp [haA.2.1, hbB.2.1]), card_union_of_disjoint disj, haA.1, hbB.1])
          have vt : v ∈ t := not_not.mp fun hn => by
            have := h2cl ti haA.2.2.1 hbB.2.2.1 fun u hu => (mem_insert.mp (ts hu)).resolve_left fun e => hn (e ▸ hu)
            omega
          have sub : t ⊆ {v, tip A, tip B} := fun u hu => by
            rcases mem_insert.mp (ts hu) with rfl | hab
            · simp
            rcases mem_union.mp hab with hA | hB
            · by_cases e : u = tip A; · simp [e]
              exact (ti vt hu ((pick A ha).2 u hA e).ne ((pick A ha).2 u hA e)).elim
            · by_cases e : u = tip B; · simp [e]
              exact (ti vt hu ((pick B hb).2 u hB e).ne ((pick B hb).2 u hB e)).elim
          have eq : t = {v, tip A, tip B} := eq_of_subset_of_card_le sub (by
            have := card_insert_le v ({tip A, tip B} : Finset _); have := card_insert_le (tip A) ({tip B} : Finset _)
            simp only [card_singleton] at *; omega)
          exact ti (by simp [eq]) (by simp [eq]) ab.ne ab
        let Z := insert v (M.biUnion id)
        refine ⟨Z, ?_, fun u w z vu vw uw uz wz => not_not.mp fun miss => ?_⟩
        · have ub := card_biUnion_le (s := M) (t := id)
          have ue : (∑ A ∈ M, A.card) = M.card * 3 := sum_const_nat fun A h => (allA A h).1
          have := card_insert_le v (M.biUnion id); change (M.biUnion id).card ≤ ∑ A ∈ M, A.card at ub; dsimp only [Z]
          omega
        · push_neg at miss; obtain ⟨nu, nw, nz⟩ := miss
          have vz : v ≠ z := by rintro rfl; exact nz (mem_insert_self _ _)
          let a : Finset (Fin n) := {u, w, z}
          have aa : Anch a := ⟨by simp [a, uw.ne, uz.ne, wz.ne], by simp [a, vu.ne, vw.ne, vz], htri uw uz wz,
            z, by simp [a], fun x hx ne => by simp only [a, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> first | assumption | contradiction⟩
          have disj (A) (ha : A ∈ M) : Disjoint a A := disjoint_left.mpr fun x hx hA => by
            have xz : x ∈ Z := mem_insert_of_mem (mem_biUnion.mpr ⟨A, ha, hA⟩)
            simp only [a, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> contradiction
          have am : a ∉ M := fun ha => disjoint_left.mp (disj a ha) (by simp [a] : u ∈ a) (by simp [a])
          have ext : insert a M ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨mem_univ _, aa⟩) (mem_powerset.mp ms)),
            fun A hA B hB ne => by
              rcases mem_insert.mp hA with rfl | hA <;> rcases mem_insert.mp hB with rfl | hB
              · contradiction
              · exact disj _ hB
              · exact (disj _ hA).symm
              · exact md _ hA _ hB ne⟩
          have := hmax _ ext; rw [card_insert_of_notMem am] at this; omega
      let reach (T S : Finset (Fin n)) := T.filter fun z => ∃ y ∈ S, G.Adj y z
      have prune (T : Finset (Fin n)) (d : ℕ) :
          ∃ X ⊆ T, T.card ≤ X.card + (d + 1) * k ^ 2 ∧ ∀ S ⊆ X, G.IsIndepSet (S : Set _) → d * S.card ≤ (reach X S).card := by
        let F := T.powerset.filter fun S : Finset (Fin n) => G.IsIndepSet (S : Set _) ∧ (reach T S).card ≤ d * S.card
        obtain ⟨B, hB, maxB⟩ := F.exists_max_image card ⟨∅, by simp [F, reach, SimpleGraph.isIndepSet_iff]⟩
        obtain ⟨bt, hbi, few⟩ := mem_filter.mp hB; have bT := mem_powerset.mp bt
        let X := T \ (B ∪ reach T B)
        refine ⟨X, sdiff_subset, ?_, fun S sx si => not_not.mp fun small => ?_⟩
        · have := card_le_card_sdiff_add_card (s := T) (t := B ∪ reach T B); have hBk := ind B hbi
          have := Nat.mul_le_mul_left d hBk; have := card_union_le B (reach T B); dsimp only [X]; nlinarith
        · push_neg at small
          have no (y) (hy : y ∈ S) : y ∉ B ∧ y ∉ reach T B := not_or.mp fun h => (mem_sdiff.mp (sx hy)).2 (mem_union.mpr h)
          have cross {y z} (hy : y ∈ S) (hz : z ∈ B) : ¬G.Adj z y := fun h => (no y hy).2 (mem_filter.mpr ⟨sdiff_subset (sx hy), z, hz, h⟩)
          have iu : G.IsIndepSet ((B ∪ S : Finset _) : Set _) := fun y hy z hz ne => by
            rcases mem_union.mp hy with yb | ys <;> rcases mem_union.mp hz with zb | zs
            · exact hbi yb zb ne
            · exact cross zs yb
            · exact fun h => cross ys zb h.symm
            · exact si ys zs ne
          have sub : reach T (B ∪ S) ⊆ reach T B ∪ reach X S := fun z hz => by
            obtain ⟨zt, y, hy, adj⟩ := mem_filter.mp hz
            by_cases old : z ∈ reach T B; · exact mem_union_left _ old
            rcases mem_union.mp hy with yb | ys; · exact (old (mem_filter.mpr ⟨zt, y, yb, adj⟩)).elim
            exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zt, fun e => (mem_union.mp e).elim (fun zb => cross ys zb adj.symm) old⟩, y, ys, adj⟩)
          have eqc := card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => (no _ h2).1 h1)
          have cr := (card_le_card sub).trans (card_union_le _ _)
          have maxc := maxB _ (mem_filter.mpr ⟨mem_powerset.mpr (union_subset bT (sx.trans sdiff_subset)), iu, by rw [eqc, mul_add]; omega⟩)
          change (B ∪ S).card ≤ B.card at maxc; rw [eqc] at maxc
          have : S.card = 0 := by omega
          simp [this] at small
      have single {T : Finset (Fin n)} {d : ℕ} (exp : ∀ S ⊆ T, G.IsIndepSet (S : Set _) → d * S.card ≤ (reach T S).card)
          {v : Fin n} (hv : v ∈ T) : d ≤ (T.filter (G.Adj v)).card := by
        simpa [reach] using exp {v} (singleton_subset_iff.mpr hv) (by simp [SimpleGraph.isIndepSet_iff])
      by_contra! big
      have p23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by decide)
      have p25 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by decide)
      obtain ⟨Y, _, yL, yE⟩ := prune univ (100 * k ^ 3)
      rw [card_univ, Fintype.card_fin] at yL
      have half : n < 2 * Y.card := by nlinarith only [yL, big, p25]
      choose X sub sz exp using fun u : Fin n => prune (univ.filter (G.Adj u)) (4 * k)
      have memX {u z} (h : z ∈ X u) : G.Adj u z := (mem_filter.mp (sub u h)).2
      have rich (u) (hu : u ∈ Y) : 90 * k ^ 3 ≤ (X u).card := by
        have l := (single yE hu).trans (card_le_card (t := univ.filter (G.Adj u)) fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)
        nlinarith only [l, sz u, p23]
      obtain ⟨v, hv⟩ : ∃ v : Fin n, 40 * k ^ 3 < (Y.filter fun u => v ∈ X u).card := by
        by_contra! none
        have e := card_mul_le_card_mul (r := fun u v => v ∈ X u) (s := Y) (t := univ) (m := 90 * k ^ 3) (n := 40 * k ^ 3)
          (fun u hu => by simpa [bipartiteAbove] using rich u hu) (fun v _ => none v)
        rw [card_univ, Fintype.card_fin] at e
        exact (Nat.mul_lt_mul_of_pos_right half (by positivity : 0 < 40 * k ^ 3)).not_ge (le_trans (by nlinarith) e)
      let U := Y.filter fun u => v ∈ X u
      obtain ⟨Z, zS, cov⟩ := hit v
      let S := U \ Z; let D (u : Fin n) := (X u).filter (G.Adj v)
      have vat {u} (hu : u ∈ U) : v ∈ X u := (mem_filter.mp hu).2
      have vu {u} (hu : u ∈ U) : G.Adj v u := (memX (vat hu)).symm
      have zc : Z.card ≤ 4 * k ^ 2 := by nlinarith [show 0 < k ^ 2 by positivity]
      have many (u) (hu : u ∈ S) : 3 * k ≤ (Z.filter fun w => w ∈ D u).card := by
        obtain ⟨uU, uz⟩ := mem_sdiff.mp hu
        have dL : 4 * k ≤ (D u).card := single (exp u) (vat uU)
        let R := D u \ Z
        have rx : R ⊆ X u := fun w hw => (mem_filter.mp (mem_sdiff.mp hw).1).1
        have ri : G.IsIndepSet (R : Set _) := (common (vu uU)).mono fun w hw => show G.Adj v w ∧ G.Adj u w from ⟨(mem_filter.mp (mem_sdiff.mp hw).1).2, memX (rx hw)⟩
        have into : reach (X u) R ⊆ Z := fun z hz => by
          obtain ⟨zx, w, wr, wz⟩ := mem_filter.mp hz
          exact ((cov u w z (vu uU) (mem_filter.mp (mem_sdiff.mp wr).1).2 (memX (rx wr)) (memX zx) wz).resolve_left uz).resolve_left (mem_sdiff.mp wr).2
        have sh := (exp u R rx ri).trans (card_le_card into)
        have lr : R.card ≤ k := by
          by_contra! h
          have := Nat.mul_lt_mul_of_pos_left h (show 0 < 4 * k by positivity); nlinarith only [this, sh, zc]
        have := card_sdiff_add_card_inter (D u) Z
        rw [show Z.filter (fun w => w ∈ D u) = D u ∩ Z by ext; simp [and_comm]]; dsimp only [R] at lr; omega
      have few (w) (_ : w ∈ Z) : (S.filter fun u => w ∈ D u).card ≤ k ^ 2 := ind _ <| by
        by_cases vw : G.Adj v w
        · exact (common vw).mono fun u hu => show G.Adj v u ∧ G.Adj w u from let ⟨uS, wd⟩ := mem_filter.mp hu; ⟨vu (mem_sdiff.mp uS).1, (memX (mem_filter.mp wd).1).symm⟩
        · rw [show S.filter (fun u => w ∈ D u) = ∅ from eq_empty_iff_forall_notMem.mpr fun u h => vw (mem_filter.mp (mem_filter.mp h).2).2]
          simp [SimpleGraph.isIndepSet_iff]
      have edges := card_mul_le_card_mul (r := fun u w => w ∈ D u) (s := S) (t := Z) (m := 3 * k) (n := k ^ 2) many few
      have su : U.card ≤ S.card + Z.card := card_le_card_sdiff_add_card
      change 40 * k ^ 3 < U.card at hv
      have sc : 30 * k ^ 3 < S.card := by omega
      have bad := Nat.mul_lt_mul_of_pos_right sc (show 0 < 3 * k by positivity)
      have cap := Nat.mul_le_mul_right (k ^ 2) zc
      nlinarith only [bad, edges, cap, Nat.zero_le (k ^ 4)]
  refine ⟨1 / 15, by norm_num, isBigO_iff.mpr ⟨1000, ?_⟩⟩
  filter_upwards [eventually_gt_atTop 1000] with n hn
  have pos : 0 < h n := by by_contra! hz; have := hfin n 1 (by decide) (by omega); norm_num at this; omega
  let k := (h n).sqrt + 1
  have hk : n ≤ 1000 * k ^ 5 := hfin n k (by dsimp only [k]; omega) (Nat.lt_succ_sqrt' _).le
  have hs := Nat.sqrt_pos.mpr pos
  have ksq : k ^ 2 ≤ 4 * h n := calc
    k ^ 2 ≤ (2 * (h n).sqrt) ^ 2 := by gcongr; dsimp only [k]; omega
    _ = 4 * (h n).sqrt ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  have powNat : n ^ 2 ≤ (1000 * h n) ^ 5 := calc
    n ^ 2 ≤ (1000 * k ^ 5) ^ 2 := by gcongr
    _ = 1000000 * (k ^ 2) ^ 5 := by ring
    _ ≤ 1000000 * (4 * h n) ^ 5 := by gcongr
    _ ≤ (1000 * h n) ^ 5 := by ring_nf; omega
  have main : (n : ℝ) ^ (2 / 5 : ℝ) ≤ 1000 * (h n : ℝ) :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) (z := (5 : ℝ)) (by norm_num)).mp <| by
      rw [← Real.rpow_mul (by positivity)]; norm_num; exact_mod_cast powNat
  change ‖(n : ℝ) ^ (1 / 3 + 1 / 15 : ℝ)‖ ≤ 1000 * ‖(h n : ℝ)‖
  rw [show (1 / 3 + 1 / 15 : ℝ) = 2 / 5 by norm_num, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact main
