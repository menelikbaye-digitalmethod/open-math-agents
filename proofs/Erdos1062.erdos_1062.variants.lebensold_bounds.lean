import FormalConjectures.ErdosProblems.«1062»

/-!
The upper bound counts forced omissions among multipliers supported on two and three.
The lower bound makes finite trades in the interval (n/3,n]. The two steps of
the Lebensold reduction supply the omission thresholds and the trade patterns.
Both counts are exact on one common grid, and monotonicity extends the bounds
to all sufficiently large n.

The original proof is credited to @Dugongue.
-/

open Filter Finset Erdos1062

namespace Lebensold

private lemma f_spec (n : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ ForkFree (A : Set ℕ) ∧ A.card = f n := by
  classical
  have ex : ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = f n := by
    unfold f
    apply Nat.findGreatest_spec (P := fun k => ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k)
      (m := 0) (Nat.zero_le _)
    exact ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
  obtain ⟨A, hA, hf, hn⟩ := ex
  let hfin := (Set.finite_Icc 1 n).subset hA
  exact ⟨hfin.toFinset, fun _ hx => mem_Icc.mpr (hA (hfin.mem_toFinset.mp hx)), by simpa,
    (Set.ncard_eq_toFinset_card A hfin).symm.trans hn⟩

private lemma card_le_f {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Icc 1 n)
    (hf : ForkFree (A : Set ℕ)) : A.card ≤ f n := by
  classical
  exact Nat.le_findGreatest (by simpa using card_le_card hA)
    ⟨A, fun _ hx => mem_Icc.mp (hA hx), hf, by simp⟩

private lemma mono_f : Monotone f := by
  intro n m h
  obtain ⟨A, hA, hf, hcard⟩ := f_spec n
  rw [← hcard]
  exact card_le_f (hA.trans (Icc_subset_Icc_right h)) hf

private lemma root_unique {q r a b : ℕ} (hq : q.Coprime b) (hr : r.Coprime a)
    (h : q * a = r * b) : q = r :=
  Nat.dvd_antisymm (hq.dvd_of_dvd_mul_right (h ▸ dvd_mul_right q a))
    (hr.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right r b))

private lemma fork_map {X : Finset ℕ} {A : Set ℕ} {g : ℕ → ℕ}
    (hg : Function.Injective g) (hd : ∀ {x y}, x ∣ y → g x ∣ g y)
    (hA : ∀ x ∈ X, g x ∈ A) (hf : ForkFree A) : ForkFree (X : Set ℕ) := by
  intro a ha b hb c hc
  exact hg (hf (g a) (hA a ha)
    ⟨⟨hA b hb.1.1, fun eq => hb.1.2 (hg eq)⟩, hd hb.2⟩
    ⟨⟨hA c hc.1.1, fun eq => hc.1.2 (hg eq)⟩, hd hc.2⟩)

-- The common denominator allows exact counts in complete residue blocks.
private def grid : ℕ := 2^13 * 3^8 * 5^4

private lemma grid_div {v k : ℕ} (vp : 0 < v) (vd : v ∣ grid) :
    (30*grid*k)/v = 30*(grid/v)*k := by
  conv_lhs => rw [← Nat.div_mul_cancel vd]
  rw [show 30*(grid/v*v)*k = (30*(grid/v)*k)*v by ring, Nat.mul_div_cancel _ vp]

-- Seven-bit entries keep each table a single natural number for kernel evaluation.
private def digit (w i : ℕ) := (w / 128^i) % 128

private def pack : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 128*pack l

private lemma digit_pack {l : List ℕ} (h : ∀ x ∈ l, x < 128) {i : ℕ} (hi : i < l.length) :
    digit (pack l) i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    cases i with
    | zero => simp [digit, pack, Nat.mod_eq_of_lt ha]
    | succ i =>
      simp only [digit, pack, List.getElem_cons_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt ha, zero_add]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simpa using hi)

private def step (col prev i : ℕ) :=
  if col < i ∧ digit prev i < 2 + digit prev col then digit prev i + 1 else digit prev i

private def caps (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun a w => pack ((List.range 15).map (step a.2 w))) 0

private def Fits (l : List (ℕ × ℕ)) (i : ℕ) (X : Finset ℕ) :=
  ∀ x ∈ X, ∃ j < i, (x,j) ∈ l

-- In exponent order, keeping the head permits at most one multiple of it.
-- Removing those multiples leaves only columns strictly below the head.
private lemma caps_sound {l : List (ℕ × ℕ)} (hl : l.length < 128)
    (ord : l.Pairwise (fun a b => a.2 ≤ b.2 → a.1 ∣ b.1))
    (i : ℕ) (hi : i < 15) :
    digit (caps l) i ≤ l.length ∧ ∀ X, Fits l i X → ForkFree (X : Set ℕ) →
      X.card ≤ digit (caps l) i := by
  classical
  induction l generalizing i with
  | nil =>
    refine ⟨by simp [caps, digit], fun X h _ => ?_⟩
    have e : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using h x hx
    simp [e]
  | cons a l ih =>
    obtain ⟨hd, ho⟩ := List.pairwise_cons.mp ord
    specialize ih (by simp at hl; omega) ho
    have eq : digit (caps (a::l)) i = step a.2 (caps l) i := by
      change digit (pack ((List.range 15).map (step a.2 (caps l)))) i = _
      rw [digit_pack (hi := by simpa using hi)]
      · simp
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        have h := (ih j (List.mem_range.mp hj)).1
        unfold step
        split <;> simp only [List.length_cons] at hl <;> omega
    rw [eq]
    refine ⟨?_, fun X hs hf => ?_⟩
    · have := (ih i hi).1
      unfold step
      split <;> simp <;> omega
    let Y := X.erase a.1
    have ys : Y ⊆ X := erase_subset _ _
    have yl : Fits l i Y := by
      intro x hx
      obtain ⟨j, hj, hm⟩ := hs x (ys hx)
      refine ⟨j, hj, (List.mem_cons.mp hm).resolve_left ?_⟩
      exact fun h => (mem_erase.mp hx).1 (congrArg Prod.fst h)
    have ym := (ih i hi).2 Y yl (fork_map (g := id) Function.injective_id id
      (fun _ hx => ys hx) hf)
    by_cases keep : a.1 ∈ X ∧ a.2 < i
    · obtain ⟨ha, hcol⟩ := keep
      have hcard : Y.card + 1 = X.card := card_erase_add_one ha
      unfold step
      split
      · omega
      · rename_i hcut
        let D := Y.filter (a.1 ∣ ·)
        let R := Y.filter (¬ a.1 ∣ ·)
        have rs : R ⊆ Y := filter_subset _ _
        have dc : D.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
          obtain ⟨hx, ax⟩ := mem_filter.mp hx
          obtain ⟨hy, ay⟩ := mem_filter.mp hy
          exact hf a.1 ha ⟨⟨ys hx, (mem_erase.mp hx).1⟩, ax⟩
            ⟨⟨ys hy, (mem_erase.mp hy).1⟩, ay⟩
        have rl : Fits l a.2 R := by
          intro x hx
          obtain ⟨j, _, hj⟩ := yl x (rs hx)
          exact ⟨j, lt_of_not_ge (fun h => (mem_filter.mp hx).2 (hd _ hj h)), hj⟩
        have rc := (ih a.2 (hcol.trans hi)).2 R rl (fork_map (g := id) Function.injective_id id
          (fun _ hx => ys (rs hx)) hf)
        have sum : D.card + R.card = Y.card := Y.card_filter_add_card_filter_not (a.1 ∣ ·)
        have := not_lt.mp (fun h => hcut ⟨hcol, h⟩)
        omega
    · have hX : Fits l i X := by
        intro x hx
        obtain ⟨j, hj, hm⟩ := hs x hx
        refine ⟨j, hj, (List.mem_cons.mp hm).resolve_left ?_⟩
        rintro rfl
        exact keep ⟨hx, hj⟩
      have := (ih i hi).2 X hX hf
      unfold step
      split <;> omega

private def vals : List (ℕ × ℕ) :=
  (List.range 9).flatMap fun j =>
    ((List.range 14).map (fun i => (2^i * 3^j, i))).filter (·.1 ≤ 10368)

private lemma vals_spec : ∀ v ∈ vals, (0 < v.1 ∧ v.1 ∣ 6^13) ∧ v.2 < 14 := by decide +kernel

set_option maxRecDepth 20000 in
private lemma vals_order : vals.Pairwise (fun a b => a.2 ≤ b.2 → a.1 ∣ b.1) := by decide +kernel

private lemma vals_nodup : (vals.map Prod.fst).Nodup := by decide +kernel

private def avail (t : ℕ) := vals.filter (·.1 ≤ t)
private def cap (t : ℕ) := digit (caps (avail t)) 14
private def mults (t : ℕ) := ((avail t).map Prod.fst).toFinset

private lemma mults_card (t : ℕ) : (mults t).card = (avail t).length := by
  have h : (avail t).Sublist vals := List.filter_sublist
  rw [mults, List.toFinset_card_of_nodup (vals_nodup.sublist (h.map Prod.fst)), List.length_map]

private lemma cap_sound {t : ℕ} {X : Finset ℕ} (hs : X ⊆ mults t) (hf : ForkFree (X : Set ℕ)) :
    X.card ≤ cap t := by
  have sub : (avail t).Sublist vals := List.filter_sublist
  have len : (avail t).length < 128 := sub.length_le.trans_lt (by decide +kernel)
  refine (caps_sound len (vals_order.sublist sub) 14 (by decide)).2 X ?_ hf
  intro x hx
  obtain ⟨⟨v,j⟩, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hs hx))
  exact ⟨j, (vals_spec _ (sub.subset hv)).2, hv⟩

private def tokens : List ℕ :=
  [3, 6, 9, 12, 18, 24, 32, 36, 48, 64, 72, 96, 108, 128, 144, 192, 216, 243, 288,
   324, 384, 432, 486, 576, 648, 729, 768, 864, 972, 1152, 1296, 1458, 1536, 1728,
   1944, 2187, 2304, 2592, 2916, 3072, 3456, 3888, 4374, 4608, 5184, 5832, 6144,
   6912, 7776, 8192, 8748, 9216, 10368]

private lemma tokens_spec : ∀ v ∈ tokens, 0 < v ∧ v ∣ grid := by decide +kernel

private def need (t : ℕ) := tokens.toFinset.filter (· ≤ t)

private lemma need_card (t : ℕ) : (need t).card = (tokens.filter (· ≤ t)).length := by
  have hd : tokens.Nodup := by decide
  simpa [need, List.toFinset_filter] using
    (List.toFinset_card_of_nodup (hd.filter (· ≤ t)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma cert : tokens.all (fun t =>
    decide ((tokens.filter (· ≤ t)).length + cap t ≤ (avail t).length)) = true := by
  decide +kernel

private def rough (q : ℕ) : Prop := q % 6 = 1 ∨ q % 6 = 5
private instance (q : ℕ) : Decidable (rough q) := inferInstanceAs (Decidable (_ ∨ _))
private lemma rough_pos {q : ℕ} (hq : rough q) : 0 < q := by unfold rough at hq; omega
private lemma rough_cop {q : ℕ} (hq : rough q) : q.Coprime 6 := by
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
  rcases hq with h | h <;> rw [h] <;> decide

private def missing (A : Finset ℕ) (n q : ℕ) :=
  ((mults (n/q)).filter fun v => q*v ∉ A).image (q * ·)

private lemma missing_bound (A : Finset ℕ) (hf : ForkFree (A : Set ℕ)) (n q : ℕ)
    (qp : 0 < q) : (need (n/q)).card ≤ (missing A n q).card := by
  classical
  by_cases h : (need (n/q)).Nonempty
  · let t := (need (n/q)).max' h
    obtain ⟨ht, htn⟩ := mem_filter.mp ((need (n/q)).max'_mem h)
    have hn : need (n/q) = need t := by
      ext v
      simp only [need, mem_filter]
      exact ⟨fun hv => ⟨hv.1, (need (n/q)).le_max' v (mem_filter.mpr hv)⟩,
        fun hv => ⟨hv.1, hv.2.trans htn⟩⟩
    let F := mults t
    let X := F.filter fun v => q*v ∈ A
    let D := F.filter fun v => q*v ∉ A
    have qi : Function.Injective (q * ·) := mul_right_injective₀ qp.ne'
    have hx := cap_sound (X := X) (filter_subset _ _)
      (fork_map qi (mul_dvd_mul_left q) (fun _ hv => (mem_filter.mp hv).2) hf)
    have hc := of_decide_eq_true (List.all_eq_true.mp cert t (List.mem_toFinset.mp ht))
    have hd := F.card_filter_add_card_filter_not (fun v => q*v ∈ A)
    change X.card + D.card = F.card at hd
    have hD : (D.image (q * ·)) ⊆ missing A n q := by
      simp only [D, F, missing, mults, avail, subset_iff, mem_image, mem_filter, List.mem_toFinset,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro _ ⟨v, ⟨⟨a, ⟨hv, hvt⟩, eq⟩, ha⟩, rfl⟩
      exact ⟨v, ⟨⟨a, ⟨hv, hvt.trans htn⟩, eq⟩, ha⟩, rfl⟩
    have hle := card_le_card hD
    rw [card_image_of_injective _ qi] at hle
    rw [hn]
    rw [← need_card, ← mults_card] at hc
    change (need t).card + _ ≤ F.card at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

private def qs (n : ℕ) := (range (n+1)).filter rough

private lemma missing_spec {A : Finset ℕ} {n q x : ℕ} (hq : rough q)
    (hx : x ∈ missing A n q) : ∃ v, v ∣ 6^13 ∧ x = q*v ∧ x ∈ Icc 1 n \ A := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  obtain ⟨hv, ha⟩ := mem_filter.mp hv
  obtain ⟨a, ham, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨hv, hle⟩ := List.mem_filter.mp ham
  obtain ⟨vp, vd⟩ := (vals_spec a hv).1
  refine ⟨a.1, vd, rfl, mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (rough_pos hq) vp, ?_⟩, ha⟩⟩
  simpa [mul_comm] using (Nat.le_div_iff_mul_le (rough_pos hq)).mp (of_decide_eq_true hle)

private lemma omissions {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Icc 1 n)
    (hf : ForkFree (A : Set ℕ)) : A.card + ∑ q ∈ qs n, (need (n/q)).card ≤ n := by
  classical
  have dis : (qs n : Set ℕ).PairwiseDisjoint (missing A n) := by
    intro q hq r hr ne
    apply disjoint_left.mpr
    intro x hx hy
    have hq := (mem_filter.mp hq).2
    have hr := (mem_filter.mp hr).2
    obtain ⟨v, hv, he, _⟩ := missing_spec hq hx
    obtain ⟨w, hw, he', _⟩ := missing_spec hr hy
    exact ne (root_unique ((rough_cop hq).pow_right 13 |>.of_dvd_right hw)
      ((rough_cop hr).pow_right 13 |>.of_dvd_right hv) (he.symm.trans he'))
  have sub : (qs n).biUnion (missing A n) ⊆ Icc 1 n \ A := by
    intro x hx
    obtain ⟨q, hq, hx⟩ := mem_biUnion.mp hx
    obtain ⟨_, _, _, h⟩ := missing_spec (mem_filter.mp hq).2 hx
    exact h
  have le : (∑ q ∈ qs n, (need (n/q)).card) ≤ (Icc 1 n \ A).card :=
    (sum_le_sum fun q hq => missing_bound A hf n q (rough_pos (mem_filter.mp hq).2)).trans
      (card_biUnion dis ▸ card_le_card sub)
  have add := card_sdiff_add_card_eq_card hA
  rw [Nat.card_Icc] at add
  omega

private lemma qs_card (k : ℕ) : (qs (6*k)).card = 2*k := by
  have h : ∀ k, Nat.count rough (6*k) = 2*k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ]
      iterate 6 rw [Nat.count_succ]
      simp [ih, rough, Nat.add_mod, Nat.mul_succ]
  rw [qs, ← Nat.count_eq_card_filter_range, Nat.count_succ, h]
  simp [rough]

private lemma qs_filter {n v : ℕ} (vp : 0 < v) :
    (qs n).filter (fun q => v ≤ n/q) = qs (n/v) := by
  ext q
  simp only [qs, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨_, hq⟩, le⟩
    exact ⟨(Nat.le_div_iff_mul_le vp).mpr (by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le (rough_pos hq)).mp le), hq⟩
  · rintro ⟨le, hq⟩
    exact ⟨⟨le.trans (Nat.div_le_self ..), hq⟩, (Nat.le_div_iff_mul_le (rough_pos hq)).mpr (by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le vp).mp le)⟩

private lemma weights (k : ℕ) :
    (∑ q ∈ qs (30*grid*k), (need ((30*grid*k)/q)).card) =
    (∑ v ∈ tokens.toFinset, 10*(grid/v))*k := by
  simp only [need, card_filter]
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro v hv
  obtain ⟨vp, vd⟩ := tokens_spec v (List.mem_toFinset.mp hv)
  rw [← card_filter, qs_filter vp, grid_div vp vd,
    show 30*(grid/v)*k = 6*(5*(grid/v)*k) by ring, qs_card]
  ring

private lemma weight_spec :
    100000 * (∑ v ∈ tokens.toFinset, 10*(grid/v)) ≥ 32644 * (30*grid) := by decide +kernel

private lemma upper_grid (k : ℕ) : 100000*f (30*grid*k) ≤ 67356*(30*grid*k) := by
  obtain ⟨A, hA, hf, hc⟩ := f_spec (30*grid*k)
  have h := omissions hA hf
  rw [hc, weights] at h
  have w := Nat.mul_le_mul_right k weight_spec
  rw [mul_assoc 100000 _ k, mul_assoc 32644 _ k] at w
  omega

private structure Patch where
  lo : ℕ
  hi : ℕ
  inc : Finset ℕ
  del : Finset ℕ

private def options (p : Patch) (a : ℕ) :=
  (Icc 2 5).filter fun k => k*a < p.hi ∧ k*a ∉ p.del ∧ (p.lo < 3*(k*a) ∨ k*a ∈ p.inc)

private abbrev Valid (p : Patch) : Prop :=
  0 < p.lo ∧ p.lo < p.hi ∧ p.lo ∣ grid ∧ p.hi ∣ grid ∧
    ∀ a ∈ p.inc, 0 < a ∧ 3*a ≤ p.lo ∧ p.hi ≤ 6*a ∧ a ∣ 30^12 ∧ (options p a).card ≤ 1

private lemma trade {ι : Type*} [DecidableEq ι] (J : Finset ι) (r : ι → ℕ) (p : ι → Patch) (n : ℕ)
    (inj : Set.InjOn r (J : Set ι)) (valid : ∀ i ∈ J, Valid (p i))
    (roots : ∀ i ∈ J, 0 < r i ∧ (r i).Coprime 30)
    (band : ∀ i ∈ J, (p i).lo*r i ≤ n ∧ n < (p i).hi*r i) :
    n - n/3 + (∑ i ∈ J, (p i).inc.card) ≤ f n + ∑ i ∈ J, (p i).del.card := by
  classical
  let base := Icc (n/3+1) n
  let lift (i : ι) (S : Finset ℕ) := S.image (r i * ·)
  let A := J.biUnion fun i => lift i (p i).inc
  let D := J.biUnion fun i => lift i (p i).del
  let V := (base ∪ A) \ D
  have va {i : ι} (hi : i ∈ J) {a : ℕ} (ha : a ∈ (p i).inc) := (valid i hi).2.2.2.2 a ha
  have cop {i : ι} (hi : i ∈ J) {b : ℕ} (hb : b ∣ 30^12) : (r i).Coprime b :=
    ((roots i hi).2.pow_right 12).of_dvd_right hb
  have mulinj {i : ι} (hi : i ∈ J) : Function.Injective (r i * ·) :=
    mul_right_injective₀ (roots i hi).1.ne'
  have hdis : (J : Set ι).PairwiseDisjoint fun i => lift i (p i).inc := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨b, hb, eq⟩ := mem_image.mp hw
    exact hne (inj hi hj (root_unique (cop hi (va hj hb).2.2.2.1)
      (cop hj (va hi ha).2.2.2.1) eq.symm))
  have hA : A.card = ∑ i ∈ J, (p i).inc.card := by
    rw [show A.card = _ from card_biUnion hdis]
    exact sum_congr rfl fun i hi => card_image_of_injective _ (mulinj hi)
  have hD : D.card ≤ ∑ i ∈ J, (p i).del.card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have add_mem {x : ℕ} (hx : x ∈ A) : ∃ i ∈ J, ∃ a ∈ (p i).inc, r i*a = x := by
    simpa only [A, lift, mem_biUnion, mem_image] using hx
  have base_mem {x : ℕ} (hx : x ∈ base) : n < 3*x ∧ x ≤ n := by
    obtain ⟨h, h'⟩ := mem_Icc.mp hx
    exact ⟨by omega, h'⟩
  have add_bounds {x : ℕ} (hx : x ∈ A) : 0 < x ∧ 3*x ≤ n ∧ n < 6*x := by
    obtain ⟨i, hi, a, ha, rfl⟩ := add_mem hx
    obtain ⟨apos, hlo, hhi, _⟩ := va hi ha
    obtain ⟨blo, bhi⟩ := band i hi
    have H := Nat.mul_le_mul_left (r i) hlo
    have H' := Nat.mul_le_mul_left (r i) hhi
    exact ⟨Nat.mul_pos (roots i hi).1 apos, by nlinarith only [H, blo], by nlinarith only [H', bhi]⟩
  have bd : Disjoint base A :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (add_bounds hy).2.1) (base_mem hx).1
  have sub : V ⊆ Icc 1 n := by
    intro x hx
    apply mem_Icc.mpr
    rcases mem_union.mp (mem_sdiff.mp hx).1 with h | h
    · have := base_mem h
      omega
    · have := add_bounds h
      omega
  have fork : ForkFree (V : Set ℕ) := by
    intro x hx y hy z hz
    obtain ⟨⟨hy, hxy⟩, k, rfl⟩ := hy
    obtain ⟨⟨hz, hxz⟩, l, rfl⟩ := hz
    have range {s : ℕ} (hs : x*s ∈ V) (hne : x*s ∉ ({x} : Set ℕ)) :
        2 ≤ s ∧ x*s ≤ n := by
      obtain ⟨hp, hn⟩ := mem_Icc.mp (sub hs)
      refine ⟨?_, hn⟩
      by_contra! h
      interval_cases s <;> simp_all
    obtain ⟨hk, ky⟩ := range hy hxy
    obtain ⟨hl, lz⟩ := range hz hxz
    congr 1
    have lt_mul {t B : ℕ} (ht : x*t ≤ n) (hb : n < x*B) : t < B := by
      by_contra! h
      have := Nat.mul_le_mul_left x h
      omega
    rcases mem_union.mp (mem_sdiff.mp hx).1 with hb | hb
    · have h := lt_mul ky (by simpa [mul_comm] using (base_mem hb).1)
      have h' := lt_mul lz (by simpa [mul_comm] using (base_mem hb).1)
      omega
    obtain ⟨i, hi, a, ha, eq⟩ := add_mem hb
    have member {t : ℕ} (ht : 2 ≤ t) (hm : x*t ∈ V) : t ∈ options (p i) a := by
      have hN := (mem_Icc.mp (sub hm)).2
      have hcap := lt_mul hN (by simpa [mul_comm] using (add_bounds hb).2.2)
      have e : r i*(t*a) = x*t := by rw [← eq]; ring
      obtain ⟨blo, bhi⟩ := band i hi
      have hp := (roots i hi).1
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ht, by omega⟩, (Nat.mul_lt_mul_left hp).mp ?_, ?_, ?_⟩
      · rw [e, Nat.mul_comm (r i) (p i).hi]
        exact hN.trans_lt bhi
      · intro h
        exact (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨_, h, e⟩⟩)
      · rcases mem_union.mp (mem_sdiff.mp hm).1 with H | H
        · left
          apply (Nat.mul_lt_mul_left hp).mp
          calc
            r i * (p i).lo ≤ n := by simpa only [mul_comm] using blo
            _ < 3*(x*t) := (base_mem H).1
            _ = r i*(3*(t*a)) := by rw [← e]; ring
        · right
          obtain ⟨j, hj, b, hb, ej⟩ := add_mem H
          have td : t ∣ 30^12 := by interval_cases t <;> decide
          have ee := e.trans ej.symm
          obtain rfl := inj hi hj (root_unique (cop hi (va hj hb).2.2.2.1)
            ((cop hj td).mul_right (cop hj (va hi ha).2.2.2.1)) ee)
          exact (mulinj hi ee).symm ▸ hb
    exact card_le_one.mp (va hi ha).2.2.2.2 k (member hk hy) l (member hl hz)
  have hf := card_le_f sub fork
  have hdel := le_card_sdiff D (base ∪ A)
  change (base ∪ A).card - D.card ≤ V.card at hdel
  rw [card_union_of_disjoint bd, hA, show base.card = n-n/3 by simp [base]] at hdel
  omega

private def residues : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
private lemma res_spec : ∀ c ∈ residues, 0 < c ∧ c < 30 ∧ c.Coprime 30 := by decide

private def pool (p : Patch) (k : ℕ) :=
  ((Ico ((grid/p.hi)*k) ((grid/p.lo)*k)) ×ˢ residues).image fun v => 30*v.1 + v.2

private def blocks (p : Patch) := 8*(grid/p.lo - grid/p.hi)

private lemma pool_card (p : Patch) (k : ℕ) : (pool p k).card = k*blocks p := by
  have hinj : Set.InjOn (fun v : ℕ × ℕ => 30*v.1+v.2)
      ((Ico ((grid/p.hi)*k) ((grid/p.lo)*k) ×ˢ residues : Finset (ℕ × ℕ)) : Set _) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have hb := (res_spec _ (mem_product.mp hab).2).2.1
    have hd := (res_spec _ (mem_product.mp hcd).2).2.1
    change 30*a+b = 30*c+d at he
    exact Prod.ext (by omega) (by omega)
  rw [pool, card_image_of_injOn hinj, card_product, Nat.card_Ico,
    show residues.card = 8 by decide, ← Nat.sub_mul]
  unfold blocks
  ring

private lemma pool_spec {p : Patch} (hv : Valid p) {k r : ℕ} (hr : r ∈ pool p k) :
    (0 < r ∧ r.Coprime 30) ∧ p.lo*r ≤ 30*grid*k ∧ 30*grid*k < p.hi*r := by
  obtain ⟨⟨j,c⟩, h, rfl⟩ := mem_image.mp hr
  obtain ⟨hj, hc⟩ := mem_product.mp h
  obtain ⟨jlo, jhi⟩ := mem_Ico.mp hj
  obtain ⟨cp, clt, cop⟩ := res_spec c hc
  dsimp only at *
  have h1 : 30*(grid/p.hi*k) < 30*j+c := by omega
  have h2 : 30*j+c ≤ 30*(grid/p.lo*k) := by omega
  have hi := hv.1.trans hv.2.1
  rw [← Nat.mul_assoc, ← grid_div hi hv.2.2.2.1] at h1
  rw [← Nat.mul_assoc, ← grid_div hv.1 hv.2.2.1] at h2
  refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
  · simpa using cop
  · simpa [mul_comm] using (Nat.le_div_iff_mul_le hv.1).mp h2
  · simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hi).mp h1

private lemma patch_grid (tab : List Patch) (valid : ∀ p ∈ tab, Valid p)
    (hsort : tab.Pairwise (fun p q => p.hi ≤ q.lo)) (k : ℕ) :
    20*grid*k + k*(tab.map (fun p => blocks p*p.inc.card)).sum ≤
      f (30*grid*k) + k*(tab.map (fun p => blocks p*p.del.card)).sum := by
  classical
  let p (i : Fin tab.length) := tab.get i
  let J := univ.sigma (fun i => pool (p i) k)
  have hv (i : Fin tab.length) := valid (p i) (List.get_mem ..)
  have hsp {z : (i : Fin tab.length) × ℕ} (hz : z ∈ J) :=
    pool_spec (hv z.1) (mem_sigma.mp hz).2
  have hlt (i j : Fin tab.length) (hij : i < j) : (p i).hi ≤ (p j).lo :=
    (List.pairwise_iff_getElem.mp hsort) _ _ i.isLt j.isLt hij
  have hinj : Set.InjOn (fun z : (i : Fin tab.length) × ℕ => z.2) (J : Set _) := by
    rintro ⟨i,r⟩ hi ⟨j,s⟩ hj eq
    change r = s at eq
    subst s
    have ha : (p i).lo*r ≤ 30*grid*k ∧ 30*grid*k < (p i).hi*r := (hsp hi).2
    have hb : (p j).lo*r ≤ 30*grid*k ∧ 30*grid*k < (p j).hi*r := (hsp hj).2
    rcases lt_trichotomy i j with h | rfl | h
    · have := Nat.mul_le_mul_right r (hlt i j h)
      omega
    · rfl
    · have := Nat.mul_le_mul_right r (hlt j i h)
      omega
  have H := trade J (fun z => z.2) (fun z => p z.1) (30*grid*k) hinj (fun z _ => hv z.1)
    (fun _ hz => (hsp hz).1) (fun _ hz => (hsp hz).2)
  have mass (size : Patch → ℕ) :
      (∑ z ∈ J, size (p z.1)) = k*(tab.map (fun t => blocks t*size t)).sum := by
    simp only [J, sum_sigma, sum_const, nsmul_eq_mul, pool_card, Nat.cast_id, mul_assoc, ← mul_sum]
    congr 1
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp [p]
  rw [mass (fun t => t.inc.card), mass (fun t => t.del.card)] at H
  have hd : (30*grid*k)/3 = 10*grid*k := by rw [show 30*grid*k = (10*grid*k)*3 by ring]; simp
  have hs : 30*grid*k - 10*grid*k = 20*grid*k := by
    rw [← Nat.sub_mul, ← Nat.sub_mul]
  rwa [hd, hs] at H

private def smooth : List ℕ := [
  1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25,
  27, 30, 32, 36, 40, 45, 48, 50, 54, 60, 64, 72, 75, 80, 81, 90,
  96, 100, 108, 120, 125, 128, 135, 144, 150, 160, 162, 180, 192, 200, 216, 225,
  240, 243, 250, 256, 270, 288, 300, 320, 324, 360, 375, 384, 400, 405, 432, 450,
  480, 486, 500, 512, 540, 576, 600, 625, 640, 648, 675, 720, 729, 750, 768, 800,
  810, 864, 900, 960, 972, 1000, 1024, 1080, 1125, 1152, 1200, 1215, 1250, 1280, 1296, 1350,
  1440, 1458, 1500, 1536, 1600, 1620, 1728, 1800, 1875, 1920, 1944, 2000, 2025, 2048, 2160, 2187,
  2250, 2304, 2400, 2430, 2500, 2560, 2592, 2700
]

private def decode (l : List ℕ) (mask : ℕ) : Finset ℕ :=
  ((l.zipIdx.filter fun vi => mask.testBit vi.2).map Prod.fst).toFinset

private def data : List (ℕ × ℕ × ℕ × ℕ) := [
  (27, 30, 0xe, 0x50), (30, 32, 0xf, 0x128), (54, 60, 0x1e, 0x250),
  (60, 64, 0x1d, 0x920), (81, 90, 0x74, 0xc80), (90, 96, 0x6a, 0x2240),
  (96, 108, 0x75, 0x3120), (108, 120, 0x72, 0x10a0), (120, 128, 0x71, 0x4840),
  (135, 144, 0xe8, 0x2220), (144, 150, 0xe4, 0x11100), (150, 160, 0xf2, 0x18880),
  (162, 180, 0xf5, 0xc640), (180, 192, 0xd2, 0x22100), (192, 216, 0xe9, 0x31080),
  (216, 225, 0xe4, 0x18800), (225, 240, 0x1e4, 0xcc00), (240, 243, 0x1f2, 0x46600),
  (243, 256, 0x3fa, 0x2bb00), (256, 270, 0x3d8, 0x29a00), (270, 288, 0x3e8, 0x14d00),
  (288, 300, 0x3e4, 0x108680), (300, 320, 0x3e2, 0x184300), (320, 324, 0x3c9, 0x1c1100),
  (324, 360, 0x3c5, 0xc2900), (360, 375, 0x3c2, 0x260400), (375, 384, 0x7c2, 0x330200),
  (384, 400, 0x7e1, 0x398100), (400, 405, 0x7a1, 0x388100), (405, 432, 0xfb1, 0x1c6080),
  (432, 450, 0xf98, 0xe3000), (450, 480, 0xf4c, 0x451800), (480, 486, 0xfa6, 0x628c00),
  (486, 512, 0xfdb, 0x396600), (512, 540, 0xf99, 0x386200), (540, 576, 0xf88, 0x143400),
  (576, 600, 0xf84, 0x1081a00), (600, 640, 0xf82, 0x1840c00), (640, 648, 0xf21, 0x1c10400),
  (648, 675, 0xf10, 0xc08400), (675, 720, 0x1f30, 0x60c200), (720, 729, 0x1f18, 0x4306000),
  (729, 750, 0x3f50, 0x298a000), (750, 768, 0x3fa8, 0x54c5000), (768, 800, 0x3fd4, 0x6a62800),
  (800, 810, 0x3f50, 0x6a22800), (810, 864, 0x3fb3, 0x3439600), (864, 900, 0x3f99, 0x1a1ca00),
  (900, 960, 0x3d8c, 0x8906400), (960, 972, 0x3ec6, 0xc483200), (972, 1024, 0x3f23, 0x6251800),
  (1024, 1080, 0x3e29, 0x7050800), (1080, 1125, 0x3e10, 0x3828000), (1125, 1152, 0x7e10, 0x1c54000),
  (1152, 1200, 0x7e08, 0x20c2a000), (1200, 1215, 0x7f04, 0x30615000), (1215, 1280, 0xffc5, 0x1a3ca800),
  (1280, 1296, 0xfdc1, 0x1a1c8800), (1296, 1350, 0xfce0, 0xd0e4000), (1350, 1440, 0xfe60, 0x6072800),
  (1440, 1458, 0xfe30, 0x83039000), (1458, 1500, 0xff50, 0x51854800), (1500, 1536, 0xff28, 0xa8c2a000),
  (1536, 1600, 0xff94, 0xd4615000), (1600, 1620, 0xfeb1, 0xdc291000), (1620, 1728, 0xfe53, 0x6834b000),
  (1728, 1800, 0xfe29, 0x341a5000), (1800, 1875, 0xfe14, 0x11a052000), (1875, 1920, 0x1fe14, 0x18d029000),
  (1920, 1944, 0x1ff0a, 0x1c6814800), (1944, 2000, 0x1fe85, 0xe350a000), (2000, 2025, 0x1fc85, 0xe250a000),
  (2025, 2048, 0x3fcc5, 0x71385000), (2048, 2160, 0x3f8e1, 0x78381000), (2160, 2187, 0x3f860, 0x3c1c0000),
  (2187, 2250, 0x7f8e0, 0x3e1c0000), (2250, 2304, 0x7ec70, 0x41b0e0000), (2304, 2400, 0x7f438, 0x60d070000),
  (2400, 2430, 0x7fa1c, 0x706838000), (2430, 2560, 0x7fdc7, 0x3a171e000), (2560, 2592, 0x7f9c3, 0x3a0716000),
  (2592, 2700, 0x7f8e1, 0x1d038a000)
]

private def patches : List Patch :=
  data.map fun (lo, hi, a, d) =>
    ⟨lo, hi, decode (smooth.filter fun x => 3*x ≤ lo ∧ hi ≤ 6*x) a,
      decode (smooth.filter fun x => lo < 3*x ∧ x < hi) d⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma all_valid : ∀ p ∈ patches, Valid p := by decide +kernel

private lemma sorted : patches.Pairwise (fun p q => p.hi ≤ q.lo) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma patch_weights :
    1000000 * (20*grid + (patches.map fun p => blocks p*p.inc.card).sum) ≥
      672507*(30*grid) + 1000000*(patches.map fun p => blocks p*p.del.card).sum := by
  decide +kernel

private lemma lower_grid (k : ℕ) : 672507*(30*grid*k) ≤ 1000000*f (30*grid*k) := by
  have h := Nat.mul_le_mul_left 1000000 (patch_grid patches all_valid sorted k)
  have w := Nat.mul_le_mul_left k patch_weights
  nlinarith only [h, w]

private lemma eventually_bounds :
    ∀ᶠ n : ℕ in atTop, (0.6725 : ℝ)*n ≤ f n ∧ (f n : ℝ) ≤ 0.6736*n := by
  let m := 30*grid
  filter_upwards [eventually_ge_atTop (100000*m : ℕ)] with n hn
  let k := n/m
  have mp : 0 < m := by decide
  have hk : 100000 ≤ k := (Nat.le_div_iff_mul_le mp).mpr hn
  have hL : m*k ≤ n := Nat.mul_div_le n m
  have hU : n < m*(k+1) := Nat.lt_mul_div_succ _ mp
  have fL := mono_f hL
  have fU := mono_f hU.le
  have low : 672507*(m*k) ≤ 1000000*f (m*k) := lower_grid k
  have up : 100000*f (m*(k+1)) ≤ 67356*(m*(k+1)) := upper_grid (k+1)
  have grow := Nat.mul_le_mul_left m hk
  have lo : 672500*n ≤ 1000000*f n := by nlinarith only [hU, low, fL, grow]
  have hi : 100000*f n ≤ 67360*n := by nlinarith only [hL, up, fU, grow]
  have lo' : (672500 : ℝ)*n ≤ 1000000*f n := by exact_mod_cast lo
  have hi' : (100000 : ℝ)*f n ≤ 67360*n := by exact_mod_cast hi
  constructor <;> linarith only [lo', hi']

end Lebensold

theorem OMA.solution : type_of% @Erdos1062.erdos_1062.variants.lebensold_bounds :=
  Lebensold.eventually_bounds
