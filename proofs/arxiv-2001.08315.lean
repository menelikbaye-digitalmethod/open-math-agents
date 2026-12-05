import OMAStatements.S_arxiv_2001_08315

open OMA.S_arxiv_2001_08315
open scoped BigOperators Pointwise Classical

namespace OMA.ArXiv200108315

open Finset

/-- Reflection about a gap maps every nongap in the interval to a gap. -/
private lemma reflection {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∉ S) :
    x + 1 ≤ 2 * ((range (x + 1)).filter (· ∉ S)).card := by
  classical
  let A := (range (x + 1)).filter (· ∈ S)
  let B := (range (x + 1)).filter (· ∉ S)
  have hAB : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun a => x - a)
    · intro a ha
      have ha' := mem_filter.mp ha
      have ha₁ := mem_range.mp ha'.1
      refine mem_filter.mpr ⟨mem_range.mpr (by change x - a < x + 1; omega), fun hs => hx ?_⟩
      have := S.add_mem ha'.2 hs
      rwa [Nat.add_sub_of_le (by omega : a ≤ x)] at this
    · intro a ha b hb hab
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      change x - a = x - b at hab
      omega
  have hc : A.card + B.card = x + 1 := by
    simpa [A, B] using (range (x + 1)).card_filter_add_card_filter_not (· ∈ S)
  change x + 1 ≤ 2 * B.card
  omega

private lemma gap_finset (S : AddSubmonoid ℕ) {g : ℕ} (h : hasGenus S g) :
    let G := (Icc 1 (2 * g)).filter (· ∉ S)
    G.card = g ∧ ∀ x, x ∈ G ↔ x ∉ S := by
  classical
  let T := h.1.toFinset
  have hT (x : ℕ) : x ∈ T ↔ x ∉ S := by simp [T]
  have hc : T.card = g := by simpa [T, Set.ncard_eq_toFinset_card _ h.1] using h.2
  have hb (x : ℕ) (hx : x ∉ S) : x < 2 * g := by
    have hl := reflection hx
    have hr : ((range (x + 1)).filter (· ∉ S)).card ≤ T.card :=
      card_le_card fun a ha => (hT a).2 (mem_filter.1 ha).2
    omega
  dsimp only
  have he (x : ℕ) : x ∈ (Icc 1 (2 * g)).filter (· ∉ S) ↔ x ∉ S := by
    refine ⟨fun hx => (mem_filter.1 hx).2, fun hx => ?_⟩
    have hp : x ≠ 0 := fun h0 => hx (h0 ▸ S.zero_mem)
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, (hb x hx).le⟩, hx⟩
  exact ⟨(congrArg card (ext fun x => (he x).trans (hT x).symm)).trans hc, he⟩

private lemma hasGenus_of_finset {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) : hasGenus S G.card := by
  have he : (S : Set ℕ)ᶜ = ↑G := Set.ext fun x => (hG x).symm
  exact ⟨he ▸ G.finite_toSet, by rw [he, Set.ncard_coe_finset]⟩

private lemma sum_ordered (G : Finset ℕ) :
    ∑ x ∈ G, x = ∑ i : Fin G.card, G.orderEmbOfFin rfl i := by
  let f := G.orderEmbOfFin rfl
  calc
    _ = ∑ x ∈ univ.map f.toEmbedding, x := congrArg (fun A : Finset ℕ => A.sum id)
      (G.map_orderEmbOfFin_univ rfl).symm
    _ = _ := sum_map ..

/-- The gap at index `i` in increasing order is at most `2 * i + 1`. -/
private lemma gap_sum_le {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) :
    (∑ x ∈ G, x) ≤ G.card ^ 2 ∧
      ((∑ x ∈ G, x) = G.card ^ 2 → ∀ x, x ∈ G ↔ ∃ i < G.card, 2 * i + 1 = x) := by
  classical
  let f := G.orderEmbOfFin rfl
  have hf (i : Fin G.card) : f i ≤ 2 * (i : ℕ) + 1 := by
    have hx : f i ∉ S := (hG _).1 (G.orderEmbOfFin_mem rfl i)
    have hr := reflection hx
    have hsub : (range (f i + 1)).filter (· ∉ S) ⊆
        (univ.filter fun j : Fin G.card => j ≤ i).image f := by
      intro x hx
      have hh := mem_filter.1 hx
      have hxG := (hG _).2 hh.2
      let j := (G.orderIsoOfFin rfl).symm ⟨x, hxG⟩
      have hj : f j = x := congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxG⟩)
      have hj' : j ≤ i := f.le_iff_le.1 (by rw [hj]; exact Nat.le_of_lt_succ (mem_range.1 hh.1))
      exact mem_image.2 ⟨j, by simp [hj'], hj⟩
    have hc : (univ.filter fun j : Fin G.card => j ≤ i).card = i.val + 1 := by
      rw [show (univ.filter fun j : Fin G.card => j ≤ i) = Iic i by ext j; simp, Fin.card_Iic]
    have := (card_le_card hsub).trans card_image_le
    omega
  have hsum : ∑ i : Fin G.card, (2 * (i : ℕ) + 1) = G.card ^ 2 := by
    rw [← sum_range fun i => 2 * i + 1, sum_add_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, mul_one, Nat.mul_comm 2, sum_range_id_mul_two]
    generalize G.card = n
    cases n <;> simp [pow_succ]; ring
  have ho : ∑ x ∈ G, x = ∑ i : Fin G.card, f i := sum_ordered G
  refine ⟨le_of_eq_of_le ho ((sum_le_sum fun i _ => hf i).trans_eq hsum), ?_⟩
  intro he
  have hfe (i : Fin G.card) : f i = 2 * i.val + 1 := by
    by_contra hn
    have hl := sum_lt_sum (s := (univ : Finset (Fin G.card))) (fun j _ => hf j)
      ⟨i, mem_univ i, lt_of_le_of_ne (hf i) hn⟩
    omega
  intro x
  constructor
  · intro hx
    let j := (G.orderIsoOfFin rfl).symm ⟨x, hx⟩
    have hj : f j = x := congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
    exact ⟨j.val, j.isLt, (hfe j).symm.trans hj⟩
  · rintro ⟨i, hi, rfl⟩
    rw [← hfe ⟨i, hi⟩]
    exact G.orderEmbOfFin_mem rfl _

private lemma gap_sum_lower {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) : G.card * (G.card + 1) / 2 ≤ ∑ x ∈ G, x := by
  let f := G.orderEmbOfFin rfl
  have hbound (i : ℕ) (hi : i < G.card) : i + 1 ≤ f ⟨i, hi⟩ := by
    induction i with
    | zero =>
      have hn : f ⟨0, hi⟩ ≠ 0 := by
        intro h
        have hs := (hG _).1 (G.orderEmbOfFin_mem rfl ⟨0, hi⟩)
        exact hs (h.symm ▸ S.zero_mem)
      omega
    | succ i ih =>
      have hi' : i < G.card := by omega
      have hl := f.strictMono (show (⟨i, hi'⟩ : Fin G.card) < (⟨i + 1, hi⟩ : Fin G.card) from Nat.lt_succ_self _)
      have := ih hi'
      omega
  have hsum : ∑ i : Fin G.card, (i.val + 1) = G.card * (G.card + 1) / 2 := by
    rw [← sum_range fun i => i + 1]
    have h := sum_range_id_mul_two (G.card + 1)
    rw [sum_range_succ' (fun i => i) G.card, Nat.add_zero, Nat.add_sub_cancel, Nat.mul_comm (G.card + 1)] at h
    omega
  rw [← hsum, sum_ordered]
  exact sum_le_sum fun i _ => hbound i.val i.isLt

private def scaled (S : AddSubmonoid ℕ) (N : ℕ) : AddSubmonoid ℕ where
  carrier := {k | N * k ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change N * (a + b) ∈ S
    simpa [Nat.mul_add] using S.add_mem ha hb

private lemma scaled_mem {S : AddSubmonoid ℕ} {N k : ℕ} :
    k ∈ scaled S N ↔ N * k ∈ S := Iff.rfl

/-- The hypotheses on the first `γ` multiples imply that the divided zero class
has genus `γ` and contains every integer from `2 * γ` onward. -/
private lemma scaled_genus {S : AddSubmonoid ℕ} {N γ : ℕ} (hN : 0 < N)
    (h : hyperelliptic S N γ) :
    ∃ G : Finset ℕ, G.card = γ ∧ (∀ x, x ∈ G ↔ x ∉ scaled S N) ∧
      ∀ x ≥ 2 * γ, x ∈ scaled S N := by
  classical
  obtain ⟨hc, hd, he, hf⟩ := h
  let T := scaled S N
  let A := (Icc 1 (2 * γ)).filter (· ∈ T)
  let B := (Icc 1 (2 * γ)).filter (· ∉ T)
  have hmul : Function.Injective (fun k : ℕ => N * k) := fun a b hab => by
    exact (Nat.mul_left_cancel_iff hN).mp hab
  have himg : A.image (fun k => N * k) = (Icc 1 (2 * γ * N)).filter (· ∈ S) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      obtain ⟨hk₁, hk₂⟩ := mem_filter.1 hk
      obtain ⟨hk₁, hk₃⟩ := mem_Icc.1 hk₁
      have hp := Nat.mul_pos hN (by omega : 0 < k)
      have hq := Nat.mul_le_mul_left N hk₃
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by simpa [Nat.mul_comm N] using hq⟩, hk₂⟩
    · intro hx
      obtain ⟨k, rfl⟩ := hd _ hx
      obtain ⟨hx₁, hx₂⟩ := mem_filter.1 hx
      obtain ⟨hx₁, hx₃⟩ := mem_Icc.1 hx₁
      have hk₁ : 1 ≤ k := by
        by_contra! h
        have hk : k = 0 := by omega
        simp [hk] at hx₁
      have hk₃ : k ≤ 2 * γ := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm N] using hx₃) hN
      exact mem_image.2 ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨hk₁, hk₃⟩, hx₂⟩, rfl⟩
  have hac : A.card = γ := by rw [← card_image_of_injective A hmul, himg]; exact hc
  have hab : A.card + B.card = 2 * γ := by
    simpa [A, B, Nat.card_Icc] using (Icc 1 (2 * γ)).card_filter_add_card_filter_not (· ∈ T)
  have hbc : B.card = γ := by omega
  have he' : 2 * γ ∈ T := by simpa [T, scaled_mem, Nat.mul_comm N] using he
  have hf' : 2 * γ + 1 ∈ T := by simpa [T, scaled_mem, Nat.mul_comm N] using hf
  have htail : ∀ x ≥ 2 * γ, x ∈ T := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_contra hxs
      have hlarge : 2 * γ + 2 ≤ x := by
        by_contra! hn
        have : x = 2 * γ ∨ x = 2 * γ + 1 := by omega
        rcases this with h | h <;> subst x <;> contradiction
      have hsub : (range (x + 1)).filter (· ∉ T) ⊆ insert x B := by
        intro a ha
        obtain ⟨ha₁, ha₂⟩ := mem_filter.1 ha
        have ha₁ := mem_range.1 ha₁
        by_cases hax : a = x
        · simp [hax]
        refine mem_insert_of_mem (mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, ha₂⟩)
        · by_contra! hz
          have : a = 0 := by omega
          exact ha₂ (this ▸ T.zero_mem)
        · by_contra! hg
          exact ha₂ (ih a (by omega) (by omega))
      have hr := reflection hxs
      have hcard := (card_le_card hsub).trans (card_insert_le x B)
      omega
  refine ⟨B, hbc, fun x => ⟨fun hx => (mem_filter.1 hx).2, fun hx => ?_⟩, htail⟩
  have hp : x ≠ 0 := fun h0 => hx (h0 ▸ T.zero_mem)
  have hq : x < 2 * γ := lt_of_not_ge (fun hx' => hx (htail x hx'))
  exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hq.le⟩, hx⟩

private def fiber {N : ℕ} (G : Finset ℕ) (r : ZMod N) : Finset ℕ :=
  (G.filter fun x : ℕ => (x : ZMod N) = r).image (· / N)

private lemma residue_rep {N : ℕ} (x : ℕ) :
    N * (x / N) + (x : ZMod N).val = x := by
  rw [ZMod.val_natCast, Nat.div_add_mod]

private lemma cast_residue_rep {N : ℕ} [NeZero N] (r : ZMod N) (k : ℕ) :
    ((N * k + r.val : ℕ) : ZMod N) = r := by
  simp

private lemma mem_fiber {N : ℕ} [NeZero N] {G : Finset ℕ} {r : ZMod N} {k : ℕ} :
    k ∈ fiber G r ↔ N * k + r.val ∈ G := by
  classical
  constructor
  · intro hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    obtain ⟨hx, hxr⟩ := mem_filter.1 hx
    simpa only [← hxr, residue_rep] using hx
  · intro hk
    refine mem_image.2 ⟨_, mem_filter.2 ⟨hk, cast_residue_rep r k⟩, ?_⟩
    rw [Nat.mul_add_div (NeZero.pos N), Nat.div_eq_of_lt (ZMod.val_lt r), Nat.add_zero]

private lemma sum_fibers {M : Type*} [AddCommMonoid M] {N : ℕ} [NeZero N]
    (G : Finset ℕ) (f : ℕ → M) :
    ∑ r : ZMod N, ∑ k ∈ fiber G r, f (N * k + r.val) = ∑ x ∈ G, f x := by
  classical
  rw [sum_sigma']
  refine sum_bij' (fun a _ => N * a.2 + a.1.val) (fun x _ => ⟨(x : ZMod N), x / N⟩)
    (fun a ha => mem_fiber.1 (mem_sigma.1 ha).2)
    (fun x hx => mem_sigma.2 ⟨mem_univ _, mem_fiber.2 (by simpa only [residue_rep] using hx)⟩)
    ?_ (fun x _ => residue_rep x) (fun _ _ => rfl)
  rintro ⟨r,k⟩ _
  have he : (N * k + r.val) / N = k := by
    rw [Nat.mul_add_div (NeZero.pos N), Nat.div_eq_of_lt (ZMod.val_lt r), Nat.add_zero]
  simp [he]

private def nonzeroCount {N : ℕ} (G : Finset ℕ) (r : ZMod N) : ℕ :=
  if r = 0 then 0 else (fiber G r).card

private def height {N : ℕ} (G : Finset ℕ) (r : ZMod N) : ℕ :=
  N * nonzeroCount G r + r.val

private lemma height_zero {N : ℕ} (G : Finset ℕ) : height G (0 : ZMod N) = 0 := by
  simp [height, nonzeroCount]

private lemma height_cast {N : ℕ} [NeZero N] (G : Finset ℕ) (r : ZMod N) :
    (height G r : ZMod N) = r := cast_residue_rep r _

private lemma height_injective {N : ℕ} [NeZero N] (G : Finset ℕ) :
    Function.Injective (height (N := N) G) := fun r s h => by
  have he := congrArg (fun a : ℕ => (a : ZMod N)) h
  simpa only [height_cast] using he

private lemma sum_counts {N : ℕ} [NeZero N] (G : Finset ℕ) :
    (∑ r : ZMod N, nonzeroCount G r) + (fiber G (0 : ZMod N)).card = G.card := by
  classical
  have h := sum_fibers (N := N) G (fun _ => (1 : ℕ))
  have hc : (∑ r : ZMod N, (fiber G r).card) = G.card := by simpa using h
  calc
    _ = (∑ r : ZMod N, nonzeroCount G r) +
          ∑ r : ZMod N, (if r = 0 then (fiber G r).card else 0) := by simp
    _ = ∑ r : ZMod N, (fiber G r).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun r _ => by by_cases hr : r = 0 <;> simp [nonzeroCount, hr]
    _ = _ := hc

private lemma shift_gaps_bound {B C : Finset ℕ} {d : ℕ}
    (h : ∀ k, d + k ∈ C → k ∈ B) : C.card ≤ d + B.card := by
  classical
  let e : ℕ ↪ ℕ := ⟨(d + ·), fun _ _ he => Nat.add_left_cancel he⟩
  have hsub : C ⊆ range d ∪ B.map e := by
    intro x hx
    by_cases hlt : x < d
    · exact mem_union.2 (Or.inl (mem_range.2 hlt))
    · have he : d + (x - d) = x := by omega
      exact mem_union.2 (Or.inr (mem_map.2 ⟨x - d, h _ (he.symm ▸ hx), he⟩))
  exact (card_le_card hsub).trans (by simpa using card_union_le (range d) (B.map e))

/-- Translating the second residue class by any member of the first gives
subadditivity, with a possible improvement when its member is below its height. -/
private lemma height_translate {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) {N : ℕ} [NeZero N] {r s : ZMod N} {m : ℕ}
    (hm : N * m + r.val ∈ S) (hs : s ≠ 0) (hrs : r + s ≠ 0) :
    height G (r + s) ≤ N * m + r.val + height G s := by
  let d := m + (r.val + s.val) / N
  have hval : ((r.val + s.val : ℕ) : ZMod N) = r + s := by simp
  have hd : N * d + (r + s).val = N * m + r.val + s.val := by
    have hh := residue_rep (N := N) (r.val + s.val)
    rw [hval] at hh
    simp only [d, Nat.mul_add]
    omega
  have hcb : (fiber G (r + s)).card ≤ d + (fiber G s).card := by
    apply shift_gaps_bound
    intro k hk
    have hg := (hG _).1 (mem_fiber.1 hk)
    refine mem_fiber.2 ((hG _).2 fun hb => hg ?_)
    have he : N * (d + k) + (r + s).val = (N * m + r.val) + (N * k + s.val) := by
      rw [Nat.mul_add]
      omega
    rw [he]
    exact S.add_mem hm hb
  have hmul := Nat.mul_le_mul_left N hcb
  simp only [height, nonzeroCount, if_neg hs, if_neg hrs, Nat.mul_add] at hmul ⊢
  omega

private lemma exists_first_member {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) {N : ℕ} [NeZero N] (r : ZMod N) :
    ∃ m, (∀ k < m, k ∈ fiber G r) ∧ N * m + r.val ∈ S ∧ m ≤ (fiber G r).card := by
  classical
  have hex : ∃ k, N * k + r.val ∈ S := by
    obtain ⟨k, hk⟩ := (fiber G r).finite_toSet.exists_notMem
    exact ⟨k, by simpa only [Finset.mem_coe, mem_fiber, hG, not_not] using hk⟩
  let m := Nat.find hex
  have hinit : ∀ k < m, k ∈ fiber G r := fun k hk =>
    mem_fiber.2 ((hG _).2 (Nat.find_min hex hk))
  exact ⟨m, hinit, Nat.find_spec hex, by simpa using card_le_card (range_subset.2 hinit)⟩

private lemma height_add_le {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) {N : ℕ} [NeZero N] (r s : ZMod N) :
    height G (r + s) ≤ height G r + height G s := by
  by_cases hr : r = 0
  · simp [hr, height_zero]
  by_cases hs : s = 0
  · simp [hs, height_zero]
  by_cases hrs : r + s = 0
  · simp [hrs, height_zero]
  obtain ⟨m, _, hm, hmc⟩ := exists_first_member hG r
  refine (height_translate hG hm hs hrs).trans ?_
  simp only [height, nonzeroCount, if_neg hr]
  gcongr

/-- Cauchy–Davenport transfers subadditivity on the residue group to
subadditivity of the increasing rearrangement. -/
private lemma sorted_heights {N : ℕ} [NeZero N] (hp : N.Prime) {G : Finset ℕ}
    (hadd : ∀ a b : ZMod N, height G (a + b) ≤ height G a + height G b) :
    ∃ (e : Fin N ≃ ZMod N) (f : ℕ → ℤ),
      (∀ i : Fin N, f i = height G (e i)) ∧ f 0 = 0 ∧
      (∀ i j, i ≤ j → j < N → f i ≤ f j) ∧
      ∀ i j, i + j < N → f (i + j) ≤ f i + f j := by
  classical
  let H := (univ : Finset (ZMod N)).image (height G)
  have hcard : H.card = N := by
    rw [card_image_of_injective _ (height_injective G), card_univ, ZMod.card]
  let toH : ZMod N ≃ H := Equiv.ofBijective
    (fun r => ⟨height G r, mem_image_of_mem _ (mem_univ r)⟩)
    ⟨fun _ _ h => height_injective G (congrArg Subtype.val h), fun x => by
      obtain ⟨r, _, hr⟩ := mem_image.1 x.2
      exact ⟨r, Subtype.ext hr⟩⟩
  let e := (H.orderIsoOfFin hcard).toEquiv.trans toH.symm
  have he (i : Fin N) : height G (e i) = H.orderEmbOfFin hcard i :=
    congrArg Subtype.val (toH.apply_symm_apply ((H.orderIsoOfFin hcard) i))
  have hmono : StrictMono (fun i => height G (e i)) := by
    intro i j hij
    simpa only [he] using (H.orderEmbOfFin hcard).strictMono hij
  let f : ℕ → ℤ := fun i => if hi : i < N then height G (e ⟨i, hi⟩) else 0
  have hf (i : Fin N) : f i = height G (e i) := by simp [f, i.isLt]
  have hf₀ : f 0 = 0 := by
    let i : Fin N := ⟨0, hp.pos⟩
    have hh := hmono.monotone (show i ≤ e.symm 0 by exact Nat.zero_le _)
    rw [e.apply_symm_apply, height_zero] at hh
    exact (hf i).trans (by exact_mod_cast Nat.eq_zero_of_le_zero hh)
  refine ⟨e, f, hf, hf₀, ?_, ?_⟩
  · intro i j hij hj
    rw [hf ⟨i, hij.trans_lt hj⟩, hf ⟨j, hj⟩]
    exact_mod_cast hmono.monotone (show (⟨i, hij.trans_lt hj⟩ : Fin N) ≤ (⟨j, hj⟩ : Fin N) from hij)
  · intro i j hij
    let a : Fin N := ⟨i, by omega⟩
    let b : Fin N := ⟨j, by omega⟩
    let c : Fin N := ⟨i + j, hij⟩
    rw [hf a, hf b, hf c]
    suffices h : height G (e c) ≤ height G (e a) + height G (e b) by exact_mod_cast h
    by_contra! h
    let A := (Iic a).map e.toEmbedding
    let B := (Iic b).map e.toEmbedding
    let C := (Iio c).map e.toEmbedding
    have hA : A.card = i + 1 := by simp [A, a, Fin.card_Iic]
    have hB : B.card = j + 1 := by simp [B, b, Fin.card_Iic]
    have hC : C.card = i + j := by simp [C, c, Fin.card_Iio]
    have hAB : A + B ⊆ C := by
      intro r hr
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hr
      obtain ⟨k, hk, rfl⟩ := mem_map.1 hx
      obtain ⟨l, hl, rfl⟩ := mem_map.1 hy
      have hk' := hmono.monotone (mem_Iic.1 hk)
      have hl' := hmono.monotone (mem_Iic.1 hl)
      let m := e.symm (e k + e l)
      have hm : e m = e k + e l := e.apply_symm_apply _
      have hlt : height G (e m) < height G (e c) := by
        rw [hm]
        exact ((hadd _ _).trans (Nat.add_le_add hk' hl')).trans_lt h
      exact mem_map.2 ⟨m, mem_Iio.2 (hmono.lt_iff_lt.1 hlt), hm⟩
    have hcd := ZMod.cauchy_davenport hp (s := A) (t := B)
      (card_pos.1 (by omega)) (card_pos.1 (by omega))
    rw [hA, hB, min_eq_right (by omega : i + 1 + (j + 1) - 1 ≤ N)] at hcd
    have := hcd.trans (card_le_card hAB)
    omega

private lemma sum_sorted {N : ℕ} [NeZero N] {G : Finset ℕ} {e : Fin N ≃ ZMod N}
    {f : ℕ → ℤ} (hf : ∀ i : Fin N, f i = height G (e i))
    {M : Type*} [AddCommMonoid M] (p : ℤ → M) :
    ∑ i ∈ range N, p (f i) = ∑ r : ZMod N, p (height G r) := by
  rw [sum_range]
  simpa only [hf] using e.sum_comp (fun r => p (height G r))

/-- An increasing subadditive sequence with the same sum as `i ↦ u * i`
has larger prefix sums. If the sequences differ, summation by parts gives a
loss of at least `u` in the sum of squares. -/
private lemma square_loss {n : ℕ} {f : ℕ → ℤ} {u : ℤ} (hu : 0 ≤ u) (hf₀ : f 0 = 0)
    (hmono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j)
    (hsub : ∀ i j, i + j ≤ n → f (i + j) ≤ f i + f j)
    (hsum : ∑ i ∈ range (n + 1), f i = ∑ i ∈ range (n + 1), u * i) :
    (∀ i ≤ n, f i = u * i) ∨
      (∑ i ∈ range (n + 1), (f i)^2) + u ≤ ∑ i ∈ range (n + 1), (u * i)^2 := by
  let d : ℕ → ℤ := fun i => f i - u * i
  let D : ℕ → ℤ := fun i => ∑ j ∈ range (i + 1), d j
  have hd₀ : d 0 = 0 := by simp [d, hf₀]
  have hD₀ : D 0 = 0 := by simp [D, hd₀]
  have hDn : D n = 0 := by simp [D, d, sum_sub_distrib, hsum]
  have hD_succ (i : ℕ) : D (i + 1) = D i + d (i + 1) := sum_range_succ _ _
  have hD_nonneg (m : ℕ) (hm : m ≤ n) : 0 ≤ D m := by
    induction hm using Nat.decreasingInduction with
    | self => rw [hDn]
    | of_succ i hi ih =>
      rcases eq_or_ne i 0 with rfl | hip
      · rw [hD₀]
      have havg : ((i : ℤ) + 2) * d (i + 1) ≤ 2 * D (i + 1) := by
        have hs : ∀ j ∈ range (i + 2), d (i + 1) ≤ d j + d (i + 1 - j) := by
          intro j hj
          have he : j + (i + 1 - j) = i + 1 := by have := mem_range.1 hj; omega
          have hh := hsub j (i + 1 - j) (by omega)
          rw [he] at hh
          have hz : (j : ℤ) + ((i + 1 - j : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) := by exact_mod_cast he
          dsimp only [d]
          rw [← hz, mul_add]
          linarith only [hh]
        have h := sum_le_sum hs
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
          sum_add_distrib] at h
        have hrefl := sum_range_reflect d (i + 2)
        have he : (∑ j ∈ range (i + 2), d (i + 1 - j)) = D (i + 1) := by
          simpa only [show i + 2 - 1 = i + 1 by omega] using hrefl
        rw [he] at h
        change _ ≤ D (i + 1) + D (i + 1) at h
        linarith only [h]
      have hi' : 0 < (i : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hip
      have hh := mul_nonneg hi'.le ih
      rw [hD_succ] at hh havg
      by_contra! hneg
      have hbad := mul_neg_of_pos_of_neg (show 0 < (i : ℤ) + 2 by omega) hneg
      nlinarith only [hh, havg, hbad]
  by_cases h : ∀ i ≤ n, f i = u * i
  · exact Or.inl h
  right
  have hpos : ∃ k < n, 0 < D k := by
    by_contra! hn
    have hz (i : ℕ) (hi : i ≤ n) : D i = 0 := by
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact hDn
      · exact le_antisymm (hn i hi) (hD_nonneg i hi.le)
    apply h
    intro i hi
    cases i with
    | zero => simp [hf₀]
    | succ i =>
      have he := hD_succ i
      rw [hz i (by omega), hz (i + 1) hi] at he
      have hdz : d (i + 1) = 0 := by simpa using he.symm
      exact sub_eq_zero.mp hdz
  let W : ℕ → ℤ := fun i => f i + u * i
  have hW (i : ℕ) (hi : i < n) : u ≤ W (i + 1) - W i := by
    have hh := hmono i (i + 1) (by omega) (by omega)
    change u ≤ f (i + 1) + u * ↑(i + 1) - (f i + u * ↑i)
    rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by simp, mul_add, mul_one]
    linarith only [hh]
  have htel (m : ℕ) :
      (∑ i ∈ range (m + 1), ((u * i)^2 - (f i)^2)) + D m * W m =
        ∑ i ∈ range m, D i * (W (i + 1) - W i) := by
    have hsq (i : ℕ) : (u * i)^2 - (f i)^2 = -d i * W i := by dsimp [d, W]; ring
    induction m with
    | zero => simp [hD₀, hf₀]
    | succ m ih =>
      conv_rhs => rw [sum_range_succ]
      rw [sum_range_succ _ (m + 1), hD_succ, hsq (m + 1)]
      linarith only [ih, show (D m + d (m + 1)) * W (m + 1) =
        D m * W (m + 1) + d (m + 1) * W (m + 1) by ring,
        show D m * (W (m + 1) - W m) = D m * W (m + 1) - D m * W m by ring]
  obtain ⟨k, hk, hkp⟩ := hpos
  have hk₁ : 1 ≤ D k := by omega
  have hterm : u ≤ D k * (W (k + 1) - W k) := by
    have hh := hW k hk
    calc
      u ≤ W (k + 1) - W k := hh
      _ = 1 * (W (k + 1) - W k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk₁ (hu.trans hh)
  have hle := single_le_sum (f := fun i => D i * (W (i + 1) - W i))
    (fun i hi => mul_nonneg (hD_nonneg i (mem_range.1 hi).le) (hu.trans (hW i (mem_range.1 hi))))
    (mem_range.2 hk)
  have he := htel n
  rw [hDn, zero_mul, add_zero, sum_sub_distrib] at he
  linarith only [he, hterm.trans hle]

private def oddGaps (γ : ℕ) : Finset ℕ := (range γ).image (fun i => 2 * i + 1)

private lemma mem_oddGaps {γ k : ℕ} : k ∈ oddGaps γ ↔ k % 2 = 1 ∧ k < 2 * γ := by
  simp only [oddGaps, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hk
    exact ⟨k / 2, by omega, by omega⟩

private lemma oddGaps_card (γ : ℕ) : (oddGaps γ).card = γ := by
  rw [oddGaps, card_image_of_injective _ (fun a b hab => by omega), card_range]

private lemma oddGaps_sum (γ : ℕ) : ∑ k ∈ oddGaps γ, k = γ ^ 2 := by
  rw [oddGaps, sum_image (fun a _ b _ hab => by omega), sum_add_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul, mul_one, Nat.mul_comm 2, sum_range_id_mul_two]
  cases γ <;> simp [pow_succ]; ring

private lemma multiples_mem {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa [nsmul_eq_mul] using S.nsmul_mem ha k

private lemma zero_class_mem {S : AddSubmonoid ℕ} {N γ k : ℕ}
    (h₂ : 2 * N ∈ S) (ho : (2 * γ + 1) * N ∈ S) (hk : k % 2 = 0 ∨ 2 * γ ≤ k) :
    N * k ∈ S := by
  by_cases he : k % 2 = 0
  · have h : N * k = (k / 2) * (2 * N) := by
      calc
        _ = N * (2 * (k / 2)) := by congr 1; omega
        _ = _ := by ring
    rw [h]
    exact multiples_mem h₂ _
  · have h : k = (2 * γ + 1) + 2 * ((k - (2 * γ + 1)) / 2) := by rcases hk with h | h <;> omega
    have heq : N * k = (2 * γ + 1) * N + ((k - (2 * γ + 1)) / 2) * (2 * N) := by
      conv_lhs => rw [h]
      ring
    rw [heq]
    exact S.add_mem ho (multiples_mem h₂ _)

private lemma progression_mem {S : AddSubmonoid ℕ} {N u j k : ℕ}
    (h₂ : 2 * N ∈ S) (hu : u ∈ S) (huN : u + N ∈ S) (hj : 0 < j) : j * u + N * k ∈ S := by
  have he (l : ℕ) : (j - 1) * u + (l * (2 * N)) ∈ S :=
    S.add_mem (multiples_mem hu _) (multiples_mem h₂ _)
  have hj' : j = (j - 1) + 1 := by omega
  by_cases hk : k % 2 = 0
  · have hk' : k = 2 * (k / 2) := by omega
    have heq : j * u + N * k = (j - 1) * u + (k / 2) * (2 * N) + u := by
      conv_lhs => rw [hj', hk']
      ring
    rw [heq]
    exact S.add_mem (he _) hu
  · have hk' : k = 2 * (k / 2) + 1 := by omega
    have heq : j * u + N * k = (j - 1) * u + (k / 2) * (2 * N) + (u + N) := by
      conv_lhs => rw [hj', hk']
      ring
    rw [heq]
    exact S.add_mem (he _) huN

private def generated (N γ u : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({2 * N, (2 * γ + 1) * N, u, u + N} : Set ℕ)

private lemma generated_mem {N γ u x : ℕ} (hN : 1 < N) (hu : 2 * γ ≤ u) :
    x ∈ generated N γ u ↔
    ∃ j < N, ∃ k, (j = 0 → k % 2 = 0 ∨ 2 * γ ≤ k) ∧ x = j * u + N * k := by
  let S := generated N γ u
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, 2, by simp, by simp [Nat.mul_comm]⟩
      · exact ⟨0, by omega, 2 * γ + 1, fun _ => Or.inr (by omega), by simp [Nat.mul_comm]⟩
      · exact ⟨1, hN, 0, by simp, by simp⟩
      · exact ⟨1, hN, 1, by simp, by simp⟩
    | zero => exact ⟨0, by omega, 0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨j, hj, k, hk, rfl⟩ := hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      by_cases hlt : j + a < N
      · refine ⟨j + a, hlt, k + b, ?_, by ring⟩
        intro hz
        specialize hk (by omega)
        specialize hb (by omega)
        omega
      · have he : j + a = j + a - N + N := by omega
        refine ⟨j + a - N, by omega, k + b + u, fun _ => Or.inr (by omega), ?_⟩
        calc
          _ = (j + a) * u + N * (k + b) := by ring
          _ = (j + a - N) * u + N * (k + b + u) := by
            conv_lhs => rw [he]
            ring
  · rintro ⟨j, hj, k, hk, rfl⟩
    have h₂ : 2 * N ∈ S := AddSubmonoid.subset_closure (by simp)
    have ho : (2 * γ + 1) * N ∈ S := AddSubmonoid.subset_closure (by simp)
    have h₁ : u ∈ S := AddSubmonoid.subset_closure (by simp)
    have h₁' : u + N ∈ S := AddSubmonoid.subset_closure (by simp)
    by_cases hz : j = 0
    · simpa only [hz, zero_mul, zero_add] using zero_class_mem h₂ ho (hk hz)
    · exact progression_mem h₂ h₁ h₁' (by omega)

private def residueEquiv {N : ℕ} [NeZero N] [Fact N.Prime] (u : ℕ) (hu : (u : ZMod N) ≠ 0) :
    Fin N ≃ ZMod N where
  toFun j := ((j.val * u : ℕ) : ZMod N)
  invFun r := ⟨(r / (u : ZMod N)).val, ZMod.val_lt _⟩
  left_inv j := by
    apply Fin.ext
    dsimp
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hu, ZMod.val_cast_of_lt j.isLt]
  right_inv r := by
    dsimp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hu]

private lemma residueEquiv_apply {N : ℕ} [NeZero N] [Fact N.Prime] {u : ℕ}
    (hu : (u : ZMod N) ≠ 0) (j : Fin N) : residueEquiv u hu j = ((j.val * u : ℕ) : ZMod N) := rfl

private lemma generated_fiber {N γ u : ℕ} [NeZero N] [Fact N.Prime] (hN : 1 < N)
    (hu : 2 * γ ≤ u) (hcast : (u : ZMod N) ≠ 0) (j : Fin N) (k : ℕ) :
    (N * k + (residueEquiv u hcast j).val ∉ generated N γ u) ↔
      if j.val = 0 then k ∈ oddGaps γ else k < (j.val * u) / N := by
  have hrep := residue_rep (N := N) (j.val * u)
  rw [← residueEquiv_apply hcast j] at hrep
  have he (a : Fin N) (l : ℕ) (h : N * k + (residueEquiv u hcast j).val = a.val * u + N * l) :
      a = j := by
    have hh := congrArg (fun x : ℕ => (x : ZMod N)) h
    rw [cast_residue_rep, Nat.cast_add, Nat.cast_mul N, ZMod.natCast_self, zero_mul, add_zero,
      ← residueEquiv_apply hcast a] at hh
    exact (residueEquiv u hcast).injective hh.symm
  have hiff : (N * k + (residueEquiv u hcast j).val ∈ generated N γ u) ↔
      ∃ l, (j.val = 0 → l % 2 = 0 ∨ 2 * γ ≤ l) ∧ k = (j.val * u) / N + l := by
    rw [generated_mem hN hu]
    constructor
    · rintro ⟨a, ha, l, hl, hh⟩
      have hea := congrArg Fin.val (he ⟨a, ha⟩ l hh)
      change a = j.val at hea
      subst a
      refine ⟨l, hl, ?_⟩
      have heq : j.val * u + N * l = N * ((j.val * u) / N + l) + (residueEquiv u hcast j).val := by
        rw [Nat.mul_add]
        linarith only [hrep]
      rw [heq] at hh
      exact (Nat.mul_left_cancel_iff (NeZero.pos N)).mp (Nat.add_right_cancel hh)
    · rintro ⟨l, hl, rfl⟩
      refine ⟨j.val, j.isLt, l, hl, ?_⟩
      rw [Nat.mul_add]
      linarith only [hrep]
  rw [hiff]
  by_cases hz : j.val = 0
  · rw [if_pos hz, mem_oddGaps]
    have hj : (j.val * u) / N = 0 := by simp [hz]
    simp only [hj, zero_add]
    constructor
    · intro h
      constructor
      · by_contra! hpar
        exact h ⟨k, fun _ => Or.inl (by omega), rfl⟩
      · by_contra! hbig
        exact h ⟨k, fun _ => Or.inr hbig, rfl⟩
    · rintro h ⟨l, hl, rfl⟩
      have hh := hl hz
      omega
  · rw [if_neg hz]
    constructor
    · intro h
      by_contra! hle
      exact h ⟨k - (j.val * u) / N, fun he => (hz he).elim, by omega⟩
    · rintro hk ⟨l, _, hl⟩
      omega

private lemma generated_hyperelliptic {N γ u : ℕ} (hN : 1 < N) (hu : 2 * γ * N < u) :
    hyperelliptic (generated N γ u) N γ := by
  classical
  have hbig : 2 * γ ≤ u := (Nat.le_mul_of_pos_right _ (by omega : 0 < N)).trans hu.le
  let A := (Icc 1 (2 * γ * N)).filter (· ∈ generated N γ u)
  let F : ℕ → ℕ := fun i => N * (2 * (i + 1))
  have hform {x : ℕ} (hx : x ∈ A) : ∃ k, x = N * k ∧ 1 ≤ k ∧ k ≤ 2 * γ ∧ k % 2 = 0 := by
    obtain ⟨hi, hm⟩ := mem_filter.1 hx
    obtain ⟨hi₀, hi₁⟩ := mem_Icc.1 hi
    obtain ⟨j, _, k, hk, rfl⟩ := (generated_mem hN hbig).1 hm
    have hj : j = 0 := by
      by_contra! h
      have hj' : u ≤ j * u := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
      omega
    subst j
    simp only [zero_mul, zero_add] at hi₀ hi₁ ⊢
    have hk₀ : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hi₀
    rw [Nat.mul_comm (2 * γ) N] at hi₁
    have hk₁ : k ≤ 2 * γ := Nat.le_of_mul_le_mul_left hi₁ (by omega)
    refine ⟨k, rfl, hk₀, hk₁, ?_⟩
    have := hk rfl
    omega
  have hA : A = (range γ).image F := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, rfl, hk₀, hk₁, hk₂⟩ := hform hx
      exact mem_image.2 ⟨k / 2 - 1, mem_range.2 (by omega), by dsimp [F]; congr 1; omega⟩
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have hi' := mem_range.1 hi
      have hp := Nat.mul_pos (by omega : 0 < N) (by omega : 0 < 2 * (i + 1))
      have hq := Nat.mul_le_mul_left N (by omega : 2 * (i + 1) ≤ 2 * γ)
      refine mem_filter.2 ⟨mem_Icc.2 ⟨by dsimp [F]; omega, ?_⟩, ?_⟩
      · simpa [F, Nat.mul_comm N] using hq
      · exact (generated_mem hN hbig).2 ⟨0, by omega, 2 * (i + 1), fun _ => Or.inl (by omega), by simp [F]⟩
  have hF : Function.Injective F := fun _ _ hab => by
    have := (Nat.mul_left_cancel_iff (by omega : 0 < N)).mp hab
    omega
  refine ⟨?_, fun x hx => ?_, ?_, AddSubmonoid.subset_closure (by simp)⟩
  · change A.card = γ
    rw [hA, card_image_of_injective _ hF, card_range]
  · obtain ⟨k, hk, _⟩ := hform hx
    exact ⟨k, hk⟩
  · exact (generated_mem hN hbig).2
      ⟨0, by omega, 2 * γ, fun _ => Or.inr le_rfl, by simp [Nat.mul_comm N]⟩

/-- Reassemble finite lists of quotient indices in each residue class. -/
private lemma assemble_gaps {S : AddSubmonoid ℕ} {N : ℕ} [NeZero N] (B : ZMod N → Finset ℕ)
    (hB : ∀ r k, k ∈ B r ↔ N * k + r.val ∉ S) :
    ∃ G : Finset ℕ, (∀ x, x ∈ G ↔ x ∉ S) ∧ ∀ r, fiber G r = B r := by
  classical
  let G := (univ.sigma B).image (fun a => N * a.2 + a.1.val)
  have hG (x : ℕ) : x ∈ G ↔ x ∉ S := by
    constructor
    · intro hx
      obtain ⟨⟨r,k⟩, ha, rfl⟩ := mem_image.1 hx
      exact (hB r k).1 (mem_sigma.1 ha).2
    · intro hx
      refine mem_image.2 ⟨⟨(x : ZMod N), x / N⟩, mem_sigma.2 ⟨mem_univ _, ?_⟩, residue_rep x⟩
      exact (hB _ _).2 (by simpa only [residue_rep] using hx)
  exact ⟨G, hG, fun r => ext fun k => mem_fiber.trans ((hG _).trans (hB r k).symm)⟩

private lemma generated_gaps {N γ u : ℕ} [NeZero N] [Fact N.Prime] (hN : 1 < N)
    (hu : 2 * γ ≤ u) (hcast : (u : ZMod N) ≠ 0) :
    ∃ G : Finset ℕ, (∀ x, x ∈ G ↔ x ∉ generated N γ u) ∧ fiber G (0 : ZMod N) = oddGaps γ ∧
      (∀ j : Fin N, height G (residueEquiv u hcast j) = j.val * u) ∧
      ∀ r : ZMod N, r ≠ 0 → fiber G r = range (nonzeroCount G r) := by
  classical
  let e := residueEquiv u hcast
  let B (r : ZMod N) : Finset ℕ :=
    let j := e.symm r
    if j.val = 0 then oddGaps γ else range ((j.val * u) / N)
  have hB (r : ZMod N) (k : ℕ) : k ∈ B r ↔ N * k + r.val ∉ generated N γ u := by
    have h := generated_fiber (γ := γ) hN hu hcast (e.symm r) k
    change (N * k + (e (e.symm r)).val ∉ _) ↔ _ at h
    rw [e.apply_symm_apply] at h
    rw [h]
    dsimp only [B]
    split <;> simp
  obtain ⟨G, hG, hfib⟩ := assemble_gaps B hB
  let z : Fin N := ⟨0, NeZero.pos N⟩
  have hz : e z = 0 := by simp [e, residueEquiv_apply, z]
  have hz' : e.symm 0 = z := by rw [← hz, e.symm_apply_apply]
  have hBnonzero (r : ZMod N) (hr : r ≠ 0) : (e.symm r).val ≠ 0 := by
    intro h
    have he : e.symm r = z := Fin.ext h
    apply hr
    rw [← e.apply_symm_apply r, he, hz]
  have hnonzero (r : ZMod N) (hr : r ≠ 0) :
      fiber G r = range (((e.symm r).val * u) / N) := by
    rw [hfib]
    exact if_neg (hBnonzero r hr)
  refine ⟨G, hG, by rw [hfib]; simp [B, hz', z], ?_, ?_⟩
  · intro j
    by_cases hj : e j = 0
    · have hje : j = z := e.injective (hj.trans hz.symm)
      change height G (e j) = _
      rw [hje, hz, height_zero]
      simp [z]
    · change height G (e j) = _
      rw [height, nonzeroCount, if_neg hj, hnonzero _ hj, card_range, e.symm_apply_apply]
      exact residue_rep (N := N) (j.val * u)
  · intro r hr
    rw [nonzeroCount, if_neg hr, hnonzero r hr, card_range]

private lemma sum_height {N : ℕ} [NeZero N] (G : Finset ℕ) :
    ∑ r : ZMod N, height G r = (N * ∑ r : ZMod N, nonzeroCount G r) + ∑ r : ZMod N, r.val := by
  simp only [height, sum_add_distrib, mul_sum]

private lemma sum_residue_vals (N : ℕ) [NeZero N] :
    ∑ r : ZMod N, r.val = ∑ j ∈ range N, j := by
  have h := (ZMod.finEquiv N).toEquiv.sum_comp (ZMod.val : ZMod N → ℕ)
  rw [sum_range]
  rw [← h]
  apply sum_congr rfl
  intro j _
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private lemma generated_count {N u t g γ : ℕ} [NeZero N] [Fact N.Prime] (hγ : γ ≤ g)
    (hu : u = t + 1) (ht : t * (N - 1) = 2 * (g - γ)) (hcast : (u : ZMod N) ≠ 0)
    {G : Finset ℕ} (hzero : fiber G (0 : ZMod N) = oddGaps γ)
    (hheight : ∀ j : Fin N, height G (residueEquiv u hcast j) = j.val * u) : G.card = g := by
  let C := ∑ r : ZMod N, nonzeroCount G r
  let T := ∑ j ∈ range N, j
  have hT : T * 2 = N * (N - 1) := sum_range_id_mul_two N
  have hCard := sum_counts (N := N) G
  rw [hzero, oddGaps_card] at hCard
  change C + γ = G.card at hCard
  have hsum : ∑ r : ZMod N, height G r = u * T := by
    rw [← (residueEquiv u hcast).sum_comp (height G)]
    simp only [hheight, Nat.mul_comm _ u, ← mul_sum]
    rw [← sum_range (fun j : ℕ => j)]
  have he := sum_height (N := N) G
  rw [sum_residue_vals, hsum] at he
  change u * T = N * C + T at he
  rw [hu, Nat.add_mul, one_mul] at he
  have h' : N * (2 * C) = N * (2 * (g - γ)) := calc
    _ = (N * C) * 2 := by ring
    _ = (t * T) * 2 := by rw [show N * C = t * T by omega]
    _ = t * (T * 2) := by ring
    _ = N * (t * (N - 1)) := by rw [hT]; ring
    _ = _ := by rw [ht]
  have h'' := (Nat.mul_left_cancel_iff (NeZero.pos N)).mp h'
  omega

private def idealSum {N : ℕ} [NeZero N] (G : Finset ℕ) : ℕ :=
  ∑ r : ZMod N, ∑ k ∈ range (nonzeroCount G r), (N * k + r.val)

private def squareSum {N : ℕ} [NeZero N] (G : Finset ℕ) : ℕ :=
  ∑ r : ZMod N, (height G r)^2

private lemma twice_sum_add (k : ℕ) : (∑ i ∈ range k, i) * 2 + k = k ^ 2 := by
  rw [sum_range_id_mul_two]
  cases k <;> simp [pow_succ]; ring

private lemma ideal_identity {N : ℕ} [NeZero N] (G : Finset ℕ) :
    2 * N * idealSum (N := N) G + (∑ r : ZMod N, r.val^2) +
      N * N * (∑ r : ZMod N, nonzeroCount G r) = squareSum (N := N) G := by
  simp only [idealSum, squareSum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  let k := nonzeroCount G r
  let P := ∑ i ∈ range k, i
  have hsum : (∑ i ∈ range k, (N * i + r.val)) = N * P + k * r.val := by
    simp [P, sum_add_distrib, mul_sum]
  rw [← mul_sum]
  change 2 * N * (∑ i ∈ range k, (N * i + r.val)) + r.val^2 + N*N*k = (N*k+r.val)^2
  rw [hsum]
  calc
    _ = N*N*(P*2+k) + 2*N*k*r.val + r.val^2 := by ring
    _ = _ := by rw [twice_sum_add]; ring

/-- The gap indices beyond the first member lie in an interval of bounded length.
Consequently their sum exceeds the sum of an initial interval of the same size
by at most the square of that length. -/
private lemma sum_bounded_gaps {B : Finset ℕ} {m c : ℕ}
    (hm : range m ⊆ B) (hc : B ⊆ range (m+c)) :
    ∑ i ∈ B, i ≤ (∑ i ∈ range B.card, i) + c^2 := by
  have hmk : m ≤ B.card := by simpa using card_le_card hm
  have hk : B.card ≤ m+c := by simpa using card_le_card hc
  have hmc : B.card - m ≤ c := by omega
  have hR : range m ⊆ range B.card := range_mono hmk
  have h₁ := sum_le_card_nsmul (B \ range m) id (m+c) fun x hx =>
    Nat.le_of_lt (mem_range.1 (hc (mem_sdiff.1 hx).1))
  have h₂ := card_nsmul_le_sum (range B.card \ range m) id m fun x hx =>
    Nat.le_of_not_gt (fun h => (mem_sdiff.1 hx).2 (mem_range.2 h))
  have h₃ := sum_sdiff (f := id) hm
  have h₄ := sum_sdiff (f := id) hR
  simp only [id_eq, nsmul_eq_mul, Nat.cast_id, card_sdiff_of_subset hm, card_sdiff_of_subset hR,
    card_range, Nat.mul_add] at h₁ h₂ h₃ h₄
  have h₅ := Nat.mul_le_mul_right c hmc
  rw [pow_two]
  omega

private def gapError (N γ : ℕ) : ℕ := N * N * (2 * γ)^2

private lemma sum_gaps_upper {N γ : ℕ} [NeZero N] {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) (hzero : (fiber G (0 : ZMod N)).card = γ)
    (htail : ∀ k ≥ 2 * γ, k ∈ scaled S N) :
    ∑ x ∈ G, x ≤ idealSum (N := N) G + N * γ^2 + gapError N γ := by
  have hzeroG (k : ℕ) : k ∈ fiber G (0 : ZMod N) ↔ k ∉ scaled S N := by
    simp only [mem_fiber, ZMod.val_zero, add_zero, hG, scaled_mem]
  have hzeroSum := (gap_sum_le hzeroG).1
  rw [hzero] at hzeroSum
  rw [← sum_fibers (N := N) G (fun x : ℕ => x)]
  have hb (r : ZMod N) : (∑ k ∈ fiber G r, (N*k+r.val)) ≤
      (∑ k ∈ range (nonzeroCount G r), (N*k+r.val)) +
        (if r = 0 then N*γ^2 else 0) + N*(2*γ)^2 := by
    by_cases hr : r = 0
    · subst r
      simp [nonzeroCount]
      rw [← mul_sum]
      exact (Nat.mul_le_mul_left N hzeroSum).trans (Nat.le_add_right _ _)
    · simp only [if_neg hr, add_zero, nonzeroCount, sum_add_distrib,
        sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      rw [← mul_sum, ← mul_sum]
      obtain ⟨m, hm, hms, _⟩ := exists_first_member hG r
      have htail' : fiber G r ⊆ range (m + 2*γ) := by
        intro k hk
        apply mem_range.2
        by_contra! hbad
        have hs := S.add_mem hms (htail (k-m) (by omega))
        have he : (N*m+r.val) + N*(k-m) = N*k+r.val := calc
          _ = N * (m + (k-m)) + r.val := by rw [Nat.mul_add]; ring
          _ = _ := by rw [show m + (k-m) = k by omega]
        exact (hG _).1 (mem_fiber.1 hk) (he ▸ hs)
      have h := Nat.mul_le_mul_left N (sum_bounded_gaps (range_subset.2 hm) htail')
      rw [Nat.mul_add] at h
      omega
  have he := sum_le_sum (s := (univ : Finset (ZMod N))) (fun r _ => hb r)
  simpa [idealSum, gapError, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_assoc] using he

private lemma sum_gaps_exact {N : ℕ} [NeZero N] (G : Finset ℕ)
    (hnonzero : ∀ r : ZMod N, r ≠ 0 → fiber G r = range (nonzeroCount G r)) :
    ∑ x ∈ G, x = idealSum (N := N) G + N * ∑ k ∈ fiber G (0 : ZMod N), k := by
  rw [← sum_fibers (N := N) G (fun x : ℕ => x)]
  unfold idealSum
  calc
    _ = ∑ r : ZMod N, ((∑ k ∈ range (nonzeroCount G r), (N*k+r.val)) +
          if r = 0 then N * ∑ k ∈ fiber G r, k else 0) := by
      apply sum_congr rfl
      intro r _
      by_cases hr : r = 0
      · subst r
        simp [nonzeroCount]
        rw [mul_sum]
      · rw [hnonzero r hr, if_neg hr, add_zero]
    _ = _ := by simp [sum_add_distrib]

/-- In the equality case the smallest positive height is `u`. Translating its
class by its first member forces that member to equal `u`, since the class of
`2u` has height `2u`. The full progression from `u` then generates every
nonzero class of the candidate. -/
private lemma matching_fibers {N γ u : ℕ} [NeZero N] [Fact N.Prime] (hN : 3 ≤ N)
    (hbig : 2 * γ ≤ u) (hcast : (u : ZMod N) ≠ 0) {S : AddSubmonoid ℕ} {G C : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) (hC : ∀ x, x ∈ C ↔ x ∉ generated N γ u)
    (hheight : ∀ j : Fin N, height G (residueEquiv u hcast j) = j.val * u)
    (hheightC : ∀ j : Fin N, height C (residueEquiv u hcast j) = j.val * u) :
    ∀ r : ZMod N, r ≠ 0 → fiber G r = fiber C r := by
  let a : ZMod N := (u : ZMod N)
  let e := residueEquiv u hcast
  have h₁ : e ⟨1, by omega⟩ = a := by simp [e, residueEquiv_apply, a]
  have h₂ : e ⟨2, by omega⟩ = a + a := by simp [e, residueEquiv_apply, two_mul, a]
  have h₂zero : a + a ≠ 0 := by
    intro h
    let z : Fin N := ⟨0, by omega⟩
    have hz : e z = 0 := by simp [e, residueEquiv_apply, z]
    have he := e.injective (h₂.trans (h.trans hz.symm))
    have hfalse : (2 : ℕ) = 0 := congrArg Fin.val he
    omega
  have hh₁ := hheight ⟨1, by omega⟩
  change height G (e ⟨1, by omega⟩) = 1 * u at hh₁
  rw [h₁, one_mul] at hh₁
  have hh₂ := hheight ⟨2, by omega⟩
  change height G (e ⟨2, by omega⟩) = 2 * u at hh₂
  rw [h₂] at hh₂
  obtain ⟨m, hm, hms, hmc⟩ := exists_first_member hG a
  have ht := height_translate hG hms hcast h₂zero
  rw [hh₁, hh₂] at ht
  have hcount_eq : N * (fiber G a).card + a.val = u := by
    have ha : a ≠ 0 := hcast
    simpa only [height, nonzeroCount, if_neg ha] using hh₁
  have hmc' := Nat.mul_le_mul_left N hmc
  have hm_eq : N * m + a.val = u := by omega
  have hm_card : m = (fiber G a).card := (Nat.mul_left_cancel_iff (NeZero.pos N)).mp (by omega)
  have hinit : range m = fiber G a :=
    eq_of_subset_of_card_le (range_subset.2 hm) (by rw [card_range, hm_card])
  have hprog (k : ℕ) : u + N * k ∈ S := by
    by_contra hk
    have he : N * (m + k) + a.val = u + N * k := by rw [Nat.mul_add]; omega
    have hf : m + k ∈ fiber G a := mem_fiber.2 ((hG _).2 (he.symm ▸ hk))
    rw [← hinit, mem_range] at hf
    omega
  have huS : u ∈ S := by simpa using hprog 0
  intro r hr
  have hb : fiber G r ⊆ fiber C r := by
    intro k hk
    apply mem_fiber.2
    apply (hC _).2
    intro hc
    obtain ⟨j, hj, l, _, he⟩ := (generated_mem (by omega) hbig).1 hc
    have hj0 : 0 < j := by
      by_contra! h
      have hj' : j = 0 := by omega
      have hh := congrArg (fun x : ℕ => (x : ZMod N)) he
      exact hr (by simpa [cast_residue_rep, hj'] using hh)
    have hs : j * u + N * l ∈ S := by
      have hq : j * u + N * l = (j - 1) * u + (u + N * l) := by
        have hp : j = j - 1 + 1 := by omega
        conv_lhs => rw [hp]
        ring
      rw [hq]
      exact S.add_mem (multiples_mem huS _) (hprog _)
    exact (hG _).1 (mem_fiber.1 hk) (he.symm ▸ hs)
  have he : height G r = height C r := by
    rw [← e.apply_symm_apply r]
    exact (hheight _).trans (hheightC _).symm
  have hc : (fiber G r).card = (fiber C r).card := by
    simp only [height, nonzeroCount, if_neg hr] at he
    exact (Nat.mul_left_cancel_iff (NeZero.pos N)).mp (Nat.add_right_cancel he)
  exact eq_of_subset_of_card_le hb hc.ge

private lemma strict_of_matching {N γ u : ℕ} [NeZero N] {S : AddSubmonoid ℕ} {G C : Finset ℕ}
    (hG : ∀ x, x ∈ G ↔ x ∉ S) (hC : ∀ x, x ∈ C ↔ x ∉ generated N γ u)
    (hne : S ≠ generated N γ u) (hγ : (fiber G (0 : ZMod N)).card = γ)
    (hzC : fiber C (0 : ZMod N) = oddGaps γ)
    (hfull : ∀ r : ZMod N, r ≠ 0 → fiber C r = range (nonzeroCount C r))
    (he : ∀ r : ZMod N, r ≠ 0 → fiber G r = fiber C r) :
    ∑ x ∈ G, x < ∑ x ∈ C, x := by
  have hcz (r : ZMod N) : nonzeroCount G r = nonzeroCount C r := by
    by_cases hr : r = 0
    · simp [nonzeroCount, hr]
    · simp [nonzeroCount, hr, he r hr]
  have hI : idealSum (N := N) G = idealSum (N := N) C := by simp [idealSum, hcz]
  have hsG := sum_gaps_exact G (fun r hr => (he r hr).trans (by rw [hcz, hfull r hr]))
  have hsC := sum_gaps_exact C hfull
  have hs (k : ℕ) : k ∈ fiber G (0 : ZMod N) ↔ k ∉ scaled S N := by
    simp only [mem_fiber, ZMod.val_zero, add_zero, hG, scaled_mem]
  obtain ⟨hupper, huniq⟩ := gap_sum_le hs
  rw [hγ] at hupper huniq
  have hstrict : ∑ k ∈ fiber G (0 : ZMod N), k < γ^2 := by
    refine lt_of_le_of_ne hupper fun h => ?_
    have hzero : fiber G (0 : ZMod N) = fiber C (0 : ZMod N) := by
      rw [hzC]
      exact ext fun k => (huniq h k).trans (by simp only [oddGaps, mem_image, mem_range])
    have hfib (r : ZMod N) : fiber G r = fiber C r := by
      by_cases hr : r = 0
      · simpa only [hr] using hzero
      · exact he r hr
    apply hne
    ext x
    have hmem (T : Finset ℕ) : x / N ∈ fiber T (x : ZMod N) ↔ x ∈ T := by
      rw [mem_fiber, residue_rep]
    have hEq : x ∈ G ↔ x ∈ C := by rw [← hmem G, ← hmem C, hfib]
    simpa only [hG x, hC x, not_not] using not_congr hEq
  rw [hsG, hsC, hI, hzC, oddGaps_sum]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hstrict (NeZero.pos N)) _

end OMA.ArXiv200108315

open OMA.ArXiv200108315 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_08315.main := by
  classical
  intro N γ hp hN
  let : NeZero N := ⟨by omega⟩
  let : Fact N.Prime := ⟨hp⟩
  let B := 2 * γ * N + 2 * N * gapError N γ + 1
  refine ⟨γ + (N - 1) * B, Nat.le_add_right _ _, ?_⟩
  intro g hg hdiv hmod
  have hγ : γ ≤ g := by omega
  let t := 2 * (g - γ) / (N - 1)
  let u := t + 1
  have htbig : B ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < N - 1)).2 (by
    rw [Nat.mul_comm B]
    omega)
  have hubig : 2 * γ * N < u := by dsimp [B, u] at htbig ⊢; omega
  have huerr : 2 * N * gapError N γ < u := by dsimp [B, u] at htbig ⊢; omega
  have huγ : 2 * γ ≤ u := (Nat.le_mul_of_pos_right _ (by omega : 0 < N)).trans hubig.le
  have hNtwo : 2 * ((N - 1) / 2) = N - 1 := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hd : N - 1 ∣ 2 * (g - γ) := by
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k, ?_⟩
    calc
      2 * (g - γ) = 2 * (((N - 1) / 2) * k) := congrArg (2 * ·) hk
      _ = (2 * ((N - 1) / 2)) * k := by ring
      _ = _ := congrArg (· * k) hNtwo
  have htprod : t * (N - 1) = 2 * (g - γ) := Nat.div_mul_cancel hd
  have hcast : (u : ZMod N) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero] at he
    change t % N ≠ N - 1 at hmod
    have hm : t % N + 1 < N := by have := Nat.mod_lt t (by omega : 0 < N); omega
    change (t + 1) % N = 0 at he
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hm] at he
    omega
  have hCand : candidate N γ g = generated N γ u := rfl
  rw [hCand]
  obtain ⟨C, hC, hzeroC, hheightC, hfullC⟩ := generated_gaps (by omega) huγ hcast
  have hCcard := generated_count hγ (rfl : u = t + 1) htprod hcast hzeroC hheightC
  have hCgenus : hasGenus (generated N γ u) g := hCcard ▸ hasGenus_of_finset hC
  refine ⟨hCgenus, generated_hyperelliptic (by omega) hubig, ?_⟩
  intro S hS hHyp hne
  let G := (Icc 1 (2 * g)).filter (· ∉ S)
  obtain ⟨hGcard, hG⟩ := gap_finset S hS
  change G.card = g at hGcard
  change ∀ x, x ∈ G ↔ x ∉ S at hG
  obtain ⟨G₀, hG₀card, hG₀, htail⟩ := scaled_genus (by omega : 0 < N) hHyp
  have hzG : fiber G (0 : ZMod N) = G₀ := by
    ext k
    simp only [mem_fiber, ZMod.val_zero, add_zero, hG, hG₀, scaled_mem]
  have hzeroG : (fiber G (0 : ZMod N)).card = γ := hzG ▸ hG₀card
  have hcountG : (∑ r : ZMod N, nonzeroCount G r) = g - γ := by
    have h := sum_counts (N := N) G
    omega
  have hcountC : (∑ r : ZMod N, nonzeroCount C r) = g - γ := by
    have h := sum_counts (N := N) C
    rw [hzeroC, oddGaps_card] at h
    omega
  obtain ⟨e, f, hf, hf₀, hfmono, hfadd⟩ := sorted_heights hp (height_add_le (N := N) hG)
  have hsumCandidate (p : ℤ → ℤ) :
      ∑ r : ZMod N, p (height C r) = ∑ i ∈ range N, p ((u : ℤ) * i) := by
    rw [sum_range, ← (residueEquiv u hcast).sum_comp (fun r => p (height C r))]
    apply sum_congr rfl
    intro i _
    rw [hheightC i, Nat.cast_mul, mul_comm]
  have hsumHeights : (∑ r : ZMod N, height G r) = ∑ r : ZMod N, height C r := by
    rw [sum_height, sum_height, hcountG, hcountC]
  have hsum : ∑ i ∈ range N, f i = ∑ i ∈ range N, (u : ℤ) * i := calc
    _ = ∑ r : ZMod N, (height G r : ℤ) := sum_sorted hf (fun z : ℤ => z)
    _ = ∑ r : ZMod N, (height C r : ℤ) := by exact_mod_cast hsumHeights
    _ = _ := hsumCandidate (fun z : ℤ => z)
  have hN' : N - 1 + 1 = N := by omega
  have hsq := square_loss (n := N - 1) (u := (u : ℤ)) (by positivity) hf₀
    (fun i j hij hj => hfmono i j hij (by omega))
    (fun i j hij => hfadd i j (by omega)) (by simpa only [hN'] using hsum)
  rw [hN'] at hsq
  have hstrict : ∑ x ∈ G, x < ∑ x ∈ C, x := by
    rcases hsq with hEq | hLoss
    · have hheightG (i : Fin N) : height G (e i) = i.val * u := by
        have heq := (hf i).symm.trans (hEq i (by have := i.isLt; omega))
        exact_mod_cast (show (height G (e i) : ℤ) = ((i.val * u : ℕ) : ℤ) by
          rw [heq, Nat.cast_mul, mul_comm])
      have he (i : Fin N) : e i = residueEquiv u hcast i := by
        rw [residueEquiv_apply, ← hheightG i, height_cast]
      have hheightG' (i : Fin N) : height G (residueEquiv u hcast i) = i.val * u := by
        rw [← he i, hheightG]
      exact strict_of_matching hG hC hne hzeroG hzeroC hfullC
        (matching_fibers hN huγ hcast hG hC hheightG' hheightC)
    · rw [sum_sorted hf (fun z => z^2), ← hsumCandidate (fun z => z^2)] at hLoss
      have hl : squareSum (N := N) G + u ≤ squareSum (N := N) C := by
        rw [← Int.ofNat_le]
        simpa only [squareSum, Nat.cast_add, Nat.cast_sum, Nat.cast_pow] using hLoss
      have hIG := ideal_identity (N := N) G
      have hIC := ideal_identity (N := N) C
      rw [hcountG] at hIG
      rw [hcountC] at hIC
      have hi : 2*N*(idealSum (N := N) G + gapError N γ) < 2*N*idealSum (N := N) C := by
        rw [Nat.mul_add]
        omega
      have hi' := (Nat.mul_lt_mul_left (by positivity : 0 < 2*N)).1 hi
      have hb := sum_gaps_upper hG hzeroG htail
      have hc := sum_gaps_exact C hfullC
      rw [hzeroC, oddGaps_sum] at hc
      omega
  have hWeq : (Icc 1 (2 * g)).filter (· ∉ generated N γ u) = C := by
    have hCG := (gap_finset (generated N γ u) hCgenus).2
    exact ext fun x => (hCG x).trans (hC x).symm
  have hbound := gap_sum_lower hG
  rw [hGcard] at hbound
  unfold weight
  rw [hWeq]
  exact Nat.sub_lt_sub_right hbound hstrict
