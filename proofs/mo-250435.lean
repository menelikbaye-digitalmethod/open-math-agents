import OMAStatements.S_mo_250435

namespace OMA.Mo250435Proof

open Subgroup

variable {G : Type*} [Group G]

private def eval {α : Type} (a : α → G) (w : List α) : G :=
  (w.map a).prod

private theorem eval_append {α : Type} (a : α → G) (u w : List α) :
    eval a (u ++ w) = eval a u * eval a w := by
  simp [eval]

private theorem eval_flatMap {α β : Type} (a : α → G) (b : β → List α) (w : List β) :
    eval a (w.flatMap b) = eval (fun i => eval a (b i)) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons, eval_append, ih]
    rfl

private theorem eval_hom {α : Type} {G' : Type*} [Group G']
    (f : G →* G') (a : α → G) (w : List α) :
    eval (fun i => f (a i)) w = f (eval a w) := by
  induction w with
  | nil => exact f.map_one.symm
  | cons i w ih =>
    change f (a i) * eval (fun j => f (a j)) w = f (a i * eval a w)
    rw [ih, map_mul]

/-- A finitely generated subgroup has a finite alphabet whose words cover it. -/
private theorem words_cover {N : Subgroup G} (hN : N.FG) :
    ∃ (l : ℕ) (b : Fin l → G), (∀ i, b i ∈ N) ∧ ∀ g ∈ N, ∃ w, eval b w = g := by
  classical
  obtain ⟨s, hs⟩ := (fg_iff_submonoid_fg N).mp hN
  let b : Fin s.card → G := fun i => (s.equivFin.symm i : G)
  have hr : Set.range b = (s : Set G) := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).property
    · intro hg
      exact ⟨s.equivFin ⟨g, hg⟩, by simp [b]⟩
  let W : Submonoid G :=
    { carrier := Set.range (eval b)
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x ++ y, eval_append b x y⟩ }
  have hle : N.toSubmonoid ≤ W := by
    rw [← hs, ← hr]
    exact Submonoid.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨[i], by simp [eval]⟩)
  refine ⟨s.card, b, fun i => ?_, fun g hg => hle hg⟩
  have h := (Submonoid.subset_closure (s.equivFin.symm i).property :
    b i ∈ Submonoid.closure (s : Set G))
  rw [hs] at h
  exact h

private def wordPow {α : Type} (w : List α) : ℕ → List α
  | 0 => []
  | n + 1 => wordPow w n ++ w

private theorem eval_wordPow {α : Type} (a : α → G) (w : List α) (n : ℕ) :
    eval a (wordPow w n) = eval a w ^ n := by
  induction n with
  | zero => simp [wordPow, eval]
  | succ n ih => rw [wordPow, eval_append, ih, pow_succ]

private theorem primrec_wordPow {α : Type} [Primcodable α] : Primrec₂ (@wordPow α) := by
  apply (Primrec.nat_rec' Primrec.snd (Primrec.const [])
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂).of_eq
  rintro ⟨w, n⟩
  induction n with
  | zero => rfl
  | succ n ih => change _ ++ w = _; rw [ih, wordPow]

private def WordProblem (N : Subgroup G) : Prop :=
  ∀ (α : Type) [Primcodable α] [Finite α] (a : α → G), (∀ i, a i ∈ N) →
    ∃ f : List α → Bool, Primrec f ∧ ∀ w, f w = true ↔ eval a w = 1

private def TorsionBound (N : Subgroup G) : Prop :=
  ∃ E : ℕ, 0 < E ∧ ∀ g ∈ N, IsOfFinOrder g → g ^ E = 1

private def Good (N : Subgroup G) : Prop :=
  N.FG ∧ WordProblem N ∧ TorsionBound N

/-- Store the subgroup word and the positive and negative contributions to the quotient exponent.
Reading a letter on the left conjugates the subgroup word by that fixed letter and appends its
subgroup offset. The conjugation table has finite domain. -/
private def collect {α : Type} {l : ℕ} (conjWords : α → Fin l → List (Fin l))
    (offset : α → List (Fin l)) (positive negative : α → ℕ) (w : List α) :
    List (Fin l) × ℕ × ℕ :=
  w.foldr (fun i s => (s.1.flatMap (conjWords i) ++ offset i,
    positive i + s.2.1, negative i + s.2.2)) ([], 0, 0)

private theorem primrec_collect {α : Type} [Primcodable α] [Finite α] {l : ℕ}
    (c : α → Fin l → List (Fin l)) (b : α → List (Fin l)) (p n : α → ℕ) :
    Primrec (collect c b p n) := by
  unfold collect
  refine Primrec.list_foldr (h := fun _ state =>
    (state.2.1.flatMap (c state.1) ++ b state.1,
      p state.1 + state.2.2.1, n state.1 + state.2.2.2))
    Primrec.id (Primrec.const ([], 0, 0)) ?_
  change Primrec (fun x : List α × (α × (List (Fin l) × ℕ × ℕ)) =>
    (x.2.2.1.flatMap (c x.2.1) ++ b x.2.1,
      p x.2.1 + x.2.2.2.1, n x.2.1 + x.2.2.2.2))
  have fstAlpha : Primrec (fun x : List α × (α × (List (Fin l) × ℕ × ℕ)) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have state : Primrec (fun x : List α × (α × (List (Fin l) × ℕ × ℕ)) => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have conjStep : Primrec₂ c := (Primrec.dom_finite (fun x : α × Fin l => c x.1 x.2)).to₂
  have hflat : Primrec (fun x : List α × (α × (List (Fin l) × ℕ × ℕ)) =>
      x.2.2.1.flatMap (c x.2.1)) :=
    Primrec.list_flatMap (Primrec.fst.comp state) (conjStep.comp
      (fstAlpha.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.list_append.comp hflat ((Primrec.dom_finite b).comp fstAlpha)).pair
    ((Primrec.nat_add.comp ((Primrec.dom_finite p).comp fstAlpha)
      (Primrec.fst.comp (Primrec.snd.comp state))).pair
        (Primrec.nat_add.comp ((Primrec.dom_finite n).comp fstAlpha)
          (Primrec.snd.comp (Primrec.snd.comp state))))

private theorem collect_correct {α : Type} {l : ℕ} (a : α → G) (b : Fin l → G)
    (x : G) (c : α → Fin l → List (Fin l)) (v : α → List (Fin l)) (p n : α → ℕ)
    (hc : ∀ i j, eval b (c i j) = MulAut.conj (a i) (b j))
    (hv : ∀ i, eval b (v i) * x ^ ((p i : ℤ) - n i) = a i)
    (w : List α) :
    let s := collect c v p n w
    eval a w = eval b s.1 * x ^ ((s.2.1 : ℤ) - s.2.2) := by
  induction w with
  | nil => simp [eval, collect]
  | cons i w ih =>
    let s := collect c v p n w
    change a i * eval a w =
      eval b (s.1.flatMap (c i) ++ v i) *
        x ^ (((p i + s.2.1 : ℕ) : ℤ) - ((n i + s.2.2 : ℕ) : ℤ))
    have hconj : eval b (s.1.flatMap (c i)) = MulAut.conj (a i) (eval b s.1) := by
      rw [eval_flatMap]
      simpa only [hc, MulEquiv.coe_toMonoidHom] using eval_hom (MulAut.conj (a i)).toMonoidHom b s.1
    rw [ih, eval_append, hconj]
    rw [show (((p i + s.2.1 : ℕ) : ℤ) - ((n i + s.2.2 : ℕ) : ℤ)) =
        ((p i : ℤ) - n i) + ((s.2.1 : ℤ) - s.2.2) by push_cast; ring,
      zpow_add, mul_assoc, ← mul_assoc (eval b (v i)), hv]
    simp [MulAut.conj_apply, mul_assoc, s]

private theorem zpow_diff_nat_mod {x : G} {p n : ℕ} :
    x ^ ((p : ℤ) - n) = 1 ↔ p % orderOf x = n % orderOf x := by
  rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one, pow_inj_mod]

private theorem cast_diff_of_mod_eq {p n d : ℕ} (h : p % d = n % d) :
    (p : ℤ) - n = (d : ℤ) * (((p / d : ℕ) : ℤ) - ((n / d : ℕ) : ℤ)) := by
  have hp := congrArg (fun t : ℕ => (t : ℤ)) (Nat.mod_add_div p d)
  have hn := congrArg (fun t : ℕ => (t : ℤ)) (Nat.mod_add_div n d)
  simp only [Int.natCast_add, Int.natCast_mul] at hp hn
  have hr := congrArg (fun t : ℕ => (t : ℤ)) h
  rw [mul_sub]
  omega

private theorem eval_mem {N : Subgroup G} {α : Type} {a : α → G}
    (ha : ∀ i, a i ∈ N) (w : List α) : eval a w ∈ N := by
  induction w with
  | nil => exact N.one_mem
  | cons i w ih => exact N.mul_mem (ha i) ih

private theorem quotient_eq_one {N : Subgroup G} [N.Normal] (g : G) :
    QuotientGroup.mk' N g = 1 ↔ g ∈ N :=
  QuotientGroup.eq_one_iff g

private theorem sup_zpowers_decomp {N : Subgroup G} [N.Normal] (x g : G)
    (hg : g ∈ N ⊔ zpowers x) : ∃ u ∈ N, ∃ z : ℤ, u * x ^ z = g := by
  obtain ⟨u, hu, v, hv, he⟩ := mem_sup_of_normal_left.mp hg
  obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp hv
  exact ⟨u, hu, z, he⟩

private theorem wordProblem_cyclic {N : Subgroup G} [N.Normal]
    (hN : N.FG) (hf : WordProblem N) (x : G) : WordProblem (N ⊔ zpowers x) := by
  intro α _ _ a ha
  obtain ⟨l, b, hb, hwords⟩ := words_cover hN
  obtain ⟨f, hf, hf_correct⟩ := hf (Fin l) b hb
  have hconj : ∀ i j, ∃ w, eval b w = MulAut.conj (a i) (b j) := fun i j =>
    hwords _ ((inferInstance : N.Normal).conj_mem _ (hb j) _)
  choose c hc using hconj
  have hdecomp (i : α) :
      ∃ (v : List (Fin l)) (p n : ℕ), eval b v * x ^ ((p : ℤ) - n) = a i := by
    obtain ⟨u, hu, z, h⟩ := sup_zpowers_decomp x (a i) (ha i)
    obtain ⟨v, rfl⟩ := hwords u hu
    exact ⟨v, z.toNat, (-z).toNat, by
      rw [show (z.toNat : ℤ) - ((-z).toNat : ℤ) = z by omega]
      exact h⟩
  choose v p n hv using hdecomp
  let q := QuotientGroup.mk' N
  -- Modulo zero retains the whole exponent. Thus one congruence check covers both
  -- finite and infinite cyclic factors.
  let d := orderOf (q x)
  have hd : x ^ d ∈ N :=
    (quotient_eq_one _).mp (by rw [map_pow]; exact pow_orderOf_eq_one (q x))
  obtain ⟨plus, hplus⟩ := hwords (x ^ d) hd
  obtain ⟨minus, hminus⟩ := hwords (x ^ d)⁻¹ (N.inv_mem hd)
  -- When the remainders agree, the remaining power is a product of powers of the
  -- two fixed subgroup elements x ^ d and its inverse.
  let corrected : List (Fin l) × ℕ × ℕ → List (Fin l) := fun s =>
    s.1 ++ (wordPow plus (s.2.1 / d) ++ wordPow minus (s.2.2 / d))
  let testState : List (Fin l) × ℕ × ℕ → Bool := fun s =>
    if s.2.1 % d = s.2.2 % d then f (corrected s) else false
  have modPlus : Primrec (fun s : List (Fin l) × ℕ × ℕ => s.2.1 % d) :=
    Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.const d)
  have modMinus : Primrec (fun s : List (Fin l) × ℕ × ℕ => s.2.2 % d) :=
    Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) (Primrec.const d)
  have divPlus : Primrec (fun s : List (Fin l) × ℕ × ℕ => s.2.1 / d) :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const d)
  have divMinus : Primrec (fun s : List (Fin l) × ℕ × ℕ => s.2.2 / d) :=
    Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) (Primrec.const d)
  have hcorrected : Primrec corrected :=
    Primrec.list_append.comp Primrec.fst (Primrec.list_append.comp
      (primrec_wordPow.comp (Primrec.const plus) divPlus)
      (primrec_wordPow.comp (Primrec.const minus) divMinus))
  have htest : Primrec testState :=
    Primrec.ite (Primrec.eq.comp modPlus modMinus) (hf.comp hcorrected) (Primrec.const false)
  refine ⟨fun w => testState (collect c v p n w), htest.comp (primrec_collect c v p n), ?_⟩
  intro w
  let s := collect c v p n w
  have hs : eval a w = eval b s.1 * x ^ ((s.2.1 : ℤ) - s.2.2) :=
    collect_correct a b x c v p n hc hv w
  change testState s = true ↔ eval a w = 1
  by_cases hm : s.2.1 % d = s.2.2 % d
  · have he : eval b (corrected s) = eval a w := by
      rw [hs, cast_diff_of_mod_eq hm, zpow_mul, zpow_natCast, zpow_sub,
        zpow_natCast, zpow_natCast]
      simp only [corrected, eval_append, eval_wordPow, hplus, hminus, inv_pow]
    simpa only [testState, if_pos hm, he] using hf_correct (corrected s)
  · simp only [testState, if_neg hm, Bool.false_eq_true, false_iff]
    intro hw
    have hq : q (eval b s.1) = 1 := (quotient_eq_one _).mpr (eval_mem hb s.1)
    have hpow : (q x) ^ ((s.2.1 : ℤ) - s.2.2) = 1 := by
      have h := congrArg q hw
      rwa [hs, map_mul, hq, one_mul, map_zpow, map_one] at h
    exact hm (zpow_diff_nat_mod.mp hpow)

private theorem cyclic_kills (y : G) (z : ℤ) (hz : IsOfFinOrder (y ^ z)) :
    (y ^ z) ^ max 1 (orderOf y) = 1 := by
  by_cases hd : orderOf y = 0
  · obtain ⟨m, hm, h⟩ := hz.exists_pow_eq_one
    have hinj := injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp hd)
    have hmul : z * (m : ℤ) = 0 := hinj (by
      simpa only [zpow_mul, zpow_natCast, zpow_zero] using h)
    have hne : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hz0 := (mul_eq_zero.mp hmul).resolve_right hne
    simp [hz0]
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr hd)]
    calc
      (y ^ z) ^ orderOf y = (y ^ orderOf y) ^ z := by
        rw [← zpow_natCast (y ^ z), ← zpow_mul, mul_comm z,
          zpow_mul, zpow_natCast]
      _ = 1 := by rw [pow_orderOf_eq_one, one_zpow]

/-- A positive exponent for the cyclic factor multiplied by one for the kernel
kills every finite-order element in the extension. -/
private theorem torsionBound_cyclic {N : Subgroup G} [N.Normal]
    (hN : TorsionBound N) (x : G) : TorsionBound (N ⊔ zpowers x) := by
  obtain ⟨E, hE, hbound⟩ := hN
  let q := QuotientGroup.mk' N
  let D := max 1 (orderOf (q x))
  have hD : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨D * E, Nat.mul_pos hD hE, fun g hg ht => ?_⟩
  obtain ⟨u, hu, z, he⟩ := sup_zpowers_decomp x g hg
  have hq : q g = (q x) ^ z := by
    rw [← he, map_mul, map_zpow, (quotient_eq_one u).mpr hu, one_mul]
  have htq : IsOfFinOrder ((q x) ^ z) := by
    rw [← hq, isOfFinOrder_iff_pow_eq_one]
    obtain ⟨m, hm, he⟩ := ht.exists_pow_eq_one
    exact ⟨m, hm, by rw [← map_pow, he, map_one]⟩
  have hgD : g ^ D ∈ N := (quotient_eq_one _).mp (by
    rw [map_pow, hq]; exact cyclic_kills (q x) z htq)
  rw [pow_mul, hbound _ hgD ht.pow]

private theorem good_cyclic {N : Subgroup G} [N.Normal] (hN : Good N) (x : G) :
    Good (N ⊔ zpowers x) := by
  rcases hN with ⟨hfg, hw, ht⟩
  have hfgx : (zpowers x).FG := by
    refine ⟨{x}, ?_⟩
    simp [zpowers_eq_closure]
  exact ⟨hfg.sup hfgx, wordProblem_cyclic hfg hw x, torsionBound_cyclic ht x⟩

private theorem good_bot : Good (⊥ : Subgroup G) := by
  refine ⟨Subgroup.FG.bot, ?_, ⟨1, Nat.one_pos, ?_⟩⟩
  · intro α _ _ a ha
    refine ⟨fun _ => true, Primrec.const _, fun w => ?_⟩
    have h : eval a w = 1 := mem_bot.mp (eval_mem ha w)
    simp [h]
  · intro g hg _
    rw [mem_bot.mp hg, one_pow]

open scoped commutatorElement

private def commLetters (S : Set G) : ℕ → Set G
  | 0 => S
  | n + 1 => {x | ∃ a ∈ S, ∃ b ∈ commLetters S n, ⁅a, b⁆ = x}

private theorem finite_commLetters {S : Set G} (hS : S.Finite) (n : ℕ) :
    (commLetters S n).Finite := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    have he : commLetters S (n + 1) =
        (fun p : G × G => ⁅p.1, p.2⁆) '' (S ×ˢ commLetters S n) := by
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    exact he ▸ (hS.prod ih).image _

private theorem commLetters_lower (S : Set G) (n : ℕ) :
    commLetters S n ⊆ ((⊤ : Subgroup G).lowerCentralSeries n : Set G) := by
  induction n with
  | zero => intro x hx; exact mem_top x
  | succ n ih =>
    rintro x ⟨a, ha, b, hb, rfl⟩
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (mem_top a) (ih hb)

/-- The subgroup generated by the commutator letters of depth at least k. -/
private def tails (S : Set G) (k : ℕ) : Subgroup G :=
  closure {x | ∃ n, k ≤ n ∧ x ∈ commLetters S n}

private theorem tails_succ (S : Set G) (n : ℕ) :
    tails S n = tails S (n+1) ⊔ closure (commLetters S n) := by
  unfold tails
  rw [← Subgroup.closure_union]
  congr 1
  ext x
  change (∃ m, n ≤ m ∧ x ∈ commLetters S m) ↔
    (∃ m, n + 1 ≤ m ∧ x ∈ commLetters S m) ∨ x ∈ commLetters S n
  constructor
  · rintro ⟨m, hm, hx⟩
    by_cases h : m = n
    · exact Or.inr (h ▸ hx)
    · exact Or.inl ⟨m, by omega, hx⟩
  · rintro (⟨m, hm, hx⟩ | hx)
    · exact ⟨m, by omega, hx⟩
    · exact ⟨n, le_rfl, hx⟩

private theorem tails_top {S : Set G} (hS : closure S = ⊤) : tails S 0 = ⊤ := by
  apply top_unique
  rw [← hS]
  apply Subgroup.closure_mono
  intro x hx
  exact ⟨0, le_rfl, hx⟩

private theorem tails_bot {S : Set G} {k : ℕ}
    (hk : (⊤ : Subgroup G).lowerCentralSeries k = ⊥) : tails S k = ⊥ := by
  apply le_antisymm ((Subgroup.closure_le _).mpr ?_) bot_le
  rintro x ⟨n, hn, hx⟩
  rw [← hk]
  exact Subgroup.lowerCentralSeries_antitone _ hn (commLetters_lower S n hx)

/-- Every generator of a tail commutes with the original alphabet modulo the next tail. -/
private theorem tails_central {S : Set G} (hS : closure S = ⊤) (k : ℕ)
    [(tails S (k+1)).Normal] :
    (tails S k).map (QuotientGroup.mk' (tails S (k+1))) ≤
      center (G ⧸ tails S (k+1)) := by
  let q := QuotientGroup.mk' (tails S (k+1))
  change (tails S k).map q ≤ _
  rw [map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  rintro b ⟨n, hn, hb⟩
  change q b ∈ center (G ⧸ tails S (k+1))
  rw [mem_center_iff]
  intro y
  have hc : S ⊆ (centralizer ({q b} : Set (G ⧸ tails S (k+1)))).comap q := by
    intro a ha
    change q a ∈ centralizer ({q b} : Set (G ⧸ tails S (k+1)))
    rw [mem_centralizer_singleton_iff, ← commutatorElement_eq_one_iff_mul_comm,
      ← map_commutatorElement]
    change ((⁅a, b⁆ : G) : G ⧸ tails S (k+1)) = 1
    rw [QuotientGroup.eq_one_iff]
    exact subset_closure ⟨n+1, Nat.succ_le_succ hn, a, ha, b, hb, rfl⟩
  have htop := (Subgroup.closure_le _).mpr hc
  rw [hS] at htop
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (tails S (k+1)) y
  exact mem_centralizer_singleton_iff.mp (htop (mem_top a))

private theorem normal_between {N A : Subgroup G} [N.Normal] (hNA : N ≤ A)
    (hA : A.map (QuotientGroup.mk' N) ≤ center (G ⧸ N)) : A.Normal := by
  have : (A.map (QuotientGroup.mk' N)).Normal := ⟨fun a ha b => by
    rwa [mem_center_iff.mp (hA ha) b, mul_assoc, mul_inv_cancel, mul_one]⟩
  have he : (A.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = A := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNA]
  rw [← he]
  infer_instance

/-- Refine a finitely generated central factor one generator at a time. -/
private theorem good_finite_sup {N B : Subgroup G} [N.Normal] (hN : Good N) (hle : N ≤ B)
    (hcentral : B.map (QuotientGroup.mk' N) ≤ center (G ⧸ N))
    (s : Finset G) (hs : (s : Set G) ⊆ B) :
    Good (N ⊔ Subgroup.closure (s : Set G)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hN
  | @insert x s hx ih =>
    have hs' : (s : Set G) ⊆ B := fun a ha => hs (Finset.mem_insert_of_mem ha)
    let A := N ⊔ Subgroup.closure (s : Set G)
    have hAB : A ≤ B := sup_le hle ((Subgroup.closure_le _).mpr hs')
    have : A.Normal := normal_between (show N ≤ A from le_sup_left)
      ((Subgroup.map_mono hAB).trans hcentral)
    have hgood : Good (A ⊔ zpowers x) := good_cyclic (ih hs') x
    have he : N ⊔ Subgroup.closure (↑(insert x s) : Set G) = A ⊔ zpowers x := by
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← zpowers_eq_closure]
      unfold A
      ac_rfl
    rw [he]
    exact hgood

private theorem good_tails {S : Set G} (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (distance k : ℕ) (hbot : tails S (k + distance) = ⊥) :
    (tails S k).Normal ∧ Good (tails S k) := by
  induction distance generalizing k with
  | zero =>
    have hk : tails S k = ⊥ := hbot
    rw [hk]
    exact ⟨inferInstance, good_bot⟩
  | succ distance ih =>
    obtain ⟨hNormal, hGood⟩ := ih (k + 1) (by
      rwa [show k + 1 + distance = k + (distance + 1) by omega])
    let : (tails S (k + 1)).Normal := hNormal
    have hle : tails S (k + 1) ≤ tails S k := by
      nth_rewrite 2 [tails_succ]
      exact le_sup_left
    have hcentral := tails_central hS k
    have hmem : commLetters S k ⊆ (tails S k : Set G) :=
      fun _ hx => subset_closure ⟨k, le_rfl, hx⟩
    refine ⟨normal_between hle hcentral, ?_⟩
    let s := (finite_commLetters hfin k).toFinset
    have he : (s : Set G) = commLetters S k := Set.Finite.coe_toFinset _
    have hg := good_finite_sup hGood hle hcentral s (he.symm ▸ hmem)
    rw [he] at hg
    exact tails_succ S k ▸ hg

private theorem good_top_nilpotent [Group.IsNilpotent G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite) : Good (⊤ : Subgroup G) := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  obtain ⟨_, hg⟩ := good_tails hS hfin c 0 (by simpa using tails_bot (S := S) hc)
  rwa [tails_top hS] at hg

end OMA.Mo250435Proof

open OMA.Mo250435Proof Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_250435.main := by
  intro G _ _ _ k a ha
  obtain ⟨_, hw, E, hE, hbound⟩ := good_top_nilpotent ha (Set.finite_range a)
  let letters : Fin k × Bool → G := fun ib => if ib.2 then a ib.1 else (a ib.1)⁻¹
  obtain ⟨f, hf, hcorrect⟩ := hw (Fin k × Bool) letters (fun i => mem_top _)
  refine ⟨fun w => f (wordPow w E), (hf.comp
    (primrec_wordPow.comp Primrec.id (Primrec.const E))).to_comp, fun w => ?_⟩
  rw [hcorrect, eval_wordPow]
  change eval letters w ^ E = 1 ↔ ∃ n : ℕ, 0 < n ∧ eval letters w ^ n = 1
  exact ⟨fun h => ⟨E, hE, h⟩, fun h => hbound _ (mem_top _) (isOfFinOrder_iff_pow_eq_one.mpr h)⟩
