import OMAStatements.S_mo_475972
import Mathlib

-- Problem: mo-475972 (statement written in this run, statements/mo-475972.lean)
-- Credit: @julianibarz

namespace OMA.Mo475972

open OMA.S_mo_475972

def history (x : ℕ → α) (n : ℕ) : List α := (List.range (n + 1)).map x

theorem history_eq {x y : ℕ → α} {n m : ℕ}
    (h : history x n = history y m) : n = m := by
  have := congrArg List.length h
  simpa [history] using this

theorem value_eq_of_history_eq {x y : ℕ → α} {k n : ℕ}
    (hk : k ≤ n) (h : history x n = history y n) : x k = y k := by
  have hl : k < (history x n).length := by simp [history]; omega
  have hr : k < (history y n).length := by simp [history]; omega
  have e := congrArg (fun l : List α => l[k]?) h
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at e
  simpa only [Option.some.injEq, history, List.getElem_map, List.getElem_range] using e

theorem finite_overlap {x y : ℕ → α} {k : ℕ} {f g : ℕ → ℕ}
    (hne : x k ≠ y k)
    (h : ∀ i j, f i = g j → history x i = history y j) :
    (Set.range f ∩ Set.range g).Finite := by
  apply ((Set.finite_Iio k).image f).subset
  rintro _ ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
  have he := h i j hj.symm
  have hij := history_eq he
  subst j
  refine ⟨i, ?_, rfl⟩
  exact lt_of_not_ge fun hki => hne (value_eq_of_history_eq hki he)

-- Label finite binary prefixes by distinct elements of A.
theorem exists_sparse_supports (A : Set ℕ) (hA : A.Infinite) :
    ∃ D : (ℕ → Bool) → Set ℕ, (∀ r, (D r).Infinite ∧ D r ⊆ A) ∧
      ∀ r s, r ≠ s → (D r ∩ D s).Finite := by
  classical
  let e := hA.natEmbedding
  let f := fun (r : ℕ → Bool) n => (e (Encodable.encode (history r n))).val
  have hf {r s i j} (h : f r i = f s j) : history r i = history s j :=
    Encodable.encode_injective (e.injective (Subtype.ext h))
  refine ⟨fun r => Set.range (f r), ?_, ?_⟩
  · intro r
    refine ⟨Set.infinite_range_of_injective (fun i j h => history_eq (hf h)), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (e (Encodable.encode (history r i))).property
  · intro r s hrs
    obtain ⟨k, hk⟩ : ∃ k, r k ≠ s k := by
      by_contra! he
      exact hrs (funext he)
    exact finite_overlap hk (fun i j h => hf h)

-- The reversed history puts the current threshold at the head of the list.
def reply (pick : List ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: hist => pick (n :: hist) (max n (reply pick hist))

theorem reply_injective_on_nonempty {pick : List ℕ → ℕ → ℕ}
    (hp : ∀ l m u v, pick l u = pick m v → l = m)
    {l m : List ℕ} (hl : l ≠ []) (hm : m ≠ []) (h : reply pick l = reply pick m) :
    l = m := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    cases m with
    | nil => contradiction
    | cons y ys => exact hp _ _ _ _ h

-- Each finite move history is assigned its own unbounded set of replies.
theorem exists_sparse_strategy (D : Set ℕ) (hD : D.Infinite) (b : ℕ) :
    ∃ τ : List ℕ → ℕ,
      (∀ N n, τ (history N n) ∈ D ∧ b < τ (history N n) ∧
        N n ≤ τ (history N n)) ∧
      (∀ N, StrictMono fun n => τ (history N n)) ∧
      ∀ N M, N ≠ M →
        (Set.range (fun n => τ (history N n)) ∩
          Set.range (fun n => τ (history M n))).Finite := by
  classical
  let e := hD.natEmbedding
  let f := fun (l : List ℕ) (n : ℕ) => (e (Nat.pair (Encodable.encode l) n)).val
  have hf {l m u v} (h : f l u = f m v) : l = m ∧ u = v := by
    have hh : (Encodable.encode l, u) = (Encodable.encode m, v) := by
      apply Nat.pairEquiv.injective
      change Nat.pair (Encodable.encode l) u = Nat.pair (Encodable.encode m) v
      exact e.injective (Subtype.ext h)
    exact ⟨Encodable.encode_injective (congrArg Prod.fst hh), congrArg Prod.snd hh⟩
  have ex (l : List ℕ) (v : ℕ) : ∃ n, max v b < f l n := by
    have hinj : Function.Injective (f l) := fun _ _ h => (hf h).2
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (Set.infinite_range_of_injective hinj).exists_gt (max v b)
    exact ⟨i, hi⟩
  let pick := fun l v => f l (Classical.choose (ex l v))
  have hp (l v) : max v b < pick l v := Classical.choose_spec (ex l v)
  have hpd (l v) : pick l v ∈ D := (e _).property
  have hl (N : ℕ → ℕ) (n : ℕ) :
      (history N (n + 1)).reverse = N (n + 1) :: (history N n).reverse := by
    simp [history, List.range_succ]
  have hz (N : ℕ → ℕ) : (history N 0).reverse = [N 0] := by simp [history]
  have he (N : ℕ → ℕ) (n : ℕ) :
      ∃ t, reply pick (history N n).reverse = pick (history N n).reverse (max (N n) t) := by
    cases n with
    | zero => exact ⟨0, by rw [hz]; rfl⟩
    | succ n => exact ⟨reply pick (history N n).reverse, by rw [hl]; rfl⟩
  refine ⟨fun l => reply pick l.reverse, ?_, ?_, ?_⟩
  · intro N n
    obtain ⟨t, ht⟩ := he N n
    dsimp
    rw [ht]
    exact ⟨hpd _ _, lt_of_le_of_lt (le_max_right ..) (hp ..),
      le_of_lt (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (hp ..))⟩
  · intro N
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp
    rw [hl]
    exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (hp ..)
  · intro N M hNM
    obtain ⟨k, hk⟩ : ∃ k, N k ≠ M k := by
      by_contra! hn
      exact hNM (funext hn)
    refine finite_overlap hk fun i j h => ?_
    have hn (N : ℕ → ℕ) (n : ℕ) : (history N n).reverse ≠ [] := by simp [history]
    have hh := reply_injective_on_nonempty (fun l m u v h => (hf h).1)
      (hn N i) (hn M j) h
    simpa using congrArg List.reverse hh

abbrev Streams := ℕ → Bool

abbrev Stage := (Cardinal.mk Streams).ord.ToType

theorem find_avoiding (i : Stage) (P : Streams → Set.Iio i → Prop)
    (hP : ∀ r s j, P r j → P s j → r = s) :
    ∃ r, ∀ j, ¬ P r j := by
  classical
  by_contra! h
  have hsmall : Cardinal.mk (Set.Iio i) < Cardinal.mk Stage :=
    Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rw [Cardinal.mk_ord_toType] at hsmall
  apply hsmall.not_ge
  apply Cardinal.mk_le_of_injective (f := fun r => Classical.choose (h r))
  intro r s hrs
  have hp := Classical.choose_spec (h r)
  change Classical.choose (h r) = Classical.choose (h s) at hrs
  rw [hrs] at hp
  exact hP r s _ hp (Classical.choose_spec (h s))

def prepend (b : Bool) (r : Streams) : Streams
  | 0 => b
  | n + 1 => r n

theorem prepend_injective (b : Bool) : Function.Injective (prepend b) := by
  intro r s h
  funext n
  exact congrFun h (n + 1)

-- At each stage, each earlier choice rules out at most one new parameter.
theorem diagonal {α : Type} (p : Stage → Streams → α) (q : Stage → Streams → Set α)
    (hp : ∀ i j r s t, p i r ∈ q j t → p i s ∈ q j t → r = s)
    (hq : ∀ i r s x, x ∈ q i r → x ∈ q i s → r = s) :
    ∃ f g : Stage → Streams, ∀ i j, p i (f i) ∉ q j (g j) := by
  classical
  have hstep (i : Stage) (prev : ∀ j : Stage, j < i → Streams × Streams) :
      ∃ z : Streams × Streams, (∀ j : Set.Iio i,
        p i z.1 ∉ q j.1 (prev j.1 j.2).2 ∧ p j.1 (prev j.1 j.2).1 ∉ q i z.2) ∧
        p i z.1 ∉ q i z.2 := by
    obtain ⟨r, hr⟩ := find_avoiding i (fun r j => p i r ∈ q j.1 (prev j.1 j.2).2)
      (fun r s j => hp i j.1 r s (prev j.1 j.2).2)
    -- Keep one eligible parameter of each leading bit for the current positive set.
    have heb (b : Bool) : ∃ s, ∀ j : Set.Iio i,
        p j.1 (prev j.1 j.2).1 ∉ q i (prepend b s) :=
      find_avoiding i (fun s j => p j.1 (prev j.1 j.2).1 ∈ q i (prepend b s))
        (fun s t j hs ht => prepend_injective b (hq i _ _ _ hs ht))
    obtain ⟨s, hs⟩ := heb false
    obtain ⟨t, ht⟩ := heb true
    by_cases h : p i r ∈ q i (prepend false s)
    · refine ⟨(r, prepend true t), fun j => ⟨hr j, ht j⟩, fun h' => ?_⟩
      exact Bool.false_ne_true (congrFun (hq i _ _ _ h h') 0)
    · exact ⟨(r, prepend false s), fun j => ⟨hr j, hs j⟩, h⟩
  let step := fun i prev => Classical.choose (hstep i prev)
  let states : Stage → Streams × Streams := wellFounded_lt.fix step
  have hs (i : Stage) :
      (∀ j : Set.Iio i, p i (states i).1 ∉ q j.1 (states j.1).2 ∧
        p j.1 (states j.1).1 ∉ q i (states i).2) ∧ p i (states i).1 ∉ q i (states i).2 := by
    have hfix : states i = step i (fun j _ => states j) :=
      WellFounded.fix_eq wellFounded_lt step i
    exact hfix.symm ▸ Classical.choose_spec (hstep i (fun j _ => states j))
  refine ⟨fun i => (states i).1, fun i => (states i).2, ?_⟩
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((hs j).1 ⟨i, hij⟩).2
  · exact (hs i).2
  · exact ((hs i).1 ⟨j, hji⟩).1

abbrev BoardAndStem := {A : Set ℕ // A.Infinite} × Finset ℕ

theorem exists_task_enumeration : ∃ e : Stage → BoardAndStem, Function.Surjective e := by
  classical
  let encode (t : BoardAndStem) (n : ℕ) : Bool :=
    if n % 2 = 0 then decide (n / 2 ∈ t.1.val) else decide (n / 2 ∈ t.2)
  have ha : Function.Injective encode := by
    intro t u htu
    apply Prod.ext
    · apply Subtype.ext
      ext n
      have h := congrFun htu (2 * n)
      simpa [encode, show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega] using h
    · ext n
      have h := congrFun htu (2 * n + 1)
      simpa [encode, show (2 * n + 1) % 2 ≠ 0 by omega,
        show (2 * n + 1) / 2 = n by omega] using h
  have : Nonempty BoardAndStem := ⟨(⟨Set.univ, Set.infinite_univ⟩, ∅)⟩
  obtain ⟨e⟩ : Nonempty (Stage ≃ Streams) := Cardinal.eq.mp (Cardinal.mk_ord_toType _)
  refine ⟨Function.invFun encode ∘ e, ?_⟩
  intro t
  refine ⟨e.symm (encode t), ?_⟩
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact Function.leftInverse_invFun ha t

-- All candidates share the infinite even-indexed part of the enumeration.
theorem exists_candidates (A : Set ℕ) (hA : A.Infinite) :
    ∃ p : Streams → Set ℕ, Function.Injective p ∧ (∀ r, p r ⊆ A) ∧
      ∀ r s, (p r ∩ p s).Infinite := by
  classical
  let e := hA.natEmbedding
  let u := fun n : ℕ => (e (2 * n)).val
  let v := fun n : ℕ => (e (2 * n + 1)).val
  have hu : Function.Injective u := by
    intro n m h
    have he : 2 * n = 2 * m := e.injective (Subtype.ext h)
    omega
  have hv : Function.Injective v := by
    intro n m h
    have he : 2 * n + 1 = 2 * m + 1 := e.injective (Subtype.ext h)
    omega
  have huv (n m : ℕ) : u n ≠ v m := by
    intro h
    have he : 2 * n = 2 * m + 1 := e.injective (Subtype.ext h)
    omega
  let p (r : Streams) := Set.range u ∪ v '' {n | r n = true}
  have hval (r : Streams) (n : ℕ) : v n ∈ p r ↔ r n = true := by
    constructor
    · rintro (⟨m, hm⟩ | ⟨m, hm, he⟩)
      · exact (huv m n hm).elim
      · exact hv he ▸ hm
    · intro hn
      exact Or.inr ⟨n, hn, rfl⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro r s hrs
    funext n
    have hr := hval r n
    rw [hrs, hval] at hr
    cases hrn : r n <;> cases hsn : s n <;> simp_all
  · rintro r _ (⟨n, rfl⟩ | ⟨n, _, rfl⟩) <;> exact (e _).property
  · intro r s
    exact (Set.infinite_range_of_injective hu).mono fun _ hx => ⟨Or.inl hx, Or.inl hx⟩

theorem finite_outcome_overlap (a : Finset ℕ) {f g : ℕ → ℕ}
    (h : (Set.range f ∩ Set.range g).Finite) :
    (result a f ∩ result a g).Finite := by
  apply (a.finite_toSet.union h).subset
  rintro x ⟨ha | hf, hb | hg⟩
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inl hb
  · exact Or.inr ⟨hf, hg⟩

theorem exists_game_families (A : Set ℕ) (hA : A.Infinite) (a : Finset ℕ) :
    ∃ B : Set ℕ, B.Infinite ∧ IsInitial a B ∧ B ⊆ (a : Set ℕ) ∪ A ∧
    ∃ τ : Streams → List ℕ → ℕ,
      (∀ r N, Legal a B N (fun n => τ r (history N n)) ∧
        (result a (fun n => τ r (history N n))).Infinite) ∧
      ∀ r s N M, r ≠ s ∨ N ≠ M →
        (result a (fun n => τ r (history N n)) ∩
          result a (fun n => τ s (history M n))).Finite := by
  classical
  let b := a.sup id
  let B : Set ℕ := (a : Set ℕ) ∪ {x ∈ A | b < x}
  obtain ⟨D, hD, hdis⟩ := exists_sparse_supports A hA
  choose τ hτ hmono had using fun r => exists_sparse_strategy (D r) (hD r).1 b
  have hy (y : ℕ) (hy : y ∈ a) : y ≤ b := Finset.le_sup (f := id) hy
  have hmem (r : Streams) (N : ℕ → ℕ) (n : ℕ) : τ r (history N n) ∈ B :=
    Or.inr ⟨(hD r).2 (hτ r N n).1, (hτ r N n).2.1⟩
  have hins (r : Streams) (N : ℕ → ℕ) : (Set.range fun n => τ r (history N n)).Infinite :=
    Set.infinite_range_of_injective (hmono r N).injective
  refine ⟨B, (hins (fun _ => false) (fun _ => 0)).mono ?_, ⟨?_, ?_⟩, ?_, τ, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hmem _ _ n
  · exact fun _ hx => Or.inl hx
  · rintro x (hx | hx) hxa y hya
    · exact (hxa hx).elim
    · exact (hy y hya).trans_lt hx.2
  · rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr hx.1
  · intro r N
    refine ⟨fun n => ⟨hmem r N n, ?_, ?_, (hτ r N n).2.2⟩, ?_⟩
    · exact fun y hya => (hy y hya).trans_lt (hτ r N n).2.1
    · exact fun k hk => hmono r N hk
    · exact (hins r N).mono fun _ hx => Or.inr hx
  · intro r s N M h
    apply finite_outcome_overlap
    by_cases hrs : r = s
    · subst s
      exact had r N M (h.resolve_left (fun h => h rfl))
    · apply (hdis r s hrs).subset
      rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
      exact ⟨(hτ r N n).1, hm ▸ (hτ s M m).1⟩

end OMA.Mo475972

open OMA.Mo475972 OMA.S_mo_475972 in
theorem OMA.solution : type_of% @OMA.S_mo_475972.main := by
  classical
  obtain ⟨e, he⟩ := exists_task_enumeration
  let A (i : Stage) := (e i).1.val
  let a (i : Stage) := (e i).2
  choose p hp hpsub hpint using fun i => exists_candidates (A i) (e i).1.property
  choose B hBinf hBini hBsub τ hlegal had using
    fun i => exists_game_families (A i) (e i).1.property (a i)
  let play (i : Stage) (r : Streams) (N : ℕ → ℕ) :=
    result (a i) (fun n => τ i r (history N n))
  let q (i : Stage) (r : Streams) : Set (Set ℕ) := Set.range (play i r)
  have hsepP (i j : Stage) (r s t : Streams) (hr : p i r ∈ q j t) (hs : p i s ∈ q j t) :
      r = s := by
    obtain ⟨N, hN⟩ := hr
    obtain ⟨M, hM⟩ := hs
    by_cases hNM : N = M
    · subst M
      exact hp i (hN.symm.trans hM)
    · exfalso
      have hf : (play j t N ∩ play j t M).Finite := had j t t N M (Or.inr hNM)
      rw [hN, hM] at hf
      exact hpint i r s hf
  have hsepQ (i : Stage) (r s : Streams) (x : Set ℕ) (hr : x ∈ q i r) (hs : x ∈ q i s) :
      r = s := by
    obtain ⟨N, hN⟩ := hr
    obtain ⟨M, hM⟩ := hs
    by_contra hrs
    have hf : (play i r N ∩ play i s M).Finite := had i r s N M (Or.inl hrs)
    have hi : x.Infinite := hN ▸ (hlegal i r N).2
    rw [hN, hM, Set.inter_self] at hf
    exact hi hf
  obtain ⟨f, g, hfg⟩ := diagonal p q hsepP hsepQ
  let X := Set.range (fun i => p i (f i))
  have hX (i : Stage) (N : ℕ → ℕ) : play i (g i) N ∉ X := by
    rintro ⟨j, hj⟩
    exact hfg j i ⟨N, hj.symm⟩
  refine ⟨X, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hpint i (f i) (f i)).mono Set.inter_subset_left
  · intro C hC stem hstem
    obtain ⟨i, hi⟩ := he (⟨C, hC⟩, stem)
    have hiA : A i = C := congrArg (fun t : BoardAndStem => t.1.val) hi
    have hia : a i = stem := congrArg Prod.snd hi
    have hba : B i ⊆ C := by
      intro x hx
      have hb := hBsub i hx
      rw [hiA, hia] at hb
      exact hb.elim (fun h => hstem h) id
    refine ⟨B i, ⟨hBinf i, hia ▸ hBini i, hba⟩, Or.inr ?_⟩
    refine ⟨τ i (g i), fun N => ?_⟩
    exact hia ▸ ⟨(hlegal i (g i) N).1, hX i N⟩
  · intro hRamsey
    obtain ⟨C, hC, hhom⟩ := hRamsey Set.univ Set.infinite_univ ∅ (by simp)
    obtain ⟨i, hi⟩ := he (⟨C, hC.1⟩, ∅)
    have hiA : A i = C := congrArg (fun t : BoardAndStem => t.1.val) hi
    have hia : a i = ∅ := congrArg Prod.snd hi
    have hemp (S : Set ℕ) : IsInitial ∅ S := by simp [IsInitial]
    have hba : B i ⊆ C := by
      intro x hx
      have hb := hBsub i hx
      rw [hiA, hia] at hb
      simpa using hb
    let N : ℕ → ℕ := fun _ => 0
    have hz : play i (g i) N ∈ nbhd ∅ C := by
      refine ⟨(hlegal i (g i) N).2, hemp _, ?_⟩
      rintro x (hx | ⟨n, rfl⟩)
      · exact hba ((hBini i).1 hx)
      · exact hba (((hlegal i (g i) N).1) n).1
    rcases hhom with hpos | hneg
    · exact hX i N (hpos hz)
    · have hinf := (hpint i (f i) (f i)).mono Set.inter_subset_left
      have hsub : p i (f i) ⊆ C := hiA ▸ hpsub i (f i)
      exact hneg ⟨hinf, hemp _, hsub⟩ ⟨i, rfl⟩
