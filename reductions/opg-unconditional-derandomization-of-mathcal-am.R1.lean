import OMAStatements.S_opg_unconditional_derandomization_of_mathcal_am

/-!
# Unconditional derandomization of AM: a two-step reduction

-- Credit: @Dugongue

Proved here unconditionally:
* every constant language lies in `Σ₂`, through an explicit polynomial-time `FinTM2` that
  drains its input stack and prints the constant answer;
* every `AM` protocol that uses zero coins (`p` evaluates to `0` at every input length) already
  decides `L` by the single verifier bit `V ⟨x, 0, 0⟩`, so `L ∈ Σ₂` with `W := V`, `q := 0`;
* a protocol with perfect completeness and soundness `1/3` gives the `Π₂` characterization
  `L x ↔ ∀ r < 2 ^ m, ∃ y < 2 ^ m, V ⟨x, r, y⟩` (the easy inclusion `AM ⊆ Π₂`).

The remaining work is split in two:
* `H1`: the perfect-completeness theorem of Fürer, Goldreich, Mansour, Sipser and Zachos (1989)
  for non-constant languages with a protocol that really uses coins;
* `H2`: `Σ₂` membership for non-constant languages given such a perfect-completeness protocol.
-/

namespace OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1

open Computability
open OMA.S_opg_unconditional_derandomization_of_mathcal_am

/-- Every constant decision problem is computable in polynomial time: the machine pops its input
stack until it is empty and then pushes the constant answer. -/
private lemma inP_const (b : Bool) : InP (fun _ => b) := by
  let tm : Turing.FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool
      initialState := false
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := fun _ =>
        Turing.TM2.Stmt.pop () (fun _ o => o.isNone)
          (Turing.TM2.Stmt.branch (fun s => s)
            (Turing.TM2.Stmt.push () (fun _ => b)
              (Turing.TM2.Stmt.load (fun _ => false) Turing.TM2.Stmt.halt))
            (Turing.TM2.Stmt.goto (fun _ => ()))) }
  have hupd : ∀ (S : ∀ k : Unit, List ((fun _ : Unit => Bool) k)) (l : List Bool),
      Function.update S () l = fun _ => l := by
    intro S l
    funext k
    cases k
    exact Function.update_self () l S
  have hstepCons : ∀ (a : Bool) (l : List Bool) (v : Bool),
      tm.step ⟨some (), v, fun _ => a :: l⟩ = some ⟨some (), false, fun _ => l⟩ := by
    intro a l v
    have e1 : tm.step ⟨some (), v, fun _ => a :: l⟩ =
        some ⟨some (), false, Function.update (fun _ => a :: l) () l⟩ := rfl
    rw [e1, hupd]
  have hstepNil : ∀ v : Bool,
      tm.step ⟨some (), v, fun _ => []⟩ = some ⟨none, false, fun _ => [b]⟩ := by
    intro v
    have e1 : tm.step ⟨some (), v, fun _ => []⟩ =
        some ⟨none, false, Function.update (Function.update (fun _ => []) () [])
          () (b :: Function.update (fun _ => []) () [] ())⟩ := rfl
    rw [e1, hupd, hupd]
  have hdrain : ∀ l : List Bool,
      (flip bind tm.step)^[l.length + 1] (some ⟨some (), false, fun _ => l⟩) =
        some ⟨none, false, fun _ => [b]⟩ := by
    intro l
    induction l with
    | nil =>
      rw [List.length_nil, zero_add, Function.iterate_one]
      exact hstepNil false
    | cons a l ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      change (flip bind tm.step)^[l.length + 1] (tm.step ⟨some (), false, fun _ => a :: l⟩) = _
      rw [hstepCons a l false, ih]
  have hinit : ∀ s : List Bool, Turing.initList tm s = ⟨some (), false, fun _ => s⟩ := by
    intro s
    have hs : (Turing.initList tm s).stk = fun _ => s := by
      funext k
      cases k
      rfl
    rw [show Turing.initList tm s =
        ⟨(Turing.initList tm s).l, (Turing.initList tm s).var, (Turing.initList tm s).stk⟩
        from rfl, hs]
    rfl
  have hhalt : Turing.haltList tm [b] = ⟨none, false, fun _ => [b]⟩ := by
    have hs : (Turing.haltList tm [b]).stk = fun _ => [b] := by
      funext k
      cases k
      rfl
    rw [show Turing.haltList tm [b] =
        ⟨(Turing.haltList tm [b]).l, (Turing.haltList tm [b]).var, (Turing.haltList tm [b]).stk⟩
        from rfl, hs]
    rfl
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  have hmap : List.map (Equiv.refl Bool).invFun (encodingNatBool.encode a) = encodeNat a :=
    List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode b) = [b] := rfl
  have hlen : (encodingNatBool.encode a).length = (encodeNat a).length := rfl
  refine ⟨⟨(encodeNat a).length + 1, ?_⟩, ?_⟩
  · change (flip bind tm.step)^[(encodeNat a).length + 1]
        (some (Turing.initList tm (List.map (Equiv.refl Bool).invFun (encodingNatBool.encode a)))) =
      Option.map (Turing.haltList tm)
        (some (List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode b)))
    rw [hmap, hout, hinit, hdrain, Option.map_some, hhalt]
  · rw [hlen, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- Constant languages lie in `Σ₂`. -/
private lemma inSigma2_const (L : ℕ → Bool) (b : Bool) (hL : ∀ x, L x = b) : InSigma2 L := by
  refine ⟨0, fun _ => b, inP_const b, fun x => ?_⟩
  rw [hL x, Polynomial.eval_zero, pow_zero]
  cases b
  · constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · rintro ⟨y, -, h⟩
      exact absurd (h 0 Nat.zero_lt_one) Bool.false_ne_true
  · exact ⟨fun _ => ⟨0, Nat.zero_lt_one, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- With zero coins, the number of good coin strings is the single verifier bit at `⟨x, 0, 0⟩`. -/
private lemma goodCoins_zero (V : ℕ → Bool) (x : ℕ) :
    goodCoins V x 0 = if V (Nat.pair x (Nat.pair 0 0)) = true then 1 else 0 := by
  unfold goodCoins
  rw [pow_zero, Finset.range_one, Finset.filter_singleton]
  by_cases h : V (Nat.pair x (Nat.pair 0 0)) = true
  · have hp : ∃ y ∈ ({0} : Finset ℕ), V (Nat.pair x (Nat.pair 0 y)) = true :=
      ⟨0, Finset.mem_singleton_self 0, h⟩
    rw [if_pos hp, if_pos h, Finset.card_singleton]
  · have hp : ¬ ∃ y ∈ ({0} : Finset ℕ), V (Nat.pair x (Nat.pair 0 y)) = true := by
      rintro ⟨y, hy, hV⟩
      rw [Finset.mem_singleton.mp hy] at hV
      exact h hV
    rw [if_neg hp, if_neg h, Finset.card_empty]

/-- A zero-coin `AM` protocol is decided by the verifier bit at `⟨x, 0, 0⟩`. -/
private lemma zero_coins_iff {L V : ℕ → Bool} {x : ℕ}
    (h1 : L x = true → 2 * 2 ^ 0 ≤ 3 * goodCoins V x 0)
    (h2 : L x = false → 3 * goodCoins V x 0 ≤ 2 ^ 0) :
    L x = true ↔ V (Nat.pair x (Nat.pair 0 0)) = true := by
  rw [goodCoins_zero] at h1 h2
  by_cases hV : V (Nat.pair x (Nat.pair 0 0)) = true
  · rw [if_pos hV] at h2
    refine ⟨fun _ => hV, fun _ => ?_⟩
    cases hL : L x
    · have := h2 hL
      omega
    · rfl
  · rw [if_neg hV] at h1
    refine ⟨fun hL => ?_, fun h => absurd h hV⟩
    have := h1 hL
    omega

/-- An `AM` protocol using zero coins at every input length puts `L` in `Σ₂`. -/
private lemma inSigma2_of_zero_coins {L V : ℕ → Bool} {p : Polynomial ℕ} (hV : InP V)
    (hAM : ∀ x : ℕ,
      (L x = true → 2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * goodCoins V x (p.eval (encodeNat x).length)) ∧
      (L x = false → 3 * goodCoins V x (p.eval (encodeNat x).length) ≤
          2 ^ p.eval (encodeNat x).length))
    (h0 : ∀ x : ℕ, p.eval (encodeNat x).length = 0) : InSigma2 L := by
  refine ⟨0, V, hV, fun x => ?_⟩
  rw [Polynomial.eval_zero, pow_zero]
  have hx := hAM x
  rw [h0 x] at hx
  rw [zero_coins_iff hx.1 hx.2]
  constructor
  · intro h
    exact ⟨0, Nat.zero_lt_one, fun z hz => by
      have hz0 : z = 0 := by omega
      rw [hz0]
      exact h⟩
  · rintro ⟨y, hy, h⟩
    have hy0 : y = 0 := by omega
    rw [hy0] at h
    exact h 0 Nat.zero_lt_one

/-- A filter keeps every element exactly when it has full cardinality (stated for an arbitrary
decidability instance, so that it applies to the classical instance inside `goodCoins`). -/
private lemma filter_card_full {s : Finset ℕ} {P : ℕ → Prop} {inst : DecidablePred P} :
    (s.filter P).card = s.card ↔ ∀ r ∈ s, P r := by
  constructor
  · intro h
    exact Finset.filter_eq_self.mp (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge)
  · intro h
    rw [Finset.filter_eq_self.mpr h]

/-- Perfect completeness with soundness `1/3` yields the `Π₂` characterization of `L`. -/
private lemma pi2_of_perfect {L V : ℕ → Bool} {x m : ℕ}
    (hc : L x = true → goodCoins V x m = 2 ^ m)
    (hs : L x = false → 3 * goodCoins V x m ≤ 2 ^ m) :
    L x = true ↔ ∀ r < 2 ^ m, ∃ y < 2 ^ m, V (Nat.pair x (Nat.pair r y)) = true := by
  constructor
  · intro hL r hr
    have hcard := hc hL
    unfold goodCoins at hcard
    obtain ⟨y, hy, hVy⟩ :=
      filter_card_full.mp (hcard.trans (Finset.card_range _).symm) r (Finset.mem_range.mpr hr)
    exact ⟨y, Finset.mem_range.mp hy, hVy⟩
  · intro hall
    cases hL : L x
    · have hs' := hs hL
      have hfull : goodCoins V x m = 2 ^ m := by
        unfold goodCoins
        refine (filter_card_full.mpr ?_).trans (Finset.card_range _)
        intro r hr
        obtain ⟨y, hy, hVy⟩ := hall r (Finset.mem_range.mp hr)
        exact ⟨y, Finset.mem_range.mpr hy, hVy⟩
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    · rfl

/-- `H1` (Fürer–Goldreich–Mansour–Sipser–Zachos 1989): a non-constant language with an `AM`
protocol that uses coins at some input length has a protocol with perfect completeness and
soundness `1/3`. -/
def H1 : Prop :=
  ∀ (L : ℕ → Bool) (p : Polynomial ℕ) (V : ℕ → Bool), InP V →
    (∀ x : ℕ,
      (L x = true → 2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * goodCoins V x (p.eval (encodeNat x).length)) ∧
      (L x = false → 3 * goodCoins V x (p.eval (encodeNat x).length) ≤
          2 ^ p.eval (encodeNat x).length)) →
    (∃ x : ℕ, p.eval (encodeNat x).length ≠ 0) →
    (∃ x : ℕ, L x = true) → (∃ x : ℕ, L x = false) →
    ∃ (p₁ : Polynomial ℕ) (V₁ : ℕ → Bool), InP V₁ ∧ ∀ x : ℕ,
      (L x = true → goodCoins V₁ x (p₁.eval (encodeNat x).length) =
          2 ^ p₁.eval (encodeNat x).length) ∧
      (L x = false → 3 * goodCoins V₁ x (p₁.eval (encodeNat x).length) ≤
          2 ^ p₁.eval (encodeNat x).length)

/-- `H2` (the open core): a non-constant language with a perfect-completeness protocol that uses
coins at some input length, given through its `Π₂` characterization and soundness `1/3`,
lies in `Σ₂`. -/
def H2 : Prop :=
  ∀ (L : ℕ → Bool) (p₁ : Polynomial ℕ) (V₁ : ℕ → Bool), InP V₁ →
    (∃ x : ℕ, p₁.eval (encodeNat x).length ≠ 0) →
    (∃ x : ℕ, L x = true) → (∃ x : ℕ, L x = false) →
    (∀ x : ℕ, L x = true ↔ ∀ r < 2 ^ p₁.eval (encodeNat x).length,
      ∃ y < 2 ^ p₁.eval (encodeNat x).length, V₁ (Nat.pair x (Nat.pair r y)) = true) →
    (∀ x : ℕ, L x = false → 3 * goodCoins V₁ x (p₁.eval (encodeNat x).length) ≤
        2 ^ p₁.eval (encodeNat x).length) →
    InSigma2 L

/-- `AM ⊆ Σ₂` from `H1` and `H2`. -/
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_unconditional_derandomization_of_mathcal_am.main := by
  intro h1 h2 L hL
  obtain ⟨p, V, hV, hAM⟩ := hL
  by_cases hct : ∀ x, L x = true
  · exact inSigma2_const L true hct
  by_cases hcf : ∀ x, L x = false
  · exact inSigma2_const L false hcf
  have hext : ∃ x, L x = true := by
    obtain ⟨x, hx⟩ := not_forall.mp hcf
    exact ⟨x, by cases h : L x; exact absurd h hx; rfl⟩
  have hexf : ∃ x, L x = false := by
    obtain ⟨x, hx⟩ := not_forall.mp hct
    exact ⟨x, by cases h : L x; rfl; exact absurd h hx⟩
  by_cases hp0 : ∀ x, p.eval (encodeNat x).length = 0
  · exact inSigma2_of_zero_coins hV hAM hp0
  obtain ⟨p₁, V₁, hV₁, hpc⟩ := h1 L p V hV hAM (not_forall.mp hp0) hext hexf
  by_cases hp₁0 : ∀ x, p₁.eval (encodeNat x).length = 0
  · refine inSigma2_of_zero_coins hV₁ (fun x => ⟨fun h => ?_, (hpc x).2⟩) hp₁0
    rw [(hpc x).1 h]
    omega
  exact h2 L p₁ V₁ hV₁ (not_forall.mp hp₁0) hext hexf
    (fun x => pi2_of_perfect (hpc x).1 (hpc x).2) (fun x => (hpc x).2)

end OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1
