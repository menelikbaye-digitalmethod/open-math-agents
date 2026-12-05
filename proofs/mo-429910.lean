import OMAStatements.S_mo_429910

open Filter OMA.S_mo_429910

private def zeroSentence : Form 0 0 := .bot
private def oneSentence : Form 0 0 := .imp .bot .bot
private def pairs : Form 1 0 :=
  .all (.unique (.conj (.rel 0 1 0) (.imp (.eqv 1 0) .bot)))

private theorem noZero {X : Type*} (z : Species X zeroSentence) : False := by
  induction z using Quotient.ind with
  | _ R => exact R.property

private def oneType (X : Type*) : Species X oneSentence :=
  Quotient.mk _ ⟨Fin.elim0, fun h => h⟩

private theorem onesEq {X : Type*} (a b : Species X oneSentence) : a = b := by
  induction a using Quotient.ind with
  | _ A =>
    induction b using Quotient.ind with
    | _ B => exact Quotient.sound ⟨Equiv.refl _, fun s => Fin.elim0 s⟩

private theorem pairEven {n : ℕ} (a : Species (Fin n) pairs) : Even n := by
  induction a using Quotient.ind with
  | _ R =>
    let G : SimpleGraph (Fin n) := {
      Adj := fun x y => (R.val 0).r x y ∧ x ≠ y
      symm := ⟨fun x y h => ⟨(R.val 0).symm h.1, Ne.symm h.2⟩⟩
      loopless := ⟨fun x h => h.2 rfl⟩ }
    have h : (⊤ : G.Subgraph).IsPerfectMatching :=
      SimpleGraph.Subgraph.isPerfectMatching_iff.mpr R.property
    simpa using h.even_card

private def makePairs (k : ℕ) : Species (Fin (2*k)) pairs := by
  let R : Setoid (Fin (2*k)) := Setoid.ker (fun x => x.val / 2)
  refine Quotient.mk _ ⟨fun _ => R, ?_⟩
  change ∀ x : Fin (2*k), ∃! y : Fin (2*k), x.val / 2 = y.val / 2 ∧ x ≠ y
  intro x
  let j := if x.val % 2 = 0 then x.val+1 else x.val-1
  have hj : j < 2*k := by dsimp [j]; split <;> omega
  refine ⟨⟨j,hj⟩, ⟨?_,?_⟩, ?_⟩
  · change x.val / 2 = j / 2
    dsimp [j]; split <;> omega
  · intro h
    have e : x.val = j := congrArg Fin.val h
    dsimp [j] at e; split at e <;> omega
  · intro y hy
    apply Fin.ext
    have hn : x.val ≠ y.val := fun e => hy.2 (Fin.ext e)
    change y.val = j
    dsimp [j]; split <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429910.main) := by
  intro h
  obtain ⟨X, _, hx⟩ := h atTop inferInstance (by rw [Nat.cofinite_eq_atTop])
  by_cases occupied : Nonempty (Species X pairs)
  · obtain ⟨p⟩ := occupied
    have e : leTypes (Species X oneSentence) (Species X pairs) :=
      ⟨⟨fun _ => p, fun a b _ => onesEq a b⟩⟩
    obtain ⟨N,hN⟩ := mem_atTop_sets.mp ((hx oneSentence pairs).mp e)
    obtain ⟨f⟩ := hN (2*N+1) (by omega)
    obtain ⟨m,hm⟩ := pairEven (f (oneType _))
    omega
  · have e : leTypes (Species X pairs) (Species X zeroSentence) :=
      ⟨⟨fun a => (occupied ⟨a⟩).elim, fun a => (occupied ⟨a⟩).elim⟩⟩
    obtain ⟨N,hN⟩ := mem_atTop_sets.mp ((hx pairs zeroSentence).mp e)
    obtain ⟨f⟩ := hN (2*N) (by omega)
    exact noZero (f (makePairs N))
