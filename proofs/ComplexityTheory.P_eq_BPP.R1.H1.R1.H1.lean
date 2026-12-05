import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1

/-!
# Constant-randomness PRG derandomization for `P = BPP` (step R1.H1.R1.H1)

When `p.natDegree = 0`, `p` takes a fixed constant value `c = p.coeff 0` on every input length.
We take `q = C (2 ^ c)` and define `G (u, i)` to extract (and zero-pad) the first `c` little-endian
binary bits of `Computability.encodeNat i`. A four-phase `FinTM2` machine computes `G` in linear
time by skipping the self-delimited first component `u`, copying `c` bits of `encodeNat i` (padding
missing bits with `false`) onto an auxiliary stack, draining any remaining input bits, and emitting
the self-delimited `List Bool` encoding on the output stack. As `i` ranges over `Finset.range (2 ^ c)`,
`G (_, i)` enumerates all `2 ^ c` bitstrings of length `c` bijectively, giving zero fooling error.
-/

namespace ConstantRandomnessPRG

open Turing Computability ComplexityTheory

private def padAux : ℕ → List Bool → List Bool
  | 0, _ => []
  | c + 1, [] => false :: padAux c []
  | c + 1, b :: bs => b :: padAux c bs

private lemma length_padAux (c : ℕ) (bs : List Bool) : (padAux c bs).length = c := by
  induction c generalizing bs with
  | zero => rfl
  | succ c ih =>
    cases bs with
    | nil => simp [padAux, ih]
    | cons b bs => simp [padAux, ih]

private lemma padAux_cons_head (c : ℕ) (bs : List Bool) :
    padAux (c + 1) bs = bs.head?.getD false :: padAux c bs.tail := by
  cases bs <;> rfl

private def gen (c : ℕ) (x : List Bool × ℕ) : List Bool :=
  padAux c (Computability.encodeNat x.2)

private def valOfFn : ∀ {c : ℕ}, (Fin c → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, r =>
    let m := valOfFn (fun j => r j.succ)
    if r 0 then m + m + 1 else m + m

private lemma valOfFn_lt {c : ℕ} (r : Fin c → Bool) : valOfFn r < 2 ^ c := by
  induction c with
  | zero => simp [valOfFn]
  | succ c ih =>
    have hm := ih (fun j => r j.succ)
    dsimp only [valOfFn]
    rw [pow_succ]
    split <;> omega

private lemma valOfFn_injective (c : ℕ) : Function.Injective (valOfFn (c := c)) := by
  induction c with
  | zero =>
    intro r₁ r₂ _
    funext i
    exact Fin.elim0 i
  | succ c ih =>
    intro r₁ r₂ heq
    dsimp only [valOfFn] at heq
    set m₁ := valOfFn (fun j => r₁ j.succ)
    set m₂ := valOfFn (fun j => r₂ j.succ)
    cases h1 : r₁ 0 <;> cases h2 : r₂ 0
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
      have hm : m₁ = m₂ := by omega
      have htail := ih hm
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h1.trans h2.symm
      · intro j
        exact congrFun htail j
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
      omega
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
      omega
    · simp only [h1, h2, ↓reduceIte] at heq
      have hm : m₁ = m₂ := by omega
      have htail := ih hm
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h1.trans h2.symm
      · intro j
        exact congrFun htail j

private lemma padAux_encodeNum_bit0 (c : ℕ) (m : Num) :
    padAux (c + 1) (Computability.encodeNum m.bit0) = false :: padAux c (Computability.encodeNum m) := by
  cases m <;> rfl

private lemma padAux_encodeNum_bit1 (c : ℕ) (m : Num) :
    padAux (c + 1) (Computability.encodeNum m.bit1) = true :: padAux c (Computability.encodeNum m) := by
  cases m <;> rfl

private lemma padAux_encodeNat_valOfFn (c : ℕ) (r : Fin c → Bool) :
    padAux c (Computability.encodeNat (valOfFn r)) = List.ofFn r := by
  induction c with
  | zero => simp [padAux]
  | succ c ih =>
    let r' : Fin c → Bool := fun j => r j.succ
    have ih' := ih r'
    dsimp only [Computability.encodeNat] at ih' ⊢
    cases h0 : r 0
    · have hv : valOfFn r = valOfFn r' + valOfFn r' := by simp [valOfFn, h0, r']
      have hnum : ((valOfFn r : ℕ) : Num) = ((valOfFn r' : ℕ) : Num).bit0 := by
        rw [hv, Nat.cast_add, Num.bit0_of_bit0]
      rw [hnum, padAux_encodeNum_bit0, ih', List.ofFn_succ, h0]
    · have hv : valOfFn r = valOfFn r' + valOfFn r' + 1 := by simp [valOfFn, h0, r']
      have hnum : ((valOfFn r : ℕ) : Num) = ((valOfFn r' : ℕ) : Num).bit1 := by
        rw [hv, Nat.cast_add, Nat.cast_add, Nat.cast_one, Num.bit1_of_bit1]
      rw [hnum, padAux_encodeNum_bit1, ih', List.ofFn_succ, h0]

private lemma image_valOfFn_eq_range (c : ℕ) :
    (Finset.univ : Finset (Fin c → Bool)).image valOfFn = Finset.range (2 ^ c) := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (valOfFn_lt r)
  · rw [Finset.card_image_of_injective _ (valOfFn_injective c), Finset.card_range,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

private lemma filter_gen_card_eq (c : ℕ) (P : List Bool → Bool) :
    ((Finset.range (2 ^ c)).filter (fun i => P (padAux c (Computability.encodeNat i)) = true)).card =
      ((Finset.univ : Finset (Fin c → Bool)).filter (fun r => P (List.ofFn r) = true)).card := by
  rw [← image_valOfFn_eq_range c, Finset.filter_image,
    Finset.card_image_of_injective _ (valOfFn_injective c)]
  congr 1
  ext r
  simp [padAux_encodeNat_valOfFn]

private lemma card_univ_filter_congr {a b : ℕ} (h : a = b) (P : List Bool → Bool) :
    ((Finset.univ : Finset (Fin a → Bool)).filter fun r => P (List.ofFn r) = true).card =
      ((Finset.univ : Finset (Fin b → Bool)).filter fun r => P (List.ofFn r) = true).card := by
  subst h
  rfl

private lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {d : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = d) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = d := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private theorem isPolyTime_gen (c : ℕ) : IsPolyTime (gen c) := by
  let Γ : Fin 3 → Type := fun _ => Bool
  let σ := Fin (c + 1) × Option Bool
  let prog : Fin 4 → TM2.Stmt Γ (Fin 4) σ := fun q =>
    if q = 0 then
      .pop 0 (fun v o => (v.1, o)) <|
        .branch (fun v => v.2 == some true)
          (.pop 0 (fun v o => (v.1, o)) <| .goto fun _ => 0)
          (.goto fun _ => 1)
    else if q = 1 then
      .branch (fun v => decide (v.1.val < c))
        (.pop 0 (fun v o => (v.1, o)) <|
          .push 2 (fun v => v.2.getD false) <|
            .load (fun v => (⟨min (v.1.val + 1) c, by omega⟩, v.2)) <|
              .goto fun _ => 1)
        (.goto fun _ => 2)
    else if q = 2 then
      .pop 0 (fun v o => (v.1, o)) <|
        .branch (fun v => v.2.isSome)
          (.goto fun _ => 2)
          (.goto fun _ => 3)
    else
      .pop 2 (fun v o => (v.1, o)) <|
        .branch (fun v => v.2.isSome)
          (.push 1 (fun _ => false) <|
            .push 1 (fun v => v.2.getD false) <|
              .push 1 (fun _ => true) <|
                .goto fun _ => 3)
          (.load (fun _ => (0, none)) <| .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 1
      Γ := Γ
      Λ := Fin 4
      main := 0
      σ := σ
      initialState := (0, none)
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := prog }
  let mk (s₀ s₁ s₂ : List Bool) : ∀ k : Fin 3, List (Γ k) := fun k =>
    if k = 0 then s₀ else if k = 1 then s₁ else s₂
  have upd0 (s₀ s₁ s₂ s₀' : List Bool) : Function.update (mk s₀ s₁ s₂) 0 s₀' = mk s₀' s₁ s₂ := by
    funext k; fin_cases k <;> rfl
  have upd1 (s₀ s₁ s₂ s₁' : List Bool) : Function.update (mk s₀ s₁ s₂) 1 s₁' = mk s₀ s₁' s₂ := by
    funext k; fin_cases k <;> rfl
  have upd2 (s₀ s₁ s₂ s₂' : List Bool) : Function.update (mk s₀ s₁ s₂) 2 s₂' = mk s₀ s₁ s₂' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 4)) (j : Fin (c + 1)) (o : Option Bool) (s₀ s₁ s₂ : List Bool) : N.Cfg :=
    ⟨l, (j, o), mk s₀ s₁ s₂⟩
  have step_skip_false (o : Option Bool) (rest : List Bool) :
      N.step (cfg (some 0) 0 o (false :: rest) [] []) = some (cfg (some 1) 0 (some false) rest [] []) := by
    have hstk : Function.update (fun k : Fin 3 => if k = 0 then false :: rest else []) 0 rest =
        (fun k => if k = 0 then rest else []) := by
      funext k; fin_cases k <;> rfl
    show some (TM2.stepAux (prog 0) (0, o) (mk (false :: rest) [] [])) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, cfg, hstk]
    rfl
  have step_skip_true (o : Option Bool) (b : Bool) (rest : List Bool) :
      N.step (cfg (some 0) 0 o (true :: b :: rest) [] []) = some (cfg (some 0) 0 (some b) rest [] []) := by
    have hstk : Function.update (fun k : Fin 3 => if k = 0 then true :: b :: rest else []) 0 rest =
        (fun k => if k = 0 then rest else []) := by
      funext k; fin_cases k <;> rfl
    show some (TM2.stepAux (prog 0) (0, o) (mk (true :: b :: rest) [] [])) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, cfg, hstk]
    rfl
  have skip_run (s rest : List Bool) (o : Option Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) 0 o (BitstringEncoding.delimit s ++ rest) [] [])) =
        some (cfg (some 1) 0 (some false) rest [] []) := by
    induction s generalizing o with
    | nil => exact rIn_single (step_skip_false o rest)
    | cons b s ih =>
      have h1 := rIn_single (step_skip_true o b (BitstringEncoding.delimit s ++ rest))
      have h2 := ih (some b)
      simpa [BitstringEncoding.delimit, Nat.add_comm] using rIn_trans h1 h2
  have step_read_done (o : Option Bool) (s₀ s₂ : List Bool) :
      N.step (cfg (some 1) ⟨c, Nat.lt_succ_self c⟩ o s₀ [] s₂) =
        some (cfg (some 2) ⟨c, Nat.lt_succ_self c⟩ o s₀ [] s₂) := by
    show some (TM2.stepAux (prog 1) (⟨c, Nat.lt_succ_self c⟩, o) (mk s₀ [] s₂)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, cfg]
    rfl
  have step_read_lt {j : ℕ} (hj : j < c) (o : Option Bool) (s₀ s₂ : List Bool) :
      N.step (cfg (some 1) ⟨j, by omega⟩ o s₀ [] s₂) =
        some (cfg (some 1) ⟨j + 1, by omega⟩ s₀.head? s₀.tail [] (s₀.head?.getD false :: s₂)) := by
    show some (TM2.stepAux (prog 1) (⟨j, by omega⟩, o) (mk s₀ [] s₂)) = _
    dsimp only [prog]
    cases s₀ with
    | nil =>
      simp [TM2.stepAux, hj, mk, upd0, upd2, cfg]
      rfl
    | cons b bs =>
      simp [TM2.stepAux, hj, mk, upd0, upd2, cfg]
      rfl
  have read_run (m : ℕ) (hm : m ≤ c) (o : Option Bool) (bs acc : List Bool) :
      ∃ k ≤ m + 1, ∃ o' : Option Bool,
        (flip bind N.step)^[k] (some (cfg (some 1) ⟨c - m, by omega⟩ o bs [] acc)) =
          some (cfg (some 2) ⟨c, Nat.lt_succ_self c⟩ o' (bs.drop m) [] ((padAux m bs).reverse ++ acc)) := by
    induction m generalizing o bs acc with
    | zero =>
      obtain ⟨k, hk, h⟩ := rIn_single (step_read_done o bs acc)
      refine ⟨k, hk, o, ?_⟩
      simpa [padAux] using h
    | succ m ih =>
      have hj : c - (m + 1) < c := by omega
      have h1 := rIn_single (step_read_lt hj o bs acc)
      have hidx : c - (m + 1) + 1 = c - m := by omega
      have h1' : ∃ k ≤ 1, (flip bind N.step)^[k] (some (cfg (some 1) ⟨c - (m + 1), by omega⟩ o bs [] acc)) =
          some (cfg (some 1) ⟨c - m, by omega⟩ bs.head? bs.tail [] (bs.head?.getD false :: acc)) := by
        simpa only [hidx] using h1
      obtain ⟨k₂, hk₂, o', h2⟩ := ih (by omega) bs.head? bs.tail (bs.head?.getD false :: acc)
      obtain ⟨k, hk, htot⟩ := rIn_trans h1' ⟨k₂, hk₂, h2⟩
      refine ⟨k, by omega, o', ?_⟩
      have hdrop : bs.tail.drop m = bs.drop (m + 1) := by cases bs <;> simp
      have hpad : (padAux m bs.tail).reverse ++ (bs.head?.getD false :: acc) =
          (padAux (m + 1) bs).reverse ++ acc := by
        rw [padAux_cons_head m bs, List.reverse_cons, List.append_assoc, List.singleton_append]
      simpa only [hdrop, hpad] using htot
  have step_drain_cons (j : Fin (c + 1)) (o : Option Bool) (b : Bool) (rest s₂ : List Bool) :
      N.step (cfg (some 2) j o (b :: rest) [] s₂) = some (cfg (some 2) j (some b) rest [] s₂) := by
    show some (TM2.stepAux (prog 2) (j, o) (mk (b :: rest) [] s₂)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd0, cfg]
    rfl
  have step_drain_nil (j : Fin (c + 1)) (o : Option Bool) (s₂ : List Bool) :
      N.step (cfg (some 2) j o [] [] s₂) = some (cfg (some 3) j none [] [] s₂) := by
    show some (TM2.stepAux (prog 2) (j, o) (mk [] [] s₂)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd0, cfg]
    rfl
  have drain_run (rem : List Bool) (j : Fin (c + 1)) (o : Option Bool) (s₂ : List Bool) :
      ∃ k ≤ rem.length + 1, (flip bind N.step)^[k] (some (cfg (some 2) j o rem [] s₂)) =
        some (cfg (some 3) j none [] [] s₂) := by
    induction rem generalizing o with
    | nil => exact rIn_single (step_drain_nil j o s₂)
    | cons b rem ih =>
      simpa [Nat.add_comm] using rIn_trans (rIn_single (step_drain_cons j o b rem s₂)) (ih (some b))
  have step_emit_cons (j : Fin (c + 1)) (o : Option Bool) (b : Bool) (rest out : List Bool) :
      N.step (cfg (some 3) j o [] out (b :: rest)) =
        some (cfg (some 3) j (some b) [] (true :: b :: false :: out) rest) := by
    show some (TM2.stepAux (prog 3) (j, o) (mk [] out (b :: rest))) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd1, upd2, cfg]
    rfl
  have step_emit_nil (j : Fin (c + 1)) (o : Option Bool) (out : List Bool) :
      N.step (cfg (some 3) j o [] out []) = some (cfg none 0 none [] out []) := by
    show some (TM2.stepAux (prog 3) (j, o) (mk [] out [])) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd2, cfg]
    rfl
  have emit_run (a out : List Bool) (j : Fin (c + 1)) (o : Option Bool) :
      ∃ k ≤ a.length + 1, (flip bind N.step)^[k] (some (cfg (some 3) j o [] out a)) =
        some (cfg none 0 none [] (((a.reverse.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten ++ out) []) := by
    induction a generalizing out o with
    | nil =>
      simpa using rIn_single (step_emit_nil j o out)
    | cons b a ih =>
      have h1 := rIn_single (step_emit_cons j o b a out)
      have h2 := ih (true :: b :: false :: out) (some b)
      obtain ⟨k, hk, htot⟩ := rIn_trans h1 h2
      refine ⟨k, by simpa [Nat.add_comm] using hk, ?_⟩
      have hdel : true :: b :: false :: out =
          BitstringEncoding.delimit (BitstringEncoding.bitEncode b) ++ out := rfl
      rw [hdel] at htot
      simpa [List.reverse_cons, List.append_assoc] using htot
  have init_eq (l : List Bool) : initList N l = cfg (some 0) 0 none l [] [] := by
    simp only [initList, cfg, N]
    congr 1
    funext k
    fin_cases k <;> rfl
  have halt_eq (out : List Bool) : cfg none 0 none [] out [] = haltList N out := by
    simp only [haltList, cfg, N]
    congr 1
    funext k
    fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + Polynomial.C (2 * c + 4)
            outputsFun := fun x => ?_ }⟩
  set s := BitstringEncoding.bitEncode x.1
  set bs := Computability.encodeNat x.2
  have henc : (BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode x =
      BitstringEncoding.delimit s ++ bs := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode x) =
      BitstringEncoding.delimit s ++ bs := by
    rw [henc]; exact List.map_id _
  have hout : List.map ((Equiv.refl Bool : N.Γ N.k₁ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := List Bool)).encode (gen c x)) =
      ((gen c x |>.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten := by
    exact List.map_id _
  have hrun : ∃ k ≤ (s.length + 1) + (c + 1) + ((bs.drop c).length + 1) + ((padAux c bs).reverse.length + 1),
      (flip bind N.step)^[k] (some (initList N (BitstringEncoding.delimit s ++ bs))) =
        some (haltList N (((padAux c bs).map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten) := by
    have h1 := skip_run s bs none
    obtain ⟨k₂, hk₂, o', h2⟩ := read_run c le_rfl (some false) bs []
    have h0eq : (⟨c - c, by omega⟩ : Fin (c + 1)) = 0 := by ext; simp
    rw [h0eq, List.append_nil] at h2
    have h3 := drain_run (bs.drop c) ⟨c, Nat.lt_succ_self c⟩ o' (padAux c bs).reverse
    have h4 := emit_run (padAux c bs).reverse [] ⟨c, Nat.lt_succ_self c⟩ none
    simp only [List.reverse_reverse, List.append_nil] at h4
    have htot := rIn_trans (rIn_trans (rIn_trans h1 ⟨k₂, hk₂, h2⟩) h3) h4
    rwa [← init_eq, halt_eq] at htot
  have hlen_in : ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode x).length =
      2 * s.length + 1 + bs.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hdrop_le : (bs.drop c).length ≤ bs.length := by simp
  have hrev_len : (padAux c bs).reverse.length = c := by
    rw [List.length_reverse, length_padAux]
  have hbound : (s.length + 1) + (c + 1) + ((bs.drop c).length + 1) + ((padAux c bs).reverse.length + 1) ≤
      (Polynomial.X + Polynomial.C (2 * c + 4)).eval
        ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode x).length := by
    rw [hlen_in, hrev_len]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hfinal := rIn_mono hrun hbound
  have key : ∀ (lin lout : List Bool),
      lin = BitstringEncoding.delimit s ++ bs →
      lout = (((padAux c bs).map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten →
      TM2OutputsInTime N lin (some lout)
        ((Polynomial.X + Polynomial.C (2 * c + 4)).eval
          ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode x).length) := by
    rintro lin lout rfl rfl
    exact Classical.choice (by
      obtain ⟨k, hle, he⟩ := hfinal
      exact ⟨⟨⟨k, he⟩, hle⟩⟩)
  exact key _ _ hin hout

end ConstantRandomnessPRG

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H1 := by
  intro p R hc _
  let c : ℕ := p.coeff 0
  have hp_eq : ∀ n : ℕ, p.eval n = c := by
    intro n
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc, Polynomial.eval_C]
  refine ⟨Polynomial.C (2 ^ c), ConstantRandomnessPRG.gen c,
    ConstantRandomnessPRG.isPolyTime_gen c, ?_⟩
  intro x
  simp only [Polynomial.eval_C]
  refine ⟨by positivity, ?_, ?_⟩
  · intro i _
    rw [hp_eq x.length]
    exact ConstantRandomnessPRG.length_padAux c (Computability.encodeNat i)
  · have hcard :
        ((Finset.range (2 ^ c)).filter
          fun i => R (x, ConstantRandomnessPRG.gen c (List.replicate x.length false, i)) = true).card =
        ((Finset.univ : Finset (Fin (p.eval x.length) → Bool)).filter
          fun r => R (x, List.ofFn r) = true).card := by
      have h1 : ((Finset.range (2 ^ c)).filter
            fun i => R (x, ConstantRandomnessPRG.gen c (List.replicate x.length false, i)) = true) =
          ((Finset.range (2 ^ c)).filter
            fun i => R (x, ConstantRandomnessPRG.padAux c (Computability.encodeNat i)) = true) := rfl
      rw [h1, ConstantRandomnessPRG.filter_gen_card_eq c (fun w => R (x, w))]
      exact ConstantRandomnessPRG.card_univ_filter_congr (hp_eq x.length).symm (fun w => R (x, w))
    rw [hcard]
    have hpow : ((2 ^ c : ℕ) : ℚ) = (2 : ℚ) ^ p.eval x.length := by
      rw [hp_eq x.length]
      push_cast
      rfl
    rw [hpow, sub_self, abs_zero]
    norm_num
