import OMAStatements.S_oeis_a222763

namespace OMA.A222763Aux

def decode (b : Bool) : List ℕ → List Bool
  | [] => []
  | x :: xs => List.replicate x b ++ decode (!b) xs

def runAux (b : Bool) (k : ℕ) : List Bool → List ℕ
  | [] => [k]
  | c :: w => if b = c then runAux b (k+1) w else k :: runAux c 1 w

def encode : List Bool → List ℕ
  | [] => []
  | b :: w => runAux b 1 w

theorem decode_runAux (b : Bool) (k : ℕ) (w : List Bool) :
    decode b (runAux b k w) = List.replicate k b ++ w := by
  induction w generalizing b k with
  | nil => simp [runAux, decode]
  | cons c w ih =>
    by_cases h : b = c
    · subst c
      simpa [runAux, List.replicate_add, List.append_assoc] using ih b (k+1)
    · have hc : (!b) = c := by cases b <;> cases c <;> simp_all
      simp [runAux, h, decode, hc, ih]

theorem decode_encode {b : Bool} {w : List Bool} (h : w.head? = some b) :
    decode b (encode w) = w := by
  cases w with
  | nil => simp at h
  | cons c w => simp [encode, ← (by simpa using h : c = b), decode_runAux]

theorem runAux_pos (b : Bool) (k : ℕ) (hk : 0 < k) (w : List Bool) :
    ∀ x ∈ runAux b k w, 0 < x := by
  induction w generalizing b k with
  | nil => simpa [runAux] using hk
  | cons c w ih =>
    by_cases h : b = c
    · simpa [runAux, h] using ih b (k+1) (by omega)
    · simpa [runAux,h,hk] using ih c 1 (by omega)

theorem encode_pos (w : List Bool) : ∀ x ∈ encode w, 0 < x := by
  cases w with
  | nil => simp [encode]
  | cons b w => exact runAux_pos b 1 (by omega) w

theorem decode_length (b : Bool) (p : List ℕ) : (decode b p).length = p.sum := by
  induction p generalizing b with
  | nil => simp [decode]
  | cons x p ih => simp [decode, ih]

theorem encode_sum (w : List Bool) : (encode w).sum = w.length := by
  cases w with
  | nil => rfl
  | cons b w =>
    rw [← decode_length b, decode_encode (b:=b) (by rfl)]

theorem runAux_replicate (b : Bool) (m k : ℕ) (w : List Bool) :
    runAux b k (List.replicate m b ++ w) = runAux b (k+m) w := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, runAux, ih]
    congr 1
    omega

theorem runAux_decode (b : Bool) (k : ℕ) (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) :
    runAux b k (decode (!b) p) = k :: p := by
  induction p generalizing b k with
  | nil => rfl
  | cons x p ih =>
    have h : 0 < x := hp x (by simp)
    have hp' : ∀ y ∈ p, 0 < y := fun y hy => hp y (by simp [hy])
    cases x with
    | zero => omega
    | succ x =>
      simp [decode, List.replicate_succ, runAux, runAux_replicate, Nat.add_comm,
        ← ih (!b) (x+1) hp']

theorem encode_decode {b : Bool} {p : List ℕ} (h : ∀ x ∈ p, 0 < x) :
    encode (decode b p) = p := by
  cases p with
  | nil => rfl
  | cons x p =>
    have hx := h x (by simp)
    have hp' : ∀ y ∈ p, 0 < y := fun y hy => h y (by simp [hy])
    cases x with
    | zero => omega
    | succ x =>
      simp [decode, List.replicate_succ, encode, runAux_replicate, runAux_decode b _ _ hp',
        Nat.add_comm]

theorem decode_head (b : Bool) (p : List ℕ) (hn : p ≠ [])
    (hp : ∀ x ∈ p, 0 < x) : (decode b p).head? = some b := by
  cases p with
  | nil => contradiction
  | cons x p =>
    have hx := hp x (by simp)
    cases x with
    | zero => omega
    | succ x => simp [decode, List.replicate_succ]

theorem decode_last (b : Bool) (p : List ℕ) (hn : p ≠ [])
    (hp : ∀ x ∈ p, 0 < x) :
    (decode b p).getLast? = some (if p.length % 2 = 1 then b else !b) := by
  induction p generalizing b with
  | nil => contradiction
  | cons x p ih =>
    have hx := hp x (by simp)
    have hp' : ∀ y ∈ p, 0 < y := fun y hy => hp y (by simp [hy])
    by_cases h : p = []
    · subst p
      simp [decode, List.getLast?_replicate, Nat.ne_of_gt hx]
    · have ht := ih (!b) h hp'
      simp only [decode, List.getLast?_append, ht, Option.some_or, List.length_cons]
      by_cases hpar : p.length % 2 = 1
      · simp [hpar, show ¬(p.length + 1) % 2 = 1 by omega]
      · simp [hpar, show (p.length + 1) % 2 = 1 by omega]

theorem decode_ends {b : Bool} {p : List ℕ} (hp : ∀ x ∈ p, 0 < x)
    (hodd : p.length % 2 = 1) :
    (decode b p).head? = some b ∧ (decode b p).getLast? = some b := by
  have hn : p ≠ [] := by rintro rfl; simp at hodd
  exact ⟨decode_head b p hn hp, by simpa [hodd] using decode_last b p hn hp⟩

theorem encode_odd {b : Bool} {w : List Bool} (hh : w.head? = some b)
    (hl : w.getLast? = some b) : (encode w).length % 2 = 1 := by
  have hn : encode w ≠ [] := by
    intro h
    have he := decode_encode hh
    rw [h] at he
    change [] = w at he
    subst w
    simp at hh
  have he := decode_last b (encode w) hn (encode_pos w)
  rw [decode_encode hh, hl] at he
  by_contra h
  cases b <;> simp_all

end OMA.A222763Aux

namespace OMA.A222763Aux
open OMA.S_oeis_a222763

def paintTail (b : Bool) : List Bool → List Bool
  | [] => []
  | e :: es => (b != e) :: paintTail (b != e) es

theorem paint_edges (b : Bool) (xs : List Bool) :
    paintTail b (edgeChanges (b :: xs)) = xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    change (b != (b != c)) :: paintTail (b != (b != c)) (edgeChanges (c :: cs)) = c :: cs
    have h : (b != (b != c)) = c := by cases b <;> cases c <;> decide
    rw [h, ih]

theorem edges_paint (b : Bool) (es : List Bool) :
    edgeChanges (b :: paintTail b es) = es := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    change (b != (b != e)) :: edgeChanges ((b != e) :: paintTail (b != e) es) = e :: es
    have h : (b != (b != e)) = e := by cases b <;> cases e <;> decide
    rw [h, ih]

def padded : List Bool → List Bool
  | [] => [false]
  | b :: t => false :: (edgeChanges (b :: t) ++ [false])

theorem padded_length (w : List Bool) : (padded w).length = w.length + 1 := by
  cases w with
  | nil => rfl
  | cons b t => simp [padded, edgeChanges]

theorem padded_ends (w : List Bool) :
    (padded w).head? = some false ∧ (padded w).getLast? = some false := by
  cases w with
  | nil => decide
  | cons b t =>
    constructor
    · rfl
    · exact List.getLast?_eq_some_iff.mpr ⟨false :: edgeChanges (b :: t), rfl⟩

theorem padded_inj {w v : List Bool} (hw : w.head? ≠ some true)
    (hv : v.head? ≠ some true) (h : padded w = padded v) : w = v := by
  have hl := congrArg List.length h
  simp only [padded_length] at hl
  cases w with
  | nil => simpa using hl.symm
  | cons b t =>
    cases v with
    | nil => simp at hl
    | cons c u =>
      cases b <;> cases c <;> simp_all only [List.head?_cons, ne_eq, not_true_eq_false,
        not_false_eq_true, List.cons.injEq, true_and]
      have he : edgeChanges (false :: t) = edgeChanges (false :: u) := by simpa [padded] using h
      simpa only [paint_edges] using congrArg (paintTail false) he

theorem padded_surj {u : List Bool} (hf : u.head? = some false)
    (hl : u.getLast? = some false) :
    ∃ w, w.head? ≠ some true ∧ padded w = u := by
  cases u with
  | nil => simp at hf
  | cons b xs =>
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst b
    cases xs with
    | nil => exact ⟨[], by decide, rfl⟩
    | cons d ds =>
      have h : (d :: ds).getLast? = some false := hl
      obtain ⟨es, he⟩ := List.getLast?_eq_some_iff.mp h
      exact ⟨false :: paintTail false es, by simp, by simp [padded, edges_paint, he]⟩

theorem zip_extra (a b : List Bool) (h : a.length = b.length) :
    List.zipWith (· || ·) (a ++ [false]) b = List.zipWith (· || ·) a b := by
  simpa using (List.zipWith_append (f := (· || ·)) (l₁' := [false]) (l₂' := []) h)

theorem padded_hits (w : List Bool) :
    (List.zipWith (· || ·) (padded w) (padded w).tail).count true = marked w := by
  cases w with
  | nil => rfl
  | cons b t =>
    unfold marked
    let e := edgeChanges (b :: t)
    change (List.zipWith (· || ·) ((false :: e) ++ [false]) (e ++ [false])).count true = _
    rw [zip_extra _ _ (by simp)]

end OMA.A222763Aux

namespace OMA.A222763Aux

open OMA.S_oeis_a222763

theorem alternate_parity (p : List ℕ) : alternate p % 2 = (p.sum : ℤ) % 2 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [alternate, List.sum_cons, Nat.cast_add]
    omega

theorem comps_odd {n : ℕ} (c : Comps n) : c.val.length % 2 = 1 := by
  have h := alternate_parity c.val
  rw [c.property.2.2, c.property.2.1] at h
  omega

end OMA.A222763Aux

namespace OMA.A222763Aux
open OMA.S_oeis_a222763

def edgeCount (b : Bool) (w : List Bool) : ℕ :=
  (List.zipWith (· || ·) (b :: w) w).count true

theorem count_cons (b c : Bool) (w : List Bool) :
    edgeCount b (c :: w) = (if b || c then 1 else 0) + edgeCount c w := by
  cases b <;> cases c <;> simp [edgeCount, Nat.add_comm]

theorem count_zero_run (k : ℕ) (w : List Bool) :
    edgeCount false (List.replicate k false ++ w) = edgeCount false w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, count_cons, ih]

theorem count_one_run (k : ℕ) (w : List Bool) (b : Bool) :
    edgeCount b (List.replicate (k+1) true ++ w) = k+1 + edgeCount true w := by
  induction k generalizing b with
  | zero => simp [List.replicate_succ, count_cons]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, count_cons, ih]
    simp
    omega

theorem count_ends (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) (ho : p.length % 2 = 1) :
    edgeCount true (decode false p) = 1 + edgeCount false (decode false p) := by
  have hhead := (decode_ends (b := false) hp ho).1
  cases hh : decode false p with
  | nil => simp [hh] at hhead
  | cons c w =>
    simp [hh] at hhead
    subst c
    simp [count_cons]

theorem count_runs (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) (ho : p.length % 2 = 1) :
    2 * (edgeCount false (decode false p) : ℤ) =
      (p.sum : ℤ) - alternate p + (p.length : ℤ) - 1 := by
  induction p using List.twoStepInduction with
  | nil => simp at ho
  | singleton x =>
    simp only [decode, count_zero_run]
    simp [alternate, edgeCount]
  | cons_cons x y p ih _ =>
    have hy : 0 < y := hp y (by simp)
    have hp' : ∀ z ∈ p, 0 < z := fun z hz => hp z (by simp [hz])
    simp only [List.length_cons] at ho
    have ho' : p.length % 2 = 1 := by omega
    have hh := ih hp' ho'
    cases y with
    | zero => omega
    | succ y =>
      simp only [decode, Bool.not_false, Bool.not_true, count_zero_run, count_one_run,
        count_ends p hp' ho', List.sum_cons, List.length_cons, alternate, Nat.cast_add,
        Nat.cast_succ]
      omega

theorem run_identity (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) (ho : p.length % 2 = 1) :
    2 * ((List.zipWith (· || ·) (decode false p) (decode false p).tail).count true : ℤ) =
      (p.sum : ℤ) - alternate p + (p.length : ℤ) - 1 := by
  have hh := count_runs p hp ho
  have hhead := (decode_ends (b := false) hp ho).1
  cases h : decode false p with
  | nil => simp [h] at hhead
  | cons b w =>
    simp [h] at hhead
    subst b
    simpa [h, count_cons, edgeCount] using hh

end OMA.A222763Aux

namespace OMA.A222763Aux
open OMA.S_oeis_a222763

/-- On a padded edge word, the balance condition on the composition
is exactly the required number of marked cells. -/
theorem encode_condition (n : ℕ) (w : List Bool) (hw : w.length = 2*n) :
    alternate (encode (padded w)) = ((encode (padded w)).length : ℤ) ↔ marked w = n := by
  let p := encode (padded w)
  have ⟨hf, hl⟩ := padded_ends w
  have hsum : p.sum = 2*n+1 := by simp [p, encode_sum, padded_length, hw]
  have h := run_identity p (encode_pos _) (encode_odd hf hl)
  change 2 * ((List.zipWith (· || ·) (decode false p) (decode false p).tail).count true : ℤ) = _ at h
  have hd : decode false p = padded w := decode_encode hf
  rw [hd, padded_hits, hsum] at h
  change alternate p = (p.length : ℤ) ↔ marked w = n
  omega

def toComps (n : ℕ) (w : Arrays n) : Comps n :=
  ⟨encode (padded w.val), encode_pos _, by rw [encode_sum, padded_length, w.property.1],
    (encode_condition n w.val w.property.1).mpr w.property.2.2⟩

theorem toComps_bijective (n : ℕ) : Function.Bijective (toComps n) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply padded_inj a.property.2.1 b.property.2.1
    have h : encode (padded a.val) = encode (padded b.val) := congrArg Subtype.val he
    simpa only [decode_encode (padded_ends a.val).1, decode_encode (padded_ends b.val).1]
      using congrArg (decode false) h
  · intro p
    obtain ⟨hf, hl⟩ := decode_ends (b := false) p.property.1 (comps_odd p)
    obtain ⟨w, hw, hd⟩ := padded_surj hf hl
    have hlen := congrArg List.length hd
    rw [padded_length, decode_length, p.property.2.1] at hlen
    have hwlen : w.length = 2*n := by omega
    have he : encode (padded w) = p.val := by rw [hd, encode_decode p.property.1]
    have hmark : marked w = n :=
      (encode_condition n w hwlen).mp (by rw [he]; exact p.property.2.2)
    exact ⟨⟨w, hwlen, hw, hmark⟩, Subtype.ext he⟩

end OMA.A222763Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a222763.main := by
  intro n
  exact Nat.card_congr (Equiv.ofBijective _ (OMA.A222763Aux.toComps_bijective n))
