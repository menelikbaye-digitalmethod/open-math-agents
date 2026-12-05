import OMAStatements.S_oeis_a287525

/-!
# Proof of binary replacement lengths in A287525

We prove `OMA.S_oeis_a287525.main`: for every natural number `n`, the length of
`word n` equals `reference n`.

The proof uses a six-block decomposition of `word n` for `n >= 1`:
- `Z = [false, false]`
- `A = [true]`
- `B = [true, false]`
- `C = [true, false, false]`
- `D = [true, false, false, false]`
- `E = [true, false, false, false, false, false]`

Because `rewrite (u ++ true :: v) = rewrite u ++ rewrite (true :: v)` for all
`u` and `v`, the rewrite rule acts locally on valid block sequences with
one-block lookahead, yielding an exact linear recurrence on block counts that
implies the fifth-order recurrence of `reference`.
-/

namespace OMA.S_oeis_a287525

private theorem rewrite_append_true : ∀ u v : List Bool,
    rewrite (u ++ true :: v) = rewrite u ++ rewrite (true :: v)
  | [], _ => by simp [rewrite]
  | [false], _ => by simp [rewrite]
  | [true], _ => by simp [rewrite]
  | false :: false :: u, v => by
      simp [rewrite, rewrite_append_true u v]
  | true :: false :: u, v => by
      simp [rewrite, rewrite_append_true u v]
  | false :: true :: u, v => by
      have ih := rewrite_append_true (true :: u) v
      simpa [rewrite] using ih
  | true :: true :: u, v => by
      have ih := rewrite_append_true (true :: u) v
      simpa [rewrite] using ih

private inductive Blk
  | Z
  | A
  | B
  | C
  | D
  | E
  deriving DecidableEq

private def decodeBlk : Blk → List Bool
  | Blk.Z => [false, false]
  | Blk.A => [true]
  | Blk.B => [true, false]
  | Blk.C => [true, false, false]
  | Blk.D => [true, false, false, false]
  | Blk.E => [true, false, false, false, false, false]

private def decode (xs : List Blk) : List Bool :=
  xs.flatMap decodeBlk

private def stepAux : List Blk → List Blk
  | [] => []
  | [Blk.D] => [Blk.A, Blk.D]
  | Blk.Z :: rest => Blk.D :: stepAux rest
  | Blk.A :: rest => Blk.C :: stepAux rest
  | Blk.B :: rest => Blk.C :: stepAux rest
  | Blk.C :: Blk.A :: rest => Blk.B :: stepAux (Blk.A :: rest)
  | Blk.C :: y :: rest => Blk.D :: stepAux (y :: rest)
  | Blk.D :: y :: rest => Blk.A :: Blk.E :: stepAux (y :: rest)
  | Blk.E :: Blk.A :: rest => Blk.A :: Blk.D :: Blk.D :: stepAux (Blk.A :: rest)
  | Blk.E :: y :: rest => Blk.A :: Blk.D :: Blk.E :: stepAux (y :: rest)
  | _ => []

private def step : List Blk → List Blk
  | Blk.D :: rest => Blk.Z :: stepAux (Blk.D :: rest)
  | xs => stepAux xs

private def adj : Blk → Blk → Prop
  | Blk.Z, Blk.A => True
  | Blk.A, Blk.D | Blk.A, Blk.E => True
  | Blk.B, Blk.C => True
  | Blk.C, Blk.A | Blk.C, Blk.B => True
  | Blk.D, Blk.C | Blk.D, Blk.D | Blk.D, Blk.E => True
  | Blk.E, Blk.A | Blk.E, Blk.B | Blk.E, Blk.C | Blk.E, Blk.D => True
  | _, _ => False

private def ValidAux : List Blk → Prop
  | [Blk.D] => True
  | Blk.B :: Blk.C :: Blk.A :: rest => ValidAux (Blk.C :: Blk.A :: rest)
  | Blk.B :: _ => False
  | x :: y :: rest => adj x y ∧ ValidAux (y :: rest)
  | _ => False

private def Valid : List Blk → Prop
  | Blk.Z :: rest => ValidAux (Blk.Z :: rest)
  | Blk.D :: rest => ValidAux (Blk.D :: rest)
  | _ => False

private def leadZero : List Blk → List Bool
  | Blk.B :: _ | Blk.C :: _ | Blk.D :: _ | Blk.E :: _ => [false, false]
  | _ => []

private theorem decode_cons_true (b : Blk) (hb : b ≠ Blk.Z) (rest : List Blk) :
    ∃ t, decode (b :: rest) = true :: t := by
  cases b with
  | Z => exact (hb rfl).elim
  | A => exact ⟨decode rest, rfl⟩
  | B => exact ⟨false :: decode rest, rfl⟩
  | C => exact ⟨false :: false :: decode rest, rfl⟩
  | D => exact ⟨false :: false :: false :: decode rest, rfl⟩
  | E => exact ⟨false :: false :: false :: false :: false :: decode rest, rfl⟩

private theorem rewrite_decode_cons (a b : Blk) (hb : b ≠ Blk.Z) (rest : List Blk) :
    rewrite (decode (a :: b :: rest)) =
      rewrite (decodeBlk a) ++ rewrite (decode (b :: rest)) := by
  rcases decode_cons_true b hb rest with ⟨t, ht⟩
  change rewrite (decodeBlk a ++ decode (b :: rest)) = _
  rw [ht, rewrite_append_true]

private theorem rewrite_decode_stepAux : ∀ xs : List Blk, ValidAux xs →
    rewrite (decode xs) = leadZero xs ++ decode (stepAux xs)
  | [Blk.D], _ => by
      simp [decode, decodeBlk, rewrite, leadZero, stepAux]
  | Blk.B :: Blk.C :: Blk.A :: rest, h => by
      have ih := rewrite_decode_stepAux (Blk.C :: Blk.A :: rest) h
      rw [rewrite_decode_cons Blk.B Blk.C (by decide) (Blk.A :: rest), ih]
      simp [decode, decodeBlk, rewrite, leadZero, stepAux]
  | Blk.Z :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | A =>
          have ih := rewrite_decode_stepAux (Blk.A :: rest) hv
          rw [rewrite_decode_cons Blk.Z Blk.A (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | _ => simp [adj] at hadj
  | Blk.A :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | D =>
          have ih := rewrite_decode_stepAux (Blk.D :: rest) hv
          rw [rewrite_decode_cons Blk.A Blk.D (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | E =>
          have ih := rewrite_decode_stepAux (Blk.E :: rest) hv
          rw [rewrite_decode_cons Blk.A Blk.E (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | _ => simp [adj] at hadj
  | Blk.C :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | A =>
          have ih := rewrite_decode_stepAux (Blk.A :: rest) hv
          rw [rewrite_decode_cons Blk.C Blk.A (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | B =>
          have ih := rewrite_decode_stepAux (Blk.B :: rest) hv
          rw [rewrite_decode_cons Blk.C Blk.B (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | _ => simp [adj] at hadj
  | Blk.D :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | C =>
          have ih := rewrite_decode_stepAux (Blk.C :: rest) hv
          rw [rewrite_decode_cons Blk.D Blk.C (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | D =>
          have ih := rewrite_decode_stepAux (Blk.D :: rest) hv
          rw [rewrite_decode_cons Blk.D Blk.D (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | E =>
          have ih := rewrite_decode_stepAux (Blk.E :: rest) hv
          rw [rewrite_decode_cons Blk.D Blk.E (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | _ => simp [adj] at hadj
  | Blk.E :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | A =>
          have ih := rewrite_decode_stepAux (Blk.A :: rest) hv
          rw [rewrite_decode_cons Blk.E Blk.A (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | B =>
          have ih := rewrite_decode_stepAux (Blk.B :: rest) hv
          rw [rewrite_decode_cons Blk.E Blk.B (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | C =>
          have ih := rewrite_decode_stepAux (Blk.C :: rest) hv
          rw [rewrite_decode_cons Blk.E Blk.C (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | D =>
          have ih := rewrite_decode_stepAux (Blk.D :: rest) hv
          rw [rewrite_decode_cons Blk.E Blk.D (by decide) rest, ih]
          simp [decode, decodeBlk, rewrite, leadZero, stepAux]
      | _ => simp [adj] at hadj
  | [], h => by simp [ValidAux] at h
  | [Blk.Z], h | [Blk.A], h | [Blk.B], h | [Blk.C], h | [Blk.E], h => by
      simp [ValidAux] at h
  | Blk.B :: [Blk.C], h => by simp [ValidAux] at h
  | Blk.B :: Blk.Z :: _, h | Blk.B :: Blk.A :: _, h | Blk.B :: Blk.B :: _, h
  | Blk.B :: Blk.D :: _, h | Blk.B :: Blk.E :: _, h => by simp [ValidAux] at h
  | Blk.B :: Blk.C :: Blk.Z :: _, h | Blk.B :: Blk.C :: Blk.B :: _, h
  | Blk.B :: Blk.C :: Blk.C :: _, h | Blk.B :: Blk.C :: Blk.D :: _, h
  | Blk.B :: Blk.C :: Blk.E :: _, h => by simp [ValidAux] at h

private theorem rewrite_decode_step (xs : List Blk) (h : Valid xs) :
    rewrite (decode xs) = decode (step xs) := by
  cases xs with
  | nil => simp [Valid] at h
  | cons x rest =>
      cases x with
      | Z =>
          have h1 := rewrite_decode_stepAux (Blk.Z :: rest) h
          simpa [step, leadZero] using h1
      | D =>
          have h1 := rewrite_decode_stepAux (Blk.D :: rest) h
          simpa [step, decode, decodeBlk, leadZero] using h1
      | _ => simp [Valid] at h

private theorem stepAux_head_D_or_E : ∀ xs : List Blk, ValidAux xs →
    (∃ r, xs = Blk.D :: r ∨ xs = Blk.E :: r) →
    ∃ t, stepAux xs = Blk.A :: t
  | [Blk.D], _, _ => ⟨[Blk.D], rfl⟩
  | Blk.D :: y :: r, _, _ => ⟨Blk.E :: stepAux (y :: r), rfl⟩
  | Blk.E :: Blk.A :: r, _, _ => ⟨Blk.D :: Blk.D :: stepAux (Blk.A :: r), rfl⟩
  | Blk.E :: y :: r, _, _ => by
      cases y <;> exact ⟨_, rfl⟩
  | [Blk.E], h, _ => by simp [ValidAux] at h
  | [], _, ⟨_, h⟩ | Blk.Z :: _, _, ⟨_, h⟩ | Blk.A :: _, _, ⟨_, h⟩
  | Blk.B :: _, _, ⟨_, h⟩ | Blk.C :: _, _, ⟨_, h⟩ => by
      rcases h with h | h <;> cases h

private theorem stepAux_head_C : ∀ rest : List Blk, ValidAux (Blk.C :: rest) →
    ∃ t, stepAux (Blk.C :: rest) = Blk.B :: t ∨ stepAux (Blk.C :: rest) = Blk.D :: t
  | Blk.A :: r, _ => ⟨stepAux (Blk.A :: r), Or.inl rfl⟩
  | Blk.B :: r, _ => ⟨stepAux (Blk.B :: r), Or.inr rfl⟩
  | [], h => by simp [ValidAux] at h
  | Blk.Z :: _, ⟨hadj, _⟩ | Blk.C :: _, ⟨hadj, _⟩ | Blk.D :: _, ⟨hadj, _⟩
  | Blk.E :: _, ⟨hadj, _⟩ => by simp [adj] at hadj

private theorem validAux_stepAux : ∀ xs : List Blk, ValidAux xs → ValidAux (stepAux xs)
  | [Blk.D], _ => by simp [stepAux, ValidAux, adj]
  | Blk.B :: Blk.C :: Blk.A :: rest, h => by
      have ih := validAux_stepAux (Blk.C :: Blk.A :: rest) h
      simpa [stepAux, ValidAux, adj] using ih
  | Blk.Z :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | A =>
          have ih := validAux_stepAux (Blk.A :: rest) hv
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              simpa [stepAux, ValidAux, adj] using ih
      | _ => simp [adj] at hadj
  | Blk.A :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := validAux_stepAux (y :: rest) hv
      cases y with
      | D =>
          rcases stepAux_head_D_or_E (Blk.D :: rest) hv ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          rw [stepAux, ht]
          exact ⟨trivial, by rwa [ht] at ih⟩
      | E =>
          rcases stepAux_head_D_or_E (Blk.E :: rest) hv ⟨rest, Or.inr rfl⟩ with ⟨t, ht⟩
          rw [stepAux, ht]
          exact ⟨trivial, by rwa [ht] at ih⟩
      | _ => simp [adj] at hadj
  | Blk.C :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := validAux_stepAux (y :: rest) hv
      cases y with
      | A =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              have hzr : ValidAux (z :: r) := hv.2
              have hde : ∃ r', z :: r = Blk.D :: r' ∨ z :: r = Blk.E :: r' := by
                cases z with
                | D => exact ⟨r, Or.inl rfl⟩
                | E => exact ⟨r, Or.inr rfl⟩
                | _ => exact False.elim (by simpa [adj] using hv.1)
              rcases stepAux_head_D_or_E (z :: r) hzr hde with ⟨t, ht⟩
              change ValidAux (Blk.B :: Blk.C :: stepAux (z :: r))
              rw [ht]
              change ValidAux (Blk.C :: Blk.A :: t)
              simpa [stepAux, ht] using ih
      | B =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              cases z with
              | C =>
                  cases r with
                  | nil => simp [ValidAux] at hv
                  | cons w r' =>
                      cases w with
                      | A =>
                          change ValidAux (Blk.D :: Blk.C :: stepAux (Blk.C :: Blk.A :: r'))
                          exact ⟨trivial, by simpa [stepAux] using ih⟩
                      | _ => simp [ValidAux] at hv
              | _ => simp [ValidAux] at hv
      | _ => simp [adj] at hadj
  | Blk.D :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := validAux_stepAux (y :: rest) hv
      cases y with
      | C =>
          rcases stepAux_head_C rest hv with ⟨t, ht | ht⟩
          · change ValidAux (Blk.A :: Blk.E :: stepAux (Blk.C :: rest))
            rw [ht]
            exact ⟨trivial, trivial, by rwa [ht] at ih⟩
          · change ValidAux (Blk.A :: Blk.E :: stepAux (Blk.C :: rest))
            rw [ht]
            exact ⟨trivial, trivial, by rwa [ht] at ih⟩
      | D =>
          rcases stepAux_head_D_or_E (Blk.D :: rest) hv ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          change ValidAux (Blk.A :: Blk.E :: stepAux (Blk.D :: rest))
          rw [ht]
          exact ⟨trivial, trivial, by rwa [ht] at ih⟩
      | E =>
          rcases stepAux_head_D_or_E (Blk.E :: rest) hv ⟨rest, Or.inr rfl⟩ with ⟨t, ht⟩
          change ValidAux (Blk.A :: Blk.E :: stepAux (Blk.E :: rest))
          rw [ht]
          exact ⟨trivial, trivial, by rwa [ht] at ih⟩
      | _ => simp [adj] at hadj
  | Blk.E :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := validAux_stepAux (y :: rest) hv
      cases y with
      | A =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              change ValidAux (Blk.A :: Blk.D :: Blk.D :: Blk.C :: stepAux (z :: r))
              exact ⟨trivial, trivial, trivial, by simpa [stepAux] using ih⟩
      | B =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              cases z with
              | C =>
                  cases r with
                  | nil => simp [ValidAux] at hv
                  | cons w r' =>
                      cases w with
                      | A =>
                          change ValidAux (Blk.A :: Blk.D :: Blk.E :: Blk.C :: stepAux (Blk.C :: Blk.A :: r'))
                          exact ⟨trivial, trivial, trivial, by simpa [stepAux] using ih⟩
                      | _ => simp [ValidAux] at hv
              | _ => simp [ValidAux] at hv
      | C =>
          rcases stepAux_head_C rest hv with ⟨t, ht | ht⟩
          · change ValidAux (Blk.A :: Blk.D :: Blk.E :: stepAux (Blk.C :: rest))
            rw [ht]
            exact ⟨trivial, trivial, trivial, by rwa [ht] at ih⟩
          · change ValidAux (Blk.A :: Blk.D :: Blk.E :: stepAux (Blk.C :: rest))
            rw [ht]
            exact ⟨trivial, trivial, trivial, by rwa [ht] at ih⟩
      | D =>
          rcases stepAux_head_D_or_E (Blk.D :: rest) hv ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          change ValidAux (Blk.A :: Blk.D :: Blk.E :: stepAux (Blk.D :: rest))
          rw [ht]
          exact ⟨trivial, trivial, trivial, by rwa [ht] at ih⟩
      | _ => simp [adj] at hadj
  | [], h => by simp [ValidAux] at h
  | [Blk.Z], h | [Blk.A], h | [Blk.B], h | [Blk.C], h | [Blk.E], h => by
      simp [ValidAux] at h
  | Blk.B :: [Blk.C], h => by simp [ValidAux] at h
  | Blk.B :: Blk.Z :: _, h | Blk.B :: Blk.A :: _, h | Blk.B :: Blk.B :: _, h
  | Blk.B :: Blk.D :: _, h | Blk.B :: Blk.E :: _, h => by simp [ValidAux] at h
  | Blk.B :: Blk.C :: Blk.Z :: _, h | Blk.B :: Blk.C :: Blk.B :: _, h
  | Blk.B :: Blk.C :: Blk.C :: _, h | Blk.B :: Blk.C :: Blk.D :: _, h
  | Blk.B :: Blk.C :: Blk.E :: _, h => by simp [ValidAux] at h

private theorem valid_step (xs : List Blk) (h : Valid xs) : Valid (step xs) := by
  cases xs with
  | nil => simp [Valid] at h
  | cons x rest =>
      cases x with
      | Z =>
          have hv := validAux_stepAux (Blk.Z :: rest) h
          cases rest with
          | nil => simp [Valid, ValidAux] at h
          | cons y r =>
              simpa [step, stepAux, Valid] using hv
      | D =>
          have hv := validAux_stepAux (Blk.D :: rest) h
          rcases stepAux_head_D_or_E (Blk.D :: rest) h ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          change Valid (Blk.Z :: stepAux (Blk.D :: rest))
          rw [ht]
          exact ⟨trivial, by rwa [ht] at hv⟩
      | _ => simp [Valid] at h

private def cnt (b : Blk) : List Blk → ℤ
  | [] => 0
  | x :: xs => (if x = b then 1 else 0) + cnt b xs

private def cntPair (a b : Blk) : List Blk → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = a ∧ y = b then 1 else 0) + cntPair a b (y :: xs)

private theorem decode_length (xs : List Blk) :
    ((decode xs).length : ℤ) =
      2 * cnt Blk.Z xs + cnt Blk.A xs + 2 * cnt Blk.B xs +
      3 * cnt Blk.C xs + 4 * cnt Blk.D xs + 6 * cnt Blk.E xs := by
  induction xs with
  | nil => simp [decode, cnt]
  | cons x xs ih =>
      cases x <;> simp [decode, decodeBlk, cnt] at ih ⊢ <;> omega

private theorem counts_stepAux : ∀ xs : List Blk, ValidAux xs →
    cnt Blk.Z (stepAux xs) = 0 ∧
    cnt Blk.A (stepAux xs) = cnt Blk.D xs + cnt Blk.E xs ∧
    cnt Blk.B (stepAux xs) = cntPair Blk.C Blk.A xs ∧
    cnt Blk.C (stepAux xs) = cnt Blk.A xs + cnt Blk.B xs ∧
    cnt Blk.D (stepAux xs) =
      cnt Blk.Z xs + cnt Blk.C xs - cntPair Blk.C Blk.A xs + 1 + cnt Blk.E xs + cntPair Blk.E Blk.A xs ∧
    cnt Blk.E (stepAux xs) = cnt Blk.D xs - 1 + cnt Blk.E xs - cntPair Blk.E Blk.A xs ∧
    cntPair Blk.C Blk.A (stepAux xs) = cnt Blk.A xs
  | [Blk.D], _ => by
      simp [stepAux, cnt, cntPair]
  | Blk.B :: Blk.C :: Blk.A :: rest, h => by
      have ih := counts_stepAux (Blk.C :: Blk.A :: rest) h
      simp [stepAux, cnt, cntPair] at ih ⊢
      omega
  | Blk.Z :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | A =>
          have ih := counts_stepAux (Blk.A :: rest) hv
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              simp [stepAux, cnt, cntPair] at ih ⊢
              omega
      | _ => simp [adj] at hadj
  | Blk.A :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := counts_stepAux (y :: rest) hv
      cases y with
      | D =>
          rcases stepAux_head_D_or_E (Blk.D :: rest) hv ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          simp [stepAux, ht, cnt, cntPair] at ih ⊢
          omega
      | E =>
          rcases stepAux_head_D_or_E (Blk.E :: rest) hv ⟨rest, Or.inr rfl⟩ with ⟨t, ht⟩
          simp [stepAux, ht, cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | Blk.C :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := counts_stepAux (y :: rest) hv
      cases y with
      | A =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              simp [stepAux, cnt, cntPair] at ih ⊢
              omega
      | B =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              cases z with
              | C =>
                  cases r with
                  | nil => simp [ValidAux] at hv
                  | cons w r' =>
                      cases w with
                      | A =>
                          simp [stepAux, cnt, cntPair] at ih ⊢
                          omega
                      | _ => simp [ValidAux] at hv
              | _ => simp [ValidAux] at hv
      | _ => simp [adj] at hadj
  | Blk.D :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := counts_stepAux (y :: rest) hv
      cases y with
      | C =>
          rcases stepAux_head_C rest hv with ⟨t, ht | ht⟩ <;>
          · simp [stepAux, ht, cnt, cntPair] at ih ⊢
            omega
      | D =>
          rcases stepAux_head_D_or_E (Blk.D :: rest) hv ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          simp [stepAux, ht, cnt, cntPair] at ih ⊢
          omega
      | E =>
          rcases stepAux_head_D_or_E (Blk.E :: rest) hv ⟨rest, Or.inr rfl⟩ with ⟨t, ht⟩
          simp [stepAux, ht, cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | Blk.E :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := counts_stepAux (y :: rest) hv
      cases y with
      | A =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              simp [stepAux, cnt, cntPair] at ih ⊢
              omega
      | B =>
          cases rest with
          | nil => simp [ValidAux] at hv
          | cons z r =>
              cases z with
              | C =>
                  cases r with
                  | nil => simp [ValidAux] at hv
                  | cons w r' =>
                      cases w with
                      | A =>
                          simp [stepAux, cnt, cntPair] at ih ⊢
                          omega
                      | _ => simp [ValidAux] at hv
              | _ => simp [ValidAux] at hv
      | C =>
          rcases stepAux_head_C rest hv with ⟨t, ht | ht⟩ <;>
          · simp [stepAux, ht, cnt, cntPair] at ih ⊢
            omega
      | D =>
          rcases stepAux_head_D_or_E (Blk.D :: rest) hv ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          simp [stepAux, ht, cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | [], h => by simp [ValidAux] at h
  | [Blk.Z], h | [Blk.A], h | [Blk.B], h | [Blk.C], h | [Blk.E], h => by
      simp [ValidAux] at h
  | Blk.B :: [Blk.C], h => by simp [ValidAux] at h
  | Blk.B :: Blk.Z :: _, h | Blk.B :: Blk.A :: _, h | Blk.B :: Blk.B :: _, h
  | Blk.B :: Blk.D :: _, h | Blk.B :: Blk.E :: _, h => by simp [ValidAux] at h
  | Blk.B :: Blk.C :: Blk.Z :: _, h | Blk.B :: Blk.C :: Blk.B :: _, h
  | Blk.B :: Blk.C :: Blk.C :: _, h | Blk.B :: Blk.C :: Blk.D :: _, h
  | Blk.B :: Blk.C :: Blk.E :: _, h => by simp [ValidAux] at h

private theorem cntZ_and_predA : ∀ xs : List Blk, ValidAux xs →
    cnt Blk.Z xs = (match xs with | Blk.Z :: _ => 1 | _ => 0) ∧
    cntPair Blk.Z Blk.A xs + cntPair Blk.C Blk.A xs + cntPair Blk.E Blk.A xs =
      cnt Blk.A xs - (match xs with | Blk.A :: _ => 1 | _ => 0) ∧
    cntPair Blk.Z Blk.A xs = cnt Blk.Z xs
  | [Blk.D], _ => by
      simp [cnt, cntPair]
  | Blk.B :: Blk.C :: Blk.A :: rest, h => by
      have ih := cntZ_and_predA (Blk.C :: Blk.A :: rest) h
      simp [cnt, cntPair] at ih ⊢
      omega
  | Blk.Z :: y :: rest, ⟨hadj, hv⟩ => by
      cases y with
      | A =>
          have ih := cntZ_and_predA (Blk.A :: rest) hv
          simp [cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | Blk.A :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := cntZ_and_predA (y :: rest) hv
      cases y with
      | D =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | E =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | Blk.C :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := cntZ_and_predA (y :: rest) hv
      cases y with
      | A =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | B =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | Blk.D :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := cntZ_and_predA (y :: rest) hv
      cases y with
      | C =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | D =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | E =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | Blk.E :: y :: rest, ⟨hadj, hv⟩ => by
      have ih := cntZ_and_predA (y :: rest) hv
      cases y with
      | A =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | B =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | C =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | D =>
          simp [cnt, cntPair] at ih ⊢
          omega
      | _ => simp [adj] at hadj
  | [], h => by simp [ValidAux] at h
  | [Blk.Z], h | [Blk.A], h | [Blk.B], h | [Blk.C], h | [Blk.E], h => by
      simp [ValidAux] at h
  | Blk.B :: [Blk.C], h => by simp [ValidAux] at h
  | Blk.B :: Blk.Z :: _, h | Blk.B :: Blk.A :: _, h | Blk.B :: Blk.B :: _, h
  | Blk.B :: Blk.D :: _, h | Blk.B :: Blk.E :: _, h => by simp [ValidAux] at h
  | Blk.B :: Blk.C :: Blk.Z :: _, h | Blk.B :: Blk.C :: Blk.B :: _, h
  | Blk.B :: Blk.C :: Blk.C :: _, h | Blk.B :: Blk.C :: Blk.D :: _, h
  | Blk.B :: Blk.C :: Blk.E :: _, h => by simp [ValidAux] at h

private theorem counts_step (xs : List Blk) (h : Valid xs) :
    cnt Blk.Z (step xs) = 1 - cnt Blk.Z xs ∧
    cnt Blk.A (step xs) = cnt Blk.D xs + cnt Blk.E xs ∧
    cnt Blk.B (step xs) = cntPair Blk.C Blk.A xs ∧
    cnt Blk.C (step xs) = cnt Blk.A xs + cnt Blk.B xs ∧
    cnt Blk.D (step xs) = cnt Blk.A xs + cnt Blk.C xs + cnt Blk.E xs - 2 * cntPair Blk.C Blk.A xs + 1 ∧
    cnt Blk.E (step xs) = cnt Blk.Z xs - cnt Blk.A xs + cnt Blk.D xs + cnt Blk.E xs + cntPair Blk.C Blk.A xs - 1 ∧
    cntPair Blk.C Blk.A (step xs) = cnt Blk.A xs := by
  cases xs with
  | nil => simp [Valid] at h
  | cons x rest =>
      cases x with
      | Z =>
          have haux := counts_stepAux (Blk.Z :: rest) h
          have hp := cntZ_and_predA (Blk.Z :: rest) h
          simp [step] at haux hp ⊢
          omega
      | D =>
          have haux := counts_stepAux (Blk.D :: rest) h
          have hp := cntZ_and_predA (Blk.D :: rest) h
          rcases stepAux_head_D_or_E (Blk.D :: rest) h ⟨rest, Or.inl rfl⟩ with ⟨t, ht⟩
          simp [step, ht, cnt, cntPair] at haux hp ⊢
          omega
      | _ => simp [Valid] at h

private def state : ℕ → List Blk
  | 0 => [Blk.D]
  | n + 1 => step (state n)

private theorem valid_state : ∀ n, Valid (state n)
  | 0 => by simp [state, Valid, ValidAux]
  | n + 1 => valid_step (state n) (valid_state n)

private theorem word_succ_eq_decode : ∀ n, word (n + 1) = decode (state n)
  | 0 => rfl
  | n + 1 => by
      change rewrite (word (n + 1)) = decode (step (state n))
      rw [word_succ_eq_decode n, rewrite_decode_step (state n) (valid_state n)]

private theorem state_inv : ∀ n,
    cnt Blk.Z (state n) - cnt Blk.A (state n) - cnt Blk.B (state n) +
      cnt Blk.E (state n) + cntPair Blk.C Blk.A (state n) = 0
  | 0 => by simp [state, cnt, cntPair]
  | n + 1 => by
      have h := counts_step (state n) (valid_state n)
      change cnt Blk.Z (step (state n)) - cnt Blk.A (step (state n)) -
        cnt Blk.B (step (state n)) + cnt Blk.E (step (state n)) +
        cntPair Blk.C Blk.A (step (state n)) = 0
      omega

private theorem len_recurrence (n : ℕ) :
    ((decode (state (n + 5))).length : ℤ) =
      ((decode (state (n + 4))).length : ℤ) +
      ((decode (state (n + 3))).length : ℤ) -
      ((decode (state (n + 2))).length : ℤ) +
      ((decode (state (n + 1))).length : ℤ) +
      ((decode (state n)).length : ℤ) := by
  have h0 := counts_step (state n) (valid_state n)
  have h1 := counts_step (state (n + 1)) (valid_state (n + 1))
  have h2 := counts_step (state (n + 2)) (valid_state (n + 2))
  have h3 := counts_step (state (n + 3)) (valid_state (n + 3))
  have h4 := counts_step (state (n + 4)) (valid_state (n + 4))
  have hinv := state_inv n
  have hs1 : step (state n) = state (n + 1) := rfl
  have hs2 : step (state (n + 1)) = state (n + 2) := rfl
  have hs3 : step (state (n + 2)) = state (n + 3) := rfl
  have hs4 : step (state (n + 3)) = state (n + 4) := rfl
  have hs5 : step (state (n + 4)) = state (n + 5) := rfl
  rw [hs1] at h0; rw [hs2] at h1; rw [hs3] at h2; rw [hs4] at h3; rw [hs5] at h4
  rcases h0 with ⟨z1, a1, b1, c1, d1, e1, ca1⟩
  rcases h1 with ⟨z2, a2, b2, c2, d2, e2, ca2⟩
  rcases h2 with ⟨z3, a3, b3, c3, d3, e3, ca3⟩
  rcases h3 with ⟨z4, a4, b4, c4, d4, e4, ca4⟩
  rcases h4 with ⟨z5, a5, b5, c5, d5, e5, _⟩
  rw [decode_length, decode_length, decode_length, decode_length, decode_length, decode_length]
  rw [z5, a5, b5, c5, d5, e5]
  rw [z4, a4, b4, c4, d4, e4, ca4]
  rw [z3, a3, b3, c3, d3, e3, ca3]
  rw [z2, a2, b2, c2, d2, e2, ca2]
  rw [z1, a1, b1, c1, d1, e1, ca1]
  omega

private theorem main_proof : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | n + 6 => by
      rw [reference, word_succ_eq_decode (n + 5), len_recurrence n]
      rw [← word_succ_eq_decode (n + 4), ← word_succ_eq_decode (n + 3),
          ← word_succ_eq_decode (n + 2), ← word_succ_eq_decode (n + 1),
          ← word_succ_eq_decode n]
      rw [main_proof (n + 5), main_proof (n + 4), main_proof (n + 3),
          main_proof (n + 2), main_proof (n + 1)]

end OMA.S_oeis_a287525

theorem OMA.solution : type_of% @OMA.S_oeis_a287525.main :=
  OMA.S_oeis_a287525.main_proof
