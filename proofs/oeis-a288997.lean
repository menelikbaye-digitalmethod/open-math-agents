import OMAStatements.S_oeis_a288997

/-!
# OEIS A288997: A288997(n) = A171588(n + 3) for all n > 0

Dekking's conjecture (Mar 21 2022): the fixed point of the mapping 00 -> 0010, 01 -> 001, 10 -> 001
started at 00 is the Pell word without its first three letters. The fixed point has no factor 11, so
a pass reads it in consecutive pairs (`pass`), and on a good word u of even length the mapping and
the Pell morphism commute up to the prefix 001: 001 ++ step (pell u) = pell (step u) ++ 001 (`pass`).
An induction over the Pell images (`pl`) then shows that 001 followed by each stable prefix of the
fixed point is a prefix of a Pell image (`cp`), and reading the letters off both sides gives the
conjecture. (Dekking and Keane, arXiv:2202.13548, Theorem 4, give the Pell word as the fixed point of
00 -> 0010, 01 -> 001, 10 -> 010.)
-/

namespace OMA.S_oeis_a288997

def good : List ℕ → Prop
  | [] => True
  | [x] => x ≤ 1
  | x :: y :: l => x + y ≤ 1 ∧ good (y :: l)

lemma gt {x l} (h : good (x :: l)) : good l ∧ x ≤ 1 := by
  rcases l with _ | ⟨y, l⟩ <;> simp_all [good] <;> omega

lemma g0 {l} : good (0 :: l) ↔ good l := by
  rcases l with _ | ⟨y, l⟩ <;> simp [good]
  exact fun h => (gt h).2

lemma gp : ∀ l r, good (l ++ r) → good l
  | [], _, _ => trivial
  | [x], r, h => (gt h).2
  | x :: y :: l, r, h => ⟨h.1, gp (y :: l) r h.2⟩

lemma gq {l w : List ℕ} (h : l <+: w) (hw : good w) : good l := by
  obtain ⟨r, rfl⟩ := h
  exact gp _ _ hw

lemma pa : ∀ u v, pell (u ++ v) = pell u ++ pell v
  | [], _ => rfl
  | x :: u, v => by rcases x with _ | _ | x <;> simp [pell, pa u v]

lemma pass : ∀ n u, u.length = 2 * n → good u →
    (∀ v, step (u ++ v) = step u ++ step v) ∧ good (1 :: step u) ∧ 3 * n ≤ (step u).length ∧
      good (1 :: pell u) ∧ (pell u).length % 2 = 0 ∧
      ∀ t, 0 :: 0 :: 1 :: (step (pell u) ++ t) = pell (step u) ++ 0 :: 0 :: 1 :: t
  | 0, [], _, _ => by simp [step, good, pell]
  | n + 1, x :: y :: u, h, hg => by
    have h1 := pass n u (by simp at h; omega) (gt (gt hg).1).1
    have := (gt h1.2.2.2.1).1
    have := (gt h1.2.1).1
    have := hg.1
    rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> simp_all [step, good, g0, pell] <;> omega
  | 0, _ :: _, h, _ | _ + 1, [], h, _ | _ + 1, [_], h, _ => by simp at h <;> omega

def E (l : List ℕ) := l.take (2 * (l.length / 2))

def chain : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (E (chain k))

lemma ep (l : List ℕ) : (E l).length = 2 * (l.length / 2) := by
  simp [E]; omega

lemma cg : ∀ k, good (chain k)
  | 0 => by simp [chain, good]
  | k + 1 => (gt (pass _ _ (ep _) (gq (List.take_prefix _ _) (cg k))).2.1).1

lemma pre {u w : List ℕ} (n) (h : u <+: w) (hu : u.length = 2 * n) (hg : good u) :
    step u <+: step w := by
  obtain ⟨r, rfl⟩ := h
  rw [(pass n u hu hg).1]
  exact List.prefix_append _ _

lemma cpre (k) {w} (h : E (chain k) <+: w) :
    chain (k + 1) <+: step w :=
  pre _ h (ep _) (gq (List.take_prefix _ _) (cg k))

lemma cl : ∀ k, k + 4 ≤ (chain (k + 1)).length
  | 0 => by decide
  | k + 1 => by
    have := cl k
    have := pass _ _ (ep _) (gq (List.take_prefix _ _) (cg (k + 1)))
    show _ ≤ (step _).length
    omega

lemma ci : ∀ j k, k ≤ j → chain k <+: iter j
  | 0, 0, _ => List.prefix_refl _
  | j + 1, 0, _ => List.IsPrefix.trans (l₂ := chain 1) ⟨[1, 0], rfl⟩
      (cpre 0 ((List.take_prefix _ _).trans (ci j 0 (by omega))))
  | j + 1, k + 1, h => cpre k ((List.take_prefix _ _).trans (ci j k (by omega)))
  | 0, _ + 1, h => absurd h (by omega)

lemma pg {l w : List ℕ} (h : l <+: w) {i} (hi : i < l.length) : w.getD i 0 = l.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

lemma hW {k L} (hL : L <+: chain k) (i) (hi : i < L.length) : W i = L.getD i 0 := by
  have := cl i
  have := hL.length_le
  rw [← pg hL hi, ← pg (ci (k + i + 1) k (by omega)) (by omega),
    pg (ci (k + i + 1) (i + 1) (by omega)) (by omega)]
  exact pg (ci _ _ le_rfl) (by omega)

lemma pl : ∀ m, ∃ q, pellIter (m + 1) = 0 :: 0 :: 1 :: q ∧ good q ∧ q.length % 2 = 0 ∧
    0 :: 0 :: 1 :: (step q ++ [0, 0]) <+: pellIter (m + 2)
  | 0 => ⟨[], rfl, trivial, rfl, by decide⟩
  | m + 1 => by
    obtain ⟨q, h, hg, he, r, hr⟩ := pl m
    have := pass _ q (by omega : q.length = 2 * (q.length / 2)) hg
    refine ⟨0 :: 0 :: 1 :: 0 :: pell q, by rw [pellIter, h]; simp [pell], by simp [good, g0, (gt this.2.2.2.1).1],
      by simp; omega, 1 :: pell r, ?_⟩
    show _ = pell (pellIter (m + 2))
    rw [← hr]
    simp [pa, step, pell, this.2.2.2.2.2]

lemma cp : ∀ k, 0 :: 0 :: 1 :: chain k <+: pellIter (k + 2)
  | 0 => ⟨[1, 0], rfl⟩
  | k + 1 => by
    obtain ⟨q, h, -, -, hq⟩ := pl (k + 1)
    have : 0 :: 0 :: 1 :: chain k <+: 0 :: 0 :: 1 :: q := h ▸ cp k
    refine List.IsPrefix.trans ?_ hq
    simp at this ⊢
    exact (cpre k ((List.take_prefix _ _).trans this)).trans (List.prefix_append _ _)

theorem conjecture : type_of% @main
  | 0, h => absurd h (lt_irrefl 0)
  | m + 1, _ => by
    have := cl (m + 1)
    show W m = (pellIter (m + 1 + 1 + 2)).getD (m + 3) 0
    rw [pg (cp (m + 1 + 1)) (i := m + 3) (by simp only [List.length_cons]; omega),
      hW (List.prefix_refl (chain (m + 1 + 1))) m (by omega)]
    rfl

end OMA.S_oeis_a288997

theorem OMA.solution : type_of% @OMA.S_oeis_a288997.main :=
  OMA.S_oeis_a288997.conjecture
