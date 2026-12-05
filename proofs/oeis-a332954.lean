import OMAStatements.S_oeis_a332954

-- Problem: A332954: T(2*n+4,n) = A052955(n+2) (conjecture of Seiichi Manyama, 2020).
-- Statement: statements/oeis-a332954.lean (declaration OMA.S_oeis_a332954.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof. Write N = 2n+4 and work with positions and values starting at 0 (a i = sigma(i+1) - 1).
-- 1. (`arith`) The condition at i says: a(i+1) < a(i), or a(i+1) = a(i) + 1 and i+n+1 <= a(i).
--    An ascent by d >= 2 would need 2(i+n+1) < a(i) + 1 <= 2n+2.
-- 2. So every ascent is +1. Such a permutation is determined by its set D of ascent positions
--    (`perm_unique`: D determines the relative order of every two values), and for every finite D
--    there is one (`sig`): on a maximal run of positions lo..hi joined by D it is
--    i -> N-1-(lo+hi-i), the reversal of the involution `tau`.
-- 3. For this permutation the bound at an ascent i reads lo(i) + hi(i) <= n+2. Hence T(2n+4,n)
--    is the number of sets D in `F (n+2)`, where `F K` is the family of subsets D of {0..K-1}
--    such that every run a..b-1 of D that cannot be extended to the left has a + b <= K.
-- 4. (`F_succ`) F(K+2) consists of {0..K+1}, of the sets E+1 with E in F(K), and of the sets
--    {0} ∪ (E+1) with E in F(K). So |F(K+2)| = 2|F(K)| + 1, |F(0)| = 1, |F(1)| = 2, which is the
--    recurrence of A052955.

namespace OMA.P332954
open OMA.S_oeis_a332954

/-! ### Runs of a set of positions -/

def lo (D : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if i ∈ D then lo D i else i + 1

lemma lo_le (D : Finset ℕ) (i : ℕ) : lo D i ≤ i := by
  induction i with
  | zero => simp [lo]
  | succ i ih => simp only [lo]; split_ifs <;> omega

lemma lo_spec (D : Finset ℕ) (i : ℕ) : lo D i = 0 ∨ lo D i - 1 ∉ D := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
    simp only [lo]
    split_ifs with h
    · exact ih
    · right; simpa using h

lemma lo_mem (D : Finset ℕ) (i j : ℕ) (h1 : lo D i ≤ j) (h2 : j < i) : j ∈ D := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [lo] at h1
    split_ifs at h1 with h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
      · exact ih h1 h3
      · rw [h3]; exact h
    · omega

lemma lo_eq (D : Finset ℕ) (i a : ℕ) (h1 : a ≤ i) (h2 : a = 0 ∨ a - 1 ∉ D)
    (h3 : ∀ j, a ≤ j → j < i → j ∈ D) : lo D i = a := by
  induction i with
  | zero => simp only [lo]; omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h1 with h4 | h4
    · have hn : i ∉ D := by
        rcases h2 with h2 | h2
        · omega
        · rw [h4] at h2; simpa using h2
      simp only [lo, if_neg hn]; omega
    · have hm : i ∈ D := h3 i (by omega) (by omega)
      simp only [lo, if_pos hm]
      exact ih (by omega) (fun j hj1 hj2 => h3 j hj1 (by omega))

lemma hi_ex (D : Finset ℕ) (i : ℕ) : ∃ j, i ≤ j ∧ j ∉ D := by
  refine ⟨i + D.sup id + 1, by omega, fun h => ?_⟩
  have h1 : id (i + D.sup id + 1) ≤ D.sup id := Finset.le_sup (f := id) h
  simp only [id] at h1
  omega

def hi (D : Finset ℕ) (i : ℕ) : ℕ := Nat.find (hi_ex D i)

lemma le_hi (D : Finset ℕ) (i : ℕ) : i ≤ hi D i := (Nat.find_spec (hi_ex D i)).1

lemma hi_notMem (D : Finset ℕ) (i : ℕ) : hi D i ∉ D := (Nat.find_spec (hi_ex D i)).2

lemma hi_mem (D : Finset ℕ) (i j : ℕ) (h1 : i ≤ j) (h2 : j < hi D i) : j ∈ D := by
  by_contra h
  exact Nat.find_min (hi_ex D i) h2 ⟨h1, h⟩

lemma hi_le (D : Finset ℕ) (i b : ℕ) (h1 : i ≤ b) (h2 : b ∉ D) : hi D i ≤ b :=
  Nat.find_min' (hi_ex D i) ⟨h1, h2⟩

lemma hi_eq (D : Finset ℕ) (i b : ℕ) (h1 : i ≤ b) (h2 : b ∉ D)
    (h3 : ∀ j, i ≤ j → j < b → j ∈ D) : hi D i = b := by
  apply le_antisymm (hi_le D i b h1 h2)
  by_contra h
  exact hi_notMem D i (h3 _ (le_hi D i) (not_le.1 h))

lemma block (D : Finset ℕ) (i j : ℕ) (h1 : lo D i ≤ j) (h2 : j ≤ hi D i) :
    lo D j = lo D i ∧ hi D j = hi D i := by
  have hmem : ∀ m, lo D i ≤ m → m < hi D i → m ∈ D := by
    intro m hm1 hm2
    by_cases h : m < i
    · exact lo_mem D i m hm1 h
    · exact hi_mem D i m (by omega) hm2
  exact ⟨lo_eq D j _ h1 (lo_spec D i) (fun m a b => hmem m a (by omega)),
    hi_eq D j _ h2 (hi_notMem D i) (fun m a b => hmem m (by omega) b)⟩

/-- The layered involution with descent set `D`: it reverses every run. -/
def tau (D : Finset ℕ) (i : ℕ) : ℕ := lo D i + hi D i - i

lemma tau_invol (D : Finset ℕ) (i : ℕ) : tau D (tau D i) = i := by
  have a := lo_le D i
  have b := le_hi D i
  obtain ⟨h1, h2⟩ := block D i (lo D i + hi D i - i) (by omega) (by omega)
  simp only [tau]
  rw [h1, h2]
  omega

lemma tau_add (D : Finset ℕ) (i : ℕ) : tau D i + i = lo D i + hi D i := by
  have a := lo_le D i
  have b := le_hi D i
  simp only [tau]
  omega

lemma tau_succ_mem (D : Finset ℕ) (i : ℕ) (h : i ∈ D) : tau D (i + 1) + 1 = tau D i := by
  have a := lo_le D i
  have b := le_hi D i
  have c : hi D i ≠ i := fun e => hi_notMem D i (by rw [e]; exact h)
  obtain ⟨h1, h2⟩ := block D i (i + 1) (by omega) (by omega)
  simp only [tau]
  rw [h1, h2]
  omega

lemma tau_succ_notMem (D : Finset ℕ) (i : ℕ) (h : i ∉ D) : tau D i < tau D (i + 1) := by
  have a := lo_le D i
  have b : hi D i = i := hi_eq D i i le_rfl h (fun j h1 h2 => by omega)
  have c : lo D (i + 1) = i + 1 := by simp only [lo, if_neg h]
  have d := le_hi D (i + 1)
  simp only [tau]
  rw [b, c]
  omega

lemma tau_lt (N : ℕ) (D : Finset ℕ) (hD : ∀ j ∈ D, j + 1 < N) (i : ℕ) (hi' : i < N) :
    tau D i < N := by
  have a := lo_le D i
  have b : hi D i ≤ N - 1 := hi_le D i (N - 1) (by omega) (fun h => by have := hD _ h; omega)
  simp only [tau]
  omega

def tauFin (N : ℕ) (D : Finset ℕ) (i : Fin N) : Fin N :=
  if h : tau D i < N then ⟨tau D i, h⟩ else i

lemma tauFin_invol (N : ℕ) (D : Finset ℕ) : Function.Involutive (tauFin N D) := by
  intro i
  by_cases h : tau D i < N
  · have e : tauFin N D i = ⟨tau D i, h⟩ := dif_pos h
    rw [e]
    have h2 : tau D ((⟨tau D i, h⟩ : Fin N) : ℕ) < N := by
      simp only [tau_invol]; exact i.2
    have e2 : tauFin N D ⟨tau D i, h⟩ = ⟨tau D ((⟨tau D i, h⟩ : Fin N) : ℕ), h2⟩ := dif_pos h2
    rw [e2]
    ext
    exact tau_invol D i
  · have e : tauFin N D i = i := dif_neg h
    rw [e, e]

/-- The permutation with ascent set `D`. -/
def sig (N : ℕ) (D : Finset ℕ) : Equiv.Perm (Fin N) :=
  (Function.Involutive.toPerm (tauFin N D) (tauFin_invol N D)).trans Fin.revPerm

/-- The values of a permutation of `Fin N` as a function on `ℕ`. -/
def av {N : ℕ} (s : Equiv.Perm (Fin N)) (i : ℕ) : ℕ :=
  if h : i < N then ((s ⟨i, h⟩ : Fin N) : ℕ) else 0

lemma av_eq {N : ℕ} (s : Equiv.Perm (Fin N)) (i : ℕ) (h : i < N) :
    av s i = ((s ⟨i, h⟩ : Fin N) : ℕ) := dif_pos h

lemma av_lt {N : ℕ} (s : Equiv.Perm (Fin N)) (i : ℕ) (h : i < N) : av s i < N := by
  rw [av_eq s i h]; exact (s _).2

lemma av_inj {N : ℕ} (s : Equiv.Perm (Fin N)) (i j : ℕ) (hi' : i < N) (hj : j < N)
    (h : av s i = av s j) : i = j := by
  rw [av_eq s i hi', av_eq s j hj] at h
  have h1 := s.injective (Fin.ext h)
  exact congrArg Fin.val h1

lemma sig_av (N : ℕ) (D : Finset ℕ) (hD : ∀ j ∈ D, j + 1 < N) (i : ℕ) (hi' : i < N) :
    tau D i < N ∧ av (sig N D) i = N - 1 - tau D i := by
  have h := tau_lt N D hD i hi'
  refine ⟨h, ?_⟩
  rw [av_eq _ _ hi']
  simp only [sig, Equiv.trans_apply, Function.Involutive.coe_toPerm, Fin.revPerm_apply,
    Fin.val_rev, tauFin, dif_pos h]
  omega

lemma sig_step (N : ℕ) (D : Finset ℕ) (hD : ∀ j ∈ D, j + 1 < N) (i : ℕ) (hi' : i + 1 < N) :
    (i ∈ D → av (sig N D) (i + 1) = av (sig N D) i + 1) ∧
      (i ∉ D → av (sig N D) (i + 1) < av (sig N D) i) := by
  obtain ⟨h1, e1⟩ := sig_av N D hD i (by omega)
  obtain ⟨h2, e2⟩ := sig_av N D hD (i + 1) hi'
  rw [e1, e2]
  constructor
  · intro h
    have := tau_succ_mem D i h
    omega
  · intro h
    have := tau_succ_notMem D i h
    omega

/-! ### A permutation all of whose ascents are +1 is determined by its ascent set -/

def Lay (N : ℕ) (a : ℕ → ℕ) : Prop := ∀ i, i + 1 < N → a (i + 1) < a i ∨ a (i + 1) = a i + 1

def Inj (N : ℕ) (a : ℕ → ℕ) : Prop := ∀ i j, i < N → j < N → a i = a j → i = j

lemma below (N : ℕ) (a : ℕ → ℕ) (hL : Lay N a) (hI : Inj N a) (m : ℕ) (hm : m + 1 < N)
    (hd : a (m + 1) < a m) : ∀ d, d ≤ m → a (m + 1) < a (m - d) := by
  intro d
  induction d with
  | zero => intro _; simpa using hd
  | succ d ih =>
    intro hdm
    have h1 := ih (by omega)
    have e : m - (d + 1) + 1 = m - d := by omega
    have h2 := hL (m - (d + 1)) (by omega)
    rw [e] at h2
    have h3 : a (m + 1) ≠ a (m - (d + 1)) := fun h => by
      have := hI _ _ hm (by omega) h
      omega
    omega

lemma cross (N : ℕ) (a : ℕ → ℕ) (hL : Lay N a) (hI : Inj N a) (m : ℕ) (hm : m + 1 < N)
    (hd : a (m + 1) < a m) : ∀ e, m + 1 + e < N → ∀ i, i ≤ m → a (m + 1 + e) < a i := by
  intro e
  induction e with
  | zero =>
    intro _ i hi'
    have h := below N a hL hI m hm hd (m - i) (by omega)
    rwa [show m - (m - i) = i by omega] at h
  | succ e ih =>
    intro he i hi'
    have h1 := ih (by omega) i hi'
    have h2 := hL (m + 1 + e) (by omega)
    have h3 : a (m + 1 + e + 1) ≠ a i := fun h => by
      have := hI _ _ (by omega) (by omega) h
      omega
    rw [show m + 1 + (e + 1) = m + 1 + e + 1 from rfl]
    omega

lemma crossLt (N : ℕ) (a : ℕ → ℕ) (hL : Lay N a) (hI : Inj N a) (m : ℕ) (hm : m + 1 < N)
    (hd : a (m + 1) < a m) (i j : ℕ) (hi' : i ≤ m) (hj : m < j) (hjN : j < N) : a j < a i := by
  have h := cross N a hL hI m hm hd (j - (m + 1)) (by omega) i hi'
  rwa [show m + 1 + (j - (m + 1)) = j by omega] at h

lemma run (a : ℕ → ℕ) (i : ℕ) :
    ∀ e, (∀ m, i ≤ m → m < i + e → a (m + 1) = a m + 1) → a (i + e) = a i + e := by
  intro e
  induction e with
  | zero => intro _; rfl
  | succ e ih =>
    intro h
    have h1 := ih (fun m h2 h3 => h m h2 (by omega))
    have h2 := h (i + e) (by omega) (by omega)
    rw [show i + (e + 1) = i + e + 1 from rfl]
    omega

lemma order (N : ℕ) (a : ℕ → ℕ) (hL : Lay N a) (hI : Inj N a) (i j : ℕ) (hij : i < j)
    (hj : j < N) : a i < a j ↔ ∀ m, i ≤ m → m < j → a (m + 1) = a m + 1 := by
  constructor
  · intro h m hm1 hm2
    rcases hL m (by omega) with h1 | h1
    · have := crossLt N a hL hI m (by omega) h1 i j hm1 hm2 hj
      omega
    · exact h1
  · intro h
    have h1 := run a i (j - i) (fun m h1 h2 => h m h1 (by omega))
    rw [show i + (j - i) = j by omega] at h1
    omega

lemma mono (N : ℕ) (a a' : ℕ → ℕ) (hL : Lay N a) (hI : Inj N a) (hL' : Lay N a')
    (hI' : Inj N a')
    (hs : ∀ m, m + 1 < N → (a (m + 1) = a m + 1 ↔ a' (m + 1) = a' m + 1))
    (i j : ℕ) (hi' : i < N) (hj : j < N) (h : a i < a j) : a' i < a' j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (order N a' hL' hI' i j hij hj).2 (fun m h1 h2 =>
      (hs m (by omega)).1 ((order N a hL hI i j hij hj).1 h m h1 h2))
  · subst hij; omega
  · by_contra hc
    have hne : a' i ≠ a' j := fun e => by
      have := hI' i j hi' hj e
      omega
    have h1 : a' j < a' i := by omega
    have h2 := (order N a hL hI j i hij hi').2 (fun m h2 h3 =>
      (hs m (by omega)).2 ((order N a' hL' hI' j i hij hi').1 h1 m h2 h3))
    omega

lemma perm_unique {N : ℕ} (s s' : Equiv.Perm (Fin N)) (hL : Lay N (av s)) (hL' : Lay N (av s'))
    (hs : ∀ m, m + 1 < N → (av s (m + 1) = av s m + 1 ↔ av s' (m + 1) = av s' m + 1)) :
    s = s' := by
  have key : ∀ (t t' : Equiv.Perm (Fin N)), Lay N (av t) → Lay N (av t') →
      (∀ m, m + 1 < N → (av t (m + 1) = av t m + 1 ↔ av t' (m + 1) = av t' m + 1)) →
      StrictMono (fun x => t' (t.symm x)) := by
    intro t t' h1 h2 h3 x y hxy
    have h4 := mono N (av t) (av t') h1 (av_inj t) h2 (av_inj t') h3 (t.symm x) (t.symm y)
      (t.symm x).2 (t.symm y).2
      (by rw [av_eq t _ (t.symm x).2, av_eq t _ (t.symm y).2]; simpa using hxy)
    rw [av_eq t' _ (t.symm x).2, av_eq t' _ (t.symm y).2] at h4
    exact h4
  have m1 := key s s' hL hL' hs
  have m2 := key s' s hL' hL (fun m hm => (hs m hm).symm)
  apply Equiv.ext
  intro x
  have a1 := m1.le_apply (x := s x)
  have a2 := m2.le_apply (x := s' x)
  simp only [Equiv.symm_apply_apply] at a1 a2
  exact le_antisymm a1 a2

/-! ### The condition of A332954 for N = 2n+4, k = n -/

lemma arith (n i a b : ℕ) (ha : a ≤ 2 * n + 3) (hb : b ≤ 2 * n + 3) (hab : a ≠ b) :
    (b + 1) * (i + 1 + n) < (a + 1) * (i + 1 + n + 1) ↔
      b < a ∨ (b = a + 1 ∧ i + n + 1 ≤ a) := by
  have e1 : (a + 1) * (i + 1 + n + 1) = (a + 1) * (i + 1 + n) + (a + 1) := by ring
  rw [e1]
  constructor
  · intro h
    by_cases h1 : b < a
    · exact Or.inl h1
    · right
      by_cases h2 : b = a + 1
      · subst h2
        have e2 : (a + 1 + 1) * (i + 1 + n) = (a + 1) * (i + 1 + n) + (i + 1 + n) := by ring
        rw [e2] at h
        exact ⟨rfl, by omega⟩
      · exfalso
        have h3 : (a + 3) * (i + 1 + n) ≤ (b + 1) * (i + 1 + n) :=
          Nat.mul_le_mul_right _ (by omega)
        have e2 : (a + 3) * (i + 1 + n) = (a + 1) * (i + 1 + n) + 2 * (i + 1 + n) := by ring
        rw [e2] at h3
        omega
  · rintro (h | ⟨h, h'⟩)
    · have h3 : (b + 1) * (i + 1 + n) ≤ a * (i + 1 + n) := Nat.mul_le_mul_right _ (by omega)
      have e2 : (a + 1) * (i + 1 + n) = a * (i + 1 + n) + (i + 1 + n) := by ring
      rw [e2]
      omega
    · subst h
      have e2 : (a + 1 + 1) * (i + 1 + n) = (a + 1) * (i + 1 + n) + (i + 1 + n) := by ring
      rw [e2]
      omega

/-! ### The family `F K` -/

def V (D : Finset ℕ) (K : ℕ) : Prop :=
  ∀ a b, a < b → (∀ i, a ≤ i → i < b → i ∈ D) → (a = 0 ∨ a - 1 ∉ D) → a + b ≤ K

open Classical in
noncomputable def F (K : ℕ) : Finset (Finset ℕ) :=
  (Finset.range K).powerset.filter (fun D => V D K)

lemma mem_F (D : Finset ℕ) (K : ℕ) : D ∈ F K ↔ D ⊆ Finset.range K ∧ V D K := by
  simp only [F, Finset.mem_filter, Finset.mem_powerset]

lemma lohi_of_V (D : Finset ℕ) (K : ℕ) (h : V D K) (i : ℕ) (hmem : i ∈ D) :
    lo D i + hi D i ≤ K := by
  have h0 := le_hi D i
  have h1 : hi D i ≠ i := fun e => hi_notMem D i (by rw [e]; exact hmem)
  have h2 := lo_le D i
  refine h (lo D i) (hi D i) (by omega) (fun j a b => ?_) (lo_spec D i)
  by_cases c : j < i
  · exact lo_mem D i j a c
  · exact hi_mem D i j (by omega) b

lemma V_of_lohi (D : Finset ℕ) (K : ℕ) (h : ∀ i ∈ D, lo D i + hi D i ≤ K) : V D K := by
  intro a b hab hrun hl
  have ha : a ∈ D := hrun a le_rfl hab
  have h1 : lo D a = a := lo_eq D a a le_rfl hl (fun j h1 h2 => by omega)
  have h2 : b ≤ hi D a := by
    by_contra hc
    exact hi_notMem D a (hrun _ (le_hi D a) (not_le.1 hc))
  have := h a ha
  omega

lemma valid_iff (n : ℕ) (s : Equiv.Perm (Fin (2 * n + 4))) :
    (∀ (i : ℕ) (h : i + 1 < 2 * n + 4),
      ((s ⟨i + 1, h⟩ : ℕ) + 1) * (i + 1 + n) <
        ((s ⟨i, Nat.lt_of_succ_lt h⟩ : ℕ) + 1) * (i + 1 + n + 1)) ↔
      ∃ D ∈ F (n + 2), sig (2 * n + 4) D = s := by
  constructor
  · intro hc
    have harith : ∀ i, i + 1 < 2 * n + 4 →
        (av s (i + 1) < av s i ∨ (av s (i + 1) = av s i + 1 ∧ i + n + 1 ≤ av s i)) := by
      intro i h
      have h1 := hc i h
      have e1 := av_eq s (i + 1) h
      have e2 := av_eq s i (Nat.lt_of_succ_lt h)
      rw [← e1, ← e2] at h1
      have b1 := av_lt s (i + 1) h
      have b2 := av_lt s i (Nat.lt_of_succ_lt h)
      exact (arith n i _ _ (by omega) (by omega) (fun e => by
        have := av_inj s i (i + 1) (by omega) h e
        omega)).1 h1
    let D : Finset ℕ := (Finset.range (2 * n + 3)).filter (fun i => av s (i + 1) = av s i + 1)
    have hDm : ∀ i, i ∈ D ↔ i < 2 * n + 3 ∧ av s (i + 1) = av s i + 1 := by
      intro i
      simp only [D, Finset.mem_filter, Finset.mem_range]
    have hD : ∀ j ∈ D, j + 1 < 2 * n + 4 := by
      intro j hj
      have := ((hDm j).1 hj).1
      omega
    have hLs : Lay (2 * n + 4) (av s) := by
      intro i h
      rcases harith i h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.1
    have hLsig : Lay (2 * n + 4) (av (sig (2 * n + 4) D)) := by
      intro i h
      obtain ⟨p1, p2⟩ := sig_step (2 * n + 4) D hD i h
      by_cases c : i ∈ D
      · exact Or.inr (p1 c)
      · exact Or.inl (p2 c)
    have hs : ∀ m, m + 1 < 2 * n + 4 →
        (av (sig (2 * n + 4) D) (m + 1) = av (sig (2 * n + 4) D) m + 1 ↔
          av s (m + 1) = av s m + 1) := by
      intro m h
      obtain ⟨p1, p2⟩ := sig_step (2 * n + 4) D hD m h
      by_cases c : m ∈ D
      · exact ⟨fun _ => ((hDm m).1 c).2, fun _ => p1 c⟩
      · constructor
        · intro h1
          have := p2 c
          omega
        · intro h1
          exact absurd ((hDm m).2 ⟨by omega, h1⟩) c
    have heq : sig (2 * n + 4) D = s := perm_unique _ _ hLsig hLs hs
    have hlohi : ∀ i ∈ D, lo D i + hi D i ≤ n + 2 := by
      intro i hmem
      obtain ⟨c1, c2⟩ := (hDm i).1 hmem
      have h1 := harith i (by omega)
      obtain ⟨t1, t2⟩ := sig_av (2 * n + 4) D hD i (by omega)
      rw [heq] at t2
      have t3 := tau_add D i
      omega
    refine ⟨D, (mem_F D (n + 2)).2 ⟨?_, V_of_lohi D (n + 2) hlohi⟩, heq⟩
    intro i hmem
    have h0 := le_hi D i
    have h1 : hi D i ≠ i := fun e => hi_notMem D i (by rw [e]; exact hmem)
    have h2 := hlohi i hmem
    rw [Finset.mem_range]
    omega
  · rintro ⟨D, hDF, rfl⟩ i h
    obtain ⟨hsub, hV⟩ := (mem_F D (n + 2)).1 hDF
    have hD : ∀ j ∈ D, j + 1 < 2 * n + 4 := by
      intro j hj
      have := Finset.mem_range.1 (hsub hj)
      omega
    have e1 := av_eq (sig (2 * n + 4) D) (i + 1) h
    have e2 := av_eq (sig (2 * n + 4) D) i (Nat.lt_of_succ_lt h)
    rw [← e1, ← e2]
    have b1 := av_lt (sig (2 * n + 4) D) (i + 1) h
    have b2 := av_lt (sig (2 * n + 4) D) i (Nat.lt_of_succ_lt h)
    obtain ⟨p1, p2⟩ := sig_step (2 * n + 4) D hD i h
    refine (arith n i _ _ (by omega) (by omega) (fun e => by
      have := av_inj (sig (2 * n + 4) D) i (i + 1) (by omega) h e
      omega)).2 ?_
    by_cases c : i ∈ D
    · refine Or.inr ⟨p1 c, ?_⟩
      obtain ⟨t1, t2⟩ := sig_av (2 * n + 4) D hD i (by omega)
      have t3 := tau_add D i
      have t4 := lohi_of_V D (n + 2) hV i c
      omega
    · exact Or.inl (p2 c)

lemma sig_injOn (N : ℕ) (D D' : Finset ℕ) (hD : ∀ j ∈ D, j + 1 < N) (hD' : ∀ j ∈ D', j + 1 < N)
    (h : sig N D = sig N D') : D = D' := by
  have key : ∀ E : Finset ℕ, (∀ j ∈ E, j + 1 < N) → ∀ i,
      (i ∈ E ↔ i + 1 < N ∧ av (sig N E) (i + 1) = av (sig N E) i + 1) := by
    intro E hE i
    constructor
    · intro hmem
      exact ⟨hE i hmem, (sig_step N E hE i (hE i hmem)).1 hmem⟩
    · rintro ⟨h1, h2⟩
      by_contra c
      have := (sig_step N E hE i h1).2 c
      omega
  ext i
  rw [key D hD i, key D' hD' i, h]

lemma count (n : ℕ) : T (2 * n + 4) n = (F (n + 2)).card := by
  unfold T
  refine Eq.trans (congrArg Set.ncard (Set.ext fun s => ?_ :
    _ = (fun D => sig (2 * n + 4) D) '' (↑(F (n + 2)) : Set (Finset ℕ)))) ?_
  · rw [Set.mem_ofPred_eq, valid_iff]
    simp only [Set.mem_image, Finset.mem_coe]
  · rw [Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro D hD D' hD' h
    have b : ∀ E ∈ F (n + 2), ∀ j ∈ E, j + 1 < 2 * n + 4 := by
      intro E hE j hj
      have := Finset.mem_range.1 (((mem_F E (n + 2)).1 hE).1 hj)
      omega
    exact sig_injOn (2 * n + 4) D D' (b D hD) (b D' hD') h

/-! ### Counting `F K` -/

def up (E : Finset ℕ) : Finset ℕ := E.image (fun i => i + 1)

lemma mem_up (E : Finset ℕ) (j : ℕ) : j ∈ up E ↔ 1 ≤ j ∧ j - 1 ∈ E := by
  simp only [up, Finset.mem_image]
  constructor
  · rintro ⟨i, hi', rfl⟩
    exact ⟨by omega, by simpa using hi'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨j - 1, h2, by omega⟩

lemma up_inj : Function.Injective up := by
  intro E E' h
  ext i
  have h1 := mem_up E (i + 1)
  have h2 := mem_up E' (i + 1)
  rw [h] at h1
  simp only [Nat.add_sub_cancel] at h1 h2
  have h3 : 1 ≤ i + 1 := by omega
  tauto

lemma P1 (K : ℕ) : Finset.range (K + 2) ∈ F (K + 2) := by
  refine (mem_F _ _).2 ⟨subset_rfl, ?_⟩
  intro a b hab hrun hl
  have h1 := Finset.mem_range.1 (hrun (b - 1) (by omega) (by omega))
  have h2 := Finset.mem_range.1 (hrun a le_rfl hab)
  rcases hl with hl | hl
  · omega
  · rw [Finset.mem_range] at hl
    omega

lemma P2 (K : ℕ) (E : Finset ℕ) (hE : E ∈ F K) : up E ∈ F (K + 2) := by
  obtain ⟨hsub, hV⟩ := (mem_F _ _).1 hE
  refine (mem_F _ _).2 ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := (mem_up E j).1 hj
    have := Finset.mem_range.1 (hsub h2)
    rw [Finset.mem_range]
    omega
  · intro a b hab hrun hl
    obtain ⟨h1, h2⟩ := (mem_up E a).1 (hrun a le_rfl hab)
    have h3 := hV (a - 1) (b - 1) (by omega)
      (fun i hi1 hi2 => by
        have := ((mem_up E (i + 1)).1 (hrun (i + 1) (by omega) (by omega))).2
        simpa using this)
      (by
        by_cases c : a - 1 = 0
        · exact Or.inl c
        · right
          intro hc
          rcases hl with hl | hl
          · omega
          · apply hl
            rw [mem_up]
            exact ⟨by omega, hc⟩)
    omega

lemma P3 (K : ℕ) (D : Finset ℕ) (hD : D ∈ F (K + 2)) (h0 : 0 ∉ D) :
    insert 0 D ∈ F (K + 2) := by
  obtain ⟨hsub, hV⟩ := (mem_F _ _).1 hD
  refine (mem_F _ _).2 ⟨?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.1 hj with h | h
    · rw [h, Finset.mem_range]; omega
    · exact hsub h
  · intro a b hab hrun hl
    have hrun' : ∀ i, 1 ≤ i → a ≤ i → i < b → i ∈ D := by
      intro i h1 h2 h3
      rcases Finset.mem_insert.1 (hrun i h2 h3) with h | h
      · omega
      · exact h
    by_cases ha : a = 0
    · by_cases hb : b = 1
      · omega
      · have := hV 1 b (by omega) (fun i h1 h2 => hrun' i h1 (by omega) h2)
          (Or.inr (by simpa using h0))
        omega
    · refine hV a b hab (fun i h1 h2 => hrun' i (by omega) h1 h2) ?_
      rcases hl with hl | hl
      · exact Or.inl hl
      · exact Or.inr (fun hc => hl (Finset.mem_insert_of_mem hc))

lemma P4 (K : ℕ) (D : Finset ℕ) (hD : D ∈ F (K + 2)) (h0 : 0 ∉ D) : ∃ E ∈ F K, up E = D := by
  obtain ⟨hsub, hV⟩ := (mem_F _ _).1 hD
  have hE : ∀ i, i ∈ (Finset.range K).filter (fun i => i + 1 ∈ D) ↔ i < K ∧ i + 1 ∈ D := by
    intro i
    simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨(Finset.range K).filter (fun i => i + 1 ∈ D), (mem_F _ _).2 ⟨?_, ?_⟩, ?_⟩
  · exact Finset.filter_subset _ _
  · intro a b hab hrun hl
    have hb := ((hE (b - 1)).1 (hrun (b - 1) (by omega) (by omega))).1
    have h3 := hV (a + 1) (b + 1) (by omega)
      (fun i hi1 hi2 => by
        have := ((hE (i - 1)).1 (hrun (i - 1) (by omega) (by omega))).2
        rwa [show i - 1 + 1 = i by omega] at this)
      (by
        right
        rw [Nat.add_sub_cancel]
        by_cases c : a = 0
        · rw [c]; exact h0
        · rcases hl with hl | hl
          · omega
          · intro hc
            apply hl
            rw [hE]
            exact ⟨by omega, by rwa [show a - 1 + 1 = a by omega]⟩)
    omega
  · ext j
    rw [mem_up, hE]
    constructor
    · rintro ⟨h1, _, h3⟩
      rwa [show j - 1 + 1 = j by omega] at h3
    · intro hj
      have hj0 : j ≠ 0 := fun e => h0 (by rw [← e]; exact hj)
      have h1 := lo_le D j
      have h2 := hV (lo D j) (j + 1) (by omega)
        (fun i hi1 hi2 => by
          by_cases c : i < j
          · exact lo_mem D j i hi1 c
          · rw [show i = j by omega]; exact hj)
        (lo_spec D j)
      have h3 : lo D j ≠ 0 := by
        intro e
        apply h0
        by_cases c : lo D j < j
        · exact lo_mem D j 0 (by omega) (by omega)
        · omega
      refine ⟨by omega, by omega, ?_⟩
      rwa [show j - 1 + 1 = j by omega]

lemma P5 (K : ℕ) (D : Finset ℕ) (hD : D ∈ F (K + 2)) (h0 : 0 ∈ D)
    (hne : D ≠ Finset.range (K + 2)) : D.erase 0 ∈ F (K + 2) := by
  obtain ⟨hsub, hV⟩ := (mem_F _ _).1 hD
  refine (mem_F _ _).2 ⟨(Finset.erase_subset _ _).trans hsub, ?_⟩
  intro a b hab hrun hl
  have hrun' : ∀ i, a ≤ i → i < b → i ≠ 0 ∧ i ∈ D := fun i h1 h2 =>
    Finset.mem_erase.1 (hrun i h1 h2)
  have ha := (hrun' a le_rfl hab).1
  by_cases c : a = 1
  · have h1 := hV 0 b (by omega) (fun i _ h2 => by
      by_cases c0 : i = 0
      · rw [c0]; exact h0
      · exact (hrun' i (by omega) h2).2) (Or.inl rfl)
    by_contra hc
    apply hne
    apply Finset.Subset.antisymm hsub
    intro i hi'
    rw [Finset.mem_range] at hi'
    by_cases c0 : i = 0
    · rw [c0]; exact h0
    · exact (hrun' i (by omega) (by omega)).2
  · refine hV a b hab (fun i h1 h2 => (hrun' i h1 h2).2) ?_
    rcases hl with hl | hl
    · exact Or.inl hl
    · exact Or.inr (fun hc => hl (Finset.mem_erase.2 ⟨by omega, hc⟩))

lemma zero_notMem_up (E : Finset ℕ) : 0 ∉ up E := by
  intro h
  have := ((mem_up E 0).1 h).1
  omega

lemma F_succ (K : ℕ) : F (K + 2) = insert (Finset.range (K + 2))
    ((F K).image up ∪ ((F K).image up).image (insert 0)) := by
  ext D
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hD
    by_cases h0 : 0 ∈ D
    · by_cases hr : D = Finset.range (K + 2)
      · exact Or.inl hr
      · right; right
        obtain ⟨E, hE, hup⟩ := P4 K (D.erase 0) (P5 K D hD h0 hr) (Finset.notMem_erase 0 D)
        exact ⟨up E, ⟨E, hE, rfl⟩, by rw [hup]; exact Finset.insert_erase h0⟩
    · right; left
      exact P4 K D hD h0
  · rintro (h | ⟨E, hE, rfl⟩ | ⟨D', ⟨E, hE, rfl⟩, rfl⟩)
    · rw [h]; exact P1 K
    · exact P2 K E hE
    · exact P3 K (up E) (P2 K E hE) (zero_notMem_up E)

lemma card_F_succ (K : ℕ) : (F (K + 2)).card = 2 * (F K).card + 1 := by
  have hA : ((F K).image up).card = (F K).card := Finset.card_image_of_injective _ up_inj
  have hB : (((F K).image up).image (insert 0)).card = ((F K).image up).card := by
    apply Finset.card_image_of_injOn
    intro D hD D' hD' h
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨E', _, rfl⟩ := Finset.mem_image.1 hD'
    have h1 := congrArg (fun S : Finset ℕ => S.erase 0) h
    simp only [Finset.erase_insert (zero_notMem_up E), Finset.erase_insert (zero_notMem_up E')]
      at h1
    exact h1
  have hdisj : Disjoint ((F K).image up) (((F K).image up).image (insert 0)) := by
    rw [Finset.disjoint_left]
    intro D hD hD'
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨D', _, h⟩ := Finset.mem_image.1 hD'
    apply zero_notMem_up E
    rw [← h]
    exact Finset.mem_insert_self 0 D'
  have hnot : Finset.range (K + 2) ∉
      (F K).image up ∪ ((F K).image up).image (insert 0) := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨E, _, h1⟩ := Finset.mem_image.1 h
      apply zero_notMem_up E
      rw [h1, Finset.mem_range]
      omega
    · obtain ⟨D', hD', h1⟩ := Finset.mem_image.1 h
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hD'
      have h2 : K + 1 ∈ insert 0 (up E) := by
        rw [h1, Finset.mem_range]
        omega
      rcases Finset.mem_insert.1 h2 with h3 | h3
      · omega
      · have h4 := ((mem_up E (K + 1)).1 h3).2
        have h5 := Finset.mem_range.1 (((mem_F E K).1 hE).1 h4)
        omega
  rw [F_succ, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, hB, hA]
  omega

lemma F_small (K : ℕ) (hK : K ≤ 1) : (F K).card = 2 ^ K := by
  have h : F K = (Finset.range K).powerset := by
    ext D
    rw [mem_F, Finset.mem_powerset]
    constructor
    · exact fun h => h.1
    · intro hsub
      refine ⟨hsub, ?_⟩
      intro a b hab hrun _
      have h1 := Finset.mem_range.1 (hsub (hrun (b - 1) (by omega) (by omega)))
      omega
  rw [h, Finset.card_powerset, Finset.card_range]

lemma A_succ (K : ℕ) : A052955 (K + 2) = 2 * A052955 K + 1 := by
  unfold A052955
  have h1 : (K + 2) % 2 = K % 2 := Nat.add_mod_right K 2
  have h2 : (K + 2) / 2 = K / 2 + 1 := Nat.add_div_right K (by omega)
  have h3 : 1 ≤ 2 ^ (K / 2) := Nat.one_le_two_pow
  rw [h1, h2, pow_succ]
  split_ifs <;> omega

lemma card_F (K : ℕ) : (F K).card = A052955 K ∧ (F (K + 1)).card = A052955 (K + 1) := by
  induction K with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [F_small 0 (by omega)]; simp [A052955]
    · rw [F_small 1 (by omega)]; simp [A052955]
  | succ K ih =>
    refine ⟨ih.2, ?_⟩
    rw [card_F_succ, A_succ, ih.1]

end OMA.P332954

theorem OMA.solution : type_of% @OMA.S_oeis_a332954.main := by
  intro n
  rw [OMA.P332954.count, (OMA.P332954.card_F (n + 2)).1]
