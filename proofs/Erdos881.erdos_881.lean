import FormalConjectures.ErdosProblems.«881»

/-! ## ResidueTrap -/

/-!
# Erdős 881: the residue-trap theorem implies the negation of `Erdos881.erdos_881`

`IsSum h S n`: `n` is a sum of exactly `h` elements of `S`.
`ResidueTrap k` is the theorem P(k).
-/

section
open Set Filter

namespace Erdos881No

/-- `n` is a sum of exactly `h` elements of `S`. -/
def IsSum (h : ℕ) (S : Set ℕ) (n : ℕ) : Prop :=
  ∃ f : Fin h → ℕ, (∀ i, f i ∈ S) ∧ ∑ i, f i = n

lemma IsSum.mono {h n : ℕ} {S S' : Set ℕ} (hSS : S ⊆ S') (hs : IsSum h S n) : IsSum h S' n := by
  obtain ⟨f, hf, hn⟩ := hs
  exact ⟨f, fun i => hSS (hf i), hn⟩

/-- P(k). -/
def ResidueTrap (k : ℕ) : Prop :=
  ∃ (A : Set ℕ) (T : ℕ), 0 ∈ A ∧ (∀ n, T ≤ n → IsSum k A n) ∧
    ∃ t : ℕ → ℕ, Set.InjOn t {a | a ∈ A ∧ a ≠ 0} ∧
      ∀ a ∈ A, a ≠ 0 → ¬ IsSum (k + 1) (A \ {a}) (t a)

/-- An infinite deletion loses infinitely many private targets. -/
lemma not_basis_of_private {h : ℕ} {A : Set ℕ} {t : ℕ → ℕ}
    (ht : Set.InjOn t {a | a ∈ A ∧ a ≠ 0})
    (hpriv : ∀ a ∈ A, a ≠ 0 → ¬ IsSum h (A \ {a}) (t a))
    {B : Set ℕ} (hBA : B ⊆ A) (hB : B.Infinite) :
    ¬ (A \ B).IsAsymptoticAddBasisOfOrder h := by
  intro hbas
  have hsum := Set.isAsymptoticAddBasisOfOrder_iff_sum_atTop.mp hbas
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsum
  have hB0 : (B \ {0}).Infinite := hB.sdiff (Set.finite_singleton 0)
  have hsub : B \ {0} ⊆ {a | a ∈ A ∧ a ≠ 0} := by
    intro x hx
    exact ⟨hBA hx.1, fun h0 => hx.2 (by simp [h0])⟩
  have hinj : Set.InjOn t (B \ {0}) := ht.mono hsub
  obtain ⟨_, ⟨b, hb, rfl⟩, hlarge⟩ := (hB0.image hinj).exists_gt N
  obtain ⟨f, hf, hs⟩ := hN (t b) hlarge.le
  refine hpriv b (hBA hb.1) (fun h0 => hb.2 (by simp [h0])) ⟨f, fun i => ⟨(hf i).1, ?_⟩, hs⟩
  intro hi
  have hib : f i = b := by simpa using hi
  exact (hf i).2 (hib ▸ hb.1)

/-- P(k) refutes the Formal Conjectures statement. -/
theorem not_erdos_881_of_residueTrap {k : ℕ} (hk : ResidueTrap k) :
    ¬ (type_of% @Erdos881.erdos_881) := by
  obtain ⟨A, T, -, hcov, t, ht, hpriv⟩ := hk
  intro H
  have hno := fun (B : Set ℕ) (hBA : B ⊆ A) (hB : B.Infinite) =>
    not_basis_of_private ht hpriv hBA hB
  have hbasis : A.IsAsymptoticAddBasisOfOrder k :=
    Set.isAsymptoticAddBasisOfOrder_iff_sum_atTop.mpr
      (Filter.eventually_atTop.mpr ⟨T, fun n hn => hcov n hn⟩)
  have hmin : Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A :=
    ⟨hbasis, fun B hBA hB hC => hno B hBA hB (hC.mono (Nat.le_succ k))⟩
  obtain ⟨B, hBA, hB, hC⟩ := H k A hmin
  exact hno B hBA hB hC

/-- The explicit negation. -/
theorem explicit_negation_of_residueTrap {k : ℕ} (hk : ResidueTrap k) :
    ∃ (k : ℕ) (A : Set ℕ), Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A ∧
      ∀ B ⊆ A, B.Infinite → ¬ (A \ B).IsAsymptoticAddBasisOfOrder (k + 1) := by
  by_contra hcon
  push Not at hcon
  exact not_erdos_881_of_residueTrap hk fun k A hA =>
    let ⟨B, h1, h2, h3⟩ := hcon k A hA
    ⟨B, h1, h2, h3⟩

/-! ## Section 1: states, extension step, extension step implies P(k) -/

/-- Exactly-4-sums of `S` determine the multiset (`S` contains 0). -/
def IsB4 (S : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = 4 → t.card = 4 → (∀ x ∈ s, x ∈ S) → (∀ x ∈ t, x ∈ S) →
    s.sum = t.sum → s = t

/-- The exponent `a = (1 + 1/(8m))/m`, `m = k - 1`. -/
noncomputable def expo (k : ℕ) : ℝ := (1 + 1 / (8 * ((k : ℝ) - 1))) / ((k : ℝ) - 1)

structure St where
  O : Set ℕ
  v : ℕ
  b : ℕ
  Q : ℕ

/-- (S1)-(S4). -/
structure IsState (k T : ℕ) (s : St) : Prop where
  sub : ∀ x ∈ s.O, x ≤ s.v
  zero : 0 ∈ s.O
  b4 : IsB4 s.O
  card : (s.O.ncard : ℝ) ≤ (s.v : ℝ) ^ (2 * expo k)
  cover : ∀ n, T ≤ n → n ≤ s.v → IsSum k s.O n
  prime : s.Q.Prime
  v_eq : s.v = s.Q ^ (4 * (k - 1))
  b_mem : s.b ∈ s.O
  b_pos : 0 < s.b
  b_lt : s.b < s.Q
  b_le : 4 * s.b ≤ s.v
  b_class : ∀ x ∈ s.O, x % s.Q = s.b % s.Q → x = s.b
  zero_class : ∀ x ∈ s.O, x % s.Q = 0 → x = 0
  rich : ∀ r < s.Q, r ≠ 0 → r ≠ s.b → ∃ x ∈ s.O, ∃ y ∈ s.O, x ≠ y ∧
    4 * x ≤ s.v ∧ 4 * y ≤ s.v ∧ x % s.Q = r ∧ y % s.Q = r

/-- The extension step. -/
def ExtensionStep (k : ℕ) : Prop :=
  ∃ v₀ : ℕ, ∀ (T : ℕ) (s : St), IsState k T s → v₀ ≤ s.v →
    ∀ b' ∈ s.O, b' ≠ 0 → 4 * b' ≤ s.v →
      ∃ (n : ℕ) (s' : St), IsState k T s' ∧ s.v ^ (100 * (k - 1)) ≤ n ∧ s'.b = b' ∧
        s.O ⊆ s'.O ∧ (∀ x ∈ s'.O, x ∉ s.O → s.v < 4 * k * x) ∧ 4 * k * n < s'.v ∧
        ¬ IsSum (k + 1) ({x | x ∈ s'.O ∧ x ≤ n} \ {s.b}) n

/-- The initial state. -/
def InitialState (k : ℕ) : Prop :=
  ∀ v₀ : ℕ, ∃ (T : ℕ) (s : St), IsState k T s ∧ v₀ ≤ s.v

theorem residueTrap_of_extension {k : ℕ} (hk : 2 ≤ k) (hI : InitialState k)
    (hE : ExtensionStep k) : ResidueTrap k := by
  classical
  obtain ⟨v₀, hext⟩ := hE
  obtain ⟨T, s₀, hs₀, hv₀⟩ := hI v₀
  have key : ∀ (j : ℕ) (s : {s : St // IsState k T s ∧ v₀ ≤ s.v}),
      ∃ p : ℕ × {s : St // IsState k T s ∧ v₀ ≤ s.v},
        s.1.v ≤ p.1 ∧ (j ∈ s.1.O → j ≠ 0 → 4 * j ≤ s.1.v → p.2.1.b = j) ∧
        s.1.O ⊆ p.2.1.O ∧ (∀ x ∈ p.2.1.O, x ∉ s.1.O → s.1.v < 4 * k * x) ∧
        4 * k * p.1 < p.2.1.v ∧
        ¬ IsSum (k + 1) ({x | x ∈ p.2.1.O ∧ x ≤ p.1} \ {s.1.b}) p.1 := by
    rintro j ⟨s, hs, hv⟩
    have main : ∀ b' ∈ s.O, b' ≠ 0 → 4 * b' ≤ s.v →
        ∃ p : ℕ × {s : St // IsState k T s ∧ v₀ ≤ s.v},
          s.v ≤ p.1 ∧ p.2.1.b = b' ∧
          s.O ⊆ p.2.1.O ∧ (∀ x ∈ p.2.1.O, x ∉ s.O → s.v < 4 * k * x) ∧
          4 * k * p.1 < p.2.1.v ∧
          ¬ IsSum (k + 1) ({x | x ∈ p.2.1.O ∧ x ≤ p.1} \ {s.b}) p.1 := by
      intro b' hb' h0 h4
      obtain ⟨n, s', hs', hn, hb, hsub, hnew, hlt, hpr⟩ := hext T s hs hv b' hb' h0 h4
      have hvn : s.v ≤ n := le_trans (Nat.le_self_pow (by omega) s.v) hn
      have hnk : n ≤ 4 * k * n := Nat.le_mul_of_pos_left n (by omega)
      exact ⟨(n, ⟨s', hs', by omega⟩), hvn, hb, hsub, hnew, hlt, hpr⟩
    by_cases hj : j ∈ s.O ∧ j ≠ 0 ∧ 4 * j ≤ s.v
    · obtain ⟨p, h1, h2, h3⟩ := main j hj.1 hj.2.1 hj.2.2
      exact ⟨p, h1, fun _ _ _ => h2, h3⟩
    · obtain ⟨p, h1, -, h3⟩ := main s.b hs.b_mem (Nat.pos_iff_ne_zero.mp hs.b_pos) hs.b_le
      exact ⟨p, h1, fun a b c => absurd ⟨a, b, c⟩ hj, h3⟩
  choose F hF using key
  let sq : ℕ → {s : St // IsState k T s ∧ v₀ ≤ s.v} := fun j =>
    Nat.rec (motive := fun _ => {s : St // IsState k T s ∧ v₀ ≤ s.v}) ⟨s₀, hs₀, hv₀⟩
      (fun i s => (F (Nat.unpair i).1 s).2) j
  let N : ℕ → ℕ := fun j => (F (Nat.unpair j).1 (sq j)).1
  have hsq : ∀ j, sq (j + 1) = (F (Nat.unpair j).1 (sq j)).2 := fun j => rfl
  have hvN : ∀ j, (sq j).1.v ≤ N j := fun j => (hF (Nat.unpair j).1 (sq j)).1
  have hbj : ∀ j, (Nat.unpair j).1 ∈ (sq j).1.O → (Nat.unpair j).1 ≠ 0 →
      4 * (Nat.unpair j).1 ≤ (sq j).1.v → (sq (j + 1)).1.b = (Nat.unpair j).1 :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.1
  have hO : ∀ j, (sq j).1.O ⊆ (sq (j + 1)).1.O :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.1
  have hnew : ∀ j, ∀ x ∈ (sq (j + 1)).1.O, x ∉ (sq j).1.O → (sq j).1.v < 4 * k * x :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.1
  have hNv : ∀ j, 4 * k * N j < (sq (j + 1)).1.v :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.1
  have hpr : ∀ j, ¬ IsSum (k + 1) ({x | x ∈ (sq (j + 1)).1.O ∧ x ≤ N j} \ {(sq j).1.b}) (N j) :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.2
  have hk4 : ∀ x : ℕ, x ≤ 4 * k * x := fun x => Nat.le_mul_of_pos_left x (by omega)
  have hvlt : ∀ j, (sq j).1.v < (sq (j + 1)).1.v := fun j =>
    lt_of_le_of_lt ((hvN j).trans (hk4 (N j))) (hNv j)
  have hvmono : StrictMono fun j => (sq j).1.v := strictMono_nat_of_lt_succ hvlt
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (lt_of_le_of_lt (hk4 (N j)) (hNv j)) (hvN (j + 1))
  have hOmono : Monotone fun j => (sq j).1.O := monotone_nat_of_le_succ hO
  -- an element of a later stage that is absent at stage `i` is large
  have hlate : ∀ i d x, x ∈ (sq (i + d)).1.O → x ∉ (sq i).1.O → (sq i).1.v < 4 * k * x := by
    intro i d
    induction d with
    | zero => intro x hx hx'; exact absurd hx hx'
    | succ d ih =>
      intro x hx hx'
      by_cases h : x ∈ (sq (i + d)).1.O
      · exact ih x h hx'
      · exact lt_of_le_of_lt (hvmono.monotone (Nat.le_add_right i d)) (hnew (i + d) x hx h)
  have hstay : ∀ i j x, x ∈ (sq j).1.O → 4 * k * x ≤ (sq i).1.v → x ∈ (sq i).1.O := by
    intro i j x hx hle
    by_contra hxi
    rcases le_total j i with hji | hij
    · exact hxi (hOmono hji hx)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact absurd (hlate i d x hx hxi) (not_lt.mpr hle)
  let A : Set ℕ := {x | ∃ j, x ∈ (sq j).1.O}
  -- every nonzero element of `A` is the special element of some stage
  have hserve : ∀ a, a ∈ A ∧ a ≠ 0 → ∃ j, (sq j).1.b = a := by
    rintro a ⟨⟨i, hi⟩, h0⟩
    let j := Nat.pair a (max i (4 * a))
    have hja : (Nat.unpair j).1 = a := by simp [j]
    have hij : max i (4 * a) ≤ j := Nat.right_le_pair a _
    have hav : 4 * a ≤ (sq j).1.v :=
      ((le_max_right i (4 * a)).trans hij).trans (hvmono.le_apply (x := j))
    have hmem : a ∈ (sq j).1.O := hOmono ((le_max_left i (4 * a)).trans hij) hi
    refine ⟨j + 1, ?_⟩
    have := hbj j (by rw [hja]; exact hmem) (by rw [hja]; exact h0) (by rw [hja]; exact hav)
    rw [this, hja]
  have hpriv : ∀ j, ¬ IsSum (k + 1) (A \ {(sq j).1.b}) (N j) := by
    rintro j ⟨f, hf, hs⟩
    refine hpr j ⟨f, fun i => ⟨⟨?_, ?_⟩, (hf i).2⟩, hs⟩
    · obtain ⟨l, hl⟩ := (hf i).1
      have hle : f i ≤ N j := hs ▸ Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      exact hstay (j + 1) l (f i) hl
        ((Nat.mul_le_mul_left (4 * k) hle).trans (hNv j).le)
    · exact hs ▸ Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let J : ℕ → ℕ := fun a => if h : ∃ j, (sq j).1.b = a then Nat.find h else 0
  have hJ : ∀ a, (∃ j, (sq j).1.b = a) → (sq (J a)).1.b = a := by
    intro a h
    have : J a = Nat.find h := by simp only [J, dif_pos h]
    rw [this]
    exact Nat.find_spec h
  refine ⟨A, T, ⟨0, (sq 0).2.1.zero⟩, ?_, fun a => N (J a), ?_, ?_⟩
  · intro n hn
    exact ((sq n).2.1.cover n hn (hvmono.le_apply (x := n))).mono fun x hx => ⟨n, hx⟩
  · intro a ha a' ha' heq
    have hJJ : J a = J a' := hNmono.injective heq
    rw [← hJ a (hserve a ha), ← hJ a' (hserve a' ha'), hJJ]
  · intro a ha h0
    have h := hpriv (J a)
    rwa [hJ a (hserve a ⟨ha, h0⟩)] at h

end Erdos881No

end

/-! ## Recursion -/

/-! # Recursion, for an abstract state predicate -/

section
open Set Filter

namespace Erdos881No

theorem residueTrap_of_stage {k κ T₀ : ℕ} {σ : Type*} (P : σ → Prop) (O : σ → Set ℕ)
    (v b : σ → ℕ) (hκ : 1 ≤ κ)
    (hzero : ∀ s, P s → 0 ∈ O s)
    (hbmem : ∀ s, P s → b s ∈ O s) (hbpos : ∀ s, P s → b s ≠ 0)
    (hcover : ∀ s, P s → ∀ g, T₀ ≤ g → g ≤ v s → IsSum k (O s) g)
    (hstart : ∃ s, P s)
    (hstage : ∀ s, P s → ∀ b' ∈ O s, b' ≠ 0 → ∃ (n : ℕ) (s' : σ), P s' ∧ v s ≤ n ∧ b s' = b' ∧
      O s ⊆ O s' ∧ (∀ x ∈ O s', x ∉ O s → v s < κ * x) ∧ κ * n < v s' ∧
      ¬ IsSum (k + 1) ({x | x ∈ O s' ∧ x ≤ n} \ {b s}) n) : ResidueTrap k := by
  classical
  obtain ⟨s₀, hs₀⟩ := hstart
  have key : ∀ (j : ℕ) (s : {s : σ // P s}), ∃ p : ℕ × {s : σ // P s},
      v s.1 ≤ p.1 ∧ (j ∈ O s.1 → j ≠ 0 → b p.2.1 = j) ∧ O s.1 ⊆ O p.2.1 ∧
      (∀ x ∈ O p.2.1, x ∉ O s.1 → v s.1 < κ * x) ∧ κ * p.1 < v p.2.1 ∧
      ¬ IsSum (k + 1) ({x | x ∈ O p.2.1 ∧ x ≤ p.1} \ {b s.1}) p.1 := by
    rintro j ⟨s, hs⟩
    by_cases hj : j ∈ O s ∧ j ≠ 0
    · obtain ⟨n, s', hs', hn, hb, h⟩ := hstage s hs j hj.1 hj.2
      exact ⟨(n, ⟨s', hs'⟩), hn, fun _ _ => hb, h⟩
    · obtain ⟨n, s', hs', hn, -, h⟩ := hstage s hs (b s) (hbmem s hs) (hbpos s hs)
      exact ⟨(n, ⟨s', hs'⟩), hn, fun h1 h2 => absurd ⟨h1, h2⟩ hj, h⟩
  choose F hF using key
  let sq : ℕ → {s : σ // P s} := fun j =>
    Nat.rec (motive := fun _ => {s : σ // P s}) ⟨s₀, hs₀⟩ (fun i s => (F (Nat.unpair i).1 s).2) j
  let N : ℕ → ℕ := fun j => (F (Nat.unpair j).1 (sq j)).1
  have hvN : ∀ j, v (sq j).1 ≤ N j := fun j => (hF (Nat.unpair j).1 (sq j)).1
  have hbj : ∀ j, (Nat.unpair j).1 ∈ O (sq j).1 → (Nat.unpair j).1 ≠ 0 →
      b (sq (j + 1)).1 = (Nat.unpair j).1 := fun j => (hF (Nat.unpair j).1 (sq j)).2.1
  have hO : ∀ j, O (sq j).1 ⊆ O (sq (j + 1)).1 := fun j => (hF (Nat.unpair j).1 (sq j)).2.2.1
  have hnew : ∀ j, ∀ x ∈ O (sq (j + 1)).1, x ∉ O (sq j).1 → v (sq j).1 < κ * x :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.1
  have hNv : ∀ j, κ * N j < v (sq (j + 1)).1 := fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.1
  have hpr : ∀ j, ¬ IsSum (k + 1) ({x | x ∈ O (sq (j + 1)).1 ∧ x ≤ N j} \ {b (sq j).1}) (N j) :=
    fun j => (hF (Nat.unpair j).1 (sq j)).2.2.2.2.2
  have hκ4 : ∀ x : ℕ, x ≤ κ * x := fun x => Nat.le_mul_of_pos_left x (by omega)
  have hvlt : ∀ j, v (sq j).1 < v (sq (j + 1)).1 := fun j =>
    lt_of_le_of_lt ((hvN j).trans (hκ4 (N j))) (hNv j)
  have hvmono : StrictMono fun j => v (sq j).1 := strictMono_nat_of_lt_succ hvlt
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (lt_of_le_of_lt (hκ4 (N j)) (hNv j)) (hvN (j + 1))
  have hOmono : Monotone fun j => O (sq j).1 := monotone_nat_of_le_succ hO
  have hlate : ∀ i d x, x ∈ O (sq (i + d)).1 → x ∉ O (sq i).1 → v (sq i).1 < κ * x := by
    intro i d
    induction d with
    | zero => intro x hx hx'; exact absurd hx hx'
    | succ d ih =>
      intro x hx hx'
      by_cases h : x ∈ O (sq (i + d)).1
      · exact ih x h hx'
      · exact lt_of_le_of_lt (hvmono.monotone (Nat.le_add_right i d)) (hnew (i + d) x hx h)
  have hstay : ∀ i j x, x ∈ O (sq j).1 → κ * x ≤ v (sq i).1 → x ∈ O (sq i).1 := by
    intro i j x hx hle
    by_contra hxi
    rcases le_total j i with hji | hij
    · exact hxi (hOmono hji hx)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact absurd (hlate i d x hx hxi) (not_lt.mpr hle)
  let A : Set ℕ := {x | ∃ j, x ∈ O (sq j).1}
  have hserve : ∀ a, a ∈ A ∧ a ≠ 0 → ∃ j, b (sq j).1 = a := by
    rintro a ⟨⟨i, hi⟩, h0⟩
    have hja : (Nat.unpair (Nat.pair a i)).1 = a := by simp
    have hmem : a ∈ O (sq (Nat.pair a i)).1 := hOmono (Nat.right_le_pair a i) hi
    refine ⟨Nat.pair a i + 1, ?_⟩
    rw [hbj (Nat.pair a i) (by rw [hja]; exact hmem) (by rw [hja]; exact h0), hja]
  have hpriv : ∀ j, ¬ IsSum (k + 1) (A \ {b (sq j).1}) (N j) := by
    rintro j ⟨f, hf, hs⟩
    have hle : ∀ i, f i ≤ N j := fun i => hs ▸ Finset.single_le_sum (f := f)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine hpr j ⟨f, fun i => ⟨⟨?_, hle i⟩, (hf i).2⟩, hs⟩
    obtain ⟨l, hl⟩ := (hf i).1
    exact hstay (j + 1) l (f i) hl ((Nat.mul_le_mul_left κ (hle i)).trans (hNv j).le)
  let J : ℕ → ℕ := fun a => if h : ∃ j, b (sq j).1 = a then Nat.find h else 0
  have hJ : ∀ a, (∃ j, b (sq j).1 = a) → b (sq (J a)).1 = a := by
    intro a h
    have : J a = Nat.find h := by simp only [J, dif_pos h]
    rw [this]
    exact Nat.find_spec h
  refine ⟨A, T₀, ⟨0, hzero _ (sq 0).2⟩, ?_, fun a => N (J a), ?_, ?_⟩
  · intro n hn
    exact (hcover _ (sq n).2 n hn (hvmono.le_apply (x := n))).mono fun x hx => ⟨n, hx⟩
  · intro a ha a' ha' heq
    have hJJ : J a = J a' := hNmono.injective heq
    rw [← hJ a (hserve a ha), ← hJ a' (hserve a' ha'), hJJ]
  · intro a ha h0
    have h := hpriv (J a)
    rwa [hJ a (hserve a ⟨ha, h0⟩)] at h

end Erdos881No

end

/-! ## LabelCount -/

/-!
# Counting lemmas L1-L5
Labels `z : ι → ℕ` with `z i ∈ J i`; `Fintype.piFinset J` is the set of all labelings.
-/

section
namespace Erdos881No

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι → Finset ℕ)

/-- L1: a linear form with a nonzero coefficient at `a` takes a given value rarely. -/
theorem card_linear_mul_le (α : ι → ℤ) {a : ι} (ha : α a ≠ 0) (τ : ℤ) :
    #{z ∈ Fintype.piFinset J | ∑ i, α i * (z i : ℤ) = τ} * #(J a) ≤ #(Fintype.piFinset J) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 a p.2) ?_ ?_
  · rintro ⟨z, t⟩ h
    have h' := mem_product.mp (mem_coe.mp h)
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_)
    by_cases hi : i = a
    · subst hi
      simpa using h'.2
    · simpa [hi] using hz i
  · rintro ⟨z, t⟩ h ⟨z', t'⟩ h' heq
    have hz := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
    have hz' := (mem_filter.mp (mem_product.mp (mem_coe.mp h')).1).2
    have hoff : ∀ i, i ≠ a → z i = z' i := fun i hi => by simpa [hi] using congrFun heq i
    have ht : t = t' := by simpa using congrFun heq a
    have hrest : ∑ i ∈ univ.erase a, α i * (z i : ℤ) = ∑ i ∈ univ.erase a, α i * (z' i : ℤ) :=
      sum_congr rfl fun i hi => by rw [hoff i (ne_of_mem_erase hi)]
    rw [← add_sum_erase univ _ (mem_univ a)] at hz hz'
    have hmul : α a * (z a : ℤ) = α a * (z' a : ℤ) := by linarith
    have hza : z a = z' a := by exact_mod_cast mul_left_cancel₀ ha hmul
    have hzz : z = z' := funext fun i => by
      by_cases hi : i = a
      · rw [hi]; exact hza
      · exact hoff i hi
    rw [hzz, ht]

/-- L2: two independent linear forms. -/
theorem card_two_linear_mul_le (α β : ι → ℤ) {a b : ι} (hdet : α a * β b - α b * β a ≠ 0)
    (σ τ : ℤ) :
    #{z ∈ Fintype.piFinset J | ∑ i, α i * (z i : ℤ) = σ ∧ ∑ i, β i * (z i : ℤ) = τ} *
      (#(J a) * #(J b)) ≤ #(Fintype.piFinset J) := by
  have hab : a ≠ b := by
    rintro rfl
    exact hdet (by ring)
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn
    (fun p => Function.update (Function.update p.1 a p.2.1) b p.2.2) ?_ ?_
  · rintro ⟨z, t, u⟩ h
    have h' := mem_product.mp (mem_coe.mp h)
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    have htu := mem_product.mp h'.2
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_)
    by_cases hib : i = b
    · subst hib
      simpa using htu.2
    · by_cases hia : i = a
      · subst hia
        simpa [hib] using htu.1
      · simpa [hia, hib] using hz i
  · rintro ⟨z, t, u⟩ h ⟨z', t', u'⟩ h' heq
    obtain ⟨hz1, hz2⟩ := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
    obtain ⟨hz1', hz2'⟩ := (mem_filter.mp (mem_product.mp (mem_coe.mp h')).1).2
    have hoff : ∀ i, i ≠ a → i ≠ b → z i = z' i := fun i hia hib => by
      simpa [hia, hib] using congrFun heq i
    have hu : u = u' := by simpa using congrFun heq b
    have ht : t = t' := by simpa [hab] using congrFun heq a
    have hbm : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    have hrest : ∀ γ : ι → ℤ, ∑ i ∈ (univ.erase a).erase b, γ i * (z i : ℤ) =
        ∑ i ∈ (univ.erase a).erase b, γ i * (z' i : ℤ) := fun γ =>
      sum_congr rfl fun i hi => by
        rw [hoff i (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)]
    rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase _ _ hbm] at hz1 hz2 hz1' hz2'
    have e1 := hrest α
    have e2 := hrest β
    set x : ℤ := (z a : ℤ) - z' a with hx
    set y : ℤ := (z b : ℤ) - z' b with hy
    have f1 : α a * x + α b * y = 0 := by rw [hx, hy]; linarith
    have f2 : β a * x + β b * y = 0 := by rw [hx, hy]; linarith
    have hx0 : x = 0 := by
      have : (α a * β b - α b * β a) * x = 0 := by linear_combination β b * f1 - α b * f2
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hy0 : y = 0 := by
      have : (α a * β b - α b * β a) * y = 0 := by linear_combination α a * f2 - β a * f1
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hza : z a = z' a := by
      have : (z a : ℤ) = z' a := by linarith
      exact_mod_cast this
    have hzb : z b = z' b := by
      have : (z b : ℤ) = z' b := by linarith
      exact_mod_cast this
    have hzz : z = z' := funext fun i => by
      by_cases hia : i = a
      · rw [hia]; exact hza
      · by_cases hib : i = b
        · rw [hib]; exact hzb
        · exact hoff i hia hib
    rw [hzz, ht, hu]

/-- L3: a form with coefficient `±1` at `a`, modulo `q'`. -/
theorem card_congr_mul_le (α : ι → ℤ) {a : ι} (ha : α a = 1 ∨ α a = -1) (q' c : ℕ) (r : ℤ)
    (hc : ∀ t₀ : ℕ, #((J a).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c) :
    #{z ∈ Fintype.piFinset J | (q' : ℤ) ∣ ∑ i, α i * (z i : ℤ) - r} * #(J a) ≤
      c * #(Fintype.piFinset J) := by
  rw [← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun p => Function.update p.1 a p.2) ?_ c ?_
  · rintro ⟨z, t⟩ h
    have h' := mem_product.mp h
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = a
    · subst hi
      simpa using h'.2
    · simpa [hi] using hz i
  · intro w _
    rcases eq_empty_or_nonempty
      {p ∈ ({z ∈ Fintype.piFinset J | (q' : ℤ) ∣ ∑ i, α i * (z i : ℤ) - r} ×ˢ J a) |
        Function.update p.1 a p.2 = w} with h0 | ⟨⟨z₀, t₀⟩, h₀⟩
    · rw [h0]; simp
    · refine le_trans (card_le_card_of_injOn (fun p => p.1 a) ?_ ?_) (hc (z₀ a))
      · rintro ⟨z, t⟩ h
        obtain ⟨hp, hw⟩ := mem_filter.mp (mem_coe.mp h)
        obtain ⟨hp₀, hw₀⟩ := mem_filter.mp h₀
        obtain ⟨hzJ, hzd⟩ := mem_filter.mp (mem_product.mp hp).1
        have hzd₀ := (mem_filter.mp (mem_product.mp hp₀).1).2
        have hoff : ∀ i, i ≠ a → z i = z₀ i := fun i hi => by
          simpa [hi] using congrFun (hw.trans hw₀.symm) i
        refine mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mp hzJ a, ?_⟩)
        have hrest : ∑ i ∈ univ.erase a, α i * (z i : ℤ) = ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) :=
          sum_congr rfl fun i hi => by rw [hoff i (ne_of_mem_erase hi)]
        rw [← add_sum_erase univ _ (mem_univ a)] at hzd hzd₀
        have hd : (q' : ℤ) ∣ α a * ((z a : ℤ) - z₀ a) := by
          have := dvd_sub hzd hzd₀
          rw [hrest] at this
          have e : α a * ((z a : ℤ) - z₀ a) =
              α a * (z a : ℤ) + ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) - r -
                (α a * (z₀ a : ℤ) + ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) - r) := by ring
          rw [e]; exact this
        rcases ha with h1 | h1
        · simpa [h1] using hd
        · rw [h1, neg_one_mul] at hd
          exact (dvd_neg).mp hd
      · rintro ⟨z, t⟩ h ⟨z', t'⟩ h' heq
        have hw := (mem_filter.mp (mem_coe.mp h)).2
        have hw' := (mem_filter.mp (mem_coe.mp h')).2
        have hupd : Function.update z a t = Function.update z' a t' := hw.trans hw'.symm
        have ht : t = t' := by simpa using congrFun hupd a
        have hzz : z = z' := funext fun i => by
          by_cases hi : i = a
          · rw [hi]; exact heq
          · simpa [hi] using congrFun hupd i
        rw [hzz, ht]

/-- L4 (Bernoulli), with `D = J - c`. -/
theorem pow_mul_le_pow_succ (D c K : ℕ) : D ^ K * (D + c + K * c) ≤ (D + c) ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : D * (D + c + (K + 1) * c) ≤ (D + c) * (D + c + K * c) := by
      have : (D + c) * (D + c + K * c) = D * (D + c + (K + 1) * c) + (c * c + K * c * c) := by ring
      omega
    calc D ^ (K + 1) * (D + c + (K + 1) * c) = D ^ K * (D * (D + c + (K + 1) * c)) := by ring
      _ ≤ D ^ K * ((D + c) * (D + c + K * c)) := Nat.mul_le_mul_left _ h1
      _ = (D + c) * (D ^ K * (D + c + K * c)) := by ring
      _ ≤ (D + c) * (D + c) ^ (K + 1) := Nat.mul_le_mul_left _ ih
      _ = (D + c) ^ (K + 1 + 1) := by ring

/-- L4, second part: functions into `Jb` that avoid `C`. -/
theorem card_avoid {K : ℕ} (Jb C : Finset ℕ) (hC : C ⊆ Jb) :
    #{x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} = (#Jb - #C) ^ K := by
  have : {x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} =
      Fintype.piFinset (fun _ : Fin K => Jb \ C) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, mem_sdiff]
    exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_sdiff_of_subset hC]

/-- L5 (choice): at most seven bad sets, each at most an eighth, do not cover. -/
theorem exists_good {β κ : Type*} [DecidableEq β] (Ω : Finset β) (hΩ : Ω.Nonempty)
    (I : Finset κ) (hI : #I ≤ 7) (Bad : κ → Finset β) (hBad : ∀ i ∈ I, 8 * #(Bad i) ≤ #Ω) :
    ∃ z ∈ Ω, ∀ i ∈ I, z ∉ Bad i := by
  by_contra hcon
  push Not at hcon
  have hsub : Ω ⊆ I.biUnion Bad := fun z hz => by
    obtain ⟨i, hi, hb⟩ := hcon z hz
    exact mem_biUnion.mpr ⟨i, hi, hb⟩
  have h1 : #Ω ≤ ∑ i ∈ I, #(Bad i) := (card_le_card hsub).trans card_biUnion_le
  have h2 : 8 * ∑ i ∈ I, #(Bad i) ≤ #I * #Ω := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hBad
  have h3 : 0 < #Ω := card_pos.mpr hΩ
  have h4 : #I * #Ω ≤ 7 * #Ω := Nat.mul_le_mul_right _ hI
  omega

end Erdos881No

end

/-! ## B5 -/

/-! # B5 sets: L6 and "a large element keeps B5" -/

section
namespace Erdos881No

open Finset

/-- Sums of at most five nonzero elements of `S` determine the multiset. -/
def B5 (S : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ S ∧ x ≠ 0) → (∀ x ∈ t, x ∈ S ∧ x ≠ 0) →
    s.card ≤ 5 → t.card ≤ 5 → s.sum = t.sum → s = t

lemma B5.mono {S S' : Set ℕ} (h : B5 S') (hSS : S ⊆ S') : B5 S := fun s t hs ht =>
  h s t (fun x hx => ⟨hSS (hs x hx).1, (hs x hx).2⟩) (fun x hx => ⟨hSS (ht x hx).1, (ht x hx).2⟩)

lemma sum_lt_of_small {w : ℕ} (hw : 0 < w) {s : Multiset ℕ} (hs : ∀ x ∈ s, 5 * x < w)
    (hc : s.card ≤ 5) : s.sum < w := by
  have h1 : s.sum ≤ s.card • ((w - 1) / 5) :=
    Multiset.sum_le_card_nsmul s _ fun x hx => by have := hs x hx; omega
  have h2 : s.card • ((w - 1) / 5) ≤ 5 * ((w - 1) / 5) := by
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hc
  omega

/-- The part of a multiset equal to `w`, and the rest. -/
lemma sum_eq_count_add (w : ℕ) (s : Multiset ℕ) :
    s.sum = s.count w * w + (s.filter (· ≠ w)).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (· = w) s]
  rw [Multiset.sum_add, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul]

/-- A new element larger than five times every old one keeps B5. -/
theorem B5.insert_large {S : Set ℕ} {w : ℕ} (hS : B5 S) (hw0 : 0 < w)
    (hw : ∀ x ∈ S, 5 * x < w) : B5 (insert w S) := by
  have small : ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ insert w S ∧ x ≠ 0) → s.card ≤ 5 →
      (∀ x ∈ s.filter (· ≠ w), x ∈ S ∧ x ≠ 0) ∧ (s.filter (· ≠ w)).card ≤ 5 ∧
        (s.filter (· ≠ w)).sum < w := by
    intro s hs hc
    have h1 : ∀ x ∈ s.filter (· ≠ w), x ∈ S ∧ x ≠ 0 := fun x hx => by
      obtain ⟨hxs, hxw⟩ := Multiset.mem_filter.mp hx
      exact ⟨(hs x hxs).1.resolve_left hxw, (hs x hxs).2⟩
    have h2 : (s.filter (· ≠ w)).card ≤ 5 :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans hc
    exact ⟨h1, h2, sum_lt_of_small hw0 (fun x hx => hw x (h1 x hx).1) h2⟩
  intro s t hs ht hcs hct hst
  obtain ⟨hs1, hs2, hs3⟩ := small s hs hcs
  obtain ⟨ht1, ht2, ht3⟩ := small t ht hct
  rw [sum_eq_count_add w s, sum_eq_count_add w t] at hst
  have hcount : s.count w = t.count w := by
    rcases lt_trichotomy (s.count w) (t.count w) with h | h | h
    · have : (s.count w + 1) * w ≤ t.count w * w := Nat.mul_le_mul_right w h
      have e : (s.count w + 1) * w = s.count w * w + w := by ring
      omega
    · exact h
    · have : (t.count w + 1) * w ≤ s.count w * w := Nat.mul_le_mul_right w h
      have e : (t.count w + 1) * w = t.count w * w + w := by ring
      omega
  have hrest : s.filter (· ≠ w) = t.filter (· ≠ w) :=
    hS _ _ hs1 ht1 hs2 ht2 (by rw [hcount] at hst; omega)
  rw [← Multiset.filter_add_not (· = w) s, ← Multiset.filter_add_not (· = w) t,
    Multiset.filter_eq', Multiset.filter_eq', hcount]
  exact congrArg _ hrest

/-- The value of an atom: nothing, an old element, or a label. -/
def atomVal {Λ : Type*} {Old : Finset ℕ} (val : Λ → ℕ) : Option (Old ⊕ Λ) → ℕ
  | none => 0
  | some (Sum.inl x) => x
  | some (Sum.inr l) => val l

lemma exists_fin (m : ℕ) (u : Multiset ℕ) (h : u.card = m) :
    ∃ a : Fin m → ℕ, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-- A multiset of at most five naturals, padded with zeros to a function on `Fin 5`. -/
lemma exists_fin5 (s : Multiset ℕ) (hs : s.card ≤ 5) :
    ∃ a : Fin 5 → ℕ, (univ : Finset (Fin 5)).val.map a = s + Multiset.replicate (5 - s.card) 0 :=
  exists_fin 5 _ (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)

/-- L6: B5 from codes. -/
theorem B5_of_codes {Λ : Type*} [DecidableEq Λ] (Old : Finset ℕ) (hOld : B5 (Old : Set ℕ))
    (val : Λ → ℕ)
    (h : ∀ p p' : Fin 5 → Option (Old ⊕ Λ),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) →
        ∑ i, atomVal val (p i) ≠ ∑ i, atomVal val (p' i)) :
    B5 ((Old : Set ℕ) ∪ Set.range val) := by
  classical
  -- one fixed atom for each value
  let lift : ℕ → Option (Old ⊕ Λ) := fun x =>
    if hx : x ∈ Old then some (Sum.inl ⟨x, hx⟩)
    else if hr : ∃ l, val l = x then (if x = 0 then none else some (Sum.inr hr.choose)) else none
  have hlift0 : 0 ∉ Old → lift 0 = none := fun h0 => by
    simp only [lift, dif_neg h0]; split_ifs <;> rfl
  have hval : ∀ x, (x ∈ (Old : Set ℕ) ∪ Set.range val ∨ x = 0) → atomVal val (lift x) = x := by
    intro x hx
    by_cases hxO : x ∈ Old
    · simp [lift, hxO, atomVal]
    · by_cases h0 : x = 0
      · subst h0; rw [hlift0 hxO]; rfl
      · have hr : ∃ l, val l = x := by
          rcases hx with (hx | hx) | hx
          · exact absurd (mem_coe.mp hx) hxO
          · exact hx
          · exact absurd hx h0
        simp only [lift, dif_neg hxO, dif_pos hr, if_neg h0, atomVal]
        exact hr.choose_spec
  -- the atom of a new value determines the value
  have hnew : ∀ x, x ∉ Old → x ≠ 0 → (∃ l, val l = x) →
      ∃ l, lift x = some (Sum.inr l) ∧ ∀ y, lift y = some (Sum.inr l) ↔ y = x := by
    intro x hxO h0 hr
    have hx : lift x = some (Sum.inr hr.choose) := by
      simp only [lift, dif_neg hxO, dif_pos hr, if_neg h0]
    refine ⟨hr.choose, hx, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
    have hyO : y ∉ Old := fun hyO => by simp [lift, hyO] at hy
    have hyr : ∃ l, val l = y := by
      by_contra hyr
      simp [lift, hyO, hyr] at hy
    have hy0 : y ≠ 0 := fun hy0 => by simp [lift, hyO, hyr, hy0] at hy
    have hy' : hyr.choose = hr.choose := by
      simpa only [lift, dif_neg hyO, dif_pos hyr, if_neg hy0, Option.some.injEq,
        Sum.inr.injEq] using hy
    rw [← hyr.choose_spec, hy', hr.choose_spec]
  intro s t hs ht hcs hct hst
  obtain ⟨a, ha⟩ := exists_fin5 s hcs
  obtain ⟨c, hc⟩ := exists_fin5 t hct
  -- every entry of the padded function has a value
  have mem_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (∀ x ∈ u, x ∈ (Old : Set ℕ) ∪ Set.range val ∧ x ≠ 0) →
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∀ i, f i ∈ (Old : Set ℕ) ∪ Set.range val ∨ f i = 0 := by
    intro u f hu hf i
    have : f i ∈ u + Multiset.replicate (5 - u.card) 0 := by
      rw [← hf]; exact Multiset.mem_map_of_mem f (mem_univ i)
    rcases Multiset.mem_add.mp this with h1 | h1
    · exact Or.inl (hu _ h1).1
    · exact Or.inr (Multiset.eq_of_mem_replicate h1)
  have sum_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∑ i, f i = u.sum := by
    intro u f hf
    have : ∑ i, f i = ((univ : Finset (Fin 5)).val.map f).sum := rfl
    rw [this, hf]; simp
  have count_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∀ x, x ≠ 0 → #{i | f i = x} = u.count x := by
    intro u f hf x hx
    have h1 : ((univ : Finset (Fin 5)).val.map f).count x = u.count x := by
      rw [hf, Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hx), add_zero]
    rw [← h1, Multiset.count_map, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  have hsum : ∑ i, atomVal val (lift (a i)) = ∑ i, atomVal val (lift (c i)) := by
    rw [sum_congr rfl fun i _ => hval _ (mem_of s a hs ha i),
      sum_congr rfl fun i _ => hval _ (mem_of t c ht hc i), sum_of s a ha, sum_of t c hc, hst]
  have hcounts : ∀ x, x ∉ Old → x ≠ 0 → s.count x = t.count x := by
    intro x hxO h0
    by_cases hr : ∃ l, val l = x
    · obtain ⟨l, -, hl⟩ := hnew x hxO h0 hr
      by_contra hne
      refine h (fun i => lift (a i)) (fun i => lift (c i)) ⟨l, ?_⟩ hsum
      simp only [hl]
      rw [count_of s a ha x h0, count_of t c hc x h0]
      exact hne
    · have hxs : x ∉ s := fun hx => by
        rcases (hs x hx).1 with h1 | h1
        · exact hxO (mem_coe.mp h1)
        · exact hr h1
      have hxt : x ∉ t := fun hx => by
        rcases (ht x hx).1 with h1 | h1
        · exact hxO (mem_coe.mp h1)
        · exact hr h1
      rw [Multiset.count_eq_zero_of_notMem hxs, Multiset.count_eq_zero_of_notMem hxt]
  have hnewpart : s.filter (· ∉ Old) = t.filter (· ∉ Old) := by
    ext x
    simp only [Multiset.count_filter]
    by_cases hxO : x ∈ Old
    · simp [hxO]
    · simp only [hxO, not_false_eq_true, if_true]
      by_cases h0 : x = 0
      · subst h0
        rw [Multiset.count_eq_zero_of_notMem fun hx => (hs 0 hx).2 rfl,
          Multiset.count_eq_zero_of_notMem fun hx => (ht 0 hx).2 rfl]
      · exact hcounts x hxO h0
  have es := Multiset.filter_add_not (· ∈ Old) s
  have et := Multiset.filter_add_not (· ∈ Old) t
  have hold : s.filter (· ∈ Old) = t.filter (· ∈ Old) := by
    refine hOld _ _ (fun x hx => ?_) (fun x hx => ?_)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) ?_
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (hs x h1).2⟩
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (ht x h1).2⟩
    · have e1 := congrArg Multiset.sum es
      have e2 := congrArg Multiset.sum et
      rw [Multiset.sum_add] at e1 e2
      rw [hnewpart] at e1
      omega
  rw [← es, ← et, hold, hnewpart]

end Erdos881No

end

/-! ## Core17 -/

/-!
# Erdős 881 at k = 17: node statements and assembly

Each node is a `Prop`. A node file proves
* `theorem BEL : BELStmt`
* `theorem LEV (h : BELStmt) : LEVStmt`
* `theorem LOW (h : LEVStmt) : LOWStmt`
* `theorem PLANT : PLANTStmt`
* `theorem stage_step (h1 : LEVStmt) (h2 : LOWStmt) (h3 : PLANTStmt) : StageStmt`
* `theorem start_state (h : LOWStmt) : StartStmt`
The assembly `residueTrap17_of_nodes` uses only `StageStmt` and `StartStmt`.
-/

section
open Finset

namespace Erdos881No

/-- `lo i = T ^ 47`, `T = 4 ^ i`. -/
def lo (i : ℕ) : ℕ := 4 ^ (47 * i)

/-- `hi i = lo (i + 1)`. -/
def hi (i : ℕ) : ℕ := 4 ^ 47 * lo i

def kap : ℕ := 128 * 4 ^ 47

def C1 : ℕ := 2 ^ 256

/-- `z` is allowed: `Q * z` avoids the class of `b'` modulo `Q'`. -/
def Al (Q Q' b' z : ℕ) : Prop := ¬ Q * z ≡ b' [MOD Q']

/-- No nonempty multiset of fewer than 16 elements of `G` sums into `Ta`, none of 16 into `H`. -/
def ForbFree (H Ta G : Finset ℕ) : Prop :=
  ∀ s : Multiset ℕ, s ≠ 0 → (∀ x ∈ s, x ∈ G) →
    (s.card < 16 → s.sum ∉ Ta) ∧ (s.card = 16 → s.sum ∉ H)

/-- The set `Old ∪ Q • X`. -/
def oldU (Q : ℕ) (Old X : Finset ℕ) : Finset ℕ := Old ∪ X.image (Q * ·)

/-- Section 2: one phase at level `i`. -/
def BELStmt : Prop :=
  ∀ (Q Q' b' i S0 : ℕ) (H Ta Old G U : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → C1 * (S0 + 1) ≤ 2 ^ i →
    #H ≤ S0 → #Ta ≤ S0 → (∀ g ∈ G, Q * g ∈ Old) → B5 (Old : Set ℕ) → #Old ≤ (4 ^ i) ^ 4 →
    #G ≤ 3040 * 64 ^ i → ForbFree H Ta G → (∀ u ∈ U, lo i ≤ u ∧ u ≤ hi i ∧ u ∉ H) →
    ∃ V Bad : Finset ℕ, (∀ z ∈ V, lo i < 64 * z ∧ z ≤ hi i ∧ Al Q Q' b' z) ∧ #V ≤ 16 * 64 ^ i ∧
      B5 (oldU Q Old V : Set ℕ) ∧ ForbFree H Ta (G ∪ V) ∧ Bad ⊆ U ∧ 2 ^ i * #Bad ≤ #U ∧
      ∀ u ∈ U, u ∉ Bad → IsSum 16 (V : Set ℕ) u

/-- Section 3, LEV: one level. -/
def LEVStmt : Prop :=
  ∀ (Q Q' b' i S0 : ℕ) (H Ta Old G : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → C1 * (S0 + 1) ≤ 2 ^ i →
    #H ≤ S0 → #Ta ≤ S0 → (∀ g ∈ G, Q * g ∈ Old) → B5 (Old : Set ℕ) → 2 * #Old ≤ (4 ^ i) ^ 4 →
    #G ≤ 1520 * 64 ^ i → ForbFree H Ta G →
    ∃ X : Finset ℕ, (∀ z ∈ X, lo i < 64 * z ∧ z ≤ hi i ∧ Al Q Q' b' z) ∧ #X ≤ 1520 * 64 ^ i ∧
      B5 (oldU Q Old X : Set ℕ) ∧ ForbFree H Ta (G ∪ X) ∧
      ∀ u, lo i ≤ u → u ≤ hi i → u ∉ H → IsSum 16 (X : Set ℕ) u

/-- Section 3, LOW: a run of levels with no forbidden targets. -/
def LOWStmt : Prop :=
  ∀ (Q Q' b' ia ib : ℕ) (Old : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → C1 ≤ 2 ^ ia → ia ≤ ib →
    B5 (Old : Set ℕ) → 4 * #Old ≤ 256 ^ ia →
    ∃ X : Finset ℕ, (∀ z ∈ X, lo ia < 64 * z ∧ z ≤ hi ib ∧ Al Q Q' b' z) ∧
      #X ≤ 1600 * 64 ^ ib ∧ B5 (oldU Q Old X : Set ℕ) ∧
      ∀ u, lo ia ≤ u → u ≤ hi ib → IsSum 16 (X : Set ℕ) u

/-- Section 4: planting. `Ka` is the set of the values `κ_γ`. -/
def PLANTStmt : Prop :=
  ∀ (Q Q' b b' v n i : ℕ) (O Xs Ka : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → 64 * #Ka ≤ Q' →
    C1 * ((1 + #O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ i →
    (∀ x ∈ O, x ≤ v) → b ∈ O → 0 < b → b < Q → n ≡ b [MOD Q] →
    (∀ x ∈ O, x ≡ b [MOD Q] → x = b) → B5 (oldU Q O Xs : Set ℕ) → #Xs ≤ 3200 * 64 ^ i →
    ¬ IsSum 18 ((oldU Q O Xs : Set ℕ) \ {b}) n →
    (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i ∧
      ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU Q O Xs : Set ℕ) \ {b}) → ∑ j, f j + Q * κ ≠ n) →
    ∃ P : Finset ℕ, (∀ z ∈ P, 4 * lo i < z ∧ z ≤ 13 * lo i ∧ Al Q Q' b' z) ∧ #P ≤ 14 * #Ka ∧
      (∀ κ ∈ Ka, IsSum 14 (P : Set ℕ) κ) ∧ B5 (oldU Q O (Xs ∪ P) : Set ℕ) ∧
      ¬ IsSum 18 ((oldU Q O (Xs ∪ P) : Set ℕ) \ {b}) n

structure St17 where
  O : Finset ℕ
  v : ℕ
  b : ℕ
  Q : ℕ
  ia : ℕ

/-- Section 5: the state. -/
structure IsSt17 (T0 : ℕ) (s : St17) : Prop where
  zero : 0 ∈ s.O
  sub : ∀ x ∈ s.O, x ≤ s.v
  b5 : B5 (s.O : Set ℕ)
  cover : ∀ g, T0 ≤ g → g ≤ s.v → IsSum 17 (s.O : Set ℕ) g
  b_mem : s.b ∈ s.O
  b_pos : 0 < s.b
  b_lt : s.b < s.Q
  b_class : ∀ x ∈ s.O, x ≡ s.b [MOD s.Q] → x = s.b
  rich : ∀ r < s.Q, r ≠ s.b → ∃ c ∈ s.O, ∃ c' ∈ s.O, c ≠ c' ∧ c % s.Q = r ∧ c' % s.Q = r ∧
    4 * c ≤ s.v ∧ 4 * c' ≤ s.v
  Q_ge : 1024 ≤ s.Q
  lo_le : 4 * (s.Q * lo s.ia) ≤ 3 * s.v
  v_le : 3 * s.v ≤ 6 * 4 ^ 47 * (s.Q * lo s.ia)
  card : 4 * #s.O ≤ 256 ^ s.ia
  C1_le : C1 ≤ 2 ^ s.ia

/-- Section 5, one stage. -/
def StageStmt : Prop :=
  ∀ (T0 : ℕ) (s : St17), IsSt17 T0 s → ∀ b' ∈ s.O, b' ≠ 0 →
    ∃ (n : ℕ) (s' : St17), IsSt17 T0 s' ∧ s.v ≤ n ∧ s'.b = b' ∧ s.O ⊆ s'.O ∧
      (∀ x ∈ s'.O, x ∉ s.O → s.v < kap * x) ∧ kap * n < s'.v ∧
      ¬ IsSum 18 ({x | x ∈ s'.O ∧ x ≤ n} \ {s.b}) n

/-- Section 5 step 8, the start. -/
def StartStmt : Prop := ∃ (T0 : ℕ) (s : St17), IsSt17 T0 s

/-- Assembly. -/
theorem residueTrap17_of_nodes (hstart : StartStmt) (hstage : StageStmt) : ResidueTrap 17 := by
  obtain ⟨T0, s₀, hs₀⟩ := hstart
  refine residueTrap_of_stage (k := 17) (κ := kap) (T₀ := T0) (IsSt17 T0)
    (fun s => (s.O : Set ℕ)) St17.v St17.b (by simp [kap]) ?_ ?_ ?_ ?_ ⟨s₀, hs₀⟩ ?_
  · intro s hs; exact mem_coe.mpr hs.zero
  · intro s hs; exact mem_coe.mpr hs.b_mem
  · intro s hs; exact hs.b_pos.ne'
  · intro s hs; exact hs.cover
  · intro s hs b' hb' h0
    obtain ⟨n, s', hs', hn, hb, hO, hnew, hlt, hpr⟩ := hstage T0 s hs b' (mem_coe.mp hb') h0
    exact ⟨n, s', hs', hn, hb, coe_subset.mpr hO, fun x hx hx' =>
      hnew x (mem_coe.mp hx) fun h => hx' (mem_coe.mpr h), hlt, hpr⟩

/-- The final theorem, from the six nodes. -/
theorem not_erdos_881_of_nodes (hB : BELStmt) (hLev : BELStmt → LEVStmt)
    (hLow : LEVStmt → LOWStmt) (hP : PLANTStmt)
    (hStage : LEVStmt → LOWStmt → PLANTStmt → StageStmt) (hStart : LOWStmt → StartStmt) :
    ¬ (type_of% @Erdos881.erdos_881) :=
  have hV := hLev hB
  have hW := hLow hV
  not_erdos_881_of_residueTrap (residueTrap17_of_nodes (hStart hW) (hStage hV hW hP))

end Erdos881No

end

/-! ## Core_BEL -/

/-!
# BEL (one phase at a level), counting core
Labels are indexed by `Lab K = (Fin 15 × Fin K) ⊕ Fin K`. All numeric facts are hypotheses of
`bel_abstract`.
-/

section
open Finset

namespace Erdos881No

/-! ## Generic counting -/

theorem bel_markov {β : Type*} (Ω : Finset β) (f : β → ℕ) (M : ℕ) :
    #{z ∈ Ω | M ≤ f z} * M ≤ ∑ z ∈ Ω, f z :=
  calc #{z ∈ Ω | M ≤ f z} * M = ∑ z ∈ {z ∈ Ω | M ≤ f z}, M := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ {z ∈ Ω | M ≤ f z}, f z := sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Ω, f z := sum_le_sum_of_subset (filter_subset _ _)

theorem bel_union_bound {β γ : Type*} [Fintype γ] (Ω Bad : Finset β) (P : γ → β → Prop)
    (hBad : ∀ z ∈ Bad, z ∈ Ω ∧ ∃ i, P i z) (N D : ℕ)
    (hP : ∀ i, ∀ S : Finset β, (∀ z ∈ S, z ∈ Ω ∧ P i z) → #S * D ≤ N) :
    #Bad * D ≤ Fintype.card γ * N := by
  classical
  have h1 : Bad ⊆ (univ : Finset γ).biUnion fun i => Bad.filter (P i) := fun z hz => by
    obtain ⟨-, i, hi⟩ := hBad z hz
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hz, hi⟩⟩
  calc #Bad * D ≤ (∑ i : γ, #(Bad.filter (P i))) * D :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ i : γ, #(Bad.filter (P i)) * D := sum_mul _ _ _
    _ ≤ ∑ _i : γ, N := sum_le_sum fun i _ => hP i _ fun z hz =>
        ⟨(hBad z (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    _ = Fintype.card γ * N := by rw [sum_const, card_univ, smul_eq_mul]

theorem bel_sum_count_mul_le {β γ : Type*} [Fintype γ] (Ω : Finset β) (P : β → γ → Prop)
    [∀ z i, Decidable (P z i)] (D : ℕ) (N : γ → ℕ) (h : ∀ i, #{z ∈ Ω | P z i} * D ≤ N i) :
    (∑ z ∈ Ω, #{i | P z i}) * D ≤ ∑ i, N i := by
  have hs : ∑ z ∈ Ω, #{i | P z i} = ∑ i, #{z ∈ Ω | P z i} := by
    simp only [card_filter]
    exact sum_comm
  rw [hs, sum_mul]
  exact sum_le_sum fun i _ => h i

theorem bel_card_le_image_add {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (f : α → β) :
    #S ≤ #(S.image f) + #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  classical
  have hrep : ∀ v, v ∈ S.image f → ∃ a, a ∈ S ∧ f a = v := fun v hv => by
    obtain ⟨a, ha, hv⟩ := mem_image.mp hv
    exact ⟨a, ha, hv⟩
  have hne : ∀ v : β, ∃ a : Option α, v ∈ S.image f → ∃ a', a = some a' ∧ a' ∈ S ∧ f a' = v := by
    intro v
    by_cases hv : v ∈ S.image f
    · obtain ⟨a, ha, hf⟩ := hrep v hv
      exact ⟨some a, fun _ => ⟨a, rfl, ha, hf⟩⟩
    · exact ⟨none, fun h => absurd h hv⟩
  choose g hg using hne
  have hg' : ∀ a ∈ S, ∃ a', g (f a) = some a' ∧ a' ∈ S ∧ f a' = f a := fun a ha =>
    hg (f a) (mem_image_of_mem f ha)
  refine (card_le_card_of_injOn (t := (S.image f).disjSum
    {p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2})
    (fun a => if g (f a) = some a then Sum.inl (f a) else Sum.inr (a, (g (f a)).getD a))
    ?_ ?_).trans_eq (card_disjSum _ _)
  · intro a ha
    have haS : a ∈ S := mem_coe.mp ha
    obtain ⟨a', h1, h2, h3⟩ := hg' a haS
    refine mem_coe.mpr ?_
    by_cases h : g (f a) = some a
    · simp only [h, if_true]
      exact inl_mem_disjSum.mpr (mem_image_of_mem f haS)
    · simp only [h, if_false]
      refine inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haS, ?_⟩, ?_, ?_⟩)
      · simpa [h1] using h2
      · intro hEq
        apply h
        rw [h1] at hEq ⊢
        simp only [Option.getD_some] at hEq
        rw [← hEq]
      · simpa [h1] using h3.symm
  · intro a ha b hb hab
    by_cases h : g (f a) = some a
    · by_cases h' : g (f b) = some b
      · simp only [h, h', if_true, Sum.inl.injEq] at hab
        rw [hab] at h
        exact Option.some.inj (h.symm.trans h')
      · simp [h, h'] at hab
    · by_cases h' : g (f b) = some b
      · simp [h, h'] at hab
      · simp only [h, h', if_false, Sum.inr.injEq, Prod.mk.injEq] at hab
        exact hab.1

theorem bel_exists_fin {α : Type*} (m : ℕ) (u : Multiset α) (h : u.card = m) :
    ∃ a : Fin m → α, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-! ## Linear forms -/

lemma bel_sum_label {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (g : κ → ι)
    (z : ι → ℤ) : ∑ i, z (g i) = ∑ l, (#{i | g i = l} : ℤ) * z l := by
  have h : ∀ i, z (g i) = ∑ l, if g i = l then z l else 0 := fun i => by simp
  rw [sum_congr rfl fun i _ => h i, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

section atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}

lemma bel_atomVal_eq (val : ι → ℕ) (x : Option (Old ⊕ ι)) :
    atomVal val x = atomVal (fun _ : ι => 0) x +
      ∑ l, (if x = some (Sum.inr l) then 1 else 0) * val l := by
  rcases x with _ | (x | l0)
  · simp [atomVal]
  · simp [atomVal]
  · simp [atomVal]

lemma bel_atomVal_sum {m : ℕ} (val : ι → ℕ) (p : Fin m → Option (Old ⊕ ι)) :
    ∑ i, atomVal val (p i) = ∑ i, atomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = some (Sum.inr l)} * val l := by
  rw [sum_congr rfl fun i _ => bel_atomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

lemma bel_ind_le (x : Option (Old ⊕ ι)) :
    (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 := by
  rcases x with _ | (x | l0) <;> simp

lemma bel_ind_eq (x : Option (Old ⊕ ι))
    (h : (∑ l, if x = some (Sum.inr l) then 1 else 0) = 1) : ∃ l, x = some (Sum.inr l) := by
  rcases x with _ | (x | l0)
  · simp at h
  · simp at h
  · exact ⟨l0, rfl⟩

lemma bel_cnt_sum {m : ℕ} (p : Fin m → Option (Old ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
  simp only [card_filter]
  exact sum_comm

/-- Event 1: the codes that break B5. -/
theorem bel_bad_B5 (J : ι → Finset ℕ) {D : ℕ} (hD : ∀ l, D ≤ #(J l)) {Q : ℕ} (hQ : 0 < Q)
    (Bad : Finset (ι → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧ ∃ p p' : Fin 5 → Option (Old ⊕ ι),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (p i) = ∑ i, atomVal (fun l => Q * z l) (p' i)) :
    #Bad * D ≤ (#Old + Fintype.card ι + 1) ^ 10 * #(Fintype.piFinset J) := by
  have hcard : Fintype.card ((Fin 5 → Option (Old ⊕ ι)) × (Fin 5 → Option (Old ⊕ ι))) =
      (#Old + Fintype.card ι + 1) ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, Fintype.card_coe]
    rw [← pow_add]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : (Fin 5 → Option (Old ⊕ ι)) × (Fin 5 → Option (Old ⊕ ι))) z =>
      (∃ l, #{i | c.1 i = some (Sum.inr l)} ≠ #{i | c.2 i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (c.1 i) = ∑ i, atomVal (fun l => Q * z l) (c.2 i))
    (fun z hz => ?_) _ D ?_
  · obtain ⟨h1, p, p', h2⟩ := hBad z hz
    exact ⟨h1, (p, p'), h2⟩
  · rintro ⟨p, p'⟩ S hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    obtain ⟨l, hl⟩ := (hS z₀ hz₀).2.1
    simp only at hl
    refine (Nat.mul_le_mul ?_ (hD l)).trans (card_linear_mul_le J
      (fun l => (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
        (#{i | p' i = some (Sum.inr l)} : ℤ))) (a := l) ?_
      ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) - (∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ))
    · refine card_le_card fun z hz => ?_
      obtain ⟨hz1, -, hz2⟩ := hS z hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      simp only at hz2
      rw [bel_atomVal_sum (fun l => Q * z l) p, bel_atomVal_sum (fun l => Q * z l) p'] at hz2
      have e : ((∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) =
          ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_add, hz2]
      have e2 : ∑ l, (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
          (#{i | p' i = some (Sum.inr l)} : ℤ)) * (z l : ℤ) =
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) -
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [e2]
      linarith
    · have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
      refine mul_ne_zero hQ' (sub_ne_zero.mpr ?_)
      exact_mod_cast hl

end atoms

/-! ## Labels of one phase -/

/-- Labels: `15` rows of `K` small ones and `K` big ones. -/
abbrev Lab (K : ℕ) : Type := (Fin 15 × Fin K) ⊕ Fin K

/-- The sum of a choice of small labels. -/
def ysum {K : ℕ} (y : Fin 15 × Fin K → ℕ) (ρ : Fin 15 → Fin K) : ℕ := ∑ r, y (r, ρ r)

/-- The sixteen labels of a representation. -/
def rsLab {K : ℕ} (ρ : Fin 15 → Fin K) (a : Fin K) : Option (Fin 15) → Lab K
  | none => Sum.inr a
  | some r => Sum.inl (r, ρ r)

lemma rsLab_injective {K : ℕ} (ρ : Fin 15 → Fin K) (a : Fin K) :
    Function.Injective (rsLab ρ a) := by
  rintro (_ | r) (_ | r') h
  · rfl
  · simp [rsLab] at h
  · simp [rsLab] at h
  · simp only [rsLab, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [h.1]

/-- Number of collisions between sums. -/
def bcoll {K : ℕ} (y : Fin 15 × Fin K → ℕ) : ℕ :=
  #{p : (Fin 15 → Fin K) × (Fin 15 → Fin K) | p.1 ≠ p.2 ∧ ysum y p.1 = ysum y p.2}

/-- Number of congruent pairs of sums. -/
def bcong {K : ℕ} (q' : ℕ) (y : Fin 15 × Fin K → ℕ) : ℕ :=
  #{p : (Fin 15 → Fin K) × (Fin 15 → Fin K) | (q' : ℤ) ∣ (ysum y p.1 : ℤ) - (ysum y p.2 : ℤ)}

/-- Big values that complete a choice of small labels to `u`. -/
def bcand {K : ℕ} (Jb : Finset ℕ) (u : ℕ) (y : Fin 15 × Fin K → ℕ) : Finset ℕ :=
  {w ∈ Jb | ∃ ρ : Fin 15 → Fin K, w + ysum y ρ = u}

/-- The form `ysum ρ - ysum ρ'`. -/
def pairForm {K : ℕ} (ρ ρ' : Fin 15 → Fin K) (l : Lab K) : ℤ :=
  (#{r : Fin 15 | (Sum.inl (r, ρ r) : Lab K) = l} : ℤ) -
    (#{r : Fin 15 | (Sum.inl (r, ρ' r) : Lab K) = l} : ℤ)

lemma ysum_sub_eq {K : ℕ} (z : Lab K → ℕ) (ρ ρ' : Fin 15 → Fin K) :
    (ysum (fun q => z (Sum.inl q)) ρ : ℤ) - (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ l, pairForm ρ ρ' l * (z l : ℤ) := by
  have h1 := bel_sum_label (fun r : Fin 15 => (Sum.inl (r, ρ r) : Lab K)) (fun l => (z l : ℤ))
  have h2 := bel_sum_label (fun r : Fin 15 => (Sum.inl (r, ρ' r) : Lab K)) (fun l => (z l : ℤ))
  have h3 : ∑ l, pairForm ρ ρ' l * (z l : ℤ) =
      ∑ l, (#{r : Fin 15 | (Sum.inl (r, ρ r) : Lab K) = l} : ℤ) * (z l : ℤ) -
      ∑ l, (#{r : Fin 15 | (Sum.inl (r, ρ' r) : Lab K) = l} : ℤ) * (z l : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [pairForm, sub_mul]
  have e1 : (ysum (fun q => z (Sum.inl q)) ρ : ℤ) = ∑ r : Fin 15, (z (Sum.inl (r, ρ r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  have e2 : (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ r : Fin 15, (z (Sum.inl (r, ρ' r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  rw [h3, e1, e2, ← h1, ← h2]

lemma pairForm_coeff {K : ℕ} {ρ ρ' : Fin 15 → Fin K} {r0 : Fin 15} (h : ρ r0 ≠ ρ' r0) :
    pairForm ρ ρ' (Sum.inl (r0, ρ r0)) = 1 := by
  have h1 : #{r : Fin 15 | (Sum.inl (r, ρ r) : Lab K) = Sum.inl (r0, ρ r0)} = 1 := by
    rw [card_eq_one]
    refine ⟨r0, ?_⟩
    ext r
    simp only [mem_filter, mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
  have h2 : #{r : Fin 15 | (Sum.inl (r, ρ' r) : Lab K) = Sum.inl (r0, ρ r0)} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro r _ hr
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, h3⟩ := hr
    exact h h3.symm
  rw [pairForm, h1, h2]
  norm_num

lemma bel_card_choices (K : ℕ) : Fintype.card (Fin 15 → Fin K) = K ^ 15 := by
  simp only [Fintype.card_fun, Fintype.card_fin]

lemma bel_card_pairs (K : ℕ) :
    Fintype.card ((Fin 15 → Fin K) × (Fin 15 → Fin K)) = K ^ 30 := by
  rw [Fintype.card_prod, bel_card_choices, ← pow_add]

lemma bel_card_lab (K : ℕ) : Fintype.card (Lab K) = 16 * K := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Event 2: collisions, first moment. -/
theorem bel_sum_coll {K D : ℕ} (J : Lab K → Finset ℕ) (hD : ∀ l, D ≤ #(J l)) :
    (∑ z ∈ Fintype.piFinset J, bcoll fun q => z (Sum.inl q)) * D ≤
      K ^ 30 * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab K → ℕ) (p : (Fin 15 → Fin K) × (Fin 15 → Fin K)) => p.1 ≠ p.2 ∧
      ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2) D
    (fun _ => #(Fintype.piFinset J)) ?_
  · rw [sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · have h0 : {z ∈ Fintype.piFinset J | p.1 ≠ p.2 ∧
          ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2} = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        exact hz.1 hp
      rw [h0]
      simp
    · obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_linear_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0)) ?_ 0)
      · refine card_le_card fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hz1, ?_⟩
        rw [← ysum_sub_eq, hz2.2, sub_self]
      · rw [pairForm_coeff hr0]
        exact one_ne_zero

/-- Event 3: congruent pairs, first moment. -/
theorem bel_sum_cong {K D c q' : ℕ} (J : Lab K → Finset ℕ) (hD : ∀ l, D ≤ #(J l))
    (hc : ∀ q, ∀ t₀ : ℕ,
      #((J (Sum.inl q)).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c) :
    (∑ z ∈ Fintype.piFinset J, bcong q' fun q => z (Sum.inl q)) * D ≤
      (K ^ 15 * D + K ^ 30 * c) * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab K → ℕ) (p : (Fin 15 → Fin K) × (Fin 15 → Fin K)) =>
      (q' : ℤ) ∣ (ysum (fun q => z (Sum.inl q)) p.1 : ℤ) -
        (ysum (fun q => z (Sum.inl q)) p.2 : ℤ)) D
    (fun p => ((if p.1 = p.2 then D else 0) + c) * #(Fintype.piFinset J)) ?_
  · have hd : ∑ p : (Fin 15 → Fin K) × (Fin 15 → Fin K), (if p.1 = p.2 then D else 0) =
        K ^ 15 * D := by
      rw [Fintype.sum_prod_type]
      have : ∀ a : Fin 15 → Fin K, ∑ b : Fin 15 → Fin K, (if a = b then D else 0) = D :=
        fun a => by simp
      simp only [this]
      rw [sum_const, card_univ, bel_card_choices, smul_eq_mul]
    rw [← sum_mul, sum_add_distrib, hd, sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · rw [if_pos hp]
      calc #{z ∈ Fintype.piFinset J | (q' : ℤ) ∣ (ysum (fun q => z (Sum.inl q)) p.1 : ℤ) -
            (ysum (fun q => z (Sum.inl q)) p.2 : ℤ)} * D
          ≤ #(Fintype.piFinset J) * D := Nat.mul_le_mul_right _ (card_filter_le _ _)
        _ = D * #(Fintype.piFinset J) := Nat.mul_comm _ _
        _ ≤ (D + c) * #(Fintype.piFinset J) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · rw [if_neg hp, zero_add]
      obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_congr_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0))
          (Or.inl (pairForm_coeff hr0)) q' c 0 (hc _))
      refine card_le_card fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      rw [sub_zero, ← ysum_sub_eq]
      exact hz2

lemma bel_nat1 {N e s im c co cand : ℕ} (h1 : e + s = N) (h2 : 4 * e < N) (h3 : s ≤ im + c)
    (h4 : c ≤ co) (h5 : 4 * co < N) (h6 : im ≤ cand) : N ≤ 2 * cand := by omega

lemma bel_nat2 {N e co : ℕ} (h : e * e ≤ co) (h2 : 16 * co < N * N) : 4 * e < N := by
  by_contra hcon
  have hcon' : N ≤ 4 * e := not_lt.mp hcon
  have h3 : N * N ≤ 4 * e * (4 * e) := Nat.mul_le_mul hcon' hcon'
  have h4 : 4 * e * (4 * e) = 16 * (e * e) := by ring
  have h5 : 16 * (e * e) ≤ 16 * co := Nat.mul_le_mul_left 16 h
  rw [h4] at h3
  exact absurd (h3.trans h5) (not_le.mpr h2)

/-- The candidates are many. -/
theorem bel_cand_card {K q' : ℕ} (y : Fin 15 × Fin K → ℕ) (Jb : Finset ℕ) (u : ℕ)
    (hle : ∀ ρ, ysum y ρ ≤ u)
    (hbad : ∀ ρ ρ', u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb →
      (q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hcoll : 4 * bcoll y < K ^ 15) (hcong : 16 * bcong q' y < K ^ 30) :
    K ^ 15 ≤ 2 * #(bcand Jb u y) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 15 → Fin K), ∀ ρ, ρ ∈ S ↔ u - ysum y ρ ∈ Jb :=
    ⟨univ.filter fun ρ => u - ysum y ρ ∈ Jb, fun ρ => by simp⟩
  have hN : #Sᶜ + #S = K ^ 15 := by
    rw [card_compl_add_card, bel_card_choices]
  have hE : #Sᶜ * #Sᶜ ≤ bcong q' y := by
    rw [← card_product, bcong]
    refine card_le_card fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_univ _, hbad _ _ ?_ ?_⟩
    · exact fun h => (mem_compl.mp h1) ((hS _).mpr h)
    · exact fun h => (mem_compl.mp h2) ((hS _).mpr h)
  have h4 : 4 * #Sᶜ < K ^ 15 := bel_nat2 hE (by rw [← pow_add]; exact hcong)
  have hS2 := bel_card_le_image_add S fun ρ => u - ysum y ρ
  have hc2 : #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ u - ysum y p.1 = u - ysum y p.2} ≤ bcoll y := by
    rw [bcoll]
    refine card_le_card fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, h1, ?_⟩
    have h3 := hle p.1
    have h5 := hle p.2
    omega
  have him : #(S.image fun ρ => u - ysum y ρ) ≤ #(bcand Jb u y) := by
    refine card_le_card fun w hw => ?_
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨(hS ρ).mp hρ, ρ, ?_⟩
    have h3 := hle ρ
    omega
  exact bel_nat1 hN h4 hS2 hc2 hcoll him

/-- Big labels miss a large candidate set rarely. -/
theorem bel_miss_card {K : ℕ} (Jb C : Finset ℕ) (hC : C ⊆ Jb) {M : ℕ} (hM : M ≤ 2 * #C) :
    #{x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} * (K * M) ≤
      2 * #Jb * #Jb ^ K := by
  rw [card_avoid Jb C hC]
  have h1 := pow_mul_le_pow_succ (#Jb - #C) #C K
  rw [Nat.sub_add_cancel (card_le_card hC)] at h1
  calc (#Jb - #C) ^ K * (K * M) ≤ (#Jb - #C) ^ K * (K * (2 * #C)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
    _ = 2 * ((#Jb - #C) ^ K * (K * #C)) := by ring
    _ ≤ 2 * ((#Jb - #C) ^ K * (#Jb + K * #C)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ ≤ 2 * #Jb ^ (K + 1) := Nat.mul_le_mul_left 2 h1
    _ = 2 * #Jb * #Jb ^ K := by ring

theorem bel_miss_total {K M : ℕ} (JY : Fin 15 × Fin K → Finset ℕ) (Jb : Finset ℕ)
    (Cand : (Fin 15 × Fin K → ℕ) → Finset ℕ) (hC : ∀ y, Cand y ⊆ Jb)
    (good : (Fin 15 × Fin K → ℕ) → Prop)
    (hgood : ∀ y ∈ Fintype.piFinset JY, good y → M ≤ 2 * #(Cand y))
    (Bad : Finset (Lab K → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb) ∧
      good (fun q => z (Sum.inl q)) ∧ ∀ a, z (Sum.inr a) ∉ Cand fun q => z (Sum.inl q)) :
    #Bad * (K * M) ≤ 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin 15 × Fin K → ℕ),
      F = (Fintype.piFinset JY).filter good := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin 15 × Fin K → ℕ) → Finset (Fin K → ℕ),
      ∀ y, X y = {x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ Cand y} :=
    ⟨_, fun _ => rfl⟩
  have h1 : #Bad ≤ ∑ y ∈ F, #(X y) := by
    have h2 : #Bad ≤ #(F.biUnion fun y => ({y} : Finset _) ×ˢ X y) := by
      refine card_le_card_of_injOn
        (fun z => ((fun q => z (Sum.inl q)), (fun a => z (Sum.inr a)))) ?_ ?_
      · intro z hz
        obtain ⟨hΩ, hg, hm⟩ := hBad z (mem_coe.mp hz)
        have hΩ' := Fintype.mem_piFinset.mp hΩ
        refine mem_coe.mpr (mem_biUnion.mpr ⟨fun q => z (Sum.inl q), ?_, ?_⟩)
        · rw [hF]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q => hΩ' (Sum.inl q), hg⟩
        · refine mem_product.mpr ⟨mem_singleton.mpr rfl, ?_⟩
          rw [hX]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => hΩ' (Sum.inr a), hm⟩
      · intro z _ z' _ h
        obtain ⟨e1, e2⟩ := Prod.mk.inj h
        funext l
        rcases l with q | a
        · exact congrFun e1 q
        · exact congrFun e2 a
    refine h2.trans (card_biUnion_le.trans (le_of_eq ?_))
    refine sum_congr rfl fun y _ => ?_
    rw [card_product, card_singleton, one_mul]
  have h2 : ∀ y ∈ F, #(X y) * (K * M) ≤ 2 * #Jb * #Jb ^ K := fun y hy => by
    rw [hF] at hy
    rw [hX]
    exact bel_miss_card Jb _ (hC y) (hgood y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  have hΩ : #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) =
      #(Fintype.piFinset JY) * #Jb ^ K := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Fintype.prod_sum_type]
    simp
  have hFle : #F ≤ #(Fintype.piFinset JY) := by
    rw [hF]
    exact card_filter_le _ _
  calc #Bad * (K * M) ≤ (∑ y ∈ F, #(X y)) * (K * M) := Nat.mul_le_mul_right _ h1
    _ = ∑ y ∈ F, #(X y) * (K * M) := sum_mul _ _ _
    _ ≤ ∑ _y ∈ F, 2 * #Jb * #Jb ^ K := sum_le_sum h2
    _ = #F * (2 * #Jb * #Jb ^ K) := by rw [sum_const, smul_eq_mul]
    _ ≤ #(Fintype.piFinset JY) * (2 * #Jb * #Jb ^ K) := Nat.mul_le_mul_right _ hFle
    _ = 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) := by
        rw [hΩ]; ring

/-! ## Spoiled representations -/

theorem bel_rs_card {K D : ℕ} (J : Lab K → Finset ℕ) (hD : ∀ l, D ≤ #(J l)) (G X : Finset ℕ)
    (u : ℕ) (E : (Fin 15 → Option (G ⊕ Lab K)) → Prop)
    (hE : ∀ c', E c' → (∀ i, ∃ l, c' i = some (Sum.inr l)) → u ∉ X)
    (Bad : Finset (Lab K → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) × (Fin 15 → Option (G ⊕ Lab K)) × X,
        E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) :
    #Bad * (D * D) ≤
      (K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #X))) * #(Fintype.piFinset J) := by
  have hcard : Fintype.card (((Fin 15 → Fin K) × Fin K) × Option (Fin 15) ×
      (Fin 15 → Option (G ⊕ Lab K)) × X) =
      K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #X)) := by
    have h1 : Fintype.card (Option (G ⊕ Lab K)) = #G + 16 * K + 1 := by
      rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, bel_card_lab]
    have h2 : Fintype.card (Fin 15 → Option (G ⊕ Lab K)) = (#G + 16 * K + 1) ^ 15 := by
      rw [Fintype.card_fun, h1, Fintype.card_fin]
    have h3 : Fintype.card (Option (Fin 15)) = 16 := by
      rw [Fintype.card_option, Fintype.card_fin]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      bel_card_choices, h2, h3, Fintype.card_fin, Fintype.card_coe, pow_succ K 15]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) ×
      (Fin 15 → Option (G ⊕ Lab K)) × X) z => E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) hBad _ _ ?_
  rintro ⟨⟨ρ, a⟩, o0, c', h⟩ S hS
  simp only at hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0]; simp
  -- the two forms
  obtain ⟨α, hα⟩ : ∃ α : Lab K → ℤ, ∀ l, α l = (#{o | rsLab ρ a o = l} : ℤ) := ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Lab K → ℕ, ∀ l, n l = #{i | c' i = some (Sum.inr l)} := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Lab K → ℤ, ∀ l, β l = (if rsLab ρ a o0 = l then 1 else 0) + (n l : ℤ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∑ i, atomVal (fun _ : Lab K => 0) (c' i) := ⟨_, rfl⟩
  have hαsum : ∀ z : Lab K → ℤ, ∑ o, z (rsLab ρ a o) = ∑ l, α l * z l := fun z => by
    rw [bel_sum_label (rsLab ρ a) z]
    exact sum_congr rfl fun l _ => by rw [hα]
  have hβsum : ∀ z : Lab K → ℤ,
      ∑ l, β l * z l = z (rsLab ρ a o0) + ∑ l, (n l : ℤ) * z l := fun z => by
    have : ∀ l, β l * z l = (if rsLab ρ a o0 = l then z l else 0) + (n l : ℤ) * z l := fun l => by
      rw [hβ, add_mul, ite_mul, one_mul, zero_mul]
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib]
    simp
  have hform1 : ∀ z ∈ S, ∑ l, α l * (z l : ℤ) = (u : ℤ) := fun z hz => by
    rw [← hαsum fun l => (z l : ℤ), ← Nat.cast_sum, (hS z hz).2.2.1]
  have hform2 : ∀ z ∈ S, ∑ l, β l * (z l : ℤ) = ((h : ℕ) : ℤ) - (C : ℤ) := fun z hz => by
    have e := (hS z hz).2.2.2
    rw [bel_atomVal_sum, ← hC] at e
    have e' : ((z (rsLab ρ a o0) : ℕ) : ℤ) + ((C : ℤ) + ∑ l, (n l : ℤ) * (z l : ℤ)) =
        ((h : ℕ) : ℤ) := by
      rw [← e, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
      congr 2
      exact sum_congr rfl fun l _ => by rw [hn, Nat.cast_mul]
    rw [hβsum fun l => (z l : ℤ)]
    linarith
  have hαℓ : α (rsLab ρ a o0) = 1 := by
    rw [hα]
    have : #{o | rsLab ρ a o = rsLab ρ a o0} = 1 := by
      rw [card_eq_one]
      refine ⟨o0, ?_⟩
      ext o
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => rsLab_injective ρ a h, fun h => by rw [h]⟩
    rw [this]
    norm_num
  by_cases hb : ∃ b, α (rsLab ρ a o0) * β b - α b * β (rsLab ρ a o0) ≠ 0
  · obtain ⟨b, hb⟩ := hb
    refine (Nat.mul_le_mul ?_ (Nat.mul_le_mul (hD (rsLab ρ a o0)) (hD b))).trans
      (card_two_linear_mul_le J α β hb (u : ℤ) (((h : ℕ) : ℤ) - (C : ℤ)))
    exact card_le_card fun z hz =>
      mem_filter.mpr ⟨(hS z hz).1, hform1 z hz, hform2 z hz⟩
  · exfalso
    have hb' : ∀ b, β b = α b * β (rsLab ρ a o0) := fun b => by
      by_contra hne
      refine hb ⟨b, ?_⟩
      rw [hαℓ, one_mul]
      exact sub_ne_zero.mpr hne
    have hβℓ : (1 : ℤ) ≤ β (rsLab ρ a o0) := by
      rw [hβ, if_pos rfl]
      have : (0 : ℤ) ≤ (n (rsLab ρ a o0) : ℤ) := Int.natCast_nonneg _
      linarith
    have hα1 : ∑ l, α l = 16 := by
      have := hαsum fun _ => 1
      simp only [mul_one] at this
      rw [← this, sum_const, card_univ, Fintype.card_option, Fintype.card_fin]
      norm_num
    have hβ1 : ∑ l, β l = 1 + ((∑ l, n l : ℕ) : ℤ) := by
      have := hβsum fun _ => 1
      simp only [mul_one] at this
      rw [this, Nat.cast_sum]
    have hβ2 : ∑ l, β l = 16 * β (rsLab ρ a o0) := by
      rw [sum_congr rfl fun l _ => hb' l, ← sum_mul, hα1]
    have hn1 : ∑ l, n l = ∑ i, ∑ l, if c' i = some (Sum.inr l) then 1 else 0 := by
      rw [← bel_cnt_sum c']
      exact sum_congr rfl fun l _ => hn l
    have hn2 : ∑ l, n l ≤ 15 := by
      rw [hn1]
      refine (sum_le_sum fun i _ => bel_ind_le (c' i)).trans ?_
      simp
    have hn3 : ∑ l, n l = 15 := by
      have h3 : ((∑ l, n l : ℕ) : ℤ) ≤ 15 := by exact_mod_cast hn2
      have h4 : (15 : ℤ) ≤ ((∑ l, n l : ℕ) : ℤ) := by linarith
      have h5 : 15 ≤ ∑ l, n l := by exact_mod_cast h4
      exact le_antisymm hn2 h5
    have hβ3 : β (rsLab ρ a o0) = 1 := by
      have : (16 : ℤ) * β (rsLab ρ a o0) = 16 := by
        rw [← hβ2, hβ1, hn3]
        norm_num
      linarith
    have hall : ∀ i, ∃ l, c' i = some (Sum.inr l) := by
      intro i
      refine bel_ind_eq (c' i) (le_antisymm (bel_ind_le _) ?_)
      by_contra hlt
      have hlt' : (∑ l, if c' i = some (Sum.inr l) then 1 else 0) < 1 := not_le.mp hlt
      have : ∑ i, ∑ l, (if c' i = some (Sum.inr l) then 1 else 0) < ∑ _i : Fin 15, 1 :=
        sum_lt_sum (fun i _ => bel_ind_le (c' i)) ⟨i, mem_univ i, hlt'⟩
      rw [← hn1, hn3] at this
      simp at this
    have hC0 : C = 0 := by
      rw [hC]
      refine sum_eq_zero fun i _ => ?_
      obtain ⟨l, hl⟩ := hall i
      rw [hl]
      rfl
    have hu : (u : ℤ) = ((h : ℕ) : ℤ) := by
      rw [← hform1 z₀ hz₀]
      have e := hform2 z₀ hz₀
      rw [hC0, Nat.cast_zero, sub_zero] at e
      rw [← e]
      exact sum_congr rfl fun l _ => by rw [hb' l, hβ3, mul_one]
    have hu' : u = (h : ℕ) := by exact_mod_cast hu
    exact hE c' (hS z₀ hz₀).2.1 hall (hu' ▸ h.2)

/-- Lift a multiset of at most fifteen values to atoms. -/
theorem bel_lift {K : ℕ} (G : Finset ℕ) (z : Lab K → ℕ) (t : Multiset ℕ)
    (ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x) (hcard : t.card ≤ 15) :
    ∃ c' : Fin 15 → Option (G ⊕ Lab K), ∑ i, atomVal z (c' i) = t.sum ∧
      (t.card < 15 → ∃ i, c' i = none) := by
  classical
  have hat : ∀ x : ℕ, ∃ o : Option (G ⊕ Lab K),
      (x ∈ G ∨ ∃ l, z l = x) → atomVal z o = x := by
    intro x
    by_cases hx : x ∈ G
    · exact ⟨some (Sum.inl ⟨x, hx⟩), fun _ => rfl⟩
    · by_cases hl : ∃ l, z l = x
      · obtain ⟨l, hl⟩ := hl
        exact ⟨some (Sum.inr l), fun _ => hl⟩
      · exact ⟨none, fun h => absurd h (by tauto)⟩
  choose at_ hat using hat
  obtain ⟨c', hc'⟩ := bel_exists_fin 15 (t.map at_ + Multiset.replicate (15 - t.card) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega)
  refine ⟨c', ?_, ?_⟩
  · have h1 : ∑ i, atomVal z (c' i) = (((univ : Finset (Fin 15)).val.map c').map (atomVal z)).sum := by
      rw [Multiset.map_map]
      rfl
    rw [h1, hc', Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.map_map]
    have h2 : (t.map (atomVal z ∘ at_)) = t := by
      conv_rhs => rw [← Multiset.map_id t]
      exact Multiset.map_congr rfl fun x hx => hat x (ht x hx)
    have h3 : atomVal z (none : Option (G ⊕ Lab K)) = 0 := rfl
    rw [h2, h3, Multiset.sum_replicate, smul_zero, add_zero]
  · intro hlt
    have h1 : (none : Option (G ⊕ Lab K)) ∈ (univ : Finset (Fin 15)).val.map c' := by
      rw [hc']
      refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨?_, rfl⟩))
      omega
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp h1
    exact ⟨i, hi⟩

/-! ## One phase, with numeric hypotheses -/

lemma bel_scale {x D N W m : ℕ} (hD : 0 < D) (h : x * D ≤ N * W) (h2 : m * N ≤ D) :
    m * x ≤ W := by
  refine Nat.le_of_mul_le_mul_right ?_ hD
  calc m * x * D = m * (x * D) := by ring
    _ ≤ m * (N * W) := Nat.mul_le_mul_left m h
    _ = m * N * W := by ring
    _ ≤ D * W := Nat.mul_le_mul_right W h2
    _ = W * D := Nat.mul_comm _ _

lemma bel_nat3 {a m h t W x : ℕ} (h1 : 16 * a * m ≤ W) (h2 : 32 * a * h ≤ W)
    (h3 : 32 * a * t ≤ W) (hx : x ≤ m + h + t) : 8 * a * x ≤ W := by
  have h4 : 8 * a * x ≤ 8 * a * (m + h + t) := Nat.mul_le_mul_left _ hx
  have e : 4 * (8 * a * (m + h + t)) = 2 * (16 * a * m) + 32 * a * h + 32 * a * t := by ring
  linarith

theorem bel_abstract {K D A c Q Q' : ℕ} (Js Jb U G H Tt Old : Finset ℕ) (hK : 0 < K)
    (hD0 : 0 < D) (hQ : 0 < Q) (hJs : D ≤ #Js) (hJb : D ≤ #Jb) (hOld : B5 (Old : Set ℕ))
    (hcls : ∀ t₀ : ℕ, #(Js.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c)
    (hcand1 : ∀ u ∈ U, ∀ y : Fin 15 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ, ysum y ρ ≤ u)
    (hcand2 : ∀ u ∈ U, ∀ y : Fin 15 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ ρ',
      u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb → (Q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hUH : ∀ u ∈ U, u ∉ H) (hG : ForbFree H Tt G)
    (n1 : 8 * (#Old + 16 * K + 1) ^ 10 ≤ D) (n2 : 32 * K ^ 15 ≤ D)
    (n3 : 128 * (K ^ 15 * D + K ^ 30 * c) ≤ K ^ 30 * D) (n4 : 32 * (A * #Jb) ≤ K ^ 16)
    (n5 : 32 * (A * (K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #H)))) ≤ D * D)
    (n6 : 32 * (A * (K ^ 16 * (16 * ((#G + 16 * K + 1) ^ 15 * #Tt)))) ≤ D * D) :
    ∃ V Bad : Finset ℕ, (∀ z ∈ V, z ∈ Js ∪ Jb) ∧ #V ≤ 16 * K ∧
      B5 (oldU Q Old V : Set ℕ) ∧ ForbFree H Tt (G ∪ V) ∧ Bad ⊆ U ∧ A * #Bad ≤ #U ∧
      ∀ u ∈ U, u ∉ Bad → IsSum 16 (V : Set ℕ) u := by
  obtain ⟨J, hJ⟩ : ∃ J : Lab K → Finset ℕ, J = Sum.elim (fun _ => Js) (fun _ => Jb) := ⟨_, rfl⟩
  have hJl : ∀ q, J (Sum.inl q) = Js := fun q => by rw [hJ]; rfl
  have hJr : ∀ a, J (Sum.inr a) = Jb := fun a => by rw [hJ]; rfl
  have hDJ : ∀ l, D ≤ #(J l) := by
    rintro (q | a)
    · rw [hJl]; exact hJs
    · rw [hJr]; exact hJb
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Lab K → ℕ), Ω = Fintype.piFinset J := ⟨_, rfl⟩
  have hΩ0 : 0 < #Ω := by
    rw [hΩ, Fintype.card_piFinset]
    exact prod_pos fun l _ => lt_of_lt_of_le hD0 (hDJ l)
  -- the four bad events
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Lab K → ℕ) → Prop, ∀ z, P1 z ↔
      ∃ p p' : Fin 5 → Option (Old ⊕ Lab K),
        (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
          ∑ i, atomVal (fun l => Q * z l) (p i) = ∑ i, atomVal (fun l => Q * z l) (p' i) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : ℕ → (Lab K → ℕ) → Prop, ∀ u z, Pm u z ↔
      (4 * bcoll (fun q => z (Sum.inl q)) < K ^ 15 ∧
        16 * bcong Q' (fun q => z (Sum.inl q)) < K ^ 30) ∧
        ∀ a, z (Sum.inr a) ∉ bcand Jb u fun q => z (Sum.inl q) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ Ph : ℕ → (Lab K → ℕ) → Prop, ∀ u z, Ph u z ↔
      ∃ c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) × (Fin 15 → Option (G ⊕ Lab K)) × H,
        True ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℕ → (Lab K → ℕ) → Prop, ∀ u z, Pt u z ↔
      ∃ c : ((Fin 15 → Fin K) × Fin K) × Option (Fin 15) × (Fin 15 → Option (G ⊕ Lab K)) × Tt,
        (∃ i, c.2.2.1 i = none) ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  classical
  obtain ⟨P4, hP4⟩ : ∃ P4 : (Lab K → ℕ) → Prop, ∀ z, P4 z ↔
      #U < A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) := ⟨_, fun _ => Iff.rfl⟩
  -- event 1
  have b1 : 8 * #(Ω.filter P1) ≤ #Ω := by
    have h := bel_bad_B5 (Old := Old) J hDJ hQ (Ω.filter P1) (fun z hz => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      exact ⟨hΩ ▸ h1, (hP1 z).mp h2⟩)
    rw [bel_card_lab, ← hΩ] at h
    exact bel_scale hD0 h n1
  -- event 2
  have b2 : 8 * #(Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) ≤ #Ω := by
    have h1 := bel_markov Ω (fun z => 4 * bcoll fun q => z (Sum.inl q)) (K ^ 15)
    rw [← mul_sum] at h1
    have h2 := bel_sum_coll J hDJ
    rw [← hΩ] at h2
    refine bel_scale (D := K ^ 15 * D) (N := 4 * K ^ 30) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) * K ^ 15 * D := by
            ring
        _ ≤ 4 * (∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 4 * ((∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 4 * (K ^ 30 * #Ω) := Nat.mul_le_mul_left 4 h2
        _ = 4 * K ^ 30 * #Ω := by ring
    · calc 8 * (4 * K ^ 30) = K ^ 15 * (32 * K ^ 15) := by ring
        _ ≤ K ^ 15 * D := Nat.mul_le_mul_left _ n2
  -- event 3
  have b3 : 8 * #(Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ≤ #Ω := by
    have h1 := bel_markov Ω (fun z => 16 * bcong Q' fun q => z (Sum.inl q)) (K ^ 30)
    rw [← mul_sum] at h1
    have h2 := bel_sum_cong (q' := Q') (c := c) J hDJ (fun q t₀ => by rw [hJl]; exact hcls t₀)
    rw [← hΩ] at h2
    refine bel_scale (D := K ^ 30 * D) (N := 16 * (K ^ 15 * D + K ^ 30 * c)) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) * K ^ 30 * D := by
            ring
        _ ≤ 16 * (∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 16 * ((∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 16 * ((K ^ 15 * D + K ^ 30 * c) * #Ω) := Nat.mul_le_mul_left 16 h2
        _ = 16 * (K ^ 15 * D + K ^ 30 * c) * #Ω := by ring
    · calc 8 * (16 * (K ^ 15 * D + K ^ 30 * c)) = 128 * (K ^ 15 * D + K ^ 30 * c) := by ring
        _ ≤ K ^ 30 * D := n3
  -- one target
  have bu : ∀ u ∈ U, 8 * A * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) ≤ #Ω := by
    intro u hu
    have hm : 16 * A * #(Ω.filter (Pm u)) ≤ #Ω := by
      have h := bel_miss_total (M := K ^ 15) (fun _ => Js) Jb (bcand Jb u)
        (fun y => filter_subset _ _)
        (fun y => 4 * bcoll y < K ^ 15 ∧ 16 * bcong Q' y < K ^ 30)
        (fun y hy hg => by
          have hy' := Fintype.mem_piFinset.mp hy
          exact bel_cand_card y Jb u (hcand1 u hu y hy') (hcand2 u hu y hy') hg.1 hg.2)
        (Ω.filter (Pm u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          refine ⟨?_, (hPm u z).mp h2⟩
          rw [hΩ, hJ] at h1
          exact h1)
      rw [← hJ, ← hΩ] at h
      refine bel_scale (D := K * K ^ 15) (N := 2 * #Jb) (by positivity) h ?_
      calc 16 * A * (2 * #Jb) = 32 * (A * #Jb) := by ring
        _ ≤ K ^ 16 := n4
        _ = K * K ^ 15 := by ring
    have hh : 32 * A * #(Ω.filter (Ph u)) ≤ #Ω := by
      have h := bel_rs_card J hDJ G H u (fun _ => True) (fun _ _ _ => hUH u hu)
        (Ω.filter (Ph u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPh u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n5
    have ht : 32 * A * #(Ω.filter (Pt u)) ≤ #Ω := by
      have h := bel_rs_card J hDJ G Tt u (fun c' => ∃ i, c' i = none)
        (fun c' hc' hall => by
          obtain ⟨i, hi⟩ := hc'
          obtain ⟨l, hl⟩ := hall i
          rw [hi] at hl
          exact absurd hl (by simp))
        (Ω.filter (Pt u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPt u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n6
    refine bel_nat3 hm hh ht ?_
    have hsub : Ω.filter (fun z => Pm u z ∨ Ph u z ∨ Pt u z) ⊆
        Ω.filter (Pm u) ∪ (Ω.filter (Ph u) ∪ Ω.filter (Pt u)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      rcases h2 with h2 | h2 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h1, h2⟩))
    have c0 := card_le_card hsub
    have c1 := card_union_le (Ω.filter (Pm u)) (Ω.filter (Ph u) ∪ Ω.filter (Pt u))
    have c2 := card_union_le (Ω.filter (Ph u)) (Ω.filter (Pt u))
    omega
  -- event 4
  have b4 : 8 * #(Ω.filter P4) ≤ #Ω := by
    rcases U.eq_empty_or_nonempty with h0 | hne
    · have : Ω.filter P4 = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        rw [hP4, h0] at hz
        simp at hz
      rw [this]
      simp
    · have hU0 : 0 < #U := card_pos.mpr hne
      have h1 := bel_markov Ω (fun z => A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z)) #U
      have h2 : #(Ω.filter P4) ≤
          #(Ω.filter fun z => #U ≤ A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z)) := by
        refine card_le_card fun z hz => ?_
        obtain ⟨h3, h4⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨h3, ((hP4 z).mp h4).le⟩
      have hs : ∑ z ∈ Ω, #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) =
          ∑ u ∈ U, #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) := by
        simp only [card_filter]
        exact sum_comm
      refine Nat.le_of_mul_le_mul_right ?_ hU0
      calc 8 * #(Ω.filter P4) * #U = 8 * (#(Ω.filter P4) * #U) := by ring
        _ ≤ 8 * ∑ z ∈ Ω, A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) :=
            Nat.mul_le_mul_left 8 ((Nat.mul_le_mul_right _ h2).trans h1)
        _ = ∑ u ∈ U, 8 * A * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) := by
            rw [← mul_sum, hs, ← mul_sum]
            ring
        _ ≤ ∑ _u ∈ U, #Ω := sum_le_sum bu
        _ = #Ω * #U := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  -- a good labelling
  obtain ⟨z, hzΩ, hz1, hz2, hz3, hz4⟩ : ∃ z, z ∈ Ω ∧ ¬ P1 z ∧
      ¬ K ^ 15 ≤ 4 * bcoll (fun q => z (Sum.inl q)) ∧
      ¬ K ^ 30 ≤ 16 * bcong Q' (fun q => z (Sum.inl q)) ∧ ¬ P4 z := by
    by_contra hcon
    have hsub : Ω ⊆ Ω.filter P1 ∪
        ((Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) ∪
          ((Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4)) := by
      intro z hz
      by_contra hz'
      rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at hz'
      obtain ⟨q1, q2, q3, q4⟩ := hz'
      exact hcon ⟨z, hz, fun h => q1 (mem_filter.mpr ⟨hz, h⟩),
        fun h => q2 (mem_filter.mpr ⟨hz, h⟩), fun h => q3 (mem_filter.mpr ⟨hz, h⟩),
        fun h => q4 (mem_filter.mpr ⟨hz, h⟩)⟩
    have c0 := card_le_card hsub
    have c1 := card_union_le (Ω.filter P1)
      ((Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q)) ∪
          ((Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4))
    have c2 := card_union_le (Ω.filter fun z => K ^ 15 ≤ 4 * bcoll fun q => z (Sum.inl q))
          ((Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4)
    have c3 := card_union_le (Ω.filter fun z => K ^ 30 ≤ 16 * bcong Q' fun q => z (Sum.inl q))
      (Ω.filter P4)
    omega
  have hzJ : ∀ l, z l ∈ J l := fun l => by
    rw [hΩ] at hzΩ
    exact Fintype.mem_piFinset.mp hzΩ l
  -- the new units
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = (univ.image z).filter fun v =>
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s.card < 16 ∧ s.sum ∈ Tt) ∨ (s.card = 16 ∧ s.sum ∈ H))) := ⟨_, rfl⟩
  have hVmem : ∀ v, v ∈ V ↔ (∃ l, z l = v) ∧
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s.card < 16 ∧ s.sum ∈ Tt) ∨ (s.card = 16 ∧ s.sum ∈ H))) := fun v => by
    rw [hV, mem_filter, mem_image]
    simp only [mem_univ, true_and]
  refine ⟨V, U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z, ?_, ?_, ?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨l, hl⟩, -⟩ := (hVmem v).mp hv
    rcases l with q | a
    · have h := hzJ (Sum.inl q)
      rw [hJl, hl] at h
      exact mem_union_left _ h
    · have h := hzJ (Sum.inr a)
      rw [hJr, hl] at h
      exact mem_union_right _ h
  · rw [hV]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, bel_card_lab]
  · have h5 : B5 ((Old : Set ℕ) ∪ Set.range fun l => Q * z l) :=
      B5_of_codes Old hOld _ fun p p' hl heq => hz1 ((hP1 z).mpr ⟨p, p', hl, heq⟩)
    refine h5.mono fun x hx => ?_
    have hx' : x ∈ Old ∪ V.image (Q * ·) := mem_coe.mp hx
    rcases mem_union.mp hx' with h | h
    · exact Or.inl (mem_coe.mpr h)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      obtain ⟨⟨l, hl⟩, -⟩ := (hVmem v).mp hv
      refine Or.inr ⟨l, ?_⟩
      simp only [hl]
  · intro s hs0 hsG
    by_cases hall : ∀ x ∈ s, x ∈ G
    · exact hG s hs0 hall
    · obtain ⟨v, hvs, hvG⟩ : ∃ v, v ∈ s ∧ v ∉ G := by
        by_contra hc
        exact hall fun x hx => by
          by_contra hx'
          exact hc ⟨x, hx, hx'⟩
      have hvV : v ∈ V := (mem_union.mp (hsG v hvs)).resolve_left hvG
      have hns := ((hVmem v).mp hvV).2
      have hsv : ∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x := fun x hx =>
        (mem_union.mp (hsG x hx)).imp id fun h => ((hVmem x).mp h).1
      exact ⟨fun hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inl ⟨hc, hmem⟩⟩,
        fun hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inr ⟨hc, hmem⟩⟩⟩
  · exact not_lt.mp fun h => hz4 ((hP4 z).mpr h)
  · intro u hu huB
    have hnb : ¬ (Pm u z ∨ Ph u z ∨ Pt u z) := fun h => huB (mem_filter.mpr ⟨hu, h⟩)
    rw [not_or, not_or] at hnb
    obtain ⟨hnm, hnh, hnt⟩ := hnb
    have hcand : ∃ a, z (Sum.inr a) ∈ bcand Jb u fun q => z (Sum.inl q) := by
      by_contra hc
      exact hnm ((hPm u z).mpr ⟨⟨not_le.mp hz2, not_le.mp hz3⟩, fun a ha => hc ⟨a, ha⟩⟩)
    obtain ⟨a, ha⟩ := hcand
    rw [bcand] at ha
    obtain ⟨ρ, hρ⟩ := (mem_filter.mp ha).2
    have hsum : ∑ o, z (rsLab ρ a o) = u := by
      rw [Fintype.sum_option]
      exact hρ
    have hgood : ∀ o, z (rsLab ρ a o) ∈ V := by
      intro o
      rw [hVmem]
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨-, s, hvs, hsv, hviol⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hvs
      have ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x := fun x hx => hsv x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.card_cons, Multiset.sum_cons] at hviol
      rcases hviol with ⟨hc, hm⟩ | ⟨hc, hm⟩
      · obtain ⟨c', e1, e2⟩ := bel_lift G z t ht (by omega)
        refine hnt ((hPt u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), e2 (by omega), hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
      · obtain ⟨c', e1, -⟩ := bel_lift G z t ht (by omega)
        refine hnh ((hPh u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), trivial, hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
    refine ⟨fun i => z (rsLab ρ a (finSuccEquiv 15 i)), fun i => mem_coe.mpr (hgood _), ?_⟩
    rw [← hsum]
    exact Equiv.sum_comp (finSuccEquiv 15) fun o => z (rsLab ρ a o)

/-! ## Residue classes in an interval -/

lemma bel_dvd {Q Q' x y : ℕ} (hcop : Nat.Coprime Q Q') (h : Q * x ≡ Q * y [MOD Q']) :
    (Q' : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  have h1 : x ≡ y [MOD Q'] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
  exact Nat.modEq_iff_dvd.mp h1.symm

lemma bel_class_card (a b q' : ℕ) (hq : 0 < q') (t₀ : ℕ) :
    #((Ioc a b).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ (b - a) / q' + 1 := by
  refine (card_le_card_of_injOn (t := range ((b - a) / q' + 1))
    (fun t => (t - (a + 1)) / q') ?_ ?_).trans_eq (card_range _)
  · intro t ht
    obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    refine mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)))
    omega
  · intro t ht t' ht' heq
    obtain ⟨h1, h4⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h1', h4'⟩ := mem_filter.mp (mem_coe.mp ht')
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    obtain ⟨h2', h3'⟩ := mem_Ioc.mp h1'
    have heq' : (t - (a + 1)) / q' = (t' - (a + 1)) / q' := heq
    have e1 := Nat.div_add_mod (t - (a + 1)) q'
    have e2 := Nat.div_add_mod (t' - (a + 1)) q'
    have m1 := Nat.mod_lt (t - (a + 1)) hq
    have m2 := Nat.mod_lt (t' - (a + 1)) hq
    rw [heq'] at e1
    generalize q' * ((t' - (a + 1)) / q') = w at e1 e2
    generalize (t - (a + 1)) % q' = r1 at e1 m1
    generalize (t' - (a + 1)) % q' = r2 at e2 m2
    obtain ⟨k, hk⟩ : (q' : ℤ) ∣ (t : ℤ) - (t' : ℤ) := by
      have h := dvd_sub h4 h4'
      have e : ((t : ℤ) - (t₀ : ℤ)) - ((t' : ℤ) - (t₀ : ℤ)) = (t : ℤ) - (t' : ℤ) := by ring
      rwa [e] at h
    have hlt1 : (t : ℤ) - (t' : ℤ) < (q' : ℤ) := by omega
    have hlt2 : -(q' : ℤ) < (t : ℤ) - (t' : ℤ) := by omega
    have hq0 : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · exfalso
        have : (q' : ℤ) * k ≤ (q' : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
      · exact h
      · exfalso
        have : (q' : ℤ) * 1 ≤ (q' : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
    rw [hk0, mul_zero] at hk
    have : (t : ℤ) = (t' : ℤ) := by linarith
    exact_mod_cast this

lemma bel_al_card {Q Q' b' a b : ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hab : 4 ≤ b - a) (S : Finset ℕ) (hS : ∀ z, z ∈ S ↔ (a < z ∧ z ≤ b) ∧ Al Q Q' b' z) :
    b - a ≤ 2 * #S := by
  have hcompl : #(Ioc a b \ S) ≤ (b - a) / Q' + 1 := by
    rcases (Ioc a b \ S).eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
    · rw [h0]; simp
    · refine (card_le_card fun z hz => ?_).trans (bel_class_card a b Q' (by omega) z0)
      have key : ∀ x ∈ Ioc a b \ S, Q * x ≡ b' [MOD Q'] := fun x hx => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
        by_contra hne
        exact h2 ((hS x).mpr ⟨mem_Ioc.mp h1, hne⟩)
      exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1, bel_dvd hcop ((key z hz).trans (key z0 hz0).symm)⟩
  have hsub : S ⊆ Ioc a b := fun z hz => mem_Ioc.mpr ((hS z).mp hz).1
  have hc : #(Ioc a b \ S) + #S = b - a := by
    rw [card_sdiff_add_card_eq_card hsub, Nat.card_Ioc]
  have hdiv : (b - a) / Q' ≤ (b - a) / 1024 := Nat.div_le_div_left hQ' (by norm_num)
  omega

/-! ## Numbers -/

lemma bel_pow_le {A c m n : ℕ} (hA : 1 ≤ A) (hc : c ≤ A) (h : m < n) : c * A ^ m ≤ A ^ n :=
  calc c * A ^ m ≤ A * A ^ m := Nat.mul_le_mul_right _ hc
    _ = A ^ (m + 1) := by ring
    _ ≤ A ^ n := Nat.pow_le_pow_right hA h

lemma bel_n1 {A E o : ℕ} (hA : 2 ^ 256 ≤ A) (hE : A ^ 94 = 128 * E) (ho : o ≤ A ^ 8) :
    8 * (o + 16 * A ^ 6 + 1) ^ 10 ≤ E := by
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  have h1 : 16 * A ^ 6 ≤ A ^ 8 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
  have h2 : 1 ≤ A ^ 8 := Nat.one_le_pow _ _ hA1
  have h3 : o + 16 * A ^ 6 + 1 ≤ 3 * A ^ 8 := by omega
  have h4 : 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10) ≤ 128 * E := by
    calc 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10) ≤ 128 * (8 * (3 * A ^ 8) ^ 10) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 10))
      _ = 128 * 8 * 3 ^ 10 * A ^ 80 := by ring
      _ ≤ A ^ 94 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
      _ = 128 * E := hE
  omega

lemma bel_n2 {A E : ℕ} (hA : 2 ^ 256 ≤ A) (hE : A ^ 94 = 128 * E) :
    32 * (A ^ 6) ^ 15 ≤ E := by
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  have h4 : 128 * (32 * (A ^ 6) ^ 15) ≤ 128 * E := by
    calc 128 * (32 * (A ^ 6) ^ 15) = 4096 * A ^ 90 := by ring
      _ ≤ A ^ 94 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
      _ = 128 * E := hE
  omega

lemma bel_n3 {K E c : ℕ} (h1 : 512 * K ^ 15 ≤ K ^ 30) (h2 : 512 * c ≤ 2 * E) :
    128 * (K ^ 15 * E + K ^ 30 * c) ≤ K ^ 30 * E := by
  have h3 : 512 * K ^ 15 * E ≤ K ^ 30 * E := Nat.mul_le_mul_right E h1
  have h4 : K ^ 30 * (512 * c) ≤ K ^ 30 * (2 * E) := Nat.mul_le_mul_left _ h2
  have e : 4 * (128 * (K ^ 15 * E + K ^ 30 * c)) = 512 * K ^ 15 * E + K ^ 30 * (512 * c) := by ring
  have e2 : K ^ 30 * (2 * E) = 2 * (K ^ 30 * E) := by ring
  have h5 : 4 * (128 * (K ^ 15 * E + K ^ 30 * c)) ≤ 3 * (K ^ 30 * E) := by
    rw [e]
    linarith
  have h6 : 3 * (K ^ 30 * E) ≤ 4 * (K ^ 30 * E) := Nat.mul_le_mul_right _ (by norm_num)
  exact Nat.le_of_mul_le_mul_left (h5.trans h6) (by norm_num)

lemma bel_n4 {A j : ℕ} (hA : 2 ^ 256 ≤ A) (hj : j ≤ 2 ^ 94 * A ^ 94) :
    32 * (A * j) ≤ (A ^ 6) ^ 16 := by
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  calc 32 * (A * j) ≤ 32 * (A * (2 ^ 94 * A ^ 94)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj)
    _ = 2 ^ 99 * A ^ 95 := by ring
    _ ≤ A ^ 96 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
    _ = (A ^ 6) ^ 16 := by ring

lemma bel_n5 {A E g h S0 : ℕ} (hA : 2 ^ 256 * (S0 + 1) ≤ A) (hE : A ^ 94 = 128 * E)
    (hg : g ≤ 3040 * A ^ 6) (hh : h ≤ S0) :
    32 * (A * ((A ^ 6) ^ 16 * (16 * ((g + 16 * A ^ 6 + 1) ^ 15 * h)))) ≤ E * E := by
  have hA1 : 1 ≤ A := le_trans (Nat.le_trans (by norm_num : 1 ≤ 2 ^ 256)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hA
  have h2 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have h3 : g + 16 * A ^ 6 + 1 ≤ 4096 * A ^ 6 := by omega
  have h4 : 2 ^ 203 * S0 ≤ A := by
    refine le_trans ?_ hA
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (Nat.le_succ _)
  have h5 : 16384 * (32 * (A * ((A ^ 6) ^ 16 * (16 * ((g + 16 * A ^ 6 + 1) ^ 15 * h))))) ≤
      16384 * (E * E) := by
    calc 16384 * (32 * (A * ((A ^ 6) ^ 16 * (16 * ((g + 16 * A ^ 6 + 1) ^ 15 * h)))))
        ≤ 16384 * (32 * (A * ((A ^ 6) ^ 16 * (16 * ((4096 * A ^ 6) ^ 15 * S0))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul (Nat.pow_le_pow_left h3 15) hh)))))
      _ = 2 ^ 203 * S0 * A ^ 187 := by ring
      _ ≤ A ^ 188 := bel_pow_le hA1 h4 (by norm_num)
      _ = A ^ 94 * A ^ 94 := by ring
      _ = 16384 * (E * E) := by rw [hE]; ring
  exact Nat.le_of_mul_le_mul_left h5 (by norm_num)

/-! ## The node -/

theorem BEL : BELStmt := by
  intro Q Q' b' i S0 H Ta Old G U hQ hcop hQ' hC hH hTa hGO hOld hOldc hGc hFF hU
  classical
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, A = 2 ^ i := ⟨_, rfl⟩
  have hT : 4 ^ i = A ^ 2 := by
    rw [hAdef, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hKA : 64 ^ i = A ^ 6 := by
    rw [hAdef, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hloA : lo i = A ^ 94 := by
    rw [lo, hAdef, ← pow_mul, show 47 * i = i * 47 from Nat.mul_comm _ _,
      show i * 94 = 2 * (i * 47) by ring, pow_mul 2 2]
    norm_num
  have hhiA : hi i = 2 ^ 94 * A ^ 94 := by
    rw [hi, hloA]
    norm_num
  have hAS : 2 ^ 256 * (S0 + 1) ≤ A := by
    rw [hAdef]
    exact hC
  have hA : 2 ^ 256 ≤ A := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hAS
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  have hi7 : 7 ≤ i := by
    by_contra h
    have h6 : i ≤ 6 := by omega
    have h7 : A ≤ 2 ^ 6 := by
      rw [hAdef]
      exact Nat.pow_le_pow_right (by norm_num) h6
    have h8 : (2 : ℕ) ^ 6 < 2 ^ 256 := by norm_num
    exact absurd (hA.trans h7) (not_le.mpr h8)
  obtain ⟨E, hE⟩ : ∃ E, A ^ 94 = 128 * E := by
    have h1 : (2 : ℕ) ^ 7 ∣ A := by
      rw [hAdef]
      exact pow_dvd_pow 2 hi7
    have h2 : (128 : ℕ) ∣ A ^ 94 := by
      have h3 := dvd_pow h1 (n := 94) (by norm_num)
      norm_num at h3
      exact h3
    exact h2
  have hEbig : 512 ≤ E := by
    have h1 : 65536 * A ^ 0 ≤ A ^ 94 := bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num)
    rw [hE, pow_zero] at h1
    omega
  obtain ⟨Js, hJsdef⟩ : ∃ Js : Finset ℕ, ∀ z, z ∈ Js ↔
      (2 * E < z ∧ z ≤ 4 * E) ∧ Al Q Q' b' z :=
    ⟨(Ioc (2 * E) (4 * E)).filter (Al Q Q' b'), fun z => by rw [mem_filter, mem_Ioc]⟩
  obtain ⟨Jb, hJbdef⟩ : ∃ Jb : Finset ℕ, ∀ z, z ∈ Jb ↔
      (64 * E < z ∧ z ≤ hi i) ∧ Al Q Q' b' z :=
    ⟨(Ioc (64 * E) (hi i)).filter (Al Q Q' b'), fun z => by rw [mem_filter, mem_Ioc]⟩
  have hhiE : 128 * E ≤ hi i := by
    rw [hhiA, hE]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  have hJs : E ≤ #Js := by
    have := bel_al_card hcop hQ' (by omega) Js hJsdef
    omega
  have hJb : E ≤ #Jb := by
    have := bel_al_card hcop hQ' (by omega) Jb hJbdef
    omega
  have hJbcard : #Jb ≤ 2 ^ 94 * A ^ 94 := by
    have h1 : Jb ⊆ Ioc (64 * E) (hi i) := fun z hz => mem_Ioc.mpr ((hJbdef z).mp hz).1
    have h2 := card_le_card h1
    rw [Nat.card_Ioc] at h2
    rw [← hhiA]
    omega
  have hJsle : ∀ z ∈ Js, z ≤ 4 * E := fun z hz => ((hJsdef z).mp hz).1.2
  have hys : ∀ (y : Fin 15 × Fin (64 ^ i) → ℕ), (∀ q, y q ∈ Js) → ∀ ρ, ysum y ρ ≤ 60 * E := by
    intro y hy ρ
    have h1 : ysum y ρ ≤ ∑ _r : Fin 15, 4 * E :=
      sum_le_sum fun r _ => hJsle _ (hy (r, ρ r))
    refine h1.trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hUE : ∀ u ∈ U, 128 * E ≤ u ∧ u ≤ hi i := fun u hu => by
    have h1 := (hU u hu).1
    rw [hloA, hE] at h1
    exact ⟨h1, (hU u hu).2.1⟩
  have hmain := bel_abstract (K := 64 ^ i) (D := E) (A := A)
    (c := (4 * E - 2 * E) / Q' + 1) (Q := Q) (Q' := Q') Js Jb U G H Ta Old (by positivity)
    (by omega) hQ hJs hJb hOld
    (fun t₀ => by
      refine (card_le_card fun t ht => ?_).trans
        (bel_class_card (2 * E) (4 * E) Q' (by omega) t₀)
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_Ioc.mpr ((hJsdef t).mp h1).1, h2⟩)
    (fun u hu y hy ρ => by
      have h1 := hys y hy ρ
      have h2 := (hUE u hu).1
      omega)
    (fun u hu y hy ρ ρ' h1 h2 => by
      have k1 := hys y hy ρ
      have k2 := hys y hy ρ'
      obtain ⟨k3, k4⟩ := hUE u hu
      have key : ∀ s, s ≤ 60 * E → u - s ∉ Jb → Q * (u - s) ≡ b' [MOD Q'] := fun s hs hn => by
        by_contra hne
        exact hn ((hJbdef _).mpr ⟨⟨by omega, by omega⟩, hne⟩)
      have h3 := bel_dvd hcop ((key _ k2 h2).trans (key _ k1 h1).symm)
      have e : ((u - ysum y ρ' : ℕ) : ℤ) - ((u - ysum y ρ : ℕ) : ℤ) =
          (ysum y ρ : ℤ) - (ysum y ρ' : ℤ) := by omega
      rwa [e] at h3)
    (fun u hu => (hU u hu).2.2) hFF
    (by
      rw [hKA]
      exact bel_n1 hA hE (hOldc.trans_eq (by rw [hT]; ring)))
    (by
      rw [hKA]
      exact bel_n2 hA hE)
    (bel_n3
      (by
        rw [hKA, ← pow_mul, ← pow_mul]
        exact bel_pow_le hA1 (le_trans (by norm_num) hA) (by norm_num))
      (by
        have hdiv : (4 * E - 2 * E) / Q' ≤ (4 * E - 2 * E) / 1024 :=
          Nat.div_le_div_left hQ' (by norm_num)
        omega))
    (by
      rw [hKA]
      exact bel_n4 hA hJbcard)
    (by
      rw [hKA]
      exact bel_n5 hAS hE (hKA ▸ hGc) hH)
    (by
      rw [hKA]
      exact bel_n5 hAS hE (hKA ▸ hGc) hTa)
  obtain ⟨V, Bad, hV1, hV2, hV3, hV4, hB1, hB2, hB3⟩ := hmain
  refine ⟨V, Bad, fun z hz => ?_, hV2, hV3, hV4, hB1, ?_, hB3⟩
  · rcases mem_union.mp (hV1 z hz) with h | h
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (hJsdef z).mp h
      refine ⟨?_, ?_, h3⟩
      · rw [hloA, hE]; omega
      · omega
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (hJbdef z).mp h
      refine ⟨?_, h2, h3⟩
      rw [hloA, hE]; omega
  · rw [← hAdef]
    exact hB2

end Erdos881No

end

/-! ## Core_LEV -/

/-!
# LEV: one level from 95 phases

`LEV_iterate_phase` runs `N` phases in a row; `LEV` is `N = 95` at level `i`
(`A = 2 ^ i`, `T ^ 4 = (4 ^ i) ^ 4`, `K = 64 ^ i`).
-/

section
namespace Erdos881No

open Finset

/-- `N` phases in a row. -/
theorem LEV_iterate_phase {R : ℕ → Prop} {Free : Finset ℕ → Prop} {Q A c cO cG N : ℕ}
    {Old G U₀ : Finset ℕ}
    (phase : ∀ Old' G' U : Finset ℕ, (∀ g ∈ G', Q * g ∈ Old') → B5 (Old' : Set ℕ) →
      #Old' ≤ cO → #G' ≤ cG → Free G' → U ⊆ U₀ →
      ∃ V W : Finset ℕ, (∀ z ∈ V, R z) ∧ #V ≤ c ∧ B5 (oldU Q Old' V : Set ℕ) ∧ Free (G' ∪ V) ∧
        W ⊆ U ∧ A * #W ≤ #U ∧ ∀ u ∈ U, u ∉ W → IsSum 16 (V : Set ℕ) u)
    (hGO : ∀ g ∈ G, Q * g ∈ Old) (hB : B5 (Old : Set ℕ)) (hO : #Old + N * c ≤ cO)
    (hF : Free G) (hG : #G + N * c ≤ cG) :
    ∀ j ≤ N, ∃ X W : Finset ℕ, (∀ z ∈ X, R z) ∧ #X ≤ j * c ∧ B5 (oldU Q Old X : Set ℕ) ∧
      Free (G ∪ X) ∧ W ⊆ U₀ ∧ A ^ j * #W ≤ #U₀ ∧
      ∀ u ∈ U₀, u ∉ W → IsSum 16 (X : Set ℕ) u := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨∅, U₀, by simp, by simp, ?_, by simpa using hF, subset_rfl, by simp, ?_⟩
    · have e : oldU Q Old ∅ = Old := by simp [oldU]
      rw [e]
      exact hB
    · intro u hu hu'
      exact absurd hu hu'
  | succ j ih =>
    intro hj
    obtain ⟨X, W, hXR, hXc, hXB, hXF, hWU, hWc, hXs⟩ := ih (Nat.le_of_succ_le hj)
    have hXN : #X ≤ N * c := hXc.trans (Nat.mul_le_mul_right c (Nat.le_of_succ_le hj))
    have h1 : ∀ g ∈ G ∪ X, Q * g ∈ oldU Q Old X := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · exact mem_union_left _ (hGO g hg)
      · exact mem_union_right _ (mem_image_of_mem (Q * ·) hg)
    have h2 : #(oldU Q Old X) ≤ cO := by
      have a1 : #(oldU Q Old X) ≤ #Old + #(X.image (Q * ·)) := card_union_le _ _
      have a2 : #(X.image (Q * ·)) ≤ #X := card_image_le
      exact (a1.trans (Nat.add_le_add_left (a2.trans hXN) _)).trans hO
    have h3 : #(G ∪ X) ≤ cG :=
      ((card_union_le _ _).trans (Nat.add_le_add_left hXN _)).trans hG
    obtain ⟨V, W', hVR, hVc, hVB, hVF, hW', hW'c, hVs⟩ :=
      phase (oldU Q Old X) (G ∪ X) W h1 hXB h2 h3 hXF hWU
    refine ⟨X ∪ V, W', ?_, ?_, ?_, ?_, hW'.trans hWU, ?_, ?_⟩
    · intro z hz
      rcases mem_union.1 hz with hz | hz
      · exact hXR z hz
      · exact hVR z hz
    · calc #(X ∪ V) ≤ #X + #V := card_union_le _ _
        _ ≤ j * c + c := Nat.add_le_add hXc hVc
        _ = (j + 1) * c := by ring
    · have e : oldU Q Old (X ∪ V) = oldU Q (oldU Q Old X) V := by
        simp only [oldU, image_union, union_assoc]
      rw [e]
      exact hVB
    · rw [← union_assoc]
      exact hVF
    · calc A ^ (j + 1) * #W' = A ^ j * (A * #W') := by ring
        _ ≤ A ^ j * #W := Nat.mul_le_mul_left _ hW'c
        _ ≤ #U₀ := hWc
    · intro u hu hu'
      by_cases huW : u ∈ W
      · exact IsSum.mono (by rw [coe_union]; exact Set.subset_union_right) (hVs u huW hu')
      · exact IsSum.mono (by rw [coe_union]; exact Set.subset_union_left) (hXs u hu huW)

/-- LEV: 95 phases at level `i`. -/
theorem LEV (h : BELStmt) : LEVStmt := by
  intro Q Q' b' i S0 H Ta Old G hQ hcop hQ' hC hH hTa hGO hB hO hG hF
  have hi256 : 256 ≤ i := by
    have a1 : C1 ≤ 2 ^ i := (Nat.le_mul_of_pos_right C1 (Nat.succ_pos S0)).trans hC
    have a2 : (2 : ℕ) ^ 256 ≤ 2 ^ i := a1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 a2
  have hP : 3040 * 64 ^ i ≤ (4 ^ i) ^ 4 := by
    have e : ((4 : ℕ) ^ i) ^ 4 = 4 ^ i * 64 ^ i := by
      have e1 : (64 : ℕ) ^ i = (4 ^ i) ^ 3 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e1]
      ring
    have h4 : (3040 : ℕ) ≤ 4 ^ i :=
      le_trans (by norm_num : (3040 : ℕ) ≤ 4 ^ 6)
        (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hi256))
    rw [e]
    exact Nat.mul_le_mul_right _ h4
  have hloT : 1 ≤ lo i := by
    unfold lo
    exact Nat.one_le_pow _ _ (by norm_num)
  have hO1 : #Old + 95 * (16 * 64 ^ i) ≤ (4 ^ i) ^ 4 := by
    first | omega | linarith
  have hG1 : #G + 95 * (16 * 64 ^ i) ≤ 3040 * 64 ^ i := by
    first | omega | linarith
  obtain ⟨X, W, hXR, hXc, hXB, hXF, -, hWc, hXs⟩ :=
    LEV_iterate_phase (R := fun z => lo i < 64 * z ∧ z ≤ hi i ∧ Al Q Q' b' z)
      (Free := ForbFree H Ta) (Q := Q) (A := 2 ^ i) (c := 16 * 64 ^ i) (cO := (4 ^ i) ^ 4)
      (cG := 3040 * 64 ^ i) (N := 95) (Old := Old) (G := G) (U₀ := Icc (lo i) (hi i) \ H)
      (fun Old' G' U h1 h2 h3 h4 h5 h6 =>
        h Q Q' b' i S0 H Ta Old' G' U hQ hcop hQ' hC hH hTa h1 h2 h3 h4 h5 (fun u hu => by
          have hu' := h6 hu
          rw [mem_sdiff, mem_Icc] at hu'
          exact ⟨hu'.1.1, hu'.1.2, hu'.2⟩))
      hGO hB hO1 hF hG1 95 le_rfl
  refine ⟨X, hXR, hXc.trans (by first | omega | linarith), hXB, hXF, ?_⟩
  have hW : W = ∅ := by
    by_contra hne
    have hpos : 0 < #W := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    have hU : #(Icc (lo i) (hi i) \ H) ≤ hi i := by
      calc #(Icc (lo i) (hi i) \ H) ≤ #(Icc (lo i) (hi i)) := card_le_card sdiff_subset
        _ = hi i + 1 - lo i := Nat.card_Icc _ _
        _ ≤ hi i + 1 - 1 := Nat.sub_le_sub_left hloT _
        _ = hi i := Nat.add_sub_cancel _ _
    have hlt : hi i < (2 ^ i) ^ 95 := by
      have e1 : hi i = 2 ^ (94 * (i + 1)) := by
        have e0 : hi i = 4 ^ (47 * (i + 1)) := by
          unfold hi lo
          rw [← pow_add]
          congr 1
          ring
        rw [e0, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        ring
      rw [e1, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hge : (2 ^ i) ^ 95 ≤ (2 ^ i) ^ 95 * #W := Nat.le_mul_of_pos_right _ hpos
    exact absurd (hge.trans (hWc.trans hU)) (not_le.2 hlt)
  intro u h1 h2 hu
  exact hXs u (mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hu⟩) (by simp [hW])

end Erdos881No

end

/-! ## Core_LOW -/

/-!
# LOW: a run of levels with no forbidden targets

`LOW_run` applies `LEV` once per level `ia, ia + 1, …, ia + d` with `H = Ta = G = ∅`,
feeding `oldU Q Old X` of the levels done so far as the next `Old`.
-/

section
open Finset

namespace Erdos881No

lemma LOW_hi_eq_lo_succ (i : ℕ) : hi i = lo (i + 1) := by
  unfold hi lo
  rw [show 47 * (i + 1) = 47 + 47 * i by ring, pow_add]

lemma LOW_lo_mono {i j : ℕ} (h : i ≤ j) : lo i ≤ lo j := by
  unfold lo
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma LOW_hi_mono {i j : ℕ} (h : i ≤ j) : hi i ≤ hi j := by
  unfold hi
  exact Nat.mul_le_mul_left _ (LOW_lo_mono h)

lemma LOW_oldU_union (Q : ℕ) (Old X Y : Finset ℕ) :
    oldU Q Old (X ∪ Y) = oldU Q (oldU Q Old X) Y := by
  simp [oldU, image_union, union_assoc]

lemma LOW_card_oldU (Q : ℕ) (Old X : Finset ℕ) : #(oldU Q Old X) ≤ #Old + #X := by
  unfold oldU
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma LOW_pow4 (i : ℕ) : (4 ^ i) ^ 4 = 256 ^ i := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma LOW_forbFree_empty (G : Finset ℕ) : ForbFree ∅ ∅ G := by
  unfold ForbFree
  intro s _ _
  simp

/-- Levels `ia` to `ia + d`, with the geometric size bound `63 * #X ≤ 1520 * 64 ^ (ia + d + 1)`. -/
theorem LOW_run (h : LEVStmt) (Q Q' b' ia : ℕ) (Old : Finset ℕ)
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q') (hC : C1 ≤ 2 ^ ia)
    (hB : B5 (Old : Set ℕ)) (hO : 4 * #Old ≤ 256 ^ ia) :
    ∀ d : ℕ, ∃ X : Finset ℕ, (∀ z ∈ X, lo ia < 64 * z ∧ z ≤ hi (ia + d) ∧ Al Q Q' b' z) ∧
      63 * #X ≤ 1520 * 64 ^ (ia + d + 1) ∧ B5 (oldU Q Old X : Set ℕ) ∧
      ∀ u, lo ia ≤ u → u ≤ hi (ia + d) → IsSum 16 (X : Set ℕ) u := by
  unfold LEVStmt at h
  have hc1 : 128 ≤ C1 := by unfold C1; norm_num
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    obtain ⟨X, hz, hc, hb, -, hcov⟩ := h Q Q' b' ia 0 ∅ ∅ Old ∅ hQ hcop hQ'
      (by simpa using hC) (by simp) (by simp) (by simp) hB (by rw [LOW_pow4]; omega) (by simp)
      (LOW_forbFree_empty ∅)
    refine ⟨X, hz, ?_, hb, fun u h1 h2 => hcov u h1 h2 (by simp)⟩
    rw [pow_succ]
    omega
  | succ d ih =>
    obtain ⟨X, hz, hc, hb, hcov⟩ := ih
    have e : ia + (d + 1) = ia + d + 1 := by omega
    rw [e]
    have hia : ia ≤ ia + d + 1 := by omega
    have hCi : C1 ≤ 2 ^ (ia + d + 1) := hC.trans (Nat.pow_le_pow_right (by norm_num) hia)
    have h24 : 2 ^ (ia + d + 1) ≤ 4 ^ (ia + d + 1) := Nat.pow_le_pow_left (by norm_num) _
    have h4 : 128 ≤ 4 ^ (ia + d + 1) := by omega
    have h5 : 128 * 64 ^ (ia + d + 1) ≤ 256 ^ (ia + d + 1) := by
      calc 128 * 64 ^ (ia + d + 1) ≤ 4 ^ (ia + d + 1) * 64 ^ (ia + d + 1) :=
            Nat.mul_le_mul_right _ h4
        _ = 256 ^ (ia + d + 1) := by rw [← mul_pow]; norm_num
    have h256 : 256 ^ ia ≤ 256 ^ (ia + d + 1) := Nat.pow_le_pow_right (by norm_num) hia
    have hcard := LOW_card_oldU Q Old X
    have hOld' : 2 * #(oldU Q Old X) ≤ (4 ^ (ia + d + 1)) ^ 4 := by
      rw [LOW_pow4]
      omega
    obtain ⟨Y, hzY, hcY, hbY, -, hcovY⟩ := h Q Q' b' (ia + d + 1) 0 ∅ ∅ (oldU Q Old X) ∅ hQ hcop
      hQ' (by simpa using hCi) (by simp) (by simp) (by simp) hb hOld' (by simp)
      (LOW_forbFree_empty ∅)
    refine ⟨X ∪ Y, ?_, ?_, ?_, ?_⟩
    · intro z hz'
      rcases mem_union.mp hz' with hzX | hzY'
      · obtain ⟨a1, a2, a3⟩ := hz z hzX
        exact ⟨a1, a2.trans (LOW_hi_mono (by omega)), a3⟩
      · obtain ⟨a1, a2, a3⟩ := hzY z hzY'
        exact ⟨(LOW_lo_mono hia).trans_lt a1, a2, a3⟩
    · have hu := card_union_le X Y
      rw [pow_succ]
      omega
    · rw [LOW_oldU_union]
      exact hbY
    · intro u h1 h2
      by_cases hu : u ≤ hi (ia + d)
      · exact IsSum.mono (coe_subset.mpr subset_union_left) (hcov u h1 hu)
      · have hlo : lo (ia + d + 1) ≤ u := by
          rw [← LOW_hi_eq_lo_succ]
          omega
        exact IsSum.mono (coe_subset.mpr subset_union_right) (hcovY u hlo h2 (by simp))

theorem LOW (h : LEVStmt) : LOWStmt := by
  unfold LOWStmt
  intro Q Q' b' ia ib Old hQ hcop hQ' hC hab hB hO
  obtain ⟨X, hz, hc, hb, hcov⟩ := LOW_run h Q Q' b' ia Old hQ hcop hQ' hC hB hO (ib - ia)
  have e : ia + (ib - ia) = ib := by omega
  rw [e] at hz hc hcov
  refine ⟨X, hz, ?_, hb, hcov⟩
  rw [pow_succ] at hc
  omega

end Erdos881No

end

/-! ## Core_PLANT_defs -/

/-!
# PLANT: labels and the three part statements

Labels `z (κ, j)`, `j < 13`, range over `PLANT_J`; label 13 of group `κ` is `κ - ∑ j, z (κ, j)`.
`PLANT_P Ka z` is the set of all 14 · #Ka label values.
* `PLANT_P1Stmt`: `#J ≥ lo / 4`, and the labels are allowed outside a bad set of at most `#Ω / 8`.
* `PLANT_P2Stmt`: `B5 (O ∪ Q • Xs ∪ Q • P)` outside a bad set of at most `#Ω / 8`.
* `PLANT_P3Stmt`: no 18-sum of `n` in `(O ∪ Q • Xs ∪ Q • P) \ {b}` outside a bad set of at most `#Ω / 8`.
-/

section
open Finset

namespace Erdos881No

/-- The range of the free labels: `4 lo < z ≤ 4 lo + lo / 2`, `z` allowed. -/
def PLANT_J (Q Q' b' i : ℕ) : Finset ℕ :=
  (Ioc (4 * lo i) (4 * lo i + lo i / 2)).filter fun z => ¬ Q * z ≡ b' [MOD Q']

/-- All labelings of the free labels. -/
def PLANT_Ω (Q Q' b' i : ℕ) (Ka : Finset ℕ) : Finset (↥Ka × Fin 13 → ℕ) :=
  Fintype.piFinset fun _ => PLANT_J Q Q' b' i

/-- Label `j` of group `κ`: free for `j < 13`; label 13 is `κ` minus the 13 free labels. -/
def PLANT_lab (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (p : ↥Ka × Fin 14) : ℕ :=
  if h : (p.2 : ℕ) < 13 then z (p.1, ⟨p.2, h⟩) else (p.1 : ℕ) - ∑ j, z (p.1, j)

/-- The planted set: all label values. -/
def PLANT_P (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) : Finset ℕ :=
  univ.image (PLANT_lab Ka z)

/-- Part 1: the size of `PLANT_J`, and the allowed event for label 13. -/
def PLANT_P1Stmt : Prop :=
  ∀ (Q Q' b' i : ℕ) (Ka : Finset ℕ),
    1 ≤ Q → Nat.Coprime Q Q' → 1024 ≤ Q' → 64 * #Ka ≤ Q' → C1 * (1 + #Ka) ≤ 2 ^ i →
    (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) →
    lo i ≤ 4 * #(PLANT_J Q Q' b' i) ∧
    ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), 8 * #Bad ≤ #(PLANT_Ω Q Q' b' i Ka) ∧
      ∀ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ Bad → ∀ p, Al Q Q' b' (PLANT_lab Ka z p)

/-- Part 2: the B5 event. -/
def PLANT_P2Stmt : Prop :=
  ∀ (Q Q' b' i : ℕ) (O Xs Ka : Finset ℕ),
    1 ≤ Q → C1 * ((1 + #O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ i → #Xs ≤ 3200 * 64 ^ i →
    B5 (oldU Q O Xs : Set ℕ) → (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) →
    lo i ≤ 4 * #(PLANT_J Q Q' b' i) →
    ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), 8 * #Bad ≤ #(PLANT_Ω Q Q' b' i Ka) ∧
      ∀ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ Bad → B5 (oldU Q O (Xs ∪ PLANT_P Ka z) : Set ℕ)

/-- Part 3: the 18-sum event. -/
def PLANT_P3Stmt : Prop :=
  ∀ (Q Q' b b' n i : ℕ) (O Xs Ka : Finset ℕ),
    1 ≤ Q → C1 * ((1 + #O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ i →
    b ∈ O → 0 < b → b < Q → n ≡ b [MOD Q] → (∀ x ∈ O, x ≡ b [MOD Q] → x = b) →
    #Xs ≤ 3200 * 64 ^ i → ¬ IsSum 18 ((oldU Q O Xs : Set ℕ) \ {b}) n →
    (∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i ∧
      ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU Q O Xs : Set ℕ) \ {b}) → ∑ j, f j + Q * κ ≠ n) →
    lo i ≤ 4 * #(PLANT_J Q Q' b' i) →
    ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), 8 * #Bad ≤ #(PLANT_Ω Q Q' b' i Ka) ∧
      ∀ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ Bad →
        ¬ IsSum 18 ((oldU Q O (Xs ∪ PLANT_P Ka z) : Set ℕ) \ {b}) n

end Erdos881No

end

/-! ## Core_PLANT_p2 -/

/-!
# PLANT part 2
Labels `(γ, j)`, `j < 14`; the last label of a group is `κ γ - ∑ j < 13, z (γ, j)`.
A code has at most ten label atoms, so a nonzero net count is not constant on some group.
-/

section
open Finset

namespace Erdos881No

/-- A nonzero net count of at most ten atoms is not constant on some group of 14 labels. -/
lemma PLANT_p2_nonconst {Γ : Type*} [Fintype Γ] (c c' : Γ × Fin 14 → ℕ)
    (hc : ∑ l, c l ≤ 5) (hc' : ∑ l, c' l ≤ 5) (hne : ∃ l, c l ≠ c' l) :
    ∃ (γ : Γ) (j : Fin 13), (c (γ, j.castSucc) : ℤ) - c' (γ, j.castSucc) ≠
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13) := by
  obtain ⟨⟨γ, j0⟩, h0⟩ := hne
  by_contra hcon
  have hcon' : ∀ j : Fin 13, (c (γ, j.castSucc) : ℤ) - c' (γ, j.castSucc) =
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13) := fun j => by
    by_contra hj
    exact hcon ⟨γ, j, hj⟩
  have hall : ∀ j : Fin 14, (c (γ, j) : ℤ) - c' (γ, j) =
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13) := fun j =>
    Fin.lastCases (motive := fun j => (c (γ, j) : ℤ) - c' (γ, j) =
      (c (γ, Fin.last 13) : ℤ) - c' (γ, Fin.last 13)) rfl hcon' j
  have hpos : ∀ j : Fin 14, 1 ≤ c (γ, j) + c' (γ, j) := by
    intro j
    by_contra hlt
    have a := hall j
    have b := hall j0
    apply h0
    omega
  have h14 : 14 ≤ ∑ j : Fin 14, (c (γ, j) + c' (γ, j)) := by
    calc 14 = ∑ _j : Fin 14, 1 := by simp
      _ ≤ ∑ j : Fin 14, (c (γ, j) + c' (γ, j)) := sum_le_sum fun j _ => hpos j
  have hle : ∀ d : Γ × Fin 14 → ℕ, ∑ j : Fin 14, d (γ, j) ≤ ∑ l, d l := by
    intro d
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun g => ∑ j, d (g, j)) (fun _ _ => Nat.zero_le _) (mem_univ γ)
  rw [sum_add_distrib] at h14
  have e1 := hle c
  have e2 := hle c'
  omega

section atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}

lemma PLANT_p2_atomVal_eq (val : ι → ℕ) (x : Option (Old ⊕ ι)) :
    atomVal val x = atomVal (fun _ : ι => 0) x +
      ∑ l, (if x = some (Sum.inr l) then 1 else 0) * val l := by
  rcases x with _ | (x | l0)
  · simp [atomVal]
  · simp [atomVal]
  · simp [atomVal]

lemma PLANT_p2_atomVal_sum {m : ℕ} (val : ι → ℕ) (p : Fin m → Option (Old ⊕ ι)) :
    ∑ i, atomVal val (p i) = ∑ i, atomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = some (Sum.inr l)} * val l := by
  rw [sum_congr rfl fun i _ => PLANT_p2_atomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

lemma PLANT_p2_cnt_le {m : ℕ} (p : Fin m → Option (Old ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} ≤ m := by
  have h1 : ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
    simp only [card_filter]
    exact sum_comm
  have h2 : ∀ x : Option (Old ⊕ ι), (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 := by
    intro x
    rcases x with _ | (x | l0) <;> simp
  rw [h1]
  calc ∑ i, ∑ l, (if p i = some (Sum.inr l) then 1 else 0) ≤ ∑ _i : Fin m, 1 :=
        sum_le_sum fun i _ => h2 (p i)
    _ = m := by simp

end atoms

/-- The net form after substitution of the last label of each group. -/
lemma PLANT_p2_form {Γ : Type*} [Fintype Γ] {Q : ℕ} (κ : Γ → ℕ) (z : Γ × Fin 13 → ℕ)
    (v : Γ × Fin 14 → ℕ) (hv : ∀ γ (j : Fin 13), v (γ, j.castSucc) = Q * z (γ, j))
    (hlast : ∀ γ, v (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * κ γ) (d : Γ × Fin 14 → ℤ) :
    ∑ l, d l * (v l : ℤ) =
      ∑ a : Γ × Fin 13, (Q : ℤ) * (d (a.1, a.2.castSucc) - d (a.1, Fin.last 13)) * (z a : ℤ) +
        ∑ γ, d (γ, Fin.last 13) * ((Q : ℤ) * (κ γ : ℤ)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun γ _ => ?_
  have h1 : (v (γ, Fin.last 13) : ℤ) = (Q : ℤ) * κ γ - Q * ∑ j, (z (γ, j) : ℤ) := by
    have h' : ((v (γ, Fin.last 13) + Q * ∑ j, z (γ, j) : ℕ) : ℤ) = ((Q * κ γ : ℕ) : ℤ) := by
      rw [hlast γ]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at h'
    linarith
  have h2 : ∑ j : Fin 13, d (γ, j.castSucc) * (v (γ, j.castSucc) : ℤ) =
      ∑ j : Fin 13, (Q : ℤ) * d (γ, j.castSucc) * (z (γ, j) : ℤ) :=
    sum_congr rfl fun j _ => by
      rw [hv γ j]
      push_cast
      ring
  have h3 : ∑ j : Fin 13, (Q : ℤ) * (d (γ, j.castSucc) - d (γ, Fin.last 13)) * (z (γ, j) : ℤ) =
      ∑ j : Fin 13, (Q : ℤ) * d (γ, j.castSucc) * (z (γ, j) : ℤ) -
        d (γ, Fin.last 13) * ((Q : ℤ) * ∑ j, (z (γ, j) : ℤ)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  dsimp only
  rw [Fin.sum_univ_castSucc, h1, h2, h3]
  ring

/-- The labelings spoiled by a code that breaks B5 are few. -/
theorem PLANT_p2_bad_B5 {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {Old : Finset ℕ}
    (J : Γ × Fin 13 → Finset ℕ) {D : ℕ} (hD : ∀ a, D ≤ #(J a)) {Q : ℕ} (hQ : 0 < Q)
    (κ : Γ → ℕ) (val : (Γ × Fin 13 → ℕ) → Γ × Fin 14 → ℕ)
    (hv : ∀ z ∈ Fintype.piFinset J, ∀ γ (j : Fin 13), val z (γ, j.castSucc) = Q * z (γ, j))
    (hlast : ∀ z ∈ Fintype.piFinset J, ∀ γ,
      val z (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * κ γ)
    (Bad : Finset (Γ × Fin 13 → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ p p' : Fin 5 → Option (Old ⊕ (Γ × Fin 14)),
        (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
          ∑ i, atomVal (val z) (p i) = ∑ i, atomVal (val z) (p' i)) :
    #Bad * D ≤ (#Old + 14 * Fintype.card Γ + 1) ^ 10 * #(Fintype.piFinset J) := by
  classical
  have hcard : Fintype.card ((Fin 5 → Option (Old ⊕ (Γ × Fin 14))) ×
      (Fin 5 → Option (Old ⊕ (Γ × Fin 14)))) = (#Old + 14 * Fintype.card Γ + 1) ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, Fintype.card_coe]
    rw [← pow_add, mul_comm (Fintype.card Γ) 14]
  set P : (Fin 5 → Option (Old ⊕ (Γ × Fin 14))) × (Fin 5 → Option (Old ⊕ (Γ × Fin 14))) →
      (Γ × Fin 13 → ℕ) → Prop := fun c z =>
    (∃ l, #{i | c.1 i = some (Sum.inr l)} ≠ #{i | c.2 i = some (Sum.inr l)}) ∧
      ∑ i, atomVal (val z) (c.1 i) = ∑ i, atomVal (val z) (c.2 i) with hPdef
  have hcode : ∀ c, #(Bad.filter (P c)) * D ≤ #(Fintype.piFinset J) := by
    rintro ⟨p, p'⟩
    rcases (Bad.filter (P (p, p'))).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]
      simp
    have hne : ∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)} :=
      (mem_filter.mp hz₀).2.1
    obtain ⟨γ, j, hj⟩ := PLANT_p2_nonconst (fun l => #{i | p i = some (Sum.inr l)})
      (fun l => #{i | p' i = some (Sum.inr l)}) (PLANT_p2_cnt_le p) (PLANT_p2_cnt_le p') hne
    set d : Γ × Fin 14 → ℤ := fun l =>
      (#{i | p i = some (Sum.inr l)} : ℤ) - (#{i | p' i = some (Sum.inr l)} : ℤ) with hd
    refine (Nat.mul_le_mul ?_ (hD (γ, j))).trans (card_linear_mul_le J
      (fun a => (Q : ℤ) * (d (a.1, a.2.castSucc) - d (a.1, Fin.last 13))) (a := (γ, j)) ?_
      (((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p' i) : ℕ) : ℤ) -
        ((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p i) : ℕ) : ℤ) -
        ∑ g, d (g, Fin.last 13) * ((Q : ℤ) * (κ g : ℤ))))
    · refine card_le_card fun z hz => ?_
      obtain ⟨hzB, -, hz2⟩ := mem_filter.mp hz
      have hzJ := (hBad z hzB).1
      refine mem_filter.mpr ⟨hzJ, ?_⟩
      have hz3 : ∑ i, atomVal (val z) (p i) = ∑ i, atomVal (val z) (p' i) := hz2
      rw [PLANT_p2_atomVal_sum (val z) p, PLANT_p2_atomVal_sum (val z) p'] at hz3
      have e : ((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p i) : ℕ) : ℤ) +
          ∑ l, (#{i | p i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) =
          ((∑ i, atomVal (fun _ : Γ × Fin 14 => 0) (p' i) : ℕ) : ℤ) +
          ∑ l, (#{i | p' i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) := by
        exact_mod_cast hz3
      have e2 : ∑ l, d l * (val z l : ℤ) =
          ∑ l, (#{i | p i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) -
          ∑ l, (#{i | p' i = some (Sum.inr l)} : ℤ) * (val z l : ℤ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [hd]
        ring
      have e3 := PLANT_p2_form κ z (val z) (hv z hzJ) (hlast z hzJ) d
      linarith
    · exact mul_ne_zero (by exact_mod_cast hQ.ne') (sub_ne_zero.mpr hj)
  have h1 : Bad ⊆ univ.biUnion fun c => Bad.filter (P c) := fun z hz => by
    obtain ⟨-, p, p', h2⟩ := hBad z hz
    exact mem_biUnion.mpr ⟨(p, p'), mem_univ _, mem_filter.mpr ⟨hz, h2⟩⟩
  rw [← hcard]
  calc #Bad * D ≤ (∑ c, #(Bad.filter (P c))) * D :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ c, #(Bad.filter (P c)) * D := sum_mul _ _ _
    _ ≤ ∑ _c : (Fin 5 → Option (Old ⊕ (Γ × Fin 14))) × (Fin 5 → Option (Old ⊕ (Γ × Fin 14))),
        #(Fintype.piFinset J) := sum_le_sum fun c _ => hcode c
    _ = Fintype.card ((Fin 5 → Option (Old ⊕ (Γ × Fin 14))) ×
        (Fin 5 → Option (Old ⊕ (Γ × Fin 14)))) * #(Fintype.piFinset J) := by
          rw [sum_const, card_univ, smul_eq_mul]

/-- The numbers of part 2. -/
lemma PLANT_p2_num {A o x s : ℕ} (hA : 2 ^ 256 ≤ A) (ho : o ≤ A) (hs : s ≤ A)
    (hx : x ≤ 3200 * A ^ 6) : 32 * (o + x + 14 * s + 1) ^ 10 ≤ A ^ 94 := by
  have h1 : 1 ≤ A := le_trans (Nat.one_le_two_pow) hA
  have h6 : A ≤ A ^ 6 := Nat.le_self_pow (by norm_num) A
  have hb : o + x + 14 * s + 1 ≤ 4096 * A ^ 6 := by
    generalize A ^ 6 = B at *
    omega
  have h125 : (2 : ℕ) ^ 125 ≤ A :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hA
  calc 32 * (o + x + 14 * s + 1) ^ 10 ≤ 32 * (4096 * A ^ 6) ^ 10 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 10)
    _ = 2 ^ 125 * A ^ 60 := by ring
    _ ≤ A * A ^ 60 := Nat.mul_le_mul_right _ h125
    _ = A ^ 61 := by ring
    _ ≤ A ^ 94 := Nat.pow_le_pow_right h1 (by norm_num)

lemma PLANT_p2_lo (i : ℕ) : lo i = (2 ^ i) ^ 94 := by
  unfold lo
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma PLANT_p2_64 (i : ℕ) : (64 : ℕ) ^ i = (2 ^ i) ^ 6 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul, mul_comm]

lemma PLANT_p2_lab_castSucc (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) (j : Fin 13) :
    PLANT_lab Ka z (κ, j.castSucc) = z (κ, j) := by
  simp [PLANT_lab]

lemma PLANT_p2_lab_last (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) :
    PLANT_lab Ka z (κ, Fin.last 13) = (κ : ℕ) - ∑ j, z (κ, j) := by
  simp [PLANT_lab]

/-- The thirteen free labels of a group sum to at most `κ`. -/
lemma PLANT_p2_sum_le {Q Q' b' i : ℕ} {Ka : Finset ℕ}
    (hK : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) {z : ↥Ka × Fin 13 → ℕ}
    (hz : z ∈ PLANT_Ω Q Q' b' i Ka) (κ : ↥Ka) : ∑ j, z (κ, j) ≤ (κ : ℕ) := by
  have hz' : ∀ a, z a ∈ PLANT_J Q Q' b' i := fun a => (Fintype.mem_piFinset.mp hz) a
  have h1 : ∀ j : Fin 13, z (κ, j) ≤ 4 * lo i + lo i / 2 := fun j => by
    have h := hz' (κ, j)
    unfold PLANT_J at h
    exact (mem_Ioc.mp (mem_filter.mp h).1).2
  have h2 : ∑ j : Fin 13, z (κ, j) ≤ ∑ _j : Fin 13, (4 * lo i + lo i / 2) :=
    sum_le_sum fun j _ => h1 j
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := (hK κ κ.2).1
  omega

/-- PLANT, part 2. -/
theorem PLANT_p2 : PLANT_P2Stmt := by
  classical
  intro Q Q' b' i O Xs Ka hQ hC hXs hB hK hJ
  have hAll : 1 ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA : 2 ^ 256 ≤ 2 ^ i := by
    have a1 : C1 ≤ 2 ^ i := (Nat.le_mul_of_pos_right C1 hAll).trans hC
    exact a1
  have hprod : (1 + #O) ^ 18 * (1 + #Ka) ^ 16 ≤ 2 ^ i :=
    (Nat.le_mul_of_pos_left _ (by unfold C1; positivity)).trans hC
  have hO : #O ≤ 2 ^ i := by
    have a1 : 1 + #O ≤ (1 + #O) ^ 18 := Nat.le_self_pow (by norm_num) _
    have a2 : (1 + #O) ^ 18 ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.le_add_left _ _).trans (a1.trans (a2.trans hprod))
  have hKa : #Ka ≤ 2 ^ i := by
    have a1 : 1 + #Ka ≤ (1 + #Ka) ^ 16 := Nat.le_self_pow (by norm_num) _
    have a2 : (1 + #Ka) ^ 16 ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_add_left _ _).trans (a1.trans (a2.trans hprod))
  have hXs' : #Xs ≤ 3200 * (2 ^ i) ^ 6 := by rw [← PLANT_p2_64]; exact hXs
  have hOld : #(oldU Q O Xs) ≤ #O + #Xs := by
    have a1 : #(oldU Q O Xs) ≤ #O + #(Xs.image (Q * ·)) := card_union_le _ _
    exact a1.trans (Nat.add_le_add_left card_image_le _)
  have hnum : 32 * (#O + #Xs + 14 * #Ka + 1) ^ 10 ≤ lo i := by
    rw [PLANT_p2_lo]
    exact PLANT_p2_num hA hO hKa hXs'
  have hD : 8 * (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 ≤ #(PLANT_J Q Q' b' i) := by
    have a1 : (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 ≤
        (#O + #Xs + 14 * #Ka + 1) ^ 10 := by
      refine Nat.pow_le_pow_left ?_ 10
      rw [Fintype.card_coe]
      omega
    have a2 := hJ
    have a3 := hnum
    generalize (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 = N1 at *
    generalize (#O + #Xs + 14 * #Ka + 1) ^ 10 = N2 at *
    omega
  set val : (↥Ka × Fin 13 → ℕ) → ↥Ka × Fin 14 → ℕ := fun z l => Q * PLANT_lab Ka z l with hval
  set Bad : Finset (↥Ka × Fin 13 → ℕ) := (PLANT_Ω Q Q' b' i Ka).filter fun z =>
    ∃ p p' : Fin 5 → Option (↥(oldU Q O Xs) ⊕ (↥Ka × Fin 14)),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (val z) (p i) = ∑ i, atomVal (val z) (p' i) with hBadDef
  have hcount : #Bad * #(PLANT_J Q Q' b' i) ≤
      (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 * #(PLANT_Ω Q Q' b' i Ka) := by
    refine PLANT_p2_bad_B5 (Γ := ↥Ka) (Old := oldU Q O Xs)
      (fun _ : ↥Ka × Fin 13 => PLANT_J Q Q' b' i) (D := #(PLANT_J Q Q' b' i))
      (fun _ => le_rfl) hQ (fun κ : ↥Ka => (κ : ℕ)) val ?_ ?_ Bad ?_
    · intro z _ κ j
      change Q * PLANT_lab Ka z (κ, j.castSucc) = Q * z (κ, j)
      rw [PLANT_p2_lab_castSucc]
    · intro z hz κ
      have hz' : z ∈ PLANT_Ω Q Q' b' i Ka := hz
      have h := PLANT_p2_sum_le hK hz' κ
      change Q * PLANT_lab Ka z (κ, Fin.last 13) + Q * ∑ j, z (κ, j) = Q * (κ : ℕ)
      rw [PLANT_p2_lab_last, ← mul_add, Nat.sub_add_cancel h]
    · intro z hz
      rw [hBadDef] at hz
      exact mem_filter.mp hz
  have hJpos : 0 < #(PLANT_J Q Q' b' i) := by
    have a1 : 1 ≤ lo i := by
      unfold lo
      exact Nat.one_le_pow _ _ (by norm_num)
    omega
  refine ⟨Bad, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hJpos
    calc 8 * #Bad * #(PLANT_J Q Q' b' i) = 8 * (#Bad * #(PLANT_J Q Q' b' i)) := by ring
      _ ≤ 8 * ((#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 * #(PLANT_Ω Q Q' b' i Ka)) :=
          Nat.mul_le_mul_left _ hcount
      _ = 8 * (#(oldU Q O Xs) + 14 * Fintype.card ↥Ka + 1) ^ 10 * #(PLANT_Ω Q Q' b' i Ka) := by
          ring
      _ ≤ #(PLANT_J Q Q' b' i) * #(PLANT_Ω Q Q' b' i Ka) := Nat.mul_le_mul_right _ hD
      _ = #(PLANT_Ω Q Q' b' i Ka) * #(PLANT_J Q Q' b' i) := by ring
  · intro z hz hzB
    have hcodes : B5 ((oldU Q O Xs : Set ℕ) ∪ Set.range (val z)) := by
      refine B5_of_codes (oldU Q O Xs) hB (val z) fun p p' hne heq => hzB ?_
      rw [hBadDef]
      exact mem_filter.mpr ⟨hz, p, p', hne, heq⟩
    refine hcodes.mono fun x hx => ?_
    rcases mem_union.mp (mem_coe.mp hx) with hx | hx
    · exact Or.inl (mem_coe.mpr (mem_union_left _ hx))
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hg with hg | hg
      · exact Or.inl (mem_coe.mpr (mem_union_right _ (mem_image_of_mem (Q * ·) hg)))
      · unfold PLANT_P at hg
        obtain ⟨p, -, rfl⟩ := mem_image.mp hg
        exact Or.inr ⟨p, rfl⟩

end Erdos881No

end

/-! ## Core_PLANT_p3core -/

/-!
# PLANT part 3, core
Labels `(γ, j)`, `j < 14`, with values `v`; the last value of a group is fixed by the others.
A code has 18 slots for `O`, 15 for `Xs`, 16 for planted labels.
-/

section
open Finset

namespace Erdos881No

/-- The value of a slot. -/
def p3ow {α : Type*} (v : α → ℕ) (x : Option α) : ℕ := x.elim 0 v

lemma p3ow_none {α : Type*} (v : α → ℕ) : p3ow v none = 0 := rfl

lemma p3ow_some {α : Type*} (v : α → ℕ) (a : α) : p3ow v (some a) = v a := rfl

lemma p3ow_sum {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℕ) (x : Option α) :
    p3ow v x = ∑ l, (if x = some l then 1 else 0) * v l := by
  rcases x with _ | a
  · simp [p3ow]
  · simp [p3ow]

lemma p3_cnt {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (v : α → ℕ)
    (c : Fin k → Option α) : ∑ i, p3ow v (c i) = ∑ l, #{i | c i = some l} * v l := by
  rw [sum_congr rfl fun i _ => p3ow_sum v (c i), sum_comm]
  simp only [card_filter, sum_mul]

/-- Pack the slots in use into `k` slots. -/
theorem p3_pad {α : Type*} {m k : ℕ} (p : Fin m → Option α)
    (hk : ∀ I : Finset (Fin m), (∀ i ∈ I, p i ≠ none) → #I ≤ k) :
    ∃ c : Fin k → Option α, ∀ w : Option α → ℕ, w none = 0 →
      ∑ i, w (c i) = ∑ i, w (p i) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin m), ∀ i, i ∈ I ↔ p i ≠ none :=
    ⟨univ.filter fun i => p i ≠ none, fun i => by
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  have hcard := hk I fun i hi => (hI i).mp hi
  obtain ⟨c, hc⟩ := bel_exists_fin k (I.val.map p + Multiset.replicate (k - #I) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, card_val]; omega)
  refine ⟨c, fun w hw => ?_⟩
  have h1 : ∑ i, w (c i) = (((univ : Finset (Fin k)).val.map c).map w).sum := by
    rw [Multiset.map_map]
    rfl
  rw [h1, hc, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, hw,
    Multiset.sum_replicate, smul_zero, add_zero, Multiset.map_map]
  have h2 : ∑ i ∈ I, w (p i) = ∑ i, w (p i) :=
    sum_subset (subset_univ I) fun i _ hi => by
      have : p i = none := by
        by_contra h
        exact hi ((hI i).mpr h)
      rw [this, hw]
  exact h2

/-- An 18-sum that uses a planted value gives a code with multiplicities that are not constant on
some group. -/
theorem p3_code {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {Q n b : ℕ} {O Xs : Finset ℕ}
    (hb0 : 0 < b) (hbQ : b < Q) (hnb : n ≡ b [MOD Q]) (hcls : ∀ x ∈ O, x ≡ b [MOD Q] → x = b)
    (hno : ¬ IsSum 18 ((oldU Q O Xs : Set ℕ) \ {b}) n) (κ : Γ → ℕ)
    (hR4 : ∀ γ, ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU Q O Xs : Set ℕ) \ {b}) →
      ∑ j, f j + Q * κ γ ≠ n)
    (v : Γ × Fin 14 → ℕ) (hdiv : ∀ l, Q ∣ v l) (hgrp : ∀ γ, ∑ j, v (γ, j) = Q * κ γ)
    (f : Fin 18 → ℕ) (hfb : ∀ i, f i ≠ b)
    (hf : ∀ i, f i ∈ oldU Q O Xs ∨ ∃ l, f i = v l) (hsum : ∑ i, f i = n) :
    ∃ (c1 : Fin 18 → Option O) (c2 : Fin 15 → Option Xs) (c3 : Fin 16 → Option (Γ × Fin 14)),
      (∃ γ, ∃ j : Fin 13,
        #{i | c3 i = some (γ, j.castSucc)} ≠ #{i | c3 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) +
        ∑ i, p3ow v (c3 i) = n := by
  classical
  have hcl : ∀ i, ∃ (t1 : Option O) (t2 : Option Xs) (t3 : Option (Γ × Fin 14)),
      f i = p3ow (fun o : O => (o : ℕ)) t1 + Q * p3ow (fun x : Xs => (x : ℕ)) t2 + p3ow v t3 ∧
      ((t1 ≠ none ∧ t2 = none ∧ t3 = none) ∨ (t1 = none ∧ t2 ≠ none ∧ t3 = none) ∨
        (t1 = none ∧ t2 = none ∧ t3 ≠ none)) ∧ (t3 = none → f i ∈ oldU Q O Xs) := by
    intro i
    rcases hf i with h | ⟨l, hl⟩
    · have h' : f i ∈ O ∪ Xs.image (Q * ·) := h
      rcases mem_union.mp h' with h1 | h1
      · refine ⟨some ⟨f i, h1⟩, none, none, ?_, Or.inl ⟨Option.some_ne_none _, rfl, rfl⟩,
          fun _ => h⟩
        rw [p3ow_some, p3ow_none, p3ow_none, mul_zero, add_zero, add_zero]
      · obtain ⟨x, hx, hxe⟩ := mem_image.mp h1
        refine ⟨none, some ⟨x, hx⟩, none, ?_, Or.inr (Or.inl ⟨rfl, Option.some_ne_none _, rfl⟩),
          fun _ => h⟩
        rw [p3ow_some, p3ow_none, p3ow_none, zero_add, add_zero]
        exact hxe.symm
    · refine ⟨none, none, some l, ?_, Or.inr (Or.inr ⟨rfl, rfl, Option.some_ne_none _⟩),
        fun h0 => absurd h0 (Option.some_ne_none _)⟩
      rw [p3ow_some, p3ow_none, p3ow_none, mul_zero, zero_add, zero_add]
      exact hl
  choose p1 p2 p3 hval hex hold using hcl
  -- the three kinds of slots
  obtain ⟨I1, hI1⟩ : ∃ I : Finset (Fin 18), ∀ i, i ∈ I ↔ p1 i ≠ none :=
    ⟨univ.filter fun i => p1 i ≠ none, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  obtain ⟨I2, hI2⟩ : ∃ I : Finset (Fin 18), ∀ i, i ∈ I ↔ p2 i ≠ none :=
    ⟨univ.filter fun i => p2 i ≠ none, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  obtain ⟨I3, hI3⟩ : ∃ I : Finset (Fin 18), ∀ i, i ∈ I ↔ p3 i ≠ none :=
    ⟨univ.filter fun i => p3 i ≠ none, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  have hd12 : Disjoint I1 I2 := disjoint_left.mpr fun i h1 h2 => by
    have a := (hI1 i).mp h1
    have c := (hI2 i).mp h2
    rcases hex i with h | h | h
    · exact c h.2.1
    · exact a h.1
    · exact a h.1
  have hd3 : Disjoint (I1 ∪ I2) I3 := disjoint_left.mpr fun i h1 h2 => by
    have c := (hI3 i).mp h2
    rcases mem_union.mp h1 with h1 | h1
    · have a := (hI1 i).mp h1
      rcases hex i with h | h | h
      · exact c h.2.2
      · exact c h.2.2
      · exact a h.1
    · have a := (hI2 i).mp h1
      rcases hex i with h | h | h
      · exact c h.2.2
      · exact c h.2.2
      · exact a h.2.1
  have hcov : (I1 ∪ I2) ∪ I3 = univ := by
    ext i
    refine ⟨fun _ => mem_univ i, fun _ => ?_⟩
    rcases hex i with h | h | h
    · exact mem_union_left _ (mem_union_left _ ((hI1 i).mpr h.1))
    · exact mem_union_left _ (mem_union_right _ ((hI2 i).mpr h.2.1))
    · exact mem_union_right _ ((hI3 i).mpr h.2.2)
  have hn : #I1 + #I2 + #I3 = 18 := by
    rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd3, hcov, card_univ,
      Fintype.card_fin]
  -- at least one planted slot
  have hn3 : 1 ≤ #I3 := by
    by_contra hlt
    have h0 : I3 = ∅ := card_eq_zero.mp (by omega)
    refine hno ⟨f, fun i => ⟨mem_coe.mpr (hold i ?_), fun h => hfb i (Set.mem_singleton_iff.mp h)⟩,
      hsum⟩
    by_contra h
    have := (hI3 i).mpr h
    rw [h0] at this
    exact absurd this (notMem_empty i)
  -- at least two slots in `O`
  have hS : n = ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) +
      (Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (p2 i) + ∑ i, p3ow v (p3 i)) := by
    rw [← hsum, sum_congr rfl fun i _ => hval i, sum_add_distrib, sum_add_distrib, ← mul_sum,
      add_assoc]
  have hdv : ∀ x : Option (Γ × Fin 14), Q ∣ p3ow v x := by
    intro x
    rcases x with _ | l
    · exact dvd_zero Q
    · exact hdiv l
  have hmod : ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) ≡ b [MOD Q] := by
    obtain ⟨M, hM⟩ : Q ∣ Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (p2 i) + ∑ i, p3ow v (p3 i) :=
      dvd_add (Dvd.intro _ rfl) (dvd_sum fun i _ => hdv (p3 i))
    rw [hM] at hS
    have h0 : n % Q = (∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i)) % Q := by
      rw [hS]
      exact Nat.add_mul_mod_self_left _ _ _
    exact Nat.ModEq.trans (show _ ≡ n [MOD Q] from h0.symm) hnb
  have hn1 : 2 ≤ #I1 := by
    by_contra hlt
    rcases Nat.eq_zero_or_pos #I1 with h0 | hpos
    · have h1 : I1 = ∅ := card_eq_zero.mp h0
      have h2 : ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) = 0 := sum_eq_zero fun i _ => by
        have : p1 i = none := by
          by_contra h
          have := (hI1 i).mpr h
          rw [h1] at this
          exact absurd this (notMem_empty i)
        rw [this, p3ow_none]
      rw [h2, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hbQ] at hmod
      omega
    · obtain ⟨i0, hi0⟩ := card_eq_one.mp (show #I1 = 1 by omega)
      have h2 : ∑ i, p3ow (fun o : O => (o : ℕ)) (p1 i) =
          p3ow (fun o : O => (o : ℕ)) (p1 i0) :=
        sum_eq_single i0 (fun i _ hi => by
          have : p1 i = none := by
            by_contra h
            have := (hI1 i).mpr h
            rw [hi0, mem_singleton] at this
            exact hi this
          rw [this, p3ow_none]) fun h => absurd (mem_univ i0) h
      have h3 : p1 i0 ≠ none := (hI1 i0).mp (by rw [hi0]; exact mem_singleton_self i0)
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp h3
      rw [h2, ho, p3ow_some] at hmod
      have h4 : (o : ℕ) = b := hcls o o.2 hmod
      refine hfb i0 ?_
      rcases hex i0 with h | h | h
      · rw [hval i0, ho, h.2.1, h.2.2, p3ow_some, p3ow_none, p3ow_none, mul_zero, add_zero,
          add_zero]
        exact h4
      · exact absurd h.1 h3
      · exact absurd h.1 h3
  have hsub1 : ∀ I : Finset (Fin 18), (∀ i ∈ I, p1 i ≠ none) → #I ≤ 18 := fun I _ => by
    have := card_le_univ I
    rwa [Fintype.card_fin] at this
  have hsub2 : ∀ I : Finset (Fin 18), (∀ i ∈ I, p2 i ≠ none) → #I ≤ 15 := fun I hI => by
    have := card_le_card (show I ⊆ I2 from fun i hi => (hI2 i).mpr (hI i hi))
    omega
  have hsub3 : ∀ I : Finset (Fin 18), (∀ i ∈ I, p3 i ≠ none) → #I ≤ 16 := fun I hI => by
    have := card_le_card (show I ⊆ I3 from fun i hi => (hI3 i).mpr (hI i hi))
    omega
  obtain ⟨c1, hc1⟩ := p3_pad p1 hsub1
  obtain ⟨c2, hc2⟩ := p3_pad p2 hsub2
  obtain ⟨c3, hc3⟩ := p3_pad p3 hsub3
  refine ⟨c1, c2, c3, ?_, ?_⟩
  · by_contra hcon
    -- multiplicities
    obtain ⟨M, hM⟩ : ∃ M : Γ × Fin 14 → ℕ, ∀ l, M l = #{i | c3 i = some l} :=
      ⟨_, fun _ => rfl⟩
    have hMconst : ∀ γ (j : Fin 14), M (γ, j) = M (γ, Fin.last 13) := fun γ j =>
      Fin.lastCases (motive := fun j => M (γ, j) = M (γ, Fin.last 13)) rfl (fun j => by
        by_contra hj
        rw [hM, hM] at hj
        exact hcon ⟨γ, j, hj⟩) j
    have hMsum : ∀ w : Γ × Fin 14 → ℕ, ∑ i, p3ow w (p3 i) = ∑ l, M l * w l := fun w => by
      rw [← hc3 (p3ow w) (p3ow_none w), p3_cnt w c3]
      exact sum_congr rfl fun l _ => by rw [hM]
    have hgen : ∀ w : Γ × Fin 14 → ℕ, ∑ i, p3ow w (p3 i) =
        ∑ γ, M (γ, Fin.last 13) * ∑ j, w (γ, j) := fun w => by
      rw [hMsum w, Fintype.sum_prod_type]
      refine sum_congr rfl fun γ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hMconst γ j]
    have hcount : #I3 = 14 * ∑ γ, M (γ, Fin.last 13) := by
      have h1 : ∑ i, p3ow (fun _ : Γ × Fin 14 => 1) (p3 i) = #I3 := by
        have h2 : ∑ i ∈ I3, p3ow (fun _ : Γ × Fin 14 => 1) (p3 i) =
            ∑ i, p3ow (fun _ : Γ × Fin 14 => 1) (p3 i) :=
          sum_subset (subset_univ I3) fun i _ hi => by
            have : p3 i = none := by
              by_contra h
              exact hi ((hI3 i).mpr h)
            rw [this, p3ow_none]
        rw [← h2, card_eq_sum_ones]
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp ((hI3 i).mp hi)
        rw [hl, p3ow_some]
      rw [← h1, hgen, mul_sum]
      refine sum_congr rfl fun γ _ => ?_
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.mul_comm]
    have hone : ∑ γ, M (γ, Fin.last 13) = 1 := by omega
    have hI3card : #I3 = 14 := by omega
    obtain ⟨γ0, hγ0⟩ : ∃ γ0, M (γ0, Fin.last 13) ≠ 0 := by
      by_contra h
      have h1 : ∀ γ, M (γ, Fin.last 13) = 0 := fun γ => by
        by_contra hγ
        exact h ⟨γ, hγ⟩
      rw [sum_eq_zero fun γ _ => h1 γ] at hone
      omega
    have hsplit : M (γ0, Fin.last 13) + ∑ γ ∈ univ.erase γ0, M (γ, Fin.last 13) =
        ∑ γ, M (γ, Fin.last 13) :=
      add_sum_erase univ (fun γ => M (γ, Fin.last 13)) (mem_univ γ0)
    have hγ1 : M (γ0, Fin.last 13) = 1 := by
      omega
    have hrest : ∀ γ, γ ≠ γ0 → M (γ, Fin.last 13) = 0 := by
      have h0 : ∑ γ ∈ univ.erase γ0, M (γ, Fin.last 13) = 0 := by
        omega
      intro γ hγ
      exact sum_eq_zero_iff.mp h0 γ (mem_erase.mpr ⟨hγ, mem_univ γ⟩)
    have hpl : ∑ i, p3ow v (p3 i) = Q * κ γ0 := by
      rw [hgen v, sum_eq_single γ0 (fun γ _ hγ => by rw [hrest γ hγ, zero_mul])
        fun h => absurd (mem_univ γ0) h, hγ1, one_mul, hgrp]
    -- the other four terms
    have hI4 : #(I1 ∪ I2) = 4 := by
      rw [card_union_of_disjoint hd12]
      omega
    have hfsum : ∑ i ∈ I1 ∪ I2, f i + Q * κ γ0 = n := by
      have h1 : ∑ i ∈ I3, f i = Q * κ γ0 := by
        have h2 : ∑ i ∈ I3, p3ow v (p3 i) = ∑ i, p3ow v (p3 i) :=
          sum_subset (subset_univ I3) fun i _ hi => by
            have : p3 i = none := by
              by_contra h
              exact hi ((hI3 i).mpr h)
            rw [this, p3ow_none]
        rw [← hpl, ← h2]
        refine sum_congr rfl fun i hi => ?_
        have h3 := (hI3 i).mp hi
        rcases hex i with h | h | h
        · exact absurd h.2.2 h3
        · exact absurd h.2.2 h3
        · rw [hval i, h.1, h.2.1, p3ow_none, p3ow_none, mul_zero, zero_add, zero_add]
      rw [← h1, ← sum_union hd3, hcov, hsum]
    obtain ⟨a, ha⟩ := bel_exists_fin 4 ((I1 ∪ I2).val.map f) (by
      rw [Multiset.card_map, card_val, hI4])
    refine hR4 γ0 a (fun j => ?_) ?_
    · have h1 : a j ∈ (univ : Finset (Fin 4)).val.map a :=
        Multiset.mem_map_of_mem a (mem_univ j)
      rw [ha] at h1
      obtain ⟨i, hi, hia⟩ := Multiset.mem_map.mp h1
      have hi' : i ∈ I1 ∪ I2 := hi
      rw [← hia]
      refine ⟨mem_coe.mpr (hold i ?_), fun h => hfb i (Set.mem_singleton_iff.mp h)⟩
      by_contra h3
      exact disjoint_left.mp hd3 hi' ((hI3 i).mpr h3)
    · have h1 : ∑ j, a j = ∑ i ∈ I1 ∪ I2, f i := by
        have h2 : ∑ j, a j = ((univ : Finset (Fin 4)).val.map a).sum := rfl
        rw [h2, ha]
        rfl
      rw [h1]
      exact hfsum
  · rw [hc1 (p3ow fun o : O => (o : ℕ)) (p3ow_none _), hc2 (p3ow fun x : Xs => (x : ℕ)) (p3ow_none _),
      hc3 (p3ow v) (p3ow_none v), add_assoc]
    exact hS.symm

/-- The labelings with a spoiled 18-sum are few. -/
theorem p3_count {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {Q n D : ℕ} (hQ : 0 < Q)
    {O Xs : Finset ℕ} (J : Γ × Fin 13 → Finset ℕ) (hD : ∀ a, D ≤ #(J a)) (κ : Γ → ℕ)
    (val : (Γ × Fin 13 → ℕ) → Γ × Fin 14 → ℕ)
    (hv : ∀ z ∈ Fintype.piFinset J, ∀ γ (j : Fin 13), val z (γ, j.castSucc) = Q * z (γ, j))
    (hlast : ∀ z ∈ Fintype.piFinset J, ∀ γ,
      val z (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * κ γ)
    (Bad : Finset (Γ × Fin 13 → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ (c1 : Fin 18 → Option O) (c2 : Fin 15 → Option Xs) (c3 : Fin 16 → Option (Γ × Fin 14)),
      (∃ γ, ∃ j : Fin 13,
        #{i | c3 i = some (γ, j.castSucc)} ≠ #{i | c3 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) +
        ∑ i, p3ow (val z) (c3 i) = n) :
    #Bad * D ≤ ((#O + 1) ^ 18 * ((#Xs + 1) ^ 15 * (14 * Fintype.card Γ + 1) ^ 16)) *
      #(Fintype.piFinset J) := by
  have hcard : Fintype.card ((Fin 18 → Option O) × (Fin 15 → Option Xs) ×
      (Fin 16 → Option (Γ × Fin 14))) =
      (#O + 1) ^ 18 * ((#Xs + 1) ^ 15 * (14 * Fintype.card Γ + 1) ^ 16) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_coe]
    rw [Nat.mul_comm (Fintype.card Γ) 14]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : (Fin 18 → Option O) × (Fin 15 → Option Xs) × (Fin 16 → Option (Γ × Fin 14))) z =>
      (∃ γ, ∃ j : Fin 13,
        #{i | c.2.2 i = some (γ, j.castSucc)} ≠ #{i | c.2.2 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c.1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c.2.1 i) +
        ∑ i, p3ow (val z) (c.2.2 i) = n) (fun z hz => ?_) _ D ?_
  · obtain ⟨h1, c1, c2, c3, h2⟩ := hBad z hz
    exact ⟨h1, (c1, c2, c3), h2⟩
  rintro ⟨c1, c2, c3⟩ S hS
  simp only at hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0]; simp
  obtain ⟨γ, j, hj⟩ := (hS z₀ hz₀).2.1
  obtain ⟨m, hm⟩ : ∃ m : Γ × Fin 14 → ℕ, ∀ l, m l = #{i | c3 i = some l} := ⟨_, fun _ => rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℕ, s1 = ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℕ, s2 = Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) := ⟨_, rfl⟩
  refine (Nat.mul_le_mul ?_ (hD (γ, j))).trans (card_linear_mul_le J
    (fun a => (Q : ℤ) * ((m (a.1, a.2.castSucc) : ℤ) - (m (a.1, Fin.last 13) : ℤ)))
    (a := (γ, j)) ?_
    ((n : ℤ) - s1 - s2 - ∑ g, (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * (κ g : ℤ))))
  · refine card_le_card fun z hz => ?_
    obtain ⟨hzJ, -, hz2⟩ := hS z hz
    refine mem_filter.mpr ⟨hzJ, ?_⟩
    rw [← hs1, ← hs2, p3_cnt (val z) c3] at hz2
    have e : (s1 : ℤ) + s2 + ∑ l, (m l : ℤ) * (val z l : ℤ) = n := by
      rw [← hz2, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
      congr 1
      exact sum_congr rfl fun l _ => by rw [hm, Nat.cast_mul]
    have e2 : ∑ l, (m l : ℤ) * (val z l : ℤ) =
        ∑ a : Γ × Fin 13, (Q : ℤ) * ((m (a.1, a.2.castSucc) : ℤ) -
          (m (a.1, Fin.last 13) : ℤ)) * (z a : ℤ) +
        ∑ g, (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * (κ g : ℤ)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      have h1 : (val z (g, Fin.last 13) : ℤ) = (Q : ℤ) * κ g - Q * ∑ j, (z (g, j) : ℤ) := by
        have h' : ((val z (g, Fin.last 13) + Q * ∑ j, z (g, j) : ℕ) : ℤ) = ((Q * κ g : ℕ) : ℤ) := by
          rw [hlast z hzJ g]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_mul] at h'
        linarith
      have h2 : ∑ j : Fin 13, (m (g, j.castSucc) : ℤ) * (val z (g, j.castSucc) : ℤ) =
          ∑ j : Fin 13, (Q : ℤ) * (m (g, j.castSucc) : ℤ) * (z (g, j) : ℤ) :=
        sum_congr rfl fun j _ => by
          rw [hv z hzJ g j, Nat.cast_mul]
          ring
      have h3 : ∑ j : Fin 13, (Q : ℤ) * ((m (g, j.castSucc) : ℤ) - (m (g, Fin.last 13) : ℤ)) *
            (z (g, j) : ℤ) =
          ∑ j : Fin 13, (Q : ℤ) * (m (g, j.castSucc) : ℤ) * (z (g, j) : ℤ) -
            (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * ∑ j, (z (g, j) : ℤ)) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      dsimp only
      rw [Fin.sum_univ_castSucc, h1, h2, h3]
      ring
    have e3 : ∑ a : Γ × Fin 13, (Q : ℤ) * ((m (a.1, a.2.castSucc) : ℤ) -
          (m (a.1, Fin.last 13) : ℤ)) * (z a : ℤ) =
        (n : ℤ) - s1 - s2 - ∑ g, (m (g, Fin.last 13) : ℤ) * ((Q : ℤ) * (κ g : ℤ)) := by
      linarith
    exact e3
  · refine mul_ne_zero (by exact_mod_cast hQ.ne') (sub_ne_zero.mpr ?_)
    rw [hm, hm]
    exact_mod_cast hj

/-- Numbers of part 3. -/
lemma p3_num {A o x g D : ℕ} (hA : 2 ^ 256 * ((1 + o) ^ 18 * (1 + g) ^ 16) ≤ A)
    (hx : x ≤ 3200 * A ^ 6) (hD : A ^ 94 ≤ 4 * D) :
    16 * ((o + 1) ^ 18 * ((x + 1) ^ 15 * (14 * g + 1) ^ 16)) ≤ D := by
  have hp : 1 ≤ (1 + o) ^ 18 * (1 + g) ^ 16 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hA256 : 2 ^ 256 ≤ A := le_trans (Nat.le_mul_of_pos_right _ hp) hA
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA256
  have h6 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have h1 : x + 1 ≤ 4096 * A ^ 6 := by omega
  have h2 : 14 * g + 1 ≤ 16 * (1 + g) := by omega
  have h3 : 64 * ((o + 1) ^ 18 * ((x + 1) ^ 15 * (14 * g + 1) ^ 16)) ≤ A ^ 94 := by
    calc 64 * ((o + 1) ^ 18 * ((x + 1) ^ 15 * (14 * g + 1) ^ 16))
        ≤ 64 * ((o + 1) ^ 18 * ((4096 * A ^ 6) ^ 15 * (16 * (1 + g)) ^ 16)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul (Nat.pow_le_pow_left h1 15) (Nat.pow_le_pow_left h2 16)))
      _ = 2 ^ 250 * ((1 + o) ^ 18 * (1 + g) ^ 16) * A ^ 90 := by
          rw [Nat.add_comm o 1, mul_pow, mul_pow, ← pow_mul]
          generalize (1 + o) ^ 18 = X
          generalize (1 + g) ^ 16 = Y
          ring
      _ ≤ A ^ 94 := by
          refine bel_pow_le hA1 (le_trans (Nat.mul_le_mul_right _ ?_) hA) (by norm_num)
          exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

end Erdos881No

end

/-! ## Core_PLANT_p3 -/

/-! # PLANT part 3: the 18-sum event -/

section
open Finset

namespace Erdos881No

lemma p3_lab_cast (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (γ : ↥Ka) (j : Fin 13) :
    PLANT_lab Ka z (γ, j.castSucc) = z (γ, j) := by
  first
    | exact dif_pos (show ((j.castSucc : Fin 14) : ℕ) < 13 from j.2)
    | simp [PLANT_lab]

lemma p3_lab_last (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (γ : ↥Ka) :
    PLANT_lab Ka z (γ, Fin.last 13) = (γ : ℕ) - ∑ j, z (γ, j) := by
  first
    | exact dif_neg (show ¬ ((Fin.last 13 : Fin 14) : ℕ) < 13 from Nat.lt_irrefl 13)
    | simp [PLANT_lab]

lemma p3_lo (i : ℕ) : lo i = (2 ^ i) ^ 94 := by
  rw [lo, ← pow_mul, show 47 * i = i * 47 from Nat.mul_comm _ _,
    show i * 94 = 2 * (i * 47) by ring, pow_mul 2 2]
  norm_num

lemma p3_K (i : ℕ) : 64 ^ i = (2 ^ i) ^ 6 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem PLANT_p3 : PLANT_P3Stmt := by
  intro Q Q' b b' n i O Xs Ka hQ hC hbO hb0 hbQ hnb hcls hXs hno hKa hJ
  classical
  obtain ⟨J, hJdef⟩ : ∃ J : ↥Ka × Fin 13 → Finset ℕ, J = fun _ => PLANT_J Q Q' b' i := ⟨_, rfl⟩
  have hΩ : PLANT_Ω Q Q' b' i Ka = Fintype.piFinset J := by
    rw [hJdef, PLANT_Ω]
  have hlo0 : 0 < lo i := by
    rw [lo]
    positivity
  have hD0 : 0 < #(PLANT_J Q Q' b' i) := by omega
  have hD : ∀ a, #(PLANT_J Q Q' b' i) ≤ #(J a) := fun a => by rw [hJdef]
  have hzle : ∀ z ∈ Fintype.piFinset J, ∀ a, z a ≤ 4 * lo i + lo i / 2 := by
    intro z hz a
    have h1 := Fintype.mem_piFinset.mp hz a
    rw [hJdef] at h1
    have h2 : z a ∈ PLANT_J Q Q' b' i := h1
    rw [PLANT_J] at h2
    exact (mem_Ioc.mp (mem_filter.mp h2).1).2
  have hsumle : ∀ z ∈ Fintype.piFinset J, ∀ γ : ↥Ka, ∑ j, z (γ, j) ≤ (γ : ℕ) := by
    intro z hz γ
    have h1 : ∑ j : Fin 13, z (γ, j) ≤ ∑ _j : Fin 13, (4 * lo i + lo i / 2) :=
      sum_le_sum fun j _ => hzle z hz (γ, j)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 := (hKa γ γ.2).1
    omega
  obtain ⟨val, hval⟩ : ∃ val : (↥Ka × Fin 13 → ℕ) → ↥Ka × Fin 14 → ℕ,
      ∀ z l, val z l = Q * PLANT_lab Ka z l := ⟨_, fun _ _ => rfl⟩
  have hv : ∀ z ∈ Fintype.piFinset J, ∀ (γ : ↥Ka) (j : Fin 13),
      val z (γ, j.castSucc) = Q * z (γ, j) := fun z _ γ j => by
    rw [hval, p3_lab_cast]
  have hlast : ∀ z ∈ Fintype.piFinset J, ∀ γ : ↥Ka,
      val z (γ, Fin.last 13) + Q * ∑ j, z (γ, j) = Q * (γ : ℕ) := fun z hz γ => by
    rw [hval, p3_lab_last, ← Nat.mul_add, Nat.sub_add_cancel (hsumle z hz γ)]
  have hgrp : ∀ z ∈ Fintype.piFinset J, ∀ γ : ↥Ka, ∑ j, val z (γ, j) = Q * (γ : ℕ) := by
    intro z hz γ
    rw [Fin.sum_univ_castSucc, ← hlast z hz γ, mul_sum, Nat.add_comm]
    congr 1
    exact sum_congr rfl fun j _ => hv z hz γ j
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (↥Ka × Fin 13 → ℕ), ∀ z, z ∈ Bad ↔
      z ∈ Fintype.piFinset J ∧
      ∃ (c1 : Fin 18 → Option O) (c2 : Fin 15 → Option Xs) (c3 : Fin 16 → Option (↥Ka × Fin 14)),
      (∃ γ, ∃ j : Fin 13,
        #{i | c3 i = some (γ, j.castSucc)} ≠ #{i | c3 i = some (γ, Fin.last 13)}) ∧
      ∑ i, p3ow (fun o : O => (o : ℕ)) (c1 i) + Q * ∑ i, p3ow (fun x : Xs => (x : ℕ)) (c2 i) +
        ∑ i, p3ow (val z) (c3 i) = n :=
    ⟨(Fintype.piFinset J).filter _, fun z => mem_filter⟩
  refine ⟨Bad, ?_, ?_⟩
  · have h := p3_count (Q := Q) (n := n) (O := O) (Xs := Xs) hQ J hD (fun γ : ↥Ka => (γ : ℕ)) val
      hv hlast Bad fun z hz => (hBad z).mp hz
    rw [Fintype.card_coe, ← hΩ] at h
    refine bel_scale hD0 h (le_trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 16)) ?_)
    refine p3_num (A := 2 ^ i) hC ?_ ?_
    · rw [← p3_K]
      exact hXs
    · rw [← p3_lo]
      exact hJ
  · intro z hzΩ hzB hsum
    rw [hΩ] at hzΩ
    obtain ⟨f, hf, hfs⟩ := hsum
    refine hzB ((hBad z).mpr ⟨hzΩ, ?_⟩)
    refine p3_code hb0 hbQ hnb hcls hno (fun γ : ↥Ka => (γ : ℕ))
      (fun γ g hg => (hKa γ γ.2).2.2 g hg) (val z) (fun l => ?_) (hgrp z hzΩ) f
      (fun k h => (hf k).2 (Set.mem_singleton_iff.mpr h)) (fun k => ?_) hfs
    · rw [hval]
      exact Dvd.intro _ rfl
    · have h1 : f k ∈ O ∪ (Xs ∪ PLANT_P Ka z).image (Q * ·) := mem_coe.mp (hf k).1
      rcases mem_union.mp h1 with h2 | h2
      · exact Or.inl (mem_union_left _ h2)
      · obtain ⟨x, hx, hxe⟩ := mem_image.mp h2
        rcases mem_union.mp hx with h3 | h3
        · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨x, h3, hxe⟩))
        · rw [PLANT_P] at h3
          obtain ⟨l, -, hl⟩ := mem_image.mp h3
          refine Or.inr ⟨l, ?_⟩
          rw [hval, hl]
          exact hxe.symm

end Erdos881No

end

/-! ## Core_PLANT -/

/-!
# PLANT: part 1 and the assembly

`PLANT_p1`: `PLANT_J` holds at least `lo / 4` values, and label 13 of every group is allowed
outside a bad set of at most `#Ω / 8` (L3 per group). `PLANT_of_parts` picks a labeling outside
the three bad sets of parts 1, 2, 3 and plants `P = PLANT_P Ka z`.
-/

section
open Finset

namespace Erdos881No

lemma PLANT_mem_J {Q Q' b' i z : ℕ} :
    z ∈ PLANT_J Q Q' b' i ↔ (4 * lo i < z ∧ z ≤ 4 * lo i + lo i / 2) ∧ Al Q Q' b' z := by
  unfold PLANT_J Al
  rw [mem_filter, mem_Ioc]

lemma PLANT_mem_Ω {Q Q' b' i : ℕ} {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ} :
    z ∈ PLANT_Ω Q Q' b' i Ka ↔ ∀ p, z p ∈ PLANT_J Q Q' b' i := by
  unfold PLANT_Ω
  exact Fintype.mem_piFinset

lemma PLANT_mem_P {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ} {x : ℕ} :
    x ∈ PLANT_P Ka z ↔ ∃ q, PLANT_lab Ka z q = x := by
  unfold PLANT_P
  simp

lemma PLANT_sum_bounds {Q Q' b' i : ℕ} {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ}
    (hz : z ∈ PLANT_Ω Q Q' b' i Ka) (κ : ↥Ka) :
    52 * lo i < ∑ j, z (κ, j) ∧ 2 * ∑ j, z (κ, j) ≤ 117 * lo i := by
  have h : ∀ j, 4 * lo i < z (κ, j) ∧ z (κ, j) ≤ 4 * lo i + lo i / 2 := fun j =>
    (PLANT_mem_J.mp (PLANT_mem_Ω.mp hz (κ, j))).1
  have h1 : ∑ _j : Fin 13, 4 * lo i < ∑ j, z (κ, j) :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ => (h j).1
  have h2 : ∑ j, z (κ, j) ≤ ∑ _j : Fin 13, (4 * lo i + lo i / 2) :=
    sum_le_sum fun j _ => (h j).2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  constructor <;> omega

lemma PLANT_lab_cast (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) (j : Fin 13) :
    PLANT_lab Ka z (κ, j.castSucc) = z (κ, j) := by
  unfold PLANT_lab
  first
  | exact dif_pos j.isLt
  | simp

lemma PLANT_lab_last (Ka : Finset ℕ) (z : ↥Ka × Fin 13 → ℕ) (κ : ↥Ka) :
    PLANT_lab Ka z (κ, Fin.last 13) = (κ : ℕ) - ∑ j, z (κ, j) := by
  unfold PLANT_lab
  first
  | exact dif_neg (by simp)
  | simp

lemma PLANT_lab_range {Q Q' b' i : ℕ} {Ka : Finset ℕ} {z : ↥Ka × Fin 13 → ℕ}
    (hz : z ∈ PLANT_Ω Q Q' b' i Ka)
    (hκ : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) (hlo : 0 < lo i)
    (q : ↥Ka × Fin 14) :
    4 * lo i < PLANT_lab Ka z q ∧ PLANT_lab Ka z q ≤ 13 * lo i := by
  unfold PLANT_lab
  split_ifs with h
  · have h1 := (PLANT_mem_J.mp (PLANT_mem_Ω.mp hz (q.1, ⟨q.2, h⟩))).1
    omega
  · have h1 := PLANT_sum_bounds hz q.1
    have h2 := hκ q.1.1 q.1.2
    omega

/-! ## Residue classes in an interval (copies of `bel_class_card`, `bel_al_card`) -/

lemma PLANT_dvd {Q Q' x y : ℕ} (hcop : Nat.Coprime Q Q') (h : Q * x ≡ Q * y [MOD Q']) :
    (Q' : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  have h1 : x ≡ y [MOD Q'] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
  exact Nat.modEq_iff_dvd.mp h1.symm

lemma PLANT_class_card (a b q' : ℕ) (hq : 0 < q') (t₀ : ℕ) :
    #((Ioc a b).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ (b - a) / q' + 1 := by
  refine (card_le_card_of_injOn (t := range ((b - a) / q' + 1))
    (fun t => (t - (a + 1)) / q') ?_ ?_).trans_eq (card_range _)
  · intro t ht
    obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    refine mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)))
    omega
  · intro t ht t' ht' heq
    obtain ⟨h1, h4⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h1', h4'⟩ := mem_filter.mp (mem_coe.mp ht')
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    obtain ⟨h2', h3'⟩ := mem_Ioc.mp h1'
    have heq' : (t - (a + 1)) / q' = (t' - (a + 1)) / q' := heq
    have e1 := Nat.div_add_mod (t - (a + 1)) q'
    have e2 := Nat.div_add_mod (t' - (a + 1)) q'
    have m1 := Nat.mod_lt (t - (a + 1)) hq
    have m2 := Nat.mod_lt (t' - (a + 1)) hq
    rw [heq'] at e1
    generalize q' * ((t' - (a + 1)) / q') = w at e1 e2
    generalize (t - (a + 1)) % q' = r1 at e1 m1
    generalize (t' - (a + 1)) % q' = r2 at e2 m2
    obtain ⟨k, hk⟩ : (q' : ℤ) ∣ (t : ℤ) - (t' : ℤ) := by
      have h := dvd_sub h4 h4'
      have e : ((t : ℤ) - (t₀ : ℤ)) - ((t' : ℤ) - (t₀ : ℤ)) = (t : ℤ) - (t' : ℤ) := by ring
      rwa [e] at h
    have hlt1 : (t : ℤ) - (t' : ℤ) < (q' : ℤ) := by omega
    have hlt2 : -(q' : ℤ) < (t : ℤ) - (t' : ℤ) := by omega
    have hq0 : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · exfalso
        have : (q' : ℤ) * k ≤ (q' : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
      · exact h
      · exfalso
        have : (q' : ℤ) * 1 ≤ (q' : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
    rw [hk0, mul_zero] at hk
    have : (t : ℤ) = (t' : ℤ) := by linarith
    exact_mod_cast this

lemma PLANT_al_card {Q Q' b' a b : ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hab : 4 ≤ b - a) (S : Finset ℕ) (hS : ∀ z, z ∈ S ↔ (a < z ∧ z ≤ b) ∧ Al Q Q' b' z) :
    b - a ≤ 2 * #S := by
  have hcompl : #(Ioc a b \ S) ≤ (b - a) / Q' + 1 := by
    rcases (Ioc a b \ S).eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
    · rw [h0]; simp
    · refine (card_le_card fun z hz => ?_).trans (PLANT_class_card a b Q' (by omega) z0)
      have key : ∀ x ∈ Ioc a b \ S, Q * x ≡ b' [MOD Q'] := fun x hx => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
        by_contra hne
        exact h2 ((hS x).mpr ⟨mem_Ioc.mp h1, hne⟩)
      exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1, PLANT_dvd hcop ((key z hz).trans (key z0 hz0).symm)⟩
  have hsub : S ⊆ Ioc a b := fun z hz => mem_Ioc.mpr ((hS z).mp hz).1
  have hc : #(Ioc a b \ S) + #S = b - a := by
    rw [card_sdiff_add_card_eq_card hsub, Nat.card_Ioc]
  have hdiv : (b - a) / Q' ≤ (b - a) / 1024 := Nat.div_le_div_left hQ' (by norm_num)
  omega

/-! ## Part 1 -/

/-- L3 for one group: label 13 of group `κ` is not allowed for few labelings. -/
lemma PLANT_al_count {Q Q' b' i : ℕ} {Ka : Finset ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 0 < Q')
    (hκ : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i) (κ : ↥Ka) :
    #((PLANT_Ω Q Q' b' i Ka).filter fun z => Q * ((κ : ℕ) - ∑ j, z (κ, j)) ≡ b' [MOD Q']) *
      #(PLANT_J Q Q' b' i) ≤ (lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka) := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hc : ∀ t₀ : ℕ, #((PLANT_J Q Q' b' i).filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤
      lo i / 2 / Q' + 1 := fun t₀ => by
    have h := PLANT_class_card (4 * lo i) (4 * lo i + lo i / 2) Q' hQ' t₀
    rw [Nat.add_sub_cancel_left] at h
    refine le_trans (card_le_card fun t ht => ?_) h
    rw [mem_filter] at ht ⊢
    exact ⟨mem_Ioc.mpr (PLANT_mem_J.mp ht.1).1, ht.2⟩
  have hL3 := card_congr_mul_le (fun _ : ↥Ka × Fin 13 => PLANT_J Q Q' b' i)
    (fun p => if p.1 = κ then (1 : ℤ) else 0) (a := (κ, 0)) (Or.inl (by simp)) Q'
    (lo i / 2 / Q' + 1) (((κ : ℕ) : ℤ) - u * (b' : ℤ)) hc
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun z hz => ?_)) hL3
  rw [mem_filter] at hz ⊢
  obtain ⟨hzΩ, hmod⟩ := hz
  refine ⟨hzΩ, ?_⟩
  have hS := PLANT_sum_bounds hzΩ κ
  have hκ1 := (hκ κ.1 κ.2).1
  have hle : ∑ j, z (κ, j) ≤ (κ : ℕ) := by omega
  have hd := Nat.modEq_iff_dvd.mp hmod
  rw [Nat.cast_mul, Nat.cast_sub hle] at hd
  have hα : ∑ p : ↥Ka × Fin 13, (if p.1 = κ then (1 : ℤ) else 0) * (z p : ℤ) =
      ((∑ j, z (κ, j) : ℕ) : ℤ) := by
    rw [Fintype.sum_prod_type, Nat.cast_sum, sum_eq_single κ]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (mem_univ κ) h
  show (Q' : ℤ) ∣ ∑ p : ↥Ka × Fin 13, (if p.1 = κ then (1 : ℤ) else 0) * (z p : ℤ) -
    (((κ : ℕ) : ℤ) - u * (b' : ℤ))
  rw [hα]
  have e : ((∑ j, z (κ, j) : ℕ) : ℤ) - (((κ : ℕ) : ℤ) - u * (b' : ℤ)) =
      u * ((b' : ℤ) - (Q : ℤ) * (((κ : ℕ) : ℤ) - ((∑ j, z (κ, j) : ℕ) : ℤ))) -
        (Q' : ℤ) * (v * (((κ : ℕ) : ℤ) - ((∑ j, z (κ, j) : ℕ) : ℤ))) := by
    linear_combination (((κ : ℕ) : ℤ) - ((∑ j, z (κ, j) : ℕ) : ℤ)) * huv
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)

theorem PLANT_p1 : PLANT_P1Stmt := by
  intro Q Q' b' i Ka hQ hcop hQ' hKa hC1 hκ
  have hC : C1 = 2 ^ 256 := rfl
  rw [hC] at hC1
  have h2i : 0 < 2 ^ i := by positivity
  have hKa2 : #Ka < 2 ^ i :=
    lt_of_lt_of_le (by omega) (le_trans (Nat.le_mul_of_pos_left (1 + #Ka)
      (show 0 < 2 ^ 256 by positivity)) hC1)
  have hi : 256 ≤ i :=
    (Nat.pow_le_pow_iff_right (by norm_num)).1
      (le_trans (Nat.le_mul_of_pos_right (2 ^ 256) (by omega)) hC1)
  have hL : lo i = 2 ^ (94 * i) := by
    unfold lo
    rw [show 94 * i = 2 * (47 * i) by ring, pow_mul (2 : ℕ) 2 (47 * i)]
    first
    | rfl
    | norm_num
  have hLeven : 2 * (lo i / 2) = lo i := by
    rw [hL]
    exact Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hbig : 128 * 2 ^ i ≤ lo i := by
    rw [hL]
    calc 128 * 2 ^ i = 2 ^ (i + 7) := by ring
      _ ≤ 2 ^ (94 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ : lo i ≤ 4 * #(PLANT_J Q Q' b' i) := by
    have h := PLANT_al_card (a := 4 * lo i) (b := 4 * lo i + lo i / 2) hcop hQ' (by omega)
      (PLANT_J Q Q' b' i) fun z => PLANT_mem_J
    omega
  have hJpos : 0 < #(PLANT_J Q Q' b' i) := by omega
  let Bk : ↥Ka → Finset (↥Ka × Fin 13 → ℕ) := fun κ =>
    (PLANT_Ω Q Q' b' i Ka).filter fun z => Q * ((κ : ℕ) - ∑ j, z (κ, j)) ≡ b' [MOD Q']
  refine ⟨hJ, univ.biUnion Bk, ?_, ?_⟩
  · have hcount : #(univ.biUnion Bk) * #(PLANT_J Q Q' b' i) ≤
        #Ka * ((lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka)) :=
      calc #(univ.biUnion Bk) * #(PLANT_J Q Q' b' i)
          ≤ (∑ κ, #(Bk κ)) * #(PLANT_J Q Q' b' i) := Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ κ, #(Bk κ) * #(PLANT_J Q Q' b' i) := sum_mul _ _ _
        _ ≤ ∑ _κ : ↥Ka, (lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka) :=
          sum_le_sum fun κ _ => PLANT_al_count hcop (by omega) hκ κ
        _ = #Ka * ((lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka)) := by
          rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
    have hA1 : lo i / 2 / Q' * Q' ≤ lo i / 2 := Nat.div_mul_le_self _ _
    have hA2 : 64 * #Ka * (lo i / 2 / Q') ≤ Q' * (lo i / 2 / Q') := Nat.mul_le_mul_right _ hKa
    have hcJ : 8 * #Ka * (lo i / 2 / Q' + 1) ≤ #(PLANT_J Q Q' b' i) := by
      first
      | linarith
      | nlinarith
    refine Nat.le_of_mul_le_mul_right (c := #(PLANT_J Q Q' b' i)) ?_ hJpos
    calc 8 * #(univ.biUnion Bk) * #(PLANT_J Q Q' b' i)
        = 8 * (#(univ.biUnion Bk) * #(PLANT_J Q Q' b' i)) := by ring
      _ ≤ 8 * (#Ka * ((lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka))) :=
        Nat.mul_le_mul_left _ hcount
      _ = 8 * #Ka * (lo i / 2 / Q' + 1) * #(PLANT_Ω Q Q' b' i Ka) := by ring
      _ ≤ #(PLANT_J Q Q' b' i) * #(PLANT_Ω Q Q' b' i Ka) := Nat.mul_le_mul_right _ hcJ
      _ = #(PLANT_Ω Q Q' b' i Ka) * #(PLANT_J Q Q' b' i) := mul_comm _ _
  · intro z hz hzB p
    unfold PLANT_lab Al
    split_ifs with h
    · exact (PLANT_mem_J.mp (PLANT_mem_Ω.mp hz (p.1, ⟨p.2, h⟩))).2
    · intro hmod
      exact hzB (mem_biUnion.mpr ⟨p.1, mem_univ _, mem_filter.mpr ⟨hz, hmod⟩⟩)

/-! ## Assembly -/

theorem PLANT_of_parts (h2 : PLANT_P2Stmt) (h3 : PLANT_P3Stmt) : PLANTStmt := by
  intro Q Q' b b' v n i O Xs Ka hQ hcop hQ' hKa hC1 hOv hbO hb0 hbQ hnb huniq hB5 hXs hn hR4
  have hκ : ∀ κ ∈ Ka, 127 * lo i ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo i := fun κ h =>
    ⟨(hR4 κ h).1, (hR4 κ h).2.1⟩
  have hC1' : C1 * (1 + #Ka) ≤ 2 ^ i := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) hC1
    calc 1 + #Ka ≤ (1 + #Ka) ^ 16 := Nat.le_self_pow (by norm_num) _
      _ ≤ (1 + #O) ^ 18 * (1 + #Ka) ^ 16 := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨hJ, B1, hB1, hgood1⟩ := PLANT_p1 Q Q' b' i Ka hQ hcop hQ' hKa hC1' hκ
  obtain ⟨B2, hB2, hgood2⟩ := h2 Q Q' b' i O Xs Ka hQ hC1 hXs hB5 hκ hJ
  obtain ⟨B3, hB3, hgood3⟩ := h3 Q Q' b b' n i O Xs Ka hQ hC1 hbO hb0 hbQ hnb huniq hXs hn hR4 hJ
  have hlo : 0 < lo i := by unfold lo; positivity
  have hJpos : 0 < #(PLANT_J Q Q' b' i) := by omega
  obtain ⟨j0, hj0⟩ := card_pos.mp hJpos
  have hz0 : (fun _ : ↥Ka × Fin 13 => j0) ∈ PLANT_Ω Q Q' b' i Ka := PLANT_mem_Ω.mpr fun _ => hj0
  have hΩpos : 0 < #(PLANT_Ω Q Q' b' i Ka) := card_pos.mpr ⟨_, hz0⟩
  obtain ⟨z, hzΩ, hz1, hz2, hz3⟩ :
      ∃ z ∈ PLANT_Ω Q Q' b' i Ka, z ∉ B1 ∧ z ∉ B2 ∧ z ∉ B3 := by
    by_contra hcon
    have hsub : PLANT_Ω Q Q' b' i Ka ⊆ B1 ∪ B2 ∪ B3 := fun z hz => by
      by_contra hn
      simp only [mem_union, not_or] at hn
      exact hcon ⟨z, hz, hn.1.1, hn.1.2, hn.2⟩
    have h0 := card_le_card hsub
    have h1 := card_union_le (B1 ∪ B2) B3
    have h2 := card_union_le B1 B2
    omega
  refine ⟨PLANT_P Ka z, ?_, ?_, ?_, hgood2 z hzΩ hz2, hgood3 z hzΩ hz3⟩
  · intro x hx
    obtain ⟨q, rfl⟩ := PLANT_mem_P.mp hx
    exact ⟨(PLANT_lab_range hzΩ hκ hlo q).1, (PLANT_lab_range hzΩ hκ hlo q).2,
      hgood1 z hzΩ hz1 q⟩
  · calc #(PLANT_P Ka z) ≤ #(univ : Finset (↥Ka × Fin 14)) := card_image_le
      _ = 14 * #Ka := by
        rw [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  · intro κ hκm
    refine ⟨fun j => PLANT_lab Ka z (⟨κ, hκm⟩, j), fun j => ?_, ?_⟩
    · exact mem_coe.mpr (PLANT_mem_P.mpr ⟨_, rfl⟩)
    · rw [Fin.sum_univ_castSucc]
      simp only [PLANT_lab_cast, PLANT_lab_last, Subtype.coe_mk]
      have h1 := PLANT_sum_bounds hzΩ ⟨κ, hκm⟩
      have h2 := hκ κ hκm
      omega

theorem PLANT : PLANTStmt := PLANT_of_parts PLANT_p2 PLANT_p3

end Erdos881No

end

/-! ## Core_stageA -/

/-! # Node stage_step, part 1: the pieces -/

section
open Finset

namespace Erdos881No

lemma stage_mem_oldU {Q x : ℕ} {Old X : Finset ℕ} :
    x ∈ oldU Q Old X ↔ x ∈ Old ∨ ∃ z ∈ X, Q * z = x := by
  simp [oldU]

lemma stage_oldU_union (Q : ℕ) (Old X Y : Finset ℕ) :
    oldU Q Old (X ∪ Y) = oldU Q (oldU Q Old X) Y := by
  simp [oldU, image_union, union_assoc]

/-- B5 passes a nonzero element from one side of an equality of sums to the other. -/
lemma B5.mem_of_sum_eq {S : Set ℕ} (hS : B5 S) {b : ℕ} (hb0 : b ≠ 0) {s t : Multiset ℕ}
    (hs : ∀ x ∈ s, x ∈ S) (ht : ∀ x ∈ t, x ∈ S) (hcs : s.card ≤ 5) (hct : t.card ≤ 5)
    (hst : s.sum = t.sum) (hb : b ∈ s) : b ∈ t := by
  have drop : ∀ u : Multiset ℕ, (u.filter (· ≠ 0)).sum = u.sum := by
    intro u
    have h := sum_eq_count_add 0 u
    simpa using h.symm
  have key : s.filter (· ≠ 0) = t.filter (· ≠ 0) := by
    refine hS _ _ (fun x hx => ?_) (fun x hx => ?_)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) ?_
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨hs x h1, h2⟩
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨ht x h1, h2⟩
    · rw [drop, drop, hst]
  have hb' : b ∈ t.filter (· ≠ 0) := key ▸ Multiset.mem_filter.mpr ⟨hb, hb0⟩
  exact (Multiset.mem_filter.mp hb').1

/-- Type 1 groups satisfy (R4). -/
lemma stage_R4_type1 {S : Set ℕ} (hS : B5 S) {b c y y' : ℕ} (hb0 : b ≠ 0) (hb : b ∈ S)
    (hc : c ∈ S) (hy : y ∈ S) (hy' : y' ∈ S) (f : Fin 4 → ℕ) (hf : ∀ j, f j ∈ S \ {b}) :
    ∑ j, f j ≠ b + c + y + y' := by
  intro h
  have hmem : b ∈ (univ : Finset (Fin 4)).val.map f := by
    refine hS.mem_of_sum_eq (s := {b, c, y, y'}) hb0 ?_ ?_ (by simp) (by simp) ?_ (by simp)
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
      exact (hf j).1
    · have e : ((univ : Finset (Fin 4)).val.map f).sum = ∑ j, f j := rfl
      rw [e, h]
      simp [add_assoc]
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  exact (hf j).2 (by simp [hj])

/-- Type 2 groups satisfy (R4). -/
lemma stage_R4_type2 {S : Set ℕ} (hS : B5 S) {b c c' y y' : ℕ} (hb0 : b ≠ 0) (hb : b ∈ S)
    (hc : c ∈ S \ {b}) (hc' : c' ∈ S \ {b}) (hy : y ∈ S \ {b}) (hy' : y' ∈ S \ {b})
    (f : Fin 4 → ℕ) (hf : ∀ j, f j ∈ S) : ∑ j, f j + b ≠ c + c' + y + y' := by
  intro h
  have hmem : b ∈ ({c, c', y, y'} : Multiset ℕ) := by
    refine hS.mem_of_sum_eq (s := b ::ₘ (univ : Finset (Fin 4)).val.map f) hb0 ?_ ?_
      (by simp) (by simp) ?_ (Multiset.mem_cons_self _ _)
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hb
      · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
        exact hf j
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hc.1
      · exact hc'.1
      · exact hy.1
      · exact hy'.1
    · have e : ((univ : Finset (Fin 4)).val.map f).sum = ∑ j, f j := rfl
      rw [Multiset.sum_cons, e, add_comm b, h]
      simp [add_assoc]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h1 | h1 | h1
  · exact hc.2 (by simp [h1])
  · exact hc'.2 (by simp [h1])
  · exact hy.2 (by simp [h1])
  · exact hy'.2 (by simp [h1])

/-- Two small elements of `O` other than `b` with a given sum modulo `Q`. -/
lemma stage_heads {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) (r : ℕ) :
    ∃ y ∈ s.O, ∃ y' ∈ s.O, y ≠ s.b ∧ y' ≠ s.b ∧ y + y' ≡ r [MOD s.Q] ∧
      4 * y ≤ s.v ∧ 4 * y' ≤ s.v := by
  have hQ := hs.Q_ge
  have hbQ := hs.b_lt
  -- pick `r1 ∈ {0, 1, 2}` with `r1 ≠ b` and the complementary residue different from `b`
  let co : ℕ → ℕ := fun r1 => (r + (s.Q - r1)) % s.Q
  have hco : ∀ r1, r1 ≤ 2 → r1 + co r1 ≡ r [MOD s.Q] := by
    intro r1 h1
    have e1 : r1 + (r + (s.Q - r1)) = r + s.Q := by omega
    calc r1 + co r1 ≡ r1 + (r + (s.Q - r1)) [MOD s.Q] := (Nat.mod_modEq _ _).add_left r1
      _ = r + s.Q := e1
      _ ≡ r [MOD s.Q] := by simp [Nat.ModEq]
  have hinj : ∀ r1 r2, r1 ≤ 2 → r2 ≤ 2 → co r1 = s.b → co r2 = s.b → r1 = r2 := by
    intro r1 r2 h1 h2 e1 e2
    have m1 := hco r1 h1
    have m2 := hco r2 h2
    rw [e1] at m1
    rw [e2] at m2
    have m3 : r1 ≡ r2 [MOD s.Q] := Nat.ModEq.add_right_cancel' s.b (m1.trans m2.symm)
    exact Nat.ModEq.eq_of_lt_of_lt m3 (by omega) (by omega)
  have hpick : ∃ r1, r1 ≤ 2 ∧ r1 ≠ s.b ∧ co r1 ≠ s.b := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0 (by omega)
    have h1 := hcon 1 (by omega)
    have h2 := hcon 2 (by omega)
    have e01 := hinj 0 1 (by omega) (by omega)
    have e02 := hinj 0 2 (by omega) (by omega)
    have e12 := hinj 1 2 (by omega) (by omega)
    by_cases b0 : 0 = s.b
    · exact absurd (e12 (h1 (by omega)) (h2 (by omega))) (by omega)
    · by_cases b1 : 1 = s.b
      · exact absurd (e02 (h0 b0) (h2 (by omega))) (by omega)
      · exact absurd (e01 (h0 b0) (h1 b1)) (by omega)
  obtain ⟨r1, hr1, hne, hcne⟩ := hpick
  obtain ⟨y, hy, -, -, -, hym, -, hy4, -⟩ := hs.rich r1 (by omega) hne
  obtain ⟨y', hy', -, -, -, hym', -, hy4', -⟩ :=
    hs.rich (co r1) (Nat.mod_lt _ (by omega)) hcne
  refine ⟨y, hy, y', hy', ?_, ?_, ?_, hy4, hy4'⟩
  · rintro rfl
    exact hne (by rw [← hym, Nat.mod_eq_of_lt hbQ])
  · rintro rfl
    exact hcne (by rw [← hym', Nat.mod_eq_of_lt hbQ])
  · refine Nat.ModEq.trans ?_ (hco r1 hr1)
    refine Nat.ModEq.add ?_ ?_
    · rw [← hym]; exact (Nat.mod_modEq _ _).symm
    · rw [← hym']; exact (Nat.mod_modEq _ _).symm

/-- Step 5: translators. -/
lemma stage_translators (q : ℕ) (hq : 0 < q) (Old : Finset ℕ) (hOld : B5 (Old : Set ℕ)) (M : ℕ)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r < q) :
    ∃ Tr : Finset ℕ, B5 ((Old ∪ Tr : Finset ℕ) : Set ℕ) ∧ #Tr ≤ 2 * #R ∧
      (∀ x ∈ Tr, M < x ∧ x % q ∈ R) ∧
      ∀ r ∈ R, ∃ x ∈ Tr, ∃ y ∈ Tr, x ≠ y ∧ x % q = r ∧ y % q = r := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, by simpa using hOld, by simp, by simp, by simp⟩
  | insert r R hr ih =>
    obtain ⟨Tr, hB, hc, hT, hP⟩ := ih fun r' h => hR r' (mem_insert_of_mem h)
    have hrq : r < q := hR r (mem_insert_self r R)
    -- one new element, five times larger than everything so far
    have add_one : ∀ S : Finset ℕ, B5 (S : Set ℕ) →
        ∃ x, M < x ∧ x % q = r ∧ (∀ z ∈ S, 5 * z < x) ∧ B5 ((insert x S : Finset ℕ) : Set ℕ) := by
      intro S hS
      let L := M + 5 * S.sup id + 1
      refine ⟨q * L + r, ?_, ?_, ?_, ?_⟩
      · have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
        omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrq]
      · intro z hz
        have h1 : z ≤ S.sup id := le_sup (f := id) hz
        have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
        omega
      · rw [coe_insert]
        refine hS.insert_large ?_ ?_
        · have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
          omega
        · intro z hz
          have h1 : z ≤ S.sup id := le_sup (f := id) (mem_coe.mp hz)
          have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
          omega
    obtain ⟨x, hxM, hxr, hxS, hxB⟩ := add_one (Old ∪ Tr) hB
    obtain ⟨y, hyM, hyr, hyS, hyB⟩ := add_one (insert x (Old ∪ Tr)) hxB
    have hxy : x ≠ y := by
      have := hyS x (mem_insert_self _ _)
      omega
    refine ⟨insert y (insert x Tr), ?_, ?_, ?_, ?_⟩
    · have e : Old ∪ insert y (insert x Tr) = insert y (insert x (Old ∪ Tr)) := by
        rw [union_insert, union_insert]
      rw [e]; exact hyB
    · have h1 := card_insert_le y (insert x Tr)
      have h2 := card_insert_le x Tr
      rw [card_insert_of_notMem hr]
      omega
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨hyM, hyr ▸ mem_insert_self _ _⟩
      · rcases mem_insert.mp hz with rfl | hz
        · exact ⟨hxM, hxr ▸ mem_insert_self _ _⟩
        · exact ⟨(hT z hz).1, mem_insert_of_mem (hT z hz).2⟩
    · intro r' hr'
      rcases mem_insert.mp hr' with rfl | hr'
      · exact ⟨x, mem_insert_of_mem (mem_insert_self _ _), y, mem_insert_self _ _, hxy, hxr, hyr⟩
      · obtain ⟨x', hx', y', hy', h⟩ := hP r' hr'
        exact ⟨x', mem_insert_of_mem (mem_insert_of_mem hx'), y',
          mem_insert_of_mem (mem_insert_of_mem hy'), h⟩

end Erdos881No

end

/-! ## Core_stageB -/

/-! # Node stage_step, part 2: steps 2, 3 and 4 -/

section
open Finset

namespace Erdos881No

/-- Step 3: no 18-sum equals `n` before planting. -/
lemma stage_private {Q b n N v : ℕ} {O X H Ta : Finset ℕ} (hb : 0 < b) (hbQ : b < Q)
    (hn : n = Q * N + b) (hcl : ∀ x ∈ O, x ≡ b [MOD Q] → x = b) (hO : ∀ x ∈ O, x ≤ v)
    (hvn : 18 * v < n) (hFF : ForbFree H Ta X)
    (hH : ∀ y, ∀ c₁ ∈ O, ∀ c₂ ∈ O, c₁ ≠ b → c₂ ≠ b → Q * y + c₁ + c₂ = n → y ∈ H)
    (hTa : ∀ (y : ℕ) (Γ : Multiset ℕ), Γ.card ≤ 18 → (∀ c ∈ Γ, c ∈ O ∧ c ≠ b) →
      Q * y + Γ.sum = n → y ∈ Ta) :
    ¬ IsSum 18 ((oldU Q O X : Set ℕ) \ {b}) n := by
  classical
  rintro ⟨f, hf, hs⟩
  have hz : ∀ i, ∃ z, f i ∉ O → z ∈ X ∧ Q * z = f i := by
    intro i
    by_cases hi : f i ∈ O
    · exact ⟨0, fun h => absurd hi h⟩
    · rcases stage_mem_oldU.mp (mem_coe.mp (hf i).1) with h | ⟨z, hzX, hzQ⟩
      · exact absurd h hi
      · exact ⟨z, fun _ => ⟨hzX, hzQ⟩⟩
  choose z hz using hz
  set I : Finset (Fin 18) := univ.filter fun i => f i ∈ O with hI
  set J : Finset (Fin 18) := univ.filter fun i => ¬ f i ∈ O with hJ
  have hcard : #I + #J = 18 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 18))) fun i => f i ∈ O
    simpa [hI, hJ] using this
  have hsplit : ∑ i ∈ I, f i + ∑ i ∈ J, f i = n := by
    rw [← hs]; exact sum_filter_add_sum_filter_not univ _ _
  let Γ : Multiset ℕ := I.val.map f
  let u : Multiset ℕ := J.val.map z
  have hΓsum : Γ.sum = ∑ i ∈ I, f i := rfl
  have husum : Q * u.sum = ∑ i ∈ J, f i := by
    have : u.sum = ∑ i ∈ J, z i := rfl
    rw [this, mul_sum]
    exact sum_congr rfl fun i hi => (hz i (mem_filter.mp hi).2).2
  have hΓcard : Γ.card = #I := Multiset.card_map _ _
  have hucard : u.card = #J := Multiset.card_map _ _
  have hΓmem : ∀ c ∈ Γ, c ∈ O ∧ c ≠ b := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hc
    exact ⟨(mem_filter.mp (mem_def.mpr hi)).2, fun h => (hf i).2 (by simp [h])⟩
  have humem : ∀ x ∈ u, x ∈ X := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact (hz i (mem_filter.mp (mem_def.mpr hi)).2).1
  have hmain : Q * u.sum + Γ.sum = n := by rw [husum, hΓsum, add_comm]; exact hsplit
  rcases Nat.lt_or_ge Γ.card 3 with h3 | h3
  · interval_cases hc : Γ.card
    · -- no old element: `b` would be `0` modulo `Q`
      have h0 : Γ = 0 := Multiset.card_eq_zero.mp hc
      rw [h0, Multiset.sum_zero, add_zero, hn] at hmain
      have hd : Q ∣ b := (Nat.dvd_add_right (Dvd.intro N rfl)).mp (hmain ▸ Dvd.intro u.sum rfl)
      exact absurd (Nat.le_of_dvd hb hd) (by omega)
    · obtain ⟨c, hcΓ⟩ := Multiset.card_eq_one.mp hc
      have hcm := hΓmem c (by rw [hcΓ]; exact Multiset.mem_singleton_self c)
      rw [hcΓ, Multiset.sum_singleton, hn] at hmain
      have hmod : c ≡ b [MOD Q] := by
        have := congrArg (· % Q) hmain
        simpa [Nat.ModEq, Nat.mul_add_mod] using this
      exact hcm.2 (hcl c hcm.1 hmod)
    · obtain ⟨c₁, c₂, hcΓ⟩ := Multiset.card_eq_two.mp hc
      have h1 := hΓmem c₁ (by rw [hcΓ]; simp)
      have h2 := hΓmem c₂ (by rw [hcΓ]; simp)
      have hu16 : u.card = 16 := by omega
      have hu0 : u ≠ 0 := fun h => by rw [h] at hu16; simp at hu16
      refine (hFF u hu0 humem).2 hu16 (hH u.sum c₁ h1.1 c₂ h2.1 h1.2 h2.2 ?_)
      rw [hcΓ] at hmain
      simpa [add_assoc] using hmain
  · by_cases hu0 : u = 0
    · have hle : Γ.sum ≤ Γ.card • v := Multiset.sum_le_card_nsmul Γ v fun c hc => hO c (hΓmem c hc).1
      rw [hu0, Multiset.sum_zero, mul_zero, zero_add] at hmain
      rw [smul_eq_mul] at hle
      have : Γ.card * v ≤ 18 * v := Nat.mul_le_mul_right v (by omega)
      omega
    · exact (hFF u hu0 humem).1 (by omega) (hTa u.sum Γ (by omega) hΓmem hmain)

/-- The exact targets of 16 units, and their number. -/
lemma stage_H (Q n b : ℕ) (hQ : 0 < Q) (O : Finset ℕ) :
    ∃ H : Finset ℕ, #H ≤ #O * #O ∧
      ∀ y, y ∈ H ↔ ∃ c₁ ∈ O, ∃ c₂ ∈ O, c₁ ≠ b ∧ c₂ ≠ b ∧ Q * y + c₁ + c₂ = n := by
  classical
  refine ⟨((O ×ˢ O).filter fun p => p.1 ≠ b ∧ p.2 ≠ b ∧ ∃ y, Q * y + p.1 + p.2 = n).image
    fun p => (n - p.1 - p.2) / Q, ?_, ?_⟩
  · refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    rw [card_product]
  · intro y
    simp only [mem_image, mem_filter, mem_product, Prod.exists]
    constructor
    · rintro ⟨c₁, c₂, ⟨⟨h1, h2⟩, hb1, hb2, y', hy'⟩, rfl⟩
      have e : (n - c₁ - c₂) / Q = y' := by
        rw [show n - c₁ - c₂ = Q * y' by omega]; exact Nat.mul_div_cancel_left y' hQ
      exact ⟨c₁, h1, c₂, h2, hb1, hb2, by rw [e]; exact hy'⟩
    · rintro ⟨c₁, h1, c₂, h2, hb1, hb2, h⟩
      refine ⟨c₁, c₂, ⟨⟨h1, h2⟩, hb1, hb2, y, h⟩, ?_⟩
      rw [show n - c₁ - c₂ = Q * y by omega]; exact Nat.mul_div_cancel_left y hQ

/-- The targets of fewer units, and their number. -/
lemma stage_Ta (Q n b : ℕ) (hQ : 0 < Q) (O : Finset ℕ) (h0 : 0 ∈ O) :
    ∃ Ta : Finset ℕ, #Ta ≤ #O ^ 18 ∧
      (∀ (y : ℕ) (Γ : Multiset ℕ), Γ.card ≤ 18 → (∀ c ∈ Γ, c ∈ O ∧ c ≠ b) →
        Q * y + Γ.sum = n → y ∈ Ta) ∧
      ∀ y ∈ Ta, ∃ t, (∃ g : Fin 18 → ℕ, (∀ i, g i ∈ O) ∧ ∑ i, g i = t) ∧ y = (n - t) / Q := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin 18 => O).image fun g => (n - ∑ i, g i) / Q, ?_, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  · intro y Γ hc hΓ h
    obtain ⟨g, hg⟩ := exists_fin 18 (Γ + Multiset.replicate (18 - Γ.card) 0)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
    have hsum : ∑ i, g i = Γ.sum := by
      have : ∑ i, g i = ((univ : Finset (Fin 18)).val.map g).sum := rfl
      rw [this, hg]; simp
    refine mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · have : g i ∈ Γ + Multiset.replicate (18 - Γ.card) 0 := by
        rw [← hg]; exact Multiset.mem_map_of_mem g (mem_univ i)
      rcases Multiset.mem_add.mp this with h1 | h1
      · exact (hΓ _ h1).1
      · rw [Multiset.eq_of_mem_replicate h1]; exact h0
    · rw [hsum, show n - Γ.sum = Q * y by omega]; exact Nat.mul_div_cancel_left y hQ
  · intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
    exact ⟨∑ i, g i, ⟨g, Fintype.mem_piFinset.mp hg, rfl⟩, rfl⟩

/-- Step 4, type 1: for `c ≠ b` a value `κ` with heads `b, y, y'`. -/
lemma stage_group1 {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {n N : ℕ} (hn : n = s.Q * N + s.b)
    (hbig : 4 * s.v ≤ n) {c : ℕ} (hc : c ∈ s.O) :
    ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
      s.Q * κ + (s.b + c + y + y') = n ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  obtain ⟨y, hy, y', hy', hyb, hyb', hmod, h4, h4'⟩ := stage_heads hs (s.Q * c - c)
  have hcv := hs.sub c hc
  have hbv := hs.sub s.b hs.b_mem
  have hle : s.b + c + y + y' ≤ n := by omega
  have hdvd : s.Q ∣ c + (y + y') := by
    have hcQ : c ≤ s.Q * c := Nat.le_mul_of_pos_left c hQ
    have h1 : c + (y + y') ≡ c + (s.Q * c - c) [MOD s.Q] := hmod.add_left c
    rw [show c + (s.Q * c - c) = s.Q * c by omega] at h1
    exact (Nat.modEq_zero_iff_dvd.mp (h1.trans (by simp [Nat.ModEq])))
  obtain ⟨e, he⟩ := hdvd
  have heN : e ≤ N := by
    have : s.Q * e ≤ s.Q * N := by omega
    exact Nat.le_of_mul_le_mul_left this hQ
  refine ⟨N - e, y, y', hy, hy', hyb, hyb', ?_, h4, h4'⟩
  have : s.Q * (N - e) + s.Q * e = s.Q * N := by rw [← Nat.mul_add, Nat.sub_add_cancel heN]
  omega

/-- Step 4, type 2: for `c₁ + c₂ ≡ b` a value `κ` with heads `y, y'` (and `0`). -/
lemma stage_group2 {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {n N : ℕ} (hn : n = s.Q * N + s.b)
    (hbig : 4 * s.v ≤ n) {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ s.O) (hc₂ : c₂ ∈ s.O)
    (hcc : ∃ y, s.Q * y + c₁ + c₂ = n) :
    ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
      s.Q * κ + (c₁ + c₂ + y + y') = n + s.b ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  obtain ⟨w, hw⟩ := hcc
  obtain ⟨y, hy, y', hy', hyb, hyb', hmod, h4, h4'⟩ := stage_heads hs s.b
  have h1v := hs.sub c₁ hc₁
  have h2v := hs.sub c₂ hc₂
  have hbQ := hs.b_lt
  -- `y + y' = b + Q * e` or `y + y' ≤ b` with the same residue
  have hge : s.b ≤ y + y' := by
    by_contra hlt
    have := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) hbQ
    omega
  obtain ⟨e, he⟩ : s.Q ∣ (y + y') - s.b := (Nat.modEq_iff_dvd' hge).mp hmod.symm
  have hew : e ≤ w := by
    have : s.Q * e ≤ s.Q * w := by omega
    exact Nat.le_of_mul_le_mul_left this hQ
  refine ⟨w - e, y, y', hy, hy', hyb, hyb', ?_, h4, h4'⟩
  have : s.Q * (w - e) + s.Q * e = s.Q * w := by rw [← Nat.mul_add, Nat.sub_add_cancel hew]
  omega

end Erdos881No

end

/-! ## Core_stageC -/

/-! # Node stage_step, part 3: sums of sums, level arithmetic, coverage (section 5, step 7) -/

section
open Finset

namespace Erdos881No

lemma IsSum.add {a c x y : ℕ} {S : Set ℕ} (hx : IsSum a S x) (hy : IsSum c S y) :
    IsSum (a + c) S (x + y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨Fin.append f g, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hf j
    · rw [Fin.append_right]; exact hg j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma IsSum.one {x : ℕ} {S : Set ℕ} (hx : x ∈ S) : IsSum 1 S x :=
  ⟨fun _ => x, fun _ => hx, by simp⟩

lemma IsSum.scale {h y Q : ℕ} {X S : Set ℕ} (hy : IsSum h X y) (hX : ∀ z ∈ X, Q * z ∈ S) :
    IsSum h S (Q * y) := by
  obtain ⟨f, hf, rfl⟩ := hy
  exact ⟨fun i => Q * f i, fun i => hX _ (hf i), by rw [mul_sum]⟩

lemma lo_pos (i : ℕ) : 0 < lo i := by unfold lo; positivity

lemma hi_eq (i : ℕ) : hi i = lo (i + 1) := by
  unfold hi lo
  rw [← pow_add]
  congr 1
  ring

lemma lo_mono {i j : ℕ} (h : i ≤ j) : lo i ≤ lo j := by
  unfold lo
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma two_pow_le_lo (i : ℕ) : 2 ^ i ≤ lo i := by
  unfold lo
  calc 2 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
    _ ≤ 4 ^ (47 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Level coverage glues: three runs of units cover every `y` outside `H`. -/
lemma stage_units {ia i₁ i₂ y : ℕ} {H X₁ X₂ X₃ : Finset ℕ}
    (h1 : ∀ u, lo ia ≤ u → u ≤ lo i₁ → IsSum 16 (X₁ : Set ℕ) u)
    (h2 : ∀ u, lo i₁ ≤ u → u ≤ hi i₁ → u ∉ H → IsSum 16 (X₂ : Set ℕ) u)
    (h3 : ∀ u, lo (i₁ + 1) ≤ u → u ≤ hi i₂ → IsSum 16 (X₃ : Set ℕ) u)
    (hy : lo ia ≤ y) (hy' : y ≤ hi i₂) (hH : y ∉ H) :
    IsSum 16 ((X₁ ∪ X₂ ∪ X₃ : Finset ℕ) : Set ℕ) y := by
  rcases Nat.lt_or_ge (lo i₁) y with ha | ha
  · rcases Nat.lt_or_ge y (lo (i₁ + 1)) with hb | hb
    · refine (h2 y ha.le (by rw [hi_eq]; exact hb.le) hH).mono ?_
      intro x hx
      simp only [coe_union, Set.mem_union]
      exact Or.inl (Or.inr hx)
    · refine (h3 y hb hy').mono ?_
      intro x hx
      simp only [coe_union, Set.mem_union]
      exact Or.inr hx
  · refine (h1 y hy ha).mono ?_
    intro x hx
    simp only [coe_union, Set.mem_union]
    exact Or.inl (Or.inl hx)

/-- Coverage of `(v, Q * hi i₂]` at order 17, from units outside `H` and the two kinds of group. -/
lemma stage_cover {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {n i₂ : ℕ} {H P X : Finset ℕ} {S : Set ℕ}
    (hOS : ∀ x ∈ s.O, x ∈ S) (hXS : ∀ z ∈ X, s.Q * z ∈ S) (hPS : ∀ z ∈ P, s.Q * z ∈ S)
    (hb4 : 4 * s.b ≤ s.v)
    (hH : ∀ y, y ∈ H ↔ ∃ c₁ ∈ s.O, ∃ c₂ ∈ s.O, c₁ ≠ s.b ∧ c₂ ≠ s.b ∧ s.Q * y + c₁ + c₂ = n)
    (hX : ∀ y, lo s.ia ≤ y → y ≤ hi i₂ → y ∉ H → IsSum 16 (X : Set ℕ) y)
    (hG1 : ∀ c ∈ s.O, c ≠ s.b → ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧ s.Q * κ + (s.b + c + y + y') = n ∧
      IsSum 14 (P : Set ℕ) κ)
    (hG2 : ∀ c₁ ∈ s.O, ∀ c₂ ∈ s.O, c₁ ≠ s.b → c₂ ≠ s.b →
      (∃ y, s.Q * y + c₁ + c₂ = n) → ∃ κ y y', y ∈ s.O ∧ y' ∈ s.O ∧
      s.Q * κ + (c₁ + c₂ + y + y') = n + s.b ∧ IsSum 14 (P : Set ℕ) κ)
    {g : ℕ} (hg : s.v < g) (hg' : g ≤ s.Q * hi i₂) : IsSum 17 S g := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  -- the unit quotient of `g - c`
  have quot : ∀ c, c % s.Q = g % s.Q → 4 * c ≤ s.v → ∃ y, s.Q * y + c = g ∧ lo s.ia ≤ y ∧ y ≤ hi i₂ := by
    intro c hc h4
    have hcg : c ≤ g := by omega
    obtain ⟨y, hy⟩ : s.Q ∣ g - c := (Nat.modEq_iff_dvd' hcg).mp hc
    have hyg : s.Q * y + c = g := by omega
    refine ⟨y, hyg, ?_, ?_⟩
    · have h1 := hs.lo_le
      have h2 : s.Q * lo s.ia ≤ s.Q * y := by omega
      exact Nat.le_of_mul_le_mul_left h2 hQ
    · exact Nat.le_of_mul_le_mul_left (by omega : s.Q * y ≤ s.Q * hi i₂) hQ
  -- a unit outside `H` finishes
  have fin : ∀ c y, c ∈ s.O → s.Q * y + c = g → lo s.ia ≤ y → y ≤ hi i₂ → y ∉ H → IsSum 17 S g := by
    intro c y hc hyg hl hh hyH
    rw [← hyg]
    exact ((hX y hl hh hyH).scale hXS).add (IsSum.one (hOS c hc))
  -- type 1: `g + c = n`
  have type1 : ∀ c ∈ s.O, c ≠ s.b → g + c = n → IsSum 17 S g := by
    intro c hc hcb hgc
    obtain ⟨κ, y, y', hy, hy', hk, hP⟩ := hG1 c hc hcb
    have e : g = s.Q * κ + (s.b + y + y') := by omega
    rw [e]
    exact (hP.scale hPS).add (((IsSum.one (hOS _ hs.b_mem)).add (IsSum.one (hOS _ hy))).add
      (IsSum.one (hOS _ hy')))
  by_cases hr : g % s.Q = s.b
  · -- the class of `b`
    obtain ⟨y, hyg, hl, hh⟩ := quot s.b (by rw [Nat.mod_eq_of_lt hs.b_lt, hr]) hb4
    by_cases hyH : y ∈ H
    · obtain ⟨c₁, h1, c₂, h2, hb1, hb2, h⟩ := (hH y).mp hyH
      obtain ⟨κ, w, w', hw, hw', hk, hP⟩ := hG2 c₁ h1 c₂ h2 hb1 hb2 ⟨y, h⟩
      have e : g = s.Q * κ + (w + w' + 0) := by omega
      rw [e]
      exact (hP.scale hPS).add (((IsSum.one (hOS _ hw)).add (IsSum.one (hOS _ hw'))).add
        (IsSum.one (hOS _ hs.zero)))
    · exact fin s.b y hs.b_mem hyg hl hh hyH
  · obtain ⟨c, hc, c', hc', hne, hcr, hcr', h4, h4'⟩ := hs.rich (g % s.Q) (Nat.mod_lt _ hQ) hr
    obtain ⟨y, hyg, hl, hh⟩ := quot c hcr h4
    obtain ⟨y', hyg', hl', hh'⟩ := quot c' hcr' h4'
    by_cases hyH : y ∈ H
    · by_cases hyH' : y' ∈ H
      · obtain ⟨c₁, h1, c₂, h2, hb1, hb2, e1⟩ := (hH y).mp hyH
        obtain ⟨c₃, h3, c₄, h4c, hb3, hb4c, e2⟩ := (hH y').mp hyH'
        have hsum : c₁ + c₂ + c' = c₃ + c₄ + c := by omega
        have mem3 : ∀ p q r : ℕ, p ∈ s.O → q ∈ s.O → r ∈ s.O →
            ∀ x ∈ ({p, q, r} : Multiset ℕ), x ∈ (s.O : Set ℕ) := by
          intro p q r hp hq hr x hx
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have msum : ({c₁, c₂, c'} : Multiset ℕ).sum = ({c₃, c₄, c} : Multiset ℕ).sum := by
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          omega
        by_cases hc0 : c = 0
        · have hc'0 : c' ≠ 0 := fun h => hne (by rw [hc0, h])
          have hm : c' ∈ ({c₃, c₄, c} : Multiset ℕ) :=
            hs.b5.mem_of_sum_eq hc'0 (mem3 _ _ _ h1 h2 hc') (mem3 _ _ _ h3 h4c hc) (by simp)
              (by simp) msum (by simp)
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with e | e | e
          · exact type1 c₄ h4c hb4c (by omega)
          · exact type1 c₃ h3 hb3 (by omega)
          · exact absurd e.symm hne
        · have hm : c ∈ ({c₁, c₂, c'} : Multiset ℕ) :=
            hs.b5.mem_of_sum_eq hc0 (mem3 _ _ _ h3 h4c hc) (mem3 _ _ _ h1 h2 hc') (by simp)
              (by simp) msum.symm (by simp)
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with e | e | e
          · exact type1 c₂ h2 hb2 (by omega)
          · exact type1 c₁ h1 hb1 (by omega)
          · exact absurd e hne
      · exact fin c' y' hc' hyg' hl' hh' hyH'
    · exact fin c y hc hyg hl hh hyH

end Erdos881No

end

/-! ## Core_stageD -/

/-! # Node stage_step, part 4: numeric facts -/

section
open Finset

namespace Erdos881No

lemma stage_pow256 (i : ℕ) : 256 ^ i = 4 ^ i * 64 ^ i := by rw [← Nat.mul_pow]

lemma stage_pow4 (i : ℕ) : (4 ^ i) ^ 4 = 256 ^ i := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma stage_lt_pow {c : ℕ} (hc : 1 < c) (i : ℕ) : i < c ^ i := Nat.lt_pow_self hc

lemma stage_KE {m : ℕ} (hm : 256 ≤ m) : 256 * 64 ^ m ≤ 256 ^ m := by
  rw [stage_pow256]
  refine Nat.mul_le_mul_right _ ?_
  calc 256 = 4 ^ 4 := by norm_num
    _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma stage_card_oldU (Q : ℕ) (Old X : Finset ℕ) : #(oldU Q Old X) ≤ #Old + #X :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma stage_num1 {a x m ia : ℕ} (h4 : 4 * a ≤ 256 ^ ia) (hia : ia ≤ m) (hm : 256 ≤ m)
    (hx : x ≤ 1600 * 64 ^ m) : 2 * (a + x) ≤ (4 ^ (m + 1)) ^ 4 := by
  rw [stage_pow4, pow_succ]
  have h1 := stage_KE hm
  have h2 : 256 ^ ia ≤ 256 ^ m := Nat.pow_le_pow_right (by norm_num) hia
  omega

lemma stage_num2 {a x₁ x₂ t m ia : ℕ} (h4 : 4 * a ≤ 256 ^ ia) (hia : ia ≤ m) (hm : 256 ≤ m)
    (hx₁ : x₁ ≤ 1600 * 64 ^ m) (hx₂ : x₂ ≤ 1520 * 64 ^ (m + 1)) (ht : t ≤ 2 ^ (m + 1)) :
    4 * (a + x₁ + x₂ + t) ≤ 256 ^ (m + 1 + 1) := by
  have h1 := stage_KE hm
  have h2 : 256 ^ ia ≤ 256 ^ m := Nat.pow_le_pow_right (by norm_num) hia
  have h3 : 2 ^ m ≤ 256 ^ m := Nat.pow_le_pow_left (by norm_num) m
  rw [pow_succ] at hx₂ ht
  rw [pow_succ, pow_succ]
  omega

lemma stage_num3 {a ia v : ℕ} (ha : 1 ≤ a) (h4 : 4 * a ≤ 256 ^ ia) (hia : 256 ≤ ia)
    (hv : lo ia ≤ v) : 64 * (a + a * a) ≤ v := by
  have h1 : 4 * a * (4 * a) ≤ 256 ^ ia * 256 ^ ia := Nat.mul_le_mul h4 h4
  have e1 : 4 * a * (4 * a) = 16 * (a * a) := by ring
  have h2 : a ≤ a * a := Nat.le_mul_of_pos_left a (by omega)
  have e2 : 256 ^ ia * 256 ^ ia = 4 ^ (8 * ia) := by
    rw [← Nat.mul_pow, pow_mul]
    norm_num
  have h3 : 16 * 4 ^ (8 * ia) ≤ lo ia := by
    unfold lo
    calc 16 * 4 ^ (8 * ia) = 4 ^ (8 * ia + 2) := by rw [pow_add]; ring
      _ ≤ 4 ^ (47 * ia) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma hi_unfold (i : ℕ) : hi i = 4 ^ 47 * lo i := rfl

lemma stage_lo_shift (j d : ℕ) : lo (j + d) = lo j * 4 ^ (47 * d) := by
  unfold lo
  rw [Nat.mul_add, pow_add]

lemma stage_le6 {a c q y : ℕ} (h : a < 4 * (q * (c * y))) : a ≤ 6 * c * (q * y) := by
  have e : 4 * (q * (c * y)) = 4 * (c * (q * y)) := by ring
  have e' : 6 * c * (q * y) = 6 * (c * (q * y)) := by ring
  rw [e']
  rw [e] at h
  omega

lemma stage_cancel {c p q x y : ℕ} (hp : 0 < p) (h : 3 * (p * (c * x)) < 4 * (q * (c * y))) :
    x ≤ 2 * q * y := by
  have e1 : 3 * (p * (c * x)) = c * (3 * (p * x)) := by ring
  have e2 : 4 * (q * (c * y)) = c * (4 * (q * y)) := by ring
  rw [e1, e2] at h
  have h1 : 3 * (p * x) < 4 * (q * y) := Nat.lt_of_mul_lt_mul_left h
  have h2 : x ≤ p * x := Nat.le_mul_of_pos_left _ hp
  have e3 : 2 * q * y = 2 * (q * y) := by ring
  rw [e3]
  omega

lemma stage_pow_ratio {q i j : ℕ} (hq : 0 < q) (hc : lo i ≤ 2 * q * lo j) :
    256 ^ i ≤ 2 * q * 256 ^ j := by
  rcases le_total i j with h | h
  · exact (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.le_mul_of_pos_left _ (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : 4 ^ (47 * d) ≤ 2 * q := by
      rw [stage_lo_shift, Nat.mul_comm (2 * q) (lo j)] at hc
      exact Nat.le_of_mul_le_mul_left hc (lo_pos j)
    have h2 : 256 ^ d ≤ 4 ^ (47 * d) := by
      have e : 256 ^ d = 4 ^ (4 * d) := by rw [pow_mul]; norm_num
      rw [e]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add, Nat.mul_comm (256 ^ j) (256 ^ d)]
    exact Nat.mul_le_mul_right _ (h2.trans h1)

/-- The level of the new state. -/
lemma stage_level {Q Q' i₂ : ℕ} (hQ : 0 < Q) (hQ' : 0 < Q') (hi4 : 4 * Q' ≤ i₂) :
    ∃ j, 4 * (Q' * lo j) ≤ 3 * (Q * hi i₂) ∧ 3 * (Q * hi i₂) ≤ 6 * 4 ^ 47 * (Q' * lo j) ∧
      256 ^ i₂ ≤ 2 * Q' * 256 ^ j := by
  classical
  have hex : ∃ j, 3 * (Q * hi i₂) < 4 * (Q' * lo j) := by
    refine ⟨3 * (Q * hi i₂), ?_⟩
    have h1 : 3 * (Q * hi i₂) < 2 ^ (3 * (Q * hi i₂)) := stage_lt_pow (by norm_num) _
    have h2 := two_pow_le_lo (3 * (Q * hi i₂))
    have h3 : lo (3 * (Q * hi i₂)) ≤ Q' * lo (3 * (Q * hi i₂)) := Nat.le_mul_of_pos_left _ hQ'
    omega
  obtain ⟨t, ht, hmin⟩ : ∃ t, 3 * (Q * hi i₂) < 4 * (Q' * lo t) ∧
      ∀ t' < t, ¬ 3 * (Q * hi i₂) < 4 * (Q' * lo t') :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t' h => Nat.find_min hex h⟩
  have hbig : 4 * Q' ≤ 3 * (Q * hi i₂) := by
    have h1 : i₂ < 2 ^ i₂ := stage_lt_pow (by norm_num) _
    have h2 := two_pow_le_lo i₂
    have h3 : lo i₂ ≤ hi i₂ := by rw [hi_eq]; exact lo_mono (Nat.le_succ i₂)
    have h4 : hi i₂ ≤ Q * hi i₂ := Nat.le_mul_of_pos_left _ hQ
    omega
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : lo 0 = 1 := by simp [lo]
    rw [this] at ht
    omega
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hj := not_lt.mp (hmin j (Nat.lt_succ_self j))
  have hs : lo (j + 1) = 4 ^ 47 * lo j := by rw [← hi_eq, hi]
  rw [hs] at ht
  refine ⟨j, hj, stage_le6 ht, stage_pow_ratio hQ' (stage_cancel (c := 4 ^ 47) hQ ?_)⟩
  rw [← hi_unfold]
  exact ht

/-- The size of the new set against the new level, and the new level is large. -/
lemma stage_num4 {e x i₁ i₂ j Q' : ℕ} (hQ' : 0 < Q') (he : 4 * e ≤ 256 ^ (i₁ + 1))
    (hx : x ≤ 1600 * 64 ^ i₂) (h : 256 ^ i₂ ≤ 2 * Q' * 256 ^ j)
    (hle₂ : i₁ + 1 + 25600 * Q' ≤ i₂) (hi₁ : 256 ≤ i₁) : 4 * (e + x) ≤ 256 ^ j ∧ 256 ≤ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i₁ + 1 ≤ i₂ by omega)
  have hd : 25600 * Q' ≤ d := by omega
  constructor
  · have h1 : 4 * Q' ≤ 256 ^ d := by
      have := stage_lt_pow (c := 256) (by norm_num) d
      omega
    have h2 : 25600 * Q' ≤ 4 ^ (i₁ + 1 + d) := by
      have := stage_lt_pow (c := 4) (by norm_num) (i₁ + 1 + d)
      omega
    have h3 : 256 ^ (i₁ + 1) * (4 * Q') ≤ 256 ^ (i₁ + 1 + d) := by
      rw [pow_add 256 (i₁ + 1) d]; exact Nat.mul_le_mul_left _ h1
    have h4 : 25600 * Q' * 64 ^ (i₁ + 1 + d) ≤ 256 ^ (i₁ + 1 + d) := by
      rw [stage_pow256]; exact Nat.mul_le_mul_right _ h2
    have h5 : 4 * e * (4 * Q') ≤ 256 ^ (i₁ + 1) * (4 * Q') := Nat.mul_le_mul_right _ he
    have h6 : 4 * x * (4 * Q') ≤ 25600 * Q' * 64 ^ (i₁ + 1 + d) := by
      calc 4 * x * (4 * Q') = 16 * Q' * x := by ring
        _ ≤ 16 * Q' * (1600 * 64 ^ (i₁ + 1 + d)) := Nat.mul_le_mul_left _ hx
        _ = 25600 * Q' * 64 ^ (i₁ + 1 + d) := by ring
    have h7 : 4 * (e + x) * (4 * Q') ≤ 2 * 256 ^ (i₁ + 1 + d) := by
      have e0 : 4 * (e + x) * (4 * Q') = 4 * e * (4 * Q') + 4 * x * (4 * Q') := by ring
      omega
    have h8 : 4 * (e + x) * (4 * Q') ≤ 256 ^ j * (4 * Q') := by
      have e1 : 2 * (2 * Q' * 256 ^ j) = 256 ^ j * (4 * Q') := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h8 (by omega)
  · by_contra hj
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show j ≤ i₁ + 1 + d by omega)
    rw [hc, pow_add, mul_comm] at h
    have h1 : 256 ^ c ≤ 2 * Q' := Nat.le_of_mul_le_mul_right h (by positivity)
    have h2 := stage_lt_pow (c := 256) (by norm_num) c
    omega

end Erdos881No

end

/-! ## Core_stageE1 -/

/-! # Node stage_step, part 5: ForbFree of the low units, new elements, the class of `b'`, the
privacy restriction -/

section
open Finset

namespace Erdos881No

/-- A target `y` with `Q y + t = n`, `t ≤ 18 v`, is above `16 L`. -/
lemma stageE_target_large {Q b n v L y t : ℕ} (hn : n = Q * (64 * L) + b)
    (hv : 18 * v < Q * (48 * L)) (ht : t ≤ 18 * v) (h : Q * y + t = n) : 16 * L < y := by
  have e : Q * (64 * L) = Q * (16 * L) + Q * (48 * L) := by ring
  by_contra hle
  have h1 : Q * y ≤ Q * (16 * L) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The same for `y = (n - t) / Q`. -/
lemma stageE_target_large' {Q b n v L y t : ℕ} (hQ : 0 < Q) (hn : n = Q * (64 * L) + b)
    (hL : 0 < L) (hv : 18 * v < Q * (48 * L)) (ht : t ≤ 18 * v) (h : y = (n - t) / Q) :
    15 * L < y := by
  have e : Q * (64 * L) = Q * (16 * L) + Q * (48 * L) := by ring
  have h1 : 16 * L ≤ y := by
    rw [h, Nat.le_div_iff_mul_le hQ, Nat.mul_comm]
    omega
  omega

/-- Step 2: units up to `L` meet no target. -/
lemma stage_forbFree {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {L n : ℕ} {H Ta X : Finset ℕ}
    (hn : n = s.Q * (64 * L) + s.b) (hL : 0 < L) (hvL : 100 * s.v ≤ L) (hX : ∀ z ∈ X, z ≤ L)
    (hH : ∀ y ∈ H, ∃ c₁ ∈ s.O, ∃ c₂ ∈ s.O, s.Q * y + c₁ + c₂ = n)
    (hTa : ∀ y ∈ Ta, ∃ g : Fin 18 → ℕ, (∀ i, g i ∈ s.O) ∧ y = (n - ∑ i, g i) / s.Q) :
    ForbFree H Ta X := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  have hv : 18 * s.v < s.Q * (48 * L) := by
    have h1 : 48 * L ≤ s.Q * (48 * L) := Nat.le_mul_of_pos_left _ hQ
    omega
  have hH' : ∀ y ∈ H, 16 * L < y := by
    intro y hy
    obtain ⟨c₁, h1, c₂, h2, e⟩ := hH y hy
    have e1 := hs.sub c₁ h1
    have e2 := hs.sub c₂ h2
    exact stageE_target_large (t := c₁ + c₂) hn hv (by omega) (by omega)
  have hTa' : ∀ y ∈ Ta, 15 * L < y := by
    intro y hy
    obtain ⟨g, hg, e⟩ := hTa y hy
    have hle : ∑ i, g i ≤ 18 * s.v := by
      calc ∑ i, g i ≤ ∑ _i : Fin 18, s.v := sum_le_sum fun i _ => hs.sub (g i) (hg i)
        _ = 18 * s.v := by simp
    exact stageE_target_large' hQ hn hL hv hle e
  intro m _ hm
  have hsum : m.sum ≤ m.card * L := by
    have h := Multiset.sum_le_card_nsmul m L fun x hx => hX x (hm x hx)
    rwa [smul_eq_mul] at h
  refine ⟨fun hc hmem => ?_, fun hc hmem => ?_⟩
  · have h1 := hTa' _ hmem
    have h2 : m.card * L ≤ 15 * L := Nat.mul_le_mul_right _ (by omega)
    omega
  · have h1 := hH' _ hmem
    rw [hc] at hsum
    omega

/-- A new unit is above `v / kap`. -/
lemma stage_new_large {T0 : ℕ} {s : St17} (hs : IsSt17 T0 s) {z : ℕ} (hz : lo s.ia < 64 * z) :
    s.v < kap * (s.Q * z) := by
  have hQ : 0 < s.Q := by have := hs.Q_ge; omega
  have hv := hs.v_le
  have h2 : s.Q * lo s.ia < s.Q * (64 * z) := Nat.mul_lt_mul_of_pos_left hz hQ
  have h3 : 2 * 4 ^ 47 * (s.Q * lo s.ia) < 2 * 4 ^ 47 * (s.Q * (64 * z)) :=
    Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have e1 : kap * (s.Q * z) = 2 * 4 ^ 47 * (s.Q * (64 * z)) := by unfold kap; ring
  have e2 : 6 * 4 ^ 47 * (s.Q * lo s.ia) = 3 * (2 * 4 ^ 47 * (s.Q * lo s.ia)) := by ring
  rw [e1]
  rw [e2] at hv
  omega

/-- The class of `b'` in the new state. -/
lemma stage_class {Q Q' b' v : ℕ} {O Y Tr : Finset ℕ} (hOv : ∀ x ∈ O, x ≤ v) (hv : v < Q')
    (hb' : b' ∈ O) (hAl : ∀ z ∈ Y, Al Q Q' b' z) (hTr : ∀ x ∈ Tr, x % Q' ≠ b') :
    ∀ x, (x ∈ O ∨ (∃ z ∈ Y, Q * z = x) ∨ x ∈ Tr) → x ≡ b' [MOD Q'] → x = b' := by
  intro x hx hmod
  have hbm : b' % Q' = b' := Nat.mod_eq_of_lt ((hOv b' hb').trans_lt hv)
  have hm : x % Q' = b' % Q' := hmod
  rcases hx with h | ⟨z, hz, e⟩ | h
  · rwa [Nat.mod_eq_of_lt ((hOv x h).trans_lt hv), hbm] at hm
  · have hal := hAl z hz
    unfold Al at hal
    rw [e] at hal
    exact absurd hmod hal
  · exact absurd (hm.trans hbm) (hTr x h)

/-- Elements of the new state up to `n` are old ones, so privacy restricts. -/
lemma stage_restrict {Q n b : ℕ} {Old X Tr : Finset ℕ} {O' : Finset ℕ}
    (hO' : ∀ x ∈ O', x ∈ Old ∨ x ∈ Tr ∨ ∃ z ∈ X, Q * z = x) (hTr : ∀ x ∈ Tr, n < x)
    (hX : ∀ z ∈ X, n < Q * z) (hp : ¬ IsSum 18 ((Old : Set ℕ) \ {b}) n) :
    ¬ IsSum 18 ({x | x ∈ O' ∧ x ≤ n} \ {b}) n := by
  intro h
  refine hp (h.mono fun x hx => ⟨?_, hx.2⟩)
  obtain ⟨hxO, hxn⟩ := hx.1
  rcases hO' x hxO with h1 | h1 | ⟨z, hz, e⟩
  · exact mem_coe.mpr h1
  · exact absurd (hTr x h1) (by omega)
  · exact absurd (hX z hz) (by omega)

end Erdos881No

end

/-! ## Core_stageE -/

/-! # Node stage_step, part 5: the four lemmas are in stageE1; this file joins parts 4 and 5 -/

/-! ## Core_stage_step -/

/-! # Node stage_step: the theorem -/

section
open Finset

namespace Erdos881No

lemma stage_pick (i a c d e : ℕ) :
    ∃ j, i ≤ j ∧ a ≤ 2 ^ j ∧ c ≤ 2 ^ j ∧ d ≤ 2 ^ j ∧ e ≤ 2 ^ j := by
  have h := stage_lt_pow (c := 2) (by norm_num) (i + a + c + d + e)
  exact ⟨i + a + c + d + e, by omega, by omega, by omega, by omega, by omega⟩

lemma hi_mono {i j : ℕ} (h : i ≤ j) : hi i ≤ hi j := by
  rw [hi_eq, hi_eq]; exact lo_mono (by omega)

theorem stage_step (hLEV : LEVStmt) (hLOW : LOWStmt) (hPL : PLANTStmt) : StageStmt := by
  classical
  intro T0 s hs b' hb' hb'0
  -- sizes
  have hQ1024 := hs.Q_ge
  have hQ : 0 < s.Q := by omega
  have hbQ := hs.b_lt
  have hb0 := hs.b_pos
  have hbv := hs.sub s.b hs.b_mem
  have hia : 256 ≤ s.ia := by
    have h := hs.C1_le
    unfold C1 at h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h
  have hia_lo : s.ia < lo s.ia :=
    (stage_lt_pow (by norm_num) s.ia).trans_le (two_pow_le_lo s.ia)
  have hQlo : s.Q * 3 ≤ s.Q * lo s.ia := Nat.mul_le_mul_left _ (by omega)
  have hlov : 1024 * lo s.ia ≤ s.Q * lo s.ia := Nat.mul_le_mul_right _ hQ1024
  have hlo_le := hs.lo_le
  have hb4 : 4 * s.b ≤ s.v := by omega
  have hvlo : lo s.ia ≤ s.v := by omega
  obtain ⟨Q', hQ'def⟩ : ∃ Q', Q' = s.v * s.Q + 1 := ⟨_, rfl⟩
  have hvQ : s.v ≤ s.v * s.Q := Nat.le_mul_of_pos_right _ hQ
  have hvQ' : s.v < Q' := by omega
  have hQ'1024 : 1024 ≤ Q' := by omega
  have hQ'pos : 0 < Q' := by omega
  have hcop : Nat.Coprime s.Q Q' := by
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-(s.v : ℤ), 1, by rw [hQ'def]; push_cast; ring⟩
  have hb'v := hs.sub b' hb'
  have hb'Q' : b' < Q' := by omega
  have hO1 : 1 ≤ #s.O := card_pos.mpr ⟨0, hs.zero⟩
  -- the level of the target
  obtain ⟨i₁, hi₁, hE1, hE2, hE3, hE4⟩ := stage_pick (s.ia + 1)
    (C1 * ((1 + #s.O) ^ 18 * (1 + (#s.O + #s.O * #s.O)) ^ 16)) (C1 * ((1 + #s.O) ^ 18 + 1))
    (100 * s.v) (14 * (#s.O + #s.O * #s.O) + 2 * Q')
  obtain ⟨m, rfl⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
  have hm : s.ia ≤ m := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = lo (m + 1) := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; exact lo_pos _
  have hvL : 100 * s.v ≤ L := by rw [hL]; exact hE3.trans (two_pow_le_lo _)
  have hQL : L ≤ s.Q * L := Nat.le_mul_of_pos_left _ hQ
  obtain ⟨n, hn⟩ : ∃ n, n = s.Q * (64 * L) + s.b := ⟨_, rfl⟩
  have hn' : n = 64 * (s.Q * L) + s.b := by rw [hn]; ring
  have hhim : hi m = L := by rw [hi_eq, hL]
  -- levels below
  obtain ⟨X₁, hX₁, hX₁c, hX₁B, hX₁cov⟩ :=
    hLOW s.Q Q' b' s.ia m s.O hQ hcop hQ'1024 hs.C1_le hm hs.b5 hs.card
  have hX₁' : ∀ z ∈ X₁, z ≤ L := fun z hz => by rw [← hhim]; exact (hX₁ z hz).2.1
  -- targets
  obtain ⟨H, hHc, hH⟩ := stage_H s.Q n s.b hQ s.O
  obtain ⟨Ta, hTac, hTa, hTa'⟩ := stage_Ta s.Q n s.b hQ s.O hs.zero
  have hFF1 : ForbFree H Ta X₁ := by
    refine stage_forbFree hs hn hLpos hvL hX₁' (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨c₁, h1, c₂, h2, -, -, h⟩ := (hH y).mp hy
      exact ⟨c₁, h1, c₂, h2, h⟩
    · obtain ⟨t, ⟨g, hg, rfl⟩, rfl⟩ := hTa' y hy
      exact ⟨g, hg, rfl⟩
  -- the level itself
  have hHc' : #H ≤ (1 + #s.O) ^ 18 := by
    refine hHc.trans ?_
    calc #s.O * #s.O ≤ (1 + #s.O) * (1 + #s.O) := Nat.mul_le_mul (by omega) (by omega)
      _ = (1 + #s.O) ^ 2 := by ring
      _ ≤ (1 + #s.O) ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hTac' : #Ta ≤ (1 + #s.O) ^ 18 := hTac.trans (Nat.pow_le_pow_left (by omega) 18)
  have hc1 : #(oldU s.Q s.O X₁) ≤ #s.O + #X₁ := stage_card_oldU _ _ _
  have hcOld : 2 * #(oldU s.Q s.O X₁) ≤ (4 ^ (m + 1)) ^ 4 :=
    le_trans (Nat.mul_le_mul_left 2 hc1) (stage_num1 hs.card hm (by omega) hX₁c)
  have hcG : #X₁ ≤ 1520 * 64 ^ (m + 1) := by rw [pow_succ]; omega
  obtain ⟨X₂, hX₂, hX₂c, hX₂B, hFF, hX₂cov⟩ :=
    hLEV s.Q Q' b' (m + 1) ((1 + #s.O) ^ 18) H Ta (oldU s.Q s.O X₁) X₁ hQ hcop hQ'1024 hE2
      hHc' hTac' (fun g hg => stage_mem_oldU.mpr (Or.inr ⟨g, hg, rfl⟩)) hX₁B hcOld hcG hFF1
  rw [← stage_oldU_union] at hX₂B
  have hpriv0 : ¬ IsSum 18 ((oldU s.Q s.O (X₁ ∪ X₂) : Set ℕ) \ {s.b}) n :=
    stage_private hb0 hbQ hn hs.b_class hs.sub (by omega) hFF
      (fun y c₁ h1 c₂ h2 hb1 hb2 e => (hH y).mpr ⟨c₁, h1, c₂, h2, hb1, hb2, e⟩) hTa
  -- groups
  have hbig : 4 * s.v ≤ n := by omega
  have g1 : ∀ c, ∃ κ y y', c ∈ s.O → (y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
      s.Q * κ + (s.b + c + y + y') = n ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v) := by
    intro c
    by_cases hc : c ∈ s.O
    · obtain ⟨κ, y, y', h⟩ := stage_group1 hs hn hbig hc
      exact ⟨κ, y, y', fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hc⟩
  choose κ₁ y₁ y₁' hg1 using g1
  have g2 : ∀ c₁ c₂, ∃ κ y y', (c₁ ∈ s.O ∧ c₂ ∈ s.O ∧ ∃ w, s.Q * w + c₁ + c₂ = n) →
      (y ∈ s.O ∧ y' ∈ s.O ∧ y ≠ s.b ∧ y' ≠ s.b ∧
        s.Q * κ + (c₁ + c₂ + y + y') = n + s.b ∧ 4 * y ≤ s.v ∧ 4 * y' ≤ s.v) := by
    intro c₁ c₂
    by_cases hc : c₁ ∈ s.O ∧ c₂ ∈ s.O ∧ ∃ w, s.Q * w + c₁ + c₂ = n
    · obtain ⟨κ, y, y', h⟩ := stage_group2 hs hn hbig hc.1 hc.2.1 hc.2.2
      exact ⟨κ, y, y', fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hc⟩
  choose κ₂ y₂ y₂' hg2 using g2
  obtain ⟨Ka, hKa⟩ : ∃ Ka : Finset ℕ, Ka = s.O.image κ₁ ∪
      (((s.O.erase s.b) ×ˢ (s.O.erase s.b)).filter
        fun p => ∃ w, s.Q * w + p.1 + p.2 = n).image fun p => κ₂ p.1 p.2 := ⟨_, rfl⟩
  have hKac : #Ka ≤ #s.O + #s.O * #s.O := by
    rw [hKa]
    refine (card_union_le _ _).trans (Nat.add_le_add card_image_le
      (card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)))
    rw [card_product]
    exact Nat.mul_le_mul (card_le_card (erase_subset _ _)) (card_le_card (erase_subset _ _))
  have hmemO : ∀ x ∈ s.O, x ∈ (oldU s.Q s.O (X₁ ∪ X₂) : Set ℕ) :=
    fun x hx => mem_coe.mpr (stage_mem_oldU.mpr (Or.inl hx))
  have nb : ∀ x, x ≠ s.b → x ∉ ({s.b} : Set ℕ) := fun x hx h => hx (by simpa using h)
  have hKaR : ∀ κ ∈ Ka, 127 * lo (m + 1) ≤ 2 * κ ∧ 2 * κ ≤ 129 * lo (m + 1) ∧
      ∀ f : Fin 4 → ℕ, (∀ j, f j ∈ (oldU s.Q s.O (X₁ ∪ X₂) : Set ℕ) \ {s.b}) →
        ∑ j, f j + s.Q * κ ≠ n := by
    rw [← hL]
    intro κ hκ
    have bound : 127 * (s.Q * L) ≤ 2 * (s.Q * κ) → 2 * (s.Q * κ) ≤ 129 * (s.Q * L) →
        127 * L ≤ 2 * κ ∧ 2 * κ ≤ 129 * L := by
      intro h1 h2
      constructor
      · refine Nat.le_of_mul_le_mul_left (?_ : s.Q * (127 * L) ≤ s.Q * (2 * κ)) hQ
        calc s.Q * (127 * L) = 127 * (s.Q * L) := by ring
          _ ≤ 2 * (s.Q * κ) := h1
          _ = s.Q * (2 * κ) := by ring
      · refine Nat.le_of_mul_le_mul_left (?_ : s.Q * (2 * κ) ≤ s.Q * (129 * L)) hQ
        calc s.Q * (2 * κ) = 2 * (s.Q * κ) := by ring
          _ ≤ 129 * (s.Q * L) := h2
          _ = s.Q * (129 * L) := by ring
    rw [hKa] at hκ
    rcases mem_union.mp hκ with h | h
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp h
      obtain ⟨hy, hy', hyb, hyb', e, h4, h4'⟩ := hg1 c hc
      have hcv := hs.sub c hc
      obtain ⟨b1, b2⟩ := bound (by omega) (by omega)
      refine ⟨b1, b2, fun f hf hsum => ?_⟩
      exact stage_R4_type1 hX₂B hb0.ne' (hmemO _ hs.b_mem) (hmemO _ hc) (hmemO _ hy)
        (hmemO _ hy') f hf (by omega)
    · obtain ⟨⟨c₁, c₂⟩, hp, hκe⟩ := mem_image.mp h
      have hκe' : κ = κ₂ c₁ c₂ := hκe.symm
      subst hκe'
      simp only [mem_filter, mem_product, mem_erase] at hp
      obtain ⟨⟨⟨hb1, h1⟩, hb2, h2⟩, hex⟩ := hp
      obtain ⟨hy, hy', hyb, hyb', e, h4, h4'⟩ := hg2 c₁ c₂ ⟨h1, h2, hex⟩
      have h1v := hs.sub c₁ h1
      have h2v := hs.sub c₂ h2
      obtain ⟨b1, b2⟩ := bound (by omega) (by omega)
      refine ⟨b1, b2, fun f hf hsum => ?_⟩
      exact stage_R4_type2 hX₂B hb0.ne' (hmemO _ hs.b_mem) ⟨hmemO _ h1, nb _ hb1⟩
        ⟨hmemO _ h2, nb _ hb2⟩ ⟨hmemO _ hy, nb _ hyb⟩ ⟨hmemO _ hy', nb _ hyb'⟩ f
        (fun j => (hf j).1) (by omega)
  -- planting
  have h64 : 64 * #Ka ≤ Q' := by
    have := stage_num3 hO1 hs.card hia hvlo
    omega
  have hE1' : C1 * ((1 + #s.O) ^ 18 * (1 + #Ka) ^ 16) ≤ 2 ^ (m + 1) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) 16))) hE1
  have hnmod : n ≡ s.b [MOD s.Q] := by rw [hn]; simp [Nat.ModEq, Nat.mul_add_mod]
  have hc12 : #(X₁ ∪ X₂) ≤ 3200 * 64 ^ (m + 1) := by
    have := card_union_le X₁ X₂
    omega
  obtain ⟨P, hP, hPc, hPsum, hPB, hPn⟩ :=
    hPL s.Q Q' s.b b' s.v n (m + 1) s.O (X₁ ∪ X₂) Ka hQ hcop hQ'1024 h64 hE1' hs.sub hs.b_mem
      hb0 hbQ hnmod hs.b_class hX₂B hc12 hpriv0 hKaR
  -- translators
  obtain ⟨Tr, hTrB, hTrc, hTr, hTrr⟩ := stage_translators Q' hQ'pos
    (oldU s.Q s.O (X₁ ∪ X₂ ∪ P)) hPB n ((range Q').erase b')
    (fun r hr => mem_range.mp (mem_of_mem_erase hr))
  have hRc : #((range Q').erase b') ≤ Q' :=
    (card_le_card (erase_subset _ _)).trans (card_range Q').le
  have hcOld3 : 4 * #(oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) ≤ 256 ^ (m + 1 + 1) := by
    have h1 := card_union_le (oldU s.Q s.O (X₁ ∪ X₂ ∪ P)) Tr
    have h2 := stage_card_oldU s.Q s.O (X₁ ∪ X₂ ∪ P)
    have h3 := card_union_le (X₁ ∪ X₂) P
    have h4 := card_union_le X₁ X₂
    have h5 : #P + #Tr ≤ 2 ^ (m + 1) := by omega
    have h6 := stage_num2 hs.card hm (by omega) hX₁c hX₂c h5
    omega
  -- levels above
  obtain ⟨i₂, hi₂⟩ : ∃ i₂, i₂ = m + 1 + 1 + 25600 * Q' + kap * n + 4 * Tr.sup id + 1 := ⟨_, rfl⟩
  have hi₂v : i₂ < s.Q * hi i₂ := by
    have h1 : i₂ < 2 ^ i₂ := stage_lt_pow (by norm_num) _
    have h2 := two_pow_le_lo i₂
    have h3 : lo i₂ ≤ hi i₂ := by rw [hi_eq]; exact lo_mono (Nat.le_succ i₂)
    have h4 : hi i₂ ≤ s.Q * hi i₂ := Nat.le_mul_of_pos_left _ hQ
    omega
  obtain ⟨X₃, hX₃, hX₃c, hX₃B, hX₃cov⟩ :=
    hLOW s.Q Q' b' (m + 1 + 1) i₂ (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) hQ hcop hQ'1024
      (hs.C1_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega) hTrB hcOld3
  obtain ⟨ia', hA1, hA2, hA3⟩ := stage_level (Q := s.Q) (Q' := Q') (i₂ := i₂) hQ hQ'pos (by omega)
  obtain ⟨hcard', hia'⟩ := stage_num4 (i₁ := m + 1) hQ'pos hcOld3 hX₃c hA3 (by omega) (by omega)
  have hnX₃ : ∀ z ∈ X₃, n < s.Q * z := by
    intro z hz
    have h1 := (hX₃ z hz).1
    have h2 : lo (m + 1 + 1) = 4 ^ 47 * L := by rw [← hi_eq, hi, hL]
    have h4 : 4160 * L ≤ 4 ^ 47 * L := Nat.mul_le_mul_right _ (by norm_num)
    have h3 : 65 * L ≤ z := by
      rw [h2] at h1
      have := lt_of_le_of_lt h4 h1
      omega
    have h5 : s.Q * (65 * L) ≤ s.Q * z := Nat.mul_le_mul_left _ h3
    have h6 : s.Q * (65 * L) = 65 * (s.Q * L) := by ring
    omega
  -- the new set
  obtain ⟨O', hO'⟩ : ∃ O', O' = oldU s.Q (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) X₃ := ⟨_, rfl⟩
  have hmemO' : ∀ x, x ∈ O' ↔
      x ∈ s.O ∨ (∃ z ∈ X₁ ∪ X₂ ∪ P ∪ X₃, s.Q * z = x) ∨ x ∈ Tr := by
    intro x
    rw [hO']
    constructor
    · intro hx
      rcases stage_mem_oldU.mp hx with hx | ⟨z, hz, e⟩
      · rcases mem_union.mp hx with hx | hx
        · rcases stage_mem_oldU.mp hx with hx | ⟨z, hz, e⟩
          · exact Or.inl hx
          · exact Or.inr (Or.inl ⟨z, mem_union_left _ hz, e⟩)
        · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl ⟨z, mem_union_right _ hz, e⟩)
    · rintro (hx | ⟨z, hz, e⟩ | hx)
      · exact stage_mem_oldU.mpr (Or.inl (mem_union_left _ (stage_mem_oldU.mpr (Or.inl hx))))
      · rcases mem_union.mp hz with hz | hz
        · exact stage_mem_oldU.mpr
            (Or.inl (mem_union_left _ (stage_mem_oldU.mpr (Or.inr ⟨z, hz, e⟩))))
        · exact stage_mem_oldU.mpr (Or.inr ⟨z, hz, e⟩)
      · exact stage_mem_oldU.mpr (Or.inl (mem_union_right _ hx))
  have hunit : ∀ z ∈ X₁ ∪ X₂ ∪ P ∪ X₃, lo s.ia < 64 * z ∧ z ≤ hi i₂ ∧ Al s.Q Q' b' z := by
    intro z hz
    simp only [mem_union] at hz
    rcases hz with ((h | h) | h) | h
    · obtain ⟨a1, a2, a3⟩ := hX₁ z h
      exact ⟨a1, a2.trans (hi_mono (by omega)), a3⟩
    · obtain ⟨a1, a2, a3⟩ := hX₂ z h
      exact ⟨(lo_mono (by omega)).trans_lt a1, a2.trans (hi_mono (by omega)), a3⟩
    · obtain ⟨a1, a2, a3⟩ := hP z h
      have h1 : lo s.ia ≤ lo (m + 1) := lo_mono (by omega)
      have h2 : 13 * lo (m + 1) ≤ hi (m + 1) := by
        unfold hi
        exact Nat.mul_le_mul_right _ (by norm_num)
      exact ⟨by omega, (a2.trans h2).trans (hi_mono (by omega)), a3⟩
    · obtain ⟨a1, a2, a3⟩ := hX₃ z h
      exact ⟨(lo_mono (by omega)).trans_lt a1, a2, a3⟩
  have hvn : s.v ≤ n := by omega
  have hOO' : ∀ x ∈ s.O, x ∈ O' := fun x hx => (hmemO' x).mpr (Or.inl hx)
  have hsup : ∀ x ∈ Tr, x ≤ Tr.sup id := fun x hx => le_sup (f := id) hx
  have hkn : kap * n < s.Q * hi i₂ := by omega
  refine ⟨n, ⟨O', s.Q * hi i₂, b', Q', ia'⟩, ?_, hvn, rfl, hOO', ?_, hkn, ?_⟩
  · exact
    { zero := hOO' 0 hs.zero
      sub := by
        intro x hx
        rcases (hmemO' x).mp hx with h | ⟨z, hz, rfl⟩ | h
        · have := hs.sub x h
          show x ≤ s.Q * hi i₂
          omega
        · exact Nat.mul_le_mul_left _ (hunit z hz).2.1
        · have := hsup x h
          show x ≤ s.Q * hi i₂
          omega
      b5 := by
        show B5 (O' : Set ℕ)
        rw [hO']
        exact hX₃B
      cover := by
        intro g hg hg'
        show IsSum 17 (O' : Set ℕ) g
        rcases Nat.lt_or_ge s.v g with h | h
        · refine stage_cover hs (n := n) (i₂ := i₂) (H := H) (P := P) (X := X₁ ∪ X₂ ∪ X₃)
            (fun x hx => mem_coe.mpr (hOO' x hx)) (fun z hz => ?_) (fun z hz => ?_) hb4 hH
            (fun y h1 h2 h3 => ?_) (fun c hc _ => ?_) (fun c₁ h1 c₂ h2 hb1 hb2 hex => ?_) h hg'
          · refine mem_coe.mpr ((hmemO' _).mpr (Or.inr (Or.inl ⟨z, ?_, rfl⟩)))
            simp only [mem_union] at hz ⊢
            rcases hz with (h | h) | h
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr h
          · refine mem_coe.mpr ((hmemO' _).mpr (Or.inr (Or.inl ⟨z, ?_, rfl⟩)))
            simp only [mem_union]
            exact Or.inl (Or.inr hz)
          · refine stage_units (i₁ := m + 1) (fun u hu hu' => hX₁cov u hu ?_) hX₂cov hX₃cov h1 h2 h3
            rw [hhim, hL]; exact hu'
          · obtain ⟨hy, hy', -, -, e, -, -⟩ := hg1 c hc
            refine ⟨κ₁ c, y₁ c, y₁' c, hy, hy', e, hPsum _ ?_⟩
            rw [hKa]
            exact mem_union_left _ (mem_image_of_mem _ hc)
          · obtain ⟨hy, hy', -, -, e, -, -⟩ := hg2 c₁ c₂ ⟨h1, h2, hex⟩
            refine ⟨κ₂ c₁ c₂, y₂ c₁ c₂, y₂' c₁ c₂, hy, hy', e, hPsum _ ?_⟩
            rw [hKa]
            refine mem_union_right _ (mem_image.mpr ⟨(c₁, c₂), ?_, rfl⟩)
            simp only [mem_filter, mem_product, mem_erase]
            exact ⟨⟨⟨hb1, h1⟩, hb2, h2⟩, hex⟩
        · exact (hs.cover g hg h).mono fun x hx => mem_coe.mpr (hOO' x (mem_coe.mp hx))
      b_mem := hOO' b' hb'
      b_pos := Nat.pos_of_ne_zero hb'0
      b_lt := hb'Q'
      b_class := by
        intro x hx hmod
        refine stage_class hs.sub hvQ' hb' (fun z hz => (hunit z hz).2.2)
          (fun x hx => (mem_erase.mp (hTr x hx).2).1) x ((hmemO' x).mp hx) hmod
      rich := by
        intro r hr hne
        obtain ⟨x, hx, y, hy, hxy, hxr, hyr⟩ := hTrr r (mem_erase.mpr ⟨hne, mem_range.mpr hr⟩)
        have h1 := hsup x hx
        have h2 := hsup y hy
        refine ⟨x, (hmemO' x).mpr (Or.inr (Or.inr hx)), y, (hmemO' y).mpr (Or.inr (Or.inr hy)),
          hxy, hxr, hyr, ?_, ?_⟩
        · show 4 * x ≤ s.Q * hi i₂
          omega
        · show 4 * y ≤ s.Q * hi i₂
          omega
      Q_ge := hQ'1024
      lo_le := hA1
      v_le := hA2
      card := by
        show 4 * #O' ≤ 256 ^ ia'
        have := stage_card_oldU s.Q (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) X₃
        rw [hO']
        omega
      C1_le := by
        show C1 ≤ 2 ^ ia'
        unfold C1
        exact Nat.pow_le_pow_right (by norm_num) hia' }
  · intro x hx hx'
    rcases (hmemO' x).mp hx with h | ⟨z, hz, rfl⟩ | h
    · exact absurd h hx'
    · exact stage_new_large hs (hunit z hz).1
    · have h1 := (hTr x h).1
      have h2 : x ≤ kap * x := Nat.le_mul_of_pos_left _ (by simp [kap])
      omega
  · refine stage_restrict (Old := oldU s.Q s.O (X₁ ∪ X₂ ∪ P)) (X := X₃) (Tr := Tr) (Q := s.Q)
      (fun x hx => ?_) (fun x hx => (hTr x hx).1) hnX₃ hPn
    have hx' : x ∈ oldU s.Q (oldU s.Q s.O (X₁ ∪ X₂ ∪ P) ∪ Tr) X₃ := by
      rw [← hO']; exact hx
    rcases stage_mem_oldU.mp hx' with h | h
    · rcases mem_union.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end Erdos881No

end

/-! ## Core_start_state -/

/-! # Node `start_state`: translators and the start -/

section
open Finset

namespace Erdos881No

/-- One round of translators: a new element in every class of `R`, above `N`, and B5 is kept. -/
theorem start_state_exists_translators_round {Old : Finset ℕ} (hOld : B5 (Old : Set ℕ)) {Q : ℕ} (hQ : 0 < Q)
    (N : ℕ) (R : Finset ℕ) :
    ∃ Tr : Finset ℕ, (∀ r ∈ R, ∃ g ∈ Tr, g % Q = r % Q) ∧ (∀ x ∈ Tr, N < x) ∧
      (∀ x ∈ Tr, ∃ r ∈ R, x % Q = r % Q) ∧ #Tr ≤ #R ∧
      B5 ((Old : Set ℕ) ∪ (Tr : Set ℕ)) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp, by simpa using hOld⟩
  | insert r R hr ih =>
    obtain ⟨Tr, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ (Old : Set ℕ) ∪ (Tr : Set ℕ), x ≤ M := by
      refine ⟨(Old ∪ Tr).sup id, fun x hx => ?_⟩
      have hx' : x ∈ Old ∪ Tr := by
        rcases hx with hx | hx
        · exact mem_union_left _ (mem_coe.mp hx)
        · exact mem_union_right _ (mem_coe.mp hx)
      exact Finset.le_sup (f := id) hx'
    obtain ⟨w, hw⟩ : ∃ w : ℕ, w = r + Q * (N + 5 * M + 1) := ⟨_, rfl⟩
    have hQ1 : N + 5 * M + 1 ≤ Q * (N + 5 * M + 1) := Nat.le_mul_of_pos_left _ hQ
    have hwN : N + 5 * M + 1 ≤ w := by rw [hw]; exact hQ1.trans (Nat.le_add_left _ _)
    have hwmod : w % Q = r % Q := by rw [hw, Nat.add_mul_mod_self_left]
    refine ⟨insert w Tr, ?_, ?_, ?_, ?_, ?_⟩
    · intro r' hr'
      rcases mem_insert.mp hr' with h | h
      · exact ⟨w, mem_insert_self _ _, by rw [h, hwmod]⟩
      · obtain ⟨g, hg, e⟩ := h1 r' h
        exact ⟨g, mem_insert_of_mem hg, e⟩
    · intro x hx
      rcases mem_insert.mp hx with h | h
      · omega
      · exact h2 x h
    · intro x hx
      rcases mem_insert.mp hx with h | h
      · exact ⟨r, mem_insert_self _ _, by rw [h, hwmod]⟩
      · obtain ⟨r', hr', e⟩ := h3 x h
        exact ⟨r', mem_insert_of_mem hr', e⟩
    · rw [card_insert_of_notMem hr]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right h4 1)
    · rw [coe_insert, Set.union_insert]
      exact h5.insert_large (by omega) fun x hx => by have := hM x hx; omega

/-- Translators: two new elements in every class `r ≠ b` below `Q`, none in the class of `b`. -/
theorem start_state_exists_translators {Old : Finset ℕ} (hOld : B5 (Old : Set ℕ)) {Q : ℕ} (hQ : 0 < Q)
    (b N : ℕ) :
    ∃ Tr : Finset ℕ, (∀ r < Q, r ≠ b → ∃ g ∈ Tr, ∃ g' ∈ Tr, g ≠ g' ∧ g % Q = r ∧ g' % Q = r) ∧
      (∀ x ∈ Tr, N < x) ∧ (∀ x ∈ Tr, x % Q ≠ b) ∧ #Tr ≤ 2 * Q ∧
      B5 ((Old : Set ℕ) ∪ (Tr : Set ℕ)) := by
  classical
  let R : Finset ℕ := (range Q).erase b
  have hR : #R ≤ Q := (card_le_card (erase_subset _ _)).trans (card_range Q).le
  have hRmem : ∀ r, r ∈ R ↔ r ≠ b ∧ r < Q := fun r => by simp only [R, mem_erase, mem_range]
  obtain ⟨T1, a1, a2, a3, a4, a5⟩ := start_state_exists_translators_round hOld hQ N R
  have hOld1 : B5 ((Old ∪ T1 : Finset ℕ) : Set ℕ) := by rw [coe_union]; exact a5
  obtain ⟨T2, c1, c2, c3, c4, c5⟩ := start_state_exists_translators_round hOld1 hQ (max N (T1.sup id)) R
  have hmod : ∀ r, r < Q → r % Q = r := fun r hr => Nat.mod_eq_of_lt hr
  refine ⟨T1 ∪ T2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hrb
    obtain ⟨g, hg, e⟩ := a1 r ((hRmem r).mpr ⟨hrb, hr⟩)
    obtain ⟨g', hg', e'⟩ := c1 r ((hRmem r).mpr ⟨hrb, hr⟩)
    refine ⟨g, mem_union_left _ hg, g', mem_union_right _ hg', ?_, e.trans (hmod r hr),
      e'.trans (hmod r hr)⟩
    have h1 : g ≤ T1.sup id := Finset.le_sup (f := id) hg
    have h2 := c2 g' hg'
    have h3 := (le_max_right N (T1.sup id))
    exact (h1.trans_lt (h3.trans_lt h2)).ne
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact a2 x h
    · exact (le_max_left _ _).trans_lt (c2 x h)
  · intro x hx
    obtain ⟨r, hrR, e⟩ : ∃ r ∈ R, x % Q = r % Q := by
      rcases mem_union.mp hx with h | h
      · exact a3 x h
      · exact c3 x h
    obtain ⟨hrb, hrQ⟩ := (hRmem r).mp hrR
    rw [e, hmod r hrQ]
    exact hrb
  · calc #(T1 ∪ T2) ≤ #T1 + #T2 := card_union_le _ _
      _ ≤ 2 * Q := by omega
  · have hset : (Old : Set ℕ) ∪ ((T1 ∪ T2 : Finset ℕ) : Set ℕ) =
        ((Old ∪ T1 : Finset ℕ) : Set ℕ) ∪ (T2 : Set ℕ) := by
      rw [coe_union, coe_union, Set.union_assoc]
    rw [hset]
    exact c5

/-- `{0, 1}` is B5. -/
theorem start_state_B5_zero_one : B5 (({0, 1} : Finset ℕ) : Set ℕ) := by
  have key : ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ (({0, 1} : Finset ℕ) : Set ℕ) ∧ x ≠ 0) →
      s = Multiset.replicate s.card 1 := by
    intro s hs
    refine Multiset.eq_replicate_card.mpr fun x hx => ?_
    obtain ⟨h1, h2⟩ := hs x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1.resolve_left h2
  intro s t hs ht _ _ hst
  have es := key s hs
  have et := key t ht
  have hc : s.card = t.card := by
    have h1 : s.sum = s.card := by
      conv_lhs => rw [es]
      simp
    have h2 : t.sum = t.card := by
      conv_lhs => rw [et]
      simp
    omega
  exact es.trans ((congrArg (Multiset.replicate · 1) hc).trans et.symm)

lemma start_state_isSum_succ {h n : ℕ} {S : Set ℕ} (h0 : 0 ∈ S) (hs : IsSum h S n) :
    IsSum (h + 1) S n := by
  obtain ⟨f, hf, hn⟩ := hs
  refine ⟨Fin.cons (α := fun _ => ℕ) 0 f, fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · simpa using hf j
  · rw [Fin.sum_univ_succ]
    simpa using hn

lemma start_state_hi_eq (i : ℕ) : hi i = 4 ^ (47 * i + 47) := by
  unfold hi lo
  rw [← pow_add, Nat.add_comm]

lemma start_state_lo_le (i : ℕ) : 4 * (1024 * lo i) ≤ 3 * hi i := by
  have h1 : 4 * (1024 * lo i) = 4096 * lo i := by ring
  have h2 : 3 * hi i = 3 * 4 ^ 47 * lo i := by unfold hi; ring
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (by norm_num)

lemma start_state_v_le (i : ℕ) : 3 * hi i ≤ 6 * 4 ^ 47 * (1024 * lo i) := by
  have h1 : 3 * hi i = 3 * 4 ^ 47 * lo i := by unfold hi; ring
  have h2 : 6 * 4 ^ 47 * (1024 * lo i) = 6 * 4 ^ 47 * 1024 * lo i := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (by norm_num)

lemma start_state_card {i m : ℕ} (hi7 : 7 ≤ i) (hm : m ≤ 2050 + 1600 * 64 ^ i) : 4 * m ≤ 256 ^ i := by
  have h1 : (256 : ℕ) ^ i = 4 ^ i * 64 ^ i := by
    rw [show (256 : ℕ) = 4 * 64 from rfl, mul_pow]
  have h2 : (16384 : ℕ) ≤ 4 ^ i :=
    le_trans (by norm_num : (16384 : ℕ) ≤ 4 ^ 7) (Nat.pow_le_pow_right (by norm_num) hi7)
  have h3 : 0 < (64 : ℕ) ^ i := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have h4 : 16384 * (64 : ℕ) ^ i ≤ 4 ^ i * 64 ^ i := Nat.mul_le_mul_right _ h2
  calc 4 * m ≤ 4 * (2050 + 1600 * 64 ^ i) := Nat.mul_le_mul_left 4 hm
    _ ≤ 16384 * 64 ^ i := by omega
    _ ≤ 4 ^ i * 64 ^ i := h4
    _ = 256 ^ i := h1.symm

lemma start_state_four_mul_le_hi {x i : ℕ} (h : x ≤ i) : 4 * x ≤ hi i := by
  have h1 : x < 4 ^ x := Nat.lt_pow_self (by norm_num)
  have h2 : (4 : ℕ) ^ (x + 1) ≤ 4 ^ (47 * i + 47) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (4 : ℕ) ^ (x + 1) = 4 * 4 ^ x := by rw [pow_succ, Nat.mul_comm]
  rw [start_state_hi_eq]
  rw [h3] at h2
  exact le_trans (Nat.mul_le_mul_left 4 h1.le) h2

theorem start_state (hLow : LOWStmt) : StartStmt := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, 256 ≤ i0 := ⟨256, le_rfl⟩
  obtain ⟨Tr, rich, gt1, cls, cTr, b5Tr⟩ :=
    start_state_exists_translators (Old := {0, 1}) start_state_B5_zero_one (Q := 1024) (by norm_num) 1 1
  obtain ⟨Old, hOld⟩ : ∃ Old : Finset ℕ, Old = {0, 1} ∪ Tr := ⟨_, rfl⟩
  have b5Old : B5 (Old : Set ℕ) := by rw [hOld, coe_union]; exact b5Tr
  have cOld : #Old ≤ 2050 := by
    have h1 : #Old ≤ #({0, 1} : Finset ℕ) + #Tr := by rw [hOld]; exact card_union_le _ _
    have h2 : #({0, 1} : Finset ℕ) ≤ 2 := card_le_two
    omega
  have hC1 : ∀ i, 256 ≤ i → C1 ≤ 2 ^ i := fun i hi => by
    unfold C1
    exact Nat.pow_le_pow_right (by norm_num) hi
  have h256 : 4 * #Old ≤ 256 ^ i0 := by
    have h1 : (256 : ℕ) ^ 2 ≤ 256 ^ i0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (256 : ℕ) ^ 2 = 65536 := by norm_num
    omega
  obtain ⟨ib, hib⟩ : ∃ ib : ℕ, ib = Tr.sup id + i0 := ⟨_, rfl⟩
  have hib0 : i0 ≤ ib := by omega
  have hTrib : ∀ x ∈ Tr, x ≤ ib := fun x hx => by
    have h1 : x ≤ Tr.sup id := Finset.le_sup (f := id) hx
    omega
  obtain ⟨X, hX, cX, b5X, covX⟩ := hLow 1 1024 1 i0 ib Old le_rfl (by norm_num)
    le_rfl (hC1 i0 hi0) hib0 b5Old h256
  obtain ⟨O, hO⟩ : ∃ O : Finset ℕ, O = oldU 1 Old X := ⟨_, rfl⟩
  have memO : ∀ x, x ∈ O ↔ (x = 0 ∨ x = 1) ∨ x ∈ Tr ∨ x ∈ X := by
    intro x
    rw [hO, oldU, hOld]
    simp only [mem_union, mem_insert, mem_singleton, mem_image, Nat.one_mul, exists_eq_right,
      or_assoc]
  have h0 : 0 ∈ O := (memO 0).mpr (Or.inl (Or.inl rfl))
  have h1 : 1 ∈ O := (memO 1).mpr (Or.inl (Or.inr rfl))
  have hXO : (X : Set ℕ) ⊆ (O : Set ℕ) := fun x hx =>
    mem_coe.mpr ((memO x).mpr (Or.inr (Or.inr (mem_coe.mp hx))))
  have hsub : ∀ x ∈ O, x ≤ hi ib := by
    intro x hx
    have small : ∀ y, y ≤ ib → y ≤ hi ib := fun y hy => by
      have := start_state_four_mul_le_hi hy
      omega
    rcases (memO x).mp hx with (h | h) | h | h
    · exact small x (by omega)
    · exact small x (by omega)
    · exact small x (hTrib x h)
    · exact (hX x h).2.1
  have hcard : #O ≤ 2050 + 1600 * 64 ^ ib := by
    have e1 : #O ≤ #Old + #(X.image (1 * ·)) := by rw [hO]; exact card_union_le _ _
    have e2 : #(X.image (1 * ·)) ≤ #X := card_image_le
    omega
  have hcls : ∀ x ∈ O, x ≡ 1 [MOD 1024] → x = 1 := by
    intro x hx hmod
    rcases (memO x).mp hx with (h | h) | h | h
    · exfalso
      have h2 : x % 1024 = 1 % 1024 := hmod
      omega
    · exact h
    · exfalso
      have h2 : x % 1024 = 1 % 1024 := hmod
      have h3 := cls x h
      omega
    · exfalso
      have hal := (hX x h).2.2
      unfold Al at hal
      rw [Nat.one_mul] at hal
      exact hal hmod
  have hib7 : 7 ≤ ib := by omega
  refine ⟨lo i0, ⟨O, hi ib, 1, 1024, ib⟩, ?_⟩
  exact
    { zero := h0
      sub := hsub
      b5 := by rw [hO]; exact b5X
      cover := fun g hg hg' => start_state_isSum_succ (mem_coe.mpr h0) ((covX g hg hg').mono hXO)
      b_mem := h1
      b_pos := Nat.one_pos
      b_lt := by norm_num
      b_class := hcls
      rich := fun r hr hrb => by
        obtain ⟨g, hg, g', hg', hne, e, e'⟩ := rich r hr hrb
        exact ⟨g, (memO g).mpr (Or.inr (Or.inl hg)), g', (memO g').mpr (Or.inr (Or.inl hg')), hne,
          e, e', start_state_four_mul_le_hi (hTrib g hg), start_state_four_mul_le_hi (hTrib g' hg')⟩
      Q_ge := le_rfl
      lo_le := start_state_lo_le ib
      v_le := start_state_v_le ib
      card := start_state_card hib7 hcard
      C1_le := hC1 ib (by omega) }

end Erdos881No

end

theorem OMA.disproof : ¬ (type_of% @Erdos881.erdos_881) :=
  Erdos881No.not_erdos_881_of_nodes Erdos881No.BEL Erdos881No.LEV Erdos881No.LOW
    Erdos881No.PLANT Erdos881No.stage_step Erdos881No.start_state
