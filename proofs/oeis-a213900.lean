import OMAStatements.S_oeis_a213900

namespace Oeisa213900
open OMA.S_oeis_a213900

-- Consecutive terms, indexed from the first of the two initial values.
private def F (k : ℕ) (f1 f2 : ℕ) : ℕ → ℕ
  | 0 => f1
  | 1 => f2
  | n + 2 => k * F k f1 f2 (n + 1) + F k f1 f2 n

private def U (k : ℕ) : ℕ → ℕ := F k 0 1

private theorem u_next (k : ℕ) (n : ℕ) :
    U k (n + 2) = k * U k (n + 1) + U k n := rfl

private theorem cassini (k : ℕ) (m : ℕ) :
    (U k (m + 2) : ℤ) * U k m - (U k (m + 1) : ℤ)^2 = (-1 : ℤ)^(m+1) := by
  induction m with
  | zero => simp [U, F]
  | succ m ih =>
      rw [show m + 1 + 2 = (m + 1) + 2 by rfl, u_next k (m + 1), pow_succ]
      have h : (U k (m + 2) : ℤ) = k * U k (m + 1) + U k m := by
        exact_mod_cast u_next k m
      push_cast
      linear_combination -ih - (U k (m+2) : ℤ) * h

private theorem F_repr (k : ℕ) (x y n : ℕ) :
    F k x y (n + 1) = U k (n + 1) * y + U k n * x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [F, U]
  | one => simp [F, U]
  | more n h₀ h₁ =>
      change F k x y ((n + 1) + 2) = U k ((n + 1) + 2) * y + U k (n + 2) * x
      rw [F, h₀, h₁, u_next k (n + 1), u_next k n]
      ring

private theorem F_shift (k : ℕ) (x y a n : ℕ) :
    F k (F k x y a) (F k x y (a + 1)) n = F k x y (a + n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
      rw [F, h₀, h₁, show a + (n + 2) = (a + n) + 2 by omega, F]
      simp [Nat.add_assoc]

private theorem U_add (k : ℕ) (a n : ℕ) :
    U k (a + (n + 1)) = U k (n + 1) * U k (a + 1) + U k n * U k a := by
  rw [← show F k (U k a) (U k (a + 1)) (n + 1) = U k (a + (n + 1)) from
    F_shift k 0 1 a (n + 1)]
  exact F_repr k (U k a) (U k (a + 1)) n

private theorem F_combine (k : ℕ) (x y a n : ℕ) :
    F k x y (a + (n + 1)) =
      U k (n + 1) * F k x y (a + 1) + U k n * F k x y a := by
  rw [← F_shift k x y a]
  exact F_repr k _ _ n

private theorem U_cross (k : ℕ) (m n : ℕ) :
    (U k (m + (n + 1)) : ℤ) * U k (m + 1) -
      (U k (m + 1 + (n + 1)) : ℤ) * U k m = -((-1 : ℤ)^(m+1)) * U k (n+1) := by
  rw [U_add k m n, U_add k (m + 1) n]
  push_cast
  linear_combination -(U k (n + 1) : ℤ) * cassini k m

private def nextPair (k : ℕ) (p : ℕ) : Equiv.Perm (ZMod p × ZMod p) where
  toFun x := (x.2, k*x.2 + x.1)
  invFun x := (x.2 - k*x.1, x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem nextPair_pow (k : ℕ) (p n : ℕ) :
    (nextPair k p ^ n) (0,1) = ((U k n : ZMod p), (U k (n + 1) : ZMod p)) := by
  induction n with
  | zero => simp [U, F]
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change ((U k (n + 1) : ZMod p), k * (U k (n+1) : ZMod p) + U k n) =
        ((U k (n + 1) : ZMod p), (U k (n + 2) : ZMod p))
      rw [u_next, Nat.cast_add, Nat.cast_mul]

private theorem u_period_exists (k : ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ d : ℕ, 0 < d ∧ (U k d : ZMod p) = 0 := by
  let : NeZero p := ⟨hp.ne'⟩
  use orderOf (nextPair k p)
  refine ⟨orderOf_pos _, ?_⟩
  have h := nextPair_pow k p (orderOf (nextPair k p))
  rw [pow_orderOf_eq_one] at h
  exact (congrArg Prod.fst h).symm

private theorem projective_criterion (k : ℕ) {p d : ℕ} (hp : p.Prime)
    (hd : 2 ≤ d)
    (hzero : (U k d : ZMod p) = 0)
    (hmin : ∀ i : ℕ, 0 < i → i < d → (U k i : ZMod p) ≠ 0) :
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃ n, p ∣ F k x y n) ↔ d - 1 = p := by
  let : Fact p.Prime := ⟨hp⟩
  let slope : Fin (d-1) → ZMod p := fun i =>
    -(U k i.val : ZMod p) / U k (i.val+1)
  have denom (i : Fin (d-1)) : (U k (i.val+1) : ZMod p) ≠ 0 :=
    hmin _ (by omega) (by have := i.isLt; omega)
  have distinct (i j : Fin (d-1)) (hij : i.val < j.val) :
      slope i ≠ slope j := by
    intro heq
    change -(U k i.val : ZMod p) / U k (i.val+1) =
      -(U k j.val : ZMod p) / U k (j.val+1) at heq
    have hprod := (div_eq_div_iff (denom i) (denom j)).mp heq
    let gap := j.val - i.val - 1
    have hk : i.val + (gap+1) = j.val := by dsimp [gap]; omega
    have hk' : i.val + 1 + (gap+1) = j.val+1 := by omega
    have hz := congrArg (fun z : ℤ => (z : ZMod p)) (U_cross k i.val gap)
    rw [hk, hk'] at hz
    push_cast at hz
    have hmul : -((-1 : ZMod p)^(i.val+1)) * (U k (gap+1) : ZMod p) = 0 := by
      linear_combination hprod - hz
    exact hmin (gap+1) (by omega) (by have := j.isLt; omega)
      ((mul_eq_zero.mp hmul).resolve_left
        (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))
  have hinj : Function.Injective slope := by
    intro i j heq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((distinct i j h) heq)
    · exact h
    · exact False.elim ((distinct j i h) heq.symm)
  have small (x y : ℕ) (h : ∃ n, p ∣ F k x y n) : ∃ n < d, p ∣ F k x y n := by
    classical
    let n := Nat.find h
    have hn := Nat.find_spec h
    refine ⟨n,?_,hn⟩
    by_contra! hnd
    have hsplit : n-d+(d-1+1) = n := by omega
    have hdd : d-1+1 = d := by omega
    have hcast := congrArg (fun t : ℕ => (t : ZMod p))
      (F_combine k x y (n-d) (d-1))
    rw [hsplit, hdd] at hcast
    push_cast at hcast
    have hz : (F k x y n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
    rw [hzero, zero_mul, zero_add, hz] at hcast
    have hmul := (mul_eq_zero.mp hcast.symm).resolve_left
      (hmin (d-1) (by omega) (by omega))
    exact Nat.find_min h (by change n-d<n; omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp hmul)
  have equivalence : (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃ n, p ∣ F k x y n) ↔
      Function.Surjective slope := by
    constructor
    · intro h t
      obtain ⟨n,hn,hz⟩ := small 1 (p+t.val)
        (h 1 (p+t.val) (by omega) (by have := hp.two_le; omega))
      cases n with
      | zero => simpa [F] using hp.not_dvd_one hz
      | succ i =>
          let j : Fin (d-1) := ⟨i,by omega⟩
          refine ⟨j,?_⟩
          have hcast : (F k 1 (p+t.val) (i+1) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hz
          rw [F_repr k 1 (p+t.val) i] at hcast
          push_cast at hcast
          simp only [ZMod.natCast_self, ZMod.natCast_zmod_val,
            zero_add, mul_one] at hcast
          change -(U k i : ZMod p) / U k (i+1) = t
          apply (div_eq_iff (denom j)).mpr
          linear_combination -hcast
    · intro h x y _ _
      by_cases hx : (x : ZMod p) = 0
      · exact ⟨0,(ZMod.natCast_eq_zero_iff _ _).mp hx⟩
      obtain ⟨i,hi⟩ := h ((y : ZMod p) / x)
      refine ⟨i.val+1,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
      rw [F_repr]
      push_cast
      change -(U k i.val : ZMod p) / U k (i.val+1) = y / x at hi
      have hprod := (div_eq_div_iff (denom i) hx).mp hi
      linear_combination -hprod
  rw [equivalence]
  constructor
  · intro hsurj
    have h₁ := Fintype.card_le_of_injective slope hinj
    have h₂ := Fintype.card_le_of_surjective slope hsurj
    simpa [ZMod.card, Fintype.card_fin] using le_antisymm h₁ h₂
  · intro h
    apply (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj,?_⟩ |>.2
    simpa [ZMod.card, Fintype.card_fin] using h

private theorem index_bridge (k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, 3 ≤ n → f n = k * f (n - 1) + f (n - 2)) (n : ℕ) :
    f (n + 1) = F k (f 1) (f 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
      rw [hf ((n + 2) + 1) (by omega), F]
      simpa [Nat.add_assoc] using congrArg₂ (fun a b : ℕ => k*a+b) h₁ h₀

private theorem recurrence_criterion (k : ℕ) (p : ℕ) :
    (∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n, p ∣ F k f1 f2 n) ↔
    (∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 →
      (∀ n, 3 ≤ n → f n = k * f (n - 1) + f (n - 2)) →
        ∃ n, 1 ≤ n ∧ p ∣ f n) := by
  constructor
  · intro h f h1 h2 hf
    obtain ⟨n, hn⟩ := h (f 1) (f 2) h1 h2
    exact ⟨n+1, by omega, index_bridge k f hf n ▸ hn⟩
  · intro h x y hx hy
    let f := fun n : ℕ => F k x y (n-1)
    have hf (n : ℕ) (hn : 3 ≤ n) : f n = k * f (n-1) + f (n-2) := by
      dsimp [f]
      rw [show n-1=(n-3)+2 by omega, F]
      congr 2
    obtain ⟨n, _, hn⟩ := h f hx hy hf
    exact ⟨n-1, hn⟩

-- The two columns are consecutive convergents of the Euclidean expansion.
structure M2 where
  p : ℕ
  p' : ℕ
  q : ℕ
  q' : ℕ

def mat : List ℕ → M2
  | [] => ⟨1, 0, 0, 1⟩
  | t :: l => ⟨t * (mat l).p + (mat l).q,
      t * (mat l).p' + (mat l).q', (mat l).p, (mat l).p'⟩

theorem cf_succ (a b : ℕ) (hb : b ≠ 0) :
    cf a b = (a / b) :: cf b (a % b) := by
  cases b with
  | zero => contradiction
  | succ b => rw [cf]

theorem cf_zero (a : ℕ) : cf a 0 = [] := by rw [cf]

theorem mat_cf : ∀ b a : ℕ, 0 < b → Nat.Coprime a b →
    (mat (cf a b)).p = a ∧ (mat (cf a b)).q = b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hc
    rw [cf_succ a b hb.ne']
    by_cases hr : a % b = 0
    · have hdv : b ∣ a := Nat.dvd_of_mod_eq_zero hr
      have hb1 : b = 1 := Nat.Coprime.eq_one_of_dvd hc.symm hdv
      subst hb1
      simp [hr, cf_zero, mat]
    · have hr' : 0 < a % b := Nat.pos_of_ne_zero hr
      have hc' : Nat.Coprime b (a % b) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact hc.symm
      obtain ⟨h1, h2⟩ := ih (a % b) (Nat.mod_lt _ hb) b hr' hc'
      simp only [mat, h1, h2, and_true]
      rw [mul_comm]; exact Nat.div_add_mod a b

theorem mat_concat (t : ℕ) : ∀ l : List ℕ, mat (l ++ [t]) =
    ⟨t * (mat l).p + (mat l).p', (mat l).p,
      t * (mat l).q + (mat l).q', (mat l).q⟩
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_concat t l
    simp only [List.cons_append, mat, ih, M2.mk.injEq, and_true]
    ring

theorem mat_det : ∀ l : List ℕ,
    ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = 1 ∨
    ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = -1
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_det l
    simp only [mat]; push_cast
    rcases ih with h | h
    · right; linear_combination -h
    · left; linear_combination -h

theorem mat_inv : ∀ l : List ℕ, (∀ t ∈ l, 1 ≤ t) → (mat l).p' ≤ (mat l).p ∧
    (mat l).p' + (mat l).q' ≤ (mat l).p + (mat l).q ∧ 1 ≤ (mat l).p
  | [] => by simp [mat]
  | s :: l => by
    intro h
    obtain ⟨h1, h2, h3⟩ := mat_inv l
      (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hs : 1 ≤ s := h s List.mem_cons_self
    simp only [mat]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem cf_pos : ∀ b a : ℕ, 0 < b → b ≤ a → ∀ t ∈ cf a b, 1 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cf_succ a b hb.ne'] at ht
    rcases List.mem_cons.1 ht with h | h
    · subst h; exact (Nat.one_le_div_iff hb).2 hba
    · by_cases hr : a % b = 0
      · rw [hr, cf_zero] at h; simp at h
      · exact ih (a % b) (Nat.mod_lt _ hb) b
          (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb).le t h

theorem cf_last : ∀ b a : ℕ, 0 < b → b < a →
    ∀ t ∈ (cf a b).getLast?, 2 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cf_succ a b hb.ne'] at ht
    by_cases hr : a % b = 0
    · rw [hr, cf_zero] at ht
      simp at ht; subst ht
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
      rw [Nat.mul_div_cancel_left _ hb]
      by_contra hk; push Not at hk
      interval_cases k <;> simp_all
    · have hne : cf b (a % b) ≠ [] := by
        rw [cf_succ b _ hr]; simp
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at ht
      simp at ht
      apply ih (a % b) (Nat.mod_lt _ hb) b
        (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb)
      rw [List.getLast?_eq_some_getLast hne]; simp [ht]

-- Reading the final quotient uses the preceding numerator as denominator.
theorem cf_main (A B : ℕ) (hc : Nat.Coprime A B) (hB : 2 ≤ B)
    (hAB : 2 * B ≤ A) :
    ∃ x : ℕ, 0 < x ∧ x < A ∧
      ((A : ℤ) ∣ (x : ℤ) * B - 1 ∨ (A : ℤ) ∣ (x : ℤ) * B + 1) ∧
      (cf A B).head? = some (A / B) ∧ (cf A B).getLast? = some (A / x) ∧
        2 ≤ A / x := by
  have hB0 : B ≠ 0 := by omega
  have hc1 : cf A B = (A / B) :: cf B (A % B) := cf_succ A B hB0
  have hr : A % B ≠ 0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hc.symm (Nat.dvd_of_mod_eq_zero h)
    omega
  have hd : cf B (A % B) ≠ [] := by rw [cf_succ B _ hr]; simp
  have hne : cf A B ≠ [] := by rw [hc1]; simp
  set c := cf A B with hcdef
  set l := c.dropLast with hl
  set t := c.getLast hne with ht
  have hct : c = l ++ [t] := (List.dropLast_append_getLast hne).symm
  have hl1 : l = (A / B) :: (cf B (A % B)).dropLast := by
    rw [hl, hc1, List.dropLast_cons_of_ne_nil hd]
  set l1 := (cf B (A % B)).dropLast
  have hmc := mat_cf B A (by omega) hc
  rw [← hcdef, hct, mat_concat] at hmc
  simp only at hmc
  obtain ⟨hA, hBq⟩ := hmc
  have hdet := mat_det c
  rw [hct, mat_concat] at hdet
  simp only at hdet
  have hpos : ∀ s ∈ c, 1 ≤ s := cf_pos B A (by omega) (by omega)
  have hinv := mat_inv l (fun s hs => hpos s (List.mem_of_mem_dropLast hs))
  have hinv1 := mat_inv l1 (fun s hs => hpos s (by
    rw [hc1]; exact List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hs)))
  have hP2 : 2 ≤ (mat l).p := by
    have h2 : 2 ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [hl1]; simp only [mat]; nlinarith [hinv1.2.2]
  set P := (mat l).p
  set P' := (mat l).p'
  set Q := (mat l).q
  set Q' := (mat l).q'
  have hPP : P' < P := by
    rcases Nat.lt_or_ge P' P with h | h
    · exact h
    · exfalso
      have he : P' = P := le_antisymm hinv.1 h
      rw [he] at hA
      have hdv : (P : ℤ) ∣ 1 := by
        rw [he] at hdet; push_cast at hdet
        rcases hdet with h1 | h1
        · exact ⟨Q - Q', by linear_combination -h1⟩
        · exact ⟨Q' - Q, by linear_combination h1⟩
      have := Int.eq_one_of_dvd_one (by positivity) hdv
      omega
  have hlast : (cf A B).getLast? = some t := by
    rw [← hcdef, hct]; simp
  have ht2 : 2 ≤ t := cf_last B A (by omega) (by omega) t (by rw [hlast]; rfl)
  have hdivt : A / P = t := by
    apply Nat.div_eq_of_lt_le
    · rw [← hA]; nlinarith
    · rw [← hA]; nlinarith
  refine ⟨P, by omega, by rw [← hA]; nlinarith, ?_,
    by rw [hc1]; rfl, by rw [hdivt]; exact hlast,
    by rw [hdivt]; exact ht2⟩
  rw [hA, hBq] at hdet
  rcases hdet with h1 | h1
  · right; exact ⟨Q, by linear_combination -h1⟩
  · left; exact ⟨Q, by linear_combination -h1⟩

private theorem u_pos11 (n : ℕ) : 0 < U 11 (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [u_next 11]; omega

private theorem cf_cons {x : ℕ} {xs : List ℕ} (hx : xs ≠ []) :
    val (x :: xs) = x + 1 / val xs := by
  cases xs with
  | nil => contradiction
  | cons y ys => rfl

private theorem continued_tail_aux (p : ℕ) (hp : 0 < p) (m : ℕ) :
    val (List.replicate (m + 1) 11 ++ [p]) =
      ((p * U 11 (m + 2) + U 11 (m + 1) : ℕ) : ℚ) /
        (p * U 11 (m + 1) + U 11 m : ℕ) := by
  induction m with
  | zero =>
      simp [List.replicate_succ, val, U, F]
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, cf_cons (by simp), ih]
      have hb : 0 < p * U 11 (m + 2) + U 11 (m + 1) := by
        have hu := u_pos11 m
        omega
      have ha : 0 < p * U 11 (m + 1) + U 11 m := by
        have hpu := Nat.mul_pos hp (u_pos11 m)
        omega
      have hb' : (((p * U 11 (m + 2) + U 11 (m + 1) : ℕ) : ℚ)) ≠ 0 := by
        exact_mod_cast hb.ne'
      have ha' : (((p * U 11 (m + 1) + U 11 m : ℕ) : ℚ)) ≠ 0 := by
        exact_mod_cast ha.ne'
      rw [show m + 1 + 2 = (m + 1) + 2 by rfl, u_next 11 (m + 1)]
      push_cast at hb' ha' ⊢
      simp only [one_div_div]
      field_simp [hb']
      have hrel : (U 11 (m + 2) : ℚ) = 11 * U 11 (m + 1) + U 11 m := by
        exact_mod_cast u_next 11 m
      linear_combination -hrel

private theorem palindrome_value (p : ℕ) (hp : 0 < p) (m : ℕ) :
    (p : ℚ) * val (p :: (List.replicate (m + 1) 11 ++ [p])) =
      ((p * (p ^ 2 * U 11 (m + 2) + 2 * p * U 11 (m + 1) + U 11 m) : ℕ) : ℚ) /
        (p * U 11 (m + 2) + U 11 (m + 1) : ℕ) := by
  rw [cf_cons (by simp), continued_tail_aux p hp m]
  have hb : 0 < p * U 11 (m + 2) + U 11 (m + 1) := by
    have hu := u_pos11 m
    omega
  have ha : 0 < p * U 11 (m + 1) + U 11 m := by
    have hpu := Nat.mul_pos hp (u_pos11 m)
    omega
  have hb' : (((p * U 11 (m + 2) + U 11 (m + 1) : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast hb.ne'
  have ha' : (((p * U 11 (m + 1) + U 11 m : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast ha.ne'
  push_cast at hb' ha' ⊢
  simp only [one_div_div]
  field_simp [hb']
  ring

private theorem u_growth (j : ℕ) : 11 * U 11 j ≤ U 11 (j + 1) := by
  cases j with
  | zero => decide
  | succ j => rw [u_next]; omega

private theorem u_coprime (k j : ℕ) :
    (U k (j + 1)).Coprime (U k j) := by
  induction j with
  | zero => exact Nat.coprime_one_left 0
  | succ j ih => simpa [u_next, Nat.Coprime, Nat.gcd_add_mul_left_left,
      Nat.gcd_comm] using ih.symm

private def cond (n m : ℕ) :=
  (prodCF n m).head? = (prodCF n m).getLast?

theorem cond_iff_aux (n j P Q A B g : ℕ)
    (hval : (n : ℚ) * val (n :: (List.replicate (j + 1) 11 ++ [n])) =
      ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ))
    (hA : A * g = n * P) (hB : B * g = Q) (hg : 1 ≤ g)
    (hB0 : 0 < B) (hcop : Nat.Coprime A B) :
    cond n (j + 1) ↔ (cf A B).head? = (cf A B).getLast? := by
  have hx : (n : ℚ) * val (n :: (List.replicate (j + 1) 11 ++ [n])) =
      ((A : ℤ) : ℚ) / ((B : ℤ) : ℚ) := by
    rw [hval, ← hA, ← hB]
    have : (g : ℚ) ≠ 0 := by have : (0 : ℚ) < g := by exact_mod_cast hg
                             exact this.ne'
    have : (B : ℚ) ≠ 0 := by have : (0 : ℚ) < B := by exact_mod_cast hB0
                             exact this.ne'
    push_cast
    field_simp
  have hc' : Nat.Coprime (A : ℤ).natAbs (B : ℤ).natAbs := by simpa using hcop
  have hnum := Rat.num_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ))
    (by exact_mod_cast hB0) hc'
  have hden := Rat.den_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ))
    (by exact_mod_cast hB0) hc'
  have hden' : (((A : ℤ) : ℚ) / ((B : ℤ) : ℚ)).den = B := by exact_mod_cast hden
  dsimp only [cond, prodCF]
  rw [hx, hnum, hden', Int.natAbs_natCast]

-- Reduce nP/Q and retain the determinant of its unreduced continuant.
theorem setup (n j : ℕ) (hn : 2 ≤ n) : ∃ F G H Q R P g A B : ℕ,
    F = U 11 (j + 2) ∧ F = 11 * G + H ∧ 1 ≤ G ∧ 11 * H ≤ G ∧ Nat.Coprime F G ∧
    Q = n * F + G ∧ R = n * G + H ∧ P = n * Q + R ∧
    (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (P : ℤ) * F - (Q : ℤ) ^ 2 = s) ∧
    g ∣ n ∧ 1 ≤ g ∧ A * g = n * P ∧ B * g = Q ∧ Nat.Coprime A B ∧
    (cond n (j + 1) ↔ (cf A B).head? = (cf A B).getLast?) := by
  have hF : U 11 (j + 2) = 11 * U 11 (j + 1) + U 11 j := u_next 11 j
  have hG1 : 1 ≤ U 11 (j + 1) := u_pos11 j
  have hHG : 11 * U 11 j ≤ U 11 (j + 1) := u_growth j
  have hcop : Nat.Coprime (U 11 (j + 2)) (U 11 (j + 1)) := u_coprime 11 (j + 1)
  have hcasF := cassini 11 j
  set F := U 11 (j + 2)
  set G := U 11 (j + 1)
  set H := U 11 j
  set Q := n * F + G with hQ
  set R := n * G + H with hR
  set P := n * Q + R with hP
  have hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = (-1) ^ (j + 1) := by
    rw [hP, hQ, hR]; push_cast; linear_combination hcasF
  have hs : ((-1 : ℤ) ^ (j + 1) = 1 ∨ (-1 : ℤ) ^ (j + 1) = -1) := by
    rcases neg_one_pow_eq_or ℤ (j + 1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hPQ : Nat.Coprime P Q := by
    rw [← Nat.isCoprime_iff_coprime]
    rcases hs with h | h
    · exact ⟨F, -Q, by linear_combination hcas + h⟩
    · exact ⟨-F, Q, by linear_combination -hcas - h⟩
  set g := Nat.gcd n Q with hg
  have hgnP : Nat.gcd (n * P) Q = g := Nat.Coprime.gcd_mul_right_cancel n hPQ
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (by
    rw [hg]; intro h; rw [Nat.gcd_eq_zero_iff] at h; omega)
  refine ⟨F, G, H, Q, R, P, g, n * P / g, Q / g, rfl, hF,
    hG1, hHG, hcop, rfl, rfl, rfl,
    ⟨_, hs, hcas⟩, Nat.gcd_dvd_left _ _, hg1, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _)
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  · have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
    rwa [hgnP] at this
  · have hval : (n : ℚ) * val (n :: (List.replicate (j + 1) 11 ++ [n])) =
        ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ) := by
      dsimp [P, Q, R]
      convert palindrome_value n (by omega) j using 1
      push_cast
      ring
    have hQg : g ∣ Q := Nat.gcd_dvd_right _ _
    have hgQ : g ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hB0 : 0 < Q / g := Nat.div_pos
      (by rw [hQ]; nlinarith [u_pos11 (j + 1)]) (by omega)
    exact cond_iff_aux n j P Q _ _ g hval
      (Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _))
      (Nat.div_mul_cancel hQg) hg1 hB0 (by
        have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
        rwa [hgnP] at this)

theorem dvd_pm (M x Q e s c : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (h1 : M ∣ x * Q - e * c) (h2 : M ∣ Q ^ 2 + s) :
    M ∣ x - c * Q ∨ M ∣ x + c * Q := by
  have h3 := (h2.mul_left (s * x)).sub (h1.mul_left (s * Q))
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · right
    have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - 1 * c) =
      x + c * Q := by ring
    rwa [this] at h3
  · left
    have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - -1 * c) =
      x - c * Q := by ring
    rwa [this] at h3
  · left
    have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - 1 * c) =
      x - c * Q := by ring
    rwa [this] at h3
  · right
    have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - -1 * c) =
      x + c * Q := by ring
    rwa [this] at h3

theorem eq_one_of_window (M y : ℤ) (c : ℤ) (hc : y = M * c)
    (h0 : 0 < y) (h2 : y < M * 2) : c = 1 := by
  have hM : 0 < M := by nlinarith
  have hc0 : 0 < c := by
    by_contra hh; push Not at hh
    nlinarith
  have : c < 2 := by
    by_contra hh; push Not at hh
    nlinarith
  omega

theorem bwd_aux (A Q x : ℕ) (e s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : e = 1 ∨ e = -1)
    (hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s)
    (hdv : (A : ℤ) ∣ (x : ℤ) * Q - e * 1) (hx0 : 0 < x)
    (hxA : x < A) (hQ4 : 4 * Q ≤ A) (hQ : 1 ≤ Q)
    (hlast2 : 2 ≤ A / x) : x = Q := by
  rcases dvd_pm A x Q e s 1 hs he hdv hA2 with h | h
  · have h0 : (x : ℤ) - 1 * Q = 0 := Int.eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]; constructor <;> omega)
    omega
  · exfalso
    obtain ⟨c, hc⟩ := h
    have hc1 := eq_one_of_window A _ c hc (by omega) (by omega)
    rw [hc1] at hc
    have hxA' : x + Q = A := by omega
    have : A / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

-- The exceptional signed inverse would be R when g = n.
private theorem far {n g Q R h x A B : ℕ} (hn : 2 ≤ n)
    (hg : 1 ≤ g) (hgn : g ≤ n) (hr : 0 < R)
    (lo : 11 * R < Q) (hi : Q < 12 * R)
    (hx : x + g * Q = n * Q + R) (ha : A * g = n * (n * Q + R))
    (hb : B * g = Q) (hl : h * x ≤ A) (hu : A < (h + 1) * B)
    (hnn : n * n ≤ h) (hbnd : h * B ≤ A) (hut : A < (h + 1) * x) : False := by
  have l := Nat.mul_le_mul_right g hl
  have u := Nat.mul_lt_mul_of_pos_right hu (by omega : 0 < g)
  rw [ha] at l u
  rw [mul_assoc, hb] at u
  by_cases he : g = n
  · subst g
    have hxr : x = R := by omega
    subst x
    have hA : A = n * Q + R := by nlinarith only [ha, hn]
    by_cases hs : n ≤ 11
    · have hnR := Nat.mul_le_mul_right R hs
      have hsmall : h ≤ n * n := by
        by_contra! ht
        have := Nat.mul_le_mul_right n hbnd
        rw [mul_assoc, hb, ha] at this
        nlinarith [Nat.mul_le_mul_right Q ht]
      nlinarith [Nat.mul_le_mul_left n lo.le,
        Nat.mul_le_mul_right R (Nat.mul_le_mul_left n hs),
        Nat.mul_le_mul_right R hsmall]
    · have hlarge : n * n < h := by
        by_contra! hh
        have := Nat.mul_le_mul_right Q hh
        nlinarith [Nat.mul_le_mul_right R (show 12 ≤ n by omega)]
      have h12 := Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < n)
      nlinarith [Nat.mul_le_mul_right R hlarge,
        Nat.mul_le_mul_right R (Nat.mul_le_mul_left n (show 12 ≤ n by omega))]
  · have hqr : Q + R ≤ x := by
      nlinarith [Nat.mul_le_mul_right Q (show g + 1 ≤ n by omega)]
    have h₁ := Nat.mul_le_mul hnn hqr
    have h₂ := Nat.le_mul_of_pos_right (h * x) hg
    nlinarith [Nat.mul_lt_mul_of_pos_right
      (show n < n * n by nlinarith) hr]

-- With no cancellation, Cassini determines the inverse sign modulo P.
theorem fwd_g1 (n P Q F : ℕ) (s e : ℤ) (hs : s = 1 ∨ s = -1)
    (he : e = 1 ∨ e = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hP6 : 6 ≤ P)
    (hdv : (n : ℤ) * P ∣ Q * Q - e) : n ∣ F := by
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - 1) - (Q ^ 2 + 1) = -2 := by ring
      rw [this] at h3; exact (dvd_neg).1 h3
    have := Int.le_of_dvd (by norm_num) this
    omega
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - -1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - 1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - -1) - (Q ^ 2 + -1) = 2 := by ring
      rwa [this] at h3
    have := Int.le_of_dvd (by norm_num) this
    omega

theorem fwd (n F G H Q R P g A B n' x h : ℕ) (s e : ℤ)
    (hn : 2 ≤ n) (hF : F = 11 * G + H) (hG1 : 1 ≤ G)
    (hQ : Q = n * F + G) (hR : R = n * G + H) (hP : P = n * Q + R)
    (hs : s = 1 ∨ s = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hg1 : 1 ≤ g)
    (hgle : g ≤ n) (hA : A * g = n * P)
    (hB : B * g = Q) (hn' : n = g * n') (hA' : A = n' * P)
    (hP6 : 6 ≤ P) (hFG : 11 * H ≤ G)
    (hR1 : 1 ≤ R) (hx0 : 0 < x) (he : e = 1 ∨ e = -1)
    (hdv : (A : ℤ) ∣ (x : ℤ) * B - e)
    (hhB' : A < (h + 1) * B) (hhn : n * n ≤ h) (hxl : h * x ≤ A)
    (hbnd : h * B ≤ A) (hut : A < (h + 1) * x)
    (hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s) : n ∣ F := by
  have hn'n : n' ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left n' (by omega)
  have hxP : x < P := by
    have e1 : (n + 1) * x ≤ h * x := Nat.mul_le_mul_right x (by nlinarith)
    have e2 : n' * P ≤ n * P := Nat.mul_le_mul_right P hn'n
    have e3 : (n + 1) * x ≤ n * P := by omega
    by_contra hh; push Not at hh
    have : (n + 1) * P ≤ (n + 1) * x := Nat.mul_le_mul_left _ hh
    have : (n + 1) * P = n * P + P := by ring
    omega
  have hgQP : g * Q < P := by
    have := Nat.mul_le_mul_right Q hgle
    omega
  have hPA : (P : ℤ) ∣ A := ⟨n', by rw [hA']; push_cast; ring⟩
  have h1 : (P : ℤ) ∣ (x : ℤ) * Q - e * g := by
    have := (dvd_trans hPA hdv).mul_left (g : ℤ)
    rw [← hB]; push_cast
    have h' : (g : ℤ) * (x * B - e) = x * (B * g) - e * g := by ring
    rwa [h'] at this
  rcases dvd_pm P x Q e s g hs he h1 hQ2 with hd | hd
  · have h0 : (x : ℤ) - g * Q = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this
      rw [abs_lt]; constructor <;> omega)
    have hxg : x = g * Q := by
      have : (x : ℤ) = g * Q := by linarith
      exact_mod_cast this
    have hg1' : g = 1 := by
      by_contra hne
      have hg2 : 2 ≤ g := by omega
      have hx4 : 4 * B ≤ x := by
        rw [hxg, ← hB]
        have := Nat.mul_le_mul hg2 hg2
        calc 4 * B = (2 * 2) * B := by ring
          _ ≤ (g * g) * B := Nat.mul_le_mul_right B this
          _ = g * (B * g) := by ring
      have h4 : h * (4 * B) ≤ h * x := Nat.mul_le_mul_left h hx4
      have h5 : h * (4 * B) = 4 * (h * B) := by ring
      have h6 : (h + 1) * B = h * B + B := by ring
      have h7 : B ≤ h * B := Nat.le_mul_of_pos_left B
        (by nlinarith only [hn, hhn])
      omega
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    rw [hAn, hBQ, hxg] at hdv
    push_cast at hdv
    exact fwd_g1 n P Q F s e hs he hcas hP6 (by simpa using hdv)
  · exfalso
    obtain ⟨c, hc⟩ := hd
    have hc1 := eq_one_of_window P _ c hc (by omega) (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this ⊢; omega)
    rw [hc1] at hc
    have hxP' : x + g * Q = n * Q + R := by
      rw [← hP]
      have : ((x + g * Q : ℕ) : ℤ) = (P : ℤ) := by push_cast; rw [hc, mul_one]
      exact_mod_cast this
    have lo : 11 * R < Q := by
      rw [hQ, hR, hF]
      by_cases hz : H = 0
      · subst H; nlinarith only [hG1]
      · nlinarith only [hFG, Nat.mul_pos (by omega : 0 < n) (by omega : 0 < H)]
    have hi : Q < 12 * R := by
      rw [hQ, hR, hF]
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show H + 1 ≤ G by omega)
      rw [hv]
      nlinarith only [hn, Nat.mul_le_mul_right v hn]
    exact far hn hg1 hgle hR1 lo hi hxP' (hP ▸ hA) hB hxl hhB'
      hhn hbnd hut

theorem core (n j : ℕ) (hn : 2 ≤ n) : cond n (j + 1) ↔ n ∣ U 11 (j + 2) := by
  obtain ⟨F, G, H, Q, R, P, g, A, B, hFdef, hF, hG1, hHG,
    hcop, hQ, hR, hP, ⟨s, hs, hcas⟩, hgn, hg1,
    hA, hB, hAB, hiff⟩ := setup n j hn
  rw [hiff, ← hFdef]
  clear hiff hFdef
  have hnn : n + 1 ≤ n * n := by nlinarith
  have hnP : (n * n) * Q ≤ n * P := by rw [hP]; nlinarith
  have hQn : n < Q := by rw [hQ, hF]; nlinarith
  have hgle : g ≤ n := Nat.le_of_dvd (by omega) hgn
  have hB2 : 2 ≤ B := by
    by_contra hc; push Not at hc
    have : B * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hABsq : (n * n) * B ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g by omega)
    rw [hA, mul_assoc, hB]; exact hnP
  obtain ⟨n', hn'⟩ := hgn
  have hA' : A = n' * P := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < g by omega)
    rw [hA, hn']; ring
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hP6 : 6 ≤ P := by rw [hP]; nlinarith
  have hA4 : 4 * B ≤ A := le_trans
    (Nat.mul_le_mul_right B (show 4 ≤ n * n by nlinarith)) hABsq
  obtain ⟨x, hx0, hxA, hcong, hhead, hlast, hlast2⟩ :=
    cf_main A B hAB hB2 (by omega)
  rw [hhead, hlast]
  simp only [Option.some.injEq]
  obtain ⟨e, he, hdv⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (A : ℤ) ∣ (x : ℤ) * B - e := by
    rcases hcong with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  clear hcong
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  have hhB := Nat.div_mul_le_self A B
  have hhB' : A < (A / B + 1) * B := by
    have h1 := Nat.div_add_mod A B
    have h2 := Nat.mod_lt A (show 0 < B by omega)
    have h3 : (A / B + 1) * B = B * (A / B) + B := by ring
    omega
  have hhn : n * n ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 hABsq
  constructor
  · intro heq
    have hxl : A / B * x ≤ A := by rw [heq]; exact Nat.div_mul_le_self A x
    exact fwd n F G H Q R P g A B n' x (A / B) s e hn hF hG1
      hQ hR hP hs hcas hg1 hgle hA hB hn' hA'
      hP6 hHG hR1 hx0 he hdv hhB' hhn hxl hhB
        (by rw [heq]; exact (Nat.div_lt_iff_lt_mul hx0).mp (by omega)) hQ2
  · intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hg1' : g = 1 := by
      have hgF : g ∣ F := dvd_trans ⟨n', hn'⟩ ⟨k, hk⟩
      have hgQ : g ∣ Q := ⟨B, by rw [← hB]; ring⟩
      have hgG : g ∣ G := by
        have : g ∣ n * F := dvd_mul_of_dvd_right hgF n
        rw [hQ] at hgQ; exact (Nat.dvd_add_right this).1 hgQ
      have := Nat.dvd_gcd hgF hgG
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact Nat.dvd_one.1 this
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    have hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨k, by
      rw [hAn]
      push_cast
      rw [hk] at hcas
      push_cast at hcas
      linear_combination -hcas⟩
    have h1 : (A : ℤ) ∣ (x : ℤ) * Q - e * 1 := by rw [← hBQ, mul_one]; exact hdv
    have hxQ := bwd_aux A Q x e s hs he hA2 h1 hx0 hxA
      (hBQ ▸ hA4) (by omega) hlast2
    rw [hxQ, hBQ]

-- Rank of apparition: subtracting a zero index preserves divisibility.
private noncomputable def rank (k n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ n ∣ U k d}

private theorem rank_spec (k n : ℕ) (hn : 0 < n) :
    0 < rank k n ∧ n ∣ U k (rank k n) := by
  obtain ⟨d, hd, hz⟩ := u_period_exists k n hn
  exact Nat.sInf_mem (s := {i : ℕ | 0 < i ∧ n ∣ U k i})
    ⟨d, hd, (ZMod.natCast_eq_zero_iff _ _).mp hz⟩

private theorem rank_min {k n d : ℕ} (hd : 0 < d) (hz : n ∣ U k d) :
    rank k n ≤ d := Nat.sInf_le ⟨hd, hz⟩

private theorem rank_two (k n : ℕ) (hn : 2 ≤ n) : 2 ≤ rank k n := by
  obtain ⟨hd, hz⟩ := rank_spec k n (by omega)
  by_contra! h
  rw [show rank k n = 1 by omega] at hz
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hn) (show n ∣ 1 from hz)

private theorem rank_dvd (k n m : ℕ) (hn : 0 < n) :
    n ∣ U k m ↔ rank k n ∣ m := by
  let d := rank k n
  obtain ⟨hd, hz⟩ := rank_spec k n hn
  change 0 < d at hd
  change n ∣ U k d at hz
  change _ ↔ d ∣ m
  have hs : d - 1 + 1 = d := by omega
  have hc := (u_coprime k (d - 1)).coprime_dvd_left (hs ▸ hz)
  have shift (a : ℕ) : n ∣ U k (a + d) ↔ n ∣ U k a := by
    have h := U_add k a (d - 1)
    rw [hs] at h
    rw [h, Nat.dvd_add_right (hz.mul_right _)]
    exact ⟨hc.dvd_of_dvd_mul_left, fun ha => dvd_mul_of_dvd_right ha _⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : d ≤ m
    · have e : m - d + d = m := Nat.sub_add_cancel h
      simpa only [e, Nat.dvd_add_self_right] using
        ((shift (m - d)).trans (ih (m - d) (by omega))).trans
          (Nat.dvd_add_self_right (m := d) (n := m - d)).symm
    · cases m with
      | zero => simp [U, F]
      | succ m =>
        exact iff_of_false (fun z => h (rank_min (by omega) z))
          (fun z => h (Nat.le_of_dvd (by omega) z))

private theorem fixed_iff (n : ℕ) (hn : 2 ≤ n) :
    a n = n ↔ rank 11 n = n + 1 := by
  let d := rank 11 n
  have hd : 2 ≤ d := rank_two 11 n hn
  have hmem : d - 1 ∈ {m : ℕ | 1 ≤ m ∧ cond n m} := by
    refine ⟨by omega, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩
    rw [hj]
    apply (core n j hn).2
    exact hj ▸ (rank_spec 11 n (by omega)).2
  have hle : a n ≤ d - 1 := Nat.sInf_le hmem
  have hm : 1 ≤ a n ∧ cond n (a n) := Nat.sInf_mem ⟨_, hmem⟩
  obtain ⟨j, hj⟩ : ∃ j, a n = j + 1 := ⟨a n - 1, by omega⟩
  have hz := (core n j hn).1 (hj ▸ hm.2)
  have hmin : d ≤ j + 2 := rank_min (by omega) hz
  change _ ↔ d = n + 1
  omega

private theorem all_rank (k p : ℕ) (hp : p.Prime) :
    DividesAll k p ↔ rank k p = p + 1 := by
  have hd := rank_two k p hp.two_le
  unfold DividesAll
  rw [← recurrence_criterion]
  have h := projective_criterion k hp hd
    ((ZMod.natCast_eq_zero_iff _ _).mpr (rank_spec k p hp.pos).2)
    (fun i hi hlt hz => hlt.not_ge
      (rank_min hi ((ZMod.natCast_eq_zero_iff _ _).mp hz)))
  exact h.trans (by omega)

-- The fifth powers of the Fibonacci roots have trace eleven.
private theorem fifth (n : ℕ) : 5 * U 11 n = U 1 (5 * n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [u_next, show 5 * (n + 2) = 5 * n + 10 by ring]
    rw [show 5 * (n + 1) = 5 * n + 5 by ring] at h₁
    simp only [u_next] at h₁ ⊢
    omega

private theorem rank_fifth {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (m : ℕ) :
    rank 11 p ∣ m ↔ rank 1 p ∣ 5 * m := by
  rw [← rank_dvd _ _ _ hp.pos, ← rank_dvd _ _ _ hp.pos, ← fifth]
  have hc := (Nat.coprime_primes hp (by decide : Nat.Prime 5)).2 h5
  exact ⟨fun h => dvd_mul_of_dvd_right h _, hc.dvd_of_dvd_mul_left⟩

-- Quadratic algebra: the coefficient of the root in its m-th power is U(m).
private abbrev Quad (R : Type*) [CommRing R] (k : ℕ) :=
  QuadraticAlgebra R 1 (k : R)

private abbrev root (R : Type*) [CommRing R] (k : ℕ) : Quad R k :=
  QuadraticAlgebra.omega

private theorem root_pow (R : Type*) [CommRing R] (k m : ℕ) :
    root R k ^ (m + 1) = (⟨U k m, U k (m + 1)⟩ : Quad R k) := by
  induction m with
  | zero => simp [root, QuadraticAlgebra.omega, U, F]
  | succ m ih =>
    rw [pow_succ', ih, QuadraticAlgebra.omega_mul_mk, u_next]
    push_cast
    congr 1 <;> ring

private theorem root_im (R : Type*) [CommRing R] (k m : ℕ) :
    (root R k ^ m).im = U k m := by
  cases m with
  | zero => simp [QuadraticAlgebra.im_one, U, F]
  | succ m => rw [root_pow]

-- One extra factor of p is gained on multiplying a zero index by p.
private theorem lift_zero {p : ℕ} (hp : p.Prime) (k e m : ℕ)
    (hz : p ^ (e + 1) ∣ U k m) : p ^ (e + 2) ∣ U k (m * p) := by
  cases m with
  | zero => simp [U, F]
  | succ m =>
    let R := Quad ℤ k
    let w := root ℤ k
    let x : R := (U k (m + 1) : R) * w
    let y : R := U k m
    have he : w ^ (m + 1) = x + y := by
      rw [root_pow]
      ext <;> simp [x, y, w, R, Quad, root]
    have hx : (p : R) ^ (e + 1) ∣ x := by
      obtain ⟨c, hc⟩ := hz
      refine ⟨c * w, ?_⟩
      dsimp [x]
      rw [hc]
      push_cast
      ring
    have h₁ : (p : R) ^ (e + 2) ∣ x ^ p := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd hx p)
      rw [← pow_mul]
      exact pow_dvd_pow _ (by nlinarith [hp.two_le])
    have h₂ : (p : R) ^ (e + 2) ∣ p * x := by
      rw [pow_succ', pow_succ']
      exact mul_dvd_mul_left _ (by simpa [pow_succ'] using hx)
    have h := hp.dvd_add_pow_sub_pow_of_dvd x y h₁ h₂
    rw [← he, ← pow_mul] at h
    have hj : (p : R) ^ (e + 2) =
        algebraMap ℤ R ((p : ℤ) ^ (e + 2)) := by simp
    rw [hj, QuadraticAlgebra.algebraMap_dvd_iff] at h
    have hy : (y ^ p).im = 0 := by
      change (((U k m : ℕ) : R) ^ p).im = 0
      rw [← Nat.cast_pow, QuadraticAlgebra.im_natCast]
    have hv := h.2
    rw [QuadraticAlgebra.im_sub, hy, sub_zero, root_im] at hv
    exact_mod_cast hv

private theorem lift_rank {p : ℕ} (hp : p.Prime) (k j : ℕ) :
    p ^ (j + 1) ∣ U k (rank k p * p ^ j) := by
  induction j with
  | zero => simpa using (rank_spec k p hp.pos).2
  | succ j ih =>
    simpa only [pow_succ p j, ← mul_assoc] using
      lift_zero hp k j _ ih

-- Frobenius sends the discriminant root to plus or minus itself.
private theorem prime_sign {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    let c := (5 : ZMod p) ^ (p / 2)
    (c = 1 → p ∣ U 1 (p - 1)) ∧ (c = -1 → p ∣ U 1 (p + 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let R := Quad (ZMod p) 1
  let w := root (ZMod p) 1
  let f := algebraMap (ZMod p) R
  let : CharP R p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  have hsq : w * w = w + 1 := by
    ext <;> simp [w, root] <;> rfl
  have hdisc : (2 * w - 1) ^ 2 = (5 : R) := by
    linear_combination 4 * hsq
  have he := hp.eq_two_or_odd.resolve_left h₂
  have hhalf : 2 * (p / 2) + 1 = p := by omega
  have htwo : (2 : R) ^ p = 2 := by
    simpa only [map_pow, map_ofNat] using
      congrArg f (ZMod.pow_card (2 : ZMod p))
  have hpow : 2 * w ^ p - 1 =
      (5 : R) ^ (p / 2) * (2 * w - 1) := by
    calc
      _ = (2 * w - 1) ^ p := by rw [sub_pow_char, mul_pow, htwo, one_pow]
      _ = _ := by
        conv_lhs => arg 2; rw [← hhalf]
        rw [pow_succ, pow_mul, hdisc]
  have cancel {a b : R} (h : 2 * a = 2 * b) : a = b := by
    have hn : (2 : ZMod p) ≠ 0 := by
      intro hz
      have h := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have := Nat.le_of_dvd (by decide) h
      have := hp.two_le
      omega
    have hu := congrArg (fun z : R => f (2 : ZMod p)⁻¹ * z) h
    simpa only [← mul_assoc, ← map_ofNat f 2, ← map_mul,
      inv_mul_cancel₀ hn, map_one, one_mul] using hu
  have unit : w * (w - 1) = 1 := by linear_combination hsq
  constructor <;> intro hc
  · have hc' : (5 : R) ^ (p / 2) = 1 := by
      simpa only [map_pow, map_ofNat, map_one, map_neg] using congrArg f hc
    rw [hc', one_mul] at hpow
    have h := cancel (sub_left_inj.mp hpow)
    have hpred : p - 1 + 1 = p := by omega
    have hfull : w ^ (p - 1) = 1 := by
      calc
        _ = w ^ (p - 1) * (w * (w - 1)) := by rw [unit, mul_one]
        _ = w ^ p * (w - 1) := by rw [← mul_assoc, ← pow_succ, hpred]
        _ = 1 := by rw [h, unit]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← root_im (ZMod p), ← show w = root (ZMod p) 1 from rfl, hfull]
    rfl
  · have hc' : (5 : R) ^ (p / 2) = -1 := by
      simpa only [map_pow, map_ofNat, map_one, map_neg] using congrArg f hc
    rw [hc'] at hpow
    have h : w ^ p = 1 - w := cancel (by linear_combination hpow)
    have hfull : w ^ (p + 1) = -1 := by
      rw [pow_succ, h]
      linear_combination -hsq
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← root_im (ZMod p), ← show w = root (ZMod p) 1 from rfl, hfull]
    simp [QuadraticAlgebra.im_one]

private theorem five_ne {p : ℕ} (hp : p.Prime) (h : p ≠ 5) :
    (5 : ZMod p) ≠ 0 := fun z => h
      ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        ((ZMod.natCast_eq_zero_iff 5 p).mp z))

private theorem prime_index {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (h₅ : p ≠ 5) : rank 1 p ∣ p - 1 ∨ rank 1 p ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hs, ht⟩ := prime_sign hp h₂
  rw [← rank_dvd _ _ _ hp.pos, ← rank_dvd _ _ _ hp.pos]
  exact (ZMod.pow_div_two_eq_neg_one_or_one p (five_ne hp h₅)).imp hs ht

private theorem small_rank {k p d : ℕ} (hp : 2 ≤ p) (hd : d.Prime)
    (hz : p ∣ U k d) : rank k p = d := by
  have h := hd.eq_one_or_self_of_dvd _ ((rank_dvd k p d (by omega)).mp hz)
  have := rank_two k p hp
  omega

private theorem rank_11_dvd {p : ℕ} (hp : p.Prime) (h₅ : p ≠ 5) :
    rank 11 p ∣ rank 1 p :=
  (rank_fifth hp h₅ _).2 (dvd_mul_left _ _)

private theorem prime_bridge {p : ℕ} (hp : p.Prime) :
    rank 1 p = p + 1 ↔ rank 11 p = p + 1 := by
  rcases eq_or_ne p 2 with rfl | h₂
  · rw [small_rank (k := 1) (d := 3) (by decide : 2 ≤ 2)
          (by decide) (by decide),
        small_rank (k := 11) (d := 3) (by decide : 2 ≤ 2)
          (by decide) (by decide)]
  rcases eq_or_ne p 5 with rfl | h₅
  · rw [small_rank (k := 1) (d := 5) (by decide : 2 ≤ 5)
          (by decide) (by decide),
        small_rank (k := 11) (d := 5) (by decide : 2 ≤ 5)
          (by decide) (by decide)]
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have idx := prime_index hp h₂ h₅
  have hle : rank 1 p ≤ p + 1 := by
    rcases idx with h | h
    · have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  have hdiv := rank_11_dvd hp h₅
  have hr := rank_spec 1 p hp.pos
  constructor
  · intro h
    have hcop : (p + 1).Coprime 5 := by
      apply Nat.Coprime.symm
      apply (Nat.prime_five.coprime_iff_not_dvd).2
      intro hd
      have hmod : (p : ZMod 5) = (4 : ℕ) :=
        (ZMod.natCast_eq_natCast_iff p 4 5).2 (by
          change p % 5 = 4 % 5
          omega)
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hsq : IsSquare (5 : ZMod p) := by
        apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
          (p := 5) (q := p) (by decide) h₂).mp
        rw [hmod]
        exact ⟨2, by decide⟩
      have hz := (prime_sign hp h₂).1
        ((ZMod.euler_criterion p (five_ne hp h₅)).mp hsq)
      have hdvd := (rank_dvd 1 p _ hp.pos).1 hz
      rw [h] at hdvd
      have := Nat.le_of_dvd (show 0 < p - 1 by omega) hdvd
      omega
    have hback := (rank_fifth hp h₅ (rank 11 p)).mp dvd_rfl
    rw [h] at hback hdiv
    exact Nat.dvd_antisymm hdiv (hcop.dvd_of_dvd_mul_left hback)
  · intro h
    rw [h] at hdiv
    exact le_antisymm hle (Nat.le_of_dvd hr.1 hdiv)

-- When the rank is n+1, prime-power lifting adds no new index factors:
-- the rank is already coprime to each prime dividing n.
private theorem cover {n M : ℕ} (hn : 2 ≤ n) (h : rank 11 n = n + 1)
    (hm : ∀ p ∈ n.primeFactors, rank 11 p ∣ M) : n + 1 ∣ M := by
  rw [← h, ← rank_dvd _ _ _ (by omega)]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p j hp hj
  cases j with
  | zero => simp
  | succ j =>
    have hpow : 0 < p ^ (j + 1) := pow_pos hp.pos _
    have hpn : p ∣ n := dvd_trans (dvd_pow_self _ (by omega)) hj
    have hz := (rank_spec 11 n (by omega)).2
    rw [h] at hz
    let d := rank 11 (p ^ (j + 1))
    have hd : d ∣ n + 1 := (rank_dvd _ _ _ hpow).1 (dvd_trans hj hz)
    have hc : d.Coprime p := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.2
      intro hp'
      have := (Nat.dvd_add_right hpn).mp (dvd_trans hp' hd)
      exact hp.not_dvd_one this
    have hl := (rank_dvd _ _ _ hpow).1 (lift_rank hp 11 j)
    apply (rank_dvd _ _ _ hpow).2
    exact dvd_trans ((hc.pow_right j).dvd_of_dvd_mul_right hl)
      (hm p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))

-- For odd primes other than five, the rank divides twice a small index.
private theorem half_index {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (h₅ : p ≠ 5) :
    ∃ b : ℕ, 0 < b ∧ 2 * b ≤ p + 1 ∧ rank 11 p ∣ 2 * b := by
  have hodd := hp.eq_two_or_odd.resolve_left h₂
  have hp2 := hp.two_le
  rcases prime_index hp h₂ h₅ with h | h
  · refine ⟨p / 2, by omega, by omega, ?_⟩
    rw [show 2 * (p / 2) = p - 1 by omega]
    exact dvd_trans (rank_11_dvd hp h₅) h
  · refine ⟨p / 2 + 1, by omega, by omega, ?_⟩
    rw [show 2 * (p / 2 + 1) = p + 1 by omega]
    exact dvd_trans (rank_11_dvd hp h₅) h

private theorem scale_prod {S : Finset ℕ} {b : ℕ → ℕ}
    (hb : ∀ p ∈ S, 3 * b p ≤ 2 * p) :
    3 ^ S.card * (∏ p ∈ S, b p) ≤ 2 ^ S.card * ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have hq' := hb q (Finset.mem_insert_self _ _)
    have hs := ih (fun p hp => hb p (Finset.mem_insert_of_mem hp))
    rw [Finset.card_insert_of_notMem hq, Finset.prod_insert hq,
      Finset.prod_insert hq, pow_succ, pow_succ]
    convert Nat.mul_le_mul hq' hs using 1 <;> ring

private theorem scale_even (r : ℕ) (hr : 1 ≤ r) : 3 * 2 ^ r ≤ 2 * 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with h | h
    · subst r; decide
    · rw [pow_succ, pow_succ]
      nlinarith only [ih h, Nat.zero_le (3 ^ r)]

private theorem scale_odd (r : ℕ) (hr : 2 ≤ r) : 2 * 2 ^ r ≤ 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 2 ≤ r
    · rw [pow_succ, pow_succ]
      nlinarith only [ih h, Nat.zero_le (3 ^ r)]
    · have : r = 1 := by omega
      subst r
      decide

private theorem fixed_prime {n : ℕ} (hn : 2 ≤ n) (h : rank 11 n = n + 1) :
    n.Prime := by
  classical
  have rank2 : rank 11 2 = 3 := small_rank (by decide) (by decide) (by decide)
  have rank5 : rank 11 5 = 5 := small_rank (by decide) (by decide) (by decide)
  have loc {p : ℕ} (hd : p ∣ n) (hp : p.Prime) : rank 11 p ∣ n + 1 := by
    rw [← h, ← rank_dvd _ _ _ hp.pos]
    exact dvd_trans hd (rank_spec 11 n (by omega)).2
  have h₅ : ¬5 ∣ n := by
    intro hd
    have hz := loc hd Nat.prime_five
    rw [rank5] at hz
    omega
  let S := n.primeFactors.erase 2
  have halves (p : ℕ) (hp : p ∈ S) :
      ∃ b : ℕ, 0 < b ∧ 2 * b ≤ p + 1 ∧ rank 11 p ∣ 2 * b := by
    obtain ⟨h₂, hm⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hm
    exact half_index hpr h₂ (fun e => h₅ (e ▸ hd))
  let b (p : ℕ) := if hp : p ∈ S then (halves p hp).choose else 1
  have hb (p : ℕ) (hp : p ∈ S) :
      0 < b p ∧ 2 * b p ≤ p + 1 ∧ rank 11 p ∣ 2 * b p := by
    simpa only [b, dif_pos hp] using (halves p hp).choose_spec
  let B := ∏ p ∈ S, b p
  let P := ∏ p ∈ S, p
  have hB : 0 < B := Finset.prod_pos fun p hp => (hb p hp).1
  have scaled : 3 ^ S.card * B ≤ 2 ^ S.card * P := by
    apply scale_prod
    intro p hp
    have ⟨h₂, hm⟩ := Finset.mem_erase.mp hp
    have := (Nat.mem_primeFactors.mp hm).1.two_le
    have := (hb p hp).2.1
    omega
  have rad := Nat.le_of_dvd (by omega : 0 < n) (Nat.prod_primeFactors_dvd n)
  by_cases even : 2 ∈ n.primeFactors
  · have hd := Nat.dvd_of_mem_primeFactors even
    have hp2 : P * 2 ≤ n := by
      change (∏ p ∈ n.primeFactors.erase 2, p) * 2 ≤ n
      rwa [Finset.prod_erase_mul _ (fun p => p) even]
    have dvdM : n + 1 ∣ 3 * B := by
      apply cover hn h
      intro p hp
      rcases eq_or_ne p 2 with rfl | h₂
      · rw [rank2]; exact dvd_mul_right _ _
      have hs : p ∈ S := Finset.mem_erase.mpr ⟨h₂, hp⟩
      have hc : (rank 11 p).Coprime 2 := by
        apply Nat.coprime_two_right.mpr
        apply Nat.odd_iff.mpr
        have hz := loc (Nat.dvd_of_mem_primeFactors hp)
          (Nat.mem_primeFactors.mp hp).1
        by_contra! he
        have h2 : 2 ∣ rank 11 p := by omega
        have := dvd_trans h2 hz
        omega
      have hbp := hc.dvd_of_dvd_mul_left (hb p hs).2.2
      exact dvd_trans hbp (dvd_trans (Finset.dvd_prod_of_mem b hs)
        (dvd_mul_left B 3))
    have lower := Nat.le_of_dvd (by positivity : 0 < 3 * B) dvdM
    by_cases hr : S.card = 0
    · have he := Finset.card_eq_zero.mp hr
      have : B = 1 := by simp [B, he]
      have : n = 2 := by omega
      exact this ▸ Nat.prime_two
    · have hs := Nat.mul_le_mul_right P (scale_even S.card (by omega))
      have ht : 3 ^ S.card * (3 * B) ≤ 3 ^ S.card * (2 * P) := by
        nlinarith only [scaled, hs]
      have := Nat.le_of_mul_le_mul_left ht (by positivity)
      omega
  · have he : S = n.primeFactors := Finset.erase_eq_of_notMem even
    have hpN : P ≤ n := by simpa [P, he] using rad
    have dvdM : n + 1 ∣ 2 * B := by
      apply cover hn h
      intro p hp
      have hs : p ∈ S := he ▸ hp
      exact dvd_trans (hb p hs).2.2
        (mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem b hs))
    have lower := Nat.le_of_dvd (by positivity : 0 < 2 * B) dvdM
    by_cases hr : 2 ≤ S.card
    · have hs := Nat.mul_le_mul_right P (scale_odd S.card hr)
      have ht : 3 ^ S.card * (2 * B) ≤ 3 ^ S.card * P := by
        nlinarith only [scaled, hs]
      have := Nat.le_of_mul_le_mul_left ht (by positivity)
      omega
    · by_cases hz : S.card = 0
      · have : B = 1 := by simp [B, Finset.card_eq_zero.mp hz]
        omega
      obtain ⟨p, hs⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
      have hm : p ∈ S := by simp [hs]
      have primes := Nat.mem_primeFactors.mp (he ▸ hm)
      have := (hb p hm).2.1
      have hb' : B = b p := by simp [B, hs]
      have := Nat.le_of_dvd (by omega : 0 < n) primes.2.1
      exact (show p = n by omega) ▸ primes.1

end Oeisa213900

theorem OMA.solution : type_of% @OMA.S_oeis_a213900.main := by
  constructor
  · intro n hn
    rw [Oeisa213900.fixed_iff n hn]
    constructor
    · intro h
      have hp := Oeisa213900.fixed_prime hn h
      exact ⟨hp, (Oeisa213900.all_rank 1 n hp).2
        ((Oeisa213900.prime_bridge hp).2 h)⟩
    · rintro ⟨hp, ha⟩
      exact (Oeisa213900.prime_bridge hp).1 ((Oeisa213900.all_rank 1 n hp).1 ha)
  · intro p hp
    rw [Oeisa213900.all_rank 1 p hp, Oeisa213900.all_rank 11 p hp]
    exact Oeisa213900.prime_bridge hp
