import OMAStatements.S_oeis_a213899

namespace OMA.S_oeis_a213899

private def cfList : ℕ → ℚ → List ℤ
  | 0, _ => []
  | f + 1, q => if q = ⌊q⌋ then [⌊q⌋] else ⌊q⌋ :: cfList f (1 / (q - ⌊q⌋))

private def modelProdCF (n m : ℕ) : List ℤ :=
  let q : ℚ := n * val (n :: List.replicate m 10 ++ [n])
  cfList (q.den + 1) q

private def F (f1 f2 : ℕ) : ℕ → ℕ
  | 0 => f1
  | 1 => f2
  | n + 2 => 10 * F f1 f2 (n + 1) + F f1 f2 n

private def U : ℕ → ℕ := F 0 1

private theorem u_next (n : ℕ) : U (n + 2) = 10 * U (n + 1) + U n := rfl

private theorem u_pos (n : ℕ) : 0 < U (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [u_next]; omega

private theorem cf_cons {x : ℕ} {xs : List ℕ} (hx : xs ≠ []) :
    val (x :: xs) = x + 1 / val xs := by
  cases xs with
  | nil => contradiction
  | cons y ys => rfl

private theorem continued_tail_aux (p : ℕ) (hp : 0 < p) (m : ℕ) :
    val (List.replicate (m + 1) 10 ++ [p]) =
      ((p * U (m + 2) + U (m + 1) : ℕ) : ℚ) / (p * U (m + 1) + U m : ℕ) := by
  induction m with
  | zero =>
      simp [List.replicate_succ, val, U, F]
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, cf_cons (by simp), ih]
      have hb : 0 < p * U (m + 2) + U (m + 1) := by
        have hu := u_pos m
        omega
      have ha : 0 < p * U (m + 1) + U m := by
        have hpu := Nat.mul_pos hp (u_pos m)
        omega
      have hb' : (((p * U (m + 2) + U (m + 1) : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast hb.ne'
      have ha' : (((p * U (m + 1) + U m : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast ha.ne'
      rw [show m + 1 + 2 = (m + 1) + 2 by rfl, u_next (m + 1)]
      push_cast at hb' ha' ⊢
      simp only [one_div_div]
      field_simp [hb']
      have hrel : (U (m + 2) : ℚ) = 10 * U (m + 1) + U m := by
        exact_mod_cast u_next m
      linear_combination -hrel

private theorem cassini (m : ℕ) :
    (U (m + 2) : ℤ) * U m - (U (m + 1) : ℤ)^2 = (-1 : ℤ)^(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [show m + 1 + 2 = (m + 1) + 2 by rfl, u_next (m + 1), pow_succ]
      have h : (U (m + 2) : ℤ) = 10 * U (m + 1) + U m := by exact_mod_cast u_next m
      push_cast
      linear_combination -ih - (U (m+2) : ℤ) * h

private theorem palindrome_value (p : ℕ) (hp : 0 < p) (m : ℕ) :
    (p : ℚ) * val (p :: (List.replicate (m + 1) 10 ++ [p])) =
      ((p * (p ^ 2 * U (m + 2) + 2 * p * U (m + 1) + U m) : ℕ) : ℚ) /
        (p * U (m + 2) + U (m + 1) : ℕ) := by
  rw [cf_cons (by simp), continued_tail_aux p hp m]
  have hb : 0 < p * U (m + 2) + U (m + 1) := by
    have hu := u_pos m
    omega
  have ha : 0 < p * U (m + 1) + U m := by
    have hpu := Nat.mul_pos hp (u_pos m)
    omega
  have hb' : (((p * U (m + 2) + U (m + 1) : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast hb.ne'
  have ha' : (((p * U (m + 1) + U m : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast at hb' ha' ⊢
  simp only [one_div_div]
  field_simp [hb']
  ring

private theorem palindrome_det (p : ℤ) (m : ℕ) :
    (p ^ 2 * (U (m + 2) : ℤ) + 2 * p * U (m + 1) + U m) * U (m + 2) -
      (p * U (m + 2) + U (m + 1)) ^ 2 = (-1 : ℤ) ^ (m + 1) := by
  linear_combination cassini m

private theorem F_repr (x y n : ℕ) :
    F x y (n + 1) = U (n + 1) * y + U n * x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [F, U]
  | one => simp [F, U]
  | more n h₀ h₁ =>
      change F x y ((n + 1) + 2) = U ((n + 1) + 2) * y + U (n + 2) * x
      rw [F, h₀, h₁, u_next (n + 1), u_next n]
      ring

private theorem F_shift (x y a n : ℕ) :
    F (F x y a) (F x y (a + 1)) n = F x y (a + n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
      rw [F, h₀, h₁, show a + (n + 2) = (a + n) + 2 by omega, F]
      simp [Nat.add_assoc]

private theorem U_add (a n : ℕ) :
    U (a + (n + 1)) = U (n + 1) * U (a + 1) + U n * U a := by
  rw [← show F (U a) (U (a + 1)) (n + 1) = U (a + (n + 1)) from F_shift 0 1 a (n + 1)]
  exact F_repr (U a) (U (a + 1)) n

private theorem F_combine (x y a n : ℕ) :
    F x y (a + (n + 1)) = U (n + 1) * F x y (a + 1) + U n * F x y a := by
  rw [← F_shift x y a]
  exact F_repr _ _ n

private theorem U_cross (m n : ℕ) :
    (U (m + (n + 1)) : ℤ) * U (m + 1) -
      (U (m + 1 + (n + 1)) : ℤ) * U m = -((-1 : ℤ)^(m+1)) * U (n+1) := by
  rw [U_add m n, U_add (m + 1) n]
  push_cast
  linear_combination -(U (n + 1) : ℤ) * cassini m

private def nextPair (p : ℕ) : Equiv.Perm (ZMod p × ZMod p) where
  toFun x := (x.2, 10*x.2 + x.1)
  invFun x := (x.2 - 10*x.1, x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem nextPair_pow (p n : ℕ) :
    (nextPair p ^ n) (0,1) = ((U n : ZMod p), (U (n + 1) : ZMod p)) := by
  induction n with
  | zero => simp [U, F]
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change ((U (n + 1) : ZMod p), 10 * (U (n+1) : ZMod p) + U n) =
        ((U (n + 1) : ZMod p), (U (n + 2) : ZMod p))
      rw [u_next, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem u_period_exists (p : ℕ) (hp : p.Prime) :
    ∃ d : ℕ, 0 < d ∧ (U d : ZMod p) = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  use orderOf (nextPair p)
  refine ⟨orderOf_pos _, ?_⟩
  have h := nextPair_pow p (orderOf (nextPair p))
  rw [pow_orderOf_eq_one] at h
  exact (congrArg Prod.fst h).symm

private theorem projective_criterion {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hzero : (U d : ZMod p) = 0)
    (hmin : ∀ i : ℕ, 0 < i → i < d → (U i : ZMod p) ≠ 0) :
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃ n, p ∣ F x y n) ↔ d - 1 = p := by
  let : Fact p.Prime := ⟨hp⟩
  let slope : Fin (d-1) → ZMod p := fun i => -(U i.val : ZMod p) / U (i.val+1)
  have denom (i : Fin (d-1)) : (U (i.val+1) : ZMod p) ≠ 0 :=
    hmin _ (by omega) (by have := i.isLt; omega)
  have distinct (i j : Fin (d-1)) (hij : i.val < j.val) : slope i ≠ slope j := by
    intro heq
    change -(U i.val : ZMod p) / U (i.val+1) = -(U j.val : ZMod p) / U (j.val+1) at heq
    have hprod := (div_eq_div_iff (denom i) (denom j)).mp heq
    let k := j.val - i.val - 1
    have hk : i.val + (k+1) = j.val := by dsimp [k]; omega
    have hk' : i.val + 1 + (k+1) = j.val+1 := by omega
    have hz := congrArg (fun z : ℤ => (z : ZMod p)) (U_cross i.val k)
    rw [hk, hk'] at hz
    push_cast at hz
    have hmul : -((-1 : ZMod p)^(i.val+1)) * (U (k+1) : ZMod p) = 0 := by
      linear_combination hprod - hz
    exact hmin (k+1) (by omega) (by have := j.isLt; omega)
      ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))
  have hinj : Function.Injective slope := by
    intro i j heq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((distinct i j h) heq)
    · exact h
    · exact False.elim ((distinct j i h) heq.symm)
  have small (x y : ℕ) (h : ∃ n, p ∣ F x y n) : ∃ n < d, p ∣ F x y n := by
    classical
    let n := Nat.find h
    have hn := Nat.find_spec h
    refine ⟨n,?_,hn⟩
    by_contra! hnd
    have hsplit : n-d+(d-1+1) = n := by omega
    have hdd : d-1+1 = d := by omega
    have hcast := congrArg (fun t : ℕ => (t : ZMod p)) (F_combine x y (n-d) (d-1))
    rw [hsplit, hdd] at hcast
    push_cast at hcast
    have hz : (F x y n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
    rw [hzero, zero_mul, zero_add, hz] at hcast
    have hmul := (mul_eq_zero.mp hcast.symm).resolve_left (hmin (d-1) (by omega) (by omega))
    exact Nat.find_min h (by change n-d<n; omega) ((ZMod.natCast_eq_zero_iff _ _).mp hmul)
  have equivalence : (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃ n, p ∣ F x y n) ↔
      Function.Surjective slope := by
    constructor
    · intro h t
      obtain ⟨n,hn,hz⟩ := small 1 (p+t.val) (h 1 (p+t.val) (by omega) (by have := hp.two_le; omega))
      cases n with
      | zero => simpa [F] using hp.not_dvd_one hz
      | succ i =>
          let j : Fin (d-1) := ⟨i,by omega⟩
          refine ⟨j,?_⟩
          have hcast : (F 1 (p+t.val) (i+1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
          rw [F_repr 1 (p+t.val) i] at hcast
          push_cast at hcast
          simp only [ZMod.natCast_self, ZMod.natCast_zmod_val, zero_add, mul_one] at hcast
          change -(U i : ZMod p) / U (i+1) = t
          apply (div_eq_iff (denom j)).mpr
          linear_combination -hcast
    · intro h x y _ _
      by_cases hx : (x : ZMod p) = 0
      · exact ⟨0,(ZMod.natCast_eq_zero_iff _ _).mp hx⟩
      obtain ⟨i,hi⟩ := h ((y : ZMod p) / x)
      refine ⟨i.val+1,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
      rw [F_repr]
      push_cast
      change -(U i.val : ZMod p) / U (i.val+1) = y / x at hi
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

private theorem sign_det (p m : ℕ) :
    let c := U (m + 2)
    let v := U (m + 1)
    let w := U m
    let b := p*c+v
    let a := p^2*c+2*p*v+w
    b^2+1 = a*c ∨ (a*c+1 = b^2 ∧ Odd (m+1)) := by
  dsimp only
  have h := palindrome_det (p : ℤ) m
  rcases Nat.even_or_odd (m+1) with he | ho
  · rw [he.neg_one_pow] at h
    left
    exact_mod_cast (by linarith only [h] :
      ((p : ℤ)*U (m+2)+U (m+1))^2+1 =
        ((p : ℤ)^2*U (m+2)+2*(p : ℤ)*U (m+1)+U m)*U (m+2))
  · rw [ho.neg_one_pow] at h
    right
    refine ⟨?_,ho⟩
    exact_mod_cast (by linarith only [h] :
      ((p : ℤ)^2*U (m+2)+2*(p : ℤ)*U (m+1)+U m)*U (m+2)+1 =
      ((p : ℤ)*U (m+2)+U (m+1))^2)

private theorem coprime_det {a b c : ℕ}
    (h : b^2+1 = a*c ∨ a*c+1 = b^2) : a.Coprime b := by
  have has : a.gcd b ∣ a*c := (Nat.gcd_dvd_left _ _).mul_right c
  have hbs : a.gcd b ∣ b^2 := (Nat.gcd_dvd_right _ _).pow (by decide)
  have ho : a.gcd b ∣ 1 := by
    rcases h with h | h
    · simpa [← h] using (Nat.dvd_sub has hbs)
    · simpa [← h] using (Nat.dvd_sub hbs has)
  exact Nat.dvd_one.mp ho

private theorem u_ge_ten (m : ℕ) : 10 * U m ≤ U (m+1) := by
  cases m with
  | zero => decide
  | succ m => rw [u_next]; omega

private def euc : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, a, b =>
    if b = 0 then [] else
      (a / b) :: if a % b = 0 then [] else euc fuel b (a % b)

private theorem euc_agrees (fuel a b : ℕ) (hb : 0 < b) :
    cfList fuel ((a : ℚ) / b) = (euc fuel a b).map (fun n : ℕ => (n : ℤ)) := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ fuel ih =>
      have hfloor : ⌊(a : ℚ) / b⌋ = ((a / b : ℕ) : ℤ) := by
        rw [Rat.floor_natCast_div_natCast, Int.natCast_ediv]
      have hbn : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      have hsub : (a : ℚ) / b - ((a / b : ℕ) : ℚ) = ((a % b : ℕ) : ℚ) / b := by
        have h : ((a % b : ℕ) : ℚ) + (b : ℚ) * ((a / b : ℕ) : ℚ) = (a : ℚ) := by
          exact_mod_cast Nat.mod_add_div a b
        field_simp [hbn]
        linarith only [h]
      rw [euc, if_neg hb.ne', cfList, hfloor]
      simp only [Int.cast_natCast]
      by_cases he : a % b = 0
      · have hzero : (a : ℚ) / b = ((a / b : ℕ) : ℚ) := by
          rw [he] at hsub
          exact sub_eq_zero.mp (by simpa using hsub)
        simp [he, hzero]
      · have hr : 0 < a % b := Nat.pos_of_ne_zero he
        have hne : (a : ℚ) / b ≠ ((a / b : ℕ) : ℚ) := by
          intro hk
          rw [hk, sub_self] at hsub
          exact (div_ne_zero (by exact_mod_cast he) hbn) hsub.symm
        simp only [if_neg hne, if_neg he, List.map_cons, hsub, one_div_div]
        rw [ih b (a % b) hr]

private theorem euc_nonempty (fuel a b : ℕ) (hf : 0 < fuel) (hb : 0 < b) :
    euc fuel a b ≠ [] := by
  cases fuel with
  | zero => omega
  | succ f => simp [euc, hb.ne']

private theorem euc_terminal (fuel a b : ℕ) (hab : b < a) (hb : 1 < b)
    (hc : a.Coprime b) (hf : b < fuel) :
    ∃ q P Q R S : ℕ, (euc fuel a b).getLastD 0 = q ∧ 2 ≤ q ∧
      0 < P ∧ 0 < Q ∧ R ≤ P ∧ S ≤ Q ∧
      a = q * P + R ∧ b = q * Q + S ∧
      (b * P + 1 = a * Q ∨ a * Q + 1 = b * P) := by
  induction fuel generalizing a b with
  | zero => omega
  | succ fuel ih =>
      have hb0 : b ≠ 0 := by omega
      let d := a / b
      have hdiv : a % b + b * d = a := Nat.mod_add_div a b
      have hd : 0 < d := Nat.div_pos hab.le (by omega)
      have hmod : 0 < a % b := by
        by_contra! h
        have hz : a % b = 0 := by omega
        have hg := hc.gcd_eq_one
        rw [Nat.gcd_comm, Nat.gcd_rec b a, hz, Nat.gcd_zero_left] at hg
        omega
      have hrlt := Nat.mod_lt a (by omega : 0 < b)
      rw [euc, if_neg hb0, if_neg hmod.ne']
      by_cases hr : a % b = 1
      · rw [hr] at hdiv ⊢
        have hent : euc fuel b 1 = [b] := by
          cases fuel with
          | zero => omega
          | succ f => simp [euc, Nat.mod_one]
        rw [hent]
        refine ⟨b, d, 1, 1, 0, by simp, by omega, hd, by decide, by omega, by omega,
          ?_, by simp, Or.inl ?_⟩
        · omega
        · omega
      · have hrc : b.Coprime (a % b) := by
          rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec b a, Nat.gcd_comm]
          exact hc.gcd_eq_one
        obtain ⟨q,P,Q,R,S,hq,hq2,hP,hQ,hRP,hSQ,ha',hb',hdet⟩ :=
          ih b (a % b) hrlt (by omega) hrc (by omega)
        have hpref : ((a / b) :: euc fuel b (a % b)).getLastD 0 = q := by
          have hn := euc_nonempty fuel b (a % b) (by omega) hmod
          cases hlist : euc fuel b (a % b) with
          | nil => contradiction
          | cons x xs => simpa only [hlist, List.getLastD_cons] using hq
        refine ⟨q, d * P + Q, P, d * R + S, R, hpref, hq2, by omega, hP,
          Nat.add_le_add (Nat.mul_le_mul_left _ hRP) hSQ, hRP, ?_, ha', ?_⟩
        · calc
            a = a % b + b * d := hdiv.symm
            _ = q * (d * P + Q) + (d * R + S) := by rw [hb', ha']; ring
        · rcases hdet with hdet | hdet
          · right
            rw [← hdiv]
            linear_combination hdet
          · left
            rw [← hdiv]
            linear_combination hdet

private def SignedInverse (b a d : ℕ) : Prop :=
  (a : ZMod b) * (d : ZMod b) = 1 ∨ (a : ZMod b) * (d : ZMod b) = -1

private theorem signed_of_det {a b P D : ℕ}
    (h : b * P + 1 = a * D ∨ a * D + 1 = b * P) : SignedInverse b a D := by
  rcases h with h | h
  · left
    have h' := congrArg (fun x : ℕ => (x : ZMod b)) h
    simpa [ZMod.natCast_self] using h'.symm
  · right
    have h' := congrArg (fun x : ℕ => (x : ZMod b)) h
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_mul] at h'
    exact eq_neg_of_add_eq_zero_left h'

private theorem signed_inverse_unique {b a d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hbd : 2 * d ≤ b) (hbe : 2 * e ≤ b) (hsd : SignedInverse b a d)
    (hse : SignedInverse b a e) : d = e := by
  have hcomm : ((a : ZMod b) * (d : ZMod b)) * (e : ZMod b) =
      ((a : ZMod b) * (e : ZMod b)) * (d : ZMod b) := by ring
  have hcases : (d : ZMod b) = (e : ZMod b) ∨ (d : ZMod b) + (e : ZMod b) = 0 := by
    rcases hsd with hsd | hsd <;> rcases hse with hse | hse <;>
      rw [hsd, hse] at hcomm
    · left; simpa using hcomm.symm
    · right
      simpa [add_comm] using congrArg (fun x : ZMod b => x + d) hcomm
    · right
      have h : (d : ZMod b) = -(e : ZMod b) := by simpa using hcomm.symm
      rw [h, neg_add_cancel]
    · left; simpa using hcomm.symm
  rcases hcases with h | h
  · exact ((ZMod.natCast_eq_natCast_iff d e b).mp h).eq_of_lt_of_lt (by omega) (by omega)
  · have hdiv : b ∣ d + e := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_add] using h)
    have hEq : d + e = b := le_antisymm (by omega) (Nat.le_of_dvd (by omega) hdiv)
    omega

private theorem euc_bounds (fuel a b : ℕ) (hab : b < a) (hb : 1 < b)
    (hc : a.Coprime b) (hf : b < fuel) :
    ∃ q D : ℕ, (euc fuel a b).getLastD 0 = q ∧
      0 < D ∧ 2 * D ≤ b ∧ SignedInverse b a D ∧
      q ≤ b / D ∧ b / D ≤ q + 1 ∧ (1 < D → q = b / D) := by
  obtain ⟨q,P,D,R,S,hq,hq2,hP,hD,hRP,hSD,ha,hbq,hdet⟩ :=
    euc_terminal fuel a b hab hb hc hf
  have hm : 2 * D ≤ q * D := Nat.mul_le_mul_right D hq2
  have hdiv : b / D = q + S / D := by
    rw [hbq, Nat.mul_comm q D, Nat.mul_add_div hD]
  have hSDdiv : S / D ≤ 1 := by
    have h : S / D ≤ D / D := Nat.div_le_div_right hSD
    simpa [Nat.div_self hD] using h
  have hlow : q ≤ b / D := by rw [hdiv]; exact Nat.le_add_right _ _
  have hupp : b / D ≤ q + 1 := by rw [hdiv]; exact Nat.add_le_add_left hSDdiv _
  refine ⟨q,D,hq,hD,by omega,signed_of_det hdet,hlow,hupp,?_⟩
  intro hD1
  have hSlt : S < D := by
    by_contra! hs
    have hS : S = D := by omega
    have hbD : D ∣ b := ⟨q+1, by rw [hbq,hS]; ring⟩
    have hB : D ∣ b * P := hbD.mul_right P
    have hA : D ∣ a * D := dvd_mul_left D a
    have h1 : D ∣ 1 := by
      rcases hdet with h | h
      · have h' := Nat.dvd_sub hA hB
        simpa [← h] using h'
      · have h' := Nat.dvd_sub hB hA
        simpa [← h] using h'
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hD1) h1
  rw [hdiv, Nat.div_eq_of_lt hSlt, add_zero]

private theorem canonical_euc (a b : ℕ) (hb : 0 < b) (hc : a.Coprime b) :
    cfList (((a : ℚ) / b).den + 1) ((a : ℚ) / b) =
      (euc (b + 1) a b).map (fun n : ℕ => (n : ℤ)) := by
  let r : ℚ := ⟨(a : ℤ), b, hb.ne', by simpa using hc⟩
  have hr : (a : ℚ) / b = r := by
    simpa [r] using Rat.num_div_den r
  have hden : ((a : ℚ) / b).den = b := by rw [hr]
  rw [hden, euc_agrees (b+1) a b hb]

private theorem near_square_quotient {N b d : ℕ} (hb : 1 < b) (hd : 0 < d)
    (h : b^2 + 1 = N*d ∨ (N*d + 1 = b^2 ∧ ¬ d ∣ b)) : N / b = b / d := by
  let q := b / d
  have bpos : 0 < b := by omega
  have hle : q*d ≤ b := Nat.div_mul_le_self b d
  have hnext : b < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega : b/d < q+1)
  have hn : N*d ≤ b^2 + 1 := by rcases h with h | ⟨h,_⟩ <;> omega
  have hbig := Nat.mul_le_mul_right b (show b+1 ≤ (q+1)*d by omega)
  have hup : N*d < ((q+1)*b)*d := by nlinarith only [hbig, hn, hb]
  have hup' : N < (q+1)*b := Nat.lt_of_mul_lt_mul_right hup
  have hlo : (q*b)*d ≤ N*d := by
    rcases h with h | ⟨h, hn⟩
    · have hm := Nat.mul_le_mul_right b hle
      nlinarith only [hm, h]
    · have hs : q*d < b := by
        by_contra! hCon
        have hEq : b = d*q := (le_antisymm hCon hle).trans (Nat.mul_comm q d)
        exact hn ⟨q,hEq⟩
      have hm := Nat.mul_le_mul_right b (show q*d+1 ≤ b by omega)
      nlinarith only [hm, h, hb]
  have hlo' : q*b ≤ N := Nat.le_of_mul_le_mul_right hlo hd
  have hfloor1 : q ≤ N/b := (Nat.le_div_iff_mul_le bpos).mpr hlo'
  have hfloor2 : N/b < q+1 := (Nat.div_lt_iff_lt_mul bpos).mpr hup'
  change N/b = q
  omega

private theorem signed_det_dvd {b a c B : ℕ} (hB : B ∣ b)
    (h : b^2+1 = a*c ∨ a*c+1 = b^2) : SignedInverse B a c := by
  have hz : (b : ZMod B) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hB
  rcases h with h | h
  · left
    have hh := congrArg (fun t : ℕ => (t : ZMod B)) h
    simpa [hz] using hh.symm
  · right
    have hh := congrArg (fun t : ℕ => (t : ZMod B)) h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, hz, zero_pow (by decide : 2 ≠ 0)] at hh
    exact eq_neg_of_add_eq_zero_left hh

private theorem signed_residues {b a c x : ℕ} (hc : SignedInverse b a c)
    (hx : SignedInverse b a x) : (x : ZMod b) = (c : ZMod b) ∨ (x : ZMod b) = -(c : ZMod b) := by
  have hcomm : ((a : ZMod b) * (c : ZMod b)) * (x : ZMod b) =
      ((a : ZMod b) * (x : ZMod b)) * (c : ZMod b) := by ring
  rcases hc with hc | hc <;> rcases hx with hx | hx <;> rw [hc,hx] at hcomm
  · left; simpa using hcomm
  · right; simpa using hcomm
  · right; simpa using congrArg Neg.neg hcomm
  · left; simpa using hcomm

private theorem first_last_euc {A B : ℕ} (hB : 0 < B) (hc : A.Coprime B) :
    let l := cfList (((A : ℚ)/B).den+1) ((A : ℚ)/B)
    l.headD 0 = l.getLastD 0 ↔ (euc (B+1) A B).getLastD 0 = A/B := by
  dsimp only
  rw [canonical_euc A B hB hc]
  have hf : (euc (B+1) A B).headD 0 = A/B := by simp [euc, hB.ne', List.headD]
  rw [show (0 : ℤ) = (↑(0 : ℕ) : ℤ) by rfl, List.headD_map, List.getLastD_map, hf, Int.natCast_inj]
  exact eq_comm

private theorem euc_last_rem_one {A B : ℕ} (hB : 1 < B) (hr : A % B = 1) :
    (euc (B+1) A B).getLastD 0 = B := by
  rw [euc, if_neg (by omega : B ≠ 0), if_neg (by omega : A % B ≠ 0), hr]
  cases B with
  | zero => omega
  | succ B => simp [euc, Nat.mod_one]

private theorem neg_sign_not_one {p m : ℕ} (hp : p.Prime) (hp10 : p ≠ 10) (ho : Odd (m+1))
    (hc : U (m+2) = p) : False := by
  have hEven : Even (m+2) := by
    obtain ⟨t,ht⟩ := ho
    exact ⟨t+1,by omega⟩
  obtain ⟨k,hk⟩ := hEven
  have hk0 : 0 < k := by omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  have hu : U (m+2) = U (t+1) * (U (t+2)+U t) := by
    rw [hk, U_add (t+1) t]
    ring
  cases t with
  | zero =>
      have hm : m=0 := by omega
      subst m
      have h : p=10 := hc.symm
      exact hp10 h
  | succ t =>
      have ha : U (t+1+1) ≠ 1 := by
        have hpos := u_pos t
        have hbound := u_ge_ten (t+1)
        omega
      have hb : U (t+1+2) + U (t+1) ≠ 1 := by
        change U (t+3) + U (t+1) ≠ 1
        have hpos : 0 < U (t+2) := u_pos (t+1)
        have hbound : 10 * U (t+2) ≤ U (t+3) := u_ge_ten (t+2)
        omega
      exact Nat.not_prime_mul ha hb (by rw [←hu,hc]; exact hp)

private theorem good_case {p m : ℕ} (hp : p.Prime) (hp10 : p ≠ 10) (hpc : p ∣ U (m+2)) :
    (modelProdCF p (m+1)).headD 0 = (modelProdCF p (m+1)).getLastD 0 := by
  let c := U (m+2)
  let v := U (m+1)
  let w := U m
  let b := p*c+v
  let A := p^2*c+2*p*v+w
  let N := p*A
  have hp2 := hp.two_le
  have hv : 0 < v := u_pos m
  have hc : c = 10*v+w := u_next m
  have hb : 1 < b := by dsimp [b]; nlinarith only [hc, hp2, hv]
  have hAb : b < N := by
    dsimp [b,N,A]
    have h1 : p*c ≤ p^2*c := by
      apply Nat.mul_le_mul_right
      rw [pow_two]
      simpa using Nat.mul_le_mul_left p (show 1≤p by omega)
    have h2 : v < 2*p*v := by
      have hm := Nat.mul_le_mul_right v (show 2 ≤ 2*p by omega)
      omega
    have ha : p*c+v < p^2*c+2*p*v+w := by omega
    exact ha.trans_le (by simpa using Nat.mul_le_mul_right (p^2*c+2*p*v+w) (show 1≤p by omega))
  have ht : b^2+1 = A*c ∨ (A*c+1=b^2 ∧ Odd (m+1)) := sign_det p m
  have hdet : b^2+1 = A*c ∨ A*c+1=b^2 := ht.imp_right And.left
  have hAp : A.Coprime b := coprime_det hdet
  have hpb : ¬ p ∣ b := by
    intro hpB
    let : Fact p.Prime := ⟨hp⟩
    have hsign := signed_det_dvd hpB hdet
    have hz : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpc
    rcases hsign with h | h
    · rw [hz,mul_zero] at h; exact zero_ne_one h
    · rw [hz,mul_zero] at h; exact (neg_ne_zero.mpr one_ne_zero) h.symm
  have hNb : N.Coprime b := (hp.coprime_iff_not_dvd.mpr hpb).mul_left hAp
  obtain ⟨d,hd⟩ := hpc
  change c = p*d at hd
  have hd0 : 0 < d := by
    have hpos : 0 < c := u_pos (m+1)
    by_contra! hh
    have hd' : d = 0 := by omega
    simp [hd'] at hd
    omega
  have hhalf : 2*d ≤ b := by
    have hh : 2*d ≤ p*d := Nat.mul_le_mul_right d hp2
    dsimp [b]
    nlinarith only [hh, hd, Nat.mul_le_mul_right c (show 1≤p by omega)]
  have hNdet : b^2+1 = N*d ∨ (N*d+1=b^2 ∧ Odd (m+1)) := by
    have hEq : A*c = N*d := by rw [hd]; dsimp [N]; ring
    rw [← hEq]
    exact ht
  have hNpair : SignedInverse b N d := signed_det_dvd (dvd_refl b) (hNdet.imp_right And.left)
  obtain ⟨q,D,hq,hD0,hDh,hDs,hql,hqu,hqeq⟩ := euc_bounds (b+1) N b hAb hb hNb (by omega)
  have hDD : D = d := signed_inverse_unique hD0 hd0 hDh hhalf hDs hNpair
  subst D
  have hqN : q=N/b := by
    by_cases hd1 : d=1
    · subst d
      have hcP : c=p := by simpa using hd
      have hss : b^2+1=N := by
        rcases hNdet with h | ⟨_,ho⟩
        · simpa using h
        · exact (neg_sign_not_one hp hp10 ho hcP).elim
      have hr : N%b=1 := by
        rw [← hss, pow_two, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
      have hh : N/b=b := by
        rw [← hss, pow_two, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hb, add_zero]
      exact hq.symm.trans ((euc_last_rem_one hb hr).trans hh.symm)
    · have hdd : 1 < d := by omega
      have hneg : b^2+1=N*d ∨ (N*d+1=b^2 ∧ ¬ d ∣ b) := by
        rcases hNdet with h | ⟨h,_⟩
        · exact Or.inl h
        · refine Or.inr ⟨h,?_⟩
          intro hDb
          have hDb2 : d∣b^2 := by simpa [pow_two] using hDb.mul_right b
          have hA : d∣N*d := dvd_mul_left d N
          have hOne : d∣1 := by simpa [← h] using Nat.dvd_sub hDb2 hA
          exact (Nat.not_dvd_of_pos_of_lt (by decide) hdd) hOne
      exact (hqeq hdd).trans (near_square_quotient hb hd0 hneg).symm
  unfold modelProdCF
  have hvalue : (p : ℚ)*val (p :: List.replicate (m+1) 10 ++ [p]) = (N : ℚ)/b := by
    simpa only [List.cons_append] using palindrome_value p hp.pos m
  rw [hvalue]
  exact (first_last_euc (by omega) hNb).mpr (hq.trans hqN)

private theorem bad_coprime_case {p m : ℕ} (hp : p.Prime)
    (hpc : ¬ p ∣ U (m+2)) (hpb : ¬ p ∣ p*U (m+2)+U (m+1)) :
    (modelProdCF p (m+1)).headD 0 ≠ (modelProdCF p (m+1)).getLastD 0 := by
  let c := U (m+2)
  let v := U (m+1)
  let w := U m
  let b := p*c+v
  let A := p^2*c+2*p*v+w
  let N := p*A
  have hp2 := hp.two_le
  have hv : 0 < v := u_pos m
  have hc : c = 10*v+w := u_next m
  have bpos : 1 < b := by dsimp [b]; nlinarith only [hc, hp2, hv]
  have hcb : c < b := by
    have h : c ≤ p*c := by simpa using Nat.mul_le_mul_right c (show 1≤p by omega)
    dsimp [b]; omega
  have hpc_b : p*c < b := by dsimp [b]; omega
  have ht : b^2+1 = A*c ∨ A*c+1=b^2 := (sign_det p m).imp_right And.left
  have hNb : N.Coprime b := (hp.coprime_iff_not_dvd.mpr hpb).mul_left (coprime_det ht)
  have ha_p : p*b ≤ A := by dsimp [b,A]; nlinarith only [Nat.zero_le (p*v),Nat.zero_le w]
  have hN_p : (p^2)*b ≤ N := by dsimp [N]; nlinarith only [Nat.mul_le_mul_left p ha_p]
  have h2 : 2*b ≤ (p^2)*b := by
    apply Nat.mul_le_mul_right
    nlinarith only [hp2, sq_nonneg (p : ℤ)]
  have hNbgt : b < N := by omega
  obtain ⟨q,D,hq,hD0,hDh,hDs,hql,_,_⟩ := euc_bounds (b+1) N b hNbgt bpos hNb (by omega)
  have hsignC : SignedInverse b A c := signed_det_dvd (dvd_refl b) ht
  have hsignD : SignedInverse b A (p*D) := by
    rcases hDs with h | h
    · left; simpa [N, mul_assoc, mul_left_comm, mul_comm] using h
    · right; simpa [N, mul_assoc, mul_left_comm, mul_comm] using h
  have hsum : b ≤ p*D+c := by
    by_contra! hs
    rcases signed_residues hsignC hsignD with h | h
    · have hc' : p*D = c := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) hcb
      exact hpc ⟨D,hc'.symm⟩
    · have hz : ((p*D+c : ℕ) : ZMod b) = 0 := by simpa [h]
      have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hpD : 0 < p*D := Nat.mul_pos hp.pos hD0
      exact (not_le_of_gt hs) (Nat.le_of_dvd (by omega) hdiv)
  have hprod := Nat.mul_le_mul_left p hsum
  have hpB : 2*b ≤ p*b := Nat.mul_le_mul_right b hp2
  have hquot : b / D < p^2 := (Nat.div_lt_iff_lt_mul hD0).mpr (by nlinarith only [hprod, hpB, hpc_b])
  have hfirst : p^2 ≤ N/b := (Nat.le_div_iff_mul_le (by omega)).mpr hN_p
  intro h
  unfold modelProdCF at h
  have hvalue : (p : ℚ)*val (p :: List.replicate (m+1) 10 ++ [p]) = (N : ℚ)/b := by
    simpa only [List.cons_append] using palindrome_value p hp.pos m
  rw [hvalue] at h
  have heq := (first_last_euc (by omega) hNb).mp h
  rw [hq] at heq
  omega

private theorem bad_divides_case {p m : ℕ} (hp : p.Prime) (hp10 : p ≠ 10)
    (hpb : p ∣ p*U (m+2)+U (m+1)) :
    (modelProdCF p (m+1)).headD 0 ≠ (modelProdCF p (m+1)).getLastD 0 := by
  let c := U (m+2)
  let v := U (m+1)
  let w := U m
  let b := p*c+v
  let A := p^2*c+2*p*v+w
  let N := p*A
  have hp2 := hp.two_le
  have hv : 0 < v := u_pos m
  have hc : c = 10*v+w := u_next m
  have hcv : v < c := by omega
  have hw : 10*w ≤ v := u_ge_ten m
  have bpos : 1 < b := by dsimp [b]; nlinarith only [hc,hp2,hv]
  have hdet : b^2+1 = A*c ∨ A*c+1=b^2 := (sign_det p m).imp_right And.left
  have hvp : p ∣ v := by
    have haux : b-p*c=v := by simp [b]
    have hbDvd : p∣b := hpb
    simpa only [haux] using Nat.dvd_sub hbDvd (dvd_mul_right p c)
  obtain ⟨B,hB⟩ := hpb
  change b = p*B at hB
  obtain ⟨d,hd⟩ := hvp
  change v = p*d at hd
  have hBd : B = c+d := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p*B = p*c+v := hB.symm
      _ = p*(c+d) := by rw [hd]; ring
  have hd0 : 0 < d := by
    by_contra! h
    have h0 : d=0 := by omega
    simp [h0] at hd
    omega
  have hdv : d ≤ v := by
    rw [hd]
    simpa using Nat.mul_le_mul_right d (show 1≤p by omega)
  have hbB : B∣b := ⟨p,hB.trans (Nat.mul_comm p B)⟩
  have hBpos : 1 < B := by omega
  have hAB : A.Coprime B := (coprime_det hdet).coprime_dvd_right hbB
  have hABlt : B < A := by
    have h1 : p*c ≤ p^2*c := by
      apply Nat.mul_le_mul_right
      rw [pow_two]
      simpa using Nat.mul_le_mul_left p (show 1≤p by omega)
    have hp1 : c ≤ p*c := by simpa using Nat.mul_le_mul_right c (show 1≤p by omega)
    have h2 : v < 2*p*v := by
      have hm := Nat.mul_le_mul_right v (show 2 ≤ 2*p by omega)
      omega
    dsimp [A]
    omega
  have hhalf : 2*d ≤ B := by omega
  have hsign := signed_det_dvd hbB hdet
  have hneg : (d : ZMod B) = -(c : ZMod B) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, add_comm d c, ← hBd, ZMod.natCast_self]
  have hsignD : SignedInverse B A d := by
    rcases hsign with h | h
    · right; rw [hneg,mul_neg,h]
    · left; rw [hneg,mul_neg,h,neg_neg]
  obtain ⟨q,D,hq,hD0,hDh,hDs,hql,hqu,_⟩ := euc_bounds (B+1) A B hABlt hBpos hAB (by omega)
  have he : D=d := signed_inverse_unique hD0 hd0 hDh hhalf hDs hsignD
  subst D
  have hdiv : B/d = 10*p+1+w/d := by
    have h : B=d*(10*p+1)+w := by rw [hBd,hc,hd]; ring
    rw [h, Nat.mul_add_div hd0]
  have hqW : 10*(w/d) ≤ p := by
    have hh := Nat.mul_le_mul_left 10 (Nat.div_mul_le_self w d)
    apply Nat.le_of_mul_le_mul_right _ hd0
    nlinarith only [hh,hw,hd]
  have ha_p : p*b ≤ A := by dsimp [b,A]; nlinarith only [Nat.zero_le (p*v),Nat.zero_le w]
  have hN_p : p^2*b ≤ N := by dsimp [N]; nlinarith only [Nat.mul_le_mul_left p ha_p]
  have hfirstL : p^2 ≤ N/b := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hN_p
  have hupperAux : 10*(p*v+w) ≤ b := by
    have h := Nat.mul_le_mul_left p (show 10*v ≤ c by omega)
    dsimp [b]
    nlinarith only [hw,h]
  have hA8 : 10*A ≤ (10*p+1)*b := by
    have heq : A = p*b + (p*v+w) := by dsimp [A,b]; ring
    rw [heq]
    nlinarith only [hupperAux]
  have hN8 : 10*N ≤ (10*p^2+p)*b := by
    dsimp [N]
    nlinarith only [Nat.mul_le_mul_left p hA8]
  have hfirstU : 10*(N/b) ≤ 10*p^2+p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    nlinarith only [Nat.mul_le_mul_left 10 (Nat.div_mul_le_self N b),hN8]
  have hquot : N/b=A/B := by
    rw [hB]
    exact Nat.mul_div_mul_left A B hp.pos
  have hne : q ≠ A/B := by
    by_contra! hq'
    rw [← hquot] at hq'
    rcases (show p≤9 ∨ 11≤p by omega) with h | h
    · have hsmall := Nat.mul_le_mul_left p h
      have hlow : 10*p ≤ q := by omega
      rw [← hq'] at hfirstU
      have hz := Nat.mul_le_mul_left 10 hlow
      nlinarith only [hsmall, hz, hfirstU, hp2]
    · have hlarge := Nat.mul_le_mul_right p h
      rw [← hq'] at hfirstL
      have hhigh := Nat.mul_le_mul_left 10 hql
      nlinarith only [hlarge, hfirstL, hhigh, hqW, hdiv, hp2]
  intro h
  unfold modelProdCF at h
  have hvalue : (p : ℚ)*val (p :: List.replicate (m+1) 10 ++ [p]) = (A : ℚ)/B := by
    have hval : (p : ℚ)*val (p :: List.replicate (m+1) 10 ++ [p]) = (N : ℚ)/b := by
      simpa only [List.cons_append] using palindrome_value p hp.pos m
    rw [hval, hB]
    dsimp [N]
    push_cast
    have hqP : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_div_mul_left _ _ hqP
  rw [hvalue] at h
  exact hne (hq.symm.trans ((first_last_euc (by omega) hAB).mp h))

private theorem quotient_criterion (p m : ℕ) (hp : p.Prime) (hp10 : p ≠ 10) (hm : 1 ≤ m) :
    (modelProdCF p m).headD 0 = (modelProdCF p m).getLastD 0 ↔ (U (m+1) : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  cases m with
  | zero => omega
  | succ m =>
      constructor
      · intro h
        by_contra! hpc
        by_cases hpb : p ∣ p*U (m+2)+U (m+1)
        · exact bad_divides_case hp hp10 hpb h
        · exact bad_coprime_case hp hpc hpb h
      · exact good_case hp hp10

private theorem euc_eq_cf (fuel a b : ℕ) (hf : b < fuel) : euc fuel a b = cf a b := by
  induction fuel generalizing a b with
  | zero => omega
  | succ fuel ih =>
      cases b with
      | zero => simp [euc, cf]
      | succ b =>
          rw [euc, if_neg (Nat.succ_ne_zero _), cf]
          by_cases hm : a % (b + 1) = 0
          · simp [hm, cf]
          · rw [if_neg hm, ih]
            have hh : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
            exact lt_of_lt_of_le hh (by omega)

private theorem model_eq (p m : ℕ) (hp : 0 < p) (hm : 1 ≤ m) :
    modelProdCF p m = (prodCF 10 p m).map (fun x : ℕ => (x : ℤ)) := by
  let q := (p : ℚ) * val (block 10 p m)
  have hq : 0 ≤ q := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    change 0 ≤ (p : ℚ) * val (p :: (List.replicate (t + 1) 10 ++ [p]))
    rw [palindrome_value p hp t]
    positivity
  have habs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  have hv : (q.num.natAbs : ℚ) / q.den = q := by
    have hcast : (q.num.natAbs : ℚ) = q.num := by
      simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) habs
    rw [hcast, Rat.num_div_den]
  have hd : 0 < q.den := q.den_pos
  change cfList (q.den + 1) q = (cf q.num.natAbs q.den).map _
  conv_lhs => arg 2; rw [← hv]
  rw [euc_agrees _ _ _ hd, euc_eq_cf _ _ _ (by omega)]

private theorem endpoints (l : List ℕ) :
    ((l.map (fun x : ℕ => (x : ℤ))).headD 0 =
        (l.map (fun x : ℕ => (x : ℤ))).getLastD 0) ↔ l.head? = l.getLast? := by
  cases l with
  | nil => simp
  | cons x xs =>
      rw [show (0 : ℤ) = (↑(0 : ℕ) : ℤ) by rfl, List.headD_map, List.getLastD_map,
        Int.natCast_inj, List.head?_eq_some_head (by simp),
        List.getLast?_eq_getLast_of_ne_nil (by simp), Option.some.injEq]
      simp [List.getLast?_eq_getLast_of_ne_nil]

private theorem actual_criterion (p m : ℕ) (hp : p.Prime) (hp10 : p ≠ 10) (hm : 1 ≤ m) :
    (prodCF 10 p m).head? = (prodCF 10 p m).getLast? ↔ (U (m+1) : ZMod p) = 0 := by
  have h := quotient_criterion p m hp hp10 hm
  rw [model_eq p m hp.pos hm, endpoints] at h
  exact h

private theorem index_bridge (f : ℕ → ℕ)
    (hf : ∀ n, 3 ≤ n → f n = 10 * f (n - 1) + f (n - 2)) (n : ℕ) :
    f (n + 1) = F (f 1) (f 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
      rw [hf ((n + 2) + 1) (by omega), F]
      simpa [Nat.add_assoc] using congrArg₂ (fun a b : ℕ => 10*a+b) h₁ h₀

private theorem recurrence_criterion (p : ℕ) :
    (∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n, p ∣ F f1 f2 n) ↔
    (∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 →
      (∀ n, 3 ≤ n → f n = 10 * f (n - 1) + f (n - 2)) →
        ∃ n, 1 ≤ n ∧ p ∣ f n) := by
  constructor
  · intro h f h1 h2 hf
    obtain ⟨n, hn⟩ := h (f 1) (f 2) h1 h2
    exact ⟨n+1, by omega, index_bridge f hf n ▸ hn⟩
  · intro h x y hx hy
    let f := fun n : ℕ => F x y (n-1)
    have hf (n : ℕ) (hn : 3 ≤ n) : f n = 10 * f (n-1) + f (n-2) := by
      dsimp [f]
      rw [show n-1=(n-3)+2 by omega, F]
      congr 2
    obtain ⟨n, _, hn⟩ := h f hx hy hf
    exact ⟨n-1, hn⟩

private theorem full_solution :
    ∀ p : ℕ, p.Prime →
      (h 10 p = p ↔
        ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 → (∀ n, 3 ≤ n → f n = 10 * f (n - 1) + f (n - 2)) →
          ∃ n, 1 ≤ n ∧ p ∣ f n) := by
  intro p hp
  classical
  have hp10 : p ≠ 10 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 10) hp
  have hx := u_period_exists p hp
  let d := Nat.find hx
  have hd := Nat.find_spec hx
  have hd0 : 0 < d := hd.1
  have hz : (U d : ZMod p) = 0 := hd.2
  have hd2 : 2 ≤ d := by
    by_contra! h
    have h1 : d=1 := by omega
    let : Fact p.Prime := ⟨hp⟩
    rw [h1] at hz
    have hu : U 1 = 1 := rfl
    simp [hu] at hz
  have hmin (n : ℕ) (hn : 0<n) (hnd : n<d) : (U n : ZMod p) ≠ 0 :=
    fun h => Nat.find_min hx hnd ⟨hn,h⟩
  have hleast : IsLeast {m : ℕ | 1 ≤ m ∧ (prodCF 10 p m).head? = (prodCF 10 p m).getLast?}
      (d-1) := by
    have hd1 : 1 ≤ d-1 := by omega
    have hpred : d-1+1 = d := by omega
    constructor
    · exact ⟨hd1,(actual_criterion p _ hp hp10 hd1).2 (by simpa only [hpred] using hz)⟩
    · intro n hn
      have hn1 : 1 ≤ n := hn.1
      have hn' := (actual_criterion p n hp hp10 hn1).1 hn.2
      have hn'' := Nat.find_min' hx (show 0<n+1 ∧ (U (n+1) : ZMod p) = 0 from ⟨by omega,hn'⟩)
      change d≤n+1 at hn''
      omega
  have hh : h 10 p = d-1 := hleast.csInf_eq
  rw [hh, ← recurrence_criterion p]
  exact (projective_criterion hp hd2 hz hmin).symm

end OMA.S_oeis_a213899

theorem OMA.solution : type_of% @OMA.S_oeis_a213899.main :=
  OMA.S_oeis_a213899.full_solution
