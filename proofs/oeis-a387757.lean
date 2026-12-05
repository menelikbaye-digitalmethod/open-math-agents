import OMAStatements.S_oeis_a387757
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SmoothNumbers

-- Problem: OEIS A387757, permutation of the positive integers
-- Credit: @vaedprasad (Codex, gpt-6.2-astra)

namespace OMA.S_oeis_a387757

def gate (x y v : ℕ) : Prop :=
  1 < Int.natAbs ((v : ℤ) - y) ∧
    (y < x → 1 < Nat.gcd v y) ∧ (x < y → Nat.gcd v y = 1)

def admissible (f : ℕ → ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ (∀ j < n+2, f j ≠ v) ∧ gate (f n) (f (n+1)) v

structure GoodSeq (f : ℕ → ℕ) : Prop where
  positive : ∀ i, 0 < f i
  injective : Function.Injective f
  step : ∀ n, IsLeast {v | admissible f n v} (f (n+2))

end OMA.S_oeis_a387757

namespace OMA.S_oeis_a387757

noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | k+1 => (terms k).getD 0 0

theorem seq_next (k : ℕ) : seq (k+2) = next (terms k) := rfl

theorem terms_rev (k : ℕ) : (terms k).reverse = (List.range (k+2)).map seq := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih, show k+1+2 = (k+2)+1 by omega,
      List.range_succ (n := k+2), List.map_append]
    rfl

theorem canonical_eq (i : ℕ) : a (i+1) = seq i := by
  simp only [a, Nat.add_one_ne_zero, if_false, terms_rev, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

private theorem unused_iff (k v : ℕ) :
    v ∉ terms k ↔ ∀ j < k+2, seq j ≠ v := by
  rw [← List.mem_reverse, terms_rev]
  simp

private theorem old_heads (k : ℕ) : (terms k).getD 0 0 = seq (k+1) ∧
    (terms k).getD 1 0 = seq k := by
  cases k <;> exact ⟨rfl,rfl⟩

private theorem member_le_sum {n : ℕ} {xs : List ℕ} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · simpa only [List.sum_cons] using (show n ≤ a + xs.sum by have := ih h; omega)

private theorem gap_of_large {v y : ℕ} (h : y+1 < v) : 1 < Int.natAbs ((v : ℤ)-y) := by
  rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega : y ≤ v)]
  omega

private theorem has_choice (k : ℕ) (hy : 1 < seq (k+1)) :
    ∃ v, admissible seq k v := by
  let x := seq k
  let y := seq (k+1)
  let b := (terms k).sum
  have unused (v : ℕ) (hb : b < v) : ∀ j < k+2, seq j ≠ v := by
    apply (unused_iff k v).mp
    intro hv
    exact (Nat.not_le_of_gt hb) (member_le_sum hv)
  by_cases hd : y < x
  · let v := (b+y+3)*y
    have hb : b+y+3 ≤ v := by
      have := Nat.mul_le_mul_left (b+y+3) (show 1 ≤ y by omega)
      simpa [v] using this
    exact ⟨v,by omega,unused _ (by omega),gap_of_large (show y+1 < v by omega),
      fun _ => by change 1 < Nat.gcd v y; rwa [Nat.gcd_eq_right (dvd_mul_left y _)],
      fun ha => (Nat.lt_asymm hd ha).elim⟩
  · obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (b+y+3)
    have hnc : ¬ p ∣ y := by
      intro h
      have := Nat.le_of_dvd (show 0 < y by omega) h
      omega
    exact ⟨p,hprime.pos,unused p (by omega),gap_of_large (show y+1 < p by omega),
      fun ha => (hd ha).elim,fun _ => hprime.coprime_iff_not_dvd.mpr hnc⟩

private theorem canonical_step (k : ℕ) (hy : 1 < seq (k+1)) :
    IsLeast {v | admissible seq k v} (seq (k+2)) := by
  change IsLeast _ (next (terms k))
  have hn := has_choice k hy
  unfold next
  rw [(old_heads k).1, (old_heads k).2]
  have he : {v | 0 < v ∧ v ∉ terms k ∧ gate (seq k) (seq (k+1)) v} =
      {v | admissible seq k v} := by
    ext v
    simp only [Set.mem_ofPred_eq, admissible, unused_iff]
  change IsLeast _ (sInf {v | 0 < v ∧ v ∉ terms k ∧ gate (seq k) (seq (k+1)) v})
  rw [he]
  exact isLeast_csInf hn

private theorem initial :
    (∀ i < 2, 0 < seq i) ∧ Set.InjOn seq (Set.Iio 2) := by
  constructor
  · intro i hi
    interval_cases i <;> decide
  · intro i hi j hj hij
    change i < 2 at hi
    change j < 2 at hj
    interval_cases i <;> interval_cases j <;> first | rfl | contradiction

private theorem prefix_info (k : ℕ) :
    (∀ i < k+2, 0 < seq i) ∧ Set.InjOn seq (Set.Iio (k+2)) := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    have hy : 1 < seq (k+1) := by
      have h0 := ih.1 (k+1) (by omega)
      have h1 : seq (k+1) ≠ 1 := by
        intro he
        have := @ih.2 (k+1) (by change k+1 < k+2;omega) 0 (by change 0 < k+2;omega) he
        omega
      omega
    have hs := (canonical_step k hy).1
    constructor
    · intro i hi
      by_cases h : i < k+2
      · exact ih.1 _ h
      · obtain rfl : i = k+2 := by omega
        exact hs.1
    · intro i hi j hj hij
      change i < k+1+2 at hi
      change j < k+1+2 at hj
      by_cases hi' : i < k+2
      · by_cases hj' : j < k+2
        · exact ih.2 hi' hj' hij
        · obtain rfl : j = k+2 := by omega
          exact (hs.2.1 _ hi' hij).elim
      · obtain rfl : i = k+2 := by omega
        by_contra! hn
        exact hs.2.1 _ (by omega) hij.symm

theorem canonical_good : GoodSeq seq := by
  constructor
  · intro i
    exact (prefix_info i).1 i (by omega)
  · intro i j he
    exact (prefix_info (i+j)).2 (by change i < i+j+2;omega) (by change j < i+j+2;omega) he
  · intro k
    have hi := prefix_info k
    have h0 := hi.1 (k+1) (by omega)
    have h1 : seq (k+1) ≠ 1 := by
      intro he
      have := @hi.2 (k+1) (by change k+1 < k+2;omega) 0 (by change 0 < k+2;omega) he
      omega
    exact canonical_step k (by omega)

end OMA.S_oeis_a387757

namespace OMA.S_oeis_a387757

theorem goes_large {f : ℕ → ℕ} (hf : GoodSeq f) (B : ℕ) : ∃ N, ∀ n ≥ N, B < f n := by
  obtain ⟨b, hb⟩ := ((Set.finite_Iic B).preimage hf.injective.injOn).bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra! h
  have := hb (show n ∈ f ⁻¹' Set.Iic B from h)
  omega

theorem gap_far {a b : ℕ} : 1 < Int.natAbs ((a : ℤ) - b) ↔ a+1 < b ∨ b+1 < a := by
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, lt_abs]
  push_cast
  omega

theorem late_sign {f : ℕ → ℕ} (hf : GoodSeq f) {m : ℕ} (hm : 0 < m)
    (miss : ∀ i, f i ≠ m) : ∃ N, ∀ i ≥ N, (f i < f (i+1) ↔ ¬ Nat.Coprime m (f (i+1))) := by
  obtain ⟨N,hN⟩ := goes_large hf (m+1)
  refine ⟨N, fun i hi => ?_⟩
  have h1 := hN (i+1) (by omega)
  have h2 := hN (i+2) (by omega)
  have nog (g : gate (f i) (f (i+1)) m) : False := by
    have := (hf.step i).2 (show admissible f i m from ⟨hm,fun j _ => miss j,g⟩)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  have ne : f i ≠ f (i+1) := fun he => by have := hf.injective he; omega
  have pos := Nat.gcd_pos_of_pos_left (f (i+1)) hm
  constructor
  · intro up hc
    exact nog ⟨gap_far.mpr (Or.inl h1), fun down => by omega, fun _ => hc⟩
  · intro hnc
    by_contra h
    exact nog ⟨gap_far.mpr (Or.inl h1),fun _ => by omega,fun up => by omega⟩

private theorem asc_exists {f : ℕ → ℕ} (hf : GoodSeq f) (N : ℕ) :
    ∃ i ≥ N, f i < f (i+1) := by
  by_contra! h
  have aux (k : ℕ) : f (N+k) + k ≤ f N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have v := h (N+k) (by omega)
      have ne : f (N+k) ≠ f (N+k+1) := fun he => by have := hf.injective he; omega
      change f (N+(k+1)) + (k+1) ≤ f N
      rw [← Nat.add_assoc N k 1]
      omega
  have := aux (f N+1)
  omega

theorem big_factor {f : ℕ → ℕ} (hf : GoodSeq f) (B : ℕ) :
    ∃ i p, B < p ∧ p.Prime ∧ p ∣ f i := by
  by_contra! h
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (B+1)
  have abs_p (i : ℕ) : ¬p ∣ f i := h i p (by omega) pr
  have absent (i : ℕ) : f i ≠ p := fun he => abs_p i (he ▸ dvd_refl _)
  obtain ⟨N,hN⟩ := goes_large hf (p+1)
  obtain ⟨i,hi,asc⟩ := asc_exists hf N
  have h1 := hN (i+1) (by omega)
  have h2 := hN (i+2) (by omega)
  have w := (hf.step i).2 (show admissible f i p from
    ⟨pr.pos, fun j _ => absent j, gap_far.mpr (Or.inl h1), fun down => by omega,
     fun _ => (pr.coprime_iff_not_dvd.mpr (abs_p _)).gcd_eq_one⟩)
  omega

end OMA.S_oeis_a387757

namespace OMA.S_oeis_a387757

private theorem descent_cap {f : ℕ → ℕ} (hf : GoodSeq f) {p : ℕ} (hp : p.Prime)
    (start : f 0 ≤ p) (i : ℕ) (fresh : ∀ j < i+1, ¬p ∣ f j)
    (down : f (i+1) < f i) : f (i+1) ≤ p := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_contra! high
    by_cases prev : f (i+1) < f i
    · have bound := ih (fun j hj => fresh j (by omega)) prev
      omega
    · have ne : f i ≠ f (i+1) := fun h => by have := hf.injective h; omega
      have w := (hf.step i).2 (show admissible f i p from
        ⟨hp.pos, fun j hj eq => fresh j hj (eq ▸ dvd_refl _),
          gap_far.mpr (Or.inl (by omega)), fun h => False.elim (prev h),
          fun _ => (hp.coprime_iff_not_dvd.mpr (fresh (i+1) (by omega))).gcd_eq_one⟩)
      change f (i+1+1) ≤ p at w
      omega

private theorem multiples_far {q x y : ℕ} (hq : 2 ≤ q) (hx : q ∣ x) (hy : q ∣ y)
    (ne : x ≠ y) : 1 < Int.natAbs ((x : ℤ) - y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [gap_far]
  rcases lt_trichotomy a b with h | rfl | h
  · have z := Nat.mul_le_mul_left q (show a+1 ≤ b by omega)
    rw [Nat.mul_add, Nat.mul_one] at z
    omega
  · contradiction
  · have z := Nat.mul_le_mul_left q (show b+1 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_one] at z
    omega

private theorem fresh_on_shared {f : ℕ → ℕ} (hf : GoodSeq f) {p n : ℕ}
    (hp : p.Prime) (fresh : ∀ j < n+2, ¬p ∣ f j) (div : p ∣ f (n+2))
    (down : f (n+1) < f n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ f (n+1) ∧ f (n+2) = p*r := by
  let d := Nat.gcd (f (n+2)) (f (n+1))
  have sh : 1 < d := (hf.step n).1.2.2.2.1 down
  let r := d.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have ry : r ∣ f (n+1) := (Nat.minFac_dvd d).trans (Nat.gcd_dvd_right ..)
  have rz : r ∣ f (n+2) := (Nat.minFac_dvd d).trans (Nat.gcd_dvd_left ..)
  have pxr : p.Coprime r := hp.coprime_iff_not_dvd.mpr (fun hd =>
    fresh (n+1) (by omega) (hd.trans ry))
  have pdv : p*r ∣ f (n+2) := pxr.mul_dvd_of_dvd_of_dvd div rz
  have absent (j) (hj : j < n+2) : f j ≠ p*r := fun he => fresh j hj (he ▸ dvd_mul_right ..)
  have sh' : 1 < Nat.gcd (p*r) (f (n+1)) :=
    rp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (hf.positive _))
      (Nat.dvd_gcd (dvd_mul_left r p) ry))
  have next_le := (hf.step n).2 (show admissible f n (p*r) from
    ⟨Nat.mul_pos hp.pos rp.pos, absent,
      multiples_far rp.two_le (dvd_mul_left r p) ry (Ne.symm (absent (n+1) (by omega))),
      fun _ => sh', fun h => by omega⟩)
  exact ⟨r,rp,ry,Nat.le_antisymm next_le (Nat.le_of_dvd (hf.positive _) pdv)⟩

private theorem fresh_on_coprime {f : ℕ → ℕ} (hf : GoodSeq f) {B p n : ℕ}
    (hp : p.Prime) (pbig : 5 ≤ p) (Bp : B < p)
    (old : ∀ j < n+2, ∀ r, B < r → r.Prime → ¬r ∣ f j)
    (div : p ∣ f (n+2)) (up : f n < f (n+1)) :
    f (n+2) = p := by
  have fpos := hf.positive (n+2)
  have py := old (n+1) (by omega) p Bp hp
  have ppz := Nat.le_of_dvd fpos div
  by_cases far : 1 < Int.natAbs ((p : ℤ) - f (n+1))
  · have upper := (hf.step n).2 (show admissible f n p from
      ⟨hp.pos, fun j hj he => old j hj p Bp hp (he ▸ dvd_refl _), far,
        fun h => by omega, fun _ => (hp.coprime_iff_not_dvd.mpr py).gcd_eq_one⟩)
    omega
  · have near := mt gap_far.mpr far
    have pd := hp.eq_two_or_odd
    have neq : p ≠ f (n+1) := fun he => py (he ▸ dvd_refl _)
    have yeven : 2 ∣ f (n+1) := by omega
    have cop := (hf.step n).1.2.2.2.2 up
    have zeven : ¬2 ∣ f (n+2) := by
      intro hz
      have := Nat.dvd_gcd hz yeven
      omega
    obtain ⟨r,pr,rlo,rhi⟩ := Nat.exists_prime_lt_and_le_two_mul (p+2) (by omega)
    have rf : ¬r ∣ f (n+1) := old (n+1) (by omega) r (by omega) pr
    have upper := (hf.step n).2 (show admissible f n r from
      ⟨pr.pos, fun j hj he => old j hj r (by omega) pr (he ▸ dvd_refl _),
       gap_far.mpr (Or.inr (by omega)), fun h => by omega,
       fun _ => (pr.coprime_iff_not_dvd.mpr rf).gcd_eq_one⟩)
    obtain ⟨k,hk⟩ := div
    have kl : k < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    interval_cases k
    · simp [hk] at fpos
    · simpa using hk
    · exact False.elim (zeven (hk ▸ dvd_mul_left 2 _))

private theorem after_fresh_descent {f : ℕ → ℕ} (hf : GoodSeq f) {n p : ℕ}
    (hp : p.Prime) (fresh : ∀ j < n+2, ¬p ∣ f j)
    (term : f (n+2) = p) (down : f (n+2) < f (n+1)) : f (n+3) = 2*p := by
  have g := hf.step (n+1)
  have shared := g.1.2.2.2.1 down
  change 1 < Nat.gcd (f (n+3)) (f (n+2)) at shared
  rw [term] at shared
  have dv : p ∣ f (n+3) := by
    by_contra h
    have cp := (hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
    omega
  have absent (j) (hj : j < n+3) : f j ≠ 2*p := by
    by_cases jj : j < n+2
    · exact fun he => fresh j jj (he ▸ dvd_mul_left ..)
    · have eq : j = n+2 := by omega
      rw [eq,term]
      have := hp.pos
      omega
  have dd : 1 < Nat.gcd (2*p) p := by simp [hp.one_lt]
  have candidate : admissible f (n+1) (2*p) := by
    refine ⟨by have := hp.pos; omega, absent, ?_, ?_, ?_⟩
    · change 1 < Int.natAbs ((2*p : ℕ) - (f (n+2) : ℤ))
      rw [term, gap_far]
      exact Or.inr (by have := hp.two_le; omega)
    · change f (n+2) < f (n+1) → 1 < Nat.gcd (2*p) (f (n+2))
      simpa [term] using (fun _ : p < f (n+1) => dd)
    · change f (n+1) < f (n+2) → _
      omega
  have upper : f (n+3) ≤ 2*p := g.2 candidate
  have ne : f (n+3) ≠ p := fun he => by have := hf.injective (he.trans term.symm); omega
  obtain ⟨k,hk⟩ := dv
  have zp := hf.positive (n+3)
  have low : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have := Nat.mul_le_mul_left p low
  omega

theorem missing_even {f : ℕ → ℕ} (hf : GoodSeq f) {m : ℕ} (hm : 0 < m)
    (miss : ∀ i, f i ≠ m) : 2 ∣ m := by
  classical
  obtain ⟨N,sgn⟩ := late_sign hf hm miss
  let B := (Finset.range (N+4)).sup f + m + 6
  have bounded (i : ℕ) (hi : i < N+4) : f i ≤ B := by
    have bound : f i ≤ (Finset.range (N+4)).sup f := Finset.le_sup (Finset.mem_range.mpr hi)
    dsimp [B]
    omega
  let P (i : ℕ) := ∃ p, B < p ∧ Nat.Prime p ∧ p ∣ f i
  have ex : ∃ i, P i := big_factor hf B
  let t := Nat.find ex
  obtain ⟨p,Bp,hp,dvp⟩ := Nat.find_spec ex
  change p ∣ f t at dvp
  have pt := Nat.le_of_dvd (hf.positive t) dvp
  have lt_t : N+3 < t := by
    by_contra! ht
    have := bounded t (by omega)
    omega
  have old0 : ∀ j < t, ∀ r, B < r → r.Prime → ¬r ∣ f j := by
    intro j hj r hr hrp hd
    exact Nat.find_min ex hj ⟨r,hr,hrp,hd⟩
  obtain ⟨n,eqn⟩ : ∃ n, t = n+2 := ⟨t-2, by omega⟩
  rw [eqn] at old0 dvp lt_t
  have primeLarge : 5 ≤ p := by dsimp [B] at Bp; omega
  have cmp : m.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd hm hd
    dsimp [B] at Bp
    omega).symm
  have before : ∀ j < n+2, ¬p ∣ f j := fun j hj => old0 j hj p Bp hp
  have ini : f 0 ≤ p := (bounded 0 (by omega)).trans (by omega)
  have ne1 : f n ≠ f (n+1) := fun h => by have := hf.injective h; omega
  have ne2 : f (n+1) ≠ f (n+2) := fun h => by have := hf.injective h; omega
  have down : f (n+2) < f (n+1) := by
    by_contra! up'
    have up : f (n+1) < f (n+2) := by omega
    have red := (sgn (n+1) (by omega)).mp up
    by_cases prior : f (n+1) < f n
    · obtain ⟨r,_,ry,z⟩ := fresh_on_shared hf hp before dvp prior
      have blue : Nat.Coprime m (f (n+1)) := by
        by_contra nc
        have := (sgn n (by omega)).mpr nc
        omega
      exact red (z ▸ Nat.coprime_mul_iff_right.mpr ⟨cmp, blue.coprime_dvd_right ry⟩)
    · have z := fresh_on_coprime hf hp primeLarge Bp old0 dvp (show f n < f (n+1) by omega)
      exact red (z ▸ cmp)
  have z : f (n+2) = p := Nat.le_antisymm
    (descent_cap hf hp ini (n+1) before down) (Nat.le_of_dvd (hf.positive _) dvp)
  have successor := after_fresh_descent hf hp before z down
  have hup : f (n+2) < f (n+3) := by omega
  have hnc := (sgn (n+2) (by omega)).mp hup
  by_contra h
  exact hnc (successor ▸ Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h).symm,cmp⟩)

end OMA.S_oeis_a387757

namespace OMA.S_oeis_a387757

/-- Every multiple of an odd prime coprime to the omitted value occurs: arbitrarily
large powers of that prime supply descents at which the multiple is admissible. -/
theorem omission_smooth {f : ℕ → ℕ} (hf : GoodSeq f) {m N : ℕ} (hm : 0 < m)
    (hme : 2 ∣ m) (hodd : ∀ z : ℕ, Odd z → ∃ i, f i = z)
    (hlarge : ∀ B : ℕ, ∃ K, ∀ n ≥ K, B < f n)
    (hsign : ∀ i ≥ N, (f i < f (i+1) ↔ ¬ Nat.Coprime m (f (i+1))))
    {v : ℕ} (hv : 0 < v) (homit : ∀ i, f i ≠ v) : v ∈ Nat.smoothNumbers (m+1) := by
  apply Nat.mem_smoothNumbers'.mpr
  intro p hp hdiv
  by_contra! hpm
  have hpnot : ¬p ∣ m := fun hd => (Nat.le_of_dvd hm hd).not_gt (by omega)
  have hp2 : p ≠ 2 := by rintro rfl; exact hpnot hme
  obtain ⟨K,hK⟩ := hlarge v
  let T := max N K + 2
  let B := (Finset.range T).sup f + v + 2
  have hbig : B < p^B := Nat.lt_pow_self hp.one_lt
  obtain ⟨i,hi⟩ := hodd (p^B) ((hp.odd_of_ne_two hp2).pow)
  have hiT : T ≤ i := by
    by_contra! h
    have hh : f i ≤ (Finset.range T).sup f := Finset.le_sup (Finset.mem_range.mpr h)
    rw [hi] at hh
    have : (Finset.range T).sup f ≤ B := by dsimp [B]; omega
    omega
  cases i with
  | zero => simp [T] at hiT
  | succ t =>
    have ht : N ≤ t := by dsimp [T] at hiT; omega
    have hcp : Nat.Coprime m (f (t+1)) := by
      rw [hi]; exact Nat.Coprime.pow_right B (hp.coprime_iff_not_dvd.mpr hpnot).symm
    have hno : ¬ f t < f (t+1) := fun h => (hsign t ht).mp h hcp
    have hgd : p ∣ Nat.gcd v (f (t+1)) := by
      rw [hi]; apply Nat.dvd_gcd hdiv
      exact dvd_pow_self _ (by dsimp [B]; omega)
    have hpos := Nat.gcd_pos_of_pos_left (f (t+1)) hv
    have hle := Nat.le_of_dvd hpos hgd
    have hdist : v + 1 < f (t+1) := by
      rw [hi]; have : v+1 ≤ B := by dsimp [B]; omega
      omega
    have hmem : admissible f t v := by
      refine ⟨hv,fun j _ => homit j,?_,fun _ => hp.one_lt.trans_le hle,fun h => (hno h).elim⟩
      omega
    have hnext := (hf.step t).2 hmem
    have hlate := hK (t+2) (by dsimp [T] at hiT; omega)
    omega

end OMA.S_oeis_a387757

namespace OMA.S_oeis_a387757

private theorem late_predecessor {f : ℕ → ℕ} (hf : GoodSeq f) {m N X : ℕ} (hm : 0 < m)
    (hme : 2 ∣ m) (hmX : m ≤ X)
    (hsign : ∀ i ≥ N, (f i < f (i+1) ↔ ¬ Nat.Coprime m (f (i+1))))
    {i : ℕ} (hi : N+2 ≤ i) (he : 2 ∣ f i) (hu : f i ≤ 2*X) :
    f (i-1) < f i ∧ Odd (f (i-1)) ∧ ¬ (X < f (i-1) ∧ (f (i-1)).Prime) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2, by omega⟩
  simp only [Nat.add_succ_sub_one] at *
  have hnc : ¬Nat.Coprime m (f (j+2)) := fun h =>
    (by have := Nat.eq_one_of_dvd_coprimes h hme he; omega)
  have hup := (hsign (j+1) (by omega)).2 hnc
  have hg := (hf.step j).1.2.2
  have ho : Odd (f (j+1)) := by
    apply Nat.odd_iff.mpr
    by_contra! hn
    have hd : 2 ∣ f (j+1) := by omega
    have hr := (hsign j (by omega)).2 (fun h => by have := Nat.eq_one_of_dvd_coprimes h hme hd; omega)
    have hcp : Nat.Coprime (f (j+2)) (f (j+1)) := hg.2.2 hr
    have := Nat.eq_one_of_dvd_coprimes hcp he hd
    omega
  refine ⟨hup,ho,?_⟩
  rintro ⟨hX,hp⟩
  have hcp : Nat.Coprime m (f (j+1)) := (hp.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.le_of_dvd hm hd).not_gt (by omega))).symm
  have hne := hf.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self j))
  have hdown : f (j+1) < f j := lt_of_le_of_ne (le_of_not_gt fun h => (hsign j (by omega)).1 h hcp) hne.symm
  have hgcd : 1 < Nat.gcd (f (j+2)) (f (j+1)) := hg.2.1 hdown
  have hd : f (j+1) ∣ f (j+2) := hp.dvd_iff_not_coprime.mpr (fun h => hgcd.ne' h.symm)
  obtain ⟨k,hk⟩ := hd
  have htwo : 2 ≤ k := by
    by_contra! hl
    interval_cases k <;> simp_all
  have hh := Nat.mul_le_mul_left (f (j+1)) htwo
  omega

/-- Each late even term in `[1,2X]` requires its own smaller odd predecessor.
The primes above `X` cannot serve as these predecessors. -/
theorem prime_block_upper {f : ℕ → ℕ} (hf : GoodSeq f) {m N X : ℕ} (hm : 0 < m)
    (hme : 2 ∣ m) (hmX : m ≤ X) (hX : 2 ≤ X)
    (hsign : ∀ i ≥ N, (f i < f (i+1) ↔ ¬ Nat.Coprime m (f (i+1))))
    (hsmooth : ∀ v : ℕ, 0 < v → (∀ i, f i ≠ v) → v ∈ Nat.smoothNumbers (m+1)) :
    ((Finset.Ioc X (2*X)).filter Nat.Prime).card ≤
      N+2 + (Nat.smoothNumbersUpTo (2*X) (m+1)).card := by
  classical
  let R := Finset.range X
  let e := fun t : ℕ => 2*t+2
  let ix := fun t => Function.invFun f (e t)
  let seen := R.filter (fun t => ∃ i, f i = e t)
  let late := seen.filter (fun t => N+2 ≤ ix t)
  have ix_eq {t : ℕ} (h : t ∈ seen) : f (ix t) = e t := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp h).2
    dsimp [ix]; rw [←hi, Function.leftInverse_invFun hf.injective i]
  have hs : seen ⊆ R := Finset.filter_subset ..
  have hl : late ⊆ seen := Finset.filter_subset ..
  have hmiss : (R \ seen).card ≤ (Nat.smoothNumbersUpTo (2*X) (m+1)).card := by
    apply Finset.card_le_card_of_injOn e
    · intro t ht
      obtain ⟨htR,hn⟩ := Finset.mem_sdiff.mp ht
      have htX : t < X := Finset.mem_range.mp htR
      apply Nat.mem_smoothNumbersUpTo.mpr
      refine ⟨by dsimp [e]; omega,hsmooth _ (by dsimp [e]; omega) ?_⟩
      exact fun i hi => hn (Finset.mem_filter.mpr ⟨htR,i,hi⟩)
    · intro t _ u _ he; dsimp [e] at he; omega
  have hearly : (seen \ late).card ≤ N+2 := by
    rw [← Finset.card_range (N+2)]
    apply Finset.card_le_card_of_injOn ix
    · intro t ht
      obtain ⟨htS,htL⟩ := Finset.mem_sdiff.mp ht
      exact Finset.mem_range.mpr (lt_of_not_ge fun hn => htL (Finset.mem_filter.mpr ⟨htS,hn⟩))
    · intro t ht u hu heq
      have he := congrArg f heq
      rw [ix_eq (Finset.mem_sdiff.mp ht).1,ix_eq (Finset.mem_sdiff.mp hu).1] at he
      dsimp [e] at he; omega
  let P := (Finset.Ioc X (2*X)).filter Nat.Prime
  let Q := P.image (fun p => p/2)
  have bounds {p : ℕ} (hp : p ∈ P) : X<p ∧ p≤2*X ∧ p%2=1 := by
    have hw := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hw.1
    exact ⟨h1,h2,Nat.odd_iff.mp (hw.2.odd_of_ne_two (by omega))⟩
  have hQ : Q ⊆ R := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hb := bounds hp
    apply Finset.mem_range.mpr; omega
  have hcardQ : Q.card = P.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb heq
    have h1 := bounds ha; have h2 := bounds hb; dsimp at heq; omega
  let y := fun t => f (ix t - 1)
  have pred {t : ℕ} (ht : t ∈ late) : y t < e t ∧ (y t)%2=1 ∧ ¬(X<y t ∧ (y t).Prime) := by
    obtain ⟨htS,hn⟩ := Finset.mem_filter.mp ht
    have hb : t < X := Finset.mem_range.mp (hs htS)
    have he := ix_eq htS
    obtain ⟨h1,h2,h3⟩ := late_predecessor hf hm hme hmX hsign hn
      (by rw [he]; dsimp [e]; omega) (by rw [he]; dsimp [e]; omega)
    exact ⟨he ▸ h1,Nat.odd_iff.mp h2,h3⟩
  have hlate : late.card ≤ (R \ Q).card := by
    apply Finset.card_le_card_of_injOn (fun t => y t/2)
    · intro t ht
      have h := pred ht
      have hb : t < X := Finset.mem_range.mp (hs (hl ht))
      have hy : y t < 2*t+2 := h.1
      change y t / 2 ∈ R \ Q
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
      intro hmem
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hmem
      have bp := bounds hp
      have hpy : p = y t := by omega
      exact h.2.2 (hpy ▸ ⟨bp.1,(Finset.mem_filter.mp hp).2⟩)
    · intro a ha b hb he
      have hpa := pred ha; have hpb := pred hb
      have hab : y a = y b := by dsimp at he; omega
      have hi := hf.injective hab
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      have hm : ix a = ix b := by omega
      have hf' := congrArg f hm
      rw [ix_eq (hl ha),ix_eq (hl hb)] at hf'
      dsimp [e] at hf'; omega
  have h1 := Finset.card_sdiff_add_card_eq_card hs
  have h2 := Finset.card_sdiff_add_card_eq_card hl
  have h3 := Finset.card_sdiff_add_card_eq_card hQ
  change P.card ≤ _
  rw [hcardQ] at h3
  omega

end OMA.S_oeis_a387757

namespace OMA.S_oeis_a387757

private theorem dyadic_pi_lower (h : ℕ) :
    2^h ≤ h+1 + h*Nat.primeCounting (2^h) := by
  have hlo := Chebyshev.psi_ge (2^h)
  have hhi := Chebyshev.psi_le_primeCounting_mul_log (2^h)
  have hlp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hlog : Real.log ((2:ℝ)^h+1) ≤ (h+1)*Real.log 2 := by
    have := Real.log_le_log (by positivity : (0:ℝ) < 2^h + 1)
      (show (2:ℝ)^h+1 ≤ 2^(h+1) by rw [pow_succ]; linarith)
    simpa [Real.log_pow] using this
  push_cast at hlo hhi
  rw [Real.log_pow] at hhi
  have hchain := hlo.trans hhi
  have ht : (2:ℝ)^h * Real.log 2 ≤
      ((h:ℝ)+1 + h*(Nat.primeCounting (2^h):ℝ))*Real.log 2 := by nlinarith [hchain,hlog]
  exact_mod_cast (le_of_mul_le_mul_right ht hlp)

private theorem pi_split (x : ℕ) : Nat.primeCounting (2*x) =
    Nat.primeCounting x + ((Finset.Ioc x (2*x)).filter Nat.Prime).card := by
  have hh : (2*x).primesLE \ x.primesLE = (Finset.Ioc x (2*x)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Ioc]; grind
  have h := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono (show x ≤ 2*x by omega))
  rw [hh,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at h
  omega

private theorem affine_lt_pow (D : ℕ) : ∃ j : ℕ, (j+1)*(4*D+4)<2^j := by
  have hb (s : ℕ) : (s+1)^2 ≤ 4^s := by
    induction s with
    | zero => decide
    | succ s ih =>
      rw [pow_succ (4:ℕ)]
      calc
        (s+1+1)^2 ≤ ((s+1)*2)^2 := Nat.pow_le_pow_left (by omega) 2
        _ = (s+1)^2*4 := by ring
        _ ≤ 4^s*4 := Nat.mul_le_mul_right 4 ih
  let s := 12*(D+1)
  refine ⟨2*s,?_⟩
  have he : 2^(2*s) = 4^s := by rw [pow_mul]; norm_num
  rw [he]
  have hh := hb s
  dsimp [s] at *
  nlinarith

/-- Arbitrarily late dyadic intervals have more primes than a fixed smooth-number
budget at any fixed linear scale. -/
theorem prime_block (k C L : ℕ) : ∃ X ≥ L,
    C + (Nat.smoothNumbersUpTo (C*X+C) k).card < ((Finset.Ioc X (2*X)).filter Nat.Prime).card := by
  classical
  by_contra! hall
  let B := 2^k.primesBelow.card
  let D := 2*L + C + B*(3*C+1)
  have block (j X : ℕ) (hx : X ≤ 2*(2^j)^2) :
      ((Finset.Ioc X (2*X)).filter Nat.Prime).card ≤ D*2^j := by
    let t := 2^j
    have ht : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
    by_cases hX : L ≤ X
    · have hh := hall X hX
      have hsm := Nat.smoothNumbersUpTo_card_le (C*X+C) k
      change _ ≤ B * (C*X+C).sqrt at hsm
      have hs : (C*X+C).sqrt ≤ (3*C+1)*t := by
        apply (Nat.sqrt_le_sqrt (m:=C*X+C) (n:=((3*C+1)*t)^2) ?_).trans
        · rw [Nat.sqrt_eq']
        · change X ≤ 2*t^2 at hx
          have h0 : 1 ≤ t^2 := Nat.one_le_pow _ _ ht
          have h1 := Nat.mul_le_mul_left C hx
          nlinarith [Nat.mul_le_mul_left C h0, Nat.mul_le_mul_right (t^2) (show 3*C ≤ (3*C+1)^2 by nlinarith)]
      have h3 := Nat.mul_le_mul_left B hs
      change _ ≤ D*t
      dsimp only [D]
      nlinarith [Nat.mul_le_mul_left C ht]
    · have hh := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Ioc X (2*X)))
      rw [Nat.card_Ioc] at hh
      change _ ≤ D*t
      have hD : 2*L ≤ D := by dsimp [D]; omega
      have hD' := Nat.mul_le_mul_left D ht
      omega
  have pi (j : ℕ) : Nat.primeCounting (4^j) ≤ 2*D*2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : (2^j)^2 = (4:ℕ)^j := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
      have h₁ := block j (4^j) (by rw [he]; omega)
      have h₂ := block j (2*4^j) (by rw [he])
      rw [show 4^(j+1)=2*(2*4^j) by rw [pow_succ]; omega,pi_split,pi_split (4^j),pow_succ (2:ℕ)]
      nlinarith
  obtain ⟨j,hj⟩ := affine_lt_pow D
  have hl := dyadic_pi_lower (2*j)
  have he : 2^(2*j) = (4:ℕ)^j := by rw [pow_mul]; norm_num
  rw [he] at hl
  have hp := Nat.mul_le_mul_left (2*j) (pi j)
  have hsq : (4:ℕ)^j = (2^j)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [hsq] at hl hp
  have ht : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.mul_lt_mul_of_pos_right hj (show 0 < 2^j by positivity),
    Nat.mul_le_mul_right (2*j+1) ht]

end OMA.S_oeis_a387757

namespace OMA.S_oeis_a387757

theorem coverage_of_even {f : ℕ → ℕ} (hf : GoodSeq f)
    (he : ∀ m : ℕ, 0 < m → (∀ j, f j ≠ m) → 2 ∣ m) : ∀ m : ℕ, 0 < m → ∃ j, f j = m := by
  have hodd (z : ℕ) (hz : Odd z) : ∃ j, f j = z := by
    by_contra! miss
    obtain ⟨u,hu⟩ := hz
    have := he z (by omega) miss
    omega
  intro m hm
  by_contra! miss
  obtain ⟨N,hsign⟩ := late_sign hf hm miss
  have hme := he m hm miss
  obtain ⟨X,hX,hlo⟩ := prime_block (m+1) (N+2) (m+2)
  have hup := prime_block_upper hf hm hme (by omega : m ≤ X) (by omega) hsign
    (fun v hv hmissing => omission_smooth hf hm hme hodd (goes_large hf) hsign hv hmissing)
  have hbound : 2 * X ≤ (N+2)*X+(N+2) := by nlinarith [Nat.zero_le (N*X)]
  have hcard : (Nat.smoothNumbersUpTo (2*X) (m+1)).card ≤
      (Nat.smoothNumbersUpTo ((N+2)*X+(N+2)) (m+1)).card := by
    apply Finset.card_le_card
    intro v hv
    rw [Nat.mem_smoothNumbersUpTo] at hv ⊢
    exact ⟨hv.1.trans hbound,hv.2⟩
  omega

theorem result_of_coverage (hs : ∀ m : ℕ, 0 < m → ∃ j, seq j = m) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  constructor
  · rintro (_|i) h
    · change 1 ≤ 0 at h
      omega
    · change 1 ≤ a (i+1)
      rw [canonical_eq]
      exact canonical_good.positive i
  constructor
  · rintro (_|i) hi (_|j) hj he
    · exact rfl
    · change 1 ≤ 0 at hi
      omega
    · change 1 ≤ 0 at hj
      omega
    · simp only [canonical_eq] at he
      exact congrArg Nat.succ (canonical_good.injective he)
  · intro m hm
    obtain ⟨i,hi⟩ := hs m hm
    exact ⟨i+1,by change 1 ≤ i+1;omega,(canonical_eq i).trans hi⟩
end OMA.S_oeis_a387757

theorem OMA.solution : type_of% @OMA.S_oeis_a387757.main := by
  apply OMA.S_oeis_a387757.result_of_coverage
  apply OMA.S_oeis_a387757.coverage_of_even OMA.S_oeis_a387757.canonical_good
  intro m hm hmiss
  exact OMA.S_oeis_a387757.missing_even OMA.S_oeis_a387757.canonical_good hm hmiss
